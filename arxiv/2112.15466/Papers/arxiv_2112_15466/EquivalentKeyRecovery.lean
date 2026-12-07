module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenshuo Guo, Fang-Wei Fu, "Polynomial-Time
   Key Recovery Attack on the Lau-Tan Cryptosystem Based on Gabidulin Codes", arXiv:2112.15466
   (v1), https://arxiv.org/abs/2112.15466. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2112_15466.GabidulinStructure
public import Papers.arxiv_2112_15466.LauTanCryptosystem
public import Papers.arxiv_2112_15466.SubfieldExpanding

import Mathlib.Data.Set.Card
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Rank
import TauCeti.InformationTheory.Coding.GeneratorParityCheck

/-!
# Generating-Vector and Equivalent Private-Key Recovery in the Lau-Tan Cryptosystem

This module formalizes Section 4.3 ("Finding an equivalent $(S', G')$", lines 321–346: Equation (6)
`\label{equation4}` and Algorithm 2 `\label{algorithm2}`) together with the Section 4.4
normal-basis circulant substitution for Algorithm 2 (line 353) of Wenshuo Guo and Fang-Wei Fu,
*Polynomial-Time Key Recovery Attack on the Lau-Tan Cryptosystem Based on Gabidulin Codes*
(`arXiv:2112.15466v2`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2112_15466.genMatrixRecoveryMap`,
  `Papers.arxiv_2112_15466.genMatrixRecoverySolutionSpace`,
  `Papers.arxiv_2112_15466.subfieldExpandedGenMatrixMap`,
  `Papers.arxiv_2112_15466.subfieldExpandedGenMatrixMap_dimensions`: the linear system
  $(M X) H^T = 0$ and its base-field expansion over $F$ with $m n$ variables and $m k (n - k)$
  equations.
* `Papers.arxiv_2112_15466.generatingVector_recovery_characterization`: for any $[n, k]$
  Gabidulin code $\mathcal{G}$ (`k < n`), parity-check matrix $H$, and basis vector $\bm{a}$, a
  nonzero $X \in M_{m, n}(F)$ solves $(M X) H^T = 0$ iff $M X$ is a standard generator matrix of
  $\mathcal{G}$; its top row $\bm{a} X$ is a generating vector of $\mathcal{G}$, $X$ has full
  column rank $n$, and the expanded system has $F$-dimension $m$ and $q^m - 1$ nonzero solutions.
* `Papers.arxiv_2112_15466.algorithm2_step2_recover_SG_and_code`,
  `Papers.arxiv_2112_15466.algorithm2_step3_exists_parityCheckMatrix`,
  `Papers.arxiv_2112_15466.algorithm2_equivalent_key_recovery`,
  `Papers.arxiv_2112_15466.algorithm2_decrypts_valid_ciphertext`,
  `Papers.arxiv_2112_15466.algorithm2_decrypts_of_isValidEncryptionChoice`: recovering
  $S G = G_{\mathrm{pub}} - \mathrm{Cir}_k(\bm{u}) T$, computing any parity-check matrix $H$,
  solving for any nonzero $X$, forming $G' = M X$, uniquely solving $S' G' = S G$, and uniquely
  decrypting every valid Lau-Tan ciphertext.
* `Papers.arxiv_2112_15466.circulantGenMatrixRecoveryMap`,
  `Papers.arxiv_2112_15466.subfieldExpandedCirculantGenMatrixMap`,
  `Papers.arxiv_2112_15466.algorithm2_normalBasis_equivalent_key_recovery`: Frobenius-free
  normal-basis circulant variant replacing $\mathrm{Mr}_k(\bm{a})$ with $\mathrm{Cir}_k(\bm{a})$.
* `Papers.arxiv_2112_15466.errata_section43_k_eq_n_counterexample`: concrete $k = n = 2$
  counterexample over $\mathbb{F}_{2^2} / \mathbb{F}_2$ witnessing the necessity of $k < n$ in the
  standalone generating-vector recovery method of Section 4.3 (line 324).

## Source correspondence

* `main.tex` (`arXiv:2112.15466v2`):
  - Section 4.3, line 324: computing a generating vector from an arbitrary generator/parity-check
    matrix via $(M X) H^T = 0$.
  - Section 4.3, lines 325–346, Algorithm 2 (`\label{algorithm2}`, Equation (6)
    `\label{equation4}`): finding an equivalent $(S', G')$ satisfying $S' G' = S G$.
  - Section 4.4, line 353: normal-basis circulant substitution $M = \mathrm{Cir}_k(\bm{a})$.

## Formalization Notes

Section 4.3 ("An approach to compute the generating vector", `main.tex`, line 324) invokes
Corollary 1 for an arbitrary $[n, k]$ Gabidulin code without restating $k < n$ (Definition 2
permits $1 \le k \le n \le m$). At $k = n \ge 2$, the parity-check matrix $H$ has $n - k = 0$
rows, so $(M X) H^T = 0$ is vacuous: every nonzero $X \in \mathcal{M}_{m, n}(\mathbb{F}_q)$ solves
the system (giving $q^{m n} - 1 > q^m - 1$ nonzero solutions), and rank-deficient solutions $X$
yield top rows of $M X$ that are not generating vectors of $\mathcal{G}$; see
`errata_section43_k_eq_n_counterexample` and `README.md#formalization-notes`. Algorithm 2
(lines 325–346) is unaffected because the Lau-Tan regime enforces $k < n$.
-/

public section

namespace Papers.arxiv_2112_15466

open scoped BigOperators Matrix

/-! ### 1. Section 4.3: Generating Vector Recovery from an Arbitrary Parity-Check Matrix -/

section GeneratingVectorRecovery

/-- From any generator matrix `G` of a dimension-`k` linear code `C` of length `n` over `E`, one
obtains a full-row-rank `(n - k) × n` parity-check matrix `H` of `G.generatedBy = C`. -/
theorem exists_isParityCheckMatrix_of_isGeneratorMatrix {E : Type*} [Field E] {ρ : Type*}
    [Fintype ρ] {k n : ℕ} {C : TauCeti.LinearCode E (Fin n)} {G : Matrix ρ (Fin n) E}
    (hG : C.IsGeneratorMatrix G) (hfin : Module.finrank E C = k) :
    ∃ H : Matrix (Fin (n - k)) (Fin n) E,
      G.generatedBy.IsParityCheckMatrix H ∧ C.IsParityCheckMatrix H ∧
        LinearIndependent E H.row ∧ H.rank = n - k := by
  obtain ⟨H₀, hH₀, hli₀⟩ := TauCeti.LinearCode.exists_isParityCheckMatrix C
  have hcard : Fintype.card (Fin n) - Module.finrank E C = n - k := by
    rw [Fintype.card_fin, hfin]
  let e : Fin (n - k) ≃ Fin (Fintype.card (Fin n) - Module.finrank E C) := finCongr hcard.symm
  let H : Matrix (Fin (n - k)) (Fin n) E := H₀.submatrix e id
  have hchk_eq : H.checkedBy = H₀.checkedBy := by
    ext x
    simp only [Matrix.mem_checkedBy_iff]
    refine ⟨fun hx ↦ funext fun r₀ ↦ ?_, fun hx ↦ funext fun r ↦ ?_⟩
    · have h := congr_fun hx (e.symm r₀)
      simpa [H, Matrix.mulVec, dotProduct] using h
    · have h := congr_fun hx (e r)
      simpa [H, Matrix.mulVec, dotProduct] using h
  have hHC : C.IsParityCheckMatrix H := by
    rw [TauCeti.LinearCode.isParityCheckMatrix_def] at hH₀ ⊢
    exact hchk_eq.trans hH₀
  have hHG : G.generatedBy.IsParityCheckMatrix H := by
    rwa [(TauCeti.LinearCode.isGeneratorMatrix_def C G).mp hG]
  have hli : LinearIndependent E H.row := by
    have hrow : H.row = H₀.row ∘ e := rfl
    rw [hrow]
    exact hli₀.comp e e.injective
  have hrk : H.rank = n - k := by
    simpa [Fintype.card_fin] using hli.rank_matrix
  exact ⟨H, hHG, hHC, hli, hrk⟩

/-- Any `[n, k]` Gabidulin code `C` of length `n` admits an `(n - k) × n` parity-check matrix `H`
with linearly independent rows and rank `n - k`. -/
theorem exists_isParityCheckMatrix_of_isGabidulinCode (F : Type*) [Field F] [Fintype F]
    {E : Type*} [Field E] [Algebra F E] {k n : ℕ} {C : TauCeti.LinearCode E (Fin n)}
    (hC : RankMetric.IsGabidulinCode F k C) :
    ∃ H : Matrix (Fin (n - k)) (Fin n) E,
      C.IsParityCheckMatrix H ∧ LinearIndependent E H.row ∧ H.rank = n - k := by
  rcases hC.2.2 with ⟨g, _, hCg⟩
  have hG : C.IsGeneratorMatrix (FiniteField.mooreMatrix F E k g) := by
    rw [hCg]
    exact RankMetric.isGeneratorMatrix_mooreMatrix F k g
  obtain ⟨H, _, hHC, hli, hrk⟩ :=
    exists_isParityCheckMatrix_of_isGeneratorMatrix hG (hC.finrank_eq F)
  exact ⟨H, hHC, hli, hrk⟩

/-- The `F`-linear map `X ↦ (Mr_k(a) * X.map (algebraMap F E)) * Hᵀ` defining the linear system
`(M X) Hᵀ = 0` over `E` from a basis vector `a : Fin m → E` and a parity-check matrix `H`. -/
noncomputable def genMatrixRecoveryMap (F : Type*) [Field F] [Fintype F] {E σ : Type*}
    [Field E] [Algebra F E] {m n : ℕ} (k : ℕ) (a : Fin m → E) (H : Matrix σ (Fin n) E) :
    Matrix (Fin m) (Fin n) F →ₗ[F] Matrix (Fin k) σ E :=
  matrixSandwichLinearMap F (FiniteField.mooreMatrix F E k a) Hᵀ

/-- Definitional unfolding of `genMatrixRecoveryMap`. -/
theorem genMatrixRecoveryMap_def (F : Type*) [Field F] [Fintype F] {E σ : Type*}
    [Field E] [Algebra F E] {m n : ℕ} (k : ℕ) (a : Fin m → E) (H : Matrix σ (Fin n) E) :
    genMatrixRecoveryMap F k a H =
      matrixSandwichLinearMap F (FiniteField.mooreMatrix F E k a) Hᵀ := by rfl

/-- Evaluation of `genMatrixRecoveryMap` at `X : Matrix (Fin m) (Fin n) F`. -/
@[simp]
theorem genMatrixRecoveryMap_apply (F : Type*) [Field F] [Fintype F] {E σ : Type*}
    [Field E] [Algebra F E] {m n : ℕ} (k : ℕ) (a : Fin m → E) (H : Matrix σ (Fin n) E)
    (X : Matrix (Fin m) (Fin n) F) :
    genMatrixRecoveryMap F k a H X =
      FiniteField.mooreMatrix F E k a * X.map (algebraMap F E) * Hᵀ := by
  rw [genMatrixRecoveryMap_def, matrixSandwichLinearMap_apply]

/-- The `F`-linear solution space `{X ∈ M_{m, n}(F) | (Mr_k(a) X) Hᵀ = 0}` of
`genMatrixRecoveryMap`. -/
noncomputable def genMatrixRecoverySolutionSpace (F : Type*) [Field F] [Fintype F]
    {E σ : Type*} [Field E] [Algebra F E] {m n : ℕ} (k : ℕ) (a : Fin m → E)
    (H : Matrix σ (Fin n) E) : Submodule F (Matrix (Fin m) (Fin n) F) :=
  LinearMap.ker (genMatrixRecoveryMap F k a H)

/-- Definitional unfolding of `genMatrixRecoverySolutionSpace`. -/
theorem genMatrixRecoverySolutionSpace_def (F : Type*) [Field F] [Fintype F] {E σ : Type*}
    [Field E] [Algebra F E] {m n : ℕ} (k : ℕ) (a : Fin m → E) (H : Matrix σ (Fin n) E) :
    genMatrixRecoverySolutionSpace F k a H = LinearMap.ker (genMatrixRecoveryMap F k a H) := by rfl

/-- Membership characterization for `genMatrixRecoverySolutionSpace`. -/
@[simp]
theorem mem_genMatrixRecoverySolutionSpace_iff (F : Type*) [Field F] [Fintype F] {E σ : Type*}
    [Field E] [Algebra F E] {m n k : ℕ} {a : Fin m → E} {H : Matrix σ (Fin n) E}
    {X : Matrix (Fin m) (Fin n) F} :
    X ∈ genMatrixRecoverySolutionSpace F k a H ↔
      FiniteField.mooreMatrix F E k a * X.map (algebraMap F E) * Hᵀ = 0 := by
  rw [genMatrixRecoverySolutionSpace_def, LinearMap.mem_ker, genMatrixRecoveryMap_apply]

/-- Subfield-expanded `F`-linear map obtained by applying `subfieldExpandMatrixLinearMap` to
`genMatrixRecoveryMap F k a H`. -/
noncomputable def subfieldExpandedGenMatrixMap {F E σ : Type*} [Field F] [Fintype F]
    [Field E] [Algebra F E] {m n : ℕ} (k : ℕ) {a : Fin m → E}
    (ha : IsBasisVector F a) (H : Matrix σ (Fin n) E) :
    Matrix (Fin m) (Fin n) F →ₗ[F] (Fin k × σ × Fin m → F) :=
  subfieldExpandMatrixLinearMap ha (genMatrixRecoveryMap F k a H)

/-- Definitional unfolding of `subfieldExpandedGenMatrixMap`. -/
theorem subfieldExpandedGenMatrixMap_def {F E σ : Type*} [Field F] [Fintype F]
    [Field E] [Algebra F E] {m n : ℕ} (k : ℕ) {a : Fin m → E}
    (ha : IsBasisVector F a) (H : Matrix σ (Fin n) E) :
    subfieldExpandedGenMatrixMap k ha H =
      subfieldExpandMatrixLinearMap ha (genMatrixRecoveryMap F k a H) := by rfl

/-- Coordinate evaluation of `subfieldExpandedGenMatrixMap`. -/
@[simp]
theorem subfieldExpandedGenMatrixMap_apply {F E σ : Type*} [Field F] [Fintype F]
    [Field E] [Algebra F E] {m n : ℕ} (k : ℕ) {a : Fin m → E}
    (ha : IsBasisVector F a) (H : Matrix σ (Fin n) E) (X : Matrix (Fin m) (Fin n) F)
    (p : Fin k × σ × Fin m) :
    subfieldExpandedGenMatrixMap k ha H X p =
      ha.basis.repr
        ((FiniteField.mooreMatrix F E k a * X.map (algebraMap F E) * Hᵀ) p.1 p.2.1) p.2.2 := by
  rw [subfieldExpandedGenMatrixMap_def, subfieldExpandMatrixLinearMap_apply,
    genMatrixRecoveryMap_apply]

/-- `subfieldExpandedGenMatrixMap k ha H X = 0` holds iff `X` lies in
`genMatrixRecoverySolutionSpace F k a H`. -/
@[simp]
theorem subfieldExpandedGenMatrixMap_eq_zero_iff {F E σ : Type*} [Field F] [Fintype F]
    [Field E] [Algebra F E] {m n : ℕ} (k : ℕ) {a : Fin m → E}
    (ha : IsBasisVector F a) (H : Matrix σ (Fin n) E) (X : Matrix (Fin m) (Fin n) F) :
    subfieldExpandedGenMatrixMap k ha H X = 0 ↔
      X ∈ genMatrixRecoverySolutionSpace F k a H := by
  rw [subfieldExpandedGenMatrixMap_def, subfieldExpandMatrixLinearMap_eq_zero_iff,
    genMatrixRecoverySolutionSpace_def, LinearMap.mem_ker]

/-- Applying the Subfield Expanding Transform to `genMatrixRecoveryMap` preserves the exact
`F`-linear solution space. -/
@[simp]
theorem ker_subfieldExpandedGenMatrixMap {F E σ : Type*} [Field F] [Fintype F]
    [Field E] [Algebra F E] {m n : ℕ} (k : ℕ) {a : Fin m → E}
    (ha : IsBasisVector F a) (H : Matrix σ (Fin n) E) :
    LinearMap.ker (subfieldExpandedGenMatrixMap k ha H) =
      genMatrixRecoverySolutionSpace F k a H := by
  rw [subfieldExpandedGenMatrixMap_def, ker_subfieldExpandMatrixLinearMap,
    genMatrixRecoverySolutionSpace_def]

/-- Variable and equation space dimensions of the unexpanded and subfield-expanded generating
matrix recovery systems: `m * n` variables over `F`, `k * (n - k)` equations over `E`, and
`m * k * (n - k)` equations over `F`. -/
theorem subfieldExpandedGenMatrixMap_dimensions (F E : Type*) [Field F] [Field E]
    (m n k : ℕ) :
    Module.finrank F (Matrix (Fin m) (Fin n) F) = m * n ∧
      Module.finrank E (Matrix (Fin k) (Fin (n - k)) E) = k * (n - k) ∧
      Module.finrank F (Fin k × Fin (n - k) × Fin m → F) = m * k * (n - k) :=
  ⟨finrank_matrix_fin F m n, finrank_matrix_fin E k (n - k),
    finrank_pi_fin_prod_three F k (n - k) m⟩

/-- For `1 ≤ k`, the top row of `Mr_k(a) * X.map (algebraMap F E)` equals
`a ᵥ* X.map (algebraMap F E)`. -/
theorem mooreMatrix_mul_map_row_zero (F : Type*) [Field F] [Fintype F] {E : Type*}
    [Field E] [Algebra F E] {m k n : ℕ} (hk : 1 ≤ k) (a : Fin m → E)
    (X : Matrix (Fin m) (Fin n) F) :
    (FiniteField.mooreMatrix F E k a * X.map (algebraMap F E)).row ⟨0, hk⟩ =
      a ᵥ* X.map (algebraMap F E) := by
  rw [RankMetric.mooreMatrix_mul_map_algebraMap]
  ext j
  simp

/-- When `1 ≤ k` and `a : Fin m → E` has `F`-linearly independent coordinates,
`Mr_k(a) * X.map (algebraMap F E) = 0` holds if and only if `X = 0`. -/
theorem mooreMatrix_mul_map_eq_zero_iff_of_linearIndependent (F : Type*) [Field F] [Fintype F]
    {E : Type*} [Field E] [Algebra F E] {m k n : ℕ} (hk : 1 ≤ k) {a : Fin m → E}
    (hli : LinearIndependent F a) (X : Matrix (Fin m) (Fin n) F) :
    FiniteField.mooreMatrix F E k a * X.map (algebraMap F E) = 0 ↔ X = 0 := by
  constructor
  · intro h0
    have hM0 :
        FiniteField.mooreMatrix F E k (a ᵥ* X.map (algebraMap F E)) =
          FiniteField.mooreMatrix F E k (0 : Fin n → E) := by
      rw [← RankMetric.mooreMatrix_mul_map_algebraMap, h0]
      ext i j
      simp
    have hv0 : a ᵥ* X.map (algebraMap F E) = 0 := RankMetric.mooreMatrix_injective F hk hM0
    ext i j
    have hsum : ∑ r : Fin m, X r j • a r = 0 := by
      have hj := congr_fun hv0 j
      simp only [Matrix.vecMul, dotProduct, Matrix.map_apply, Pi.zero_apply] at hj
      simpa only [Algebra.smul_def, mul_comm] using hj
    exact (Fintype.linearIndependent_iff.mp hli) (fun r ↦ X r j) hsum i
  · rintro rfl
    ext i j
    simp

/-- If `H` is any parity-check matrix of `C`, then `X` lies in
`genMatrixRecoverySolutionSpace F k a H` if and only if every row of
`Mr_k(a) * X.map (algebraMap F E)` lies in `C`. -/
theorem mem_genMatrixRecoverySolutionSpace_iff_generatedBy_le (F : Type*) [Field F] [Fintype F]
    {E σ : Type*} [Field E] [Algebra F E] {m k n : ℕ}
    {C : TauCeti.LinearCode E (Fin n)} {H : Matrix σ (Fin n) E} (hH : C.IsParityCheckMatrix H)
    (a : Fin m → E) (X : Matrix (Fin m) (Fin n) F) :
    X ∈ genMatrixRecoverySolutionSpace F k a H ↔
      (FiniteField.mooreMatrix F E k a * X.map (algebraMap F E)).generatedBy ≤ C := by
  rw [mem_genMatrixRecoverySolutionSpace_iff,
    ← (TauCeti.LinearCode.isParityCheckMatrix_def C H).mp hH,
    Matrix.generatedBy_le_checkedBy_iff]
  constructor
  · intro h
    have ht := congr_arg Matrix.transpose h
    simpa [Matrix.transpose_mul] using ht
  · intro h
    have ht := congr_arg Matrix.transpose h
    simpa [Matrix.transpose_mul] using ht

/-- For an `[n, k]` Gabidulin code `C` with `k < n`, any parity-check matrix `H` of `C`, and
any basis vector `a : Fin m → E` of `E / F`, `X` is a nonzero element of
`genMatrixRecoverySolutionSpace F k a H` if and only if
`Mr_k(a) * X.map (algebraMap F E)` is a standard generator matrix of `C`. -/
theorem mem_genMatrixRecoverySolutionSpace_and_ne_zero_iff_isStandardGeneratorMatrix
    (F : Type*) [Field F] [Fintype F] {E σ : Type*} [Field E] [Algebra F E]
    {m k n : ℕ} {C : TauCeti.LinearCode E (Fin n)} {H : Matrix σ (Fin n) E} {a : Fin m → E}
    (hkn : k < n) (hC : RankMetric.IsGabidulinCode F k C)
    (hH : C.IsParityCheckMatrix H) (ha : IsBasisVector F a) (X : Matrix (Fin m) (Fin n) F) :
    X ∈ genMatrixRecoverySolutionSpace F k a H ∧ X ≠ 0 ↔
      IsStandardGeneratorMatrix F C
        (FiniteField.mooreMatrix F E k a * X.map (algebraMap F E)) := by
  let G' : Matrix (Fin k) (Fin n) E := FiniteField.mooreMatrix F E k a * X.map (algebraMap F E)
  constructor
  · rintro ⟨hmem, hX_ne⟩
    have hle : G'.generatedBy ≤ C :=
      (mem_genMatrixRecoverySolutionSpace_iff_generatedBy_le F hH a X).mp hmem
    have hrows : ∀ i : Fin k, G'.row i ∈ C := Matrix.generatedBy_le_iff.mp hle
    have hmoore : RankMetric.IsMooreMatrix F G' :=
      (RankMetric.isMooreMatrix_mooreMatrix F (k := k) a).mul_map_algebraMap F X
    have hG'_ne : G' ≠ 0 :=
      mt (mooreMatrix_mul_map_eq_zero_iff_of_linearIndependent F hC.1 ha.linearIndependent X).mp
        hX_ne
    exact (lemma5_isGeneratorMatrix_of_mooreMatrix_rows_mem F hkn hC hmoore hG'_ne hrows).2.2
  · intro hstd
    have hmem : X ∈ genMatrixRecoverySolutionSpace F k a H := by
      rw [mem_genMatrixRecoverySolutionSpace_iff_generatedBy_le F hH a X,
        (TauCeti.LinearCode.isGeneratorMatrix_def C G').mp hstd.isGeneratorMatrix]
    have hX_ne : X ≠ 0 := by
      rintro rfl
      have hrk : G'.rank = k := hstd.rank_eq hkn.le
      have hG'0 : G' = 0 := by
        ext i j
        simp [G']
      rw [hG'0, Matrix.rank_zero] at hrk
      have hk1 : 1 ≤ k := hC.1
      omega
    exact ⟨hmem, hX_ne⟩

/-- For any nonzero matrix `X : Matrix (Fin m) (Fin n) F`, `X` lies in
`genMatrixRecoverySolutionSpace F k a H` if and only if
`Mr_k(a) * X.map (algebraMap F E)` is a standard generator matrix of `C`. -/
theorem mem_genMatrixRecoverySolutionSpace_iff_isStandardGeneratorMatrix
    (F : Type*) [Field F] [Fintype F] {E σ : Type*} [Field E] [Algebra F E]
    {m k n : ℕ} {C : TauCeti.LinearCode E (Fin n)} {H : Matrix σ (Fin n) E} {a : Fin m → E}
    {X : Matrix (Fin m) (Fin n) F}
    (hkn : k < n) (hC : RankMetric.IsGabidulinCode F k C)
    (hH : C.IsParityCheckMatrix H) (ha : IsBasisVector F a) (hX : X ≠ 0) :
    X ∈ genMatrixRecoverySolutionSpace F k a H ↔
      IsStandardGeneratorMatrix F C
        (FiniteField.mooreMatrix F E k a * X.map (algebraMap F E)) := by
  rw [← mem_genMatrixRecoverySolutionSpace_and_ne_zero_iff_isStandardGeneratorMatrix F hkn hC hH
    ha X]
  exact ⟨fun h ↦ ⟨h, hX⟩, And.left⟩

/-- For every nonzero `X ∈ genMatrixRecoverySolutionSpace F k a H`, the top row of
`Mr_k(a) * X.map (algebraMap F E)` — namely `a ᵥ* X.map (algebraMap F E)` — is a generating
vector of `C`. -/
theorem isGeneratingVector_of_mem_genMatrixRecoverySolutionSpace (F : Type*) [Field F] [Fintype F]
    {E σ : Type*} [Field E] [Algebra F E] {m k n : ℕ}
    {C : TauCeti.LinearCode E (Fin n)} {H : Matrix σ (Fin n) E} {a : Fin m → E}
    {X : Matrix (Fin m) (Fin n) F}
    (hkn : k < n) (hC : RankMetric.IsGabidulinCode F k C)
    (hH : C.IsParityCheckMatrix H) (ha : IsBasisVector F a)
    (hmem : X ∈ genMatrixRecoverySolutionSpace F k a H) (hX : X ≠ 0) :
    IsGeneratingVector F k C (a ᵥ* X.map (algebraMap F E)) ∧
      IsGeneratingVector F k C
        ((FiniteField.mooreMatrix F E k a * X.map (algebraMap F E)).row ⟨0, hC.1⟩) := by
  have hstd := (mem_genMatrixRecoverySolutionSpace_iff_isStandardGeneratorMatrix F hkn hC hH
    ha hX).mp hmem
  rcases hstd with ⟨g', hg', hG'_eq⟩
  have hrow0 :
      (FiniteField.mooreMatrix F E k a * X.map (algebraMap F E)).row ⟨0, hC.1⟩ = g' := by
    rw [hG'_eq]
    ext j
    simp
  have htop := mooreMatrix_mul_map_row_zero F hC.1 a X
  exact ⟨htop ▸ hrow0 ▸ hg', hrow0 ▸ hg'⟩

/-- Every nonzero `X ∈ genMatrixRecoverySolutionSpace F k a H` has `F`-linearly independent
columns and full matrix rank `n`. -/
theorem linearIndependent_col_and_rank_of_mem_genMatrixRecoverySolutionSpace
    (F : Type*) [Field F] [Fintype F] {E σ : Type*} [Field E] [Algebra F E] {m k n : ℕ}
    {C : TauCeti.LinearCode E (Fin n)} {H : Matrix σ (Fin n) E} {a : Fin m → E}
    {X : Matrix (Fin m) (Fin n) F}
    (hkn : k < n) (hC : RankMetric.IsGabidulinCode F k C)
    (hH : C.IsParityCheckMatrix H) (ha : IsBasisVector F a)
    (hmem : X ∈ genMatrixRecoverySolutionSpace F k a H) (hX : X ≠ 0) :
    LinearIndependent F X.col ∧ X.rank = n := by
  have hg' : IsGeneratingVector F k C (a ᵥ* X.map (algebraMap F E)) :=
    (isGeneratingVector_of_mem_genMatrixRecoverySolutionSpace F hkn hC hH ha hmem hX).1
  have hg'_li : LinearIndependent F (a ᵥ* X.map (algebraMap F E)) :=
    (RankMetric.rankWeight_eq_card_iff_linearIndependent F _).mp hg'.rankWeight_eq
  have hcol_li : LinearIndependent F X.col := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hcoord : ∀ r : Fin m, ∑ j : Fin n, c j * X r j = 0 := fun r ↦ by
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.col_apply] using
        congr_fun hc r
    have hsum_E : ∑ j : Fin n, c j • (a ᵥ* X.map (algebraMap F E)) j = 0 := by
      have hexpand :
          ∀ j : Fin n, (a ᵥ* X.map (algebraMap F E)) j = ∑ r : Fin m, X r j • a r :=
        fun j ↦ by
          simp only [Matrix.vecMul, dotProduct, Matrix.map_apply, Algebra.smul_def, mul_comm]
      simp_rw [hexpand, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      rw [← Finset.sum_smul, hcoord r, zero_smul]
    exact (Fintype.linearIndependent_iff.mp hg'_li) c hsum_E
  have hrk : X.rank = n := by
    have hrowT : LinearIndependent F (Xᵀ).row := hcol_li
    rw [← Matrix.rank_transpose]
    simpa [Fintype.card_fin] using hrowT.rank_matrix
  exact ⟨hcol_li, hrk⟩

/-- Bijection between the nonzero solutions `X ∈ genMatrixRecoverySolutionSpace F k a H` and the
standard generator matrices `G'` of `C`, sending `X` to `Mr_k(a) * X.map (algebraMap F E)`. -/
noncomputable def nonzeroGenMatrixRecoveryEquivStandardGeneratorMatrix
    (F : Type*) [Field F] [Fintype F] {E σ : Type*} [Field E] [Algebra F E]
    {m k n : ℕ} {C : TauCeti.LinearCode E (Fin n)} {H : Matrix σ (Fin n) E} {a : Fin m → E}
    (hkn : k < n) (hC : RankMetric.IsGabidulinCode F k C)
    (hH : C.IsParityCheckMatrix H) (ha : IsBasisVector F a) :
    {X : Matrix (Fin m) (Fin n) F // X ∈ genMatrixRecoverySolutionSpace F k a H ∧ X ≠ 0} ≃
      {G' : Matrix (Fin k) (Fin n) E // IsStandardGeneratorMatrix F C G'} where
  toFun X :=
    ⟨FiniteField.mooreMatrix F E k a * X.1.map (algebraMap F E),
      (mem_genMatrixRecoverySolutionSpace_and_ne_zero_iff_isStandardGeneratorMatrix F hkn hC hH
        ha X.1).mp X.2⟩
  invFun G' :=
    let huniq := proposition2_mooreMatrix_decomposition_unique F hC.1 ha G'.2.isMooreMatrix
    ⟨huniq.exists.choose,
      (mem_genMatrixRecoverySolutionSpace_and_ne_zero_iff_isStandardGeneratorMatrix F hkn hC hH
        ha huniq.exists.choose).mpr (huniq.exists.choose_spec ▸ G'.2)⟩
  left_inv X := by
    ext r c
    let G' : Matrix (Fin k) (Fin n) E :=
      FiniteField.mooreMatrix F E k a * X.1.map (algebraMap F E)
    have hG'_moore : RankMetric.IsMooreMatrix F G' :=
      (RankMetric.isMooreMatrix_mooreMatrix F (k := k) a).mul_map_algebraMap F X.1
    let huniq := proposition2_mooreMatrix_decomposition_unique F hC.1 ha hG'_moore
    have heq : huniq.exists.choose = X.1 :=
      huniq.unique huniq.exists.choose_spec rfl
    exact congr_fun (congr_fun heq r) c
  right_inv G' := by
    apply Subtype.ext
    dsimp only
    let huniq := proposition2_mooreMatrix_decomposition_unique F hC.1 ha G'.2.isMooreMatrix
    exact huniq.exists.choose_spec.symm

/-- Evaluating `nonzeroGenMatrixRecoveryEquivStandardGeneratorMatrix` sends `X` to
`Mr_k(a) * X.map (algebraMap F E)`. -/
@[simp]
theorem coe_nonzeroGenMatrixRecoveryEquivStandardGeneratorMatrix_apply
    (F : Type*) [Field F] [Fintype F] {E σ : Type*} [Field E] [Algebra F E]
    {m k n : ℕ} {C : TauCeti.LinearCode E (Fin n)} {H : Matrix σ (Fin n) E} {a : Fin m → E}
    (hkn : k < n) (hC : RankMetric.IsGabidulinCode F k C)
    (hH : C.IsParityCheckMatrix H) (ha : IsBasisVector F a)
    (X : {X : Matrix (Fin m) (Fin n) F // X ∈ genMatrixRecoverySolutionSpace F k a H ∧ X ≠ 0}) :
    ((nonzeroGenMatrixRecoveryEquivStandardGeneratorMatrix F hkn hC hH ha X) :
        Matrix (Fin k) (Fin n) E) =
      FiniteField.mooreMatrix F E k a * X.1.map (algebraMap F E) := by rfl

/-- The linear system `(Mr_k(a) X) Hᵀ = 0` admits `Nat.card E - 1` (equivalently
`Nat.card F ^ m - 1`) nonzero solutions `X ∈ M_{m, n}(F)`, its solution space has cardinality
`Nat.card E = Nat.card F ^ m`, and its `F`-dimension is `m`. -/
theorem card_and_finrank_genMatrixRecoverySolutionSpace
    (F : Type*) [Field F] [Fintype F] {E σ : Type*} [Field E] [Algebra F E]
    {m k n : ℕ} {C : TauCeti.LinearCode E (Fin n)} {H : Matrix σ (Fin n) E} {a : Fin m → E}
    (hkn : k < n) (hC : RankMetric.IsGabidulinCode F k C)
    (hH : C.IsParityCheckMatrix H) (ha : IsBasisVector F a) :
    {X : Matrix (Fin m) (Fin n) F | X ∈ genMatrixRecoverySolutionSpace F k a H ∧ X ≠ 0}.ncard =
        Nat.card E - 1 ∧
      {X : Matrix (Fin m) (Fin n) F | X ∈ genMatrixRecoverySolutionSpace F k a H ∧ X ≠ 0}.ncard =
        Nat.card F ^ m - 1 ∧
      Nat.card (genMatrixRecoverySolutionSpace F k a H) = Nat.card E ∧
      Module.finrank F (genMatrixRecoverySolutionSpace F k a H) = m := by
  let _ : Finite E := Finite.of_equiv _ ha.basis.equivFun.symm.toEquiv
  have _ : Module.Finite F E := Module.Finite.of_finite
  let S_sol := genMatrixRecoverySolutionSpace F k a H
  let A_nz : Set (Matrix (Fin m) (Fin n) F) := {X | X ∈ S_sol ∧ X ≠ 0}
  have hcard_nz : A_nz.ncard = Nat.card E - 1 := by
    rw [← Nat.card_coe_set_eq, ← corollary1_ncard_isStandardGeneratorMatrix F hkn hC,
      ← Nat.card_coe_set_eq]
    exact Nat.card_congr (nonzeroGenMatrixRecoveryEquivStandardGeneratorMatrix F hkn hC hH ha)
  have hcard_E_pow : Nat.card E = Nat.card F ^ m := by
    rw [Module.natCard_eq_pow_finrank (K := F) (V := E), ha.finrank_eq]
  have hcard_nz_pow : A_nz.ncard = Nat.card F ^ m - 1 := by
    rw [hcard_nz, hcard_E_pow]
  have hset_eq : (S_sol : Set (Matrix (Fin m) (Fin n) F)) = insert 0 A_nz := by
    ext X
    simp only [SetLike.mem_coe, Set.mem_insert_iff, A_nz, Set.mem_ofPred_eq]
    constructor
    · intro hX
      rcases eq_or_ne X 0 with rfl | hne
      · exact Or.inl rfl
      · exact Or.inr ⟨hX, hne⟩
    · rintro (rfl | ⟨hX, _⟩)
      · exact S_sol.zero_mem
      · exact hX
  have h0_not_mem : (0 : Matrix (Fin m) (Fin n) F) ∉ A_nz := fun h ↦ h.2 rfl
  have hE_gt_one : 1 < Nat.card E := Finite.one_lt_card
  have hcard_sol : Nat.card S_sol = Nat.card E := by
    have hcard_coe : Nat.card S_sol = (S_sol : Set (Matrix (Fin m) (Fin n) F)).ncard :=
      Nat.card_coe_set_eq (S_sol : Set (Matrix (Fin m) (Fin n) F))
    rw [hcard_coe, hset_eq,
      Set.ncard_insert_of_notMem h0_not_mem (Set.toFinite A_nz), hcard_nz]
    omega
  have hfinrank_sol : Module.finrank F S_sol = m := by
    have _ : Module.Finite F S_sol := Module.Finite.of_finite
    have hpow : Nat.card F ^ Module.finrank F S_sol = Nat.card F ^ m := by
      rw [← Module.natCard_eq_pow_finrank (K := F) (V := S_sol), hcard_sol, hcard_E_pow]
    exact Nat.pow_right_injective Finite.one_lt_card hpow
  exact ⟨hcard_nz, hcard_nz_pow, hcard_sol, hfinrank_sol⟩

/-- **Complete generating-vector recovery characterization**: for an `[n, k]` Gabidulin code `C`
of length `n` with `k < n`, any parity-check matrix `H` of `C`, and any basis vector
`a : Fin m → E` of `E / F`:
1. A nonzero matrix `X : Matrix (Fin m) (Fin n) F` belongs to the kernel of
   `subfieldExpandedGenMatrixMap k ha H` (equivalently `genMatrixRecoverySolutionSpace F k a H`)
   iff `Mr_k(a) * X.map (algebraMap F E)` is a standard generator matrix of `C`;
2. For every nonzero solution `X`, the top row `a ᵥ* X.map (algebraMap F E)` of
   `Mr_k(a) * X.map (algebraMap F E)` is a generating vector of `C`, `X` has `F`-linearly
   independent columns, and `X.rank = n`;
3. The subfield-expanded system admits `Nat.card E - 1 = Nat.card F ^ m - 1` nonzero solutions
   and solution-space dimension `m` over `F`. -/
theorem generatingVector_recovery_characterization (F : Type*) [Field F] [Fintype F]
    {E σ : Type*} [Field E] [Algebra F E] {m k n : ℕ}
    {C : TauCeti.LinearCode E (Fin n)} {H : Matrix σ (Fin n) E} {a : Fin m → E}
    (hkn : k < n) (hC : RankMetric.IsGabidulinCode F k C)
    (hH : C.IsParityCheckMatrix H) (ha : IsBasisVector F a) :
    (∀ X : Matrix (Fin m) (Fin n) F, X ≠ 0 →
      (X ∈ genMatrixRecoverySolutionSpace F k a H ↔
        IsStandardGeneratorMatrix F C
          (FiniteField.mooreMatrix F E k a * X.map (algebraMap F E)))) ∧
    (∀ X : Matrix (Fin m) (Fin n) F,
      X ∈ genMatrixRecoverySolutionSpace F k a H → X ≠ 0 →
        IsGeneratingVector F k C
          ((FiniteField.mooreMatrix F E k a * X.map (algebraMap F E)).row ⟨0, hC.1⟩) ∧
        IsGeneratingVector F k C (a ᵥ* X.map (algebraMap F E)) ∧
        LinearIndependent F X.col ∧ X.rank = n) ∧
    {X : Matrix (Fin m) (Fin n) F | X ∈ genMatrixRecoverySolutionSpace F k a H ∧ X ≠ 0}.ncard =
      Nat.card E - 1 ∧
    {X : Matrix (Fin m) (Fin n) F | X ∈ genMatrixRecoverySolutionSpace F k a H ∧ X ≠ 0}.ncard =
      Nat.card F ^ m - 1 ∧
    Module.finrank F (genMatrixRecoverySolutionSpace F k a H) = m := by
  obtain ⟨hcard_nz, hcard_pow, _, hfinrank⟩ :=
    card_and_finrank_genMatrixRecoverySolutionSpace F hkn hC hH ha
  refine ⟨fun X hX ↦ mem_genMatrixRecoverySolutionSpace_iff_isStandardGeneratorMatrix F hkn
      hC hH ha hX,
    fun X hmem hX ↦ ?_, hcard_nz, hcard_pow, hfinrank⟩
  obtain ⟨hgen_vec, hgen_row⟩ :=
    isGeneratingVector_of_mem_genMatrixRecoverySolutionSpace F hkn hC hH ha hmem hX
  obtain ⟨hcol, hrk⟩ :=
    linearIndependent_col_and_rank_of_mem_genMatrixRecoverySolutionSpace F hkn hC hH ha hmem hX
  exact ⟨hgen_row, hgen_vec, hcol, hrk⟩

end GeneratingVectorRecovery

/-! ### 2. Section 4.3, Algorithm 2: Finding an Equivalent `(S', G')` -/

section Algorithm2EquivalentKey

/-- Subtracting `Cir_k(u) * T` from the Lau-Tan public matrix `G_pub` recovers `S * G`, which is
a full-row-rank generator matrix of `gabidulinCode F g k`. -/
theorem algorithm2_step2_recover_SG_and_code {F E : Type*} [Field F] [Fintype F]
    [Field E] [Algebra F E] {k n : ℕ} {g u : Fin n → E} {S : Matrix (Fin k) (Fin k) E}
    {G G_pub : Matrix (Fin k) (Fin n) E} {T : Matrix (Fin n) (Fin n) F}
    (hkey : IsLauTanKeyPair F g S G T u G_pub) :
    G_pub - partialCirculantMatrix k u * T.map (algebraMap F E) = S * G ∧
      (G_pub - partialCirculantMatrix k u * T.map (algebraMap F E)).generatedBy =
        RankMetric.gabidulinCode F g k ∧
      TauCeti.LinearCode.IsGeneratorMatrix (RankMetric.gabidulinCode F g k)
        (G_pub - partialCirculantMatrix k u * T.map (algebraMap F E)) ∧
      LinearIndependent E
        (G_pub - partialCirculantMatrix k u * T.map (algebraMap F E)).row := by
  have hsub : G_pub - partialCirculantMatrix k u * T.map (algebraMap F E) = S * G := by
    rw [hkey.G_pub_eq, lauTanPublicKeyMatrix_sub_partialCirculant_mul]
  have hgen : TauCeti.LinearCode.IsGeneratorMatrix (RankMetric.gabidulinCode F g k)
      (G_pub - partialCirculantMatrix k u * T.map (algebraMap F E)) := by
    rw [hsub]
    exact hkey.isGeneratorMatrix_mul
  have hcode :
      (G_pub - partialCirculantMatrix k u * T.map (algebraMap F E)).generatedBy =
        RankMetric.gabidulinCode F g k :=
    (TauCeti.LinearCode.isGeneratorMatrix_def _ _).mp hgen
  have hli : LinearIndependent E
      (G_pub - partialCirculantMatrix k u * T.map (algebraMap F E)).row := by
    rw [hsub]
    exact hkey.linearIndependent_row_mul
  exact ⟨hsub, hcode, hgen, hli⟩

/-- Existence of a full-row-rank `(n - k) × n` parity-check matrix `H` for the unmasked code
`(G_pub - Cir_k(u) * T).generatedBy = gabidulinCode F g k`. -/
theorem algorithm2_step3_exists_parityCheckMatrix {F E : Type*} [Field F] [Fintype F]
    [Field E] [Algebra F E] {k n : ℕ} {g u : Fin n → E} {S : Matrix (Fin k) (Fin k) E}
    {G G_pub : Matrix (Fin k) (Fin n) E} {T : Matrix (Fin n) (Fin n) F}
    (hkey : IsLauTanKeyPair F g S G T u G_pub) :
    ∃ H : Matrix (Fin (n - k)) (Fin n) E,
      (G_pub - partialCirculantMatrix k u * T.map (algebraMap F E)).generatedBy.IsParityCheckMatrix
        H ∧
      TauCeti.LinearCode.IsParityCheckMatrix (RankMetric.gabidulinCode F g k) H ∧
      LinearIndependent E H.row ∧ H.rank = n - k := by
  obtain ⟨_, _, hgen, _⟩ := algorithm2_step2_recover_SG_and_code hkey
  exact exists_isParityCheckMatrix_of_isGeneratorMatrix hgen
    (hkey.isGabidulinCode.finrank_eq F)

/-- **Equivalent key recovery correctness**: given a valid Lau-Tan key pair
`IsLauTanKeyPair F g S G T u G_pub`, any basis vector `a : Fin m → E` of `E / F`, and **any**
parity-check matrix `H` of `(G_pub - Cir_k(u) * T).generatedBy`:
1. `subfieldExpandedGenMatrixMap k ha H` admits `Nat.card E - 1` nonzero kernel elements (in
   particular at least one nonzero solution `X`);
2. For **every** nonzero `X ∈ LinearMap.ker (subfieldExpandedGenMatrixMap k ha H)`, the matrix
   `G' := Mr_k(a) * X.map (algebraMap F E)` is a standard generator matrix of
   `gabidulinCode F g k`, its top row `a ᵥ* X.map (algebraMap F E)` is a generating vector of
   `gabidulinCode F g k`, and `X.rank = n`;
3. For **every** such `G'`, there exists a **unique** `S' : Matrix (Fin k) (Fin k) E` satisfying
   `S' * G' = G_pub - Cir_k(u) * T`, and this `S'` satisfies `IsUnit S'` and
   `IsEquivalentKeyPair F (gabidulinCode F g k) S G S' G'`. -/
theorem algorithm2_equivalent_key_recovery {F E σ : Type*} [Field F] [Fintype F]
    [Field E] [Algebra F E] {m k n : ℕ} {g u : Fin n → E} {a : Fin m → E}
    {S : Matrix (Fin k) (Fin k) E} {G G_pub : Matrix (Fin k) (Fin n) E}
    {T : Matrix (Fin n) (Fin n) F} {H : Matrix σ (Fin n) E}
    (hkey : IsLauTanKeyPair F g S G T u G_pub)
    (ha : IsBasisVector F a)
    (hH :
      (G_pub - partialCirculantMatrix k u * T.map (algebraMap F E)).generatedBy.IsParityCheckMatrix
        H) :
    ({X : Matrix (Fin m) (Fin n) F |
        X ∈ LinearMap.ker (subfieldExpandedGenMatrixMap k ha H) ∧ X ≠ 0}.ncard =
          Nat.card E - 1 ∧
      ∃ X ∈ LinearMap.ker (subfieldExpandedGenMatrixMap k ha H), X ≠ 0) ∧
    (∀ X : Matrix (Fin m) (Fin n) F,
      X ∈ LinearMap.ker (subfieldExpandedGenMatrixMap k ha H) → X ≠ 0 →
        let G' := FiniteField.mooreMatrix F E k a * X.map (algebraMap F E)
        IsStandardGeneratorMatrix F (RankMetric.gabidulinCode F g k) G' ∧
          IsGeneratingVector F k (RankMetric.gabidulinCode F g k)
            (a ᵥ* X.map (algebraMap F E)) ∧
          X.rank = n ∧
          (∃! S' : Matrix (Fin k) (Fin k) E,
            S' * G' = G_pub - partialCirculantMatrix k u * T.map (algebraMap F E)) ∧
          ∀ S' : Matrix (Fin k) (Fin k) E,
            S' * G' = G_pub - partialCirculantMatrix k u * T.map (algebraMap F E) →
              IsUnit S' ∧
                IsEquivalentKeyPair F (RankMetric.gabidulinCode F g k) S G S' G') := by
  let _ : Finite E := Finite.of_equiv _ ha.basis.equivFun.symm.toEquiv
  obtain ⟨hsub, hcode, _, _⟩ := algorithm2_step2_recover_SG_and_code hkey
  have hHC : TauCeti.LinearCode.IsParityCheckMatrix (RankMetric.gabidulinCode F g k) H :=
    hcode ▸ hH
  have hchar :=
    generatingVector_recovery_characterization F hkey.k_lt_n hkey.isGabidulinCode hHC ha
  rw [ker_subfieldExpandedGenMatrixMap]
  have hcard_nz :
      {X : Matrix (Fin m) (Fin n) F |
        X ∈ genMatrixRecoverySolutionSpace F k a H ∧ X ≠ 0}.ncard = Nat.card E - 1 :=
    hchar.2.2.1
  have hexists_X : ∃ X ∈ genMatrixRecoverySolutionSpace F k a H, X ≠ 0 := by
    have hgt : 1 < Nat.card E := Finite.one_lt_card
    have hne_zero :
        {X : Matrix (Fin m) (Fin n) F |
          X ∈ genMatrixRecoverySolutionSpace F k a H ∧ X ≠ 0}.ncard ≠ 0 := by
      rw [hcard_nz]
      omega
    obtain ⟨X, hX_mem, hX_ne⟩ := Set.nonempty_of_ncard_ne_zero hne_zero
    exact ⟨X, hX_mem, hX_ne⟩
  refine ⟨⟨hcard_nz, hexists_X⟩, fun X hX_mem hX_ne ↦ ?_⟩
  dsimp only
  have hG'_std :
      IsStandardGeneratorMatrix F (RankMetric.gabidulinCode F g k)
        (FiniteField.mooreMatrix F E k a * X.map (algebraMap F E)) :=
    (hchar.1 X hX_ne).mp hX_mem
  have hprops := hchar.2.1 X hX_mem hX_ne
  obtain ⟨huniq_S', hunit_S'⟩ := existsUnique_isUnit_mul_eq_of_isStandardGeneratorMatrix
    hkey.isGabidulinCode hkey.isGeneratorMatrix_mul hG'_std
  rw [hsub]
  refine ⟨hG'_std, hprops.2.1, hprops.2.2.2, huniq_S', fun S' hS'_eq ↦ ?_⟩
  have hS'_unit : IsUnit S' := hunit_S' S' hS'_eq
  exact ⟨hS'_unit, hS'_unit, hG'_std, hS'_eq⟩

/-- **Plaintext recovery from any nonzero solution of the equivalent-key linear system**: for any
parity-check matrix `H` of `(G_pub - Cir_k(u) * T).generatedBy`, any nonzero
`X ∈ LinearMap.ker (subfieldExpandedGenMatrixMap k ha H)`, `G' := Mr_k(a) * X.map (algebraMap F E)`,
and `S'` satisfying `S' * G' = G_pub - Cir_k(u) * T`, the recovered tuple `(S', G', T)` uniquely
decodes every Lau-Tan ciphertext within the error bound `2 * r ≤ n - k` and recovers the exact
plaintext `m_plain`. -/
theorem algorithm2_decrypts_valid_ciphertext {F E σ : Type*} [Field F] [Fintype F]
    [Field E] [Algebra F E] {m k' k n r : ℕ} {g u e₁ e₂ : Fin n → E} {a : Fin m → E}
    {S S' : Matrix (Fin k) (Fin k) E} {G G_pub : Matrix (Fin k) (Fin n) E}
    {T : Matrix (Fin n) (Fin n) F} {H : Matrix σ (Fin n) E} {X : Matrix (Fin m) (Fin n) F}
    (hkey : IsLauTanKeyPair F g S G T u G_pub)
    (ha : IsBasisVector F a)
    (hH :
      (G_pub - partialCirculantMatrix k u * T.map (algebraMap F E)).generatedBy.IsParityCheckMatrix
        H)
    (hX_mem : X ∈ LinearMap.ker (subfieldExpandedGenMatrixMap k ha H))
    (hX_ne : X ≠ 0)
    (hS' :
      S' * (FiniteField.mooreMatrix F E k a * X.map (algebraMap F E)) =
        G_pub - partialCirculantMatrix k u * T.map (algebraMap F E))
    (hr : 2 * r ≤ n - k)
    (he : RankMetric.rankWeight F E e₁ + RankMetric.rankWeight F E e₂ ≤ r)
    (hk : k' ≤ k) (m_plain : Fin k' → E) (m_s : Fin (k - k') → E) :
    let G' := FiniteField.mooreMatrix F E k a * X.map (algebraMap F E)
    let c₁ := lauTanEncryptC1 m_plain m_s u e₁
    let c₂ := lauTanEncryptC2 m_plain m_s G_pub e₂
    let c' := lauTanUnmask F c₁ c₂ T
    let w := (joinMessage m_plain m_s ᵥ* S') ᵥ* G'
    (w = (joinMessage m_plain m_s ᵥ* S) ᵥ* G ∧
      w ∈ RankMetric.gabidulinCode F g k ∧ RankMetric.vectorRankDist F E c' w ≤ r) ∧
      (∀ w' ∈ RankMetric.gabidulinCode F g k, RankMetric.vectorRankDist F E c' w' ≤ r → w' = w) ∧
      (∀ m'' : Fin k → E, m'' ᵥ* G' = w → m'' = joinMessage m_plain m_s ᵥ* S') ∧
      (∀ uS' : (Matrix (Fin k) (Fin k) E)ˣ, (uS' : Matrix (Fin k) (Fin k) E) = S' →
        ((joinMessage m_plain m_s ᵥ* S') ᵥ* (↑uS'⁻¹ : Matrix (Fin k) (Fin k) E) =
          joinMessage m_plain m_s ∧
        extractPlaintext hk
          ((joinMessage m_plain m_s ᵥ* S') ᵥ* (↑uS'⁻¹ : Matrix (Fin k) (Fin k) E)) =
            m_plain)) := by
  have heq :
      IsEquivalentKeyPair F (RankMetric.gabidulinCode F g k) S G S'
        (FiniteField.mooreMatrix F E k a * X.map (algebraMap F E)) :=
    ((algorithm2_equivalent_key_recovery hkey ha hH).2 X hX_mem hX_ne).2.2.2.2 S' hS' |>.2
  exact lauTan_equivalent_key_unique_recovery F hkey heq hr he hk m_plain m_s

/-- Specialization of `algorithm2_decrypts_valid_ciphertext` directly to `IsLauTanParameterSet`
and `IsValidEncryptionChoice`. -/
theorem algorithm2_decrypts_of_isValidEncryptionChoice {F E σ : Type*} [Field F] [Fintype F]
    [Field E] [Algebra F E] {m k' k n r : ℕ} {g u e₁ e₂ : Fin n → E} {a : Fin m → E}
    {m_plain : Fin k' → E} {m_s : Fin (k - k') → E}
    {S S' : Matrix (Fin k) (Fin k) E} {G G_pub : Matrix (Fin k) (Fin n) E}
    {T : Matrix (Fin n) (Fin n) F} {H : Matrix σ (Fin n) E} {X : Matrix (Fin m) (Fin n) F}
    (hparams : IsLauTanParameterSet (Module.finrank F E) n k k' r)
    (hkey : IsLauTanKeyPair F g S G T u G_pub)
    (ha : IsBasisVector F a)
    (hH :
      (G_pub - partialCirculantMatrix k u * T.map (algebraMap F E)).generatedBy.IsParityCheckMatrix
        H)
    (hX_mem : X ∈ LinearMap.ker (subfieldExpandedGenMatrixMap k ha H))
    (hX_ne : X ≠ 0)
    (hS' :
      S' * (FiniteField.mooreMatrix F E k a * X.map (algebraMap F E)) =
        G_pub - partialCirculantMatrix k u * T.map (algebraMap F E))
    (hchoice : IsValidEncryptionChoice F r m_plain m_s u e₁ e₂) :
    let G' := FiniteField.mooreMatrix F E k a * X.map (algebraMap F E)
    let c₁ := lauTanEncryptC1 m_plain m_s u e₁
    let c₂ := lauTanEncryptC2 m_plain m_s G_pub e₂
    let c' := lauTanUnmask F c₁ c₂ T
    let w := (joinMessage m_plain m_s ᵥ* S') ᵥ* G'
    (w = (joinMessage m_plain m_s ᵥ* S) ᵥ* G ∧
      w ∈ RankMetric.gabidulinCode F g k ∧ RankMetric.vectorRankDist F E c' w ≤ r) ∧
      (∀ w' ∈ RankMetric.gabidulinCode F g k, RankMetric.vectorRankDist F E c' w' ≤ r → w' = w) ∧
      (∀ m'' : Fin k → E, m'' ᵥ* G' = w → m'' = joinMessage m_plain m_s ᵥ* S') ∧
      (∃ uS' : (Matrix (Fin k) (Fin k) E)ˣ, (uS' : Matrix (Fin k) (Fin k) E) = S' ∧
        ((joinMessage m_plain m_s ᵥ* S') ᵥ* (↑uS'⁻¹ : Matrix (Fin k) (Fin k) E) =
          joinMessage m_plain m_s ∧
        extractPlaintext hparams.k'_le_k
          ((joinMessage m_plain m_s ᵥ* S') ᵥ* (↑uS'⁻¹ : Matrix (Fin k) (Fin k) E)) =
            m_plain)) := by
  have heq :
      IsEquivalentKeyPair F (RankMetric.gabidulinCode F g k) S G S'
        (FiniteField.mooreMatrix F E k a * X.map (algebraMap F E)) :=
    ((algorithm2_equivalent_key_recovery hkey ha hH).2 X hX_mem hX_ne).2.2.2.2 S' hS' |>.2
  exact lauTan_equivalent_key_of_isValidEncryptionChoice F hparams hkey heq hchoice

end Algorithm2EquivalentKey

/-! ### 3. Section 4.4: Frobenius-Free Normal-Basis Substitution for Algorithm 2 -/

section NormalBasisSubstitution

/-- Frobenius-free partial-circulant recovery map `X ↦ (Cir_k(a) * X.map (algebraMap F E)) * Hᵀ`
obtained by substituting `Cir_k(a)` for `Mr_k(a)`. -/
def circulantGenMatrixRecoveryMap (F : Type*) [Field F] {E σ : Type*}
    [Field E] [Algebra F E] {m n : ℕ} (k : ℕ) (a : Fin m → E) (H : Matrix σ (Fin n) E) :
    Matrix (Fin m) (Fin n) F →ₗ[F] Matrix (Fin k) σ E :=
  matrixSandwichLinearMap F (partialCirculantMatrix k a) Hᵀ

/-- Definitional unfolding of `circulantGenMatrixRecoveryMap`. -/
theorem circulantGenMatrixRecoveryMap_def (F : Type*) [Field F] {E σ : Type*}
    [Field E] [Algebra F E] {m n : ℕ} (k : ℕ) (a : Fin m → E) (H : Matrix σ (Fin n) E) :
    circulantGenMatrixRecoveryMap F k a H =
      matrixSandwichLinearMap F (partialCirculantMatrix k a) Hᵀ := by rfl

/-- Evaluation of `circulantGenMatrixRecoveryMap`. -/
@[simp]
theorem circulantGenMatrixRecoveryMap_apply (F : Type*) [Field F] {E σ : Type*}
    [Field E] [Algebra F E] {m n : ℕ} (k : ℕ) (a : Fin m → E) (H : Matrix σ (Fin n) E)
    (X : Matrix (Fin m) (Fin n) F) :
    circulantGenMatrixRecoveryMap F k a H X =
      partialCirculantMatrix k a * X.map (algebraMap F E) * Hᵀ := by
  rw [circulantGenMatrixRecoveryMap_def, matrixSandwichLinearMap_apply]

/-- Frobenius-free subfield-expanded recovery map built from `partialCirculantMatrix k a`. -/
noncomputable def subfieldExpandedCirculantGenMatrixMap {F E σ : Type*} [Field F]
    [Field E] [Algebra F E] {m n : ℕ} (k : ℕ) {a : Fin m → E}
    (ha : IsBasisVector F a) (H : Matrix σ (Fin n) E) :
    Matrix (Fin m) (Fin n) F →ₗ[F] (Fin k × σ × Fin m → F) :=
  subfieldExpandMatrixLinearMap ha (circulantGenMatrixRecoveryMap F k a H)

/-- Definitional unfolding of `subfieldExpandedCirculantGenMatrixMap`. -/
theorem subfieldExpandedCirculantGenMatrixMap_def {F E σ : Type*} [Field F]
    [Field E] [Algebra F E] {m n : ℕ} (k : ℕ) {a : Fin m → E}
    (ha : IsBasisVector F a) (H : Matrix σ (Fin n) E) :
    subfieldExpandedCirculantGenMatrixMap k ha H =
      subfieldExpandMatrixLinearMap ha (circulantGenMatrixRecoveryMap F k a H) := by rfl

/-- Coordinate evaluation of `subfieldExpandedCirculantGenMatrixMap`. -/
@[simp]
theorem subfieldExpandedCirculantGenMatrixMap_apply {F E σ : Type*} [Field F]
    [Field E] [Algebra F E] {m n : ℕ} (k : ℕ) {a : Fin m → E}
    (ha : IsBasisVector F a) (H : Matrix σ (Fin n) E) (X : Matrix (Fin m) (Fin n) F)
    (p : Fin k × σ × Fin m) :
    subfieldExpandedCirculantGenMatrixMap k ha H X p =
      ha.basis.repr ((partialCirculantMatrix k a * X.map (algebraMap F E) * Hᵀ) p.1 p.2.1)
        p.2.2 := by
  rw [subfieldExpandedCirculantGenMatrixMap_def, subfieldExpandMatrixLinearMap_apply,
    circulantGenMatrixRecoveryMap_apply]

/-- When `a : Fin m → E` is a normal basis vector of `E / F`, replacing `Mr_k(a)` by `Cir_k(a)`
produces the exact same `genMatrixRecoveryMap`. -/
theorem circulantGenMatrixRecoveryMap_eq_genMatrixRecoveryMap {F E σ : Type*} [Field F]
    [Fintype F] [Field E] [Algebra F E] {m n : ℕ}
    {a : Fin m → E} (ha : IsNormalBasisVector F a) (k : ℕ)
    (H : Matrix σ (Fin n) E) :
    circulantGenMatrixRecoveryMap F k a H = genMatrixRecoveryMap F k a H := by
  let _ : Finite E := Finite.of_equiv _ ha.isBasisVector.basis.equivFun.symm.toEquiv
  have hm : m = Module.finrank F E := ha.isBasisVector.finrank_eq.symm
  subst hm
  rw [circulantGenMatrixRecoveryMap_def, genMatrixRecoveryMap_def,
    ha.partialCirculantMatrix_eq_mooreMatrix k]

/-- When `a : Fin m → E` is a normal basis vector of `E / F`, replacing `Mr_k(a)` by `Cir_k(a)`
produces the exact same subfield-expanded linear map. -/
theorem subfieldExpandedCirculantGenMatrixMap_eq_subfieldExpandedGenMatrixMap
    {F E σ : Type*} [Field F] [Fintype F] [Field E] [Algebra F E] {m n : ℕ}
    {a : Fin m → E} (ha : IsNormalBasisVector F a) (k : ℕ)
    (H : Matrix σ (Fin n) E) :
    subfieldExpandedCirculantGenMatrixMap k ha.isBasisVector H =
      subfieldExpandedGenMatrixMap k ha.isBasisVector H := by
  rw [subfieldExpandedCirculantGenMatrixMap_def, subfieldExpandedGenMatrixMap_def,
    circulantGenMatrixRecoveryMap_eq_genMatrixRecoveryMap ha k H]

/-- Kernel equality for the Frobenius-free normal-basis circulant recovery system. -/
theorem ker_subfieldExpandedCirculantGenMatrixMap
    {F E σ : Type*} [Field F] [Fintype F] [Field E] [Algebra F E] {m n : ℕ}
    {a : Fin m → E} (ha : IsNormalBasisVector F a) (k : ℕ)
    (H : Matrix σ (Fin n) E) :
    LinearMap.ker (subfieldExpandedCirculantGenMatrixMap k ha.isBasisVector H) =
      genMatrixRecoverySolutionSpace F k a H := by
  rw [subfieldExpandedCirculantGenMatrixMap_eq_subfieldExpandedGenMatrixMap ha k H,
    ker_subfieldExpandedGenMatrixMap]

/-- **Frobenius-free normal-basis equivalent-key recovery**: when `a : Fin m → E` is a normal
basis vector of `E / F`, solving the circulant subfield-expanded system
`subfieldExpandedCirculantGenMatrixMap k ha.isBasisVector H` for any nonzero `X` and forming
`G' := partialCirculantMatrix k a * X.map (algebraMap F E)` yields a standard generator matrix of
`gabidulinCode F g k` and a unique invertible `S'` with `S' * G' = G_pub - Cir_k(u) * T` forming
an equivalent key pair. -/
theorem algorithm2_normalBasis_equivalent_key_recovery {F E σ : Type*} [Field F] [Fintype F]
    [Field E] [Algebra F E] {m k n : ℕ} {g u : Fin n → E}
    {a : Fin m → E} {S : Matrix (Fin k) (Fin k) E}
    {G G_pub : Matrix (Fin k) (Fin n) E} {T : Matrix (Fin n) (Fin n) F}
    {H : Matrix σ (Fin n) E}
    (hkey : IsLauTanKeyPair F g S G T u G_pub)
    (ha : IsNormalBasisVector F a)
    (hH :
      (G_pub - partialCirculantMatrix k u * T.map (algebraMap F E)).generatedBy.IsParityCheckMatrix
        H) :
    (∃ X ∈ LinearMap.ker (subfieldExpandedCirculantGenMatrixMap k ha.isBasisVector H), X ≠ 0) ∧
    (∀ X : Matrix (Fin m) (Fin n) F,
      X ∈ LinearMap.ker (subfieldExpandedCirculantGenMatrixMap k ha.isBasisVector H) → X ≠ 0 →
        let G' := partialCirculantMatrix k a * X.map (algebraMap F E)
        IsStandardGeneratorMatrix F (RankMetric.gabidulinCode F g k) G' ∧
          (∃! S' : Matrix (Fin k) (Fin k) E,
            S' * G' = G_pub - partialCirculantMatrix k u * T.map (algebraMap F E)) ∧
          ∀ S' : Matrix (Fin k) (Fin k) E,
            S' * G' = G_pub - partialCirculantMatrix k u * T.map (algebraMap F E) →
              IsEquivalentKeyPair F (RankMetric.gabidulinCode F g k) S G S' G') := by
  let _ : Finite E := Finite.of_equiv _ ha.isBasisVector.basis.equivFun.symm.toEquiv
  have hrec := algorithm2_equivalent_key_recovery hkey ha.isBasisVector hH
  rw [subfieldExpandedCirculantGenMatrixMap_eq_subfieldExpandedGenMatrixMap ha k H]
  refine ⟨hrec.1.2, fun X hX_mem hX_ne ↦ ?_⟩
  dsimp only
  have hm : m = Module.finrank F E := ha.isBasisVector.finrank_eq.symm
  subst hm
  rw [ha.partialCirculantMatrix_eq_mooreMatrix k]
  have hX := hrec.2 X hX_mem hX_ne
  dsimp only at hX
  exact ⟨hX.1, hX.2.2.2.1, fun S' hS' ↦ (hX.2.2.2.2 S' hS').2⟩

end NormalBasisSubstitution

/-! ### 4. Section 4.3 Boundary Counterexample at `k = n = 2` -/

section BoundaryCounterexampleSection43

/-- At the boundary `k = n = 2` (permitted by Definition 2's range `1 ≤ k ≤ n ≤ m`, though
excluded by the Section 3 Lau-Tan regime `k < n`), there exist a quadratic extension `E / ZMod 2`,
a normal basis vector `a : Fin 2 → E`, the `[2, 2]` Gabidulin code `C = gabidulinCode (ZMod 2) a 2`,
and a `0 × 2` parity-check matrix `H : Matrix (Fin 0) (Fin 2) E` of `C` such that for the
standalone Section 4.3 generating-vector recovery system `(Mr_2(a) X) Hᵀ = 0` (`main.tex`,
line 324):
1. there exists a nonzero solution `X : Matrix (Fin 2) (Fin 2) (ZMod 2)` in
   `LinearMap.ker (subfieldExpandedGenMatrixMap 2 ha.isBasisVector H)` (equivalently
   `genMatrixRecoverySolutionSpace (ZMod 2) 2 a H`) whose matrix `Mr_2(a) * X` has top row
   not forming a generating vector of `C` and is not a standard generator matrix of `C`;
2. the number of nonzero solutions of `subfieldExpandedGenMatrixMap 2 ha.isBasisVector H`
   (equivalently `genMatrixRecoverySolutionSpace (ZMod 2) 2 a H`) equals `15` and strictly exceeds
   `Nat.card E - 1 = 3`. -/
theorem errata_section43_k_eq_n_counterexample :
    ∃ (E : Type) (_ : Field E) (_ : Fintype E) (_ : Algebra (ZMod 2) E)
      (a : Fin 2 → E) (C : TauCeti.LinearCode E (Fin 2)) (H : Matrix (Fin 0) (Fin 2) E)
      (ha : IsNormalBasisVector (ZMod 2) a),
      Module.finrank (ZMod 2) E = 2 ∧
      RankMetric.IsGabidulinCode (ZMod 2) 2 C ∧
      C.IsParityCheckMatrix H ∧
      (∃ X : Matrix (Fin 2) (Fin 2) (ZMod 2),
        X ≠ 0 ∧
        X ∈ LinearMap.ker (subfieldExpandedGenMatrixMap 2 ha.isBasisVector H) ∧
        X ∈ genMatrixRecoverySolutionSpace (ZMod 2) 2 a H ∧
        ¬ IsGeneratingVector (ZMod 2) 2 C
            ((FiniteField.mooreMatrix (ZMod 2) E 2 a * X.map (algebraMap (ZMod 2) E)).row
              ⟨0, by omega⟩) ∧
        ¬ IsStandardGeneratorMatrix (ZMod 2) C
            (FiniteField.mooreMatrix (ZMod 2) E 2 a * X.map (algebraMap (ZMod 2) E))) ∧
      Nat.card E - 1 <
        {Y : Matrix (Fin 2) (Fin 2) (ZMod 2) |
          Y ∈ LinearMap.ker (subfieldExpandedGenMatrixMap 2 ha.isBasisVector H) ∧ Y ≠ 0}.ncard ∧
      {Y : Matrix (Fin 2) (Fin 2) (ZMod 2) |
          Y ∈ LinearMap.ker (subfieldExpandedGenMatrixMap 2 ha.isBasisVector H) ∧ Y ≠ 0}.ncard =
        15 := by
  classical
  obtain ⟨E, hField, hFin, hAlg, a, C, hfin, ha, hC_gab, _, _, _, _, _⟩ :=
    errata_k_eq_n_counterexamples
  let _ : Field E := hField
  let _ : Fintype E := hFin
  let _ : Algebra (ZMod 2) E := hAlg
  let H : Matrix (Fin 0) (Fin 2) E := Matrix.of fun i _ ↦ Fin.elim0 i
  have hC_top : C = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [hC_gab.finrank_eq (ZMod 2), Module.finrank_fin_fun]
  have hH_pc : C.IsParityCheckMatrix H := by
    rw [TauCeti.LinearCode.isParityCheckMatrix_def, hC_top]
    ext v
    simp only [Matrix.mem_checkedBy_iff, Submodule.mem_top, iff_true]
    ext i
    exact Fin.elim0 i
  have hsol_all :
      ∀ Y : Matrix (Fin 2) (Fin 2) (ZMod 2),
        Y ∈ genMatrixRecoverySolutionSpace (ZMod 2) 2 a H := fun Y ↦ by
    rw [mem_genMatrixRecoverySolutionSpace_iff]
    ext i j
    exact Fin.elim0 j
  let X : Matrix (Fin 2) (Fin 2) (ZMod 2) := Matrix.of ![![1, 0], ![0, 0]]
  have hX_ne : X ≠ 0 := fun h0 ↦ by
    have h00 := congr_fun (congr_fun h0 0) 0
    simp [X] at h00
  have hX_mem : X ∈ genMatrixRecoverySolutionSpace (ZMod 2) 2 a H := hsol_all X
  have hX_ker : X ∈ LinearMap.ker (subfieldExpandedGenMatrixMap 2 ha.isBasisVector H) := by
    rwa [ker_subfieldExpandedGenMatrixMap]
  have hrow_one :
      ((FiniteField.mooreMatrix (ZMod 2) E 2 a * X.map (algebraMap (ZMod 2) E)).row ⟨0, by omega⟩)
        1 = 0 := by
    rw [mooreMatrix_mul_map_row_zero (ZMod 2) (by omega) a X]
    simp [X, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  have hnot_gen :
      ¬ IsGeneratingVector (ZMod 2) 2 C
        ((FiniteField.mooreMatrix (ZMod 2) E 2 a * X.map (algebraMap (ZMod 2) E)).row
          ⟨0, by omega⟩) := by
    intro hgen
    exact RankMetric.apply_ne_zero_of_rankWeight_eq (ZMod 2) hgen.rankWeight_eq 1 hrow_one
  have hnot_std :
      ¬ IsStandardGeneratorMatrix (ZMod 2) C
        (FiniteField.mooreMatrix (ZMod 2) E 2 a * X.map (algebraMap (ZMod 2) E)) := by
    rintro ⟨b, hb, hM_eq⟩
    apply hnot_gen
    have hrow_eq :
        (FiniteField.mooreMatrix (ZMod 2) E 2 a * X.map (algebraMap (ZMod 2) E)).row
          ⟨0, by omega⟩ = b := by
      rw [hM_eq]
      ext j
      simp
    rwa [hrow_eq]
  have hset_eq :
      {Y : Matrix (Fin 2) (Fin 2) (ZMod 2) |
          Y ∈ LinearMap.ker (subfieldExpandedGenMatrixMap 2 ha.isBasisVector H) ∧ Y ≠ 0} =
        ({0} : Set (Matrix (Fin 2) (Fin 2) (ZMod 2)))ᶜ := by
    ext Y
    rw [Set.mem_ofPred_eq, ker_subfieldExpandedGenMatrixMap, Set.mem_compl_iff,
      Set.mem_singleton_iff]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨hsol_all Y, h⟩⟩
  have hcard_15 :
      {Y : Matrix (Fin 2) (Fin 2) (ZMod 2) |
          Y ∈ LinearMap.ker (subfieldExpandedGenMatrixMap 2 ha.isBasisVector H) ∧ Y ≠ 0}.ncard =
        15 := by
    have hcard_mat : Nat.card (Matrix (Fin 2) (Fin 2) (ZMod 2)) = 16 := by
      rw [Module.natCard_eq_pow_finrank (K := ZMod 2) (V := Matrix (Fin 2) (Fin 2) (ZMod 2)),
        finrank_matrix_fin (ZMod 2) 2 2, Nat.card_eq_fintype_card, ZMod.card]
      rfl
    rw [hset_eq, Set.ncard_compl, Set.ncard_singleton, hcard_mat]
  have hcard_E : Nat.card E = 4 := by
    have _ : Module.Finite (ZMod 2) E := Module.Finite.of_finite
    rw [Module.natCard_eq_pow_finrank (K := ZMod 2) (V := E), hfin, Nat.card_eq_fintype_card,
      ZMod.card]
    rfl
  refine ⟨E, hField, hFin, hAlg, a, C, H, ha, hfin, hC_gab, hH_pc,
    ⟨X, hX_ne, hX_ker, hX_mem, hnot_gen, hnot_std⟩, ?_, hcard_15⟩
  omega

end BoundaryCounterexampleSection43

end Papers.arxiv_2112_15466
