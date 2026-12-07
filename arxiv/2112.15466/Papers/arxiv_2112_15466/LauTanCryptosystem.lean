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

public import Mathlib.Data.Rat.Floor
public import Papers.arxiv_2112_15466.NormalBasisCirculant

import TauCeti.InformationTheory.Coding.RowOperations

/-!
# The Lau-Tan Public-Key Cryptosystem Based on Gabidulin Codes

This module formalizes Section 3 ("Lau-Tan cryptosystem") of Wenshuo Guo and Fang-Wei Fu,
*Polynomial-Time Key Recovery Attack on the Lau-Tan Cryptosystem Based on Gabidulin Codes*
(`arXiv:2112.15466v2`), together with the equivalent-private-key decryption framework referenced in
Section 4, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2112_15466.IsLauTanParameterSet`: positive integer parameters
  $m > n > k > k' \ge 1$ and $r \ge 1$ satisfying $k' = \lfloor k / 2 \rfloor$ and
  $r \le \lfloor (n - k) / 2 \rfloor$.
* `Papers.arxiv_2112_15466.joinMessage`, `Papers.arxiv_2112_15466.extractPlaintext`:
  concatenating $(\bm{m}, \bm{m}_s) \in E^{k'} \times E^{k - k'}$ into $E^k$ and recovering
  $\bm{m}$ from the first $k'$ coordinates.
* `Papers.arxiv_2112_15466.lauTanPublicKeyMatrix`, `Papers.arxiv_2112_15466.IsLauTanKeyPair`:
  public generator matrix $G_{\mathrm{pub}} = S G + \mathrm{Cir}_k(\bm{u}) T$ and key-generation
  validity predicate.
* `Papers.arxiv_2112_15466.lauTanEncryptC1`, `Papers.arxiv_2112_15466.lauTanEncryptC2`,
  `Papers.arxiv_2112_15466.lauTanEncrypt`, `Papers.arxiv_2112_15466.IsValidEncryptionChoice`:
  encryption map and randomness rank constraints.
* `Papers.arxiv_2112_15466.lauTanUnmask`,
  `Papers.arxiv_2112_15466.lauTan_decryption_unique_recovery`,
  `Papers.arxiv_2112_15466.IsEquivalentKeyPair`,
  `Papers.arxiv_2112_15466.lauTan_equivalent_key_unique_recovery`: unmasking, error rank bound,
  and unique bounded-distance plaintext recovery under both the original private key $(S, G, T)$
  and any equivalent key $(S', G', T)$ satisfying $S' G' = S G$.

## Source correspondence

* `main.tex` (`arXiv:2112.15466v2`, Section 3 `\label{section3}`,
  lines 192–201; Section 4, lines 204, 332).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2112_15466

open scoped BigOperators Matrix

/-! ### 1. Lau-Tan Parameter Regime -/

section Parameters

/-- The Lau-Tan parameter regime: positive integers $m > n > k > k' \ge 1$ and $r \ge 1$ with
$k' = \lfloor k / 2 \rfloor$ and $r \le \lfloor (n - k) / 2 \rfloor$. -/
@[expose] def IsLauTanParameterSet (m n k k' r : ℕ) : Prop :=
  1 ≤ k' ∧ k' < k ∧ k < n ∧ n < m ∧ k' = k / 2 ∧ 1 ≤ r ∧ r ≤ (n - k) / 2

/-- Definitional unfolding of `IsLauTanParameterSet`. -/
theorem isLauTanParameterSet_def (m n k k' r : ℕ) :
    IsLauTanParameterSet m n k k' r ↔
      1 ≤ k' ∧ k' < k ∧ k < n ∧ n < m ∧ k' = k / 2 ∧ 1 ≤ r ∧ r ≤ (n - k) / 2 :=
  Iff.rfl

/-- Characterization of `IsLauTanParameterSet`. -/
@[simp, grind =]
theorem isLauTanParameterSet_iff {m n k k' r : ℕ} :
    IsLauTanParameterSet m n k k' r ↔
      1 ≤ k' ∧ k' < k ∧ k < n ∧ n < m ∧ k' = k / 2 ∧ 1 ≤ r ∧ r ≤ (n - k) / 2 :=
  Iff.rfl

/-- In a valid Lau-Tan parameter set, `1 ≤ r`. -/
theorem IsLauTanParameterSet.r_pos {m n k k' r : ℕ}
    (h : IsLauTanParameterSet m n k k' r) :
    1 ≤ r :=
  h.2.2.2.2.2.1

/-- In a valid Lau-Tan parameter set, `2 * r ≤ n - k`. -/
theorem IsLauTanParameterSet.two_mul_r_le {m n k k' r : ℕ}
    (h : IsLauTanParameterSet m n k k' r) :
    2 * r ≤ n - k := by
  rcases h with ⟨_, _, _, _, _, _, hr⟩
  omega

/-- In a valid Lau-Tan parameter set, `1 ≤ k`. -/
theorem IsLauTanParameterSet.k_pos {m n k k' r : ℕ}
    (h : IsLauTanParameterSet m n k k' r) :
    1 ≤ k := by
  rcases h with ⟨hk', hlt, _⟩
  omega

/-- In a valid Lau-Tan parameter set, `k' ≤ k`. -/
theorem IsLauTanParameterSet.k'_le_k {m n k k' r : ℕ}
    (h : IsLauTanParameterSet m n k k' r) :
    k' ≤ k :=
  h.2.1.le

/-- In a valid Lau-Tan parameter set, `k < n`. -/
theorem IsLauTanParameterSet.k_lt_n {m n k k' r : ℕ}
    (h : IsLauTanParameterSet m n k k' r) :
    k < n :=
  h.2.2.1

/-- In a valid Lau-Tan parameter set, `n < m`. -/
theorem IsLauTanParameterSet.n_lt_m {m n k k' r : ℕ}
    (h : IsLauTanParameterSet m n k k' r) :
    n < m :=
  h.2.2.2.1

end Parameters

/-! ### 2. Plaintext Concatenation and Extraction -/

section Plaintext

/-- Concatenates a plaintext vector `m_plain : Fin k' → E` and a random padding vector
`m_s : Fin (k - k') → E` into `(m_plain, m_s) : Fin k → E`. -/
@[expose] def joinMessage {E : Type*} {k' k : ℕ} (m_plain : Fin k' → E)
    (m_s : Fin (k - k') → E) : Fin k → E :=
  fun i ↦ if h : (i : ℕ) < k' then m_plain ⟨i, h⟩ else m_s ⟨(i : ℕ) - k', by omega⟩

/-- Definitional unfolding of `joinMessage`. -/
theorem joinMessage_def {E : Type*} {k' k : ℕ} (m_plain : Fin k' → E) (m_s : Fin (k - k') → E) :
    joinMessage m_plain m_s =
      fun i : Fin k ↦ if h : (i : ℕ) < k' then m_plain ⟨i, h⟩ else m_s ⟨(i : ℕ) - k', by omega⟩ :=
  rfl

/-- Evaluating `joinMessage m_plain m_s` at an index `i < k'` yields `m_plain i`. -/
@[simp]
theorem joinMessage_apply_lt {E : Type*} {k' k : ℕ} (m_plain : Fin k' → E)
    (m_s : Fin (k - k') → E) {i : Fin k} (hi : (i : ℕ) < k') :
    joinMessage m_plain m_s i = m_plain ⟨i, hi⟩ := by
  simp [joinMessage_def, hi]

/-- Evaluating `joinMessage m_plain m_s` at an index `k' ≤ i` yields `m_s (i - k')`. -/
@[simp]
theorem joinMessage_apply_ge {E : Type*} {k' k : ℕ} (m_plain : Fin k' → E)
    (m_s : Fin (k - k') → E) {i : Fin k} (hi : k' ≤ (i : ℕ)) :
    joinMessage m_plain m_s i = m_s ⟨(i : ℕ) - k', by omega⟩ := by
  have hnot : ¬ (i : ℕ) < k' := Nat.not_lt.mpr hi
  simp [joinMessage_def, hnot]

/-- Extracts the first `k'` plaintext coordinates from a length-`k` vector `v : Fin k → E`. -/
@[expose] def extractPlaintext {E : Type*} {k' k : ℕ} (hk : k' ≤ k) (v : Fin k → E) :
    Fin k' → E :=
  fun i ↦ v ⟨i, i.2.trans_le hk⟩

/-- Definitional unfolding of `extractPlaintext`. -/
theorem extractPlaintext_def {E : Type*} {k' k : ℕ} (hk : k' ≤ k) (v : Fin k → E) :
    extractPlaintext hk v = fun i : Fin k' ↦ v ⟨i, i.2.trans_le hk⟩ :=
  rfl

/-- Coordinate evaluation of `extractPlaintext`. -/
@[simp, grind =]
theorem extractPlaintext_apply {E : Type*} {k' k : ℕ} (hk : k' ≤ k) (v : Fin k → E)
    (i : Fin k') :
    extractPlaintext hk v i = v ⟨i, i.2.trans_le hk⟩ :=
  rfl

/-- Extracting the first `k'` coordinates from `joinMessage m_plain m_s` recovers `m_plain`. -/
@[simp]
theorem extractPlaintext_joinMessage {E : Type*} {k' k : ℕ} (hk : k' ≤ k)
    (m_plain : Fin k' → E) (m_s : Fin (k - k') → E) :
    extractPlaintext hk (joinMessage m_plain m_s) = m_plain := by
  ext i
  simp [i.isLt]

end Plaintext

/-! ### 3. Key Generation -/

section KeyGeneration

/-- The Lau-Tan public generator matrix
$G_{\mathrm{pub}} = S G + \mathrm{Cir}_k(\bm{u}) T \in \mathcal{M}_{k, n}(E)$. -/
@[expose] def lauTanPublicKeyMatrix (F : Type*) [Field F] {E : Type*} [Field E] [Algebra F E]
    {k n : ℕ} (S : Matrix (Fin k) (Fin k) E) (G : Matrix (Fin k) (Fin n) E) (u : Fin n → E)
    (T : Matrix (Fin n) (Fin n) F) : Matrix (Fin k) (Fin n) E :=
  S * G + partialCirculantMatrix k u * T.map (algebraMap F E)

/-- Definitional unfolding of `lauTanPublicKeyMatrix`. -/
theorem lauTanPublicKeyMatrix_def (F : Type*) [Field F] {E : Type*} [Field E] [Algebra F E]
    {k n : ℕ} (S : Matrix (Fin k) (Fin k) E) (G : Matrix (Fin k) (Fin n) E) (u : Fin n → E)
    (T : Matrix (Fin n) (Fin n) F) :
    lauTanPublicKeyMatrix F S G u T =
      S * G + partialCirculantMatrix k u * T.map (algebraMap F E) :=
  rfl

/-- Subtracting the circulant mask $\mathrm{Cir}_k(\bm{u}) T$ from `lauTanPublicKeyMatrix`
recovers $S G$. -/
@[simp]
theorem lauTanPublicKeyMatrix_sub_partialCirculant_mul (F : Type*) [Field F] {E : Type*} [Field E]
    [Algebra F E] {k n : ℕ} (S : Matrix (Fin k) (Fin k) E) (G : Matrix (Fin k) (Fin n) E)
    (u : Fin n → E) (T : Matrix (Fin n) (Fin n) F) :
    lauTanPublicKeyMatrix F S G u T - partialCirculantMatrix k u * T.map (algebraMap F E) =
      S * G :=
  add_sub_cancel_right _ _

/-- Left multiplication by an invertible matrix `S` preserves row linear independence. -/
theorem linearIndependent_row_mul_of_isUnit {E ι : Type*} [Field E] {k : ℕ}
    {S : Matrix (Fin k) (Fin k) E} (hS : IsUnit S) {G : Matrix (Fin k) ι E}
    (hG : LinearIndependent E G.row) :
    LinearIndependent E (S * G).row := by
  classical
  obtain ⟨uS, rfl⟩ := hS
  rw [← Matrix.vecMul_injective_iff] at hG ⊢
  intro v₁ v₂ hv
  have h1 : (v₁ ᵥ* (uS : Matrix (Fin k) (Fin k) E)) ᵥ* G =
      (v₂ ᵥ* (uS : Matrix (Fin k) (Fin k) E)) ᵥ* G := by
    simpa [Matrix.vecMul_vecMul] using hv
  have h2 := hG h1
  have h3 := congrArg (fun w : Fin k → E ↦ w ᵥ* (↑uS⁻¹ : Matrix (Fin k) (Fin k) E)) h2
  simpa [Matrix.vecMul_vecMul] using h3

variable (F : Type*) [Field F] [Fintype F]

/-- Validity predicate for a Lau-Tan private/public key tuple `(g, S, G, T, u, G_pub)` over the
field extension `E / F`:
`1 ≤ k < n`, `g` has rank weight `n`, `G = Mr_k(g)`, `S ∈ GL_k(E)`, `T ∈ GL_n(F)`, `u` has rank
weight `n`, and `G_pub = S G + Cir_k(u) T`. -/
@[expose] def IsLauTanKeyPair {E : Type*} [Field E] [Algebra F E] {k n : ℕ}
    (g : Fin n → E) (S : Matrix (Fin k) (Fin k) E) (G : Matrix (Fin k) (Fin n) E)
    (T : Matrix (Fin n) (Fin n) F) (u : Fin n → E) (G_pub : Matrix (Fin k) (Fin n) E) : Prop :=
  1 ≤ k ∧ k < n ∧ RankMetric.rankWeight F E g = n ∧ G = FiniteField.mooreMatrix F E k g ∧
    IsUnit S ∧ IsUnit T ∧ RankMetric.rankWeight F E u = n ∧
    G_pub = lauTanPublicKeyMatrix F S G u T

/-- Definitional unfolding of `IsLauTanKeyPair`. -/
theorem isLauTanKeyPair_def {E : Type*} [Field E] [Algebra F E] {k n : ℕ}
    (g : Fin n → E) (S : Matrix (Fin k) (Fin k) E) (G : Matrix (Fin k) (Fin n) E)
    (T : Matrix (Fin n) (Fin n) F) (u : Fin n → E) (G_pub : Matrix (Fin k) (Fin n) E) :
    IsLauTanKeyPair F g S G T u G_pub ↔
      1 ≤ k ∧ k < n ∧ RankMetric.rankWeight F E g = n ∧ G = FiniteField.mooreMatrix F E k g ∧
        IsUnit S ∧ IsUnit T ∧ RankMetric.rankWeight F E u = n ∧
        G_pub = lauTanPublicKeyMatrix F S G u T :=
  Iff.rfl

/-- Characterization of `IsLauTanKeyPair`. -/
@[simp, grind =]
theorem isLauTanKeyPair_iff {E : Type*} [Field E] [Algebra F E] {k n : ℕ}
    {g : Fin n → E} {S : Matrix (Fin k) (Fin k) E} {G : Matrix (Fin k) (Fin n) E}
    {T : Matrix (Fin n) (Fin n) F} {u : Fin n → E} {G_pub : Matrix (Fin k) (Fin n) E} :
    IsLauTanKeyPair F g S G T u G_pub ↔
      1 ≤ k ∧ k < n ∧ RankMetric.rankWeight F E g = n ∧ G = FiniteField.mooreMatrix F E k g ∧
        IsUnit S ∧ IsUnit T ∧ RankMetric.rankWeight F E u = n ∧
        G_pub = lauTanPublicKeyMatrix F S G u T :=
  Iff.rfl

variable {F}

/-- In a valid Lau-Tan key pair, `1 ≤ k`. -/
theorem IsLauTanKeyPair.k_pos {E : Type*} [Field E] [Algebra F E] {k n : ℕ}
    {g : Fin n → E} {S : Matrix (Fin k) (Fin k) E} {G : Matrix (Fin k) (Fin n) E}
    {T : Matrix (Fin n) (Fin n) F} {u : Fin n → E} {G_pub : Matrix (Fin k) (Fin n) E}
    (h : IsLauTanKeyPair F g S G T u G_pub) : 1 ≤ k :=
  h.1

/-- In a valid Lau-Tan key pair, `k < n`. -/
theorem IsLauTanKeyPair.k_lt_n {E : Type*} [Field E] [Algebra F E] {k n : ℕ}
    {g : Fin n → E} {S : Matrix (Fin k) (Fin k) E} {G : Matrix (Fin k) (Fin n) E}
    {T : Matrix (Fin n) (Fin n) F} {u : Fin n → E} {G_pub : Matrix (Fin k) (Fin n) E}
    (h : IsLauTanKeyPair F g S G T u G_pub) : k < n :=
  h.2.1

/-- In a valid Lau-Tan key pair, `k ≤ n`. -/
theorem IsLauTanKeyPair.k_le_n {E : Type*} [Field E] [Algebra F E] {k n : ℕ}
    {g : Fin n → E} {S : Matrix (Fin k) (Fin k) E} {G : Matrix (Fin k) (Fin n) E}
    {T : Matrix (Fin n) (Fin n) F} {u : Fin n → E} {G_pub : Matrix (Fin k) (Fin n) E}
    (h : IsLauTanKeyPair F g S G T u G_pub) : k ≤ n :=
  h.k_lt_n.le

/-- In a valid Lau-Tan key pair, `rankWeight F E g = n`. -/
theorem IsLauTanKeyPair.rankWeight_g {E : Type*} [Field E] [Algebra F E] {k n : ℕ}
    {g : Fin n → E} {S : Matrix (Fin k) (Fin k) E} {G : Matrix (Fin k) (Fin n) E}
    {T : Matrix (Fin n) (Fin n) F} {u : Fin n → E} {G_pub : Matrix (Fin k) (Fin n) E}
    (h : IsLauTanKeyPair F g S G T u G_pub) : RankMetric.rankWeight F E g = n :=
  h.2.2.1

/-- In a valid Lau-Tan key pair, `G = FiniteField.mooreMatrix F E k g`. -/
theorem IsLauTanKeyPair.G_eq {E : Type*} [Field E] [Algebra F E] {k n : ℕ}
    {g : Fin n → E} {S : Matrix (Fin k) (Fin k) E} {G : Matrix (Fin k) (Fin n) E}
    {T : Matrix (Fin n) (Fin n) F} {u : Fin n → E} {G_pub : Matrix (Fin k) (Fin n) E}
    (h : IsLauTanKeyPair F g S G T u G_pub) : G = FiniteField.mooreMatrix F E k g :=
  h.2.2.2.1

/-- In a valid Lau-Tan key pair, `S` is invertible. -/
theorem IsLauTanKeyPair.isUnit_S {E : Type*} [Field E] [Algebra F E] {k n : ℕ}
    {g : Fin n → E} {S : Matrix (Fin k) (Fin k) E} {G : Matrix (Fin k) (Fin n) E}
    {T : Matrix (Fin n) (Fin n) F} {u : Fin n → E} {G_pub : Matrix (Fin k) (Fin n) E}
    (h : IsLauTanKeyPair F g S G T u G_pub) : IsUnit S :=
  h.2.2.2.2.1

/-- In a valid Lau-Tan key pair, `T` is invertible. -/
theorem IsLauTanKeyPair.isUnit_T {E : Type*} [Field E] [Algebra F E] {k n : ℕ}
    {g : Fin n → E} {S : Matrix (Fin k) (Fin k) E} {G : Matrix (Fin k) (Fin n) E}
    {T : Matrix (Fin n) (Fin n) F} {u : Fin n → E} {G_pub : Matrix (Fin k) (Fin n) E}
    (h : IsLauTanKeyPair F g S G T u G_pub) : IsUnit T :=
  h.2.2.2.2.2.1

/-- In a valid Lau-Tan key pair, `rankWeight F E u = n`. -/
theorem IsLauTanKeyPair.rankWeight_u {E : Type*} [Field E] [Algebra F E] {k n : ℕ}
    {g : Fin n → E} {S : Matrix (Fin k) (Fin k) E} {G : Matrix (Fin k) (Fin n) E}
    {T : Matrix (Fin n) (Fin n) F} {u : Fin n → E} {G_pub : Matrix (Fin k) (Fin n) E}
    (h : IsLauTanKeyPair F g S G T u G_pub) : RankMetric.rankWeight F E u = n :=
  h.2.2.2.2.2.2.1

/-- In a valid Lau-Tan key pair, `G_pub = lauTanPublicKeyMatrix F S G u T`. -/
theorem IsLauTanKeyPair.G_pub_eq {E : Type*} [Field E] [Algebra F E] {k n : ℕ}
    {g : Fin n → E} {S : Matrix (Fin k) (Fin k) E} {G : Matrix (Fin k) (Fin n) E}
    {T : Matrix (Fin n) (Fin n) F} {u : Fin n → E} {G_pub : Matrix (Fin k) (Fin n) E}
    (h : IsLauTanKeyPair F g S G T u G_pub) : G_pub = lauTanPublicKeyMatrix F S G u T :=
  h.2.2.2.2.2.2.2

/-- In a valid Lau-Tan key pair, `g` is a generating vector of `gabidulinCode F g k`. -/
theorem IsLauTanKeyPair.isGeneratingVector {E : Type*} [Field E] [Algebra F E] {k n : ℕ}
    {g : Fin n → E} {S : Matrix (Fin k) (Fin k) E} {G : Matrix (Fin k) (Fin n) E}
    {T : Matrix (Fin n) (Fin n) F} {u : Fin n → E} {G_pub : Matrix (Fin k) (Fin n) E}
    (h : IsLauTanKeyPair F g S G T u G_pub) :
    IsGeneratingVector F k (RankMetric.gabidulinCode F g k) g :=
  ⟨by simpa using h.rankWeight_g, rfl⟩

/-- The underlying code `gabidulinCode F g k` of a Lau-Tan key pair is an `[n, k]` Gabidulin
code. -/
theorem IsLauTanKeyPair.isGabidulinCode {E : Type*} [Field E] [Algebra F E] {k n : ℕ}
    {g : Fin n → E} {S : Matrix (Fin k) (Fin k) E} {G : Matrix (Fin k) (Fin n) E}
    {T : Matrix (Fin n) (Fin n) F} {u : Fin n → E} {G_pub : Matrix (Fin k) (Fin n) E}
    (h : IsLauTanKeyPair F g S G T u G_pub) :
    RankMetric.IsGabidulinCode F k (RankMetric.gabidulinCode F g k) :=
  h.isGeneratingVector.isGabidulinCode h.k_pos (by simpa using h.k_le_n)

/-- In a valid Lau-Tan key pair, `G` is a standard generator matrix of `gabidulinCode F g k`. -/
theorem IsLauTanKeyPair.isStandardGeneratorMatrix {E : Type*} [Field E] [Algebra F E] {k n : ℕ}
    {g : Fin n → E} {S : Matrix (Fin k) (Fin k) E} {G : Matrix (Fin k) (Fin n) E}
    {T : Matrix (Fin n) (Fin n) F} {u : Fin n → E} {G_pub : Matrix (Fin k) (Fin n) E}
    (h : IsLauTanKeyPair F g S G T u G_pub) :
    IsStandardGeneratorMatrix F (RankMetric.gabidulinCode F g k) G :=
  ⟨g, h.isGeneratingVector, h.G_eq⟩

/-- In a valid Lau-Tan key pair, `S * G` is a generator matrix of `gabidulinCode F g k`. -/
theorem IsLauTanKeyPair.isGeneratorMatrix_mul {E : Type*} [Field E] [Algebra F E] {k n : ℕ}
    {g : Fin n → E} {S : Matrix (Fin k) (Fin k) E} {G : Matrix (Fin k) (Fin n) E}
    {T : Matrix (Fin n) (Fin n) F} {u : Fin n → E} {G_pub : Matrix (Fin k) (Fin n) E}
    (h : IsLauTanKeyPair F g S G T u G_pub) :
    TauCeti.LinearCode.IsGeneratorMatrix (RankMetric.gabidulinCode F g k) (S * G) := by
  classical
  rw [TauCeti.LinearCode.isGeneratorMatrix_def, h.G_eq, ← RankMetric.generatedBy_mooreMatrix]
  exact Matrix.generatedBy_mul_eq_of_isUnit S (FiniteField.mooreMatrix F E k g) h.isUnit_S

/-- In a valid Lau-Tan key pair, the rows of `S * G` are `E`-linearly independent. -/
theorem IsLauTanKeyPair.linearIndependent_row_mul {E : Type*} [Field E] [Algebra F E] {k n : ℕ}
    {g : Fin n → E} {S : Matrix (Fin k) (Fin k) E} {G : Matrix (Fin k) (Fin n) E}
    {T : Matrix (Fin n) (Fin n) F} {u : Fin n → E} {G_pub : Matrix (Fin k) (Fin n) E}
    (h : IsLauTanKeyPair F g S G T u G_pub) :
    LinearIndependent E (S * G).row :=
  linearIndependent_row_mul_of_isUnit h.isUnit_S
    (h.isStandardGeneratorMatrix.linearIndependent_row h.k_le_n)

end KeyGeneration

/-! ### 4. Encryption -/

section Encryption

/-- First component $\bm{c}_1 = (\bm{m}, \bm{m}_s)\,\mathrm{Cir}_k(\bm{u}) + \bm{e}_1$ of a
Lau-Tan ciphertext. -/
@[expose] def lauTanEncryptC1 {E : Type*} [Ring E] {k' k n : ℕ}
    (m_plain : Fin k' → E) (m_s : Fin (k - k') → E) (u : Fin n → E) (e₁ : Fin n → E) :
    Fin n → E :=
  joinMessage m_plain m_s ᵥ* partialCirculantMatrix k u + e₁

/-- Definitional unfolding of `lauTanEncryptC1`. -/
theorem lauTanEncryptC1_def {E : Type*} [Ring E] {k' k n : ℕ}
    (m_plain : Fin k' → E) (m_s : Fin (k - k') → E) (u : Fin n → E) (e₁ : Fin n → E) :
    lauTanEncryptC1 m_plain m_s u e₁ =
      joinMessage m_plain m_s ᵥ* partialCirculantMatrix k u + e₁ :=
  rfl

/-- Second component $\bm{c}_2 = (\bm{m}, \bm{m}_s)\,G_{\mathrm{pub}} + \bm{e}_2$ of a Lau-Tan
ciphertext. -/
@[expose] def lauTanEncryptC2 {E : Type*} [Ring E] {k' k n : ℕ}
    (m_plain : Fin k' → E) (m_s : Fin (k - k') → E) (G_pub : Matrix (Fin k) (Fin n) E)
    (e₂ : Fin n → E) : Fin n → E :=
  joinMessage m_plain m_s ᵥ* G_pub + e₂

/-- Definitional unfolding of `lauTanEncryptC2`. -/
theorem lauTanEncryptC2_def {E : Type*} [Ring E] {k' k n : ℕ}
    (m_plain : Fin k' → E) (m_s : Fin (k - k') → E) (G_pub : Matrix (Fin k) (Fin n) E)
    (e₂ : Fin n → E) :
    lauTanEncryptC2 m_plain m_s G_pub e₂ = joinMessage m_plain m_s ᵥ* G_pub + e₂ :=
  rfl

/-- The full Lau-Tan encryption map producing $(\bm{c}_1, \bm{c}_2) \in E^n \times E^n$. -/
@[expose] def lauTanEncrypt {E : Type*} [Ring E] {k' k n : ℕ}
    (m_plain : Fin k' → E) (m_s : Fin (k - k') → E) (u : Fin n → E)
    (G_pub : Matrix (Fin k) (Fin n) E) (e₁ e₂ : Fin n → E) :
    (Fin n → E) × (Fin n → E) :=
  (lauTanEncryptC1 m_plain m_s u e₁, lauTanEncryptC2 m_plain m_s G_pub e₂)

/-- Definitional unfolding of `lauTanEncrypt`. -/
theorem lauTanEncrypt_def {E : Type*} [Ring E] {k' k n : ℕ}
    (m_plain : Fin k' → E) (m_s : Fin (k - k') → E) (u : Fin n → E)
    (G_pub : Matrix (Fin k) (Fin n) E) (e₁ e₂ : Fin n → E) :
    lauTanEncrypt m_plain m_s u G_pub e₁ e₂ =
      (lauTanEncryptC1 m_plain m_s u e₁, lauTanEncryptC2 m_plain m_s G_pub e₂) :=
  rfl

/-- Predicate capturing the Lau-Tan encryption randomness constraints
$\mathrm{rk}((\bm{m}, \bm{m}_s) U) > \lceil \frac{3}{4}(n - k) \rceil$ (equivalently
$(3(n - k) + 3) / 4 < \mathrm{rk}((\bm{m}, \bm{m}_s) U)$), $\mathrm{rk}(\bm{e}_1) \le r / 2$, and
$\mathrm{rk}(\bm{e}_2) \le r / 2$. -/
@[expose] def IsValidEncryptionChoice (F : Type*) [Field F] {E : Type*} [Field E] [Algebra F E]
    {k' k n : ℕ} (r : ℕ) (m_plain : Fin k' → E) (m_s : Fin (k - k') → E)
    (u e₁ e₂ : Fin n → E) : Prop :=
  (3 * (n - k) + 3) / 4 <
      RankMetric.rankWeight F E (joinMessage m_plain m_s ᵥ* partialCirculantMatrix k u) ∧
    2 * RankMetric.rankWeight F E e₁ ≤ r ∧ 2 * RankMetric.rankWeight F E e₂ ≤ r

/-- Definitional unfolding of `IsValidEncryptionChoice`. -/
theorem isValidEncryptionChoice_def (F : Type*) [Field F] {E : Type*} [Field E] [Algebra F E]
    {k' k n : ℕ} (r : ℕ) (m_plain : Fin k' → E) (m_s : Fin (k - k') → E)
    (u e₁ e₂ : Fin n → E) :
    IsValidEncryptionChoice F r m_plain m_s u e₁ e₂ ↔
      (3 * (n - k) + 3) / 4 <
        RankMetric.rankWeight F E (joinMessage m_plain m_s ᵥ* partialCirculantMatrix k u) ∧
      2 * RankMetric.rankWeight F E e₁ ≤ r ∧ 2 * RankMetric.rankWeight F E e₂ ≤ r :=
  Iff.rfl

/-- Characterization of `IsValidEncryptionChoice`. -/
@[simp, grind =]
theorem isValidEncryptionChoice_iff (F : Type*) [Field F] {E : Type*} [Field E] [Algebra F E]
    {k' k n : ℕ} {r : ℕ} {m_plain : Fin k' → E} {m_s : Fin (k - k') → E}
    {u e₁ e₂ : Fin n → E} :
    IsValidEncryptionChoice F r m_plain m_s u e₁ e₂ ↔
      (3 * (n - k) + 3) / 4 <
        RankMetric.rankWeight F E (joinMessage m_plain m_s ᵥ* partialCirculantMatrix k u) ∧
      2 * RankMetric.rankWeight F E e₁ ≤ r ∧ 2 * RankMetric.rankWeight F E e₂ ≤ r :=
  Iff.rfl

/-- `Nat.ceil ((3 : ℚ) / 4 * d) = (3 * d + 3) / 4` for every natural number `d`. -/
theorem nat_ceil_three_fourths_mul_eq (d : ℕ) :
    Nat.ceil ((3 : ℚ) / 4 * d) = (3 * d + 3) / 4 := by
  have hle : Nat.ceil ((3 : ℚ) / 4 * d) ≤ (3 * d + 3) / 4 := by
    rw [Nat.ceil_le]
    have h4 : 3 * d ≤ 4 * ((3 * d + 3) / 4) := by omega
    have h4q : ((3 * d : ℕ) : ℚ) ≤ ((4 * ((3 * d + 3) / 4) : ℕ) : ℚ) := by
      exact_mod_cast h4
    push_cast at h4q
    linarith
  rcases Nat.eq_zero_or_pos ((3 * d + 3) / 4) with h0 | hpos
  · exact (le_antisymm (hle.trans h0.le) (Nat.zero_le _)).trans h0.symm
  · have hlt : (3 * d + 3) / 4 - 1 < Nat.ceil ((3 : ℚ) / 4 * d) := by
      rw [Nat.lt_ceil]
      have h4 : 4 * ((3 * d + 3) / 4 - 1) < 3 * d := by omega
      have h4q : ((4 * ((3 * d + 3) / 4 - 1) : ℕ) : ℚ) < ((3 * d : ℕ) : ℚ) := by
        exact_mod_cast h4
      push_cast at h4q
      linarith
    omega

/-- Under `IsValidEncryptionChoice`, the sum of the rank weights of `e₁` and `e₂` is at most
`r`. -/
theorem IsValidEncryptionChoice.add_rankWeight_le {F E : Type*} [Field F] [Field E] [Algebra F E]
    {k' k n r : ℕ} {m_plain : Fin k' → E} {m_s : Fin (k - k') → E} {u e₁ e₂ : Fin n → E}
    (h : IsValidEncryptionChoice F r m_plain m_s u e₁ e₂) :
    RankMetric.rankWeight F E e₁ + RankMetric.rankWeight F E e₂ ≤ r := by
  rcases h with ⟨_, he₁, he₂⟩
  omega

end Encryption

/-! ### 5. Decryption and Equivalent Private Keys -/

section Decryption

/-- The Lau-Tan unmasking step $\bm{c}' = \bm{c}_2 - \bm{c}_1 T \in E^n$. -/
@[expose] def lauTanUnmask (F : Type*) [Field F] {E : Type*} [Field E] [Algebra F E] {n : ℕ}
    (c₁ c₂ : Fin n → E) (T : Matrix (Fin n) (Fin n) F) : Fin n → E :=
  c₂ - c₁ ᵥ* T.map (algebraMap F E)

/-- Definitional unfolding of `lauTanUnmask`. -/
theorem lauTanUnmask_def (F : Type*) [Field F] {E : Type*} [Field E] [Algebra F E] {n : ℕ}
    (c₁ c₂ : Fin n → E) (T : Matrix (Fin n) (Fin n) F) :
    lauTanUnmask F c₁ c₂ T = c₂ - c₁ ᵥ* T.map (algebraMap F E) :=
  rfl

/-- **Algebraic unmasking identity**: when `G_pub = lauTanPublicKeyMatrix F S G u T`,
$\bm{c}_2 - \bm{c}_1 T = ((\bm{m}, \bm{m}_s) S) G + (\bm{e}_2 - \bm{e}_1 T)$. -/
theorem lauTanUnmask_encrypt_eq (F : Type*) [Field F] {E : Type*} [Field E] [Algebra F E]
    {k' k n : ℕ} {S : Matrix (Fin k) (Fin k) E} {G G_pub : Matrix (Fin k) (Fin n) E}
    {u : Fin n → E} {T : Matrix (Fin n) (Fin n) F}
    (hG_pub : G_pub = lauTanPublicKeyMatrix F S G u T)
    (m_plain : Fin k' → E) (m_s : Fin (k - k') → E) (e₁ e₂ : Fin n → E) :
    lauTanUnmask F (lauTanEncryptC1 m_plain m_s u e₁) (lauTanEncryptC2 m_plain m_s G_pub e₂) T =
      (joinMessage m_plain m_s ᵥ* S) ᵥ* G + (e₂ - e₁ ᵥ* T.map (algebraMap F E)) := by
  subst hG_pub
  rw [lauTanUnmask_def, lauTanEncryptC1_def, lauTanEncryptC2_def, lauTanPublicKeyMatrix_def,
    Matrix.vecMul_add, Matrix.add_vecMul, ← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul]
  abel

/-- **Decryption error rank weight bound**: for invertible $T \in \mathrm{GL}_n(F)$,
$\mathrm{rk}_F(\bm{e}_2 - \bm{e}_1 T) \le \mathrm{rk}_F(\bm{e}_2) + \mathrm{rk}_F(\bm{e}_1)$. -/
theorem rankWeight_lauTan_decrypt_error_le (F : Type*) [Field F] {E : Type*} [Field E]
    [Algebra F E] {n : ℕ} (e₁ e₂ : Fin n → E) {T : Matrix (Fin n) (Fin n) F} (hT : IsUnit T) :
    RankMetric.rankWeight F E (e₂ - e₁ ᵥ* T.map (algebraMap F E)) ≤
      RankMetric.rankWeight F E e₂ + RankMetric.rankWeight F E e₁ := by
  calc RankMetric.rankWeight F E (e₂ - e₁ ᵥ* T.map (algebraMap F E))
      ≤ RankMetric.rankWeight F E e₂ +
          RankMetric.rankWeight F E (e₁ ᵥ* T.map (algebraMap F E)) :=
        RankMetric.rankWeight_sub_le F e₂ _
    _ = RankMetric.rankWeight F E e₂ + RankMetric.rankWeight F E e₁ := by
        rw [RankMetric.rankWeight_vecMul_map_of_isUnit F e₁ hT]

/-- When `G_pub = lauTanPublicKeyMatrix F S G u T`, `IsUnit T`, and
`rankWeight F E e₁ + rankWeight F E e₂ ≤ r`, the unmasked ciphertext `c' = c₂ - c₁ T` has rank
distance at most `r` from the codeword `((m_plain, m_s) ᵥ* S) ᵥ* G`. -/
theorem rankDist_lauTanUnmask_encrypt_le (F : Type*) [Field F] {E : Type*} [Field E] [Algebra F E]
    {k' k n r : ℕ} {S : Matrix (Fin k) (Fin k) E} {G G_pub : Matrix (Fin k) (Fin n) E}
    {u e₁ e₂ : Fin n → E} {T : Matrix (Fin n) (Fin n) F}
    (hG_pub : G_pub = lauTanPublicKeyMatrix F S G u T) (hT : IsUnit T)
    (he : RankMetric.rankWeight F E e₁ + RankMetric.rankWeight F E e₂ ≤ r)
    (m_plain : Fin k' → E) (m_s : Fin (k - k') → E) :
    RankMetric.vectorRankDist F E
      (lauTanUnmask F (lauTanEncryptC1 m_plain m_s u e₁)
        (lauTanEncryptC2 m_plain m_s G_pub e₂) T)
      ((joinMessage m_plain m_s ᵥ* S) ᵥ* G) ≤ r := by
  rw [RankMetric.vectorRankDist_def, lauTanUnmask_encrypt_eq F hG_pub, add_sub_cancel_left]
  exact (rankWeight_lauTan_decrypt_error_le F e₁ e₂ hT).trans (by omega)

variable (F : Type*) [Field F] [Fintype F]

/-- **Lau-Tan decryption unique recovery theorem**: given a valid key pair
`IsLauTanKeyPair F g S G T u G_pub`, error bound `2 * r ≤ n - k`, and errors satisfying
`rankWeight F E e₁ + rankWeight F E e₂ ≤ r`:
1. `((m_plain, m_s) ᵥ* S) ᵥ* G` lies in `gabidulinCode F g k` and lies at rank distance `≤ r`
   from `c' = lauTanUnmask F c₁ c₂ T`;
2. `((m_plain, m_s) ᵥ* S) ᵥ* G` is the unique codeword in `gabidulinCode F g k` within rank
   distance `r` of `c'`;
3. `(m_plain, m_s) ᵥ* S` is the unique vector `m' : Fin k → E` satisfying
   `m' ᵥ* G = ((m_plain, m_s) ᵥ* S) ᵥ* G`;
4. Multiplying `(m_plain, m_s) ᵥ* S` by `S⁻¹` and extracting the first `k'` coordinates recovers
   `m_plain`. -/
theorem lauTan_decryption_unique_recovery {E : Type*} [Field E] [Algebra F E] {k' k n r : ℕ}
    {g u e₁ e₂ : Fin n → E} {S : Matrix (Fin k) (Fin k) E} {G G_pub : Matrix (Fin k) (Fin n) E}
    {T : Matrix (Fin n) (Fin n) F}
    (hkey : IsLauTanKeyPair F g S G T u G_pub)
    (hr : 2 * r ≤ n - k)
    (he : RankMetric.rankWeight F E e₁ + RankMetric.rankWeight F E e₂ ≤ r)
    (hk : k' ≤ k) (m_plain : Fin k' → E) (m_s : Fin (k - k') → E) :
    let c₁ := lauTanEncryptC1 m_plain m_s u e₁
    let c₂ := lauTanEncryptC2 m_plain m_s G_pub e₂
    let c' := lauTanUnmask F c₁ c₂ T
    let w := (joinMessage m_plain m_s ᵥ* S) ᵥ* G
    (w ∈ RankMetric.gabidulinCode F g k ∧ RankMetric.vectorRankDist F E c' w ≤ r) ∧
      (∀ w' ∈ RankMetric.gabidulinCode F g k, RankMetric.vectorRankDist F E c' w' ≤ r → w' = w) ∧
      (∀ m' : Fin k → E, m' ᵥ* G = w → m' = joinMessage m_plain m_s ᵥ* S) ∧
      (∀ uS : (Matrix (Fin k) (Fin k) E)ˣ, (uS : Matrix (Fin k) (Fin k) E) = S →
        extractPlaintext hk
          ((joinMessage m_plain m_s ᵥ* S) ᵥ* (↑uS⁻¹ : Matrix (Fin k) (Fin k) E)) = m_plain) := by
  dsimp only
  have hw_mem : (joinMessage m_plain m_s ᵥ* S) ᵥ* G ∈ RankMetric.gabidulinCode F g k := by
    rw [hkey.G_eq, RankMetric.mem_gabidulinCode_iff_vecMul_mooreMatrix]
    exact ⟨joinMessage m_plain m_s ᵥ* S, rfl⟩
  have hdist : RankMetric.vectorRankDist F E
      (lauTanUnmask F (lauTanEncryptC1 m_plain m_s u e₁)
        (lauTanEncryptC2 m_plain m_s G_pub e₂) T)
      ((joinMessage m_plain m_s ᵥ* S) ᵥ* G) ≤ r :=
    rankDist_lauTanUnmask_encrypt_le F hkey.G_pub_eq hkey.isUnit_T he m_plain m_s
  refine ⟨⟨hw_mem, hdist⟩, ?_, ?_, ?_⟩
  · intro w' hw'_mem hw'_dist
    exact hkey.isGabidulinCode.eq_of_vectorRankDist_le F (by simpa using hr)
      hw'_mem hw_mem hw'_dist hdist
  · intro m' hm'
    have hli : LinearIndependent E G.row :=
      hkey.isStandardGeneratorMatrix.linearIndependent_row hkey.k_le_n
    exact Matrix.vecMul_injective_iff.mpr hli hm'
  · intro uS huS
    rw [← huS, Matrix.vecMul_vecMul, Units.mul_inv, Matrix.vecMul_one,
      extractPlaintext_joinMessage]

/-- Predicate asserting that `(S', G')` is an *equivalent key pair* to `(S, G)` for a Gabidulin
code `C`: `S' ∈ GL_k(E)`, `G'` is a standard generator matrix of `C`, and `S' * G' = S * G`. -/
@[expose] def IsEquivalentKeyPair {E : Type*} [Field E] [Algebra F E] {k n : ℕ}
    (C : TauCeti.LinearCode E (Fin n)) (S : Matrix (Fin k) (Fin k) E)
    (G : Matrix (Fin k) (Fin n) E) (S' : Matrix (Fin k) (Fin k) E)
    (G' : Matrix (Fin k) (Fin n) E) : Prop :=
  IsUnit S' ∧ IsStandardGeneratorMatrix F C G' ∧ S' * G' = S * G

/-- Definitional unfolding of `IsEquivalentKeyPair`. -/
theorem isEquivalentKeyPair_def {E : Type*} [Field E] [Algebra F E] {k n : ℕ}
    (C : TauCeti.LinearCode E (Fin n)) (S : Matrix (Fin k) (Fin k) E)
    (G : Matrix (Fin k) (Fin n) E) (S' : Matrix (Fin k) (Fin k) E)
    (G' : Matrix (Fin k) (Fin n) E) :
    IsEquivalentKeyPair F C S G S' G' ↔
      IsUnit S' ∧ IsStandardGeneratorMatrix F C G' ∧ S' * G' = S * G :=
  Iff.rfl

/-- Characterization of `IsEquivalentKeyPair`. -/
@[simp, grind =]
theorem isEquivalentKeyPair_iff {E : Type*} [Field E] [Algebra F E] {k n : ℕ}
    {C : TauCeti.LinearCode E (Fin n)} {S : Matrix (Fin k) (Fin k) E}
    {G : Matrix (Fin k) (Fin n) E} {S' : Matrix (Fin k) (Fin k) E}
    {G' : Matrix (Fin k) (Fin n) E} :
    IsEquivalentKeyPair F C S G S' G' ↔
      IsUnit S' ∧ IsStandardGeneratorMatrix F C G' ∧ S' * G' = S * G :=
  Iff.rfl

/-- **Decryption equivalence of an equivalent private key `(S', G', T)`**: if
`IsLauTanKeyPair F g S G T u G_pub` and
`IsEquivalentKeyPair F (RankMetric.gabidulinCode F g k) S G S' G'`, then decoding
`c' = lauTanUnmask F c₁ c₂ T` with `(S', G')` uniquely recovers the exact same codeword
`w = ((m_plain, m_s) ᵥ* S') ᵥ* G'`, the unique pre-image `m'' = (m_plain, m_s) ᵥ* S'` satisfying
`m'' ᵥ* G' = w`, and for any `uS' : (Matrix (Fin k) (Fin k) E)ˣ` with `(uS' : Matrix _ _ E) = S'`,
`m'' ᵥ* (↑uS'⁻¹ : Matrix (Fin k) (Fin k) E) = joinMessage m_plain m_s` and
`extractPlaintext hk (m'' ᵥ* (↑uS'⁻¹ : Matrix (Fin k) (Fin k) E)) = m_plain`. -/
theorem lauTan_equivalent_key_unique_recovery {E : Type*} [Field E] [Algebra F E]
    {k' k n r : ℕ} {g u e₁ e₂ : Fin n → E} {S S' : Matrix (Fin k) (Fin k) E}
    {G G' G_pub : Matrix (Fin k) (Fin n) E} {T : Matrix (Fin n) (Fin n) F}
    (hkey : IsLauTanKeyPair F g S G T u G_pub)
    (heq : IsEquivalentKeyPair F (RankMetric.gabidulinCode F g k) S G S' G')
    (hr : 2 * r ≤ n - k)
    (he : RankMetric.rankWeight F E e₁ + RankMetric.rankWeight F E e₂ ≤ r)
    (hk : k' ≤ k) (m_plain : Fin k' → E) (m_s : Fin (k - k') → E) :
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
  dsimp only
  rcases heq with ⟨hS'_unit, hG'_std, hmul_eq⟩
  have hw_eq :
      (joinMessage m_plain m_s ᵥ* S') ᵥ* G' = (joinMessage m_plain m_s ᵥ* S) ᵥ* G := by
    rw [Matrix.vecMul_vecMul, hmul_eq, ← Matrix.vecMul_vecMul]
  have hdec := lauTan_decryption_unique_recovery F hkey hr he hk m_plain m_s
  dsimp only at hdec
  rcases hdec with ⟨⟨hw_mem, hdist⟩, huniq_w, _, _⟩
  refine ⟨⟨hw_eq, hw_eq.symm ▸ hw_mem, hw_eq.symm ▸ hdist⟩, ?_, ?_, ?_⟩
  · intro w' hw'_mem hw'_dist
    exact (huniq_w w' hw'_mem hw'_dist).trans hw_eq.symm
  · intro m'' hm''
    have hli : LinearIndependent E G'.row :=
      hG'_std.linearIndependent_row hkey.k_le_n
    exact Matrix.vecMul_injective_iff.mpr hli hm''
  · intro uS' huS'
    have hinv :
        (joinMessage m_plain m_s ᵥ* S') ᵥ* (↑uS'⁻¹ : Matrix (Fin k) (Fin k) E) =
          joinMessage m_plain m_s := by
      rw [← huS', Matrix.vecMul_vecMul, Units.mul_inv, Matrix.vecMul_one]
    exact ⟨hinv, by rw [hinv, extractPlaintext_joinMessage]⟩

/-- Decryption unique recovery specialized directly to a valid `IsLauTanParameterSet` and
`IsValidEncryptionChoice`. -/
theorem lauTan_decryption_of_isValidEncryptionChoice {E : Type*} [Field E] [Algebra F E]
    {k' k n r : ℕ} {g u e₁ e₂ : Fin n → E} {m_plain : Fin k' → E} {m_s : Fin (k - k') → E}
    {S : Matrix (Fin k) (Fin k) E} {G G_pub : Matrix (Fin k) (Fin n) E}
    {T : Matrix (Fin n) (Fin n) F}
    (hparams : IsLauTanParameterSet (Module.finrank F E) n k k' r)
    (hkey : IsLauTanKeyPair F g S G T u G_pub)
    (hchoice : IsValidEncryptionChoice F r m_plain m_s u e₁ e₂) :
    let c₁ := lauTanEncryptC1 m_plain m_s u e₁
    let c₂ := lauTanEncryptC2 m_plain m_s G_pub e₂
    let c' := lauTanUnmask F c₁ c₂ T
    let w := (joinMessage m_plain m_s ᵥ* S) ᵥ* G
    (w ∈ RankMetric.gabidulinCode F g k ∧ RankMetric.vectorRankDist F E c' w ≤ r) ∧
      (∀ w' ∈ RankMetric.gabidulinCode F g k, RankMetric.vectorRankDist F E c' w' ≤ r → w' = w) ∧
      (∀ m' : Fin k → E, m' ᵥ* G = w → m' = joinMessage m_plain m_s ᵥ* S) ∧
      (∃ uS : (Matrix (Fin k) (Fin k) E)ˣ, (uS : Matrix (Fin k) (Fin k) E) = S ∧
        extractPlaintext hparams.k'_le_k
          ((joinMessage m_plain m_s ᵥ* S) ᵥ* (↑uS⁻¹ : Matrix (Fin k) (Fin k) E)) = m_plain) := by
  have hdec := lauTan_decryption_unique_recovery F hkey hparams.two_mul_r_le
    hchoice.add_rankWeight_le hparams.k'_le_k m_plain m_s
  dsimp only at hdec ⊢
  obtain ⟨uS, huS⟩ := hkey.isUnit_S
  exact ⟨hdec.1, hdec.2.1, hdec.2.2.1, uS, huS, hdec.2.2.2 uS huS⟩

/-- Equivalent-key decryption unique recovery specialized directly to a valid
`IsLauTanParameterSet` and `IsValidEncryptionChoice`. -/
theorem lauTan_equivalent_key_of_isValidEncryptionChoice {E : Type*} [Field E] [Algebra F E]
    {k' k n r : ℕ} {g u e₁ e₂ : Fin n → E} {m_plain : Fin k' → E} {m_s : Fin (k - k') → E}
    {S S' : Matrix (Fin k) (Fin k) E} {G G' G_pub : Matrix (Fin k) (Fin n) E}
    {T : Matrix (Fin n) (Fin n) F}
    (hparams : IsLauTanParameterSet (Module.finrank F E) n k k' r)
    (hkey : IsLauTanKeyPair F g S G T u G_pub)
    (heq : IsEquivalentKeyPair F (RankMetric.gabidulinCode F g k) S G S' G')
    (hchoice : IsValidEncryptionChoice F r m_plain m_s u e₁ e₂) :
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
  have hdec := lauTan_equivalent_key_unique_recovery F hkey heq hparams.two_mul_r_le
    hchoice.add_rankWeight_le hparams.k'_le_k m_plain m_s
  dsimp only at hdec ⊢
  obtain ⟨uS', huS'⟩ := heq.1
  exact ⟨hdec.1, hdec.2.1, hdec.2.2.1, uS', huS', hdec.2.2.2 uS' huS'⟩

end Decryption

end Papers.arxiv_2112_15466
