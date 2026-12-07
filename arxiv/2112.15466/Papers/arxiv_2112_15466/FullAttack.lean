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

public import Papers.arxiv_2112_15466.EquivalentKeyRecovery
public import Papers.arxiv_2112_15466.SimplifiedTSystem

import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FinCases

/-!
# End-to-End Two-Phase Key Recovery Attack, System Dimensions, and Joint Non-Vacuity

This module combines the two phases of the key recovery attack of Wenshuo Guo and Fang-Wei Fu,
*Polynomial-Time Key Recovery Attack on the Lau-Tan Cryptosystem Based on Gabidulin Codes*
(`arXiv:2112.15466v2`, Sections 4.2–4.4 and Section 5), records the exact polynomial linear-system
dimensions of Section 4.4, and constructs an explicit cryptographic-regime Lau-Tan instance at
$(m, n, k, k', r) = (11, 8, 4, 2, 2)$ over $\mathbb{F}_2$ satisfying every hypothesis of the
two-phase attack simultaneously (including `LinearizedSystemMinimalDimAssumption`), under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2112_15466.lauTan_full_key_recovery_attack`: end-to-end two-phase key recovery
  and plaintext decryption theorem over an arbitrary basis vector $\bm{a}$ of $E / F$.
* `Papers.arxiv_2112_15466.lauTan_full_key_recovery_normalBasis_attack`: Frobenius-free
  normal-basis circulant version of the end-to-end two-phase key recovery and decryption theorem.
* `Papers.arxiv_2112_15466.attack_linear_system_dimensions`: exact variable and equation counts
  ($2 m n$, $m k (n - k)$, $n^2$, $m n$, $k^2$) and cubic polynomial bounds in $(m, n)$ for all
  linear systems solved in the two-phase attack.
* `Papers.arxiv_2112_15466.exists_intended_lauTan_attack_instance`: concrete cryptographic-regime
  witness at $(m, n, k, k', r) = (11, 8, 4, 2, 2)$ over $\mathbb{F}_2$ ($m k (n - k) = 176 =
  2 m n$) with $S \ne 1$, $T \ne 1$, $\bm{g} \ne \bm{u}$, $\bm{m} \ne 0$, $\bm{e}_1 \ne 0$, and
  $\bm{e}_2 \ne 0$ jointly satisfying `IsLauTanParameterSet`, `IsNormalBasisVector`,
  `IsLauTanKeyPair`, `LinearizedSystemMinimalDimAssumption`, and `IsValidEncryptionChoice`.

## Source correspondence

* `main.tex` (`arXiv:2112.15466v2`):
  - Section 4 intro (lines 203–205) and Section 5 (lines 378–380): two-phase polynomial-time key
    recovery and arbitrary valid ciphertext decryption under the minimal-dimension assumption.
  - Section 4.4 ("Complexity of the attack", lines 348–355): normal-basis circulant substitution
    and polynomial dimensions of the linear systems in Algorithms 1 and 2.
  - Section 4.2 (lines 287, 293–297): cryptographic parameter regime $m k (n - k) \ge 2 m n$ and
    consistency of the minimal-dimension assumption.

## Formalization Notes

None (note that Section 4.5, Table 1 `\label{table1}`, lines 357–376 reports empirical Magma
timings in seconds and contains no mathematical theorem statements).
-/

public section

namespace Papers.arxiv_2112_15466

open scoped BigOperators Matrix

/-! ### 1. End-to-End Two-Phase Key Recovery and Plaintext Decryption -/

section EndToEndAttack

/-- **End-to-end two-phase key recovery and plaintext decryption**: given valid Lau-Tan parameters
`IsLauTanParameterSet (Module.finrank F E) n k k' r`, a valid key pair
`IsLauTanKeyPair F g S G T u G_pub`, an `F`-basis vector `a : Fin m → E`, and
`LinearizedSystemMinimalDimAssumption F G_pub u a`:
1. **Phase 1**: the subfield-expanded linear system `subfieldExpandedTMap ha G_pub u` over `F`
   admits a nonzero solution `(X₁, Y₁)`, and for every nonzero solution `(X₁, Y₁)`, `X₁.rank = n`
   and `T` is the unique matrix `T_star` solving `Y₁ = X₁ * T_starᵀ`;
2. **Phase 2**: with this recovered `T_star`, `(G_pub - Cir_k(u) * T_star).generatedBy` admits a
   full-row-rank `(n - k) × n` parity-check matrix `H`, and for every parity-check matrix `H` of
   that code, `subfieldExpandedGenMatrixMap k ha H` admits `Nat.card E - 1` nonzero solutions `X₂`
   over `F`; for every nonzero solution `X₂`, `G' := Mr_k(a) * X₂.map (algebraMap F E)` is a
   standard generator matrix of `gabidulinCode F g k` and there is a unique `S'` solving
   `S' * G' = G_pub - Cir_k(u) * T_star`, which satisfies
   `IsEquivalentKeyPair F (gabidulinCode F g k) S G S' G'`;
3. **Decryption**: every such recovered key `(S', G', T_star)` uniquely decodes and recovers the
   exact plaintext `m_plain` of every valid Lau-Tan ciphertext. -/
theorem lauTan_full_key_recovery_attack {F E : Type*} [Field F] [Fintype F] [Field E] [Finite E]
    [Algebra F E] {m k' k n r : ℕ} {g u : Fin n → E} {a : Fin m → E}
    {S : Matrix (Fin k) (Fin k) E} {G G_pub : Matrix (Fin k) (Fin n) E}
    {T : Matrix (Fin n) (Fin n) F}
    (hparams : IsLauTanParameterSet (Module.finrank F E) n k k' r)
    (hkey : IsLauTanKeyPair F g S G T u G_pub)
    (ha : IsBasisVector F a)
    (hassump : LinearizedSystemMinimalDimAssumption F G_pub u a) :
    (∃ p : Matrix (Fin m) (Fin n) F × Matrix (Fin m) (Fin n) F,
      p ∈ LinearMap.ker (subfieldExpandedTMap ha G_pub u) ∧ p ≠ 0) ∧
    (∀ X₁ Y₁ : Matrix (Fin m) (Fin n) F,
      (X₁, Y₁) ∈ LinearMap.ker (subfieldExpandedTMap ha G_pub u) → (X₁, Y₁) ≠ 0 →
        X₁.rank = n ∧ (∃! T_star : Matrix (Fin n) (Fin n) F, Y₁ = X₁ * T_starᵀ) ∧
        ∀ T_star : Matrix (Fin n) (Fin n) F, Y₁ = X₁ * T_starᵀ →
          T_star = T ∧
          (∃ H : Matrix (Fin (n - k)) (Fin n) E,
            (G_pub - partialCirculantMatrix k u *
                T_star.map (algebraMap F E)).generatedBy.IsParityCheckMatrix H ∧
              LinearIndependent E H.row ∧ H.rank = n - k) ∧
          ∀ H : Matrix (Fin (n - k)) (Fin n) E,
            (G_pub - partialCirculantMatrix k u *
                T_star.map (algebraMap F E)).generatedBy.IsParityCheckMatrix H →
              ({X₂ : Matrix (Fin m) (Fin n) F |
                  X₂ ∈ LinearMap.ker (subfieldExpandedGenMatrixMap k ha H) ∧ X₂ ≠ 0}.ncard =
                Nat.card E - 1) ∧
              ∀ X₂ : Matrix (Fin m) (Fin n) F,
                X₂ ∈ LinearMap.ker (subfieldExpandedGenMatrixMap k ha H) → X₂ ≠ 0 →
                  let G' := FiniteField.mooreMatrix F E k a * X₂.map (algebraMap F E)
                  IsStandardGeneratorMatrix F (RankMetric.gabidulinCode F g k) G' ∧
                  (∃! S' : Matrix (Fin k) (Fin k) E,
                    S' * G' = G_pub - partialCirculantMatrix k u * T_star.map (algebraMap F E)) ∧
                  ∀ S' : Matrix (Fin k) (Fin k) E,
                    S' * G' = G_pub - partialCirculantMatrix k u * T_star.map (algebraMap F E) →
                      IsEquivalentKeyPair F (RankMetric.gabidulinCode F g k) S G S' G' ∧
                      ∀ (m_plain : Fin k' → E) (m_s : Fin (k - k') → E) (e₁ e₂ : Fin n → E),
                        IsValidEncryptionChoice F r m_plain m_s u e₁ e₂ →
                          let c₁ := lauTanEncryptC1 m_plain m_s u e₁
                          let c₂ := lauTanEncryptC2 m_plain m_s G_pub e₂
                          let c' := lauTanUnmask F c₁ c₂ T_star
                          let w := (joinMessage m_plain m_s ᵥ* S') ᵥ* G'
                          (w ∈ RankMetric.gabidulinCode F g k ∧
                            RankMetric.vectorRankDist F E c' w ≤ r) ∧
                          (∀ w' ∈ RankMetric.gabidulinCode F g k,
                            RankMetric.vectorRankDist F E c' w' ≤ r → w' = w) ∧
                          (∀ m'' : Fin k → E, m'' ᵥ* G' = w →
                            m'' = joinMessage m_plain m_s ᵥ* S') ∧
                          (∃ uS' : (Matrix (Fin k) (Fin k) E)ˣ,
                            (uS' : Matrix (Fin k) (Fin k) E) = S' ∧
                            extractPlaintext hparams.k'_le_k
                              ((joinMessage m_plain m_s ᵥ* S') ᵥ*
                                (↑uS'⁻¹ : Matrix (Fin k) (Fin k) E)) = m_plain)) := by
  have halg1 := algorithm1_unique_secret_T_recovery hkey ha hassump
  refine ⟨halg1.2.1, fun X₁ Y₁ hker₁ hne₁ ↦ ?_⟩
  obtain ⟨_, _, hrk₁, huniq_T, hT_eq⟩ := halg1.2.2 X₁ Y₁ hker₁ hne₁
  refine ⟨hrk₁, huniq_T, fun T_star hY₁ ↦ ?_⟩
  have hT_star : T_star = T := hT_eq T_star hY₁
  subst hT_star
  refine ⟨rfl, ?_, fun H hH ↦ ?_⟩
  · obtain ⟨H, hHG, _, hliH, hrkH⟩ := algorithm2_step3_exists_parityCheckMatrix hkey
    exact ⟨H, hHG, hliH, hrkH⟩
  · have halg2 := algorithm2_equivalent_key_recovery hkey ha hH
    refine ⟨halg2.1.1, fun X₂ hker₂ hne₂ ↦ ?_⟩
    dsimp only
    have hX₂ := halg2.2 X₂ hker₂ hne₂
    dsimp only at hX₂
    refine ⟨hX₂.1, hX₂.2.2.2.1, fun S' hS' ↦ ?_⟩
    have heq := (hX₂.2.2.2.2 S' hS').2
    refine ⟨heq, fun m_plain m_s e₁ e₂ hchoice ↦ ?_⟩
    have hdec := algorithm2_decrypts_of_isValidEncryptionChoice hparams hkey ha hH hker₂ hne₂ hS'
      hchoice
    dsimp only at hdec
    rcases hdec with ⟨⟨_, hw_mem, hw_dist⟩, hw_uniq, hm_uniq, ⟨uS', huS', _, hextract⟩⟩
    exact ⟨⟨hw_mem, hw_dist⟩, hw_uniq, hm_uniq, ⟨uS', huS', hextract⟩⟩

/-- **Frobenius-free normal-basis two-phase key recovery and plaintext decryption**: when
`a : Fin m → E` is a normal basis vector of `E / F`, replacing Moore matrices with Frobenius-free
partial circulant matrices `Cir_{n - k}(a)` in Phase 1 and `Cir_k(a)` in Phase 2 uniquely recovers
`T`, produces an equivalent private key `(S', G', T)` from any nonzero solution `X₂`, and decrypts
every valid Lau-Tan ciphertext to `m_plain`. -/
theorem lauTan_full_key_recovery_normalBasis_attack {F E : Type*} [Field F] [Fintype F] [Field E]
    [Finite E] [Algebra F E] {m k' k n r : ℕ} {g u : Fin n → E}
    {a : Fin m → E} {S : Matrix (Fin k) (Fin k) E}
    {G G_pub : Matrix (Fin k) (Fin n) E} {T : Matrix (Fin n) (Fin n) F}
    (hparams : IsLauTanParameterSet (Module.finrank F E) n k k' r)
    (hkey : IsLauTanKeyPair F g S G T u G_pub)
    (ha : IsNormalBasisVector F a)
    (hassump : LinearizedSystemMinimalDimAssumption F G_pub u a) :
    (∃ p : Matrix (Fin m) (Fin n) F × Matrix (Fin m) (Fin n) F,
      p ∈ LinearMap.ker (subfieldExpandedCirculantTMap ha.isBasisVector G_pub u) ∧ p ≠ 0) ∧
    (∀ X₁ Y₁ : Matrix (Fin m) (Fin n) F,
      (X₁, Y₁) ∈ LinearMap.ker (subfieldExpandedCirculantTMap ha.isBasisVector G_pub u) →
        (X₁, Y₁) ≠ 0 →
        X₁.rank = n ∧ (∃! T_star : Matrix (Fin n) (Fin n) F, Y₁ = X₁ * T_starᵀ) ∧
        ∀ T_star : Matrix (Fin n) (Fin n) F, Y₁ = X₁ * T_starᵀ →
          T_star = T ∧
          (∃ H : Matrix (Fin (n - k)) (Fin n) E,
            (G_pub - partialCirculantMatrix k u *
                T_star.map (algebraMap F E)).generatedBy.IsParityCheckMatrix H ∧
              LinearIndependent E H.row ∧ H.rank = n - k) ∧
          ∀ H : Matrix (Fin (n - k)) (Fin n) E,
            (G_pub - partialCirculantMatrix k u *
                T_star.map (algebraMap F E)).generatedBy.IsParityCheckMatrix H →
              (∃ X₂ ∈ LinearMap.ker
                  (subfieldExpandedCirculantGenMatrixMap k ha.isBasisVector H), X₂ ≠ 0) ∧
              ∀ X₂ : Matrix (Fin m) (Fin n) F,
                X₂ ∈ LinearMap.ker
                    (subfieldExpandedCirculantGenMatrixMap k ha.isBasisVector H) → X₂ ≠ 0 →
                  let G' := partialCirculantMatrix k a * X₂.map (algebraMap F E)
                  IsStandardGeneratorMatrix F (RankMetric.gabidulinCode F g k) G' ∧
                  (∃! S' : Matrix (Fin k) (Fin k) E,
                    S' * G' = G_pub - partialCirculantMatrix k u * T_star.map (algebraMap F E)) ∧
                  ∀ S' : Matrix (Fin k) (Fin k) E,
                    S' * G' = G_pub - partialCirculantMatrix k u * T_star.map (algebraMap F E) →
                      IsEquivalentKeyPair F (RankMetric.gabidulinCode F g k) S G S' G' ∧
                      ∀ (m_plain : Fin k' → E) (m_s : Fin (k - k') → E) (e₁ e₂ : Fin n → E),
                        IsValidEncryptionChoice F r m_plain m_s u e₁ e₂ →
                          let c₁ := lauTanEncryptC1 m_plain m_s u e₁
                          let c₂ := lauTanEncryptC2 m_plain m_s G_pub e₂
                          let c' := lauTanUnmask F c₁ c₂ T_star
                          let w := (joinMessage m_plain m_s ᵥ* S') ᵥ* G'
                          (w ∈ RankMetric.gabidulinCode F g k ∧
                            RankMetric.vectorRankDist F E c' w ≤ r) ∧
                          (∀ w' ∈ RankMetric.gabidulinCode F g k,
                            RankMetric.vectorRankDist F E c' w' ≤ r → w' = w) ∧
                          (∀ m'' : Fin k → E, m'' ᵥ* G' = w →
                            m'' = joinMessage m_plain m_s ᵥ* S') ∧
                          (∃ uS' : (Matrix (Fin k) (Fin k) E)ˣ,
                            (uS' : Matrix (Fin k) (Fin k) E) = S' ∧
                            extractPlaintext hparams.k'_le_k
                              ((joinMessage m_plain m_s ᵥ* S') ᵥ*
                                (↑uS'⁻¹ : Matrix (Fin k) (Fin k) E)) = m_plain)) := by
  have halg1 := algorithm1_normalBasis_unique_secret_T_recovery hkey ha hassump
  refine ⟨halg1.1, fun X₁ Y₁ hker₁ hne₁ ↦ ?_⟩
  obtain ⟨_, _, hrk₁, huniq_T, hT_eq⟩ := halg1.2 X₁ Y₁ hker₁ hne₁
  refine ⟨hrk₁, huniq_T, fun T_star hY₁ ↦ ?_⟩
  have hT_star : T_star = T := hT_eq T_star hY₁
  subst hT_star
  refine ⟨rfl, ?_, fun H hH ↦ ?_⟩
  · obtain ⟨H, hHG, _, hliH, hrkH⟩ := algorithm2_step3_exists_parityCheckMatrix hkey
    exact ⟨H, hHG, hliH, hrkH⟩
  · have halg2 := algorithm2_normalBasis_equivalent_key_recovery hkey ha hH
    refine ⟨halg2.1, fun X₂ hker₂ hne₂ ↦ ?_⟩
    dsimp only
    have hX₂ := halg2.2 X₂ hker₂ hne₂
    dsimp only at hX₂
    refine ⟨hX₂.1, hX₂.2.1, fun S' hS' ↦ ?_⟩
    have heq := hX₂.2.2 S' hS'
    refine ⟨heq, fun m_plain m_s e₁ e₂ hchoice ↦ ?_⟩
    have hdec := lauTan_equivalent_key_of_isValidEncryptionChoice F hparams hkey heq hchoice
    dsimp only at hdec
    rcases hdec with ⟨⟨_, hw_mem, hw_dist⟩, hw_uniq, hm_uniq, ⟨uS', huS', _, hextract⟩⟩
    exact ⟨⟨hw_mem, hw_dist⟩, hw_uniq, hm_uniq, ⟨uS', huS', hextract⟩⟩

/-- Exact vector-space dimensions and polynomial bounds in `(m, n)` for all base-field and
extension-field linear systems solved during the two-phase attack (`k ≤ n`). -/
theorem attack_linear_system_dimensions (F E : Type*) [Field F] [Field E] {m k n : ℕ}
    (hkn : k ≤ n) :
    Module.finrank F (Matrix (Fin m) (Fin n) F × Matrix (Fin m) (Fin n) F) = 2 * m * n ∧
      Module.finrank F (Fin k × Fin (n - k) × Fin m → F) = m * k * (n - k) ∧
      Module.finrank F (Matrix (Fin n) (Fin n) F) = n * n ∧
      Module.finrank F (Matrix (Fin m) (Fin n) F) = m * n ∧
      Module.finrank E (Matrix (Fin k) (Fin k) E) = k * k ∧
      m * k * (n - k) ≤ m * n ^ 2 ∧
      k * k ≤ n ^ 2 := by
  obtain ⟨hd1, hc1⟩ := subfieldExpandedTMap_dimensions F m k n
  refine ⟨hd1, hc1, finrank_matrix_fin F n n, finrank_matrix_fin F m n, finrank_matrix_fin E k k,
    ?_, ?_⟩
  · have hle : k * (n - k) ≤ n * n := Nat.mul_le_mul hkn (Nat.sub_le n k)
    calc m * k * (n - k) = m * (k * (n - k)) := by ring
      _ ≤ m * (n * n) := Nat.mul_le_mul_left m hle
      _ = m * n ^ 2 := by ring
  · calc k * k ≤ n * n := Nat.mul_le_mul hkn hkn
      _ = n ^ 2 := by ring

end EndToEndAttack

/-! ### 2. Cryptographic-Regime Intended-Domain Non-Vacuity Witness -/

section CryptographicRegimeNonVacuity

private lemma rankWeight_single_one_eq_one (F : Type*) [Field F] {E : Type*} [Field E]
    [Algebra F E] {n : ℕ} (i : Fin n) :
    RankMetric.rankWeight F E (Pi.single i (1 : E)) = 1 := by
  have hne : (Pi.single i (1 : E) : Fin n → E) ≠ 0 := by
    intro h0
    have hi := congr_fun h0 i
    simp at hi
  have hpos : 0 < RankMetric.rankWeight F E (Pi.single i (1 : E)) :=
    (RankMetric.rankWeight_pos_iff F).mpr hne
  have hsupp : Function.support (Pi.single i (1 : E)) ⊆ ({i} : Set (Fin n)) :=
    Pi.support_single_subset
  have hle : RankMetric.rankWeight F E (Pi.single i (1 : E)) ≤ 1 :=
    (RankMetric.rankWeight_le_card_support F _).trans
      ((Set.ncard_le_ncard hsupp).trans (by rw [Set.ncard_singleton]))
  omega

private lemma eq_zero_of_sum_mul_frobPow_eq_zero {F E : Type*} [Field F] [Fintype F]
    [Field E] [Algebra F E] {β w : Fin 3 → E} (hβ : LinearIndependent F β)
    (hsum : ∀ s : Fin 3, ∑ i : Fin 3, β i * frobPow F (s : ℕ) (w i) = 0) :
    w = 0 := by
  have hwt : RankMetric.rankWeight F E β = 3 := by
    simpa [Fintype.card_fin] using
      (RankMetric.rankWeight_eq_card_iff_linearIndependent F β).mpr hβ
  have hbot : (FiniteField.mooreMatrix F E 3 β).checkedBy = ⊥ :=
    RankMetric.checkedBy_mooreMatrix_eq_bot F hwt
  have hmem : frobPowVec F 2 w ∈ (FiniteField.mooreMatrix F E 3 β).checkedBy := by
    rw [Matrix.mem_checkedBy_iff]
    ext t
    have ht_lt : (t : ℕ) < 3 := t.isLt
    let s : Fin 3 := ⟨2 - (t : ℕ), by omega⟩
    have hs := congrArg ((FiniteField.frobeniusAlgHom F E) ^ (t : ℕ)) (hsum s)
    have hexp : (t : ℕ) + (s : ℕ) = 2 := by dsimp [s]; omega
    simp only [map_zero, map_sum, map_mul, ← frobPow_eq_frobeniusAlgHom_pow, frobPow_add,
      hexp] at hs
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, FiniteField.mooreMatrix_apply,
      frobPowVec_apply, ← frobPow_def]
    exact hs
  rw [hbot, Submodule.mem_bot] at hmem
  ext i
  have hi := congr_fun hmem i
  simp only [frobPowVec_apply, Pi.zero_apply] at hi
  exact (frobPow_eq_zero_iff F 2).mp hi

private lemma frobPowVec_one_iterate_cyclicShiftRight {F E : Type*} [Fintype F] [Pow E ℕ]
    {n : ℕ} (r : ℕ) (u : Fin n → E) :
    frobPowVec F 1 (cyclicShiftRight^[r] u) =
      cyclicShiftRight^[r] (frobPowVec F 1 u) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
    ext j
    simp [cyclicShiftRight_apply]

private lemma iterate_cyclicShiftRight_sub {E : Type*} [AddGroup E] {n : ℕ} (r : ℕ)
    (u v : Fin n → E) :
    cyclicShiftRight^[r] (u - v) = cyclicShiftRight^[r] u - cyclicShiftRight^[r] v := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply',
      ih]
    ext j
    simp [cyclicShiftRight_apply]

private def jumpIndices : Fin 8 → Fin 11 := ![1, 2, 3, 5, 6, 7, 9, 10]

private lemma jumpIndices_injective : Function.Injective jumpIndices := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp [jumpIndices] at h ⊢

private lemma frobPow_normalBasis_eleven {E : Type*} [Field E] [Finite E] [Algebra (ZMod 2) E]
    (hfin : Module.finrank (ZMod 2) E = 11) (α : E) (idx : Fin 11) :
    frobPow (ZMod 2) 1 (normalBasisVector (ZMod 2) 11 α idx) =
      (cyclicShiftRight (normalBasisVector (ZMod 2) 11 α)) idx := by
  let e : Fin 11 ≃ Fin (Module.finrank (ZMod 2) E) := finCongr hfin.symm
  have h1 := congr_fun
    (frobPowVec_one_normalBasisVector_eq_cyclicShiftRight (ZMod 2) (E := E) α) (e idx)
  simp only [frobPowVec_apply, cyclicShiftRight_apply, normalBasisVector_apply] at h1 ⊢
  simpa [e, hfin] using h1

private lemma linearIndependent_three_diffs {F E : Type*} [Field F] [Field E] [Algebra F E]
    {a : Fin 11 → E} (ha : IsBasisVector F a) :
    LinearIndependent F ![a 0 - a 10, a 4 - a 3, a 8 - a 7] := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hcoord : ∀ idx : Fin 11,
      ha.basis.repr (∑ i : Fin 3, c i • (![a 0 - a 10, a 4 - a 3, a 8 - a 7] i)) idx = 0 := by
    intro idx
    rw [hc, map_zero, Finsupp.zero_apply]
  have hc0 : c 0 = 0 := by
    have h0 := hcoord 0
    rw [Fin.sum_univ_three] at h0
    change ha.basis.repr
      (c 0 • (a 0 - a 10) + c 1 • (a 4 - a 3) + c 2 • (a 8 - a 7)) 0 = 0 at h0
    simp only [← ha.basis_apply, map_add, map_smul, map_sub, Module.Basis.repr_self,
      Finsupp.add_apply, Finsupp.smul_apply, Finsupp.sub_apply, smul_eq_mul,
      Finsupp.single_apply] at h0
    simpa using h0
  have hc1 : c 1 = 0 := by
    have h4 := hcoord 4
    rw [Fin.sum_univ_three] at h4
    change ha.basis.repr
      (c 0 • (a 0 - a 10) + c 1 • (a 4 - a 3) + c 2 • (a 8 - a 7)) 4 = 0 at h4
    simp only [← ha.basis_apply, map_add, map_smul, map_sub, Module.Basis.repr_self,
      Finsupp.add_apply, Finsupp.smul_apply, Finsupp.sub_apply, smul_eq_mul,
      Finsupp.single_apply] at h4
    simpa using h4
  have hc2 : c 2 = 0 := by
    have h8 := hcoord 8
    rw [Fin.sum_univ_three] at h8
    change ha.basis.repr
      (c 0 • (a 0 - a 10) + c 1 • (a 4 - a 3) + c 2 • (a 8 - a 7)) 8 = 0 at h8
    simp only [← ha.basis_apply, map_add, map_smul, map_sub, Module.Basis.repr_self,
      Finsupp.add_apply, Finsupp.smul_apply, Finsupp.sub_apply, smul_eq_mul,
      Finsupp.single_apply] at h8
    simpa using h8
  intro i
  fin_cases i
  · exact hc0
  · exact hc1
  · exact hc2

private lemma simplified_frob_cancel {F E : Type*} [Field F] [Fintype F] [Field E] [Algebra F E]
    {n : ℕ} (g' u x y : Fin n → E)
    (heq : FiniteField.mooreMatrix F E 4 g' * (FiniteField.mooreMatrix F E 4 x)ᵀ +
      partialCirculantMatrix 4 u * (FiniteField.mooreMatrix F E 4 y)ᵀ = 0)
    (r₀ s₀ : Fin 3) :
    ∑ j : Fin n,
      (cyclicShiftRight^[(r₀ : ℕ)] (frobPowVec F 1 u - cyclicShiftRight u)) j *
        frobPow F (s₀ : ℕ) (frobPow F 1 (y j)) = 0 := by
  have hrs := congrArg ⇑((FiniteField.frobeniusAlgHom F E) ^ (1 : ℕ))
    (congr_fun (congr_fun heq r₀.castSucc) s₀.castSucc)
  have hrs' := congr_fun (congr_fun heq r₀.succ) s₀.succ
  simp only [Matrix.add_apply, Matrix.zero_apply, map_zero] at hrs hrs'
  have hsub : ((FiniteField.frobeniusAlgHom F E) ^ 1)
      ((FiniteField.mooreMatrix F E 4 g' * (FiniteField.mooreMatrix F E 4 x)ᵀ)
          r₀.castSucc s₀.castSucc +
        (partialCirculantMatrix 4 u * (FiniteField.mooreMatrix F E 4 y)ᵀ)
          r₀.castSucc s₀.castSucc) -
      ((FiniteField.mooreMatrix F E 4 g' * (FiniteField.mooreMatrix F E 4 x)ᵀ) r₀.succ s₀.succ +
        (partialCirculantMatrix 4 u * (FiniteField.mooreMatrix F E 4 y)ᵀ) r₀.succ s₀.succ) =
      0 := by
    rw [hrs, hrs', sub_zero]
  have hgx_eq :
      ((FiniteField.frobeniusAlgHom F E) ^ 1)
        ((FiniteField.mooreMatrix F E 4 g' * (FiniteField.mooreMatrix F E 4 x)ᵀ)
          r₀.castSucc s₀.castSucc) =
      (FiniteField.mooreMatrix F E 4 g' * (FiniteField.mooreMatrix F E 4 x)ᵀ)
        r₀.succ s₀.succ := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, FiniteField.mooreMatrix_apply,
      Fin.val_castSucc, Fin.val_succ, map_sum, map_mul, ← frobPow_eq_frobeniusAlgHom_pow,
      ← frobPow_def, ← frobPow_succ]
  rw [map_add, hgx_eq] at hsub
  have huy_eq :
      ((FiniteField.frobeniusAlgHom F E) ^ 1)
        ((partialCirculantMatrix 4 u * (FiniteField.mooreMatrix F E 4 y)ᵀ)
          r₀.castSucc s₀.castSucc) -
      (partialCirculantMatrix 4 u * (FiniteField.mooreMatrix F E 4 y)ᵀ) r₀.succ s₀.succ = 0 := by
    linear_combination hsub
  rw [← huy_eq]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, partialCirculantMatrix_apply,
    FiniteField.mooreMatrix_apply, Fin.val_castSucc, Fin.val_succ, map_sum, map_mul,
    ← frobPow_eq_frobeniusAlgHom_pow, ← frobPow_def, ← frobPow_succ, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hshift_diff :
      (cyclicShiftRight^[(r₀ : ℕ)] (frobPowVec F 1 u - cyclicShiftRight u)) j =
        frobPow F 1 ((cyclicShiftRight^[(r₀ : ℕ)] u) j) -
          (cyclicShiftRight^[(r₀ : ℕ) + 1] u) j := by
    rw [iterate_cyclicShiftRight_sub, ← frobPowVec_one_iterate_cyclicShiftRight,
      ← Function.iterate_succ_apply]
    rfl
  have hy_pow :
      frobPow F ((s₀ : ℕ) + 1) (y j) =
        frobPow F (s₀ : ℕ) (frobPow F 1 (y j)) :=
    (frobPow_add F (s₀ : ℕ) 1 (y j)).symm
  rw [hshift_diff, sub_mul, hy_pow]

/-- **Intended-domain cryptographic-regime joint non-vacuity witness**: at
`(m, n, k, k', r) = (11, 8, 4, 2, 2)` over `ZMod 2` (satisfying the cryptographic equation bound
`m * k * (n - k) = 176 ≥ 176 = 2 * m * n`), there exist a degree-`11` finite field extension
`E / ZMod 2`, a normal basis vector `a : Fin 11 → E`, a valid Lau-Tan key pair
`(g, S, G, T, u, G_pub)` with `S ≠ 1`, `T ≠ 1`, and `g ≠ u` satisfying
`LinearizedSystemMinimalDimAssumption (ZMod 2) G_pub u a`, and valid encryption inputs
`(m_plain, m_s, e₁, e₂)` with `m_plain ≠ 0`, `e₁ ≠ 0`, and `e₂ ≠ 0` satisfying
`IsValidEncryptionChoice (ZMod 2) 2 m_plain m_s u e₁ e₂`. -/
theorem exists_intended_lauTan_attack_instance :
    ∃ (E : Type) (_ : Field E) (_ : Fintype E) (_ : Algebra (ZMod 2) E)
      (a : Fin 11 → E) (g u : Fin 8 → E) (S : Matrix (Fin 4) (Fin 4) E)
      (G G_pub : Matrix (Fin 4) (Fin 8) E) (T : Matrix (Fin 8) (Fin 8) (ZMod 2))
      (m_plain : Fin 2 → E) (m_s : Fin (4 - 2) → E) (e₁ e₂ : Fin 8 → E),
      Module.finrank (ZMod 2) E = 11 ∧
      IsLauTanParameterSet 11 8 4 2 2 ∧
      2 * 11 * 8 ≤ 11 * 4 * (8 - 4) ∧
      IsNormalBasisVector (ZMod 2) a ∧
      IsLauTanKeyPair (ZMod 2) g S G T u G_pub ∧
      S ≠ 1 ∧ T ≠ 1 ∧ g ≠ u ∧
      LinearizedSystemMinimalDimAssumption (ZMod 2) G_pub u a ∧
      m_plain ≠ 0 ∧ e₁ ≠ 0 ∧ e₂ ≠ 0 ∧
      IsValidEncryptionChoice (ZMod 2) 2 m_plain m_s u e₁ e₂ := by
  classical
  obtain ⟨E, hField, hFin, hAlg, hfin⟩ :=
    FiniteField.exists_finiteField_extension (ZMod 2) (n := 11) (by omega)
  let _ : Field E := hField
  let _ : Fintype E := hFin
  let _ : Algebra (ZMod 2) E := hAlg
  obtain ⟨α, hα⟩ := FiniteField.exists_isNormalElement (ZMod 2) E
  have hnorm0 :
      IsNormalBasisVector (ZMod 2)
        (normalBasisVector (ZMod 2) (Module.finrank (ZMod 2) E) α) :=
    isNormalBasisVector_normalBasisVector_of_isNormalElement (ZMod 2) hα
  let a : Fin 11 → E := normalBasisVector (ZMod 2) 11 α
  have ha_reindex :
      a = normalBasisVector (ZMod 2) (Module.finrank (ZMod 2) E) α ∘ finCongr hfin.symm := by
    ext j
    simp [a, normalBasisVector_apply, hfin]
  have ha_li : LinearIndependent (ZMod 2) a :=
    ha_reindex ▸ hnorm0.isBasisVector.linearIndependent.comp _ (finCongr hfin.symm).injective
  have ha_supp : RankMetric.colSupport (ZMod 2) E a = ⊤ := by
    rw [ha_reindex, RankMetric.colSupport_comp_equiv]
    exact hnorm0.isBasisVector.colSupport_eq_top
  have hα_ne : α ≠ 0 := by
    rintro rfl
    have htr := hα.trace_ne_zero (ZMod 2)
    rw [map_zero] at htr
    exact htr rfl
  have ha : IsNormalBasisVector (ZMod 2) a := ⟨⟨ha_li, ha_supp⟩, α, hα_ne, rfl⟩
  let emb_g : Fin 8 ↪ Fin 11 := ⟨Fin.castLE (by omega), Fin.castLE_injective _⟩
  let emb_u : Fin 8 ↪ Fin 11 := ⟨jumpIndices, jumpIndices_injective⟩
  let g : Fin 8 → E := a ∘ emb_g
  let u : Fin 8 → E := a ∘ emb_u
  have ha_wt : RankMetric.rankWeight (ZMod 2) E a = Fintype.card (Fin 11) := by
    simpa using ha.isBasisVector.rankWeight_eq
  have hg_wt : RankMetric.rankWeight (ZMod 2) E g = 8 := by
    simpa using RankMetric.rankWeight_comp_embedding_of_rankWeight_eq (ZMod 2) ha_wt emb_g
  have hu_wt : RankMetric.rankWeight (ZMod 2) E u = 8 := by
    simpa using RankMetric.rankWeight_comp_embedding_of_rankWeight_eq (ZMod 2) ha_wt emb_u
  have hgu_ne : g ≠ u := by
    intro hgu
    have h01 : a 0 = a 1 := congr_fun hgu 0
    exact absurd (ha_li.injective h01) (by decide)
  let γ : E := a 0
  have hγ_ne : γ ≠ 0 := ha_li.ne_zero 0
  let S : Matrix (Fin 4) (Fin 4) E :=
    Matrix.diagonal (fun i : Fin 4 ↦ frobPow (ZMod 2) (i : ℕ) γ)
  let S_inv : Matrix (Fin 4) (Fin 4) E :=
    Matrix.diagonal (fun i : Fin 4 ↦ (frobPow (ZMod 2) (i : ℕ) γ)⁻¹)
  have hS_unit : IsUnit S := by
    have hmul : S * S_inv = 1 := by
      dsimp only [S, S_inv]
      rw [Matrix.diagonal_mul_diagonal]
      have h1 : (fun i : Fin 4 ↦ frobPow (ZMod 2) (i : ℕ) γ *
          (frobPow (ZMod 2) (i : ℕ) γ)⁻¹) = fun _ ↦ 1 := by
        ext i
        exact mul_inv_cancel₀ (mt (frobPow_eq_zero_iff (ZMod 2) (i : ℕ)).mp hγ_ne)
      rw [h1, Matrix.diagonal_one]
    have hmul' : S_inv * S = 1 := by
      dsimp only [S, S_inv]
      rw [Matrix.diagonal_mul_diagonal]
      have h1 : (fun i : Fin 4 ↦ (frobPow (ZMod 2) (i : ℕ) γ)⁻¹ *
          frobPow (ZMod 2) (i : ℕ) γ) = fun _ ↦ 1 := by
        ext i
        exact inv_mul_cancel₀ (mt (frobPow_eq_zero_iff (ZMod 2) (i : ℕ)).mp hγ_ne)
      rw [h1, Matrix.diagonal_one]
    exact ⟨⟨S, S_inv, hmul, hmul'⟩, rfl⟩
  have hS_ne : S ≠ 1 := by
    intro hS1
    have h00 : a 0 = 1 := by simpa [S, γ] using congr_fun (congr_fun hS1 0) 0
    have h11 : frobPow (ZMod 2) 1 (a 0) = 1 := by
      simpa [S, γ] using congr_fun (congr_fun hS1 1) 1
    have hf0 : frobPow (ZMod 2) 1 (a 0) = a 10 := by
      simpa [a, cyclicShiftRight_apply] using frobPow_normalBasis_eleven hfin α 0
    rw [hf0] at h11
    exact absurd (ha_li.injective (h00.trans h11.symm)) (by decide)
  let σ : Equiv.Perm (Fin 8) := Equiv.swap 0 1
  let T : Matrix (Fin 8) (Fin 8) (ZMod 2) :=
    Matrix.of fun i j ↦ if σ i = j then 1 else 0
  have hT_unit : IsUnit T := by
    have hTT : T * T = 1 := by
      ext i k
      dsimp only [T, σ]
      simp only [Matrix.mul_apply, Matrix.of_apply, boole_mul, Finset.sum_ite_eq,
        Finset.mem_univ, ↓reduceIte, Equiv.swap_apply_self, Matrix.one_apply]
    exact ⟨⟨T, T, hTT, hTT⟩, rfl⟩
  have hT_ne : T ≠ 1 := by
    intro hT1
    have h01 := congr_fun (congr_fun hT1 0) 1
    simp [T, σ] at h01
  let G : Matrix (Fin 4) (Fin 8) E := FiniteField.mooreMatrix (ZMod 2) E 4 g
  let G_pub : Matrix (Fin 4) (Fin 8) E := lauTanPublicKeyMatrix (ZMod 2) S G u T
  have hparams : IsLauTanParameterSet 11 8 4 2 2 := by
    rw [isLauTanParameterSet_iff]
    omega
  have hkey : IsLauTanKeyPair (ZMod 2) g S G T u G_pub :=
    ⟨by omega, by omega, hg_wt, rfl, hS_unit, hT_unit, hu_wt, rfl⟩
  have hassump : LinearizedSystemMinimalDimAssumption (ZMod 2) G_pub u a := by
    rw [(linearizedSystemMinimalDimAssumption_iff_simplified hkey ha.isBasisVector).2]
    intro X Y hXY
    rw [mem_simplifiedLinearizedSolutionSpace_iff] at hXY
    dsimp only at hXY
    let x : Fin 8 → E := a ᵥ* X.map (algebraMap (ZMod 2) E)
    let y : Fin 8 → E := a ᵥ* Y.map (algebraMap (ZMod 2) E)
    have hSG : S * G = FiniteField.mooreMatrix (ZMod 2) E 4 (γ • g) := by
      dsimp only [S, G]
      simp_rw [frobPow_eq_frobeniusAlgHom_pow]
      exact RankMetric.diagonal_frobPow_mul_mooreMatrix (ZMod 2) 4 γ g
    have hXM :
        (X.map (algebraMap (ZMod 2) E))ᵀ * (FiniteField.mooreMatrix (ZMod 2) E (8 - 4) a)ᵀ =
          (FiniteField.mooreMatrix (ZMod 2) E 4 x)ᵀ := by
      change (X.map (algebraMap (ZMod 2) E))ᵀ *
          (FiniteField.mooreMatrix (ZMod 2) E 4 a)ᵀ = _
      rw [← Matrix.transpose_mul, RankMetric.mooreMatrix_mul_map_algebraMap]
    have hYM :
        (Y.map (algebraMap (ZMod 2) E))ᵀ * (FiniteField.mooreMatrix (ZMod 2) E (8 - 4) a)ᵀ =
          (FiniteField.mooreMatrix (ZMod 2) E 4 y)ᵀ := by
      change (Y.map (algebraMap (ZMod 2) E))ᵀ *
          (FiniteField.mooreMatrix (ZMod 2) E 4 a)ᵀ = _
      rw [← Matrix.transpose_mul, RankMetric.mooreMatrix_mul_map_algebraMap]
    rw [hSG, Matrix.mul_assoc _ _ (FiniteField.mooreMatrix (ZMod 2) E (8 - 4) a)ᵀ, hXM,
      Matrix.mul_assoc (partialCirculantMatrix 4 u) _ _, hYM] at hXY
    let β : Fin 3 → E := ![a 0 - a 10, a 4 - a 3, a 8 - a 7]
    have hβ_li : LinearIndependent (ZMod 2) β := linearIndependent_three_diffs ha.isBasisVector
    let b : Fin 8 → E := frobPowVec (ZMod 2) 1 u - cyclicShiftRight u
    have hb_eq : b = ![β 0, 0, 0, β 1, 0, 0, β 2, 0] := by
      ext j
      have hfrob_a : ∀ idx : Fin 11,
          frobPow (ZMod 2) 1 (a idx) = (cyclicShiftRight a) idx :=
        frobPow_normalBasis_eleven hfin α
      fin_cases j <;>
        simp [b, u, emb_u, jumpIndices, β, hfrob_a, cyclicShiftRight_apply]
    have hcancel := simplified_frob_cancel (γ • g) u x y hXY
    change ∀ r₀ s₀ : Fin 3,
      ∑ j : Fin 8,
        (cyclicShiftRight^[(r₀ : ℕ)] b) j *
          frobPow (ZMod 2) (s₀ : ℕ) (frobPow (ZMod 2) 1 (y j)) = 0
      at hcancel
    let w₀ : Fin 3 → E := fun i ↦ frobPow (ZMod 2) 1 (y (![0, 3, 6] i))
    have hw₀ : w₀ = 0 := by
      refine eq_zero_of_sum_mul_frobPow_eq_zero hβ_li fun s₀ ↦ ?_
      have h0 := hcancel 0 s₀
      rw [hb_eq] at h0
      simp only [Fin.sum_univ_eight, Fin.sum_univ_three] at h0 ⊢
      simpa [w₀] using h0
    let w₁ : Fin 3 → E := fun i ↦ frobPow (ZMod 2) 1 (y (![1, 4, 7] i))
    have hw₁ : w₁ = 0 := by
      refine eq_zero_of_sum_mul_frobPow_eq_zero hβ_li fun s₀ ↦ ?_
      have h1 := hcancel 1 s₀
      rw [hb_eq] at h1
      simp only [Fin.sum_univ_eight, Fin.sum_univ_three] at h1 ⊢
      simpa [w₁, cyclicShiftRight_apply] using h1
    let w₂ : Fin 3 → E := fun i ↦ frobPow (ZMod 2) 1 (y (![2, 5, 0] i))
    have hw₂ : w₂ = 0 := by
      refine eq_zero_of_sum_mul_frobPow_eq_zero hβ_li fun s₀ ↦ ?_
      have h2 := hcancel 2 s₀
      rw [hb_eq, Fin.val_two] at h2
      have hsh2 :
          cyclicShiftRight^[2] (![β 0, 0, 0, β 1, 0, 0, β 2, 0] : Fin 8 → E) =
            ![β 2, 0, β 0, 0, 0, β 1, 0, 0] := by
        ext j
        fin_cases j <;> simp [Function.iterate_succ_apply', cyclicShiftRight_apply]
      rw [hsh2, Fin.sum_univ_eight] at h2
      rw [Fin.sum_univ_three]
      dsimp [w₂] at h2 ⊢
      simp only [zero_mul, add_zero] at h2
      linear_combination h2
    have hy_zero : y = 0 := by
      ext j
      have hw0_i : ∀ i : Fin 3, y (![0, 3, 6] i) = 0 := fun i ↦
        (frobPow_eq_zero_iff (ZMod 2) 1).mp (congr_fun hw₀ i)
      have hw1_i : ∀ i : Fin 3, y (![1, 4, 7] i) = 0 := fun i ↦
        (frobPow_eq_zero_iff (ZMod 2) 1).mp (congr_fun hw₁ i)
      have hw2_i : ∀ i : Fin 3, y (![2, 5, 0] i) = 0 := fun i ↦
        (frobPow_eq_zero_iff (ZMod 2) 1).mp (congr_fun hw₂ i)
      fin_cases j
      · exact hw0_i 0
      · exact hw1_i 0
      · exact hw2_i 0
      · exact hw0_i 1
      · exact hw1_i 1
      · exact hw2_i 1
      · exact hw0_i 2
      · exact hw1_i 2
    have hMY0 : FiniteField.mooreMatrix (ZMod 2) E 4 a * Y.map (algebraMap (ZMod 2) E) = 0 := by
      rw [RankMetric.mooreMatrix_mul_map_algebraMap]
      change FiniteField.mooreMatrix (ZMod 2) E 4 y = 0
      rw [hy_zero]
      ext r c
      simp
    exact (mooreMatrix_mul_map_eq_zero_iff (by omega : 1 ≤ 4) ha.isBasisVector Y).mp hMY0
  let m_plain : Fin 2 → E := ![1, 0]
  let m_s : Fin (4 - 2) → E := 0
  let e₁ : Fin 8 → E := Pi.single 0 1
  let e₂ : Fin 8 → E := Pi.single 1 1
  have hm_ne : m_plain ≠ 0 := fun h ↦
    one_ne_zero (α := E) (by simpa [m_plain] using congr_fun h (0 : Fin 2))
  have he₁_ne : e₁ ≠ 0 := fun h ↦
    one_ne_zero (α := E) (by simpa [e₁] using congr_fun h (0 : Fin 8))
  have he₂_ne : e₂ ≠ 0 := fun h ↦
    one_ne_zero (α := E) (by simpa [e₂] using congr_fun h (1 : Fin 8))
  have hjoin_mul : joinMessage m_plain m_s ᵥ* partialCirculantMatrix 4 u = u := by
    ext j
    rw [Matrix.vecMul, dotProduct, Fin.sum_univ_four]
    have hj0 : joinMessage m_plain m_s 0 = 1 := by
      rw [joinMessage_apply_lt m_plain m_s (by decide : ((0 : Fin 4) : ℕ) < 2)]
      rfl
    have hj1 : joinMessage m_plain m_s 1 = 0 := by
      rw [joinMessage_apply_lt m_plain m_s (by decide : ((1 : Fin 4) : ℕ) < 2)]
      rfl
    have hj2 : joinMessage m_plain m_s 2 = 0 :=
      joinMessage_apply_ge m_plain m_s (by decide : 2 ≤ ((2 : Fin 4) : ℕ))
    have hj3 : joinMessage m_plain m_s 3 = 0 :=
      joinMessage_apply_ge m_plain m_s (by decide : 2 ≤ ((3 : Fin 4) : ℕ))
    rw [hj0, hj1, hj2, hj3]
    simp
  have hchoice : IsValidEncryptionChoice (ZMod 2) 2 m_plain m_s u e₁ e₂ := by
    rw [isValidEncryptionChoice_iff, hjoin_mul, hu_wt,
      rankWeight_single_one_eq_one (ZMod 2) (0 : Fin 8),
      rankWeight_single_one_eq_one (ZMod 2) (1 : Fin 8)]
    omega
  exact ⟨E, hField, hFin, hAlg, a, g, u, S, G, G_pub, T, m_plain, m_s, e₁, e₂,
    hfin, hparams, by omega, ha, hkey, hS_ne, hT_ne, hgu_ne, hassump, hm_ne, he₁_ne, he₂_ne,
    hchoice⟩

end CryptographicRegimeNonVacuity

end Papers.arxiv_2112_15466
