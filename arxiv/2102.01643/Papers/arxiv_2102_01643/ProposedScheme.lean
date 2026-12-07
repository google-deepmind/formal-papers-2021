module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xiang Zhang, Kai Wan, Hua Sun, Mingyue Ji, and Giuseppe Caire, "A New Design of Cache-aided
Multiuser Private Information Retrieval with Uncoded Prefetching", arXiv:2102.01643 (v2),
https://arxiv.org/abs/2102.01643. Original paper copyright (c) 2021 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2102_01643.Defs
public import Papers.arxiv_2102_01643.LoadCurves

import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# General Achievable Schemes for Cache-Aided Multiuser PIR (`K = 2`)

Formalization of Section V (``) of Zhang, Wan, Sun, Ji, and Caire,
*A New Design of Cache-aided Multiuser Private Information Retrieval with Uncoded Prefetching*
(`arXiv:2102.01643v2`).

## Main declarations

- `Papers.arxiv_2102_01643.yMatrix`, `Papers.arxiv_2102_01643.det_yMatrix`,
  `Papers.arxiv_2102_01643.isUnit_yMatrix`, `Papers.arxiv_2102_01643.yRowVec`,
  `Papers.arxiv_2102_01643.yRowVec_injective`: full-rank binary generator matrix `Y_n` and its
  distinct row prefixes.
- `Papers.arxiv_2102_01643.MsgIdx`, `Papers.arxiv_2102_01643.msgIdxEquiv`,
  `Papers.arxiv_2102_01643.ProposedCache`, `Papers.arxiv_2102_01643.proposedScheme`:
  message splitting into `binom(Ku, t)` blocks of size `N - 1` and `binom(Ku, t + 1)` extra bits,
  MAN-style uncoded cache placement, and private linear-combination delivery scheme.
- `Papers.arxiv_2102_01643.proposedScheme_isUncodedPrefetching`,
  `Papers.arxiv_2102_01643.proposedScheme_hasMemoryAtMost`,
  `Papers.arxiv_2102_01643.proposedScheme_isPrivate`,
  `Papers.arxiv_2102_01643.proposedScheme_isDecodable`,
  `Papers.arxiv_2102_01643.proposedScheme_load_le`: verification of uncoded prefetching, memory
  budget `M_t`, database-wise privacy, two-step deterministic decoding, and normalized load.
- `Papers.arxiv_2102_01643.zeroCacheScheme`, `Papers.arxiv_2102_01643.fullCacheScheme`,
  `Papers.arxiv_2102_01643.naiveCornerScheme`,
  `Papers.arxiv_2102_01643.corner_isExactAchievable`: endpoint schemes `(0, 2)` and `(2, 0)`,
  naive shared-cache scheme achieving `(M_t, 2 - M_t)`, and exact achievability of `(M_t, R_t)`.

## Source correspondence

Corresponds to `Uncoded_MuPIR_ISIT_arXIV_v1.tex` (`arXiv:2102.01643v2`):
- Section III (`` proof sketch): `zeroCacheScheme`, `fullCacheScheme`,
  `naiveCornerScheme`, `corner_isExactAchievable`.
- Section V (``, Eqs. (11)–(16), ``,
  ``): `yMatrix`, `yRowVec`, `MsgIdx`, `proposedScheme`,
  `proposedScheme_isUncodedPrefetching`, `proposedScheme_hasMemoryAtMost`,
  `proposedScheme_isPrivate`, `proposedScheme_isDecodable`, `proposedScheme_load_le`.

## Formalization Notes

None in this module.
-/

public section

noncomputable section

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2102_01643

/-! ### 1. Generator Matrix `Y_n` and Row Vectors -/

/-- Full-rank binary matrix `Y_n = [I_{n-1}, 1^T; 0, 1]` over `ZMod 2`. -/
def yMatrix (n : ℕ) : Matrix (Fin n) (Fin n) (ZMod 2) :=
  Matrix.of fun i j ↦ if i = j ∨ j.val = n - 1 then 1 else 0

lemma yMatrix_def (n : ℕ) :
    yMatrix n = Matrix.of fun i j ↦ if i = j ∨ j.val = n - 1 then 1 else 0 := (rfl)

@[simp, grind =] lemma yMatrix_apply (n : ℕ) (i j : Fin n) :
    yMatrix n i j = if i = j ∨ j.val = n - 1 then 1 else 0 := (rfl)

/-- `yMatrix n` is upper triangular (`BlockTriangular id`). -/
theorem isUpperTriangular_yMatrix (n : ℕ) : (yMatrix n).BlockTriangular id := by
  intro i j hij
  rw [yMatrix_apply]
  refine ite_eq_right (fun h ↦ ?_)
  rcases h with rfl | hlast
  · exact (lt_irrefl _ hij).elim
  · have hi : i.val < n := i.isLt
    have hj : j.val < i.val := hij
    omega

/-- Determinant of `yMatrix n` is `1` over `ZMod 2`. -/
theorem det_yMatrix (n : ℕ) : (yMatrix n).det = 1 := by
  rw [Matrix.det_of_isUpperTriangular (isUpperTriangular_yMatrix n)]
  simp [yMatrix_apply]

/-- `yMatrix n` is invertible (`IsUnit`) over `ZMod 2` for every `n`. -/
theorem isUnit_yMatrix (n : ℕ) : IsUnit (yMatrix n) :=
  (Matrix.isUnit_iff_isUnit_det (yMatrix n)).mpr (by rw [det_yMatrix]; exact isUnit_one)

/-- First `N - 1` entries of row `r` of `Y_N`, belonging to `Fin (N - 1) → ZMod 2`. -/
def yRowVec (N : ℕ) (r : Fin N) : Fin (N - 1) → ZMod 2 :=
  if h : r.val < N - 1 then
    Pi.single (M := fun _ : Fin (N - 1) ↦ ZMod 2) ⟨r.val, h⟩ 1
  else 0

lemma yRowVec_def (N : ℕ) (r : Fin N) :
    yRowVec N r =
      if h : r.val < N - 1 then
        Pi.single (M := fun _ : Fin (N - 1) ↦ ZMod 2) ⟨r.val, h⟩ 1
      else 0 := (rfl)

@[simp, grind =] lemma yRowVec_apply (N : ℕ) (r : Fin N) (b : Fin (N - 1)) :
    yRowVec N r b = if r.val = b.val then 1 else 0 := by
  rw [yRowVec_def]
  split_ifs with h1 h2
  · have hb : b = ⟨r.val, h1⟩ := Fin.ext h2.symm
    subst hb
    simp
  · have hne : b ≠ ⟨r.val, h1⟩ := fun h ↦ h2 (congrArg Fin.val h).symm
    simp [hne]
  · exfalso
    have hb : b.val < N - 1 := b.isLt
    omega
  · simp

/-- Distinct rows `r₁ ≠ r₂` of `Y_N` have distinct first `N - 1` prefixes for `2 ≤ N`. -/
theorem yRowVec_injective {N : ℕ} (hN : 2 ≤ N) : Function.Injective (yRowVec N) := by
  intro r₁ r₂ hr
  by_cases h1 : r₁.val < N - 1
  · have hval := congrFun hr ⟨r₁.val, h1⟩
    rw [yRowVec_apply, yRowVec_apply, ite_eq_left rfl] at hval
    by_cases h2 : r₂.val = r₁.val
    · exact Fin.ext h2.symm
    · rw [ite_eq_right h2] at hval
      exact absurd hval one_ne_zero
  · by_cases h2 : r₂.val < N - 1
    · have hval := congrFun hr ⟨r₂.val, h2⟩
      rw [yRowVec_apply, yRowVec_apply, ite_eq_left rfl] at hval
      have hne : r₁.val ≠ r₂.val := fun heq ↦ h1 (heq ▸ h2)
      rw [ite_eq_right hne] at hval
      exact absurd hval.symm one_ne_zero
    · have hr1 : r₁.val = N - 1 := by have := r₁.isLt; omega
      have hr2 : r₂.val = N - 1 := by have := r₂.isLt; omega
      exact Fin.ext (hr1.trans hr2.symm)

private lemma yMatrix_submatrix_mulVec {N : ℕ} (hN : 2 ≤ N) (π : Equiv.Perm (Fin N))
    (v : Fin (N - 1) → ZMod 2) (e : ZMod 2) (n : Fin N) :
    Matrix.mulVec ((yMatrix N).submatrix π id)
      (fun j : Fin N ↦ if hj : j.val < N - 1 then v ⟨j.val, hj⟩ else e) n =
      (∑ b : Fin (N - 1), yRowVec N (π n) b * v b) + e := by
  let x : Fin N → ZMod 2 := fun j ↦ if hj : j.val < N - 1 then v ⟨j.val, hj⟩ else e
  have hN1 : (N - 1) + 1 = N := by omega
  let eqv : Fin ((N - 1) + 1) ≃ Fin N := finCongr hN1
  change (∑ j : Fin N, yMatrix N (π n) j * x j) =
    (∑ b : Fin (N - 1), yRowVec N (π n) b * v b) + e
  rw [← eqv.sum_comp, Fin.sum_univ_castSucc]
  congr 1
  · refine Finset.sum_congr rfl fun b _ ↦ ?_
    have hval : (eqv b.castSucc).val = b.val := rfl
    have hlt : (eqv b.castSucc).val < N - 1 := hval ▸ b.isLt
    have hne : (eqv b.castSucc).val ≠ N - 1 := by omega
    have hx : x (eqv b.castSucc) = v b := by
      simp only [x, hlt, ↓reduceDIte]
      rfl
    have hy : yMatrix N (π n) (eqv b.castSucc) = yRowVec N (π n) b := by
      rw [yMatrix_apply, yRowVec_apply]
      have heq_iff : (π n = eqv b.castSucc ∨ (eqv b.castSucc).val = N - 1) ↔
          (π n).val = b.val := by
        constructor
        · rintro (h | h)
          · exact (congrArg Fin.val h).trans hval
          · exact absurd h hne
        · intro h
          left
          exact Fin.ext (h.trans hval.symm)
      by_cases hcond : (π n).val = b.val
      · rw [ite_eq_left (heq_iff.mpr hcond), ite_eq_left hcond]
      · rw [ite_eq_right (mt heq_iff.mp hcond), ite_eq_right hcond]
    rw [hx, hy]
  · have hval : (eqv (Fin.last (N - 1))).val = N - 1 := rfl
    have hnlt : ¬ (eqv (Fin.last (N - 1))).val < N - 1 := by omega
    have hy : yMatrix N (π n) (eqv (Fin.last (N - 1))) = 1 := by
      rw [yMatrix_apply, ite_eq_left (Or.inr hval)]
    have hx : x (eqv (Fin.last (N - 1))) = e := by
      simp only [x, hnlt, ↓reduceDIte]
    rw [hy, hx, one_mul]

private lemma det_yMatrix_submatrix {N : ℕ} (π : Equiv.Perm (Fin N)) :
    ((yMatrix N).submatrix π id).det = 1 := by
  rw [Matrix.det_permute, det_yMatrix, mul_one]
  rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h
  · simp [h]
  · simp [h]

/-! ### 2. Message Splitting and Cache Placement -/

/-- Message coordinate index: either a block bit `(T, b)` for `|T| = t`, `b < N - 1`, or an
extra bit `S` for `|S| = t + 1`. -/
abbrev MsgIdx (Ku N t : ℕ) : Type :=
  ({ T : Finset (Fin Ku) // T.card = t } × Fin (N - 1)) ⊕
    { S : Finset (Fin Ku) // S.card = t + 1 }

private lemma card_powersetCard_subtype (Ku k : ℕ) :
    Fintype.card { T : Finset (Fin Ku) // T.card = k } = Nat.choose Ku k := by
  let e : { T : Finset (Fin Ku) // T.card = k } ≃
      ((Finset.univ : Finset (Fin Ku)).powersetCard k) :=
    { toFun := fun T ↦ ⟨T.1, Finset.mem_powersetCard_univ.mpr T.2⟩
      invFun := fun T ↦ ⟨T.1, Finset.mem_powersetCard_univ.mp T.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Fintype.card_congr e, Fintype.card_coe, Finset.card_powersetCard, Finset.card_fin]

private lemma card_powersetCard_mem_subtype {Ku t : ℕ} (ht : 1 ≤ t) (u : Fin Ku) :
    Fintype.card { T : Finset (Fin Ku) // T.card = t ∧ u ∈ T } =
      Nat.choose (Ku - 1) (t - 1) := by
  let e : { T : Finset (Fin Ku) // T.card = t ∧ u ∈ T } ≃
      ((Finset.univ.erase u).powersetCard (t - 1)) :=
    { toFun := fun T ↦ ⟨T.1.erase u, Finset.mem_powersetCard.mpr
        ⟨Finset.erase_subset_erase _ (Finset.subset_univ _),
          by rw [Finset.card_erase_of_mem T.2.2, T.2.1]⟩⟩
      invFun := fun T ↦ ⟨insert u T.1, by
        have hmem := Finset.mem_powersetCard.mp T.2
        have hu : u ∉ T.1 := fun hu_mem ↦ (Finset.mem_erase.mp (hmem.1 hu_mem)).1 rfl
        refine ⟨?_, Finset.mem_insert_self _ _⟩
        rw [Finset.card_insert_of_notMem hu, hmem.2]
        omega⟩
      left_inv := fun T ↦ Subtype.ext (Finset.insert_erase T.2.2)
      right_inv := fun T ↦ Subtype.ext (Finset.erase_insert (fun hu_mem ↦
        (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp T.2).1 hu_mem)).1 rfl)) }
  rw [Fintype.card_congr e, Fintype.card_coe, Finset.card_powersetCard,
    Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_fin]

/-- Total number of bits per message `L_t = C(Ku, t) * (N - 1) + C(Ku, t + 1)`. -/
lemma card_msgIdx (Ku N t : ℕ) :
    Fintype.card (MsgIdx Ku N t) = Nat.choose Ku t * (N - 1) + Nat.choose Ku (t + 1) := by
  rw [Fintype.card_sum, Fintype.card_prod, card_powersetCard_subtype, card_powersetCard_subtype,
    Fintype.card_fin]

/-- Canonical equivalence between structured message coordinates `MsgIdx Ku N t` and `Fin L_t`. -/
def msgIdxEquiv (Ku N t : ℕ) :
    MsgIdx Ku N t ≃ Fin (Nat.choose Ku t * (N - 1) + Nat.choose Ku (t + 1)) :=
  Fintype.equivFinOfCardEq (card_msgIdx Ku N t)

private def blockIdx {Ku N t : ℕ} (T : { T : Finset (Fin Ku) // T.card = t })
    (b : Fin (N - 1)) : Fin (Nat.choose Ku t * (N - 1) + Nat.choose Ku (t + 1)) :=
  msgIdxEquiv Ku N t (Sum.inl (T, b))

private def extraIdx {Ku N t : ℕ} (S : { S : Finset (Fin Ku) // S.card = t + 1 }) :
    Fin (Nat.choose Ku t * (N - 1) + Nat.choose Ku (t + 1)) :=
  msgIdxEquiv Ku N t (Sum.inr S)

/-- Cache alphabet of user `u` in the proposed scheme: `C(Ku - 1, t - 1)` blocks of length
`N - 1` for each of the two messages. -/
abbrev ProposedCache (Ku N t : ℕ) (u : Fin Ku) : Type :=
  (Fin 2 × { T : Finset (Fin Ku) // T.card = t ∧ u ∈ T } × Fin (N - 1)) → ZMod 2

/-- Query alphabet sent to each database `n`: for each `(t + 1)`-subset `S`, each `u ∈ S`, and
each message `k ∈ {0, 1}`, a row vector in `Fin (N - 1) → ZMod 2`. -/
abbrev ProposedQuery (Ku N t : ℕ) : Type :=
  ∀ (S : { S : Finset (Fin Ku) // S.card = t + 1 }), S.1 → Fin 2 → Fin (N - 1) → ZMod 2

/-- Answer alphabet returned by database `n`: 1 bit per `S` for `n < N - 1`, and 2 bits per `S`
for `n = N - 1`. -/
abbrev ProposedAnswer (Ku N t : ℕ) (n : Fin N) : Type :=
  { S : Finset (Fin Ku) // S.card = t + 1 } → Fin (if n.val < N - 1 then 1 else 2) → ZMod 2

/-- Private query randomness: for each `(S, u)`, an independent pair `(r_{S,u}, π_{S,u})` in
`Fin N × Equiv.Perm (Fin N)`. -/
abbrev ProposedQueryRand (Ku N t : ℕ) : Type :=
  ∀ (S : { S : Finset (Fin Ku) // S.card = t + 1 }), S.1 → (Fin N × Equiv.Perm (Fin N))

/-! ### 3. Proposed General Scheme Construction -/

private def eraseMem {Ku t : ℕ} (S : { S : Finset (Fin Ku) // S.card = t + 1 }) (u : S.1) :
    { T : Finset (Fin Ku) // T.card = t } :=
  ⟨S.1.erase u.1, by rw [Finset.card_erase_of_mem u.2, S.2]; omega⟩

private def singleComb {Ku N t : ℕ} (q : ProposedQuery Ku N t)
    (w : Fin 2 → Fin (Nat.choose Ku t * (N - 1) + Nat.choose Ku (t + 1)) → ZMod 2)
    (S : { S : Finset (Fin Ku) // S.card = t + 1 }) (k : Fin 2) : ZMod 2 :=
  (∑ u : S.1, ∑ b : Fin (N - 1), q S u k b * w k (blockIdx (eraseMem S u) b)) +
    w k (extraIdx S)

private def proposedCacheFn (Ku N t : ℕ) (u : Fin Ku)
    (w : Fin 2 → Fin (Nat.choose Ku t * (N - 1) + Nat.choose Ku (t + 1)) → ZMod 2) :
    ProposedCache Ku N t u :=
  fun ⟨k, T, b⟩ ↦ w k (blockIdx ⟨T.1, T.2.1⟩ b)

private def proposedQueryFn (Ku N t : ℕ) (θ : Fin Ku → Fin 2) (r : ProposedQueryRand Ku N t)
    (n : Fin N) : ProposedQuery Ku N t :=
  fun S u k ↦ yRowVec N (if k = θ u.1 then (r S u).2 n else (r S u).1)

private def proposedAnswerFn (Ku N t : ℕ) (n : Fin N) (q : ProposedQuery Ku N t)
    (w : Fin 2 → Fin (Nat.choose Ku t * (N - 1) + Nat.choose Ku (t + 1)) → ZMod 2) :
    ProposedAnswer Ku N t n :=
  fun S j ↦
    if h : n.val < N - 1 then
      singleComb q w S 0 + singleComb q w S 1
    else
      singleComb q w S ⟨j.val, by
        have hj := j.isLt
        simp only [h, ↓reduceIte] at hj
        exact hj⟩

/-- General achievable MuPIR scheme for `K = 2`, `Ku` users, `N ≥ 2` databases, and caching
parameter `t`. -/
def proposedScheme (Ku N t : ℕ) (hN : 2 ≤ N) : PrivateRetrievalScheme 2 Ku N where
  msgLen := Nat.choose Ku t * (N - 1) + Nat.choose Ku (t + 1)
  Cache := ProposedCache Ku N t
  Query := fun _ ↦ ProposedQuery Ku N t
  Answer := ProposedAnswer Ku N t
  QueryRand := ProposedQueryRand Ku N t
  measurableQueryRand := ⊤
  singletonQueryRand := @MeasurableSingletonClass.mk _ ⊤ (fun _ ↦ trivial)
  queryPMF :=
    let _ : Nonempty (ProposedQueryRand Ku N t) := ⟨fun _ _ ↦ (⟨0, by omega⟩, 1)⟩
    PMF.uniformFintype (ProposedQueryRand Ku N t)
  cacheFn := proposedCacheFn Ku N t
  queryFn := proposedQueryFn Ku N t
  answerFn := proposedAnswerFn Ku N t

lemma proposedScheme_msgLen (Ku N t : ℕ) (hN : 2 ≤ N) :
    (proposedScheme Ku N t hN).msgLen = Nat.choose Ku t * (N - 1) + Nat.choose Ku (t + 1) :=
  (rfl)

private lemma proposedScheme_queryPMF_eq (Ku N t : ℕ) (hN : 2 ≤ N) :
    (proposedScheme Ku N t hN).queryPMF =
      @PMF.uniformFintype (ProposedQueryRand Ku N t) inferInstance
        ⟨fun _ _ ↦ (⟨0, by omega⟩, 1)⟩ := (rfl)

private lemma proposedScheme_cacheFn_eq (Ku N t : ℕ) (hN : 2 ≤ N) :
    (proposedScheme Ku N t hN).cacheFn = proposedCacheFn Ku N t := (rfl)

private lemma proposedScheme_queryFn_eq (Ku N t : ℕ) (hN : 2 ≤ N) :
    (proposedScheme Ku N t hN).queryFn = proposedQueryFn Ku N t := (rfl)

private lemma proposedScheme_answerFn_eq (Ku N t : ℕ) (hN : 2 ≤ N) :
    (proposedScheme Ku N t hN).answerFn = proposedAnswerFn Ku N t := (rfl)

/-! ### 4. Verification of Uncoded Prefetching, Memory, Privacy, Decoding, and Load -/

/-- `proposedScheme` uses uncoded prefetching. -/
theorem proposedScheme_isUncodedPrefetching (Ku N t : ℕ) (hN : 2 ≤ N) :
    (proposedScheme Ku N t hN).IsUncodedPrefetching := by
  rw [PrivateRetrievalScheme.isUncodedPrefetching_def]
  intro u
  let L := Nat.choose Ku t * (N - 1) + Nat.choose Ku (t + 1)
  let I := Fin 2 × { T : Finset (Fin Ku) // T.card = t ∧ u ∈ T } × Fin (N - 1)
  let coordMap : I → Fin 2 × Fin L := fun ⟨k, T, b⟩ ↦ (k, blockIdx ⟨T.1, T.2.1⟩ b)
  have hinj : Function.Injective coordMap := by
    rintro ⟨k₁, T₁, b₁⟩ ⟨k₂, T₂, b₂⟩ h
    simp only [coordMap, Prod.mk.injEq] at h
    rcases h with ⟨rfl, hb⟩
    have hsum : Sum.inl (⟨T₁.1, T₁.2.1⟩, b₁) =
        (Sum.inl (⟨T₂.1, T₂.2.1⟩, b₂) : MsgIdx Ku N t) :=
      (msgIdxEquiv Ku N t).injective hb
    simp only [Sum.inl.injEq, Prod.mk.injEq, Subtype.mk.injEq] at hsum
    rcases hsum with ⟨hT, rfl⟩
    have hT' : T₁ = T₂ := Subtype.ext hT
    subst hT'
    rfl
  let coords : Finset (Fin 2 × Fin L) := Finset.univ.image coordMap
  let eIdx : I ≃ coords :=
    { toFun := fun x ↦ ⟨coordMap x, Finset.mem_image_of_mem coordMap (Finset.mem_univ x)⟩
      invFun := fun y ↦ Classical.choose (Finset.mem_image.mp y.2)
      left_inv := fun x ↦ hinj (Classical.choose_spec
        (Finset.mem_image.mp (Finset.mem_image_of_mem coordMap (Finset.mem_univ x)))).2
      right_inv := fun y ↦ Subtype.ext (Classical.choose_spec (Finset.mem_image.mp y.2)).2 }
  refine ⟨coords, Equiv.arrowCongr eIdx (Equiv.refl (ZMod 2)), fun w y ↦ ?_⟩
  change proposedCacheFn Ku N t u w (eIdx.symm y) = w y.1.1 y.1.2
  have hspec : coordMap (eIdx.symm y) = y.1 :=
    (Classical.choose_spec (Finset.mem_image.mp y.2)).2
  rcases hidx : eIdx.symm y with ⟨k, T, b⟩
  have hspec' : coordMap ⟨k, T, b⟩ = y.1 := hidx ▸ hspec
  rw [← hspec']
  rfl

/-- `proposedScheme` satisfies the cache memory constraint `M_t = cornerMemory 2 Ku N t`. -/
theorem proposedScheme_hasMemoryAtMost {Ku N t : ℕ} (hN : 2 ≤ N) (ht1 : 1 ≤ t)
    (ht2 : t + 1 ≤ Ku) :
    (proposedScheme Ku N t hN).HasMemoryAtMost (cornerMemory 2 Ku N t) := by
  apply PrivateRetrievalScheme.hasMemoryAtMost_of_cache_equiv_bits
  intro u
  let c : ℕ := 2 * Nat.choose (Ku - 1) (t - 1) * (N - 1)
  have hcard : Fintype.card
      (Fin 2 × { T : Finset (Fin Ku) // T.card = t ∧ u ∈ T } × Fin (N - 1)) = c := by
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin,
      card_powersetCard_mem_subtype ht1 u, Fintype.card_fin]
    ring
  refine ⟨c, ?_, ⟨Equiv.arrowCongr (Fintype.equivFinOfCardEq hcard) (Equiv.refl (ZMod 2))⟩⟩
  rw [cornerMemory_def, proposedScheme_msgLen]
  have hden : (0 : ℝ) < ((Nat.choose Ku t * (N - 1) + Nat.choose Ku (t + 1) : ℕ) : ℝ) := by
    exact_mod_cast cornerDenom_pos ht2 hN
  rw [div_mul_cancel₀ _ hden.ne']

private abbrev RawPairType (Ku N t : ℕ) : Type :=
  ∀ (S : { S : Finset (Fin Ku) // S.card = t + 1 }), S.1 → (Fin N × Fin N)

private lemma queryPMF_map_proj {Ku N t : ℕ} (hN : 2 ≤ N) (n : Fin N) :
    let _ : Nonempty (ProposedQueryRand Ku N t) := ⟨fun _ _ ↦ (⟨0, by omega⟩, 1)⟩
    let _ : Nonempty (RawPairType Ku N t) := ⟨fun _ _ ↦ (⟨0, by omega⟩, ⟨0, by omega⟩)⟩
    (PMF.uniformFintype (ProposedQueryRand Ku N t)).map
      (fun r S u ↦ ((r S u).1, (r S u).2 n)) =
      PMF.uniformFintype (RawPairType Ku N t) := by
  let _ : Nonempty (ProposedQueryRand Ku N t) := ⟨fun _ _ ↦ (⟨0, by omega⟩, 1)⟩
  let _ : Nonempty (RawPairType Ku N t) := ⟨fun _ _ ↦ (⟨0, by omega⟩, ⟨0, by omega⟩)⟩
  let proj : ProposedQueryRand Ku N t → RawPairType Ku N t :=
    fun r S u ↦ ((r S u).1, (r S u).2 n)
  let μ := (PMF.uniformFintype (ProposedQueryRand Ku N t)).map proj
  have hconst : ∀ g₁ g₂ : RawPairType Ku N t, μ g₂ = μ g₁ := by
    intro g₁ g₂
    let e : ProposedQueryRand Ku N t ≃ ProposedQueryRand Ku N t :=
      { toFun := fun r S u ↦
          (Equiv.swap (g₁ S u).1 (g₂ S u).1 (r S u).1,
           Equiv.swap (g₁ S u).2 (g₂ S u).2 * (r S u).2)
        invFun := fun r S u ↦
          (Equiv.swap (g₁ S u).1 (g₂ S u).1 (r S u).1,
           Equiv.swap (g₁ S u).2 (g₂ S u).2 * (r S u).2)
        left_inv := fun r ↦ by
          ext S u x <;> simp
        right_inv := fun r ↦ by
          ext S u x <;> simp }
    have hiff : ∀ r : ProposedQueryRand Ku N t, g₂ = proj (e r) ↔ g₁ = proj r := by
      intro r
      constructor <;> intro h <;> ext S u
      · have hS := congrArg Prod.fst (congrFun (congrFun h S) u)
        dsimp only [proj, e, Equiv.coe_fn_mk] at hS
        have hsw : Equiv.swap (g₁ S u).1 (g₂ S u).1 (r S u).1 =
            Equiv.swap (g₁ S u).1 (g₂ S u).1 (g₁ S u).1 :=
          hS.symm.trans (Equiv.swap_apply_left _ _).symm
        dsimp only [proj]
        exact congrArg Fin.val ((Equiv.swap (g₁ S u).1 (g₂ S u).1).injective hsw).symm
      · have hS := congrArg Prod.snd (congrFun (congrFun h S) u)
        dsimp only [proj, e, Equiv.coe_fn_mk] at hS
        rw [Equiv.Perm.mul_apply] at hS
        have hsw : Equiv.swap (g₁ S u).2 (g₂ S u).2 ((r S u).2 n) =
            Equiv.swap (g₁ S u).2 (g₂ S u).2 (g₁ S u).2 :=
          hS.symm.trans (Equiv.swap_apply_left _ _).symm
        dsimp only [proj]
        exact congrArg Fin.val ((Equiv.swap (g₁ S u).2 (g₂ S u).2).injective hsw).symm
      · have hS := congrArg Prod.fst (congrFun (congrFun h S) u)
        dsimp only [proj, e, Equiv.coe_fn_mk] at hS ⊢
        rw [← hS, Equiv.swap_apply_left]
      · have hS := congrArg Prod.snd (congrFun (congrFun h S) u)
        dsimp only [proj, e, Equiv.coe_fn_mk] at hS ⊢
        rw [Equiv.Perm.mul_apply, ← hS, Equiv.swap_apply_left]
    simp only [μ, PMF.map_apply, tsum_fintype]
    rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp only [PMF.uniformFintype_apply]
    congr 1
    exact propext (hiff r)
  let g₀ : RawPairType Ku N t := fun _ _ ↦ (⟨0, by omega⟩, ⟨0, by omega⟩)
  have hmul : (Fintype.card (RawPairType Ku N t) : ℝ≥0∞) * μ g₀ = 1 := by
    rw [← Finset.card_univ, ← nsmul_eq_mul, ← Finset.sum_const]
    exact (Finset.sum_congr rfl fun g _ ↦ (hconst g₀ g).symm).trans
      ((tsum_fintype fun g ↦ μ g).symm.trans μ.tsum_coe)
  have hval0 : μ g₀ = (Fintype.card (RawPairType Ku N t) : ℝ≥0∞)⁻¹ := by
    rw [← one_mul (Fintype.card (RawPairType Ku N t) : ℝ≥0∞)⁻¹, ← hmul, mul_comm, ← mul_assoc,
      ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
        (ENNReal.natCast_ne_top _), one_mul]
  ext g
  rw [hconst g₀ g, hval0, PMF.uniformFintype_apply]

private lemma map_uniformFintype_equiv {α : Type*} [Fintype α] [Nonempty α] (e : α ≃ α) :
    (PMF.uniformFintype α).map e = PMF.uniformFintype α := by
  ext y
  rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single (e.symm y)]
  · simp [PMF.uniformFintype_apply]
  · intro x _ hx
    have hne : y ≠ e x := fun heq ↦ hx (e.injective (by simp [heq]))
    simp [hne]
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

/-- `proposedScheme` preserves database-wise demand privacy for every `demandPMF`. -/
theorem proposedScheme_isPrivate {Ku N t : ℕ} (hN : 2 ≤ N) (demandPMF : PMF (Fin Ku → Fin 2)) :
    (proposedScheme Ku N t hN).IsPrivate demandPMF := by
  let _ : Nonempty (RawPairType Ku N t) := ⟨fun _ _ ↦ (⟨0, by omega⟩, ⟨0, by omega⟩)⟩
  let renderQuery : RawPairType Ku N t → ProposedQuery Ku N t :=
    fun g S u k ↦ yRowVec N (if k = 0 then (g S u).1 else (g S u).2)
  let qLaw : ∀ n : Fin N, PMF ((proposedScheme Ku N t hN).Query n) :=
    fun _ ↦ (PMF.uniformFintype (RawPairType Ku N t)).map renderQuery
  refine isPrivate_of_marginal_query_eq (proposedScheme Ku N t hN) qLaw ?_ demandPMF
  intro n θ
  let alignPairs : RawPairType Ku N t ≃ RawPairType Ku N t :=
    { toFun := fun g S u ↦ if θ u.1 = 0 then ((g S u).2, (g S u).1) else g S u
      invFun := fun g S u ↦ if θ u.1 = 0 then ((g S u).2, (g S u).1) else g S u
      left_inv := fun g ↦ by ext S u <;> by_cases h : θ u.1 = 0 <;> simp [h]
      right_inv := fun g ↦ by ext S u <;> by_cases h : θ u.1 = 0 <;> simp [h] }
  let proj : ProposedQueryRand Ku N t → RawPairType Ku N t :=
    fun r S u ↦ ((r S u).1, (r S u).2 n)
  have hcomp : (fun r ↦ proposedQueryFn Ku N t θ r n) = renderQuery ∘ alignPairs ∘ proj := by
    ext r S u k b
    simp only [Function.comp_apply, proposedQueryFn, renderQuery, alignPairs, Equiv.coe_fn_mk,
      proj]
    fin_cases k
    · by_cases hθ : θ u.1 = 0
      · simp [hθ]
      · simp [hθ, Ne.symm hθ]
    · by_cases hθ : θ u.1 = 0
      · simp [hθ]
      · have hθ1 : θ u.1 = 1 := by omega
        simp [hθ1]
  change (proposedScheme Ku N t hN).queryPMF.map (fun r ↦ proposedQueryFn Ku N t θ r n) =
    (PMF.uniformFintype (RawPairType Ku N t)).map renderQuery
  rw [proposedScheme_queryPMF_eq]
  rw [hcomp, ← PMF.map_comp, ← PMF.map_comp, queryPMF_map_proj hN n,
    map_uniformFintype_equiv alignPairs]

private lemma exists_subset_card_eq_containing {Ku t : ℕ} (ht2 : t + 1 ≤ Ku) (u : Fin Ku) :
    ∃ S : { S : Finset (Fin Ku) // S.card = t + 1 }, u ∈ S.1 := by
  have hle : t ≤ (Finset.univ.erase u : Finset (Fin Ku)).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_fin]
    omega
  obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hle
  have huT : u ∉ T := fun hu ↦ (Finset.mem_erase.mp (hTsub hu)).1 rfl
  exact ⟨⟨insert u T, by rw [Finset.card_insert_of_notMem huT, hTcard]⟩, Finset.mem_insert_self u T⟩

private def canonicalSuperset {Ku t : ℕ} (ht2 : t + 1 ≤ Ku) (u : Fin Ku) :
    { S : Finset (Fin Ku) // S.card = t + 1 } :=
  (exists_subset_card_eq_containing ht2 u).choose

private lemma mem_canonicalSuperset {Ku t : ℕ} (ht2 : t + 1 ≤ Ku) (u : Fin Ku) :
    u ∈ (canonicalSuperset ht2 u).1 :=
  (exists_subset_card_eq_containing ht2 u).choose_spec

private def insertSuperset {Ku t : ℕ} (T : { T : Finset (Fin Ku) // T.card = t })
    {u : Fin Ku} (hu : u ∉ T.1) : { S : Finset (Fin Ku) // S.card = t + 1 } :=
  ⟨insert u T.1, by rw [Finset.card_insert_of_notMem hu, T.2]⟩

private lemma mem_insertSuperset {Ku t : ℕ} (T : { T : Finset (Fin Ku) // T.card = t })
    {u : Fin Ku} (hu : u ∉ T.1) : u ∈ (insertSuperset T hu).1 :=
  Finset.mem_insert_self u T.1

private lemma eraseMem_insertSuperset {Ku t : ℕ} (T : { T : Finset (Fin Ku) // T.card = t })
    {u : Fin Ku} (hu : u ∉ T.1) :
    eraseMem (insertSuperset T hu) ⟨u, mem_insertSuperset T hu⟩ = T :=
  Subtype.ext (Finset.erase_insert hu)

private def proposedLastAns {Ku N t : ℕ} (hN : 2 ≤ N)
    (a : ∀ n : Fin N, ProposedAnswer Ku N t n)
    (S : { S : Finset (Fin Ku) // S.card = t + 1 }) (k : Fin 2) : ZMod 2 :=
  let last : Fin N := ⟨N - 1, by omega⟩
  have hlast : ¬ last.val < N - 1 := by simp [last]
  a last S ⟨k.val, by rw [ite_eq_right hlast]; exact k.isLt⟩

private def proposedCachedTerm {Ku N t : ℕ} (u : Fin Ku)
    (q : ∀ _ : Fin N, ProposedQuery Ku N t) (z : ProposedCache Ku N t u)
    (S : { S : Finset (Fin Ku) // S.card = t + 1 }) (hu : u ∈ S.1) (k : Fin 2) (n : Fin N) :
    ZMod 2 :=
  ∑ u' : S.1,
    if h : u'.1 = u then 0
    else ∑ b : Fin (N - 1),
      q n S u' k b *
        z (k, ⟨(eraseMem S u').1, (eraseMem S u').2, Finset.mem_erase.mpr ⟨Ne.symm h, hu⟩⟩, b)

private def proposedStep1Decode {Ku N t : ℕ} (hN : 2 ≤ N) (u : Fin Ku) (k₀ : Fin 2)
    (q : ∀ _ : Fin N, ProposedQuery Ku N t) (a : ∀ n : Fin N, ProposedAnswer Ku N t n)
    (z : ProposedCache Ku N t u) (S : { S : Finset (Fin Ku) // S.card = t + 1 })
    (hu : u ∈ S.1) : Fin N → ZMod 2 :=
  let k₁ : Fin 2 := 1 - k₀
  let last : Fin N := ⟨N - 1, by omega⟩
  let remLastK1 : ZMod 2 := proposedLastAns hN a S k₁ - proposedCachedTerm u q z S hu k₁ last
  let rhs : Fin N → ZMod 2 := fun n ↦
    if hn : n.val < N - 1 then
      a n S ⟨0, by rw [ite_eq_left hn]; omega⟩ -
        proposedCachedTerm u q z S hu k₀ n - proposedCachedTerm u q z S hu k₁ n - remLastK1
    else
      proposedLastAns hN a S k₀ - proposedCachedTerm u q z S hu k₀ n
  let Mq : Matrix (Fin N) (Fin N) (ZMod 2) :=
    Matrix.of fun n j ↦ if hj : j.val < N - 1 then q n S ⟨u, hu⟩ k₀ ⟨j.val, hj⟩ else 1
  Matrix.mulVec Mq⁻¹ rhs

private lemma proposedDecoder_demand_eq {Ku N t : ℕ} (hN : 2 ≤ N) (ht2 : t + 1 ≤ Ku)
    (u : Fin Ku) (θ : Fin Ku → Fin 2) (r : ProposedQueryRand Ku N t) :
    let q := proposedQueryFn Ku N t θ r
    let S₀ := canonicalSuperset ht2 u
    let hu₀ := mem_canonicalSuperset ht2 u
    (if q ⟨0, by omega⟩ S₀ ⟨u, hu₀⟩ 0 = q ⟨1, by omega⟩ S₀ ⟨u, hu₀⟩ 0 then (1 : Fin 2) else 0) =
      θ u := by
  intro q S₀ hu₀
  have h01 : (⟨0, by omega⟩ : Fin N) ≠ ⟨1, by omega⟩ := by
    intro h
    have := congrArg Fin.val h
    simp only at this
    omega
  by_cases hθ : θ u = 0
  · have hneq : q ⟨0, by omega⟩ S₀ ⟨u, hu₀⟩ 0 ≠ q ⟨1, by omega⟩ S₀ ⟨u, hu₀⟩ 0 := by
      simp only [q, proposedQueryFn, hθ, ↓reduceIte]
      intro hrow
      exact h01 ((r S₀ ⟨u, hu₀⟩).2.injective (yRowVec_injective hN hrow))
    rw [ite_eq_right hneq, hθ]
  · have hθ1 : θ u = 1 := by omega
    have heq : q ⟨0, by omega⟩ S₀ ⟨u, hu₀⟩ 0 = q ⟨1, by omega⟩ S₀ ⟨u, hu₀⟩ 0 := by
      simp only [q, proposedQueryFn, hθ1]
      rfl
    rw [ite_eq_left heq, hθ1]

private lemma proposedStep1Decode_eq {Ku N t : ℕ} (hN : 2 ≤ N) (u : Fin Ku)
    (w : Fin 2 → Fin (Nat.choose Ku t * (N - 1) + Nat.choose Ku (t + 1)) → ZMod 2)
    (θ : Fin Ku → Fin 2) (r : ProposedQueryRand Ku N t)
    (S : { S : Finset (Fin Ku) // S.card = t + 1 }) (hu : u ∈ S.1) :
    proposedStep1Decode hN u (θ u) (proposedQueryFn Ku N t θ r)
        (fun n ↦ proposedAnswerFn Ku N t n (proposedQueryFn Ku N t θ r n) w)
        (proposedCacheFn Ku N t u w) S hu =
      fun j : Fin N ↦
        if hj : j.val < N - 1 then w (θ u) (blockIdx (eraseMem S ⟨u, hu⟩) ⟨j.val, hj⟩)
        else w (θ u) (extraIdx S) := by
  let q := proposedQueryFn Ku N t θ r
  let a := fun n ↦ proposedAnswerFn Ku N t n (q n) w
  let z := proposedCacheFn Ku N t u w
  let k₀ := θ u
  let k₁ : Fin 2 := 1 - k₀
  let last : Fin N := ⟨N - 1, by omega⟩
  have hk_ne : k₁ ≠ k₀ := by
    have h2 : θ u = 0 ∨ θ u = 1 := by omega
    rcases h2 with hθ | hθ <;> simp [k₁, k₀, hθ]
  have hk_sum : ∀ f : Fin 2 → ZMod 2, f 0 + f 1 = f k₀ + f k₁ := by
    intro f
    have h2 : θ u = 0 ∨ θ u = 1 := by omega
    rcases h2 with hθ | hθ
    · simp [k₀, k₁, hθ]
    · simp [k₀, k₁, hθ, add_comm]
  have hsingle_sub : ∀ (k : Fin 2) (n : Fin N),
      singleComb (q n) w S k - proposedCachedTerm u q z S hu k n =
        (∑ b : Fin (N - 1), q n S ⟨u, hu⟩ k b * w k (blockIdx (eraseMem S ⟨u, hu⟩) b)) +
          w k (extraIdx S) := by
    intro k n
    have hsplit1 : singleComb (q n) w S k =
        (∑ b : Fin (N - 1), q n S ⟨u, hu⟩ k b * w k (blockIdx (eraseMem S ⟨u, hu⟩) b)) +
        (∑ u' ∈ Finset.univ.erase (⟨u, hu⟩ : S.1),
          ∑ b : Fin (N - 1), q n S u' k b * w k (blockIdx (eraseMem S u') b)) +
        w k (extraIdx S) := by
      rw [singleComb, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (⟨u, hu⟩ : S.1))]
    have hsplit2 : proposedCachedTerm u q z S hu k n =
        ∑ u' ∈ Finset.univ.erase (⟨u, hu⟩ : S.1),
          ∑ b : Fin (N - 1), q n S u' k b * w k (blockIdx (eraseMem S u') b) := by
      rw [proposedCachedTerm,
        ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (⟨u, hu⟩ : S.1)),
        dite_eq_left rfl, zero_add]
      refine Finset.sum_congr rfl fun u' hu' ↦ ?_
      have hne : u'.1 ≠ u := fun heq ↦ (Finset.mem_erase.mp hu').1 (Subtype.ext heq)
      rw [dite_eq_right hne]
      rfl
    rw [hsplit1, hsplit2]
    ring
  have hlast_eq : proposedLastAns hN a S k₀ = singleComb (q last) w S k₀ ∧
      proposedLastAns hN a S k₁ = singleComb (q last) w S k₁ := by
    have hnl : ¬ last.val < N - 1 := by simp [last]
    constructor
    · dsimp only [proposedLastAns, a, proposedAnswerFn]
      rw [dite_eq_right hnl]
    · dsimp only [proposedLastAns, a, proposedAnswerFn]
      rw [dite_eq_right hnl]
  have hk1_const : ∀ n : Fin N, q n S ⟨u, hu⟩ k₁ = q last S ⟨u, hu⟩ k₁ := by
    intro n
    change yRowVec N (if k₁ = k₀ then (r S ⟨u, hu⟩).2 n else (r S ⟨u, hu⟩).1) =
      yRowVec N (if k₁ = k₀ then (r S ⟨u, hu⟩).2 last else (r S ⟨u, hu⟩).1)
    rw [ite_eq_right hk_ne, ite_eq_right hk_ne]
  have hremK1 : ∀ n : Fin N,
      singleComb (q n) w S k₁ - proposedCachedTerm u q z S hu k₁ n =
        proposedLastAns hN a S k₁ - proposedCachedTerm u q z S hu k₁ last := by
    intro n
    rw [hlast_eq.2, hsingle_sub k₁ n, hsingle_sub k₁ last, hk1_const n]
  let x : Fin N → ZMod 2 := fun j ↦
    if hj : j.val < N - 1 then w k₀ (blockIdx (eraseMem S ⟨u, hu⟩) ⟨j.val, hj⟩)
    else w k₀ (extraIdx S)
  let Mq : Matrix (Fin N) (Fin N) (ZMod 2) :=
    Matrix.of fun n j ↦ if hj : j.val < N - 1 then q n S ⟨u, hu⟩ k₀ ⟨j.val, hj⟩ else 1
  have hMq : Mq = (yMatrix N).submatrix ((r S ⟨u, hu⟩).2) id := by
    ext n j
    simp only [Mq, Matrix.of_apply, Matrix.submatrix_apply, id_eq, yMatrix_apply]
    by_cases hj : j.val < N - 1
    · rw [dite_eq_left hj]
      simp only [q, proposedQueryFn, k₀, ↓reduceIte, yRowVec_apply]
      have hne : j.val ≠ N - 1 := by omega
      by_cases heq : ((r S ⟨u, hu⟩).2 n).val = j.val
      · rw [ite_eq_left heq, ite_eq_left (Or.inl (Fin.ext heq))]
      · have hne' : ¬ ((r S ⟨u, hu⟩).2 n = j ∨ j.val = N - 1) := by
          rintro (h | h)
          · exact heq (congrArg Fin.val h)
          · exact hne h
        rw [ite_eq_right heq, ite_eq_right hne']
    · have hj_last : j.val = N - 1 := by have := j.isLt; omega
      rw [dite_eq_right hj, ite_eq_left (Or.inr hj_last)]
  have hrhs : (fun n : Fin N ↦
      if hn : n.val < N - 1 then
        a n S ⟨0, by rw [ite_eq_left hn]; omega⟩ -
          proposedCachedTerm u q z S hu k₀ n - proposedCachedTerm u q z S hu k₁ n -
            (proposedLastAns hN a S k₁ - proposedCachedTerm u q z S hu k₁ last)
      else
        proposedLastAns hN a S k₀ - proposedCachedTerm u q z S hu k₀ n) = Matrix.mulVec Mq x := by
    ext n
    rw [hMq]
    dsimp only [x]
    rw [yMatrix_submatrix_mulVec hN
      (v := fun b : Fin (N - 1) ↦ w k₀ (blockIdx (eraseMem S ⟨u, hu⟩) b))]
    have hq_eq : ∀ b, yRowVec N ((r S ⟨u, hu⟩).2 n) b = q n S ⟨u, hu⟩ k₀ b := fun b ↦ by
      simp [q, proposedQueryFn, k₀]
    simp_rw [hq_eq]
    rw [← hsingle_sub k₀ n]
    by_cases hn : n.val < N - 1
    · rw [dite_eq_left hn]
      have ha_eq : a n S ⟨0, by rw [ite_eq_left hn]; omega⟩ =
          singleComb (q n) w S 0 + singleComb (q n) w S 1 := by
        simp [a, proposedAnswerFn, hn]
      rw [ha_eq, hk_sum (singleComb (q n) w S), ← hremK1 n]
      ring
    · rw [dite_eq_right hn]
      have hn_eq : n = last := Fin.ext (by have := n.isLt; simp only [last]; omega)
      subst hn_eq
      rw [hlast_eq.1]
  have hunit : IsUnit Mq.det := by
    rw [hMq, det_yMatrix_submatrix]
    exact isUnit_one
  dsimp only [proposedStep1Decode]
  rw [hrhs, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec]

private def proposedDecoder {Ku N t : ℕ} (hN : 2 ≤ N) (ht2 : t + 1 ≤ Ku) (u : Fin Ku)
    (q : ∀ _ : Fin N, ProposedQuery Ku N t) (a : ∀ n : Fin N, ProposedAnswer Ku N t n)
    (z : ProposedCache Ku N t u) :
    Fin (Nat.choose Ku t * (N - 1) + Nat.choose Ku (t + 1)) → ZMod 2 :=
  let S₀ := canonicalSuperset ht2 u
  let hu₀ := mem_canonicalSuperset ht2 u
  let k₀ : Fin 2 :=
    if q ⟨0, by omega⟩ S₀ ⟨u, hu₀⟩ 0 = q ⟨1, by omega⟩ S₀ ⟨u, hu₀⟩ 0 then 1 else 0
  let last : Fin N := ⟨N - 1, by omega⟩
  fun idx ↦
    match (msgIdxEquiv Ku N t).symm idx with
    | Sum.inl (T, b) =>
      if huT : u ∈ T.1 then
        z (k₀, ⟨T.1, T.2, huT⟩, b)
      else
        proposedStep1Decode hN u k₀ q a z (insertSuperset T huT)
          (mem_insertSuperset T huT) ⟨b.val, by omega⟩
    | Sum.inr S =>
      if huS : u ∈ S.1 then
        proposedStep1Decode hN u k₀ q a z S huS last
      else
        proposedLastAns hN a S k₀ -
          ∑ u' : S.1, ∑ b : Fin (N - 1),
            q last S u' k₀ b *
              proposedStep1Decode hN u k₀ q a z
                (insertSuperset (eraseMem S u')
                  (fun hmem ↦ huS (Finset.mem_of_mem_erase hmem)))
                (mem_insertSuperset _ _) ⟨b.val, by omega⟩

private lemma proposedDecoder_apply {Ku N t : ℕ} (hN : 2 ≤ N) (ht2 : t + 1 ≤ Ku) (u : Fin Ku)
    (w : Fin 2 → Fin (Nat.choose Ku t * (N - 1) + Nat.choose Ku (t + 1)) → ZMod 2)
    (θ : Fin Ku → Fin 2) (r : ProposedQueryRand Ku N t) :
    proposedDecoder hN ht2 u (proposedQueryFn Ku N t θ r)
      (fun n ↦ proposedAnswerFn Ku N t n (proposedQueryFn Ku N t θ r n) w)
      (proposedCacheFn Ku N t u w) = w (θ u) := by
  ext idx
  dsimp only [proposedDecoder]
  have hk₀ : (if proposedQueryFn Ku N t θ r ⟨0, by omega⟩ (canonicalSuperset ht2 u)
      ⟨u, mem_canonicalSuperset ht2 u⟩ 0 =
      proposedQueryFn Ku N t θ r ⟨1, by omega⟩ (canonicalSuperset ht2 u)
      ⟨u, mem_canonicalSuperset ht2 u⟩ 0 then (1 : Fin 2) else 0) = θ u :=
    proposedDecoder_demand_eq hN ht2 u θ r
  rw [hk₀]
  let q := proposedQueryFn Ku N t θ r
  let a := fun n ↦ proposedAnswerFn Ku N t n (q n) w
  let z := proposedCacheFn Ku N t u w
  let last : Fin N := ⟨N - 1, by omega⟩
  have hlast_nl : ¬ last.val < N - 1 := by simp [last]
  rcases hsymm : (msgIdxEquiv Ku N t).symm idx with ⟨T, b⟩ | S
  · dsimp only
    have hidx : blockIdx T b = idx := by
      have h := congrArg (msgIdxEquiv Ku N t) hsymm
      simpa [blockIdx] using h.symm
    by_cases huT : u ∈ T.1
    · rw [dite_eq_left huT]
      change proposedCacheFn Ku N t u w (θ u, ⟨T.1, T.2, huT⟩, b) = w (θ u) idx
      rw [proposedCacheFn, hidx]
    · rw [dite_eq_right huT, proposedStep1Decode_eq hN u w θ r]
      dsimp only
      have hlt : (⟨b.val, by omega⟩ : Fin N).val < N - 1 := b.isLt
      rw [dite_eq_left hlt, eraseMem_insertSuperset, Fin.eta, hidx]
  · dsimp only
    have hidx : extraIdx S = idx := by
      have h := congrArg (msgIdxEquiv Ku N t) hsymm
      simpa [extraIdx] using h.symm
    by_cases huS : u ∈ S.1
    · rw [dite_eq_left huS, proposedStep1Decode_eq hN u w θ r]
      dsimp only
      rw [dite_eq_right hlast_nl, hidx]
    · rw [dite_eq_right huS]
      have hlast_ans : proposedLastAns hN a S (θ u) = singleComb (q last) w S (θ u) := by
        dsimp only [proposedLastAns, a, proposedAnswerFn]
        rw [dite_eq_right hlast_nl]
      have hstep1 : ∀ u' : S.1, ∀ b : Fin (N - 1),
          proposedStep1Decode hN u (θ u) q a z
            (insertSuperset (eraseMem S u')
              (fun hmem ↦ huS (Finset.mem_of_mem_erase hmem)))
            (mem_insertSuperset _ _) ⟨b.val, by omega⟩ =
          w (θ u) (blockIdx (eraseMem S u') b) := by
        intro u' b
        rw [proposedStep1Decode_eq hN u w θ r]
        dsimp only
        have hlt : (⟨b.val, by omega⟩ : Fin N).val < N - 1 := b.isLt
        rw [dite_eq_left hlt, eraseMem_insertSuperset, Fin.eta]
      have hsum_eq :
          (∑ u' : S.1, ∑ b : Fin (N - 1),
            q last S u' (θ u) b *
              proposedStep1Decode hN u (θ u) q a z
                (insertSuperset (eraseMem S u')
                  (fun hmem ↦ huS (Finset.mem_of_mem_erase hmem)))
                (mem_insertSuperset _ _) ⟨b.val, by omega⟩) =
          ∑ u' : S.1, ∑ b : Fin (N - 1),
            q last S u' (θ u) b * w (θ u) (blockIdx (eraseMem S u') b) := by
        refine Finset.sum_congr rfl fun u' _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
        rw [hstep1 u' b]
      rw [hlast_ans, hsum_eq, singleComb, ← hidx]
      ring

/-- `proposedScheme` is deterministically decodable for every `demandPMF`. -/
theorem proposedScheme_isDecodable {Ku N t : ℕ} (hN : 2 ≤ N) (ht2 : t + 1 ≤ Ku)
    (demandPMF : PMF (Fin Ku → Fin 2)) :
    (proposedScheme Ku N t hN).IsDecodable demandPMF :=
  isDecodable_of_queryDecoder (proposedScheme Ku N t hN)
    (proposedDecoder hN ht2) (fun u w θ r ↦ proposedDecoder_apply hN ht2 u w θ r) demandPMF

/-- Bit-entropy download load of `proposedScheme` is at most
`C(Ku, t + 1) * (N + 1) / (C(Ku, t) * (N - 1) + C(Ku, t + 1))`. -/
theorem proposedScheme_load_le {Ku N t : ℕ} (hN : 2 ≤ N) (ht2 : t + 1 ≤ Ku)
    (demandPMF : PMF (Fin Ku → Fin 2)) :
    (proposedScheme Ku N t hN).load demandPMF ≤
      ((Nat.choose Ku (t + 1) * (N + 1) : ℕ) : ℝ) /
        ((Nat.choose Ku t * (N - 1) + Nat.choose Ku (t + 1) : ℕ) : ℝ) := by
  rw [PrivateRetrievalScheme.load_def, PrivateRetrievalScheme.downloadBits_def]
  change (∑ n : Fin N, InformationTheory.shannonEntropyRVReal
    ((proposedScheme Ku N t hN).answerRV n) ((proposedScheme Ku N t hN).jointMeasure demandPMF)) /
      Real.log 2 / ((Nat.choose Ku t * (N - 1) + Nat.choose Ku (t + 1) : ℕ) : ℝ) ≤
    ((Nat.choose Ku (t + 1) * (N + 1) : ℕ) : ℝ) /
      ((Nat.choose Ku t * (N - 1) + Nat.choose Ku (t + 1) : ℕ) : ℝ)
  have hden : (0 : ℝ) < ((Nat.choose Ku t * (N - 1) + Nat.choose Ku (t + 1) : ℕ) : ℝ) := by
    exact_mod_cast cornerDenom_pos ht2 hN
  refine div_le_div_of_nonneg_right ?_ hden.le
  rw [Finset.sum_div]
  have hterm : ∀ n : Fin N,
      InformationTheory.shannonEntropyRVReal ((proposedScheme Ku N t hN).answerRV n)
        ((proposedScheme Ku N t hN).jointMeasure demandPMF) / Real.log 2 ≤
      if n.val < N - 1 then (Nat.choose Ku (t + 1) : ℝ)
      else ((2 * Nat.choose Ku (t + 1) : ℕ) : ℝ) := by
    intro n
    by_cases hn : n.val < N - 1
    · rw [ite_eq_left hn]
      refine shannonEntropyRVReal_div_log_two_le_of_card_le _ _ ?_
      change Fintype.card (ProposedAnswer Ku N t n) ≤ 2 ^ Nat.choose Ku (t + 1)
      rw [Fintype.card_fun, card_powersetCard_subtype, Fintype.card_fun, Fintype.card_fin,
        ZMod.card, ite_eq_left hn, pow_one]
    · rw [ite_eq_right hn]
      refine shannonEntropyRVReal_div_log_two_le_of_card_le _ _ ?_
      change Fintype.card (ProposedAnswer Ku N t n) ≤ 2 ^ (2 * Nat.choose Ku (t + 1))
      rw [Fintype.card_fun, card_powersetCard_subtype, Fintype.card_fun, Fintype.card_fin,
        ZMod.card, ite_eq_right hn, ← pow_mul, mul_comm]
  refine (Finset.sum_le_sum fun n _ ↦ hterm n).trans_eq ?_
  let last : Fin N := ⟨N - 1, by omega⟩
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ last),
    ite_eq_right (by simp [last] : ¬ last.val < N - 1)]
  have herase : ∑ n ∈ Finset.univ.erase last,
      (if n.val < N - 1 then (Nat.choose Ku (t + 1) : ℝ)
        else ((2 * Nat.choose Ku (t + 1) : ℕ) : ℝ)) =
      ((N - 1 : ℕ) : ℝ) * (Nat.choose Ku (t + 1) : ℝ) := by
    have hcongr : ∑ n ∈ Finset.univ.erase last,
        (if n.val < N - 1 then (Nat.choose Ku (t + 1) : ℝ)
          else ((2 * Nat.choose Ku (t + 1) : ℕ) : ℝ)) =
        ∑ _ ∈ Finset.univ.erase last, (Nat.choose Ku (t + 1) : ℝ) := by
      refine Finset.sum_congr rfl fun n hn ↦ ite_eq_left ?_
      have := n.isLt
      have hne : n.val ≠ N - 1 := fun heq ↦ (Finset.mem_erase.mp hn).1 (Fin.ext heq)
      omega
    rw [hcongr, Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ last),
      Finset.card_fin]
  rw [herase, Nat.cast_sub (by omega), Nat.cast_one]
  push_cast
  ring

/-- `proposedScheme` achieves `(M_t, C(Ku, t + 1) * (N + 1) / L_t)` uniformly for all full-support
demand distributions whenever `N ≥ 2`, `1 ≤ t`, and `t + 1 ≤ Ku`. -/
theorem proposedScheme_isExactAchievable {Ku N t : ℕ} (hN : 2 ≤ N) (ht1 : 1 ≤ t)
    (ht2 : t + 1 ≤ Ku) :
    IsExactAchievable 2 Ku N (cornerMemory 2 Ku N t)
      (((Nat.choose Ku (t + 1) * (N + 1) : ℕ) : ℝ) /
        ((Nat.choose Ku t * (N - 1) + Nat.choose Ku (t + 1) : ℕ) : ℝ)) := by
  rw [isExactAchievable_def]
  refine ⟨proposedScheme Ku N t hN, ?_, proposedScheme_isUncodedPrefetching Ku N t hN,
    proposedScheme_hasMemoryAtMost hN ht1 ht2, fun demandPMF _ ↦
      ⟨proposedScheme_isDecodable hN ht2 demandPMF,
        proposedScheme_isPrivate hN demandPMF,
        proposedScheme_load_le hN ht2 demandPMF⟩⟩
  rw [proposedScheme_msgLen]
  exact cornerDenom_pos ht2 hN

/-! ### 5. Endpoint Schemes, Naive Corner Scheme, and Theorem 1 Corner Achievability -/

private abbrev SharedCache (c : ℕ) : Type := (Fin 2 × Fin c) → ZMod 2

private def sharedCacheScheme (Ku N L c : ℕ) (hc : c ≤ L) : PrivateRetrievalScheme 2 Ku N where
  msgLen := L
  Cache := fun _ ↦ SharedCache c
  Query := fun _ ↦ Unit
  Answer := fun n ↦ (Fin 2 × Fin (if n.val = 0 then L - c else 0)) → ZMod 2
  QueryRand := Unit
  queryPMF := PMF.pure ()
  cacheFn := fun _ w ⟨k, i⟩ ↦ w k ⟨i.val, lt_of_lt_of_le i.isLt hc⟩
  queryFn := fun _ _ _ ↦ ()
  answerFn := fun n _ w ⟨k, j⟩ ↦
    w k ⟨c + j.val, by
      have hj := j.isLt
      split_ifs at hj
      · omega
      · exact absurd hj (Nat.not_lt_zero _)⟩

private lemma sharedCacheScheme_msgLen (Ku N L c : ℕ) (hc : c ≤ L) :
    (sharedCacheScheme Ku N L c hc).msgLen = L := (rfl)

private lemma sharedCacheScheme_isExactAchievable {Ku N L c : ℕ} (hN : 2 ≤ N) (hL : 0 < L)
    (hc : c ≤ L) :
    IsExactAchievable 2 Ku N (((2 * c : ℕ) : ℝ) / (L : ℝ)) (((2 * (L - c) : ℕ) : ℝ) / (L : ℝ)) := by
  rw [isExactAchievable_def]
  refine ⟨sharedCacheScheme Ku N L c hc, by rw [sharedCacheScheme_msgLen]; exact hL,
    ?_, ?_, fun demandPMF _ ↦ ⟨?_, ?_, ?_⟩⟩
  · rw [PrivateRetrievalScheme.isUncodedPrefetching_def]
    intro u
    let emb : Fin 2 × Fin c → Fin 2 × Fin (sharedCacheScheme Ku N L c hc).msgLen :=
      fun p ↦ (p.1, ⟨p.2.val, by rw [sharedCacheScheme_msgLen]; exact lt_of_lt_of_le p.2.isLt hc⟩)
    let coords : Finset (Fin 2 × Fin (sharedCacheScheme Ku N L c hc).msgLen) :=
      Finset.univ.image emb
    have hinj : Function.Injective emb := by
      intro p₁ p₂ h
      simp only [emb, Prod.mk.injEq, Fin.mk.injEq] at h
      exact Prod.ext h.1 (Fin.ext h.2)
    let eIdx : (Fin 2 × Fin c) ≃ coords :=
      { toFun := fun p ↦ ⟨emb p, Finset.mem_image_of_mem emb (Finset.mem_univ p)⟩
        invFun := fun y ↦ Classical.choose (Finset.mem_image.mp y.2)
        left_inv := fun p ↦ hinj (Classical.choose_spec
          (Finset.mem_image.mp (Finset.mem_image_of_mem emb (Finset.mem_univ p)))).2
        right_inv := fun y ↦ Subtype.ext (Classical.choose_spec (Finset.mem_image.mp y.2)).2 }
    let eCache : (sharedCacheScheme Ku N L c hc).Cache u ≃ (coords → ZMod 2) :=
      Equiv.arrowCongr eIdx (Equiv.refl (ZMod 2))
    refine ⟨coords, eCache, fun w y ↦ ?_⟩
    change (sharedCacheScheme Ku N L c hc).cacheFn u w (eIdx.symm y) = w y.1.1 y.1.2
    have hspec : emb (eIdx.symm y) = y.1 := (Classical.choose_spec (Finset.mem_image.mp y.2)).2
    rcases hp : eIdx.symm y with ⟨k, i⟩
    have hspec' : emb (k, i) = y.1 := hp ▸ hspec
    rw [← hspec']
    rfl
  · apply PrivateRetrievalScheme.hasMemoryAtMost_of_cache_equiv_bits
    intro u
    have hL_ne : (L : ℝ) ≠ 0 := by exact_mod_cast hL.ne'
    let eIdx : SharedCache c ≃ (Fin (2 * c) → ZMod 2) :=
      Equiv.arrowCongr (Fintype.equivFinOfCardEq (by simp)) (Equiv.refl (ZMod 2))
    refine ⟨2 * c, ?_, ⟨eIdx⟩⟩
    rw [sharedCacheScheme_msgLen, div_mul_cancel₀ _ hL_ne]
  · refine isDecodable_of_decoder (sharedCacheScheme Ku N L c hc) (fun u θ _ a z idx ↦ ?_) ?_
      demandPMF
    · exact if h : idx.val < c then z (θ u, ⟨idx.val, h⟩)
      else a ⟨0, by omega⟩ (θ u, ⟨idx.val - c, by
        have h0 : (⟨0, by omega⟩ : Fin N).val = 0 := rfl
        rw [ite_eq_left h0]
        have hidx : idx.val < L := by simpa [sharedCacheScheme_msgLen] using idx.isLt
        omega⟩)
    · intro u w θ r
      ext idx
      dsimp only
      by_cases h : idx.val < c
      · rw [dite_eq_left h]; rfl
      · rw [dite_eq_right h]
        change w (θ u) ⟨c + (idx.val - c), _⟩ = w (θ u) idx
        congr 1; apply Fin.ext; change c + (idx.val - c) = idx.val; omega
  · refine isPrivate_of_marginal_query_eq (sharedCacheScheme Ku N L c hc)
      (fun _ ↦ PMF.pure ()) (fun n θ ↦ ?_) demandPMF
    change (PMF.pure ()).map (fun _ : Unit ↦ ()) = PMF.pure ()
    exact PMF.pure_map (fun _ : Unit ↦ ()) ()
  · rw [PrivateRetrievalScheme.load_def, PrivateRetrievalScheme.downloadBits_def]
    change (∑ n : Fin N, InformationTheory.shannonEntropyRVReal
      ((sharedCacheScheme Ku N L c hc).answerRV n)
        ((sharedCacheScheme Ku N L c hc).jointMeasure demandPMF)) / Real.log 2 / (L : ℝ) ≤
      ((2 * (L - c) : ℕ) : ℝ) / (L : ℝ)
    have hL_posR : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
    have hterm : ∀ n : Fin N,
        InformationTheory.shannonEntropyRVReal ((sharedCacheScheme Ku N L c hc).answerRV n)
          ((sharedCacheScheme Ku N L c hc).jointMeasure demandPMF) / Real.log 2 ≤
        if n.val = 0 then ((2 * (L - c) : ℕ) : ℝ) else 0 := by
      intro n
      by_cases hn : n.val = 0
      · rw [ite_eq_left hn]
        refine shannonEntropyRVReal_div_log_two_le_of_card_le _ _ ?_
        change Fintype.card (Fin 2 × Fin (if n.val = 0 then L - c else 0) → ZMod 2) ≤
          2 ^ (2 * (L - c))
        rw [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, ZMod.card,
          ite_eq_left hn]
      · rw [ite_eq_right hn]
        refine (shannonEntropyRVReal_div_log_two_le_of_card_le _ _ (b := 0) ?_).trans_eq
          (Nat.cast_zero)
        change Fintype.card (Fin 2 × Fin (if n.val = 0 then L - c else 0) → ZMod 2) ≤ 2 ^ 0
        rw [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, ZMod.card,
          ite_eq_right hn, mul_zero, pow_zero]
    rw [Finset.sum_div]
    refine div_le_div_of_nonneg_right ((Finset.sum_le_sum fun n _ ↦ hterm n).trans_eq ?_)
      hL_posR.le
    rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin N)]
    · simp
    · intro n _ hne
      have hn0 : n.val ≠ 0 := fun h ↦ hne (Fin.ext h)
      rw [ite_eq_right hn0]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem

/-- Zero-cache scheme (`M = 0`, `R = 2`): users store nothing and DB `0` broadcasts both
messages. -/
def zeroCacheScheme (Ku N : ℕ) : PrivateRetrievalScheme 2 Ku N :=
  sharedCacheScheme Ku N 1 0 (Nat.zero_le 1)

/-- Exact achievability of `(0, 2)` for `N ≥ 2`. -/
theorem zeroCache_isExactAchievable {Ku N : ℕ} (hN : 2 ≤ N) :
    IsExactAchievable 2 Ku N 0 2 := by
  have h := sharedCacheScheme_isExactAchievable (Ku := Ku) hN one_pos (Nat.zero_le 1)
  simpa using h

/-- Full-cache scheme (`M = 2`, `R = 0`): every user caches both messages completely and nothing
is downloaded. -/
def fullCacheScheme (Ku N : ℕ) : PrivateRetrievalScheme 2 Ku N :=
  sharedCacheScheme Ku N 1 1 le_rfl

/-- Exact achievability of `(2, 0)` for `N ≥ 2`. -/
theorem fullCache_isExactAchievable {Ku N : ℕ} (hN : 2 ≤ N) :
    IsExactAchievable 2 Ku N 2 0 := by
  have h := sharedCacheScheme_isExactAchievable (Ku := Ku) hN one_pos le_rfl
  simpa using h

private lemma choose_pred_le (Ku t : ℕ) (ht1 : 1 ≤ t) (ht2 : t ≤ Ku) :
    Nat.choose (Ku - 1) (t - 1) ≤ Nat.choose Ku t := by
  rcases Ku with _ | Ku'
  · omega
  · rcases t with _ | t'
    · omega
    · simp only [Nat.succ_sub_one, Nat.choose_succ_succ]
      exact Nat.le_add_right _ _

/-- Naive shared-cache scheme achieving `(M_t, 2 - M_t)`: every user stores the first
`C(Ku - 1, t - 1) * (N - 1)` bits of both messages and DB `0` broadcasts the remaining bits. -/
def naiveCornerScheme (Ku N t : ℕ) : PrivateRetrievalScheme 2 Ku N :=
  let L := Nat.choose Ku t * (N - 1) + Nat.choose Ku (t + 1)
  let c := min (Nat.choose (Ku - 1) (t - 1) * (N - 1)) L
  sharedCacheScheme Ku N L c (min_le_right _ _)

/-- `naiveCornerScheme` achieves `(M_t, 2 - M_t)` for `N ≥ 2` and `1 ≤ t ≤ Ku - 1`. -/
theorem naiveCorner_isExactAchievable {Ku N t : ℕ} (hN : 2 ≤ N) (ht1 : 1 ≤ t)
    (ht2 : t + 1 ≤ Ku) :
    IsExactAchievable 2 Ku N (cornerMemory 2 Ku N t) ((2 : ℝ) - cornerMemory 2 Ku N t) := by
  let L := Nat.choose Ku t * (N - 1) + Nat.choose Ku (t + 1)
  let c0 := Nat.choose (Ku - 1) (t - 1) * (N - 1)
  have hc0_le : c0 ≤ L := by
    have hch := choose_pred_le Ku t ht1 (by omega)
    have hmul := Nat.mul_le_mul_right (N - 1) hch
    omega
  have hL_pos : 0 < L := cornerDenom_pos ht2 hN
  have hL_posR : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL_pos
  have h := sharedCacheScheme_isExactAchievable (Ku := Ku) hN hL_pos hc0_le
  have hmem : ((2 * c0 : ℕ) : ℝ) / (L : ℝ) = cornerMemory 2 Ku N t := by
    rw [cornerMemory_def]
    have hmul : 2 * c0 = 2 * Nat.choose (Ku - 1) (t - 1) * (N - 1) := by ring
    rw [hmul]
  have hload : ((2 * (L - c0) : ℕ) : ℝ) / (L : ℝ) = (2 : ℝ) - cornerMemory 2 Ku N t := by
    rw [← hmem]
    push_cast [Nat.cast_sub hc0_le]
    field_simp [hL_posR.ne']
  rwa [hmem, hload] at h

/-- Exact finite-blocklength achievability of the corner memory-load pair `(M_t, R_t)` for
`K = 2`, `N ≥ 2`, `1 ≤ t`, and `t + 1 ≤ Ku`. -/
theorem corner_isExactAchievable {Ku N t : ℕ} (hN : 2 ≤ N) (ht1 : 1 ≤ t)
    (ht2 : t + 1 ≤ Ku) :
    IsExactAchievable 2 Ku N (cornerMemory 2 Ku N t) (cornerLoad 2 Ku N t) := by
  rw [cornerLoad_def, Nat.cast_ofNat]
  rcases le_total
    (((Nat.choose Ku (t + 1) * (N + 1) : ℕ) : ℝ) /
      ((Nat.choose Ku t * (N - 1) + Nat.choose Ku (t + 1) : ℕ) : ℝ))
    ((2 : ℝ) - cornerMemory 2 Ku N t) with hle | hle
  · rw [min_eq_left hle]
    exact proposedScheme_isExactAchievable hN ht1 ht2
  · rw [min_eq_right hle]
    exact naiveCorner_isExactAchievable hN ht1 ht2

end Papers.arxiv_2102_01643
