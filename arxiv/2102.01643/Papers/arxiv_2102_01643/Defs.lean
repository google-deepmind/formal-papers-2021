module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xiang Zhang, Kai Wan, Hua Sun, Mingyue Ji, and Giuseppe Caire, "A New Design of Cache-aided
Multiuser Private Information Retrieval with Uncoded Prefetching", arXiv:2102.01643 (v2),
https://arxiv.org/abs/2102.01643. Original paper copyright (c) 2021 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import PaperLib.InformationTheory.Entropy.Conditional
public import PaperLib.InformationTheory.Entropy.SourceCoding
public import Mathlib.Data.ZMod.Defs

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Cache-Aided Multiuser Private Information Retrieval: System Model and Verification Criteria

Formalization of Section II (Problem Formulation) of Zhang, Wan, Sun, Ji, and Caire,
*A New Design of Cache-aided Multiuser Private Information Retrieval with Uncoded Prefetching*
(`arXiv:2102.01643v2`).

## Main declarations

- `Papers.arxiv_2102_01643.PrivateRetrievalScheme`: finite-alphabet $(K, K_{\mathrm{u}}, N)$
  cache-aided multiuser private information retrieval (MuPIR) scheme with deterministic database
  answers and randomized query generation.
- `Papers.arxiv_2102_01643.PrivateRetrievalScheme.IsUncodedPrefetching`,
  `Papers.arxiv_2102_01643.PrivateRetrievalScheme.HasMemoryAtMost`,
  `Papers.arxiv_2102_01643.PrivateRetrievalScheme.IsDecodable`,
  `Papers.arxiv_2102_01643.PrivateRetrievalScheme.IsPrivate`,
  `Papers.arxiv_2102_01643.PrivateRetrievalScheme.downloadBits`,
  `Papers.arxiv_2102_01643.PrivateRetrievalScheme.load`: uncoded prefetching predicate, cache
  capacity constraint, decodability condition, database-wise privacy condition, and bit-normalized
  download load.
- `Papers.arxiv_2102_01643.IsExactAchievableFor`,
  `Papers.arxiv_2102_01643.IsAchievableFor`,
  `Papers.arxiv_2102_01643.IsExactAchievable`,
  `Papers.arxiv_2102_01643.IsAchievable`,
  `Papers.arxiv_2102_01643.uniformDemandPMF`: exact finite-blocklength and closure achievability
  of memory-load pairs $(M, R)$, plus the full-support uniform demand distribution.
- `Papers.arxiv_2102_01643.isDecodable_of_decoder`,
  `Papers.arxiv_2102_01643.isPrivate_of_marginal_query_eq`,
  `Papers.arxiv_2102_01643.shannonEntropyRVReal_div_log_two_le_of_card_le`,
  `Papers.arxiv_2102_01643.shannonEntropyRVReal_div_log_two_eq_of_uniform`: deterministic
  decoding, marginal query privacy, and answer-entropy verification lemmas.

## Source correspondence

Corresponds to `Uncoded_MuPIR_ISIT_arXIV_v1.tex` (`arXiv:2102.01643v2`):
- Section II (``, ``, Eqs. (1)–(3)):
  `PrivateRetrievalScheme`, `IsUncodedPrefetching`, `HasMemoryAtMost`, `IsDecodable`, `IsPrivate`,
  `downloadBits`, `load`, `IsExactAchievableFor`, `IsAchievableFor`, `IsExactAchievable`,
  `IsAchievable`.

## Formalization Notes

None in this module.
-/

public section

noncomputable section

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2102_01643

/-! ### 1. Cache-Aided Multiuser PIR System Model -/

/-- A cache-aided multiuser private information retrieval (MuPIR) scheme with `K` messages,
`Ku` users, and `N` non-colluding databases operating over binary message bits `ZMod 2`. -/
structure PrivateRetrievalScheme (K Ku N : ℕ) where
  /-- Length `L` (in bits) of each message in the library. -/
  msgLen : ℕ
  /-- Finite cache alphabet of user `u`. -/
  Cache : Fin Ku → Type
  /-- Query alphabet sent to database `n`. -/
  Query : Fin N → Type
  /-- Answer alphabet returned by database `n`. -/
  Answer : Fin N → Type
  /-- Private randomness space used by the users to generate queries. -/
  QueryRand : Type
  /-- Fintype instance for user cache alphabet. -/
  [fintypeCache : ∀ u, Fintype (Cache u)]
  /-- DecidableEq instance for user cache alphabet. -/
  [decEqCache : ∀ u, DecidableEq (Cache u)]
  /-- MeasurableSpace instance for user cache alphabet. -/
  [measurableCache : ∀ u, MeasurableSpace (Cache u)]
  /-- MeasurableSingletonClass instance for user cache alphabet. -/
  [singletonCache : ∀ u, MeasurableSingletonClass (Cache u)]
  /-- Fintype instance for database query alphabet. -/
  [fintypeQuery : ∀ n, Fintype (Query n)]
  /-- DecidableEq instance for database query alphabet. -/
  [decEqQuery : ∀ n, DecidableEq (Query n)]
  /-- MeasurableSpace instance for database query alphabet. -/
  [measurableQuery : ∀ n, MeasurableSpace (Query n)]
  /-- MeasurableSingletonClass instance for database query alphabet. -/
  [singletonQuery : ∀ n, MeasurableSingletonClass (Query n)]
  /-- Fintype instance for database answer alphabet. -/
  [fintypeAnswer : ∀ n, Fintype (Answer n)]
  /-- DecidableEq instance for database answer alphabet. -/
  [decEqAnswer : ∀ n, DecidableEq (Answer n)]
  /-- MeasurableSpace instance for database answer alphabet. -/
  [measurableAnswer : ∀ n, MeasurableSpace (Answer n)]
  /-- MeasurableSingletonClass instance for database answer alphabet. -/
  [singletonAnswer : ∀ n, MeasurableSingletonClass (Answer n)]
  /-- Fintype instance for query randomness space. -/
  [fintypeQueryRand : Fintype QueryRand]
  /-- DecidableEq instance for query randomness space. -/
  [decEqQueryRand : DecidableEq QueryRand]
  /-- MeasurableSpace instance for query randomness space. -/
  [measurableQueryRand : MeasurableSpace QueryRand]
  /-- MeasurableSingletonClass instance for query randomness space. -/
  [singletonQueryRand : MeasurableSingletonClass QueryRand]
  /-- Probability distribution over private query randomness. -/
  queryPMF : PMF QueryRand
  /-- Cache placement map producing user `u`'s cache content from the `K` library messages. -/
  cacheFn : ∀ u, (Fin K → Fin msgLen → ZMod 2) → Cache u
  /-- Query generation map producing database queries from the demand vector and randomness. -/
  queryFn : (Fin Ku → Fin K) → QueryRand → ∀ n, Query n
  /-- Deterministic answer function at database `n` given its query and the library messages. -/
  answerFn : ∀ n, Query n → (Fin K → Fin msgLen → ZMod 2) → Answer n

instance instFintypeCache {K Ku N : ℕ} (S : PrivateRetrievalScheme K Ku N) (u : Fin Ku) :
    Fintype (S.Cache u) := S.fintypeCache u
instance instDecEqCache {K Ku N : ℕ} (S : PrivateRetrievalScheme K Ku N) (u : Fin Ku) :
    DecidableEq (S.Cache u) := S.decEqCache u
instance instMeasurableSpaceCache {K Ku N : ℕ} (S : PrivateRetrievalScheme K Ku N) (u : Fin Ku) :
    MeasurableSpace (S.Cache u) := S.measurableCache u
instance instMeasurableSingletonClassCache {K Ku N : ℕ} (S : PrivateRetrievalScheme K Ku N)
    (u : Fin Ku) : MeasurableSingletonClass (S.Cache u) := S.singletonCache u
instance instFintypeQuery {K Ku N : ℕ} (S : PrivateRetrievalScheme K Ku N) (n : Fin N) :
    Fintype (S.Query n) := S.fintypeQuery n
instance instDecEqQuery {K Ku N : ℕ} (S : PrivateRetrievalScheme K Ku N) (n : Fin N) :
    DecidableEq (S.Query n) := S.decEqQuery n
instance instMeasurableSpaceQuery {K Ku N : ℕ} (S : PrivateRetrievalScheme K Ku N) (n : Fin N) :
    MeasurableSpace (S.Query n) := S.measurableQuery n
instance instMeasurableSingletonClassQuery {K Ku N : ℕ} (S : PrivateRetrievalScheme K Ku N)
    (n : Fin N) : MeasurableSingletonClass (S.Query n) := S.singletonQuery n
instance instFintypeAnswer {K Ku N : ℕ} (S : PrivateRetrievalScheme K Ku N) (n : Fin N) :
    Fintype (S.Answer n) := S.fintypeAnswer n
instance instDecEqAnswer {K Ku N : ℕ} (S : PrivateRetrievalScheme K Ku N) (n : Fin N) :
    DecidableEq (S.Answer n) := S.decEqAnswer n
instance instMeasurableSpaceAnswer {K Ku N : ℕ} (S : PrivateRetrievalScheme K Ku N) (n : Fin N) :
    MeasurableSpace (S.Answer n) := S.measurableAnswer n
instance instMeasurableSingletonClassAnswer {K Ku N : ℕ} (S : PrivateRetrievalScheme K Ku N)
    (n : Fin N) : MeasurableSingletonClass (S.Answer n) := S.singletonAnswer n
instance instFintypeQueryRand {K Ku N : ℕ} (S : PrivateRetrievalScheme K Ku N) :
    Fintype S.QueryRand := S.fintypeQueryRand
instance instDecEqQueryRand {K Ku N : ℕ} (S : PrivateRetrievalScheme K Ku N) :
    DecidableEq S.QueryRand := S.decEqQueryRand
instance instMeasurableSpaceQueryRand {K Ku N : ℕ} (S : PrivateRetrievalScheme K Ku N) :
    MeasurableSpace S.QueryRand := S.measurableQueryRand
instance instMeasurableSingletonClassQueryRand {K Ku N : ℕ} (S : PrivateRetrievalScheme K Ku N) :
    MeasurableSingletonClass S.QueryRand := S.singletonQueryRand

namespace PrivateRetrievalScheme

section RandomVariables

variable {K Ku N : ℕ} (S : PrivateRetrievalScheme K Ku N)

/-- Underlying finite sample space `(W_{1:K}, θ, R_query)` of a MuPIR execution. -/
abbrev SampleSpace : Type :=
  (Fin K → Fin S.msgLen → ZMod 2) × (Fin Ku → Fin K) × S.QueryRand

/-- Joint probability measure under uniform independent `L`-bit messages `W_{1:K}`,
demand distribution `demandPMF`, and query randomness distribution `S.queryPMF`. -/
def jointMeasure (demandPMF : PMF (Fin Ku → Fin K)) : Measure S.SampleSpace :=
  (PMF.uniformFintype (Fin K → Fin S.msgLen → ZMod 2)).toMeasure.prod
    (demandPMF.toMeasure.prod S.queryPMF.toMeasure)

/-- Definitional unfolding of `jointMeasure`. -/
lemma jointMeasure_def (demandPMF : PMF (Fin Ku → Fin K)) :
    S.jointMeasure demandPMF =
      (PMF.uniformFintype (Fin K → Fin S.msgLen → ZMod 2)).toMeasure.prod
        (demandPMF.toMeasure.prod S.queryPMF.toMeasure) := (rfl)

/-- `S.jointMeasure demandPMF` is a probability measure on `S.SampleSpace`. -/
instance instIsProbabilityMeasureJointMeasure (demandPMF : PMF (Fin Ku → Fin K)) :
    IsProbabilityMeasure (S.jointMeasure demandPMF) := by
  rw [jointMeasure_def]; infer_instance

/-- Random variable representing the library messages `W_{1:K}`. -/
def allMsgRV (ω : S.SampleSpace) : Fin K → Fin S.msgLen → ZMod 2 := ω.1

/-- Random variable representing the user demand vector `θ`. -/
def demandRV (ω : S.SampleSpace) : Fin Ku → Fin K := ω.2.1

/-- Random variable representing user `u`'s requested message `W_{θ_u}`. -/
def desiredMsgRV (u : Fin Ku) (ω : S.SampleSpace) : Fin S.msgLen → ZMod 2 :=
  ω.1 (ω.2.1 u)

/-- Random variable representing the tuple of all queries `Q_{1:N}^{[θ]}`. -/
def queryAllRV (ω : S.SampleSpace) : ∀ n : Fin N, S.Query n :=
  S.queryFn ω.2.1 ω.2.2

/-- Random variable representing the query `Q_n^{[θ]}` sent to database `n`. -/
def queryRV (n : Fin N) (ω : S.SampleSpace) : S.Query n :=
  S.queryFn ω.2.1 ω.2.2 n

/-- Random variable representing the tuple of all answers `A_{1:N}^{[θ]}`. -/
def answerAllRV (ω : S.SampleSpace) : ∀ n : Fin N, S.Answer n :=
  fun n ↦ S.answerFn n (S.queryFn ω.2.1 ω.2.2 n) ω.1

/-- Random variable representing database `n`'s answer `A_n^{[θ]}`. -/
def answerRV (n : Fin N) (ω : S.SampleSpace) : S.Answer n :=
  S.answerFn n (S.queryFn ω.2.1 ω.2.2 n) ω.1

/-- Random variable representing user `u`'s cached content `Z_u`. -/
def cacheRV (u : Fin Ku) (ω : S.SampleSpace) : S.Cache u :=
  S.cacheFn u ω.1

/-- Random variable representing the tuple of all user caches `Z_{1:Ku}`. -/
def allCacheRV (ω : S.SampleSpace) : ∀ u : Fin Ku, S.Cache u :=
  fun u ↦ S.cacheFn u ω.1

@[simp, grind =] lemma allMsgRV_apply (ω : S.SampleSpace) : S.allMsgRV ω = ω.1 := (rfl)
@[simp, grind =] lemma demandRV_apply (ω : S.SampleSpace) : S.demandRV ω = ω.2.1 := (rfl)
@[simp, grind =] lemma desiredMsgRV_apply (u : Fin Ku) (ω : S.SampleSpace) :
    S.desiredMsgRV u ω = ω.1 (ω.2.1 u) := (rfl)
@[simp, grind =] lemma queryAllRV_apply (ω : S.SampleSpace) :
    S.queryAllRV ω = S.queryFn ω.2.1 ω.2.2 := (rfl)
@[simp, grind =] lemma queryRV_apply (n : Fin N) (ω : S.SampleSpace) :
    S.queryRV n ω = S.queryFn ω.2.1 ω.2.2 n := (rfl)
@[simp, grind =] lemma answerAllRV_apply (ω : S.SampleSpace) (n : Fin N) :
    S.answerAllRV ω n = S.answerFn n (S.queryFn ω.2.1 ω.2.2 n) ω.1 := (rfl)
@[simp, grind =] lemma answerRV_apply (n : Fin N) (ω : S.SampleSpace) :
    S.answerRV n ω = S.answerFn n (S.queryFn ω.2.1 ω.2.2 n) ω.1 := (rfl)
@[simp, grind =] lemma cacheRV_apply (u : Fin Ku) (ω : S.SampleSpace) :
    S.cacheRV u ω = S.cacheFn u ω.1 := (rfl)
@[simp, grind =] lemma allCacheRV_apply (ω : S.SampleSpace) (u : Fin Ku) :
    S.allCacheRV ω u = S.cacheFn u ω.1 := (rfl)

lemma allMsgRV_def : S.allMsgRV = fun ω : S.SampleSpace ↦ ω.1 := (rfl)
lemma demandRV_def : S.demandRV = fun ω : S.SampleSpace ↦ ω.2.1 := (rfl)
lemma desiredMsgRV_def (u : Fin Ku) : S.desiredMsgRV u = fun ω : S.SampleSpace ↦ ω.1 (ω.2.1 u) :=
  (rfl)
lemma queryAllRV_def : S.queryAllRV = fun ω : S.SampleSpace ↦ S.queryFn ω.2.1 ω.2.2 := (rfl)
lemma queryRV_def (n : Fin N) :
    S.queryRV n = fun ω : S.SampleSpace ↦ S.queryFn ω.2.1 ω.2.2 n := (rfl)
lemma answerAllRV_def :
    S.answerAllRV = fun (ω : S.SampleSpace) n ↦ S.answerFn n (S.queryFn ω.2.1 ω.2.2 n) ω.1 :=
  (rfl)
lemma answerRV_def (n : Fin N) :
    S.answerRV n = fun ω : S.SampleSpace ↦ S.answerFn n (S.queryFn ω.2.1 ω.2.2 n) ω.1 := (rfl)
lemma cacheRV_def (u : Fin Ku) : S.cacheRV u = fun ω : S.SampleSpace ↦ S.cacheFn u ω.1 := (rfl)
lemma allCacheRV_def :
    S.allCacheRV = fun (ω : S.SampleSpace) u ↦ S.cacheFn u ω.1 := (rfl)

end RandomVariables

section ConstraintsAndLoad

variable {K Ku N : ℕ} (S : PrivateRetrievalScheme K Ku N)

/-- Uncoded prefetching: each user `u` directly copies a subset of bit positions from the `K`
library messages without coding across bits. -/
def IsUncodedPrefetching : Prop :=
  ∀ u : Fin Ku, ∃ (coords : Finset (Fin K × Fin S.msgLen)) (e : S.Cache u ≃ (coords → ZMod 2)),
    ∀ w (x : coords), e (S.cacheFn u w) x = w x.1.1 x.1.2

lemma isUncodedPrefetching_def :
    S.IsUncodedPrefetching ↔
      ∀ u : Fin Ku,
        ∃ (coords : Finset (Fin K × Fin S.msgLen)) (e : S.Cache u ≃ (coords → ZMod 2)),
          ∀ w (x : coords), e (S.cacheFn u w) x = w x.1.1 x.1.2 := Iff.rfl

/-- Cache memory constraint: each user `u`'s cache alphabet has cardinality at most
`2 ^ (M * L)`, i.e., at most `M * L` bits. -/
def HasMemoryAtMost (M : ℝ) : Prop :=
  ∀ u : Fin Ku, (Fintype.card (S.Cache u) : ℝ) ≤ (2 : ℝ) ^ (M * S.msgLen)

lemma hasMemoryAtMost_def (M : ℝ) :
    S.HasMemoryAtMost M ↔
      ∀ u : Fin Ku, (Fintype.card (S.Cache u) : ℝ) ≤ (2 : ℝ) ^ (M * S.msgLen) := Iff.rfl

/-- Under `HasMemoryAtMost M`, user `u`'s cache Shannon entropy in bits is at most `M * L`. -/
theorem cache_entropy_le_of_hasMemoryAtMost {M : ℝ} (hM : S.HasMemoryAtMost M) (u : Fin Ku)
    (P : Measure S.SampleSpace) [IsProbabilityMeasure P] :
    InformationTheory.shannonEntropyRVReal (S.cacheRV u) P / Real.log 2 ≤ M * S.msgLen := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hne : Nonempty (S.Cache u) := ⟨S.cacheFn u 0⟩
  have hpos : (0 : ℝ) < Fintype.card (S.Cache u) := by exact_mod_cast Fintype.card_pos
  rw [div_le_iff₀ hlog2]
  have hle1 :
      InformationTheory.shannonEntropyRVReal (S.cacheRV u) P ≤
        Real.log (Fintype.card (S.Cache u) : ℝ) :=
    InformationTheory.shannonEntropyReal_le_log_card (P.map (S.cacheRV u))
  have hle2 :
      Real.log (Fintype.card (S.Cache u) : ℝ) ≤ Real.log ((2 : ℝ) ^ (M * S.msgLen)) :=
    Real.log_le_log hpos (hM u)
  have hpow : Real.log ((2 : ℝ) ^ (M * S.msgLen)) = (M * S.msgLen) * Real.log 2 :=
    Real.log_rpow (by norm_num : (0 : ℝ) < 2) (M * S.msgLen)
  exact hle1.trans (hle2.trans_eq hpow)

/-- Under `IsUncodedPrefetching`, if `S.Cache u ≃ (coords → ZMod 2)` with `coords.card ≤ M * L`,
then `S.HasMemoryAtMost M` holds at user `u`. -/
theorem hasMemoryAtMost_of_cache_equiv_bits {M : ℝ}
    (h : ∀ u : Fin Ku, ∃ c : ℕ, (c : ℝ) ≤ M * S.msgLen ∧ Nonempty (S.Cache u ≃ (Fin c → ZMod 2))) :
    S.HasMemoryAtMost M := by
  intro u
  obtain ⟨c, hc, ⟨e⟩⟩ := h u
  have hcard : (Fintype.card (S.Cache u) : ℝ) = (2 : ℝ) ^ (c : ℝ) := by
    rw [Fintype.card_congr e, Fintype.card_fun, Fintype.card_fin, ZMod.card, Nat.cast_pow,
      Nat.cast_ofNat, Real.rpow_natCast]
  rw [hcard]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hc

/-- Decodability constraint: every user `u` recovers `W_{θ_u}` with zero conditional entropy
given `(θ, Q_{1:N}^{[θ]}, A_{1:N}^{[θ]}, Z_u)`. -/
def IsDecodable (demandPMF : PMF (Fin Ku → Fin K)) : Prop :=
  ∀ u : Fin Ku,
    InformationTheory.condEntropyRVReal
      (S.desiredMsgRV u)
      (fun ω ↦ (S.demandRV ω, S.queryAllRV ω, S.answerAllRV ω, S.cacheRV u ω))
      (S.jointMeasure demandPMF) = 0

lemma isDecodable_def (demandPMF : PMF (Fin Ku → Fin K)) :
    S.IsDecodable demandPMF ↔
      ∀ u : Fin Ku,
        InformationTheory.condEntropyRVReal
          (S.desiredMsgRV u)
          (fun ω ↦ (S.demandRV ω, S.queryAllRV ω, S.answerAllRV ω, S.cacheRV u ω))
          (S.jointMeasure demandPMF) = 0 := Iff.rfl

/-- Privacy constraint: from each database `n`'s viewpoint, `θ` is independent of
`(Q_n^{[θ]}, A_n^{[θ]}, W_{1:K}, Z_{1:Ku})`, i.e. their mutual information vanishes. -/
def IsPrivate (demandPMF : PMF (Fin Ku → Fin K)) : Prop :=
  ∀ n : Fin N,
    InformationTheory.mutualInfoRV
      S.demandRV
      (fun ω ↦ (S.queryRV n ω, S.answerRV n ω, S.allMsgRV ω, S.allCacheRV ω))
      (S.jointMeasure demandPMF) = 0

lemma isPrivate_def (demandPMF : PMF (Fin Ku → Fin K)) :
    S.IsPrivate demandPMF ↔
      ∀ n : Fin N,
        InformationTheory.mutualInfoRV
          S.demandRV
          (fun ω ↦ (S.queryRV n ω, S.answerRV n ω, S.allMsgRV ω, S.allCacheRV ω))
          (S.jointMeasure demandPMF) = 0 := Iff.rfl

/-- Total expected download `D = ∑_{n=1}^N H_2(A_n^{[θ]})` (in bits). -/
def downloadBits (demandPMF : PMF (Fin Ku → Fin K)) : ℝ :=
  (∑ n : Fin N,
    InformationTheory.shannonEntropyRVReal (S.answerRV n) (S.jointMeasure demandPMF)) /
    Real.log 2

lemma downloadBits_def (demandPMF : PMF (Fin Ku → Fin K)) :
    S.downloadBits demandPMF =
      (∑ n : Fin N,
        InformationTheory.shannonEntropyRVReal (S.answerRV n) (S.jointMeasure demandPMF)) /
        Real.log 2 := (rfl)

/-- Normalized download load `R = D / L` (in downloaded bits per message bit). -/
def load (demandPMF : PMF (Fin Ku → Fin K)) : ℝ :=
  S.downloadBits demandPMF / S.msgLen

lemma load_def (demandPMF : PMF (Fin Ku → Fin K)) :
    S.load demandPMF = S.downloadBits demandPMF / S.msgLen := (rfl)

end ConstraintsAndLoad

end PrivateRetrievalScheme

/-! ### 2. Achievability Definitions -/

/-- Exact finite-blocklength achievability of `(M, R)` with uncoded prefetching for a given
demand distribution `demandPMF`. -/
def IsExactAchievableFor (K Ku N : ℕ) (demandPMF : PMF (Fin Ku → Fin K)) (M R : ℝ) : Prop :=
  ∃ S : PrivateRetrievalScheme K Ku N,
    0 < S.msgLen ∧
    S.IsUncodedPrefetching ∧
    S.HasMemoryAtMost M ∧
    S.IsDecodable demandPMF ∧
    S.IsPrivate demandPMF ∧
    S.load demandPMF ≤ R

lemma isExactAchievableFor_def (K Ku N : ℕ) (demandPMF : PMF (Fin Ku → Fin K)) (M R : ℝ) :
    IsExactAchievableFor K Ku N demandPMF M R ↔
      ∃ S : PrivateRetrievalScheme K Ku N,
        0 < S.msgLen ∧
        S.IsUncodedPrefetching ∧
        S.HasMemoryAtMost M ∧
        S.IsDecodable demandPMF ∧
        S.IsPrivate demandPMF ∧
        S.load demandPMF ≤ R := Iff.rfl

/-- Closure achievability of `(M, R)` with uncoded prefetching for a fixed demand distribution
`demandPMF`. -/
def IsAchievableFor (K Ku N : ℕ) (demandPMF : PMF (Fin Ku → Fin K)) (M R : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ M' R' : ℝ, M' ≤ M ∧ R' ≤ R + ε ∧ IsExactAchievableFor K Ku N demandPMF M' R'

lemma isAchievableFor_def (K Ku N : ℕ) (demandPMF : PMF (Fin Ku → Fin K)) (M R : ℝ) :
    IsAchievableFor K Ku N demandPMF M R ↔
      ∀ ε : ℝ, 0 < ε →
        ∃ M' R' : ℝ, M' ≤ M ∧ R' ≤ R + ε ∧ IsExactAchievableFor K Ku N demandPMF M' R' := Iff.rfl

/-- Exact finite-blocklength achievability of memory-load pair `(M, R)` with uncoded prefetching
uniformly across all full-support demand distributions. -/
def IsExactAchievable (K Ku N : ℕ) (M R : ℝ) : Prop :=
  ∃ S : PrivateRetrievalScheme K Ku N,
    0 < S.msgLen ∧
    S.IsUncodedPrefetching ∧
    S.HasMemoryAtMost M ∧
    ∀ demandPMF : PMF (Fin Ku → Fin K),
      (∀ θ, demandPMF θ ≠ 0) →
      S.IsDecodable demandPMF ∧ S.IsPrivate demandPMF ∧ S.load demandPMF ≤ R

lemma isExactAchievable_def (K Ku N : ℕ) (M R : ℝ) :
    IsExactAchievable K Ku N M R ↔
      ∃ S : PrivateRetrievalScheme K Ku N,
        0 < S.msgLen ∧
        S.IsUncodedPrefetching ∧
        S.HasMemoryAtMost M ∧
        ∀ demandPMF : PMF (Fin Ku → Fin K),
          (∀ θ, demandPMF θ ≠ 0) →
          S.IsDecodable demandPMF ∧ S.IsPrivate demandPMF ∧ S.load demandPMF ≤ R := Iff.rfl

/-- Achievability of memory-load pair `(M, R)` with uncoded prefetching (allowing arbitrary real
memory sizes `M` via memory sharing): `(M, R)` lies in the closure of exact achievable pairs
with cache budget at most `M`. -/
def IsAchievable (K Ku N : ℕ) (M R : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ M' R' : ℝ, M' ≤ M ∧ R' ≤ R + ε ∧ IsExactAchievable K Ku N M' R'

lemma isAchievable_def (K Ku N : ℕ) (M R : ℝ) :
    IsAchievable K Ku N M R ↔
      ∀ ε : ℝ, 0 < ε → ∃ M' R' : ℝ, M' ≤ M ∧ R' ≤ R + ε ∧ IsExactAchievable K Ku N M' R' :=
  Iff.rfl

/-- Every exact finite-blocklength achievable pair `(M, R)` for `demandPMF` is achievable for
`demandPMF`. -/
theorem IsExactAchievableFor.isAchievableFor {K Ku N : ℕ} {demandPMF : PMF (Fin Ku → Fin K)}
    {M R : ℝ} (h : IsExactAchievableFor K Ku N demandPMF M R) :
    IsAchievableFor K Ku N demandPMF M R :=
  fun _ _ ↦ ⟨M, R, le_rfl, by linarith, h⟩

/-- Every exact finite-blocklength achievable pair `(M, R)` is achievable. -/
theorem IsExactAchievable.isAchievable {K Ku N : ℕ} {M R : ℝ}
    (h : IsExactAchievable K Ku N M R) : IsAchievable K Ku N M R :=
  fun _ _ ↦ ⟨M, R, le_rfl, by linarith, h⟩

/-- Uniform exact achievability implies exact achievability for every full-support demand law. -/
theorem IsExactAchievable.isExactAchievableFor {K Ku N : ℕ} {M R : ℝ}
    (h : IsExactAchievable K Ku N M R) {demandPMF : PMF (Fin Ku → Fin K)}
    (hsupp : ∀ θ, demandPMF θ ≠ 0) :
    IsExactAchievableFor K Ku N demandPMF M R := by
  obtain ⟨S, hL, hunc, hmem, hgen⟩ := h
  obtain ⟨hdec, hpriv, hload⟩ := hgen demandPMF hsupp
  exact ⟨S, hL, hunc, hmem, hdec, hpriv, hload⟩

/-- Uniform achievability implies achievability for every full-support demand law. -/
theorem IsAchievable.isAchievableFor {K Ku N : ℕ} {M R : ℝ}
    (h : IsAchievable K Ku N M R) {demandPMF : PMF (Fin Ku → Fin K)}
    (hsupp : ∀ θ, demandPMF θ ≠ 0) :
    IsAchievableFor K Ku N demandPMF M R := by
  intro ε hε
  obtain ⟨M', R', hM', hR', hex⟩ := h ε hε
  exact ⟨M', R', hM', hR', hex.isExactAchievableFor hsupp⟩

/-- Uniform demand distribution over all `K ^ Ku` demand vectors when `K ≥ 1`. -/
def uniformDemandPMF (K Ku : ℕ) [NeZero K] : PMF (Fin Ku → Fin K) :=
  PMF.uniformFintype (Fin Ku → Fin K)

/-- The uniform demand distribution assigns strictly positive probability to every demand vector. -/
theorem uniformDemandPMF_apply_ne_zero {K Ku : ℕ} [NeZero K] (θ : Fin Ku → Fin K) :
    uniformDemandPMF K Ku θ ≠ 0 := by
  rw [uniformDemandPMF, PMF.uniformFintype_apply]
  exact ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)

/-! ### 3. Verification Criteria for Decodability, Privacy, and Load -/

section VerificationCriteria

variable {K Ku N : ℕ} (S : PrivateRetrievalScheme K Ku N)

/-- If user `u` can deterministically reconstruct `W_{θ_u}` from `(θ, Q_{1:N}^{[θ]}, A_{1:N}^{[θ]},
Z_u)`, then `S` is decodable for every demand distribution. -/
theorem isDecodable_of_decoder
    (dec : ∀ u : Fin Ku, (Fin Ku → Fin K) →
      (∀ n, S.Query n) → (∀ n, S.Answer n) → S.Cache u → (Fin S.msgLen → ZMod 2))
    (hdec : ∀ u w θ r,
      dec u θ (S.queryFn θ r) (fun n ↦ S.answerFn n (S.queryFn θ r n) w) (S.cacheFn u w) = w (θ u))
    (demandPMF : PMF (Fin Ku → Fin K)) :
    S.IsDecodable demandPMF := by
  rw [PrivateRetrievalScheme.isDecodable_def]
  intro u
  let g : ((Fin Ku → Fin K) × (∀ n, S.Query n) × (∀ n, S.Answer n) × S.Cache u) →
      (Fin S.msgLen → ZMod 2) :=
    fun x ↦ dec u x.1 x.2.1 x.2.2.1 x.2.2.2
  have hcomp : S.desiredMsgRV u =
      g ∘ (fun ω ↦ (S.demandRV ω, S.queryAllRV ω, S.answerAllRV ω, S.cacheRV u ω)) := by
    ext ⟨w, θ, r⟩ i
    simp only [PrivateRetrievalScheme.desiredMsgRV_apply, Function.comp_apply,
      PrivateRetrievalScheme.demandRV_apply, PrivateRetrievalScheme.queryAllRV_apply,
      PrivateRetrievalScheme.answerAllRV_def, PrivateRetrievalScheme.cacheRV_apply, g]
    exact congrArg (fun f ↦ f i) (hdec u w θ r).symm
  rw [hcomp]
  exact InformationTheory.condEntropyRVReal_comp_self
    Measurable.of_discrete Measurable.of_discrete.aemeasurable

/-- If user `u` can deterministically reconstruct `W_{θ_u}` from `(Q_{1:N}^{[θ]}, A_{1:N}^{[θ]},
Z_u)` alone without explicitly reading `θ`, then `S` is decodable for every demand distribution. -/
theorem isDecodable_of_queryDecoder
    (dec : ∀ u : Fin Ku,
      (∀ n, S.Query n) → (∀ n, S.Answer n) → S.Cache u → (Fin S.msgLen → ZMod 2))
    (hdec : ∀ u w θ r,
      dec u (S.queryFn θ r) (fun n ↦ S.answerFn n (S.queryFn θ r n) w) (S.cacheFn u w) = w (θ u))
    (demandPMF : PMF (Fin Ku → Fin K)) :
    S.IsDecodable demandPMF :=
  isDecodable_of_decoder S (fun u _ q a z ↦ dec u q a z) hdec demandPMF

private lemma singleton_jointMeasure_eq {demandPMF : PMF (Fin Ku → Fin K)}
    (w : Fin K → Fin S.msgLen → ZMod 2) (θ : Fin Ku → Fin K) (r : S.QueryRand) :
    S.jointMeasure demandPMF {(w, θ, r)} =
      (PMF.uniformFintype (Fin K → Fin S.msgLen → ZMod 2) w) *
        (demandPMF θ * S.queryPMF r) := by
  rw [PrivateRetrievalScheme.jointMeasure_def, ← Set.singleton_prod_singleton,
    ← Set.singleton_prod_singleton, Measure.prod_prod, Measure.prod_prod,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]

/-- If for each database `n`, the marginal law of `Q_n^{[θ]}` under `S.queryPMF` is independent of
`θ`, then `S` satisfies database-wise privacy for every demand distribution. -/
theorem isPrivate_of_marginal_query_eq
    (qLaw : ∀ n : Fin N, PMF (S.Query n))
    (hqLaw : ∀ (n : Fin N) (θ : Fin Ku → Fin K),
      S.queryPMF.map (fun r ↦ S.queryFn θ r n) = qLaw n)
    (demandPMF : PMF (Fin Ku → Fin K)) :
    S.IsPrivate demandPMF := by
  classical
  rw [PrivateRetrievalScheme.isPrivate_def]
  intro n
  let P := S.jointMeasure demandPMF
  let V : S.SampleSpace → (S.Query n × (Fin K → Fin S.msgLen → ZMod 2)) :=
    fun ω ↦ (S.queryRV n ω, S.allMsgRV ω)
  let obs : (S.Query n × (Fin K → Fin S.msgLen → ZMod 2)) →
      (S.Query n × S.Answer n × (Fin K → Fin S.msgLen → ZMod 2) ×
        (∀ u : Fin Ku, S.Cache u)) :=
    fun x ↦ (x.1, S.answerFn n x.1 x.2, x.2, fun u ↦ S.cacheFn u x.2)
  have hobs_eq : (fun ω ↦ (S.queryRV n ω, S.answerRV n ω, S.allMsgRV ω, S.allCacheRV ω)) =
      obs ∘ V := by
    ext1 ω
    simp [obs, V, PrivateRetrievalScheme.answerRV_apply, PrivateRetrievalScheme.allCacheRV_def]
  rw [hobs_eq, InformationTheory.mutualInfoRV_eq_zero_iff_indepFun
    Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable]
  have hind : S.demandRV ⟂ᵢ[P] V := by
    rw [indepFun_iff_measure_inter_preimage_eq_mul]
    intro s t _ _
    have hmeas_s : S.demandRV ⁻¹' s =
        ((Finset.univ.filter fun ω : S.SampleSpace ↦ ω.2.1 ∈ s :
          Finset S.SampleSpace) : Set S.SampleSpace) := by
      ext ⟨w, θ, r⟩; simp
    let unifW := PMF.uniformFintype (Fin K → Fin S.msgLen → ZMod 2)
    have hsum_all : ∀ (p : S.SampleSpace → Prop) [DecidablePred p],
        P ((Finset.univ.filter p : Finset S.SampleSpace) : Set S.SampleSpace) =
          ∑ w : Fin K → Fin S.msgLen → ZMod 2, ∑ θ : Fin Ku → Fin K, ∑ r : S.QueryRand,
            if p (w, θ, r) then unifW w * (demandPMF θ * S.queryPMF r) else 0 := by
      intro p _
      rw [← sum_measure_singleton (s := Finset.univ.filter p), Finset.sum_filter]
      simp_rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun w _ ↦ Finset.sum_congr rfl fun θ _ ↦
        Finset.sum_congr rfl fun r _ ↦ ?_
      split_ifs with hp
      · exact singleton_jointMeasure_eq S w θ r
      · rfl
    have hq_sum : ∀ (θ : Fin Ku → Fin K) (q : S.Query n),
        (∑ r : S.QueryRand, if S.queryFn θ r n = q then S.queryPMF r else 0) = qLaw n q := by
      intro θ q
      rw [← hqLaw n θ, PMF.map_apply, tsum_fintype]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      by_cases h : S.queryFn θ r n = q
      · subst h; simp
      · simp [h, Ne.symm h]
    let muS : Set (Fin Ku → Fin K) → ℝ≥0∞ :=
      fun s0 ↦ ∑ θ : Fin Ku → Fin K, if θ ∈ s0 then demandPMF θ else 0
    have h_inter_val : ∀ s0 : Set (Fin Ku → Fin K),
        P (S.demandRV ⁻¹' s0 ∩ V ⁻¹' t) =
          muS s0 *
          (∑ w : Fin K → Fin S.msgLen → ZMod 2, ∑ q : S.Query n,
            if (q, w) ∈ t then unifW w * qLaw n q else 0) := by
      intro s0
      have hmeas_inter0 : (S.demandRV ⁻¹' s0 ∩ V ⁻¹' t) =
          ((Finset.univ.filter fun ω : S.SampleSpace ↦
            ω.2.1 ∈ s0 ∧ (S.queryFn ω.2.1 ω.2.2 n, ω.1) ∈ t :
            Finset S.SampleSpace) : Set S.SampleSpace) := by
        ext ⟨w, θ, r⟩; simp [V]
      rw [hmeas_inter0, hsum_all]
      have h1 : (∑ w : Fin K → Fin S.msgLen → ZMod 2, ∑ θ : Fin Ku → Fin K, ∑ r : S.QueryRand,
          if θ ∈ s0 ∧ (S.queryFn θ r n, w) ∈ t then
            unifW w * (demandPMF θ * S.queryPMF r)
          else 0) =
          ∑ w, ∑ θ : Fin Ku → Fin K, if θ ∈ s0 then ∑ q : S.Query n,
            if (q, w) ∈ t then unifW w * (demandPMF θ * qLaw n q) else 0 else 0 := by
        refine Finset.sum_congr rfl fun w _ ↦ Finset.sum_congr rfl fun θ _ ↦ ?_
        by_cases hθ : θ ∈ s0
        · simp only [hθ, true_and, ↓reduceIte]
          have hfib : (∑ r : S.QueryRand,
              if (S.queryFn θ r n, w) ∈ t then
                unifW w * (demandPMF θ * S.queryPMF r)
              else 0) =
              ∑ q : S.Query n, ∑ r : S.QueryRand,
                if S.queryFn θ r n = q then
                  (if (q, w) ∈ t then unifW w * (demandPMF θ * S.queryPMF r) else 0)
                else 0 := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            rw [Finset.sum_eq_single (S.queryFn θ r n)]
            · simp
            · intro q _ hne; simp [Ne.symm hne]
            · intro hmem; exact absurd (Finset.mem_univ _) hmem
          rw [hfib]
          refine Finset.sum_congr rfl fun q _ ↦ ?_
          by_cases hqw : (q, w) ∈ t
          · simp_rw [ite_eq_left hqw]
            have hmul : ∀ r : S.QueryRand,
                (if S.queryFn θ r n = q then unifW w * (demandPMF θ * S.queryPMF r) else 0) =
                  unifW w * (demandPMF θ * if S.queryFn θ r n = q then S.queryPMF r else 0) :=
              fun r ↦ by split_ifs <;> simp
            simp_rw [hmul, ← Finset.mul_sum, hq_sum θ q]
          · simp_rw [ite_eq_right hqw, ite_self, Finset.sum_const_zero]
        · simp_rw [ite_eq_right hθ,
            ite_eq_right (fun h : θ ∈ s0 ∧ _ ↦ hθ h.1), Finset.sum_const_zero]
      rw [h1]
      have h2 : ∀ w : Fin K → Fin S.msgLen → ZMod 2,
          (∑ θ : Fin Ku → Fin K, if θ ∈ s0 then ∑ q : S.Query n,
            if (q, w) ∈ t then unifW w * (demandPMF θ * qLaw n q) else 0 else 0) =
          muS s0 * ∑ q : S.Query n, if (q, w) ∈ t then unifW w * qLaw n q else 0 := fun w ↦ by
        dsimp only [muS]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun θ _ ↦ ?_
        by_cases hθ : θ ∈ s0
        · simp_rw [ite_eq_left hθ]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun q _ ↦ ?_
          split_ifs <;> ring
        · simp_rw [ite_eq_right hθ, zero_mul]
      simp_rw [h2, ← Finset.mul_sum]
    have hs_val : P (S.demandRV ⁻¹' s) = muS s := by
      dsimp only [muS]
      rw [hmeas_s, hsum_all, Finset.sum_comm]
      dsimp only
      refine Finset.sum_congr rfl fun θ _ ↦ ?_
      by_cases hθ : θ ∈ s
      · simp_rw [ite_eq_left hθ, ← Finset.mul_sum]
        have hq1 : (∑ r : S.QueryRand, S.queryPMF r) = 1 :=
          (tsum_fintype fun r : S.QueryRand ↦ S.queryPMF r).symm.trans S.queryPMF.tsum_coe
        have hw1 : (∑ w : Fin K → Fin S.msgLen → ZMod 2, unifW w) = 1 :=
          (tsum_fintype fun w ↦ unifW w).symm.trans unifW.tsum_coe
        rw [hq1, mul_one, ← Finset.sum_mul, hw1, one_mul]
      · simp_rw [ite_eq_right hθ, Finset.sum_const_zero]
    have ht_val : P (V ⁻¹' t) =
        ∑ w : Fin K → Fin S.msgLen → ZMod 2, ∑ q : S.Query n,
          if (q, w) ∈ t then unifW w * qLaw n q else 0 := by
      have ht_eq : V ⁻¹' t = S.demandRV ⁻¹' Set.univ ∩ V ⁻¹' t := by simp
      rw [ht_eq, h_inter_val Set.univ]
      have huniv_sum : muS Set.univ = 1 := by
        have hsum_eq : muS Set.univ = ∑ θ : Fin Ku → Fin K, demandPMF θ :=
          Finset.sum_congr rfl fun θ _ ↦ by simp
        rw [hsum_eq]
        exact (tsum_fintype fun θ : Fin Ku → Fin K ↦ demandPMF θ).symm.trans demandPMF.tsum_coe
      rw [huniv_sum, one_mul]
    rw [h_inter_val s, hs_val, ht_val]
  exact hind.comp measurable_id Measurable.of_discrete

/-- If `α` has cardinality at most `2 ^ b`, then the bit-entropy of any `X : Ω → α` is at
most `b`. -/
theorem shannonEntropyRVReal_div_log_two_le_of_card_le
    {α : Type*} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {Ω : Type*} [MeasurableSpace Ω] (X : Ω → α) (P : Measure Ω) [IsProbabilityMeasure P]
    {b : ℕ} (hcard : Fintype.card α ≤ 2 ^ b) :
    InformationTheory.shannonEntropyRVReal X P / Real.log 2 ≤ b := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let _ : Nonempty α := nonempty_of_isProbabilityMeasure (P.map X)
  have hpos : 0 < Fintype.card α := Fintype.card_pos
  rw [div_le_iff₀ hlog2]
  have hle1 : InformationTheory.shannonEntropyRVReal X P ≤ Real.log (Fintype.card α : ℝ) :=
    InformationTheory.shannonEntropyReal_le_log_card (P.map X)
  have hle2 : Real.log (Fintype.card α : ℝ) ≤ Real.log ((2 : ℝ) ^ b) :=
    Real.log_le_log (by exact_mod_cast hpos) (by exact_mod_cast hcard)
  have hpow : Real.log ((2 : ℝ) ^ b) = (b : ℝ) * Real.log 2 := by
    rw [Real.log_pow]
  exact hle1.trans (hle2.trans_eq hpow)

/-- If `X : Ω → (Fin b → ZMod 2)` pushes `P` forward to the uniform PMF on `Fin b → ZMod 2`, then
its bit-entropy equals `b`. -/
theorem shannonEntropyRVReal_div_log_two_eq_of_uniform
    {b : ℕ} {Ω : Type*} [MeasurableSpace Ω] (X : Ω → (Fin b → ZMod 2))
    (P : Measure Ω)
    (hunif : P.map X = (PMF.uniformFintype (Fin b → ZMod 2)).toMeasure) :
    InformationTheory.shannonEntropyRVReal X P / Real.log 2 = b := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [InformationTheory.shannonEntropyRVReal_def, hunif,
    InformationTheory.shannonEntropyReal_toMeasure]
  have hcard : Fintype.card (Fin b → ZMod 2) = 2 ^ b := by
    simp [ZMod.card]
  have hunif_all : ∀ x : Fin b → ZMod 2,
      (PMF.uniformFintype (Fin b → ZMod 2)).toMeasure {x} =
        (Fintype.card (Fin b → ZMod 2) : ℝ≥0∞)⁻¹ := fun x ↦ by
    rw [(PMF.uniformFintype (Fin b → ZMod 2)).toMeasure_apply_singleton x
      (measurableSet_singleton x), PMF.uniformFintype_apply]
  have hent := (InformationTheory.shannonEntropyReal_eq_log_card_iff
    (PMF.uniformFintype (Fin b → ZMod 2)).toMeasure).2 hunif_all
  rw [InformationTheory.shannonEntropyReal_toMeasure] at hent
  rw [hent, hcard, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow,
    mul_div_cancel_right₀ _ hlog2.ne']

end VerificationCriteria

end Papers.arxiv_2102_01643
