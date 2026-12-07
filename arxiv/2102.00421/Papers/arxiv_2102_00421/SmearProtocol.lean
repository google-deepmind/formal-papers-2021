module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nati Linial, Adi Shraibman, "Larger
   Corner-Free Sets from Better NOF Exactly-$N$ Protocols", arXiv:2102.00421,
   https://arxiv.org/abs/2102.00421. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Computability.CommunicationComplexity.ExactlyN
public import Papers.arxiv_2102_00421.CornerProtocol
public import Papers.arxiv_2102_00421.SetCover

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Log

/-!
# Proposition 2.1: Typical-to-Worst-Case NOF Smearing (`arXiv:2102.00421`)

This module formalizes Proposition 2.1 (`\label{smear}`, `shraibman2021.tex` lines 467–498) of
Nati Linial and Adi Shraibman, *"Larger Corner-Free Sets from Better NOF Exactly-$N$ Protocols"*
(`arXiv:2102.00421v2`), using standard Lean axioms only.

Given a $c$-bit deterministic three-player NOF protocol that decides integer addition $x + y = z$
(or active-triangle Exactly-$N$, $x + y + z = N$) whenever $(x, y)$ belongs to a dense subset
$S \subseteq [N] \times [N]$ (for all $z$), the greedy planar shift cover
`greedyGridShiftCover` (`SetCover.lean`) covers $[N] \times [N]$ by $O(\log N)$ translates of $S$.
Player $P_z$ broadcasts the binary index of a covering shift $\Delta = (\Delta_1, \Delta_2)$ in
$\lceil \log_2 |F| \rceil = O(\log \log N)$ bits, player $P_x$ broadcasts a $1$-bit range guard on
the shifted third coordinate, and all three players simulate the given protocol on the translated
triple, yielding an explicit worst-case NOF protocol on all inputs.

## Main declarations

- `Papers.«arxiv-2102.00421».encodeShiftIdx`, `Papers.«arxiv-2102.00421».decodeShiftIdx`,
  `Papers.«arxiv-2102.00421».decodeShiftIdx_encodeShiftIdx`: computable binary encoding and
  decoding of shift indices in `Nat.clog 2 k` bits.
- `Papers.«arxiv-2102.00421».smearAdditionProtocol`,
  `Papers.«arxiv-2102.00421».computes_smearAdditionProtocol`,
  `Papers.«arxiv-2102.00421».smearExactlyNOfAdditionProtocol`,
  `Papers.«arxiv-2102.00421».computes_smearExactlyNOfAdditionProtocol`,
  `Papers.«arxiv-2102.00421».nofComplexity_le_of_tenth_dense_additionProtocol`,
  `Papers.«arxiv-2102.00421».nofComplexity_exactlyNFun_le_add_logb_logb_of_additionProtocol`:
  Proposition 2.1 in the Section 2 addition formulation (`additionFun N` and its `+ 1`-bit lift to
  `exactlyNFun N`), with explicit `80 log_2 N` (`1/10`-density) and general `(8 / α) log_2 N`
  (`O(log log N)`) complexity bounds.
- `Papers.«arxiv-2102.00421».smearActiveExactlyNProtocol`,
  `Papers.«arxiv-2102.00421».computes_smearActiveExactlyNProtocol`,
  `Papers.«arxiv-2102.00421».nofComplexity_exactlyNFun_le_of_active_dense`: Proposition 2.1
  directly for `exactlyNFun N` when the typical set $S$ lies in `activeTriangle N`.
- `Papers.«arxiv-2102.00421».counterexample_smear_shift_out_of_range`,
  `Papers.«arxiv-2102.00421».unrestricted_smear_implies_polyLogLog_conjecture`: genuine-carrier
  discrepancy witnesses showing why an unrestricted `S ⊆ [N]^2` without the active-region or
  `[2, 2N]` addition guard both forces negative shifts outside `[N]^2` and makes the `0`-bit
  constant-`false` protocol vacuously valid on `[N/2 + 1, N]^2`.
-/

public section

open scoped Finset

namespace Papers.arxiv_2102_00421

open CommunicationComplexity

/-! ### 1. Computable Binary Encoding and Clamped Decoding of Shift Indices -/

section BinaryIndex

/-- Computable `Nat.clog 2 k`-bit binary encoding of an index `idx : Fin k`. -/
def encodeShiftIdx {k : ℕ} (idx : Fin k) (t : Fin (Nat.clog 2 k)) : Bool :=
  idx.1.testBit t.1

/-- Definitional unfolding of `encodeShiftIdx`. -/
lemma encodeShiftIdx_def {k : ℕ} (idx : Fin k) :
    encodeShiftIdx idx = fun t : Fin (Nat.clog 2 k) ↦ idx.1.testBit t.1 := by rfl

/-- Evaluation formula for `encodeShiftIdx`. -/
@[simp, grind =] lemma encodeShiftIdx_apply {k : ℕ} (idx : Fin k) (t : Fin (Nat.clog 2 k)) :
    encodeShiftIdx idx t = idx.1.testBit t.1 := by rfl

/-- Computable binary decoding of a bit-vector `τ : Fin (Nat.clog 2 k) → Bool` into `Fin k`
(for `0 < k`), clamping out-of-range codes `≥ k` to `⟨0, hk⟩`. -/
def decodeShiftIdx {k : ℕ} (hk : 0 < k) (τ : Fin (Nat.clog 2 k) → Bool) : Fin k :=
  let val := ∑ t : Fin (Nat.clog 2 k), if τ t then 2 ^ t.1 else 0
  if hlt : val < k then ⟨val, hlt⟩ else ⟨0, hk⟩

/-- Definitional unfolding of `decodeShiftIdx`. -/
lemma decodeShiftIdx_def {k : ℕ} (hk : 0 < k) (τ : Fin (Nat.clog 2 k) → Bool) :
    decodeShiftIdx hk τ =
      let val := ∑ t : Fin (Nat.clog 2 k), if τ t then 2 ^ t.1 else 0
      if hlt : val < k then ⟨val, hlt⟩ else ⟨0, hk⟩ := by rfl

private lemma sum_testBit_eq_of_lt {B : ℕ} :
    ∀ {n : ℕ}, n < 2 ^ B → (∑ t : Fin B, if n.testBit t.1 then 2 ^ t.1 else 0) = n := by
  induction B with
  | zero =>
    intro n hn
    obtain rfl : n = 0 := by omega
    simp
  | succ B ih =>
    intro n hn
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, Fin.val_succ, Nat.testBit_zero]
    have hdiv : n / 2 < 2 ^ B := by rw [Nat.pow_succ] at hn; omega
    have htail :
        (∑ x : Fin B, if n.testBit (x.1 + 1) then 2 ^ (x.1 + 1) else 0) =
          2 * ∑ x : Fin B, if (n / 2).testBit x.1 then 2 ^ x.1 else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      have htb : n.testBit (x.1 + 1) = (n / 2).testBit x.1 := by
        simpa [pow_one] using Nat.testBit_add n x.1 1
      rw [htb, pow_succ']
      split_ifs <;> ring
    rw [htail, ih hdiv]
    by_cases hmod : n % 2 = 1
    · simp only [hmod, decide_true, ↓reduceIte]; omega
    · simp only [hmod, decide_false, Bool.false_eq_true, ↓reduceIte]; omega

/-- `decodeShiftIdx` is a left inverse to `encodeShiftIdx` on `Fin k`. -/
@[simp, grind =] theorem decodeShiftIdx_encodeShiftIdx {k : ℕ} (hk : 0 < k) (idx : Fin k) :
    decodeShiftIdx hk (encodeShiftIdx idx) = idx := by
  have hpow : k ≤ 2 ^ Nat.clog 2 k := (Nat.clog_le_iff_le_pow (by decide)).mp le_rfl
  have hsum :
      (∑ t : Fin (Nat.clog 2 k), if encodeShiftIdx idx t then 2 ^ t.1 else 0) = idx.1 :=
    sum_testBit_eq_of_lt (lt_of_lt_of_le idx.isLt hpow)
  rw [decodeShiftIdx_def]
  dsimp only
  simp only [hsum, idx.isLt, ↓reduceDIte]

end BinaryIndex

/-! ### 2. Computable Shift Selection and Sequential NOF Simulation -/

section ShiftSelectionAndCompose

/-- Enumerate a finite shift set `F : Finset (ℤ × ℤ)` via `Fin #F` using lexicographic order on
`ℤ ×ₗ ℤ`. -/
def shiftAtIdx (F : Finset (ℤ × ℤ)) (idx : Fin #F) : ℤ × ℤ :=
  ofLex (((F.map ⟨toLex, toLex.injective⟩).orderEmbOfFin
    (by simp [Finset.card_map])) idx)

private lemma shiftAtIdx_mem (F : Finset (ℤ × ℤ)) (idx : Fin #F) :
    shiftAtIdx F idx ∈ F := by
  unfold shiftAtIdx
  have hmem := Finset.orderEmbOfFin_mem (F.map ⟨toLex, toLex.injective⟩)
    (by simp [Finset.card_map]) idx
  rcases Finset.mem_map.mp hmem with ⟨d, hd, heq⟩
  simpa using (congrArg ofLex heq ▸ hd)

private lemma exists_shiftAtIdx_eq {F : Finset (ℤ × ℤ)} {Δ : ℤ × ℤ} (hΔ : Δ ∈ F) :
    ∃ idx : Fin #F, shiftAtIdx F idx = Δ := by
  let F' := F.map ⟨toLex, toLex.injective⟩
  have hcard : #F' = #F := Finset.card_map _
  have hmem : toLex Δ ∈ F' := Finset.mem_map.mpr ⟨Δ, hΔ, rfl⟩
  let idx : Fin #F := (F'.orderIsoOfFin hcard).symm ⟨toLex Δ, hmem⟩
  refine ⟨idx, ?_⟩
  unfold shiftAtIdx
  change ofLex ((F'.orderEmbOfFin hcard) idx) = Δ
  rw [← Finset.coe_orderIsoOfFin_apply F' hcard idx]
  simp [idx]

private def findCoveringIdx (F S_int : Finset (ℤ × ℤ)) (hF : 0 < #F) (x y : ℕ) : Fin #F :=
  let pred : Fin #F → Prop := fun idx ↦
    ((x : ℤ) - (shiftAtIdx F idx).1, (y : ℤ) - (shiftAtIdx F idx).2) ∈ S_int
  if h : ∃ idx : Fin #F, pred idx then Fin.find pred h else ⟨0, hF⟩

private lemma findCoveringIdx_spec {F S_int : Finset (ℤ × ℤ)} (hF : 0 < #F) {x y : ℕ}
    (hex : ∃ Δ ∈ F, ((x : ℤ) - Δ.1, (y : ℤ) - Δ.2) ∈ S_int) :
    let Δ := shiftAtIdx F (findCoveringIdx F S_int hF x y)
    Δ ∈ F ∧ ((x : ℤ) - Δ.1, (y : ℤ) - Δ.2) ∈ S_int := by
  rcases hex with ⟨Δ₀, hΔ₀, hmem₀⟩
  rcases exists_shiftAtIdx_eq hΔ₀ with ⟨idx₀, rfl⟩
  have hex' : ∃ idx : Fin #F,
      ((x : ℤ) - (shiftAtIdx F idx).1, (y : ℤ) - (shiftAtIdx F idx).2) ∈ S_int :=
    ⟨idx₀, hmem₀⟩
  refine ⟨shiftAtIdx_mem F _, ?_⟩
  unfold findCoveringIdx
  dsimp only
  simp only [hex', ↓reduceDIte]
  exact Fin.find_spec hex'

/-- Sequential composition of an `a`-bit Phase-1 NOF protocol `P₁` (producing public control
state `s : α`) followed by a `c`-bit Phase-2 NOF protocol `P₂ s` parameterized by `s`, with
joint output `combine s (P₂ s output)`. -/
private def composeNOF {k a c : ℕ} {X : Fin k → Type*} {α Z₁ Z₂ : Type*}
    (P₁ : NOFProtocol X α a) (P₂ : α → NOFProtocol X Z₁ c) (combine : α → Z₁ → Z₂) :
    NOFProtocol X Z₂ (a + c) where
  speaker t hist :=
    if ht : t.1 < a then
      P₁.speaker ⟨t.1, ht⟩ hist
    else
      let s := P₁.out (fun j : Fin a ↦ hist ⟨j.1, lt_of_lt_of_le j.2 (Nat.le_of_not_lt ht)⟩)
      (P₂ s).speaker ⟨t.1 - a, by omega⟩ (fun j : Fin (t.1 - a) ↦ hist ⟨a + j.1, by omega⟩)
  sendBit t i view hist :=
    if ht : t.1 < a then
      P₁.sendBit ⟨t.1, ht⟩ i view hist
    else
      let s := P₁.out (fun j : Fin a ↦ hist ⟨j.1, lt_of_lt_of_le j.2 (Nat.le_of_not_lt ht)⟩)
      (P₂ s).sendBit ⟨t.1 - a, by omega⟩ i view
        (fun j : Fin (t.1 - a) ↦ hist ⟨a + j.1, by omega⟩)
  out τ :=
    let s := P₁.out (fun j : Fin a ↦ τ ⟨j.1, by omega⟩)
    combine s ((P₂ s).out (fun j : Fin c ↦ τ ⟨a + j.1, by omega⟩))

private lemma composeNOF_stepBit_phase2 {k a c : ℕ} {X : Fin k → Type*} {α Z₁ Z₂ : Type*}
    (P₁ : NOFProtocol X α a) (P₂ : α → NOFProtocol X Z₁ c) (combine : α → Z₁ → Z₂)
    (x : ∀ j : Fin k, X j) (r : ℕ) (hr : r + 1 ≤ c) (hist : Fin (a + r) → Bool) (s : α)
    (hs : P₁.out (fun j : Fin a ↦ hist ⟨j.1, by omega⟩) = s)
    (hist₂ : Fin r → Bool)
    (hhist : (fun j : Fin r ↦ hist ⟨a + j.1, by omega⟩) = hist₂) :
    (composeNOF P₁ P₂ combine).stepBit x ⟨a + r, by omega⟩ hist =
      (P₂ s).stepBit x ⟨r, hr⟩ hist₂ := by
  have hnlt : ¬ a + r < a := by omega
  have hsub : a + r - a = r := Nat.add_sub_cancel_left a r
  rw [NOFProtocol.stepBit_eq, NOFProtocol.stepBit_eq]
  dsimp only [composeNOF]
  simp only [hnlt, ↓reduceDIte]
  have hspk :
      (if ht : a + r < a then P₁.speaker ⟨a + r, ht⟩ hist
      else
        (P₂ (P₁.out fun j : Fin a ↦ hist ⟨j.1, by omega⟩)).speaker ⟨a + r - a, by omega⟩
          fun j : Fin (a + r - a) ↦ hist ⟨a + j.1, by omega⟩) =
        (P₂ (P₁.out fun j : Fin a ↦ hist ⟨j.1, by omega⟩)).speaker ⟨a + r - a, by omega⟩
          fun j : Fin (a + r - a) ↦ hist ⟨a + j.1, by omega⟩ :=
    dite_eq_right_iff.mpr fun ht ↦ False.elim (hnlt ht)
  rw [hspk]
  have hfn :
      ∀ (r' : ℕ) (hr' : r' < c) (s' : α) (h' : Fin r' → Bool),
        r' = r → s' = s → HEq h' hist₂ →
          (P₂ s').sendBit ⟨r', hr'⟩ ((P₂ s').speaker ⟨r', hr'⟩ h') (fun j _ ↦ x j) h' =
            (P₂ s).sendBit ⟨r, hr⟩ ((P₂ s).speaker ⟨r, hr⟩ hist₂) (fun j _ ↦ x j) hist₂ := by
    rintro _ hr' _ _ rfl rfl rfl
    rfl
  refine hfn (a + r - a) _ _ _ hsub hs ?_
  refine (Fin.heq_fun_iff hsub).mpr fun i ↦ ?_
  exact congrFun hhist ⟨i.1, by omega⟩

private lemma composeNOF_run {k a c : ℕ} {X : Fin k → Type*} {α Z₁ Z₂ : Type*}
    (P₁ : NOFProtocol X α a) (P₂ : α → NOFProtocol X Z₁ c) (combine : α → Z₁ → Z₂)
    (x : ∀ j : Fin k, X j) :
    (composeNOF P₁ P₂ combine).run x = combine (P₁.run x) ((P₂ (P₁.run x)).run x) := by
  set C := composeNOF P₁ P₂ combine
  have hpre : ∀ (m : ℕ) (hm : m ≤ a),
      C.partialTranscript x m (hm.trans (Nat.le_add_right a c)) = P₁.partialTranscript x m hm := by
    intro m
    induction m with
    | zero => intro _; simp [NOFProtocol.partialTranscript_zero]
    | succ m ih =>
      intro hm; funext i
      by_cases hi : i.1 < m
      · rw [NOFProtocol.partialTranscript_succ_lt _ _ _ _ hi,
          NOFProtocol.partialTranscript_succ_lt _ _ _ _ hi, ih (Nat.le_of_succ_le hm)]
      · obtain rfl : i = ⟨m, Nat.lt_succ_self m⟩ :=
          Fin.ext (Nat.eq_of_lt_succ_of_not_lt i.isLt hi)
        rw [NOFProtocol.partialTranscript_succ_self, NOFProtocol.partialTranscript_succ_self,
          ih (Nat.le_of_succ_le hm)]
        simp only [NOFProtocol.stepBit_eq, C, composeNOF]
        split_ifs with hlt
        · have hdep : ∀ (i₁ i₂ : Fin k), i₁ = i₂ →
              P₁.sendBit ⟨m, hm⟩ i₁ (fun j _ ↦ x j)
                (P₁.partialTranscript x m (Nat.le_of_succ_le hm)) =
              P₁.sendBit ⟨m, hm⟩ i₂ (fun j _ ↦ x j)
                (P₁.partialTranscript x m (Nat.le_of_succ_le hm)) := by rintro i _ rfl; rfl
          exact hdep _ _ (by simp [hlt])
        · omega
  have hs_at : ∀ (r : ℕ) (hr : r ≤ c),
      (fun j : Fin a ↦ C.partialTranscript x (a + r) (Nat.add_le_add_left hr a) ⟨j.1, by omega⟩) =
        P₁.transcript x := by
    intro r
    induction r with
    | zero =>
      intro _
      simpa [NOFProtocol.transcript_eq] using congrArg id (hpre a le_rfl)
    | succ r ih =>
      intro hr; funext j
      have hj : j.1 < a + r := by omega
      have har : a + (r + 1) = (a + r) + 1 := by omega
      have hval : C.partialTranscript x (a + (r + 1)) (Nat.add_le_add_left hr a) ⟨j.1, by omega⟩ =
          C.partialTranscript x ((a + r) + 1) (by omega) ⟨j.1, by omega⟩ := by
        cases har; rfl
      rw [hval, NOFProtocol.partialTranscript_succ_lt C x (a + r) (by omega)
        (i := ⟨j.1, by omega⟩) hj]
      exact congrFun (ih (Nat.le_of_succ_le hr)) j
  let s := P₁.run x
  have hs_eq : ∀ (r : ℕ) (hr : r ≤ c),
      P₁.out (fun j : Fin a ↦
        C.partialTranscript x (a + r) (Nat.add_le_add_left hr a) ⟨j.1, by omega⟩) = s := by
    intro r hr; rw [hs_at r hr, ← NOFProtocol.run_eq]
  have hsuf : ∀ (r : ℕ) (hr : r ≤ c),
      (fun j : Fin r ↦
        C.partialTranscript x (a + r) (Nat.add_le_add_left hr a) ⟨a + j.1, by omega⟩) =
        (P₂ s).partialTranscript x r hr := by
    intro r
    induction r with
    | zero => intro _; funext j; exact Fin.elim0 j
    | succ r ih =>
      intro hr; funext i
      have har : a + (r + 1) = (a + r) + 1 := by omega
      by_cases hi : i.1 < r
      · have hlt : a + i.1 < a + r := by omega
        have hval : C.partialTranscript x (a + (r + 1)) (Nat.add_le_add_left hr a)
            ⟨a + i.1, by omega⟩ =
            C.partialTranscript x ((a + r) + 1) (by omega) ⟨a + i.1, by omega⟩ := by
          cases har; rfl
        rw [hval, NOFProtocol.partialTranscript_succ_lt C x (a + r) (by omega)
          (i := ⟨a + i.1, by omega⟩) hlt, NOFProtocol.partialTranscript_succ_lt _ _ _ _ hi]
        exact congrFun (ih (Nat.le_of_succ_le hr)) ⟨i.1, hi⟩
      · obtain rfl : i = ⟨r, Nat.lt_succ_self r⟩ :=
          Fin.ext (Nat.eq_of_lt_succ_of_not_lt i.isLt hi)
        have hval : C.partialTranscript x (a + (r + 1)) (Nat.add_le_add_left hr a)
            ⟨a + r, by omega⟩ =
            C.partialTranscript x ((a + r) + 1) (by omega) ⟨a + r, Nat.lt_succ_self _⟩ := by
          cases har; rfl
        rw [hval, NOFProtocol.partialTranscript_succ_self, NOFProtocol.partialTranscript_succ_self]
        exact composeNOF_stepBit_phase2 P₁ P₂ combine x r hr
          (C.partialTranscript x (a + r) (Nat.add_le_add_left (Nat.le_of_succ_le hr) a)) s
          (hs_eq r (Nat.le_of_succ_le hr)) _ (ih (Nat.le_of_succ_le hr))
  rw [NOFProtocol.run_eq, NOFProtocol.transcript_eq]
  change combine (P₁.out (fun j : Fin a ↦ C.partialTranscript x (a + c) le_rfl ⟨j.1, by omega⟩))
      ((P₂ (P₁.out (fun j : Fin a ↦ C.partialTranscript x (a + c) le_rfl ⟨j.1, by omega⟩))).out
        (fun j : Fin c ↦ C.partialTranscript x (a + c) le_rfl ⟨a + j.1, by omega⟩)) = _
  rw [hs_eq c le_rfl, hsuf c le_rfl, ← NOFProtocol.transcript_eq, ← NOFProtocol.run_eq]

/-- Broadcast an `m`-bit message computed by player `2` ($P_z$) from `(x 0, x 1)`. -/
private def broadcastPz {X : Fin 3 → Type*} {m : ℕ} (msg : X 0 → X 1 → (Fin m → Bool)) :
    NOFProtocol X (Fin m → Bool) m where
  speaker _ _ := 2
  sendBit t i view _ :=
    if hi : i = 2 then msg (view 0 (by simp [hi])) (view 1 (by simp [hi])) t else false
  out := id

private lemma broadcastPz_run {X : Fin 3 → Type*} {m : ℕ}
    (msg : X 0 → X 1 → (Fin m → Bool)) (w : ∀ i : Fin 3, X i) :
    (broadcastPz msg).run w = msg (w 0) (w 1) := by
  have hpt : ∀ (r : ℕ) (hr : r ≤ m),
      (broadcastPz msg).partialTranscript w r hr =
        fun j : Fin r ↦ msg (w 0) (w 1) ⟨j.1, lt_of_lt_of_le j.2 hr⟩ := by
    intro r
    induction r with
    | zero => intro _; funext j; exact Fin.elim0 j
    | succ r ih =>
      intro hr; funext i
      by_cases hi : i.1 < r
      · rw [NOFProtocol.partialTranscript_succ_lt _ _ _ _ hi, ih (Nat.le_of_succ_le hr)]
      · obtain rfl : i = ⟨r, Nat.lt_succ_self r⟩ :=
          Fin.ext (Nat.eq_of_lt_succ_of_not_lt i.isLt hi)
        rw [NOFProtocol.partialTranscript_succ_self, NOFProtocol.stepBit_eq]
        simp [broadcastPz]
  rw [NOFProtocol.run_eq, NOFProtocol.transcript_eq]
  simpa [broadcastPz] using hpt m le_rfl

end ShiftSelectionAndCompose

/-! ### 3. Proposition 2.1 — Addition Formulation (`additionFun N` and Lift to `exactlyNFun N`) -/

section SmearAddition

private def clampGrid (N : ℕ) (hN : 1 ≤ N) (v : ℤ) : GridElem N :=
  if hv : 1 ≤ v ∧ v ≤ (N : ℤ) then
    ⟨v.toNat, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
  else
    ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hN⟩⟩

private lemma clampGrid_coe_of_mem {N : ℕ} (hN : 1 ≤ N) {v : ℤ}
    (hv : 1 ≤ v ∧ v ≤ (N : ℤ)) : ((clampGrid N hN v : GridElem N) : ℤ) = v := by
  have hval : (clampGrid N hN v : ℕ) = v.toNat := by simp [clampGrid, hv]
  rw [hval, Int.toNat_of_nonneg (by omega)]

private lemma natMap_subset_gridSquare {N : ℕ} {S : Finset (ℕ × ℕ)}
    (hS : S ⊆ Finset.Icc 1 N ×ˢ Finset.Icc 1 N) :
    S.map Finset.natToIntGridEmbedding ⊆ gridSquare N := by
  intro p hp
  rcases Finset.mem_map.mp hp with ⟨⟨a, b⟩, hab, rfl⟩
  rcases Finset.mem_product.mp (hS hab) with ⟨ha, hb⟩
  rw [Finset.mem_Icc] at ha hb
  rw [mem_gridSquare, Finset.natToIntGridEmbedding_apply]
  omega

/-- **Proposition 2.1 — Explicit Smeared Addition Protocol**: given a `c`-bit NOF protocol `P`
for `additionFun N` that succeeds whenever `(x, y) ∈ S` (`S ⊆ [1, N]^2` nonempty), this explicit
`(Nat.clog 2 #F + 1 + c)`-bit NOF protocol uses `F = greedyGridShiftCover N (S.map ...)` to solve
`additionFun N` on **all** inputs in `[N] × [N] × [2N]`. -/
def smearAdditionProtocol {N c : ℕ} (hN : 1 ≤ N) (S : Finset (ℕ × ℕ))
    (hS : S ⊆ Finset.Icc 1 N ×ˢ Finset.Icc 1 N) (hne : S.Nonempty)
    (P : NOFProtocol (additionDom N) Bool c) :
    NOFProtocol (additionDom N) Bool
      (Nat.clog 2 #(greedyGridShiftCover N (S.map Finset.natToIntGridEmbedding)) + 1 + c) :=
  let S_int := S.map Finset.natToIntGridEmbedding
  let F := greedyGridShiftCover N S_int
  have hF_pos : 0 < #F := by
    have hcov := mem_shifted_of_greedyGridShiftCover (natMap_subset_gridSquare hS)
      hne.map (p := ((1 : ℤ), (1 : ℤ))) (by rw [mem_gridSquare]; omega)
    rcases hcov with ⟨Δ, hΔ, _⟩
    exact Finset.card_pos.mpr ⟨Δ, hΔ⟩
  let phase0 : NOFProtocol (additionDom N) (Fin (Nat.clog 2 #F) → Bool) (Nat.clog 2 #F) :=
    broadcastPz (X := additionDom N) fun x y ↦
      encodeShiftIdx (findCoveringIdx F S_int hF_pos x.1 y.1)
  let phase1 : NOFProtocol (additionDom N) ((ℤ × ℤ) × Bool) (Nat.clog 2 #F + 1) :=
    phase0.appendBit 0
      (fun view τ ↦
        let Δ := shiftAtIdx F (decodeShiftIdx hF_pos τ)
        let z := (view 2 (by decide) : ℕ)
        decide (2 ≤ (z : ℤ) - Δ.1 - Δ.2 ∧ (z : ℤ) - Δ.1 - Δ.2 ≤ 2 * (N : ℤ)))
      (fun τ inRange ↦ (shiftAtIdx F (decodeShiftIdx hF_pos τ), inRange))
  let phase2 : (ℤ × ℤ) × Bool → NOFProtocol (additionDom N) Bool c := fun ⟨Δ, inRange⟩ ↦
    if inRange then
      P.comap fun i ↦ match i with
        | ⟨0, _⟩ => fun x ↦ clampGrid N hN ((x.1 : ℤ) - Δ.1)
        | ⟨1, _⟩ => fun y ↦ clampGrid N hN ((y.1 : ℤ) - Δ.2)
        | ⟨2, _⟩ => fun z ↦ clampGrid (2 * N) (by omega) ((z.1 : ℤ) - Δ.1 - Δ.2)
    else
      { speaker := fun _ _ ↦ 0, sendBit := fun _ _ _ _ ↦ false, out := fun _ ↦ false }
  composeNOF phase1 phase2 (fun s b ↦ s.2 && b)

/-- **Correctness of `smearAdditionProtocol`**: if `P` agrees with `additionFun N` for all
`(x, y) ∈ S` and all `z ∈ [2, 2N]`, then `smearAdditionProtocol` computes `additionFun N` on
**every** input `(x, y, z) ∈ [N] × [N] × [2N]`. -/
theorem computes_smearAdditionProtocol {N c : ℕ} (hN : 1 ≤ N) {S : Finset (ℕ × ℕ)}
    (hS : S ⊆ Finset.Icc 1 N ×ˢ Finset.Icc 1 N) (hne : S.Nonempty)
    {P : NOFProtocol (additionDom N) Bool c}
    (hP : ∀ w : ∀ i : Fin 3, additionDom N i,
      ((w 0 : ℕ), (w 1 : ℕ)) ∈ S → 2 ≤ (w 2 : ℕ) → P.run w = additionFun N w) :
    (smearAdditionProtocol hN S hS hne P).Computes (additionFun N) := by
  rw [NOFProtocol.computes_iff]
  intro w
  unfold smearAdditionProtocol
  dsimp only
  set S_int := S.map Finset.natToIntGridEmbedding
  set F := greedyGridShiftCover N S_int
  have hF_pos : 0 < #F := by
    rcases mem_shifted_of_greedyGridShiftCover (natMap_subset_gridSquare hS)
      hne.map (p := ((1 : ℤ), (1 : ℤ))) (by rw [mem_gridSquare]; omega) with ⟨Δ, hΔ, _⟩
    exact Finset.card_pos.mpr ⟨Δ, hΔ⟩
  rw [composeNOF_run]
  set phase0 : NOFProtocol (additionDom N) (Fin (Nat.clog 2 #F) → Bool) (Nat.clog 2 #F) :=
    broadcastPz (X := additionDom N) fun x y ↦
      encodeShiftIdx (findCoveringIdx F S_int hF_pos x.1 y.1)
  have hp0_tr : phase0.transcript w =
      encodeShiftIdx (findCoveringIdx F S_int hF_pos (w 0).1 (w 1).1) := by
    have hr := broadcastPz_run (X := additionDom N)
      (fun x y ↦ encodeShiftIdx (findCoveringIdx F S_int hF_pos x.1 y.1)) w
    simpa [phase0, NOFProtocol.run_eq, broadcastPz] using hr
  have hp0_run : phase0.run w =
      encodeShiftIdx (findCoveringIdx F S_int hF_pos (w 0).1 (w 1).1) := by
    rw [NOFProtocol.run_eq, hp0_tr]; rfl
  let idx := findCoveringIdx F S_int hF_pos (w 0).1 (w 1).1
  let Δ := shiftAtIdx F idx
  let z' : ℤ := ((w 2 : ℕ) : ℤ) - Δ.1 - Δ.2
  let inRange : Bool := decide (2 ≤ z' ∧ z' ≤ 2 * (N : ℤ))
  have hp1 :
      (phase0.appendBit 0
        (fun view τ ↦
          let d := shiftAtIdx F (decodeShiftIdx hF_pos τ)
          let z := (view 2 (by decide) : ℕ)
          decide (2 ≤ (z : ℤ) - d.1 - d.2 ∧ (z : ℤ) - d.1 - d.2 ≤ 2 * (N : ℤ)))
        (fun τ ir ↦ (shiftAtIdx F (decodeShiftIdx hF_pos τ), ir))).run w = (Δ, inRange) := by
    rw [NOFProtocol.appendBit_run, hp0_run, hp0_tr, decodeShiftIdx_encodeShiftIdx]
  rw [hp1]
  have hw_grid : (((w 0 : ℕ) : ℤ), ((w 1 : ℕ) : ℤ)) ∈ gridSquare N := by
    have hx := Finset.mem_Icc.mp (w 0).2
    have hy := Finset.mem_Icc.mp (w 1).2
    rw [mem_gridSquare]; omega
  have hcov := mem_shifted_of_greedyGridShiftCover (natMap_subset_gridSquare hS)
    hne.map hw_grid
  have hspec := findCoveringIdx_spec hF_pos hcov
  have hmemS_int : (((w 0 : ℕ) : ℤ) - Δ.1, ((w 1 : ℕ) : ℤ) - Δ.2) ∈ S_int := hspec.2
  rcases Finset.mem_map.mp hmemS_int with ⟨⟨x', y'⟩, hxyS, heq_pair⟩
  simp only [Finset.natToIntGridEmbedding_apply, Prod.mk.injEq] at heq_pair
  rcases Finset.mem_product.mp (hS hxyS) with ⟨hx'Icc, hy'Icc⟩
  rw [Finset.mem_Icc] at hx'Icc hy'Icc
  by_cases hir : 2 ≤ z' ∧ z' ≤ 2 * (N : ℤ)
  · have hir_true : inRange = true := decide_eq_true hir
    simp only [hir_true, ↓reduceIte, Bool.true_and, NOFProtocol.comap_run]
    let φ : ∀ i : Fin 3, additionDom N i → additionDom N i := fun i ↦ match i with
      | ⟨0, _⟩ => fun x ↦ clampGrid N hN ((x.1 : ℤ) - Δ.1)
      | ⟨1, _⟩ => fun y ↦ clampGrid N hN ((y.1 : ℤ) - Δ.2)
      | ⟨2, _⟩ => fun z ↦ clampGrid (2 * N) (by omega) ((z.1 : ℤ) - Δ.1 - Δ.2)
    let w' : ∀ i : Fin 3, additionDom N i := fun j ↦ φ j (w j)
    have hw'0 : (w' 0 : ℕ) = x' := by
      have hc := clampGrid_coe_of_mem hN (v := ((w 0 : ℕ) : ℤ) - Δ.1) ⟨by omega, by omega⟩
      exact Int.ofNat.inj (hc.trans heq_pair.1.symm)
    have hw'1 : (w' 1 : ℕ) = y' := by
      have hc := clampGrid_coe_of_mem hN (v := ((w 1 : ℕ) : ℤ) - Δ.2) ⟨by omega, by omega⟩
      exact Int.ofNat.inj (hc.trans heq_pair.2.symm)
    have hw'2_int : ((w' 2 : ℕ) : ℤ) = z' :=
      clampGrid_coe_of_mem (by omega) (v := z') ⟨by omega, by omega⟩
    have hw'_S : ((w' 0 : ℕ), (w' 1 : ℕ)) ∈ S := by rwa [hw'0, hw'1]
    have hw'2_ge2 : 2 ≤ (w' 2 : ℕ) := by omega
    change P.run w' = additionFun N w
    rw [hP w' hw'_S hw'2_ge2, additionFun_apply, additionFun_apply, hw'0, hw'1]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    omega
  · have hir_false : inRange = false := decide_eq_false hir
    simp only [hir_false, Bool.false_eq_true, ↓reduceIte, Bool.false_and]
    symm
    rw [additionFun_apply]
    exact decide_eq_false (by omega)

/-- **Proposition 2.1 — Explicit Smeared `exactlyNFun N` Protocol from Typical Addition Protocol**:
combining `smearAdditionProtocol` with the `+ 1`-bit substitution `z ↦ N - Z` (`Z ≤ N - 2`) yields
an explicit `(Nat.clog 2 #F + 2 + c)`-bit NOF protocol computing `exactlyNFun N` on **all**
triples `(X, Y, Z) ∈ [N]^3`. -/
def smearExactlyNOfAdditionProtocol {N c : ℕ} (hN : 1 ≤ N) (S : Finset (ℕ × ℕ))
    (hS : S ⊆ Finset.Icc 1 N ×ˢ Finset.Icc 1 N) (hne : S.Nonempty)
    (P : NOFProtocol (additionDom N) Bool c) :
    NOFProtocol (fun _ : Fin 3 ↦ GridElem N) Bool
      ((Nat.clog 2 #(greedyGridShiftCover N (S.map Finset.natToIntGridEmbedding)) + 1 + c) + 1) :=
  let Q := smearAdditionProtocol hN S hS hne P
  let mapZ : GridElem N → GridElem (2 * N) := fun Z ↦
    if h : 2 ≤ N - Z.1 then
      ⟨N - Z.1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
    else
      ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
  let φ : ∀ i : Fin 3, GridElem N → additionDom N i
    | ⟨0, _⟩ => id
    | ⟨1, _⟩ => id
    | ⟨2, _⟩ => mapZ
  (Q.comap φ).appendBit 0 (fun view _ ↦ decide (2 ≤ N - (view 2 (by decide) : ℕ)))
    (fun b₁ b₂ ↦ b₁ && b₂)

/-- **Correctness of `smearExactlyNOfAdditionProtocol`** on all `(X, Y, Z) ∈ [N]^3`. -/
theorem computes_smearExactlyNOfAdditionProtocol {N c : ℕ} (hN : 1 ≤ N) {S : Finset (ℕ × ℕ)}
    (hS : S ⊆ Finset.Icc 1 N ×ˢ Finset.Icc 1 N) (hne : S.Nonempty)
    {P : NOFProtocol (additionDom N) Bool c}
    (hP : ∀ w : ∀ i : Fin 3, additionDom N i,
      ((w 0 : ℕ), (w 1 : ℕ)) ∈ S → 2 ≤ (w 2 : ℕ) → P.run w = additionFun N w) :
    (smearExactlyNOfAdditionProtocol hN S hS hne P).Computes (exactlyNFun N) := by
  have hQ := computes_smearAdditionProtocol hN hS hne hP
  rw [NOFProtocol.computes_iff] at hQ ⊢
  intro w
  unfold smearExactlyNOfAdditionProtocol
  dsimp only
  rw [NOFProtocol.appendBit_run, NOFProtocol.comap_run, hQ]
  have hx1 : 1 ≤ (w 0 : ℕ) := (Finset.mem_Icc.mp (w 0).2).1
  have hy1 : 1 ≤ (w 1 : ℕ) := (Finset.mem_Icc.mp (w 1).2).1
  have hzN : (w 2 : ℕ) ≤ N := (Finset.mem_Icc.mp (w 2).2).2
  by_cases hz : 2 ≤ N - (w 2 : ℕ)
  · apply Bool.eq_iff_iff.mpr
    simp only [additionFun_apply, exactlyNFun_apply, id_eq, hz, ↓reduceDIte, Bool.and_eq_true,
      decide_eq_true_eq, and_true]
    omega
  · simp only [hz, decide_false, Bool.and_false, exactlyNFun_apply]
    exact (decide_eq_false (by omega)).symm

private lemma clog_le_logb_add_one {k : ℕ} (hk : 1 ≤ k) :
    (Nat.clog 2 k : ℝ) ≤ Real.logb 2 (k : ℝ) + 1 := by
  by_cases hk1 : k = 1
  · subst hk1; simp
  · have hk2 : 1 < k := by omega
    have hm_pos : 0 < Nat.clog 2 k := Nat.clog_pos (by decide) hk2
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hm_pos)
    have hnot : ¬ Nat.clog 2 k ≤ m := by omega
    rw [Nat.clog_le_iff_le_pow (by decide), not_le] at hnot
    have hpow : (2 : ℝ) ^ m < (k : ℝ) := by exact_mod_cast hnot
    have hlog := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by positivity) hpow
    rw [← Real.rpow_natCast, Real.logb_rpow (by norm_num) (by norm_num)] at hlog
    rw [hm]
    push_cast
    linarith

private lemma clog_greedyGridShiftCover_le {N : ℕ} (hN : 4 ≤ N) {α : ℝ} (hα : 0 < α)
    {S : Finset (ℕ × ℕ)} (hS : S ⊆ Finset.Icc 1 N ×ˢ Finset.Icc 1 N)
    (hdens : α * (N : ℝ) ^ 2 ≤ (#S : ℝ)) :
    (Nat.clog 2 #(greedyGridShiftCover N (S.map Finset.natToIntGridEmbedding)) : ℝ) ≤
      Real.logb 2 (Real.logb 2 (N : ℝ)) + Real.logb 2 (8 / α) + 1 := by
  have hspec := greedyGridShiftCover_spec_of_density (by omega : 2 ≤ N)
    (natMap_subset_gridSquare hS) hα (by simpa using hdens)
  have hF_pos : 1 ≤ #(greedyGridShiftCover N (S.map Finset.natToIntGridEmbedding)) := by
    rcases hspec.2.1 ((1 : ℤ), (1 : ℤ)) (by rw [mem_gridSquare]; omega) with ⟨Δ, hΔ, _⟩
    exact Finset.one_le_card.mpr ⟨Δ, hΔ⟩
  have hlogN_pos : 0 < Real.logb 2 (N : ℝ) :=
    Real.logb_pos (by norm_num) (by exact_mod_cast (show 1 < N by omega))
  have hF_real_pos :
      (0 : ℝ) < (#(greedyGridShiftCover N (S.map Finset.natToIntGridEmbedding)) : ℝ) := by
    exact_mod_cast hF_pos
  have hlogF :
      Real.logb 2 (#(greedyGridShiftCover N (S.map Finset.natToIntGridEmbedding)) : ℝ) ≤
        Real.logb 2 (8 / α) + Real.logb 2 (Real.logb 2 (N : ℝ)) := by
    have hle := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hF_real_pos hspec.2.2
    rwa [Real.logb_mul (by positivity) hlogN_pos.ne'] at hle
  have hclog := clog_le_logb_add_one hF_pos
  linarith

/-- **Concrete `1/10`-Density Complexity Bound (`shraibman2021.tex` line 497)**: if `2 ≤ N`,
`S ⊆ [1, N]^2` has `(N : ℝ)^2 / 10 ≤ #S`, and `P` is a `c`-bit protocol for `additionFun N`
succeeding on `S × [2, 2N]`, then:
1. `nofComplexity (additionFun N) ≤ c + Nat.clog 2 ⌊80 * Real.logb 2 N⌋₊ + 1`, and
2. `nofComplexity (exactlyNFun N) ≤ c + Nat.clog 2 ⌊80 * Real.logb 2 N⌋₊ + 2`. -/
theorem nofComplexity_le_of_tenth_dense_additionProtocol {N c : ℕ} (hN : 2 ≤ N)
    {S : Finset (ℕ × ℕ)} (hS : S ⊆ Finset.Icc 1 N ×ˢ Finset.Icc 1 N)
    (hdens : (N : ℝ) ^ 2 / 10 ≤ (#S : ℝ))
    {P : NOFProtocol (additionDom N) Bool c}
    (hP : ∀ w : ∀ i : Fin 3, additionDom N i,
      ((w 0 : ℕ), (w 1 : ℕ)) ∈ S → 2 ≤ (w 2 : ℕ) → P.run w = additionFun N w) :
    nofComplexity (additionFun N) ≤ c + Nat.clog 2 ⌊80 * Real.logb 2 (N : ℝ)⌋₊ + 1 ∧
      nofComplexity (exactlyNFun N) ≤ c + Nat.clog 2 ⌊80 * Real.logb 2 (N : ℝ)⌋₊ + 2 := by
  have hS_pos : 0 < (#S : ℝ) := lt_of_lt_of_le (by positivity) hdens
  have hne : S.Nonempty := Finset.card_pos.mp (by exact_mod_cast hS_pos)
  have h80 :
      (#(greedyGridShiftCover N (S.map Finset.natToIntGridEmbedding)) : ℝ) ≤
        80 * Real.logb 2 (N : ℝ) :=
    card_greedyGridShiftCover_le_eighty_logb hN (natMap_subset_gridSquare hS)
      (by simpa using hdens)
  have hfloor :
      #(greedyGridShiftCover N (S.map Finset.natToIntGridEmbedding)) ≤
        ⌊80 * Real.logb 2 (N : ℝ)⌋₊ := Nat.le_floor h80
  have hclog :
      Nat.clog 2 #(greedyGridShiftCover N (S.map Finset.natToIntGridEmbedding)) ≤
        Nat.clog 2 ⌊80 * Real.logb 2 (N : ℝ)⌋₊ := Nat.clog_mono_right 2 hfloor
  have h1 := nofComplexity_le_of_computes
    (computes_smearAdditionProtocol (by omega : 1 ≤ N) hS hne hP)
  have h2 := nofComplexity_le_of_computes
    (computes_smearExactlyNOfAdditionProtocol (by omega : 1 ≤ N) hS hne hP)
  exact ⟨by omega, by omega⟩

/-- **Proposition 2.1 (`smear_additionFun_to_exactlyNFun`)**: discrete ceiling complexity bound
lifting a `c`-bit NOF protocol for `additionFun N` on an `α`-dense subset `S ⊆ [1, N]^2` (`2 ≤ N`)
to `nofComplexity (exactlyNFun N) ≤ c + Nat.clog 2 ⌈(8 / α) * Real.logb 2 N⌉₊ + 2`. -/
theorem smear_additionFun_to_exactlyNFun {N c : ℕ} (hN : 2 ≤ N) {α : ℝ} (hα : 0 < α)
    {S : Finset (ℕ × ℕ)} (hS : S ⊆ Finset.Icc 1 N ×ˢ Finset.Icc 1 N)
    (hdens : α * (N : ℝ) ^ 2 ≤ (#S : ℝ))
    {P : NOFProtocol (additionDom N) Bool c}
    (hP : ∀ w : ∀ i : Fin 3, additionDom N i,
      ((w 0 : ℕ), (w 1 : ℕ)) ∈ S → 2 ≤ (w 2 : ℕ) → P.run w = additionFun N w) :
    nofComplexity (exactlyNFun N) ≤
      c + Nat.clog 2 ⌈(8 / α) * Real.logb 2 (N : ℝ)⌉₊ + 2 := by
  have hS_pos : 0 < (#S : ℝ) := lt_of_lt_of_le (by positivity) hdens
  have hne : S.Nonempty := Finset.card_pos.mp (by exact_mod_cast hS_pos)
  have hspec := greedyGridShiftCover_spec_of_density hN
    (natMap_subset_gridSquare hS) hα (by simpa using hdens)
  have hceil :
      #(greedyGridShiftCover N (S.map Finset.natToIntGridEmbedding)) ≤
        ⌈(8 / α) * Real.logb 2 (N : ℝ)⌉₊ := by
    exact_mod_cast hspec.2.2.trans (Nat.le_ceil _)
  have hclog :
      Nat.clog 2 #(greedyGridShiftCover N (S.map Finset.natToIntGridEmbedding)) ≤
        Nat.clog 2 ⌈(8 / α) * Real.logb 2 (N : ℝ)⌉₊ := Nat.clog_mono_right 2 hceil
  have hcost := nofComplexity_le_of_computes
    (computes_smearExactlyNOfAdditionProtocol (by omega : 1 ≤ N) hS hne hP)
  omega

/-- **General `α`-Density `O(log log N)` Complexity Bound (Proposition 2.1)**: if `4 ≤ N`,
`0 < α`, `S ⊆ [1, N]^2` satisfies `α * N^2 ≤ #S`, and `P` is a `c`-bit NOF protocol for
`additionFun N` succeeding on `S × [2, 2N]`, then
`nofComplexity (exactlyNFun N) ≤ c + log_2(log_2 N) + log_2(8 / α) + 3`. -/
theorem nofComplexity_exactlyNFun_le_add_logb_logb_of_additionProtocol {N c : ℕ} (hN : 4 ≤ N)
    {α : ℝ} (hα : 0 < α) {S : Finset (ℕ × ℕ)} (hS : S ⊆ Finset.Icc 1 N ×ˢ Finset.Icc 1 N)
    (hdens : α * (N : ℝ) ^ 2 ≤ (#S : ℝ))
    {P : NOFProtocol (additionDom N) Bool c}
    (hP : ∀ w : ∀ i : Fin 3, additionDom N i,
      ((w 0 : ℕ), (w 1 : ℕ)) ∈ S → 2 ≤ (w 2 : ℕ) → P.run w = additionFun N w) :
    (nofComplexity (exactlyNFun N) : ℝ) ≤
      (c : ℝ) + Real.logb 2 (Real.logb 2 (N : ℝ)) + Real.logb 2 (8 / α) + 3 := by
  have hS_pos : 0 < (#S : ℝ) := lt_of_lt_of_le (by positivity) hdens
  have hne : S.Nonempty := Finset.card_pos.mp (by exact_mod_cast hS_pos)
  have hcost_nat := nofComplexity_le_of_computes
    (computes_smearExactlyNOfAdditionProtocol (by omega : 1 ≤ N) hS hne hP)
  have hcost_real :
      (nofComplexity (exactlyNFun N) : ℝ) ≤
        (c : ℝ) + (Nat.clog 2 #(greedyGridShiftCover N (S.map Finset.natToIntGridEmbedding)) : ℝ) +
          2 := by
    have : nofComplexity (exactlyNFun N) ≤
        c + Nat.clog 2 #(greedyGridShiftCover N (S.map Finset.natToIntGridEmbedding)) + 2 := by
      omega
    exact_mod_cast this
  have hclog := clog_greedyGridShiftCover_le hN hα hS hdens
  linarith

end SmearAddition

/-! ### 4. Proposition 2.1 — Direct Active-Triangle `exactlyNFun N` Formulation -/

section SmearActiveExactlyN

/-- **Proposition 2.1 — Direct Active-Triangle Protocol**: if `3 ≤ N`, `S ⊆ activeTriangle N` is
nonempty, and `P` is a `c`-bit NOF protocol for `exactlyNFun N` that succeeds whenever
`(X, Y) ∈ S` (for every `Z ∈ [1, N]`), this explicit `(Nat.clog 2 #F + 1 + c)`-bit NOF protocol
computes `exactlyNFun N` on **all** inputs `(X, Y, Z) ∈ [N]^3`. -/
def smearActiveExactlyNProtocol {N c : ℕ} (hN : 3 ≤ N) (S : Finset (ℕ × ℕ))
    (hS : S ⊆ activeTriangle N) (hne : S.Nonempty)
    (P : NOFProtocol (fun _ : Fin 3 ↦ GridElem N) Bool c) :
    NOFProtocol (fun _ : Fin 3 ↦ GridElem N) Bool
      (Nat.clog 2 #(greedyGridShiftCover N (S.map Finset.natToIntGridEmbedding)) + 1 + c) :=
  let S_int := S.map Finset.natToIntGridEmbedding
  let F := greedyGridShiftCover N S_int
  have hS_sq : S ⊆ Finset.Icc 1 N ×ˢ Finset.Icc 1 N := hS.trans (activeTriangle_subset N)
  have hF_pos : 0 < #F := by
    rcases mem_shifted_of_greedyGridShiftCover (natMap_subset_gridSquare hS_sq)
      hne.map (p := ((1 : ℤ), (1 : ℤ))) (by rw [mem_gridSquare]; omega) with ⟨Δ, hΔ, _⟩
    exact Finset.card_pos.mpr ⟨Δ, hΔ⟩
  let phase0 : NOFProtocol (fun _ : Fin 3 ↦ GridElem N)
      (Fin (Nat.clog 2 #F) → Bool) (Nat.clog 2 #F) :=
    broadcastPz (X := fun _ : Fin 3 ↦ GridElem N) fun x y ↦
      encodeShiftIdx (findCoveringIdx F S_int hF_pos x.1 y.1)
  let phase1 : NOFProtocol (fun _ : Fin 3 ↦ GridElem N) ((ℤ × ℤ) × Bool)
      (Nat.clog 2 #F + 1) :=
    phase0.appendBit 0
      (fun view τ ↦
        let Δ := shiftAtIdx F (decodeShiftIdx hF_pos τ)
        let Z := (view 2 (by decide) : ℕ)
        decide (1 ≤ (Z : ℤ) + Δ.1 + Δ.2 ∧ (Z : ℤ) + Δ.1 + Δ.2 ≤ (N : ℤ)))
      (fun τ inRange ↦ (shiftAtIdx F (decodeShiftIdx hF_pos τ), inRange))
  let phase2 : (ℤ × ℤ) × Bool → NOFProtocol (fun _ : Fin 3 ↦ GridElem N) Bool c :=
    fun ⟨Δ, inRange⟩ ↦
      if inRange then
        P.comap fun i ↦ match i with
          | ⟨0, _⟩ => fun X ↦ clampGrid N (by omega) ((X.1 : ℤ) - Δ.1)
          | ⟨1, _⟩ => fun Y ↦ clampGrid N (by omega) ((Y.1 : ℤ) - Δ.2)
          | ⟨2, _⟩ => fun Z ↦ clampGrid N (by omega) ((Z.1 : ℤ) + Δ.1 + Δ.2)
      else
        { speaker := fun _ _ ↦ 0, sendBit := fun _ _ _ _ ↦ false, out := fun _ ↦ false }
  composeNOF phase1 phase2 (fun s b ↦ s.2 && b)

/-- **Correctness of `smearActiveExactlyNProtocol`**: computes `exactlyNFun N` on all `[N]^3`. -/
theorem computes_smearActiveExactlyNProtocol {N c : ℕ} (hN : 3 ≤ N) {S : Finset (ℕ × ℕ)}
    (hS : S ⊆ activeTriangle N) (hne : S.Nonempty)
    {P : NOFProtocol (fun _ : Fin 3 ↦ GridElem N) Bool c}
    (hP : ∀ w : Fin 3 → GridElem N, ((w 0 : ℕ), (w 1 : ℕ)) ∈ S → P.run w = exactlyNFun N w) :
    (smearActiveExactlyNProtocol hN S hS hne P).Computes (exactlyNFun N) := by
  rw [NOFProtocol.computes_iff]
  intro w
  unfold smearActiveExactlyNProtocol
  dsimp only
  have hS_sq : S ⊆ Finset.Icc 1 N ×ˢ Finset.Icc 1 N := hS.trans (activeTriangle_subset N)
  set S_int := S.map Finset.natToIntGridEmbedding
  set F := greedyGridShiftCover N S_int
  have hF_pos : 0 < #F := by
    rcases mem_shifted_of_greedyGridShiftCover (natMap_subset_gridSquare hS_sq)
      hne.map (p := ((1 : ℤ), (1 : ℤ))) (by rw [mem_gridSquare]; omega) with ⟨Δ, hΔ, _⟩
    exact Finset.card_pos.mpr ⟨Δ, hΔ⟩
  rw [composeNOF_run]
  set phase0 : NOFProtocol (fun _ : Fin 3 ↦ GridElem N)
      (Fin (Nat.clog 2 #F) → Bool) (Nat.clog 2 #F) :=
    broadcastPz (X := fun _ : Fin 3 ↦ GridElem N) fun x y ↦
      encodeShiftIdx (findCoveringIdx F S_int hF_pos x.1 y.1)
  have hp0_tr : phase0.transcript w =
      encodeShiftIdx (findCoveringIdx F S_int hF_pos (w 0).1 (w 1).1) := by
    have hr := broadcastPz_run (X := fun _ : Fin 3 ↦ GridElem N)
      (fun x y ↦ encodeShiftIdx (findCoveringIdx F S_int hF_pos x.1 y.1)) w
    simpa [phase0, NOFProtocol.run_eq, broadcastPz] using hr
  have hp0_run : phase0.run w =
      encodeShiftIdx (findCoveringIdx F S_int hF_pos (w 0).1 (w 1).1) := by
    rw [NOFProtocol.run_eq, hp0_tr]; rfl
  let idx := findCoveringIdx F S_int hF_pos (w 0).1 (w 1).1
  let Δ := shiftAtIdx F idx
  let Z' : ℤ := ((w 2 : ℕ) : ℤ) + Δ.1 + Δ.2
  let inRange : Bool := decide (1 ≤ Z' ∧ Z' ≤ (N : ℤ))
  have hp1 :
      (phase0.appendBit 0
        (fun view τ ↦
          let d := shiftAtIdx F (decodeShiftIdx hF_pos τ)
          let Z := (view 2 (by decide) : ℕ)
          decide (1 ≤ (Z : ℤ) + d.1 + d.2 ∧ (Z : ℤ) + d.1 + d.2 ≤ (N : ℤ)))
        (fun τ ir ↦ (shiftAtIdx F (decodeShiftIdx hF_pos τ), ir))).run w = (Δ, inRange) := by
    rw [NOFProtocol.appendBit_run, hp0_run, hp0_tr, decodeShiftIdx_encodeShiftIdx]
  rw [hp1]
  have hw_grid : (((w 0 : ℕ) : ℤ), ((w 1 : ℕ) : ℤ)) ∈ gridSquare N := by
    have hx := Finset.mem_Icc.mp (w 0).2
    have hy := Finset.mem_Icc.mp (w 1).2
    rw [mem_gridSquare]; omega
  have hspec := findCoveringIdx_spec hF_pos
    (mem_shifted_of_greedyGridShiftCover (natMap_subset_gridSquare hS_sq) hne.map hw_grid)
  have hmemS_int : (((w 0 : ℕ) : ℤ) - Δ.1, ((w 1 : ℕ) : ℤ) - Δ.2) ∈ S_int := hspec.2
  rcases Finset.mem_map.mp hmemS_int with ⟨⟨x', y'⟩, hxyS, heq_pair⟩
  simp only [Finset.natToIntGridEmbedding_apply, Prod.mk.injEq] at heq_pair
  rcases mem_activeTriangle.mp (hS hxyS) with ⟨hx'Icc, hy'Icc, hsum_lt⟩
  rw [Finset.mem_Icc] at hx'Icc hy'Icc
  by_cases hir : 1 ≤ Z' ∧ Z' ≤ (N : ℤ)
  · have hir_true : inRange = true := decide_eq_true hir
    simp only [hir_true, ↓reduceIte, Bool.true_and, NOFProtocol.comap_run]
    let φ : Fin 3 → GridElem N → GridElem N := fun i ↦ match i with
      | ⟨0, _⟩ => fun X ↦ clampGrid N (by omega) ((X.1 : ℤ) - Δ.1)
      | ⟨1, _⟩ => fun Y ↦ clampGrid N (by omega) ((Y.1 : ℤ) - Δ.2)
      | ⟨2, _⟩ => fun Z ↦ clampGrid N (by omega) ((Z.1 : ℤ) + Δ.1 + Δ.2)
    let w' : Fin 3 → GridElem N := fun j ↦ φ j (w j)
    have hN_one : 1 ≤ N := by omega
    have hw'0 : (w' 0 : ℕ) = x' := by
      have hc := clampGrid_coe_of_mem hN_one (v := ((w 0 : ℕ) : ℤ) - Δ.1) ⟨by omega, by omega⟩
      exact Int.ofNat.inj (hc.trans heq_pair.1.symm)
    have hw'1 : (w' 1 : ℕ) = y' := by
      have hc := clampGrid_coe_of_mem hN_one (v := ((w 1 : ℕ) : ℤ) - Δ.2) ⟨by omega, by omega⟩
      exact Int.ofNat.inj (hc.trans heq_pair.2.symm)
    have hw'2_int : ((w' 2 : ℕ) : ℤ) = Z' :=
      clampGrid_coe_of_mem hN_one (v := Z') ⟨by omega, by omega⟩
    have hw'_S : ((w' 0 : ℕ), (w' 1 : ℕ)) ∈ S := by rwa [hw'0, hw'1]
    change P.run w' = exactlyNFun N w
    rw [hP w' hw'_S, exactlyNFun_apply, exactlyNFun_apply, hw'0, hw'1]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    dsimp only [Z'] at hw'2_int
    omega
  · have hir_false : inRange = false := decide_eq_false hir
    simp only [hir_false, Bool.false_eq_true, ↓reduceIte, Bool.false_and]
    symm
    rw [exactlyNFun_apply]
    dsimp only [Z'] at hir
    exact decide_eq_false (by omega)

/-- **`O(log log N)` Bound for Active-Triangle `exactlyNFun N` Smearing**: if `4 ≤ N`, `0 < α`,
`S ⊆ activeTriangle N` satisfies `α * N^2 ≤ #S`, and `P` is a `c`-bit protocol agreeing with
`exactlyNFun N` on `S × [1, N]`, then
`nofComplexity (exactlyNFun N) ≤ c + log_2(log_2 N) + log_2(8 / α) + 2`. -/
theorem nofComplexity_exactlyNFun_le_of_active_dense {N c : ℕ} (hN : 4 ≤ N) {α : ℝ} (hα : 0 < α)
    {S : Finset (ℕ × ℕ)} (hS : S ⊆ activeTriangle N) (hdens : α * (N : ℝ) ^ 2 ≤ (#S : ℝ))
    {P : NOFProtocol (fun _ : Fin 3 ↦ GridElem N) Bool c}
    (hP : ∀ w : Fin 3 → GridElem N, ((w 0 : ℕ), (w 1 : ℕ)) ∈ S → P.run w = exactlyNFun N w) :
    (nofComplexity (exactlyNFun N) : ℝ) ≤
      (c : ℝ) + Real.logb 2 (Real.logb 2 (N : ℝ)) + Real.logb 2 (8 / α) + 2 := by
  have hS_pos : 0 < (#S : ℝ) := lt_of_lt_of_le (by positivity) hdens
  have hne : S.Nonempty := Finset.card_pos.mp (by exact_mod_cast hS_pos)
  have hS_sq : S ⊆ Finset.Icc 1 N ×ˢ Finset.Icc 1 N := hS.trans (activeTriangle_subset N)
  have hcost_nat := nofComplexity_le_of_computes
    (computes_smearActiveExactlyNProtocol (by omega : 3 ≤ N) hS hne hP)
  have hcost_real :
      (nofComplexity (exactlyNFun N) : ℝ) ≤
        (c : ℝ) + (Nat.clog 2 #(greedyGridShiftCover N (S.map Finset.natToIntGridEmbedding)) : ℝ) +
          1 := by
    have : nofComplexity (exactlyNFun N) ≤
        c + Nat.clog 2 #(greedyGridShiftCover N (S.map Finset.natToIntGridEmbedding)) + 1 := by
      omega
    exact_mod_cast this
  have hclog := clog_greedyGridShiftCover_le hN hα hS_sq hdens
  linarith

end SmearActiveExactlyN

/-! ### 5. Compiled-Source Discrepancy Witnesses for `README.md#formalization-notes` -/

section ErrataWitnesses

/-- Upper-right quadrant `S = [⌊N/2⌋ + 1, N]^2 ⊆ [1, N]^2` of density `≥ 1/4`, where
`x + y + z ≥ N + 3 > N` for every `z ∈ [1, N]`. -/
def upperQuadrant (N : ℕ) : Finset (ℕ × ℕ) :=
  Finset.Icc (N / 2 + 1) N ×ˢ Finset.Icc (N / 2 + 1) N

private lemma upperQuadrant_subset (N : ℕ) :
    upperQuadrant N ⊆ Finset.Icc 1 N ×ˢ Finset.Icc 1 N := by
  intro ⟨x, y⟩ hp
  simp only [upperQuadrant, Finset.mem_product, Finset.mem_Icc] at hp ⊢
  omega

private lemma quarter_sq_le_card_upperQuadrant {N : ℕ} (hN : 2 ≤ N) :
    (N : ℝ) ^ 2 / 4 ≤ (#(upperQuadrant N) : ℝ) := by
  have hcard : #(upperQuadrant N) = (N - N / 2) ^ 2 := by
    rw [upperQuadrant, Finset.card_product, Nat.card_Icc, sq]
    have : N + 1 - (N / 2 + 1) = N - N / 2 := by omega
    rw [this]
  have hnat : N ^ 2 ≤ 4 * #(upperQuadrant N) := by
    rw [hcard]
    have h2 : N ≤ 2 * (N - N / 2) := by omega
    calc N ^ 2 ≤ (2 * (N - N / 2)) ^ 2 := Nat.pow_le_pow_left h2 2
      _ = 4 * (N - N / 2) ^ 2 := by ring
  have hreal : (N : ℝ) ^ 2 ≤ 4 * (#(upperQuadrant N) : ℝ) := by exact_mod_cast hnat
  linarith

/-- **Counterexample Witness for `README.md#formalization-notes`
(`counterexample_smear_shift_out_of_range`)**: for
every `N ≥ 3`, `S = upperQuadrant N` satisfies:
1. `S ⊆ [1, N]^2` and `(N : ℝ)^2 / 4 ≤ #S` (`1/4`-dense);
2. the `0`-bit constant-`false` NOF protocol agrees with `exactlyNFun N` on `S × [1, N]`;
3. yet for the accepting input `(1, 1, N - 2)` (`1 + 1 + (N - 2) = N`) and **every** shift
   `Δ : ℤ × ℤ` translating `(1, 1)` into `S`, both coordinates of `Δ` are strictly negative
   (`Δ ∉ [1, N]^2`), and the shifted third coordinate `(N - 2) + Δ.1 + Δ.2 ≤ 0` (in fact `≤ -2`
   whenever `N ≥ 6`, and `≤ -1` whenever `N ≥ 4`) lies strictly outside `[1, N]`. -/
theorem counterexample_smear_shift_out_of_range {N : ℕ} (hN : 3 ≤ N) :
    let S := upperQuadrant N
    let P_false : NOFProtocol (fun _ : Fin 3 ↦ GridElem N) Bool 0 :=
      { speaker := fun t _ ↦ Fin.elim0 t
        sendBit := fun t _ _ _ ↦ Fin.elim0 t
        out := fun _ ↦ false }
    S ⊆ Finset.Icc 1 N ×ˢ Finset.Icc 1 N ∧
      (N : ℝ) ^ 2 / 4 ≤ (#S : ℝ) ∧
      (∀ w : Fin 3 → GridElem N, ((w 0 : ℕ), (w 1 : ℕ)) ∈ S → P_false.run w = exactlyNFun N w) ∧
      (∀ Δ : ℤ × ℤ,
        ((1 : ℤ) - Δ.1, (1 : ℤ) - Δ.2) ∈ S.map Finset.natToIntGridEmbedding →
          Δ.1 < 0 ∧ Δ.2 < 0 ∧
          Δ ∉ Finset.Icc (1 : ℤ) (N : ℤ) ×ˢ Finset.Icc (1 : ℤ) (N : ℤ) ∧
          ((N - 2 : ℕ) : ℤ) + Δ.1 + Δ.2 ≤ 0 ∧
          ((N - 2 : ℕ) : ℤ) + Δ.1 + Δ.2 ∉ Finset.Icc (1 : ℤ) (N : ℤ)) := by
  refine ⟨upperQuadrant_subset N, quarter_sq_le_card_upperQuadrant (by omega), ?_, ?_⟩
  · intro w hwS
    simp only [upperQuadrant, Finset.mem_product, Finset.mem_Icc] at hwS
    have hz1 : 1 ≤ (w 2 : ℕ) := (Finset.mem_Icc.mp (w 2).2).1
    rw [NOFProtocol.run_eq, exactlyNFun_apply]
    exact (decide_eq_false (by omega)).symm
  · intro Δ hmem
    rcases Finset.mem_map.mp hmem with ⟨⟨a, b⟩, hab, heq⟩
    simp only [upperQuadrant, Finset.mem_product, Finset.mem_Icc] at hab
    simp only [Finset.natToIntGridEmbedding_apply, Prod.mk.injEq] at heq
    have hle0 : ((N - 2 : ℕ) : ℤ) + Δ.1 + Δ.2 ≤ 0 := by
      have : 2 * (N / 2 + 1) ≥ N + 1 := by omega
      omega
    refine ⟨by omega, by omega, ?_, hle0, ?_⟩
    · simp only [Finset.mem_product, Finset.mem_Icc]
      omega
    · simp only [Finset.mem_Icc]
      omega

/-- **Unrestricted-Smear Consequence (`unrestricted_smear_implies_polyLogLog_conjecture`)**: if
literal Proposition 2.1 held for *arbitrary* `(1/4)`-dense subsets `S ⊆ [1, N]^2` of
`exactlyNFun N` without restricting `S` to the active triangle `x + y < N` (or requiring `P` to
solve `additionFun N` on `[2, 2N]`), then applying it to the `0`-bit constant-`false` protocol on
`upperQuadrant N` would unconditionally establish `ExactlyNPolyLogLogConjecture` (and
`ExactlyNSubSqrtLogConjecture`). -/
theorem unrestricted_smear_implies_polyLogLog_conjecture
    (hUnrestricted : ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in Filter.atTop,
      ∀ (S : Finset (ℕ × ℕ)) (P : NOFProtocol (fun _ : Fin 3 ↦ GridElem N) Bool 0),
        S ⊆ Finset.Icc 1 N ×ˢ Finset.Icc 1 N →
        (N : ℝ) ^ 2 / 4 ≤ (#S : ℝ) →
        (∀ w : Fin 3 → GridElem N, ((w 0 : ℕ), (w 1 : ℕ)) ∈ S → P.run w = exactlyNFun N w) →
        (nofComplexity (exactlyNFun N) : ℝ) ≤ C * Real.logb 2 (Real.logb 2 (N : ℝ))) :
    ExactlyNPolyLogLogConjecture ∧ ExactlyNSubSqrtLogConjecture := by
  have hpoly : ExactlyNPolyLogLogConjecture := by
    rcases hUnrestricted with ⟨C, hC, hEv⟩
    rw [exactlyNPolyLogLogConjecture_iff_exists_isBigO]
    refine ⟨1, Asymptotics.IsBigO.of_bound C ?_⟩
    have hll : Filter.Tendsto (fun N : ℕ ↦ Real.logb 2 (Real.logb 2 (N : ℝ)))
        Filter.atTop Filter.atTop :=
      (Real.tendsto_logb_atTop (by norm_num : (1 : ℝ) < 2)).comp
        ((Real.tendsto_logb_atTop (by norm_num : (1 : ℝ) < 2)).comp tendsto_natCast_atTop_atTop)
    filter_upwards [hEv, Filter.eventually_ge_atTop 3,
      hll.eventually_ge_atTop (0 : ℝ)] with N hN h3 h0
    obtain ⟨hsub, hdens, hP, _⟩ := counterexample_smear_shift_out_of_range h3
    have hle := hN (upperQuadrant N)
      { speaker := fun t _ ↦ Fin.elim0 t, sendBit := fun t _ _ _ ↦ Fin.elim0 t,
        out := fun _ ↦ false } hsub hdens hP
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), pow_one, Real.norm_of_nonneg h0]
    exact hle
  exact ⟨hpoly, hpoly.to_subSqrtLog⟩

end ErrataWitnesses

end Papers.arxiv_2102_00421
