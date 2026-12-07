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

public import Papers.arxiv_2102_00421.CarryEntropy
public import Papers.arxiv_2102_00421.CornerProtocol
public import Papers.arxiv_2102_00421.SmearProtocol

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Max

/-!
# Protocol 2, Theorem 1.3, and Theorem 1.1 (`arXiv:2102.00421`)

Completes the formalization of Linial and Shraibman, *"Larger Corner-Free Sets from Better NOF
Exactly-$N$ Protocols"* (`arXiv:2102.00421v2`), using standard Lean axioms only:
- **Protocol 2 (`\label{full_prtcl}`)**: `typicalCarryPairSet`, `protocolTwoCost`,
  `typicalAdditionProtocol`, `typicalExactlyNProtocol`, and exact correctness theorems.
- **Schedule (Eq. `(4)` `\label{d_and_q}`, Eq. `(3)` `\label{qnd}`)**: `optDim`, `optBase`,
  `optBuckets`, `two_mul_lt_optBase_pow_optDim`, and eventual `q(N)^(d(N)-2) ≤ N` bounds.
- **Theorem 1.3 (`\label{main_p}`, Eq. `(2)`)**: explicit total NOF protocols
  `linialShraibmanAdditionProtocol` (`linialShraibmanAddCost`) and
  `linialShraibmanExactlyNProtocol` (`linialShraibmanCost`) with two-sided asymptotic complexity
  `2 √(log_2 e) √(log_2 N) + o(√(log_2 N))`.
- **Theorem 1.1 (`\label{lb:corner}`)**: explicit corner-free subsets
  `linialShraibmanCornerFreeSet N ⊆ [1, N] × [1, N]`, `theorem_1_1_explicit_cornerFreeSet`,
  `theorem_1_1_cornerFreeDensity`, and `eventually_behrend_lt_linialShraibman`.
-/

public section

open scoped Finset

namespace Papers.arxiv_2102_00421

open CommunicationComplexity Filter

/-! ### 1. Protocol 2 (`\label{full_prtcl}`): Typical-Carry NOF Protocols -/

section ProtocolTwo

/-- The typical-carry pair set `S ⊆ [1, N] × [1, N]` of pairs `(x, y)` with typical carry vector. -/
def typicalCarryPairSet (N q d r : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter fun p ↦
    carryBoolVec q d p.1 p.2 ∈ typicalCarryFinset q d r p.2

/-- Definitional unfolding of `typicalCarryPairSet`. -/
lemma typicalCarryPairSet_def (N q d r : ℕ) :
    typicalCarryPairSet N q d r = (Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter fun p ↦
      carryBoolVec q d p.1 p.2 ∈ typicalCarryFinset q d r p.2 := by rfl

/-- Membership characterization for `typicalCarryPairSet`. -/
@[simp, grind =] lemma mem_typicalCarryPairSet_iff {N q d r : ℕ} {p : ℕ × ℕ} :
    p ∈ typicalCarryPairSet N q d r ↔ p.1 ∈ Finset.Icc 1 N ∧ p.2 ∈ Finset.Icc 1 N ∧
      carryBoolVec q d p.1 p.2 ∈ typicalCarryFinset q d r p.2 := by
  rw [typicalCarryPairSet_def, Finset.mem_filter, Finset.mem_product, and_assoc]

/-- `typicalCarryPairSet N q d r` is a subset of `[1, N] × [1, N]`. -/
lemma typicalCarryPairSet_subset (N q d r : ℕ) :
    typicalCarryPairSet N q d r ⊆ Finset.Icc 1 N ×ˢ Finset.Icc 1 N := Finset.filter_subset _ _

/-- Integer `1/10`-density bound `N ^ 2 ≤ 10 * #(typicalCarryPairSet N q d r)`. -/
theorem sq_le_ten_mul_card_typicalCarryPairSet {N q d r : ℕ} (hq : 0 < q) (hd : 3 ≤ d)
    (hr : 0 < r) (hN : q ^ (d - 2) ≤ N) : N ^ 2 ≤ 10 * #(typicalCarryPairSet N q d r) :=
  sq_le_ten_mul_card_typical_pairs hq hd hr hN

/-- Real `1/10`-density bound `(N : ℝ) ^ 2 / 10 ≤ #(typicalCarryPairSet N q d r)`. -/
theorem tenth_sq_le_card_typicalCarryPairSet {N q d r : ℕ} (hq : 0 < q) (hd : 3 ≤ d)
    (hr : 0 < r) (hN : q ^ (d - 2) ≤ N) :
    (N : ℝ) ^ 2 / 10 ≤ (#(typicalCarryPairSet N q d r) : ℝ) := by
  have h : (N : ℝ) ^ 2 ≤ 10 * (#(typicalCarryPairSet N q d r) : ℝ) := by
    exact_mod_cast sq_le_ten_mul_card_typicalCarryPairSet hq hd hr hN
  linarith

/-- Communication cost of Protocol 2 (`\label{full_prtcl}`). -/
@[expose] noncomputable def protocolTwoCost (q d r : ℕ) : ℕ :=
  carryCodeBits q d r + (Nat.clog 2 (4 * d * q ^ 2) + 2)

/-- Definitional equality for `protocolTwoCost`. -/
lemma protocolTwoCost_def (q d r : ℕ) :
    protocolTwoCost q d r = carryCodeBits q d r + (Nat.clog 2 (4 * d * q ^ 2) + 2) := by rfl

private def composeBroadcastPz {X : Fin 3 → Type*} {m c : ℕ} {Z : Type*}
    (msg : X 0 → X 1 → (Fin m → Bool)) (P₂ : (Fin m → Bool) → NOFProtocol X Z c) :
    NOFProtocol X Z (m + c) where
  speaker t hist := if ht : t.1 < m then 2 else
    (P₂ (fun j : Fin m ↦ hist ⟨j.1, lt_of_lt_of_le j.2 (Nat.le_of_not_lt ht)⟩)).speaker
      ⟨t.1 - m, by omega⟩ (fun j : Fin (t.1 - m) ↦ hist ⟨m + j.1, by omega⟩)
  sendBit t i view hist := if ht : t.1 < m then
      if hi : i = 2 then msg (view 0 (by simp [hi])) (view 1 (by simp [hi])) ⟨t.1, ht⟩ else false
    else (P₂ (fun j : Fin m ↦ hist ⟨j.1, lt_of_lt_of_le j.2 (Nat.le_of_not_lt ht)⟩)).sendBit
      ⟨t.1 - m, by omega⟩ i view (fun j : Fin (t.1 - m) ↦ hist ⟨m + j.1, by omega⟩)
  out τ := (P₂ (fun j : Fin m ↦ τ ⟨j.1, by omega⟩)).out (fun j : Fin c ↦ τ ⟨m + j.1, by omega⟩)

private lemma composeBroadcastPz_stepBit_phase2 {X : Fin 3 → Type*} {m c : ℕ} {Z : Type*}
    (msg : X 0 → X 1 → (Fin m → Bool)) (P₂ : (Fin m → Bool) → NOFProtocol X Z c)
    (w : ∀ j : Fin 3, X j) (r : ℕ) (hr : r + 1 ≤ c) (hist : Fin (m + r) → Bool)
    (τ : Fin m → Bool) (hτ : (fun j : Fin m ↦ hist ⟨j.1, by omega⟩) = τ)
    (hist₂ : Fin r → Bool) (hhist : (fun j : Fin r ↦ hist ⟨m + j.1, by omega⟩) = hist₂) :
    (composeBroadcastPz msg P₂).stepBit w ⟨m + r, by omega⟩ hist =
      (P₂ τ).stepBit w ⟨r, hr⟩ hist₂ := by
  have hnlt : ¬ m + r < m := by omega
  have hsub : m + r - m = r := Nat.add_sub_cancel_left m r
  rw [NOFProtocol.stepBit_eq, NOFProtocol.stepBit_eq]; dsimp only [composeBroadcastPz]
  simp only [hnlt, ↓reduceDIte]
  rw [show (if ht : m + r < m then (2 : Fin 3)
      else (P₂ fun j : Fin m ↦ hist ⟨j.1, by omega⟩).speaker ⟨m + r - m, by omega⟩
        fun j : Fin (m + r - m) ↦ hist ⟨m + j.1, by omega⟩) =
      (P₂ fun j : Fin m ↦ hist ⟨j.1, by omega⟩).speaker ⟨m + r - m, by omega⟩
        fun j : Fin (m + r - m) ↦ hist ⟨m + j.1, by omega⟩ from
    dite_eq_right_iff.mpr fun ht ↦ False.elim (hnlt ht)]
  have hfn : ∀ (r' : ℕ) (hr' : r' < c) (τ' : Fin m → Bool) (h' : Fin r' → Bool),
      r' = r → τ' = τ → HEq h' hist₂ →
        (P₂ τ').sendBit ⟨r', hr'⟩ ((P₂ τ').speaker ⟨r', hr'⟩ h') (fun j _ ↦ w j) h' =
          (P₂ τ).sendBit ⟨r, hr⟩ ((P₂ τ).speaker ⟨r, hr⟩ hist₂) (fun j _ ↦ w j) hist₂ := by
    rintro _ _ _ _ rfl rfl rfl; rfl
  exact hfn (m + r - m) _ _ _ hsub hτ
    ((Fin.heq_fun_iff hsub).mpr fun i ↦ congrFun hhist ⟨i.1, by omega⟩)

private lemma composeBroadcastPz_run {X : Fin 3 → Type*} {m c : ℕ} {Z : Type*}
    (msg : X 0 → X 1 → (Fin m → Bool)) (P₂ : (Fin m → Bool) → NOFProtocol X Z c)
    (w : ∀ j : Fin 3, X j) : (composeBroadcastPz msg P₂).run w = (P₂ (msg (w 0) (w 1))).run w := by
  set C := composeBroadcastPz msg P₂
  have hpre : ∀ (t : ℕ) (ht : t ≤ m), C.partialTranscript w t (ht.trans (Nat.le_add_right m c)) =
      fun j : Fin t ↦ msg (w 0) (w 1) ⟨j.1, lt_of_lt_of_le j.2 ht⟩ := by
    intro t; induction t with
    | zero => intro _; funext j; exact Fin.elim0 j
    | succ t ih =>
      intro ht; funext i; by_cases hi : i.1 < t
      · rw [NOFProtocol.partialTranscript_succ_lt _ _ _ _ hi, ih (Nat.le_of_succ_le ht)]
      · obtain rfl : i = ⟨t, Nat.lt_succ_self t⟩ := Fin.ext (Nat.eq_of_lt_succ_of_not_lt i.isLt hi)
        rw [NOFProtocol.partialTranscript_succ_self]
        simp only [NOFProtocol.stepBit_eq, C, composeBroadcastPz, show t < m from ht, ↓reduceDIte]
  have hτ_at : ∀ (r : ℕ) (hr : r ≤ c),
      (fun j : Fin m ↦ C.partialTranscript w (m + r) (Nat.add_le_add_left hr m) ⟨j.1, by omega⟩) =
        msg (w 0) (w 1) := by
    intro r; induction r with
    | zero => intro _; simpa using hpre m le_rfl
    | succ r ih =>
      intro hr; funext j; have hmr : m + (r + 1) = (m + r) + 1 := by omega
      have hval : C.partialTranscript w (m + (r + 1)) (Nat.add_le_add_left hr m) ⟨j.1, by omega⟩ =
          C.partialTranscript w ((m + r) + 1) (by omega) ⟨j.1, by omega⟩ := by cases hmr; rfl
      rw [hval, NOFProtocol.partialTranscript_succ_lt C w (m + r) (by omega) (i := ⟨j.1, by omega⟩)
        (lt_of_lt_of_le j.isLt (Nat.le_add_right m r))]
      exact congrFun (ih (Nat.le_of_succ_le hr)) j
  let τ₀ := msg (w 0) (w 1)
  have hsuf : ∀ (r : ℕ) (hr : r ≤ c),
      (fun j : Fin r ↦ C.partialTranscript w (m + r) (Nat.add_le_add_left hr m)
        ⟨m + j.1, by omega⟩) = (P₂ τ₀).partialTranscript w r hr := by
    intro r; induction r with
    | zero => intro _; funext j; exact Fin.elim0 j
    | succ r ih =>
      intro hr; funext i; have hmr : m + (r + 1) = (m + r) + 1 := by omega
      by_cases hi : i.1 < r
      · have hval : C.partialTranscript w (m + (r + 1)) (Nat.add_le_add_left hr m) ⟨m + i.1,
            by omega⟩ = C.partialTranscript w ((m + r) + 1) (by omega) ⟨m + i.1, by omega⟩ := by
          cases hmr; rfl
        rw [hval, NOFProtocol.partialTranscript_succ_lt C w (m + r) (by omega)
          (i := ⟨m + i.1, by omega⟩) (Nat.add_lt_add_left hi m),
          NOFProtocol.partialTranscript_succ_lt _ _ _ _ hi]
        exact congrFun (ih (Nat.le_of_succ_le hr)) ⟨i.1, hi⟩
      · obtain rfl : i = ⟨r, Nat.lt_succ_self r⟩ := Fin.ext (Nat.eq_of_lt_succ_of_not_lt i.isLt hi)
        have hval : C.partialTranscript w (m + (r + 1)) (Nat.add_le_add_left hr m)
            ⟨m + r, by omega⟩ =
            C.partialTranscript w ((m + r) + 1) (by omega) ⟨m + r, Nat.lt_succ_self _⟩ := by
          cases hmr; rfl
        rw [hval, NOFProtocol.partialTranscript_succ_self, NOFProtocol.partialTranscript_succ_self]
        exact composeBroadcastPz_stepBit_phase2 msg P₂ w r hr _ τ₀
          (hτ_at r (Nat.le_of_succ_le hr)) _ (ih (Nat.le_of_succ_le hr))
  rw [NOFProtocol.run_eq, NOFProtocol.transcript_eq]
  change (P₂ (fun j : Fin m ↦ C.partialTranscript w (m + c) le_rfl ⟨j.1, by omega⟩)).out
      (fun j : Fin c ↦ C.partialTranscript w (m + c) le_rfl ⟨m + j.1, by omega⟩) = _
  rw [hτ_at c le_rfl, hsuf c le_rfl, ← NOFProtocol.transcript_eq, ← NOFProtocol.run_eq]

private noncomputable def typicalVecProtocol {X : Fin 3 → Type*} {q d r : ℕ}
    (xval : X 0 → ℕ) (yval : X 1 → ℕ) (zvec : X 2 → Fin d → ℤ) :
    NOFProtocol X Bool (protocolTwoCost q d r) :=
  composeBroadcastPz (X := X) (fun x y ↦ encodeTypicalCarry q d r (yval y)
      (carryBoolVec q d (xval x) (yval y)))
    (fun τ ↦ sqNormVecAddNOFProtocol (X := X) (fun i ↦ match i with
      | ⟨0, _⟩ => fun x ↦ baseQVec q d (xval x)
      | ⟨1, _⟩ => fun y ↦ etaFromCarry q d (yval y) (decodeTypicalCarry q d r (yval y) τ)
      | ⟨2, _⟩ => zvec) (Nat.clog 2 (4 * d * q ^ 2)))

private lemma typicalVecProtocol_run {X : Fin 3 → Type*} {q d r : ℕ}
    {xval : X 0 → ℕ} {yval : X 1 → ℕ} {zvec : X 2 → Fin d → ℤ}
    (hq : 0 < q) (hd : 3 ≤ d) (hr : 0 < r) (w : ∀ i : Fin 3, X i)
    (hc_mem : carryBoolVec q d (xval (w 0)) (yval (w 1)) ∈ typicalCarryFinset q d r (yval (w 1))) :
    (typicalVecProtocol (q := q) (d := d) (r := r) xval yval zvec).run w =
      decide (baseQVec q d (xval (w 0)) + etaVec q d (xval (w 0)) (yval (w 1)) = zvec (w 2)) := by
  unfold typicalVecProtocol protocolTwoCost; rw [composeBroadcastPz_run]
  let toVec : ∀ i : Fin 3, X i → Fin d → ℤ := fun i ↦ match i with
    | ⟨0, _⟩ => fun x ↦ baseQVec q d (xval x)
    | ⟨1, _⟩ => fun y ↦ etaFromCarry q d (yval y) (decodeTypicalCarry q d r (yval y)
        (encodeTypicalCarry q d r (yval (w 1)) (carryBoolVec q d (xval (w 0)) (yval (w 1)))))
    | ⟨2, _⟩ => zvec
  have hη : toVec 1 (w 1) = etaVec q d (xval (w 0)) (yval (w 1)) := by
    dsimp only [toVec]
    rw [decodeTypicalCarry_encodeTypicalCarry hq hd hr (yval (w 1)) hc_mem,
      etaFromCarry_carryBoolVec]
  have hnorm : intSqNorm (toVec 0 (w 0) - toVec 1 (w 1)) < 2 ^ Nat.clog 2 (4 * d * q ^ 2) := by
    rw [hη]; dsimp only [toVec]; rw [intSqNorm_sub_comm]
    exact lt_of_lt_of_le (intSqNorm_etaVec_sub_baseQVec_lt hq (by omega) _ _)
      (Nat.le_pow_clog (by decide) _)
  change (sqNormVecAddNOFProtocol toVec (Nat.clog 2 (4 * d * q ^ 2))).run w = _
  rw [sqNormVecAddNOFProtocol_run toVec _ w hnorm, hη]

/-- **Protocol 2 (`\label{full_prtcl}`) for `additionFun N`**. -/
noncomputable def typicalAdditionProtocol (N q d r : ℕ) :
    NOFProtocol (additionDom N) Bool (protocolTwoCost q d r) :=
  typicalVecProtocol (q := q) (d := d) (r := r)
    (fun x ↦ x.1) (fun y ↦ y.1) (fun z ↦ baseQVec q d z.1)

/-- **Correctness of `typicalAdditionProtocol` on `typicalCarryPairSet N q d r`**. -/
theorem typicalAdditionProtocol_run {N q d r : ℕ} (hq : 0 < q) (hd : 3 ≤ d) (hr : 0 < r)
    (hqd : 2 * N < q ^ d) {w : ∀ i : Fin 3, additionDom N i}
    (hw : ((w 0 : ℕ), (w 1 : ℕ)) ∈ typicalCarryPairSet N q d r) :
    (typicalAdditionProtocol N q d r).run w = additionFun N w := by
  rcases mem_typicalCarryPairSet_iff.mp hw with ⟨hxIcc, hyIcc, hc_mem⟩
  have hxN := (Finset.mem_Icc.mp hxIcc).2; have hyN := (Finset.mem_Icc.mp hyIcc).2
  have hz2N := (Finset.mem_Icc.mp (w 2).2).2
  rw [typicalAdditionProtocol, typicalVecProtocol_run hq hd hr w hc_mem, additionFun_apply]
  exact decide_eq_decide.mpr (baseQVec_add_etaVec_eq_iff_of_lt hq (by omega) (by omega))

/-- **Protocol 2 (`\label{full_prtcl}`) directly for `exactlyNFun N`**, substituting `z = N - Z`. -/
noncomputable def typicalExactlyNProtocol (N q d r : ℕ) :
    NOFProtocol (fun _ : Fin 3 ↦ GridElem N) Bool (protocolTwoCost q d r) :=
  typicalVecProtocol (q := q) (d := d) (r := r)
    (fun x ↦ x.1) (fun y ↦ y.1) (fun Z ↦ baseQVec q d (N - Z.1))

/-- **Correctness of `typicalExactlyNProtocol` on `typicalCarryPairSet N q d r`**. -/
theorem typicalExactlyNProtocol_run {N q d r : ℕ} (hq : 0 < q) (hd : 3 ≤ d) (hr : 0 < r)
    (hqd : 2 * N < q ^ d) {w : Fin 3 → GridElem N}
    (hw : ((w 0 : ℕ), (w 1 : ℕ)) ∈ typicalCarryPairSet N q d r) :
    (typicalExactlyNProtocol N q d r).run w = exactlyNFun N w := by
  rcases mem_typicalCarryPairSet_iff.mp hw with ⟨hxIcc, hyIcc, hc_mem⟩
  have hx := Finset.mem_Icc.mp hxIcc; have hy := Finset.mem_Icc.mp hyIcc
  have hz := Finset.mem_Icc.mp (w 2).2
  rw [typicalExactlyNProtocol, typicalVecProtocol_run hq hd hr w hc_mem, exactlyNFun_apply]
  exact decide_eq_decide.mpr ((baseQVec_add_etaVec_eq_iff_of_lt hq (by omega) (by omega)).trans
    (by omega))

end ProtocolTwo

/-! ### 2. Parameter Schedule: Eq. `(4)` (`\label{d_and_q}`) and Strict Eq. `(3)` (`\label{qnd}`) -/

section ParameterSchedule

/-- Optimal dimension schedule $d(N) = \max(256, \lceil \sqrt{(2 / \lambda) \log_2(2N)} \rceil)$. -/
noncomputable def optDim (N : ℕ) : ℕ :=
  max 256 ⌈Real.sqrt ((2 / linialShraibmanLambda) * Real.logb 2 (2 * (N : ℝ)))⌉₊

/-- Definitional equality for `optDim`. -/
lemma optDim_def (N : ℕ) :
    optDim N = max 256 ⌈Real.sqrt ((2 / linialShraibmanLambda) * Real.logb 2 (2 * (N : ℝ)))⌉₊ := by
  rfl

/-- Optimal base schedule $q(N) = \lfloor (2N)^{1 / d(N)} \rfloor + 1$. -/
noncomputable def optBase (N : ℕ) : ℕ := ⌊(2 * (N : ℝ)) ^ (1 / (optDim N : ℝ))⌋₊ + 1

/-- Definitional equality for `optBase`. -/
lemma optBase_def (N : ℕ) :
    optBase N = ⌊(2 * (N : ℝ)) ^ (1 / (optDim N : ℝ))⌋₊ + 1 := by rfl

/-- Bucket-refinement parameter $r(N) = \lfloor d(N)^{1/8} \rfloor$. -/
noncomputable def optBuckets (N : ℕ) : ℕ := Nat.sqrt (Nat.sqrt (Nat.sqrt (optDim N)))

/-- Definitional equality for `optBuckets`. -/
lemma optBuckets_def (N : ℕ) :
    optBuckets N = Nat.sqrt (Nat.sqrt (Nat.sqrt (optDim N))) := by rfl

/-- Unconditional lower bound `256 ≤ optDim N`. -/
lemma two_hundred_fifty_six_le_optDim (N : ℕ) : 256 ≤ optDim N := le_max_left _ _

/-- Unconditional positivity `0 < optDim N`. -/
lemma optDim_pos (N : ℕ) : 0 < optDim N := lt_of_lt_of_le (by decide) (le_max_left _ _)

/-- Unconditional lower bound `1 ≤ optBase N`. -/
lemma one_le_optBase (N : ℕ) : 1 ≤ optBase N := Nat.succ_pos _

/-- Unconditional lower bound `2 ≤ optBuckets N`. -/
lemma two_le_optBuckets (N : ℕ) : 2 ≤ optBuckets N := by
  have hd : 256 ≤ optDim N := two_hundred_fifty_six_le_optDim N
  have h1 : 16 ≤ Nat.sqrt (optDim N) := Nat.le_sqrt.mpr (by omega)
  have h2 : 4 ≤ Nat.sqrt (Nat.sqrt (optDim N)) := Nat.le_sqrt.mpr (by omega)
  exact optBuckets_def N ▸ Nat.le_sqrt.mpr (by omega)

/-- Strict non-wraparound inequality `2 * N < (optBase N) ^ (optDim N)` for all `1 ≤ N`. -/
theorem two_mul_lt_optBase_pow_optDim {N : ℕ} (hN : 1 ≤ N) : 2 * N < (optBase N) ^ (optDim N) := by
  have hd_pos : 0 < (optDim N : ℝ) := Nat.cast_pos.mpr (optDim_pos N)
  have hlt_base : (2 * (N : ℝ)) ^ (1 / (optDim N : ℝ)) < (optBase N : ℝ) := by
    rw [optBase_def, Nat.cast_add, Nat.cast_one]; exact Nat.lt_floor_add_one _
  have hpow := Real.rpow_lt_rpow (by positivity) hlt_base hd_pos
  rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hd_pos.ne', Real.rpow_one,
    Real.rpow_natCast] at hpow
  exact_mod_cast hpow

private lemma tendsto_sqrt_dim_arg :
    Tendsto (fun N : ℕ ↦ Real.sqrt ((2 / linialShraibmanLambda) * Real.logb 2 (2 * (N : ℝ))))
      atTop atTop := by
  have hpos : 0 < 2 / linialShraibmanLambda := div_pos (by norm_num) linialShraibmanLambda_pos
  exact Real.tendsto_sqrt_atTop.comp (Tendsto.const_mul_atTop hpos
    ((Real.tendsto_logb_atTop (by norm_num : (1 : ℝ) < 2)).comp
      (Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2) tendsto_natCast_atTop_atTop)))

private lemma tendsto_optDim_atTop : Tendsto optDim atTop atTop := by
  rw [tendsto_atTop]; intro B
  filter_upwards [tendsto_sqrt_dim_arg.eventually_ge_atTop (B : ℝ)] with N hN
  exact le_trans (by exact_mod_cast hN.trans (Nat.le_ceil _)) (le_max_right _ _)

private lemma optDim_eventually_eq_ceil :
    ∀ᶠ N : ℕ in atTop,
      optDim N = ⌈Real.sqrt ((2 / linialShraibmanLambda) * Real.logb 2 (2 * (N : ℝ)))⌉₊ := by
  filter_upwards [tendsto_sqrt_dim_arg.eventually_ge_atTop (256 : ℝ)] with N hN
  exact (optDim_def N).trans (max_eq_right (by exact_mod_cast hN.trans (Nat.le_ceil _)))

private lemma eventually_optDim_real_le_two_rpow :
    ∀ᶠ N : ℕ in atTop, (optDim N : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / (optDim N : ℝ)) := by
  have hlam := linialShraibmanLambda_pos
  have hpos : 0 < 2 / linialShraibmanLambda := div_pos (by norm_num) hlam
  have hexp_dom : Tendsto (fun u : ℝ ↦ (linialShraibmanLambda / 8) * Real.log 2 * u - Real.log u)
      atTop atTop := by
    have hc : 0 < (linialShraibmanLambda / 8) * Real.log 2 :=
      mul_pos (div_pos hlam (by norm_num)) (Real.log_pos one_lt_two)
    have hf : Tendsto (fun u : ℝ ↦ (linialShraibmanLambda / 8) * Real.log 2 - Real.log u / u)
        atTop (nhds ((linialShraibmanLambda / 8) * Real.log 2)) := by
      simpa [sub_zero] using
        tendsto_const_nhds.sub Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
    refine (Tendsto.atTop_mul_pos hc tendsto_id hf).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu; dsimp only [id_eq]; field_simp [hu.ne']
  have hcomp := (hexp_dom.comp tendsto_natCast_atTop_atTop).comp tendsto_optDim_atTop
  filter_upwards [optDim_eventually_eq_ceil, eventually_ge_atTop 1,
    tendsto_sqrt_dim_arg.eventually_ge_atTop (2 : ℝ), hcomp.eventually_ge_atTop (0 : ℝ)] with
    N hd_eq hN1 hsq2 hexp
  dsimp only [Function.comp_def] at hsq2 hexp
  set s := Real.sqrt ((2 / linialShraibmanLambda) * Real.logb 2 (2 * (N : ℝ))); set d := optDim N
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (optDim_pos N)
  have hd_le_2s : (d : ℝ) ≤ 2 * s := by
    have hlt1 : (d : ℝ) < s + 1 := by rw [hd_eq]; exact Nat.ceil_lt_add_one (by linarith)
    linarith
  have harg_nonneg : 0 ≤ (2 / linialShraibmanLambda) * Real.logb 2 (2 * (N : ℝ)) := by
    have hN1' : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
    exact mul_nonneg hpos.le (Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) (by linarith))
  have hd_sq_le : (d : ℝ) ^ 2 ≤ (8 / linialShraibmanLambda) * Real.logb 2 (2 * (N : ℝ)) := by
    calc (d : ℝ) ^ 2 ≤ (2 * s) ^ 2 := sq_le_sq' (by linarith) hd_le_2s
      _ = 4 * s ^ 2 := by ring
      _ = _ := by rw [Real.sq_sqrt harg_nonneg]; ring
  have hdiv_ge : (linialShraibmanLambda / 8) * (d : ℝ) ≤
      Real.logb 2 (2 * (N : ℝ)) / (d : ℝ) := by
    have := mul_le_mul_of_nonneg_left hd_sq_le (by positivity : 0 ≤ linialShraibmanLambda / 8)
    have hcancel : (linialShraibmanLambda / 8) * (8 / linialShraibmanLambda) = 1 := by
      field_simp [hlam.ne']
    rw [← mul_assoc, hcancel, one_mul] at this; rw [le_div_iff₀ hd_pos]; nlinarith
  have hlogbd_le : Real.logb 2 (d : ℝ) ≤ (linialShraibmanLambda / 8) * (d : ℝ) := by
    rw [Real.logb, div_le_iff₀ (Real.log_pos one_lt_two)]
    linarith [hexp, show (linialShraibmanLambda / 8) * (d : ℝ) * Real.log 2 =
      (linialShraibmanLambda / 8) * Real.log 2 * (d : ℝ) by ring]
  have hlog_rhs : Real.logb 2 (d : ℝ) ≤ Real.logb 2 ((2 * (N : ℝ)) ^ (1 / (d : ℝ))) := by
    rw [Real.logb_rpow_eq_mul_logb_of_pos (by positivity : (0 : ℝ) < 2 * (N : ℝ)),
      one_div_mul_eq_div]
    exact hlogbd_le.trans hdiv_ge
  have hpow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hlog_rhs
  rwa [Real.rpow_logb (by norm_num) (by norm_num) hd_pos,
    Real.rpow_logb (by norm_num) (by norm_num) (by positivity)] at hpow

/-- Eventually `optDim N ≤ optBase N` (`d(N) ≤ q(N)`). -/
theorem eventually_optDim_le_optBase : ∀ᶠ N : ℕ in atTop, optDim N ≤ optBase N := by
  filter_upwards [eventually_optDim_real_le_two_rpow] with N hle
  have hlt : (optDim N : ℝ) < (optBase N : ℝ) := by
    rw [optBase_def, Nat.cast_add, Nat.cast_one]; exact lt_of_le_of_lt hle (Nat.lt_floor_add_one _)
  exact le_of_lt (by exact_mod_cast hlt)

private lemma optBase_pow_optDim_lt_six_mul :
    ∀ᶠ N : ℕ in atTop, ((optBase N : ℝ) ^ (optDim N)) < 6 * (N : ℝ) := by
  filter_upwards [eventually_ge_atTop 1, eventually_optDim_real_le_two_rpow] with N _ hdx
  set d := optDim N; set x := (2 * (N : ℝ)) ^ (1 / (d : ℝ))
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (optDim_pos N)
  have hx_pos : 0 < x := lt_of_lt_of_le hd_pos hdx
  have hq_le : (optBase N : ℝ) ≤ x * (1 + 1 / (d : ℝ)) := by
    rw [optBase_def, Nat.cast_add, Nat.cast_one]
    calc (⌊x⌋₊ : ℝ) + 1 ≤ x + x / (d : ℝ) :=
            add_le_add (Nat.floor_le hx_pos.le) ((one_le_div hd_pos).mpr hdx)
      _ = x * (1 + 1 / (d : ℝ)) := by ring
  have hpow_x : x ^ d = 2 * (N : ℝ) := by
    rw [← Real.rpow_natCast]; dsimp only [x]
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hd_pos.ne', Real.rpow_one]
  have h1d_exp : (1 + 1 / (d : ℝ)) ^ d ≤ Real.exp 1 := by
    calc (1 + 1 / (d : ℝ)) ^ d ≤ (Real.exp (1 / (d : ℝ))) ^ d := pow_le_pow_left₀ (by positivity)
            (by linarith [Real.add_one_le_exp (1 / (d : ℝ))]) d
      _ = Real.exp ((d : ℝ) * (1 / (d : ℝ))) := (Real.exp_nat_mul _ d).symm
      _ = Real.exp 1 := by rw [mul_one_div_cancel hd_pos.ne']
  calc (optBase N : ℝ) ^ d ≤ (x * (1 + 1 / (d : ℝ))) ^ d :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hq_le d
    _ = x ^ d * (1 + 1 / (d : ℝ)) ^ d := mul_pow _ _ d
    _ ≤ (2 * (N : ℝ)) * Real.exp 1 := hpow_x ▸ mul_le_mul_of_nonneg_left h1d_exp (by positivity)
    _ < (2 * (N : ℝ)) * 3 := mul_lt_mul_of_pos_left Real.exp_one_lt_three (by positivity)
    _ = 6 * (N : ℝ) := by ring

/-- **Strict Equation `(3)` (`\label{qnd}`, line 356)**. -/
theorem eventually_strict_qnd_bounds :
    ∀ᶠ N : ℕ in atTop,
      2 * N < (optBase N) ^ (optDim N) ∧ (optBase N) ^ (optDim N) < 2 * (optBase N) * N := by
  filter_upwards [eventually_ge_atTop 1, eventually_optDim_le_optBase,
    optBase_pow_optDim_lt_six_mul] with N hN1 hdq hlt6
  have hq3 : (3 : ℝ) ≤ (optBase N : ℝ) := by
    have := le_trans (two_hundred_fifty_six_le_optDim N) hdq
    exact_mod_cast (show 3 ≤ optBase N by omega)
  refine ⟨two_mul_lt_optBase_pow_optDim hN1, (Nat.cast_lt (α := ℝ)).mp ?_⟩
  push_cast; exact lt_of_lt_of_le hlt6 (by nlinarith [Nat.cast_nonneg (α := ℝ) N])

/-- Eventually `(optBase N) ^ (optDim N - 2) ≤ N`. -/
theorem eventually_optBase_pow_sub_two_le :
    ∀ᶠ N : ℕ in atTop, (optBase N) ^ (optDim N - 2) ≤ N := by
  filter_upwards [eventually_optDim_le_optBase, optBase_pow_optDim_lt_six_mul] with N hdq hlt6
  have hq_real : (256 : ℝ) ≤ (optBase N : ℝ) := by
    exact_mod_cast le_trans (two_hundred_fifty_six_le_optDim N) hdq
  have hdecomp : optDim N = (optDim N - 2) + 2 := by
    have := two_hundred_fifty_six_le_optDim N; omega
  have hpow_eq : (optBase N : ℝ) ^ (optDim N) =
      (optBase N : ℝ) ^ (optDim N - 2) * (optBase N : ℝ) ^ 2 := by
    conv_lhs => rw [hdecomp]
    exact pow_add _ _ _
  have hq2_ge : (6 : ℝ) ≤ (optBase N : ℝ) ^ 2 := by nlinarith
  have h6 := mul_le_mul_of_nonneg_left hq2_ge
    (pow_nonneg (Nat.cast_nonneg (α := ℝ) (optBase N)) (optDim N - 2))
  have hlt_real : (((optBase N) ^ (optDim N - 2) : ℕ) : ℝ) < (N : ℝ) := by
    push_cast; linarith [hpow_eq, h6]
  exact le_of_lt ((Nat.cast_lt (α := ℝ)).mp hlt_real)

end ParameterSchedule

/-! ### 3. Theorem 1.3 (`\label{main_p}`, Eq. `(2)`): Explicit Total NOF Protocols & Complexity -/

section Theorem1_3

private noncomputable abbrev inAsymptoticRegime (N : ℕ) : Bool :=
  decide (4 ≤ N ∧ (optBase N) ^ (optDim N - 2) ≤ N)

private lemma typicalCarryPairSet_nonempty_of_regime {N : ℕ}
    (hreg : inAsymptoticRegime N = true) :
    (typicalCarryPairSet N (optBase N) (optDim N) (optBuckets N)).Nonempty := by
  rcases of_decide_eq_true hreg with ⟨hN4, hqpow⟩
  have hcard := sq_le_ten_mul_card_typicalCarryPairSet (one_le_optBase N)
    (le_trans (by decide : 3 ≤ 256) (two_hundred_fifty_six_le_optDim N))
    (lt_of_lt_of_le (by decide : 0 < 2) (two_le_optBuckets N)) hqpow
  have hNpos : 0 < N ^ 2 := by positivity
  exact Finset.card_pos.mp (by omega)

private noncomputable def diteNOFProtocol {k : ℕ} {X : Fin k → Type*} {Z : Type*} (b : Bool)
    {c₁ c₂ : ℕ} (Q₁ : b = true → NOFProtocol X Z c₁) (Q₂ : ¬ b = true → NOFProtocol X Z c₂) :
    NOFProtocol X Z (if b = true then c₁ else c₂) :=
  if h : b = true then
    cast (congrArg (NOFProtocol X Z) (ite_eq_left_iff.mpr fun hn ↦ False.elim (hn h)).symm) (Q₁ h)
  else
    cast (congrArg (NOFProtocol X Z) (ite_eq_right_iff.mpr fun hp ↦ False.elim (h hp)).symm) (Q₂ h)

private lemma diteNOFProtocol_computes {k : ℕ} {X : Fin k → Type*} {Z : Type*}
    {f : (∀ i : Fin k, X i) → Z} (b : Bool) {c₁ c₂ : ℕ}
    {Q₁ : b = true → NOFProtocol X Z c₁} {Q₂ : ¬ b = true → NOFProtocol X Z c₂}
    (h₁ : ∀ h : b = true, (Q₁ h).Computes f) (h₂ : ∀ h : ¬ b = true, (Q₂ h).Computes f) :
    (diteNOFProtocol b Q₁ Q₂).Computes f := by
  have hcast : ∀ {a₁ a₂ : ℕ} (hab : a₁ = a₂) (Q : NOFProtocol X Z a₁),
      Q.Computes f → (cast (congrArg (NOFProtocol X Z) hab) Q).Computes f := by
    rintro a₁ _ rfl Q hQ; exact hQ
  unfold diteNOFProtocol; split_ifs with h
  · exact hcast (ite_eq_left_iff.mpr fun hn ↦ False.elim (hn h)).symm (Q₁ h) (h₁ h)
  · exact hcast (ite_eq_right_iff.mpr fun hp ↦ False.elim (h hp)).symm (Q₂ h) (h₂ h)

/-- Total communication cost of the explicit Linial–Shraibman NOF protocol for `additionFun N`. -/
noncomputable def linialShraibmanAddCost (N : ℕ) : ℕ :=
  if inAsymptoticRegime N = true then
    Nat.clog 2 #(greedyGridShiftCover N
      ((typicalCarryPairSet N (optBase N) (optDim N) (optBuckets N)).map
        Finset.natToIntGridEmbedding)) + 1 +
      protocolTwoCost (optBase N) (optDim N) (optBuckets N)
  else Nat.log 2 N + 3

/-- **Explicit Total Linial–Shraibman Protocol for `additionFun N`** (all `N : ℕ`). -/
noncomputable def linialShraibmanAdditionProtocol (N : ℕ) :
    NOFProtocol (additionDom N) Bool (linialShraibmanAddCost N) :=
  diteNOFProtocol (inAsymptoticRegime N)
    (fun hreg ↦ smearAdditionProtocol (by have := (of_decide_eq_true hreg).1; omega)
      (typicalCarryPairSet N (optBase N) (optDim N) (optBuckets N))
      (typicalCarryPairSet_subset N (optBase N) (optDim N) (optBuckets N))
      (typicalCarryPairSet_nonempty_of_regime hreg)
      (typicalAdditionProtocol N (optBase N) (optDim N) (optBuckets N)))
    (fun _ ↦ (binaryAdditionOneRound N).toNOFProtocol)

/-- Total communication cost of the explicit Linial–Shraibman NOF protocol for `exactlyNFun N`. -/
noncomputable def linialShraibmanCost (N : ℕ) : ℕ :=
  if inAsymptoticRegime N = true then
    (Nat.clog 2 #(greedyGridShiftCover N
      ((typicalCarryPairSet N (optBase N) (optDim N) (optBuckets N)).map
        Finset.natToIntGridEmbedding)) + 1 +
      protocolTwoCost (optBase N) (optDim N) (optBuckets N)) + 1
  else Nat.log 2 N + 3

/-- **Explicit Total Linial–Shraibman Protocol for `exactlyNFun N`** (all `N : ℕ`). -/
noncomputable def linialShraibmanExactlyNProtocol (N : ℕ) :
    NOFProtocol (fun _ : Fin 3 ↦ GridElem N) Bool (linialShraibmanCost N) :=
  diteNOFProtocol (inAsymptoticRegime N)
    (fun hreg ↦ smearExactlyNOfAdditionProtocol (by have := (of_decide_eq_true hreg).1; omega)
      (typicalCarryPairSet N (optBase N) (optDim N) (optBuckets N))
      (typicalCarryPairSet_subset N (optBase N) (optDim N) (optBuckets N))
      (typicalCarryPairSet_nonempty_of_regime hreg)
      (typicalAdditionProtocol N (optBase N) (optDim N) (optBuckets N)))
    (fun _ ↦ (binaryExactlyOneRound N).toNOFProtocol)

/-- `linialShraibmanAdditionProtocol N` computes `additionFun N` for **every** `N : ℕ`. -/
theorem computes_linialShraibmanAdditionProtocol (N : ℕ) :
    (linialShraibmanAdditionProtocol N).Computes (additionFun N) :=
  diteNOFProtocol_computes (inAsymptoticRegime N)
    (fun hreg ↦ computes_smearAdditionProtocol (by have := (of_decide_eq_true hreg).1; omega)
      (typicalCarryPairSet_subset N (optBase N) (optDim N) (optBuckets N))
      (typicalCarryPairSet_nonempty_of_regime hreg) fun _ hw _ ↦ typicalAdditionProtocol_run
        (one_le_optBase N) (le_trans (by decide : 3 ≤ 256) (two_hundred_fifty_six_le_optDim N))
        (lt_of_lt_of_le (by decide : 0 < 2) (two_le_optBuckets N))
        (two_mul_lt_optBase_pow_optDim (by have := (of_decide_eq_true hreg).1; omega)) hw)
    (fun _ ↦ (computes_binaryAdditionOneRound N).toNOFProtocol)

/-- `linialShraibmanExactlyNProtocol N` computes `exactlyNFun N` for **every** `N : ℕ`. -/
theorem computes_linialShraibmanExactlyNProtocol (N : ℕ) :
    (linialShraibmanExactlyNProtocol N).Computes (exactlyNFun N) :=
  diteNOFProtocol_computes (inAsymptoticRegime N)
    (fun hreg ↦ computes_smearExactlyNOfAdditionProtocol
      (by have := (of_decide_eq_true hreg).1; omega)
      (typicalCarryPairSet_subset N (optBase N) (optDim N) (optBuckets N))
      (typicalCarryPairSet_nonempty_of_regime hreg) fun _ hw _ ↦ typicalAdditionProtocol_run
        (one_le_optBase N) (le_trans (by decide : 3 ≤ 256) (two_hundred_fifty_six_le_optDim N))
        (lt_of_lt_of_le (by decide : 0 < 2) (two_le_optBuckets N))
        (two_mul_lt_optBase_pow_optDim (by have := (of_decide_eq_true hreg).1; omega)) hw)
    (fun _ ↦ (computes_binaryExactlyOneRound N).toNOFProtocol)

private lemma nat_clog_le_logb_add_one {k : ℕ} (hk : 1 ≤ k) :
    (Nat.clog 2 k : ℝ) ≤ Real.logb 2 (k : ℝ) + 1 := by
  by_cases hk1 : k = 1
  · subst hk1; simp
  · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero
      (Nat.pos_iff_ne_zero.mp (Nat.clog_pos (by decide : 1 < 2) (by omega : 1 < k)))
    have hnot : ¬ Nat.clog 2 k ≤ m := by omega
    rw [Nat.clog_le_iff_le_pow (by decide), not_le] at hnot
    have hlog := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by positivity)
      (show (2 : ℝ) ^ m < (k : ℝ) by exact_mod_cast hnot)
    rw [← Real.rpow_natCast, Real.logb_rpow (by norm_num) (by norm_num)] at hlog
    rw [hm]; push_cast; linarith

private lemma logb_le_nat_clog {k : ℕ} (hk : 1 ≤ k) : Real.logb 2 (k : ℝ) ≤ (Nat.clog 2 k : ℝ) := by
  have hpow : (k : ℝ) ≤ (2 : ℝ) ^ (Nat.clog 2 k) := by
    exact_mod_cast (Nat.clog_le_iff_le_pow (by decide)).mp le_rfl
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hpow
  rwa [← Real.rpow_natCast, Real.logb_rpow (by norm_num) (by norm_num)] at hlog

private lemma tendsto_sqrt_logb_nat :
    Tendsto (fun N : ℕ ↦ Real.sqrt (Real.logb 2 (N : ℝ))) atTop atTop :=
  Real.tendsto_sqrt_atTop.comp
    ((Real.tendsto_logb_atTop (by norm_num : (1 : ℝ) < 2)).comp tendsto_natCast_atTop_atTop)

private lemma isLittleO_logb_logb_sqrt_logb :
    Asymptotics.IsLittleO atTop (fun N : ℕ ↦ Real.logb 2 (Real.logb 2 (N : ℝ)))
      (fun N : ℕ ↦ Real.sqrt (Real.logb 2 (N : ℝ))) := by
  have hlo : Asymptotics.IsLittleO atTop
      (fun u : ℝ ↦ (Real.log 2)⁻¹ * Real.log u) (fun u : ℝ ↦ u ^ ((1 : ℝ) / 2)) :=
    (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).const_mul_left (Real.log 2)⁻¹
  exact (hlo.comp_tendsto ((Real.tendsto_logb_atTop (by norm_num : (1 : ℝ) < 2)).comp
      tendsto_natCast_atTop_atTop)).congr'
    (Eventually.of_forall fun _ ↦ by simp [Real.logb, div_eq_inv_mul])
    (Eventually.of_forall fun _ ↦ by simp [Real.sqrt_eq_rpow])

private lemma isLittleO_const_sqrt_logb (C : ℝ) :
    Asymptotics.IsLittleO atTop (fun _ : ℕ ↦ C) (fun N : ℕ ↦ Real.sqrt (Real.logb 2 (N : ℝ))) :=
  Asymptotics.isLittleO_const_left.mpr
    (Or.inr (tendsto_norm_atTop_atTop.comp tendsto_sqrt_logb_nat))

private lemma eventually_linialShraibmanAddCost_bounds {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,
      2 * Real.sqrt (Real.logb 2 (Real.exp 1)) * Real.sqrt (Real.logb 2 (N : ℝ)) ≤
        (linialShraibmanAddCost N : ℝ) ∧
      (linialShraibmanAddCost N : ℝ) ≤
        (2 * Real.sqrt (Real.logb 2 (Real.exp 1)) + ε) * Real.sqrt (Real.logb 2 (N : ℝ)) := by
  have hlam := linialShraibmanLambda_pos
  let η : ℝ := min 1 (ε / 4); have hη_pos : 0 < η := lt_min zero_lt_one (by positivity)
  obtain ⟨D, _, hD⟩ := carryCodeBits_eventually_le hη_pos
  filter_upwards [eventually_ge_atTop 4, eventually_optBase_pow_sub_two_le,
    eventually_optDim_le_optBase, optDim_eventually_eq_ceil, optBase_pow_optDim_lt_six_mul,
    tendsto_optDim_atTop.eventually_ge_atTop D, tendsto_sqrt_logb_nat.eventually_ge_atTop 1,
    isLittleO_logb_logb_sqrt_logb.bound (show 0 < ε / 8 by positivity),
    (isLittleO_const_sqrt_logb 30).bound (show 0 < ε / 4 by positivity)] with
    N hN4 hqpow hdq hd_eq hlt6 hdD hsq1 hll hc30
  have hreg : inAsymptoticRegime N = true := decide_eq_true ⟨hN4, hqpow⟩
  set q := optBase N; set d := optDim N; set r := optBuckets N; set S := typicalCarryPairSet N q d r
  have hcost_eq : linialShraibmanAddCost N =
      Nat.clog 2 #(greedyGridShiftCover N (S.map Finset.natToIntGridEmbedding)) + 1 +
        (carryCodeBits q d r + (Nat.clog 2 (4 * d * q ^ 2) + 2)) := by
    unfold linialShraibmanAddCost; exact ite_eq_left_iff.mpr fun hn ↦ False.elim (hn hreg)
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (optDim_pos N)
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (one_le_optBase N)
  have hr_pos : (0 : ℝ) < (r : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 2) (two_le_optBuckets N))
  have hd256_real : (256 : ℝ) ≤ (d : ℝ) := by exact_mod_cast two_hundred_fifty_six_le_optDim N
  have hlogN_ge1 : 1 ≤ Real.logb 2 (N : ℝ) := by
    have := mul_le_mul hsq1 hsq1 (by norm_num) (Real.sqrt_nonneg _)
    rwa [one_mul, ← sq, Real.sq_sqrt (Real.logb_nonneg (by norm_num : (1 : ℝ) < 2)
      (by exact_mod_cast (show 1 ≤ N by omega)))] at this
  have hlogN_pos : 0 < Real.logb 2 (N : ℝ) := lt_of_lt_of_le zero_lt_one hlogN_ge1
  have hlog2N_eq : Real.logb 2 (2 * (N : ℝ)) = Real.logb 2 (N : ℝ) + 1 := by
    rw [Real.logb_mul (by norm_num) (by positivity), Real.logb_self_eq_one (by norm_num)]; ring
  have hlog2N_pos : 0 < Real.logb 2 (2 * (N : ℝ)) := by linarith
  have hcode_ge : linialShraibmanLambda * (d : ℝ) ≤ (carryCodeBits q d r : ℝ) := by
    have h1 : linialShraibmanLambda * (d : ℝ) ≤ carryCodeBitsReal q d r := by
      rw [carryCodeBitsReal_def]
      have ht1 : 0 ≤ (r : ℝ) * Real.logb 2 ((d : ℝ) + 1) :=
        mul_nonneg hr_pos.le (Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) (by linarith))
      have ht2 : 0 ≤ 5 * (d : ℝ) / Real.sqrt (r : ℝ) + (r : ℝ) * (d : ℝ) / (q : ℝ) +
          (r : ℝ) * (digitBalancedTol d r : ℝ) +
          5 * (d : ℝ) * Real.sqrt (1 / (r : ℝ) + 1 / (q : ℝ)) +
          5 * (r : ℝ) * Real.sqrt ((carryCountTol d r : ℝ) * (d : ℝ)) := by positivity
      linarith
    exact carryCodeBits_def q d r ▸ h1.trans (Nat.le_ceil _)
  have h4dq_pos : 1 ≤ 4 * d * q ^ 2 := by
    nlinarith [optDim_pos N, Nat.one_le_pow 2 q (one_le_optBase N)]
  have hnorm_ge : (2 / (d : ℝ)) * Real.logb 2 (2 * (N : ℝ)) ≤ (Nat.clog 2 (4 * d * q ^ 2) : ℝ) := by
    have h2N_lt : 2 * (N : ℝ) < (q : ℝ) ^ d := by
      exact_mod_cast two_mul_lt_optBase_pow_optDim (by omega : 1 ≤ N)
    have hlog_q := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) h2N_lt.le
    rw [← Real.rpow_natCast, Real.logb_rpow_eq_mul_logb_of_pos hq_pos] at hlog_q
    have h2log_q : (2 / (d : ℝ)) * Real.logb 2 (2 * (N : ℝ)) ≤ 2 * Real.logb 2 (q : ℝ) := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hd_pos]; linarith
    have h := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity)
      (show ((q : ℝ) ^ 2) ≤ ((4 * d * q ^ 2 : ℕ) : ℝ) by
        push_cast; exact le_mul_of_one_le_left (sq_nonneg (q : ℝ)) (by linarith))
    rw [← Real.rpow_natCast, Real.logb_rpow_eq_mul_logb_of_pos hq_pos, Nat.cast_ofNat] at h
    exact (h2log_q.trans h).trans (logb_le_nat_clog h4dq_pos)
  have hamgm : 2 * Real.sqrt (Real.logb 2 (Real.exp 1)) * Real.sqrt (Real.logb 2 (N : ℝ)) ≤
      linialShraibmanLambda * (d : ℝ) + (2 / (d : ℝ)) * Real.logb 2 (2 * (N : ℝ)) := by
    set A := Real.sqrt (linialShraibmanLambda * (d : ℝ))
    set B := Real.sqrt ((2 / (d : ℝ)) * Real.logb 2 (2 * (N : ℝ)))
    have hAB_sq : A ^ 2 + B ^ 2 =
        linialShraibmanLambda * (d : ℝ) + (2 / (d : ℝ)) * Real.logb 2 (2 * (N : ℝ)) := by
      rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    have hprod : A * B =
        Real.sqrt (Real.logb 2 (Real.exp 1)) * Real.sqrt (Real.logb 2 (2 * (N : ℝ))) := by
      dsimp only [A, B]; rw [← Real.sqrt_mul (by positivity)]
      have hcancel :
          linialShraibmanLambda * (d : ℝ) * ((2 / (d : ℝ)) * Real.logb 2 (2 * (N : ℝ))) =
            Real.logb 2 (Real.exp 1) * Real.logb 2 (2 * (N : ℝ)) := by
        rw [linialShraibmanLambda_def]; field_simp [hd_pos.ne']
      rw [hcancel, Real.sqrt_mul (by rw [Real.logb, Real.log_exp]; positivity)]
    calc 2 * Real.sqrt (Real.logb 2 (Real.exp 1)) * Real.sqrt (Real.logb 2 (N : ℝ))
        ≤ 2 * Real.sqrt (Real.logb 2 (Real.exp 1)) * Real.sqrt (Real.logb 2 (2 * (N : ℝ))) :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith [hlog2N_eq])) (by positivity)
      _ = 2 * (A * B) := by rw [mul_assoc, ← hprod]
      _ ≤ _ := by nlinarith [sq_nonneg (A - B), hAB_sq]
  have hcode_le : (carryCodeBits q d r : ℝ) ≤ (linialShraibmanLambda + η) * (d : ℝ) :=
    (hD d q hdD hdq).2
  have hd_lt : (d : ℝ) ≤ Real.sqrt ((2 / linialShraibmanLambda) * Real.logb 2 (2 * (N : ℝ))) + 1 :=
    hd_eq ▸ le_of_lt (Nat.ceil_lt_add_one (by positivity))
  have hd_ge_sq : Real.sqrt ((2 / linialShraibmanLambda) * Real.logb 2 (2 * (N : ℝ))) ≤ (d : ℝ) :=
    hd_eq ▸ Nat.le_ceil _
  have hsqrt_2N_le :
      Real.sqrt (Real.logb 2 (2 * (N : ℝ))) ≤ Real.sqrt (Real.logb 2 (N : ℝ)) + 1 := by
    rw [hlog2N_eq]; refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [add_sq, Real.sq_sqrt hlogN_pos.le]; linarith [Real.sqrt_nonneg (Real.logb 2 (N : ℝ))]
  have hlog_q_le : 2 * Real.logb 2 (q : ℝ) ≤ (2 / (d : ℝ)) * (Real.logb 2 (N : ℝ) + 3) := by
    have h := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hlt6.le
    rw [← Real.rpow_natCast, Real.logb_rpow_eq_mul_logb_of_pos hq_pos,
      Real.logb_mul (by norm_num) (by positivity)] at h
    have h6 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by norm_num)
      (by norm_num : (6 : ℝ) ≤ (2 : ℝ) ^ (3 : ℝ))
    rw [Real.logb_rpow (by norm_num) (by norm_num)] at h6
    rw [div_mul_eq_mul_div, le_div_iff₀ hd_pos]; linarith
  have hlog_d_le : Real.logb 2 (d : ℝ) ≤ Real.logb 2 (Real.logb 2 (N : ℝ)) + 4 := by
    have hd2s :
        (d : ℝ) ≤ 2 * Real.sqrt ((2 / linialShraibmanLambda) * Real.logb 2 (2 * (N : ℝ))) := by
      linarith
    have h2l_le4 : 2 / linialShraibmanLambda ≤ 4 := by
      rw [div_le_iff₀ hlam]; linarith [linialShraibmanLambda_bounds.1]
    have h1 := sq_le_sq' (by linarith) hd2s
    rw [mul_pow, Real.sq_sqrt (by positivity), show (2 : ℝ) ^ 2 = 4 by norm_num] at h1
    have hsq_b := Real.sqrt_le_sqrt (show (d : ℝ) ^ 2 ≤ 16 ^ 2 * (Real.logb 2 (N : ℝ)) ^ 2 by
      nlinarith [hlogN_ge1, hlog2N_eq, sq_nonneg (Real.logb 2 (N : ℝ))])
    rw [Real.sqrt_sq hd_pos.le, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num),
      Real.sqrt_sq hlogN_pos.le] at hsq_b
    have h := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hd_pos hsq_b
    rw [Real.logb_mul (by norm_num) hlogN_pos.ne',
      show (16 : ℝ) = (2 : ℝ) ^ (4 : ℝ) by norm_num,
      Real.logb_rpow (by norm_num) (by norm_num)] at h
    linarith
  have hnorm_le : (Nat.clog 2 (4 * d * q ^ 2) : ℝ) ≤
      (2 / (d : ℝ)) * Real.logb 2 (N : ℝ) + Real.logb 2 (Real.logb 2 (N : ℝ)) + 8 := by
    have h2 : Real.logb 2 ((4 * d * q ^ 2 : ℕ) : ℝ) =
        2 + Real.logb 2 (d : ℝ) + 2 * Real.logb 2 (q : ℝ) := by
      push_cast
      rw [Real.logb_mul (by positivity) (by positivity), Real.logb_mul (by norm_num) hd_pos.ne',
        show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, Real.logb_rpow (by norm_num) (by norm_num),
        ← Real.rpow_natCast, Real.logb_rpow_eq_mul_logb_of_pos hq_pos, Nat.cast_ofNat]
    have h6d : (2 / (d : ℝ)) * 3 ≤ 1 := by rw [div_mul_eq_mul_div, div_le_one hd_pos]; linarith
    linarith [nat_clog_le_logb_add_one h4dq_pos, h2, hlog_q_le, hlog_d_le, h6d]
  have hS_grid : S.map Finset.natToIntGridEmbedding ⊆ gridSquare N := by
    intro p hp; rcases Finset.mem_map.mp hp with ⟨⟨a, b⟩, hab, rfl⟩
    rcases Finset.mem_product.mp (typicalCarryPairSet_subset N q d r hab) with ⟨ha, hb⟩
    rw [Finset.mem_Icc] at ha hb; rw [mem_gridSquare, Finset.natToIntGridEmbedding_apply]; omega
  have hsmear_le :
      (Nat.clog 2 #(greedyGridShiftCover N (S.map Finset.natToIntGridEmbedding)) : ℝ) ≤
        Real.logb 2 (Real.logb 2 (N : ℝ)) + 8 := by
    have h80 := card_greedyGridShiftCover_le_eighty_logb (by omega : 2 ≤ N) hS_grid
      ((Finset.card_map Finset.natToIntGridEmbedding).symm ▸
        tenth_sq_le_card_typicalCarryPairSet (one_le_optBase N)
          (le_trans (by decide : 3 ≤ 256) (two_hundred_fifty_six_le_optDim N))
          (lt_of_lt_of_le (by decide : 0 < 2) (two_le_optBuckets N)) hqpow)
    have hcov_pos : 1 ≤ #(greedyGridShiftCover N (S.map Finset.natToIntGridEmbedding)) := by
      rcases mem_shifted_of_greedyGridShiftCover hS_grid
        (typicalCarryPairSet_nonempty_of_regime hreg).map
        (p := ((1 : ℤ), (1 : ℤ))) (by rw [mem_gridSquare]; omega) with ⟨Δ, hΔ, _⟩
      exact Finset.one_le_card.mpr ⟨Δ, hΔ⟩
    have h := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by exact_mod_cast hcov_pos) h80
    rw [Real.logb_mul (by norm_num) hlogN_pos.ne'] at h
    have h80_7 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by norm_num)
      (by norm_num : (80 : ℝ) ≤ (2 : ℝ) ^ (7 : ℝ))
    rw [Real.logb_rpow (by norm_num) (by norm_num)] at h80_7
    linarith [nat_clog_le_logb_add_one hcov_pos]
  have hmain_term : linialShraibmanLambda * (d : ℝ) + (2 / (d : ℝ)) * Real.logb 2 (N : ℝ) ≤
      2 * Real.sqrt (Real.logb 2 (Real.exp 1)) * Real.sqrt (Real.logb 2 (N : ℝ)) + 4 := by
    have hlam_sq : linialShraibmanLambda * Real.sqrt (2 / linialShraibmanLambda) =
        Real.sqrt (2 * linialShraibmanLambda) := by
      symm; refine (Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).mpr ?_
      rw [mul_pow, Real.sq_sqrt (by positivity)]; field_simp [hlam.ne']
    have h1 : linialShraibmanLambda * (d : ℝ) ≤
        Real.sqrt (2 * linialShraibmanLambda) * Real.sqrt (Real.logb 2 (2 * (N : ℝ))) +
          linialShraibmanLambda := by
      have hprod : linialShraibmanLambda *
          Real.sqrt ((2 / linialShraibmanLambda) * Real.logb 2 (2 * (N : ℝ))) =
          Real.sqrt (2 * linialShraibmanLambda) * Real.sqrt (Real.logb 2 (2 * (N : ℝ))) := by
        rw [Real.sqrt_mul (by positivity), ← mul_assoc, hlam_sq]
      linarith [mul_le_mul_of_nonneg_left hd_lt hlam.le, hprod]
    have h2 : (2 / (d : ℝ)) * Real.logb 2 (N : ℝ) ≤
        Real.sqrt (2 * linialShraibmanLambda) * Real.sqrt (Real.logb 2 (2 * (N : ℝ))) := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hd_pos]
      have hprod2 :
          Real.sqrt (2 * linialShraibmanLambda) * Real.sqrt (2 / linialShraibmanLambda) = 2 := by
        rw [← Real.sqrt_mul (by positivity)]
        have hsq2 : (2 * linialShraibmanLambda) * (2 / linialShraibmanLambda) = (2 : ℝ) ^ 2 := by
          field_simp [hlam.ne']
        rw [hsq2, Real.sqrt_sq (by norm_num)]
      have hident : 2 * Real.logb 2 (2 * (N : ℝ)) =
          Real.sqrt (2 * linialShraibmanLambda) * Real.sqrt (Real.logb 2 (2 * (N : ℝ))) *
            Real.sqrt ((2 / linialShraibmanLambda) * Real.logb 2 (2 * (N : ℝ))) := by
        rw [Real.sqrt_mul (by positivity : 0 ≤ 2 / linialShraibmanLambda)]
        calc 2 * Real.logb 2 (2 * (N : ℝ))
            = (Real.sqrt (2 * linialShraibmanLambda) * Real.sqrt (2 / linialShraibmanLambda)) *
                (Real.sqrt (Real.logb 2 (2 * (N : ℝ))) *
                  Real.sqrt (Real.logb 2 (2 * (N : ℝ)))) := by
                rw [hprod2, Real.mul_self_sqrt hlog2N_pos.le]
          _ = _ := by ring
      calc 2 * Real.logb 2 (N : ℝ) ≤ 2 * Real.logb 2 (2 * (N : ℝ)) := by linarith [hlog2N_eq]
        _ = _ := hident
        _ ≤ _ := mul_le_mul_of_nonneg_left hd_ge_sq (by positivity)
    have hc_le : 2 * Real.sqrt (2 * linialShraibmanLambda) ≤ 2.5 := by
      rw [two_mul_sqrt_two_mul_lambda]; linarith [linialShraibman_constant_bounds.2]
    have := mul_le_mul_of_nonneg_left hsqrt_2N_le
      (by positivity : 0 ≤ 2 * Real.sqrt (2 * linialShraibmanLambda))
    rw [← two_mul_sqrt_two_mul_lambda]; linarith [h1, h2, linialShraibmanLambda_bounds.2]
  have hηd_le : η * (d : ℝ) ≤ (ε / 2) * Real.sqrt (Real.logb 2 (N : ℝ)) + 3 := by
    have hsq_2l_le_2 : Real.sqrt (2 / linialShraibmanLambda) ≤ 2 := Real.sqrt_le_iff.mpr
      ⟨by norm_num, by rw [div_le_iff₀ hlam]; linarith [linialShraibmanLambda_bounds.1]⟩
    have h1 : Real.sqrt ((2 / linialShraibmanLambda) * Real.logb 2 (2 * (N : ℝ))) ≤
        2 * (Real.sqrt (Real.logb 2 (N : ℝ)) + 1) := by
      rw [Real.sqrt_mul (by positivity)]
      exact mul_le_mul hsq_2l_le_2 hsqrt_2N_le (Real.sqrt_nonneg _) (by norm_num)
    have h2 := mul_le_mul_of_nonneg_left (show (d : ℝ) ≤ 2 * Real.sqrt (Real.logb 2 (N : ℝ)) + 3
      by linarith [hd_lt]) hη_pos.le
    have h3 := mul_le_mul_of_nonneg_right (show η * 2 ≤ ε / 2 by
      have : η ≤ ε / 4 := min_le_right _ _; linarith) (Real.sqrt_nonneg (Real.logb 2 (N : ℝ)))
    linarith [show η ≤ 1 from min_le_left _ _]
  have hll' : Real.logb 2 (Real.logb 2 (N : ℝ)) ≤ (ε / 8) * Real.sqrt (Real.logb 2 (N : ℝ)) := by
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)] at hll
    exact (le_abs_self _).trans hll
  have hc30' : (30 : ℝ) ≤ (ε / 4) * Real.sqrt (Real.logb 2 (N : ℝ)) := by
    rwa [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by norm_num),
      abs_of_nonneg (Real.sqrt_nonneg _)] at hc30
  rw [hcost_eq]; push_cast
  refine ⟨?_, by linarith [hcode_le, hnorm_le, hsmear_le, hmain_term, hηd_le, hll', hc30']⟩
  have hc_nn : (0 : ℝ) ≤
      (Nat.clog 2 #(greedyGridShiftCover N (S.map Finset.natToIntGridEmbedding)) : ℝ) :=
    Nat.cast_nonneg _
  linarith [hamgm, hcode_ge, hnorm_ge, hc_nn]

/-- **Exact Two-Sided Asymptotic Complexity of `linialShraibmanAddCost`**. -/
theorem isLittleO_linialShraibmanAddCost :
    Asymptotics.IsLittleO atTop
      (fun N : ℕ ↦ (linialShraibmanAddCost N : ℝ) -
        2 * Real.sqrt (Real.logb 2 (Real.exp 1)) * Real.sqrt (Real.logb 2 (N : ℝ)))
      (fun N : ℕ ↦ Real.sqrt (Real.logb 2 (N : ℝ))) := by
  rw [Asymptotics.isLittleO_iff]; intro ε hε
  filter_upwards [eventually_linialShraibmanAddCost_bounds hε] with N ⟨hlo, hhi⟩
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), abs_le]
  exact ⟨by linarith [mul_nonneg hε.le (Real.sqrt_nonneg (Real.logb 2 (N : ℝ)))], by linarith⟩

/-- **Exact Two-Sided Asymptotic Complexity of `linialShraibmanCost` (Theorem 1.3)**. -/
theorem isLittleO_linialShraibmanCost :
    Asymptotics.IsLittleO atTop
      (fun N : ℕ ↦ (linialShraibmanCost N : ℝ) -
        2 * Real.sqrt (Real.logb 2 (Real.exp 1)) * Real.sqrt (Real.logb 2 (N : ℝ)))
      (fun N : ℕ ↦ Real.sqrt (Real.logb 2 (N : ℝ))) := by
  have hdiff : ∀ᶠ N : ℕ in atTop,
      (linialShraibmanCost N : ℝ) - (linialShraibmanAddCost N : ℝ) = 1 := by
    filter_upwards [eventually_ge_atTop 4, eventually_optBase_pow_sub_two_le] with N hN4 hqpow
    have hreg : inAsymptoticRegime N = true := decide_eq_true ⟨hN4, hqpow⟩
    unfold linialShraibmanCost linialShraibmanAddCost; simp only [hreg, ↓reduceIte]; push_cast; ring
  have h1 := (isLittleO_const_sqrt_logb 1).congr' (hdiff.mono fun _ h ↦ h.symm) EventuallyEq.rfl
  exact (h1.add isLittleO_linialShraibmanAddCost).congr'
    (Eventually.of_forall fun _ ↦ by ring) EventuallyEq.rfl

/-- **Theorem 1.3 (`\label{main_p}`, Equation `(2)` `\label{better_upper_bound}`)**. -/
theorem theorem_1_3_explicit_exactlyN_protocol :
    ∃ err : ℕ → ℝ, Asymptotics.IsLittleO atTop err (fun N : ℕ ↦ Real.sqrt (Real.logb 2 (N : ℝ))) ∧
      ∀ N : ℕ, (linialShraibmanExactlyNProtocol N).Computes (exactlyNFun N) ∧
        (linialShraibmanCost N : ℝ) =
          2 * Real.sqrt (Real.logb 2 (Real.exp 1)) * Real.sqrt (Real.logb 2 (N : ℝ)) + err N :=
  ⟨_, isLittleO_linialShraibmanCost, fun N ↦ ⟨computes_linialShraibmanExactlyNProtocol N, by ring⟩⟩

/-- Optimal 3-player NOF complexity upper bound for `additionFun N` from Theorem 1.3. -/
theorem nofComplexity_additionFun_le_linialShraibman :
    ∃ err : ℕ → ℝ, Asymptotics.IsLittleO atTop err (fun N : ℕ ↦ Real.sqrt (Real.logb 2 (N : ℝ))) ∧
      ∀ N : ℕ, (nofComplexity (additionFun N) : ℝ) ≤
        2 * Real.sqrt (Real.logb 2 (Real.exp 1)) * Real.sqrt (Real.logb 2 (N : ℝ)) + err N :=
  ⟨_, isLittleO_linialShraibmanAddCost, fun N ↦ by
    have hle : (nofComplexity (additionFun N) : ℝ) ≤ (linialShraibmanAddCost N : ℝ) := by
      exact_mod_cast nofComplexity_le_of_computes (computes_linialShraibmanAdditionProtocol N)
    linarith⟩

/-- Optimal 3-player NOF complexity upper bound for `exactlyNFun N` from Theorem 1.3, plus strict
asymptotic improvement over Alon–Shraibman's `2 √2 √(log_2 N) + o(√(log_2 N))` bound. -/
theorem nofComplexity_exactlyNFun_le_linialShraibman :
    (∃ err : ℕ → ℝ, Asymptotics.IsLittleO atTop err (fun N : ℕ ↦ Real.sqrt (Real.logb 2 (N : ℝ))) ∧
      ∀ N : ℕ, (nofComplexity (exactlyNFun N) : ℝ) ≤
        2 * Real.sqrt (Real.logb 2 (Real.exp 1)) * Real.sqrt (Real.logb 2 (N : ℝ)) + err N) ∧
    (∀ err₁ : ℕ → ℝ,
      Asymptotics.IsLittleO atTop err₁ (fun N : ℕ ↦ Real.sqrt (Real.logb 2 (N : ℝ))) →
      ∀ᶠ N : ℕ in atTop,
        (linialShraibmanCost N : ℝ) <
          2 * Real.sqrt 2 * Real.sqrt (Real.logb 2 (N : ℝ)) + err₁ N) := by
  refine ⟨⟨_, isLittleO_linialShraibmanCost, fun N ↦ ?_⟩, fun err₁ herr₁ ↦ ?_⟩
  · have hle : (nofComplexity (exactlyNFun N) : ℝ) ≤ (linialShraibmanCost N : ℝ) := by
      exact_mod_cast nofComplexity_le_of_computes (computes_linialShraibmanExactlyNProtocol N)
    linarith
  · set δ := (2 * Real.sqrt 2 - 2 * Real.sqrt (Real.logb 2 (Real.exp 1))) / 3
    have hδ : 0 < δ := div_pos (sub_pos.mpr two_mul_sqrt_logb_exp_lt_two_mul_sqrt_two) (by norm_num)
    filter_upwards [isLittleO_linialShraibmanCost.bound hδ, herr₁.bound hδ,
      tendsto_sqrt_logb_nat.eventually_gt_atTop 0] with N h1 h2 hsq
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hsq] at h1 h2
    have h1' := (abs_le.mp h1).2; have h2' := (abs_le.mp h2).1
    have hmul : 0 < δ * Real.sqrt (Real.logb 2 (N : ℝ)) := mul_pos hδ hsq
    dsimp only [δ] at h1' h2' hmul; linarith

end Theorem1_3

/-! ### 4. Theorem 1.1 (`\label{lb:corner}`): Explicit Corner-Free Set & Density Lower Bound -/

section Theorem1_1

private def additionGraphOption (N : ℕ) (x y : GridElem N) : Option (GridElem (2 * N)) :=
  some ⟨x.1 + y.1, Finset.mem_Icc.mpr
    ⟨by have := (Finset.mem_Icc.mp x.2).1; have := (Finset.mem_Icc.mp y.2).1; omega,
     by have := (Finset.mem_Icc.mp x.2).2; have := (Finset.mem_Icc.mp y.2).2; omega⟩⟩

private noncomputable def linialShraibmanOneRoundAdd {N : ℕ} (hN : 1 ≤ N) :
    OneRoundNOFProtocol (GridElem N) (GridElem N) (GridElem (2 * N)) (linialShraibmanAddCost N) :=
  (linialShraibmanAdditionProtocol N).toOneRoundOfPartialGraph (additionGraphOption N) fun i ↦
    match i with
    | ⟨0, _⟩ => ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hN⟩⟩
    | ⟨1, _⟩ => ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hN⟩⟩
    | ⟨2, _⟩ => ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩

private lemma computes_linialShraibmanOneRoundAdd {N : ℕ} (hN : 1 ≤ N) :
    (linialShraibmanOneRoundAdd hN).Computes (additionFun N) :=
  (computes_linialShraibmanAdditionProtocol N).toOneRoundOfPartialGraph (additionGraphOption N)
    (fun _ ↦ by simp [additionFun_apply, additionGraphOption, Subtype.ext_iff])
    (by simp [additionFun_apply])

/-- **Explicit Linial–Shraibman Corner-Free Set (`linialShraibmanCornerFreeSet N`)**. -/
noncomputable def linialShraibmanCornerFreeSet (N : ℕ) : Finset (ℕ × ℕ) :=
  if hN : 1 ≤ N then
    let R := linialShraibmanOneRoundAdd hN
    oneRoundFiber R (Classical.choose (Finset.exists_max_image Finset.univ
      (fun T : Fin (linialShraibmanAddCost N) → Bool ↦ #(oneRoundFiber R T)) Finset.univ_nonempty))
  else ∅

/-- `linialShraibmanCornerFreeSet N` is a subset of `[1, N] × [1, N]` for every `N : ℕ`. -/
theorem linialShraibmanCornerFreeSet_subset (N : ℕ) :
    linialShraibmanCornerFreeSet N ⊆ Finset.Icc 1 N ×ˢ Finset.Icc 1 N := by
  unfold linialShraibmanCornerFreeSet; split_ifs with hN
  · exact oneRoundFiber_subset _ _
  · exact Finset.empty_subset _

/-- `linialShraibmanCornerFreeSet N` is corner-free in `ℕ × ℕ` for every `N : ℕ`. -/
theorem isCornerFree_linialShraibmanCornerFreeSet (N : ℕ) :
    IsCornerFree (linialShraibmanCornerFreeSet N : Set (ℕ × ℕ)) := by
  unfold linialShraibmanCornerFreeSet; split_ifs with hN
  · exact isCornerFree_oneRoundFiber_of_computes_additionFun
      (computes_linialShraibmanOneRoundAdd hN) _
  · simp [IsCornerFree]

/-- Pigeonhole cardinality bound for `linialShraibmanCornerFreeSet N` across **all** `N : ℕ`. -/
theorem sq_le_two_pow_mul_card_linialShraibmanCornerFreeSet (N : ℕ) :
    N ^ 2 ≤ 2 ^ (linialShraibmanAddCost N) * #(linialShraibmanCornerFreeSet N) := by
  by_cases hN : 1 ≤ N
  · obtain ⟨T, _, hcard⟩ :=
      exists_cornerFree_of_oneRound_additionFun (computes_linialShraibmanOneRoundAdd hN)
    unfold linialShraibmanCornerFreeSet; simp only [hN, ↓reduceDIte]
    set R := linialShraibmanOneRoundAdd hN
    set ex := Finset.exists_max_image Finset.univ
      (fun T' : Fin (linialShraibmanAddCost N) → Bool ↦ #(oneRoundFiber R T')) Finset.univ_nonempty
    exact hcard.trans (Nat.mul_le_mul_left _ ((Classical.choose_spec ex).2 T (Finset.mem_univ T)))
  · obtain rfl : N = 0 := by omega
    simp

private lemma two_rpow_neg_addCost_le_div_sq {N : ℕ} (hN : 1 ≤ N) :
    (2 : ℝ) ^ (-(linialShraibmanAddCost N : ℝ)) ≤
      (#(linialShraibmanCornerFreeSet N) : ℝ) / (N : ℝ) ^ 2 := by
  rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast, inv_eq_one_div,
    div_le_div_iff₀ (by positivity) (by positivity)]
  have hcast : ((N : ℝ) ^ 2) ≤
      (2 : ℝ) ^ (linialShraibmanAddCost N) * (#(linialShraibmanCornerFreeSet N) : ℝ) := by
    exact_mod_cast sq_le_two_pow_mul_card_linialShraibmanCornerFreeSet N
  linarith

/-- **Theorem 1.1 — Explicit Corner-Free Set (`\label{lb:corner}`, lines 195–198)**. -/
theorem theorem_1_1_explicit_cornerFreeSet :
    ∃ err : ℕ → ℝ, Asymptotics.IsLittleO atTop err (fun N : ℕ ↦ Real.sqrt (Real.logb 2 (N : ℝ))) ∧
      ∀ N : ℕ, linialShraibmanCornerFreeSet N ⊆ Finset.Icc 1 N ×ˢ Finset.Icc 1 N ∧
        IsCornerFree (linialShraibmanCornerFreeSet N : Set (ℕ × ℕ)) ∧
        (1 ≤ N → (N : ℝ) ^ 2 / (2 : ℝ) ^ (2 * Real.sqrt (Real.logb 2 (Real.exp 1)) *
            Real.sqrt (Real.logb 2 (N : ℝ)) + err N) ≤
          (#(linialShraibmanCornerFreeSet N) : ℝ)) := by
  refine ⟨_, isLittleO_linialShraibmanAddCost, fun N ↦ ⟨linialShraibmanCornerFreeSet_subset N,
    isCornerFree_linialShraibmanCornerFreeSet N, fun _ ↦ ?_⟩⟩
  rw [show 2 * Real.sqrt (Real.logb 2 (Real.exp 1)) * Real.sqrt (Real.logb 2 (N : ℝ)) +
      ((linialShraibmanAddCost N : ℝ) -
        2 * Real.sqrt (Real.logb 2 (Real.exp 1)) * Real.sqrt (Real.logb 2 (N : ℝ))) =
      (linialShraibmanAddCost N : ℝ) by ring, Real.rpow_natCast, div_le_iff₀ (by positivity)]
  have hcast : ((N : ℝ) ^ 2) ≤
      (2 : ℝ) ^ (linialShraibmanAddCost N) * (#(linialShraibmanCornerFreeSet N) : ℝ) := by
    exact_mod_cast sq_le_two_pow_mul_card_linialShraibmanCornerFreeSet N
  linarith

/-- **Theorem 1.1 — Corner-Free Density Lower Bound (`\label{lb:corner}`, lines 190–194)**. -/
theorem theorem_1_1_cornerFreeDensity :
    ∃ err : ℕ → ℝ, Asymptotics.IsLittleO atTop err (fun N : ℕ ↦ Real.sqrt (Real.logb 2 (N : ℝ))) ∧
      ∀ᶠ N : ℕ in atTop, (2 : ℝ) ^ (-2 * Real.sqrt (Real.logb 2 (Real.exp 1)) *
          Real.sqrt (Real.logb 2 (N : ℝ)) + err N) ≤ Finset.cornerFreeDensity N := by
  refine ⟨fun N ↦ -((linialShraibmanAddCost N : ℝ) -
      2 * Real.sqrt (Real.logb 2 (Real.exp 1)) * Real.sqrt (Real.logb 2 (N : ℝ))),
    isLittleO_linialShraibmanAddCost.neg_left, ?_⟩
  filter_upwards [eventually_ge_atTop 1] with N hN1
  rw [show -2 * Real.sqrt (Real.logb 2 (Real.exp 1)) * Real.sqrt (Real.logb 2 (N : ℝ)) +
      -((linialShraibmanAddCost N : ℝ) -
        2 * Real.sqrt (Real.logb 2 (Real.exp 1)) * Real.sqrt (Real.logb 2 (N : ℝ))) =
      -((linialShraibmanAddCost N : ℝ)) by ring]
  exact (two_rpow_neg_addCost_le_div_sq hN1).trans (Finset.div_sq_le_cornerFreeDensity
    (linialShraibmanCornerFreeSet_subset N) (isCornerFree_linialShraibmanCornerFreeSet N))

/-- **Strict Asymptotic Improvement over Behrend's `2 √2` Corner-Free Bound (Eq. `(1)`)**. -/
theorem eventually_behrend_lt_linialShraibman (err₁ : ℕ → ℝ)
    (herr₁ : Asymptotics.IsLittleO atTop err₁ (fun N : ℕ ↦ Real.sqrt (Real.logb 2 (N : ℝ)))) :
    ∀ᶠ N : ℕ in atTop,
      (2 : ℝ) ^ (-2 * Real.sqrt 2 * Real.sqrt (Real.logb 2 (N : ℝ)) + err₁ N) <
        (#(linialShraibmanCornerFreeSet N) : ℝ) / (N : ℝ) ^ 2 ∧
      (2 : ℝ) ^ (-2 * Real.sqrt 2 * Real.sqrt (Real.logb 2 (N : ℝ)) + err₁ N) <
        Finset.cornerFreeDensity N := by
  set δ := (2 * Real.sqrt 2 - 2 * Real.sqrt (Real.logb 2 (Real.exp 1))) / 3
  have hδ : 0 < δ := div_pos (sub_pos.mpr two_mul_sqrt_logb_exp_lt_two_mul_sqrt_two) (by norm_num)
  filter_upwards [eventually_ge_atTop 1, isLittleO_linialShraibmanAddCost.bound hδ,
    herr₁.bound hδ, tendsto_sqrt_logb_nat.eventually_gt_atTop 0] with N hN1 h1 h2 hsq
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hsq] at h1 h2
  have h1' := (abs_le.mp h1).2; have h2' := (abs_le.mp h2).2
  have hmul : 0 < δ * Real.sqrt (Real.logb 2 (N : ℝ)) := mul_pos hδ hsq
  have hexp_lt : -2 * Real.sqrt 2 * Real.sqrt (Real.logb 2 (N : ℝ)) + err₁ N <
      -(linialShraibmanAddCost N : ℝ) := by dsimp only [δ] at h1' h2' hmul; linarith
  have hstrict := lt_of_lt_of_le (Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hexp_lt)
    (two_rpow_neg_addCost_le_div_sq hN1)
  exact ⟨hstrict, lt_of_lt_of_le hstrict (Finset.div_sq_le_cornerFreeDensity
    (linialShraibmanCornerFreeSet_subset N) (isCornerFree_linialShraibmanCornerFreeSet N))⟩

end Theorem1_1

end Papers.arxiv_2102_00421
