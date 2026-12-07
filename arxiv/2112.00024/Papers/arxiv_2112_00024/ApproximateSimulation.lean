module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Farid Shahandeh, "Quantum computational
   advantage implies contextuality", arXiv:2112.00024, https://arxiv.org/abs/2112.00024.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_00024.WeakSimulation
public import CslibFrontier.Computability.Complexity.Classes.BPP

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial

/-!
# Non-Constant, Stochastic, Bounded-Error Discretized Simulator (`arXiv:2112.00024`)

This module formalizes the non-constant, stochastic, bounded-error discretized locally factorized
ontological model and its polynomial-time verifier (`main.tex:344-345, 414-420`), generalizing
`DyadicFactorizedModel` from constant-size deterministic exact dyadic models to:
- growing ontic spaces `Fin (k₁ n)`, `Fin (k₂ n)` up to `2 ^ stateBits n` (binary `encNat`),
- `n`-dependent polynomial random-bit counts (`initBits n`, `transBits n`, `readoutBits n`),
- stochastic gate updates (`transBits n` random bits per gate, `main.tex:418`), and
- bounded-error approximation `|simProb - F.acceptProb x| ≤ 1/6 - 1/gap`.
-/

public section

namespace Papers.arxiv_2112_00024

open Cslib Cslib.Quantum Cslib.Complexity Turing.MultiTapeTM Finset

private def listSetB (l : List ℕ) (idx val : ℕ) : List ℕ :=
  if idx < l.length then l.take idx ++ val :: l.drop (idx + 1) else l

private lemma listSetB_length (l : List ℕ) (idx val : ℕ) :
    (listSetB l idx val).length = l.length := by
  unfold listSetB
  split_ifs with h
  · simp only [List.length_append, List.length_take, List.length_cons, List.length_drop]
    omega
  · rfl

private lemma listSetB_mem_lt {l : List ℕ} {idx val k : ℕ}
    (hl : ∀ v ∈ l, v < k) (hv : val < k) :
    ∀ v ∈ listSetB l idx val, v < k := by
  unfold listSetB
  split_ifs with h
  · intro v hv'
    simp only [List.mem_append, List.mem_cons] at hv'
    rcases hv' with h1 | rfl | h2
    · exact hl v (List.mem_of_mem_take h1)
    · exact hv
    · exact hl v (List.mem_of_mem_drop h2)
  · exact hl

private lemma listSetB_getD (l : List ℕ) (idx val j d : ℕ) (hidx : idx < l.length) :
    (listSetB l idx val).getD j d = if j = idx then val else l.getD j d := by
  unfold listSetB
  simp only [hidx, ↓reduceIte]
  have hlen : (l.take idx ++ val :: l.drop (idx + 1)).length = l.length := by
    simp only [List.length_append, List.length_take, List.length_cons, List.length_drop]
    omega
  by_cases hj : j < l.length
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega),
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
    simp only [Option.getD_some]
    have htk : (l.take idx).length = idx := List.length_take_of_le (Nat.le_of_lt hidx)
    by_cases hlt : j < idx
    · rw [List.getElem_append_left (by omega), List.getElem_take]
      simp only [show j ≠ idx by omega, ↓reduceIte]
    · by_cases heq : j = idx
      · subst heq
        rw [List.getElem_append_right (by omega)]
        simp only [htk, Nat.sub_self, List.getElem_cons_zero, ↓reduceIte]
      · rw [List.getElem_append_right (by omega)]
        have hpos : j - (l.take idx).length = (j - idx - 1) + 1 := by omega
        simp only [hpos, heq, ↓reduceIte, List.getElem_cons_succ, List.getElem_drop]
        congr 1
        omega
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega),
      List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
    simp only [Option.getD_none, show j ≠ idx by omega, ↓reduceIte]

private lemma computableInPolyTime_listSetB {γ : Type}
    {encIn : γ ↪ List Bool} {l : γ → List ℕ} {idx val : γ → ℕ}
    (hl : ComputableInPolyTime l encIn (encList encNat))
    (hidx : ComputableInPolyTime idx encIn encUnary)
    (hval : ComputableInPolyTime val encIn encNat) :
    ComputableInPolyTime (fun x => listSetB (l x) (idx x) (val x))
      encIn (encList encNat) := by
  unfold listSetB
  have hcond : ComputableInPolyTime (fun x => decide (idx x < (l x).length)) encIn encBool :=
    ComputableInPolyTime.unary_lt.comp (hidx.prod
      ((ComputableInPolyTime.length_list encNat).comp hl))
  have htk : ComputableInPolyTime (fun x => (l x).take (idx x)) encIn (encList encNat) :=
    ComputableInPolyTime.listTakeWithInput hl hidx
  have hdr : ComputableInPolyTime (fun x => (l x).drop (idx x + 1)) encIn (encList encNat) :=
    ComputableInPolyTime.listDropWithInput hl
      (ComputableInPolyTime.unary_add' hidx (ComputableInPolyTime.const 1))
  have hcons : ComputableInPolyTime (fun x => val x :: (l x).drop (idx x + 1))
      encIn (encList encNat) :=
    (ComputableInPolyTime.cons encNat).comp (hval.prod hdr)
  have happ : ComputableInPolyTime
      (fun x => (l x).take (idx x) ++ val x :: (l x).drop (idx x + 1))
      encIn (encList encNat) :=
    (ComputableInPolyTime.listAppend encNat).comp (htk.prod hcons)
  simpa only [decide_eq_true_eq] using ComputableInPolyTime.ite' hcond happ hl

private lemma mem_zipIdx_lt {α : Type*} :
    ∀ (l : List α) (k : ℕ) (gr : α × ℕ), gr ∈ l.zipIdx k → k ≤ gr.2 ∧ gr.2 < k + l.length
  | [], _, _, h => by simp at h
  | _ :: xs, k, gr, h => by
    simp only [List.zipIdx_cons, List.mem_cons] at h
    rcases h with rfl | h'
    · exact ⟨le_rfl, by simp⟩
    · have ⟨h1, h2⟩ := mem_zipIdx_lt xs (k + 1) gr h'
      simp only [List.length_cons]
      omega

/-- Stochastic coordinate update on `FactorizedOnticState w (Fin k₁) (Fin k₂)` for a single
`(GateCode, coinBits)` step, modifying only the local and pairwise coordinates on its wires. -/
@[expose] def approxFactorizedStepCode {k₁ k₂ w : ℕ}
    (updateH : Fin k₁ → List Bool → Fin k₁)
    (updateNot : Fin k₁ → List Bool → Fin k₁)
    (updateCnot : Fin k₁ × Fin k₁ × Fin k₂ → List Bool → Fin k₁ × Fin k₁ × Fin k₂)
    (updateToffoli :
      (Fin k₁ × Fin k₁ × Fin k₁) × (Fin k₂ × Fin k₂ × Fin k₂) → List Bool →
        (Fin k₁ × Fin k₁ × Fin k₁) × (Fin k₂ × Fin k₂ × Fin k₂))
    (s : FactorizedOnticState w (Fin k₁) (Fin k₂)) (gr : GateCode × List Bool) :
    FactorizedOnticState w (Fin k₁) (Fin k₂) :=
  match gr.1 with
  | (true, t, []) =>
    if ht : t < w then
      let i : Fin w := ⟨t, ht⟩
      ⟨Function.update s.localState i (updateH (s.localState i) gr.2), s.pairState⟩
    else s
  | (false, t, []) =>
    if ht : t < w then
      let i : Fin w := ⟨t, ht⟩
      ⟨Function.update s.localState i (updateNot (s.localState i) gr.2), s.pairState⟩
    else s
  | (false, t, [c]) =>
    if h : c < w ∧ t < w ∧ c ≠ t then
      let ic : Fin w := ⟨c, h.1⟩
      let it : Fin w := ⟨t, h.2.1⟩
      let p := orderedPair ic it (by simp [ic, it, Fin.ext_iff, h.2.2])
      let out := updateCnot (s.localState ic, s.localState it, s.pairState p) gr.2
      ⟨Function.update (Function.update s.localState ic out.1) it out.2.1,
        Function.update s.pairState p out.2.2⟩
    else s
  | (false, t, [c₁, c₂]) =>
    if h : c₁ < w ∧ c₂ < w ∧ t < w ∧ c₁ ≠ c₂ ∧ c₁ ≠ t ∧ c₂ ≠ t then
      let i1 : Fin w := ⟨c₁, h.1⟩
      let i2 : Fin w := ⟨c₂, h.2.1⟩
      let it : Fin w := ⟨t, h.2.2.1⟩
      let p12 := orderedPair i1 i2 (by simp [i1, i2, Fin.ext_iff, h.2.2.2.1])
      let p1t := orderedPair i1 it (by simp [i1, it, Fin.ext_iff, h.2.2.2.2.1])
      let p2t := orderedPair i2 it (by simp [i2, it, Fin.ext_iff, h.2.2.2.2.2])
      let out := updateToffoli
        ((s.localState i1, s.localState i2, s.localState it),
          (s.pairState p12, s.pairState p1t, s.pairState p2t)) gr.2
      ⟨Function.update (Function.update (Function.update s.localState i1 out.1.1)
          i2 out.1.2.1) it out.1.2.2,
        Function.update (Function.update (Function.update s.pairState p12 out.2.1)
          p1t out.2.2.1) p2t out.2.2.2⟩
    else s
  | _ => s

/-- Explicit evaluation lemma for `approxFactorizedStepCode` on a well-formed CNOT gate. -/
theorem approxFactorizedStepCode_cnot {k₁ k₂ w : ℕ}
    (updateH : Fin k₁ → List Bool → Fin k₁)
    (updateNot : Fin k₁ → List Bool → Fin k₁)
    (updateCnot : Fin k₁ × Fin k₁ × Fin k₂ → List Bool → Fin k₁ × Fin k₁ × Fin k₂)
    (updateToffoli :
      (Fin k₁ × Fin k₁ × Fin k₁) × (Fin k₂ × Fin k₂ × Fin k₂) → List Bool →
        (Fin k₁ × Fin k₁ × Fin k₁) × (Fin k₂ × Fin k₂ × Fin k₂))
    (s : FactorizedOnticState w (Fin k₁) (Fin k₂)) {c t : ℕ} (r : List Bool)
    (hc : c < w) (ht : t < w) (hct : c ≠ t) :
    approxFactorizedStepCode updateH updateNot updateCnot updateToffoli s ((false, t, [c]), r) =
      let ic : Fin w := ⟨c, hc⟩
      let it : Fin w := ⟨t, ht⟩
      let p := orderedPair ic it (by simp [ic, it, Fin.ext_iff, hct])
      let out := updateCnot (s.localState ic, s.localState it, s.pairState p) r
      ⟨Function.update (Function.update s.localState ic out.1) it out.2.1,
        Function.update s.pairState p out.2.2⟩ := by
  dsimp only [approxFactorizedStepCode]
  rw [dite_eq_left ⟨hc, ht, hct⟩]

/-- A **non-constant, stochastic, bounded-error discretized locally factorized model** for a
`Cslib.Quantum.UniformCircuitFamily` `F` valid for all inputs of length `> N`
(`main.tex:344-345, 414-420`). Unlike `DyadicFactorizedModel`:
- `k₁ n`, `k₂ n` may grow with `n` up to `2 ^ stateBits n` (encoded via binary `encNat`),
- `initBits n`, `transBits n`, `readoutBits n` may depend polynomially on `n`,
- gate updates may be stochastic (`transBits n` random bits per gate, `main.tex:418`),
- acceptance probabilities only need to approximate `F.acceptProb x` within `1 / 6 - 1 / gap`. -/
structure ApproxDiscretizedFactorizedModel (F : UniformCircuitFamily) (N : ℕ) where
  /-- Polynomial-time binary bit-width bound for local ontic states (`k₁ n ≤ 2 ^ stateBits₁ n`). -/
  stateBits₁ : ℕ → ℕ
  /-- Binary bit-width bound for pairwise ontic states (`k₂ n ≤ 2 ^ stateBits₂ n`). -/
  stateBits₂ : ℕ → ℕ
  /-- Local ontic space cardinality `k₁ n` (`Fin (k₁ n)`). -/
  k₁ : ℕ → ℕ
  /-- Pairwise ontic space cardinality `k₂ n` (`Fin (k₂ n)`). -/
  k₂ : ℕ → ℕ
  hk₁ : ∀ n, 0 < k₁ n
  hk₂ : ∀ n, 0 < k₂ n
  hk₁_le : ∀ n, k₁ n ≤ 2 ^ stateBits₁ n
  hk₂_le : ∀ n, k₂ n ≤ 2 ^ stateBits₂ n
  poly_stateBits₁ : ComputableInPolyTime stateBits₁ encUnary encUnary
  poly_stateBits₂ : ComputableInPolyTime stateBits₂ encUnary encUnary
  /-- Number of random bits per wire for Step 1.a (`main.tex:386`). -/
  initBits : ℕ → ℕ
  /-- Random bits per gate step for stochastic transitions (`main.tex:418`). -/
  transBits : ℕ → ℕ
  /-- Number of random bits for Step 4 qubit-`0` readout (`main.tex:400`). -/
  readoutBits : ℕ → ℕ
  poly_initBits : ComputableInPolyTime initBits encUnary encUnary
  poly_transBits : ComputableInPolyTime transBits encUnary encUnary
  poly_readoutBits : ComputableInPolyTime readoutBits encUnary encUnary
  /-- Discretized initial sampler `(n, bit, coinBits) ↦ v < k₁ n`. -/
  initSample : ℕ → Bool → List Bool → ℕ
  initSample_lt : ∀ n bit r, initSample n bit r < k₁ n
  poly_initSample : ComputableInPolyTime
    (fun p : (ℕ × Bool) × List Bool => initSample p.1.1 p.1.2 p.2)
    (encPair (encPair encUnary encBool) encBits) encNat
  /-- Discretized (possibly stochastic) update for Hadamard on `(n, v, coinBits)`. -/
  updateH : ℕ → ℕ → List Bool → ℕ
  updateH_lt : ∀ n v r, v < k₁ n → updateH n v r < k₁ n
  poly_updateH : ComputableInPolyTime
    (fun p : (ℕ × ℕ) × List Bool => updateH p.1.1 p.1.2 p.2)
    (encPair (encPair encUnary encNat) encBits) encNat
  /-- Discretized (possibly stochastic) update for NOT on `(n, v, coinBits)`. -/
  updateNot : ℕ → ℕ → List Bool → ℕ
  updateNot_lt : ∀ n v r, v < k₁ n → updateNot n v r < k₁ n
  poly_updateNot : ComputableInPolyTime
    (fun p : (ℕ × ℕ) × List Bool => updateNot p.1.1 p.1.2 p.2)
    (encPair (encPair encUnary encNat) encBits) encNat
  /-- Discretized (possibly stochastic) update for CNOT on `(n, (vc, vt, vp), coinBits)`. -/
  updateCnot : ℕ → ℕ × ℕ × ℕ → List Bool → ℕ × ℕ × ℕ
  updateCnot_lt : ∀ n vc vt vp r, vc < k₁ n → vt < k₁ n → vp < k₂ n →
    (updateCnot n (vc, vt, vp) r).1 < k₁ n ∧
    (updateCnot n (vc, vt, vp) r).2.1 < k₁ n ∧
    (updateCnot n (vc, vt, vp) r).2.2 < k₂ n
  poly_updateCnot : ComputableInPolyTime
    (fun p : (ℕ × (ℕ × ℕ × ℕ)) × List Bool => updateCnot p.1.1 p.1.2 p.2)
    (encPair (encPair encUnary (encPair encNat (encPair encNat encNat))) encBits)
    (encPair encNat (encPair encNat encNat))
  /-- Discretized (possibly stochastic) update for Toffoli on
  `(n, ((v1, v2, vt), (p12, p1t, p2t)), coinBits)`. -/
  updateToffoli : ℕ → (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) → List Bool → (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)
  updateToffoli_lt : ∀ n v1 v2 vt p12 p1t p2t r,
    v1 < k₁ n → v2 < k₁ n → vt < k₁ n → p12 < k₂ n → p1t < k₂ n → p2t < k₂ n →
    (updateToffoli n ((v1, v2, vt), (p12, p1t, p2t)) r).1.1 < k₁ n ∧
    (updateToffoli n ((v1, v2, vt), (p12, p1t, p2t)) r).1.2.1 < k₁ n ∧
    (updateToffoli n ((v1, v2, vt), (p12, p1t, p2t)) r).1.2.2 < k₁ n ∧
    (updateToffoli n ((v1, v2, vt), (p12, p1t, p2t)) r).2.1 < k₂ n ∧
    (updateToffoli n ((v1, v2, vt), (p12, p1t, p2t)) r).2.2.1 < k₂ n ∧
    (updateToffoli n ((v1, v2, vt), (p12, p1t, p2t)) r).2.2.2 < k₂ n
  poly_updateToffoli : ComputableInPolyTime
    (fun p : (ℕ × ((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ))) × List Bool => updateToffoli p.1.1 p.1.2 p.2)
    (encPair (encPair encUnary
      (encPair (encPair encNat (encPair encNat encNat))
        (encPair encNat (encPair encNat encNat))))
      encBits)
    (encPair (encPair encNat (encPair encNat encNat)) (encPair encNat (encPair encNat encNat)))
  /-- Discretized readout sampler on `(n, v_0, coinBits)`. -/
  readoutSample : ℕ → ℕ → List Bool → Bool
  poly_readoutSample : ComputableInPolyTime
    (fun p : (ℕ × ℕ) × List Bool => readoutSample p.1.1 p.1.2 p.2)
    (encPair (encPair encUnary encNat) encBits) encBool
  /-- Advantage margin parameter (`|simProb - F.acceptProb| ≤ 1/6 - 1/gap`, e.g. `gap = 12`). -/
  gap : ℕ
  hgap : 0 < gap
  /-- Bounded-error simulation of `F.acceptProb x` for all inputs `x` with `N < x.length`. -/
  approx_reproduces : ∀ x : List Bool, N < x.length →
    let n := x.length
    let w := F.width n
    let g := (F.gates n).length
    let step := approxFactorizedStepCode (k₁ := k₁ n) (k₂ := k₂ n) (w := w)
      (fun v r => ⟨updateH n v.1 r, updateH_lt n _ _ v.2⟩)
      (fun v r => ⟨updateNot n v.1 r, updateNot_lt n _ _ v.2⟩)
      (fun p r =>
        let o := updateCnot n (p.1.1, p.2.1.1, p.2.2.1) r
        let h := updateCnot_lt n _ _ _ r p.1.2 p.2.1.2 p.2.2.2
        (⟨o.1, h.1⟩, ⟨o.2.1, h.2.1⟩, ⟨o.2.2, h.2.2⟩))
      (fun p r =>
        let o := updateToffoli n
          ((p.1.1.1, p.1.2.1.1, p.1.2.2.1), (p.2.1.1, p.2.2.1.1, p.2.2.2.1)) r
        let h := updateToffoli_lt n _ _ _ _ _ _ r p.1.1.2 p.1.2.1.2 p.1.2.2.2
          p.2.1.2 p.2.2.1.2 p.2.2.2.2
        ((⟨o.1.1, h.1⟩, ⟨o.1.2.1, h.2.1⟩, ⟨o.1.2.2, h.2.2.1⟩),
         (⟨o.2.1, h.2.2.2.1⟩, ⟨o.2.2.1, h.2.2.2.2.1⟩, ⟨o.2.2.2, h.2.2.2.2.2⟩)))
    let run : (Fin w → Fin (initBits n) → Bool) ×
        (Fin g → Fin (transBits n) → Bool) × (Fin (readoutBits n) → Bool) → Bool := fun uvz =>
      let s0 : FactorizedOnticState w (Fin (k₁ n)) (Fin (k₂ n)) :=
        ⟨fun i => ⟨initSample n (inputState w x i) (List.ofFn (uvz.1 i)), initSample_lt _ _ _⟩,
          fun _ => ⟨0, hk₂ n⟩⟩
      let sD := ((F.gates n).zipIdx.map fun gr =>
        (gr.1, if hidx : gr.2 < g then List.ofFn (uvz.2.1 ⟨gr.2, hidx⟩) else [])).foldl step s0
      readoutSample n (sD.localState ⟨0, F.width_pos n⟩).1 (List.ofFn uvz.2.2)
    |((Finset.univ.filter fun uvz => run uvz = true).card : ℝ) /
        (2 : ℝ) ^ (w * initBits n + g * transBits n + readoutBits n) - F.acceptProb x| ≤
      (1 : ℝ) / 6 - 1 / (gap : ℝ)

namespace ApproxDiscretizedFactorizedModel

variable {F : UniformCircuitFamily} {N : ℕ} (M : ApproxDiscretizedFactorizedModel F N)

/-- Stochastic gate transition step for `M` on `FactorizedOnticState`. -/
@[expose] def stepCode (n w : ℕ) (s : FactorizedOnticState w (Fin (M.k₁ n)) (Fin (M.k₂ n)))
    (gr : GateCode × List Bool) : FactorizedOnticState w (Fin (M.k₁ n)) (Fin (M.k₂ n)) :=
  approxFactorizedStepCode
    (fun v r => ⟨M.updateH n v.1 r, M.updateH_lt n _ _ v.2⟩)
    (fun v r => ⟨M.updateNot n v.1 r, M.updateNot_lt n _ _ v.2⟩)
    (fun p r =>
      let o := M.updateCnot n (p.1.1, p.2.1.1, p.2.2.1) r
      let h := M.updateCnot_lt n _ _ _ r p.1.2 p.2.1.2 p.2.2.2
      (⟨o.1, h.1⟩, ⟨o.2.1, h.2.1⟩, ⟨o.2.2, h.2.2⟩))
    (fun p r =>
      let o := M.updateToffoli n
        ((p.1.1.1, p.1.2.1.1, p.1.2.2.1), (p.2.1.1, p.2.2.1.1, p.2.2.2.1)) r
      let h := M.updateToffoli_lt n _ _ _ _ _ _ r p.1.1.2 p.1.2.1.2 p.1.2.2.2
        p.2.1.2 p.2.2.1.2 p.2.2.2.2
      ((⟨o.1.1, h.1⟩, ⟨o.1.2.1, h.2.1⟩, ⟨o.1.2.2, h.2.2.1⟩),
       (⟨o.2.1, h.2.2.2.1⟩, ⟨o.2.2.1, h.2.2.2.2.1⟩, ⟨o.2.2.2, h.2.2.2.2.2⟩)))
    s gr

/-- Total random bits consumed on input length `n`. -/
@[expose] def totalBits (n : ℕ) : ℕ :=
  F.width n * M.initBits n + (F.gates n).length * M.transBits n + M.readoutBits n

/-- Unfolded formula for `M.totalBits n`. -/
theorem totalBits_eq (n : ℕ) :
    M.totalBits n =
      F.width n * M.initBits n + (F.gates n).length * M.transBits n + M.readoutBits n :=
  rfl

/-- Specialization for circuit families over `≤ 2`-qubit gates (`main.tex:196`):
automatically fills `updateToffoli` as a no-op when all gates act on at most `2` qubits. -/
def ofTwoQubit (F : UniformCircuitFamily) (N : ℕ)
    (stateBits₁ stateBits₂ k₁ k₂ : ℕ → ℕ)
    (hk₁ : ∀ n, 0 < k₁ n) (hk₂ : ∀ n, 0 < k₂ n)
    (hk₁_le : ∀ n, k₁ n ≤ 2 ^ stateBits₁ n) (hk₂_le : ∀ n, k₂ n ≤ 2 ^ stateBits₂ n)
    (poly_stateBits₁ : ComputableInPolyTime stateBits₁ encUnary encUnary)
    (poly_stateBits₂ : ComputableInPolyTime stateBits₂ encUnary encUnary)
    (initBits transBits readoutBits : ℕ → ℕ)
    (poly_initBits : ComputableInPolyTime initBits encUnary encUnary)
    (poly_transBits : ComputableInPolyTime transBits encUnary encUnary)
    (poly_readoutBits : ComputableInPolyTime readoutBits encUnary encUnary)
    (initSample : ℕ → Bool → List Bool → ℕ)
    (initSample_lt : ∀ n bit r, initSample n bit r < k₁ n)
    (poly_initSample : ComputableInPolyTime
      (fun p : (ℕ × Bool) × List Bool => initSample p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encBool) encBits) encNat)
    (updateH : ℕ → ℕ → List Bool → ℕ) (updateH_lt : ∀ n v r, v < k₁ n → updateH n v r < k₁ n)
    (poly_updateH : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List Bool => updateH p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encNat) encBits) encNat)
    (updateNot : ℕ → ℕ → List Bool → ℕ)
    (updateNot_lt : ∀ n v r, v < k₁ n → updateNot n v r < k₁ n)
    (poly_updateNot : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List Bool => updateNot p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encNat) encBits) encNat)
    (updateCnot : ℕ → ℕ × ℕ × ℕ → List Bool → ℕ × ℕ × ℕ)
    (updateCnot_lt : ∀ n vc vt vp r, vc < k₁ n → vt < k₁ n → vp < k₂ n →
      (updateCnot n (vc, vt, vp) r).1 < k₁ n ∧
      (updateCnot n (vc, vt, vp) r).2.1 < k₁ n ∧
      (updateCnot n (vc, vt, vp) r).2.2 < k₂ n)
    (poly_updateCnot : ComputableInPolyTime
      (fun p : (ℕ × (ℕ × ℕ × ℕ)) × List Bool => updateCnot p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary (encPair encNat (encPair encNat encNat))) encBits)
      (encPair encNat (encPair encNat encNat)))
    (readoutSample : ℕ → ℕ → List Bool → Bool)
    (poly_readoutSample : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List Bool => readoutSample p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encNat) encBits) encBool)
    (gap : ℕ) (hgap : 0 < gap)
    (approx_reproduces : ∀ x : List Bool, N < x.length →
      let n := x.length
      let w := F.width n
      let g := (F.gates n).length
      let step := approxFactorizedStepCode (k₁ := k₁ n) (k₂ := k₂ n) (w := w)
        (fun v r => ⟨updateH n v.1 r, updateH_lt n _ _ v.2⟩)
        (fun v r => ⟨updateNot n v.1 r, updateNot_lt n _ _ v.2⟩)
        (fun p r =>
          let o := updateCnot n (p.1.1, p.2.1.1, p.2.2.1) r
          let h := updateCnot_lt n _ _ _ r p.1.2 p.2.1.2 p.2.2.2
          (⟨o.1, h.1⟩, ⟨o.2.1, h.2.1⟩, ⟨o.2.2, h.2.2⟩))
        (fun st _ => st)
      let run : (Fin w → Fin (initBits n) → Bool) ×
          (Fin g → Fin (transBits n) → Bool) × (Fin (readoutBits n) → Bool) → Bool := fun uvz =>
        let s0 : FactorizedOnticState w (Fin (k₁ n)) (Fin (k₂ n)) :=
          ⟨fun i => ⟨initSample n (inputState w x i) (List.ofFn (uvz.1 i)), initSample_lt _ _ _⟩,
            fun _ => ⟨0, hk₂ n⟩⟩
        let sD := ((F.gates n).zipIdx.map fun gr =>
          (gr.1, if hidx : gr.2 < g then List.ofFn (uvz.2.1 ⟨gr.2, hidx⟩) else [])).foldl step s0
        readoutSample n (sD.localState ⟨0, F.width_pos n⟩).1 (List.ofFn uvz.2.2)
      |((Finset.univ.filter fun uvz => run uvz = true).card : ℝ) /
          (2 : ℝ) ^ (w * initBits n + g * transBits n + readoutBits n) - F.acceptProb x| ≤
        (1 : ℝ) / 6 - 1 / (gap : ℝ)) :
    ApproxDiscretizedFactorizedModel F N where
  stateBits₁ := stateBits₁
  stateBits₂ := stateBits₂
  k₁ := k₁
  k₂ := k₂
  hk₁ := hk₁
  hk₂ := hk₂
  hk₁_le := hk₁_le
  hk₂_le := hk₂_le
  poly_stateBits₁ := poly_stateBits₁
  poly_stateBits₂ := poly_stateBits₂
  initBits := initBits
  transBits := transBits
  readoutBits := readoutBits
  poly_initBits := poly_initBits
  poly_transBits := poly_transBits
  poly_readoutBits := poly_readoutBits
  initSample := initSample
  initSample_lt := initSample_lt
  poly_initSample := poly_initSample
  updateH := updateH
  updateH_lt := updateH_lt
  poly_updateH := poly_updateH
  updateNot := updateNot
  updateNot_lt := updateNot_lt
  poly_updateNot := poly_updateNot
  updateCnot := updateCnot
  updateCnot_lt := updateCnot_lt
  poly_updateCnot := poly_updateCnot
  updateToffoli := fun _ st _ => st
  updateToffoli_lt := fun _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 => ⟨h1, h2, h3, h4, h5, h6⟩
  poly_updateToffoli := ComputableInPolyTime.sndWithEncoding
    (ComputableInPolyTime.fst _ encBits) ComputableInPolyTime.id'
  readoutSample := readoutSample
  poly_readoutSample := poly_readoutSample
  gap := gap
  hgap := hgap
  approx_reproduces := fun x hx => by
    simpa [Fin.eta] using approx_reproduces x hx

private def stepListH (n w : ℕ) (st : List ℕ × List ℕ) (t : ℕ) (cs : List ℕ)
    (r : List Bool) : List ℕ × List ℕ :=
  if cs.length == 0 && decide (t < w) then
    (listSetB st.1 t (M.updateH n (st.1.getD t 0) r), st.2)
  else st

private def stepListNot (n w : ℕ) (st : List ℕ × List ℕ) (t : ℕ) (r : List Bool) :
    List ℕ × List ℕ :=
  if decide (t < w) then
    (listSetB st.1 t (M.updateNot n (st.1.getD t 0) r), st.2)
  else st

private def stepListCnot (n w : ℕ) (st : List ℕ × List ℕ) (t : ℕ) (cs : List ℕ)
    (r : List Bool) : List ℕ × List ℕ :=
  let c := cs.getD 0 0
  if decide (c < w) && decide (t < w) && !(c == t) then
    let pidx := pairFlatIdx w c t
    let out := M.updateCnot n (st.1.getD c 0, st.1.getD t 0, st.2.getD pidx 0) r
    (listSetB (listSetB st.1 c out.1) t out.2.1, listSetB st.2 pidx out.2.2)
  else st

private def toffoliCond (w t : ℕ) (cs : List ℕ) : Bool :=
  let c₁ := cs.getD 0 0
  let c₂ := cs.getD 1 0
  decide (c₁ < w) && decide (c₂ < w) && decide (t < w) &&
    !(c₁ == c₂) && !(c₁ == t) && !(c₂ == t)

private def stepListToffoli (n w : ℕ) (st : List ℕ × List ℕ) (t : ℕ) (cs : List ℕ)
    (r : List Bool) : List ℕ × List ℕ :=
  if toffoliCond w t cs then
    let c₁ := cs.getD 0 0
    let c₂ := cs.getD 1 0
    let o := M.updateToffoli n
      ((st.1.getD c₁ 0, st.1.getD c₂ 0, st.1.getD t 0),
        (st.2.getD (pairFlatIdx w c₁ c₂) 0, st.2.getD (pairFlatIdx w c₁ t) 0,
          st.2.getD (pairFlatIdx w c₂ t) 0)) r
    (listSetB (listSetB (listSetB st.1 c₁ o.1.1) c₂ o.1.2.1) t o.1.2.2,
      listSetB (listSetB (listSetB st.2 (pairFlatIdx w c₁ c₂) o.2.1)
        (pairFlatIdx w c₁ t) o.2.2.1) (pairFlatIdx w c₂ t) o.2.2.2)
  else st

private def stepList (n w : ℕ) (st : List ℕ × List ℕ) (g : GateCode) (r : List Bool) :
    List ℕ × List ℕ :=
  if g.1 then M.stepListH n w st g.2.1 g.2.2 r
  else if g.2.2.length == 0 then M.stepListNot n w st g.2.1 r
  else if g.2.2.length == 1 then M.stepListCnot n w st g.2.1 g.2.2 r
  else if g.2.2.length == 2 then M.stepListToffoli n w st g.2.1 g.2.2 r
  else st

/-- Concrete list-backed polynomial-time simulator for `M` on `(word, randomBits)`. -/
def simWord (x bits : List Bool) : Bool :=
  let n := x.length
  let w := F.width n
  let g := (F.gates n).length
  let loc0 : List ℕ :=
    (List.range w).map fun i =>
      M.initSample n (x.getD i false) (BitString.listRow (M.initBits n) i bits)
  let pair0 : List ℕ := List.replicate (w * w) 0
  let transSection := bits.drop (w * M.initBits n)
  let finalSt := (F.gates n).zipIdx.foldl
    (fun st gr => M.stepList n w st gr.1 (BitString.listRow (M.transBits n) gr.2 transSection))
    (loc0, pair0)
  let readoutSlice := BitString.listRow (M.readoutBits n) 0
    (bits.drop (w * M.initBits n + g * M.transBits n))
  M.readoutSample n (finalSt.1.getD 0 0) readoutSlice

private def StateMatches (n w : ℕ) (st : List ℕ × List ℕ)
    (s : FactorizedOnticState w (Fin (M.k₁ n)) (Fin (M.k₂ n))) : Prop :=
  st.1.length = w ∧
  (∀ v ∈ st.1, v < M.k₁ n) ∧
  st.2.length = w * w ∧
  (∀ v ∈ st.2, v < M.k₂ n) ∧
  (∀ i : Fin w, st.1.getD i.1 0 = (s.localState i).1) ∧
  (∀ p : {p : Fin w × Fin w // p.1 < p.2},
    st.2.getD (pairFlatIdx w p.1.1.1 p.1.2.1) 0 = (s.pairState p).1)

private lemma stepList_preserves_bounds (n w : ℕ) (st : List ℕ × List ℕ)
    (g : GateCode) (r : List Bool)
    (h1 : st.1.length = w) (h2 : ∀ v ∈ st.1, v < M.k₁ n)
    (h3 : st.2.length = w * w) (h4 : ∀ v ∈ st.2, v < M.k₂ n) :
    (M.stepList n w st g r).1.length = w ∧
    (∀ v ∈ (M.stepList n w st g r).1, v < M.k₁ n) ∧
    (M.stepList n w st g r).2.length = w * w ∧
    (∀ v ∈ (M.stepList n w st g r).2, v < M.k₂ n) := by
  have getD_loc : ∀ idx, st.1.getD idx 0 < M.k₁ n := fun idx => by
    by_cases hi : idx < st.1.length
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
      exact h2 _ (List.getElem_mem hi)
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hi)]
      exact M.hk₁ n
  have getD_pair : ∀ idx, st.2.getD idx 0 < M.k₂ n := fun idx => by
    by_cases hi : idx < st.2.length
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
      exact h4 _ (List.getElem_mem hi)
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hi)]
      exact M.hk₂ n
  unfold stepList
  split_ifs
  · unfold stepListH
    split_ifs
    · exact ⟨by simpa [listSetB_length],
        listSetB_mem_lt h2 (M.updateH_lt n _ _ (getD_loc _)), h3, h4⟩
    · exact ⟨h1, h2, h3, h4⟩
  · unfold stepListNot
    split_ifs
    · exact ⟨by simpa [listSetB_length],
        listSetB_mem_lt h2 (M.updateNot_lt n _ _ (getD_loc _)), h3, h4⟩
    · exact ⟨h1, h2, h3, h4⟩
  · unfold stepListCnot
    dsimp only
    split_ifs
    · let c := g.2.2.getD 0 0
      let pidx := pairFlatIdx w c g.2.1
      have hlt := M.updateCnot_lt n (st.1.getD c 0) (st.1.getD g.2.1 0) (st.2.getD pidx 0) r
        (getD_loc c) (getD_loc g.2.1) (getD_pair pidx)
      refine ⟨?_, ?_, ?_, ?_⟩
      · simpa only [listSetB_length]
      · exact listSetB_mem_lt (listSetB_mem_lt h2 hlt.1) hlt.2.1
      · simpa only [listSetB_length]
      · exact listSetB_mem_lt h4 hlt.2.2
    · exact ⟨h1, h2, h3, h4⟩
  · unfold stepListToffoli toffoliCond
    dsimp only
    split_ifs
    · let c₁ := g.2.2.getD 0 0
      let c₂ := g.2.2.getD 1 0
      let p12 := pairFlatIdx w c₁ c₂
      let p1t := pairFlatIdx w c₁ g.2.1
      let p2t := pairFlatIdx w c₂ g.2.1
      have hlt := M.updateToffoli_lt n
        ((st.1.getD c₁ 0, st.1.getD c₂ 0, st.1.getD g.2.1 0),
          (st.2.getD p12 0, st.2.getD p1t 0, st.2.getD p2t 0)).1.1
        ((st.1.getD c₁ 0, st.1.getD c₂ 0, st.1.getD g.2.1 0),
          (st.2.getD p12 0, st.2.getD p1t 0, st.2.getD p2t 0)).1.2.1
        ((st.1.getD c₁ 0, st.1.getD c₂ 0, st.1.getD g.2.1 0),
          (st.2.getD p12 0, st.2.getD p1t 0, st.2.getD p2t 0)).1.2.2
        ((st.1.getD c₁ 0, st.1.getD c₂ 0, st.1.getD g.2.1 0),
          (st.2.getD p12 0, st.2.getD p1t 0, st.2.getD p2t 0)).2.1
        ((st.1.getD c₁ 0, st.1.getD c₂ 0, st.1.getD g.2.1 0),
          (st.2.getD p12 0, st.2.getD p1t 0, st.2.getD p2t 0)).2.2.1
        ((st.1.getD c₁ 0, st.1.getD c₂ 0, st.1.getD g.2.1 0),
          (st.2.getD p12 0, st.2.getD p1t 0, st.2.getD p2t 0)).2.2.2 r
        (getD_loc c₁) (getD_loc c₂) (getD_loc g.2.1)
        (getD_pair p12) (getD_pair p1t) (getD_pair p2t)
      refine ⟨?_, ?_, ?_, ?_⟩
      · simpa only [listSetB_length]
      · exact listSetB_mem_lt (listSetB_mem_lt (listSetB_mem_lt h2 hlt.1) hlt.2.1) hlt.2.2.1
      · simpa only [listSetB_length]
      · exact listSetB_mem_lt
          (listSetB_mem_lt (listSetB_mem_lt h4 hlt.2.2.2.1) hlt.2.2.2.2.1) hlt.2.2.2.2.2
    · exact ⟨h1, h2, h3, h4⟩
  · exact ⟨h1, h2, h3, h4⟩

private lemma pairFlatIdx_sub_iff {w : ℕ} (q p : {p : Fin w × Fin w // p.1 < p.2}) :
    pairFlatIdx w q.1.1.1 q.1.2.1 = pairFlatIdx w p.1.1.1 p.1.2.1 ↔ q = p := by
  have h1 : pairFlatIdx w q.1.1.1 q.1.2.1 = pairFlatIdx w p.1.1.1 p.1.2.1 ↔
      min q.1.1.1 q.1.2.1 = min p.1.1.1 p.1.2.1 ∧
      max q.1.1.1 q.1.2.1 = max p.1.1.1 p.1.2.1 :=
    pairFlatIdx_eq_iff q.1.1.2 q.1.2.2 p.1.1.2 p.1.2.2
  rw [h1, min_eq_left (Nat.le_of_lt q.2), min_eq_left (Nat.le_of_lt p.2),
    max_eq_right (Nat.le_of_lt q.2), max_eq_right (Nat.le_of_lt p.2)]
  constructor
  · rintro ⟨ha, hb⟩
    exact Subtype.ext (Prod.ext (Fin.ext ha) (Fin.ext hb))
  · intro h
    subst h
    exact ⟨rfl, rfl⟩

private lemma stepListH_matches (n w : ℕ) (st : List ℕ × List ℕ)
    (s : FactorizedOnticState w (Fin (M.k₁ n)) (Fin (M.k₂ n))) (t : ℕ) (r : List Bool)
    (h1 : st.1.length = w)
    (hloc : ∀ i : Fin w, st.1.getD i.1 0 = (s.localState i).1)
    (hpair : ∀ p : {p : Fin w × Fin w // p.1 < p.2},
      st.2.getD (pairFlatIdx w p.1.1.1 p.1.2.1) 0 = (s.pairState p).1) :
    let st' := M.stepListH n w st t [] r
    let s' := M.stepCode n w s ((true, t, []), r)
    (∀ i : Fin w, st'.1.getD i.1 0 = (s'.localState i).1) ∧
    (∀ p : {p : Fin w × Fin w // p.1 < p.2},
      st'.2.getD (pairFlatIdx w p.1.1.1 p.1.2.1) 0 = (s'.pairState p).1) := by
  dsimp only
  unfold stepListH stepCode approxFactorizedStepCode
  by_cases ht : t < w
  · simp only [List.length_nil, beq_self_eq_true, Bool.true_and, ht, decide_true, ↓reduceIte,
      ↓reduceDIte]
    refine ⟨fun i => ?_, hpair⟩
    rw [listSetB_getD _ _ _ _ _ (by omega)]
    by_cases hit : i.1 = t
    · have hi : i = ⟨t, ht⟩ := Fin.ext hit
      subst hi
      rw [ite_eq_left rfl, Function.update_self, hloc ⟨t, ht⟩]
    · have hi : i ≠ ⟨t, ht⟩ := fun h => hit (congrArg Fin.val h)
      rw [ite_eq_right hit, Function.update_of_ne hi, hloc i]
  · simp only [List.length_nil, beq_self_eq_true, Bool.true_and, ht, decide_false,
      Bool.false_eq_true, ↓reduceIte, ↓reduceDIte]
    exact ⟨hloc, hpair⟩

private lemma stepListNot_matches (n w : ℕ) (st : List ℕ × List ℕ)
    (s : FactorizedOnticState w (Fin (M.k₁ n)) (Fin (M.k₂ n))) (t : ℕ) (r : List Bool)
    (h1 : st.1.length = w)
    (hloc : ∀ i : Fin w, st.1.getD i.1 0 = (s.localState i).1)
    (hpair : ∀ p : {p : Fin w × Fin w // p.1 < p.2},
      st.2.getD (pairFlatIdx w p.1.1.1 p.1.2.1) 0 = (s.pairState p).1) :
    let st' := M.stepListNot n w st t r
    let s' := M.stepCode n w s ((false, t, []), r)
    (∀ i : Fin w, st'.1.getD i.1 0 = (s'.localState i).1) ∧
    (∀ p : {p : Fin w × Fin w // p.1 < p.2},
      st'.2.getD (pairFlatIdx w p.1.1.1 p.1.2.1) 0 = (s'.pairState p).1) := by
  dsimp only
  unfold stepListNot stepCode approxFactorizedStepCode
  by_cases ht : t < w
  · simp only [ht, decide_true, ↓reduceIte, ↓reduceDIte]
    refine ⟨fun i => ?_, hpair⟩
    rw [listSetB_getD _ _ _ _ _ (by omega)]
    by_cases hit : i.1 = t
    · have hi : i = ⟨t, ht⟩ := Fin.ext hit
      subst hi
      rw [ite_eq_left rfl, Function.update_self, hloc ⟨t, ht⟩]
    · have hi : i ≠ ⟨t, ht⟩ := fun h => hit (congrArg Fin.val h)
      rw [ite_eq_right hit, Function.update_of_ne hi, hloc i]
  · simp only [ht, decide_false, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte]
    exact ⟨hloc, hpair⟩

private lemma stepListCnot_matches (n w : ℕ) (st : List ℕ × List ℕ)
    (s : FactorizedOnticState w (Fin (M.k₁ n)) (Fin (M.k₂ n))) (t c₁ : ℕ) (r : List Bool)
    (h1 : st.1.length = w) (h3 : st.2.length = w * w)
    (hloc : ∀ i : Fin w, st.1.getD i.1 0 = (s.localState i).1)
    (hpair : ∀ p : {p : Fin w × Fin w // p.1 < p.2},
      st.2.getD (pairFlatIdx w p.1.1.1 p.1.2.1) 0 = (s.pairState p).1) :
    let st' := M.stepListCnot n w st t [c₁] r
    let s' := M.stepCode n w s ((false, t, [c₁]), r)
    (∀ i : Fin w, st'.1.getD i.1 0 = (s'.localState i).1) ∧
    (∀ p : {p : Fin w × Fin w // p.1 < p.2},
      st'.2.getD (pairFlatIdx w p.1.1.1 p.1.2.1) 0 = (s'.pairState p).1) := by
  dsimp only
  unfold stepListCnot stepCode approxFactorizedStepCode
  by_cases hcond : c₁ < w ∧ t < w ∧ c₁ ≠ t
  · rcases hcond with ⟨hc, ht, hne⟩
    have hbool : (decide (c₁ < w) && decide (t < w) && !(c₁ == t)) = true := by
      simp [hc, ht, hne]
    simp only [List.getD_cons_zero]
    rw [ite_eq_left hbool, dite_eq_left ⟨hc, ht, hne⟩]
    dsimp only
    let ic : Fin w := ⟨c₁, hc⟩
    let it : Fin w := ⟨t, ht⟩
    let hct : ic ≠ it := by simp [ic, it, Fin.ext_iff, hne]
    let p := orderedPair ic it hct
    have hpidx : pairFlatIdx w c₁ t = pairFlatIdx w p.1.1.1 p.1.2.1 :=
      (orderedPair_flatIdx ic it hct).symm
    have harg : (st.1.getD c₁ 0, st.1.getD t 0, st.2.getD (pairFlatIdx w c₁ t) 0) =
        ((s.localState ic).1, (s.localState it).1, (s.pairState p).1) := by
      rw [hloc ic, hloc it, hpidx, hpair p]
    rw [harg]
    refine ⟨fun i => ?_, fun q => ?_⟩
    · rw [listSetB_getD _ _ _ _ _ (by rw [listSetB_length, h1]; exact ht)]
      by_cases hit : i.1 = t
      · have hi : i = it := Fin.ext hit
        subst hi
        rw [ite_eq_left rfl, Function.update_self]
      · have hi : i ≠ it := fun h => hit (congrArg Fin.val h)
        rw [ite_eq_right hit, Function.update_of_ne hi, listSetB_getD _ _ _ _ _ (by omega)]
        by_cases hic : i.1 = c₁
        · have hi' : i = ic := Fin.ext hic
          subst hi'
          rw [ite_eq_left rfl, Function.update_self]
        · have hi' : i ≠ ic := fun h => hic (congrArg Fin.val h)
          rw [ite_eq_right hic, Function.update_of_ne hi', hloc i]
    · rw [listSetB_getD _ _ _ _ _ (by rw [h3]; exact pairFlatIdx_lt hc ht)]
      by_cases hqp : q = p
      · subst hqp
        rw [ite_eq_left hpidx.symm, Function.update_self]
      · have hne' : pairFlatIdx w q.1.1.1 q.1.2.1 ≠ pairFlatIdx w c₁ t := by
          rw [hpidx]; exact mt (pairFlatIdx_sub_iff q p).mp hqp
        rw [ite_eq_right hne', Function.update_of_ne hqp, hpair q]
  · have hbool : (decide (c₁ < w) && decide (t < w) && !(c₁ == t)) = false := by
      by_contra htr
      have htr' := Bool.eq_true_of_not_eq_false htr
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
        beq_eq_false_iff_ne] at htr'
      exact hcond ⟨htr'.1.1, htr'.1.2, htr'.2⟩
    simp only [List.getD_cons_zero]
    rw [ite_eq_right (by simp [hbool]), dite_eq_right hcond]
    exact ⟨hloc, hpair⟩

private lemma eq_orderedPair_iff {w : ℕ} (q : {p : Fin w × Fin w // p.1 < p.2})
    {a b : ℕ} (ha : a < w) (hb : b < w) (hab : (⟨a, ha⟩ : Fin w) ≠ ⟨b, hb⟩) :
    (q = orderedPair ⟨a, ha⟩ ⟨b, hb⟩ hab) ↔
      pairFlatIdx w q.1.1.1 q.1.2.1 = pairFlatIdx w a b := by
  rw [← pairFlatIdx_sub_iff q (orderedPair ⟨a, ha⟩ ⟨b, hb⟩ hab),
    orderedPair_flatIdx ⟨a, ha⟩ ⟨b, hb⟩ hab]

private lemma stepListToffoli_matches (n w : ℕ) (st : List ℕ × List ℕ)
    (s : FactorizedOnticState w (Fin (M.k₁ n)) (Fin (M.k₂ n))) (t c₁ c₂ : ℕ) (r : List Bool)
    (h1 : st.1.length = w) (h3 : st.2.length = w * w)
    (hloc : ∀ i : Fin w, st.1.getD i.1 0 = (s.localState i).1)
    (hpair : ∀ p : {p : Fin w × Fin w // p.1 < p.2},
      st.2.getD (pairFlatIdx w p.1.1.1 p.1.2.1) 0 = (s.pairState p).1) :
    let st' := M.stepListToffoli n w st t [c₁, c₂] r
    let s' := M.stepCode n w s ((false, t, [c₁, c₂]), r)
    (∀ i : Fin w, st'.1.getD i.1 0 = (s'.localState i).1) ∧
    (∀ p : {p : Fin w × Fin w // p.1 < p.2},
      st'.2.getD (pairFlatIdx w p.1.1.1 p.1.2.1) 0 = (s'.pairState p).1) := by
  dsimp only
  unfold stepListToffoli toffoliCond stepCode approxFactorizedStepCode
  simp only [List.getD_cons_zero, List.getD_cons_succ]
  by_cases hcond : c₁ < w ∧ c₂ < w ∧ t < w ∧ c₁ ≠ c₂ ∧ c₁ ≠ t ∧ c₂ ≠ t
  · rcases hcond with ⟨h1w, h2w, htw, h12, h1t, h2t⟩
    have hbool : (decide (c₁ < w) && decide (c₂ < w) && decide (t < w) &&
        !(c₁ == c₂) && !(c₁ == t) && !(c₂ == t)) = true := by
      simp [h1w, h2w, htw, h12, h1t, h2t]
    rw [ite_eq_left hbool, dite_eq_left ⟨h1w, h2w, htw, h12, h1t, h2t⟩]
    dsimp only
    let i1 : Fin w := ⟨c₁, h1w⟩
    let i2 : Fin w := ⟨c₂, h2w⟩
    let it : Fin w := ⟨t, htw⟩
    let p12 := orderedPair i1 i2 (by simp [i1, i2, Fin.ext_iff, h12])
    let p1t := orderedPair i1 it (by simp [i1, it, Fin.ext_iff, h1t])
    let p2t := orderedPair i2 it (by simp [i2, it, Fin.ext_iff, h2t])
    have hp12 : pairFlatIdx w c₁ c₂ = pairFlatIdx w p12.1.1.1 p12.1.2.1 :=
      (orderedPair_flatIdx i1 i2 _).symm
    have hp1t : pairFlatIdx w c₁ t = pairFlatIdx w p1t.1.1.1 p1t.1.2.1 :=
      (orderedPair_flatIdx i1 it _).symm
    have hp2t : pairFlatIdx w c₂ t = pairFlatIdx w p2t.1.1.1 p2t.1.2.1 :=
      (orderedPair_flatIdx i2 it _).symm
    have harg : ((st.1.getD c₁ 0, st.1.getD c₂ 0, st.1.getD t 0),
          (st.2.getD (pairFlatIdx w c₁ c₂) 0, st.2.getD (pairFlatIdx w c₁ t) 0,
            st.2.getD (pairFlatIdx w c₂ t) 0)) =
        (((s.localState i1).1, (s.localState i2).1, (s.localState it).1),
          ((s.pairState p12).1, (s.pairState p1t).1, (s.pairState p2t).1)) := by
      rw [hloc i1, hloc i2, hloc it, hp12, hp1t, hp2t, hpair p12, hpair p1t, hpair p2t]
    rw [harg]
    refine ⟨fun i => ?_, fun q => ?_⟩
    · rw [listSetB_getD _ _ _ _ _ (by rw [listSetB_length, listSetB_length, h1]; exact htw),
        listSetB_getD _ _ _ _ _ (by rw [listSetB_length, h1]; exact h2w),
        listSetB_getD _ _ _ _ _ (by rw [h1]; exact h1w)]
      simp only [Function.update_apply, Fin.ext_iff]
      by_cases hit : i.1 = t
      · simp only [hit, ↓reduceIte]; rfl
      · simp only [hit, ↓reduceIte]
        by_cases hi2 : i.1 = c₂
        · simp only [hi2, ↓reduceIte]; rfl
        · simp only [hi2, ↓reduceIte]
          by_cases hi1 : i.1 = c₁
          · simp only [hi1, ↓reduceIte]; rfl
          · simp only [hi1, ↓reduceIte, hloc i]
    · rw [listSetB_getD _ _ _ _ _
          (by rw [listSetB_length, listSetB_length, h3]; exact pairFlatIdx_lt h2w htw),
        listSetB_getD _ _ _ _ _ (by rw [listSetB_length, h3]; exact pairFlatIdx_lt h1w htw),
        listSetB_getD _ _ _ _ _ (by rw [h3]; exact pairFlatIdx_lt h1w h2w)]
      simp only [Function.update_apply, eq_orderedPair_iff]
      by_cases h2t' : pairFlatIdx w q.1.1.1 q.1.2.1 = pairFlatIdx w c₂ t
      · simp only [h2t', ↓reduceIte]; rfl
      · simp only [h2t', ↓reduceIte]
        by_cases h1t' : pairFlatIdx w q.1.1.1 q.1.2.1 = pairFlatIdx w c₁ t
        · simp only [h1t', ↓reduceIte]; rfl
        · simp only [h1t', ↓reduceIte]
          by_cases h12' : pairFlatIdx w q.1.1.1 q.1.2.1 = pairFlatIdx w c₁ c₂
          · simp only [h12', ↓reduceIte]; rfl
          · simp only [h12', ↓reduceIte, hpair q]
  · have hbool : (decide (c₁ < w) && decide (c₂ < w) && decide (t < w) &&
        !(c₁ == c₂) && !(c₁ == t) && !(c₂ == t)) = false := by
      by_contra htr
      have htr' := Bool.eq_true_of_not_eq_false htr
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
        beq_eq_false_iff_ne] at htr'
      exact hcond ⟨htr'.1.1.1.1.1, htr'.1.1.1.1.2, htr'.1.1.1.2, htr'.1.1.2, htr'.1.2, htr'.2⟩
    rw [ite_eq_right (by simp [hbool]), dite_eq_right hcond]
    exact ⟨hloc, hpair⟩

private lemma stepList_matches (n w : ℕ) (st : List ℕ × List ℕ)
    (s : FactorizedOnticState w (Fin (M.k₁ n)) (Fin (M.k₂ n))) (g : GateCode) (r : List Bool)
    (hm : M.StateMatches n w st s) :
    M.StateMatches n w (M.stepList n w st g r) (M.stepCode n w s (g, r)) := by
  rcases hm with ⟨h1, h2, h3, h4, hloc, hpair⟩
  have hb := M.stepList_preserves_bounds n w st g r h1 h2 h3 h4
  refine ⟨hb.1, hb.2.1, hb.2.2.1, hb.2.2.2, ?_⟩
  rcases g with ⟨flag, t, cs⟩
  cases flag
  · cases cs with
    | nil =>
      simpa only [stepList, Bool.false_eq_true, ↓reduceIte, List.length_nil, beq_self_eq_true]
        using M.stepListNot_matches n w st s t r h1 hloc hpair
    | cons c₁ cs' =>
      cases cs' with
      | nil =>
        have hlen0 : (([c₁] : List ℕ).length == 0) = false := rfl
        have hlen1 : (([c₁] : List ℕ).length == 1) = true := rfl
        simpa only [stepList, Bool.false_eq_true, ↓reduceIte, hlen0, hlen1]
          using M.stepListCnot_matches n w st s t c₁ r h1 h3 hloc hpair
      | cons c₂ cs'' =>
        cases cs'' with
        | nil =>
          have hlen0 : (([c₁, c₂] : List ℕ).length == 0) = false := rfl
          have hlen1 : (([c₁, c₂] : List ℕ).length == 1) = false := rfl
          have hlen2 : (([c₁, c₂] : List ℕ).length == 2) = true := rfl
          simpa only [stepList, Bool.false_eq_true, ↓reduceIte, hlen0, hlen1, hlen2]
            using M.stepListToffoli_matches n w st s t c₁ c₂ r h1 h3 hloc hpair
        | cons c₃ rest =>
          have hne0 : (rest.length + 1 + 1 + 1 == 0) = false := by simp
          have hne1 : (rest.length + 1 + 1 + 1 == 1) = false := by simp
          have hne2 : (rest.length + 1 + 1 + 1 == 2) = false := by simp
          simp only [stepList, stepCode, approxFactorizedStepCode, Bool.false_eq_true, ↓reduceIte,
            List.length_cons, hne0, hne1, hne2]
          exact ⟨hloc, hpair⟩
  · cases cs with
    | nil =>
      simpa only [stepList, ↓reduceIte] using M.stepListH_matches n w st s t r h1 hloc hpair
    | cons c₁ rest =>
      have hne0 : (rest.length + 1 == 0) = false := by simp
      simp only [stepList, stepListH, stepCode, approxFactorizedStepCode, ↓reduceIte,
        List.length_cons, hne0, Bool.false_and, Bool.false_eq_true]
      exact ⟨hloc, hpair⟩

lemma simWord_depends_on_prefix (x bits₁ bits₂ : List Bool)
    (h : ∀ j < M.totalBits x.length, bits₁.getD j false = bits₂.getD j false) :
    M.simWord x bits₁ = M.simWord x bits₂ := by
  have hrow_eq : ∀ width row off : ℕ, off + (row + 1) * width ≤ M.totalBits x.length →
      BitString.listRow width row (bits₁.drop off) =
        BitString.listRow width row (bits₂.drop off) := fun width row off hbound => by
    refine List.ext_getElem (by simp) fun k hk₁ hk₂ => ?_
    simp only [BitString.length_listRow] at hk₁
    rw [BitString.getElem_listRow hk₁, BitString.getElem_listRow hk₁]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]
    have hlt : off + (row * width + k) < M.totalBits x.length := by
      have hmul : (row + 1) * width = row * width + width := Nat.succ_mul row width
      omega
    have hEq := h (off + (row * width + k)) hlt
    simpa [List.getD_eq_getElem?_getD] using hEq
  unfold simWord
  dsimp only
  have hloc :
      (List.range (F.width x.length)).map (fun i =>
        M.initSample x.length (x.getD i false) (BitString.listRow (M.initBits x.length) i bits₁)) =
      (List.range (F.width x.length)).map (fun i =>
        M.initSample x.length (x.getD i false)
          (BitString.listRow (M.initBits x.length) i bits₂)) := by
    refine List.map_congr_left fun i hi => ?_
    rw [List.mem_range] at hi
    have hbound : 0 + (i + 1) * M.initBits x.length ≤ M.totalBits x.length := by
      have hle : (i + 1) * M.initBits x.length ≤ F.width x.length * M.initBits x.length :=
        Nat.mul_le_mul_right _ hi
      unfold totalBits
      omega
    have hr := hrow_eq (M.initBits x.length) i 0 hbound
    simpa using congrArg (M.initSample x.length (x.getD i false)) hr
  have hfold_gen : ∀ (l : List (GateCode × ℕ)) (st : List ℕ × List ℕ),
      (∀ gr ∈ l, gr.2 < (F.gates x.length).length) →
      l.foldl (fun st' gr =>
        M.stepList x.length (F.width x.length) st' gr.1
          (BitString.listRow (M.transBits x.length) gr.2
            (bits₁.drop (F.width x.length * M.initBits x.length)))) st =
      l.foldl (fun st' gr =>
        M.stepList x.length (F.width x.length) st' gr.1
          (BitString.listRow (M.transBits x.length) gr.2
            (bits₂.drop (F.width x.length * M.initBits x.length)))) st := by
    intro l
    induction l with
    | nil => intro _ _; rfl
    | cons gr rest ih =>
      intro st hl
      simp only [List.foldl_cons]
      have hidx : gr.2 < (F.gates x.length).length := hl gr (by simp)
      have hbound : F.width x.length * M.initBits x.length + (gr.2 + 1) * M.transBits x.length ≤
          M.totalBits x.length := by
        have hle : (gr.2 + 1) * M.transBits x.length ≤
            (F.gates x.length).length * M.transBits x.length :=
          Nat.mul_le_mul_right _ hidx
        unfold totalBits
        omega
      have hgr := hrow_eq (M.transBits x.length) gr.2
        (F.width x.length * M.initBits x.length) hbound
      rw [hgr]
      exact ih _ fun y hy => hl y (by simp [hy])
  have hfold :
      (F.gates x.length).zipIdx.foldl (fun st gr =>
        M.stepList x.length (F.width x.length) st gr.1
          (BitString.listRow (M.transBits x.length) gr.2
            (bits₁.drop (F.width x.length * M.initBits x.length))))
        ((List.range (F.width x.length)).map (fun i =>
          M.initSample x.length (x.getD i false) (BitString.listRow (M.initBits x.length) i bits₁)),
          List.replicate (F.width x.length * F.width x.length) 0) =
      (F.gates x.length).zipIdx.foldl (fun st gr =>
        M.stepList x.length (F.width x.length) st gr.1
          (BitString.listRow (M.transBits x.length) gr.2
            (bits₂.drop (F.width x.length * M.initBits x.length))))
        ((List.range (F.width x.length)).map (fun i =>
          M.initSample x.length (x.getD i false) (BitString.listRow (M.initBits x.length) i bits₂)),
          List.replicate (F.width x.length * F.width x.length) 0) := by
    rw [hloc]
    exact hfold_gen (F.gates x.length).zipIdx _ fun gr hgr => by
      have := (mem_zipIdx_lt _ 0 gr hgr).2
      omega
  have hread :
      BitString.listRow (M.readoutBits x.length) 0
        (bits₁.drop (F.width x.length * M.initBits x.length +
          (F.gates x.length).length * M.transBits x.length)) =
      BitString.listRow (M.readoutBits x.length) 0
        (bits₂.drop (F.width x.length * M.initBits x.length +
          (F.gates x.length).length * M.transBits x.length)) := by
    refine hrow_eq (M.readoutBits x.length) 0 _ ?_
    unfold totalBits
    omega
  rw [hfold, hread]

/-! ### Polynomial-Time Certificate for `ApproxDiscretizedFactorizedModel.simWord` -/

private abbrev PolyStepInput := ((ℕ × ℕ × List Bool) × (List ℕ × List ℕ)) × (GateCode × ℕ)

private def encPolyStepIn : PolyStepInput ↪ List Bool :=
  encPair (encPair (encPair encUnary (encPair encUnary encBits))
    (encPair (encList encNat) (encList encNat)))
    (encPair encGateCode encUnary)

private lemma polyStepN : ComputableInPolyTime (fun p : PolyStepInput => p.1.1.1)
    encPolyStepIn encUnary :=
  (ComputableInPolyTime.fst encUnary _).comp
    ((ComputableInPolyTime.fst _ (encPair (encList encNat) (encList encNat))).comp
      (ComputableInPolyTime.fst _ _))

private lemma polyStepW : ComputableInPolyTime (fun p : PolyStepInput => p.1.1.2.1)
    encPolyStepIn encUnary :=
  (ComputableInPolyTime.fst encUnary encBits).comp
    ((ComputableInPolyTime.snd encUnary _).comp
      ((ComputableInPolyTime.fst _ (encPair (encList encNat) (encList encNat))).comp
        (ComputableInPolyTime.fst _ _)))

private lemma polyStepTS : ComputableInPolyTime (fun p : PolyStepInput => p.1.1.2.2)
    encPolyStepIn encBits :=
  (ComputableInPolyTime.snd encUnary encBits).comp
    ((ComputableInPolyTime.snd encUnary _).comp
      ((ComputableInPolyTime.fst _ (encPair (encList encNat) (encList encNat))).comp
        (ComputableInPolyTime.fst _ _)))

private lemma polyStepSt : ComputableInPolyTime (fun p : PolyStepInput => p.1.2)
    encPolyStepIn (encPair (encList encNat) (encList encNat)) :=
  (ComputableInPolyTime.snd _ (encPair (encList encNat) (encList encNat))).comp
    (ComputableInPolyTime.fst _ _)

private lemma polyStepLoc : ComputableInPolyTime (fun p : PolyStepInput => p.1.2.1)
    encPolyStepIn (encList encNat) :=
  (ComputableInPolyTime.fst (encList encNat) (encList encNat)).comp polyStepSt

private lemma polyStepPair : ComputableInPolyTime (fun p : PolyStepInput => p.1.2.2)
    encPolyStepIn (encList encNat) :=
  (ComputableInPolyTime.snd (encList encNat) (encList encNat)).comp polyStepSt

private lemma polyStepG : ComputableInPolyTime (fun p : PolyStepInput => p.2.1)
    encPolyStepIn encGateCode :=
  (ComputableInPolyTime.fst encGateCode encUnary).comp (ComputableInPolyTime.snd _ _)

private lemma polyStepIdx : ComputableInPolyTime (fun p : PolyStepInput => p.2.2)
    encPolyStepIn encUnary :=
  (ComputableInPolyTime.snd encGateCode encUnary).comp (ComputableInPolyTime.snd _ _)

private lemma polyStepT : ComputableInPolyTime (fun p : PolyStepInput => p.2.1.2.1)
    encPolyStepIn encUnary :=
  (ComputableInPolyTime.fst encUnary (encList encUnary)).comp
    ((ComputableInPolyTime.snd encBool _).comp polyStepG)

private lemma polyStepCs : ComputableInPolyTime (fun p : PolyStepInput => p.2.1.2.2)
    encPolyStepIn (encList encUnary) :=
  (ComputableInPolyTime.snd encUnary (encList encUnary)).comp
    ((ComputableInPolyTime.snd encBool _).comp polyStepG)

private lemma computableInPolyTime_stepListH :
    ComputableInPolyTime
      (fun p : PolyStepInput =>
        M.stepListH p.1.1.1 p.1.1.2.1 p.1.2 p.2.1.2.1 p.2.1.2.2
          (BitString.listRow (M.transBits p.1.1.1) p.2.2 p.1.1.2.2))
      encPolyStepIn (encPair (encList encNat) (encList encNat)) := by
  unfold stepListH
  have hr := ComputableInPolyTime.bitsRowWithInput (M.poly_transBits.comp polyStepN)
    polyStepIdx polyStepTS
  have hlen := (ComputableInPolyTime.length_list encUnary).comp polyStepCs
  have hcond := ComputableInPolyTime.bool_and.comp
    ((ComputableInPolyTime.unary_beq hlen (ComputableInPolyTime.const 0)).prod
      (ComputableInPolyTime.unary_lt.comp (polyStepT.prod polyStepW)))
  have hcur := ComputableInPolyTime.listGetDWithInput polyStepLoc polyStepT 0
  have hnew := M.poly_updateH.comp ((polyStepN.prod hcur).prod hr)
  have hloc' := computableInPolyTime_listSetB polyStepLoc polyStepT hnew
  exact ComputableInPolyTime.ite' hcond (hloc'.prod polyStepPair) polyStepSt

private lemma computableInPolyTime_stepListNot :
    ComputableInPolyTime
      (fun p : PolyStepInput =>
        M.stepListNot p.1.1.1 p.1.1.2.1 p.1.2 p.2.1.2.1
          (BitString.listRow (M.transBits p.1.1.1) p.2.2 p.1.1.2.2))
      encPolyStepIn (encPair (encList encNat) (encList encNat)) := by
  unfold stepListNot
  have hr := ComputableInPolyTime.bitsRowWithInput (M.poly_transBits.comp polyStepN)
    polyStepIdx polyStepTS
  have hcond := ComputableInPolyTime.unary_lt.comp (polyStepT.prod polyStepW)
  have hcur := ComputableInPolyTime.listGetDWithInput polyStepLoc polyStepT 0
  have hnew := M.poly_updateNot.comp ((polyStepN.prod hcur).prod hr)
  have hloc' := computableInPolyTime_listSetB polyStepLoc polyStepT hnew
  exact ComputableInPolyTime.ite' hcond (hloc'.prod polyStepPair) polyStepSt

private lemma computableInPolyTime_stepListCnot :
    ComputableInPolyTime
      (fun p : PolyStepInput =>
        M.stepListCnot p.1.1.1 p.1.1.2.1 p.1.2 p.2.1.2.1 p.2.1.2.2
          (BitString.listRow (M.transBits p.1.1.1) p.2.2 p.1.1.2.2))
      encPolyStepIn (encPair (encList encNat) (encList encNat)) := by
  unfold stepListCnot
  have hc0 := ComputableInPolyTime.listGetDWithInput polyStepCs (ComputableInPolyTime.const 0) 0
  have hr := ComputableInPolyTime.bitsRowWithInput (M.poly_transBits.comp polyStepN)
    polyStepIdx polyStepTS
  have hcond := ComputableInPolyTime.bool_and.comp
    ((ComputableInPolyTime.bool_and.comp
      ((ComputableInPolyTime.unary_lt.comp (hc0.prod polyStepW)).prod
        (ComputableInPolyTime.unary_lt.comp (polyStepT.prod polyStepW)))).prod
      (ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.unary_beq hc0 polyStepT)))
  have hpidx := computableInPolyTime_pairFlatIdx polyStepW hc0 polyStepT
  have hvc := ComputableInPolyTime.listGetDWithInput polyStepLoc hc0 0
  have hvt := ComputableInPolyTime.listGetDWithInput polyStepLoc polyStepT 0
  have hvp := ComputableInPolyTime.listGetDWithInput polyStepPair hpidx 0
  have hout := M.poly_updateCnot.comp ((polyStepN.prod (hvc.prod (hvt.prod hvp))).prod hr)
  have ho1 := (ComputableInPolyTime.fst encNat _).comp hout
  have ho2 := (ComputableInPolyTime.fst encNat encNat).comp
    ((ComputableInPolyTime.snd encNat _).comp hout)
  have ho3 := (ComputableInPolyTime.snd encNat encNat).comp
    ((ComputableInPolyTime.snd encNat _).comp hout)
  have hloc' := computableInPolyTime_listSetB
    (computableInPolyTime_listSetB polyStepLoc hc0 ho1) polyStepT ho2
  have hpair' := computableInPolyTime_listSetB polyStepPair hpidx ho3
  exact ComputableInPolyTime.ite' hcond (hloc'.prod hpair') polyStepSt

private lemma computableInPolyTime_stepListToffoli :
    ComputableInPolyTime
      (fun p : PolyStepInput =>
        M.stepListToffoli p.1.1.1 p.1.1.2.1 p.1.2 p.2.1.2.1 p.2.1.2.2
          (BitString.listRow (M.transBits p.1.1.1) p.2.2 p.1.1.2.2))
      encPolyStepIn (encPair (encList encNat) (encList encNat)) := by
  unfold stepListToffoli
  have hc0 := ComputableInPolyTime.listGetDWithInput polyStepCs (ComputableInPolyTime.const 0) 0
  have hc1 := ComputableInPolyTime.listGetDWithInput polyStepCs (ComputableInPolyTime.const 1) 0
  have hr := ComputableInPolyTime.bitsRowWithInput (M.poly_transBits.comp polyStepN)
    polyStepIdx polyStepTS
  have hlt1 := ComputableInPolyTime.unary_lt.comp (hc0.prod polyStepW)
  have hlt2 := ComputableInPolyTime.unary_lt.comp (hc1.prod polyStepW)
  have hltt := ComputableInPolyTime.unary_lt.comp (polyStepT.prod polyStepW)
  have hne12 := ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.unary_beq hc0 hc1)
  have hne1t := ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.unary_beq hc0 polyStepT)
  have hne2t := ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.unary_beq hc1 polyStepT)
  have hcond : ComputableInPolyTime (fun p : PolyStepInput =>
      toffoliCond p.1.1.2.1 p.2.1.2.1 p.2.1.2.2) encPolyStepIn encBool := by
    unfold toffoliCond
    exact ComputableInPolyTime.bool_and.comp
      ((ComputableInPolyTime.bool_and.comp
        ((ComputableInPolyTime.bool_and.comp
          ((ComputableInPolyTime.bool_and.comp
            ((ComputableInPolyTime.bool_and.comp (hlt1.prod hlt2)).prod hltt)).prod hne12)).prod
          hne1t)).prod hne2t)
  have hp12 := computableInPolyTime_pairFlatIdx polyStepW hc0 hc1
  have hp1t := computableInPolyTime_pairFlatIdx polyStepW hc0 polyStepT
  have hp2t := computableInPolyTime_pairFlatIdx polyStepW hc1 polyStepT
  have hv1 := ComputableInPolyTime.listGetDWithInput polyStepLoc hc0 0
  have hv2 := ComputableInPolyTime.listGetDWithInput polyStepLoc hc1 0
  have hvt := ComputableInPolyTime.listGetDWithInput polyStepLoc polyStepT 0
  have hvp12 := ComputableInPolyTime.listGetDWithInput polyStepPair hp12 0
  have hvp1t := ComputableInPolyTime.listGetDWithInput polyStepPair hp1t 0
  have hvp2t := ComputableInPolyTime.listGetDWithInput polyStepPair hp2t 0
  have hout := M.poly_updateToffoli.comp
    ((polyStepN.prod ((hv1.prod (hv2.prod hvt)).prod (hvp12.prod (hvp1t.prod hvp2t)))).prod hr)
  have ho1 := (ComputableInPolyTime.fst _ _).comp hout
  have ho2 := (ComputableInPolyTime.snd _ _).comp hout
  have hv1' := (ComputableInPolyTime.fst encNat _).comp ho1
  have hv2' := (ComputableInPolyTime.fst encNat encNat).comp
    ((ComputableInPolyTime.snd encNat _).comp ho1)
  have hvt' := (ComputableInPolyTime.snd encNat encNat).comp
    ((ComputableInPolyTime.snd encNat _).comp ho1)
  have hp12' := (ComputableInPolyTime.fst encNat _).comp ho2
  have hp1t' := (ComputableInPolyTime.fst encNat encNat).comp
    ((ComputableInPolyTime.snd encNat _).comp ho2)
  have hp2t' := (ComputableInPolyTime.snd encNat encNat).comp
    ((ComputableInPolyTime.snd encNat _).comp ho2)
  have hloc' := computableInPolyTime_listSetB
    (computableInPolyTime_listSetB (computableInPolyTime_listSetB polyStepLoc hc0 hv1') hc1 hv2')
    polyStepT hvt'
  have hpair' := computableInPolyTime_listSetB
    (computableInPolyTime_listSetB (computableInPolyTime_listSetB polyStepPair hp12 hp12')
      hp1t hp1t')
    hp2t hp2t'
  exact ComputableInPolyTime.ite' hcond (hloc'.prod hpair') polyStepSt

private lemma computableInPolyTime_stepList :
    ComputableInPolyTime
      (fun p : PolyStepInput =>
        M.stepList p.1.1.1 p.1.1.2.1 p.1.2 p.2.1
          (BitString.listRow (M.transBits p.1.1.1) p.2.2 p.1.1.2.2))
      encPolyStepIn (encPair (encList encNat) (encList encNat)) := by
  unfold stepList
  have hflag := (ComputableInPolyTime.fst encBool _).comp polyStepG
  have hlen := (ComputableInPolyTime.length_list encUnary).comp polyStepCs
  have h0 := ComputableInPolyTime.unary_beq hlen (ComputableInPolyTime.const 0)
  have h1 := ComputableInPolyTime.unary_beq hlen (ComputableInPolyTime.const 1)
  have h2 := ComputableInPolyTime.unary_beq hlen (ComputableInPolyTime.const 2)
  exact ComputableInPolyTime.ite' hflag M.computableInPolyTime_stepListH
    (ComputableInPolyTime.ite' h0 M.computableInPolyTime_stepListNot
      (ComputableInPolyTime.ite' h1 M.computableInPolyTime_stepListCnot
        (ComputableInPolyTime.ite' h2 M.computableInPolyTime_stepListToffoli polyStepSt)))

lemma computableInPolyTime_simWord :
    ComputableInPolyTime (fun p : List Bool × List Bool => M.simWord p.1 p.2)
      (encPair encBits encBits) encBool := by
  unfold simWord
  let encIn := encPair encBits encBits
  let encP := encPair encUnary (encPair encUnary encBits)
  let encSt := encPair (encList encNat) (encList encNat)
  let encA := encPair encGateCode encUnary
  have hx := ComputableInPolyTime.fst encBits encBits
  have hbits := ComputableInPolyTime.snd encBits encBits
  have hn := ComputableInPolyTime.length_bits.comp hx
  have hw := F.computableInPolyTime_width.comp hn
  have hgates := F.computableInPolyTime_gates.comp hn
  have hinitB := M.poly_initBits.comp hn
  have htransB := M.poly_transBits.comp hn
  have hreadB := M.poly_readoutBits.comp hn
  have hsb1 := M.poly_stateBits₁.comp hn
  have hsb2 := M.poly_stateBits₂.comp hn
  have hloc0 : ComputableInPolyTime (fun p : List Bool × List Bool =>
      (List.range (F.width p.1.length)).map fun i =>
        M.initSample p.1.length (p.1.getD i false)
          (BitString.listRow (M.initBits p.1.length) i p.2))
      encIn (encList encNat) := by
    have hrange := ComputableInPolyTime.range.comp hw
    have hq1 := hx.comp (ComputableInPolyTime.fst encIn encUnary)
    have hq2 := hbits.comp (ComputableInPolyTime.fst encIn encUnary)
    have hqn := hn.comp (ComputableInPolyTime.fst encIn encUnary)
    have hqb := hinitB.comp (ComputableInPolyTime.fst encIn encUnary)
    have hi := ComputableInPolyTime.snd encIn encUnary
    have hbit := ComputableInPolyTime.bitsGetDWithInput hq1 hi false
    have hrow := ComputableInPolyTime.bitsRowWithInput hqb hi hq2
    exact ComputableInPolyTime.mapWith
      (M.poly_initSample.comp ((hqn.prod hbit).prod hrow)) ComputableInPolyTime.id' hrange
  have hpair0 : ComputableInPolyTime (fun p : List Bool × List Bool =>
      List.replicate (F.width p.1.length * F.width p.1.length) 0) encIn (encList encNat) :=
    ComputableInPolyTime.replicate (ComputableInPolyTime.unary_mul' hw hw)
      (ComputableInPolyTime.const (encOut := encNat) 0)
  have hpar : ComputableInPolyTime (fun p : List Bool × List Bool =>
      (p.1.length, F.width p.1.length, p.2.drop (F.width p.1.length * M.initBits p.1.length)))
      encIn encP :=
    hn.prod (hw.prod (ComputableInPolyTime.bitsDropWithInput hbits
      (ComputableInPolyTime.unary_mul' hw hinitB)))
  have hlist : ComputableInPolyTime (fun p : List Bool × List Bool =>
      (F.gates p.1.length).zipIdx) encIn (encList encA) :=
    (ComputableInPolyTime.zipIdx encGateCode).comp hgates
  have hwPoly := hw.polyBounded
  have hsb1Poly := hsb1.polyBounded
  have hsb2Poly := hsb2.polyBounded
  let B : List Bool × List Bool → ℕ := fun p =>
    2 * (F.width p.1.length * (2 * M.stateBits₁ p.1.length + 1)) + 1 +
      (F.width p.1.length * F.width p.1.length) * (2 * M.stateBits₂ p.1.length + 1)
  have hB : PolyBounded (fun p : List Bool × List Bool => (encIn p).length) B :=
    ((PolyBounded.const 2).mul
      (hwPoly.mul (((PolyBounded.const 2).mul hsb1Poly).add (PolyBounded.const 1)))).add
      (PolyBounded.const 1) |>.add
      ((hwPoly.mul hwPoly).mul (((PolyBounded.const 2).mul hsb2Poly).add (PolyBounded.const 1)))
  have hfold := (ComputableInPolyTime.foldlWith_spec (encA := encA) (encB := encSt)
    (encL := encList encA) (encP := encP)
    (par := fun p : List Bool × List Bool =>
      (p.1.length, F.width p.1.length, p.2.drop (F.width p.1.length * M.initBits p.1.length)))
    (list := fun p => (F.gates p.1.length).zipIdx)
    (init := fun p =>
      ((List.range (F.width p.1.length)).map fun i =>
        M.initSample p.1.length (p.1.getD i false)
          (BitString.listRow (M.initBits p.1.length) i p.2),
      List.replicate (F.width p.1.length * F.width p.1.length) 0))
    (step := fun par st gr =>
      M.stepList par.1 par.2.1 st gr.1 (BitString.listRow (M.transBits par.1) gr.2 par.2.2))
    hpar hlist (hloc0.prod hpair0) M.computableInPolyTime_stepList
    (fun p _ st =>
      st.1.length = F.width p.1.length ∧ (∀ v ∈ st.1, v < M.k₁ p.1.length) ∧
      st.2.length = F.width p.1.length * F.width p.1.length ∧
      (∀ v ∈ st.2, v < M.k₂ p.1.length))
    (fun p => by
      refine ⟨by simp, ?_, by simp, ?_⟩
      · intro v hv
        simp only [List.mem_map, List.mem_range] at hv
        rcases hv with ⟨i, _, rfl⟩
        exact M.initSample_lt _ _ _
      · intro v hv
        simp only [List.mem_replicate] at hv
        rw [hv.2]
        exact M.hk₂ _)
    (fun p _ st gr _ ⟨h1, h2, h3, h4⟩ => M.stepList_preserves_bounds _ _ st gr.1 _ h1 h2 h3 h4)
    (size := B) hB
    (fun p _ st _ ⟨h1, h2, h3, h4⟩ => by
      rw [length_encPair]
      have hL1 : (encList encNat st.1).length ≤
          F.width p.1.length * (2 * M.stateBits₁ p.1.length + 1) := by
        have hle := length_encList_le encNat st.1 (b := M.stateBits₁ p.1.length)
          (fun v hv => length_encNat_le_of_lt_two_pow
            (lt_of_lt_of_le (h2 v hv) (M.hk₁_le p.1.length)))
        rw [h1] at hle
        exact hle
      have hL2 : (encList encNat st.2).length ≤
          (F.width p.1.length * F.width p.1.length) * (2 * M.stateBits₂ p.1.length + 1) := by
        have hle := length_encList_le encNat st.2 (b := M.stateBits₂ p.1.length)
          (fun v hv => length_encNat_le_of_lt_two_pow
            (lt_of_lt_of_le (h4 v hv) (M.hk₂_le p.1.length)))
        rw [h3] at hle
        exact hle
      dsimp only [B]
      omega)).1
  have hq0 := ComputableInPolyTime.listGetDWithInput
    ((ComputableInPolyTime.fst (encList encNat) (encList encNat)).comp hfold)
    (ComputableInPolyTime.const 0) 0
  have hglen := (ComputableInPolyTime.length_list encGateCode).comp hgates
  have hdropOff := ComputableInPolyTime.unary_add'
    (ComputableInPolyTime.unary_mul' hw hinitB)
    (ComputableInPolyTime.unary_mul' hglen htransB)
  have hreadSlice := ComputableInPolyTime.bitsRowWithInput hreadB
    (ComputableInPolyTime.const 0)
    (ComputableInPolyTime.bitsDropWithInput hbits hdropOff)
  exact M.poly_readoutSample.comp ((hn.prod hq0).prod hreadSlice)

private def splitThreeEquiv (a b c : ℕ) :
    (Fin (a + b + c) → Bool) ≃ (Fin a → Bool) × (Fin b → Bool) × (Fin c → Bool) where
  toFun f :=
    (fun i => f ⟨i.1, by omega⟩,
     fun j => f ⟨a + j.1, by omega⟩,
     fun k => f ⟨a + b + k.1, by omega⟩)
  invFun p i :=
    if ha : i.1 < a then p.1 ⟨i.1, ha⟩
    else if hb : i.1 < a + b then p.2.1 ⟨i.1 - a, by omega⟩
    else p.2.2 ⟨i.1 - (a + b), by omega⟩
  left_inv f := by
    funext i
    dsimp only
    split_ifs with ha hb
    · exact congrArg f (Fin.ext rfl)
    · exact congrArg f (Fin.ext (by dsimp only; omega))
    · exact congrArg f (Fin.ext (by dsimp only; omega))
  right_inv p := by
    apply Prod.ext
    · funext i
      have ha : i.1 < a := i.2
      simp [ha]
    · apply Prod.ext
      · funext j
        have ha : ¬ a + j.1 < a := by omega
        have hb : a + j.1 < a + b := by omega
        simp only [ha, ↓reduceDIte, hb]
        exact congrArg p.2.1 (Fin.ext (by dsimp only; omega))
      · funext k
        have ha : ¬ a + b + k.1 < a := by omega
        have hb : ¬ a + b + k.1 < a + b := by omega
        simp only [ha, ↓reduceDIte, hb]
        exact congrArg p.2.2 (Fin.ext (by dsimp only; omega))

private lemma list_getD_lt {α : Type*} (l : List α) (i : ℕ) (d : α) (hi : i < l.length) :
    l.getD i d = l[i] := by
  simp [List.getD_eq_getElem?_getD, hi]

private lemma listRow_splitThree_init {w bi gt rb : ℕ}
    (r : Fin (w * bi + gt + rb) → Bool) (i : Fin w) :
    BitString.listRow bi i.1 (List.ofFn r) =
      List.ofFn (BitString.block (BitString.ofList (w * bi)
        (List.ofFn (splitThreeEquiv (w * bi) gt rb r).1)) i) := by
  rw [← BitString.listRow_eq_ofFn bi i (List.ofFn (splitThreeEquiv (w * bi) gt rb r).1)]
  refine List.ext_getElem (by simp) fun k hk₁ hk₂ => ?_
  simp only [BitString.length_listRow] at hk₁
  rw [BitString.getElem_listRow hk₁, BitString.getElem_listRow hk₁]
  have hlt1 : i.1 * bi + k < w * bi := by
    have hmul : (i.1 + 1) * bi ≤ w * bi := Nat.mul_le_mul_right bi i.2
    rw [Nat.add_mul, Nat.one_mul] at hmul
    omega
  have hlt2 : i.1 * bi + k < w * bi + gt + rb := by omega
  rw [list_getD_lt _ _ _ (by rw [List.length_ofFn]; exact hlt2), List.getElem_ofFn,
    list_getD_lt _ _ _ (by rw [List.length_ofFn]; exact hlt1), List.getElem_ofFn]
  rfl

private lemma listRow_splitThree_trans {w bi g tr rb : ℕ}
    (r : Fin (w * bi + g * tr + rb) → Bool) (idx : Fin g) :
    BitString.listRow tr idx.1 ((List.ofFn r).drop (w * bi)) =
      List.ofFn (BitString.block (BitString.ofList (g * tr)
        (List.ofFn (splitThreeEquiv (w * bi) (g * tr) rb r).2.1)) idx) := by
  rw [← BitString.listRow_eq_ofFn tr idx
    (List.ofFn (splitThreeEquiv (w * bi) (g * tr) rb r).2.1)]
  refine List.ext_getElem (by simp) fun k hk₁ hk₂ => ?_
  simp only [BitString.length_listRow] at hk₁
  rw [BitString.getElem_listRow hk₁, BitString.getElem_listRow hk₁]
  have hlt1 : idx.1 * tr + k < g * tr := by
    have hmul : (idx.1 + 1) * tr ≤ g * tr := Nat.mul_le_mul_right tr idx.2
    rw [Nat.add_mul, Nat.one_mul] at hmul
    omega
  have hlt2 : w * bi + (idx.1 * tr + k) < w * bi + g * tr + rb := by omega
  rw [list_getD_lt _ _ _ (by simp; omega), List.getElem_drop, List.getElem_ofFn,
    list_getD_lt _ _ _ (by rw [List.length_ofFn]; exact hlt1), List.getElem_ofFn]
  rfl

private lemma listRow_splitThree_readout {a b rb : ℕ}
    (r : Fin (a + b + rb) → Bool) :
    BitString.listRow rb 0 ((List.ofFn r).drop (a + b)) =
      List.ofFn (splitThreeEquiv a b rb r).2.2 := by
  refine List.ext_getElem (by simp) fun k hk₁ hk₂ => ?_
  simp only [BitString.length_listRow] at hk₁
  rw [BitString.getElem_listRow hk₁, List.getElem_ofFn]
  have hlt : a + b + k < a + b + rb := by omega
  rw [list_getD_lt _ _ _ (by simp; omega), List.getElem_drop, List.getElem_ofFn]
  simp only [Nat.zero_mul, Nat.zero_add]
  rfl

private lemma simWord_eq_run_raw (x : List Bool)
    (r : Fin (F.width x.length * M.initBits x.length +
      (F.gates x.length).length * M.transBits x.length + M.readoutBits x.length) → Bool) :
    let n := x.length
    let w := F.width n
    let g := (F.gates n).length
    let p := splitThreeEquiv (w * M.initBits n) (g * M.transBits n) (M.readoutBits n) r
    let u := BitString.blocksEquiv p.1
    let v := BitString.blocksEquiv p.2.1
    let z := p.2.2
    M.simWord x (List.ofFn r) =
      let s0 : FactorizedOnticState w (Fin (M.k₁ n)) (Fin (M.k₂ n)) :=
        ⟨fun i => ⟨M.initSample n (inputState w x i) (List.ofFn (u i)), M.initSample_lt _ _ _⟩,
          fun _ => ⟨0, M.hk₂ n⟩⟩
      let sD := ((F.gates n).zipIdx.map fun gr =>
        (gr.1, if hidx : gr.2 < g then List.ofFn (v ⟨gr.2, hidx⟩) else [])).foldl
          (M.stepCode n w) s0
      M.readoutSample n (sD.localState ⟨0, F.width_pos n⟩).1 (List.ofFn z) := by
  dsimp only
  let n := x.length
  let w := F.width n
  let g := (F.gates n).length
  let p := splitThreeEquiv (w * M.initBits n) (g * M.transBits n) (M.readoutBits n) r
  let u := BitString.blocksEquiv p.1
  let v := BitString.blocksEquiv p.2.1
  let z := p.2.2
  let s0 : FactorizedOnticState w (Fin (M.k₁ n)) (Fin (M.k₂ n)) :=
    ⟨fun i => ⟨M.initSample n (inputState w x i) (List.ofFn (u i)), M.initSample_lt _ _ _⟩,
      fun _ => ⟨0, M.hk₂ n⟩⟩
  let loc0 := (List.range w).map fun i =>
    M.initSample n (x.getD i false) (BitString.listRow (M.initBits n) i (List.ofFn r))
  let pair0 := List.replicate (w * w) 0
  have hm0 : M.StateMatches n w (loc0, pair0) s0 := by
    refine ⟨by simp [loc0], ?_, by simp [pair0], ?_, ?_, ?_⟩
    · intro val hval
      simp only [loc0, List.mem_map, List.mem_range] at hval
      rcases hval with ⟨i, _, rfl⟩
      exact M.initSample_lt _ _ _
    · intro val hval
      simp only [pair0, List.mem_replicate] at hval
      rw [hval.2]
      exact M.hk₂ n
    · intro i
      have hlen : i.1 < loc0.length := by simp [loc0]
      rw [list_getD_lt _ _ _ hlen]
      simp only [loc0, List.getElem_map, List.getElem_range, s0]
      have hrow := listRow_splitThree_init (w := w) (bi := M.initBits n)
        (gt := g * M.transBits n) (rb := M.readoutBits n) r i
      rw [BitString.ofList_ofFn] at hrow
      rw [hrow]
      rfl
    · intro pr
      have hlen : pairFlatIdx w pr.1.1.1 pr.1.2.1 < pair0.length := by
        simp only [pair0, List.length_replicate]
        exact pairFlatIdx_lt pr.1.1.2 pr.1.2.2
      rw [list_getD_lt _ _ _ hlen]
      simp [pair0, s0]
  have hfold_matches : ∀ (l : List (GateCode × ℕ)) (hl : ∀ gr ∈ l, gr.2 < g)
      (st : List ℕ × List ℕ) (s : FactorizedOnticState w (Fin (M.k₁ n)) (Fin (M.k₂ n)))
      (hm : M.StateMatches n w st s),
      M.StateMatches n w
        (l.foldl (fun st' gr => M.stepList n w st' gr.1
          (BitString.listRow (M.transBits n) gr.2 ((List.ofFn r).drop (w * M.initBits n)))) st)
        ((l.map fun gr => (gr.1,
          if hidx : gr.2 < g then List.ofFn (v ⟨gr.2, hidx⟩) else [])).foldl
            (M.stepCode n w) s) := by
    intro l
    induction l with
    | nil => intro _ st s hm; exact hm
    | cons gr rest ih =>
      intro hl st s hm
      simp only [List.map_cons, List.foldl_cons]
      have hidx : gr.2 < g := hl gr (by simp)
      have hrow := listRow_splitThree_trans (w := w) (bi := M.initBits n) (g := g)
        (tr := M.transBits n) (rb := M.readoutBits n) r ⟨gr.2, hidx⟩
      rw [BitString.ofList_ofFn] at hrow
      simp only [hidx, ↓reduceDIte]
      have hrow' : BitString.listRow (M.transBits n) gr.2
          ((List.ofFn r).drop (w * M.initBits n)) = List.ofFn (v ⟨gr.2, hidx⟩) := hrow
      rw [hrow']
      exact ih (fun y hy => hl y (by simp [hy])) _ _ (M.stepList_matches n w st s gr.1 _ hm)
  have hmD := hfold_matches (F.gates n).zipIdx
    (fun gr hgr => by have := (mem_zipIdx_lt _ 0 gr hgr).2; omega) (loc0, pair0) s0 hm0
  have h0 := hmD.2.2.2.2.1 ⟨0, F.width_pos n⟩
  have hread := listRow_splitThree_readout (a := w * M.initBits n) (b := g * M.transBits n)
    (rb := M.readoutBits n) r
  unfold simWord
  dsimp only
  exact congrArg₂ (M.readoutSample x.length) h0 hread

lemma acceptCount_simWord_eq {α : Type} (enc : α ↪ List Bool) (a : α)
    (ha : N < (enc a).length) :
    |((acceptCount (fun p : α × List Bool => M.simWord (enc p.1) p.2) a
        (M.totalBits (enc a).length) : ℕ) : ℝ) /
        (2 : ℝ) ^ (M.totalBits (enc a).length) - F.acceptProb (enc a)| ≤
      (1 : ℝ) / 6 - 1 / (M.gap : ℝ) := by
  let x := enc a
  let n := x.length
  let w := F.width n
  let g := (F.gates n).length
  let eqv : (Fin (M.totalBits n) → Bool) ≃
      (Fin w → Fin (M.initBits n) → Bool) × (Fin g → Fin (M.transBits n) → Bool) ×
        (Fin (M.readoutBits n) → Bool) :=
    (splitThreeEquiv (w * M.initBits n) (g * M.transBits n) (M.readoutBits n)).trans
      (Equiv.prodCongr BitString.blocksEquiv
        (Equiv.prodCongr BitString.blocksEquiv (Equiv.refl _)))
  have hcard :
      acceptCount (fun p : α × List Bool => M.simWord (enc p.1) p.2) a (M.totalBits n) =
        (Finset.univ.filter fun uvz : (Fin w → Fin (M.initBits n) → Bool) ×
            (Fin g → Fin (M.transBits n) → Bool) × (Fin (M.readoutBits n) → Bool) =>
          (let s0 : FactorizedOnticState w (Fin (M.k₁ n)) (Fin (M.k₂ n)) :=
            ⟨fun i => ⟨M.initSample n (inputState w x i) (List.ofFn (uvz.1 i)),
              M.initSample_lt _ _ _⟩, fun _ => ⟨0, M.hk₂ n⟩⟩
           let sD := ((F.gates n).zipIdx.map fun gr =>
            (gr.1, if hidx : gr.2 < g then List.ofFn (uvz.2.1 ⟨gr.2, hidx⟩) else [])).foldl
              (M.stepCode n w) s0
           M.readoutSample n
             (sD.localState ⟨0, F.width_pos n⟩).1 (List.ofFn uvz.2.2)) = true).card := by
    unfold acceptCount
    refine Finset.card_equiv eqv fun r => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact Eq.to_iff (congrArg (· = true) (M.simWord_eq_run_raw x r))
  rw [hcard]
  exact M.approx_reproduces x ha

end ApproxDiscretizedFactorizedModel

end Papers.arxiv_2112_00024
