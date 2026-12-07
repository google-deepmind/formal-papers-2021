module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Andrews, Michael A. Forbes, "Ideals,
   Determinants, and Straightening: Proving and Using Lower Bounds for Polynomial Ideals",
   arXiv:2112.00792, https://arxiv.org/abs/2112.00792, DOI:
   https://doi.org/10.1145/3519935.3520025. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2112_00792.CircuitCompose
public import Papers.arxiv_2112_00792.DeterminantalHardness
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Papers.arxiv_2112_00792.BorderLST
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Low-Depth Determinantal Ideal Lower Bounds and Hitting Set Generators

This module formalizes Section 6.2 of Andrews–Forbes (`arXiv:2112.00792`):
* `proj_to_imm_formula_of_char_zero_or_gt_deg`: lifting border formulas for nonzero polynomials in
  `determinantalIdeal F n m r` to border formulas for `IMM_{w,d}` when `char(F) = 0` or
  `deg(f) < char(F)`.
* `const_depth_det_ideal_lb_formula` & `const_depth_det_ideal_lb_circuit`
  (**Lemma `lem:const depth det ideal lb`**): border lower bounds for every nonzero polynomial in
  `determinantalIdeal F n m r` against product-depth-`Δ` formulas and simple circuits.
* `small_depth_matrix_generator` (**Lemma `lem:small depth matrix generator`**): the matrix
  generator `G_{M,M,r-1}` hits the border closure of product-depth-`Δ` simple circuits (and
  formulas).
* `small_depth_hsg` (**Theorem `thm:small depth hsg`**): for every fixed `k ≥ 1` and
  `Δ(n) = o(log log log n)`, recursive matrix-generator hitting set generators `G_k` over
  characteristic-zero fields with all four claimed properties (seed length, exact degree `2^k`,
  product-depth-`k` fan-in-2 `ΣΠ` circuit of size `n · s^ε`, and binary arithmetic circuit of size
  `O(n log^2 n)` when `s ≤ n^C`).
-/

public section

namespace Papers.arxiv_2112_00792

open MvPolynomial Cslib.Circuits Cslib.Circuits.Arithmetic
open scoped LaurentSeries

/-! ### 1. Multi-Output `ΣΠ` Circuit Simplicity, Fan-In-2 Product Gates, and Composition -/

section MultiOutputSPCircuit

/-- A multi-output `ΣΠ` circuit is *multi-simple* if every multiplication gate has pairwise
distinct input wires. (For single-output `SPCircuit`, this is definitionally `SPCircuit.IsSimple`.)
-/
@[expose] def IsSimpleMulti {K : Type*} {N M : ℕ} (c : Circuit (sigmaPiSignature K) N M) : Prop :=
  ∀ (k : Fin c.size) (m : ℕ),
    (c.program.lines k).op = SigmaPiOp.mul m → Function.Injective (c.program.lines k).wires

/-- Every multiplication gate of `c` has fan-in `2`. -/
@[expose] def HasFanInTwoMul {K : Type*} {N M : ℕ} (c : Circuit (sigmaPiSignature K) N M) : Prop :=
  ∀ (k : Fin c.size) (m : ℕ), (c.program.lines k).op = SigmaPiOp.mul m → m = 2

/-- Every output wire of `c` is a gate wire (not a bare input wire). -/
@[expose] def OutputsAreGates {σ : Signature} {N M : ℕ} (c : Circuit σ N M) : Prop :=
  ∀ o : Fin M, ∃ j : Fin c.size, c.outputs o = Wire.gate j

theorem wire_castAdd_injective {N g₁ g₂ : ℕ} :
    Function.Injective (fun w : Wire N g₁ => w.castAdd g₂) := by
  intro w₁ w₂ h
  cases w₁ <;> cases w₂ <;> simp only [Wire.castAdd] at h
  · exact congrArg Wire.input (Wire.input.inj h)
  · cases h
  · cases h
  · exact congrArg Wire.gate (Fin.ext (by simpa using congrArg Fin.val (Wire.gate.inj h)))

theorem appendedWire_injective {N K g₁ g₂ : ℕ} {feed : Fin K → Wire N g₁}
    (hfeed : Function.Injective feed) :
    Function.Injective (Program.appendedWire (g₂ := g₂) feed) := by
  intro w₁ w₂ h
  cases w₁ with
  | input i₁ =>
    cases w₂ with
    | input i₂ =>
      simp only [Program.appendedWire_input] at h
      exact congrArg Wire.input (hfeed (wire_castAdd_injective h))
    | gate j₂ =>
      simp only [Program.appendedWire_input, Program.appendedWire_gate] at h
      cases hfi : feed i₁ with
      | input _ => rw [hfi] at h; cases h
      | gate j₁ =>
        rw [hfi] at h
        have hv := congrArg Fin.val (Wire.gate.inj h)
        simp only [Fin.val_castAdd, Fin.val_natAdd] at hv
        omega
  | gate j₁ =>
    cases w₂ with
    | input i₂ =>
      simp only [Program.appendedWire_input, Program.appendedWire_gate] at h
      cases hfi : feed i₂ with
      | input _ => rw [hfi] at h; cases h
      | gate j₂ =>
        rw [hfi] at h
        have hv := congrArg Fin.val (Wire.gate.inj h)
        simp only [Fin.val_castAdd, Fin.val_natAdd] at hv
        omega
    | gate j₂ =>
      simp only [Program.appendedWire_gate] at h
      exact congrArg Wire.gate (Fin.ext (by
        have hv := congrArg Fin.val (Wire.gate.inj h)
        simp only [Fin.val_natAdd] at hv
        omega))

private theorem castAdd_zero_wire {N g : ℕ} (w : Wire N g) : w.castAdd 0 = w := by
  cases w <;> rfl

private theorem castSucc_castAdd_wire {N g₁ g₂ : ℕ} (w : Wire N g₁) :
    Wire.Renaming.castSucc.apply (w.castAdd g₂) = w.castAdd (g₂ + 1) := by
  cases w <;> rfl

private theorem castSucc_appendedWire {N K g₁ g₂ : ℕ} (feed : Fin K → Wire N g₁) (w : Wire K g₂) :
    Wire.Renaming.castSucc.apply (Program.appendedWire feed w) =
      Program.appendedWire feed (Wire.Renaming.castSucc.apply w) := by
  cases w with
  | input i =>
    simp only [Program.appendedWire_input, Wire.Renaming.castSucc, Wire.Renaming.apply,
      Wire.elim_input]
    exact castSucc_castAdd_wire (feed i)
  | gate j =>
    simp only [Program.appendedWire_gate, Wire.Renaming.castSucc, Wire.Renaming.apply,
      Wire.elim_gate]
    rfl

private theorem lines_append_castAdd {σ : Signature} {N K g₁ : ℕ} (p : Program σ N g₁)
    (feed : Fin K → Wire N g₁) :
    ∀ {g₂ : ℕ} (q : Program σ K g₂) (k : Fin g₁),
      (p.append feed q).lines (Fin.castAdd g₂ k) = (p.lines k).mapWires (fun w => w.castAdd g₂)
  | 0, .empty, k => by
    change p.lines k = (p.lines k).mapWires (fun w => w.castAdd 0)
    cases p.lines k with
    | mk op wires =>
      simp only [Line.mapWires]
      congr 1; funext a; exact (castAdd_zero_wire (wires a)).symm
  | g₂ + 1, .gate q l, k => by
    have hidx : Fin.castAdd (g₂ + 1) k = (Fin.castAdd g₂ k).castSucc := rfl
    rw [hidx]
    simp only [Program.append, Program.lines, Fin.lastCases_castSucc]
    rw [lines_append_castAdd p feed q k]
    cases p.lines k with
    | mk op wires =>
      simp only [Line.mapWires]
      congr 1; funext a; exact castSucc_castAdd_wire (wires a)

private theorem lines_append_natAdd {σ : Signature} {N K g₁ : ℕ} (p : Program σ N g₁)
    (feed : Fin K → Wire N g₁) :
    ∀ {g₂ : ℕ} (q : Program σ K g₂) (k : Fin g₂),
      (p.append feed q).lines (Fin.natAdd g₁ k) =
        (q.lines k).mapWires (Program.appendedWire feed)
  | 0, .empty, k => Fin.elim0 k
  | g₂ + 1, .gate q l, k => by
    refine Fin.lastCases ?_ (fun k' => ?_) k
    · have hidx : Fin.natAdd g₁ (Fin.last g₂) = Fin.last (g₁ + g₂) := by
        apply Fin.ext; simp
      have hL : (p.append feed (.gate q l)).lines (Fin.last (g₁ + g₂)) =
          (l.mapWires (Program.appendedWire feed)).mapWires Wire.Renaming.castSucc.apply := by
        simp only [Program.append, Program.lines]
        exact Fin.lastCases_last
      have hR : (Program.gate q l).lines (Fin.last g₂) =
          l.mapWires Wire.Renaming.castSucc.apply := by
        simp only [Program.lines, Fin.lastCases_last]
      rw [hidx, hL, hR]
      cases l with
      | mk op wires =>
        simp only [Line.mapWires]
        congr 1; funext a; exact castSucc_appendedWire feed (wires a)
    · have hidx : Fin.natAdd g₁ k'.castSucc = (Fin.natAdd g₁ k').castSucc := by
        apply Fin.ext; simp
      rw [hidx]
      simp only [Program.append, Program.lines, Fin.lastCases_castSucc]
      rw [lines_append_natAdd p feed q k']
      cases q.lines k' with
      | mk op wires =>
        simp only [Line.mapWires]
        congr 1; funext a; exact castSucc_appendedWire feed (wires a)

theorem isSimpleMulti_comp {K : Type*} {n m p : ℕ}
    {d : Circuit (sigmaPiSignature K) m p} {c : Circuit (sigmaPiSignature K) n m}
    (hd : IsSimpleMulti d) (hc : IsSimpleMulti c) (hout : Function.Injective c.outputs) :
    IsSimpleMulti (d.comp c) := by
  intro k r hop
  induction k using Fin.addCases with
  | left k₁ =>
    have hline := lines_append_castAdd c.program c.outputs d.program k₁
    change ((c.program.append c.outputs d.program).lines (Fin.castAdd d.size k₁)).op = _ at hop
    change Function.Injective
      ((c.program.append c.outputs d.program).lines (Fin.castAdd d.size k₁)).wires
    rw [hline] at hop ⊢
    exact wire_castAdd_injective.comp (hc k₁ r hop)
  | right k₂ =>
    have hline := lines_append_natAdd c.program c.outputs d.program k₂
    change ((c.program.append c.outputs d.program).lines (Fin.natAdd c.size k₂)).op = _ at hop
    change Function.Injective
      ((c.program.append c.outputs d.program).lines (Fin.natAdd c.size k₂)).wires
    rw [hline] at hop ⊢
    exact (appendedWire_injective hout).comp (hd k₂ r hop)

theorem hasFanInTwoMul_comp {K : Type*} {n m p : ℕ}
    {d : Circuit (sigmaPiSignature K) m p} {c : Circuit (sigmaPiSignature K) n m}
    (hd : HasFanInTwoMul d) (hc : HasFanInTwoMul c) :
    HasFanInTwoMul (d.comp c) := by
  intro k r hop
  induction k using Fin.addCases with
  | left k₁ =>
    have hline := lines_append_castAdd c.program c.outputs d.program k₁
    change ((c.program.append c.outputs d.program).lines (Fin.castAdd d.size k₁)).op = _ at hop
    rw [hline] at hop
    exact hc k₁ r hop
  | right k₂ =>
    have hline := lines_append_natAdd c.program c.outputs d.program k₂
    change ((c.program.append c.outputs d.program).lines (Fin.natAdd c.size k₂)).op = _ at hop
    rw [hline] at hop
    exact hd k₂ r hop

theorem outputs_injective_comp {σ : Signature} {n m p : ℕ}
    {d : Circuit σ m p} {c : Circuit σ n m}
    (hd : Function.Injective d.outputs) (hc : Function.Injective c.outputs) :
    Function.Injective (d.comp c).outputs :=
  (appendedWire_injective hc).comp hd

theorem isSimpleMulti_append {K : Type*} {n m p : ℕ}
    {c : Circuit (sigmaPiSignature K) n m} {d : Circuit (sigmaPiSignature K) n p}
    (hc : IsSimpleMulti c) (hd : IsSimpleMulti d) :
    IsSimpleMulti (c.append d) := by
  intro k r hop
  induction k using Fin.addCases with
  | left k₁ =>
    have hline := lines_append_castAdd c.program Wire.input d.program k₁
    change ((c.program.append Wire.input d.program).lines (Fin.castAdd d.size k₁)).op = _ at hop
    change Function.Injective
      ((c.program.append Wire.input d.program).lines (Fin.castAdd d.size k₁)).wires
    rw [hline] at hop ⊢
    exact wire_castAdd_injective.comp (hc k₁ r hop)
  | right k₂ =>
    have hline := lines_append_natAdd c.program Wire.input d.program k₂
    change ((c.program.append Wire.input d.program).lines (Fin.natAdd c.size k₂)).op = _ at hop
    change Function.Injective
      ((c.program.append Wire.input d.program).lines (Fin.natAdd c.size k₂)).wires
    rw [hline] at hop ⊢
    exact (appendedWire_injective fun _ _ h => Wire.input.inj h).comp (hd k₂ r hop)

theorem hasFanInTwoMul_append {K : Type*} {n m p : ℕ}
    {c : Circuit (sigmaPiSignature K) n m} {d : Circuit (sigmaPiSignature K) n p}
    (hc : HasFanInTwoMul c) (hd : HasFanInTwoMul d) :
    HasFanInTwoMul (c.append d) := by
  intro k r hop
  induction k using Fin.addCases with
  | left k₁ =>
    have hline := lines_append_castAdd c.program Wire.input d.program k₁
    change ((c.program.append Wire.input d.program).lines (Fin.castAdd d.size k₁)).op = _ at hop
    rw [hline] at hop
    exact hc k₁ r hop
  | right k₂ =>
    have hline := lines_append_natAdd c.program Wire.input d.program k₂
    change ((c.program.append Wire.input d.program).lines (Fin.natAdd c.size k₂)).op = _ at hop
    rw [hline] at hop
    exact hd k₂ r hop

theorem isSimpleMulti_pi {K : Type*} {n m : ℕ} {cs : Fin m → Circuit (sigmaPiSignature K) n 1}
    (hcs : ∀ o, IsSimpleMulti (cs o)) : IsSimpleMulti (Circuit.pi cs) := by
  induction m with
  | zero => intro k; exact Fin.elim0 k
  | succ m ih =>
    rw [Circuit.pi]
    exact isSimpleMulti_append (ih fun i => hcs i.castSucc) (hcs (Fin.last m))

theorem hasFanInTwoMul_pi {K : Type*} {n m : ℕ} {cs : Fin m → Circuit (sigmaPiSignature K) n 1}
    (hcs : ∀ o, HasFanInTwoMul (cs o)) : HasFanInTwoMul (Circuit.pi cs) := by
  induction m with
  | zero => intro k; exact Fin.elim0 k
  | succ m ih =>
    rw [Circuit.pi]
    exact hasFanInTwoMul_append (ih fun i => hcs i.castSucc) (hcs (Fin.last m))

theorem outputsAreGates_and_injective_pi {σ : Signature} {n m : ℕ}
    {cs : Fin m → Circuit σ n 1} (hgate : ∀ o, OutputsAreGates (cs o)) :
    OutputsAreGates (Circuit.pi cs) ∧ Function.Injective (Circuit.pi cs).outputs := by
  induction m with
  | zero =>
    exact ⟨fun o => Fin.elim0 o, fun o => Fin.elim0 o⟩
  | succ m ih =>
    obtain ⟨hg_prev, hinj_prev⟩ := ih fun i => hgate i.castSucc
    rw [Circuit.pi]
    have hlast_out : ((Circuit.pi fun i => cs i.castSucc).append (cs (Fin.last m))).outputs
        (Fin.last m) = Program.appendedWire Wire.input ((cs (Fin.last m)).outputs 0) := by
      have hlast : Fin.last m = Fin.natAdd m (0 : Fin 1) := Fin.ext (by simp)
      exact (congrArg _ hlast).trans (Circuit.outputs_append_natAdd _ _ (0 : Fin 1))
    have hcast_out : ∀ i : Fin m,
        ((Circuit.pi fun j => cs j.castSucc).append (cs (Fin.last m))).outputs i.castSucc =
          ((Circuit.pi fun j => cs j.castSucc).outputs i).castAdd (cs (Fin.last m)).size := by
      intro i
      have hi : i.castSucc = Fin.castAdd 1 i := Fin.ext rfl
      exact (congrArg _ hi).trans (Circuit.outputs_append_castAdd _ _ i)
    refine ⟨?_, ?_⟩
    · intro o
      refine Fin.lastCases ?_ (fun i => ?_) o
      · rcases hgate (Fin.last m) 0 with ⟨j, hj⟩
        refine ⟨Fin.natAdd _ j, ?_⟩
        rw [hlast_out, hj, Program.appendedWire_gate]
        rfl
      · rcases hg_prev i with ⟨j, hj⟩
        refine ⟨Fin.castAdd _ j, ?_⟩
        rw [hcast_out i, hj]
        rfl
    · intro o₁ o₂ h
      induction o₁ using Fin.lastCases with
      | last =>
        induction o₂ using Fin.lastCases with
        | last => rfl
        | cast i₂ =>
          rw [hlast_out, hcast_out i₂] at h
          rcases hgate (Fin.last m) 0 with ⟨j₁, hj₁⟩
          rcases hg_prev i₂ with ⟨j₂, hj₂⟩
          rw [hj₁, hj₂, Program.appendedWire_gate] at h
          have hv := congrArg Fin.val (Wire.gate.inj h)
          simp only [Fin.val_natAdd, Fin.val_castAdd] at hv
          omega
      | cast i₁ =>
        induction o₂ using Fin.lastCases with
        | last =>
          rw [hlast_out, hcast_out i₁] at h
          rcases hgate (Fin.last m) 0 with ⟨j₂, hj₂⟩
          rcases hg_prev i₁ with ⟨j₁, hj₁⟩
          rw [hj₁, hj₂, Program.appendedWire_gate] at h
          have hv := congrArg Fin.val (Wire.gate.inj h)
          simp only [Fin.val_natAdd, Fin.val_castAdd] at hv
          omega
        | cast i₂ =>
          rw [hcast_out i₁, hcast_out i₂] at h
          exact congrArg Fin.castSucc (hinj_prev (wire_castAdd_injective h))

private theorem lines_mapOp_aux {σ τ : Signature} (f : Signature.Hom σ τ) {N : ℕ} :
    ∀ {g : ℕ} (p : Program σ N g) (j : Fin g),
      (p.mapOp f).lines j = (p.lines j).mapOp f
  | 0, .empty, j => Fin.elim0 j
  | _ + 1, .gate q l, j => by
    refine Fin.lastCases ?_ (fun j' => ?_) j
    · simp only [Program.mapOp, Program.mapLines, Program.lines, Fin.lastCases_last]; rfl
    · simp only [Program.mapOp, Program.mapLines, Program.lines, Fin.lastCases_castSucc]
      change ((q.mapOp f).lines j').mapWires _ = _
      rw [lines_mapOp_aux f q j']; rfl

private theorem wires_injective_mapOp {σ τ : Signature} (f : Signature.Hom σ τ) {N g : ℕ}
    {l : Line σ N g} (hl : Function.Injective l.wires) :
    Function.Injective (l.mapOp f).wires := by
  intro a b hab
  simp only [Line.mapOp] at hab
  exact Fin.cast_injective _ (hl hab)

/-- Every multiplication gate of `c.mapOp (sigmaPiOpMapHom φ)` preserves `IsSimpleMulti`,
`HasFanInTwoMul`, and `Function.Injective outputs`. -/
theorem isSimpleMulti_spCircuitMapConst {K L : Type*} {N M : ℕ} (φ : K → L)
    {c : Circuit (sigmaPiSignature K) N M} (hc : IsSimpleMulti c) :
    IsSimpleMulti (spCircuitMapConst φ c) := by
  intro k m hop
  have hline : (spCircuitMapConst φ c).program.lines k =
      (c.program.lines k).mapOp (sigmaPiOpMapHom φ) :=
    lines_mapOp_aux (sigmaPiOpMapHom φ) c.program k
  rw [hline] at hop ⊢
  have hm : ∃ m', (c.program.lines k).op = SigmaPiOp.mul m' := by
    cases h : (c.program.lines k).op with
    | add _ _ =>
      simp only [Line.mapOp, h] at hop
      exact nomatch (sigmaPiOpMapHom_add φ _ _).symm.trans hop
    | const _ =>
      simp only [Line.mapOp, h] at hop
      exact nomatch (sigmaPiOpMapHom_const φ _).symm.trans hop
    | mul m' => exact ⟨m', rfl⟩
  rcases hm with ⟨m', hm'⟩
  exact wires_injective_mapOp _ (hc k m' hm')

theorem outputs_injective_spCircuitMapConst {K L : Type*} {N M : ℕ} (φ : K → L)
    {c : Circuit (sigmaPiSignature K) N M} (hc : Function.Injective c.outputs) :
    Function.Injective (spCircuitMapConst φ c).outputs :=
  hc

/-- For any formula whose subformulas on `mul` gates have distinct inputs/fan-in 2,
`rectMatMulFormula.toCircuit` is simple, has fan-in-2 mul gates, and outputs a gate wire. -/
private theorem isSimpleMulti_rectMatMulFormula_toCircuit (F : Type*) [CommRing F]
    (M r n : ℕ) (hn : n ≤ M * M) (o : Fin n) :
    IsSimpleMulti (rectMatMulFormula F M r n hn o).toCircuit ∧
      HasFanInTwoMul (rectMatMulFormula F M r n hn o).toCircuit ∧
      OutputsAreGates (rectMatMulFormula F M r n hn o).toCircuit := by
  set idx : Fin (M * M) := ⟨o.1, lt_of_lt_of_le o.2 hn⟩
  set i : Fin M := ⟨idx.1 / M, Nat.div_lt_of_lt_mul idx.2⟩
  set j : Fin M := ⟨idx.1 % M, Nat.mod_lt _ (Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt idx.2))⟩
  have hmul : ∀ k : Fin r,
      let f : SPFormula F (2 * M * r) :=
        SPFormula.mul ![Formula.input (rectMatMulIdxL i k), Formula.input (rectMatMulIdxR k j)]
      IsSimpleMulti f.toCircuit ∧ HasFanInTwoMul f.toCircuit := by
    intro k
    dsimp only
    have hne : rectMatMulIdxL i k ≠ rectMatMulIdxR k j := by
      intro heq
      have hv := congrArg Fin.val heq
      have hltL : (rectMatMulIdxL i k).1 < M * r := by
        simp only [rectMatMulIdxL_val]
        calc i.1 * r + k.1 < i.1 * r + r := Nat.add_lt_add_left k.2 _
          _ = (i.1 + 1) * r := by ring
          _ ≤ M * r := Nat.mul_le_mul_right r i.2
      simp only [rectMatMulIdxR_val] at hv
      omega
    let wpi : Circuit (sigmaPiSignature F) (2 * M * r) 2 :=
      Circuit.pi fun u : Fin 2 =>
        (![Formula.input (rectMatMulIdxL i k),
          Formula.input (rectMatMulIdxR k j)] u : SPFormula F (2 * M * r)).toCircuit
    have hf_eq : (SPFormula.mul ![Formula.input (rectMatMulIdxL i k),
          Formula.input (rectMatMulIdxR k j)] : SPFormula F (2 * M * r)).toCircuit =
        (Circuit.oneGate (σ := sigmaPiSignature F) (n := 2) (SigmaPiOp.mul 2) id).comp wpi := rfl
    rw [hf_eq]
    have hwpi_simple : IsSimpleMulti wpi :=
      isSimpleMulti_pi fun u => by fin_cases u <;> (intro g; exact Fin.elim0 g)
    have hwpi_fan2 : HasFanInTwoMul wpi :=
      hasFanInTwoMul_pi fun u => by fin_cases u <;> (intro g; exact Fin.elim0 g)
    have hwpi_inj : Function.Injective wpi.outputs := by
      intro u₁ u₂ hu
      have h0 : wpi.outputs 0 = Wire.input (rectMatMulIdxL i k) := by
        change ((((Circuit.wiring _ Fin.elim0).append
          (Circuit.wiring _ (fun _ => rectMatMulIdxL i k))).append
          (Circuit.wiring _ (fun _ => rectMatMulIdxR k j))).outputs 0) = _
        have h0' : (0 : Fin 2) = Fin.castAdd 1 (Fin.natAdd 0 (0 : Fin 1)) := rfl
        rw [h0', Circuit.outputs_append_castAdd, Circuit.outputs_append_natAdd]
        rfl
      have h1 : wpi.outputs 1 = Wire.input (rectMatMulIdxR k j) := by
        change ((((Circuit.wiring _ Fin.elim0).append
          (Circuit.wiring _ (fun _ => rectMatMulIdxL i k))).append
          (Circuit.wiring _ (fun _ => rectMatMulIdxR k j))).outputs 1) = _
        have h1' : (1 : Fin 2) = Fin.natAdd 1 (0 : Fin 1) := rfl
        rw [h1', Circuit.outputs_append_natAdd]
        rfl
      fin_cases u₁ <;> fin_cases u₂
      · rfl
      · change wpi.outputs 0 = wpi.outputs 1 at hu
        rw [h0, h1] at hu; exact absurd (Wire.input.inj hu) hne
      · change wpi.outputs 1 = wpi.outputs 0 at hu
        rw [h1, h0] at hu; exact absurd (Wire.input.inj hu).symm hne
      · rfl
    have hone_simple : IsSimpleMulti
        (Circuit.oneGate (σ := sigmaPiSignature F) (n := 2) (SigmaPiOp.mul 2) id) := by
      intro g m _
      rcases g with ⟨g, hg⟩
      have hg0 : g = 0 := by change g < 1 at hg; omega
      subst hg0
      intro a b hab
      exact Wire.input.inj hab
    have hone_fan2 : HasFanInTwoMul
        (Circuit.oneGate (σ := sigmaPiSignature F) (n := 2) (SigmaPiOp.mul 2) id) := by
      intro g m hop
      rcases g with ⟨g, hg⟩
      have hg0 : g = 0 := by change g < 1 at hg; omega
      subst hg0
      change SigmaPiOp.mul 2 = SigmaPiOp.mul m at hop
      exact (SigmaPiOp.mul.inj hop).symm
    exact ⟨isSimpleMulti_comp hone_simple hwpi_simple hwpi_inj,
      hasFanInTwoMul_comp hone_fan2 hwpi_fan2⟩
  -- The root is `SPFormula.add`, which adds a single `add` gate on top of `Circuit.pi` of the
  -- `r` multiplication subcircuits.
  have hroot : (rectMatMulFormula F M r n hn o).toCircuit =
      (Circuit.oneGate (σ := sigmaPiSignature F) (n := r)
        (SigmaPiOp.add r (fun _ => (1 : F))) id).comp
        (Circuit.pi fun k : Fin r =>
          (SPFormula.mul ![Formula.input (rectMatMulIdxL i k),
            Formula.input (rectMatMulIdxR k j)] : SPFormula F (2 * M * r)).toCircuit) := by
    rfl
  rw [hroot]
  have hpi_simple : IsSimpleMulti (Circuit.pi fun k : Fin r =>
      (SPFormula.mul ![Formula.input (rectMatMulIdxL i k),
        Formula.input (rectMatMulIdxR k j)] : SPFormula F (2 * M * r)).toCircuit) :=
    isSimpleMulti_pi fun k => (hmul k).1
  have hpi_fan2 : HasFanInTwoMul (Circuit.pi fun k : Fin r =>
      (SPFormula.mul ![Formula.input (rectMatMulIdxL i k),
        Formula.input (rectMatMulIdxR k j)] : SPFormula F (2 * M * r)).toCircuit) :=
    hasFanInTwoMul_pi fun k => (hmul k).2
  have hpi_out_inj : Function.Injective (Circuit.pi fun k : Fin r =>
      (SPFormula.mul ![Formula.input (rectMatMulIdxL i k),
        Formula.input (rectMatMulIdxR k j)] : SPFormula F (2 * M * r)).toCircuit).outputs :=
    (outputsAreGates_and_injective_pi fun k => by
      intro u; fin_cases u
      exact ⟨⟨0, by simp [Formula.size_toCircuit, SPFormula.mul, Formula.size]⟩, rfl⟩).2
  have hone_simple : IsSimpleMulti (Circuit.oneGate (σ := sigmaPiSignature F) (n := r)
      (SigmaPiOp.add r (fun _ => (1 : F))) id) := by
    intro g m hop
    rcases g with ⟨g, hg⟩
    have hg0 : g = 0 := by change g < 1 at hg; omega
    subst hg0
    change SigmaPiOp.add r _ = SigmaPiOp.mul m at hop
    cases hop
  have hone_fan2 : HasFanInTwoMul (Circuit.oneGate (σ := sigmaPiSignature F) (n := r)
      (SigmaPiOp.add r (fun _ => (1 : F))) id) := by
    intro g m hop
    rcases g with ⟨g, hg⟩
    have hg0 : g = 0 := by change g < 1 at hg; omega
    subst hg0
    change SigmaPiOp.add r _ = SigmaPiOp.mul m at hop
    cases hop
  refine ⟨isSimpleMulti_comp hone_simple hpi_simple hpi_out_inj,
    hasFanInTwoMul_comp hone_fan2 hpi_fan2, ?_⟩
  intro u; fin_cases u
  refine ⟨Fin.natAdd _ ⟨0, by change 0 < 1; omega⟩, rfl⟩

theorem isSimpleMulti_matrixGenSPCircuit (F : Type*) [CommRing F] (M r n : ℕ) (hn : n ≤ M * M) :
    IsSimpleMulti (matrixGenSPCircuit F M r n hn) :=
  isSimpleMulti_pi fun o => (isSimpleMulti_rectMatMulFormula_toCircuit F M r n hn o).1

theorem hasFanInTwoMul_matrixGenSPCircuit (F : Type*) [CommRing F] (M r n : ℕ) (hn : n ≤ M * M) :
    HasFanInTwoMul (matrixGenSPCircuit F M r n hn) :=
  hasFanInTwoMul_pi fun o => (isSimpleMulti_rectMatMulFormula_toCircuit F M r n hn o).2.1

theorem outputs_injective_matrixGenSPCircuit (F : Type*) [CommRing F] (M r n : ℕ)
    (hn : n ≤ M * M) : Function.Injective (matrixGenSPCircuit F M r n hn).outputs :=
  (outputsAreGates_and_injective_pi fun o =>
    (isSimpleMulti_rectMatMulFormula_toCircuit F M r n hn o).2.2).2

end MultiOutputSPCircuit

/-! ### 2. Lifting Border Formulas in `determinantalIdeal` to `IMM_{w,d}` -/

section DetIdealToIMM

/-- Evaluating a polynomial `P` at affine linear forms (`∀ v, (g v).totalDegree ≤ 1`) does not
increase total degree. -/
theorem totalDegree_aeval_le_of_deg_le_one {K : Type*} [CommRing K] {σ τ : Type*}
    {g : σ → MvPolynomial τ K} (hg : ∀ v, (g v).totalDegree ≤ 1)
    (P : MvPolynomial σ K) : (aeval g P).totalDegree ≤ P.totalDegree := by
  classical
  have hsum_deg : ∀ (s : Finset (σ →₀ ℕ)) (f : (σ →₀ ℕ) → MvPolynomial τ K),
      (∑ e ∈ s, f e).totalDegree ≤ s.sup (fun e => (f e).totalDegree) := by
    intro s f
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sup_insert]
      exact (MvPolynomial.totalDegree_add _ _).trans (max_le_max_left _ ih)
  have hprod_deg : ∀ (s : Finset σ) (f : σ → MvPolynomial τ K),
      (∏ v ∈ s, f v).totalDegree ≤ ∑ v ∈ s, (f v).totalDegree := by
    intro s f
    induction s using Finset.induction_on with
    | empty => simp [MvPolynomial.totalDegree_one]
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha]
      exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add_left ih _)
  conv_lhs => rw [P.as_sum, map_sum]
  refine (hsum_deg _ _).trans (Finset.sup_le fun e he => ?_)
  rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  refine (hprod_deg _ _).trans ?_
  calc ∑ v ∈ e.support, (g v ^ e v).totalDegree
      ≤ ∑ v ∈ e.support, e v * (g v).totalDegree :=
        Finset.sum_le_sum fun v _ => MvPolynomial.totalDegree_pow _ _
    _ ≤ ∑ v ∈ e.support, e v * 1 :=
        Finset.sum_le_sum fun v _ => Nat.mul_le_mul_left _ (hg v)
    _ = e.sum (fun _ k => k) := by simp [Finsupp.sum]
    _ ≤ P.totalDegree := MvPolynomial.le_totalDegree he

/-- For `1 ≤ w` and `1 ≤ d`, `imm F w d` is nonzero and every power `(imm F w d) ^ q` has exact
total degree `d * q`. -/
theorem totalDegree_imm_pow {F : Type*} [Field F] {w d : ℕ} [NeZero w] (_hw : 1 ≤ w) (hd : 1 ≤ d)
    (q : ℕ) : ((imm F w d) ^ q).totalDegree = d * q := by
  have hne : imm F w d ≠ 0 := by
    intro h0
    let z : Fin w := 0
    let f : Fin d × Fin w × Fin w → F := fun ⟨_, a, b⟩ => if a = z ∧ b = z then 1 else 0
    have hev := congrArg (MvPolynomial.eval f) h0
    simp only [map_zero] at hev
    have hmat : ∀ k : ℕ, 1 ≤ k →
        ∀ (M : Fin k → Matrix (Fin w) (Fin w) F),
          (∀ l a b, M l a b = if a = z ∧ b = z then 1 else 0) →
          ∀ a b, ((List.ofFn M).prod) a b = if a = z ∧ b = z then 1 else 0 := by
      intro k hk
      induction k with
      | zero => omega
      | succ k ih =>
        intro M hM a b
        rw [List.ofFn_succ, List.prod_cons, Matrix.mul_apply]
        by_cases hk0 : k = 0
        · subst hk0
          simp only [List.ofFn_zero, List.prod_nil, Matrix.one_apply, mul_ite, mul_one, mul_zero,
            Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          exact hM 0 a b
        · have htail := ih (by omega) (fun l => M l.succ) (fun l => hM l.succ)
          rw [Finset.sum_eq_single z]
          · rw [hM 0 a z, htail z b]
            by_cases ha : a = z <;> by_cases hb : b = z <;> simp [ha, hb]
          · intro c _ hcz
            rw [hM 0 a c]
            simp [hcz]
          · intro h; exact absurd (Finset.mem_univ _) h
    have hprod : ∀ (L : List (Matrix (Fin w) (Fin w) (MvPolynomial (Fin d × Fin w × Fin w) F))),
        L.prod.map (MvPolynomial.eval f) = (L.map (fun A => A.map (MvPolynomial.eval f))).prod := by
      intro L
      induction L with
      | nil => ext a b; simp [Matrix.one_apply]
      | cons A L ih =>
        simp only [List.prod_cons, List.map_cons, ← ih]
        ext a b; simp [Matrix.mul_apply, map_sum, map_mul]
    have hev_entry : MvPolynomial.eval f (imm F w d) = 1 := by
      unfold imm
      have h1 : MvPolynomial.eval f ((List.ofFn (immMatrix F w d)).prod 0 0) =
          ((List.ofFn (immMatrix F w d)).prod.map (MvPolynomial.eval f)) 0 0 := rfl
      rw [h1, hprod, List.map_ofFn]
      have h2 := hmat d hd
        ((fun A => A.map (MvPolynomial.eval f)) ∘ immMatrix F w d)
        (fun l u v => by simp [immMatrix, f]) 0 0
      simpa [z] using h2
    rw [hev_entry] at hev
    exact one_ne_zero hev
  have hhom : (imm F w d).IsHomogeneous d := by
    have hprod_hom : ∀ (k : ℕ) (M : Fin k → Matrix (Fin w) (Fin w)
        (MvPolynomial (Fin d × Fin w × Fin w) F)),
        (∀ l a b, (M l a b).IsHomogeneous 1) →
        ∀ a b, ((List.ofFn M).prod a b).IsHomogeneous k := by
      intro k
      induction k with
      | zero =>
        intro M _ a b
        simp only [List.ofFn_zero, List.prod_nil, Matrix.one_apply]
        split_ifs
        · exact MvPolynomial.isHomogeneous_one _ _
        · exact MvPolynomial.isHomogeneous_zero _ _ 0
      | succ k ih =>
        intro M hM a b
        rw [List.ofFn_succ, List.prod_cons, Matrix.mul_apply]
        refine MvPolynomial.IsHomogeneous.sum _ _ _ fun c _ => ?_
        have h1 := (hM 0 a c).mul (ih (fun l => M l.succ) (fun l => hM l.succ) c b)
        simpa [Nat.add_comm] using h1
    exact hprod_hom d (immMatrix F w d) (fun l a b => MvPolynomial.isHomogeneous_X _ _) 0 0
  have hhom_pow : ((imm F w d) ^ q).IsHomogeneous (d * q) := by
    simpa [mul_comm] using hhom.pow q
  exact hhom_pow.totalDegree (pow_ne_zero q hne)

/-- Equivalence indexing the variables of `IMM_{w, d}` by `Fin (d * (w * w))`. -/
@[expose] def immVarEquiv (w d : ℕ) : Fin (d * (w * w)) ≃ Fin d × Fin w × Fin w :=
  finProdFinEquiv.symm.trans (Equiv.prodCongr (Equiv.refl (Fin d)) finProdFinEquiv.symm)

private theorem proj_to_imm_formula_of_char_zero_or_gt_deg_div {F : Type*} [Field F]
    {n m r w d : ℕ} [NeZero w] {f : MvPolynomial (Fin n × Fin m) F}
    (hf_mem : f ∈ determinantalIdeal F n m r) (hf_ne : f ≠ 0)
    (hchar : ringChar F = 0 ∨ f.totalDegree < d * ringChar F)
    (hw : 1 ≤ w) (hd : 1 ≤ d) (hwd : w * (d - 1) + 2 ≤ r)
    {Ψ : SPFormula F⸨X⸩ (n * m)}
    (hΨ_approx : Approximates (rename finProdFinEquiv.symm Ψ.polynomial) f) :
    ∃ Θ : SPFormula F⸨X⸩ (d * (w * w)),
      Θ.productDepth ≤ Ψ.productDepth ∧
      Θ.nodeCount ≤ Ψ.nodeCount * (d * (w * w) + 2) + 2 ∧
      Approximates (rename (immVarEquiv w d) Θ.polynomial) (imm F w d) := by
  -- Step 1: exact-oracle depth-three reduction to `IMM_{w, d}` (or its `p^k`-th power).
  obtain ⟨m₀, P, hm₀, hP_eval⟩ := imm_layeredABP F⸨X⸩ w d
  have himm_abp : InBorderLayeredABP F (Fin d × Fin w × Fin w) r (imm F w d) := by
    refine ⟨m₀, hm₀.trans hwd, P, ?_⟩
    rw [hP_eval]
    have hmap : imm F⸨X⸩ w d = MvPolynomial.map HahnSeries.C (imm F w d) := by
      have hprod_map : ∀ (L : List (Matrix (Fin w) (Fin w)
          (MvPolynomial (Fin d × Fin w × Fin w) F))),
          L.prod.map (MvPolynomial.map (HahnSeries.C : F →+* F⸨X⸩)) =
            (L.map (fun A => A.map (MvPolynomial.map (HahnSeries.C : F →+* F⸨X⸩)))).prod := by
        intro L
        induction L with
        | nil => ext a b; simp [Matrix.one_apply]
        | cons A L ih =>
          simp only [List.prod_cons, List.map_cons, ← ih]
          ext a b; simp [Matrix.mul_apply, map_sum, map_mul]
      unfold imm
      have h1 : MvPolynomial.map (HahnSeries.C : F →+* F⸨X⸩)
          ((List.ofFn (immMatrix F w d)).prod 0 0) =
          ((List.ofFn (immMatrix F w d)).prod.map
            (MvPolynomial.map (HahnSeries.C : F →+* F⸨X⸩))) 0 0 := rfl
      rw [h1, hprod_map, List.map_ofFn]
      have hfn : immMatrix F⸨X⸩ w d =
          (fun A => A.map (MvPolynomial.map (HahnSeries.C : F →+* F⸨X⸩))) ∘ immMatrix F w d := by
        funext l; ext a b; simp [immMatrix]
      rw [hfn]
    rw [hmap]
    exact approximates_of_orderGe_sub (by rw [sub_self]; exact orderGe_zero 1)
  obtain ⟨k, Φ, _, hΦ_exact⟩ := proj_to_small_abp_exact hf_mem hf_ne himm_abp
  -- Step 2: deduce that the target is `imm F w d` itself (no `p^k` power).
  have hΦ_imm : Approximates (Φ.eval (MvPolynomial.map (HahnSeries.C : F →+* F⸨X⸩) f))
      (imm F w d) := by
    by_cases hp0 : ringChar F = 0
    · simpa [hp0] using hΦ_exact
    · have hlt : f.totalDegree < d * ringChar F := hchar.resolve_left hp0
      have hdeg_le : ((imm F w d) ^ ((ringChar F) ^ k)).totalDegree ≤ f.totalDegree := by
        have h1 := totalDegree_le_of_approximates (by simpa [hp0] using hΦ_exact)
        have h2 : (Φ.eval (MvPolynomial.map (HahnSeries.C : F →+* F⸨X⸩) f)).totalDegree ≤
            (MvPolynomial.map (HahnSeries.C : F →+* F⸨X⸩) f).totalDegree := by
          simp only [DepthThreeOracleCircuit.eval_def]
          refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
          · rw [MvPolynomial.totalDegree_C]; exact Nat.zero_le _
          · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
            rw [MvPolynomial.totalDegree_C, zero_add]
            exact totalDegree_aeval_le_of_deg_le_one Φ.bottomForms_deg _
        have h3 : (MvPolynomial.map (HahnSeries.C : F →+* F⸨X⸩) f).totalDegree ≤ f.totalDegree := by
          refine Finset.sup_le fun e he => MvPolynomial.le_totalDegree ?_
          rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_map] at he
          rw [MvPolynomial.mem_support_iff]
          intro h0; exact he (by simp [h0])
        exact (h1.trans h2).trans h3
      rw [totalDegree_imm_pow hw hd ((ringChar F) ^ k)] at hdeg_le
      have hk0 : k = 0 := by
        by_contra hkne
        have hpow : ringChar F ≤ (ringChar F) ^ k := by
          calc ringChar F = (ringChar F) ^ 1 := (pow_one _).symm
            _ ≤ (ringChar F) ^ k :=
              Nat.pow_le_pow_right (Nat.pos_of_ne_zero hp0) (Nat.pos_of_ne_zero hkne)
        have hmul : d * ringChar F ≤ d * (ringChar F) ^ k :=
          Nat.mul_le_mul_left d hpow
        omega
      simpa [hp0, hk0] using hΦ_exact
  -- Step 3: replace exact oracle `f` by approximate oracle `h` lifting `Ψ`.
  obtain ⟨h, hh_eq, hh_approx⟩ := approximates_iff_exists_powerSeries.1 hΨ_approx
  obtain ⟨N, hN, happrox⟩ := DepthThreeOracleCircuit.exact_to_approx hh_approx Φ hΦ_imm
  have hscale_eq :
      MvPolynomial.map ((substDeltaPow F N hN).comp HahnSeries.C) h =
        rename finProdFinEquiv.symm
          (spFormulaMapConst (scaleLaurentSeries F N hN) Ψ).polynomial := by
    rw [substDeltaPow_comp_C_eq_scaleLaurentSeries N hN, ← MvPolynomial.map_map, hh_eq,
      MvPolynomial.map_rename, polynomial_spFormulaMapConst]
  -- Step 4: rename `Φ`'s output variables to `Fin (d * (w * w))` and compose with `Ψ`.
  let Φ' : DepthThreeOracleCircuit F⸨X⸩ (Fin n × Fin m) (Fin (d * (w * w))) :=
    { bottomForms := fun v => rename (immVarEquiv w d).symm (Φ.bottomForms v)
      bottomForms_deg := fun v =>
        (MvPolynomial.totalDegree_rename_le _ _).trans (Φ.bottomForms_deg v)
      topCoeff := Φ.topCoeff
      topConst := Φ.topConst }
  let Ψ' := spFormulaMapConst (scaleLaurentSeries F N hN) Ψ
  let Θ := spFormulaComposeDepthThree Φ' Ψ'
  refine ⟨Θ, ?_, ?_, ?_⟩
  · exact (productDepth_spFormulaComposeDepthThree_le Φ' Ψ').trans
      (by simp [Ψ'])
  · exact (nodeCount_spFormulaComposeDepthThree_le Φ' Ψ').trans
      (by simp [Ψ'])
  · have hΘ_poly : rename (immVarEquiv w d) Θ.polynomial =
        Φ.eval (MvPolynomial.map ((substDeltaPow F N hN).comp HahnSeries.C) h) := by
      rw [polynomial_spFormulaComposeDepthThree, hscale_eq]
      simp only [Φ', DepthThreeOracleCircuit.eval_def, map_add, map_mul, rename_C]
      congr 2
      change ((rename (immVarEquiv w d)).comp
        (aeval (fun v => rename (immVarEquiv w d).symm (Φ.bottomForms v)))) _ =
        aeval Φ.bottomForms _
      congr 1
      apply MvPolynomial.algHom_ext
      intro v
      simp only [AlgHom.comp_apply, aeval_X, MvPolynomial.rename_rename,
        Equiv.self_comp_symm, MvPolynomial.rename_id, AlgHom.id_apply]
    rw [hΘ_poly]
    exact happrox

/-- Lifting a border `SPFormula` for a nonzero polynomial `f ∈ determinantalIdeal F n m r` to a
border `SPFormula` for `IMM_{w, d}` (without any `p^k` Frobenius power!) whenever `char(F) = 0` or
`f.totalDegree < char(F)`. -/
theorem proj_to_imm_formula_of_char_zero_or_gt_deg {F : Type*} [Field F] {n m r w d : ℕ}
    [NeZero w] {f : MvPolynomial (Fin n × Fin m) F}
    (hf_mem : f ∈ determinantalIdeal F n m r) (hf_ne : f ≠ 0)
    (hchar : ringChar F = 0 ∨ f.totalDegree < ringChar F)
    (hw : 1 ≤ w) (hd : 1 ≤ d) (hwd : w * (d - 1) + 2 ≤ r)
    {Ψ : SPFormula F⸨X⸩ (n * m)}
    (hΨ_approx : Approximates (rename finProdFinEquiv.symm Ψ.polynomial) f) :
    ∃ Θ : SPFormula F⸨X⸩ (d * (w * w)),
      Θ.productDepth ≤ Ψ.productDepth ∧
      Θ.nodeCount ≤ Ψ.nodeCount * (d * (w * w) + 2) + 2 ∧
      Approximates (rename (immVarEquiv w d) Θ.polynomial) (imm F w d) :=
  proj_to_imm_formula_of_char_zero_or_gt_deg_div hf_mem hf_ne
    (hchar.imp id fun hlt => lt_of_lt_of_le hlt (Nat.le_mul_of_pos_left _ hd))
    hw hd hwd hΨ_approx

end DetIdealToIMM

/-! ### 3. Lemma `lem:const depth det ideal lb` -/

section DetIdealLowerBound

private theorem two_le_exp_one : (2 : ℝ) ≤ Real.exp 1 := by
  linarith [Real.add_one_le_exp (1 : ℝ)]

theorem exp_neg_five_mul_le (Δ : ℕ) (hΔ : 1 ≤ Δ) :
    Real.exp (-5 * (Δ : ℝ)) ≤ 1 / (8 * (4 : ℝ) ^ Δ) := by
  rw [show -5 * (Δ : ℝ) = -((5 * Δ : ℕ) : ℝ) by push_cast; ring, Real.exp_neg]
  have h1 : (8 : ℝ) * (4 : ℝ) ^ Δ ≤ Real.exp ((5 * Δ : ℕ) : ℝ) := by
    have h2 : (2 : ℝ) ^ (5 * Δ) ≤ Real.exp ((5 * Δ : ℕ) : ℝ) := by
      rw [show ((5 * Δ : ℕ) : ℝ) = ((5 * Δ : ℕ) : ℝ) * 1 by ring, Real.exp_nat_mul]
      exact pow_le_pow_left₀ (by norm_num) two_le_exp_one _
    have h3 : (8 : ℝ) * (4 : ℝ) ^ Δ ≤ (2 : ℝ) ^ (5 * Δ) := by
      rw [show (2 : ℝ) ^ (5 * Δ) = (8 : ℝ) ^ Δ * (4 : ℝ) ^ Δ by
        rw [← mul_pow, show (8 : ℝ) * 4 = 2 ^ 5 by norm_num, ← pow_mul]]
      have h8 : (8 : ℝ) ≤ (8 : ℝ) ^ Δ := by
        simpa using (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 8) hΔ)
      exact mul_le_mul_of_nonneg_right h8 (by positivity)
    exact h3.trans h2
  rw [one_div]
  exact inv_anti₀ (by positivity) h1

theorem exp_neg_ten_mul_bound (Δ : ℕ) (hΔ : 1 ≤ Δ) :
    2 * Real.exp (-10 * (Δ : ℝ)) ≤ Real.exp (-5 * (Δ : ℝ)) / 2 := by
  have hsplit : Real.exp (-10 * (Δ : ℝ)) = Real.exp (-5 * (Δ : ℝ)) * Real.exp (-5 * (Δ : ℝ)) := by
    rw [← Real.exp_add]; ring_nf
  rw [hsplit]
  have hle : Real.exp (-5 * (Δ : ℝ)) ≤ 1 / 4 := by
    refine (exp_neg_five_mul_le Δ hΔ).trans ?_
    have h4 : (4 : ℝ) ≤ (4 : ℝ) ^ Δ := by
      simpa using (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 4) hΔ)
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hpos : 0 ≤ Real.exp (-5 * (Δ : ℝ)) := (Real.exp_pos _).le
  nlinarith

private theorem forty_eight_sq_le_two_pow_half (m : ℕ) (hm : 128 ≤ m) :
    48 * m ^ 2 ≤ 2 ^ (m / 2) := by
  -- Prove by induction on `t = m / 2 ≥ 64`: `48 * (2 * t + 1)^2 ≤ 2 ^ t`.
  have aux : ∀ t : ℕ, 64 ≤ t → 48 * (2 * t + 1) ^ 2 ≤ 2 ^ t := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => norm_num
    | succ t ht ih =>
      have hstep : (2 * (t + 1) + 1) ^ 2 ≤ 2 * (2 * t + 1) ^ 2 := by nlinarith
      calc 48 * (2 * (t + 1) + 1) ^ 2
          ≤ 2 * (48 * (2 * t + 1) ^ 2) := by nlinarith
        _ ≤ 2 * 2 ^ t := Nat.mul_le_mul_left 2 ih
        _ = 2 ^ (t + 1) := by rw [pow_succ']
  have ht : 64 ≤ m / 2 := by omega
  have hm_le : m ≤ 2 * (m / 2) + 1 := by omega
  exact (Nat.mul_le_mul_left 48 (Nat.pow_le_pow_left hm_le 2)).trans (aux (m / 2) ht)

private theorem smCost_le_two_pow (d : ℕ) (hd : 1 ≤ d) :
    SPFormula.smCost d ≤ 2 ^ (6 * (d + 1) * (Nat.log 2 d + 1)) := by
  have hd_le : d + 1 ≤ 2 ^ (Nat.log 2 d + 1) :=
    Nat.lt_pow_succ_log_self (by omega : 1 < 2) d
  have hinner : 2 * (d + 1) ^ 2 ≤ 2 ^ (2 * Nat.log 2 d + 3) := by
    calc 2 * (d + 1) ^ 2
        ≤ 2 * (2 ^ (Nat.log 2 d + 1)) ^ 2 :=
          Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hd_le 2)
      _ = 2 ^ (2 * Nat.log 2 d + 3) := by
          rw [← pow_mul, ← pow_succ']
          congr 1; omega
  have hsm : SPFormula.smCost d = 4 * (2 * (d + 1) ^ 2) ^ (d + 1) := by
    simp [SPFormula.smCost, SPFormula.gadgetCost]; ring
  rw [hsm]
  calc 4 * (2 * (d + 1) ^ 2) ^ (d + 1)
      ≤ 2 ^ 2 * (2 ^ (2 * Nat.log 2 d + 3)) ^ (d + 1) :=
        Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hinner _)
    _ = 2 ^ (2 + (2 * Nat.log 2 d + 3) * (d + 1)) := by
        rw [← pow_mul, ← pow_add]
    _ ≤ 2 ^ (6 * (d + 1) * (Nat.log 2 d + 1)) := by
        refine Nat.pow_le_pow_right (by omega) ?_
        have h1 : 2 ≤ d + 1 := by omega
        nlinarith

private theorem const_depth_det_ideal_lb_formula_sharp_aux {F : Type*} [Field F] {n m r Δ : ℕ}
    {f : MvPolynomial (Fin n × Fin m) F}
    (hf_mem : f ∈ determinantalIdeal F n m r) (hf_ne : f ≠ 0)
    (hchar : ringChar F = 0 ∨ f.totalDegree < Nat.sqrt (Nat.log 2 r) * ringChar F)
    (hΔ : 1 ≤ Δ) (hr_large : 32 * Δ * 4 ^ Δ ≤ Nat.log 2 (Nat.log 2 r))
    {Φ : SPFormula F⸨X⸩ (n * m)} (hΦΔ : Φ.productDepth ≤ Δ)
    (hΦ_approx : Approximates (rename finProdFinEquiv.symm Φ.polynomial) f) :
    (2 : ℝ) ^ ((Nat.log 2 r : ℝ) ^ (1 + 1 / (4 * (4 : ℝ) ^ Δ))) ≤ Φ.nodeCount := by
  set L := Nat.log 2 r
  set d := Nat.sqrt L
  set k := L / 2
  set w := 2 ^ k
  have h4Δ_pos : 4 ≤ 4 ^ Δ := by
    simpa using (Nat.pow_le_pow_right (by omega : 0 < 4) hΔ)
  have hlogL_ge : 128 ≤ Nat.log 2 L := by nlinarith
  have hL_ge_pow : 2 ^ (32 * Δ * 4 ^ Δ) ≤ L := by
    have hL0 : L ≠ 0 := by
      intro h0; simp [h0] at hlogL_ge
    exact (Nat.pow_le_pow_right (by omega) hr_large).trans (Nat.pow_log_le_self 2 hL0)
  have hL_ge_404 : 404 ≤ L := by
    have h9 : 9 ≤ 32 * Δ * 4 ^ Δ := by nlinarith
    exact le_trans (by decide : 404 ≤ 2 ^ 9)
      ((Nat.pow_le_pow_right (by decide : 0 < 2) h9).trans hL_ge_pow)
  have hr_ge : 2 ^ L ≤ r := by
    have hr0 : r ≠ 0 := by
      intro h0; simp [L, h0] at hL_ge_404
    exact Nat.pow_log_le_self 2 hr0
  have hd_ge_pow : 2 ^ (16 * Δ * 4 ^ Δ) ≤ d := by
    rw [Nat.le_sqrt]
    calc 2 ^ (16 * Δ * 4 ^ Δ) * 2 ^ (16 * Δ * 4 ^ Δ)
        = 2 ^ (32 * Δ * 4 ^ Δ) := by rw [← pow_add]; congr 1; ring
      _ ≤ L := hL_ge_pow
  have hd_pos : 1 ≤ d := le_trans (Nat.one_le_two_pow) hd_ge_pow
  have hk_ge_10d : 10 * d ≤ k := by
    have hsq : (20 * d) ^ 2 ≤ (L - 1) ^ 2 := by
      have hd2 : d * d ≤ L := Nat.sqrt_le L
      have hL1 : L - 1 + 1 = L := by omega
      have : 400 * L ≤ (L - 1) ^ 2 := by nlinarith
      nlinarith
    have h20 : 20 * d ≤ L - 1 := by nlinarith
    omega
  have hw_pos : 1 ≤ w := Nat.one_le_two_pow
  have hwd_le_r : w * (d - 1) + 2 ≤ r := by
    have hw2 : 2 ≤ w := by
      have hk1 : 1 ≤ k := by omega
      exact (by norm_num : 2 ≤ 2 ^ 1).trans (Nat.pow_le_pow_right (by omega) hk1)
    have hd_le_w : d ≤ w := by
      have h1 : d ≤ L / 2 := by omega
      have h2 : L / 2 ≤ 2 ^ (L / 2) := Nat.lt_two_pow_self.le
      exact h1.trans h2
    calc w * (d - 1) + 2 ≤ w * (d - 1) + w := Nat.add_le_add_left hw2 _
      _ = w * (d - 1 + 1) := by ring
      _ = w * d := by rw [Nat.sub_add_cancel hd_pos]
      _ ≤ w * w := Nat.mul_le_mul_left w hd_le_w
      _ = 2 ^ (2 * k) := by simp [w, ← pow_add, two_mul]
      _ ≤ 2 ^ L := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ r := hr_ge
  -- Lift `Φ` to a border formula `Θ` for `IMM_{w, d}`.
  have : NeZero w := ⟨by omega⟩
  obtain ⟨Θ, hΘΔ, hΘ_size, hΘ_approx⟩ :=
    proj_to_imm_formula_of_char_zero_or_gt_deg_div hf_mem hf_ne hchar hw_pos hd_pos hwd_le_r
      hΦ_approx
  have hlb := lst_border_lb_formula (immVarEquiv w d) hk_ge_10d le_rfl hΔ
    (hΘΔ.trans hΦΔ) hΘ_approx
  -- Bound `smCost d ^ Δ ≤ 2 ^ k` and `Θ.nodeCount ≤ 2 ^ (3 * k) * Φ.nodeCount`.
  have hsm_le : SPFormula.smCost d ^ Δ ≤ 2 ^ k := by
    have h1 := Nat.pow_le_pow_left (smCost_le_two_pow d hd_pos) Δ
    rw [← pow_mul] at h1
    refine h1.trans (Nat.pow_le_pow_right (by omega) ?_)
    have hlogd : Nat.log 2 d ≤ Nat.log 2 L := Nat.log_mono_right (Nat.sqrt_le_self L)
    have hΔ_le : Δ ≤ Nat.log 2 L := by
      have : 32 * Δ ≤ Nat.log 2 L := by nlinarith
      omega
    have h48 := forty_eight_sq_le_two_pow_half (Nat.log 2 L) hlogL_ge
    have h2half_le_d : 2 ^ (Nat.log 2 L / 2) ≤ d := by
      rw [Nat.le_sqrt, ← pow_add]
      have hL0 : L ≠ 0 := by omega
      exact (Nat.pow_le_pow_right (by omega) (by omega)).trans (Nat.pow_log_le_self 2 hL0)
    have h48d : 48 * (Nat.log 2 L) ^ 2 ≤ d := h48.trans h2half_le_d
    have hprod_le : 6 * (d + 1) * (Nat.log 2 d + 1) * Δ ≤ d * d / 2 := by
      have hlog1 : Nat.log 2 d + 1 ≤ 2 * Nat.log 2 L := by omega
      have hd1 : d + 1 ≤ 2 * d := by omega
      have hmul : 6 * (d + 1) * (Nat.log 2 d + 1) * Δ ≤
          24 * (Nat.log 2 L) ^ 2 * d := by
        calc 6 * (d + 1) * (Nat.log 2 d + 1) * Δ
            ≤ 6 * (2 * d) * (2 * Nat.log 2 L) * Nat.log 2 L := by gcongr
          _ = 24 * (Nat.log 2 L) ^ 2 * d := by ring
      have h48d2 : 48 * (Nat.log 2 L) ^ 2 * d ≤ d * d := Nat.mul_le_mul_right d h48d
      have h2x : 2 * (24 * (Nat.log 2 L) ^ 2 * d) ≤ d * d := by linarith
      have hdiv : 24 * (Nat.log 2 L) ^ 2 * d ≤ d * d / 2 := by omega
      exact hmul.trans hdiv
    have hd2 : d * d ≤ L := Nat.sqrt_le L
    omega
  have hΦ_pos : 1 ≤ Φ.nodeCount := by
    cases Φ with
    | input _ => simp [Formula.nodeCount_input]
    | gate _ _ => simp [Formula.nodeCount_gate]
  have hΘ_le : Θ.nodeCount ≤ 2 ^ (3 * k) * Φ.nodeCount := by
    have hd_w2 : d * (w * w) + 4 ≤ 2 ^ (3 * k) := by
      have hd_lt_w : d + 4 ≤ w := by
        have h1 : d + 4 ≤ L / 2 := by omega
        exact h1.trans Nat.lt_two_pow_self.le
      calc d * (w * w) + 4 ≤ d * (w * w) + 4 * (w * w) := by nlinarith
        _ = (d + 4) * (w * w) := by ring
        _ ≤ w * (w * w) := Nat.mul_le_mul_right _ hd_lt_w
        _ = 2 ^ (3 * k) := by simp [w, ← pow_add]; ring_nf
    calc Θ.nodeCount ≤ Φ.nodeCount * (d * (w * w) + 2) + 2 := hΘ_size
      _ ≤ Φ.nodeCount * (d * (w * w) + 2) + Φ.nodeCount * 2 := by nlinarith
      _ = (d * (w * w) + 4) * Φ.nodeCount := by ring
      _ ≤ 2 ^ (3 * k) * Φ.nodeCount := Nat.mul_le_mul_right _ hd_w2
  -- Combine into `2 ^ (k * (d^(1/(4^Δ - 1)) / 20 - 1/2) - 4 * k) ≤ Φ.nodeCount`.
  have hrhs : (SPFormula.smCost d ^ Δ : ℝ) * Θ.nodeCount ≤ (2 : ℝ) ^ (4 * k : ℝ) * Φ.nodeCount := by
    have hnat : SPFormula.smCost d ^ Δ * Θ.nodeCount ≤ 2 ^ (4 * k) * Φ.nodeCount := by
      calc SPFormula.smCost d ^ Δ * Θ.nodeCount
          ≤ 2 ^ k * (2 ^ (3 * k) * Φ.nodeCount) := Nat.mul_le_mul hsm_le hΘ_le
        _ = 2 ^ (4 * k) * Φ.nodeCount := by rw [← mul_assoc, ← pow_add]; congr 2; omega
    have hR : ((SPFormula.smCost d ^ Δ * Θ.nodeCount : ℕ) : ℝ) ≤
        ((2 ^ (4 * k) * Φ.nodeCount : ℕ) : ℝ) := by exact_mod_cast hnat
    have h2 : (2 : ℝ) ^ (4 * k : ℕ) = (2 : ℝ) ^ (4 * k : ℝ) := by
      rw [← Real.rpow_natCast]; push_cast; rfl
    simpa [Nat.cast_mul, Nat.cast_pow, h2] using hR
  have hcombined : (2 : ℝ) ^ ((k : ℝ) * ((d : ℝ) ^ (1 / ((4 : ℝ) ^ Δ - 1)) / 20 - 9 / 2)) ≤
      Φ.nodeCount := by
    have hmul : (2 : ℝ) ^ ((k : ℝ) * ((d : ℝ) ^ (1 / ((4 : ℝ) ^ Δ - 1)) / 20 - 9 / 2)) *
        (2 : ℝ) ^ (4 * k : ℝ) =
        (2 : ℝ) ^ ((k : ℝ) * ((d : ℝ) ^ (1 / ((4 : ℝ) ^ Δ - 1)) / 20 - 1 / 2)) := by
      rw [← Real.rpow_add two_pos]; congr 1; ring
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (4 * k : ℝ) := Real.rpow_pos_of_pos two_pos _
    exact le_of_mul_le_mul_right (hmul.trans_le ((hlb.trans hrhs).trans_eq (mul_comm _ _))) hpos
  -- Finally show `L ^ (1 + 1 / (4 * 4^Δ)) ≤ k * (d ^ (1 / (4^Δ - 1)) / 20 - 9/2)`.
  refine (Real.rpow_le_rpow_of_exponent_le one_le_two ?_).trans hcombined
  have h4Δ_sub_pos : (0 : ℝ) < (4 : ℝ) ^ Δ - 1 := by
    have : (4 : ℝ) ≤ (4 : ℝ) ^ Δ := by exact_mod_cast h4Δ_pos
    linarith
  have h4Δ_posR : (0 : ℝ) < (4 : ℝ) ^ Δ := by positivity
  have hd_rpow_ge : (2 : ℝ) ^ 16 ≤ (d : ℝ) ^ (1 / ((4 : ℝ) ^ Δ - 1)) := by
    have h1 : (2 : ℝ) ^ ((16 * Δ * 4 ^ Δ : ℕ) : ℝ) ≤ (d : ℝ) := by
      rw [Real.rpow_natCast]
      exact_mod_cast hd_ge_pow
    have h2 : (2 : ℝ) ^ (16 * (4 : ℝ) ^ Δ) ≤ (d : ℝ) := by
      refine le_trans ?_ h1
      refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
      have hΔR : (1 : ℝ) ≤ Δ := by exact_mod_cast hΔ
      push_cast; nlinarith
    have h3 := Real.rpow_le_rpow (by positivity) h2
      (by positivity : (0 : ℝ) ≤ 1 / ((4 : ℝ) ^ Δ - 1))
    rw [← Real.rpow_mul two_pos.le] at h3
    refine le_trans ?_ h3
    rw [← Real.rpow_natCast]
    refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
    rw [mul_one_div, le_div_iff₀ h4Δ_sub_pos]
    push_cast; linarith
  -- Hence `d^(1/(4^Δ - 1)) / 20 - 9/2 ≥ d^(1/(4^Δ - 1)) / 40`.
  have hsub_ge : (d : ℝ) ^ (1 / ((4 : ℝ) ^ Δ - 1)) / 40 ≤
      (d : ℝ) ^ (1 / ((4 : ℝ) ^ Δ - 1)) / 20 - 9 / 2 := by
    have : (180 : ℝ) ≤ (d : ℝ) ^ (1 / ((4 : ℝ) ^ Δ - 1)) := by
      have h216 : (180 : ℝ) ≤ (2 : ℝ) ^ 16 := by norm_num
      exact h216.trans hd_rpow_ge
    linarith
  -- Compare `(L : ℝ) ^ (1 + 1 / (4 * 4^Δ))` with `k * d^(1/(4^Δ - 1)) / 40`.
  have hL_pos : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hk_ge : (L : ℝ) / 3 ≤ k := by
    have : L ≤ 3 * k := by omega
    have hR : (L : ℝ) ≤ 3 * (k : ℝ) := by exact_mod_cast this
    linarith
  have hd_ge_half_sqrt : (L : ℝ) ^ ((1 : ℝ) / 2) / 2 ≤ d := by
    have hsq : L < (d + 1) ^ 2 := by
      have := Nat.lt_succ_sqrt L
      nlinarith
    have hR : (L : ℝ) ≤ ((d + 1 : ℕ) : ℝ) ^ 2 := by exact_mod_cast hsq.le
    have hsqrt : (L : ℝ) ^ ((1 : ℝ) / 2) ≤ (d : ℝ) + 1 := by
      have := Real.rpow_le_rpow (by positivity) hR (by positivity : (0 : ℝ) ≤ 1 / 2)
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at this
      simpa using this
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd_pos
    linarith
  have hd_rpow_L : (L : ℝ) ^ (1 / (2 * (4 : ℝ) ^ Δ)) / 2 ≤
      (d : ℝ) ^ (1 / ((4 : ℝ) ^ Δ - 1)) := by
    have hexp : 1 / ((4 : ℝ) ^ Δ) ≤ 1 / ((4 : ℝ) ^ Δ - 1) :=
      one_div_le_one_div_of_le h4Δ_sub_pos (by linarith)
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd_pos
    have h1 : (d : ℝ) ^ (1 / (4 : ℝ) ^ Δ) ≤ (d : ℝ) ^ (1 / ((4 : ℝ) ^ Δ - 1)) :=
      Real.rpow_le_rpow_of_exponent_le hd1 hexp
    have h2 : ((L : ℝ) ^ ((1 : ℝ) / 2) / 2) ^ (1 / (4 : ℝ) ^ Δ) ≤ (d : ℝ) ^ (1 / (4 : ℝ) ^ Δ) :=
      Real.rpow_le_rpow (by positivity) hd_ge_half_sqrt (by positivity)
    rw [Real.div_rpow (by positivity) (by positivity), ← Real.rpow_mul hL_pos.le] at h2
    have hden : (2 : ℝ) ^ (1 / (4 : ℝ) ^ Δ) ≤ 2 := by
      have h14 : (1 : ℝ) ≤ (4 : ℝ) ^ Δ := one_le_pow₀ (by norm_num)
      have hdiv1 : 1 / (4 : ℝ) ^ Δ ≤ 1 := div_le_one_of_le₀ h14 h4Δ_posR.le
      simpa using Real.rpow_le_rpow_of_exponent_le one_le_two hdiv1
    have hdiv : (L : ℝ) ^ (1 / (2 * (4 : ℝ) ^ Δ)) / 2 ≤
        (L : ℝ) ^ ((1 : ℝ) / 2 * (1 / (4 : ℝ) ^ Δ)) / (2 : ℝ) ^ (1 / (4 : ℝ) ^ Δ) := by
      rw [show (1 : ℝ) / 2 * (1 / (4 : ℝ) ^ Δ) = 1 / (2 * (4 : ℝ) ^ Δ) by ring]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) hden
    exact hdiv.trans (h2.trans h1)
  have h240_le : (240 : ℝ) ≤ (L : ℝ) ^ (1 / (4 * (4 : ℝ) ^ Δ)) := by
    have h1 : (2 : ℝ) ^ (32 * (4 : ℝ) ^ Δ) ≤ L := by
      have hnat : (2 : ℝ) ^ ((32 * Δ * 4 ^ Δ : ℕ) : ℝ) ≤ L := by
        rw [Real.rpow_natCast]
        exact_mod_cast hL_ge_pow
      refine le_trans ?_ hnat
      refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
      have hΔR : (1 : ℝ) ≤ Δ := by exact_mod_cast hΔ
      push_cast; nlinarith
    have h2 := Real.rpow_le_rpow (by positivity) h1
      (by positivity : (0 : ℝ) ≤ 1 / (4 * (4 : ℝ) ^ Δ))
    rw [← Real.rpow_mul two_pos.le] at h2
    have hsimp : 32 * (4 : ℝ) ^ Δ * (1 / (4 * (4 : ℝ) ^ Δ)) = 8 := by field_simp; ring
    rw [hsimp] at h2
    have h256 : (240 : ℝ) ≤ (2 : ℝ) ^ (8 : ℝ) := by norm_num
    exact h256.trans h2
  calc (L : ℝ) ^ (1 + 1 / (4 * (4 : ℝ) ^ Δ))
      = (L : ℝ) * (L : ℝ) ^ (1 / (4 * (4 : ℝ) ^ Δ)) := by
        rw [Real.rpow_add hL_pos, Real.rpow_one]
    _ = ((L : ℝ) / 240) * (240 * (L : ℝ) ^ (1 / (4 * (4 : ℝ) ^ Δ))) := by ring
    _ ≤ ((L : ℝ) / 240) * ((L : ℝ) ^ (1 / (4 * (4 : ℝ) ^ Δ)) *
        (L : ℝ) ^ (1 / (4 * (4 : ℝ) ^ Δ))) := by
        gcongr
    _ = ((L : ℝ) / 240) * (L : ℝ) ^ (1 / (2 * (4 : ℝ) ^ Δ)) := by
        rw [← Real.rpow_add hL_pos]
        congr 2; ring
    _ = ((L : ℝ) / 3) * (((L : ℝ) ^ (1 / (2 * (4 : ℝ) ^ Δ)) / 2) / 40) := by ring
    _ ≤ (k : ℝ) * ((d : ℝ) ^ (1 / ((4 : ℝ) ^ Δ - 1)) / 40) := by
        gcongr
    _ ≤ (k : ℝ) * ((d : ℝ) ^ (1 / ((4 : ℝ) ^ Δ - 1)) / 20 - 9 / 2) := by
        gcongr

/-- Strong formula lower bound for nonzero elements of `determinantalIdeal F n m r`, with
explicit exponent `1 + 1 / (4 * 4^Δ)` whenever `32 * Δ * 4^Δ ≤ Nat.log 2 (Nat.log 2 r)`. -/
theorem const_depth_det_ideal_lb_formula_sharp {F : Type*} [Field F] {n m r Δ : ℕ}
    {f : MvPolynomial (Fin n × Fin m) F}
    (hf_mem : f ∈ determinantalIdeal F n m r) (hf_ne : f ≠ 0)
    (hchar : ringChar F = 0 ∨ f.totalDegree < ringChar F)
    (hΔ : 1 ≤ Δ) (hr_large : 32 * Δ * 4 ^ Δ ≤ Nat.log 2 (Nat.log 2 r))
    {Φ : SPFormula F⸨X⸩ (n * m)} (hΦΔ : Φ.productDepth ≤ Δ)
    (hΦ_approx : Approximates (rename finProdFinEquiv.symm Φ.polynomial) f) :
    (2 : ℝ) ^ ((Nat.log 2 r : ℝ) ^ (1 + 1 / (4 * (4 : ℝ) ^ Δ))) ≤ Φ.nodeCount := by
  have hd_pos : 1 ≤ Nat.sqrt (Nat.log 2 r) := by
    have h4 : 4 ≤ 4 ^ Δ := by simpa using (Nat.pow_le_pow_right (by omega : 0 < 4) hΔ)
    have hlogL : 1 ≤ Nat.log 2 (Nat.log 2 r) := by nlinarith
    have hL0 : Nat.log 2 r ≠ 0 := by intro h0; simp [h0] at hlogL
    exact Nat.sqrt_pos.2 (Nat.pos_of_ne_zero hL0)
  exact const_depth_det_ideal_lb_formula_sharp_aux hf_mem hf_ne
    (hchar.imp id fun hlt => lt_of_lt_of_le hlt (Nat.le_mul_of_pos_left _ hd_pos))
    hΔ hr_large hΦΔ hΦ_approx

/-- **Lemma `lem:const depth det ideal lb` (formula form)** (Andrews–Forbes §6.2):
with universal constant `c = 5`, any product-depth-`Δ` border formula for a nonzero polynomial
`f ∈ determinantalIdeal F n m r` (with `char(F) = 0` or `deg(f) < char(F)`) has node count at
least `2 ^ ((log_2 r) ^ (1 + exp(-5 * Δ)))`. -/
theorem const_depth_det_ideal_lb_formula {F : Type*} [Field F] {n m r Δ : ℕ}
    {f : MvPolynomial (Fin n × Fin m) F}
    (hf_mem : f ∈ determinantalIdeal F n m r) (hf_ne : f ≠ 0)
    (hchar : ringChar F = 0 ∨ f.totalDegree < ringChar F)
    (hΔ : 1 ≤ Δ) (hr_large : 32 * Δ * 4 ^ Δ ≤ Nat.log 2 (Nat.log 2 r))
    {Φ : SPFormula F⸨X⸩ (n * m)} (hΦΔ : Φ.productDepth ≤ Δ)
    (hΦ_approx : Approximates (rename finProdFinEquiv.symm Φ.polynomial) f) :
    (2 : ℝ) ^ ((Nat.log 2 r : ℝ) ^ (1 + Real.exp (-5 * (Δ : ℝ)))) ≤ Φ.nodeCount := by
  refine le_trans ?_ (const_depth_det_ideal_lb_formula_sharp hf_mem hf_ne hchar hΔ hr_large
    hΦΔ hΦ_approx)
  have hL1 : (1 : ℝ) ≤ Nat.log 2 r := by
    have h4 : 4 ≤ 4 ^ Δ := by simpa using (Nat.pow_le_pow_right (by omega : 0 < 4) hΔ)
    have hlog_pos : 1 ≤ Nat.log 2 (Nat.log 2 r) := by nlinarith
    have hL0 : Nat.log 2 r ≠ 0 := by intro h0; simp [h0] at hlog_pos
    exact_mod_cast Nat.pos_of_ne_zero hL0
  refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
  refine Real.rpow_le_rpow_of_exponent_le hL1 ?_
  have h1 := exp_neg_five_mul_le Δ hΔ
  have h2 : (1 : ℝ) / (8 * (4 : ℝ) ^ Δ) ≤ 1 / (4 * (4 : ℝ) ^ Δ) := by
    exact one_div_le_one_div_of_le (by positivity)
      (by linarith [show (0 : ℝ) < (4 : ℝ) ^ Δ by positivity])
  linarith

private theorem const_depth_det_ideal_lb_circuit_of_mul_char {F : Type*} [Field F]
    {n m r Δ : ℕ} {f : MvPolynomial (Fin n × Fin m) F}
    (hf_mem : f ∈ determinantalIdeal F n m r) (hf_ne : f ≠ 0)
    (hchar : ringChar F = 0 ∨ f.totalDegree < Nat.sqrt (Nat.log 2 r) * ringChar F)
    (hΔ : 1 ≤ Δ) (hr_large : 32 * Δ * 4 ^ Δ ≤ Nat.log 2 (Nat.log 2 r))
    {C : SPCircuit F⸨X⸩ (n * m)} (hC : C.IsSimple) (hCΔ : C.productDepth ≤ Δ)
    (hC_approx : Approximates (rename finProdFinEquiv.symm C.polynomial) f) :
    (2 : ℝ) ^ ((Nat.log 2 r : ℝ) ^ (1 + Real.exp (-5 * (Δ : ℝ)))) ≤
      (C.size + n * m + 1 : ℝ) := by
  set L := Nat.log 2 r
  have hsharp := const_depth_det_ideal_lb_formula_sharp_aux hf_mem hf_ne hchar hΔ hr_large
    ((SPCircuit.productDepth_toSPFormula_le C).trans hCΔ)
    (by simpa [SPCircuit.polynomial_toSPFormula] using hC_approx)
  have hnode : (C.toSPFormula.nodeCount : ℝ) ≤ (C.size + n * m + 1 : ℝ) ^ (2 * Δ + 1) := by
    exact_mod_cast (SPCircuit.nodeCount_toSPFormula_le hC).trans
      (Nat.pow_le_pow_right (Nat.succ_pos _) (by omega))
  have hpow : (2 : ℝ) ^ ((L : ℝ) ^ (1 + 1 / (4 * (4 : ℝ) ^ Δ))) ≤
      (C.size + n * m + 1 : ℝ) ^ (2 * Δ + 1 : ℕ) := hsharp.trans hnode
  -- Take the `(2 * Δ + 1)`-th root.
  have hroot : (2 : ℝ) ^ ((L : ℝ) ^ (1 + 1 / (4 * (4 : ℝ) ^ Δ)) / (2 * Δ + 1 : ℝ)) ≤
      (C.size + n * m + 1 : ℝ) := by
    have hpos : (0 : ℝ) < 2 * Δ + 1 := by positivity
    have h1 := Real.rpow_le_rpow (by positivity) hpow
      (by positivity : (0 : ℝ) ≤ 1 / (2 * Δ + 1 : ℝ))
    rw [← Real.rpow_mul two_pos.le,
        ← Real.rpow_natCast ((C.size + n * m + 1 : ℝ)),
        ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ C.size + n * m + 1)] at h1
    have hcancel : ((2 * Δ + 1 : ℕ) : ℝ) * (1 / (2 * (Δ : ℝ) + 1)) = 1 := by
      push_cast; field_simp
    rw [hcancel, Real.rpow_one] at h1
    simpa [div_eq_mul_inv] using h1
  refine (Real.rpow_le_rpow_of_exponent_le one_le_two ?_).trans hroot
  -- Show `(L : ℝ) ^ (1 + exp(-5 * Δ)) ≤ L ^ (1 + 1 / (4 * 4^Δ)) / (2 * Δ + 1)`.
  have h4Δ_pos : 4 ≤ 4 ^ Δ := by
    simpa using (Nat.pow_le_pow_right (by omega : 0 < 4) hΔ)
  have hL_ge_pow : 2 ^ (32 * Δ * 4 ^ Δ) ≤ L := by
    have hlog_pos : 1 ≤ Nat.log 2 L := by nlinarith
    have hL0 : L ≠ 0 := by intro h0; simp [h0] at hlog_pos
    exact (Nat.pow_le_pow_right (by omega) hr_large).trans (Nat.pow_log_le_self 2 hL0)
  have hL_pos : (0 : ℝ) < L := by
    have : 1 ≤ 2 ^ (32 * Δ * 4 ^ Δ) := Nat.one_le_two_pow
    exact_mod_cast (this.trans hL_ge_pow)
  have hL1 : (1 : ℝ) ≤ L := by
    have : 1 ≤ 2 ^ (32 * Δ * 4 ^ Δ) := Nat.one_le_two_pow
    exact_mod_cast (this.trans hL_ge_pow)
  have hden_le : (2 * Δ + 1 : ℝ) ≤ (L : ℝ) ^ (1 / (8 * (4 : ℝ) ^ Δ)) := by
    have h1 : (2 : ℝ) ^ (32 * (Δ : ℝ) * (4 : ℝ) ^ Δ) ≤ L := by
      have hnat : (2 : ℝ) ^ ((32 * Δ * 4 ^ Δ : ℕ) : ℝ) ≤ L := by
        rw [Real.rpow_natCast]
        exact_mod_cast hL_ge_pow
      simpa [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hnat
    have h2 := Real.rpow_le_rpow (by positivity) h1
      (by positivity : (0 : ℝ) ≤ 1 / (8 * (4 : ℝ) ^ Δ))
    rw [← Real.rpow_mul two_pos.le] at h2
    have hsimp : 32 * (Δ : ℝ) * (4 : ℝ) ^ Δ * (1 / (8 * (4 : ℝ) ^ Δ)) = 4 * Δ := by
      field_simp; ring
    rw [hsimp] at h2
    refine le_trans ?_ h2
    have hnat_le : 2 * Δ + 1 ≤ 2 ^ (4 * Δ) := by
      have h4 : ∀ t : ℕ, 2 * t + 1 ≤ 2 ^ (2 * t) := by
        intro t
        induction t with
        | zero => norm_num
        | succ d ih =>
          rw [show 2 * (d + 1) = 2 * d + 2 by omega, pow_add, show 2 ^ 2 = 4 by norm_num]
          omega
      exact (h4 Δ).trans (Nat.pow_le_pow_right (by omega) (by omega))
    have hR : ((2 * Δ + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((4 * Δ : ℕ) : ℝ) := by
      rw [Real.rpow_natCast]
      exact_mod_cast hnat_le
    simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using hR
  rw [le_div_iff₀ (by positivity)]
  calc (L : ℝ) ^ (1 + Real.exp (-5 * (Δ : ℝ))) * (2 * Δ + 1)
      ≤ (L : ℝ) ^ (1 + 1 / (8 * (4 : ℝ) ^ Δ)) * (L : ℝ) ^ (1 / (8 * (4 : ℝ) ^ Δ)) := by
        gcongr
        exact exp_neg_five_mul_le Δ hΔ
    _ = (L : ℝ) ^ (1 + 1 / (4 * (4 : ℝ) ^ Δ)) := by
        rw [← Real.rpow_add hL_pos]; congr 1; ring

/-- **Lemma `lem:const depth det ideal lb` (simple circuit form)** (Andrews–Forbes §6.2):
with universal constant `c = 5`, any simple product-depth-`Δ` border `ΣΠ` circuit `C` for a nonzero
polynomial `f ∈ determinantalIdeal F n m r` (with `char(F) = 0` or `deg(f) < char(F)`) satisfies
`2 ^ ((log_2 r) ^ (1 + exp(-5 * Δ))) ≤ C.size + n * m + 1`. -/
theorem const_depth_det_ideal_lb_circuit {F : Type*} [Field F] {n m r Δ : ℕ}
    {f : MvPolynomial (Fin n × Fin m) F}
    (hf_mem : f ∈ determinantalIdeal F n m r) (hf_ne : f ≠ 0)
    (hchar : ringChar F = 0 ∨ f.totalDegree < ringChar F)
    (hΔ : 1 ≤ Δ) (hr_large : 32 * Δ * 4 ^ Δ ≤ Nat.log 2 (Nat.log 2 r))
    {C : SPCircuit F⸨X⸩ (n * m)} (hC : C.IsSimple) (hCΔ : C.productDepth ≤ Δ)
    (hC_approx : Approximates (rename finProdFinEquiv.symm C.polynomial) f) :
    (2 : ℝ) ^ ((Nat.log 2 r : ℝ) ^ (1 + Real.exp (-5 * (Δ : ℝ)))) ≤
      (C.size + n * m + 1 : ℝ) := by
  have hd_pos : 1 ≤ Nat.sqrt (Nat.log 2 r) := by
    have h4 : 4 ≤ 4 ^ Δ := by simpa using (Nat.pow_le_pow_right (by omega : 0 < 4) hΔ)
    have hlogL : 1 ≤ Nat.log 2 (Nat.log 2 r) := by nlinarith
    have hL0 : Nat.log 2 r ≠ 0 := by intro h0; simp [h0] at hlogL
    exact Nat.sqrt_pos.2 (Nat.pos_of_ne_zero hL0)
  exact const_depth_det_ideal_lb_circuit_of_mul_char hf_mem hf_ne
    (hchar.imp id fun hlt => lt_of_lt_of_le hlt (Nat.le_mul_of_pos_left _ hd_pos))
    hΔ hr_large hC hCΔ hC_approx

end DetIdealLowerBound

/-! ### 4. Lemma `lem:small depth matrix generator` -/

section SmallDepthMatrixGen

/-- Explicit rank parameter `r` for `lem:small depth matrix generator` with universal constant
`c = 10`: `matrixGenRank s Δ = 2 ^ ⌈(log_2 s + 1) ^ (1 - exp(-10 * Δ))⌉`. -/
@[expose] noncomputable def matrixGenRank (s Δ : ℕ) : ℕ :=
  2 ^ Nat.ceil (((Nat.log 2 s + 1 : ℕ) : ℝ) ^ (1 - Real.exp (-10 * (Δ : ℝ))))

theorem one_le_matrixGenRank (s Δ : ℕ) : 1 ≤ matrixGenRank s Δ :=
  Nat.one_le_two_pow

theorem log_matrixGenRank (s Δ : ℕ) :
    Nat.log 2 (matrixGenRank s Δ) =
      Nat.ceil (((Nat.log 2 s + 1 : ℕ) : ℝ) ^ (1 - Real.exp (-10 * (Δ : ℝ)))) := by
  unfold matrixGenRank
  exact Nat.log_pow (by omega : 1 < 2) _

/-- **Lemma `lem:small depth matrix generator`** (Andrews–Forbes §6.2):
with universal constant `c = 10`, let `r = matrixGenRank s Δ` (so
`r = 2 ^ ⌈(log_2 s + 1) ^ (1 - exp(-10 * Δ))⌉`). Over any field `F` with `char(F) = 0` or
`s ^ Δ < char(F)`, for any `n ≤ s` and `M = ceilSqrt n`, whenever `s` is
large enough that `32 * Δ * 4 ^ Δ ≤ Nat.log 2 (Nat.log 2 r)` and
`4 ≤ (log_2 s + 1) ^ (exp(-5 * Δ) / 2)`, the degree-2 generator
`rectMatMulGen F M (r - 1) n (le_ceilSqrt_sq n)` is a hitting set generator for
`borderSPCircuitClass F n s Δ`. -/
theorem small_depth_matrix_generator {F : Type*} [Field F] {n s Δ : ℕ}
    (hΔ : 1 ≤ Δ) (hn1 : 1 ≤ n) (hns : n ≤ s)
    (hchar : ringChar F = 0 ∨ s ^ Δ < ringChar F)
    (hr_large : 32 * Δ * 4 ^ Δ ≤ Nat.log 2 (Nat.log 2 (matrixGenRank s Δ)))
    (hs_large : (4 : ℝ) ≤ ((Nat.log 2 s + 1 : ℕ) : ℝ) ^ (Real.exp (-5 * (Δ : ℝ)) / 2)) :
    IsHittingSetGenerator (borderSPCircuitClass F n s Δ)
      (rectMatMulGen F (ceilSqrt n) (matrixGenRank s Δ - 1) n (le_ceilSqrt_sq n)) := by
  intro f hf_mem hf_ne hvanish
  rcases hf_mem with ⟨C, hC_simple, hC_size, hC_depth, hC_approx⟩
  set M := ceilSqrt n
  set r := matrixGenRank s Δ
  have hn_le_M2 : n ≤ M * M := le_ceilSqrt_sq n
  -- Pad `f` from `Fin n` to `Fin M × Fin M` by embedding `i : Fin n ↦ finProdFinEquiv.symm ⟨i, _⟩`.
  let emb : Fin n → Fin (M * M) := fun i => ⟨i.1, lt_of_lt_of_le i.2 hn_le_M2⟩
  let fPad : MvPolynomial (Fin M × Fin M) F :=
    rename (fun i : Fin n => finProdFinEquiv.symm (emb i)) f
  -- 1. `fPad` is nonzero (injective variable renaming).
  have hemb_inj : Function.Injective (fun i : Fin n => finProdFinEquiv.symm (emb i)) := by
    intro i j hij
    have h1 := finProdFinEquiv.symm.injective hij
    exact Fin.ext (by simpa [emb] using congrArg Fin.val h1)
  have hfPad_ne : fPad ≠ 0 := by
    intro h0
    exact hf_ne ((MvPolynomial.rename_injective _ hemb_inj) (by simpa [fPad] using h0))
  -- 2. `fPad` vanishes on `matrixGenerator M M (r - 1) F`, so `fPad ∈ determinantalIdeal F M M r`.
  have hfPad_vanish : aeval (matrixGenerator M M (r - 1) F) fPad = 0 := by
    have h1 : rename (rectMatMulVarEquiv M (r - 1))
        (aeval (matrixGenerator M M (r - 1) F) fPad) = 0 := by
      rw [← hvanish]
      change ((rename (rectMatMulVarEquiv M (r - 1))).comp
        ((aeval (matrixGenerator M M (r - 1) F)).comp
          (rename (fun i : Fin n => finProdFinEquiv.symm (emb i))))) f =
        aeval (rectMatMulGen F M (r - 1) n hn_le_M2) f
      congr 1
      apply MvPolynomial.algHom_ext
      intro i
      simp only [AlgHom.comp_apply, rename_X, aeval_X]
      exact (rectMatMulGen_eq_rename_matrixGenerator F hn_le_M2 i).symm
    exact MvPolynomial.rename_injective _ (rectMatMulVarEquiv M (r - 1)).injective
      (by simpa using h1)
  have hr1 : 1 ≤ r := one_le_matrixGenRank s Δ
  have hfPad_mem : fPad ∈ determinantalIdeal F M M r := by
    have hmem := (aeval_matrixGenerator_eq_zero_iff (n := M) (m := M) (r := r - 1) fPad).1
      hfPad_vanish
    rwa [Nat.sub_add_cancel hr1] at hmem
  -- 3. Pad `C` from `Fin n` inputs to `Fin (M * M)` inputs via wiring `W`.
  let W : Circuit (sigmaPiSignature F⸨X⸩) (M * M) n :=
    Circuit.wiring (sigmaPiSignature F⸨X⸩) (fun i : Fin n => emb i)
  let CPad : SPCircuit F⸨X⸩ (M * M) := C.comp W
  have hW_out_inj : Function.Injective W.outputs := by
    intro i j h
    exact Fin.ext (by simpa [W, Circuit.wiring, emb] using congrArg Fin.val (Wire.input.inj h))
  have hCPad_simple : CPad.IsSimple :=
    isSimpleMulti_comp hC_simple (fun k => Fin.elim0 k) hW_out_inj
  have hCPad_size : CPad.size = C.size := by simp [CPad, W, Circuit.wiring]
  have hCPad_depth : CPad.productDepth ≤ Δ := by
    have hW_depth : W.depthWith SigmaPiOp.mulCost = 0 := by
      refine Nat.eq_zero_of_le_zero ((Circuit.depthWith_le_iff _ _).2 fun i => ?_)
      rfl
    change Circuit.depthWith SigmaPiOp.mulCost (C.comp W) ≤ Δ
    have hcomp := Circuit.depthWith_comp_le SigmaPiOp.mulCost C W
    rw [hW_depth, add_zero] at hcomp
    exact hcomp.trans hC_depth
  have hCPad_poly : rename finProdFinEquiv.symm CPad.polynomial =
      rename (fun i : Fin n => finProdFinEquiv.symm (emb i)) C.polynomial := by
    have heval : CPad.polynomial = rename emb C.polynomial := by
      change (C.comp W).eval (sigmaPiInterpretationWith F⸨X⸩ MvPolynomial.C) X 0 = _
      rw [Circuit.eval_comp]
      have hWev : W.eval (sigmaPiInterpretationWith F⸨X⸩ MvPolynomial.C) X =
          fun i : Fin n => (X (emb i) : MvPolynomial (Fin (M * M)) F⸨X⸩) := rfl
      rw [hWev]
      have hpres : ∀ (op : SigmaPiOp F⸨X⸩) (args : Fin op.arity → MvPolynomial (Fin n) F⸨X⸩),
          rename emb (sigmaPiInterpretationWith F⸨X⸩ MvPolynomial.C op args) =
            sigmaPiInterpretationWith F⸨X⸩ MvPolynomial.C op (fun a => rename emb (args a)) := by
        intro op args
        cases op with
        | add _ d => simp [sigmaPiInterpretationWith, map_sum, map_mul]
        | mul _ => simp [sigmaPiInterpretationWith, map_prod]
        | const a => simp [sigmaPiInterpretationWith]
      have hmap := congrFun (C.map_eval ⟨rename emb, hpres⟩ X) 0
      have hX : (rename emb ∘ (X : Fin n → MvPolynomial (Fin n) F⸨X⸩)) =
          fun i => X (emb i) := by funext i; simp
      rw [hX] at hmap
      exact hmap.symm
    rw [heval, MvPolynomial.rename_rename]
    rfl
  have hCPad_approx : Approximates (rename finProdFinEquiv.symm CPad.polynomial) fPad := by
    rw [hCPad_poly]
    exact approximates_rename _ hC_approx
  -- 4. Degree bound `fPad.totalDegree ≤ (2 * s) ^ Δ < Nat.sqrt (Nat.log 2 r) * ringChar F`.
  have hfPad_deg : fPad.totalDegree ≤ (2 * s) ^ Δ := by
    have hbase : C.size + n ≤ 2 * s := by omega
    calc fPad.totalDegree ≤ f.totalDegree := MvPolynomial.totalDegree_rename_le _ _
      _ ≤ C.polynomial.totalDegree := totalDegree_le_of_approximates hC_approx
      _ ≤ (C.size + n) ^ C.productDepth := totalDegree_spCircuit_polynomial_le hC_simple
      _ ≤ (2 * s) ^ C.productDepth := Nat.pow_le_pow_left hbase _
      _ ≤ (2 * s) ^ Δ := Nat.pow_le_pow_right (by omega : 0 < 2 * s) hC_depth
  have h2Δ_le_sqrt : 2 ^ Δ ≤ Nat.sqrt (Nat.log 2 r) := by
    set L := Nat.log 2 r
    have h4Δ_pos : 4 ≤ 4 ^ Δ := by simpa using (Nat.pow_le_pow_right (by omega : 0 < 4) hΔ)
    have hlogL_ge : 128 ≤ Nat.log 2 L := by nlinarith
    have hL_ge_pow : 2 ^ (32 * Δ * 4 ^ Δ) ≤ L := by
      have hL0 : L ≠ 0 := by intro h0; simp [h0] at hlogL_ge
      exact (Nat.pow_le_pow_right (by omega) hr_large).trans (Nat.pow_log_le_self 2 hL0)
    have hd_ge_pow : 2 ^ (16 * Δ * 4 ^ Δ) ≤ Nat.sqrt L := by
      rw [Nat.le_sqrt]
      calc 2 ^ (16 * Δ * 4 ^ Δ) * 2 ^ (16 * Δ * 4 ^ Δ)
          = 2 ^ (32 * Δ * 4 ^ Δ) := by rw [← pow_add]; congr 1; ring
        _ ≤ L := hL_ge_pow
    exact (Nat.pow_le_pow_right (by omega) (by nlinarith)).trans hd_ge_pow
  have hchar_f : ringChar F = 0 ∨ fPad.totalDegree < Nat.sqrt (Nat.log 2 r) * ringChar F :=
    hchar.imp id fun hlt => by
      have hmul_lt : 2 ^ Δ * s ^ Δ < 2 ^ Δ * ringChar F :=
        Nat.mul_lt_mul_of_pos_left hlt (Nat.two_pow_pos Δ)
      have hmul_le : 2 ^ Δ * ringChar F ≤ Nat.sqrt (Nat.log 2 r) * ringChar F :=
        Nat.mul_le_mul_right _ h2Δ_le_sqrt
      rw [mul_pow] at hfPad_deg
      exact lt_of_le_of_lt hfPad_deg (lt_of_lt_of_le hmul_lt hmul_le)
  -- 5. Apply `const_depth_det_ideal_lb_circuit_of_mul_char` and contradict `C.size ≤ s`.
  have hlb := const_depth_det_ideal_lb_circuit_of_mul_char hfPad_mem hfPad_ne hchar_f hΔ hr_large
    hCPad_simple hCPad_depth hCPad_approx
  rw [hCPad_size] at hlb
  -- Bound `C.size + M * M + 1 ≤ 6 * s`.
  have hM2_le : M * M ≤ 4 * n := by
    have hM : M ≤ Nat.sqrt n + 1 := ceilSqrt_le_sqrt_add_one n
    have hsq : Nat.sqrt n * Nat.sqrt n ≤ n := Nat.sqrt_le n
    have h1 : Nat.sqrt n ≤ n := Nat.sqrt_le_self n
    nlinarith
  have hupper : (C.size + M * M + 1 : ℝ) ≤ 6 * s := by
    have : C.size + M * M + 1 ≤ 6 * s := by omega
    exact_mod_cast this
  -- Show `6 * s < 2 ^ ((Nat.log 2 r : ℝ) ^ (1 + exp(-5 * Δ)))`.
  set B : ℝ := ((Nat.log 2 s + 1 : ℕ) : ℝ)
  have hB1 : (1 : ℝ) ≤ B := by
    dsimp only [B]
    exact_mod_cast Nat.succ_pos (Nat.log 2 s)
  have hlogr_ge : B ^ (1 - Real.exp (-10 * (Δ : ℝ))) ≤ (Nat.log 2 r : ℝ) := by
    rw [log_matrixGenRank]
    exact Nat.le_ceil _
  have hexp_ge : 1 + Real.exp (-5 * (Δ : ℝ)) / 2 ≤
      (1 - Real.exp (-10 * (Δ : ℝ))) * (1 + Real.exp (-5 * (Δ : ℝ))) := by
    have h1 := exp_neg_ten_mul_bound Δ hΔ
    have h2 : Real.exp (-5 * (Δ : ℝ)) ≤ 1 := by
      refine (exp_neg_five_mul_le Δ hΔ).trans ?_
      have : (1 : ℝ) ≤ 8 * (4 : ℝ) ^ Δ := by
        have : (1 : ℝ) ≤ (4 : ℝ) ^ Δ := one_le_pow₀ (by norm_num)
        linarith
      exact div_le_one_of_le₀ this (by positivity)
    have hpos10 : 0 ≤ Real.exp (-10 * (Δ : ℝ)) := (Real.exp_pos _).le
    nlinarith
  have h4B_le : 4 * B ≤ (Nat.log 2 r : ℝ) ^ (1 + Real.exp (-5 * (Δ : ℝ))) := by
    calc 4 * B = B * 4 := by ring
      _ ≤ B * B ^ (Real.exp (-5 * (Δ : ℝ)) / 2) := by
          exact mul_le_mul_of_nonneg_left hs_large (by positivity)
      _ = B ^ (1 + Real.exp (-5 * (Δ : ℝ)) / 2) := by
          rw [Real.rpow_add (by positivity), Real.rpow_one]
      _ ≤ B ^ ((1 - Real.exp (-10 * (Δ : ℝ))) * (1 + Real.exp (-5 * (Δ : ℝ)))) :=
          Real.rpow_le_rpow_of_exponent_le hB1 hexp_ge
      _ = (B ^ (1 - Real.exp (-10 * (Δ : ℝ)))) ^ (1 + Real.exp (-5 * (Δ : ℝ))) :=
          Real.rpow_mul (by positivity) _ _
      _ ≤ (Nat.log 2 r : ℝ) ^ (1 + Real.exp (-5 * (Δ : ℝ))) :=
          Real.rpow_le_rpow (by positivity) hlogr_ge (by positivity)
  have h6s_lt : (6 * s : ℝ) < (2 : ℝ) ^ (4 * B) := by
    have hs_lt : (s : ℝ) < (2 : ℝ) ^ B := by
      have hnat : s < 2 ^ (Nat.log 2 s + 1) := Nat.lt_pow_succ_log_self (by omega : 1 < 2) s
      have hR : (s : ℝ) < (2 : ℝ) ^ ((Nat.log 2 s + 1 : ℕ) : ℝ) := by
        rw [Real.rpow_natCast]
        exact_mod_cast hnat
      simpa [B] using hR
    have h2B_ge : (2 : ℝ) ≤ (2 : ℝ) ^ B := by
      simpa using Real.rpow_le_rpow_of_exponent_le one_le_two hB1
    have h4B : (2 : ℝ) ^ (4 * B) = ((2 : ℝ) ^ B) ^ 4 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]; congr 1; ring
    rw [h4B]
    have h6 : (6 : ℝ) ≤ ((2 : ℝ) ^ B) ^ 3 := by
      have : (2 : ℝ) ^ 3 ≤ ((2 : ℝ) ^ B) ^ 3 := pow_le_pow_left₀ (by norm_num) h2B_ge 3
      linarith
    have hs_nonneg : (0 : ℝ) ≤ s := by positivity
    nlinarith
  have hcontra : (6 * s : ℝ) < (2 : ℝ) ^ ((Nat.log 2 r : ℝ) ^ (1 + Real.exp (-5 * (Δ : ℝ)))) :=
    lt_of_lt_of_le h6s_lt (Real.rpow_le_rpow_of_exponent_le one_le_two h4B_le)
  linarith

end SmallDepthMatrixGen

end Papers.arxiv_2112_00792
