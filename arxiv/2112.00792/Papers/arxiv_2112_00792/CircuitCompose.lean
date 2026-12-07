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

public import CslibFrontier.Computability.Circuit.Arithmetic.SPCircuit
public import CslibFrontier.Computability.Circuit.CompositionDepth
public import Papers.arxiv_2112_00792.DeterminantalHardness
public import Papers.arxiv_2112_00792.FastRectMatMul

import Papers.arxiv_2112_00792.BorderLST
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Arithmetic Formula and Circuit Composition Infrastructure

Shared composition, degree-bound, homogeneity, base-change, and matrix-generator circuit
constructions used across Sections 6.2 (`LowDepthPIT`), 7 (`FormulaPIT`), and 8 (`IPS`) of
Andrews and Forbes (`arXiv:2112.00792`).
-/

public section

namespace Papers.arxiv_2112_00792

open MvPolynomial Cslib.Circuits Cslib.Circuits.Arithmetic
open scoped LaurentSeries

/-! ### 1. Constant Base-Change and Degree Bounds for `SPFormula` and `SPCircuit` -/

section BaseChangeAndDegree

/-- Map constants of a `SigmaPiOp` along a function `φ : K → L`. -/
@[expose] def sigmaPiOpMapHom {K L : Type*} (φ : K → L) :
    (sigmaPiSignature K).Hom (sigmaPiSignature L) where
  toFun
    | .add m c => .add m (φ ∘ c)
    | .mul m => .mul m
    | .const a => .const (φ a)
  arity_eq op := by cases op <;> rfl

theorem sigmaPiOpMapHom_add {K L : Type*} (φ : K → L) (m : ℕ) (c : Fin m → K) :
    sigmaPiOpMapHom φ (.add m c) = .add m (φ ∘ c) := rfl

theorem sigmaPiOpMapHom_mul {K L : Type*} (φ : K → L) (m : ℕ) :
    sigmaPiOpMapHom φ (.mul m) = .mul m := rfl

theorem sigmaPiOpMapHom_const {K L : Type*} (φ : K → L) (a : K) :
    sigmaPiOpMapHom φ (.const a) = .const (φ a) := rfl

/-- Base-change of an `SPFormula` along `φ : K → L`. -/
@[expose] def spFormulaMapConst {K L : Type*} {N : ℕ} (φ : K → L) :
    SPFormula K N → SPFormula L N
  | .input i => .input i
  | .gate (.add m c) args => .gate (.add m (φ ∘ c)) fun j => spFormulaMapConst φ (args j)
  | .gate (.mul m) args => .gate (.mul m) fun j => spFormulaMapConst φ (args j)
  | .gate (.const a) _ => .const (φ a)

@[simp]
theorem nodeCount_spFormulaMapConst {K L : Type*} {N : ℕ} (φ : K → L) (Φ : SPFormula K N) :
    (spFormulaMapConst φ Φ).nodeCount = Φ.nodeCount := by
  induction Φ with
  | input i => rfl
  | gate op args ih =>
    cases op with
    | add m c => simp only [spFormulaMapConst, Formula.nodeCount_gate, ih]
    | mul m => simp only [spFormulaMapConst, Formula.nodeCount_gate, ih]
    | const a =>
      simp only [spFormulaMapConst, SPFormula.const, Formula.nodeCount_gate, Fin.sum_univ_zero]

@[simp]
theorem productDepth_spFormulaMapConst {K L : Type*} {N : ℕ} (φ : K → L) (Φ : SPFormula K N) :
    (spFormulaMapConst φ Φ).productDepth = Φ.productDepth := by
  induction Φ with
  | input i => rfl
  | gate op args ih =>
    cases op with
    | add m c =>
      simp only [spFormulaMapConst, SPFormula.productDepth, Formula.depthWith_gate,
        SigmaPiOp.mulCost_add]
      congr 1; apply Finset.sup_congr rfl; intro j _; exact ih j
    | mul m =>
      simp only [spFormulaMapConst, SPFormula.productDepth, Formula.depthWith_gate,
        SigmaPiOp.mulCost_mul]
      congr 1; apply Finset.sup_congr rfl; intro j _; exact ih j
    | const a =>
      simp only [spFormulaMapConst, SPFormula.productDepth, SPFormula.const,
        Formula.depthWith_gate, SigmaPiOp.mulCost_const]
      rfl

theorem polynomial_spFormulaMapConst {K L : Type*} [CommSemiring K] [CommSemiring L] {N : ℕ}
    (φ : K →+* L) (Φ : SPFormula K N) :
    (spFormulaMapConst φ Φ).polynomial = MvPolynomial.map φ Φ.polynomial := by
  induction Φ with
  | input i => simp [spFormulaMapConst]
  | gate op args ih =>
    cases op with
    | add m c =>
      change (SPFormula.add (⇑φ ∘ c) fun j => spFormulaMapConst φ (args j)).polynomial =
        MvPolynomial.map φ (SPFormula.add c args).polynomial
      simp only [SPFormula.polynomial_add, map_sum, map_mul, MvPolynomial.map_C,
        Function.comp_apply, ih]
    | mul m =>
      change (SPFormula.mul fun j => spFormulaMapConst φ (args j)).polynomial =
        MvPolynomial.map φ (SPFormula.mul args).polynomial
      simp only [SPFormula.polynomial_mul, map_prod, ih]
    | const a =>
      have h1 : SPFormula.polynomial (Formula.gate (SigmaPiOp.const a) args : SPFormula K N) =
          C a := rfl
      simp [spFormulaMapConst, h1, MvPolynomial.map_C]

/-- Base-change of a multi-output `Circuit (sigmaPiSignature K)` along `φ : K → L`. -/
@[expose] def spCircuitMapConst {K L : Type*} {N M : ℕ} (φ : K → L)
    (c : Circuit (sigmaPiSignature K) N M) : Circuit (sigmaPiSignature L) N M :=
  c.mapOp (sigmaPiOpMapHom φ)

@[simp]
theorem size_spCircuitMapConst {K L : Type*} {N M : ℕ} (φ : K → L)
    (c : Circuit (sigmaPiSignature K) N M) :
    (spCircuitMapConst φ c).size = c.size :=
  Circuit.size_mapOp (φ := sigmaPiOpMapHom φ) c

@[simp]
theorem depthWith_spCircuitMapConst {K L : Type*} {N M : ℕ} (φ : K → L)
    (c : Circuit (sigmaPiSignature K) N M) :
    (spCircuitMapConst φ c).depthWith SigmaPiOp.mulCost = c.depthWith SigmaPiOp.mulCost := by
  unfold spCircuitMapConst
  rw [Circuit.depthWith_mapOp]
  have hcost : SigmaPiOp.mulCost ∘ ⇑(sigmaPiOpMapHom φ) = SigmaPiOp.mulCost := by
    funext op; cases op <;> rfl
  rw [hcost]

private theorem lines_mapOp {σ τ : Signature} (f : σ.Hom τ) {N : ℕ} :
    ∀ {g : ℕ} (p : Program σ N g) (k : Fin g),
      (p.mapOp f).lines k = (p.lines k).mapOp f
  | 0, .empty, k => Fin.elim0 k
  | _ + 1, .gate q l, k => by
    refine Fin.lastCases ?_ (fun k' => ?_) k
    · simp only [Program.mapOp, Program.mapLines, Program.lines, Fin.lastCases_last]
      rfl
    · simp only [Program.mapOp, Program.mapLines, Program.lines, Fin.lastCases_castSucc]
      have ih : (Program.mapLines (fun {g} => Line.mapOp f) q).lines k' = (q.lines k').mapOp f :=
        lines_mapOp f q k'
      rw [ih]
      rfl

theorem isSimple_spCircuitMapConst {K L : Type*} {N : ℕ} (φ : K → L) {c : SPCircuit K N}
    (hc : c.IsSimple) : SPCircuit.IsSimple (spCircuitMapConst φ c) := by
  intro k m hop
  let k' : Fin c.size := k
  have hline : ((spCircuitMapConst φ c).program.lines k) =
      (c.program.lines k').mapOp (sigmaPiOpMapHom φ) :=
    lines_mapOp (sigmaPiOpMapHom φ) c.program k'
  rw [hline] at hop ⊢
  simp only [Line.mapOp] at hop ⊢
  have hm : ∃ m', (c.program.lines k').op = SigmaPiOp.mul m' := by
    cases h : (c.program.lines k').op with
    | add _ _ => simp [sigmaPiOpMapHom, h] at hop
    | const _ => simp [sigmaPiOpMapHom, h] at hop
    | mul m' => exact ⟨m', rfl⟩
  rcases hm with ⟨m', hm'⟩
  have hinj := hc k' m' hm'
  intro a b hab
  exact Fin.ext (by simpa using congrArg Fin.val (hinj hab))

theorem eval_spCircuitMapConst {K L : Type*} [CommSemiring K] [CommSemiring L] {N M : ℕ}
    (φ : K →+* L) (c : Circuit (sigmaPiSignature K) N M) (o : Fin M) :
    (spCircuitMapConst φ c).eval (sigmaPiInterpretationWith L MvPolynomial.C) X o =
      MvPolynomial.map φ (c.eval (sigmaPiInterpretationWith K MvPolynomial.C) X o) := by
  unfold spCircuitMapConst
  let J : Interpretation (sigmaPiSignature K) (MvPolynomial (Fin N) L) :=
    fun op args =>
      sigmaPiInterpretationWith L MvPolynomial.C
        ((sigmaPiOpMapHom φ).toFun op)
        (fun a => args (Fin.cast ((sigmaPiOpMapHom φ).arity_eq op) a))
  have hpres : ∀ (op : SigmaPiOp K) (args : Fin op.arity → MvPolynomial (Fin N) K),
      MvPolynomial.map φ (sigmaPiInterpretationWith K MvPolynomial.C op args) =
        J op (fun j => MvPolynomial.map φ (args j)) := by
    intro op args
    cases op with
    | add m d =>
      change MvPolynomial.map φ (∑ j, C (d j) * args j) =
        ∑ j, C (φ (d j)) * MvPolynomial.map φ (args j)
      simp [map_sum, map_mul, MvPolynomial.map_C]
    | mul m =>
      change MvPolynomial.map φ (∏ j, args j) = ∏ j, MvPolynomial.map φ (args j)
      exact map_prod _ _ _
    | const a =>
      change MvPolynomial.map φ (C a) = C (φ a)
      simp [MvPolynomial.map_C]
  have h1 : MvPolynomial.map φ (c.eval (sigmaPiInterpretationWith K MvPolynomial.C) X o) =
      c.eval J (MvPolynomial.map φ ∘ X) o :=
    congrFun (c.map_eval ⟨MvPolynomial.map φ, hpres⟩ X) o
  have hX : (MvPolynomial.map φ ∘ (X : Fin N → MvPolynomial (Fin N) K)) = X := by
    funext i; simp
  rw [hX] at h1
  have _ : (sigmaPiOpMapHom (⇑φ)).Preserves J (sigmaPiInterpretationWith L MvPolynomial.C) :=
    ⟨fun _ _ => rfl⟩
  rw [h1]
  exact congrFun (Circuit.eval_mapOp (φ := sigmaPiOpMapHom (⇑φ)) (I := J)
    (J := sigmaPiInterpretationWith L MvPolynomial.C) c X) o

/-- Scaling `δ ↦ ε^N` on `PowerSeries F` via `substDeltaPow` agrees with `scaleLaurentSeries`
applied to `HahnSeries.ofPowerSeries`. -/
theorem substDeltaPow_comp_C_eq_scaleLaurentSeries {F : Type*} [Field F] (N : ℕ) (hN : 1 ≤ N) :
    (substDeltaPow F N hN).comp (HahnSeries.C : PowerSeries F →+* (PowerSeries F)⸨X⸩) =
      (scaleLaurentSeries F N hN).comp (HahnSeries.ofPowerSeries ℤ F) := by
  ext p t
  simp only [RingHom.comp_apply, scaleLaurentSeries_coeff]
  rw [coeff_substDeltaPow_C hN p t]
  by_cases hdiv : 0 ≤ t ∧ (N : ℤ) ∣ t
  · rcases hdiv with ⟨ht0, ⟨m, rfl⟩⟩
    have hm0 : 0 ≤ m := by nlinarith
    obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hm0
    have hN0 : (N : ℤ) ≠ 0 := by positivity
    have hdvd : (N : ℤ) ∣ (N : ℤ) * (k : ℤ) := ⟨k, rfl⟩
    have hcond : 0 ≤ (N : ℤ) * (k : ℤ) ∧ (N : ℤ) ∣ (N : ℤ) * (k : ℤ) :=
      ⟨by positivity, hdvd⟩
    rw [ite_eq_left hcond, ite_eq_left hdvd, Int.mul_ediv_cancel_left (k : ℤ) hN0]
    have htoNat : ((N : ℤ) * (k : ℤ)).toNat / N = k := by
      rw [← Nat.cast_mul, Int.toNat_natCast, Nat.mul_div_cancel_left k (by omega)]
    rw [htoNat]
    exact (HahnSeries.ofPowerSeries_apply_coeff p k).symm
  · rw [ite_eq_right hdiv]
    split_ifs with hd
    · have ht_lt : t < 0 := by
        by_contra hge
        exact hdiv ⟨not_lt.1 hge, hd⟩
      have hdiv_neg : t / (N : ℤ) < 0 := Int.ediv_neg_of_neg_of_pos ht_lt (by positivity)
      rw [HahnSeries.ofPowerSeries_apply]
      exact (HahnSeries.embDomain_of_notMem_range fun ⟨n, hn⟩ => by
        change (n : ℤ) = t / (N : ℤ) at hn; omega).symm
    · rfl

private theorem totalDegree_sum_le {K : Type*} [CommSemiring K] {σ ι : Type*} (s : Finset ι)
    (f : ι → MvPolynomial σ K) :
    (∑ i ∈ s, f i).totalDegree ≤ s.sup fun i => (f i).totalDegree := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sup_insert]
    exact (MvPolynomial.totalDegree_add _ _).trans (max_le_max_left _ ih)

private theorem totalDegree_prod_le {K : Type*} [CommSemiring K] {σ ι : Type*} (s : Finset ι)
    (f : ι → MvPolynomial σ K) :
    (∏ i ∈ s, f i).totalDegree ≤ ∑ i ∈ s, (f i).totalDegree := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add_left ih _)

/-- Degree bound for an `SPFormula`: `Φ.polynomial.totalDegree ≤ Φ.nodeCount ^ Φ.productDepth`. -/
theorem totalDegree_spFormula_polynomial_le {K : Type*} [CommSemiring K] {N : ℕ}
    (Φ : SPFormula K N) :
    Φ.polynomial.totalDegree ≤ Φ.nodeCount ^ Φ.productDepth := by
  induction Φ with
  | input i =>
    simp only [SPFormula.polynomial_input, Formula.nodeCount_input, SPFormula.productDepth,
      Formula.depthWith_input, pow_zero]
    rw [MvPolynomial.X]
    exact (MvPolynomial.totalDegree_monomial_le _ (1 : K)).trans_eq (by simp)
  | gate op args ih =>
    cases op with
    | const a =>
      have h1 : SPFormula.polynomial (Formula.gate (SigmaPiOp.const a) args : SPFormula K N) =
          C a := rfl
      rw [h1, MvPolynomial.totalDegree_C]
      exact Nat.zero_le _
    | add m c =>
      change (SPFormula.add c args).polynomial.totalDegree ≤ _
      rw [SPFormula.polynomial_add]
      refine (totalDegree_sum_le Finset.univ _).trans (Finset.sup_le fun j _ => ?_)
      have hcmul : (C (c j) * SPFormula.polynomial (args j)).totalDegree ≤
          (SPFormula.polynomial (args j)).totalDegree :=
        (MvPolynomial.totalDegree_mul _ _).trans (by simp [MvPolynomial.totalDegree_C])
      refine hcmul.trans ((ih j).trans ?_)
      have hnc : (args j).nodeCount ≤
          (Formula.gate (SigmaPiOp.add m c) args : SPFormula K N).nodeCount := by
        rw [Formula.nodeCount_gate]
        exact le_trans (Finset.single_le_sum (f := fun k => (args k).nodeCount)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)) (Nat.le_succ _)
      have hpd : SPFormula.productDepth (args j) ≤
          SPFormula.productDepth (Formula.gate (SigmaPiOp.add m c) args : SPFormula K N) := by
        change SPFormula.productDepth (args j) ≤
          (Finset.univ.sup fun k => SPFormula.productDepth (args k)) + 0
        rw [add_zero]
        exact Finset.le_sup (f := fun k => SPFormula.productDepth (args k)) (Finset.mem_univ j)
      exact (Nat.pow_le_pow_left hnc _).trans
        (Nat.pow_le_pow_right (Formula.nodeCount_pos _) hpd)
    | mul m =>
      change (SPFormula.mul args).polynomial.totalDegree ≤ _
      rw [SPFormula.polynomial_mul]
      refine (totalDegree_prod_le Finset.univ _).trans ?_
      set p := Finset.univ.sup fun k => SPFormula.productDepth (args k)
      set s := ∑ k : Fin m, (args k).nodeCount
      have hpd_eq :
          SPFormula.productDepth (Formula.gate (SigmaPiOp.mul m) args : SPFormula K N) = p + 1 :=
        by change (Finset.univ.sup fun k => SPFormula.productDepth (args k)) + 1 = p + 1; rfl
      have hnc_eq : (Formula.gate (SigmaPiOp.mul m) args : SPFormula K N).nodeCount = s + 1 :=
        Formula.nodeCount_gate _ _
      rw [hpd_eq, hnc_eq]
      calc ∑ j : Fin m, (SPFormula.polynomial (args j)).totalDegree
          ≤ ∑ j : Fin m, (args j).nodeCount ^ SPFormula.productDepth (args j) :=
            Finset.sum_le_sum fun j _ => ih j
        _ ≤ ∑ j : Fin m, (args j).nodeCount ^ p :=
            Finset.sum_le_sum fun j _ =>
              Nat.pow_le_pow_right (Formula.nodeCount_pos _)
                (Finset.le_sup (f := fun k => SPFormula.productDepth (args k)) (Finset.mem_univ j))
        _ ≤ ∑ j : Fin m, (args j).nodeCount * (s + 1) ^ p := by
            refine Finset.sum_le_sum fun j _ => ?_
            have hle : (args j).nodeCount ≤ s + 1 :=
              le_trans (Finset.single_le_sum (f := fun k => (args k).nodeCount)
                (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)) (Nat.le_succ _)
            cases p with
            | zero =>
              simp only [pow_zero, mul_one]
              exact Formula.nodeCount_pos (args j)
            | succ p' =>
              calc (args j).nodeCount ^ (p' + 1)
                  = (args j).nodeCount * (args j).nodeCount ^ p' := by rw [pow_succ']
                _ ≤ (args j).nodeCount * (s + 1) ^ p' :=
                    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hle p')
                _ ≤ (args j).nodeCount * (s + 1) ^ (p' + 1) :=
                    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos s) (Nat.le_succ p'))
        _ = s * (s + 1) ^ p := by rw [← Finset.sum_mul]
        _ ≤ (s + 1) * (s + 1) ^ p := Nat.mul_le_mul_right _ (Nat.le_succ s)
        _ = (s + 1) ^ (p + 1) := (pow_succ' (s + 1) p).symm

private theorem totalDegree_program_trace_le {K : Type*} [CommSemiring K] {N : ℕ} :
    ∀ {g : ℕ} (p : Program (sigmaPiSignature K) N g),
      (∀ (k : Fin g) (m : ℕ), (p.lines k).op = SigmaPiOp.mul m →
        Function.Injective (p.lines k).wires) →
      ∀ w : Wire N g,
        (p.trace (sigmaPiInterpretationWith K MvPolynomial.C) X w).totalDegree ≤
          (g + N) ^ (p.wireDepthsWith SigmaPiOp.mulCost w)
  | 0, .empty, _, w => by
    cases w with
    | input i =>
      simp only [Program.trace_input, Program.wireDepthsWith_input, pow_zero]
      rw [MvPolynomial.X]
      exact (MvPolynomial.totalDegree_monomial_le _ (1 : K)).trans_eq (by simp)
    | gate k => exact k.elim0
  | g + 1, .gate p line, hp, w => by
    have hp_prev : ∀ (k : Fin g) (m : ℕ), (p.lines k).op = SigmaPiOp.mul m →
        Function.Injective (p.lines k).wires := by
      intro k m hkm
      have hline_cast : ((p.gate line).lines k.castSucc) =
          (p.lines k).mapWires Wire.Renaming.castSucc :=
        Program.lines_gate_castSucc p line k
      have hop : ((p.gate line).lines k.castSucc).op = SigmaPiOp.mul m := by
        simpa [hline_cast] using hkm
      have hinj := hp k.castSucc m hop
      rw [hline_cast] at hinj
      exact fun a b hab => hinj (congrArg Wire.Renaming.castSucc hab)
    have hline_inj : ∀ m : ℕ, line.op = SigmaPiOp.mul m → Function.Injective line.wires := by
      intro m hm
      have hline_last : ((p.gate line).lines (Fin.last g)) =
          line.mapWires Wire.Renaming.castSucc :=
        Program.lines_gate_last p line
      have hop : ((p.gate line).lines (Fin.last g)).op = SigmaPiOp.mul m := by
        simpa [hline_last] using hm
      have hinj := hp (Fin.last g) m hop
      rw [hline_last] at hinj
      exact fun a b hab => hinj (congrArg Wire.Renaming.castSucc hab)
    have ih := totalDegree_program_trace_le p hp_prev
    cases w with
    | input i =>
      simp only [Program.trace_input, Program.wireDepthsWith_input, pow_zero]
      rw [MvPolynomial.X]
      exact (MvPolynomial.totalDegree_monomial_le _ (1 : K)).trans_eq (by simp)
    | gate k =>
      refine Fin.lastCases ?_ (fun j => ?_) k
      · rcases line with ⟨op, wires⟩
        rw [Program.trace_gate_last]
        simp only [Program.wireDepthsWith_gateWire, Program.depthsWith_gate_last,
          Line.depthWith_eq_sup]
        cases op with
        | const a =>
          simp [sigmaPiInterpretationWith, MvPolynomial.totalDegree_C]
        | add m c =>
          simp only [sigmaPiInterpretationWith, SigmaPiOp.mulCost_add, add_zero]
          set D := Finset.univ.sup fun a => p.wireDepthsWith SigmaPiOp.mulCost (wires a)
          refine (totalDegree_sum_le Finset.univ _).trans (Finset.sup_le fun j _ => ?_)
          have hcmul : (C (c j) *
              p.trace (sigmaPiInterpretationWith K MvPolynomial.C) X (wires j)).totalDegree ≤
              (p.trace (sigmaPiInterpretationWith K MvPolynomial.C) X (wires j)).totalDegree :=
            (MvPolynomial.totalDegree_mul _ _).trans (by simp [MvPolynomial.totalDegree_C])
          refine hcmul.trans ((ih (wires j)).trans ?_)
          have hdj : p.wireDepthsWith SigmaPiOp.mulCost (wires j) ≤ D :=
            Finset.le_sup (f := fun a => p.wireDepthsWith SigmaPiOp.mulCost (wires a))
              (Finset.mem_univ j)
          exact (Nat.pow_le_pow_left (by omega) _).trans
            (Nat.pow_le_pow_right (by omega : 0 < g + 1 + N) hdj)
        | mul m =>
          simp only [sigmaPiInterpretationWith, SigmaPiOp.mulCost_mul]
          set D := Finset.univ.sup fun a => p.wireDepthsWith SigmaPiOp.mulCost (wires a)
          refine (totalDegree_prod_le Finset.univ _).trans ?_
          have hm_le : m ≤ g + N := by
            have hcard : Fintype.card (Fin m) ≤ Fintype.card (Wire N g) :=
              Fintype.card_le_of_injective wires (hline_inj m rfl)
            rw [Fintype.card_fin, Wire.card] at hcard
            omega
          calc ∑ j : Fin m,
                (p.trace (sigmaPiInterpretationWith K MvPolynomial.C) X (wires j)).totalDegree
              ≤ ∑ j : Fin m, (g + N) ^ (p.wireDepthsWith SigmaPiOp.mulCost (wires j)) :=
                Finset.sum_le_sum fun j _ => ih (wires j)
            _ ≤ ∑ _j : Fin m, (g + 1 + N) ^ D := by
                refine Finset.sum_le_sum fun j _ => ?_
                have hdj : p.wireDepthsWith SigmaPiOp.mulCost (wires j) ≤ D :=
                  Finset.le_sup (f := fun a => p.wireDepthsWith SigmaPiOp.mulCost (wires a))
                    (Finset.mem_univ j)
                exact (Nat.pow_le_pow_left (by omega) _).trans
                  (Nat.pow_le_pow_right (by omega : 0 < g + 1 + N) hdj)
            _ = m * (g + 1 + N) ^ D := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
            _ ≤ (g + 1 + N) * (g + 1 + N) ^ D := Nat.mul_le_mul_right _ (by omega)
            _ = (g + 1 + N) ^ (D + 1) := (pow_succ' (g + 1 + N) D).symm
      · simp only [← Wire.castSucc_gate, Program.trace_gate_castSucc,
          Program.wireDepthsWith_gate_castSucc]
        exact (ih (.gate j)).trans (Nat.pow_le_pow_left (by omega) _)

/-- Tight DAG degree bound for a simple `SPCircuit`:
`c.polynomial.totalDegree ≤ (c.size + N) ^ c.productDepth`. -/
theorem totalDegree_spCircuit_polynomial_le {K : Type*} [CommSemiring K] {N : ℕ}
    {c : SPCircuit K N} (hc : c.IsSimple) :
    c.polynomial.totalDegree ≤ (c.size + N) ^ c.productDepth := by
  have htrace := totalDegree_program_trace_le c.program hc (c.outputs 0)
  have h1 : 1 ≤ c.size + N := by
    have hcard : 0 < Fintype.card (Wire N c.size) := Fintype.card_pos_iff.2 ⟨c.outputs 0⟩
    rw [Wire.card] at hcard
    omega
  have hdp : c.program.wireDepthsWith SigmaPiOp.mulCost (c.outputs 0) ≤ c.productDepth :=
    c.wireDepthsWith_outputs_le_depthWith SigmaPiOp.mulCost 0
  exact htrace.trans (Nat.pow_le_pow_right h1 hdp)

/-- Border approximation preserves total degree lower bound: `P.totalDegree ≤ Q.totalDegree`. -/
theorem totalDegree_le_of_approximates {F : Type*} [Field F] {σ : Type*}
    {Q : MvPolynomial σ F⸨X⸩} {P : MvPolynomial σ F} (h : Approximates Q P) :
    P.totalDegree ≤ Q.totalDegree := by
  refine Finset.sup_mono fun d hd => ?_
  rw [MvPolynomial.mem_support_iff] at hd ⊢
  intro hQ0
  have h0 := h d 0 le_rfl
  simp only [hQ0, HahnSeries.coeff_zero, ↓reduceIte] at h0
  exact hd h0.symm

end BaseChangeAndDegree

/-! ### 2. Syntactic Homogeneous Formulas and Linear-Form Composition -/

section HomAndCompose

/-- Syntactic homogeneity for unbounded-fan-in formulas: `IsHomSPFormula Φ d` holds when
every subformula has a well-defined degree summing at product gates and matching at sum gates. -/
inductive IsHomSPFormula {K : Type*} {N : ℕ} : SPFormula K N → ℕ → Prop
  | input (i : Fin N) : IsHomSPFormula (.input i) 1
  | const (a : K) : IsHomSPFormula (.const a) 0
  | add {m : ℕ} (c : Fin m → K) (args : Fin m → SPFormula K N) (d : ℕ)
      (hargs : ∀ j, IsHomSPFormula (args j) d) :
      IsHomSPFormula (.gate (.add m c) args) d
  | mul {m : ℕ} (args : Fin m → SPFormula K N) (degs : Fin m → ℕ)
      (hargs : ∀ j, IsHomSPFormula (args j) (degs j)) :
      IsHomSPFormula (.gate (.mul m) args) (∑ j, degs j)

theorem IsHomSPFormula.isHomogeneous_polynomial {K : Type*} [CommSemiring K]
    {N d : ℕ} {Φ : SPFormula K N} (h : IsHomSPFormula Φ d) :
    Φ.polynomial.IsHomogeneous d := by
  induction h with
  | input i => exact MvPolynomial.isHomogeneous_X K i
  | const a => exact MvPolynomial.isHomogeneous_C (Fin N) a
  | add c args d _ ih =>
    change (SPFormula.add c args).polynomial.IsHomogeneous d
    rw [SPFormula.polynomial_add]
    exact MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ => by
      have hm := (MvPolynomial.isHomogeneous_C (Fin N) (c j)).mul (ih j)
      rwa [zero_add] at hm
  | mul args degs _ ih =>
    change (SPFormula.mul args).polynomial.IsHomogeneous _
    rw [SPFormula.polynomial_mul]
    exact MvPolynomial.IsHomogeneous.prod Finset.univ (fun j => (args j).polynomial) degs
      fun j _ => ih j

theorem IsHomSPFormula.mapConst {K L : Type*} {N d : ℕ} (φ : K → L)
    {Φ : SPFormula K N} (h : IsHomSPFormula Φ d) :
    IsHomSPFormula (spFormulaMapConst φ Φ) d := by
  induction h with
  | input i => exact .input i
  | const a => exact .const (φ a)
  | add c args d _ ih => exact .add (φ ∘ c) _ d ih
  | mul args degs _ ih => exact .mul _ degs ih

/-- Substituting degree-`k` homogeneous formulas into a degree-`d` homogeneous formula produces
a degree-`k * d` homogeneous formula. -/
theorem IsHomSPFormula.bind {K : Type*} {N M d k : ℕ}
    {Φ : SPFormula K N} (hΦ : IsHomSPFormula Φ d)
    {sub : Fin N → SPFormula K M} (hsub : ∀ i, IsHomSPFormula (sub i) k) :
    IsHomSPFormula (Φ.bind sub) (k * d) := by
  induction hΦ with
  | input i => simpa using hsub i
  | const a =>
    have h1 : (SPFormula.const a : SPFormula K N).bind sub = SPFormula.const a := by
      change Formula.gate (SigmaPiOp.const a) (fun j : Fin 0 => Formula.bind (Fin.elim0 j) sub) =
        Formula.gate (SigmaPiOp.const a) (Fin.elim0 : Fin 0 → SPFormula K M)
      congr 1; funext j; exact Fin.elim0 j
    simpa [h1] using IsHomSPFormula.const (N := M) a
  | add c args d _ ih => exact .add c _ (k * d) ih
  | mul args degs _ ih =>
    have hsum : ∑ j, k * degs j = k * ∑ j, degs j := (Finset.mul_sum ..).symm
    exact hsum ▸ .mul _ (fun j => k * degs j) ih

/-- Node count bound for `Formula.bind`: if every substituted formula has at most `B` nodes,
then `(Φ.bind sub).nodeCount ≤ Φ.nodeCount * B`. -/
theorem nodeCount_spFormula_bind_le {K : Type*} {N M B : ℕ} (hB : 1 ≤ B)
    (Φ : SPFormula K N) (sub : Fin N → SPFormula K M)
    (hsub : ∀ i, (sub i).nodeCount ≤ B) :
    (Φ.bind sub).nodeCount ≤ Φ.nodeCount * B := by
  induction Φ with
  | input i => simpa using hsub i
  | gate op args ih =>
    change (Formula.gate op fun j => (args j).bind sub).nodeCount ≤ _
    simp only [Formula.nodeCount_gate]
    calc (∑ j, ((args j).bind sub).nodeCount) + 1
        ≤ (∑ j, (args j).nodeCount * B) + B :=
          Nat.add_le_add (Finset.sum_le_sum fun j _ => ih j) hB
      _ = ((∑ j, (args j).nodeCount) + 1) * B := by rw [← Finset.sum_mul]; ring

/-- Product-depth bound for `Formula.bind`: if every substituted formula has product-depth at most
`D`, then `SPFormula.productDepth (Φ.bind sub) ≤ Φ.productDepth + D`. -/
theorem productDepth_spFormula_bind_le {K : Type*} {N M D : ℕ}
    (Φ : SPFormula K N) (sub : Fin N → SPFormula K M)
    (hsub : ∀ i, (sub i).productDepth ≤ D) :
    SPFormula.productDepth (Φ.bind sub) ≤ Φ.productDepth + D := by
  induction Φ with
  | input i => simpa using hsub i
  | gate op args ih =>
    change SPFormula.productDepth (Formula.gate op fun j => (args j).bind sub) ≤ _
    simp only [SPFormula.productDepth, Formula.depthWith_gate] at ih ⊢
    have hsup : (Finset.univ.sup fun j => ((args j).bind sub).depthWith SigmaPiOp.mulCost) ≤
        (Finset.univ.sup fun j => (args j).depthWith SigmaPiOp.mulCost) + D :=
      Finset.sup_le fun j _ => (ih j).trans
        (Nat.add_le_add_right
          (Finset.le_sup (f := fun k => (args k).depthWith SigmaPiOp.mulCost)
            (Finset.mem_univ j)) D)
    calc (Finset.univ.sup fun j => ((args j).bind sub).depthWith SigmaPiOp.mulCost) +
          SigmaPiOp.mulCost op
        ≤ ((Finset.univ.sup fun j => (args j).depthWith SigmaPiOp.mulCost) + D) +
          SigmaPiOp.mulCost op := Nat.add_le_add_right hsup _
      _ = ((Finset.univ.sup fun j => (args j).depthWith SigmaPiOp.mulCost) +
          SigmaPiOp.mulCost op) + D := by omega

/-- Explicit product-depth-0 `SPFormula` representing an affine linear form `L` of total degree
`≤ 1` over `Fin M`: `nodeCount = M + 2`. -/
@[expose] noncomputable def affineLinearFormula {K : Type*} [CommSemiring K] {M : ℕ}
    (L : MvPolynomial (Fin M) K) : SPFormula K M :=
  SPFormula.add
    (Fin.cases (L.coeff 0) (fun i => L.coeff (Finsupp.single i 1)))
    (Fin.cases (SPFormula.const 1) (fun i => Formula.input i))

theorem polynomial_affineLinearFormula {K : Type*} [CommSemiring K] {M : ℕ}
    {L : MvPolynomial (Fin M) K} (hL : L.totalDegree ≤ 1) :
    (affineLinearFormula L).polynomial = L := by
  classical
  simp only [affineLinearFormula, SPFormula.polynomial_add, Fin.sum_univ_succ,
    Fin.cases_zero, Fin.cases_succ, SPFormula.polynomial_const, map_one, mul_one,
    SPFormula.polynomial_input]
  apply MvPolynomial.ext
  intro e
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_C, MvPolynomial.coeff_sum]
  by_cases he0 : e = 0
  · subst he0
    simp only [↓reduceIte, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
    have hsum0 : ∑ i : Fin M, L.coeff (Finsupp.single i 1) *
        (if Finsupp.single i 1 = (0 : Fin M →₀ ℕ) then (1 : K) else 0) = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      have hne : Finsupp.single i 1 ≠ (0 : Fin M →₀ ℕ) :=
        Finsupp.single_ne_zero.2 Nat.one_ne_zero
      simp [hne]
    rw [hsum0, add_zero]
  · simp only [Ne.symm he0, ↓reduceIte, zero_add]
    by_cases hmem : e ∈ L.support
    · have hsum_le : e.sum (fun _ k => k) ≤ 1 :=
        (Finset.le_sup (f := fun s : Fin M →₀ ℕ => s.sum fun _ k => k) hmem).trans hL
      have hne_supp : e.support.Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro h
        exact he0 (Finsupp.support_eq_empty.1 h)
      obtain ⟨i₀, hi₀⟩ := hne_supp
      have hei₀_pos : 1 ≤ e i₀ := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 hi₀)
      have he_eq : e = Finsupp.single i₀ 1 := by
        ext j
        by_cases hj : j = i₀
        · subst hj
          have h1 : e j ≤ e.sum (fun _ k => k) :=
            Finset.single_le_sum (f := fun x => e x) (fun _ _ => Nat.zero_le _) hi₀
          simp only [Finsupp.single_eq_same]
          omega
        · rw [Finsupp.single_eq_of_ne hj]
          by_contra hne
          have hj_mem : j ∈ e.support := Finsupp.mem_support_iff.2 hne
          have h2 : e i₀ + e j ≤ e.sum (fun _ k => k) := by
            have hsub : ({i₀, j} : Finset (Fin M)) ⊆ e.support := by
              intro x hx
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl <;> assumption
            have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun x => e x) hsub
              (fun _ _ _ => Nat.zero_le _)
            rw [Finset.sum_pair (Ne.symm hj)] at hle
            exact hle
          omega
      subst he_eq
      rw [Finset.sum_eq_single i₀]
      · simp [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
      · intro j _ hji
        have hne : Finsupp.single j 1 ≠ Finsupp.single i₀ 1 := fun h =>
          hji (by
            have := congrArg (fun f : Fin M →₀ ℕ => f j) h
            simp [hji] at this)
        simp [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X, hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · have h0 : L.coeff e = 0 := MvPolynomial.notMem_support_iff.1 hmem
      rw [h0]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
      split_ifs with h
      · rw [h, h0, zero_mul]
      · rw [mul_zero]

theorem productDepth_affineLinearFormula {K : Type*} [CommSemiring K] {M : ℕ}
    (L : MvPolynomial (Fin M) K) :
    (affineLinearFormula L).productDepth = 0 := by
  unfold affineLinearFormula SPFormula.productDepth SPFormula.add
  simp only [Formula.depthWith_gate, SigmaPiOp.mulCost_add, add_zero]
  exact Nat.eq_zero_of_le_zero (Finset.sup_le fun j _ => by
    refine Fin.cases ?_ (fun i => ?_) j <;> simp)

theorem nodeCount_affineLinearFormula {K : Type*} [CommSemiring K] {M : ℕ}
    (L : MvPolynomial (Fin M) K) :
    (affineLinearFormula L).nodeCount = M + 2 := by
  unfold affineLinearFormula SPFormula.add SPFormula.const
  simp only [Formula.nodeCount_gate, Fin.sum_univ_succ, Fin.cases_zero, Fin.cases_succ,
    Fin.sum_univ_zero, Formula.nodeCount_input, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul, mul_one]
  omega

/-- Explicit product-depth-0 homogeneous formula representing a homogeneous linear form `L`
(`L.IsHomogeneous 1`): `nodeCount = M + 1`. -/
@[expose] noncomputable def homLinearFormula {K : Type*} [CommSemiring K] {M : ℕ}
    (L : MvPolynomial (Fin M) K) : SPFormula K M :=
  SPFormula.add (fun i : Fin M => L.coeff (Finsupp.single i 1)) (fun i => Formula.input i)

theorem polynomial_homLinearFormula {K : Type*} [CommSemiring K] {M : ℕ}
    {L : MvPolynomial (Fin M) K} (hL : L.IsHomogeneous 1) :
    (homLinearFormula L).polynomial = L := by
  have hdeg : L.totalDegree ≤ 1 := hL.totalDegree_le
  have h0 : L.coeff 0 = 0 := by
    by_contra hne
    have hw := hL hne
    simp at hw
  have haff := polynomial_affineLinearFormula hdeg
  rw [← haff]
  simp [affineLinearFormula, homLinearFormula, SPFormula.polynomial_add, Fin.sum_univ_succ, h0]

theorem isHomSPFormula_homLinearFormula {K : Type*} [CommSemiring K] {M : ℕ}
    (L : MvPolynomial (Fin M) K) :
    IsHomSPFormula (homLinearFormula L) 1 :=
  .add _ _ 1 fun i => .input i

theorem nodeCount_homLinearFormula {K : Type*} [CommSemiring K] {M : ℕ}
    (L : MvPolynomial (Fin M) K) :
    (homLinearFormula L).nodeCount = M + 1 := by
  simp [homLinearFormula, SPFormula.add, Formula.nodeCount_gate]

/-- Compose a `DepthThreeOracleCircuit K (Fin n × Fin m) (Fin M)` with an `SPFormula K (n * m)`
computing the oracle polynomial. Preserves `productDepth` and scales `nodeCount` by `M + 2`. -/
noncomputable def spFormulaComposeDepthThree {K : Type*} [CommSemiring K] {n m M : ℕ}
    (Φ : DepthThreeOracleCircuit K (Fin n × Fin m) (Fin M))
    (Ψ : SPFormula K (n * m)) : SPFormula K M :=
  SPFormula.add ![Φ.topConst, Φ.topCoeff]
    ![SPFormula.const 1,
      Ψ.bind fun idx => affineLinearFormula (Φ.bottomForms (finProdFinEquiv.symm idx))]

theorem polynomial_spFormulaComposeDepthThree {K : Type*} [CommSemiring K] {n m M : ℕ}
    (Φ : DepthThreeOracleCircuit K (Fin n × Fin m) (Fin M))
    (Ψ : SPFormula K (n * m)) :
    (spFormulaComposeDepthThree Φ Ψ).polynomial =
      Φ.eval (rename finProdFinEquiv.symm Ψ.polynomial) := by
  simp only [spFormulaComposeDepthThree, SPFormula.polynomial_add, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, SPFormula.polynomial_const, map_one, mul_one,
    DepthThreeOracleCircuit.eval_def]
  congr 2
  rw [SPFormula.polynomial, Formula.eval_bind, ← MvPolynomial.algebraMap_eq,
    ← SPFormula.aeval_polynomial, MvPolynomial.aeval_rename]
  congr 1
  apply MvPolynomial.algHom_ext
  intro idx
  simp only [MvPolynomial.aeval_X, Function.comp_apply]
  exact polynomial_affineLinearFormula (Φ.bottomForms_deg (finProdFinEquiv.symm idx))

theorem productDepth_spFormulaComposeDepthThree_le {K : Type*} [CommSemiring K] {n m M : ℕ}
    (Φ : DepthThreeOracleCircuit K (Fin n × Fin m) (Fin M))
    (Ψ : SPFormula K (n * m)) :
    (spFormulaComposeDepthThree Φ Ψ).productDepth ≤ Ψ.productDepth := by
  unfold spFormulaComposeDepthThree SPFormula.productDepth SPFormula.add
  simp only [Formula.depthWith_gate, SigmaPiOp.mulCost_add, add_zero]
  refine Finset.sup_le fun j _ => ?_
  fin_cases j
  · simp
  · exact (productDepth_spFormula_bind_le Ψ
      (fun idx => affineLinearFormula (Φ.bottomForms (finProdFinEquiv.symm idx)))
      (fun idx => (productDepth_affineLinearFormula _).le)).trans_eq (add_zero _)

theorem nodeCount_spFormulaComposeDepthThree_le {K : Type*} [CommSemiring K] {n m M : ℕ}
    (Φ : DepthThreeOracleCircuit K (Fin n × Fin m) (Fin M))
    (Ψ : SPFormula K (n * m)) :
    (spFormulaComposeDepthThree Φ Ψ).nodeCount ≤ Ψ.nodeCount * (M + 2) + 2 := by
  unfold spFormulaComposeDepthThree SPFormula.add SPFormula.const
  simp only [Formula.nodeCount_gate, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Fin.sum_univ_zero]
  have hbind := nodeCount_spFormula_bind_le (B := M + 2) (by omega) Ψ
    (fun idx => affineLinearFormula (Φ.bottomForms (finProdFinEquiv.symm idx)))
    (fun idx => (nodeCount_affineLinearFormula _).le)
  omega

end HomAndCompose

/-! ### 3. Multi-Output Matrix Generator Circuits and Border Complexity Classes -/

section MatrixGenCircuits

/-- Ceiling square root `ceilSqrt n = min {M | n ≤ M * M}` (with `ceilSqrt 0 = 0`). -/
@[expose] def ceilSqrt (n : ℕ) : ℕ :=
  if n = 0 then 0 else Nat.sqrt (n - 1) + 1

theorem ceilSqrt_def (n : ℕ) :
    ceilSqrt n = if n = 0 then 0 else Nat.sqrt (n - 1) + 1 := rfl

theorem le_ceilSqrt_sq (n : ℕ) : n ≤ ceilSqrt n * ceilSqrt n := by
  unfold ceilSqrt
  split_ifs with hn
  · subst hn; omega
  · have h := Nat.lt_succ_sqrt (n - 1)
    rw [Nat.succ_eq_add_one] at h
    omega

theorem ceilSqrt_le_sqrt_add_one (n : ℕ) : ceilSqrt n ≤ Nat.sqrt n + 1 := by
  unfold ceilSqrt
  split_ifs with hn
  · omega
  · exact Nat.add_le_add_right (Nat.sqrt_le_sqrt (by omega)) 1

/-- Positivity helper: if `k < M * M` then `0 < M`. -/
private theorem pos_of_lt_mul_self {M k : ℕ} (hk : k < M * M) : 0 < M :=
  Nat.pos_of_ne_zero fun h0 => by simp [h0] at hk

/-- The `Fin n`-output matrix generator map `G_{M,M,r}` projected to the first `n` coordinates
(with `n ≤ M * M`), flattened onto `Fin (2 * M * r)` seed variables matching `FastRectMatMul`. -/
@[expose] noncomputable def rectMatMulGen (F : Type*) [CommRing F] (M r n : ℕ)
    (hn : n ≤ M * M) : Fin n → MvPolynomial (Fin (2 * M * r)) F :=
  fun o =>
    let idx : Fin (M * M) := ⟨o.1, lt_of_lt_of_le o.2 hn⟩
    let i : Fin M := ⟨idx.1 / M, Nat.div_lt_of_lt_mul idx.2⟩
    let j : Fin M := ⟨idx.1 % M, Nat.mod_lt _ (Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt idx.2))⟩
    ∑ k : Fin r, X (rectMatMulIdxL i k) * X (rectMatMulIdxR k j)

/-- Equivalence between `matrixGenerator` variables `(Fin M × Fin r) ⊕ (Fin r × Fin M)` and
`Fin (2 * M * r)` matching `rectMatMulIdxL` and `rectMatMulIdxR`. -/
@[expose] def rectMatMulVarEquiv (M r : ℕ) :
    ((Fin M × Fin r) ⊕ (Fin r × Fin M)) ≃ Fin (2 * M * r) where
  toFun
    | Sum.inl (i, k) => rectMatMulIdxL i k
    | Sum.inr (k, j) => rectMatMulIdxR k j
  invFun x :=
    if h : x.1 < M * r then
      have hr : 0 < r := Nat.pos_of_ne_zero fun h0 => by simp [h0] at h
      Sum.inl (⟨x.1 / r, Nat.div_lt_of_lt_mul (mul_comm M r ▸ h)⟩, ⟨x.1 % r, Nat.mod_lt _ hr⟩)
    else
      have hM : 0 < M := Nat.pos_of_ne_zero fun h0 => by
        have hx := x.2; simp [h0] at hx
      have hlt : x.1 - M * r < M * r := by
        have hx := x.2
        have h2 : 2 * M * r = M * r + M * r := by ring
        omega
      Sum.inr (⟨(x.1 - M * r) / M, Nat.div_lt_of_lt_mul hlt⟩,
        ⟨(x.1 - M * r) % M, Nat.mod_lt _ hM⟩)
  left_inv := by
    rintro (⟨i, k⟩ | ⟨k, j⟩)
    · have hr : 0 < r := lt_of_le_of_lt (Nat.zero_le _) k.2
      have hlt : (rectMatMulIdxL i k).1 < M * r := by
        simp only [rectMatMulIdxL_val]
        calc i.1 * r + k.1 < i.1 * r + r := Nat.add_lt_add_left k.2 _
          _ = (i.1 + 1) * r := by ring
          _ ≤ M * r := Nat.mul_le_mul_right r i.2
      dsimp only
      rw [dite_eq_left_of_eq_true (eq_true hlt)]
      congr 1; apply Prod.ext <;> apply Fin.ext <;> simp only [rectMatMulIdxL_val]
      · rw [mul_comm, Nat.mul_add_div hr, Nat.div_eq_of_lt k.2, add_zero]
      · rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt k.2]
    · have hM : 0 < M := lt_of_le_of_lt (Nat.zero_le _) j.2
      have hnot : ¬ (rectMatMulIdxR k j).1 < M * r := by
        simp only [rectMatMulIdxR_val]; omega
      dsimp only
      rw [dite_eq_right_of_eq_false (eq_false hnot)]
      congr 1; apply Prod.ext <;> apply Fin.ext <;> simp only [rectMatMulIdxR_val]
      · have hsub : M * r + k.1 * M + j.1 - M * r = k.1 * M + j.1 := by omega
        rw [hsub, mul_comm, Nat.mul_add_div hM, Nat.div_eq_of_lt j.2, add_zero]
      · have hsub : M * r + k.1 * M + j.1 - M * r = k.1 * M + j.1 := by omega
        rw [hsub, mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.2]
  right_inv x := by
    by_cases h : x.1 < M * r
    · apply Fin.ext
      simp only [h, ↓reduceDIte, rectMatMulIdxL_val]
      exact Nat.div_add_mod' x.1 r
    · apply Fin.ext
      simp only [h, ↓reduceDIte, rectMatMulIdxR_val]
      have := Nat.div_add_mod' (x.1 - M * r) M
      omega

/-- Coordinatewise `rectMatMulGen` equals `matrixGenerator` renamed along `rectMatMulVarEquiv`. -/
theorem rectMatMulGen_eq_rename_matrixGenerator (F : Type*) [CommRing F] {M r n : ℕ}
    (hn : n ≤ M * M) (o : Fin n) :
    rectMatMulGen F M r n hn o =
      rename (rectMatMulVarEquiv M r)
        (matrixGenerator M M r F (finProdFinEquiv.symm ⟨o.1, lt_of_lt_of_le o.2 hn⟩)) := by
  simp only [rectMatMulGen, matrixGenerator_def, map_sum, map_mul, rename_X, rectMatMulVarEquiv,
    finProdFinEquiv_symm_apply, Fin.divNat, Fin.modNat]
  rfl

/-- Every coordinate of `rectMatMulGen` is homogeneous of degree `2`. -/
theorem rectMatMulGen_isHomogeneous (F : Type*) [CommRing F] (M r n : ℕ) (hn : n ≤ M * M)
    (o : Fin n) : (rectMatMulGen F M r n hn o).IsHomogeneous 2 := by
  unfold rectMatMulGen
  exact MvPolynomial.IsHomogeneous.sum _ _ _ fun k _ =>
    (MvPolynomial.isHomogeneous_X F _).mul (MvPolynomial.isHomogeneous_X F _)

/-- When `1 ≤ r`, every coordinate of `rectMatMulGen` has exact total degree `2`. -/
theorem rectMatMulGen_totalDegree_eq_two {F : Type*} [Field F] {M r n : ℕ} (hr : 1 ≤ r)
    (hn : n ≤ M * M) (o : Fin n) : (rectMatMulGen F M r n hn o).totalDegree = 2 := by
  have hhom := rectMatMulGen_isHomogeneous F M r n hn o
  have hne : rectMatMulGen F M r n hn o ≠ 0 := by
    intro h0
    let idx : Fin (M * M) := ⟨o.1, lt_of_lt_of_le o.2 hn⟩
    let i : Fin M := ⟨idx.1 / M, Nat.div_lt_of_lt_mul idx.2⟩
    let j : Fin M := ⟨idx.1 % M, Nat.mod_lt _ (pos_of_lt_mul_self idx.2)⟩
    let k0 : Fin r := ⟨0, hr⟩
    let m : Fin (2 * M * r) →₀ ℕ :=
      Finsupp.single (rectMatMulIdxL i k0) 1 + Finsupp.single (rectMatMulIdxR k0 j) 1
    have hcoeff := congrArg (fun p : MvPolynomial (Fin (2 * M * r)) F => p.coeff m) h0
    simp only [rectMatMulGen, MvPolynomial.coeff_sum, AddMonoidAlgebra.coeff_zero,
      Finsupp.zero_apply] at hcoeff
    rw [Finset.sum_eq_single k0] at hcoeff
    · have hX : (X (rectMatMulIdxL i k0) * X (rectMatMulIdxR k0 j) :
          MvPolynomial (Fin (2 * M * r)) F) = monomial m 1 := by
        simp [m, MvPolynomial.X]
      rw [hX, MvPolynomial.coeff_monomial, ite_eq_left rfl] at hcoeff
      exact one_ne_zero hcoeff
    · intro k _ hk
      have hX : (X (rectMatMulIdxL i k) * X (rectMatMulIdxR k j) :
          MvPolynomial (Fin (2 * M * r)) F) =
          monomial (Finsupp.single (rectMatMulIdxL i k) 1 +
            Finsupp.single (rectMatMulIdxR k j) 1) 1 := by
        simp [MvPolynomial.X]
      rw [hX, MvPolynomial.coeff_monomial]
      have hne_m : Finsupp.single (rectMatMulIdxL i k) 1 +
          Finsupp.single (rectMatMulIdxR k j) 1 ≠ m := by
        intro heq
        have hv := congrArg (fun f : Fin (2 * M * r) →₀ ℕ => f (rectMatMulIdxL i k)) heq
        have hltL : (rectMatMulIdxL i k).1 < M * r := by
          simp only [rectMatMulIdxL_val]
          calc i.1 * r + k.1 < i.1 * r + r := Nat.add_lt_add_left k.2 _
            _ = (i.1 + 1) * r := by ring
            _ ≤ M * r := Nat.mul_le_mul_right r i.2
        have hneR : rectMatMulIdxR k0 j ≠ rectMatMulIdxL i k := by
          intro h; have := congrArg Fin.val h; simp only [rectMatMulIdxR_val] at this; omega
        have hneL : rectMatMulIdxL i k0 ≠ rectMatMulIdxL i k := by
          intro h
          have h1 := congrArg Fin.val h
          simp only [rectMatMulIdxL_val] at h1
          exact hk (Fin.ext (by omega))
        simp [m, hneR, hneL] at hv
      simp [hne_m]
    · intro h; exact absurd (Finset.mem_univ _) h
  exact hhom.totalDegree hne

/-- Product-depth-1 homogeneous `SPFormula` of `3 * r + 1` nodes for coordinate `o` of
`rectMatMulGen`. -/
@[expose] def rectMatMulFormula (F : Type*) [CommRing F] (M r n : ℕ) (hn : n ≤ M * M)
    (o : Fin n) : SPFormula F (2 * M * r) :=
  let idx : Fin (M * M) := ⟨o.1, lt_of_lt_of_le o.2 hn⟩
  let i : Fin M := ⟨idx.1 / M, Nat.div_lt_of_lt_mul idx.2⟩
  let j : Fin M := ⟨idx.1 % M, Nat.mod_lt _ (Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt idx.2))⟩
  SPFormula.add (fun _ : Fin r => (1 : F)) fun k =>
    SPFormula.mul ![Formula.input (rectMatMulIdxL i k), Formula.input (rectMatMulIdxR k j)]

theorem polynomial_rectMatMulFormula (F : Type*) [CommRing F] (M r n : ℕ) (hn : n ≤ M * M)
    (o : Fin n) : (rectMatMulFormula F M r n hn o).polynomial = rectMatMulGen F M r n hn o := by
  simp [rectMatMulFormula, rectMatMulGen, SPFormula.polynomial_add, SPFormula.polynomial_mul,
    Fin.prod_univ_two]

theorem isHomSPFormula_rectMatMulFormula (F : Type*) [CommRing F] (M r n : ℕ) (hn : n ≤ M * M)
    (o : Fin n) :
    IsHomSPFormula (rectMatMulFormula F M r n hn o) 2 :=
  .add _ _ 2 fun k => by
    have hmul : IsHomSPFormula
        (SPFormula.mul ![Formula.input (rectMatMulIdxL ⟨o.1 / M, Nat.div_lt_of_lt_mul
          (lt_of_lt_of_le o.2 hn)⟩ k),
          Formula.input (rectMatMulIdxR k ⟨o.1 % M, Nat.mod_lt _
            (pos_of_lt_mul_self (lt_of_lt_of_le o.2 hn))⟩)] : SPFormula F (2 * M * r))
        (∑ _ : Fin 2, 1) :=
      .mul _ (fun _ => 1) fun t => by fin_cases t <;> exact .input _
    simpa using hmul

theorem nodeCount_rectMatMulFormula (F : Type*) [CommRing F] (M r n : ℕ) (hn : n ≤ M * M)
    (o : Fin n) : (rectMatMulFormula F M r n hn o).nodeCount = 3 * r + 1 := by
  unfold rectMatMulFormula SPFormula.add SPFormula.mul
  simp only [Formula.nodeCount_gate, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Formula.nodeCount_input, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    SigmaPiOp.arity]
  omega

theorem size_rectMatMulFormula (F : Type*) [CommRing F] (M r n : ℕ) (hn : n ≤ M * M)
    (o : Fin n) : (rectMatMulFormula F M r n hn o).size = r + 1 := by
  unfold rectMatMulFormula SPFormula.add SPFormula.mul
  simp only [Formula.size, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, SigmaPiOp.arity]
  omega

theorem productDepth_rectMatMulFormula_le (F : Type*) [CommRing F] (M r n : ℕ) (hn : n ≤ M * M)
    (o : Fin n) : (rectMatMulFormula F M r n hn o).productDepth ≤ 1 := by
  unfold rectMatMulFormula SPFormula.productDepth SPFormula.add SPFormula.mul
  simp only [Formula.depthWith_gate, SigmaPiOp.mulCost_add, add_zero]
  refine Finset.sup_le fun k _ => ?_
  simp only [SigmaPiOp.mulCost_mul]
  exact Nat.add_le_add_right
    (Finset.sup_le fun t _ => by fin_cases t <;> simp) 1

/-- Multi-output `ΣΠ` circuit computing `rectMatMulGen F M r n hn` via `Circuit.pi` and
`Formula.toCircuit`, with size `n * (r + 1)` and product-depth `≤ 1`. -/
@[expose] def matrixGenSPCircuit (F : Type*) [CommRing F] (M r n : ℕ) (hn : n ≤ M * M) :
    Circuit (sigmaPiSignature F) (2 * M * r) n :=
  Circuit.pi fun o => (rectMatMulFormula F M r n hn o).toCircuit

theorem size_matrixGenSPCircuit (F : Type*) [CommRing F] (M r n : ℕ) (hn : n ≤ M * M) :
    (matrixGenSPCircuit F M r n hn).size = n * (r + 1) := by
  simp [matrixGenSPCircuit, Circuit.size_pi, Formula.size_toCircuit, size_rectMatMulFormula]

theorem eval_matrixGenSPCircuit (F : Type*) [CommRing F] (M r n : ℕ) (hn : n ≤ M * M)
    (o : Fin n) :
    (matrixGenSPCircuit F M r n hn).eval (sigmaPiInterpretationWith F MvPolynomial.C) X o =
      rectMatMulGen F M r n hn o := by
  rw [matrixGenSPCircuit, Circuit.eval_pi]
  change SPCircuit.polynomial (rectMatMulFormula F M r n hn o).toCircuit = _
  rw [SPCircuit.polynomial_toCircuit, polynomial_rectMatMulFormula]

theorem depthWith_matrixGenSPCircuit_le (F : Type*) [CommRing F] (M r n : ℕ) (hn : n ≤ M * M) :
    (matrixGenSPCircuit F M r n hn).depthWith SigmaPiOp.mulCost ≤ 1 := by
  unfold matrixGenSPCircuit
  refine Circuit.depthWith_pi_le (σ := sigmaPiSignature F) SigmaPiOp.mulCost _ fun o => ?_
  change SPCircuit.productDepth (rectMatMulFormula F M r n hn o).toCircuit ≤ 1
  exact (SPCircuit.productDepth_toCircuit_le _).trans
    (productDepth_rectMatMulFormula_le F M r n hn o)

/-- Naïve binary arithmetic circuit (`Circuit (arithSignature F)`) computing `rectMatMulGen` with
size at most `1 + n * (2 * r)`. -/
theorem exists_naive_rectMatMul_arithCircuit (F : Type*) [CommRing F] (M r n : ℕ)
    (hn : n ≤ M * M) :
    ∃ c : Circuit (arithSignature F) (2 * M * r) n,
      (∀ (x : Fin (2 * M * r) → MvPolynomial (Fin (2 * M * r)) F) (o : Fin n),
        c.eval (arithInterpretationWith F MvPolynomial.C) x o =
          aeval x (rectMatMulGen F M r n hn o)) ∧
      c.size ≤ 1 + n * (2 * r) := by
  let const : F →+* MvPolynomial (Fin (2 * M * r)) F := MvPolynomial.C
  let I := arithInterpretationWith F const
  have hzero : Synthesis I (inputs (2 * M * r))
      {fun _ => (0 : MvPolynomial (Fin (2 * M * r)) F)} 1 := by
    simpa [const, map_zero] using Synthesis.arith_const (K := F) (constant := const)
      (s := inputs (2 * M * r)) (0 : F)
  let s0 : Set ((Fin (2 * M * r) → MvPolynomial (Fin (2 * M * r)) F) →
      MvPolynomial (Fin (2 * M * r)) F) :=
    inputs (2 * M * r) ∪ {fun _ => (0 : MvPolynomial (Fin (2 * M * r)) F)}
  let fOut (o : Fin n) : (Fin (2 * M * r) → MvPolynomial (Fin (2 * M * r)) F) →
      MvPolynomial (Fin (2 * M * r)) F :=
    fun x => aeval x (rectMatMulGen F M r n hn o)
  have hfam : Synthesis I s0 (Set.range fOut) (∑ _ : Fin n, 2 * r) := by
    refine Synthesis.family (I := I) (s := s0) fOut (fun _ => 2 * r) fun o => ?_
    set idx : Fin (M * M) := ⟨o.1, lt_of_lt_of_le o.2 hn⟩
    set i : Fin M := ⟨idx.1 / M, Nat.div_lt_of_lt_mul idx.2⟩
    set j : Fin M := ⟨idx.1 % M, Nat.mod_lt _ (pos_of_lt_mul_self idx.2)⟩
    have h0_mem : (fun _ : Fin (2 * M * r) → MvPolynomial (Fin (2 * M * r)) F =>
        (0 : MvPolynomial (Fin (2 * M * r)) F)) ∈ s0 :=
      Set.mem_union_right _ rfl
    have hsum := Synthesis.arith_sum (K := F) (constant := const) (s := s0) Finset.univ
      (fun k : Fin r => fun x : Fin (2 * M * r) → MvPolynomial (Fin (2 * M * r)) F =>
        x (rectMatMulIdxL i k) * x (rectMatMulIdxR k j))
      (fun _ => 1) h0_mem
      (fun k _ =>
        Synthesis.arith_mul (K := F) (constant := const)
          (Set.mem_union_left _ ⟨rectMatMulIdxL i k, rfl⟩)
          (Set.mem_union_left _ ⟨rectMatMulIdxR k j, rfl⟩))
    refine hsum.mono Set.Subset.rfl ?_ ?_
    · rintro g rfl
      funext x
      simp only [fOut, rectMatMulGen, map_sum, map_mul, aeval_X, idx, i, j]
    · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      omega
  have hsyn : Synthesis I (inputs (2 * M * r)) (Set.range fOut) (1 + n * (2 * r)) :=
    (hzero.trans hfam).mono Set.Subset.rfl Set.Subset.rfl (by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; omega)
  obtain ⟨c, hc_eval, hc_size⟩ := hsyn.exists_circuit_outputs
  exact ⟨c, fun x o => congrFun (hc_eval x) o, hc_size⟩

/-- Fast rectangular matrix multiplication arithmetic circuit (`Circuit (arithSignature F)`)
computing `rectMatMulGen F M r n hn` in `O(M^2 * (log r)^2)` gates when `1 ≤ r` and
`(4 * r) ^ 9 ≤ M`, wrapping `FastRectMatMul.fastRectMatMul_circuit_of_pow_nine`. -/
theorem exists_fast_rectMatMul_arithCircuit (F : Type*) [CommRing F] {M r n : ℕ}
    (hr : 1 ≤ r) (hMr : (4 * r) ^ 9 ≤ M) (hn : n ≤ M * M) :
    ∃ c : Circuit (arithSignature F) (2 * M * r) n,
      (∀ (x : Fin (2 * M * r) → MvPolynomial (Fin (2 * M * r)) F) (o : Fin n),
        c.eval (arithInterpretationWith F MvPolynomial.C) x o =
          aeval x (rectMatMulGen F M r n hn o)) ∧
      c.size ≤ 2 + 4640 * (10 * (Nat.log 2 r + 1) + 1) ^ 2 * M ^ 2 := by
  obtain ⟨c0, hc0_eval, hc0_size⟩ :=
    fastRectMatMul_circuit_of_pow_nine (MvPolynomial.C : F →+* MvPolynomial (Fin (2 * M * r)) F)
      hr hMr
  let c : Circuit (arithSignature F) (2 * M * r) n :=
    c0.comapOutputs fun o => ⟨o.1, lt_of_lt_of_le o.2 hn⟩
  refine ⟨c, ?_, hc0_size⟩
  intro x o
  let idx : Fin (M * M) := ⟨o.1, lt_of_lt_of_le o.2 hn⟩
  let i : Fin M := ⟨idx.1 / M, Nat.div_lt_of_lt_mul idx.2⟩
  let j : Fin M := ⟨idx.1 % M, Nat.mod_lt _ (pos_of_lt_mul_self idx.2)⟩
  have hidx : rectMatMulOutIdx i j = idx := by
    apply Fin.ext
    simp only [rectMatMulOutIdx_val, i, j]
    exact Nat.div_add_mod' idx.1 M
  change c0.eval (arithInterpretationWith F MvPolynomial.C) x idx = _
  rw [← hidx, hc0_eval x i j]
  simp [rectMatMulGen, map_sum, map_mul, idx, i, j]

/-- Border closure of `n`-variate simple `ΣΠ` circuits of size `≤ s` and product-depth `≤ Δ`. -/
@[expose] def borderSPCircuitClass (F : Type*) [Field F] (n s Δ : ℕ) :
    Set (MvPolynomial (Fin n) F) :=
  {f | ∃ C : SPCircuit F⸨X⸩ n, C.IsSimple ∧ C.size ≤ s ∧ C.productDepth ≤ Δ ∧
    Approximates C.polynomial f}

/-- Border closure of `n`-variate `ΣΠ` formulas of size (`nodeCount`) `≤ s` and
product-depth `≤ Δ`. -/
@[expose] def borderSPFormulaClass (F : Type*) [Field F] (n s Δ : ℕ) :
    Set (MvPolynomial (Fin n) F) :=
  {f | ∃ Φ : SPFormula F⸨X⸩ n, Φ.nodeCount ≤ s ∧ Φ.productDepth ≤ Δ ∧
    Approximates Φ.polynomial f}

/-- Border closure of `n`-variate arbitrary-depth `ΣΠ` formulas of size (`nodeCount`) `≤ s`. -/
@[expose] def borderFormulaClass (F : Type*) [Field F] (n s : ℕ) :
    Set (MvPolynomial (Fin n) F) :=
  {f | ∃ Φ : SPFormula F⸨X⸩ n, Φ.nodeCount ≤ s ∧ Approximates Φ.polynomial f}

/-- Border closure of `n`-variate homogeneous `ΣΠ` formulas of size (`nodeCount`) `≤ s`. -/
@[expose] def borderHomFormulaClass (F : Type*) [Field F] (n s : ℕ) :
    Set (MvPolynomial (Fin n) F) :=
  {f | ∃ (d : ℕ) (Φ : SPFormula F⸨X⸩ n), IsHomSPFormula Φ d ∧ Φ.nodeCount ≤ s ∧
    Approximates Φ.polynomial f}

end MatrixGenCircuits

end Papers.arxiv_2112_00792
