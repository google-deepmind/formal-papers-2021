module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dominik Kirst, Dominique Larchey-Wendling,
   "Trakhtenbrot's Theorem in Coq: Finite Model Theory through the Constructive Lens",
   arXiv:2104.14445 (v5), https://arxiv.org/abs/2104.14445, DOI:
   https://doi.org/10.46298/lmcs-18(2:17)2022. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import «Papers».arxiv_2104_14445.DiscreteModels
public import «Papers».arxiv_2104_14445.HFSCompression
import all «Papers».arxiv_2104_14445.Defs
import all «Papers».arxiv_2104_14445.FirstOrder
import all «Papers».arxiv_2104_14445.DiscreteModels
import all «Papers».arxiv_2104_14445.HFSCompression

/-!
# First-Order Signature Reductions (Sections 4.3–4.5)

This module formalizes Sections 4.3, the theorem-level summary of Section 4.4, and Section 4.5 of
Kirst and Larchey-Wendling (`arXiv:2104.14445v5`):

1. **Function symbol elimination** (`remove_functions`, Lemma 4.9): replacing function symbols of
   a finite signature by total functional relations over interpreted equality.
2. **Bounded-arity relational compression** (`fsat_uniform`, `fsat_one_rel`, `fsat_nocst`,
   Fact 4.11; `fsat_rel_bounded_one_rel`, Lemma 4.10): normalizing predicate arities, merging
   predicates using constant symbols, and replacing constants with fresh variables.
3. **Binary compression summary** (`compress_relations`, `compress_relations_fsat`, Theorem 4.12):
   exposing `FSAT' (relSig n) ⪯ FSAT binarySig` and `FSAT (relSig n) ⪯ FSAT binarySig`.
4. **Arbitrary discrete signatures to binary** (`fin_sig_to_binary`, `discrete_to_binary`,
   Theorem 4.14): reducing finite satisfiability for any discrete signature to `binarySig`.
5. **Binary relations to function-relation signatures and arbitrary embeddings**
   (`fsat_rel2_to_funN_rel1`, Lemma 4.15; `fsat_rel_2_to_n`, `fsat_relN_any`,
   `fsat_funN_rel1_any`, Fact 4.16).

## Main declarations

- `Papers.arxiv_2104_14445.noFuncsSig`, `termToForm`, `remove_functions` (Lemma 4.9)
- `Papers.arxiv_2104_14445.unifPredsSig`, `oneRelSig`, `emptyFuncsSig`
- `Papers.arxiv_2104_14445.fsat_uniform`, `fsat_one_rel`, `fsat_nocst` (Fact 4.11)
- `Papers.arxiv_2104_14445.fsat_rel_bounded_one_rel` (Lemma 4.10)
- `Papers.arxiv_2104_14445.compress_relations`, `compress_relations_fsat` (Theorem 4.12)
- `Papers.arxiv_2104_14445.fin_sig_to_binary`, `discrete_to_binary` (Theorem 4.14)
- `Papers.arxiv_2104_14445.fsat_rel2_to_funN_rel1` (Lemma 4.15)
- `Papers.arxiv_2104_14445.fsat_rel_2_to_n`, `fsat_relN_any`, `fsat_funN_rel1_any` (Fact 4.16)
-/

public section

namespace Papers.arxiv_2104_14445

universe u v w u' v'

/-! ### Shared List and Vector Utilities -/

private lemma finToList_forall_iff {α : Type _} {n : ℕ} (f : Fin n → α) (p : α → Prop) :
    (∀ a ∈ finToList f, p a) ↔ ∀ i : Fin n, p (f i) := by
  simp only [mem_finToList_iff]
  exact ⟨fun h i => h (f i) ⟨i, rfl⟩, fun h _ ⟨i, hi⟩ => hi ▸ h i⟩

private lemma vec_eval_snoc {S : FOSig.{u, v}} {D : Type w} (M : FOModel S D) (ρ : ℕ → D)
    {k : ℕ} (ts : Fin k → FOTerm S) (t : FOTerm S) :
    (fun j : Fin (k + 1) => (Fin.snoc (α := fun _ => FOTerm S) ts t j).eval M ρ) =
    Fin.snoc (α := fun _ => D) (fun i => (ts i).eval M ρ) (t.eval M ρ) := by
  funext j; refine Fin.lastCases ?_ ?_ j <;> simp

private def listMaxNat : List ℕ → ℕ
  | [] => 0
  | x :: l => max x (listMaxNat l)

private lemma le_listMaxNat : ∀ {x : ℕ} {l : List ℕ}, x ∈ l → x ≤ listMaxNat l
  | _, [], h => nomatch h
  | x, y :: l, h => by
    rcases List.mem_cons.mp h with rfl | hl
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (le_listMaxNat hl) (Nat.le_max_right _ _)

private def findIdx {α : Type u} [DecidableEq α] (a : α) : List α → ℕ
  | [] => 0
  | x :: l => if x = a then 0 else findIdx a l + 1

private lemma findIdx_lt {α : Type u} [DecidableEq α] {a : α} :
    ∀ {l : List α}, a ∈ l → findIdx a l < l.length
  | [], h => nomatch h
  | x :: l, h => by
    simp only [findIdx, List.length_cons]
    split_ifs with hxa
    · exact Nat.zero_lt_succ _
    · rcases List.mem_cons.mp h with rfl | hl
      · exact absurd rfl hxa
      · exact Nat.succ_lt_succ (findIdx_lt hl)

private lemma getElem_findIdx {α : Type u} [DecidableEq α] {a : α} :
    ∀ {l : List α} (ha : a ∈ l), l[findIdx a l]'(findIdx_lt ha) = a
  | [], ha => nomatch ha
  | x :: l, ha => by
    simp only [findIdx]
    split_ifs with hxa
    · exact hxa
    · rcases List.mem_cons.mp ha with rfl | hl
      · exact absurd rfl hxa
      · exact getElem_findIdx hl

/-! ### Section 4.3: Removing Function Symbols (Lemma 4.9) -/

/-- Signature obtained from `S` by erasing all function symbols and introducing a binary equality
symbol `Sum.inl ()`, `(k + 1)`-ary graph relations `Sum.inr (Sum.inl f)` for each `f : S.Funcs`,
and the original relation symbols `Sum.inr (Sum.inr P)` (Section 4.3). -/
abbrev noFuncsSig (S : FOSig.{u, v}) : FOSig.{0, max u v} where
  Funcs := Empty
  Preds := Unit ⊕ S.Funcs ⊕ S.Preds
  arFuncs := Empty.elim
  arPreds
    | .inl () => 2
    | .inr (.inl f) => S.arFuncs f + 1
    | .inr (.inr P) => S.arPreds P

private def nfEqAtom {S : FOSig.{u, v}} (x y : ℕ) : FOForm (noFuncsSig S) :=
  .atom (.inl ()) (vec2 rfl (.var x) (.var y))

private def nfFuncAtom {S : FOSig.{u, v}} (f : S.Funcs)
    (ts : Fin (S.arFuncs f + 1) → FOTerm (noFuncsSig S)) : FOForm (noFuncsSig S) :=
  .atom (.inr (.inl f)) ts

private def nfPredAtom {S : FOSig.{u, v}} (P : S.Preds)
    (ts : Fin (S.arPreds P) → FOTerm (noFuncsSig S)) : FOForm (noFuncsSig S) :=
  .atom (.inr (.inr P)) ts

/-- Flattening of a first-order term `t` over `S` into a formula over `noFuncsSig S` equivalent
to `x ≡ t`, where `offset` shifts variables of `t` past local binders (Lemma 4.9). -/
def termToForm {S : FOSig.{u, v}} (offset : ℕ) : FOTerm S → ℕ → FOForm (noFuncsSig S)
  | .var y, x => nfEqAtom x (y + offset)
  | .func f ts, x =>
    let k := S.arFuncs f
    let args := FOForm.bigConj (finToList fun i : Fin k => termToForm (offset + k) (ts i) i.1)
    let fargs : Fin (k + 1) → FOTerm (noFuncsSig S) :=
      Fin.snoc (α := fun _ => FOTerm (noFuncsSig S)) (fun i => .var i.1) (.var (x + k))
    FOForm.iterEx k (FOForm.conj args (nfFuncAtom f fargs))

private def flattenForm {S : FOSig.{u, v}} : FOForm S → FOForm (noFuncsSig S)
  | .bot => .bot
  | .atom P ts =>
    let k := S.arPreds P
    let args := FOForm.bigConj (finToList fun i : Fin k => termToForm k (ts i) i.1)
    FOForm.iterEx k (FOForm.conj args (nfPredAtom P (fun i => .var i.1)))
  | .bin op φ ψ => .bin op (flattenForm φ) (flattenForm ψ)
  | .quant q φ => .quant q (flattenForm φ)

private def funcTotalForm {S : FOSig.{u, v}} (f : S.Funcs) : FOForm (noFuncsSig S) :=
  let k := S.arFuncs f
  let args : Fin (k + 1) → FOTerm (noFuncsSig S) :=
    Fin.snoc (α := fun _ => FOTerm (noFuncsSig S)) (fun i => .var (i.1 + 1)) (.var 0)
  FOForm.iterAll k (FOForm.ex (nfFuncAtom f args))

private def funcFunForm {S : FOSig.{u, v}} (f : S.Funcs) : FOForm (noFuncsSig S) :=
  let k := S.arFuncs f
  let args₁ : Fin (k + 1) → FOTerm (noFuncsSig S) :=
    Fin.snoc (α := fun _ => FOTerm (noFuncsSig S)) (fun i => .var (i.1 + 2)) (.var 1)
  let args₂ : Fin (k + 1) → FOTerm (noFuncsSig S) :=
    Fin.snoc (α := fun _ => FOTerm (noFuncsSig S)) (fun i => .var (i.1 + 2)) (.var 0)
  FOForm.iterAll k (FOForm.all (FOForm.all
    (FOForm.imp (nfFuncAtom f args₁) (FOForm.imp (nfFuncAtom f args₂) (nfEqAtom 1 0)))))

private def funcAxiom {S : FOSig.{u, v}} (f : S.Funcs) : FOForm (noFuncsSig S) :=
  FOForm.conj (funcTotalForm f) (funcFunForm f)

private def removeFuncsForm {S : FOSig.{u, v}} (hfinF : ListFinite S.Funcs)
    (φ : FOForm S) : FOForm (noFuncsSig S) :=
  FOForm.conj (FOForm.bigConj (hfinF.elems.map funcAxiom)) (flattenForm φ)

private lemma sat_nfEqAtom {S : FOSig.{u, v}} {D : Type w} (M' : FOModel (noFuncsSig S) D)
    (x y : ℕ) (τ : ℕ → D) :
    (nfEqAtom x y).Sat M' τ ↔ vec2 rfl (τ x) (τ y) ∈ M'.evalPred (.inl ()) := by
  rw [nfEqAtom, FOForm.sat_atom, vec2_comp]; rfl

private lemma sat_nfFuncAtom {S : FOSig.{u, v}} {D : Type w} (M' : FOModel (noFuncsSig S) D)
    (f : S.Funcs) (ts : Fin (S.arFuncs f + 1) → FOTerm (noFuncsSig S)) (τ : ℕ → D) :
    (nfFuncAtom f ts).Sat M' τ ↔
      (fun i => (ts i).eval M' τ) ∈ M'.evalPred (.inr (.inl f)) := by
  rw [nfFuncAtom, FOForm.sat_atom]

private lemma sat_nfPredAtom {S : FOSig.{u, v}} {D : Type w} (M' : FOModel (noFuncsSig S) D)
    (P : S.Preds) (ts : Fin (S.arPreds P) → FOTerm (noFuncsSig S)) (τ : ℕ → D) :
    (nfPredAtom P ts).Sat M' τ ↔
      (fun i => (ts i).eval M' τ) ∈ M'.evalPred (.inr (.inr P)) := by
  rw [nfPredAtom, FOForm.sat_atom]

private lemma nfEqAtom_sat_iff {S : FOSig.{u, v}} {D : Type w} (M' : FOModel (noFuncsSig S) D)
    (heq : ∀ a b : D, vec2 rfl a b ∈ M'.evalPred (.inl ()) ↔ a = b) (x y : ℕ) (τ : ℕ → D) :
    (nfEqAtom x y).Sat M' τ ↔ τ x = τ y :=
  (sat_nfEqAtom M' x y τ).trans (heq (τ x) (τ y))

private lemma termToForm_sat_iff {S : FOSig.{u, v}} {D : Type w}
    (M : FOModel S D) (M' : FOModel (noFuncsSig S) D)
    (heq : ∀ a b : D, vec2 rfl a b ∈ M'.evalPred (.inl ()) ↔ a = b)
    (hfunc : ∀ (f : S.Funcs) (v : Fin (S.arFuncs f) → D) (y : D),
      Fin.snoc (α := fun _ => D) v y ∈ M'.evalPred (.inr (.inl f)) ↔ y = M.evalFunc f v) :
    ∀ (t : FOTerm S) (offset x : ℕ) (ρ τ : ℕ → D), (∀ y, τ (y + offset) = ρ y) →
      ((termToForm offset t x).Sat M' τ ↔ τ x = t.eval M ρ)
  | .var y, offset, x, ρ, τ, hρ => by
    simp only [termToForm, nfEqAtom_sat_iff M' heq, FOTerm.eval_var, hρ y]
  | .func f ts, offset, x, ρ, τ, hρ => by
    simp only [termToForm, FOForm.sat_iterEx, FOForm.sat_conj, FOForm.sat_bigConj,
      finToList_forall_iff, FOTerm.eval_func]
    let k := S.arFuncs f
    have hsub : ∀ (v : Fin k → D) (i : Fin k),
        (termToForm (offset + k) (ts i) i.1).Sat M' (prependVec v τ) ↔
          v i = (ts i).eval M ρ := fun v i => by
      have hshift : ∀ y, prependVec v τ (y + (offset + k)) = ρ y := fun y => by
        have hadd : y + (offset + k) = k + (y + offset) := by omega
        rw [hadd, prependVec_add, hρ]
      have hih := termToForm_sat_iff M M' heq hfunc (ts i) (offset + k) i.1 ρ
        (prependVec v τ) hshift
      rwa [prependVec_lt] at hih
    have hfn : ∀ v : Fin k → D,
        (nfFuncAtom f (Fin.snoc (α := fun _ => FOTerm (noFuncsSig S))
          (fun i => .var i.1) (.var (x + k)))).Sat M' (prependVec v τ) ↔
          τ x = M.evalFunc f v := fun v => by
      rw [sat_nfFuncAtom]
      have heval : (fun i =>
          (Fin.snoc (α := fun _ => FOTerm (noFuncsSig S))
            (fun i => .var i.1) (.var (x + k)) i).eval M' (prependVec v τ)) =
          Fin.snoc (α := fun _ => D) v (τ x) := by
        rw [vec_eval_snoc]; congr 1
        · funext i; exact prependVec_lt v τ i
        · simp only [FOTerm.eval_var]; rw [Nat.add_comm x k, prependVec_add]
      rw [heval]; exact hfunc f v (τ x)
    constructor
    · rintro ⟨v, hargs, hfat⟩
      have hveq : v = fun i => (ts i).eval M ρ := funext fun i => (hsub v i).mp (hargs i)
      rw [← hveq]; exact (hfn v).mp hfat
    · intro heqval
      exact ⟨fun i => (ts i).eval M ρ, fun i => (hsub _ i).mpr rfl, (hfn _).mpr heqval⟩

private lemma flattenForm_sat_iff {S : FOSig.{u, v}} {D : Type w}
    (M : FOModel S D) (M' : FOModel (noFuncsSig S) D)
    (heq : ∀ a b : D, vec2 rfl a b ∈ M'.evalPred (.inl ()) ↔ a = b)
    (hfunc : ∀ (f : S.Funcs) (v : Fin (S.arFuncs f) → D) (y : D),
      Fin.snoc (α := fun _ => D) v y ∈ M'.evalPred (.inr (.inl f)) ↔ y = M.evalFunc f v)
    (hpred : ∀ (P : S.Preds) (v : Fin (S.arPreds P) → D),
      v ∈ M'.evalPred (.inr (.inr P)) ↔ v ∈ M.evalPred P) :
    ∀ (φ : FOForm S) (ρ : ℕ → D), (flattenForm φ).Sat M' ρ ↔ φ.Sat M ρ
  | .bot, _ => Iff.rfl
  | .atom P ts, ρ => by
    simp only [flattenForm, FOForm.sat_iterEx, FOForm.sat_conj, FOForm.sat_bigConj,
      finToList_forall_iff, sat_nfPredAtom]
    let k := S.arPreds P
    have hsub : ∀ (v : Fin k → D) (i : Fin k),
        (termToForm k (ts i) i.1).Sat M' (prependVec v ρ) ↔ v i = (ts i).eval M ρ := fun v i => by
      have hshift : ∀ y, prependVec v ρ (y + k) = ρ y := fun y => by
        rw [Nat.add_comm y k, prependVec_add]
      have hih := termToForm_sat_iff M M' heq hfunc (ts i) k i.1 ρ (prependVec v ρ) hshift
      rwa [prependVec_lt] at hih
    have hvec : ∀ v : Fin k → D,
        (fun i : Fin k => (FOTerm.var i.1).eval M' (prependVec v ρ)) = v :=
      fun v => funext fun i => prependVec_lt v ρ i
    constructor
    · rintro ⟨v, hargs, hpat⟩
      rw [hvec v, hpred] at hpat
      have hveq : v = fun i => (ts i).eval M ρ := funext fun i => (hsub v i).mp (hargs i)
      rw [FOForm.sat_atom, ← hveq]; exact hpat
    · intro hsat
      refine ⟨fun i => (ts i).eval M ρ, fun i => (hsub _ i).mpr rfl, ?_⟩
      rw [FOForm.sat_atom] at hsat; rwa [hvec, hpred]
  | .bin op φ ψ, ρ => by
    have hφ := flattenForm_sat_iff M M' heq hfunc hpred φ ρ
    have hψ := flattenForm_sat_iff M M' heq hfunc hpred ψ ρ
    cases op <;> simp [flattenForm, FOForm.Sat, BinOp.eval, hφ, hψ]
  | .quant q φ, ρ => by
    have hstep := fun a : D => flattenForm_sat_iff M M' heq hfunc hpred φ (deBruijnExt a ρ)
    cases q <;> simp [flattenForm, FOForm.Sat, Quant.eval, hstep]

private lemma funcTotalForm_sat_iff {S : FOSig.{u, v}} {D : Type w}
    (M' : FOModel (noFuncsSig S) D) (f : S.Funcs) (ρ : ℕ → D) :
    (funcTotalForm f).Sat M' ρ ↔
      ∀ v : Fin (S.arFuncs f) → D, ∃ y : D,
        Fin.snoc (α := fun _ => D) v y ∈ M'.evalPred (.inr (.inl f)) := by
  simp only [funcTotalForm, FOForm.sat_iterAll, FOForm.sat_ex, sat_nfFuncAtom]
  refine forall_congr' fun v => exists_congr fun y => iff_of_eq (congrArg (· ∈ M'.evalPred _) ?_)
  rw [vec_eval_snoc]; congr 1; funext i; exact prependVec_lt v ρ i

private lemma funcFunForm_sat_iff {S : FOSig.{u, v}} {D : Type w}
    (M' : FOModel (noFuncsSig S) D)
    (heq : ∀ a b : D, vec2 rfl a b ∈ M'.evalPred (.inl ()) ↔ a = b)
    (f : S.Funcs) (ρ : ℕ → D) :
    (funcFunForm f).Sat M' ρ ↔
      ∀ (v : Fin (S.arFuncs f) → D) (y₁ y₂ : D),
        Fin.snoc (α := fun _ => D) v y₁ ∈ M'.evalPred (.inr (.inl f)) →
        Fin.snoc (α := fun _ => D) v y₂ ∈ M'.evalPred (.inr (.inl f)) → y₁ = y₂ := by
  simp only [funcFunForm, FOForm.sat_iterAll, FOForm.sat_all, FOForm.sat_imp, sat_nfFuncAtom,
    nfEqAtom_sat_iff M' heq, deBruijnExt_zero, deBruijnExt_succ]
  refine forall_congr' fun v => forall_congr' fun y₁ => forall_congr' fun y₂ => ?_
  have h1 : (fun i =>
      (Fin.snoc (α := fun _ => FOTerm (noFuncsSig S))
        (fun i => .var (i.1 + 2)) (.var 1) i).eval M'
        (deBruijnExt y₂ (deBruijnExt y₁ (prependVec v ρ)))) =
      Fin.snoc (α := fun _ => D) v y₁ := by
    rw [vec_eval_snoc]; congr 1; funext i; exact prependVec_lt v ρ i
  have h2 : (fun i =>
      (Fin.snoc (α := fun _ => FOTerm (noFuncsSig S))
        (fun i => .var (i.1 + 2)) (.var 0) i).eval M'
        (deBruijnExt y₂ (deBruijnExt y₁ (prependVec v ρ)))) =
      Fin.snoc (α := fun _ => D) v y₂ := by
    rw [vec_eval_snoc]; congr 1; funext i; exact prependVec_lt v ρ i
  rw [h1, h2]

/-- Lemma 4.9 (`FIN_DISCR_DEC_SAT_FIN_DEC_EQ_NOSYMS_SAT`): For any finite type of function
symbols, discrete finite satisfiability reduces to finite satisfiability with interpreted equality
over the function-free signature `noFuncsSig S`. -/
def remove_functions {S : FOSig.{u, v}} (hfinF : ListFinite S.Funcs) :
    ManyOneRed (FSAT' S) (FSATEQ (noFuncsSig S) (.inl ()) rfl) where
  toFun := removeFuncsForm hfinF
  spec φ := by
    constructor
    · rintro ⟨D, hdecD, M, hfinD, hdecM, ρ, hsat⟩
      let M' : FOModel (noFuncsSig S) D :=
        { evalFunc := fun f => Empty.elim f
          evalPred
            | .inl () => {v | v ⟨0, Nat.zero_lt_two⟩ = v ⟨1, Nat.one_lt_two⟩}
            | .inr (.inl f) => {v | M.evalFunc f (Fin.init v) = v (Fin.last (S.arFuncs f))}
            | .inr (.inr P) => M.evalPred P }
      have hdecM' : FOModelDecidable M' := fun P v => by
        rcases P with ⟨⟩ | f | P
        · exact hdecD _ _
        · exact hdecD _ _
        · exact hdecM P v
      have heqM' : ∀ x y : D, vec2 rfl x y ∈ M'.evalPred (.inl ()) ↔ x = y := fun x y => by
        change (vec2 rfl x y ⟨0, Nat.zero_lt_two⟩ = vec2 rfl x y ⟨1, Nat.one_lt_two⟩) ↔ x = y
        rw [vec2_zero, vec2_one]
      have hfuncM' : ∀ (f : S.Funcs) (v : Fin (S.arFuncs f) → D) (y : D),
          Fin.snoc (α := fun _ => D) v y ∈ M'.evalPred (.inr (.inl f)) ↔ y = M.evalFunc f v :=
        fun f v y => by
          change (M.evalFunc f (Fin.init (Fin.snoc (α := fun _ => D) v y)) =
            Fin.snoc (α := fun _ => D) v y (Fin.last (S.arFuncs f))) ↔ y = M.evalFunc f v
          rw [Fin.init_snoc, Fin.snoc_last, eq_comm]
      refine ⟨D, M', hfinD, hdecM', ρ, heqM', ?_⟩
      simp only [removeFuncsForm, FOForm.sat_conj, FOForm.sat_bigConj, List.mem_map]
      refine ⟨?_, (flattenForm_sat_iff M M' heqM' hfuncM' (fun _ _ => Iff.rfl) φ ρ).mpr hsat⟩
      rintro ψ ⟨f, _, rfl⟩
      simp only [funcAxiom, FOForm.sat_conj, funcTotalForm_sat_iff, funcFunForm_sat_iff M' heqM']
      refine ⟨fun v => ⟨M.evalFunc f v, (hfuncM' f v (M.evalFunc f v)).mpr rfl⟩,
        fun v y₁ y₂ h₁ h₂ => ?_⟩
      rw [(hfuncM' f v y₁).mp h₁, (hfuncM' f v y₂).mp h₂]
    · rintro ⟨D, M', hfinD, hdecM', ρ, heqM', hsat⟩
      have hdecD : DecidableEq D := fun x y =>
        let _ := hdecM' (.inl ()) (vec2 rfl x y); decidable_of_iff _ (heqM' x y)
      simp only [removeFuncsForm, FOForm.sat_conj, FOForm.sat_bigConj, List.mem_map] at hsat
      rcases hsat with ⟨hax, hflat⟩
      have htot : ∀ (f : S.Funcs) (v : Fin (S.arFuncs f) → D),
          ∃ y : D, Fin.snoc (α := fun _ => D) v y ∈ M'.evalPred (.inr (.inl f)) := fun f v => by
        have hf := hax (funcAxiom f) ⟨f, hfinF.complete f, rfl⟩
        rw [funcAxiom, FOForm.sat_conj, funcTotalForm_sat_iff] at hf; exact hf.1 v
      have hfun : ∀ (f : S.Funcs) (v : Fin (S.arFuncs f) → D) (y₁ y₂ : D),
          Fin.snoc (α := fun _ => D) v y₁ ∈ M'.evalPred (.inr (.inl f)) →
          Fin.snoc (α := fun _ => D) v y₂ ∈ M'.evalPred (.inr (.inl f)) → y₁ = y₂ :=
        fun f v y₁ y₂ => by
          have hf := hax (funcAxiom f) ⟨f, hfinF.complete f, rfl⟩
          rw [funcAxiom, FOForm.sat_conj, funcFunForm_sat_iff M' heqM'] at hf
          exact hf.2 v y₁ y₂
      let evalF : (f : S.Funcs) → (Fin (S.arFuncs f) → D) → D := fun f v =>
        (hfinD.elems.find? fun y =>
          @decide (Fin.snoc (α := fun _ => D) v y ∈ M'.evalPred (.inr (.inl f)))
            (hdecM' _ _)).getD (ρ 0)
      have hevalF_spec : ∀ (f : S.Funcs) (v : Fin (S.arFuncs f) → D),
          Fin.snoc (α := fun _ => D) v (evalF f v) ∈ M'.evalPred (.inr (.inl f)) := fun f v => by
        dsimp only [evalF]
        cases hfind : hfinD.elems.find? (fun y =>
            @decide (Fin.snoc (α := fun _ => D) v y ∈ M'.evalPred (.inr (.inl f)))
              (hdecM' _ _)) with
        | none =>
          exfalso
          obtain ⟨y₀, hy₀⟩ := htot f v
          have hfalse := List.find?_eq_none.mp hfind y₀ (hfinD.complete y₀)
          have htrue : @decide (Fin.snoc (α := fun _ => D) v y₀ ∈ M'.evalPred (.inr (.inl f)))
              (hdecM' _ _) = true := by
            have := hdecM' (.inr (.inl f)) (Fin.snoc (α := fun _ => D) v y₀); simp [hy₀]
          simp [htrue] at hfalse
        | some y =>
          have hsome := List.find?_some hfind
          have := hdecM' (.inr (.inl f)) (Fin.snoc (α := fun _ => D) v y); simpa using hsome
      let M : FOModel S D :=
        { evalFunc := evalF, evalPred := fun P => M'.evalPred (.inr (.inr P)) }
      have hfuncM : ∀ (f : S.Funcs) (v : Fin (S.arFuncs f) → D) (y : D),
          Fin.snoc (α := fun _ => D) v y ∈ M'.evalPred (.inr (.inl f)) ↔ y = M.evalFunc f v :=
        fun f v y =>
          ⟨fun hy => hfun f v y (evalF f v) hy (hevalF_spec f v), fun hy => hy ▸ hevalF_spec f v⟩
      exact ⟨D, hdecD, M, hfinD, fun P v => hdecM' (.inr (.inr P)) v, ρ,
        (flattenForm_sat_iff M M' heqM' hfuncM (fun _ _ => Iff.rfl) φ ρ).mp hflat⟩

/-! ### Section 4.3: Bounded-Arity Relational Compression (Fact 4.11 & Lemma 4.10) -/

/-- Signature with predicate arities uniformly raised to `n` (Section 4.3). -/
abbrev unifPredsSig (S : FOSig.{u, v}) (n : ℕ) : FOSig.{u, v} where
  Funcs := S.Funcs
  Preds := S.Preds
  arFuncs := S.arFuncs
  arPreds := fun _ => n

/-- Signature with predicates in `P` turned into constants and a single `(1 + n)`-ary relation
(Section 4.3). -/
abbrev oneRelSig (P : Type v) (n : ℕ) : FOSig.{v, 0} where
  Funcs := P
  Preds := Unit
  arFuncs := fun _ => 0
  arPreds := fun _ => 1 + n

/-- Function-free relational signature over predicate type `P` with arities `arP` (Section 4.3). -/
abbrev emptyFuncsSig (P : Type v) (arP : P → ℕ) : FOSig.{0, v} where
  Funcs := Empty
  Preds := P
  arFuncs := Empty.elim
  arPreds := arP

private def padTerm {S : FOSig.{u, v}} {n : ℕ} : FOTerm S → FOTerm (unifPredsSig S n)
  | .var x => .var x
  | .func f ts => .func f (fun i => padTerm (ts i))

private def padForm {S : FOSig.{u, v}} (n x₀ depth : ℕ) :
    FOForm S → FOForm (unifPredsSig S n)
  | .bot => .bot
  | .atom P ts =>
    .atom P (fun j : Fin n =>
      if h : j.1 < S.arPreds P then padTerm (ts ⟨j.1, h⟩) else .var (depth + x₀))
  | .bin op φ ψ => .bin op (padForm n x₀ depth φ) (padForm n x₀ depth ψ)
  | .quant q φ => .quant q (padForm n x₀ (depth + 1) φ)

private lemma padTerm_eval {S : FOSig.{u, v}} {n : ℕ} {D : Type w}
    (M : FOModel S D) (M' : FOModel (unifPredsSig S n) D)
    (hf : ∀ (f : S.Funcs) (v : Fin (S.arFuncs f) → D), M'.evalFunc f v = M.evalFunc f v)
    (ρ : ℕ → D) : ∀ t : FOTerm S, (padTerm t).eval M' ρ = t.eval M ρ
  | .var _ => rfl
  | .func f ts => by
    simp only [padTerm, FOTerm.eval_func, hf f]
    congr 1; funext i; exact padTerm_eval M M' hf ρ (ts i)

private lemma padForm_sat_forward {S : FOSig.{u, v}} {n : ℕ} {D : Type w}
    (hle : ∀ P : S.Preds, S.arPreds P ≤ n) (M : FOModel S D) (x₀ : ℕ) :
    ∀ (φ : FOForm S) (depth : ℕ) (ρ : ℕ → D),
      φ.Sat M ρ ↔
      (padForm n x₀ depth φ).Sat
        ({ evalFunc := M.evalFunc
           evalPred := fun P => {v |
             (fun i : Fin (S.arPreds P) =>
               v ⟨i.1, Nat.lt_of_lt_of_le i.2 (hle P)⟩) ∈ M.evalPred P} } :
          FOModel (unifPredsSig S n) D) ρ
  | .bot, _, _ => Iff.rfl
  | .atom P ts, depth, ρ => by
    let M' : FOModel (unifPredsSig S n) D :=
      { evalFunc := M.evalFunc
        evalPred := fun Q => {v |
          (fun i : Fin (S.arPreds Q) =>
            v ⟨i.1, Nat.lt_of_lt_of_le i.2 (hle Q)⟩) ∈ M.evalPred Q} }
    simp only [padForm, FOForm.sat_atom, Set.mem_ofPred_eq]
    refine iff_of_eq (congrArg (· ∈ M.evalPred P) (funext fun i => ?_))
    split_ifs with hi
    · exact (padTerm_eval M M' (fun _ _ => rfl) ρ (ts ⟨i.1, hi⟩)).symm
    · exact absurd i.2 hi
  | .bin op φ ψ, depth, ρ => by
    have hφ := padForm_sat_forward hle M x₀ φ depth ρ
    have hψ := padForm_sat_forward hle M x₀ ψ depth ρ
    cases op <;> simp [padForm, FOForm.Sat, BinOp.eval, hφ, hψ]
  | .quant q φ, depth, ρ => by
    have hstep := fun a : D => padForm_sat_forward hle M x₀ φ (depth + 1) (deBruijnExt a ρ)
    cases q <;> simp [padForm, FOForm.Sat, Quant.eval, hstep]

private lemma padForm_sat_backward {S : FOSig.{u, v}} {n : ℕ} {D : Type w}
    (M' : FOModel (unifPredsSig S n) D) (c : D) (x₀ : ℕ) :
    ∀ (φ : FOForm S) (depth : ℕ) (ρ : ℕ → D), ρ (depth + x₀) = c →
      ((padForm n x₀ depth φ).Sat M' ρ ↔
        φ.Sat
          ({ evalFunc := M'.evalFunc
             evalPred := fun P => {v |
               (fun j : Fin n =>
                 if h : j.1 < S.arPreds P then v ⟨j.1, h⟩ else c) ∈ M'.evalPred P} } :
            FOModel S D) ρ)
  | .bot, _, _, _ => Iff.rfl
  | .atom P ts, depth, ρ, hρ => by
    let M : FOModel S D :=
      { evalFunc := M'.evalFunc
        evalPred := fun Q => {v |
          (fun j : Fin n => if h : j.1 < S.arPreds Q then v ⟨j.1, h⟩ else c) ∈
            M'.evalPred Q} }
    simp only [padForm, FOForm.sat_atom, Set.mem_ofPred_eq]
    refine iff_of_eq (congrArg (· ∈ M'.evalPred P) (funext fun j => ?_))
    split_ifs with h
    · exact padTerm_eval M M' (fun _ _ => rfl) ρ (ts ⟨j.1, h⟩)
    · simpa [FOTerm.eval_var] using hρ
  | .bin op φ ψ, depth, ρ, hρ => by
    have hφ := padForm_sat_backward M' c x₀ φ depth ρ hρ
    have hψ := padForm_sat_backward M' c x₀ ψ depth ρ hρ
    cases op <;> simp [padForm, FOForm.Sat, BinOp.eval, hφ, hψ]
  | .quant q φ, depth, ρ, hρ => by
    have hstep := fun a : D => by
      apply padForm_sat_backward M' c x₀ φ (depth + 1) (deBruijnExt a ρ)
      have hadd : depth + 1 + x₀ = (depth + x₀) + 1 := by omega
      rw [hadd, deBruijnExt_succ, hρ]
    cases q <;> simp [padForm, FOForm.Sat, Quant.eval, hstep]

/-- Fact 4.11(1) (`FSAT_UNIFORM`): If all relation symbols in `S` have arity at most `n`, then
`FSAT S` reduces to `FSAT (unifPredsSig S n)`. -/
def fsat_uniform (S : FOSig.{u, v}) (n : ℕ) (hle : ∀ P : S.Preds, S.arPreds P ≤ n) :
    ManyOneRed (FSAT S) (FSAT (unifPredsSig S n)) where
  toFun φ := padForm n φ.maxFreeVar 0 φ
  spec φ := by
    constructor
    · rintro ⟨D, M, hfin, hdec, ρ, hsat⟩
      let M' : FOModel (unifPredsSig S n) D :=
        { evalFunc := M.evalFunc
          evalPred := fun P => {v |
            (fun i : Fin (S.arPreds P) =>
              v ⟨i.1, Nat.lt_of_lt_of_le i.2 (hle P)⟩) ∈ M.evalPred P} }
      exact ⟨D, M', hfin, fun P v => hdec P _, ρ,
        (padForm_sat_forward hle M φ.maxFreeVar φ 0 ρ).mp hsat⟩
    · rintro ⟨D, M', hfin, hdec', ρ, hsat⟩
      let c := ρ φ.maxFreeVar
      let M : FOModel S D :=
        { evalFunc := M'.evalFunc
          evalPred := fun P => {v |
            (fun j : Fin n => if h : j.1 < S.arPreds P then v ⟨j.1, h⟩ else c) ∈
              M'.evalPred P} }
      exact ⟨D, M, hfin, fun P v => hdec' P _, ρ,
        (padForm_sat_backward M' c φ.maxFreeVar φ 0 ρ (by simp [c])).mp hsat⟩

private def consVec {α : Type _} {n : ℕ} (x : α) (v : Fin n → α) : Fin (1 + n) → α :=
  fun i => if _ : i.1 = 0 then x else v ⟨i.1 - 1, by omega⟩

private lemma consVec_zero {α : Type _} {n : ℕ} (x : α) (v : Fin n → α) :
    consVec x v ⟨0, by omega⟩ = x := by simp [consVec]

private lemma consVec_succ {α : Type _} {n : ℕ} (x : α) (v : Fin n → α) (i : Fin n) :
    consVec x v ⟨i.1 + 1, by omega⟩ = v i := by simp [consVec]

private lemma consVec_comp {α : Type _} {β : Type _} {n : ℕ} (f : α → β) (x : α) (v : Fin n → α) :
    (fun j : Fin (1 + n) => f (consVec x v j)) = consVec (f x) (fun i => f (v i)) := by
  funext j; simp only [consVec]; split_ifs <;> rfl

private def oneRelTerm {P : Type v} {n : ℕ} :
    FOTerm (emptyFuncsSig P (fun _ => n)) → FOTerm (oneRelSig P n)
  | .var x => .var x
  | .func f _ => Empty.elim f

private def oneRelForm {P : Type v} {n : ℕ} :
    FOForm (emptyFuncsSig P (fun _ => n)) → FOForm (oneRelSig P n)
  | .bot => .bot
  | .atom p ts => .atom () (consVec (.func p Fin.elim0) (fun i => oneRelTerm (ts i)))
  | .bin op φ ψ => .bin op (oneRelForm φ) (oneRelForm ψ)
  | .quant q φ => .quant q (oneRelForm φ)

private def sumProj {P : Type v} {D : Type} (d₀ : D) : D ⊕ P → D
  | .inl d => d
  | .inr _ => d₀

private def evalOneRelPred {P : Type v} {n : ℕ} {D : Type}
    (M : FOModel (emptyFuncsSig P (fun _ => n)) D) (d₀ : D) (v : Fin (1 + n) → D ⊕ P) : Prop :=
  match v ⟨0, by omega⟩ with
  | .inl _ => False
  | .inr p => (fun i : Fin n => sumProj d₀ (v ⟨i.1 + 1, by omega⟩)) ∈ M.evalPred p

private def decidableOneRelPred {P : Type v} {n : ℕ} {D : Type}
    (M : FOModel (emptyFuncsSig P (fun _ => n)) D) (hdecM : FOModelDecidable M) (d₀ : D)
    (v : Fin (1 + n) → D ⊕ P) : Decidable (evalOneRelPred M d₀ v) := by
  dsimp only [evalOneRelPred]
  cases v ⟨0, by omega⟩ with
  | inl _ => exact isFalse id
  | inr p => exact hdecM p _

private lemma oneRelTerm_eval_forward {P : Type v} {n : ℕ} {D : Type}
    (M : FOModel (emptyFuncsSig P (fun _ => n)) D) (M' : FOModel (oneRelSig P n) (D ⊕ P))
    (d₀ : D) {ρ : ℕ → D} {ρ' : ℕ → D ⊕ P} (hρ : ∀ x, sumProj d₀ (ρ' x) = ρ x) :
    ∀ t : FOTerm (emptyFuncsSig P (fun _ => n)),
      sumProj d₀ ((oneRelTerm t).eval M' ρ') = t.eval M ρ
  | .var x => hρ x
  | .func f _ => Empty.elim f

private lemma oneRelForm_sat_forward {P : Type v} {n : ℕ} {D : Type}
    (M : FOModel (emptyFuncsSig P (fun _ => n)) D) (d₀ : D)
    (M' : FOModel (oneRelSig P n) (D ⊕ P))
    (hf : ∀ p v, M'.evalFunc p v = .inr p)
    (hp : ∀ v, v ∈ M'.evalPred () ↔ evalOneRelPred M d₀ v) :
    ∀ (φ : FOForm (emptyFuncsSig P (fun _ => n))) (ρ : ℕ → D) (ρ' : ℕ → D ⊕ P),
      (∀ x, sumProj d₀ (ρ' x) = ρ x) → (φ.Sat M ρ ↔ (oneRelForm φ).Sat M' ρ')
  | .bot, _, _, _ => Iff.rfl
  | .atom p ts, ρ, ρ', hρ => by
    simp only [oneRelForm, FOForm.sat_atom, consVec_comp, hp, evalOneRelPred, consVec_zero,
      FOTerm.eval_func, hf, consVec_succ]
    refine iff_of_eq (congrArg (· ∈ M.evalPred p) (funext fun i => ?_))
    exact (oneRelTerm_eval_forward M M' d₀ hρ (ts i)).symm
  | .bin op φ ψ, ρ, ρ', hρ => by
    have hφ := oneRelForm_sat_forward M d₀ M' hf hp φ ρ ρ' hρ
    have hψ := oneRelForm_sat_forward M d₀ M' hf hp ψ ρ ρ' hρ
    cases op <;> simp [oneRelForm, FOForm.Sat, BinOp.eval, hφ, hψ]
  | .quant q φ, ρ, ρ', hρ => by
    have h1 : ∀ a : D ⊕ P, ∀ x, sumProj d₀ (deBruijnExt a ρ' x) =
        deBruijnExt (sumProj d₀ a) ρ x := fun a x => by cases x <;> [rfl; exact hρ _]
    have h2 : ∀ d : D, ∀ x, sumProj d₀ (deBruijnExt (Sum.inl d) ρ' x) =
        deBruijnExt d ρ x := fun d x => by cases x <;> [rfl; exact hρ _]
    cases q <;> simp only [oneRelForm]
    · exact ⟨fun h a => (oneRelForm_sat_forward M d₀ M' hf hp φ _ _ (h1 a)).mp (h _),
        fun h d => (oneRelForm_sat_forward M d₀ M' hf hp φ _ _ (h2 d)).mpr (h (.inl d))⟩
    · exact ⟨fun ⟨d, hd⟩ => ⟨.inl d, (oneRelForm_sat_forward M d₀ M' hf hp φ _ _ (h2 d)).mp hd⟩,
        fun ⟨a, ha⟩ => ⟨sumProj d₀ a, (oneRelForm_sat_forward M d₀ M' hf hp φ _ _ (h1 a)).mpr ha⟩⟩

private lemma oneRelTerm_eval_backward {P : Type v} {n : ℕ} {D : Type}
    (M : FOModel (emptyFuncsSig P (fun _ => n)) D) (M' : FOModel (oneRelSig P n) D) (ρ : ℕ → D) :
    ∀ t : FOTerm (emptyFuncsSig P (fun _ => n)), (oneRelTerm t).eval M' ρ = t.eval M ρ
  | .var _ => rfl
  | .func f _ => Empty.elim f

private lemma oneRelForm_sat_backward {P : Type v} {n : ℕ} {D : Type}
    (M' : FOModel (oneRelSig P n) D) :
    ∀ (φ : FOForm (emptyFuncsSig P (fun _ => n))) (ρ : ℕ → D),
      (oneRelForm φ).Sat M' ρ ↔
      φ.Sat
        ({ evalFunc := fun f => Empty.elim f
           evalPred := fun p => {v | consVec (M'.evalFunc p Fin.elim0) v ∈ M'.evalPred ()} } :
          FOModel (emptyFuncsSig P (fun _ => n)) D) ρ
  | .bot, _ => Iff.rfl
  | .atom p ts, ρ => by
    let M : FOModel (emptyFuncsSig P (fun _ => n)) D :=
      { evalFunc := fun f => Empty.elim f
        evalPred := fun q => {v | consVec (M'.evalFunc q Fin.elim0) v ∈ M'.evalPred ()} }
    simp only [oneRelForm, FOForm.sat_atom, consVec_comp, FOTerm.eval_func, Set.mem_ofPred_eq]
    have hf0 : (fun i : Fin ((oneRelSig P n).arFuncs p) =>
        ((Fin.elim0 i : FOTerm (oneRelSig P n)).eval M' ρ)) = Fin.elim0 :=
      funext fun i => i.elim0
    have hts : (fun i : Fin n => (oneRelTerm (ts i)).eval M' ρ) =
        (fun i : Fin n => (ts i).eval M ρ) :=
      funext fun i => oneRelTerm_eval_backward M M' ρ (ts i)
    rw [hf0, hts]
  | .bin op φ ψ, ρ => by
    have hφ := oneRelForm_sat_backward M' φ ρ
    have hψ := oneRelForm_sat_backward M' ψ ρ
    cases op <;> simp [oneRelForm, FOForm.Sat, BinOp.eval, hφ, hψ]
  | .quant q φ, ρ => by
    have hstep := fun a : D => oneRelForm_sat_backward M' φ (deBruijnExt a ρ)
    cases q <;> simp [oneRelForm, FOForm.Sat, Quant.eval, hstep]

/-- Fact 4.11(2) (`FSAT_ONE_REL`): For a finite type `P` of uniform-arity relations,
`FSAT (emptyFuncsSig P (fun _ => n))` reduces to `FSAT (oneRelSig P n)`. -/
def fsat_one_rel (P : Type v) (n : ℕ) (hfinP : ListFinite P) :
    ManyOneRed (FSAT (emptyFuncsSig P (fun _ => n))) (FSAT (oneRelSig P n)) where
  toFun := oneRelForm
  spec φ := by
    constructor
    · rintro ⟨D, M, hfinD, hdecM, ρ, hsat⟩
      let d₀ := ρ 0
      let M' : FOModel (oneRelSig P n) (D ⊕ P) :=
        { evalFunc := fun p _ => .inr p, evalPred := fun _ => {v | evalOneRelPred M d₀ v} }
      have hsat' : (oneRelForm φ).Sat M' (fun x => .inl (ρ x)) :=
        (oneRelForm_sat_forward M d₀ M' (fun _ _ => rfl) (fun _ => Iff.rfl)
          φ ρ (fun x => .inl (ρ x)) (fun _ => rfl)).mp hsat
      exact fsatAt_iff_fsat.{v, 0, v}.mp
        ⟨D ⊕ P, M', hfinD.sum hfinP, fun _ v => decidableOneRelPred M hdecM d₀ v, _, hsat'⟩
    · rintro ⟨D, M', hfinD, hdecM', ρ, hsat⟩
      let M : FOModel (emptyFuncsSig P (fun _ => n)) D :=
        { evalFunc := fun f => Empty.elim f
          evalPred := fun p => {v | consVec (M'.evalFunc p Fin.elim0) v ∈ M'.evalPred ()} }
      exact ⟨D, M, hfinD, fun p v => hdecM' () _, ρ, (oneRelForm_sat_backward M' φ ρ).mp hsat⟩

private def nocstTerm {S : FOSig.{u, v}} [DecidableEq S.Funcs]
    (cs : List S.Funcs) (x₀ depth : ℕ) :
    FOTerm S → FOTerm (emptyFuncsSig S.Preds S.arPreds)
  | .var x => .var x
  | .func f _ => .var (depth + x₀ + findIdx f cs)

private def nocstFormAux {S : FOSig.{u, v}} [DecidableEq S.Funcs]
    (cs : List S.Funcs) (x₀ depth : ℕ) :
    FOForm S → FOForm (emptyFuncsSig S.Preds S.arPreds)
  | .bot => .bot
  | .atom P ts => .atom P (fun i => nocstTerm cs x₀ depth (ts i))
  | .bin op φ ψ => .bin op (nocstFormAux cs x₀ depth φ) (nocstFormAux cs x₀ depth ψ)
  | .quant q φ => .quant q (nocstFormAux cs x₀ (depth + 1) φ)

private lemma nocstTerm_eval {S : FOSig.{u, v}} [DecidableEq S.Funcs]
    (hcst : ∀ f : S.Funcs, S.arFuncs f = 0)
    (cs : List S.Funcs) (x₀ depth : ℕ) {D : Type w}
    (M : FOModel S D) (M' : FOModel (emptyFuncsSig S.Preds S.arPreds) D) (ρ₁ ρ₂ : ℕ → D)
    (hc : ∀ f ∈ cs, ρ₂ (depth + x₀ + findIdx f cs) =
      M.evalFunc f (fun i => (Fin.cast (hcst f) i).elim0)) :
    ∀ t : FOTerm S, (∀ x ∈ t.vars, ρ₂ x = ρ₁ x) → (∀ f ∈ t.funcs, f ∈ cs) →
      (nocstTerm cs x₀ depth t).eval M' ρ₂ = t.eval M ρ₁
  | .var x, hx, _ => hx x (by simp)
  | .func f ts, _, hf => by
    simp only [nocstTerm, FOTerm.eval_var, FOTerm.eval_func]
    rw [hc f (hf f (FOTerm.mem_funcs_func_iff.mpr (Or.inl rfl)))]
    congr 1; funext i; exact (Fin.cast (hcst f) i).elim0

private lemma nocstFormAux_sat_iff {S : FOSig.{u, v}} [DecidableEq S.Funcs]
    (hcst : ∀ f : S.Funcs, S.arFuncs f = 0) (cs : List S.Funcs) (x₀ : ℕ) {D : Type w}
    (M : FOModel S D) (M' : FOModel (emptyFuncsSig S.Preds S.arPreds) D)
    (hp : ∀ (P : S.Preds) (v : Fin (S.arPreds P) → D), v ∈ M'.evalPred P ↔ v ∈ M.evalPred P) :
    ∀ (φ : FOForm S) (depth : ℕ) (ρ₁ ρ₂ : ℕ → D),
      (∀ x ∈ φ.freeVars, ρ₂ x = ρ₁ x) → (∀ f ∈ φ.funcs, f ∈ cs) →
      (∀ f ∈ cs, ρ₂ (depth + x₀ + findIdx f cs) =
        M.evalFunc f (fun i => (Fin.cast (hcst f) i).elim0)) →
      (φ.Sat M ρ₁ ↔ (nocstFormAux cs x₀ depth φ).Sat M' ρ₂)
  | .bot, _, _, _, _, _, _ => Iff.rfl
  | .atom P ts, depth, ρ₁, ρ₂, hx, hf, hc => by
    simp only [nocstFormAux, FOForm.sat_atom]
    have heq : (fun i => (nocstTerm cs x₀ depth (ts i)).eval M' ρ₂) =
        (fun i => (ts i).eval M ρ₁) := funext fun i =>
      nocstTerm_eval hcst cs x₀ depth M M' ρ₁ ρ₂ hc (ts i)
        (fun x hxt => hx x (FOForm.mem_freeVars_atom_iff.mpr ⟨i, hxt⟩))
        (fun g hgf => hf g (FOForm.mem_funcs_atom_iff.mpr ⟨i, hgf⟩))
    rw [heq]; exact (hp P _).symm
  | .bin op φ ψ, depth, ρ₁, ρ₂, hx, hf, hc => by
    have hφ := nocstFormAux_sat_iff hcst cs x₀ M M' hp φ depth ρ₁ ρ₂
      (fun x h => hx x (by simp [h])) (fun f h => hf f (by simp [h])) hc
    have hψ := nocstFormAux_sat_iff hcst cs x₀ M M' hp ψ depth ρ₁ ρ₂
      (fun x h => hx x (by simp [h])) (fun f h => hf f (by simp [h])) hc
    cases op <;> simp [nocstFormAux, FOForm.Sat, BinOp.eval, hφ, hψ]
  | .quant q φ, depth, ρ₁, ρ₂, hx, hf, hc => by
    have hstep := fun a : D => by
      apply nocstFormAux_sat_iff hcst cs x₀ M M' hp φ (depth + 1)
        (deBruijnExt a ρ₁) (deBruijnExt a ρ₂)
      · intro x hxf; cases x with
        | zero => rfl
        | succ m => exact hx m (FOForm.mem_freeVars_quant_iff.mpr hxf)
      · exact hf
      · intro f hfmem
        have hadd : depth + 1 + x₀ + findIdx f cs = (depth + x₀ + findIdx f cs) + 1 := by omega
        rw [hadd, deBruijnExt_succ]; exact hc f hfmem
    cases q <;> simp [nocstFormAux, FOForm.Sat, Quant.eval, hstep]

/-- Fact 4.11(3) (`FSAT_NOCST`): If every function symbol in `S` is a constant (arity `0`) and
`S.Funcs` is discrete, then `FSAT S` reduces to `FSAT (emptyFuncsSig S.Preds S.arPreds)`. -/
def fsat_nocst (S : FOSig.{u, v}) (hcst : ∀ f : S.Funcs, S.arFuncs f = 0)
    [DecidableEq S.Funcs] :
    ManyOneRed (FSAT S) (FSAT (emptyFuncsSig S.Preds S.arPreds)) where
  toFun φ := nocstFormAux φ.funcs φ.maxFreeVar 0 φ
  spec φ := by
    constructor
    · rintro ⟨D, M, hfin, hdec, ρ, hsat⟩
      let x₀ := φ.maxFreeVar
      let ρ' : ℕ → D := fun k =>
        if k < x₀ then ρ k
        else if hk : k - x₀ < φ.funcs.length then
          M.evalFunc (φ.funcs[k - x₀]'hk) (fun i => (Fin.cast (hcst _) i).elim0)
        else ρ 0
      let M' : FOModel (emptyFuncsSig S.Preds S.arPreds) D :=
        { evalFunc := fun f => Empty.elim f, evalPred := M.evalPred }
      refine ⟨D, M', hfin, hdec, ρ', ?_⟩
      refine (nocstFormAux_sat_iff hcst φ.funcs x₀ M M' (fun _ _ => Iff.rfl) φ 0 ρ ρ'
        (fun x hx => by have hlt : x < x₀ := FOForm.lt_maxFreeVar hx; simp [ρ', hlt])
        (fun _ h => h) (fun f hf => ?_)).mp hsat
      have hidx : findIdx f φ.funcs < φ.funcs.length := findIdx_lt hf
      simp only [ρ']
      split_ifs with h1 h2
      · omega
      · have hk : φ.funcs[0 + x₀ + findIdx f φ.funcs - x₀]'h2 =
            φ.funcs[findIdx f φ.funcs]'hidx := by congr 1; omega
        rw [hk, getElem_findIdx hf]
      · omega
    · rintro ⟨D, M', hfin, hdec', ρ', hsat⟩
      let x₀ := φ.maxFreeVar
      let M : FOModel S D :=
        { evalFunc := fun f _ => ρ' (x₀ + findIdx f φ.funcs), evalPred := M'.evalPred }
      exact ⟨D, M, hfin, hdec', ρ',
        (nocstFormAux_sat_iff hcst φ.funcs x₀ M M' (fun _ _ => Iff.rfl) φ 0 ρ' ρ'
          (fun _ _ => rfl) (fun _ h => h) (fun f _ => by simp [M])).mpr hsat⟩

/-- Lemma 4.10 (`FSAT_REL_BOUNDED_ONE_REL`): For a finite discrete predicate signature with arities
bounded by `n`, `FSAT` reduces to `FSAT (relSig (1 + n))`. -/
def fsat_rel_bounded_one_rel (P : Type v) (arP : P → ℕ) (hfinP : ListFinite P)
    [DecidableEq P] (n : ℕ) (hle : ∀ p : P, arP p ≤ n) :
    ManyOneRed (FSAT (emptyFuncsSig P arP)) (FSAT (relSig (1 + n))) :=
  (fsat_uniform (emptyFuncsSig P arP) n hle).trans
    ((fsat_one_rel P n hfinP).trans (fsat_nocst (oneRelSig P n) (fun _ => rfl)))

/-! ### Section 4.4 Summary and Section 4.5: Discrete Signatures to Binary and Minimal Signatures -/

/-- Theorem 4.12 (`FIN_DISCR_DEC_nSAT_FIN_DEC_2SAT`): Discrete finite satisfiability over `relSig n`
reduces to finite satisfiability over `binarySig`. -/
def compress_relations (n : ℕ) : ManyOneRed (FSAT' (relSig n)) (FSAT binarySig) where
  toFun := compressEncode
  spec _ := ⟨compressEncode_sound, fun h => fsat_iff_fsat'.mp (compressEncode_complete_fsat h)⟩

/-- Theorem 4.12 (`FSAT` form): Finite satisfiability over `relSig n` reduces to finite
satisfiability over `binarySig`. -/
def compress_relations_fsat (n : ℕ) : ManyOneRed (FSAT (relSig n)) (FSAT binarySig) :=
  (fsat_reduces_fsat' (relSig n)).trans (compress_relations n)

/-- Theorem 4.14 (finite positional case): Finite satisfiability over any finite positional
signature `(Fin n; Fin m)` reduces to `FSAT binarySig`. -/
def fin_sig_to_binary (n m : ℕ) (arF : Fin n → ℕ) (arP : Fin m → ℕ) :
    ManyOneRed (FSAT ⟨Fin n, Fin m, arF, arP⟩) (FSAT binarySig) :=
  let S₀ : FOSig.{0, 0} := ⟨Fin n, Fin m, arF, arP⟩
  let S₁ := noFuncsSig S₀
  let hfinP₁ : ListFinite S₁.Preds := listFiniteUnit.sum ((listFiniteFin n).sum (listFiniteFin m))
  let k := listMaxNat (hfinP₁.elems.map S₁.arPreds)
  have hle : ∀ P : S₁.Preds, S₁.arPreds P ≤ k := fun P =>
    le_listMaxNat (List.mem_map_of_mem (hfinP₁.complete P))
  (fsat_reduces_fsat' S₀).trans
    ((remove_functions (listFiniteFin n)).trans
      ((fsateq_reduces_fsat S₁ (.inl ()) rfl).trans
        ((fsat_rel_bounded_one_rel S₁.Preds S₁.arPreds hfinP₁ k hle).trans
          (compress_relations_fsat (1 + k)))))

/-- Theorem 4.14 (`DISCRETE_TO_BINARY`): Finite satisfiability over any discrete signature
`S` reduces to `FSAT binarySig`. -/
def discrete_to_binary (S : FOSig.{u, v}) [DecidableEq S.Funcs] [DecidableEq S.Preds] :
    ManyOneRed (FSAT S) (FSAT binarySig) where
  toFun φ :=
    let res := sig_discrete_to_pos φ
    (fin_sig_to_binary res.numFuncs res.numPreds res.arF res.arP).toFun res.formula
  spec φ :=
    let res := sig_discrete_to_pos φ
    res.fsat_iff.trans
      ((fin_sig_to_binary res.numFuncs res.numPreds res.arF res.arP).spec res.formula)

private lemma binarySig_arPreds (P : binarySig.Preds) : binarySig.arPreds P = 2 := by
  cases P; rfl

private lemma relSig_arPreds {n : ℕ} (P : (relSig n).Preds) : (relSig n).arPreds P = n := by
  cases P; rfl

private lemma funRelSig_arFuncs {n : ℕ} (f : (funRelSig n).Funcs) :
    (funRelSig n).arFuncs f = n := by cases f; rfl

private lemma funRelSig_arPreds {n : ℕ} (Q : (funRelSig n).Preds) :
    (funRelSig n).arPreds Q = 1 := by cases Q; rfl

private lemma eval_binTermVar {D : Type w} (M : FOModel binarySig D) (ρ : ℕ → D) :
    ∀ t : FOTerm binarySig, t.eval M ρ = ρ (relTermVar t)
  | .var _ => rfl
  | .func f _ => Empty.elim f

private lemma vars_binTermVar : ∀ t : FOTerm binarySig, t.vars = [relTermVar t]
  | .var _ => rfl
  | .func f _ => Empty.elim f

private def atomVarsGen {S : FOSig.{u, v}} {P : S.Preds}
    (ts : Fin (S.arPreds P) → FOTerm S) : ℕ × ℕ :=
  let xs := (List.finRange (S.arPreds P)).map fun j => relTermVar (ts j)
  (xs.headD 0, xs.tail.headD 0)

private lemma binarySig_evalPred_eq {D : Type w} (M : FOModel binarySig D)
    (P : binarySig.Preds) (v : Fin 2 → D) :
    (fun i => v (Fin.cast (binarySig_arPreds P) i)) ∈ M.evalPred P ↔
      (fun i => v (Fin.cast (binarySig_arPreds ()) i)) ∈ M.evalPred () := by cases P; rfl

private lemma relSig_sat_atom_unit {n : ℕ} {D : Type w} (M : FOModel (relSig n) D) (ρ : ℕ → D)
    (Q : (relSig n).Preds) (ts : Fin ((relSig n).arPreds Q) → FOTerm (relSig n)) :
    (FOForm.atom Q ts).Sat M ρ ↔
      (fun i =>
        (ts (Fin.cast ((relSig_arPreds ()).trans (relSig_arPreds Q).symm) i)).eval M ρ) ∈
        M.evalPred () := by
  cases Q; rfl

private lemma funRelSig_eval_func_unit {n : ℕ} {D : Type w} (M : FOModel (funRelSig n) D)
    (ρ : ℕ → D) (g : (funRelSig n).Funcs)
    (ts : Fin ((funRelSig n).arFuncs g) → FOTerm (funRelSig n)) :
    (FOTerm.func g ts).eval M ρ =
      M.evalFunc () (fun i =>
        (ts (Fin.cast ((funRelSig_arFuncs ()).trans (funRelSig_arFuncs g).symm) i)).eval M ρ) := by
  cases g; rfl

private lemma funRelSig_sat_atom_unit {n : ℕ} {D : Type w} (M : FOModel (funRelSig n) D)
    (ρ : ℕ → D) (R : (funRelSig n).Preds)
    (ts : Fin ((funRelSig n).arPreds R) → FOTerm (funRelSig n)) :
    (FOForm.atom R ts).Sat M ρ ↔
      (fun i =>
        (ts (Fin.cast ((funRelSig_arPreds ()).trans (funRelSig_arPreds R).symm) i)).eval M ρ) ∈
        M.evalPred () := by
  cases R; rfl

private lemma atomVarsGen_fst {P : binarySig.Preds}
    (ts : Fin (binarySig.arPreds P) → FOTerm binarySig) :
    (atomVarsGen ts).1 =
      relTermVar (ts (Fin.cast (binarySig_arPreds P).symm ⟨0, Nat.zero_lt_two⟩)) := by
  cases P; rfl

private lemma atomVarsGen_snd {P : binarySig.Preds}
    (ts : Fin (binarySig.arPreds P) → FOTerm binarySig) :
    (atomVarsGen ts).2 =
      relTermVar (ts (Fin.cast (binarySig_arPreds P).symm ⟨1, Nat.one_lt_two⟩)) := by
  cases P; rfl

private def funNAppGen {S : FOSig.{u, v}} (f₀ : S.Funcs) (t₁ t₂ : FOTerm S) : FOTerm S :=
  .func f₀ (fun j : Fin (S.arFuncs f₀) => if j.1 = 0 then t₁ else t₂)

private def pairRelFormGen {S : FOSig.{u, v}} (f₀ : S.Funcs) (Q₀ : S.Preds)
    (x y : ℕ) : FOForm S :=
  .atom Q₀ (fun _ => funNAppGen f₀ (.var x) (.var y))

private def rel2ToFunRelAuxGen {S₁ : FOSig.{u, v}} {S₂ : FOSig.{0, 0}}
    (f₀ : S₂.Funcs) (Q₀ : S₂.Preds) (dVar : ℕ) : FOForm S₁ → FOForm S₂
  | .bot => .bot
  | .atom _ ts =>
    let xy := atomVarsGen ts
    pairRelFormGen f₀ Q₀ xy.1 xy.2
  | .bin op φ ψ => .bin op (rel2ToFunRelAuxGen f₀ Q₀ dVar φ) (rel2ToFunRelAuxGen f₀ Q₀ dVar ψ)
  | .quant .all φ =>
    .all (.imp (pairRelFormGen f₀ Q₀ (dVar + 1) 0) (rel2ToFunRelAuxGen f₀ Q₀ (dVar + 1) φ))
  | .quant .ex φ =>
    .ex (.conj (pairRelFormGen f₀ Q₀ (dVar + 1) 0) (rel2ToFunRelAuxGen f₀ Q₀ (dVar + 1) φ))

private def rel2ToFunRelGen {S₁ : FOSig.{u, v}} {S₂ : FOSig.{0, 0}}
    (f₀ : S₂.Funcs) (Q₀ : S₂.Preds) (φ : FOForm S₁) : FOForm S₂ :=
  let d := φ.maxFreeVar
  FOForm.conj (FOForm.ex (pairRelFormGen f₀ Q₀ (d + 1) 0))
    (FOForm.conj (FOForm.bigConj (φ.freeVars.map fun x => pairRelFormGen f₀ Q₀ d x))
      (rel2ToFunRelAuxGen f₀ Q₀ d φ))

private def isYesDom {D : Type} : Option D ⊕ Bool → Bool
  | .inr true => true
  | _ => false

private lemma sat_pairRelForm {n : ℕ} {D : Type w} (M : FOModel (funRelSig n) D)
    (ρ : ℕ → D) (x y : ℕ) :
    (pairRelFormGen (S := funRelSig n) () () x y).Sat M ρ ↔
      (fun _ => M.evalFunc ()
        (fun j : Fin ((funRelSig n).arFuncs ()) => if j.1 = 0 then ρ x else ρ y)) ∈
        M.evalPred () := by
  dsimp only [pairRelFormGen]
  refine (FOForm.sat_atom M ρ () _).trans ?_
  refine iff_of_eq (congrArg (· ∈ M.evalPred ()) (funext fun _ => ?_))
  dsimp only [funNAppGen]
  refine (FOTerm.eval_func M ρ () _).trans ?_
  congr 1; funext j; split_ifs <;> rfl

private lemma bin_atom_eval_vec2 {D : Type w} (M : FOModel binarySig D) (ρ : ℕ → D)
    {P : binarySig.Preds} (ts : Fin (binarySig.arPreds P) → FOTerm binarySig) :
    (FOForm.atom P ts).Sat M ρ ↔
      vec2 (binarySig_arPreds ()) (ρ (atomVarsGen ts).1) (ρ (atomVarsGen ts).2) ∈
        M.evalPred () := by
  refine (FOForm.sat_atom M ρ P ts).trans ?_
  have hts : (fun i : Fin (binarySig.arPreds P) => (ts i).eval M ρ) =
      (fun i => vec2 rfl (ρ (atomVarsGen ts).1) (ρ (atomVarsGen ts).2)
        (Fin.cast (binarySig_arPreds P) i)) := by
    funext i; rw [eval_binTermVar]
    have hi2 : i.1 < 2 := by rw [← binarySig_arPreds P]; exact i.2
    rcases (by omega : i.1 = 0 ∨ i.1 = 1) with h0 | h1
    · have hi : i = Fin.cast (binarySig_arPreds P).symm ⟨0, Nat.zero_lt_two⟩ := Fin.ext h0
      rw [hi, atomVarsGen_fst]; simp [vec2]
    · have hi : i = Fin.cast (binarySig_arPreds P).symm ⟨1, Nat.one_lt_two⟩ := Fin.ext h1
      rw [hi, atomVarsGen_snd]; simp [vec2]
  rw [hts, binarySig_evalPred_eq]
  exact iff_of_eq (congrArg (· ∈ M.evalPred ()) (funext fun i => by simp [vec2]))

private lemma bin_atom_mem_freeVars {P : binarySig.Preds}
    (ts : Fin (binarySig.arPreds P) → FOTerm binarySig) :
    (atomVarsGen ts).1 ∈ (FOForm.atom P ts).freeVars ∧
    (atomVarsGen ts).2 ∈ (FOForm.atom P ts).freeVars := by
  rw [FOForm.mem_freeVars_atom_iff, FOForm.mem_freeVars_atom_iff]
  exact ⟨⟨Fin.cast (binarySig_arPreds P).symm ⟨0, Nat.zero_lt_two⟩,
      by rw [atomVarsGen_fst, vars_binTermVar]; simp⟩,
    ⟨Fin.cast (binarySig_arPreds P).symm ⟨1, Nat.one_lt_two⟩,
      by rw [atomVarsGen_snd, vars_binTermVar]; simp⟩⟩

private lemma rel2ToFunRelAux_forward {n : ℕ} (hn : 2 ≤ n) {D : Type}
    (M : FOModel binarySig D) (hdecM : FOModelDecidable M)
    (M' : FOModel (funRelSig n) (Option D ⊕ Bool))
    (hfM' : ∀ v, M'.evalFunc () v =
      match v ⟨0, by change 0 < n; omega⟩, v ⟨1, by change 1 < n; omega⟩ with
      | .inl none, .inl (some _) => .inr true
      | .inl (some x), .inl (some y) =>
        if @decide (vec2 (binarySig_arPreds ()) x y ∈ M.evalPred ()) (hdecM () _)
        then .inr true else .inr false
      | _, _ => .inr false)
    (hpM' : ∀ v, v ∈ M'.evalPred () ↔ isYesDom (v ⟨0, by change 0 < 1; omega⟩) = true) :
    ∀ (φ : FOForm binarySig) (dVar : ℕ) (ρX : ℕ → D) (ρY : ℕ → Option D ⊕ Bool),
      (∀ x ∈ φ.freeVars, x < dVar) → ρY dVar = .inl none →
      (∀ x ∈ φ.freeVars, ρY x = .inl (some (ρX x))) →
      (φ.Sat M ρX ↔
        (rel2ToFunRelAuxGen (S₁ := binarySig) (S₂ := funRelSig n) () () dVar φ).Sat M' ρY)
  | .bot, _, _, _, _, _, _ => Iff.rfl
  | .atom P ts, dVar, ρX, ρY, _, _, hagree => by
    have ⟨hxmem, hymem⟩ := bin_atom_mem_freeVars ts
    have hx := hagree _ hxmem
    have hy := hagree _ hymem
    rw [bin_atom_eval_vec2 M ρX ts]
    dsimp only [rel2ToFunRelAuxGen]
    rw [sat_pairRelForm, hpM', hfM']
    have h0 : (if (⟨0, by change 0 < n; omega⟩ : Fin ((funRelSig n).arFuncs ())).1 = 0
        then ρY (atomVarsGen ts).1 else ρY (atomVarsGen ts).2) =
        .inl (some (ρX (atomVarsGen ts).1)) := hx
    have h1 : (if (⟨1, by change 1 < n; omega⟩ : Fin ((funRelSig n).arFuncs ())).1 = 0
        then ρY (atomVarsGen ts).1 else ρY (atomVarsGen ts).2) =
        .inl (some (ρX (atomVarsGen ts).2)) := hy
    rw [h0, h1]
    let _ := hdecM () (vec2 (binarySig_arPreds ()) (ρX (atomVarsGen ts).1) (ρX (atomVarsGen ts).2))
    by_cases hsat :
        vec2 (binarySig_arPreds ()) (ρX (atomVarsGen ts).1) (ρX (atomVarsGen ts).2) ∈
          M.evalPred ()
    · simp [hsat, isYesDom]
    · simp [hsat, isYesDom]
  | .bin op φ ψ, dVar, ρX, ρY, hfree, hd, hagree => by
    have hφ := rel2ToFunRelAux_forward hn M hdecM M' hfM' hpM' φ dVar ρX ρY
      (fun x h => hfree x (by simp [h])) hd (fun x h => hagree x (by simp [h]))
    have hψ := rel2ToFunRelAux_forward hn M hdecM M' hfM' hpM' ψ dVar ρX ρY
      (fun x h => hfree x (by simp [h])) hd (fun x h => hagree x (by simp [h]))
    cases op <;> simp [rel2ToFunRelAuxGen, FOForm.Sat, BinOp.eval, hφ, hψ]
  | .quant q φ, dVar, ρX, ρY, hfree, hd, hagree => by
    have hdom : ∀ z : Option D ⊕ Bool,
        (pairRelFormGen (S := funRelSig n) () () (dVar + 1) 0).Sat M' (deBruijnExt z ρY) ↔
          ∃ a : D, z = .inl (some a) := fun z => by
      rw [sat_pairRelForm, hpM', hfM']
      have h0 : (if (⟨0, by change 0 < n; omega⟩ : Fin ((funRelSig n).arFuncs ())).1 = 0
          then deBruijnExt z ρY (dVar + 1) else deBruijnExt z ρY 0) = .inl none := by simp [hd]
      have h1 : (if (⟨1, by change 1 < n; omega⟩ : Fin ((funRelSig n).arFuncs ())).1 = 0
          then deBruijnExt z ρY (dVar + 1) else deBruijnExt z ρY 0) = z := by simp
      rw [h0, h1]
      rcases z with (_ | a) | b <;> simp [isYesDom]
    have hstep := fun a : D => by
      apply rel2ToFunRelAux_forward hn M hdecM M' hfM' hpM' φ (dVar + 1)
        (deBruijnExt a ρX) (deBruijnExt (.inl (some a)) ρY)
      · intro v hv; cases v with
        | zero => omega
        | succ m => exact Nat.succ_lt_succ (hfree m (FOForm.mem_freeVars_quant_iff.mpr hv))
      · simp [hd]
      · intro v hv; cases v with
        | zero => rfl
        | succ m => exact hagree m (FOForm.mem_freeVars_quant_iff.mpr hv)
    cases q with
    | all =>
      simp only [rel2ToFunRelAuxGen, FOForm.sat_all, FOForm.sat_imp, hdom]
      exact ⟨fun h z ⟨a, ha⟩ => ha ▸ (hstep a).mp (h a),
        fun h a => (hstep a).mpr (h (.inl (some a)) ⟨a, rfl⟩)⟩
    | ex =>
      simp only [rel2ToFunRelAuxGen, FOForm.sat_ex, FOForm.sat_conj, hdom]
      exact ⟨fun ⟨a, ha⟩ => ⟨.inl (some a), ⟨a, rfl⟩, (hstep a).mp ha⟩,
        fun ⟨_, ⟨a, rfl⟩, ha⟩ => ⟨a, (hstep a).mpr ha⟩⟩

private lemma rel2ToFunRelAux_backward {n : ℕ} {D' : Type}
    (M' : FOModel (funRelSig n) D') (dEl : D') (inDomB : D' → Bool)
    (hinDom : ∀ y, inDomB y = true ↔
      (fun _ => M'.evalFunc ()
        (fun j : Fin ((funRelSig n).arFuncs ()) => if j.1 = 0 then dEl else y)) ∈
        M'.evalPred ())
    (M : FOModel binarySig { y : D' // inDomB y = true })
    (hM : ∀ a b : { y : D' // inDomB y = true },
      vec2 (binarySig_arPreds ()) a b ∈ M.evalPred () ↔
        (fun _ => M'.evalFunc ()
          (fun j : Fin ((funRelSig n).arFuncs ()) => if j.1 = 0 then a.1 else b.1)) ∈
          M'.evalPred ()) :
    ∀ (φ : FOForm binarySig) (dVar : ℕ)
      (ρD : ℕ → { y : D' // inDomB y = true }) (ρY : ℕ → D'),
      (∀ x ∈ φ.freeVars, x < dVar) → ρY dVar = dEl →
      (∀ x ∈ φ.freeVars, (ρD x).1 = ρY x) →
      (φ.Sat M ρD ↔
        (rel2ToFunRelAuxGen (S₁ := binarySig) (S₂ := funRelSig n) () () dVar φ).Sat M' ρY)
  | .bot, _, _, _, _, _, _ => Iff.rfl
  | .atom P ts, dVar, ρD, ρY, _, _, hagree => by
    have ⟨hxmem, hymem⟩ := bin_atom_mem_freeVars ts
    rw [bin_atom_eval_vec2 M ρD ts, hM]
    dsimp only [rel2ToFunRelAuxGen]
    rw [sat_pairRelForm, hagree _ hxmem, hagree _ hymem]
  | .bin op φ ψ, dVar, ρD, ρY, hfree, hd, hagree => by
    have hφ := rel2ToFunRelAux_backward M' dEl inDomB hinDom M hM φ dVar ρD ρY
      (fun x h => hfree x (by simp [h])) hd (fun x h => hagree x (by simp [h]))
    have hψ := rel2ToFunRelAux_backward M' dEl inDomB hinDom M hM ψ dVar ρD ρY
      (fun x h => hfree x (by simp [h])) hd (fun x h => hagree x (by simp [h]))
    cases op <;> simp [rel2ToFunRelAuxGen, FOForm.Sat, BinOp.eval, hφ, hψ]
  | .quant q φ, dVar, ρD, ρY, hfree, hd, hagree => by
    have hdom : ∀ y : D',
        (pairRelFormGen (S := funRelSig n) () () (dVar + 1) 0).Sat M' (deBruijnExt y ρY) ↔
          inDomB y = true := fun y => by rw [sat_pairRelForm, hinDom]; simp [hd]
    have hstep := fun a : { y : D' // inDomB y = true } => by
      apply rel2ToFunRelAux_backward M' dEl inDomB hinDom M hM φ (dVar + 1)
        (deBruijnExt a ρD) (deBruijnExt a.1 ρY)
      · intro v hv; cases v with
        | zero => omega
        | succ m => exact Nat.succ_lt_succ (hfree m (FOForm.mem_freeVars_quant_iff.mpr hv))
      · simp [hd]
      · intro v hv; cases v with
        | zero => rfl
        | succ m => exact hagree m (FOForm.mem_freeVars_quant_iff.mpr hv)
    cases q with
    | all =>
      simp only [rel2ToFunRelAuxGen, FOForm.sat_all, FOForm.sat_imp, hdom]
      exact ⟨fun h y hy => (hstep ⟨y, hy⟩).mp (h ⟨y, hy⟩), fun h a => (hstep a).mpr (h a.1 a.2)⟩
    | ex =>
      simp only [rel2ToFunRelAuxGen, FOForm.sat_ex, FOForm.sat_conj, hdom]
      exact ⟨fun ⟨a, ha⟩ => ⟨a.1, a.2, (hstep a).mp ha⟩,
        fun ⟨y, hy, ha⟩ => ⟨⟨y, hy⟩, (hstep ⟨y, hy⟩).mpr ha⟩⟩

/-- Lemma 4.15 (`FSAT_REL2_to_FUNnREL1`): For `n ≥ 2`, finite satisfiability over `binarySig`
reduces to finite satisfiability over `funRelSig n`. -/
def fsat_rel2_to_funN_rel1 {n : ℕ} (hn : 2 ≤ n) :
    ManyOneRed (FSAT binarySig) (FSAT (funRelSig n)) where
  toFun := rel2ToFunRelGen (S₁ := binarySig) (S₂ := funRelSig n) () ()
  spec φ := by
    constructor
    · rintro ⟨D, M, hfin, hdecM, ρ, hsat⟩
      let D' := Option D ⊕ Bool
      let M' : FOModel (funRelSig n) D' :=
        { evalFunc := fun g v =>
            match v ⟨0, by rw [funRelSig_arFuncs g]; omega⟩,
                  v ⟨1, by rw [funRelSig_arFuncs g]; omega⟩ with
            | .inl none, .inl (some _) => .inr true
            | .inl (some x), .inl (some y) =>
              if @decide (vec2 (binarySig_arPreds ()) x y ∈ M.evalPred ()) (hdecM () _)
              then .inr true else .inr false
            | _, _ => .inr false
          evalPred := fun Q => {v | isYesDom (v ⟨0, by rw [funRelSig_arPreds Q]; omega⟩) = true} }
      let d := φ.maxFreeVar
      let ρ' : ℕ → D' := fun k => if k = d then .inl none else .inl (some (ρ k))
      refine ⟨D', M', hfin.option.sum listFiniteBool, fun _ _ => inferInstance, ρ', ?_⟩
      simp only [rel2ToFunRelGen, FOForm.sat_conj, FOForm.sat_ex, FOForm.sat_bigConj, List.mem_map]
      refine ⟨⟨.inl (some (ρ 0)), ?_⟩, ?_, ?_⟩
      · rw [sat_pairRelForm]; simp [M', ρ', d, isYesDom]
      · rintro ψ ⟨x, hx, rfl⟩
        have hne : x ≠ φ.maxFreeVar := Nat.ne_of_lt (FOForm.lt_maxFreeVar hx)
        rw [sat_pairRelForm]; simp [M', ρ', d, hne, isYesDom]
      · exact (rel2ToFunRelAux_forward hn M hdecM M' (fun _ => rfl) (fun _ => Iff.rfl) φ d ρ ρ'
          (fun x hx => FOForm.lt_maxFreeVar hx) (by simp [ρ'])
          (fun x hx => by
            have hne : x ≠ d := Nat.ne_of_lt (FOForm.lt_maxFreeVar hx); simp [ρ', hne])).mp hsat
    · rintro ⟨D', M', hfinD', hdecM', ρ', hsat⟩
      let d := φ.maxFreeVar
      simp only [rel2ToFunRelGen, FOForm.sat_conj, FOForm.sat_ex, FOForm.sat_bigConj,
        List.mem_map] at hsat
      rcases hsat with ⟨⟨z₀, hz₀⟩, hfv, haux⟩
      let dEl := ρ' d
      let inDomB : D' → Bool := fun y =>
        @decide ((fun _ => M'.evalFunc ()
          (fun j : Fin ((funRelSig n).arFuncs ()) => if j.1 = 0 then dEl else y)) ∈
          M'.evalPred ()) (hdecM' () _)
      have hinDom : ∀ y, inDomB y = true ↔
          (fun _ => M'.evalFunc ()
            (fun j : Fin ((funRelSig n).arFuncs ()) => if j.1 = 0 then dEl else y)) ∈
            M'.evalPred () := fun y => by
        let _ := hdecM' () (fun _ => M'.evalFunc ()
          (fun j : Fin ((funRelSig n).arFuncs ()) => if j.1 = 0 then dEl else y))
        simp [inDomB]
      let D := { y : D' // inDomB y = true }
      let y₀ : D := ⟨z₀, (hinDom z₀).mpr (by rw [sat_pairRelForm] at hz₀; exact hz₀)⟩
      let M : FOModel binarySig D :=
        { evalFunc := fun f => Empty.elim f
          evalPred := fun P => {v |
            (fun _ => M'.evalFunc ()
              (fun j : Fin ((funRelSig n).arFuncs ()) =>
                if j.1 = 0
                then (v (Fin.cast (binarySig_arPreds P).symm ⟨0, Nat.zero_lt_two⟩)).1
                else (v (Fin.cast (binarySig_arPreds P).symm ⟨1, Nat.one_lt_two⟩)).1)) ∈
              M'.evalPred ()} }
      have hM : ∀ a b : D,
          vec2 (binarySig_arPreds ()) a b ∈ M.evalPred () ↔
            (fun _ => M'.evalFunc ()
              (fun j : Fin ((funRelSig n).arFuncs ()) => if j.1 = 0 then a.1 else b.1)) ∈
              M'.evalPred () :=
        fun a b => by dsimp only [M]; simp [vec2]
      let ρ : ℕ → D := fun k => if hk : inDomB (ρ' k) = true then ⟨ρ' k, hk⟩ else y₀
      have hagree : ∀ x ∈ φ.freeVars, (ρ x).1 = ρ' x := fun x hx => by
        have hsatx := hfv (pairRelFormGen (S := funRelSig n) () () d x) ⟨x, hx, rfl⟩
        rw [sat_pairRelForm] at hsatx
        have hbx : inDomB (ρ' x) = true := (hinDom (ρ' x)).mpr hsatx
        simp [ρ, hbx]
      exact ⟨D, M, hfinD'.subtypeBool inDomB, fun _ _ => hdecM' () _, ρ,
        (rel2ToFunRelAux_backward M' dEl inDomB hinDom M hM φ d ρ ρ'
          (fun x hx => FOForm.lt_maxFreeVar hx) rfl hagree).mpr haux⟩

private def rel2ToNGen {S₁ : FOSig.{u, v}} {S₂ : FOSig.{0, 0}} (Q₀ : S₂.Preds) :
    FOForm S₁ → FOForm S₂
  | .bot => .bot
  | .atom _ ts =>
    let xy := atomVarsGen ts
    .atom Q₀ (fun j : Fin (S₂.arPreds Q₀) => .var (if j.1 = 0 then xy.1 else xy.2))
  | .bin op φ ψ => .bin op (rel2ToNGen Q₀ φ) (rel2ToNGen Q₀ ψ)
  | .quant q φ => .quant q (rel2ToNGen Q₀ φ)

private lemma rel2ToNForm_forward {n : ℕ} (hn : 2 ≤ n) {D : Type w} (M : FOModel binarySig D) :
    ∀ (φ : FOForm binarySig) (ρ : ℕ → D),
      φ.Sat M ρ ↔
      (rel2ToNGen (S₁ := binarySig) (S₂ := relSig n) () φ).Sat
        ({ evalFunc := fun f => Empty.elim f
           evalPred := fun P => {v |
             vec2 (binarySig_arPreds ())
               (v (Fin.cast (relSig_arPreds P).symm ⟨0, by omega⟩))
               (v (Fin.cast (relSig_arPreds P).symm ⟨1, by omega⟩)) ∈ M.evalPred ()} } :
          FOModel (relSig n) D) ρ
  | .bot, _ => Iff.rfl
  | .atom P ts, ρ => by
    let M' : FOModel (relSig n) D :=
      { evalFunc := fun f => Empty.elim f
        evalPred := fun Q => {v |
          vec2 (binarySig_arPreds ())
            (v (Fin.cast (relSig_arPreds Q).symm ⟨0, by omega⟩))
            (v (Fin.cast (relSig_arPreds Q).symm ⟨1, by omega⟩)) ∈ M.evalPred ()} }
    rw [bin_atom_eval_vec2 M ρ ts]
    dsimp only [rel2ToNGen]
    refine Iff.trans ?_ (FOForm.sat_atom M' ρ () _).symm
    dsimp only [M']; simp; rfl
  | .bin op φ ψ, ρ => by
    have hφ := rel2ToNForm_forward hn M φ ρ
    have hψ := rel2ToNForm_forward hn M ψ ρ
    cases op <;> simp [rel2ToNGen, FOForm.Sat, BinOp.eval, hφ, hψ]
  | .quant q φ, ρ => by
    have hstep := fun a : D => rel2ToNForm_forward hn M φ (deBruijnExt a ρ)
    cases q <;> simp [rel2ToNGen, FOForm.Sat, Quant.eval, hstep]

private lemma rel2ToNForm_backward {n : ℕ} (hn : 2 ≤ n) {D : Type w}
    (M' : FOModel (relSig n) D) :
    ∀ (φ : FOForm binarySig) (ρ : ℕ → D),
      (rel2ToNGen (S₁ := binarySig) (S₂ := relSig n) () φ).Sat M' ρ ↔
      φ.Sat
        ({ evalFunc := fun f => Empty.elim f
           evalPred := fun P => {v |
             (fun j : Fin ((relSig n).arPreds ()) =>
               if j.1 = 0
               then v (Fin.cast (binarySig_arPreds P).symm ⟨0, Nat.zero_lt_two⟩)
               else v (Fin.cast (binarySig_arPreds P).symm ⟨1, Nat.one_lt_two⟩)) ∈
               M'.evalPred ()} } :
          FOModel binarySig D) ρ
  | .bot, _ => Iff.rfl
  | .atom P ts, ρ => by
    let M : FOModel binarySig D :=
      { evalFunc := fun f => Empty.elim f
        evalPred := fun Q => {v |
          (fun j : Fin ((relSig n).arPreds ()) =>
            if j.1 = 0
            then v (Fin.cast (binarySig_arPreds Q).symm ⟨0, Nat.zero_lt_two⟩)
            else v (Fin.cast (binarySig_arPreds Q).symm ⟨1, Nat.one_lt_two⟩)) ∈
            M'.evalPred ()} }
    rw [bin_atom_eval_vec2 M ρ ts]
    dsimp only [rel2ToNGen, M]
    refine (FOForm.sat_atom M' ρ () _).trans ?_
    rw [Set.mem_ofPred_eq]
    refine iff_of_eq (congrArg (· ∈ M'.evalPred ()) (funext fun j => ?_))
    split_ifs <;> simp [vec2] <;> rfl
  | .bin op φ ψ, ρ => by
    have hφ := rel2ToNForm_backward hn M' φ ρ
    have hψ := rel2ToNForm_backward hn M' ψ ρ
    cases op <;> simp [rel2ToNGen, FOForm.Sat, BinOp.eval, hφ, hψ]
  | .quant q φ, ρ => by
    have hstep := fun a : D => rel2ToNForm_backward hn M' φ (deBruijnExt a ρ)
    cases q <;> simp [rel2ToNGen, FOForm.Sat, Quant.eval, hstep]

/-- Fact 4.16(1) (`FSAT_REL_2ton`): For `n ≥ 2`, `FSAT binarySig` reduces to `FSAT (relSig n)`. -/
def fsat_rel_2_to_n {n : ℕ} (hn : 2 ≤ n) :
    ManyOneRed (FSAT binarySig) (FSAT (relSig n)) where
  toFun := rel2ToNGen (S₁ := binarySig) (S₂ := relSig n) ()
  spec φ := by
    constructor
    · rintro ⟨D, M, hfin, hdec, ρ, hsat⟩
      let M' : FOModel (relSig n) D :=
        { evalFunc := fun f => Empty.elim f
          evalPred := fun P => {v |
            vec2 (binarySig_arPreds ())
              (v (Fin.cast (relSig_arPreds P).symm ⟨0, by omega⟩))
              (v (Fin.cast (relSig_arPreds P).symm ⟨1, by omega⟩)) ∈ M.evalPred ()} }
      exact ⟨D, M', hfin, fun _ _ => hdec () _, ρ, (rel2ToNForm_forward hn M φ ρ).mp hsat⟩
    · rintro ⟨D, M', hfin, hdec', ρ, hsat⟩
      let M : FOModel binarySig D :=
        { evalFunc := fun f => Empty.elim f
          evalPred := fun P => {v |
            (fun j : Fin ((relSig n).arPreds ()) =>
              if j.1 = 0
              then v (Fin.cast (binarySig_arPreds P).symm ⟨0, Nat.zero_lt_two⟩)
              else v (Fin.cast (binarySig_arPreds P).symm ⟨1, Nat.one_lt_two⟩)) ∈
              M'.evalPred ()} }
      exact ⟨D, M, hfin, fun _ _ => hdec' () _, ρ, (rel2ToNForm_backward hn M' φ ρ).mp hsat⟩

private def embedRelNTermGen {S₁ : FOSig.{u', v'}} {S₂ : FOSig.{u, v}} :
    FOTerm S₁ → FOTerm S₂
  | .var x => .var x
  | .func _ _ => .var 0

private def embedRelNFormGen {S₁ : FOSig.{u', v'}} {S₂ : FOSig.{u, v}} (P : S₂.Preds) :
    FOForm S₁ → FOForm S₂
  | .bot => .bot
  | .atom Q ts =>
    if h : S₁.arPreds Q = S₂.arPreds P then
      .atom P (fun i => embedRelNTermGen (ts (Fin.cast h.symm i)))
    else .bot
  | .bin op φ ψ => .bin op (embedRelNFormGen P φ) (embedRelNFormGen P ψ)
  | .quant q φ => .quant q (embedRelNFormGen P φ)

private lemma embedRelNTerm_eval {S : FOSig.{u, v}} {n : ℕ} {D : Type w}
    (M : FOModel (relSig n) D) (M' : FOModel S D) (ρ : ℕ → D) :
    ∀ t : FOTerm (relSig n), (embedRelNTermGen (S₂ := S) t).eval M' ρ = t.eval M ρ
  | .var _ => rfl
  | .func f _ => Empty.elim f

private lemma embedRelNForm_sat_iff {S : FOSig.{u, v}} {n : ℕ} {D : Type w}
    (P : S.Preds) (hP : S.arPreds P = n)
    (M : FOModel (relSig n) D) (M' : FOModel S D)
    (hp : ∀ v : Fin (S.arPreds P) → D,
      v ∈ M'.evalPred P ↔ (fun i => v (Fin.cast hP.symm i)) ∈ M.evalPred ()) :
    ∀ (φ : FOForm (relSig n)) (ρ : ℕ → D), (embedRelNFormGen P φ).Sat M' ρ ↔ φ.Sat M ρ
  | .bot, _ => Iff.rfl
  | .atom Q ts, ρ => by
    have har : (relSig n).arPreds Q = S.arPreds P := by rw [relSig_arPreds Q, hP]
    simp only [embedRelNFormGen, har, ↓reduceDIte]
    refine (FOForm.sat_atom M' ρ P _).trans ?_
    rw [hp]
    refine Iff.trans ?_ (relSig_sat_atom_unit M ρ Q ts).symm
    refine iff_of_eq (congrArg (· ∈ M.evalPred ()) (funext fun i => ?_))
    exact (embedRelNTerm_eval M M' ρ (ts (Fin.cast har.symm (Fin.cast hP.symm i)))).trans
      (congrArg (fun j => (ts j).eval M ρ) (Fin.ext rfl))
  | .bin op φ ψ, ρ => by
    have hφ := embedRelNForm_sat_iff P hP M M' hp φ ρ
    have hψ := embedRelNForm_sat_iff P hP M M' hp ψ ρ
    cases op <;> simp [embedRelNFormGen, FOForm.Sat, BinOp.eval, hφ, hψ]
  | .quant q φ, ρ => by
    have hstep := fun a : D => embedRelNForm_sat_iff P hP M M' hp φ (deBruijnExt a ρ)
    cases q <;> simp [embedRelNFormGen, FOForm.Sat, Quant.eval, hstep]

/-- Fact 4.16(2) (`FSAT_RELn_ANY`): If `S` has an `n`-ary relation symbol `P`, then
`FSAT (relSig n)` reduces to `FSAT S`. -/
def fsat_relN_any {S : FOSig.{u, v}} {n : ℕ} (P : S.Preds) (hP : S.arPreds P = n) :
    ManyOneRed (FSAT (relSig n)) (FSAT S) where
  toFun := embedRelNFormGen P
  spec φ := by
    constructor
    · rintro ⟨D, M, hfin, hdec, ρ, hsat⟩
      let M' : FOModel S D :=
        { evalFunc := fun _ _ => ρ 0
          evalPred := fun Q => {v |
            if h : S.arPreds Q = n then
              (fun i => v (Fin.cast ((relSig_arPreds ()).trans h.symm) i)) ∈ M.evalPred ()
            else False} }
      have hdecM' : FOModelDecidable M' := fun Q v => by
        dsimp only [M']; rw [Set.mem_ofPred_eq]; split_ifs with h
        · exact hdec () _
        · exact isFalse id
      have hp : ∀ v : Fin (S.arPreds P) → D,
          v ∈ M'.evalPred P ↔ (fun i => v (Fin.cast hP.symm i)) ∈ M.evalPred () := fun v => by
        dsimp only [M']; simp only [Set.mem_ofPred_eq, hP, ↓reduceDIte]
        exact iff_of_eq (congrArg (· ∈ M.evalPred ()) (funext fun i => congrArg v (Fin.ext rfl)))
      exact ⟨D, M', hfin, hdecM', ρ, (embedRelNForm_sat_iff P hP M M' hp φ ρ).mpr hsat⟩
    · rintro ⟨D, M', hfin, hdec', ρ, hsat⟩
      let M : FOModel (relSig n) D :=
        { evalFunc := fun f => Empty.elim f
          evalPred := fun Q => {v |
            (fun i => v (Fin.cast (hP.trans (relSig_arPreds Q).symm) i)) ∈ M'.evalPred P} }
      have hp : ∀ v : Fin (S.arPreds P) → D,
          v ∈ M'.evalPred P ↔ (fun i => v (Fin.cast hP.symm i)) ∈ M.evalPred () := fun v => by
        dsimp only [M]; rw [Set.mem_ofPred_eq]
        exact iff_of_eq (congrArg (· ∈ M'.evalPred P) (funext fun i => congrArg v (Fin.ext rfl)))
      exact ⟨D, M, hfin, fun _ _ => hdec' P _, ρ,
        (embedRelNForm_sat_iff P hP M M' hp φ ρ).mp hsat⟩

private def embedFunRelTermGen {S₁ : FOSig.{u', v'}} {S₂ : FOSig.{u, v}} (f : S₂.Funcs) :
    FOTerm S₁ → FOTerm S₂
  | .var x => .var x
  | .func g ts =>
    if h : S₁.arFuncs g = S₂.arFuncs f then
      .func f (fun i => embedFunRelTermGen f (ts (Fin.cast h.symm i)))
    else .var 0

private def embedFunRelFormGen {S₁ : FOSig.{u', v'}} {S₂ : FOSig.{u, v}}
    (f : S₂.Funcs) (Q : S₂.Preds) : FOForm S₁ → FOForm S₂
  | .bot => .bot
  | .atom R ts =>
    if h : S₁.arPreds R = S₂.arPreds Q then
      .atom Q (fun i => embedFunRelTermGen f (ts (Fin.cast h.symm i)))
    else .bot
  | .bin op φ ψ => .bin op (embedFunRelFormGen f Q φ) (embedFunRelFormGen f Q ψ)
  | .quant q φ => .quant q (embedFunRelFormGen f Q φ)

private lemma embedFunRelTerm_eval {S : FOSig.{u, v}} {n : ℕ} {D : Type w}
    (f : S.Funcs) (hf : S.arFuncs f = n)
    (M : FOModel (funRelSig n) D) (M' : FOModel S D)
    (hfn : ∀ v : Fin (S.arFuncs f) → D,
      M'.evalFunc f v = M.evalFunc () (fun i => v (Fin.cast hf.symm i)))
    (ρ : ℕ → D) :
    ∀ t : FOTerm (funRelSig n), (embedFunRelTermGen f t).eval M' ρ = t.eval M ρ
  | .var _ => rfl
  | .func g ts => by
    have har : (funRelSig n).arFuncs g = S.arFuncs f := by rw [funRelSig_arFuncs g, hf]
    simp only [embedFunRelTermGen, har, ↓reduceDIte]
    rw [FOTerm.eval_func, hfn]
    refine (congrArg (M.evalFunc ()) (funext fun i => ?_)).trans
      (funRelSig_eval_func_unit M ρ g ts).symm
    exact (embedFunRelTerm_eval f hf M M' hfn ρ
        (ts (Fin.cast har.symm (Fin.cast hf.symm i)))).trans
      (congrArg (fun j => (ts j).eval M ρ) (Fin.ext rfl))

private lemma embedFunRelForm_sat_iff {S : FOSig.{u, v}} {n : ℕ} {D : Type w}
    (f : S.Funcs) (hf : S.arFuncs f = n) (Q : S.Preds) (hQ : S.arPreds Q = 1)
    (M : FOModel (funRelSig n) D) (M' : FOModel S D)
    (hfn : ∀ v : Fin (S.arFuncs f) → D,
      M'.evalFunc f v = M.evalFunc () (fun i => v (Fin.cast hf.symm i)))
    (hp : ∀ v : Fin (S.arPreds Q) → D,
      v ∈ M'.evalPred Q ↔ (fun i => v (Fin.cast hQ.symm i)) ∈ M.evalPred ()) :
    ∀ (φ : FOForm (funRelSig n)) (ρ : ℕ → D),
      (embedFunRelFormGen f Q φ).Sat M' ρ ↔ φ.Sat M ρ
  | .bot, _ => Iff.rfl
  | .atom R ts, ρ => by
    have har : (funRelSig n).arPreds R = S.arPreds Q := by rw [funRelSig_arPreds R, hQ]
    simp only [embedFunRelFormGen, har, ↓reduceDIte]
    refine (FOForm.sat_atom M' ρ Q _).trans ?_
    rw [hp]
    refine Iff.trans ?_ (funRelSig_sat_atom_unit M ρ R ts).symm
    refine iff_of_eq (congrArg (· ∈ M.evalPred ()) (funext fun i => ?_))
    exact (embedFunRelTerm_eval f hf M M' hfn ρ
        (ts (Fin.cast har.symm (Fin.cast hQ.symm i)))).trans
      (congrArg (fun j => (ts j).eval M ρ) (Fin.ext rfl))
  | .bin op φ ψ, ρ => by
    have hφ := embedFunRelForm_sat_iff f hf Q hQ M M' hfn hp φ ρ
    have hψ := embedFunRelForm_sat_iff f hf Q hQ M M' hfn hp ψ ρ
    cases op <;> simp [embedFunRelFormGen, FOForm.Sat, BinOp.eval, hφ, hψ]
  | .quant q φ, ρ => by
    have hstep := fun a : D => embedFunRelForm_sat_iff f hf Q hQ M M' hfn hp φ (deBruijnExt a ρ)
    cases q <;> simp [embedFunRelFormGen, FOForm.Sat, Quant.eval, hstep]

/-- Fact 4.16(3) (`FSAT_FUNnREL1_ANY`): If `S` has an `n`-ary function symbol `f` and a unary
relation symbol `Q`, then `FSAT (funRelSig n)` reduces to `FSAT S`. -/
def fsat_funN_rel1_any {S : FOSig.{u, v}} {n : ℕ}
    (f : S.Funcs) (hf : S.arFuncs f = n) (Q : S.Preds) (hQ : S.arPreds Q = 1) :
    ManyOneRed (FSAT (funRelSig n)) (FSAT S) where
  toFun := embedFunRelFormGen f Q
  spec φ := by
    constructor
    · rintro ⟨D, M, hfin, hdec, ρ, hsat⟩
      let M' : FOModel S D :=
        { evalFunc := fun g v =>
            if h : S.arFuncs g = n then
              M.evalFunc () (fun i => v (Fin.cast ((funRelSig_arFuncs ()).trans h.symm) i))
            else ρ 0
          evalPred := fun R => {v |
            if h : S.arPreds R = 1 then
              (fun i => v (Fin.cast ((funRelSig_arPreds ()).trans h.symm) i)) ∈ M.evalPred ()
            else False} }
      have hdecM' : FOModelDecidable M' := fun R v => by
        dsimp only [M']; rw [Set.mem_ofPred_eq]; split_ifs with h
        · exact hdec () _
        · exact isFalse id
      have hfn : ∀ v : Fin (S.arFuncs f) → D,
          M'.evalFunc f v = M.evalFunc () (fun i => v (Fin.cast hf.symm i)) := fun v => by
        dsimp only [M']; simp only [hf, ↓reduceDIte]
        exact congrArg (M.evalFunc ()) (funext fun i => congrArg v (Fin.ext rfl))
      have hp : ∀ v : Fin (S.arPreds Q) → D,
          v ∈ M'.evalPred Q ↔ (fun i => v (Fin.cast hQ.symm i)) ∈ M.evalPred () := fun v => by
        dsimp only [M']; simp only [Set.mem_ofPred_eq, hQ, ↓reduceDIte]
        exact iff_of_eq (congrArg (· ∈ M.evalPred ()) (funext fun i => congrArg v (Fin.ext rfl)))
      exact ⟨D, M', hfin, hdecM', ρ,
        (embedFunRelForm_sat_iff f hf Q hQ M M' hfn hp φ ρ).mpr hsat⟩
    · rintro ⟨D, M', hfin, hdec', ρ, hsat⟩
      let M : FOModel (funRelSig n) D :=
        { evalFunc := fun g v =>
            M'.evalFunc f (fun i => v (Fin.cast (hf.trans (funRelSig_arFuncs g).symm) i))
          evalPred := fun R => {v |
            (fun i => v (Fin.cast (hQ.trans (funRelSig_arPreds R).symm) i)) ∈ M'.evalPred Q} }
      have hfn : ∀ v : Fin (S.arFuncs f) → D,
          M'.evalFunc f v = M.evalFunc () (fun i => v (Fin.cast hf.symm i)) := fun v => by
        dsimp only [M]
        exact congrArg (M'.evalFunc f) (funext fun i => congrArg v (Fin.ext rfl))
      have hp : ∀ v : Fin (S.arPreds Q) → D,
          v ∈ M'.evalPred Q ↔ (fun i => v (Fin.cast hQ.symm i)) ∈ M.evalPred () := fun v => by
        dsimp only [M]; rw [Set.mem_ofPred_eq]
        exact iff_of_eq (congrArg (· ∈ M'.evalPred Q) (funext fun i => congrArg v (Fin.ext rfl)))
      exact ⟨D, M, hfin, fun _ _ => hdec' Q _, ρ,
        (embedFunRelForm_sat_iff f hf Q hQ M M' hfn hp φ ρ).mp hsat⟩

end Papers.arxiv_2104_14445
