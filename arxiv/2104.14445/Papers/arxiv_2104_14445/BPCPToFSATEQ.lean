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

public import «Papers».arxiv_2104_14445.FirstOrder
public import PaperLib.Computability.TuringMachine.PostCorrespondence.Defs
import all PaperLib.Computability.TuringMachine.PostCorrespondence.Defs
import all «Papers».arxiv_2104_14445.Defs
import all «Papers».arxiv_2104_14445.FirstOrder

/-!
# Reduction from BPCP to FSATEQ over the Custom Signature

This module formalizes Section 3 of Kirst and Larchey-Wendling (`arXiv:2104.14445v5`):
the custom first-order signature `sigBPCP`, the string-to-term encoding `encodeStrAppend` and
`encodeStr`, the finite-model axiomatization `bpcpEncode R` of derivability for a BPCP instance
`R`, soundness (`sigBPCP_encode_sound`, Lemma 3.2), completeness (`sigBPCP_encode_complete`,
Lemma 3.3), the synthetic many-one reduction `bpcp_reduces_fsateq` (`BPCP ⪯ FSATEQ(sigBPCP; ≡)`,
Theorem 3.1), and a bridge equivalence to `PostCorrespondence.Instance.HasFiniteSolution`.

## Main declarations

- `Papers.arxiv_2104_14445.BPCPFunc`, `BPCPPred`, `sigBPCP`
- `Papers.arxiv_2104_14445.listFiniteBPCPFunc`, `listFiniteBPCPPred`
- `Papers.arxiv_2104_14445.encodeStrAppend`, `encodeStr`
- `Papers.arxiv_2104_14445.bpcpFormP`, `bpcpFormLt`, `bpcpFormF`, `bpcpFormDeriv`, `bpcpEncode`
- `Papers.arxiv_2104_14445.bpcpEncode_isClosed`
- `Papers.arxiv_2104_14445.sigBPCP_encode_sound` (Lemma 3.2)
- `Papers.arxiv_2104_14445.sigBPCP_encode_complete` (Lemma 3.3)
- `Papers.arxiv_2104_14445.bpcp_reduces_fsateq` (Theorem 3.1)
- `Papers.arxiv_2104_14445.postCorrespondence_hasFiniteSolution_iff_bpcp`
-/

public section

namespace Papers.arxiv_2104_14445

/-! ### Custom Signature `sigBPCP` -/

/-- Function symbols of the custom BPCP signature: overflow `⋆`, empty string `e`, and unary bit
constructors `f_true` and `f_false`. -/
inductive BPCPFunc : Type
  | star
  | e
  | fTrue
  | fFalse
deriving DecidableEq, Repr

/-- Relation symbols of the custom BPCP signature: derivability `P`, strict suffix `≺`, and
equality `≡`. -/
inductive BPCPPred : Type
  | P
  | lt
  | eq
deriving DecidableEq, Repr

/-- Custom first-order signature `({⋆^0, e^0, f_t^1, f_f^1}; {P^2, ≺^2, ≡^2})` for encoding BPCP
into finite satisfiability with equality. -/
abbrev sigBPCP : FOSig.{0, 0} where
  Funcs := BPCPFunc
  Preds := BPCPPred
  arFuncs
    | .star => 0
    | .e => 0
    | .fTrue => 1
    | .fFalse => 1
  arPreds
    | .P => 2
    | .lt => 2
    | .eq => 2

/-- Constructive strong finiteness witness for `sigBPCP.Funcs`. -/
def listFiniteBPCPFunc : ListFinite BPCPFunc where
  elems := [.star, .e, .fTrue, .fFalse]
  complete f := by cases f <;> simp

/-- Constructive strong finiteness witness for `sigBPCP.Preds`. -/
def listFiniteBPCPPred : ListFinite BPCPPred where
  elems := [.P, .lt, .eq]
  complete p := by cases p <;> simp

/-! ### String-to-Term Encoding and Axiomatization Formula -/

/-- Encode a Boolean string `s` prepended before a term `τ` over `sigBPCP`. -/
def encodeStrAppend : List Bool → FOTerm sigBPCP → FOTerm sigBPCP
  | [], τ => τ
  | true :: s, τ => .func .fTrue (vec1 rfl (encodeStrAppend s τ))
  | false :: s, τ => .func .fFalse (vec1 rfl (encodeStrAppend s τ))

/-- Empty-list simplification for `encodeStrAppend`. -/
@[simp]
lemma encodeStrAppend_nil (τ : FOTerm sigBPCP) :
    encodeStrAppend [] τ = τ := by rfl

/-- Leading `true` simplification for `encodeStrAppend`. -/
@[simp]
lemma encodeStrAppend_cons_true (s : List Bool) (τ : FOTerm sigBPCP) :
    encodeStrAppend (true :: s) τ = .func .fTrue (vec1 rfl (encodeStrAppend s τ)) := by rfl

/-- Leading `false` simplification for `encodeStrAppend`. -/
@[simp]
lemma encodeStrAppend_cons_false (s : List Bool) (τ : FOTerm sigBPCP) :
    encodeStrAppend (false :: s) τ = .func .fFalse (vec1 rfl (encodeStrAppend s τ)) := by rfl

/-- Encode a Boolean string `s` as a closed term `encodeStrAppend s e` over `sigBPCP`. -/
def encodeStr (s : List Bool) : FOTerm sigBPCP :=
  encodeStrAppend s (.func .e Fin.elim0)

/-- Unapplied definitional equation for `encodeStr`. -/
theorem encodeStr_def :
    encodeStr = fun s => encodeStrAppend s (.func .e Fin.elim0) := by rfl

/-- Applied evaluation lemma for `encodeStr`. -/
@[simp]
lemma encodeStr_apply (s : List Bool) :
    encodeStr s = encodeStrAppend s (.func .e Fin.elim0) := by rfl

/-- Properness axiom for `P`: `∀ x y, P x y → x ≢ ⋆ ∧ y ≢ ⋆`. -/
def bpcpFormP : FOForm sigBPCP :=
  .all (.all (.imp
    (.atom .P (vec2 rfl (.var 1) (.var 0)))
    (.conj
      (.neg (.atom .eq (vec2 rfl (.var 1) (.func .star Fin.elim0))))
      (.neg (.atom .eq (vec2 rfl (.var 0) (.func .star Fin.elim0)))))))

/-- Strict-order axiom for `≺`: irreflexivity and transitivity. -/
def bpcpFormLt : FOForm sigBPCP :=
  .conj
    (.all (.neg (.atom .lt (vec2 rfl (.var 0) (.var 0)))))
    (.all (.all (.all
      (.imp (.atom .lt (vec2 rfl (.var 2) (.var 1)))
        (.imp (.atom .lt (vec2 rfl (.var 1) (.var 0)))
          (.atom .lt (vec2 rfl (.var 2) (.var 0))))))))

/-- Constructor axioms for `f_true`, `f_false`, `e`, and `⋆`. -/
def bpcpFormF : FOForm sigBPCP :=
  let starTerm : FOTerm sigBPCP := .func .star Fin.elim0
  let eTerm : FOTerm sigBPCP := .func .e Fin.elim0
  let fT (t : FOTerm sigBPCP) : FOTerm sigBPCP := .func .fTrue (vec1 rfl t)
  let fF (t : FOTerm sigBPCP) : FOTerm sigBPCP := .func .fFalse (vec1 rfl t)
  .conj
    (.conj
      (.conj
        (.atom .eq (vec2 rfl (fT starTerm) starTerm))
        (.atom .eq (vec2 rfl (fF starTerm) starTerm)))
      (.conj
        (.all (.neg (.atom .eq (vec2 rfl (fT (.var 0)) eTerm))))
        (.all (.neg (.atom .eq (vec2 rfl (fF (.var 0)) eTerm))))))
    (.conj
      (.all (.all (.imp
        (.neg (.atom .eq (vec2 rfl (fT (.var 1)) starTerm)))
        (.imp (.atom .eq (vec2 rfl (fT (.var 1)) (fT (.var 0))))
          (.atom .eq (vec2 rfl (.var 1) (.var 0)))))))
      (.conj
        (.all (.all (.imp
          (.neg (.atom .eq (vec2 rfl (fF (.var 1)) starTerm)))
          (.imp (.atom .eq (vec2 rfl (fF (.var 1)) (fF (.var 0))))
            (.atom .eq (vec2 rfl (.var 1) (.var 0)))))))
        (.all (.all (.imp
          (.atom .eq (vec2 rfl (fT (.var 1)) (fF (.var 0))))
          (.conj
            (.atom .eq (vec2 rfl (fT (.var 1)) starTerm))
            (.atom .eq (vec2 rfl (fF (.var 0)) starTerm))))))))

/-- One disjunct of the derivability inversion axiom for a pair `(s, t) ∈ R`. -/
private def bpcpStepForm (p : List Bool × List Bool) : FOForm sigBPCP :=
  .disj
    (.conj
      (.atom .eq (vec2 rfl (.var 1) (encodeStr p.1)))
      (.atom .eq (vec2 rfl (.var 0) (encodeStr p.2))))
    (.ex (.ex
      (.conj (.atom .P (vec2 rfl (.var 1) (.var 0)))
        (.conj (.atom .eq (vec2 rfl (.var 3) (encodeStrAppend p.1 (.var 1))))
          (.conj (.atom .eq (vec2 rfl (.var 2) (encodeStrAppend p.2 (.var 0))))
            (.disj
              (.conj (.atom .lt (vec2 rfl (.var 1) (.var 3)))
                     (.atom .eq (vec2 rfl (.var 0) (.var 2))))
              (.disj
                (.conj (.atom .lt (vec2 rfl (.var 0) (.var 2)))
                       (.atom .eq (vec2 rfl (.var 1) (.var 3))))
                (.conj (.atom .lt (vec2 rfl (.var 1) (.var 3)))
                       (.atom .lt (vec2 rfl (.var 0) (.var 2)))))))))))

/-- Derivability-inversion axiom simulating `BPCPDeriv R` on `P`. -/
def bpcpFormDeriv (R : BPCPInstance) : FOForm sigBPCP :=
  .all (.all (.imp
    (.atom .P (vec2 rfl (.var 1) (.var 0)))
    (.bigDisj (R.map bpcpStepForm))))

/-- Full encoding formula `φ_R` for a BPCP instance `R` over `sigBPCP`. -/
def bpcpEncode (R : BPCPInstance) : FOForm sigBPCP :=
  .conj bpcpFormP
    (.conj bpcpFormLt
      (.conj bpcpFormF
        (.conj (bpcpFormDeriv R)
          (.ex (.atom .P (vec2 rfl (.var 0) (.var 0)))))))

/-! ### Closedness of `bpcpEncode` -/

private lemma mem_vars_vec1_func_iff (f : sigBPCP.Funcs) (hf : sigBPCP.arFuncs f = 1)
    (t : FOTerm sigBPCP) (x : ℕ) :
    x ∈ (FOTerm.func f (vec1 hf t)).vars ↔ x ∈ t.vars := by
  rw [FOTerm.mem_vars_func_iff]
  exact ⟨fun ⟨_, h⟩ => by simpa [vec1_apply] using h,
    fun h => ⟨⟨0, by omega⟩, by simpa [vec1_apply] using h⟩⟩

private lemma mem_vars_const_iff (f : sigBPCP.Funcs) (hf : sigBPCP.arFuncs f = 0)
    (ts : Fin (sigBPCP.arFuncs f) → FOTerm sigBPCP) (x : ℕ) :
    x ∈ (FOTerm.func f ts).vars ↔ False := by
  rw [FOTerm.mem_vars_func_iff]
  exact ⟨fun ⟨i, _⟩ => Fin.elim0 (i.cast hf), False.elim⟩

private lemma encodeStrAppend_vars_subset (s : List Bool) (τ : FOTerm sigBPCP) :
    ∀ x ∈ (encodeStrAppend s τ).vars, x ∈ τ.vars := by
  induction s with
  | nil => intro x hx; exact hx
  | cons b s ih =>
    intro x hx
    cases b with
    | true =>
      rw [encodeStrAppend_cons_true, mem_vars_vec1_func_iff] at hx
      exact ih x hx
    | false =>
      rw [encodeStrAppend_cons_false, mem_vars_vec1_func_iff] at hx
      exact ih x hx

private lemma encodeStr_vars_nil (s : List Bool) (x : ℕ) : x ∉ (encodeStr s).vars := by
  intro hx
  have h := encodeStrAppend_vars_subset s (.func .e Fin.elim0) x hx
  exact (mem_vars_const_iff .e rfl Fin.elim0 x).mp h

private lemma encodeStrAppend_var_mem (s : List Bool) (k x : ℕ) :
    x ∈ (encodeStrAppend s (.var k)).vars → x = k := by
  intro hx
  have h := encodeStrAppend_vars_subset s (.var k) x hx
  simpa using h

private lemma freeVars_all_iff {S : FOSig.{0, 0}} {φ : FOForm S} {x : ℕ} :
    x ∈ (FOForm.all φ).freeVars ↔ x + 1 ∈ φ.freeVars :=
  FOForm.mem_freeVars_quant_iff

private lemma freeVars_ex_iff {S : FOSig.{0, 0}} {φ : FOForm S} {x : ℕ} :
    x ∈ (FOForm.ex φ).freeVars ↔ x + 1 ∈ φ.freeVars :=
  FOForm.mem_freeVars_quant_iff

private lemma freeVars_bigDisj_iff {S : FOSig.{0, 0}} {l : List (FOForm S)} {x : ℕ} :
    x ∈ (FOForm.bigDisj l).freeVars ↔ ∃ φ ∈ l, x ∈ φ.freeVars := by
  induction l with
  | nil => simp [FOForm.bigDisj]
  | cons φ l ih =>
    simp only [FOForm.bigDisj, FOForm.disj, FOForm.freeVars_bin, List.mem_append, ih,
      List.mem_cons]
    constructor
    · rintro (h | ⟨ψ, hm, hp⟩)
      · exact ⟨φ, Or.inl rfl, h⟩
      · exact ⟨ψ, Or.inr hm, hp⟩
    · rintro ⟨ψ, rfl | hm, hp⟩
      · exact Or.inl hp
      · exact Or.inr ⟨ψ, hm, hp⟩

private lemma freeVars_atom2_iff (p : sigBPCP.Preds) (hp : sigBPCP.arPreds p = 2)
    (t₁ t₂ : FOTerm sigBPCP) (x : ℕ) :
    x ∈ (FOForm.atom p (vec2 hp t₁ t₂)).freeVars ↔ x ∈ t₁.vars ∨ x ∈ t₂.vars := by
  rw [FOForm.mem_freeVars_atom_iff]
  constructor
  · rintro ⟨i, hi⟩
    rcases i with ⟨_ | _ | k, hk⟩
    · left; simpa [vec2_zero] using hi
    · right; simpa [vec2_one] using hi
    · omega
  · rintro (h | h)
    · exact ⟨⟨0, by omega⟩, by simpa [vec2_zero] using h⟩
    · exact ⟨⟨1, by omega⟩, by simpa [vec2_one] using h⟩

private lemma bpcpFormP_freeVars : bpcpFormP.freeVars = [] := by rfl

private lemma bpcpFormLt_freeVars : bpcpFormLt.freeVars = [] := by rfl

private lemma bpcpFormF_freeVars : bpcpFormF.freeVars = [] := by rfl

private lemma bpcpStepForm_freeVars_lt (p : List Bool × List Bool) (x : ℕ)
    (hx : x ∈ (bpcpStepForm p).freeVars) : x < 2 := by
  simp only [bpcpStepForm, FOForm.disj, FOForm.conj, FOForm.freeVars_bin, List.mem_append,
    freeVars_ex_iff, freeVars_atom2_iff, FOTerm.vars_var, List.mem_singleton] at hx
  rcases hx with ((h | h) | (h | h)) | h
  · omega
  · exact absurd h (encodeStr_vars_nil p.1 _)
  · omega
  · exact absurd h (encodeStr_vars_nil p.2 _)
  · rcases h with (h | h) | (h | h) | (h | h) | (((h | h) | (h | h)) |
      ((h | h) | (h | h)) | ((h | h) | (h | h))) <;> first
      | omega
      | (have := encodeStrAppend_var_mem p.1 _ _ h; omega)
      | (have := encodeStrAppend_var_mem p.2 _ _ h; omega)

private lemma bpcpFormDeriv_freeVars (R : BPCPInstance) : (bpcpFormDeriv R).freeVars = [] := by
  rw [List.eq_nil_iff_forall_not_mem]
  intro x hx
  simp only [bpcpFormDeriv, FOForm.imp, FOForm.freeVars_bin, List.mem_append,
    freeVars_all_iff, freeVars_bigDisj_iff, List.mem_map, freeVars_atom2_iff,
    FOTerm.vars_var, List.mem_singleton] at hx
  rcases hx with (h | h) | ⟨_, ⟨p, _, rfl⟩, hp⟩
  · omega
  · omega
  · have := bpcpStepForm_freeVars_lt p (x + 1 + 1) hp
    omega

/-- The encoding formula `bpcpEncode R` is closed (has no free variables). -/
theorem bpcpEncode_isClosed (R : BPCPInstance) : (bpcpEncode R).IsClosed := by
  rw [FOForm.isClosed_iff]
  intro x hx
  simp only [bpcpEncode, FOForm.conj, FOForm.freeVars_bin, List.mem_append,
    bpcpFormP_freeVars, bpcpFormLt_freeVars, bpcpFormF_freeVars, bpcpFormDeriv_freeVars,
    List.not_mem_nil, false_or] at hx
  simp only [freeVars_ex_iff, freeVars_atom2_iff, FOTerm.vars_var, List.mem_singleton] at hx
  rcases hx with h | h <;> omega

/-! ### Semantic Evaluation Helpers -/

private def evalStrAppend {D : Type} (M : FOModel sigBPCP D) : List Bool → D → D
  | [], x => x
  | true :: s, x => M.evalFunc .fTrue (vec1 rfl (evalStrAppend M s x))
  | false :: s, x => M.evalFunc .fFalse (vec1 rfl (evalStrAppend M s x))

private lemma evalStrAppend_append {D : Type} (M : FOModel sigBPCP D)
    (s₁ s₂ : List Bool) (x : D) :
    evalStrAppend M (s₁ ++ s₂) x = evalStrAppend M s₁ (evalStrAppend M s₂ x) := by
  induction s₁ with
  | nil => rfl
  | cons b s₁ ih =>
    cases b <;> simp [evalStrAppend, ih]

private lemma eval_encodeStrAppend {D : Type} (M : FOModel sigBPCP D) (ρ : ℕ → D)
    (s : List Bool) (τ : FOTerm sigBPCP) :
    (encodeStrAppend s τ).eval M ρ = evalStrAppend M s (τ.eval M ρ) := by
  induction s with
  | nil => rfl
  | cons b s ih =>
    cases b
    · simp only [encodeStrAppend_cons_false, FOTerm.eval_func, evalStrAppend]
      congr 1
      funext i
      simp [ih]
    · simp only [encodeStrAppend_cons_true, FOTerm.eval_func, evalStrAppend]
      congr 1
      funext i
      simp [ih]

private lemma eval_encodeStr {D : Type} (M : FOModel sigBPCP D) (ρ : ℕ → D) (s : List Bool) :
    (encodeStr s).eval M ρ = evalStrAppend M s (M.evalFunc .e Fin.elim0) := by
  simp only [encodeStr_apply, eval_encodeStrAppend, FOTerm.eval_func]
  have h0 : (fun i : Fin 0 => ((Fin.elim0 i : FOTerm sigBPCP).eval M ρ)) = Fin.elim0 := by
    funext i; exact i.elim0
  rw [h0]

private lemma eval_starTerm {D : Type} (M : FOModel sigBPCP D) (ρ : ℕ → D) :
    (FOTerm.func (S := sigBPCP) .star Fin.elim0).eval M ρ = M.evalFunc .star Fin.elim0 := by
  simp only [FOTerm.eval_func]
  congr 1
  funext i
  exact i.elim0

private lemma eval_eTerm {D : Type} (M : FOModel sigBPCP D) (ρ : ℕ → D) :
    (FOTerm.func (S := sigBPCP) .e Fin.elim0).eval M ρ = M.evalFunc .e Fin.elim0 := by
  simp only [FOTerm.eval_func]
  congr 1
  funext i
  exact i.elim0

private lemma eval_vec2 {D : Type} (M : FOModel sigBPCP D) (ρ : ℕ → D)
    (p : sigBPCP.Preds) (hp : sigBPCP.arPreds p = 2) (t₁ t₂ : FOTerm sigBPCP) :
    (FOForm.atom p (vec2 hp t₁ t₂)).Sat M ρ ↔
      vec2 hp (t₁.eval M ρ) (t₂.eval M ρ) ∈ M.evalPred p := by
  rw [FOForm.sat_atom, vec2_comp hp (FOTerm.eval M ρ) t₁ t₂]

private lemma eval_vec1_func {D : Type} (M : FOModel sigBPCP D) (ρ : ℕ → D)
    (f : sigBPCP.Funcs) (hf : sigBPCP.arFuncs f = 1) (t : FOTerm sigBPCP) :
    (FOTerm.func f (vec1 hf t)).eval M ρ = M.evalFunc f (vec1 hf (t.eval M ρ)) := by
  have h : (fun i => (vec1 hf t i).eval M ρ) = vec1 hf (t.eval M ρ) := by
    funext i; simp [vec1_apply]
  rw [FOTerm.eval_func, h]

private lemma sat_bpcpFormDeriv_iff {D : Type} (M : FOModel sigBPCP D)
    (heq : ∀ x y : D, vec2 rfl x y ∈ M.evalPred .eq ↔ x = y) (ρ : ℕ → D) (R : BPCPInstance) :
    (bpcpFormDeriv R).Sat M ρ ↔
      ∀ x y : D, vec2 rfl x y ∈ M.evalPred .P →
        ∃ p ∈ R,
          (x = evalStrAppend M p.1 (M.evalFunc .e Fin.elim0) ∧
           y = evalStrAppend M p.2 (M.evalFunc .e Fin.elim0)) ∨
          (∃ u v : D, vec2 rfl u v ∈ M.evalPred .P ∧
            x = evalStrAppend M p.1 u ∧ y = evalStrAppend M p.2 v ∧
            ((vec2 rfl u x ∈ M.evalPred .lt ∧ v = y) ∨
             (vec2 rfl v y ∈ M.evalPred .lt ∧ u = x) ∨
             (vec2 rfl u x ∈ M.evalPred .lt ∧ vec2 rfl v y ∈ M.evalPred .lt))) := by
  simp only [bpcpFormDeriv, FOForm.sat_all, FOForm.sat_imp, FOForm.sat_bigDisj,
    List.mem_map, eval_vec2, FOTerm.eval_var, deBruijnExt_zero, deBruijnExt_succ]
  constructor
  · intro h x y hPxy
    obtain ⟨φ, ⟨p, hpR, rfl⟩, hsat⟩ := h x y hPxy
    refine ⟨p, hpR, ?_⟩
    simp only [bpcpStepForm, FOForm.sat_disj, FOForm.sat_conj, FOForm.sat_ex,
      eval_vec2, heq, FOTerm.eval_var, eval_encodeStr, eval_encodeStrAppend,
      deBruijnExt_zero, deBruijnExt_succ] at hsat
    exact hsat
  · intro h x y hPxy
    obtain ⟨p, hpR, hstep⟩ := h x y hPxy
    refine ⟨bpcpStepForm p, ⟨p, hpR, rfl⟩, ?_⟩
    simp only [bpcpStepForm, FOForm.sat_disj, FOForm.sat_conj, FOForm.sat_ex,
      eval_vec2, heq, FOTerm.eval_var, eval_encodeStr, eval_encodeStrAppend,
      deBruijnExt_zero, deBruijnExt_succ]
    exact hstep

/-! ### Bounded-String Model `BB_n` and Lemma 3.2 (`sigBPCP_encode_sound`) -/

private def boundedStrs : (n : ℕ) → List { w : List Bool // w.length ≤ n }
  | 0 => [⟨[], Nat.le_refl 0⟩]
  | n + 1 =>
    ⟨[], Nat.zero_le (n + 1)⟩ ::
      ((boundedStrs n).map (fun x => ⟨true :: x.1, Nat.succ_le_succ x.2⟩) ++
       (boundedStrs n).map (fun x => ⟨false :: x.1, Nat.succ_le_succ x.2⟩))

private lemma mem_boundedStrs :
    ∀ (n : ℕ) (x : { w : List Bool // w.length ≤ n }), x ∈ boundedStrs n
  | 0, ⟨w, hw⟩ => by
    cases w with
    | nil => simp [boundedStrs]
    | cons _ _ => simp at hw
  | n + 1, ⟨w, hw⟩ => by
    cases w with
    | nil => simp [boundedStrs]
    | cons b w' =>
      have hw' : w'.length ≤ n := by simp at hw; omega
      have hmem := mem_boundedStrs n ⟨w', hw'⟩
      cases b with
      | true =>
        simp only [boundedStrs, List.mem_cons, List.mem_append, List.mem_map]
        exact Or.inr (Or.inl ⟨⟨w', hw'⟩, hmem, rfl⟩)
      | false =>
        simp only [boundedStrs, List.mem_cons, List.mem_append, List.mem_map]
        exact Or.inr (Or.inr ⟨⟨w', hw'⟩, hmem, rfl⟩)

private def listFiniteBoundedStr (n : ℕ) : ListFinite { w : List Bool // w.length ≤ n } where
  elems := boundedStrs n
  complete := mem_boundedStrs n

private def bbFunc (n : ℕ) :
    (f : sigBPCP.Funcs) → (Fin (sigBPCP.arFuncs f) → Option { w : List Bool // w.length ≤ n }) →
      Option { w : List Bool // w.length ≤ n }
  | .star, _ => none
  | .e, _ => some ⟨[], Nat.zero_le n⟩
  | .fTrue, v =>
    match v ⟨0, by decide⟩ with
    | none => none
    | some a => if h : a.1.length < n then some ⟨true :: a.1, h⟩ else none
  | .fFalse, v =>
    match v ⟨0, by decide⟩ with
    | none => none
    | some a => if h : a.1.length < n then some ⟨false :: a.1, h⟩ else none

private def bbPred (R : BPCPInstance) (n : ℕ) :
    (p : sigBPCP.Preds) →
      Set (Fin (sigBPCP.arPreds p) → Option { w : List Bool // w.length ≤ n })
  | .P => { v |
    match v ⟨0, by decide⟩, v ⟨1, by decide⟩ with
    | some a, some b => BPCPDeriv R a.1 b.1
    | _, _ => False }
  | .lt => { v |
    match v ⟨0, by decide⟩, v ⟨1, by decide⟩ with
    | some a, some b =>
      a.1.length < b.1.length ∧ b.1.drop (b.1.length - a.1.length) = a.1
    | _, _ => False }
  | .eq => { v | v ⟨0, by decide⟩ = v ⟨1, by decide⟩ }

private def bbModel (R : BPCPInstance) (n : ℕ) :
    FOModel sigBPCP (Option { w : List Bool // w.length ≤ n }) where
  evalFunc := bbFunc n
  evalPred := bbPred R n

@[instance_reducible]
private def bbModelDecidable (R : BPCPInstance) (n : ℕ) : FOModelDecidable (bbModel R n)
  | .P, v => by
    simp only [bbModel, bbPred, Set.mem_ofPred_eq]
    cases v ⟨0, by decide⟩ with
    | none => exact isFalse id
    | some a =>
      cases v ⟨1, by decide⟩ with
      | none => exact isFalse id
      | some b => exact instDecidableBPCPDeriv R a.1 b.1
  | .lt, v => by
    simp only [bbModel, bbPred, Set.mem_ofPred_eq]
    cases v ⟨0, by decide⟩ with
    | none => exact isFalse id
    | some a =>
      cases v ⟨1, by decide⟩ with
      | none => exact isFalse id
      | some b => exact inferInstance
  | .eq, v => by
    simp only [bbModel, bbPred, Set.mem_ofPred_eq]
    exact inferInstance

private lemma bbPred_P_iff (R : BPCPInstance) (n : ℕ)
    (x y : Option { w : List Bool // w.length ≤ n }) :
    vec2 rfl x y ∈ (bbModel R n).evalPred .P ↔
      ∃ a b, x = some a ∧ y = some b ∧ BPCPDeriv R a.1 b.1 := by
  change vec2 rfl x y ∈ bbPred R n .P ↔ _
  unfold bbPred
  simp only [Set.mem_ofPred_eq]
  have h0 : vec2 rfl x y ⟨0, by omega⟩ = x := vec2_zero rfl x y
  have h1 : vec2 rfl x y ⟨1, by omega⟩ = y := vec2_one rfl x y
  rw [h0, h1]
  cases x <;> cases y <;> simp

private lemma bbPred_lt_iff (R : BPCPInstance) (n : ℕ)
    (x y : Option { w : List Bool // w.length ≤ n }) :
    vec2 rfl x y ∈ (bbModel R n).evalPred .lt ↔
      ∃ a b, x = some a ∧ y = some b ∧
        a.1.length < b.1.length ∧ b.1.drop (b.1.length - a.1.length) = a.1 := by
  change vec2 rfl x y ∈ bbPred R n .lt ↔ _
  unfold bbPred
  simp only [Set.mem_ofPred_eq]
  have h0 : vec2 rfl x y ⟨0, by omega⟩ = x := vec2_zero rfl x y
  have h1 : vec2 rfl x y ⟨1, by omega⟩ = y := vec2_one rfl x y
  rw [h0, h1]
  cases x <;> cases y <;> simp

private lemma bbPred_eq_iff (R : BPCPInstance) (n : ℕ)
    (x y : Option { w : List Bool // w.length ≤ n }) :
    vec2 rfl x y ∈ (bbModel R n).evalPred .eq ↔ x = y := by
  change vec2 rfl x y ∈ bbPred R n .eq ↔ _
  unfold bbPred
  simp only [Set.mem_ofPred_eq]
  have h0 : vec2 rfl x y ⟨0, by omega⟩ = x := vec2_zero rfl x y
  have h1 : vec2 rfl x y ⟨1, by omega⟩ = y := vec2_one rfl x y
  rw [h0, h1]

private lemma bb_strictSuffix_iff {a b : List Bool} :
    (a.length < b.length ∧ b.drop (b.length - a.length) = a) ↔
      (a ≠ b ∧ ∃ w : List Bool, w ++ a = b) := by
  constructor
  · rintro ⟨hlt, hdrop⟩
    refine ⟨fun h => by rw [h] at hlt; omega, b.take (b.length - a.length), ?_⟩
    conv_rhs => rw [← List.take_append_drop (b.length - a.length) b]
    rw [hdrop]
  · rintro ⟨hne, w, rfl⟩
    have hw : w ≠ [] := by
      rintro rfl
      exact hne rfl
    have hwpos : 0 < w.length := List.length_pos_of_ne_nil hw
    have hlt : a.length < (w ++ a).length := by simp; omega
    refine ⟨hlt, ?_⟩
    have hsub : (w ++ a).length - a.length = w.length := by simp
    rw [hsub, List.drop_left]

private lemma evalStrAppend_bb_some (n : ℕ) (R : BPCPInstance) (s : List Bool)
    (u : { w : List Bool // w.length ≤ n }) (hsu : (s ++ u.1).length ≤ n) :
    evalStrAppend (bbModel R n) s (some u) = some ⟨s ++ u.1, hsu⟩ := by
  induction s with
  | nil => rfl
  | cons b s ih =>
    have hsu' : (s ++ u.1).length ≤ n := by
      simp only [List.length_cons, List.length_append] at hsu ⊢
      omega
    have hlt : s.length + u.1.length < n := by
      simp only [List.length_cons, List.length_append] at hsu ⊢
      omega
    cases b <;>
      · rw [evalStrAppend, ih hsu']
        simp [bbModel, bbFunc, hlt]

/-- Every solvable BPCP instance `R` yields a finite decidable model satisfying `bpcpEncode R`
with interpreted equality. -/
theorem sigBPCP_encode_sound (R : BPCPInstance) :
    BPCP R → FSATEQ sigBPCP .eq rfl (bpcpEncode R) := by
  rintro ⟨s₀, hs₀⟩
  let n : ℕ := s₀.length
  let M : FOModel sigBPCP (Option { w : List Bool // w.length ≤ n }) := bbModel R n
  let hfin : ListFinite (Option { w : List Bool // w.length ≤ n }) :=
    (listFiniteBoundedStr n).option
  let hdec : FOModelDecidable M := bbModelDecidable R n
  let ρ : ℕ → Option { w : List Bool // w.length ≤ n } := fun _ => none
  have heq : ∀ x y : Option { w : List Bool // w.length ≤ n },
      vec2 rfl x y ∈ M.evalPred .eq ↔ x = y :=
    bbPred_eq_iff R n
  refine ⟨Option { w : List Bool // w.length ≤ n }, M, hfin, hdec, ρ, heq, ?_⟩
  simp only [bpcpEncode, FOForm.sat_conj]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- `bpcpFormP`
    simp only [bpcpFormP, FOForm.sat_all, FOForm.sat_imp, FOForm.sat_conj, FOForm.sat_neg,
      eval_vec2, heq, eval_starTerm]
    intro x y hPxy
    rcases (bbPred_P_iff R n x y).mp hPxy with ⟨a, b, rfl, rfl, _⟩
    simp [M, bbModel, bbFunc]
  · -- `bpcpFormLt`
    simp only [bpcpFormLt, FOForm.sat_conj, FOForm.sat_all, FOForm.sat_neg, FOForm.sat_imp,
      eval_vec2]
    refine ⟨?_, ?_⟩
    · intro x hxx
      rcases (bbPred_lt_iff R n x x).mp hxx with ⟨a, b, rfl, hxb, hlt, _⟩
      cases hxb
      omega
    · intro x y z hxy hyz
      rcases (bbPred_lt_iff R n x y).mp hxy with ⟨a, b, rfl, rfl, hlt_ab, hdrop_ab⟩
      rcases (bbPred_lt_iff R n (some b) z).mp hyz with ⟨b', c, hb, rfl, hlt_bc, hdrop_bc⟩
      cases hb
      have h1 := bb_strictSuffix_iff.mp ⟨hlt_ab, hdrop_ab⟩
      have h2 := bb_strictSuffix_iff.mp ⟨hlt_bc, hdrop_bc⟩
      rcases h1 with ⟨_, w₁, hw₁⟩
      rcases h2 with ⟨_, w₂, hw₂⟩
      have hlt_ac : a.1.length < c.1.length := Nat.lt_trans hlt_ab hlt_bc
      refine (bbPred_lt_iff R n (some a) (some c)).mpr ⟨a, c, rfl, rfl, ?_⟩
      refine bb_strictSuffix_iff.mpr ⟨fun h => by rw [h] at hlt_ac; omega, w₂ ++ w₁, ?_⟩
      rw [List.append_assoc, hw₁, hw₂]
  · -- `bpcpFormF`
    simp only [bpcpFormF, FOForm.sat_conj, FOForm.sat_all, FOForm.sat_imp, FOForm.sat_neg,
      eval_vec2, heq, eval_vec1_func, FOTerm.eval_var, eval_starTerm, eval_eTerm,
      deBruijnExt_zero, deBruijnExt_succ]
    refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨?_, ⟨?_, ?_⟩⟩⟩
    · simp [M, bbModel, bbFunc]
    · simp [M, bbModel, bbFunc]
    · intro x
      cases x with
      | none => simp [M, bbModel, bbFunc]
      | some a =>
        simp only [M, bbModel, bbFunc, vec1_apply]
        by_cases ha : a.1.length < n
        · simp [ha]
        · simp [ha]
    · intro x
      cases x with
      | none => simp [M, bbModel, bbFunc]
      | some a =>
        simp only [M, bbModel, bbFunc, vec1_apply]
        by_cases ha : a.1.length < n
        · simp [ha]
        · simp [ha]
    · intro x y hx hxy
      cases x with
      | none => simp [M, bbModel, bbFunc] at hx
      | some a =>
        simp only [M, bbModel, bbFunc, vec1_apply] at hx hxy
        by_cases ha : a.1.length < n
        · simp only [ha, ↓reduceDIte] at hxy
          cases y with
          | none => simp at hxy
          | some b =>
            dsimp only at hxy
            by_cases hb : b.1.length < n
            · simp only [hb, ↓reduceDIte, Option.some.injEq, Subtype.mk.injEq,
                List.cons.injEq, true_and] at hxy
              exact congrArg some (Subtype.ext hxy)
            · simp [hb] at hxy
        · simp [ha] at hx
    · intro x y hx hxy
      cases x with
      | none => simp [M, bbModel, bbFunc] at hx
      | some a =>
        simp only [M, bbModel, bbFunc, vec1_apply] at hx hxy
        by_cases ha : a.1.length < n
        · simp only [ha, ↓reduceDIte] at hxy
          cases y with
          | none => simp at hxy
          | some b =>
            dsimp only at hxy
            by_cases hb : b.1.length < n
            · simp only [hb, ↓reduceDIte, Option.some.injEq, Subtype.mk.injEq,
                List.cons.injEq, true_and] at hxy
              exact congrArg some (Subtype.ext hxy)
            · simp [hb] at hxy
        · simp [ha] at hx
    · intro x y hxy
      cases x with
      | none =>
        simp only [M, bbModel, bbFunc, vec1_apply] at hxy ⊢
        exact ⟨trivial, hxy.symm⟩
      | some a =>
        cases y with
        | none =>
          simp only [M, bbModel, bbFunc, vec1_apply] at hxy ⊢
          exact ⟨hxy, trivial⟩
        | some b =>
          simp only [M, bbModel, bbFunc, vec1_apply] at hxy ⊢
          by_cases ha : a.1.length < n <;> by_cases hb : b.1.length < n
          · simp [ha, hb] at hxy
          · simp [ha, hb] at hxy
          · simp [ha, hb] at hxy
          · simp [ha, hb]
  · -- `bpcpFormDeriv R`
    rw [sat_bpcpFormDeriv_iff M heq ρ R]
    intro x y hPxy
    rcases (bbPred_P_iff R n x y).mp hPxy with ⟨⟨sa, hsa⟩, ⟨sb, hsb⟩, rfl, rfl, hderiv⟩
    clear hPxy
    dsimp only at hderiv
    induction hderiv with
    | @base s t hmem =>
      refine ⟨(s, t), hmem, Or.inl ⟨?_, ?_⟩⟩
      · have hlen : (s ++ []).length ≤ n := by simpa using hsa
        simpa [M, bbModel, bbFunc] using
          (evalStrAppend_bb_some n R s ⟨[], Nat.zero_le n⟩ hlen).symm
      · have hlen : (t ++ []).length ≤ n := by simpa using hsb
        simpa [M, bbModel, bbFunc] using
          (evalStrAppend_bb_some n R t ⟨[], Nat.zero_le n⟩ hlen).symm
    | @step s t u v hmem huv ih =>
      by_cases hs : s = []
      · by_cases ht : t = []
        · subst hs; subst ht
          simpa using ih hsa hsb
        · have hu : u.length ≤ n := by simp at hsa; omega
          have hv : v.length ≤ n := by simp at hsb; omega
          refine ⟨(s, t), hmem, Or.inr ⟨some ⟨u, hu⟩, some ⟨v, hv⟩, ?_, ?_, ?_, ?_⟩⟩
          · exact (bbPred_P_iff R n _ _).mpr ⟨⟨u, hu⟩, ⟨v, hv⟩, rfl, rfl, huv⟩
          · exact (evalStrAppend_bb_some n R s ⟨u, hu⟩ hsa).symm
          · exact (evalStrAppend_bb_some n R t ⟨v, hv⟩ hsb).symm
          · right; left
            refine ⟨?_, ?_⟩
            · refine (bbPred_lt_iff R n _ _).mpr ⟨⟨v, hv⟩, ⟨t ++ v, hsb⟩, rfl, rfl, ?_⟩
              refine bb_strictSuffix_iff.mpr ⟨fun h => ht ?_, t, rfl⟩
              have h1 : t ++ v = [] ++ v := by simpa using h
              exact List.append_cancel_right h1
            · subst hs; rfl
      · have hu : u.length ≤ n := by simp at hsa; omega
        have hv : v.length ≤ n := by simp at hsb; omega
        refine ⟨(s, t), hmem, Or.inr ⟨some ⟨u, hu⟩, some ⟨v, hv⟩, ?_, ?_, ?_, ?_⟩⟩
        · exact (bbPred_P_iff R n _ _).mpr ⟨⟨u, hu⟩, ⟨v, hv⟩, rfl, rfl, huv⟩
        · exact (evalStrAppend_bb_some n R s ⟨u, hu⟩ hsa).symm
        · exact (evalStrAppend_bb_some n R t ⟨v, hv⟩ hsb).symm
        · by_cases ht : t = []
          · left
            refine ⟨?_, ?_⟩
            · refine (bbPred_lt_iff R n _ _).mpr ⟨⟨u, hu⟩, ⟨s ++ u, hsa⟩, rfl, rfl, ?_⟩
              refine bb_strictSuffix_iff.mpr ⟨fun h => hs ?_, s, rfl⟩
              have h1 : s ++ u = [] ++ u := by simpa using h
              exact List.append_cancel_right h1
            · subst ht; rfl
          · right; right
            refine ⟨?_, ?_⟩
            · refine (bbPred_lt_iff R n _ _).mpr ⟨⟨u, hu⟩, ⟨s ++ u, hsa⟩, rfl, rfl, ?_⟩
              refine bb_strictSuffix_iff.mpr ⟨fun h => hs ?_, s, rfl⟩
              have h1 : s ++ u = [] ++ u := by simpa using h
              exact List.append_cancel_right h1
            · refine (bbPred_lt_iff R n _ _).mpr ⟨⟨v, hv⟩, ⟨t ++ v, hsb⟩, rfl, rfl, ?_⟩
              refine bb_strictSuffix_iff.mpr ⟨fun h => ht ?_, t, rfl⟩
              have h1 : t ++ v = [] ++ v := by simpa using h
              exact List.append_cancel_right h1
  · -- `∃ x, P x x`
    simp only [FOForm.sat_ex, eval_vec2]
    refine ⟨some ⟨s₀, Nat.le_refl s₀.length⟩, ?_⟩
    exact (bbPred_P_iff R n _ _).mpr ⟨⟨s₀, Nat.le_refl s₀.length⟩, ⟨s₀, Nat.le_refl s₀.length⟩,
      rfl, rfl, hs₀⟩

/-! ### Completeness: Lemma 3.3 (`sigBPCP_encode_complete`) and Theorem 3.1 -/

private lemma evalStr_inj_of_ne_star {D : Type} (M : FOModel sigBPCP D)
    (hfT_star : M.evalFunc .fTrue (vec1 rfl (M.evalFunc .star Fin.elim0)) =
      M.evalFunc .star Fin.elim0)
    (hfF_star : M.evalFunc .fFalse (vec1 rfl (M.evalFunc .star Fin.elim0)) =
      M.evalFunc .star Fin.elim0)
    (hfT_e : ∀ x : D, M.evalFunc .fTrue (vec1 rfl x) ≠ M.evalFunc .e Fin.elim0)
    (hfF_e : ∀ x : D, M.evalFunc .fFalse (vec1 rfl x) ≠ M.evalFunc .e Fin.elim0)
    (hfT_inj : ∀ x y : D,
      M.evalFunc .fTrue (vec1 rfl x) ≠ M.evalFunc .star Fin.elim0 →
      M.evalFunc .fTrue (vec1 rfl x) = M.evalFunc .fTrue (vec1 rfl y) → x = y)
    (hfF_inj : ∀ x y : D,
      M.evalFunc .fFalse (vec1 rfl x) ≠ M.evalFunc .star Fin.elim0 →
      M.evalFunc .fFalse (vec1 rfl x) = M.evalFunc .fFalse (vec1 rfl y) → x = y)
    (hfTF_disj : ∀ x y : D,
      M.evalFunc .fTrue (vec1 rfl x) = M.evalFunc .fFalse (vec1 rfl y) →
      M.evalFunc .fTrue (vec1 rfl x) = M.evalFunc .star Fin.elim0 ∧
      M.evalFunc .fFalse (vec1 rfl y) = M.evalFunc .star Fin.elim0) :
    ∀ s t : List Bool,
      evalStrAppend M s (M.evalFunc .e Fin.elim0) ≠ M.evalFunc .star Fin.elim0 →
      evalStrAppend M s (M.evalFunc .e Fin.elim0) =
        evalStrAppend M t (M.evalFunc .e Fin.elim0) → s = t
  | [], [], _, _ => rfl
  | [], true :: _, _, he => False.elim ((hfT_e _) he.symm)
  | [], false :: _, _, he => False.elim ((hfF_e _) he.symm)
  | true :: _, [], _, he => False.elim ((hfT_e _) he)
  | false :: _, [], _, he => False.elim ((hfF_e _) he)
  | true :: s', true :: t', hne, he => by
    simp only [evalStrAppend] at hne he
    have heq' := hfT_inj _ _ hne he
    have hne' : evalStrAppend M s' (M.evalFunc .e Fin.elim0) ≠ M.evalFunc .star Fin.elim0 := by
      intro hstar
      apply hne
      rw [hstar, hfT_star]
    exact congrArg (true :: ·) (evalStr_inj_of_ne_star M hfT_star hfF_star hfT_e hfF_e
      hfT_inj hfF_inj hfTF_disj s' t' hne' heq')
  | false :: s', false :: t', hne, he => by
    simp only [evalStrAppend] at hne he
    have heq' := hfF_inj _ _ hne he
    have hne' : evalStrAppend M s' (M.evalFunc .e Fin.elim0) ≠ M.evalFunc .star Fin.elim0 := by
      intro hstar
      apply hne
      rw [hstar, hfF_star]
    exact congrArg (false :: ·) (evalStr_inj_of_ne_star M hfT_star hfF_star hfT_e hfF_e
      hfT_inj hfF_inj hfTF_disj s' t' hne' heq')
  | true :: _, false :: _, hne, he => by
    simp only [evalStrAppend] at hne he
    exact False.elim (hne (hfTF_disj _ _ he).1)
  | false :: _, true :: _, hne, he => by
    simp only [evalStrAppend] at hne he
    exact False.elim (hne (hfTF_disj _ _ he.symm).2)

/-- Any finite model satisfying `bpcpEncode R` with interpreted equality yields a solution to
`R`. -/
theorem sigBPCP_encode_complete (R : BPCPInstance) :
    FSATEQ sigBPCP .eq rfl (bpcpEncode R) → BPCP R := by
  rintro ⟨D, M, hfin, _, ρ, heq, hsat⟩
  simp only [bpcpEncode, FOForm.sat_conj] at hsat
  rcases hsat with ⟨hP, hLt, hF, hDeriv, hMatch⟩
  simp only [bpcpFormP, FOForm.sat_all, FOForm.sat_imp, FOForm.sat_conj, FOForm.sat_neg,
    eval_vec2, heq, FOTerm.eval_var, eval_starTerm, deBruijnExt_zero, deBruijnExt_succ] at hP
  simp only [bpcpFormLt, FOForm.sat_conj, FOForm.sat_all, FOForm.sat_neg, FOForm.sat_imp,
    eval_vec2, FOTerm.eval_var, deBruijnExt_zero, deBruijnExt_succ] at hLt
  rcases hLt with ⟨hLt_irr, hLt_trans⟩
  simp only [bpcpFormF, FOForm.sat_conj, FOForm.sat_all, FOForm.sat_imp, FOForm.sat_neg,
    eval_vec2, heq, eval_vec1_func, FOTerm.eval_var, eval_starTerm, eval_eTerm,
    deBruijnExt_zero, deBruijnExt_succ] at hF
  rcases hF with ⟨⟨⟨hfT_star, hfF_star⟩, ⟨hfT_e, hfF_e⟩⟩, ⟨hfT_inj, ⟨hfF_inj, hfTF_disj⟩⟩⟩
  rw [sat_bpcpFormDeriv_iff M heq ρ R] at hDeriv
  simp only [FOForm.sat_ex, eval_vec2, FOTerm.eval_var, deBruijnExt_zero] at hMatch
  let pairLt : D × D → D × D → Prop := fun p q =>
    (vec2 rfl p.1 q.1 ∈ M.evalPred .lt ∧ p.2 = q.2) ∨
    (vec2 rfl p.2 q.2 ∈ M.evalPred .lt ∧ p.1 = q.1) ∨
    (vec2 rfl p.1 q.1 ∈ M.evalPred .lt ∧ vec2 rfl p.2 q.2 ∈ M.evalPred .lt)
  have hirr : ∀ p : D × D, ¬ pairLt p p := by
    rintro ⟨x, y⟩ (⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩)
    · exact hLt_irr x h
    · exact hLt_irr y h
    · exact hLt_irr x h
  have htrans : ∀ a b c : D × D, pairLt a b → pairLt b c → pairLt a c := by
    rintro ⟨a₁, a₂⟩ ⟨b₁, b₂⟩ ⟨c₁, c₂⟩ hab hbc
    rcases hab with ⟨h1, rfl⟩ | ⟨h2, rfl⟩ | ⟨h1, h2⟩ <;>
      rcases hbc with ⟨h3, rfl⟩ | ⟨h4, rfl⟩ | ⟨h3, h4⟩
    · exact Or.inl ⟨hLt_trans a₁ b₁ c₁ h1 h3, rfl⟩
    · exact Or.inr (Or.inr ⟨h1, h4⟩)
    · exact Or.inr (Or.inr ⟨hLt_trans a₁ b₁ c₁ h1 h3, h4⟩)
    · exact Or.inr (Or.inr ⟨h3, h2⟩)
    · exact Or.inr (Or.inl ⟨hLt_trans a₂ b₂ c₂ h2 h4, rfl⟩)
    · exact Or.inr (Or.inr ⟨h3, hLt_trans a₂ b₂ c₂ h2 h4⟩)
    · exact Or.inr (Or.inr ⟨hLt_trans a₁ b₁ c₁ h1 h3, h2⟩)
    · exact Or.inr (Or.inr ⟨h1, hLt_trans a₂ b₂ c₂ h2 h4⟩)
    · exact Or.inr (Or.inr ⟨hLt_trans a₁ b₁ c₁ h1 h3, hLt_trans a₂ b₂ c₂ h2 h4⟩)
  have hwf : WellFounded pairLt :=
    wf_strict_order_finite (hfin.prod hfin).toWeak hirr htrans
  have hrec : ∀ p : D × D, vec2 rfl p.1 p.2 ∈ M.evalPred .P →
      ∃ s t : List Bool,
        p.1 = evalStrAppend M s (M.evalFunc .e Fin.elim0) ∧
        p.2 = evalStrAppend M t (M.evalFunc .e Fin.elim0) ∧
        BPCPDeriv R s t := by
    intro p
    induction p using hwf.induction with
    | h q ih =>
      rcases q with ⟨x, y⟩
      intro hPxy
      obtain ⟨⟨s, t⟩, hmem, (⟨hx, hy⟩ | ⟨u, v, hPuv, rfl, rfl, hlt⟩)⟩ := hDeriv x y hPxy
      · exact ⟨s, t, hx, hy, .base hmem⟩
      · obtain ⟨s', t', rfl, rfl, huv⟩ := ih (u, v) hlt hPuv
        refine ⟨s ++ s', t ++ t', ?_, ?_, .step hmem huv⟩
        · exact (evalStrAppend_append M s s' (M.evalFunc .e Fin.elim0)).symm
        · exact (evalStrAppend_append M t t' (M.evalFunc .e Fin.elim0)).symm
  obtain ⟨x, hPxx⟩ := hMatch
  have hxne : x ≠ M.evalFunc .star Fin.elim0 := (hP x x hPxx).1
  obtain ⟨s, t, hxs, hxt, hderiv⟩ := hrec (x, x) hPxx
  have hst : s = t :=
    evalStr_inj_of_ne_star M hfT_star hfF_star hfT_e hfF_e hfT_inj hfF_inj hfTF_disj s t
      (hxs ▸ hxne) (hxs.symm.trans hxt)
  subst hst
  exact ⟨s, hderiv⟩

/-- Synthetic many-one reduction from `BPCP` to `FSATEQ` over the custom signature `sigBPCP`. -/
def bpcp_reduces_fsateq : ManyOneRed BPCP (FSATEQ sigBPCP .eq rfl) where
  toFun := bpcpEncode
  spec R := ⟨sigBPCP_encode_sound R, sigBPCP_encode_complete R⟩

/-! ### Bridge to `PostCorrespondence.Instance.HasFiniteSolution` -/

open PaperLib

private lemma bpcpDeriv_of_tileSeq (I : PostCorrespondence.Instance Bool) :
    ∀ seq : List (PostCorrespondence.Tile Bool), seq ≠ [] → (∀ t ∈ seq, t ∈ I.tiles) →
      BPCPDeriv (I.tiles.map fun t => (t.top, t.bot))
        (seq.flatMap PostCorrespondence.Tile.top)
        (seq.flatMap PostCorrespondence.Tile.bot)
  | [], hne, _ => absurd rfl hne
  | [t], _, hmem => by
    have ht : (t.top, t.bot) ∈ I.tiles.map fun t => (t.top, t.bot) :=
      List.mem_map.mpr ⟨t, hmem t (by simp), rfl⟩
    simpa using BPCPDeriv.base ht
  | t₁ :: t₂ :: rest, _, hmem => by
    have ht : (t₁.top, t₁.bot) ∈ I.tiles.map fun t => (t.top, t.bot) :=
      List.mem_map.mpr ⟨t₁, hmem t₁ (by simp), rfl⟩
    have hih := bpcpDeriv_of_tileSeq I (t₂ :: rest) (List.cons_ne_nil _ _)
      (fun t ht' => hmem t (List.mem_cons_of_mem _ ht'))
    simpa [List.flatMap_cons] using BPCPDeriv.step ht hih

private lemma tileSeq_of_bpcpDeriv (I : PostCorrespondence.Instance Bool) {u v : List Bool}
    (h : BPCPDeriv (I.tiles.map fun t => (t.top, t.bot)) u v) :
    ∃ seq : List (PostCorrespondence.Tile Bool),
      seq ≠ [] ∧ (∀ t ∈ seq, t ∈ I.tiles) ∧
      seq.flatMap PostCorrespondence.Tile.top = u ∧
      seq.flatMap PostCorrespondence.Tile.bot = v := by
  induction h with
  | @base a b hab =>
    obtain ⟨t, htI, hteq⟩ := List.mem_map.mp hab
    have ha : t.top = a := congrArg Prod.fst hteq
    have hb : t.bot = b := congrArg Prod.snd hteq
    refine ⟨[t], List.cons_ne_nil _ _, fun t' ht' => ?_, ?_, ?_⟩
    · simp only [List.mem_singleton] at ht'; subst ht'; exact htI
    · simp [ha]
    · simp [hb]
  | @step a b u' v' hab _ ih =>
    obtain ⟨t, htI, hteq⟩ := List.mem_map.mp hab
    have ha : t.top = a := congrArg Prod.fst hteq
    have hb : t.bot = b := congrArg Prod.snd hteq
    obtain ⟨seq, _, hmem, hu', hv'⟩ := ih
    refine ⟨t :: seq, List.cons_ne_nil _ _, fun t' ht' => ?_, ?_, ?_⟩
    · rcases List.mem_cons.mp ht' with rfl | hmem'
      · exact htI
      · exact hmem t' hmem'
    · simp [List.flatMap_cons, ha, hu']
    · simp [List.flatMap_cons, hb, hv']

/-- Equivalence between canonical `PostCorrespondence.Instance.HasFiniteSolution` over `Bool`
and `BPCP` on the underlying tile pairs. -/
theorem postCorrespondence_hasFiniteSolution_iff_bpcp
    (I : PostCorrespondence.Instance Bool) :
    I.HasFiniteSolution ↔ BPCP (I.tiles.map fun t => (t.top, t.bot)) := by
  unfold PostCorrespondence.Instance.HasFiniteSolution
  constructor
  · rintro ⟨seq, hne, hmem, heq⟩
    refine ⟨seq.flatMap PostCorrespondence.Tile.top, ?_⟩
    have hderiv := bpcpDeriv_of_tileSeq I seq hne hmem
    rwa [← heq] at hderiv
  · rintro ⟨s, hs⟩
    obtain ⟨seq, hne, hmem, htop, hbot⟩ := tileSeq_of_bpcpDeriv I hs
    exact ⟨seq, hne, hmem, htop.trans hbot.symm⟩

end Papers.arxiv_2104_14445
