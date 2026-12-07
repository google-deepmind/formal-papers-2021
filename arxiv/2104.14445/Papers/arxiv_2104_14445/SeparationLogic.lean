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
import all «Papers».arxiv_2104_14445.Defs
import all «Papers».arxiv_2104_14445.FirstOrder
import all «Papers».arxiv_2104_14445.DiscreteModels

/-!
# Undecidability of Separation Logic (Section 7)

This module formalizes Section 7 of Kirst and Larchey-Wendling (`arXiv:2104.14445v5`):

1. Syntax and semantics of binary-cell separation logic (`SLForm`, `SLForm.Sat`, `SLSAT`) and
   its minimal pointer fragment (`MSLForm`, `MSLForm.Sat`, `MSLSAT`), together with the standard
   disjoint-heap separating conjunction variant (`SLForm.SatDisj`, `SLSATDisj`) and constructive
   data-type witnesses (`dataTypeSLForm`, `dataTypeMSLForm`) (Definition 7.1).
2. Translation `encodeBinaryToMSL` from first-order formulas over `binarySig` into `MSLForm`.
3. Forward semantic preservation (`sl_reduction_forwards`, Lemma 7.2) and backward semantic
   preservation (`sl_reduction_backwards`, Lemma 7.3).
4. Synthetic many-one reductions (`Theorem 7.4`):
   - `fsat'_reduces_fsat'c`: `FSAT'(S) ⪯ FSAT'_c(S)`
   - `fsat'c_binary_reduces_mslsat`: `FSAT'_c(binarySig) ⪯ MSLSAT`
   - `mslsat_reduces_slsat`: `MSLSAT ⪯ SLSAT` (and `mslsat_reduces_slsatDisj`: `MSLSAT ⪯ SLSATDisj`)

## Main declarations

- `Papers.arxiv_2104_14445.SLVal`, `SLStack`, `SLHeap`, `SLForm`, `MSLForm`
- `Papers.arxiv_2104_14445.typeEnumSLForm`, `dataTypeSLForm`, `typeEnumMSLForm`, `dataTypeMSLForm`
- `Papers.arxiv_2104_14445.evalSLTerm`, `heapEquiv`, `heapDisj`, `heapFunctional`
- `Papers.arxiv_2104_14445.SLForm.Sat`, `SLForm.SatDisj`, `MSLForm.Sat`
- `Papers.arxiv_2104_14445.SLSAT`, `SLSATDisj`, `MSLSAT`
- `Papers.arxiv_2104_14445.encodeBinaryToMSL`
- `Papers.arxiv_2104_14445.slForwardHeap`, `slForwardStack`, `sl_reduction_forwards`
- `Papers.arxiv_2104_14445.SLBackDomain`, `slBackModel`, `slBackEnv`, `sl_reduction_backwards`
- `Papers.arxiv_2104_14445.fsat'_reduces_fsat'c`, `fsat'c_binary_reduces_mslsat`
- `Papers.arxiv_2104_14445.mslToSL`, `mslsat_reduces_slsat`, `mslsat_reduces_slsatDisj`
-/

public section

namespace Papers.arxiv_2104_14445

universe u v w

/-! ### Syntax and Semantics of Separation Logic -/

/-- Values in the separation logic memory model, representing possibly invalid addresses. -/
abbrev SLVal : Type := Option ℕ

/-- Stacks mapping de Bruijn variable indices to separation logic values. -/
abbrev SLStack : Type := ℕ → SLVal

/-- Finite heaps represented as association lists mapping valid addresses to value pairs. -/
abbrev SLHeap : Type := List (ℕ × (SLVal × SLVal))

/-- Formulas of separation logic with binary heap cells, separating conjunction, magic wand,
equality, and first-order connectives and quantifiers. -/
inductive SLForm : Type
  | mapsto (t t₁ t₂ : Option ℕ)
  | emp
  | star (φ ψ : SLForm)
  | wand (φ ψ : SLForm)
  | eq (t₁ t₂ : Option ℕ)
  | bot
  | bin (op : BinOp) (φ ψ : SLForm)
  | quant (q : Quant) (φ : SLForm)
  deriving DecidableEq, Repr

/-- Minimal separation logic fragment containing only loose points-to assertions and first-order
connectives and quantifiers. -/
inductive MSLForm : Type
  | points (t t₁ t₂ : Option ℕ)
  | bot
  | bin (op : BinOp) (φ ψ : MSLForm)
  | quant (q : Quant) (φ : MSLForm)
  deriving DecidableEq, Repr

/-- Upper bound for `Option ℕ` values used in bounded formula enumeration. -/
private def optNatBound : Option ℕ → ℕ
  | none => 0
  | some n => n + 1

private lemma mem_optNatList_of_le {n : ℕ} {t : Option ℕ} (ht : optNatBound t ≤ n) :
    t ∈ none :: (List.range (n + 1)).map some := by
  cases t with
  | none => simp
  | some a =>
    simp only [optNatBound] at ht
    simp only [List.mem_cons, List.mem_map, List.mem_range, reduceCtorEq, false_or]
    exact ⟨a, by omega, rfl⟩

/-- Bounded cumulative list of `MSLForm` formulas up to level `n`. -/
private def mslFormBound : ℕ → List MSLForm
  | 0 => [.bot]
  | n + 1 =>
    let prev := mslFormBound n
    let opts : List (Option ℕ) := none :: (List.range (n + 1)).map some
    let pts := opts.flatMap fun t =>
      opts.flatMap fun t₁ =>
        opts.map fun t₂ => MSLForm.points t t₁ t₂
    let bins := [BinOp.imp, BinOp.conj, BinOp.disj].flatMap fun op =>
      prev.flatMap fun φ => prev.map fun ψ => MSLForm.bin op φ ψ
    let quants := [Quant.all, Quant.ex].flatMap fun q =>
      prev.map fun φ => MSLForm.quant q φ
    prev ++ pts ++ bins ++ quants

private lemma mslFormBound_mono {φ : MSLForm} {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂)
    (hmem : φ ∈ mslFormBound k₁) : φ ∈ mslFormBound k₂ := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  induction d with
  | zero => simpa using hmem
  | succ d ih =>
    rw [← Nat.add_assoc]
    simp only [mslFormBound, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (ih (Nat.le_add_right k₁ d))))

private lemma mslFormBound_complete (φ : MSLForm) : ∃ k : ℕ, φ ∈ mslFormBound k := by
  induction φ with
  | bot => exact ⟨0, by simp [mslFormBound]⟩
  | points t t₁ t₂ =>
    let m := max (optNatBound t) (max (optNatBound t₁) (optNatBound t₂))
    refine ⟨m + 1, ?_⟩
    simp only [mslFormBound, List.mem_append, List.mem_flatMap, List.mem_map]
    refine Or.inl (Or.inl (Or.inr ⟨t, mem_optNatList_of_le (le_max_left _ _),
      t₁, mem_optNatList_of_le (le_trans (le_max_left _ _) (le_max_right _ _)),
      t₂, mem_optNatList_of_le (le_trans (le_max_right _ _) (le_max_right _ _)), rfl⟩))
  | bin op φ ψ ihφ ihψ =>
    obtain ⟨k₁, hk₁⟩ := ihφ
    obtain ⟨k₂, hk₂⟩ := ihψ
    refine ⟨max k₁ k₂ + 1, ?_⟩
    simp only [mslFormBound, List.mem_append, List.mem_flatMap, List.mem_map]
    refine Or.inl (Or.inr ⟨op, ?_, φ, mslFormBound_mono (le_max_left _ _) hk₁,
      ψ, mslFormBound_mono (le_max_right _ _) hk₂, rfl⟩)
    cases op <;> simp
  | quant q φ ih =>
    obtain ⟨k, hk⟩ := ih
    refine ⟨k + 1, ?_⟩
    simp only [mslFormBound, List.mem_append, List.mem_flatMap, List.mem_map]
    refine Or.inr ⟨q, ?_, φ, hk, rfl⟩
    cases q <;> simp

/-- Constructive enumeration of `MSLForm`. -/
def typeEnumMSLForm : TypeEnum MSLForm where
  enum n :=
    let (k, i) := Nat.unpair n
    (mslFormBound k)[i]?
  complete φ := by
    obtain ⟨k, hk⟩ := mslFormBound_complete φ
    obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp hk
    refine ⟨Nat.pair k i, ?_⟩
    simp only [Nat.unpair_pair, List.getElem?_eq_getElem hi, heq]

/-- Constructive data-type witness for `MSLForm`. -/
def dataTypeMSLForm : DataType MSLForm where
  toTypeEnum := typeEnumMSLForm
  decEq := inferInstance

/-- Bounded cumulative list of `SLForm` formulas up to level `n`. -/
private def slFormBound : ℕ → List SLForm
  | 0 => [.bot, .emp]
  | n + 1 =>
    let prev := slFormBound n
    let opts : List (Option ℕ) := none :: (List.range (n + 1)).map some
    let mapstos := opts.flatMap fun t =>
      opts.flatMap fun t₁ =>
        opts.map fun t₂ => SLForm.mapsto t t₁ t₂
    let eqs := opts.flatMap fun t₁ => opts.map fun t₂ => SLForm.eq t₁ t₂
    let stars := prev.flatMap fun φ => prev.map fun ψ => SLForm.star φ ψ
    let wands := prev.flatMap fun φ => prev.map fun ψ => SLForm.wand φ ψ
    let bins := [BinOp.imp, BinOp.conj, BinOp.disj].flatMap fun op =>
      prev.flatMap fun φ => prev.map fun ψ => SLForm.bin op φ ψ
    let quants := [Quant.all, Quant.ex].flatMap fun q =>
      prev.map fun φ => SLForm.quant q φ
    prev ++ mapstos ++ eqs ++ stars ++ wands ++ bins ++ quants

private lemma slFormBound_mono {φ : SLForm} {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂)
    (hmem : φ ∈ slFormBound k₁) : φ ∈ slFormBound k₂ := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  induction d with
  | zero => simpa using hmem
  | succ d ih =>
    rw [← Nat.add_assoc]
    simp only [slFormBound, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (ih (Nat.le_add_right k₁ d)))))))

private lemma slFormBound_complete (φ : SLForm) : ∃ k : ℕ, φ ∈ slFormBound k := by
  induction φ with
  | bot => exact ⟨0, by simp [slFormBound]⟩
  | emp => exact ⟨0, by simp [slFormBound]⟩
  | mapsto t t₁ t₂ =>
    let m := max (optNatBound t) (max (optNatBound t₁) (optNatBound t₂))
    refine ⟨m + 1, ?_⟩
    simp only [slFormBound, List.mem_append, List.mem_flatMap, List.mem_map]
    refine Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨t,
      mem_optNatList_of_le (le_max_left _ _),
      t₁, mem_optNatList_of_le (le_trans (le_max_left _ _) (le_max_right _ _)),
      t₂, mem_optNatList_of_le (le_trans (le_max_right _ _) (le_max_right _ _)), rfl⟩)))))
  | eq t₁ t₂ =>
    let m := max (optNatBound t₁) (optNatBound t₂)
    refine ⟨m + 1, ?_⟩
    simp only [slFormBound, List.mem_append, List.mem_flatMap, List.mem_map]
    refine Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨t₁,
      mem_optNatList_of_le (le_max_left _ _),
      t₂, mem_optNatList_of_le (le_max_right _ _), rfl⟩))))
  | star φ ψ ihφ ihψ =>
    obtain ⟨k₁, hk₁⟩ := ihφ
    obtain ⟨k₂, hk₂⟩ := ihψ
    refine ⟨max k₁ k₂ + 1, ?_⟩
    simp only [slFormBound, List.mem_append, List.mem_flatMap, List.mem_map]
    exact Or.inl (Or.inl (Or.inl (Or.inr ⟨φ, slFormBound_mono (le_max_left _ _) hk₁,
      ψ, slFormBound_mono (le_max_right _ _) hk₂, rfl⟩)))
  | wand φ ψ ihφ ihψ =>
    obtain ⟨k₁, hk₁⟩ := ihφ
    obtain ⟨k₂, hk₂⟩ := ihψ
    refine ⟨max k₁ k₂ + 1, ?_⟩
    simp only [slFormBound, List.mem_append, List.mem_flatMap, List.mem_map]
    exact Or.inl (Or.inl (Or.inr ⟨φ, slFormBound_mono (le_max_left _ _) hk₁,
      ψ, slFormBound_mono (le_max_right _ _) hk₂, rfl⟩))
  | bin op φ ψ ihφ ihψ =>
    obtain ⟨k₁, hk₁⟩ := ihφ
    obtain ⟨k₂, hk₂⟩ := ihψ
    refine ⟨max k₁ k₂ + 1, ?_⟩
    simp only [slFormBound, List.mem_append, List.mem_flatMap, List.mem_map]
    refine Or.inl (Or.inr ⟨op, ?_, φ, slFormBound_mono (le_max_left _ _) hk₁,
      ψ, slFormBound_mono (le_max_right _ _) hk₂, rfl⟩)
    cases op <;> simp
  | quant q φ ih =>
    obtain ⟨k, hk⟩ := ih
    refine ⟨k + 1, ?_⟩
    simp only [slFormBound, List.mem_append, List.mem_flatMap, List.mem_map]
    refine Or.inr ⟨q, ?_, φ, hk, rfl⟩
    cases q <;> simp

/-- Constructive enumeration of `SLForm`. -/
def typeEnumSLForm : TypeEnum SLForm where
  enum n :=
    let (k, i) := Nat.unpair n
    (slFormBound k)[i]?
  complete φ := by
    obtain ⟨k, hk⟩ := slFormBound_complete φ
    obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp hk
    refine ⟨Nat.pair k i, ?_⟩
    simp only [Nat.unpair_pair, List.getElem?_eq_getElem hi, heq]

/-- Constructive data-type witness for `SLForm`. -/
def dataTypeSLForm : DataType SLForm where
  toTypeEnum := typeEnumSLForm
  decEq := inferInstance

/-- Evaluate a separation logic term `Option ℕ` under stack `s`. -/
def evalSLTerm (s : SLStack) : Option ℕ → SLVal
  | none => none
  | some x => s x

/-- Definitional equation for `evalSLTerm`. -/
theorem evalSLTerm_def :
    evalSLTerm = fun s t => match t with | none => none | some x => s x := by
  funext s t
  cases t <;> rfl

/-- Evaluation of `none` under any stack yields `none`. -/
@[simp]
theorem evalSLTerm_none (s : SLStack) : evalSLTerm s none = none := by rfl

/-- Evaluation of `some x` under stack `s` yields `s x`. -/
@[simp]
theorem evalSLTerm_some (s : SLStack) (x : ℕ) : evalSLTerm s (some x) = s x := by rfl

/-- Extensional heap equivalence: two heaps contain the same address-value entries. -/
def heapEquiv (h h' : SLHeap) : Prop :=
  ∀ a p, (a, p) ∈ h ↔ (a, p) ∈ h'

/-- Definitional equation for `heapEquiv`. -/
theorem heapEquiv_def :
    heapEquiv = fun h h' => ∀ a p, (a, p) ∈ h ↔ (a, p) ∈ h' := by rfl

/-- Extensional characterization of `heapEquiv`. -/
theorem heapEquiv_iff (h h' : SLHeap) :
    heapEquiv h h' ↔ ∀ a p, (a, p) ∈ h ↔ (a, p) ∈ h' := Iff.rfl

/-- Reflexivity of `heapEquiv`. -/
theorem heapEquiv_refl (h : SLHeap) : heapEquiv h h := fun _ _ => Iff.rfl

/-- Symmetry of `heapEquiv`. -/
theorem heapEquiv_symm {h h' : SLHeap} (heq : heapEquiv h h') : heapEquiv h' h :=
  fun a p => (heq a p).symm

/-- Transitivity of `heapEquiv`. -/
theorem heapEquiv_trans {h₁ h₂ h₃ : SLHeap} (h₁₂ : heapEquiv h₁ h₂) (h₂₃ : heapEquiv h₂ h₃) :
    heapEquiv h₁ h₃ :=
  fun a p => (h₁₂ a p).trans (h₂₃ a p)

/-- Heap disjointness: no address occurs in both `h` and `h'`. -/
def heapDisj (h h' : SLHeap) : Prop :=
  ¬ ∃ a p p', (a, p) ∈ h ∧ (a, p') ∈ h'

/-- Definitional equation for `heapDisj`. -/
theorem heapDisj_def :
    heapDisj = fun h h' => ¬ ∃ a p p', (a, p) ∈ h ∧ (a, p') ∈ h' := by rfl

/-- Characterization of `heapDisj`. -/
theorem heapDisj_iff (h h' : SLHeap) :
    heapDisj h h' ↔ ¬ ∃ a p p', (a, p) ∈ h ∧ (a, p') ∈ h' := Iff.rfl

/-- Functionality of a heap: every address maps to at most one value pair. -/
def heapFunctional (h : SLHeap) : Prop :=
  ∀ a p p', (a, p) ∈ h → (a, p') ∈ h → p = p'

/-- Definitional equation for `heapFunctional`. -/
theorem heapFunctional_def :
    heapFunctional = fun h => ∀ a p p', (a, p) ∈ h → (a, p') ∈ h → p = p' := by rfl

/-- Characterization of `heapFunctional`. -/
theorem heapFunctional_iff (h : SLHeap) :
    heapFunctional h ↔ ∀ a p p', (a, p) ∈ h → (a, p') ∈ h → p = p' := Iff.rfl

/-- Satisfaction relation `h ⊨_s φ` for full separation logic `SLForm`. -/
def SLForm.Sat : SLHeap → SLStack → SLForm → Prop
  | h, s, .mapsto t t₁ t₂ =>
    ∃ a : ℕ, evalSLTerm s t = some a ∧ h = [(a, (evalSLTerm s t₁, evalSLTerm s t₂))]
  | h, _, .emp => h = []
  | h, s, .star φ ψ =>
    ∃ h₁ h₂ : SLHeap, heapEquiv h (h₁ ++ h₂) ∧ φ.Sat h₁ s ∧ ψ.Sat h₂ s
  | h, s, .wand φ ψ =>
    ∀ h' : SLHeap, heapDisj h h' → φ.Sat h' s → ψ.Sat (h ++ h') s
  | _, s, .eq t₁ t₂ => evalSLTerm s t₁ = evalSLTerm s t₂
  | _, _, .bot => False
  | h, s, .bin op φ ψ => op.eval (φ.Sat h s) (ψ.Sat h s)
  | h, s, .quant q φ => q.eval (fun v : SLVal => φ.Sat h (deBruijnExt v s))

/-- Satisfaction characterization for `SLForm.mapsto`. -/
@[simp]
theorem SLForm.sat_mapsto (h : SLHeap) (s : SLStack) (t t₁ t₂ : Option ℕ) :
    (SLForm.mapsto t t₁ t₂).Sat h s ↔
      ∃ a : ℕ, evalSLTerm s t = some a ∧ h = [(a, (evalSLTerm s t₁, evalSLTerm s t₂))] :=
  Iff.rfl

/-- Satisfaction characterization for `SLForm.emp`. -/
@[simp]
theorem SLForm.sat_emp (h : SLHeap) (s : SLStack) :
    SLForm.emp.Sat h s ↔ h = [] := Iff.rfl

/-- Satisfaction characterization for `SLForm.star`. -/
@[simp]
theorem SLForm.sat_star (h : SLHeap) (s : SLStack) (φ ψ : SLForm) :
    (SLForm.star φ ψ).Sat h s ↔
      ∃ h₁ h₂ : SLHeap, heapEquiv h (h₁ ++ h₂) ∧ φ.Sat h₁ s ∧ ψ.Sat h₂ s := Iff.rfl

/-- Satisfaction characterization for `SLForm.wand`. -/
@[simp]
theorem SLForm.sat_wand (h : SLHeap) (s : SLStack) (φ ψ : SLForm) :
    (SLForm.wand φ ψ).Sat h s ↔
      ∀ h' : SLHeap, heapDisj h h' → φ.Sat h' s → ψ.Sat (h ++ h') s := Iff.rfl

/-- Satisfaction characterization for `SLForm.eq`. -/
@[simp]
theorem SLForm.sat_eq (h : SLHeap) (s : SLStack) (t₁ t₂ : Option ℕ) :
    (SLForm.eq t₁ t₂).Sat h s ↔ evalSLTerm s t₁ = evalSLTerm s t₂ := Iff.rfl

/-- Satisfaction characterization for `SLForm.bot`. -/
@[simp]
theorem SLForm.sat_bot (h : SLHeap) (s : SLStack) :
    SLForm.bot.Sat h s ↔ False := Iff.rfl

/-- Satisfaction characterization for `SLForm.bin`. -/
@[simp]
theorem SLForm.sat_bin (h : SLHeap) (s : SLStack) (op : BinOp) (φ ψ : SLForm) :
    (SLForm.bin op φ ψ).Sat h s ↔ op.eval (φ.Sat h s) (ψ.Sat h s) := Iff.rfl

/-- Satisfaction characterization for `SLForm.quant`. -/
@[simp]
theorem SLForm.sat_quant (h : SLHeap) (s : SLStack) (q : Quant) (φ : SLForm) :
    (SLForm.quant q φ).Sat h s ↔ q.eval (fun v : SLVal => φ.Sat h (deBruijnExt v s)) :=
  Iff.rfl

/-- Alternative satisfaction relation for `SLForm` requiring explicit disjointness `heapDisj h₁ h₂`
in separating conjunction. -/
def SLForm.SatDisj : SLHeap → SLStack → SLForm → Prop
  | h, s, .mapsto t t₁ t₂ =>
    ∃ a : ℕ, evalSLTerm s t = some a ∧ h = [(a, (evalSLTerm s t₁, evalSLTerm s t₂))]
  | h, _, .emp => h = []
  | h, s, .star φ ψ =>
    ∃ h₁ h₂ : SLHeap, heapEquiv h (h₁ ++ h₂) ∧ heapDisj h₁ h₂ ∧ φ.SatDisj h₁ s ∧ ψ.SatDisj h₂ s
  | h, s, .wand φ ψ =>
    ∀ h' : SLHeap, heapDisj h h' → φ.SatDisj h' s → ψ.SatDisj (h ++ h') s
  | _, s, .eq t₁ t₂ => evalSLTerm s t₁ = evalSLTerm s t₂
  | _, _, .bot => False
  | h, s, .bin op φ ψ => op.eval (φ.SatDisj h s) (ψ.SatDisj h s)
  | h, s, .quant q φ => q.eval (fun v : SLVal => φ.SatDisj h (deBruijnExt v s))

/-- Disjoint-heap satisfaction characterization for `SLForm.mapsto`. -/
@[simp]
theorem SLForm.satDisj_mapsto (h : SLHeap) (s : SLStack) (t t₁ t₂ : Option ℕ) :
    (SLForm.mapsto t t₁ t₂).SatDisj h s ↔
      ∃ a : ℕ, evalSLTerm s t = some a ∧ h = [(a, (evalSLTerm s t₁, evalSLTerm s t₂))] :=
  Iff.rfl

/-- Disjoint-heap satisfaction characterization for `SLForm.emp`. -/
@[simp]
theorem SLForm.satDisj_emp (h : SLHeap) (s : SLStack) :
    SLForm.emp.SatDisj h s ↔ h = [] := Iff.rfl

/-- Disjoint-heap satisfaction characterization for `SLForm.star`. -/
@[simp]
theorem SLForm.satDisj_star (h : SLHeap) (s : SLStack) (φ ψ : SLForm) :
    (SLForm.star φ ψ).SatDisj h s ↔
      ∃ h₁ h₂ : SLHeap, heapEquiv h (h₁ ++ h₂) ∧ heapDisj h₁ h₂ ∧
        φ.SatDisj h₁ s ∧ ψ.SatDisj h₂ s := Iff.rfl

/-- Disjoint-heap satisfaction characterization for `SLForm.wand`. -/
@[simp]
theorem SLForm.satDisj_wand (h : SLHeap) (s : SLStack) (φ ψ : SLForm) :
    (SLForm.wand φ ψ).SatDisj h s ↔
      ∀ h' : SLHeap, heapDisj h h' → φ.SatDisj h' s → ψ.SatDisj (h ++ h') s := Iff.rfl

/-- Disjoint-heap satisfaction characterization for `SLForm.eq`. -/
@[simp]
theorem SLForm.satDisj_eq (h : SLHeap) (s : SLStack) (t₁ t₂ : Option ℕ) :
    (SLForm.eq t₁ t₂).SatDisj h s ↔ evalSLTerm s t₁ = evalSLTerm s t₂ := Iff.rfl

/-- Disjoint-heap satisfaction characterization for `SLForm.bot`. -/
@[simp]
theorem SLForm.satDisj_bot (h : SLHeap) (s : SLStack) :
    SLForm.bot.SatDisj h s ↔ False := Iff.rfl

/-- Disjoint-heap satisfaction characterization for `SLForm.bin`. -/
@[simp]
theorem SLForm.satDisj_bin (h : SLHeap) (s : SLStack) (op : BinOp) (φ ψ : SLForm) :
    (SLForm.bin op φ ψ).SatDisj h s ↔ op.eval (φ.SatDisj h s) (ψ.SatDisj h s) := Iff.rfl

/-- Disjoint-heap satisfaction characterization for `SLForm.quant`. -/
@[simp]
theorem SLForm.satDisj_quant (h : SLHeap) (s : SLStack) (q : Quant) (φ : SLForm) :
    (SLForm.quant q φ).SatDisj h s ↔
      q.eval (fun v : SLVal => φ.SatDisj h (deBruijnExt v s)) := Iff.rfl

/-- Satisfaction relation `h ⊨_s φ` for minimal separation logic `MSLForm`. -/
def MSLForm.Sat : SLHeap → SLStack → MSLForm → Prop
  | h, s, .points t t₁ t₂ =>
    ∃ a : ℕ, evalSLTerm s t = some a ∧ (a, (evalSLTerm s t₁, evalSLTerm s t₂)) ∈ h
  | _, _, .bot => False
  | h, s, .bin op φ ψ => op.eval (φ.Sat h s) (ψ.Sat h s)
  | h, s, .quant q φ => q.eval (fun v : SLVal => φ.Sat h (deBruijnExt v s))

/-- Satisfaction characterization for `MSLForm.points`. -/
@[simp]
theorem MSLForm.sat_points (h : SLHeap) (s : SLStack) (t t₁ t₂ : Option ℕ) :
    (MSLForm.points t t₁ t₂).Sat h s ↔
      ∃ a : ℕ, evalSLTerm s t = some a ∧ (a, (evalSLTerm s t₁, evalSLTerm s t₂)) ∈ h :=
  Iff.rfl

/-- Satisfaction characterization for `MSLForm.bot`. -/
@[simp]
theorem MSLForm.sat_bot (h : SLHeap) (s : SLStack) :
    MSLForm.bot.Sat h s ↔ False := Iff.rfl

/-- Satisfaction characterization for `MSLForm.bin`. -/
@[simp]
theorem MSLForm.sat_bin (h : SLHeap) (s : SLStack) (op : BinOp) (φ ψ : MSLForm) :
    (MSLForm.bin op φ ψ).Sat h s ↔ op.eval (φ.Sat h s) (ψ.Sat h s) := Iff.rfl

/-- Satisfaction characterization for `MSLForm.quant`. -/
@[simp]
theorem MSLForm.sat_quant (h : SLHeap) (s : SLStack) (q : Quant) (φ : MSLForm) :
    (MSLForm.quant q φ).Sat h s ↔
      q.eval (fun v : SLVal => φ.Sat h (deBruijnExt v s)) := Iff.rfl

/-- Satisfiability of an `SLForm` formula over a functional heap and stack. -/
def SLSAT (φ : SLForm) : Prop :=
  ∃ (h : SLHeap) (s : SLStack), heapFunctional h ∧ φ.Sat h s

/-- Definitional equation for `SLSAT`. -/
theorem SLSAT_def :
    SLSAT = fun φ => ∃ (h : SLHeap) (s : SLStack), heapFunctional h ∧ φ.Sat h s := by rfl

/-- Characterization of `SLSAT`. -/
theorem SLSAT_iff (φ : SLForm) :
    SLSAT φ ↔ ∃ (h : SLHeap) (s : SLStack), heapFunctional h ∧ φ.Sat h s := Iff.rfl

/-- Satisfiability of an `SLForm` formula under disjoint-heap semantics over a functional heap
and stack. -/
def SLSATDisj (φ : SLForm) : Prop :=
  ∃ (h : SLHeap) (s : SLStack), heapFunctional h ∧ φ.SatDisj h s

/-- Definitional equation for `SLSATDisj`. -/
theorem SLSATDisj_def :
    SLSATDisj = fun φ => ∃ (h : SLHeap) (s : SLStack), heapFunctional h ∧ φ.SatDisj h s := by
  rfl

/-- Characterization of `SLSATDisj`. -/
theorem SLSATDisj_iff (φ : SLForm) :
    SLSATDisj φ ↔ ∃ (h : SLHeap) (s : SLStack), heapFunctional h ∧ φ.SatDisj h s := Iff.rfl

/-- Satisfiability of an `MSLForm` formula over a functional heap and stack. -/
def MSLSAT (φ : MSLForm) : Prop :=
  ∃ (h : SLHeap) (s : SLStack), heapFunctional h ∧ φ.Sat h s

/-- Definitional equation for `MSLSAT`. -/
theorem MSLSAT_def :
    MSLSAT = fun φ => ∃ (h : SLHeap) (s : SLStack), heapFunctional h ∧ φ.Sat h s := by rfl

/-- Characterization of `MSLSAT`. -/
theorem MSLSAT_iff (φ : MSLForm) :
    MSLSAT φ ↔ ∃ (h : SLHeap) (s : SLStack), heapFunctional h ∧ φ.Sat h s := Iff.rfl

/-! ### Translation from Binary First-Order Logic to Minimal Separation Logic -/

private theorem binarySig_funcs_empty (f : binarySig.Funcs) : False :=
  Empty.elim f

private theorem binarySig_arPreds (P : binarySig.Preds) : binarySig.arPreds P = 2 := by
  rfl

private def genericTermVar {S : FOSig.{u, v}} : FOTerm S → ℕ
  | .var x => x
  | .func _ _ => 0

/-- Extract the underlying variable index of a term over `binarySig` (which has no function
symbols). -/
def termVar : FOTerm binarySig → ℕ :=
  genericTermVar

/-- Evaluation of `termVar` on a variable term. -/
@[simp]
theorem termVar_var (x : ℕ) : termVar (.var x) = x := by rfl

private lemma eval_termVar {D : Type w} (M : FOModel binarySig D) (ρ : ℕ → D)
    (t : FOTerm binarySig) : t.eval M ρ = ρ (termVar t) := by
  cases t with
  | var x => rfl
  | func f _ => exact Empty.elim f

private lemma mem_vars_termVar (t : FOTerm binarySig) : termVar t ∈ t.vars := by
  cases t with
  | var x => simp [termVar, genericTermVar]
  | func f _ => exact Empty.elim f

private def encodeGenericToMSL {S : FOSig.{u, v}} : FOForm S → MSLForm
  | .bot => .bot
  | .atom P ts =>
    match (List.finRange (S.arPreds P)).map (fun j => genericTermVar (ts j)) with
    | [x, y] =>
      .bin .conj
        (.quant .ex (.points (some 0) (some (x + 1)) (some (y + 1))))
        (.bin .conj (.points (some x) none none) (.points (some y) none none))
    | _ => .bot
  | .bin op φ ψ => .bin op (encodeGenericToMSL φ) (encodeGenericToMSL ψ)
  | .quant .all φ =>
    .quant .all (.bin .imp (.points (some 0) none none) (encodeGenericToMSL φ))
  | .quant .ex φ =>
    .quant .ex (.bin .conj (.points (some 0) none none) (encodeGenericToMSL φ))

/-- Translate a first-order formula over `binarySig` into `MSLForm`, encoding domain elements
`d` as empty cells `(n_d, (none, none))` and binary relation pairs `(d, e)` as cells containing
`(some n_d, some n_e)`. -/
def encodeBinaryToMSL : FOForm binarySig → MSLForm :=
  encodeGenericToMSL

/-- Equation for `encodeBinaryToMSL` on `FOForm.bot`. -/
@[simp]
theorem encodeBinaryToMSL_bot : encodeBinaryToMSL .bot = .bot := by rfl

/-- Equation for `encodeBinaryToMSL` on `FOForm.bin`. -/
@[simp]
theorem encodeBinaryToMSL_bin (op : BinOp) (φ ψ : FOForm binarySig) :
    encodeBinaryToMSL (.bin op φ ψ) =
      .bin op (encodeBinaryToMSL φ) (encodeBinaryToMSL ψ) := by rfl

/-- Equation for `encodeBinaryToMSL` on `FOForm.quant .all`. -/
@[simp]
theorem encodeBinaryToMSL_all (φ : FOForm binarySig) :
    encodeBinaryToMSL (.quant .all φ) =
      .quant .all (.bin .imp (.points (some 0) none none) (encodeBinaryToMSL φ)) := by rfl

/-- Equation for `encodeBinaryToMSL` on `FOForm.quant .ex`. -/
@[simp]
theorem encodeBinaryToMSL_ex (φ : FOForm binarySig) :
    encodeBinaryToMSL (.quant .ex φ) =
      .quant .ex (.bin .conj (.points (some 0) none none) (encodeBinaryToMSL φ)) := by rfl

private lemma encodeBinaryToMSL_atom (P : binarySig.Preds)
    (ts : Fin (binarySig.arPreds P) → FOTerm binarySig) :
    encodeBinaryToMSL (.atom P ts) =
      .bin .conj
        (.quant .ex
          (.points (some 0)
            (some (termVar (ts (Fin.cast (binarySig_arPreds P).symm ⟨0, by decide⟩)) + 1))
            (some (termVar (ts (Fin.cast (binarySig_arPreds P).symm ⟨1, by decide⟩)) + 1))))
        (.bin .conj
          (.points (some (termVar (ts (Fin.cast (binarySig_arPreds P).symm ⟨0, by decide⟩))))
            none none)
          (.points (some (termVar (ts (Fin.cast (binarySig_arPreds P).symm ⟨1, by decide⟩))))
            none none)) := by
  cases P
  rfl

/-- Evaluation of the unique binary relation symbol in a `binarySig`-model. -/
def evalBinaryPred {D : Type w} (M : FOModel binarySig D) (d e : D) : Prop :=
  vec2 rfl d e ∈ M.evalPred ()

/-- Characterization of `evalBinaryPred` for any predicate symbol `P : binarySig.Preds`. -/
theorem evalBinaryPred_iff {D : Type w} (M : FOModel binarySig D)
    (P : binarySig.Preds) (hP : binarySig.arPreds P = 2) (d e : D) :
    evalBinaryPred M d e ↔ vec2 hP d e ∈ M.evalPred P := by
  cases P
  rfl

private lemma eval_atom_binarySig {D : Type w} (M : FOModel binarySig D) (ρ : ℕ → D)
    (P : binarySig.Preds) (ts : Fin (binarySig.arPreds P) → FOTerm binarySig) :
    (FOForm.atom P ts).Sat M ρ ↔
      evalBinaryPred M
        (ρ (termVar (ts (Fin.cast (binarySig_arPreds P).symm ⟨0, by decide⟩))))
        (ρ (termVar (ts (Fin.cast (binarySig_arPreds P).symm ⟨1, by decide⟩)))) := by
  rw [FOForm.sat_atom, evalBinaryPred_iff M P (binarySig_arPreds P)]
  refine iff_of_eq (congrArg (· ∈ M.evalPred P) ?_)
  funext i
  rw [eval_termVar]
  have hi : i.1 < 2 := by
    have := i.2
    have har := binarySig_arPreds P
    omega
  by_cases h0 : i.1 = 0
  · have hieq : i = Fin.cast (binarySig_arPreds P).symm ⟨0, by decide⟩ :=
      Fin.ext (by simp [h0])
    rw [hieq]
    simp [vec2]
  · have h1 : i.1 = 1 := by omega
    have hieq : i = Fin.cast (binarySig_arPreds P).symm ⟨1, by decide⟩ :=
      Fin.ext (by simp [h1])
    rw [hieq]
    simp [vec2]

/-! ### Forward Semantic Preservation -/

/-- Construct the separation logic heap encoding a finite discrete domain `lD` and Boolean
binary relation `fP`. -/
def slForwardHeap {D : Type} [DecidableEq D] (lD : List D) (fP : D → D → Bool) : SLHeap :=
  lD.map (fun d => (lD.idxOf d, (none, none))) ++
    (lD.flatMap fun d =>
      lD.filterMap fun e =>
        if fP d e then
          some (Nat.pair (lD.idxOf d) (lD.idxOf e) + lD.length,
            (some (lD.idxOf d), some (lD.idxOf e)))
        else none)

/-- Convert an environment `ρ : ℕ → D` to a separation logic stack via `lD.idxOf`. -/
def slForwardStack {D : Type} [DecidableEq D] (lD : List D) (ρ : ℕ → D) : SLStack :=
  fun x => some (lD.idxOf (ρ x))

/-- Application equation for `slForwardStack`. -/
@[simp]
theorem slForwardStack_apply {D : Type} [DecidableEq D] (lD : List D) (ρ : ℕ → D) (x : ℕ) :
    slForwardStack lD ρ x = some (lD.idxOf (ρ x)) := by rfl

private lemma slForwardStack_deBruijnExt {D : Type} [DecidableEq D] (lD : List D) (d : D)
    (ρ : ℕ → D) :
    deBruijnExt (some (lD.idxOf d)) (slForwardStack lD ρ) =
      slForwardStack lD (deBruijnExt d ρ) := by
  funext x
  cases x <;> rfl

/-- Domain cells `(lD.idxOf d, (none, none))` belong to `slForwardHeap lD fP` whenever
`d ∈ lD`. -/
theorem mem_slForwardHeap_none {D : Type} [DecidableEq D] {lD : List D} {fP : D → D → Bool}
    {d : D} (hd : d ∈ lD) :
    (lD.idxOf d, (none, none)) ∈ slForwardHeap lD fP := by
  simp only [slForwardHeap, List.mem_append, List.mem_map]
  exact Or.inl ⟨d, hd, rfl⟩

private lemma mem_slForwardHeap_cases {D : Type} [DecidableEq D] {lD : List D}
    {fP : D → D → Bool} {a : ℕ} {p : SLVal × SLVal}
    (hmem : (a, p) ∈ slForwardHeap lD fP) :
    (a < lD.length ∧ ∃ d ∈ lD, a = lD.idxOf d ∧ p = (none, none)) ∨
    (lD.length ≤ a ∧ ∃ d ∈ lD, ∃ e ∈ lD, fP d e = true ∧
      a = Nat.pair (lD.idxOf d) (lD.idxOf e) + lD.length ∧
      p = (some (lD.idxOf d), some (lD.idxOf e))) := by
  simp only [slForwardHeap, List.mem_append, List.mem_map, List.mem_flatMap,
    List.mem_filterMap] at hmem
  rcases hmem with ⟨d, hd, hpair⟩ | ⟨d, hd, e, he, hite⟩
  · have hlt : lD.idxOf d < lD.length := List.idxOf_lt_length_of_mem hd
    rcases Prod.ext_iff.mp hpair with ⟨rfl, rfl⟩
    exact Or.inl ⟨hlt, d, hd, rfl, rfl⟩
  · by_cases hfp : fP d e = true
    · simp only [hfp, ↓reduceIte, Option.some.injEq, Prod.ext_iff] at hite
      obtain ⟨rfl, hp1, hp2⟩ := hite
      exact Or.inr ⟨Nat.le_add_left _ _, d, hd, e, he, hfp, rfl, Prod.ext hp1.symm hp2.symm⟩
    · simp [hfp] at hite

private lemma idxOf_inj_of_mem {D : Type} [DecidableEq D] {lD : List D} {d₁ d₂ : D}
    (h₁ : d₁ ∈ lD) (h₂ : d₂ ∈ lD) (heq : lD.idxOf d₁ = lD.idxOf d₂) : d₁ = d₂ := by
  have hlt₁ : lD.idxOf d₁ < lD.length := List.idxOf_lt_length_of_mem h₁
  have hlt₂ : lD.idxOf d₂ < lD.length := List.idxOf_lt_length_of_mem h₂
  have hg₁ : lD[lD.idxOf d₁]'hlt₁ = d₁ := List.getElem_idxOf hlt₁
  have hg₂ : lD[lD.idxOf d₂]'hlt₂ = d₂ := List.getElem_idxOf hlt₂
  rw [← hg₁, ← hg₂]
  congr 1

/-- The heap constructed by `slForwardHeap` is always functional. -/
theorem slForwardHeap_functional {D : Type} [DecidableEq D] (lD : List D)
    (fP : D → D → Bool) : heapFunctional (slForwardHeap lD fP) := by
  intro a p p' hp hp'
  rcases mem_slForwardHeap_cases hp with ⟨hlt, _, _, _, rfl⟩ | ⟨hle, d₁, _, e₁, _, _, rfl, rfl⟩
  · rcases mem_slForwardHeap_cases hp' with ⟨_, _, _, _, rfl⟩ | ⟨hle', _⟩
    · rfl
    · omega
  · rcases mem_slForwardHeap_cases hp' with ⟨hlt', _⟩ |
      ⟨_, d₂, _, e₂, _, _, ha, rfl⟩
    · omega
    · have hpair : Nat.pair (lD.idxOf d₁) (lD.idxOf e₁) =
          Nat.pair (lD.idxOf d₂) (lD.idxOf e₂) := by omega
      have hun := congrArg Nat.unpair hpair
      simp only [Nat.unpair_pair, Prod.mk.injEq] at hun
      rw [hun.1, hun.2]

/-- Forward semantic equivalence between a finite discrete `binarySig`-model and its
encoding into minimal separation logic. -/
theorem sl_reduction_forwards {D : Type} [DecidableEq D] (lD : List D)
    (_hnd : lD.Nodup) (hcov : ∀ d : D, d ∈ lD) (M : FOModel binarySig D)
    (fP : D → D → Bool) (hfP : ∀ d e, evalBinaryPred M d e ↔ fP d e = true) :
    ∀ (φ : FOForm binarySig) (ρ : ℕ → D),
      φ.Sat M ρ ↔ (encodeBinaryToMSL φ).Sat (slForwardHeap lD fP) (slForwardStack lD ρ) := by
  intro φ
  induction φ with
  | bot =>
    intro ρ
    simp
  | atom P ts =>
    intro ρ
    rw [eval_atom_binarySig, encodeBinaryToMSL_atom]
    set x := termVar (ts (Fin.cast (binarySig_arPreds P).symm ⟨0, by decide⟩))
    set y := termVar (ts (Fin.cast (binarySig_arPreds P).symm ⟨1, by decide⟩))
    simp only [MSLForm.sat_bin, BinOp.eval_conj, MSLForm.sat_quant, Quant.eval_ex,
      MSLForm.sat_points, evalSLTerm_some, evalSLTerm_none, deBruijnExt_zero, deBruijnExt_succ,
      slForwardStack_apply]
    constructor
    · intro hsat
      have htrue : fP (ρ x) (ρ y) = true := (hfP (ρ x) (ρ y)).mp hsat
      have hmemP : (Nat.pair (lD.idxOf (ρ x)) (lD.idxOf (ρ y)) + lD.length,
          (some (lD.idxOf (ρ x)), some (lD.idxOf (ρ y)))) ∈ slForwardHeap lD fP := by
        simp only [slForwardHeap, List.mem_append, List.mem_flatMap, List.mem_filterMap]
        refine Or.inr ⟨ρ x, hcov (ρ x), ρ y, hcov (ρ y), ?_⟩
        simp [htrue]
      refine ⟨⟨some (Nat.pair (lD.idxOf (ρ x)) (lD.idxOf (ρ y)) + lD.length),
        _, rfl, hmemP⟩,
        ⟨lD.idxOf (ρ x), rfl, mem_slForwardHeap_none (hcov (ρ x))⟩,
        ⟨lD.idxOf (ρ y), rfl, mem_slForwardHeap_none (hcov (ρ y))⟩⟩
    · rintro ⟨⟨v, a, rfl, ha⟩, _, _⟩
      rcases mem_slForwardHeap_cases ha with ⟨_, _, _, _, hbad⟩ |
        ⟨_, d, hd, e, he, hfp, _, hpair⟩
      · simp at hbad
      · simp only [Prod.mk.injEq, Option.some.injEq] at hpair
        have hd_eq : d = ρ x := idxOf_inj_of_mem hd (hcov (ρ x)) hpair.1.symm
        have he_eq : e = ρ y := idxOf_inj_of_mem he (hcov (ρ y)) hpair.2.symm
        subst hd_eq
        subst he_eq
        exact (hfP (ρ x) (ρ y)).mpr hfp
  | bin op φ ψ ihφ ihψ =>
    intro ρ
    have hφ := ihφ ρ
    have hψ := ihψ ρ
    cases op <;> simp [FOForm.Sat, hφ, hψ]
  | quant q φ ih =>
    intro ρ
    cases q with
    | all =>
      simp only [FOForm.Sat, Quant.eval_all, encodeBinaryToMSL_all, MSLForm.sat_quant,
        MSLForm.sat_bin, BinOp.eval_imp, MSLForm.sat_points, evalSLTerm_some, evalSLTerm_none,
        deBruijnExt_zero]
      constructor
      · rintro hall v ⟨a, rfl, ha⟩
        rcases mem_slForwardHeap_cases ha with ⟨_, d, hd, rfl, _⟩ | ⟨_, _, _, _, _, _, _, hbad⟩
        · rw [slForwardStack_deBruijnExt]
          exact (ih (deBruijnExt d ρ)).mp (hall d)
        · simp at hbad
      · intro h d
        have hv := h (some (lD.idxOf d)) ⟨lD.idxOf d, rfl, mem_slForwardHeap_none (hcov d)⟩
        rw [slForwardStack_deBruijnExt] at hv
        exact (ih (deBruijnExt d ρ)).mpr hv
    | ex =>
      simp only [FOForm.Sat, Quant.eval_ex, encodeBinaryToMSL_ex, MSLForm.sat_quant,
        MSLForm.sat_bin, BinOp.eval_conj, MSLForm.sat_points, evalSLTerm_some, evalSLTerm_none,
        deBruijnExt_zero]
      constructor
      · rintro ⟨d, hd⟩
        refine ⟨some (lD.idxOf d), ⟨lD.idxOf d, rfl, mem_slForwardHeap_none (hcov d)⟩, ?_⟩
        rw [slForwardStack_deBruijnExt]
        exact (ih (deBruijnExt d ρ)).mp hd
      · rintro ⟨v, ⟨a, rfl, ha⟩, hsat⟩
        rcases mem_slForwardHeap_cases ha with ⟨_, d, hd, rfl, _⟩ | ⟨_, _, _, _, _, _, _, hbad⟩
        · rw [slForwardStack_deBruijnExt] at hsat
          exact ⟨d, (ih (deBruijnExt d ρ)).mpr hsat⟩
        · simp at hbad

/-! ### Backward Semantic Preservation -/

/-- Domain extracted from a heap `h`, consisting of all addresses mapped to `(none, none)`. -/
abbrev SLBackDomain (h : SLHeap) : Type :=
  { a : ℕ // decide ((a, (none, none)) ∈ h) = true }

/-- Constructive strong finiteness witness for `SLBackDomain h`. -/
def slBackDomainFinite (h : SLHeap) : ListFinite (SLBackDomain h) where
  elems := h.filterMap fun p =>
    if hd : decide ((p.1, (none, none)) ∈ h) = true then some ⟨p.1, hd⟩ else none
  complete x := by
    obtain ⟨a, ha⟩ := x
    have hmem : (a, (none, none)) ∈ h := of_decide_eq_true ha
    simp only [List.mem_filterMap]
    exact ⟨(a, (none, none)), hmem, by simp [ha]⟩

private def mkBinaryRelModel {S : FOSig.{0, 0}} {D : Type w}
    (hEmpty : S.Funcs → False) (rel : D → D → Prop) : FOModel S D where
  evalFunc f _ := False.elim (hEmpty f)
  evalPred P := {v |
    match (List.finRange (S.arPreds P)).map v with
    | [d₁, d₂] => rel d₁ d₂
    | _ => False}

@[instance_reducible]
private def decidableMkBinaryRelModel {S : FOSig.{0, 0}} {D : Type w}
    (hEmpty : S.Funcs → False) (rel : D → D → Prop)
    (hdecRel : ∀ d₁ d₂ : D, Decidable (rel d₁ d₂)) :
    FOModelDecidable (mkBinaryRelModel hEmpty rel) := fun P v =>
  match hlist : (List.finRange (S.arPreds P)).map v with
  | [d₁, d₂] =>
    decidable_of_iff (rel d₁ d₂) (by simp [mkBinaryRelModel, hlist])
  | [] => isFalse (by simp [mkBinaryRelModel, hlist])
  | [_] => isFalse (by simp [mkBinaryRelModel, hlist])
  | _ :: _ :: _ :: _ => isFalse (by simp [mkBinaryRelModel, hlist])

/-- First-order `binarySig`-model extracted from a separation logic heap `h`. -/
def slBackModel (h : SLHeap) : FOModel binarySig (SLBackDomain h) :=
  mkBinaryRelModel binarySig_funcs_empty
    (fun d₁ d₂ => ∃ a : ℕ, (a, (some d₁.1, some d₂.1)) ∈ h)

/-- Evaluation of the binary relation in `slBackModel h`. -/
@[simp]
theorem slBackModel_evalBinaryPred (h : SLHeap) (d e : SLBackDomain h) :
    evalBinaryPred (slBackModel h) d e ↔ ∃ a : ℕ, (a, (some d.1, some e.1)) ∈ h := by
  simp only [evalBinaryPred, slBackModel, mkBinaryRelModel]
  rfl

/-- Evaluation of `slBackModel h` on an arbitrary vector `v`. -/
theorem slBackModel_evalPred_iff (h : SLHeap) (P : binarySig.Preds)
    (hP : binarySig.arPreds P = 2) (v : Fin (binarySig.arPreds P) → SLBackDomain h) :
    v ∈ (slBackModel h).evalPred P ↔
      ∃ a : ℕ,
        (a, (some (v (Fin.cast hP.symm ⟨0, by decide⟩)).1,
             some (v (Fin.cast hP.symm ⟨1, by decide⟩)).1)) ∈ h := by
  cases P
  simp only [slBackModel, mkBinaryRelModel]
  rfl

/-- Constructive decidability witness for `slBackModel h`. -/
theorem slBackModel_decidable (h : SLHeap) : Nonempty (FOModelDecidable (slBackModel h)) :=
  ⟨decidableMkBinaryRelModel binarySig_funcs_empty _ fun d₁ d₂ =>
    decidable_of_iff
      (h.any (fun p => decide (p.2 = (some d₁.1, some d₂.1))) = true)
      (by
        simp only [List.any_eq_true, decide_eq_true_eq]
        constructor
        · rintro ⟨⟨a, q⟩, hmem, rfl⟩
          exact ⟨a, hmem⟩
        · rintro ⟨a, hmem⟩
          exact ⟨(a, _), hmem, rfl⟩)⟩

/-- Convert a separation logic stack `s` into an environment over `SLBackDomain h` using fallback
domain element `a₀`. -/
def slBackEnv (h : SLHeap) (a₀ : ℕ) (ha₀ : (a₀, (none, none)) ∈ h) (s : SLStack) :
    ℕ → SLBackDomain h :=
  fun x =>
    match s x with
    | some a =>
      if hmem : decide ((a, (none, none)) ∈ h) = true then ⟨a, hmem⟩
      else ⟨a₀, decide_eq_true ha₀⟩
    | none => ⟨a₀, decide_eq_true ha₀⟩

private lemma slBackEnv_eq_of_mem {h : SLHeap} {a₀ : ℕ} {ha₀ : (a₀, (none, none)) ∈ h}
    {s : SLStack} {x a : ℕ} (hs : s x = some a) (ha : (a, (none, none)) ∈ h) :
    (slBackEnv h a₀ ha₀ s x).1 = a := by
  have hdec : decide ((a, (none, none)) ∈ h) = true := decide_eq_true ha
  simp [slBackEnv, hs, hdec]

private lemma slBackEnv_deBruijnExt {h : SLHeap} {a₀ : ℕ} {ha₀ : (a₀, (none, none)) ∈ h}
    {s : SLStack} (d : SLBackDomain h) :
    deBruijnExt d (slBackEnv h a₀ ha₀ s) =
      slBackEnv h a₀ ha₀ (deBruijnExt (some d.1) s) := by
  funext x
  cases x with
  | zero => simp [slBackEnv, d.2]
  | succ n => rfl

/-- Backward semantic equivalence between a heap model `slBackModel h` and minimal separation
logic satisfaction on `h`, for stacks assigning domain addresses to all free variables. -/
theorem sl_reduction_backwards (h : SLHeap) (a₀ : ℕ) (ha₀ : (a₀, (none, none)) ∈ h) :
    ∀ (φ : FOForm binarySig) (s : SLStack),
      (∀ x ∈ φ.freeVars, ∃ a : ℕ, s x = some a ∧ (a, (none, none)) ∈ h) →
      (φ.Sat (slBackModel h) (slBackEnv h a₀ ha₀ s) ↔ (encodeBinaryToMSL φ).Sat h s) := by
  intro φ
  induction φ with
  | bot =>
    intro s _
    simp
  | atom P ts =>
    intro s hfv
    rw [eval_atom_binarySig, slBackModel_evalBinaryPred, encodeBinaryToMSL_atom]
    set t₀ := ts (Fin.cast (binarySig_arPreds P).symm ⟨0, by decide⟩)
    set t₁ := ts (Fin.cast (binarySig_arPreds P).symm ⟨1, by decide⟩)
    set x := termVar t₀
    set y := termVar t₁
    have hx_fv : x ∈ (FOForm.atom P ts).freeVars :=
      FOForm.mem_freeVars_atom_iff.mpr
        ⟨Fin.cast (binarySig_arPreds P).symm ⟨0, by decide⟩, mem_vars_termVar t₀⟩
    have hy_fv : y ∈ (FOForm.atom P ts).freeVars :=
      FOForm.mem_freeVars_atom_iff.mpr
        ⟨Fin.cast (binarySig_arPreds P).symm ⟨1, by decide⟩, mem_vars_termVar t₁⟩
    obtain ⟨a₁, hsx, ha₁⟩ := hfv x hx_fv
    obtain ⟨a₂, hsy, ha₂⟩ := hfv y hy_fv
    have he₁ : (slBackEnv h a₀ ha₀ s x).1 = a₁ := slBackEnv_eq_of_mem hsx ha₁
    have he₂ : (slBackEnv h a₀ ha₀ s y).1 = a₂ := slBackEnv_eq_of_mem hsy ha₂
    simp only [MSLForm.sat_bin, BinOp.eval_conj, MSLForm.sat_quant, Quant.eval_ex,
      MSLForm.sat_points, evalSLTerm_some, evalSLTerm_none, deBruijnExt_zero, deBruijnExt_succ,
      he₁, he₂, hsx, hsy]
    constructor
    · rintro ⟨a, ha⟩
      exact ⟨⟨some a, a, rfl, ha⟩, ⟨a₁, rfl, ha₁⟩, ⟨a₂, rfl, ha₂⟩⟩
    · rintro ⟨⟨v, a, rfl, ha⟩, _, _⟩
      exact ⟨a, ha⟩
  | bin op φ ψ ihφ ihψ =>
    intro s hfv
    have hφ := ihφ s (fun x hx => hfv x (by simp [hx]))
    have hψ := ihψ s (fun x hx => hfv x (by simp [hx]))
    cases op <;> simp [FOForm.Sat, hφ, hψ]
  | quant q φ ih =>
    intro s hfv
    have hfv_ext : ∀ (a : ℕ), (a, (none, none)) ∈ h →
        ∀ x ∈ φ.freeVars,
          ∃ b : ℕ, deBruijnExt (some a) s x = some b ∧ (b, (none, none)) ∈ h := by
      intro a ha x hx
      cases x with
      | zero => exact ⟨a, rfl, ha⟩
      | succ n => exact hfv n (FOForm.mem_freeVars_quant_iff.mpr hx)
    cases q with
    | all =>
      simp only [FOForm.Sat, Quant.eval_all, encodeBinaryToMSL_all, MSLForm.sat_quant,
        MSLForm.sat_bin, BinOp.eval_imp, MSLForm.sat_points, evalSLTerm_some, evalSLTerm_none,
        deBruijnExt_zero]
      constructor
      · rintro hall v ⟨a, rfl, ha⟩
        have hsat := hall ⟨a, decide_eq_true ha⟩
        rw [slBackEnv_deBruijnExt] at hsat
        exact (ih (deBruijnExt (some a) s) (hfv_ext a ha)).mp hsat
      · intro hsl d
        have ha : (d.1, (none, none)) ∈ h := of_decide_eq_true d.2
        have hsat := hsl (some d.1) ⟨d.1, rfl, ha⟩
        rw [slBackEnv_deBruijnExt]
        exact (ih (deBruijnExt (some d.1) s) (hfv_ext d.1 ha)).mpr hsat
    | ex =>
      simp only [FOForm.Sat, Quant.eval_ex, encodeBinaryToMSL_ex, MSLForm.sat_quant,
        MSLForm.sat_bin, BinOp.eval_conj, MSLForm.sat_points, evalSLTerm_some, evalSLTerm_none,
        deBruijnExt_zero]
      constructor
      · rintro ⟨d, hsat⟩
        have ha : (d.1, (none, none)) ∈ h := of_decide_eq_true d.2
        rw [slBackEnv_deBruijnExt] at hsat
        exact ⟨some d.1, ⟨d.1, rfl, ha⟩, (ih (deBruijnExt (some d.1) s) (hfv_ext d.1 ha)).mp hsat⟩
      · rintro ⟨v, ⟨a, rfl, ha⟩, hsat⟩
        refine ⟨⟨a, decide_eq_true ha⟩, ?_⟩
        rw [slBackEnv_deBruijnExt]
        exact (ih (deBruijnExt (some a) s) (hfv_ext a ha)).mpr hsat

/-! ### Many-One Reductions (Theorem 7.4) -/

private lemma iterEx_maxFreeVar_isClosed {S : FOSig.{u, v}} (φ : FOForm S) :
    (φ.iterEx φ.maxFreeVar).IsClosed := by
  rw [FOForm.isClosed_iff]
  intro x hx
  rw [FOForm.mem_freeVars_iterEx_iff] at hx
  have hlt := FOForm.lt_maxFreeVar hx
  omega

/-- Synthetic many-one reduction from discrete finite satisfiability `FSAT' S` to its closed
fragment `FSAT'c S`. -/
def fsat'_reduces_fsat'c (S : FOSig.{u, v}) : ManyOneRed (FSAT' S) (FSAT'c S) where
  toFun φ := ⟨φ.iterEx φ.maxFreeVar, iterEx_maxFreeVar_isClosed φ⟩
  spec φ := by
    constructor
    · rintro ⟨D, hdecD, M, hfin, hdecM, ρ, hsat⟩
      refine ⟨D, hdecD, M, hfin, hdecM, ρ, ?_⟩
      change (φ.iterEx φ.maxFreeVar).Sat M ρ
      rw [FOForm.sat_iterEx]
      refine ⟨fun i => ρ i.1, ?_⟩
      refine (FOForm.sat_iff_of_eq_on_freeVars M (ρ₁ := prependVec (fun i : Fin φ.maxFreeVar =>
        ρ i.1) ρ) (ρ₂ := ρ) fun x hx => ?_).mpr hsat
      exact prependVec_lt (fun i : Fin φ.maxFreeVar => ρ i.1) ρ
        ⟨x, FOForm.lt_maxFreeVar hx⟩
    · rintro ⟨D, hdecD, M, hfin, hdecM, ρ, hsat⟩
      change (φ.iterEx φ.maxFreeVar).Sat M ρ at hsat
      rw [FOForm.sat_iterEx] at hsat
      obtain ⟨v, hv⟩ := hsat
      exact ⟨D, hdecD, M, hfin, hdecM, prependVec v ρ, hv⟩

/-- Synthetic many-one reduction from closed binary finite satisfiability `FSAT'c binarySig` to
minimal separation logic satisfiability `MSLSAT`. -/
def fsat'c_binary_reduces_mslsat : ManyOneRed (FSAT'c binarySig) MSLSAT where
  toFun φ := .bin .conj (.quant .ex (.points (some 0) none none)) (encodeBinaryToMSL φ.1)
  spec φ := by
    constructor
    · rintro ⟨D, hdecD, M, hfin, hdecM, ρ, hsat⟩
      let : DecidableEq D := hdecD
      let lD := hfin.elems.dedup
      have hnd : lD.Nodup := List.nodup_dedup hfin.elems
      have hcov : ∀ d : D, d ∈ lD := fun d => List.mem_dedup.mpr (hfin.complete d)
      let fP : D → D → Bool := fun d e =>
        @decide (vec2 rfl d e ∈ M.evalPred ()) (hdecM () (vec2 rfl d e))
      have hfP : ∀ d e, evalBinaryPred M d e ↔ fP d e = true := fun d e => by
        dsimp only [fP, evalBinaryPred]
        exact (@decide_eq_true_iff (vec2 rfl d e ∈ M.evalPred ())
          (hdecM () (vec2 rfl d e))).symm
      refine ⟨slForwardHeap lD fP, slForwardStack lD ρ, slForwardHeap_functional lD fP, ?_⟩
      simp only [MSLForm.sat_bin, BinOp.eval_conj, MSLForm.sat_quant, Quant.eval_ex,
        MSLForm.sat_points, evalSLTerm_some, evalSLTerm_none, deBruijnExt_zero]
      refine ⟨⟨some (lD.idxOf (ρ 0)), lD.idxOf (ρ 0), rfl,
          mem_slForwardHeap_none (hcov (ρ 0))⟩,
        (sl_reduction_forwards lD hnd hcov M fP hfP φ.1 ρ).mp hsat⟩
    · rintro ⟨h, s, _, hsat⟩
      simp only [MSLForm.sat_bin, BinOp.eval_conj, MSLForm.sat_quant, Quant.eval_ex,
        MSLForm.sat_points, evalSLTerm_some, evalSLTerm_none, deBruijnExt_zero] at hsat
      rcases hsat with ⟨⟨_, a₀, rfl, ha₀⟩, henc⟩
      have hclosed : ∀ x ∈ φ.1.freeVars,
          ∃ a : ℕ, s x = some a ∧ (a, (none, none)) ∈ h := fun x hx =>
        False.elim ((FOForm.isClosed_iff.mp φ.2) x hx)
      obtain ⟨hdecBack⟩ := slBackModel_decidable h
      refine ⟨SLBackDomain h, inferInstance, slBackModel h, slBackDomainFinite h,
        hdecBack, slBackEnv h a₀ ha₀ s, ?_⟩
      exact (sl_reduction_backwards h a₀ ha₀ φ.1 s hclosed).mpr henc

/-- Embedding of `MSLForm` into `SLForm`, translating `(t ↪ t₁, t₂)` to
`(t ↦ t₁, t₂) * (⊥ → ⊥)`. -/
def mslToSL : MSLForm → SLForm
  | .points t t₁ t₂ => .star (.mapsto t t₁ t₂) (.bin .imp .bot .bot)
  | .bot => .bot
  | .bin op φ ψ => .bin op (mslToSL φ) (mslToSL ψ)
  | .quant q φ => .quant q (mslToSL φ)

/-- Equation for `mslToSL` on `MSLForm.points`. -/
@[simp]
theorem mslToSL_points (t t₁ t₂ : Option ℕ) :
    mslToSL (.points t t₁ t₂) = .star (.mapsto t t₁ t₂) (.bin .imp .bot .bot) := by rfl

/-- Equation for `mslToSL` on `MSLForm.bot`. -/
@[simp]
theorem mslToSL_bot : mslToSL .bot = .bot := by rfl

/-- Equation for `mslToSL` on `MSLForm.bin`. -/
@[simp]
theorem mslToSL_bin (op : BinOp) (φ ψ : MSLForm) :
    mslToSL (.bin op φ ψ) = .bin op (mslToSL φ) (mslToSL ψ) := by rfl

/-- Equation for `mslToSL` on `MSLForm.quant`. -/
@[simp]
theorem mslToSL_quant (q : Quant) (φ : MSLForm) :
    mslToSL (.quant q φ) = .quant q (mslToSL φ) := by rfl

/-- Satisfaction equivalence for `mslToSL` under `SLForm.Sat`. -/
theorem mslToSL_sat_iff (h : SLHeap) (s : SLStack) (φ : MSLForm) :
    φ.Sat h s ↔ (mslToSL φ).Sat h s := by
  induction φ generalizing s with
  | points t t₁ t₂ =>
    simp only [MSLForm.sat_points, mslToSL_points, SLForm.sat_star, SLForm.sat_mapsto,
      SLForm.sat_bin, BinOp.eval_imp, SLForm.sat_bot]
    constructor
    · rintro ⟨a, ht, hmem⟩
      refine ⟨[(a, (evalSLTerm s t₁, evalSLTerm s t₂))], h, ?_, ⟨a, ht, rfl⟩, False.elim⟩
      intro b q
      simp only [List.mem_append, List.mem_singleton]
      exact ⟨Or.inr, fun hbq => hbq.elim (fun heq => heq ▸ hmem) id⟩
    · rintro ⟨h₁, h₂, heqv, ⟨a, ht, rfl⟩, _⟩
      refine ⟨a, ht, (heqv a (evalSLTerm s t₁, evalSLTerm s t₂)).mpr ?_⟩
      simp
  | bot => simp
  | bin op φ ψ ihφ ihψ =>
    have hφ := ihφ s
    have hψ := ihψ s
    cases op <;> simp [MSLForm.Sat, hφ, hψ]
  | quant q φ ih =>
    cases q <;> simp [MSLForm.Sat, ih]

/-- Satisfaction equivalence for `mslToSL` over functional heaps under disjoint-heap semantics
`SLForm.SatDisj`. -/
theorem mslToSL_satDisj_iff {h : SLHeap} (hh : heapFunctional h) (s : SLStack) (φ : MSLForm) :
    φ.Sat h s ↔ (mslToSL φ).SatDisj h s := by
  induction φ generalizing s with
  | points t t₁ t₂ =>
    simp only [MSLForm.sat_points, mslToSL_points, SLForm.satDisj_star, SLForm.satDisj_mapsto,
      SLForm.satDisj_bin, BinOp.eval_imp, SLForm.satDisj_bot]
    constructor
    · rintro ⟨a, ht, hmem⟩
      let h₁ : SLHeap := [(a, (evalSLTerm s t₁, evalSLTerm s t₂))]
      let h₂ : SLHeap := h.filter (fun p => decide (p.1 ≠ a))
      refine ⟨h₁, h₂, ?_, ?_, ⟨a, ht, rfl⟩, False.elim⟩
      · intro b q
        simp only [h₁, h₂, List.mem_append, List.mem_singleton, List.mem_filter,
          decide_eq_true_eq]
        constructor
        · intro hbq
          by_cases hba : b = a
          · subst hba
            left
            exact Prod.ext rfl (hh b q _ hbq hmem)
          · right
            exact ⟨hbq, hba⟩
        · rintro (heq | ⟨hbq, _⟩)
          · exact heq ▸ hmem
          · exact hbq
      · rintro ⟨b, p, p', hp, hp'⟩
        simp only [h₁, h₂, List.mem_singleton, List.mem_filter, decide_eq_true_eq,
          Prod.mk.injEq] at hp hp'
        exact hp'.2 hp.1
    · rintro ⟨h₁, h₂, heqv, _, ⟨a, ht, rfl⟩, _⟩
      refine ⟨a, ht, (heqv a (evalSLTerm s t₁, evalSLTerm s t₂)).mpr ?_⟩
      simp
  | bot => simp
  | bin op φ ψ ihφ ihψ =>
    have hφ := ihφ s
    have hψ := ihψ s
    cases op <;> simp [MSLForm.Sat, hφ, hψ]
  | quant q φ ih =>
    cases q <;> simp [MSLForm.Sat, ih]

/-- Synthetic many-one reduction `MSLSAT ⪯ SLSAT`. -/
def mslsat_reduces_slsat : ManyOneRed MSLSAT SLSAT where
  toFun := mslToSL
  spec φ := by
    simp only [MSLSAT_iff, SLSAT_iff]
    exact exists_congr fun h => exists_congr fun s =>
      and_congr_right fun _ => mslToSL_sat_iff h s φ

/-- Synthetic many-one reduction `MSLSAT ⪯ SLSATDisj` for disjoint-heap separating conjunction. -/
def mslsat_reduces_slsatDisj : ManyOneRed MSLSAT SLSATDisj where
  toFun := mslToSL
  spec φ := by
    simp only [MSLSAT_iff, SLSATDisj_iff]
    exact exists_congr fun h => exists_congr fun s =>
      and_congr_right fun hh => mslToSL_satDisj_iff hh s φ

/-- Combined synthetic many-one reduction `FSAT' binarySig ⪯ SLSAT`. -/
def fsat'_binary_reduces_slsat : ManyOneRed (FSAT' binarySig) SLSAT :=
  ((fsat'_reduces_fsat'c binarySig).trans fsat'c_binary_reduces_mslsat).trans mslsat_reduces_slsat

/-- Combined synthetic many-one reduction `FSAT' binarySig ⪯ SLSATDisj`. -/
def fsat'_binary_reduces_slsatDisj : ManyOneRed (FSAT' binarySig) SLSATDisj :=
  ((fsat'_reduces_fsat'c binarySig).trans fsat'c_binary_reduces_mslsat).trans
    mslsat_reduces_slsatDisj

/-- Combined synthetic many-one reduction `FSAT binarySig ⪯ SLSAT`. -/
def fsat_binary_reduces_slsat : ManyOneRed (FSAT binarySig) SLSAT :=
  (fsat_reduces_fsat' binarySig).trans fsat'_binary_reduces_slsat

/-- Combined synthetic many-one reduction `FSAT binarySig ⪯ SLSATDisj`. -/
def fsat_binary_reduces_slsatDisj : ManyOneRed (FSAT binarySig) SLSATDisj :=
  (fsat_reduces_fsat' binarySig).trans fsat'_binary_reduces_slsatDisj

end Papers.arxiv_2104_14445
