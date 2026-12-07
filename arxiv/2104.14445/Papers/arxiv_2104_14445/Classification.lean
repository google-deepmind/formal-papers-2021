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

public import «Papers».arxiv_2104_14445.BPCPToFSATEQ
public import «Papers».arxiv_2104_14445.SignatureReductions
public import «Papers».arxiv_2104_14445.MonadicDecidability
public import «Papers».arxiv_2104_14445.SeparationLogic
import all «Papers».arxiv_2104_14445.Defs
import all «Papers».arxiv_2104_14445.FirstOrder
import all «Papers».arxiv_2104_14445.DiscreteModels
import all «Papers».arxiv_2104_14445.SignatureReductions
import all «Papers».arxiv_2104_14445.MonadicDecidability
import all «Papers».arxiv_2104_14445.SeparationLogic

/-!
# Discernability, Final Signature Classification, and Separation Logic Undecidability

This module formalizes Sections 5.2, 6, and Corollary 7.5 / Observation 7.6 of Kirst and
Larchey-Wendling (`arXiv:2104.14445v5`):

1. **Boolean discernability (Section 5.2)**: `Discernable`, `Undiscernable`, their equivalences
   and decidability (`fsat_dec_implies_discernable_rels_dec`, Fact 5.10;
   `fsat_dec_implies_discernable_syms_dec`, Fact 5.11), projection of uniform-arity-1 signatures
   onto
   discrete finite-list quotients (`discriminable_list`, `sig_discernable_dec_to_discrete`,
   Lemma 5.12), and decidability of monadic and propositional `FSAT` under decidable discernability
   (`fsat_full_monadic_discern`, Theorem 5.13; `fsat_prop_discern`, Theorem 5.14).
2. **Final signature classification (Section 6)**: constructive enumeration of `FOForm`,
   `BPCPInstance`, and `FSAT` (`typeEnumFOForm`, `dataTypeFOForm`, `dataTypeBPCPInstance`,
   `fsat_opt_enum`, Theorem 6.1), full monadic decidability (`full_monadic_fol`, Theorem 6.2),
   full Trakhtenbrot reduction (`full_trakhtenbrot`, Theorem 6.3), and synthetic undecidability /
   non-co-enumerability (`fsat_not_decidable_of_bpcp`, `fsat_not_coenum_of_bpcp`,
   Observation 6.4).
3. **Separation logic undecidability (Corollary 7.5 & Observation 7.6)** and non-vacuity checks:
   reductions from `FSAT'` and `BPCP` to `SLSAT` and `SLSATDisj` (`fsat'_discrete_reduces_slsat`,
   `fsat'_discrete_reduces_slsatDisj`, `bpcp_reduces_slsat`, `bpcp_reduces_slsatDisj`), transport
   of undecidability (`slsat_not_decidable_of_bpcp`, `slsat_not_coenum_of_bpcp`), and concrete
   positive/negative BPCP and signature witnesses.

## Main declarations

- `Papers.arxiv_2104_14445.Discernable`, `Undiscernable`
- `Papers.arxiv_2104_14445.fsat_dec_implies_discernable_rels_dec` (Fact 5.10)
- `Papers.arxiv_2104_14445.fsat_dec_implies_discernable_syms_dec` (Fact 5.11)
- `Papers.arxiv_2104_14445.DiscreteUnifOneForm`, `sig_discernable_dec_to_discrete` (Lemma 5.12)
- `Papers.arxiv_2104_14445.fsat_full_monadic_discern`, `fsat_prop_discern` (Theorems 5.13–5.14)
- `Papers.arxiv_2104_14445.typeEnumFOForm`, `dataTypeFOForm`, `dataTypeBPCPInstance`,
  `fsat_opt_enum` (Theorem 6.1)
- `Papers.arxiv_2104_14445.full_monadic_fol` (Theorem 6.2)
- `Papers.arxiv_2104_14445.full_trakhtenbrot_rel`, `full_trakhtenbrot_fun`,
  `full_trakhtenbrot` (Theorem 6.3)
- `Papers.arxiv_2104_14445.fsat_not_decidable_of_bpcp`, `fsat_not_coenum_of_bpcp`
  (Observation 6.4)
- `Papers.arxiv_2104_14445.fsat'_discrete_reduces_slsat`, `fsat'_discrete_reduces_slsatDisj`,
  `bpcp_reduces_slsat`, `bpcp_reduces_slsatDisj` (Corollary 7.5)
- `Papers.arxiv_2104_14445.slsat_not_decidable_of_bpcp`, `slsat_not_coenum_of_bpcp`
  (Observation 7.6)
-/

public section

namespace Papers.arxiv_2104_14445

universe u v w

/-! ### Section 5.2: Boolean Discernability and Monadic Decidability -/

/-- Two elements `x` and `y` are Boolean discernable if a Boolean map separates them. -/
def Discernable {X : Type u} (x y : X) : Prop :=
  ∃ δ : X → Bool, δ x ≠ δ y

/-- Two elements `x` and `y` are Boolean undiscernable if every Boolean map agrees on them. -/
def Undiscernable {X : Type u} (x y : X) : Prop :=
  ∀ δ : X → Bool, δ x = δ y

/-- Unapplied definitional equation for `Discernable`. -/
theorem discernable_def {X : Type u} :
    Discernable (X := X) = fun x y => ∃ δ : X → Bool, δ x ≠ δ y := by rfl

/-- Characterization of `Discernable`. -/
@[simp]
lemma discernable_iff {X : Type u} (x y : X) :
    Discernable x y ↔ ∃ δ : X → Bool, δ x ≠ δ y := Iff.rfl

/-- Unapplied definitional equation for `Undiscernable`. -/
theorem undiscernable_def {X : Type u} :
    Undiscernable (X := X) = fun x y => ∀ δ : X → Bool, δ x = δ y := by rfl

/-- Characterization of `Undiscernable`. -/
@[simp]
lemma undiscernable_iff {X : Type u} (x y : X) :
    Undiscernable x y ↔ ∀ δ : X → Bool, δ x = δ y := Iff.rfl

/-- Undiscernability is the negation of discernability because `Bool` is discrete. -/
theorem undiscernable_iff_not_discernable {X : Type u} (x y : X) :
    Undiscernable x y ↔ ¬ Discernable x y := by
  constructor
  · rintro h ⟨δ, hne⟩
    exact hne (h δ)
  · intro h δ
    cases hx : δ x <;> cases hy : δ y
    · rfl
    · exact absurd ⟨δ, by simp [hx, hy]⟩ h
    · exact absurd ⟨δ, by simp [hx, hy]⟩ h
    · rfl

/-- Undiscernability is an equivalence relation on any type. -/
theorem undiscernable_equivalence (X : Type u) : Equivalence (Undiscernable (X := X)) where
  refl _ _ := rfl
  symm h δ := (h δ).symm
  trans h₁ h₂ δ := (h₁ δ).trans (h₂ δ)

/-- Discernability coincides with separation by a map into some discrete type. -/
theorem discernable_iff_exists_discrete {X : Type u} (x y : X) :
    Discernable x y ↔ ∃ (D : Type) (_ : DecidableEq D) (f : X → D), f x ≠ f y := by
  constructor
  · rintro ⟨δ, hne⟩
    exact ⟨Bool, inferInstance, δ, hne⟩
  · rintro ⟨D, hdecD, f, hne⟩
    refine ⟨fun z => @decide (f z = f x) (hdecD (f z) (f x)), ?_⟩
    let _ := hdecD
    have hx : decide (f x = f x) = true := decide_eq_true rfl
    have hy : decide (f y = f x) = false := decide_eq_false (fun h => hne h.symm)
    dsimp only
    rw [hx, hy]
    decide

/-- On any type, classical undiscernability coincides with equality. -/
theorem undiscernable_iff_eq_of_discrete {X : Type u} (x y : X) :
    Undiscernable x y ↔ x = y := by
  classical
  constructor
  · intro h
    have heq := h (fun z => decide (z = x))
    simp only [decide_true] at heq
    exact (of_decide_eq_true heq.symm).symm
  · rintro rfl _
    rfl

/-- On any type, classical discernability coincides with inequality. -/
theorem discernable_iff_ne_of_discrete {X : Type u} (x y : X) :
    Discernable x y ↔ x ≠ y := by
  classical
  constructor
  · rintro ⟨δ, hne⟩ rfl
    exact hne rfl
  · intro hne
    refine ⟨fun z => decide (z = x), ?_⟩
    have hx : decide (x = x) = true := decide_eq_true rfl
    have hy : decide (y = x) = false := decide_eq_false (fun h => hne h.symm)
    dsimp only
    rw [hx, hy]
    decide

/-- On a discrete type, discernability is constructively decidable. -/
@[instance_reducible]
def decidableDiscernable_of_discrete {X : Type u} [DecidableEq X] (x y : X) :
    Decidable (Discernable x y) :=
  decidable_of_iff (x ≠ y) (discernable_iff_ne_of_discrete x y).symm

/-- Decidability of discernability transports constructively to undiscernability. -/
@[instance_reducible]
def decidableUndiscernable_of_decidableDiscernable {X : Type u}
    (h : ∀ x y : X, Decidable (Discernable x y)) : ∀ x y : X, Decidable (Undiscernable x y) :=
  fun x y =>
    let _ := h x y
    decidable_of_iff (¬ Discernable x y) (undiscernable_iff_not_discernable x y).symm

/-- Synthetic decidability of discernability yields synthetic decidability of undiscernability. -/
def syntheticDecidableUndiscernable_of_decidableDiscernable {X : Type u}
    (h : SyntheticDecidable (fun p : X × X => Discernable p.1 p.2)) :
    SyntheticDecidable (fun p : X × X => Undiscernable p.1 p.2) where
  dec p := !(h.dec p)
  spec p := by
    rw [undiscernable_iff_not_discernable, h.spec p]
    cases h.dec p <;> simp

/-- Satisfaction equivalence for the predicate-discerning formula `P(...) ∧ ¬ Q(...)`. -/
theorem fsat_discernRels_iff (S : FOSig.{u, v}) (P Q : S.Preds) :
    FSAT S (.conj (.atom P (fun _ => .var 0)) (.neg (.atom Q (fun _ => .var 0)))) ↔
      Discernable P Q := by
  constructor
  · rintro ⟨D, M, _, hdecM, ρ, hsat⟩
    simp only [FOForm.sat_conj, FOForm.sat_neg, FOForm.sat_atom, FOTerm.eval_var] at hsat
    let δ : S.Preds → Bool := fun R =>
      @decide ((fun _ => ρ 0) ∈ M.evalPred R) (hdecM R (fun _ => ρ 0))
    refine ⟨δ, ?_⟩
    have hP : δ P = true := by
      dsimp only [δ]
      let _ := hdecM P (fun _ => ρ 0)
      exact decide_eq_true hsat.1
    have hQ : δ Q = false := by
      dsimp only [δ]
      let _ := hdecM Q (fun _ => ρ 0)
      exact decide_eq_false hsat.2
    rw [hP, hQ]
    decide
  · rintro ⟨δ, hne⟩
    let M : FOModel S Unit :=
      { evalFunc := fun _ _ => ()
        evalPred := fun R => { _v | δ R = δ P } }
    refine ⟨Unit, M, listFiniteUnit, fun R _ => Bool.decEq (δ R) (δ P), fun _ => (), ?_⟩
    simp only [FOForm.sat_conj, FOForm.sat_neg, FOForm.sat_atom]
    exact ⟨rfl, fun h => hne h.symm⟩

/-- Decidability of `FSAT S` implies decidability of discernability on relation symbols. -/
def fsat_dec_implies_discernable_rels_dec (S : FOSig.{u, v})
    (hdec : SyntheticDecidable (FSAT S)) : ∀ P Q : S.Preds, Decidable (Discernable P Q) :=
  fun P Q =>
    let _ := hdec.toDecidablePred
    decidable_of_iff
      (FSAT S (.conj (.atom P (fun _ => .var 0)) (.neg (.atom Q (fun _ => .var 0)))))
      (fsat_discernRels_iff S P Q)

/-- Satisfaction equivalence for `P(f(...)) ∧ ¬ P(g(...))` when `P` has arity 1. -/
theorem fsat_discernSyms_iff (S : FOSig.{u, v}) (P : S.Preds) (hP : S.arPreds P = 1)
    (f g : S.Funcs) :
    FSAT S (.conj (.atom P (vec1 hP (FOTerm.func f (fun _ => .var 0))))
      (.neg (.atom P (vec1 hP (FOTerm.func g (fun _ => .var 0)))))) ↔ Discernable f g := by
  constructor
  · rintro ⟨D, M, _, hdecM, ρ, hsat⟩
    simp only [FOForm.sat_conj, FOForm.sat_neg, FOForm.sat_atom] at hsat
    have hvec : ∀ h : S.Funcs,
        (fun i : Fin (S.arPreds P) =>
          (vec1 hP (FOTerm.func h (fun _ => .var 0)) i).eval M ρ) =
          vec1 hP (M.evalFunc h (fun _ => ρ 0)) := fun h => by
      funext i
      simp only [vec1_apply, FOTerm.eval_func, FOTerm.eval_var]
    rw [hvec f, hvec g] at hsat
    let δ : S.Funcs → Bool := fun h =>
      @decide (vec1 hP (M.evalFunc h (fun _ => ρ 0)) ∈ M.evalPred P)
        (hdecM P (vec1 hP (M.evalFunc h (fun _ => ρ 0))))
    refine ⟨δ, ?_⟩
    have hf : δ f = true := by
      dsimp only [δ]
      let _ := hdecM P (vec1 hP (M.evalFunc f (fun _ => ρ 0)))
      exact decide_eq_true hsat.1
    have hg : δ g = false := by
      dsimp only [δ]
      let _ := hdecM P (vec1 hP (M.evalFunc g (fun _ => ρ 0)))
      exact decide_eq_false hsat.2
    rw [hf, hg]
    decide
  · rintro ⟨δ, hne⟩
    let M : FOModel S Bool :=
      { evalFunc := fun h _ => δ h
        evalPred := fun R => {v | ∃ i : Fin (S.arPreds R), v i = δ f} }
    have hdecM : FOModelDecidable M := fun R v =>
      (listFiniteFin (S.arPreds R)).decidableExists fun i => Bool.decEq (v i) (δ f)
    refine ⟨Bool, M, listFiniteBool, hdecM, fun _ => false, ?_⟩
    simp only [FOForm.sat_conj, FOForm.sat_neg, FOForm.sat_atom]
    have hvec : ∀ h : S.Funcs,
        (fun i : Fin (S.arPreds P) =>
          (vec1 hP (FOTerm.func h (fun _ => .var 0)) i).eval M (fun _ => false)) =
          vec1 hP (δ h) := fun h => by
      funext i
      simp only [vec1_apply, FOTerm.eval_func]
      rfl
    rw [hvec f, hvec g]
    refine ⟨⟨⟨0, by omega⟩, rfl⟩, ?_⟩
    rintro ⟨i, hgf⟩
    simp only [vec1_apply] at hgf
    exact hne hgf.symm

/-- When `S` contains a unary relation symbol, decidability of `FSAT S` implies decidability of
discernability on function symbols. -/
def fsat_dec_implies_discernable_syms_dec (S : FOSig.{u, v}) (P : S.Preds)
    (hP : S.arPreds P = 1) (hdec : SyntheticDecidable (FSAT S)) :
    ∀ f g : S.Funcs, Decidable (Discernable f g) :=
  fun f g =>
    let _ := hdec.toDecidablePred
    decidable_of_iff
      (FSAT S (.conj (.atom P (vec1 hP (FOTerm.func f (fun _ => .var 0))))
        (.neg (.atom P (vec1 hP (FOTerm.func g (fun _ => .var 0)))))))
      (fsat_discernSyms_iff S P hP f g)

/-- Characteristic map projecting `X` onto Boolean vectors indexed by a reference list `l`. -/
def discriminableMap {X : Type u} (hdec : ∀ x y : X, Decidable (Discernable x y))
    (l : List X) : X → (Fin l.length → Bool) :=
  let d := decidableUndiscernable_of_decidableDiscernable hdec
  fun x i => @decide (Undiscernable x l[i.1]) (d x l[i.1])

/-- Two elements of `l` are undiscernable if and only if they have the same `discriminableMap`
signature on `l`. -/
theorem discriminable_list {X : Type u} (hdec : ∀ x y : X, Decidable (Discernable x y))
    (l : List X) :
    ∀ r ∈ l, ∀ s ∈ l,
      Undiscernable r s ↔ discriminableMap hdec l r = discriminableMap hdec l s := by
  let d := decidableUndiscernable_of_decidableDiscernable hdec
  have heqv := undiscernable_equivalence X
  intro r _ s hs
  constructor
  · intro hrs
    funext i
    dsimp only [discriminableMap]
    let _ := d r l[i.1]
    let _ := d s l[i.1]
    refine decide_eq_decide.mpr ⟨fun hr => heqv.trans (heqv.symm hrs) hr,
      fun hs' => heqv.trans hrs hs'⟩
  · intro hmap
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hs
    have hentry := congrFun hmap ⟨i, hi⟩
    dsimp only [discriminableMap] at hentry
    let _ := d r l[i]
    let _ := d l[i] l[i]
    have hrhs : decide (Undiscernable l[i] l[i]) = true := decide_eq_true (heqv.refl _)
    rw [hrhs] at hentry
    exact of_decide_eq_true hentry

private def decEqFinBool : ∀ {k : ℕ} (f g : Fin k → Bool), Decidable (f = g)
  | 0, _, _ => isTrue (funext fun i => i.elim0)
  | _ + 1, f, g =>
    match Bool.decEq (f 0) (g 0), decEqFinBool (fun i => f i.succ) (fun i => g i.succ) with
    | isTrue h0, isTrue htail => isTrue (funext (Fin.cases h0 (fun i => congrFun htail i)))
    | isFalse hn0, _ => isFalse fun h => hn0 (congrFun h 0)
    | _, isFalse hntail => isFalse fun h => hntail (funext fun i => congrFun h i.succ)

/-- Target discrete uniform-arity-1 signature and equi-satisfiable formula produced from a
signature with decidable discernability. -/
structure DiscreteUnifOneForm (S : FOSig.{u, v}) (φ : FOForm S) : Type 1 where
  /-- Discrete target signature of uniform arity 1. -/
  S_d : FOSig.{0, 0}
  /-- Decidable equality on target function symbols. -/
  hdecF : DecidableEq S_d.Funcs
  /-- Decidable equality on target relation symbols. -/
  hdecP : DecidableEq S_d.Preds
  /-- All target function symbols have arity 1. -/
  hF1 : ∀ f, S_d.arFuncs f = 1
  /-- All target relation symbols have arity 1. -/
  hP1 : ∀ P, S_d.arPreds P = 1
  /-- Translated formula over `S_d`. -/
  ψ : FOForm S_d
  /-- Equi-satisfiability between `φ` over `S` and `ψ` over `S_d`. -/
  equiv : FSAT S φ ↔ FSAT S_d ψ

private abbrev unifOneDiscSig (mF mP : ℕ) : FOSig.{0, 0} where
  Funcs := Fin mF → Bool
  Preds := Fin mP → Bool
  arFuncs := fun _ => 1
  arPreds := fun _ => 1

private def mapUnifTerm {S : FOSig.{u, v}} (hF1 : ∀ f, S.arFuncs f = 1)
    {mF mP : ℕ} (δF : S.Funcs → (Fin mF → Bool)) :
    FOTerm S → FOTerm (unifOneDiscSig mF mP)
  | .var x => .var x
  | .func f ts => .func (δF f) (fun i => mapUnifTerm hF1 δF (ts (Fin.cast (hF1 f).symm i)))

private def mapUnifForm {S : FOSig.{u, v}} (hF1 : ∀ f, S.arFuncs f = 1)
    (hP1 : ∀ P, S.arPreds P = 1) {mF mP : ℕ}
    (δF : S.Funcs → (Fin mF → Bool)) (δP : S.Preds → (Fin mP → Bool)) :
    FOForm S → FOForm (unifOneDiscSig mF mP)
  | .bot => .bot
  | .atom P ts =>
    .atom (δP P) (fun i => mapUnifTerm hF1 δF (ts (Fin.cast (hP1 P).symm i)))
  | .bin op φ ψ => .bin op (mapUnifForm hF1 hP1 δF δP φ) (mapUnifForm hF1 hP1 δF δP ψ)
  | .quant q φ => .quant q (mapUnifForm hF1 hP1 δF δP φ)

private lemma mapUnifTerm_eval_eq {S : FOSig.{u, v}} (hF1 : ∀ f, S.arFuncs f = 1)
    {mF mP : ℕ} (δF : S.Funcs → (Fin mF → Bool)) {D : Type w}
    (M : FOModel S D) (M_d : FOModel (unifOneDiscSig mF mP) D) (lF : List S.Funcs)
    (hf : ∀ f ∈ lF, ∀ v : Fin 1 → D,
      M_d.evalFunc (δF f) v = M.evalFunc f (fun i => v (Fin.cast (hF1 f) i)))
    (ρ : ℕ → D) :
    ∀ t : FOTerm S, (∀ f ∈ t.funcs, f ∈ lF) →
      (mapUnifTerm hF1 δF t).eval M_d ρ = t.eval M ρ
  | .var _, _ => rfl
  | .func f ts, hmem => by
    have hfmem : f ∈ lF := hmem f (FOTerm.mem_funcs_func_iff.mpr (Or.inl rfl))
    simp only [mapUnifTerm, FOTerm.eval_func]
    rw [hf f hfmem]
    congr 1
    funext i
    have hsub : ∀ g ∈ (ts i).funcs, g ∈ lF := fun g hg =>
      hmem g (FOTerm.mem_funcs_func_iff.mpr (Or.inr ⟨i, hg⟩))
    have hih := mapUnifTerm_eval_eq hF1 δF M M_d lF hf ρ (ts i) hsub
    have hcast : Fin.cast (hF1 f).symm (Fin.cast (hF1 f) i) = i := Fin.ext rfl
    rw [← hih]
    congr 2

private lemma mapUnifForm_sat_iff {S : FOSig.{u, v}} (hF1 : ∀ f, S.arFuncs f = 1)
    (hP1 : ∀ P, S.arPreds P = 1) {mF mP : ℕ}
    (δF : S.Funcs → (Fin mF → Bool)) (δP : S.Preds → (Fin mP → Bool)) {D : Type w}
    (M : FOModel S D) (M_d : FOModel (unifOneDiscSig mF mP) D)
    (lF : List S.Funcs) (lP : List S.Preds)
    (hf : ∀ f ∈ lF, ∀ v : Fin 1 → D,
      M_d.evalFunc (δF f) v = M.evalFunc f (fun i => v (Fin.cast (hF1 f) i)))
    (hp : ∀ P ∈ lP, ∀ v : Fin 1 → D,
      v ∈ M_d.evalPred (δP P) ↔ (fun i => v (Fin.cast (hP1 P) i)) ∈ M.evalPred P) :
    ∀ (χ : FOForm S), (∀ f ∈ χ.funcs, f ∈ lF) → (∀ P ∈ χ.preds, P ∈ lP) →
      ∀ ρ : ℕ → D, (mapUnifForm hF1 hP1 δF δP χ).Sat M_d ρ ↔ χ.Sat M ρ
  | .bot, _, _, _ => Iff.rfl
  | .atom P ts, hfm, hpm, ρ => by
    have hPmem : P ∈ lP := hpm P (by simp)
    simp only [mapUnifForm, FOForm.sat_atom]
    rw [hp P hPmem]
    refine iff_of_eq (congrArg (· ∈ M.evalPred P) (funext fun i => ?_))
    have hsub : ∀ g ∈ (ts i).funcs, g ∈ lF := fun g hg =>
      hfm g (FOForm.mem_funcs_atom_iff.mpr ⟨i, hg⟩)
    have ht := mapUnifTerm_eval_eq hF1 δF M M_d lF hf ρ (ts i) hsub
    have hcast : Fin.cast (hP1 P).symm (Fin.cast (hP1 P) i) = i := Fin.ext rfl
    rw [← ht]
    congr 2
  | .bin op φ ψ, hfm, hpm, ρ => by
    have hφ := mapUnifForm_sat_iff hF1 hP1 δF δP M M_d lF lP hf hp φ
      (fun f h => hfm f (by simp [h])) (fun P h => hpm P (by simp [h])) ρ
    have hψ := mapUnifForm_sat_iff hF1 hP1 δF δP M M_d lF lP hf hp ψ
      (fun f h => hfm f (by simp [h])) (fun P h => hpm P (by simp [h])) ρ
    cases op with
    | imp => exact imp_congr hφ hψ
    | conj => exact and_congr hφ hψ
    | disj => exact or_congr hφ hψ
  | .quant qt φ, hfm, hpm, ρ => by
    have hstep : ∀ a : D,
        (mapUnifForm hF1 hP1 δF δP φ).Sat M_d (deBruijnExt a ρ) ↔
        φ.Sat M (deBruijnExt a ρ) := fun a =>
      mapUnifForm_sat_iff hF1 hP1 δF δP M M_d lF lP hf hp φ hfm hpm (deBruijnExt a ρ)
    cases qt with
    | all => exact forall_congr' hstep
    | ex => exact exists_congr hstep

private theorem unifOneDisc_fsat_iff (S : FOSig.{u, v})
    (hF1 : ∀ f, S.arFuncs f = 1) (hP1 : ∀ P, S.arPreds P = 1)
    (hdecF : ∀ f g : S.Funcs, Decidable (Discernable f g))
    (hdecP : ∀ P Q : S.Preds, Decidable (Discernable P Q))
    (φ : FOForm S) :
    FSAT S φ ↔
      FSAT (unifOneDiscSig φ.funcs.length φ.preds.length)
        (mapUnifForm hF1 hP1 (discriminableMap hdecF φ.funcs)
          (discriminableMap hdecP φ.preds) φ) := by
  let lF := φ.funcs
  let lP := φ.preds
  let δF := discriminableMap hdecF lF
  let δP := discriminableMap hdecP lP
  let S_d := unifOneDiscSig lF.length lP.length
  constructor
  · intro hsat
    obtain ⟨D, hdecD, M, hfin, hdecM, ρ, hsat'⟩ := fsat_iff_fsat'.mp hsat
    let _ : DecidableEq S_d.Funcs := decEqFinBool
    let _ : DecidableEq S_d.Preds := decEqFinBool
    let M_d : FOModel S_d D :=
      { evalFunc := fun y v =>
          match lF.find? (fun g => decide (δF g = y)) with
          | some g => M.evalFunc g (fun i => v (Fin.cast (hF1 g) i))
          | none => v ⟨0, Nat.zero_lt_one⟩
        evalPred := fun y =>
          {v | match lP.find? (fun Q => decide (δP Q = y)) with
               | some Q => (fun i => v (Fin.cast (hP1 Q) i)) ∈ M.evalPred Q
               | none => False} }
    have hdecM_d : FOModelDecidable M_d := fun y v => by
      dsimp only [M_d]
      cases lP.find? (fun Q => decide (δP Q = y)) with
      | none => exact isFalse id
      | some Q => exact hdecM Q _
    have hfunEq : ∀ f ∈ lF, ∀ v : Fin 1 → D,
        M_d.evalFunc (δF f) v = M.evalFunc f (fun i => v (Fin.cast (hF1 f) i)) := by
      intro f hf v
      dsimp only [M_d]
      cases hfind : lF.find? (fun g => decide (δF g = δF f)) with
      | none =>
        exfalso
        have hfalse := List.find?_eq_none.mp hfind f hf
        simp at hfalse
      | some g =>
        have hgmem : g ∈ lF := List.mem_of_find?_eq_some hfind
        have hδ : δF g = δF f :=
          of_decide_eq_true (List.find?_some (p := fun x => decide (δF x = δF f)) hfind)
        have hund : Undiscernable g f := (discriminable_list hdecF lF g hgmem f hf).mpr hδ
        let a := v ⟨0, Nat.zero_lt_one⟩
        have hvconst : ∀ (h : S.Funcs),
            (fun i : Fin (S.arFuncs h) => v (Fin.cast (hF1 h) i)) = fun _ => a := fun h => by
          funext i
          exact congrArg v (Fin.ext (by have := i.2; have := hF1 h; omega))
        dsimp only
        rw [hvconst g, hvconst f]
        by_cases heq : M.evalFunc g (fun _ => a) = M.evalFunc f (fun _ => a)
        · exact heq
        · exfalso
          let δ : S.Funcs → Bool := fun h =>
            @decide (M.evalFunc h (fun _ => a) = M.evalFunc f (fun _ => a)) (hdecD _ _)
          have hgf := hund δ
          let _ := hdecD (M.evalFunc f (fun _ => a)) (M.evalFunc f (fun _ => a))
          let _ := hdecD (M.evalFunc g (fun _ => a)) (M.evalFunc f (fun _ => a))
          have h1 : δ f = true := decide_eq_true rfl
          have h2 : δ g = false := decide_eq_false heq
          rw [h1, h2] at hgf
          cases hgf
    have hpredIff : ∀ P ∈ lP, ∀ v : Fin 1 → D,
        v ∈ M_d.evalPred (δP P) ↔ (fun i => v (Fin.cast (hP1 P) i)) ∈ M.evalPred P := by
      intro P hP v
      dsimp only [M_d]
      cases hfind : lP.find? (fun Q => decide (δP Q = δP P)) with
      | none =>
        exfalso
        have hfalse := List.find?_eq_none.mp hfind P hP
        simp at hfalse
      | some Q =>
        have hQmem : Q ∈ lP := List.mem_of_find?_eq_some hfind
        have hδ : δP Q = δP P :=
          of_decide_eq_true (List.find?_some (p := fun x => decide (δP x = δP P)) hfind)
        have hund : Undiscernable Q P := (discriminable_list hdecP lP Q hQmem P hP).mpr hδ
        let a := v ⟨0, Nat.zero_lt_one⟩
        have hvconst : ∀ (R : S.Preds),
            (fun i : Fin (S.arPreds R) => v (Fin.cast (hP1 R) i)) = fun _ => a := fun R => by
          funext i
          exact congrArg v (Fin.ext (by have := i.2; have := hP1 R; omega))
        dsimp only
        rw [Set.mem_ofPred_eq, hvconst Q, hvconst P]
        let δ : S.Preds → Bool := fun R =>
          @decide ((fun _ => a) ∈ M.evalPred R) (hdecM R (fun _ => a))
        have hQP := hund δ
        dsimp only [δ] at hQP
        let _ := hdecM Q (fun _ => a)
        let _ := hdecM P (fun _ => a)
        exact decide_eq_decide.mp hQP
    exact ⟨D, M_d, hfin, hdecM_d, ρ,
      (mapUnifForm_sat_iff hF1 hP1 δF δP M M_d lF lP hfunEq hpredIff φ
        (fun _ h => h) (fun _ h => h) ρ).mpr hsat'⟩
  · rintro ⟨D, M_d, hfin, hdecM_d, ρ, hsat'⟩
    let M : FOModel S D :=
      { evalFunc := fun f v => M_d.evalFunc (δF f) (fun i => v (Fin.cast (hF1 f).symm i))
        evalPred := fun P =>
          {v | (fun i => v (Fin.cast (hP1 P).symm i)) ∈ M_d.evalPred (δP P)} }
    have hdecM : FOModelDecidable M := fun P v => hdecM_d (δP P) _
    have hfunEq : ∀ f ∈ lF, ∀ v : Fin 1 → D,
        M_d.evalFunc (δF f) v = M.evalFunc f (fun i => v (Fin.cast (hF1 f) i)) :=
      fun f _ v => congrArg (M_d.evalFunc (δF f)) (funext fun i => congrArg v (Fin.ext rfl))
    have hpredIff : ∀ P ∈ lP, ∀ v : Fin 1 → D,
        v ∈ M_d.evalPred (δP P) ↔ (fun i => v (Fin.cast (hP1 P) i)) ∈ M.evalPred P :=
      fun P _ v => iff_of_eq
        (congrArg (· ∈ M_d.evalPred (δP P)) (funext fun i => congrArg v (Fin.ext rfl)))
    exact ⟨D, M, hfin, hdecM, ρ,
      (mapUnifForm_sat_iff hF1 hP1 δF δP M M_d lF lP hfunEq hpredIff φ
        (fun _ h => h) (fun _ h => h) ρ).mp hsat'⟩

/-- Any formula over a uniform-arity-1 signature with decidable discernability reduces to an
equi-satisfiable formula over a discrete uniform-arity-1 signature. -/
def sig_discernable_dec_to_discrete (S : FOSig.{u, v})
    (hF1 : ∀ f, S.arFuncs f = 1) (hP1 : ∀ P, S.arPreds P = 1)
    (hdecF : ∀ f g : S.Funcs, Decidable (Discernable f g))
    (hdecP : ∀ P Q : S.Preds, Decidable (Discernable P Q))
    (φ : FOForm S) : DiscreteUnifOneForm S φ where
  S_d := unifOneDiscSig φ.funcs.length φ.preds.length
  hdecF := decEqFinBool
  hdecP := decEqFinBool
  hF1 := fun _ => rfl
  hP1 := fun _ => rfl
  ψ := mapUnifForm hF1 hP1 (discriminableMap hdecF φ.funcs) (discriminableMap hdecP φ.preds) φ
  equiv := unifOneDisc_fsat_iff S hF1 hP1 hdecF hdecP φ

private def decide_fsat_full_monadic_discern (S : FOSig.{u, v}) (hmon : S.IsMonadic)
    (hdecF : ∀ f g : S.Funcs, Decidable (Discernable f g))
    (hdecP : ∀ P Q : S.Preds, Decidable (Discernable P Q))
    (φ : FOForm S) : Decidable (FSAT S φ) :=
  let r1 := fsat_monadic_to_uniform_one S hmon
  let φ₁ := r1.toFun φ
  let S_d := unifOneDiscSig φ₁.funcs.length φ₁.preds.length
  let _ : DecidableEq S_d.Funcs := decEqFinBool
  let _ : DecidableEq S_d.Preds := decEqFinBool
  let ψ := mapUnifForm (S := unifOneSig S) (fun _ => rfl) (fun _ => rfl)
    (discriminableMap hdecF φ₁.funcs) (discriminableMap hdecP φ₁.preds) φ₁
  let hmon_d : S_d.IsMonadic := ⟨fun _ => le_refl 1, fun _ => le_refl 1⟩
  let decSd := fsat_monadic_discrete_dec S_d hmon_d
  let _ := decSd.toDecidablePred
  let heqv := (r1.spec φ).trans
    (unifOneDisc_fsat_iff (unifOneSig S) (fun _ => rfl) (fun _ => rfl) hdecF hdecP φ₁)
  decidable_of_iff (FSAT S_d ψ) heqv.symm

/-- Finite satisfiability over any monadic signature with decidable discernability of function
and relation symbols is constructively decidable. -/
def fsat_full_monadic_discern (S : FOSig.{u, v}) (hmon : S.IsMonadic)
    (hdecF : ∀ f g : S.Funcs, Decidable (Discernable f g))
    (hdecP : ∀ P Q : S.Preds, Decidable (Discernable P Q)) :
    SyntheticDecidable (FSAT S) :=
  SyntheticDecidable.ofDecidablePred (decide_fsat_full_monadic_discern S hmon hdecF hdecP)

/-- Finite satisfiability over any propositional signature (all relation symbols of arity 0) with
decidable discernability of relation symbols is constructively decidable. -/
def fsat_prop_discern (S : FOSig.{u, v}) (hprop : S.IsPropositional)
    (hdecP : ∀ P Q : S.Preds, Decidable (Discernable P Q)) :
    SyntheticDecidable (FSAT S) :=
  (fsat_prop_to_empty_funcs S hprop).decidable
    (fsat_full_monadic_discern (propOnlySig S.Preds) (propOnlySig_isMonadic S.Preds)
      (fun f => Empty.elim f) hdecP)

/-! ### Section 6: Enumerability and Final Signature Classification -/

/-- Constructive enumeration of `Bool`. -/
def typeEnumBool : TypeEnum Bool where
  enum
    | 0 => some false
    | 1 => some true
    | _ => none
  complete b := by
    cases b
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩

/-- Constructive enumeration of product types `X × Y`. -/
def typeEnumProd {X : Type u} {Y : Type v} (hX : TypeEnum X) (hY : TypeEnum Y) :
    TypeEnum (X × Y) where
  enum n :=
    let (i, j) := Nat.unpair n
    match hX.enum i, hY.enum j with
    | some x, some y => some (x, y)
    | _, _ => none
  complete p := by
    obtain ⟨i, hi⟩ := hX.complete p.1
    obtain ⟨j, hj⟩ := hY.complete p.2
    refine ⟨Nat.pair i j, ?_⟩
    simp [Nat.unpair_pair, hi, hj]

private def listBound {X : Type u} (hX : TypeEnum X) : ℕ → List (List X)
  | 0 => [[]]
  | n + 1 =>
    let prev := listBound hX n
    let xs := (List.range (n + 1)).filterMap hX.enum
    prev ++ xs.flatMap fun x => prev.map (x :: ·)

private lemma listBound_mono {X : Type u} (hX : TypeEnum X) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂)
    {l : List X} (hl : l ∈ listBound hX k₁) : l ∈ listBound hX k₂ := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  induction d with
  | zero => simpa using hl
  | succ d ih =>
    rw [← Nat.add_assoc]
    simp only [listBound, List.mem_append]
    exact Or.inl (ih (Nat.le_add_right k₁ d))

private lemma listBound_complete {X : Type u} (hX : TypeEnum X) :
    ∀ l : List X, ∃ k : ℕ, l ∈ listBound hX k
  | [] => ⟨0, by simp [listBound]⟩
  | x :: xs => by
    obtain ⟨kx, hkx⟩ := hX.complete x
    obtain ⟨kxs, hkxs⟩ := listBound_complete hX xs
    refine ⟨max kx kxs + 1, ?_⟩
    simp only [listBound, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_filterMap,
      List.mem_range]
    exact Or.inr ⟨x, ⟨kx, by omega, hkx⟩, xs,
      listBound_mono hX (Nat.le_max_right kx kxs) hkxs, rfl⟩

/-- Constructive enumeration of lists `List X`. -/
def typeEnumList {X : Type u} (hX : TypeEnum X) : TypeEnum (List X) where
  enum n :=
    let (k, i) := Nat.unpair n
    (listBound hX k)[i]?
  complete l := by
    obtain ⟨k, hk⟩ := listBound_complete hX l
    obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp hk
    refine ⟨Nat.pair k i, ?_⟩
    simp only [Nat.unpair_pair, List.getElem?_eq_getElem hi, heq]

/-- Constructive data-type witness for `BPCPInstance`. -/
def dataTypeBPCPInstance : DataType BPCPInstance where
  toTypeEnum :=
    typeEnumList (typeEnumProd (typeEnumList typeEnumBool) (typeEnumList typeEnumBool))
  decEq := inferInstance

private def listFinFuns {α : Type u} (l : List α) : ∀ k : ℕ, List (Fin k → α)
  | 0 => [Fin.elim0]
  | k + 1 => l.flatMap fun x => (listFinFuns l k).map fun f => Fin.cons x f

private lemma mem_listFinFuns_iff {α : Type u} (l : List α) :
    ∀ (k : ℕ) (f : Fin k → α), f ∈ listFinFuns l k ↔ ∀ i : Fin k, f i ∈ l
  | 0, f => by
    simp only [listFinFuns, List.mem_singleton]
    exact ⟨fun _ i => i.elim0, fun _ => funext fun i => i.elim0⟩
  | k + 1, f => by
    simp only [listFinFuns, List.mem_flatMap, List.mem_map]
    constructor
    · rintro ⟨x, hx, g, hg, rfl⟩ i
      refine Fin.cases hx ?_ i
      intro j
      exact (mem_listFinFuns_iff l k g).mp hg j
    · intro h
      refine ⟨f 0, h 0, fun j => f j.succ, (mem_listFinFuns_iff l k _).mpr fun j => h j.succ, ?_⟩
      funext i
      refine Fin.cases ?_ ?_ i <;> simp

private lemma exists_fin_bound :
    ∀ {m : ℕ} (P : Fin m → ℕ → Prop),
      (∀ i a b, a ≤ b → P i a → P i b) →
      (∀ i : Fin m, ∃ k, P i k) → ∃ K : ℕ, ∀ i : Fin m, P i K
  | 0, _, _, _ => ⟨0, fun i => i.elim0⟩
  | m + 1, P, hmono, h => by
    obtain ⟨k₀, hk₀⟩ := h 0
    obtain ⟨K', hK'⟩ := exists_fin_bound (fun i : Fin m => P i.succ)
      (fun i a b hab hp => hmono i.succ a b hab hp) (fun i => h i.succ)
    refine ⟨max k₀ K', fun i => ?_⟩
    refine Fin.cases (hmono 0 k₀ (max k₀ K') (Nat.le_max_left _ _) hk₀) ?_ i
    intro j
    exact hmono j.succ K' (max k₀ K') (Nat.le_max_right _ _) (hK' j)

private def foTermBound (S : FOSig.{u, v}) (hF : TypeEnum S.Funcs) : ℕ → List (FOTerm S)
  | 0 => [.var 0]
  | n + 1 =>
    let prev := foTermBound S hF n
    let vars := (List.range (n + 2)).map FOTerm.var
    let fs := (List.range (n + 1)).filterMap hF.enum
    let apps := fs.flatMap fun f => (listFinFuns prev (S.arFuncs f)).map (FOTerm.func f)
    prev ++ vars ++ apps

private lemma foTermBound_mono (S : FOSig.{u, v}) (hF : TypeEnum S.Funcs) {k₁ k₂ : ℕ}
    (hk : k₁ ≤ k₂) {t : FOTerm S} (ht : t ∈ foTermBound S hF k₁) :
    t ∈ foTermBound S hF k₂ := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  induction d with
  | zero => simpa using ht
  | succ d ih =>
    rw [← Nat.add_assoc]
    simp only [foTermBound, List.mem_append]
    exact Or.inl (Or.inl (ih (Nat.le_add_right k₁ d)))

private lemma foTermBound_complete (S : FOSig.{u, v}) (hF : TypeEnum S.Funcs) :
    ∀ t : FOTerm S, ∃ k : ℕ, t ∈ foTermBound S hF k := by
  intro t
  induction t using FOTerm.rec with
  | var x =>
    refine ⟨x + 1, ?_⟩
    simp only [foTermBound, List.mem_append, List.mem_map, List.mem_range]
    exact Or.inl (Or.inr ⟨x, by omega, rfl⟩)
  | func f ts ih =>
    obtain ⟨kf, hkf⟩ := hF.complete f
    obtain ⟨K, hK⟩ := exists_fin_bound (fun i k => ts i ∈ foTermBound S hF k)
      (fun _ _ _ hab hm => foTermBound_mono S hF hab hm) ih
    refine ⟨max kf K + 1, ?_⟩
    simp only [foTermBound, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_filterMap,
      List.mem_range]
    refine Or.inr ⟨f, ⟨kf, by omega, hkf⟩, ts, ?_, rfl⟩
    exact (mem_listFinFuns_iff _ _ ts).mpr fun i =>
      foTermBound_mono S hF (Nat.le_max_right kf K) (hK i)

/-- Constructive enumeration of first-order terms `FOTerm S`. -/
def typeEnumFOTerm (S : FOSig.{u, v}) (hF : TypeEnum S.Funcs) : TypeEnum (FOTerm S) where
  enum n :=
    let (k, i) := Nat.unpair n
    (foTermBound S hF k)[i]?
  complete t := by
    obtain ⟨k, hk⟩ := foTermBound_complete S hF t
    obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp hk
    refine ⟨Nat.pair k i, ?_⟩
    simp only [Nat.unpair_pair, List.getElem?_eq_getElem hi, heq]

private def foFormBound (S : FOSig.{u, v}) (hF : TypeEnum S.Funcs)
    (hP : TypeEnum S.Preds) : ℕ → List (FOForm S)
  | 0 => [.bot]
  | n + 1 =>
    let prev := foFormBound S hF hP n
    let terms := foTermBound S hF n
    let ps := (List.range (n + 1)).filterMap hP.enum
    let atoms := ps.flatMap fun P => (listFinFuns terms (S.arPreds P)).map (FOForm.atom P)
    let bins := [BinOp.imp, BinOp.conj, BinOp.disj].flatMap fun op =>
      prev.flatMap fun φ => prev.map fun ψ => FOForm.bin op φ ψ
    let quants := [Quant.all, Quant.ex].flatMap fun q =>
      prev.map fun φ => FOForm.quant q φ
    prev ++ atoms ++ bins ++ quants

private lemma foFormBound_mono (S : FOSig.{u, v}) (hF : TypeEnum S.Funcs)
    (hP : TypeEnum S.Preds) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) {φ : FOForm S}
    (hφ : φ ∈ foFormBound S hF hP k₁) : φ ∈ foFormBound S hF hP k₂ := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  induction d with
  | zero => simpa using hφ
  | succ d ih =>
    rw [← Nat.add_assoc]
    simp only [foFormBound, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (ih (Nat.le_add_right k₁ d))))

private lemma foFormBound_complete (S : FOSig.{u, v}) (hF : TypeEnum S.Funcs)
    (hP : TypeEnum S.Preds) : ∀ φ : FOForm S, ∃ k : ℕ, φ ∈ foFormBound S hF hP k
  | .bot => ⟨0, by simp [foFormBound]⟩
  | .atom P ts => by
    obtain ⟨kp, hkp⟩ := hP.complete P
    have hts : ∀ i : Fin (S.arPreds P), ∃ k, ts i ∈ foTermBound S hF k :=
      fun i => foTermBound_complete S hF (ts i)
    obtain ⟨K, hK⟩ := exists_fin_bound (fun i k => ts i ∈ foTermBound S hF k)
      (fun _ _ _ hab hm => foTermBound_mono S hF hab hm) hts
    refine ⟨max kp K + 1, ?_⟩
    simp only [foFormBound, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_filterMap,
      List.mem_range]
    refine Or.inl (Or.inl (Or.inr ⟨P, ⟨kp, by omega, hkp⟩, ts, ?_, rfl⟩))
    exact (mem_listFinFuns_iff _ _ ts).mpr fun i =>
      foTermBound_mono S hF (Nat.le_max_right kp K) (hK i)
  | .bin op φ ψ => by
    obtain ⟨k₁, hk₁⟩ := foFormBound_complete S hF hP φ
    obtain ⟨k₂, hk₂⟩ := foFormBound_complete S hF hP ψ
    refine ⟨max k₁ k₂ + 1, ?_⟩
    simp only [foFormBound, List.mem_append, List.mem_flatMap, List.mem_map]
    refine Or.inl (Or.inr ⟨op, ?_, φ, foFormBound_mono S hF hP (Nat.le_max_left _ _) hk₁,
      ψ, foFormBound_mono S hF hP (Nat.le_max_right _ _) hk₂, rfl⟩)
    cases op <;> simp
  | .quant q φ => by
    obtain ⟨k, hk⟩ := foFormBound_complete S hF hP φ
    refine ⟨k + 1, ?_⟩
    simp only [foFormBound, List.mem_append, List.mem_flatMap, List.mem_map]
    refine Or.inr ⟨q, ?_, φ, hk, rfl⟩
    cases q <;> simp

/-- Constructive enumeration of first-order formulas `FOForm S`. -/
def typeEnumFOForm (S : FOSig.{u, v}) (hF : TypeEnum S.Funcs) (hP : TypeEnum S.Preds) :
    TypeEnum (FOForm S) where
  enum n :=
    let (k, i) := Nat.unpair n
    (foFormBound S hF hP k)[i]?
  complete φ := by
    obtain ⟨k, hk⟩ := foFormBound_complete S hF hP φ
    obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp hk
    refine ⟨Nat.pair k i, ?_⟩
    simp only [Nat.unpair_pair, List.getElem?_eq_getElem hi, heq]

private def decidableForallFin :
    ∀ {n : ℕ} {P : Fin n → Prop}, (∀ i : Fin n, Decidable (P i)) → Decidable (∀ i : Fin n, P i)
  | 0, _, _ => isTrue fun i => i.elim0
  | _ + 1, _, d =>
    match d 0, decidableForallFin (fun i => d i.succ) with
    | isTrue h0, isTrue htail => isTrue (Fin.cases h0 htail)
    | isFalse hn0, _ => isFalse fun h => hn0 (h 0)
    | _, isFalse hntail => isFalse fun h => hntail (fun i => h i.succ)

private lemma foTerm_func_head_inj {S : FOSig.{u, v}} {f g : S.Funcs}
    {ts₁ : Fin (S.arFuncs f) → FOTerm S} {ts₂ : Fin (S.arFuncs g) → FOTerm S}
    (h : FOTerm.func f ts₁ = FOTerm.func g ts₂) : f = g := by
  cases h; rfl

private lemma foTerm_func_args_inj {S : FOSig.{u, v}} {f : S.Funcs}
    {ts₁ ts₂ : Fin (S.arFuncs f) → FOTerm S}
    (h : FOTerm.func f ts₁ = FOTerm.func f ts₂) : ts₁ = ts₂ := by
  cases h; rfl

private lemma foForm_atom_head_inj {S : FOSig.{u, v}} {P Q : S.Preds}
    {ts₁ : Fin (S.arPreds P) → FOTerm S} {ts₂ : Fin (S.arPreds Q) → FOTerm S}
    (h : FOForm.atom P ts₁ = FOForm.atom Q ts₂) : P = Q := by
  cases h; rfl

private lemma foForm_atom_args_inj {S : FOSig.{u, v}} {P : S.Preds}
    {ts₁ ts₂ : Fin (S.arPreds P) → FOTerm S}
    (h : FOForm.atom P ts₁ = FOForm.atom P ts₂) : ts₁ = ts₂ := by
  cases h; rfl

/-- Constructive decidable equality on first-order terms `FOTerm S`. -/
@[instance_reducible]
def decidableEqFOTerm (S : FOSig.{u, v}) [DecidableEq S.Funcs] : DecidableEq (FOTerm S)
  | .var x, .var y =>
    if h : x = y then isTrue (h ▸ rfl)
    else isFalse fun he => h (FOTerm.var.inj he)
  | .var _, .func _ _ => isFalse fun h => nomatch h
  | .func _ _, .var _ => isFalse fun h => nomatch h
  | .func f ts₁, .func g ts₂ =>
    if hfg : f = g then
      let ts₂' : Fin (S.arFuncs f) → FOTerm S :=
        fun i => ts₂ (Fin.cast (congrArg S.arFuncs hfg) i)
      let _ := decidableForallFin (fun i => decidableEqFOTerm S (ts₁ i) (ts₂' i))
      decidable_of_iff (∀ i, ts₁ i = ts₂' i) (by
        subst hfg
        exact ⟨fun h => congrArg (FOTerm.func f) (funext h),
               fun h i => congrFun (foTerm_func_args_inj h) i⟩)
    else
      isFalse fun h => hfg (foTerm_func_head_inj h)

/-- Constructive decidable equality on first-order formulas `FOForm S`. -/
@[instance_reducible]
def decidableEqFOForm (S : FOSig.{u, v}) [DecidableEq S.Funcs] [DecidableEq S.Preds] :
    DecidableEq (FOForm S)
  | .bot, .bot => isTrue rfl
  | .bot, .atom _ _ => isFalse fun h => nomatch h
  | .bot, .bin _ _ _ => isFalse fun h => nomatch h
  | .bot, .quant _ _ => isFalse fun h => nomatch h
  | .atom _ _, .bot => isFalse fun h => nomatch h
  | .atom P ts₁, .atom Q ts₂ =>
    if hPQ : P = Q then
      let ts₂' : Fin (S.arPreds P) → FOTerm S :=
        fun i => ts₂ (Fin.cast (congrArg S.arPreds hPQ) i)
      let _ := decidableForallFin (fun i => decidableEqFOTerm S (ts₁ i) (ts₂' i))
      decidable_of_iff (∀ i, ts₁ i = ts₂' i) (by
        subst hPQ
        exact ⟨fun h => congrArg (FOForm.atom P) (funext h),
               fun h i => congrFun (foForm_atom_args_inj h) i⟩)
    else
      isFalse fun h => hPQ (foForm_atom_head_inj h)
  | .atom _ _, .bin _ _ _ => isFalse fun h => nomatch h
  | .atom _ _, .quant _ _ => isFalse fun h => nomatch h
  | .bin _ _ _, .bot => isFalse fun h => nomatch h
  | .bin _ _ _, .atom _ _ => isFalse fun h => nomatch h
  | .bin op₁ φ₁ ψ₁, .bin op₂ φ₂ ψ₂ =>
    match (inferInstance : Decidable (op₁ = op₂)),
          decidableEqFOForm S φ₁ φ₂, decidableEqFOForm S ψ₁ ψ₂ with
    | isTrue hop, isTrue hφ, isTrue hψ => isTrue (by subst hop; subst hφ; subst hψ; rfl)
    | isFalse hnop, _, _ => isFalse fun h => by cases h; exact hnop rfl
    | _, isFalse hnφ, _ => isFalse fun h => by cases h; exact hnφ rfl
    | _, _, isFalse hnψ => isFalse fun h => by cases h; exact hnψ rfl
  | .bin _ _ _, .quant _ _ => isFalse fun h => nomatch h
  | .quant _ _, .bot => isFalse fun h => nomatch h
  | .quant _ _, .atom _ _ => isFalse fun h => nomatch h
  | .quant _ _, .bin _ _ _ => isFalse fun h => nomatch h
  | .quant q₁ φ₁, .quant q₂ φ₂ =>
    match (inferInstance : Decidable (q₁ = q₂)), decidableEqFOForm S φ₁ φ₂ with
    | isTrue hq, isTrue hφ => isTrue (by subst hq; subst hφ; rfl)
    | isFalse hnq, _ => isFalse fun h => by cases h; exact hnq rfl
    | _, isFalse hnφ => isFalse fun h => by cases h; exact hnφ rfl

/-- Constructive data-type witness for `FOForm S` when `S.Funcs` and `S.Preds` are data types. -/
def dataTypeFOForm (S : FOSig.{u, v}) (hF : DataType S.Funcs) (hP : DataType S.Preds) :
    DataType (FOForm S) where
  toTypeEnum := typeEnumFOForm S hF.toTypeEnum hP.toTypeEnum
  decEq :=
    let _ := hF.decEq
    let _ := hP.decEq
    decidableEqFOForm S

/-- Bounded decision predicate `Q n φ` witnessing recursive enumerability of `FSAT S`. -/
def fsat_rec_enum (S : FOSig.{u, v}) [DecidableEq S.Funcs] [DecidableEq S.Preds] :
    { Q : ℕ → FOForm S → Bool // ∀ φ, FSAT S φ ↔ ∃ n, Q n φ = true } :=
  ⟨fun n φ => (fsatIn_dec S (Fin n) (listFiniteFin n)).dec φ, fun φ => by
    refine (fsat_iff_exists_fin S φ).trans ?_
    exact exists_congr fun n => (fsatIn_dec S (Fin n) (listFiniteFin n)).spec φ⟩

/-- For any signature whose function and relation symbol types are data types, `FSAT S` is
synthetically enumerable. -/
def fsat_opt_enum (S : FOSig.{u, v}) (hF : DataType S.Funcs) (hP : DataType S.Preds) :
    OptEnum (FSAT S) :=
  let _ := hF.decEq
  let _ := hP.decEq
  let eForm := typeEnumFOForm S hF.toTypeEnum hP.toTypeEnum
  let recE := fsat_rec_enum S
  { enum k :=
      let (i, n) := Nat.unpair k
      match eForm.enum i with
      | some φ => if recE.1 n φ then some φ else none
      | none => none
    spec φ := by
      constructor
      · intro hsat
        obtain ⟨i, hi⟩ := eForm.complete φ
        obtain ⟨n, hn⟩ := (recE.2 φ).mp hsat
        refine ⟨Nat.pair i n, ?_⟩
        simp [Nat.unpair_pair, hi, hn]
      · rintro ⟨k, hk⟩
        rcases hpair : Nat.unpair k with ⟨i, n⟩
        rw [hpair] at hk
        cases hi : eForm.enum i with
        | none => simp [hi] at hk
        | some ψ =>
          simp only [hi] at hk
          cases hq : recE.1 n ψ with
          | false => simp [hq] at hk
          | true =>
            simp only [hq, ↓reduceIte, Option.some.injEq] at hk
            subst hk
            exact (recE.2 ψ).mpr ⟨n, hq⟩ }

/-- Full monadic decidability of `FSAT S` when `S` is either monadic with decidable discernability
on both symbols and relations, or propositional with decidable discernability on relations. -/
def full_monadic_fol (S : FOSig.{u, v})
    (h : (PLift S.IsMonadic ×
          (∀ f g : S.Funcs, Decidable (Discernable f g)) ×
          (∀ P Q : S.Preds, Decidable (Discernable P Q))) ⊕
         (PLift S.IsPropositional ×
          (∀ P Q : S.Preds, Decidable (Discernable P Q)))) :
    SyntheticDecidable (FSAT S) :=
  match h with
  | .inl ⟨hmon, hdecF, hdecP⟩ => fsat_full_monadic_discern S hmon.down hdecF hdecP
  | .inr ⟨hprop, hdecP⟩ => fsat_prop_discern S hprop.down hdecP

/-- Relational case of Trakhtenbrot's theorem: any signature containing a relation symbol of arity
at least 2 receives a synthetic many-one reduction from `BPCP` to `FSAT S`. -/
def full_trakhtenbrot_rel (S : FOSig.{u, v}) (P : S.Preds) (hP : 2 ≤ S.arPreds P) :
    ManyOneRed BPCP (FSAT S) :=
  (((bpcp_reduces_fsateq.trans (fsateq_reduces_fsat sigBPCP .eq rfl)).trans
    (discrete_to_binary sigBPCP)).trans (fsat_rel_2_to_n hP)).trans (fsat_relN_any P rfl)

/-- Functional case of Trakhtenbrot's theorem: any signature containing a unary relation symbol and
a function symbol of arity at least 2 receives a reduction from `BPCP` to `FSAT S`. -/
def full_trakhtenbrot_fun (S : FOSig.{u, v}) (P : S.Preds) (hP : S.arPreds P = 1)
    (f : S.Funcs) (hf : 2 ≤ S.arFuncs f) : ManyOneRed BPCP (FSAT S) :=
  (((bpcp_reduces_fsateq.trans (fsateq_reduces_fsat sigBPCP .eq rfl)).trans
    (discrete_to_binary sigBPCP)).trans (fsat_rel2_to_funN_rel1 hf)).trans
    (fsat_funN_rel1_any f rfl P hP)

/-- Full Trakhtenbrot's theorem: `BPCP` reduces to `FSAT S` whenever `S` contains either a relation
of arity at least 2, or a unary relation together with a function of arity at least 2. -/
def full_trakhtenbrot (S : FOSig.{u, v})
    (h : (Σ' P : S.Preds, 2 ≤ S.arPreds P) ⊕
         ((Σ' P : S.Preds, S.arPreds P = 1) × (Σ' f : S.Funcs, 2 ≤ S.arFuncs f))) :
    ManyOneRed BPCP (FSAT S) :=
  match h with
  | .inl ⟨P, hP⟩ => full_trakhtenbrot_rel S P hP
  | .inr ⟨⟨P, hP⟩, ⟨f, hf⟩⟩ => full_trakhtenbrot_fun S P hP f hf

/-- Synthetic undecidability consequence of Trakhtenbrot's theorem: deciding `FSAT S` would
decide `BPCP`. -/
def fsat_not_decidable_of_bpcp (S : FOSig.{u, v})
    (h : (Σ' P : S.Preds, 2 ≤ S.arPreds P) ⊕
         ((Σ' P : S.Preds, S.arPreds P = 1) × (Σ' f : S.Funcs, 2 ≤ S.arFuncs f)))
    (hdec : SyntheticDecidable (FSAT S)) : SyntheticDecidable BPCP :=
  (full_trakhtenbrot S h).decidable hdec

/-- Non-co-enumerability consequence of Trakhtenbrot's theorem: enumerating `¬ FSAT S` for a
data-type signature would enumerate `¬ BPCP`. -/
def fsat_not_coenum_of_bpcp (S : FOSig.{u, v})
    (h : (Σ' P : S.Preds, 2 ≤ S.arPreds P) ⊕
         ((Σ' P : S.Preds, S.arPreds P = 1) × (Σ' f : S.Funcs, 2 ≤ S.arFuncs f)))
    (hF : DataType S.Funcs) (hP : DataType S.Preds)
    (hco : OptEnum (fun φ => ¬ FSAT S φ)) : OptEnum (fun R => ¬ BPCP R) :=
  (full_trakhtenbrot S h).not.optEnum dataTypeBPCPInstance (dataTypeFOForm S hF hP) hco

/-! ### Section 7: Undecidability of Separation Logic and Non-Vacuity Witnesses -/

/-- Synthetic many-one reduction from `FSAT' S` to `SLSAT` for any discrete signature `S`. -/
def fsat'_discrete_reduces_slsat (S : FOSig.{u, v})
    [DecidableEq S.Funcs] [DecidableEq S.Preds] :
    ManyOneRed (FSAT' S) SLSAT :=
  ((fsat'_reduces_fsat S).trans (discrete_to_binary S)).trans fsat_binary_reduces_slsat

/-- Synthetic many-one reduction from `FSAT' S` to `SLSATDisj` for any discrete signature `S`. -/
def fsat'_discrete_reduces_slsatDisj (S : FOSig.{u, v})
    [DecidableEq S.Funcs] [DecidableEq S.Preds] :
    ManyOneRed (FSAT' S) SLSATDisj :=
  ((fsat'_reduces_fsat S).trans (discrete_to_binary S)).trans fsat_binary_reduces_slsatDisj

/-- Synthetic many-one reduction `BPCP ⪯ SLSAT`. -/
def bpcp_reduces_slsat : ManyOneRed BPCP SLSAT :=
  (full_trakhtenbrot_rel binarySig () (le_refl 2)).trans fsat_binary_reduces_slsat

/-- Synthetic many-one reduction `BPCP ⪯ SLSATDisj`. -/
def bpcp_reduces_slsatDisj : ManyOneRed BPCP SLSATDisj :=
  (full_trakhtenbrot_rel binarySig () (le_refl 2)).trans fsat_binary_reduces_slsatDisj

/-- Synthetic undecidability of `SLSAT`: a decider for `SLSAT` would decide `BPCP`. -/
def slsat_not_decidable_of_bpcp (hdec : SyntheticDecidable SLSAT) : SyntheticDecidable BPCP :=
  bpcp_reduces_slsat.decidable hdec

/-- Synthetic non-co-enumerability of `SLSAT`: an enumeration of `¬ SLSAT` would enumerate
`¬ BPCP`. -/
def slsat_not_coenum_of_bpcp (hco : OptEnum (fun φ => ¬ SLSAT φ)) :
    OptEnum (fun R => ¬ BPCP R) :=
  bpcp_reduces_slsat.not.optEnum dataTypeBPCPInstance dataTypeSLForm hco

/-- Non-vacuity witness: there exists a solvable BPCP instance. -/
theorem bpcp_nonvacuous_pos : ∃ R, BPCP R :=
  ⟨[([true], [true])], [true], .base (by simp)⟩

private lemma bpcpDeriv_head_of_singleton_tf :
    ∀ {s t : List Bool}, BPCPDeriv [([true], [false])] s t →
      s.head? = some true ∧ t.head? = some false := by
  intro s t h
  induction h with
  | @base a b hab =>
    simp only [List.mem_singleton, Prod.mk.injEq] at hab
    rw [hab.1, hab.2]
    exact ⟨rfl, rfl⟩
  | @step a b u v hab _ _ =>
    simp only [List.mem_singleton, Prod.mk.injEq] at hab
    rw [hab.1, hab.2]
    exact ⟨rfl, rfl⟩

/-- Non-vacuity witness: there exists a nonempty unsolvable BPCP instance. -/
theorem bpcp_nonvacuous_neg : ∃ R, ¬ BPCP R := by
  refine ⟨[([true], [false])], ?_⟩
  rintro ⟨s, hs⟩
  have ⟨h1, h2⟩ := bpcpDeriv_head_of_singleton_tf hs
  rw [h1] at h2
  cases h2

/-- Concrete instantiation of `full_trakhtenbrot` on `binarySig`, verifying both a
satisfiable and an unsatisfiable image formula. -/
theorem full_trakhtenbrot_binarySig_nonvacuous :
    ∃ (P : binarySig.Preds) (hP : 2 ≤ binarySig.arPreds P),
      let r := full_trakhtenbrot binarySig (.inl ⟨P, hP⟩)
      (∃ R, FSAT binarySig (r.toFun R)) ∧ (∃ R, ¬ FSAT binarySig (r.toFun R)) := by
  refine ⟨(), le_refl 2, ?_⟩
  dsimp only
  obtain ⟨Rpos, hpos⟩ := bpcp_nonvacuous_pos
  obtain ⟨Rneg, hneg⟩ := bpcp_nonvacuous_neg
  let r := full_trakhtenbrot binarySig (.inl ⟨(), le_refl 2⟩)
  exact ⟨⟨Rpos, (r.spec Rpos).mp hpos⟩, ⟨Rneg, fun h => hneg ((r.spec Rneg).mpr h)⟩⟩

/-- Concrete instantiation of `full_trakhtenbrot` on `funRelSig 2`, verifying both a
satisfiable and an unsatisfiable image formula. -/
theorem full_trakhtenbrot_funRelSig2_nonvacuous :
    ∃ (P : (funRelSig 2).Preds) (hP : (funRelSig 2).arPreds P = 1)
      (f : (funRelSig 2).Funcs) (hf : 2 ≤ (funRelSig 2).arFuncs f),
      let r := full_trakhtenbrot (funRelSig 2) (.inr ⟨⟨P, hP⟩, ⟨f, hf⟩⟩)
      (∃ R, FSAT (funRelSig 2) (r.toFun R)) ∧ (∃ R, ¬ FSAT (funRelSig 2) (r.toFun R)) := by
  refine ⟨(), rfl, (), le_refl 2, ?_⟩
  dsimp only
  obtain ⟨Rpos, hpos⟩ := bpcp_nonvacuous_pos
  obtain ⟨Rneg, hneg⟩ := bpcp_nonvacuous_neg
  let r := full_trakhtenbrot (funRelSig 2) (.inr ⟨⟨(), rfl⟩, ⟨(), le_refl 2⟩⟩)
  exact ⟨⟨Rpos, (r.spec Rpos).mp hpos⟩, ⟨Rneg, fun h => hneg ((r.spec Rneg).mpr h)⟩⟩

/-- Concrete instantiation of `full_monadic_fol` on `monadicRelSig Bool`. -/
def full_monadic_fol_monadicRelBool : SyntheticDecidable (FSAT (monadicRelSig Bool)) :=
  full_monadic_fol (monadicRelSig Bool)
    (.inl ⟨⟨⟨fun f => Empty.elim f, fun _ => le_refl 1⟩⟩,
      fun f => Empty.elim f, decidableDiscernable_of_discrete⟩)

/-- Concrete instantiation of `full_monadic_fol` on `propOnlySig Bool`. -/
def full_monadic_fol_propOnlyBool : SyntheticDecidable (FSAT (propOnlySig Bool)) :=
  full_monadic_fol (propOnlySig Bool)
    (.inr ⟨⟨fun _ => rfl⟩, decidableDiscernable_of_discrete⟩)

/-- Non-vacuity check for `full_monadic_fol_monadicRelBool`: witnesses both a satisfiable and
an unsatisfiable formula over `monadicRelSig Bool`. -/
theorem full_monadic_fol_monadicRelBool_nonvacuous :
    (∃ φ, FSAT (monadicRelSig Bool) φ ∧ full_monadic_fol_monadicRelBool.dec φ = true) ∧
    (∃ φ, ¬ FSAT (monadicRelSig Bool) φ ∧ full_monadic_fol_monadicRelBool.dec φ = false) := by
  let φPos : FOForm (monadicRelSig Bool) := .atom true (fun _ => .var 0)
  have hPos : FSAT (monadicRelSig Bool) φPos := by
    let M : FOModel (monadicRelSig Bool) Unit :=
      { evalFunc := fun f => Empty.elim f
        evalPred := fun P => { _v | P = true } }
    refine ⟨Unit, M, listFiniteUnit, fun P _ => Bool.decEq P true, fun _ => (), ?_⟩
    simp [φPos, FOForm.sat_atom, M]
  have hPosDec : full_monadic_fol_monadicRelBool.dec φPos = true :=
    (full_monadic_fol_monadicRelBool.spec φPos).mp hPos
  have hNeg : ¬ FSAT (monadicRelSig Bool) .bot := by
    rintro ⟨_, _, _, _, _, hsat⟩
    exact hsat
  have hNegDec : full_monadic_fol_monadicRelBool.dec .bot = false := by
    cases h : full_monadic_fol_monadicRelBool.dec .bot
    · rfl
    · exact absurd ((full_monadic_fol_monadicRelBool.spec .bot).mpr h) hNeg
  exact ⟨⟨φPos, hPos, hPosDec⟩, ⟨.bot, hNeg, hNegDec⟩⟩

/-- Non-vacuity check for `full_monadic_fol_propOnlyBool`: witnesses both a satisfiable and
an unsatisfiable formula over `propOnlySig Bool`. -/
theorem full_monadic_fol_propOnlyBool_nonvacuous :
    (∃ φ, FSAT (propOnlySig Bool) φ ∧ full_monadic_fol_propOnlyBool.dec φ = true) ∧
    (∃ φ, ¬ FSAT (propOnlySig Bool) φ ∧ full_monadic_fol_propOnlyBool.dec φ = false) := by
  let φPos : FOForm (propOnlySig Bool) := .atom true (fun i => i.elim0)
  have hPos : FSAT (propOnlySig Bool) φPos := by
    let M : FOModel (propOnlySig Bool) Unit :=
      { evalFunc := fun f => Empty.elim f
        evalPred := fun P => { _v | P = true } }
    refine ⟨Unit, M, listFiniteUnit, fun P _ => Bool.decEq P true, fun _ => (), ?_⟩
    simp [φPos, FOForm.sat_atom, M]
  have hPosDec : full_monadic_fol_propOnlyBool.dec φPos = true :=
    (full_monadic_fol_propOnlyBool.spec φPos).mp hPos
  have hNeg : ¬ FSAT (propOnlySig Bool) .bot := by
    rintro ⟨_, _, _, _, _, hsat⟩
    exact hsat
  have hNegDec : full_monadic_fol_propOnlyBool.dec .bot = false := by
    cases h : full_monadic_fol_propOnlyBool.dec .bot
    · rfl
    · exact absurd ((full_monadic_fol_propOnlyBool.spec .bot).mpr h) hNeg
  exact ⟨⟨φPos, hPos, hPosDec⟩, ⟨.bot, hNeg, hNegDec⟩⟩

end Papers.arxiv_2104_14445
