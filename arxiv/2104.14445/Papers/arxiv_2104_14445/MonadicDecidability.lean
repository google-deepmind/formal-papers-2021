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
# Decidability of Monadic and Propositional Finite Satisfiability

This module formalizes Section 5.1 of Kirst and Larchey-Wendling (`arXiv:2104.14445v5`):
monadic and propositional first-order signatures, decidability of finite satisfiability over a fixed
finite discrete domain (`fsatIn_dec`, Lemma 5.1), characterization of discrete finite satisfiability
via `Fin n` (`fsat'_iff_exists_fin`, Lemma 5.2), decidability of unary relational monadic `FSAT`
(`fsat_monadic_rel_dec`, Lemma 5.3), elimination of unary function symbols within monadic
signatures (`fsat_monadic_remove_funcs`, Lemma 5.4), padding arity-0 symbols to uniform arity 1
(`fsat_monadic_to_uniform_one`, Fact 5.5), inter-reducibility of propositional signatures with
function-free propositional signatures (`fsat_prop_to_empty_funcs` and
`fsat_empty_funcs_to_prop`, Fact 5.6), and full decidability of discrete monadic and propositional
finite satisfiability (`full_monadic_discrete`, Theorem 5.7).

## Main declarations

- `Papers.arxiv_2104_14445.FOSig.IsMonadic`, `FOSig.IsPropositional`, `unifOneSig`,
  `monadicRelSig`, `monadic11Sig`, `propOnlySig`
- `Papers.arxiv_2104_14445.decidableFSATIn`, `fsatIn_dec` (Lemma 5.1, `FSAT_in_dec`)
- `Papers.arxiv_2104_14445.fsat'_iff_exists_fin`, `fsat_iff_exists_fin` (Lemma 5.2)
- `Papers.arxiv_2104_14445.fsat_monadic_rel_dec` (Lemma 5.3, `FSAT_MONADIC_DEC`)
- `Papers.arxiv_2104_14445.fsat_monadic_remove_funcs` (Lemma 5.4)
- `Papers.arxiv_2104_14445.fsat_monadic_to_uniform_one` (Fact 5.5)
- `Papers.arxiv_2104_14445.fsat_prop_to_empty_funcs`, `fsat_empty_funcs_to_prop` (Fact 5.6)
- `Papers.arxiv_2104_14445.fsat_monadic_discrete_dec`, `fsat_prop_discrete_dec`,
  `full_monadic_discrete` (Theorem 5.7, `FULL_MONADIC`)
-/

public section

namespace Papers.arxiv_2104_14445

universe u v w

/-! ### Monadic and Propositional Signatures -/

/-- A first-order signature is monadic if all function and relation arities are at most 1
(Section 5.1). -/
def FOSig.IsMonadic (S : FOSig.{u, v}) : Prop :=
  (∀ f : S.Funcs, S.arFuncs f ≤ 1) ∧ (∀ P : S.Preds, S.arPreds P ≤ 1)

/-- Extensional characterization of `FOSig.IsMonadic`. -/
@[simp]
lemma FOSig.isMonadic_iff (S : FOSig.{u, v}) :
    S.IsMonadic ↔ (∀ f : S.Funcs, S.arFuncs f ≤ 1) ∧ (∀ P : S.Preds, S.arPreds P ≤ 1) :=
  Iff.rfl

/-- A first-order signature is degenerate/propositional if all relation symbols have arity 0
(Section 5.1). -/
def FOSig.IsPropositional (S : FOSig.{u, v}) : Prop :=
  ∀ P : S.Preds, S.arPreds P = 0

/-- Extensional characterization of `FOSig.IsPropositional`. -/
@[simp]
lemma FOSig.isPropositional_iff (S : FOSig.{u, v}) :
    S.IsPropositional ↔ ∀ P : S.Preds, S.arPreds P = 0 :=
  Iff.rfl

/-- Signature `(S.Funcs^1; S.Preds^1)` obtained from `S` by setting all arities uniformly to 1
(Fact 5.5). -/
abbrev unifOneSig (S : FOSig.{u, v}) : FOSig.{u, v} where
  Funcs := S.Funcs
  Preds := S.Preds
  arFuncs := fun _ => 1
  arPreds := fun _ => 1

/-- Purely unary relational monadic signature `(∅; P^1)` (Lemma 5.3). -/
abbrev monadicRelSig (P : Type v) : FOSig.{0, v} where
  Funcs := Empty
  Preds := P
  arFuncs := Empty.elim
  arPreds := fun _ => 1

/-- Uniform-1 monadic signature `(Fin n; P^1)` with `n` unary functions (Lemma 5.4). -/
abbrev monadic11Sig (n : ℕ) (P : Type v) : FOSig.{0, v} where
  Funcs := Fin n
  Preds := P
  arFuncs := fun _ => 1
  arPreds := fun _ => 1

/-- Function-free propositional signature `(∅; P^0)` (Fact 5.6). -/
abbrev propOnlySig (P : Type v) : FOSig.{0, v} where
  Funcs := Empty
  Preds := P
  arFuncs := Empty.elim
  arPreds := fun _ => 0

/-- Every `propOnlySig P` is monadic. -/
lemma propOnlySig_isMonadic (P : Type v) : (propOnlySig P).IsMonadic :=
  ⟨fun f => Empty.elim f, fun _ => Nat.zero_le 1⟩

/-! ### Lemma 5.1: Decidability of `FSAT` over a Fixed Finite Discrete Domain -/

private def decEqFinFun {D : Type w} [DecidableEq D] :
    ∀ {k : ℕ} (f g : Fin k → D), Decidable (f = g)
  | 0, _, _ => isTrue (funext fun i => i.elim0)
  | _ + 1, f, g =>
    match decEq (f 0) (g 0), decEqFinFun (fun i => f i.succ) (fun i => g i.succ) with
    | isTrue h0, isTrue htail =>
      isTrue (funext (Fin.cases h0 (fun i => congrFun htail i)))
    | isFalse hn0, _ => isFalse fun heq => hn0 (congrFun heq 0)
    | _, isFalse hntail =>
      isFalse fun heq => hntail (funext fun i => congrFun heq i.succ)

private def listAllFuns {A : Type _} {B : Type _} (decA : DecidableEq A)
    (lA : List A) (lB : List B) (b₀ : B) : List (A → B) :=
  match lA with
  | [] => [fun _ => b₀]
  | a :: l =>
    lB.flatMap fun b =>
      (listAllFuns decA l lB b₀).map fun rest =>
        fun x => @ite _ (x = a) (decA x a) b (rest x)

private lemma listAllFuns_complete {A : Type _} {B : Type _} (decA : DecidableEq A)
    (lA : List A) (lB : List B) (b₀ : B) (g : A → B) (hg : ∀ a ∈ lA, g a ∈ lB) :
    ∃ f ∈ listAllFuns decA lA lB b₀, ∀ a ∈ lA, f a = g a := by
  induction lA with
  | nil => exact ⟨fun _ => b₀, by simp [listAllFuns], fun _ h => nomatch h⟩
  | cons a l ih =>
    obtain ⟨rest, hrest, hagree⟩ := ih (fun x hx => hg x (by simp [hx]))
    refine ⟨fun x => @ite _ (x = a) (decA x a) (g a) (rest x), ?_, ?_⟩
    · simp only [listAllFuns, List.mem_flatMap, List.mem_map]
      exact ⟨g a, hg a (by simp), rest, hrest, rfl⟩
    · intro x hx
      dsimp only
      cases decA x a with
      | isTrue hxa => subst hxa; rfl
      | isFalse hxa =>
        rcases List.mem_cons.mp hx with rfl | hxl
        · exact absurd rfl hxa
        · exact hagree x hxl

private def listAllDepFuns {A : Type _} {B : A → Type _} (decA : DecidableEq A)
    (listB : ∀ a : A, List (B a)) (b₀ : ∀ a : A, B a) : List A → List (∀ a : A, B a)
  | [] => [b₀]
  | a :: l =>
    (listB a).flatMap fun ba =>
      (listAllDepFuns decA listB b₀ l).map fun rest =>
        fun x => @dite _ (a = x) (decA a x) (fun h => h ▸ ba) (fun _ => rest x)

private lemma listAllDepFuns_complete {A : Type _} {B : A → Type _} (decA : DecidableEq A)
    (listB : ∀ a : A, List (B a)) (b₀ : ∀ a : A, B a) (lA : List A)
    (g : ∀ a : A, B a) (hg : ∀ a ∈ lA, g a ∈ listB a) :
    ∃ f ∈ listAllDepFuns decA listB b₀ lA, ∀ a ∈ lA, f a = g a := by
  induction lA with
  | nil => exact ⟨b₀, by simp [listAllDepFuns], fun _ h => nomatch h⟩
  | cons a l ih =>
    obtain ⟨rest, hrest, hagree⟩ := ih (fun x hx => hg x (by simp [hx]))
    refine ⟨fun x => @dite _ (a = x) (decA a x) (fun h => h ▸ g a) (fun _ => rest x), ?_, ?_⟩
    · simp only [listAllDepFuns, List.mem_flatMap, List.mem_map]
      exact ⟨g a, hg a (by simp), rest, hrest, rfl⟩
    · intro x hx
      dsimp only
      cases decA a x with
      | isTrue hax => subst hax; rfl
      | isFalse hax =>
        rcases List.mem_cons.mp hx with rfl | hxl
        · exact absurd rfl hax
        · exact hagree x hxl

private def decidableExistsMem {α : Type _} (l : List α) (p : α → Prop)
    (dp : ∀ a, Decidable (p a)) : Decidable (∃ a ∈ l, p a) :=
  match l with
  | [] => isFalse (fun ⟨_, h, _⟩ => nomatch h)
  | a :: l' =>
    match dp a, decidableExistsMem l' p dp with
    | isTrue ha, _ => isTrue ⟨a, by simp, ha⟩
    | _, isTrue hex => isTrue (by obtain ⟨b, hb, hpb⟩ := hex; exact ⟨b, by simp [hb], hpb⟩)
    | isFalse hna, isFalse hnl =>
      isFalse fun ⟨x, hx, hpx⟩ => by
        rcases List.mem_cons.mp hx with rfl | hxl
        · exact hna hpx
        · exact hnl ⟨x, hxl, hpx⟩

private def modelFromTables {S : FOSig.{u, v}} {D : Type w}
    (F : (f : S.Funcs) → (Fin (S.arFuncs f) → D) → D)
    (G : (P : S.Preds) → (Fin (S.arPreds P) → D) → Bool) : FOModel S D where
  evalFunc := F
  evalPred P := {v | G P v = true}

@[instance_reducible]
private def decidableModelFromTables {S : FOSig.{u, v}} {D : Type w}
    (F : (f : S.Funcs) → (Fin (S.arFuncs f) → D) → D)
    (G : (P : S.Preds) → (Fin (S.arPreds P) → D) → Bool) :
    FOModelDecidable (modelFromTables F G) :=
  fun P v => Bool.decEq (G P v) true

/-- Lemma 5.1 (`FSAT_in_dec`): Constructive decidability of `FSATIn S D` for a discrete signature
`S` and a finite discrete domain `D`. -/
@[instance_reducible]
def decidableFSATIn (S : FOSig.{u, v}) [DecidableEq S.Funcs] [DecidableEq S.Preds]
    (D : Type w) (hfinD : ListFinite D) [DecidableEq D] : DecidablePred (FSATIn S D) :=
  fun φ =>
    match hElems : hfinD.elems with
    | [] =>
      isFalse fun ⟨_, _, ρ, _⟩ => by
        have hmem := hfinD.complete (ρ 0)
        rw [hElems] at hmem
        exact nomatch hmem
    | d₀ :: _ =>
      let funcTableList : ∀ f : S.Funcs, List ((Fin (S.arFuncs f) → D) → D) := fun f =>
        listAllFuns decEqFinFun (hfinD.finFun (S.arFuncs f)).elems hfinD.elems d₀
      let predTableList : ∀ P : S.Preds, List ((Fin (S.arPreds P) → D) → Bool) := fun P =>
        listAllFuns decEqFinFun (hfinD.finFun (S.arPreds P)).elems [false, true] false
      let funcsModels := listAllDepFuns inferInstance funcTableList (fun _ _ => d₀) φ.funcs
      let predsModels := listAllDepFuns inferInstance predTableList (fun _ _ => false) φ.preds
      let envList := listAllFuns inferInstance φ.freeVars hfinD.elems d₀
      let dCand : Decidable (∃ F ∈ funcsModels, ∃ G ∈ predsModels, ∃ ρ ∈ envList,
          φ.Sat (modelFromTables F G) ρ) :=
        decidableExistsMem funcsModels _ fun F =>
          decidableExistsMem predsModels _ fun G =>
            decidableExistsMem envList _ fun ρ =>
              FOForm.decidableSat (modelFromTables F G) hfinD (decidableModelFromTables F G) φ ρ
      let _ := dCand
      decidable_of_iff
        (∃ F ∈ funcsModels, ∃ G ∈ predsModels, ∃ ρ ∈ envList, φ.Sat (modelFromTables F G) ρ)
        ⟨fun ⟨F, _, G, _, ρ, _, hsat⟩ =>
          ⟨modelFromTables F G, decidableModelFromTables F G, ρ, hsat⟩,
         fun ⟨M, hdec, ρ, hsat⟩ => by
          have hfuncs : ∀ f ∈ φ.funcs, M.evalFunc f ∈ funcTableList f := fun f _ => by
            obtain ⟨h, hh, hagree⟩ := listAllFuns_complete decEqFinFun
              (hfinD.finFun (S.arFuncs f)).elems hfinD.elems d₀ (M.evalFunc f)
              fun v _ => hfinD.complete _
            have heq : h = M.evalFunc f :=
              funext fun v => hagree v ((hfinD.finFun (S.arFuncs f)).complete v)
            rwa [← heq]
          obtain ⟨F, hFmem, hFagree⟩ := listAllDepFuns_complete inferInstance funcTableList
            (fun _ _ => d₀) φ.funcs M.evalFunc hfuncs
          let gPred : (P : S.Preds) → (Fin (S.arPreds P) → D) → Bool :=
            fun P v => @decide (v ∈ M.evalPred P) (hdec P v)
          have hpreds : ∀ P ∈ φ.preds, gPred P ∈ predTableList P := fun P _ => by
            obtain ⟨h, hh, hagree⟩ := listAllFuns_complete decEqFinFun
              (hfinD.finFun (S.arPreds P)).elems [false, true] false (gPred P)
              fun v _ => by cases gPred P v <;> simp
            have heq : h = gPred P :=
              funext fun v => hagree v ((hfinD.finFun (S.arPreds P)).complete v)
            rwa [← heq]
          obtain ⟨G, hGmem, hGagree⟩ := listAllDepFuns_complete inferInstance predTableList
            (fun _ _ => false) φ.preds gPred hpreds
          obtain ⟨ρ', hρmem, hρagree⟩ := listAllFuns_complete inferInstance φ.freeVars
            hfinD.elems d₀ ρ fun x _ => hfinD.complete _
          have hsat1 : φ.Sat (modelFromTables F G) ρ ↔ φ.Sat M ρ :=
            FOForm.sat_iff_of_eq_on_syms ρ
              (fun f hf => hFagree f hf)
              (fun P hP v => by
                change G P v = true ↔ v ∈ M.evalPred P
                rw [hGagree P hP]
                dsimp only [gPred]
                have := hdec P v
                simp)
          have hsat2 : φ.Sat (modelFromTables F G) ρ' ↔ φ.Sat (modelFromTables F G) ρ :=
            FOForm.sat_iff_of_eq_on_freeVars (modelFromTables F G) hρagree
          exact ⟨F, hFmem, G, hGmem, ρ', hρmem, hsat2.mpr (hsat1.mpr hsat)⟩⟩

/-- Lemma 5.1 (`FSAT_in_dec`): Synthetic decidability witness for `FSATIn S D`. -/
def fsatIn_dec (S : FOSig.{u, v}) [DecidableEq S.Funcs] [DecidableEq S.Preds]
    (D : Type w) (hfinD : ListFinite D) [DecidableEq D] : SyntheticDecidable (FSATIn S D) :=
  SyntheticDecidable.ofDecidablePred (decidableFSATIn S D hfinD)

/-! ### Lemma 5.2: Finite Discrete Satisfiability via `Fin n` -/

private def equivModel {S : FOSig.{u, v}} {D₁ D₂ : Type w}
    (M : FOModel S D₁) (e : D₁ ≃ D₂) : FOModel S D₂ where
  evalFunc f v := e (M.evalFunc f (fun i => e.symm (v i)))
  evalPred P := {v | (fun i => e.symm (v i)) ∈ M.evalPred P}

private lemma equivModel_eval_term {S : FOSig.{u, v}} {D₁ D₂ : Type w}
    (M : FOModel S D₁) (e : D₁ ≃ D₂) (ρ : ℕ → D₁) :
    ∀ t : FOTerm S, t.eval (equivModel M e) (fun x => e (ρ x)) = e (t.eval M ρ)
  | .var _ => rfl
  | .func f ts => by
    change e (M.evalFunc f (fun i => e.symm ((ts i).eval (equivModel M e) (fun x => e (ρ x))))) =
      e (M.evalFunc f (fun i => (ts i).eval M ρ))
    congr 1; congr 1; funext i
    rw [equivModel_eval_term M e ρ (ts i), e.symm_apply_apply]

private lemma equivModel_sat_iff {S : FOSig.{u, v}} {D₁ D₂ : Type w}
    (M : FOModel S D₁) (e : D₁ ≃ D₂) :
    ∀ (φ : FOForm S) (ρ : ℕ → D₁),
      φ.Sat (equivModel M e) (fun x => e (ρ x)) ↔ φ.Sat M ρ
  | .bot, _ => Iff.rfl
  | .atom P ts, ρ => by
    change (fun i => e.symm ((ts i).eval (equivModel M e) (fun x => e (ρ x)))) ∈ M.evalPred P ↔
      (fun i => (ts i).eval M ρ) ∈ M.evalPred P
    refine iff_of_eq (congrArg (· ∈ M.evalPred P) (funext fun i => ?_))
    rw [equivModel_eval_term M e ρ (ts i), e.symm_apply_apply]
  | .bin op φ ψ, ρ => by
    have hφ := equivModel_sat_iff M e φ ρ
    have hψ := equivModel_sat_iff M e ψ ρ
    cases op with
    | imp => exact imp_congr hφ hψ
    | conj => exact and_congr hφ hψ
    | disj => exact or_congr hφ hψ
  | .quant qt φ, ρ => by
    have hstep : ∀ a : D₁,
        φ.Sat (equivModel M e) (deBruijnExt (e a) (fun x => e (ρ x))) ↔
        φ.Sat M (deBruijnExt a ρ) := fun a => by
      have hfun : (fun x => e (deBruijnExt a ρ x)) =
          deBruijnExt (e a) (fun x => e (ρ x)) := by
        funext x; cases x <;> rfl
      rw [← hfun]
      exact equivModel_sat_iff M e φ (deBruijnExt a ρ)
    cases qt with
    | all =>
      exact ⟨fun h a => (hstep a).mp (h (e a)), fun h b => by
        have h' := (hstep (e.symm b)).mpr (h (e.symm b))
        rwa [e.apply_symm_apply] at h'⟩
    | ex =>
      exact ⟨fun ⟨b, hb⟩ => ⟨e.symm b, (hstep (e.symm b)).mp (by rwa [e.apply_symm_apply])⟩,
        fun ⟨a, ha⟩ => ⟨e a, (hstep a).mpr ha⟩⟩

/-- Lemma 5.2 (`fo_form_fin_discr_dec_SAT_pos`): Discrete finite satisfiability coincides with
finite satisfiability over `Fin n` for some `n : ℕ`. -/
theorem fsat'_iff_exists_fin (S : FOSig.{u, v}) (φ : FOForm S) :
    FSAT' S φ ↔ ∃ n : ℕ, FSATIn S (Fin n) φ := by
  constructor
  · rintro ⟨D, hdecD, M, hfin, hdec, ρ, hsat⟩
    let _ := hdecD
    obtain ⟨n, e⟩ := finite_discrete_equiv_fin hfin
    exact ⟨n, equivModel M e, fun P v => hdec P (fun i => e.symm (v i)), fun x => e (ρ x),
      (equivModel_sat_iff M e φ ρ).mpr hsat⟩
  · rintro ⟨n, M, hdec, ρ, hsat⟩
    exact ⟨Fin n, inferInstance, M, listFiniteFin n, hdec, ρ, hsat⟩

/-- Lemma 5.2 for `FSAT`: `FSAT S φ` holds iff `φ` has a model over `Fin n` for some `n`. -/
theorem fsat_iff_exists_fin (S : FOSig.{u, v}) (φ : FOForm S) :
    FSAT S φ ↔ ∃ n : ℕ, FSATIn S (Fin n) φ :=
  fsat_iff_fsat'.trans (fsat'_iff_exists_fin S φ)

/-- Universe-polymorphic form of Lemma 5.2. -/
theorem fsatAt_iff_exists_fin (S : FOSig.{u, v}) (φ : FOForm S) :
    FSATAt.{u, v, w} S φ ↔ ∃ n : ℕ, FSATIn S (Fin n) φ :=
  fsatAt_iff_fsat.trans (fsat_iff_exists_fin S φ)

/-! ### Lemma 5.3: Decidability of Monadic Purely Relational `FSAT` -/

private def termCastEmpty {S₁ S₂ : FOSig.{u, v}} (hEmpty : S₁.Funcs → Empty) :
    FOTerm S₁ → FOTerm S₂
  | .var x => .var x
  | .func f _ => (hEmpty f).elim

private def castFormToMonadicRel {n m : ℕ} {arF : Fin n → ℕ} {arP : Fin m → ℕ}
    (hEmpty : Fin n → Empty) (hAr : ∀ j, 1 = arP j) :
    FOForm ⟨Fin n, Fin m, arF, arP⟩ → FOForm (monadicRelSig (Fin m))
  | .bot => .bot
  | .atom j ts => .atom j (fun i => termCastEmpty hEmpty (ts (Fin.cast (hAr j) i)))
  | .bin op φ ψ =>
    .bin op (castFormToMonadicRel hEmpty hAr φ) (castFormToMonadicRel hEmpty hAr ψ)
  | .quant q φ => .quant q (castFormToMonadicRel hEmpty hAr φ)

private lemma termCastEmpty_eval {S₁ S₂ : FOSig.{u, v}} {D : Type w}
    (hEmpty : S₁.Funcs → Empty) (M₁ : FOModel S₁ D) (M₂ : FOModel S₂ D) (ρ : ℕ → D) :
    ∀ t : FOTerm S₁, (termCastEmpty hEmpty t).eval M₂ ρ = t.eval M₁ ρ
  | .var _ => rfl
  | .func f _ => (hEmpty f).elim

private lemma castFormToMonadicRel_sat_iff {n m : ℕ} {arF : Fin n → ℕ} {arP : Fin m → ℕ}
    (hEmpty : Fin n → Empty) (hAr : ∀ j, 1 = arP j) {D : Type w}
    (M₁ : FOModel ⟨Fin n, Fin m, arF, arP⟩ D) (M₂ : FOModel (monadicRelSig (Fin m)) D)
    (hpred : ∀ j (v : Fin 1 → D),
      v ∈ M₂.evalPred j ↔ (fun k => v (Fin.cast (hAr j).symm k)) ∈ M₁.evalPred j) :
    ∀ (χ : FOForm ⟨Fin n, Fin m, arF, arP⟩) (ρ : ℕ → D),
      (castFormToMonadicRel hEmpty hAr χ).Sat M₂ ρ ↔ χ.Sat M₁ ρ
  | .bot, _ => Iff.rfl
  | .atom j ts, ρ => by
    simp only [castFormToMonadicRel, FOForm.sat_atom]
    refine (hpred j _).trans (iff_of_eq (congrArg (· ∈ M₁.evalPred j) (funext fun k => ?_)))
    rw [termCastEmpty_eval hEmpty M₁ M₂ ρ]
    exact congrArg (fun i => (ts i).eval M₁ ρ) (Fin.ext rfl)
  | .bin op φ ψ, ρ => by
    have hφ := castFormToMonadicRel_sat_iff hEmpty hAr M₁ M₂ hpred φ ρ
    have hψ := castFormToMonadicRel_sat_iff hEmpty hAr M₁ M₂ hpred ψ ρ
    cases op with
    | imp => exact imp_congr hφ hψ
    | conj => exact and_congr hφ hψ
    | disj => exact or_congr hφ hψ
  | .quant qt φ, ρ => by
    have hstep := fun a : D =>
      castFormToMonadicRel_sat_iff hEmpty hAr M₁ M₂ hpred φ (deBruijnExt a ρ)
    cases qt with | all => exact forall_congr' hstep | ex => exact exists_congr hstep

private lemma fsat_finFOSig_to_monadicRelSig_iff {n m : ℕ} {arF : Fin n → ℕ} {arP : Fin m → ℕ}
    (hEmpty : Fin n → Empty) (hAr : ∀ j, 1 = arP j)
    (φ : FOForm ⟨Fin n, Fin m, arF, arP⟩) :
    FSAT ⟨Fin n, Fin m, arF, arP⟩ φ ↔
    FSAT (monadicRelSig (Fin m)) (castFormToMonadicRel hEmpty hAr φ) := by
  constructor
  · rintro ⟨D, M₁, hfin, hdec, ρ, hsat⟩
    let M₂ : FOModel (monadicRelSig (Fin m)) D :=
      { evalFunc := fun f => Empty.elim f
        evalPred := fun j => {v | (fun k => v (Fin.cast (hAr j).symm k)) ∈ M₁.evalPred j} }
    have hdec₂ : FOModelDecidable M₂ := fun j v => hdec j _
    exact ⟨D, M₂, hfin, hdec₂, ρ,
      (castFormToMonadicRel_sat_iff hEmpty hAr M₁ M₂ (fun _ _ => Iff.rfl) φ ρ).mpr hsat⟩
  · rintro ⟨D, M₂, hfin, hdec₂, ρ, hsat⟩
    let M₁ : FOModel ⟨Fin n, Fin m, arF, arP⟩ D :=
      { evalFunc := fun f => (hEmpty f).elim
        evalPred := fun j => {v | (fun i => v (Fin.cast (hAr j) i)) ∈ M₂.evalPred j} }
    have hdec₁ : FOModelDecidable M₁ := fun j v => hdec₂ j _
    refine ⟨D, M₁, hfin, hdec₁, ρ,
      (castFormToMonadicRel_sat_iff hEmpty hAr M₁ M₂ (fun j v => ?_) φ ρ).mp hsat⟩
    exact iff_of_eq (congrArg (· ∈ M₂.evalPred j) (funext fun i => congrArg v (Fin.ext rfl)))

private lemma monadicRelSig_term_eval {P : Type v} {D₁ D₂ : Type _}
    (M₁ : FOModel (monadicRelSig P) D₁) (M₂ : FOModel (monadicRelSig P) D₂)
    (q : D₁ → D₂) (ρ : ℕ → D₁) (t : FOTerm (monadicRelSig P)) :
    t.eval M₂ (fun x => q (ρ x)) = q (t.eval M₁ ρ) := by
  cases t with
  | var _ => rfl
  | func f _ => exact Empty.elim f

private lemma monadicRelSig_sat_surj {P : Type v} {D₁ D₂ : Type _}
    (M₁ : FOModel (monadicRelSig P) D₁) (M₂ : FOModel (monadicRelSig P) D₂)
    (q : D₁ → D₂) (hq : Function.Surjective q)
    (hpred : ∀ (i : P) (d : D₁), vec1 rfl (q d) ∈ M₂.evalPred i ↔ vec1 rfl d ∈ M₁.evalPred i) :
    ∀ (φ : FOForm (monadicRelSig P)) (ρ : ℕ → D₁),
      φ.Sat M₂ (fun x => q (ρ x)) ↔ φ.Sat M₁ ρ
  | .bot, _ => Iff.rfl
  | .atom i ts, ρ => by
    simp only [FOForm.sat_atom]
    have h2 : (fun k : Fin 1 => (ts k).eval M₂ (fun x => q (ρ x))) =
        vec1 rfl (q ((ts 0).eval M₁ ρ)) := by
      funext k
      have hk : k = 0 := Fin.ext (by omega)
      subst hk
      exact monadicRelSig_term_eval M₁ M₂ q ρ (ts 0)
    have h1 : (fun k : Fin 1 => (ts k).eval M₁ ρ) = vec1 rfl ((ts 0).eval M₁ ρ) := by
      funext k
      have hk : k = 0 := Fin.ext (by omega)
      subst hk
      rfl
    rw [h2, h1]
    exact hpred i ((ts 0).eval M₁ ρ)
  | .bin op φ ψ, ρ => by
    have hφ := monadicRelSig_sat_surj M₁ M₂ q hq hpred φ ρ
    have hψ := monadicRelSig_sat_surj M₁ M₂ q hq hpred ψ ρ
    cases op with
    | imp => exact imp_congr hφ hψ
    | conj => exact and_congr hφ hψ
    | disj => exact or_congr hφ hψ
  | .quant qt φ, ρ => by
    have hstep : ∀ a : D₁,
        φ.Sat M₂ (deBruijnExt (q a) (fun x => q (ρ x))) ↔ φ.Sat M₁ (deBruijnExt a ρ) := fun a => by
      have hfun : (fun x => q (deBruijnExt a ρ x)) = deBruijnExt (q a) (fun x => q (ρ x)) := by
        funext x; cases x <;> rfl
      rw [← hfun]
      exact monadicRelSig_sat_surj M₁ M₂ q hq hpred φ (deBruijnExt a ρ)
    cases qt with
    | all =>
      refine ⟨fun h a => (hstep a).mp (h (q a)), fun h b => ?_⟩
      obtain ⟨d, rfl⟩ := hq b
      exact (hstep d).mpr (h d)
    | ex =>
      refine ⟨fun ⟨b, hb⟩ => ?_, fun ⟨a, ha⟩ => ⟨q a, (hstep a).mpr ha⟩⟩
      obtain ⟨d, rfl⟩ := hq b
      exact ⟨d, (hstep d).mp hb⟩

/-- Bounded-domain characterization for `monadicRelSig (Fin m)` (`Monadic_model_bounded`,
Lemma 5.3): `ψ` is finitely satisfiable iff it is satisfiable on a Boolean subset
`{v : Fin m → Bool // b v = true}`. -/
theorem fsat_monadicRelSig_fin_iff_exists_boolSubset (m : ℕ)
    (ψ : FOForm (monadicRelSig (Fin m))) :
    FSAT (monadicRelSig (Fin m)) ψ ↔
    ∃ b : (Fin m → Bool) → Bool,
      FSATIn (monadicRelSig (Fin m)) {v : Fin m → Bool // b v = true} ψ := by
  constructor
  · rintro ⟨D, M, hfin, hdec, ρ, hsat⟩
    let q : D → (Fin m → Bool) := fun d i => @decide (vec1 rfl d ∈ M.evalPred i) (hdec i _)
    let b : (Fin m → Bool) → Bool :=
      fun v => hfin.elems.any fun d => @decide (q d = v) (decEqFinFun (q d) v)
    have hbq : ∀ d : D, b (q d) = true := fun d => by
      rw [List.any_eq_true]
      refine ⟨d, hfin.complete d, ?_⟩
      let _ := @decEqFinFun Bool inferInstance m
      simp
    let D' := {v : Fin m → Bool // b v = true}
    let q' : D → D' := fun d => ⟨q d, hbq d⟩
    have hq'_surj : Function.Surjective q' := by
      rintro ⟨v, hv⟩
      have hv' := List.any_eq_true.mp hv
      obtain ⟨d, _, hd⟩ := hv'
      let _ := @decEqFinFun Bool inferInstance m
      have hqd : q d = v := of_decide_eq_true hd
      exact ⟨d, Subtype.ext hqd⟩
    let M' : FOModel (monadicRelSig (Fin m)) D' :=
      { evalFunc := fun f => Empty.elim f
        evalPred := fun i => {v | (v 0).1 i = true} }
    have hdec' : FOModelDecidable M' := fun _ _ => inferInstance
    refine ⟨b, M', hdec', fun x => q' (ρ x), ?_⟩
    refine (monadicRelSig_sat_surj M M' q' hq'_surj (fun i d => ?_) ψ ρ).mpr hsat
    change (q d i = true) ↔ vec1 rfl d ∈ M.evalPred i
    dsimp only [q]
    have := hdec i (vec1 rfl d)
    simp
  · rintro ⟨b, M, hdec, ρ, hsat⟩
    exact ⟨{v : Fin m → Bool // b v = true}, M,
      (listFiniteBool.finFun m).subtypeBool b, hdec, ρ, hsat⟩

@[instance_reducible]
private def decidableMonadicRelFin (m : ℕ) : DecidablePred (FSAT (monadicRelSig (Fin m))) :=
  fun ψ =>
    let bList := listAllFuns decEqFinFun (listFiniteBool.finFun m).elems [false, true] false
    let _ : DecidableEq (Fin m → Bool) := decEqFinFun
    let _ : Decidable (∃ b ∈ bList, FSATIn (monadicRelSig (Fin m))
        {v : Fin m → Bool // b v = true} ψ) :=
      decidableExistsMem bList _ fun b =>
        decidableFSATIn (monadicRelSig (Fin m)) {v : Fin m → Bool // b v = true}
          ((listFiniteBool.finFun m).subtypeBool b) ψ
    decidable_of_iff (∃ b ∈ bList, FSATIn (monadicRelSig (Fin m))
        {v : Fin m → Bool // b v = true} ψ)
      (Iff.symm <| by
        rw [fsat_monadicRelSig_fin_iff_exists_boolSubset]
        constructor
        · rintro ⟨b, hb⟩
          obtain ⟨b', hbmem, hagree⟩ := listAllFuns_complete decEqFinFun
            (listFiniteBool.finFun m).elems [false, true] false b
            fun v _ => by cases b v <;> simp
          have hbeq : b' = b :=
            funext fun v => hagree v ((listFiniteBool.finFun m).complete v)
          exact ⟨b, hbeq ▸ hbmem, hb⟩
        · rintro ⟨b, _, hb⟩
          exact ⟨b, hb⟩)

/-- Lemma 5.3 (`FSAT_MONADIC_DEC`): Finite satisfiability over a discrete purely unary relational
signature `monadicRelSig P` is constructively decidable. -/
def fsat_monadic_rel_dec (P : Type v) [DecidableEq P] :
    SyntheticDecidable (FSAT (monadicRelSig P)) :=
  SyntheticDecidable.ofDecidablePred fun φ =>
    let sig := sig_discrete_to_pos φ
    let ψ := castFormToMonadicRel sig.fMap sig.arP_eq sig.formula
    let _ := decidableMonadicRelFin sig.numPreds ψ
    decidable_of_iff (FSAT (monadicRelSig (Fin sig.numPreds)) ψ)
      (sig.fsat_iff.trans (fsat_finFOSig_to_monadicRelSig_iff sig.fMap sig.arP_eq sig.formula)).symm

/-! ### Lemma 5.4: Eliminating Unary Functions inside Monadic Signatures -/

private def decompTerm {n : ℕ} {P : Type v} :
    FOTerm (monadic11Sig n P) → List (Fin n) × ℕ
  | .var x => ([], x)
  | .func f ts => let p := decompTerm (ts 0); (p.1 ++ [f], p.2)

private def termDepth {n : ℕ} {P : Type v} : FOTerm (monadic11Sig n P) → ℕ
  | .var _ => 0
  | .func _ ts => termDepth (ts 0) + 1

private def maxTermDepth {n : ℕ} {P : Type v} : FOForm (monadic11Sig n P) → ℕ
  | .bot => 0
  | .atom _ ts => termDepth (ts 0)
  | .bin _ φ ψ => max (maxTermDepth φ) (maxTermDepth ψ)
  | .quant _ φ => maxTermDepth φ

private lemma decompTerm_length_eq {n : ℕ} {P : Type v} :
    ∀ t : FOTerm (monadic11Sig n P), (decompTerm t).1.length = termDepth t
  | .var _ => rfl
  | .func _ ts => by
    simp [decompTerm, termDepth, decompTerm_length_eq (ts 0)]

private def evalWord {n : ℕ} {P : Type v} {D : Type w}
    (M : FOModel (monadic11Sig n P) D) : List (Fin n) → D → D
  | [], d => d
  | f :: w, d => evalWord M w (M.evalFunc f (vec1 rfl d))

private lemma evalWord_snoc {n : ℕ} {P : Type v} {D : Type w}
    (M : FOModel (monadic11Sig n P) D) (w : List (Fin n)) (f : Fin n) (d : D) :
    evalWord M (w ++ [f]) d = M.evalFunc f (vec1 rfl (evalWord M w d)) := by
  induction w generalizing d with
  | nil => rfl
  | cons g w ih => exact ih (M.evalFunc g (vec1 rfl d))

private lemma eval_eq_evalWord_decomp {n : ℕ} {P : Type v} {D : Type w}
    (M : FOModel (monadic11Sig n P) D) (ρ : ℕ → D) :
    ∀ t : FOTerm (monadic11Sig n P),
      t.eval M ρ = evalWord M (decompTerm t).1 (ρ (decompTerm t).2)
  | .var _ => rfl
  | .func f ts => by
    simp only [FOTerm.eval_func, decompTerm, evalWord_snoc]
    congr 1
    have hvec : (fun i : Fin 1 => (ts i).eval M ρ) = vec1 rfl ((ts 0).eval M ρ) := by
      funext i
      have hi : i = 0 := Fin.ext (by omega)
      subst hi
      rfl
    rw [hvec, eval_eq_evalWord_decomp M ρ (ts 0)]

private def wordsOfLen (n : ℕ) : ℕ → List (List (Fin n))
  | 0 => [[]]
  | k + 1 => (List.finRange n).flatMap fun f => (wordsOfLen n k).map (f :: ·)

private lemma mem_wordsOfLen_iff (n : ℕ) :
    ∀ (k : ℕ) (w : List (Fin n)), w ∈ wordsOfLen n k ↔ w.length = k
  | 0, w => by simp [wordsOfLen]
  | k + 1, w => by
    simp only [wordsOfLen, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and]
    constructor
    · rintro ⟨f, w', hw', rfl⟩
      simp [(mem_wordsOfLen_iff n k w').mp hw']
    · intro hlen
      cases w with
      | nil => simp at hlen
      | cons f w' =>
        simp only [List.length_cons, Nat.succ.injEq] at hlen
        exact ⟨f, w', (mem_wordsOfLen_iff n k w').mpr hlen, rfl⟩

private def wordsLt (n : ℕ) : ℕ → List (List (Fin n))
  | 0 => []
  | m + 1 => wordsOfLen n m ++ wordsLt n m

private lemma mem_wordsLt_iff (n : ℕ) :
    ∀ (m : ℕ) (w : List (Fin n)), w ∈ wordsLt n m ↔ w.length < m
  | 0, _ => by simp [wordsLt]
  | m + 1, w => by
    simp only [wordsLt, List.mem_append, mem_wordsOfLen_iff, mem_wordsLt_iff]
    omega

private def removeFuncsForm {n : ℕ} {P : Type v} :
    FOForm (monadic11Sig n P) → FOForm (monadicRelSig ((List (Fin n) × P) ⊕ P))
  | .bot => .bot
  | .atom r ts =>
    let p := decompTerm (ts 0)
    .atom (Sum.inl (p.1, r)) (vec1 rfl (.var p.2))
  | .bin op φ ψ => .bin op (removeFuncsForm φ) (removeFuncsForm ψ)
  | .quant q φ => .quant q (removeFuncsForm φ)

private def removeFuncsBaseAx (n : ℕ) {P : Type v} (hfinP : ListFinite P) :
    FOForm (monadicRelSig ((List (Fin n) × P) ⊕ P)) :=
  FOForm.all <| FOForm.bigConj <|
    hfinP.elems.map fun r =>
      FOForm.iff
        (.atom (Sum.inl ([], r)) (vec1 rfl (.var 0)))
        (.atom (Sum.inr r) (vec1 rfl (.var 0)))

private def removeFuncsStepAx (n : ℕ) {P : Type v} (hfinP : ListFinite P) (m : ℕ) :
    FOForm (monadicRelSig ((List (Fin n) × P) ⊕ P)) :=
  FOForm.all <| FOForm.iterEx n <| FOForm.bigConj <|
    (wordsLt n m).flatMap fun w =>
      (List.finRange n).flatMap fun f =>
        hfinP.elems.map fun r =>
          FOForm.iff
            (.atom (Sum.inl (f :: w, r)) (vec1 rfl (.var n)))
            (.atom (Sum.inl (w, r)) (vec1 rfl (.var f.1)))

private def removeFuncsRed (n : ℕ) {P : Type v} (hfinP : ListFinite P)
    (φ : FOForm (monadic11Sig n P)) :
    FOForm (monadicRelSig ((List (Fin n) × P) ⊕ P)) :=
  (removeFuncsForm φ).conj
    ((removeFuncsBaseAx n hfinP).conj (removeFuncsStepAx n hfinP (maxTermDepth φ)))

private lemma removeFuncsBaseAx_sat_iff (n : ℕ) {P : Type v} (hfinP : ListFinite P)
    {D : Type w} (M' : FOModel (monadicRelSig ((List (Fin n) × P) ⊕ P)) D) (ρ : ℕ → D) :
    (removeFuncsBaseAx n hfinP).Sat M' ρ ↔
    ∀ (x : D) (r : P),
      vec1 rfl x ∈ M'.evalPred (Sum.inl ([], r)) ↔ vec1 rfl x ∈ M'.evalPred (Sum.inr r) := by
  simp only [removeFuncsBaseAx, FOForm.sat_all, FOForm.sat_bigConj, List.mem_map,
    forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, FOForm.sat_iff]
  constructor
  · intro h x r
    exact h x r (hfinP.complete r)
  · intro h x r _
    exact h x r

private lemma removeFuncsStepAx_sat_iff (n : ℕ) {P : Type v} (hfinP : ListFinite P) (m : ℕ)
    {D : Type w} (M' : FOModel (monadicRelSig ((List (Fin n) × P) ⊕ P)) D) (ρ : ℕ → D) :
    (removeFuncsStepAx n hfinP m).Sat M' ρ ↔
    ∀ x : D, ∃ v : Fin n → D,
      ∀ w ∈ wordsLt n m, ∀ (f : Fin n) (r : P),
        vec1 rfl x ∈ M'.evalPred (Sum.inl (f :: w, r)) ↔
        vec1 rfl (v f) ∈ M'.evalPred (Sum.inl (w, r)) := by
  simp only [removeFuncsStepAx, FOForm.sat_all, FOForm.sat_iterEx, FOForm.sat_bigConj,
    List.mem_flatMap, List.mem_map, List.mem_finRange, true_and,
    forall_exists_index, and_imp]
  constructor
  · intro h x
    obtain ⟨v, hv⟩ := h x
    refine ⟨v, fun w hw f r => ?_⟩
    have hsat := hv _ w hw f r (hfinP.complete r) rfl
    simp only [FOForm.sat_iff, FOForm.sat_atom, vec1_apply, FOTerm.eval_var] at hsat
    have hxn : (fun _ : Fin 1 => prependVec v (deBruijnExt x ρ) n) = vec1 rfl x := by
      funext _
      simpa using prependVec_add v (deBruijnExt x ρ) 0
    have hvf : (fun _ : Fin 1 => prependVec v (deBruijnExt x ρ) f.1) = vec1 rfl (v f) := by
      funext _
      exact prependVec_lt v (deBruijnExt x ρ) f
    rwa [hxn, hvf] at hsat
  · intro h x
    obtain ⟨v, hv⟩ := h x
    refine ⟨v, fun _ w hw f r _ hχ => ?_⟩
    subst hχ
    simp only [FOForm.sat_iff, FOForm.sat_atom, vec1_apply, FOTerm.eval_var]
    have hxn : (fun _ : Fin 1 => prependVec v (deBruijnExt x ρ) n) = vec1 rfl x := by
      funext _
      simpa using prependVec_add v (deBruijnExt x ρ) 0
    have hvf : (fun _ : Fin 1 => prependVec v (deBruijnExt x ρ) f.1) = vec1 rfl (v f) := by
      funext _
      exact prependVec_lt v (deBruijnExt x ρ) f
    rw [hxn, hvf]
    exact hv w hw f r

private lemma removeFuncsForm_fwd_sat_iff {n : ℕ} {P : Type v} {D : Type w}
    (M : FOModel (monadic11Sig n P) D)
    (M' : FOModel (monadicRelSig ((List (Fin n) × P) ⊕ P)) D)
    (hpred : ∀ (w : List (Fin n)) (r : P) (x : D),
      vec1 rfl x ∈ M'.evalPred (Sum.inl (w, r)) ↔ vec1 rfl (evalWord M w x) ∈ M.evalPred r) :
    ∀ (χ : FOForm (monadic11Sig n P)) (ρ : ℕ → D),
      (removeFuncsForm χ).Sat M' ρ ↔ χ.Sat M ρ
  | .bot, _ => Iff.rfl
  | .atom r ts, ρ => by
    simp only [removeFuncsForm, FOForm.sat_atom, vec1_apply, FOTerm.eval_var]
    have h1 : (fun _ : Fin 1 => ρ (decompTerm (ts 0)).2) =
        vec1 rfl (ρ (decompTerm (ts 0)).2) := rfl
    have h2 : (fun i : Fin 1 => (ts i).eval M ρ) = vec1 rfl ((ts 0).eval M ρ) := by
      funext i
      have hi : i = 0 := Fin.ext (by omega)
      subst hi
      rfl
    rw [h1, h2, eval_eq_evalWord_decomp M ρ (ts 0)]
    exact hpred (decompTerm (ts 0)).1 r (ρ (decompTerm (ts 0)).2)
  | .bin op φ ψ, ρ => by
    have hφ := removeFuncsForm_fwd_sat_iff M M' hpred φ ρ
    have hψ := removeFuncsForm_fwd_sat_iff M M' hpred ψ ρ
    cases op with
    | imp => exact imp_congr hφ hψ
    | conj => exact and_congr hφ hψ
    | disj => exact or_congr hφ hψ
  | .quant qt φ, ρ => by
    have hstep := fun a : D => removeFuncsForm_fwd_sat_iff M M' hpred φ (deBruijnExt a ρ)
    cases qt with | all => exact forall_congr' hstep | ex => exact exists_congr hstep

private def stepPred (n : ℕ) {P : Type v} (hfinP : ListFinite P) (m : ℕ) {D : Type w}
    (M' : FOModel (monadicRelSig ((List (Fin n) × P) ⊕ P)) D) (hdec' : FOModelDecidable M')
    (x : D) (v : Fin n → D) : Bool :=
  @decide
    (∀ w ∈ wordsLt n m, ∀ f ∈ List.finRange n, ∀ r ∈ hfinP.elems,
      vec1 rfl x ∈ M'.evalPred (Sum.inl (f :: w, r)) ↔
      vec1 rfl (v f) ∈ M'.evalPred (Sum.inl (w, r)))
    (decidableForallMem (wordsLt n m) _ fun _ =>
      decidableForallMem (List.finRange n) _ fun _ =>
        decidableForallMem hfinP.elems _ fun _ =>
          decidableIff (hdec' _ _) (hdec' _ _))

private lemma stepPred_eq_true_iff (n : ℕ) {P : Type v} (hfinP : ListFinite P) (m : ℕ) {D : Type w}
    (M' : FOModel (monadicRelSig ((List (Fin n) × P) ⊕ P)) D) (hdec' : FOModelDecidable M')
    (x : D) (v : Fin n → D) :
    stepPred n hfinP m M' hdec' x v = true ↔
    ∀ w ∈ wordsLt n m, ∀ (f : Fin n) (r : P),
      vec1 rfl x ∈ M'.evalPred (Sum.inl (f :: w, r)) ↔
      vec1 rfl (v f) ∈ M'.evalPred (Sum.inl (w, r)) := by
  simp only [stepPred, decide_eq_true_eq]
  exact ⟨fun h w hw f r => h w hw f (List.mem_finRange f) r (hfinP.complete r),
    fun h w hw f _ r _ => h w hw f r⟩

private def chooseVec (n : ℕ) {P : Type v} (hfinP : ListFinite P) (m : ℕ) {D : Type w}
    (hfinD : ListFinite D) (M' : FOModel (monadicRelSig ((List (Fin n) × P) ⊕ P)) D)
    (hdec' : FOModelDecidable M') (d₀ : D) (x : D) : Fin n → D :=
  ((hfinD.finFun n).elems.find? (stepPred n hfinP m M' hdec' x)).getD (fun _ => d₀)

private lemma chooseVec_spec (n : ℕ) {P : Type v} (hfinP : ListFinite P) (m : ℕ) {D : Type w}
    (hfinD : ListFinite D) (M' : FOModel (monadicRelSig ((List (Fin n) × P) ⊕ P)) D)
    (hdec' : FOModelDecidable M') (d₀ : D) (x : D)
    (hex : ∃ v : Fin n → D, ∀ w ∈ wordsLt n m, ∀ (f : Fin n) (r : P),
      vec1 rfl x ∈ M'.evalPred (Sum.inl (f :: w, r)) ↔
      vec1 rfl (v f) ∈ M'.evalPred (Sum.inl (w, r))) :
    ∀ w ∈ wordsLt n m, ∀ (f : Fin n) (r : P),
      vec1 rfl x ∈ M'.evalPred (Sum.inl (f :: w, r)) ↔
      vec1 rfl (chooseVec n hfinP m hfinD M' hdec' d₀ x f) ∈ M'.evalPred (Sum.inl (w, r)) := by
  obtain ⟨v, hv⟩ := hex
  have hvtrue : stepPred n hfinP m M' hdec' x v = true :=
    (stepPred_eq_true_iff n hfinP m M' hdec' x v).mpr hv
  cases hfind : (hfinD.finFun n).elems.find? (stepPred n hfinP m M' hdec' x) with
  | none =>
    have hnone := List.find?_eq_none.mp hfind v ((hfinD.finFun n).complete v)
    exact absurd hvtrue hnone
  | some v₀ =>
    have hsome : stepPred n hfinP m M' hdec' x v₀ = true := List.find?_some hfind
    have hchoose : chooseVec n hfinP m hfinD M' hdec' d₀ x = v₀ := by
      simp [chooseVec, hfind]
    rw [hchoose]
    exact (stepPred_eq_true_iff n hfinP m M' hdec' x v₀).mp hsome

private lemma removeFuncsForm_bwd_word_iff {n : ℕ} {P : Type v} {D : Type w} (m : ℕ)
    (M : FOModel (monadic11Sig n P) D)
    (M' : FOModel (monadicRelSig ((List (Fin n) × P) ⊕ P)) D)
    (hbase : ∀ (x : D) (r : P),
      vec1 rfl x ∈ M'.evalPred (Sum.inl ([], r)) ↔ vec1 rfl x ∈ M.evalPred r)
    (hstep : ∀ (x : D) (w : List (Fin n)), w.length < m → ∀ (f : Fin n) (r : P),
      vec1 rfl x ∈ M'.evalPred (Sum.inl (f :: w, r)) ↔
      vec1 rfl (M.evalFunc f (vec1 rfl x)) ∈ M'.evalPred (Sum.inl (w, r))) :
    ∀ (w : List (Fin n)), w.length ≤ m → ∀ (r : P) (x : D),
      vec1 rfl x ∈ M'.evalPred (Sum.inl (w, r)) ↔ vec1 rfl (evalWord M w x) ∈ M.evalPred r
  | [], _, r, x => hbase x r
  | f :: w', hlen, r, x => by
    have hwlt : w'.length < m := by simp only [List.length_cons] at hlen; omega
    have hwle : w'.length ≤ m := Nat.le_of_lt hwlt
    exact (hstep x w' hwlt f r).trans
      (removeFuncsForm_bwd_word_iff m M M' hbase hstep w' hwle r (M.evalFunc f (vec1 rfl x)))

private lemma removeFuncsForm_bwd_sat_iff {n : ℕ} {P : Type v} {D : Type w} (m : ℕ)
    (M : FOModel (monadic11Sig n P) D)
    (M' : FOModel (monadicRelSig ((List (Fin n) × P) ⊕ P)) D)
    (hword : ∀ (w : List (Fin n)), w.length ≤ m → ∀ (r : P) (x : D),
      vec1 rfl x ∈ M'.evalPred (Sum.inl (w, r)) ↔ vec1 rfl (evalWord M w x) ∈ M.evalPred r) :
    ∀ (χ : FOForm (monadic11Sig n P)) (_ : maxTermDepth χ ≤ m) (ρ : ℕ → D),
      (removeFuncsForm χ).Sat M' ρ ↔ χ.Sat M ρ
  | .bot, _, _ => Iff.rfl
  | .atom r ts, hm, ρ => by
    simp only [removeFuncsForm, FOForm.sat_atom, vec1_apply, FOTerm.eval_var]
    have hlen : (decompTerm (ts 0)).1.length ≤ m := by
      rw [decompTerm_length_eq]; exact hm
    have h1 : (fun _ : Fin 1 => ρ (decompTerm (ts 0)).2) =
        vec1 rfl (ρ (decompTerm (ts 0)).2) := rfl
    have h2 : (fun i : Fin 1 => (ts i).eval M ρ) = vec1 rfl ((ts 0).eval M ρ) := by
      funext i
      have hi : i = 0 := Fin.ext (by omega)
      subst hi
      rfl
    rw [h1, h2, eval_eq_evalWord_decomp M ρ (ts 0)]
    exact hword (decompTerm (ts 0)).1 hlen r (ρ (decompTerm (ts 0)).2)
  | .bin op φ ψ, hm, ρ => by
    simp only [maxTermDepth] at hm
    have hφ := removeFuncsForm_bwd_sat_iff m M M' hword φ (le_trans (le_max_left _ _) hm) ρ
    have hψ := removeFuncsForm_bwd_sat_iff m M M' hword ψ (le_trans (le_max_right _ _) hm) ρ
    cases op with
    | imp => exact imp_congr hφ hψ
    | conj => exact and_congr hφ hψ
    | disj => exact or_congr hφ hψ
  | .quant qt φ, hm, ρ => by
    have hstep := fun a : D =>
      removeFuncsForm_bwd_sat_iff m M M' hword φ hm (deBruijnExt a ρ)
    cases qt with | all => exact forall_congr' hstep | ex => exact exists_congr hstep

/-- Lemma 5.4 (`FSAT_MONADIC_11_FSAT_MONADIC_1`): Function symbols can be eliminated inside
uniform-1 monadic signatures via a synthetic many-one reduction. -/
def fsat_monadic_remove_funcs (n : ℕ) {P : Type v} (hfinP : ListFinite P) :
    ManyOneRed (FSAT (monadic11Sig n P))
      (FSAT (monadicRelSig ((List (Fin n) × P) ⊕ P))) where
  toFun := removeFuncsRed n hfinP
  spec φ := by
    constructor
    · rintro ⟨D, M, hfin, hdec, ρ, hsat⟩
      let M' : FOModel (monadicRelSig ((List (Fin n) × P) ⊕ P)) D :=
        { evalFunc := fun f => Empty.elim f
          evalPred := fun
            | Sum.inl (w, r) => {v | vec1 rfl (evalWord M w (v 0)) ∈ M.evalPred r}
            | Sum.inr r => M.evalPred r }
      have hdec' : FOModelDecidable M' := fun
        | Sum.inl (w, r), v => hdec r (vec1 rfl (evalWord M w (v 0)))
        | Sum.inr r, v => hdec r v
      refine ⟨D, M', hfin, hdec', ρ, ?_⟩
      simp only [removeFuncsRed, FOForm.sat_conj]
      refine ⟨?_, ?_, ?_⟩
      · exact (removeFuncsForm_fwd_sat_iff M M' (fun w r x => Iff.rfl) φ ρ).mpr hsat
      · rw [removeFuncsBaseAx_sat_iff]
        intro x r
        exact Iff.rfl
      · rw [removeFuncsStepAx_sat_iff]
        intro x
        exact ⟨fun f => M.evalFunc f (vec1 rfl x), fun _ _ _ _ => Iff.rfl⟩
    · rintro ⟨D, M', hfin, hdec', ρ, hsat⟩
      simp only [removeFuncsRed, FOForm.sat_conj] at hsat
      rcases hsat with ⟨hsatForm, hsatBase, hsatStep⟩
      rw [removeFuncsBaseAx_sat_iff] at hsatBase
      rw [removeFuncsStepAx_sat_iff] at hsatStep
      let cvec := chooseVec n hfinP (maxTermDepth φ) hfin M' hdec' (ρ 0)
      let M : FOModel (monadic11Sig n P) D :=
        { evalFunc := fun f v => cvec (v 0) f
          evalPred := fun r => M'.evalPred (Sum.inr r) }
      have hdec : FOModelDecidable M := fun r v => hdec' (Sum.inr r) v
      have hword := removeFuncsForm_bwd_word_iff (maxTermDepth φ) M M' hsatBase
        (fun x w hw f r =>
          chooseVec_spec n hfinP (maxTermDepth φ) hfin M' hdec' (ρ 0) x (hsatStep x) w
            ((mem_wordsLt_iff n (maxTermDepth φ) w).mpr hw) f r)
      exact ⟨D, M, hfin, hdec, ρ,
        (removeFuncsForm_bwd_sat_iff (maxTermDepth φ) M M' hword φ (le_refl _) ρ).mp hsatForm⟩

/-! ### Fact 5.5: Padding Arity-0 Symbols to Uniform Arity 1 -/

private def padTerm {S : FOSig.{u, v}} (hmon : S.IsMonadic) (x₀ : ℕ) :
    ℕ → FOTerm S → FOTerm (unifOneSig S)
  | _, .var x => .var x
  | d, .func f ts =>
    if _ : S.arFuncs f = 0 then
      .func f (vec1 rfl (.var (d + x₀)))
    else
      have h1 : S.arFuncs f = 1 := by have := hmon.1 f; omega
      .func f (fun i => padTerm hmon x₀ d (ts (Fin.cast h1.symm i)))

private def padForm {S : FOSig.{u, v}} (hmon : S.IsMonadic) (x₀ : ℕ) :
    ℕ → FOForm S → FOForm (unifOneSig S)
  | _, .bot => .bot
  | d, .atom P ts =>
    if _ : S.arPreds P = 0 then
      .atom P (vec1 rfl (.var (d + x₀)))
    else
      have h1 : S.arPreds P = 1 := by have := hmon.2 P; omega
      .atom P (fun i => padTerm hmon x₀ d (ts (Fin.cast h1.symm i)))
  | d, .bin op φ ψ => .bin op (padForm hmon x₀ d φ) (padForm hmon x₀ d ψ)
  | d, .quant qt φ => .quant qt (padForm hmon x₀ (d + 1) φ)

private def padModelFwd {S : FOSig.{u, v}} (hmon : S.IsMonadic) {D : Type w}
    (M : FOModel S D) : FOModel (unifOneSig S) D where
  evalFunc f v :=
    if h0 : S.arFuncs f = 0 then
      M.evalFunc f (fun i => (Fin.cast h0 i).elim0)
    else
      have h1 : S.arFuncs f = 1 := by have := hmon.1 f; omega
      M.evalFunc f (fun j => v (Fin.cast h1 j))
  evalPred P :=
    if h0 : S.arPreds P = 0 then
      {_v | (fun i => (Fin.cast h0 i).elim0) ∈ M.evalPred P}
    else
      have h1 : S.arPreds P = 1 := by have := hmon.2 P; omega
      {v | (fun j => v (Fin.cast h1 j)) ∈ M.evalPred P}

@[instance_reducible]
private def decidablePadModelFwd {S : FOSig.{u, v}} (hmon : S.IsMonadic) {D : Type w}
    {M : FOModel S D} (hdec : FOModelDecidable M) :
    FOModelDecidable (padModelFwd hmon M) := by
  intro P v
  by_cases h0 : S.arPreds P = 0
  · simp only [padModelFwd, h0, ↓reduceDIte]
    exact hdec P _
  · simp only [padModelFwd, h0, ↓reduceDIte]
    exact hdec P _

private lemma padModelFwd_evalFunc_zero {S : FOSig.{u, v}} (hmon : S.IsMonadic) {D : Type w}
    (M : FOModel S D) {f : S.Funcs} (h0 : S.arFuncs f = 0) (v : Fin 1 → D) :
    (padModelFwd hmon M).evalFunc f v = M.evalFunc f (fun i => (Fin.cast h0 i).elim0) := by
  simp [padModelFwd, h0]

private lemma padModelFwd_evalFunc_ne {S : FOSig.{u, v}} (hmon : S.IsMonadic) {D : Type w}
    (M : FOModel S D) {f : S.Funcs} (h0 : S.arFuncs f ≠ 0) (v : Fin 1 → D) :
    (padModelFwd hmon M).evalFunc f v =
      M.evalFunc f (fun j => v (Fin.cast (by have := hmon.1 f; omega) j)) := by
  simp [padModelFwd, h0]

private lemma padModelFwd_evalPred_zero {S : FOSig.{u, v}} (hmon : S.IsMonadic) {D : Type w}
    (M : FOModel S D) {P : S.Preds} (h0 : S.arPreds P = 0) (v : Fin 1 → D) :
    v ∈ (padModelFwd hmon M).evalPred P ↔ (fun i => (Fin.cast h0 i).elim0) ∈ M.evalPred P := by
  simp [padModelFwd, h0]

private lemma padModelFwd_evalPred_ne {S : FOSig.{u, v}} (hmon : S.IsMonadic) {D : Type w}
    (M : FOModel S D) {P : S.Preds} (h0 : S.arPreds P ≠ 0) (v : Fin 1 → D) :
    v ∈ (padModelFwd hmon M).evalPred P ↔
      (fun j => v (Fin.cast (by have := hmon.2 P; omega) j)) ∈ M.evalPred P := by
  simp [padModelFwd, h0]

private lemma padTerm_fwd_eval {S : FOSig.{u, v}} (hmon : S.IsMonadic) (x₀ : ℕ) {D : Type w}
    (M : FOModel S D) :
    ∀ (d : ℕ) (ρ : ℕ → D) (t : FOTerm S),
      (padTerm hmon x₀ d t).eval (padModelFwd hmon M) ρ = t.eval M ρ
  | _, _, .var _ => rfl
  | d, ρ, .func f ts => by
    simp only [padTerm, FOTerm.eval_func]
    by_cases h0 : S.arFuncs f = 0
    · simp only [h0, ↓reduceDIte, FOTerm.eval_func]
      rw [padModelFwd_evalFunc_zero hmon M h0]
      exact congrArg (M.evalFunc f) (funext fun i => (Fin.cast h0 i).elim0)
    · simp only [h0, ↓reduceDIte, FOTerm.eval_func]
      rw [padModelFwd_evalFunc_ne hmon M h0]
      refine congrArg (M.evalFunc f) (funext fun j => ?_)
      rw [padTerm_fwd_eval hmon x₀ M d ρ]
      exact congrArg (fun i => (ts i).eval M ρ) (Fin.ext rfl)

private lemma padForm_fwd_sat_iff {S : FOSig.{u, v}} (hmon : S.IsMonadic) (x₀ : ℕ) {D : Type w}
    (M : FOModel S D) :
    ∀ (d : ℕ) (ρ : ℕ → D) (φ : FOForm S),
      (padForm hmon x₀ d φ).Sat (padModelFwd hmon M) ρ ↔ φ.Sat M ρ
  | _, _, .bot => Iff.rfl
  | d, ρ, .atom P ts => by
    simp only [padForm, FOForm.sat_atom]
    by_cases h0 : S.arPreds P = 0
    · simp only [h0, ↓reduceDIte, FOForm.sat_atom]
      rw [padModelFwd_evalPred_zero hmon M h0]
      exact iff_of_eq (congrArg (· ∈ M.evalPred P) (funext fun i => (Fin.cast h0 i).elim0))
    · simp only [h0, ↓reduceDIte, FOForm.sat_atom]
      rw [padModelFwd_evalPred_ne hmon M h0]
      refine iff_of_eq (congrArg (· ∈ M.evalPred P) (funext fun j => ?_))
      rw [padTerm_fwd_eval hmon x₀ M d ρ]
      exact congrArg (fun i => (ts i).eval M ρ) (Fin.ext rfl)
  | d, ρ, .bin op φ ψ => by
    have hφ := padForm_fwd_sat_iff hmon x₀ M d ρ φ
    have hψ := padForm_fwd_sat_iff hmon x₀ M d ρ ψ
    cases op with
    | imp => exact imp_congr hφ hψ
    | conj => exact and_congr hφ hψ
    | disj => exact or_congr hφ hψ
  | d, ρ, .quant qt φ => by
    have hstep := fun a : D => padForm_fwd_sat_iff hmon x₀ M (d + 1) (deBruijnExt a ρ) φ
    cases qt with | all => exact forall_congr' hstep | ex => exact exists_congr hstep

private def padModelBwd {S : FOSig.{u, v}} (hmon : S.IsMonadic) {D : Type w}
    (M' : FOModel (unifOneSig S) D) (d₀ : D) : FOModel S D where
  evalFunc f v :=
    if _ : S.arFuncs f = 0 then
      M'.evalFunc f (vec1 rfl d₀)
    else
      have h1 : S.arFuncs f = 1 := by have := hmon.1 f; omega
      M'.evalFunc f (fun i => v (Fin.cast h1.symm i))
  evalPred P :=
    if _ : S.arPreds P = 0 then
      {_v | vec1 rfl d₀ ∈ M'.evalPred P}
    else
      have h1 : S.arPreds P = 1 := by have := hmon.2 P; omega
      {v | (fun i => v (Fin.cast h1.symm i)) ∈ M'.evalPred P}

@[instance_reducible]
private def decidablePadModelBwd {S : FOSig.{u, v}} (hmon : S.IsMonadic) {D : Type w}
    {M' : FOModel (unifOneSig S) D} (hdec' : FOModelDecidable M') (d₀ : D) :
    FOModelDecidable (padModelBwd hmon M' d₀) := by
  intro P v
  by_cases h0 : S.arPreds P = 0
  · simp only [padModelBwd, h0, ↓reduceDIte]
    exact hdec' P _
  · simp only [padModelBwd, h0, ↓reduceDIte]
    exact hdec' P _

private lemma padTerm_bwd_eval {S : FOSig.{u, v}} (hmon : S.IsMonadic) (x₀ : ℕ) {D : Type w}
    (M' : FOModel (unifOneSig S) D) (d₀ : D) :
    ∀ (d : ℕ) (ρ : ℕ → D), ρ (d + x₀) = d₀ → ∀ t : FOTerm S,
      (padTerm hmon x₀ d t).eval M' ρ = t.eval (padModelBwd hmon M' d₀) ρ
  | _, _, _, .var _ => rfl
  | d, ρ, hρ, .func f ts => by
    simp only [padTerm, FOTerm.eval_func]
    by_cases h0 : S.arFuncs f = 0
    · simp only [h0, ↓reduceDIte]
      change M'.evalFunc f _ = (padModelBwd hmon M' d₀).evalFunc f _
      simp only [padModelBwd, h0, ↓reduceDIte]
      refine congrArg (M'.evalFunc f) (funext fun _ => ?_)
      simpa [vec1] using hρ
    · simp only [h0, ↓reduceDIte]
      change M'.evalFunc f _ = (padModelBwd hmon M' d₀).evalFunc f _
      simp only [padModelBwd, h0, ↓reduceDIte]
      refine congrArg (M'.evalFunc f) (funext fun i => ?_)
      exact padTerm_bwd_eval hmon x₀ M' d₀ d ρ hρ _

private lemma padForm_bwd_sat_iff {S : FOSig.{u, v}} (hmon : S.IsMonadic) (x₀ : ℕ) {D : Type w}
    (M' : FOModel (unifOneSig S) D) (d₀ : D) :
    ∀ (d : ℕ) (ρ : ℕ → D), ρ (d + x₀) = d₀ → ∀ φ : FOForm S,
      (padForm hmon x₀ d φ).Sat M' ρ ↔ φ.Sat (padModelBwd hmon M' d₀) ρ
  | _, _, _, .bot => Iff.rfl
  | d, ρ, hρ, .atom P ts => by
    simp only [padForm, FOForm.sat_atom]
    by_cases h0 : S.arPreds P = 0
    · simp only [h0, ↓reduceDIte]
      change _ ∈ M'.evalPred P ↔ _ ∈ (padModelBwd hmon M' d₀).evalPred P
      simp only [padModelBwd, h0, ↓reduceDIte, Set.mem_ofPred_eq]
      refine iff_of_eq (congrArg (· ∈ M'.evalPred P) (funext fun _ => ?_))
      simpa [vec1] using hρ
    · simp only [h0, ↓reduceDIte]
      change _ ∈ M'.evalPred P ↔ _ ∈ (padModelBwd hmon M' d₀).evalPred P
      simp only [padModelBwd, h0, ↓reduceDIte, Set.mem_ofPred_eq]
      refine iff_of_eq (congrArg (· ∈ M'.evalPred P) (funext fun i => ?_))
      exact padTerm_bwd_eval hmon x₀ M' d₀ d ρ hρ _
  | d, ρ, hρ, .bin op φ ψ => by
    have hφ := padForm_bwd_sat_iff hmon x₀ M' d₀ d ρ hρ φ
    have hψ := padForm_bwd_sat_iff hmon x₀ M' d₀ d ρ hρ ψ
    cases op with
    | imp => exact imp_congr hφ hψ
    | conj => exact and_congr hφ hψ
    | disj => exact or_congr hφ hψ
  | d, ρ, hρ, .quant qt φ => by
    have hstep : ∀ a : D,
        (padForm hmon x₀ (d + 1) φ).Sat M' (deBruijnExt a ρ) ↔
        φ.Sat (padModelBwd hmon M' d₀) (deBruijnExt a ρ) := fun a => by
      apply padForm_bwd_sat_iff hmon x₀ M' d₀ (d + 1) (deBruijnExt a ρ)
      have heq : d + 1 + x₀ = (d + x₀) + 1 := by omega
      rw [heq, deBruijnExt_succ, hρ]
    cases qt with | all => exact forall_congr' hstep | ex => exact exists_congr hstep

/-- Fact 5.5 (`FSAT_FULL_MONADIC_FSAT_11`): Any monadic signature reduces to its uniform-1 version
`unifOneSig S`. -/
def fsat_monadic_to_uniform_one (S : FOSig.{u, v}) (hmon : S.IsMonadic) :
    ManyOneRed (FSAT S) (FSAT (unifOneSig S)) where
  toFun φ := padForm hmon φ.maxFreeVar 0 φ
  spec φ := by
    constructor
    · rintro ⟨D, M, hfin, hdec, ρ, hsat⟩
      exact ⟨D, padModelFwd hmon M, hfin, decidablePadModelFwd hmon hdec, ρ,
        (padForm_fwd_sat_iff hmon φ.maxFreeVar M 0 ρ φ).mpr hsat⟩
    · rintro ⟨D, M', hfin, hdec', ρ, hsat⟩
      refine ⟨D, padModelBwd hmon M' (ρ φ.maxFreeVar), hfin,
        decidablePadModelBwd hmon hdec' (ρ φ.maxFreeVar), ρ, ?_⟩
      exact (padForm_bwd_sat_iff hmon φ.maxFreeVar M' (ρ φ.maxFreeVar) 0 ρ
        (by rw [Nat.zero_add]) φ).mp hsat

/-! ### Fact 5.6: Inter-Reducibility of Propositional Signatures -/

private def propToEmptyForm {S : FOSig.{u, v}} :
    FOForm S → FOForm (propOnlySig S.Preds)
  | .bot => .bot
  | .atom P _ => .atom P (fun i => i.elim0)
  | .bin op φ ψ => .bin op (propToEmptyForm φ) (propToEmptyForm ψ)
  | .quant q φ => .quant q (propToEmptyForm φ)

private def emptyToPropForm {S : FOSig.{u, v}} (hprop : S.IsPropositional) :
    FOForm (propOnlySig S.Preds) → FOForm S
  | .bot => .bot
  | .atom P _ => .atom P (fun i => (Fin.cast (hprop P) i).elim0)
  | .bin op φ ψ => .bin op (emptyToPropForm hprop φ) (emptyToPropForm hprop ψ)
  | .quant q φ => .quant q (emptyToPropForm hprop φ)

private def propToEmptyModel {S : FOSig.{u, v}} (hprop : S.IsPropositional) {D : Type w}
    (M : FOModel S D) : FOModel (propOnlySig S.Preds) D where
  evalFunc := fun f => Empty.elim f
  evalPred P := {v | (fun i => v (Fin.cast (hprop P) i)) ∈ M.evalPred P}

@[instance_reducible]
private def decidablePropToEmptyModel {S : FOSig.{u, v}} (hprop : S.IsPropositional) {D : Type w}
    {M : FOModel S D} (hdec : FOModelDecidable M) :
    FOModelDecidable (propToEmptyModel hprop M) :=
  fun P v => hdec P (fun i => v (Fin.cast (hprop P) i))

private lemma propToEmptyForm_sat_iff {S : FOSig.{u, v}} (hprop : S.IsPropositional) {D : Type w}
    (M : FOModel S D) :
    ∀ (φ : FOForm S) (ρ : ℕ → D),
      (propToEmptyForm φ).Sat (propToEmptyModel hprop M) ρ ↔ φ.Sat M ρ
  | .bot, _ => Iff.rfl
  | .atom P _, _ => by
    simp only [propToEmptyForm, FOForm.sat_atom]
    dsimp only [propToEmptyModel]
    exact iff_of_eq (congrArg (· ∈ M.evalPred P) (funext fun i => (Fin.cast (hprop P) i).elim0))
  | .bin op φ ψ, ρ => by
    have hφ := propToEmptyForm_sat_iff hprop M φ ρ
    have hψ := propToEmptyForm_sat_iff hprop M ψ ρ
    cases op with
    | imp => exact imp_congr hφ hψ
    | conj => exact and_congr hφ hψ
    | disj => exact or_congr hφ hψ
  | .quant qt φ, ρ => by
    have hstep := fun a : D => propToEmptyForm_sat_iff hprop M φ (deBruijnExt a ρ)
    cases qt with | all => exact forall_congr' hstep | ex => exact exists_congr hstep

private def emptyToPropModel {S : FOSig.{u, v}} (hprop : S.IsPropositional) {D : Type w}
    (M' : FOModel (propOnlySig S.Preds) D) (d₀ : D) : FOModel S D where
  evalFunc _ _ := d₀
  evalPred P := {v | (fun i => v (Fin.cast (hprop P).symm i)) ∈ M'.evalPred P}

@[instance_reducible]
private def decidableEmptyToPropModel {S : FOSig.{u, v}} (hprop : S.IsPropositional) {D : Type w}
    {M' : FOModel (propOnlySig S.Preds) D} (hdec' : FOModelDecidable M') (d₀ : D) :
    FOModelDecidable (emptyToPropModel hprop M' d₀) :=
  fun P v => hdec' P (fun i => v (Fin.cast (hprop P).symm i))

private lemma emptyToPropForm_sat_iff {S : FOSig.{u, v}} (hprop : S.IsPropositional) {D : Type w}
    (M' : FOModel (propOnlySig S.Preds) D) (d₀ : D) :
    ∀ (ψ : FOForm (propOnlySig S.Preds)) (ρ : ℕ → D),
      (emptyToPropForm hprop ψ).Sat (emptyToPropModel hprop M' d₀) ρ ↔ ψ.Sat M' ρ
  | .bot, _ => Iff.rfl
  | .atom P _, _ => by
    simp only [emptyToPropForm, FOForm.sat_atom]
    dsimp only [emptyToPropModel]
    exact iff_of_eq (congrArg (· ∈ M'.evalPred P) (funext fun i => i.elim0))
  | .bin op φ ψ, ρ => by
    have hφ := emptyToPropForm_sat_iff hprop M' d₀ φ ρ
    have hψ := emptyToPropForm_sat_iff hprop M' d₀ ψ ρ
    cases op with
    | imp => exact imp_congr hφ hψ
    | conj => exact and_congr hφ hψ
    | disj => exact or_congr hφ hψ
  | .quant qt φ, ρ => by
    have hstep := fun a : D => emptyToPropForm_sat_iff hprop M' d₀ φ (deBruijnExt a ρ)
    cases qt with | all => exact forall_congr' hstep | ex => exact exists_congr hstep

/-- Fact 5.6(1) (`FSAT_PROP_FSAT_x0`): Any propositional signature reduces to its function-free
counterpart `propOnlySig S.Preds`. -/
def fsat_prop_to_empty_funcs (S : FOSig.{u, v}) (hprop : S.IsPropositional) :
    ManyOneRed (FSAT S) (FSAT (propOnlySig S.Preds)) where
  toFun := propToEmptyForm
  spec φ := by
    constructor
    · rintro ⟨D, M, hfin, hdec, ρ, hsat⟩
      exact ⟨D, propToEmptyModel hprop M, hfin, decidablePropToEmptyModel hprop hdec, ρ,
        (propToEmptyForm_sat_iff hprop M φ ρ).mpr hsat⟩
    · rintro ⟨D, M', hfin, hdec', ρ, hsat⟩
      let M : FOModel S D :=
        { evalFunc := fun _ _ => ρ 0
          evalPred := fun P => {v | (fun i => v (Fin.cast (hprop P).symm i)) ∈ M'.evalPred P} }
      have hdec : FOModelDecidable M := fun P v => hdec' P (fun i => v (Fin.cast (hprop P).symm i))
      refine ⟨D, M, hfin, hdec, ρ, ?_⟩
      have hsat' : (propToEmptyForm φ).Sat (propToEmptyModel hprop M) ρ := by
        refine (FOForm.sat_iff_of_eq_on_syms (M₁ := propToEmptyModel hprop M) (M₂ := M') ρ
          (fun f => Empty.elim f) (fun P _ v => ?_)).mpr hsat
        change _ ∈ M'.evalPred P ↔ v ∈ M'.evalPred P
        exact iff_of_eq (congrArg (· ∈ M'.evalPred P) (funext fun i => i.elim0))
      exact (propToEmptyForm_sat_iff hprop M φ ρ).mp hsat'

/-- Fact 5.6(2) (`FSAT_x0_FSAT_PROP`): `propOnlySig S.Preds` reduces back to `S` when `S` is
propositional. -/
def fsat_empty_funcs_to_prop (S : FOSig.{u, v}) (hprop : S.IsPropositional) :
    ManyOneRed (FSAT (propOnlySig S.Preds)) (FSAT S) where
  toFun := emptyToPropForm hprop
  spec ψ := by
    constructor
    · rintro ⟨D, M', hfin, hdec', ρ, hsat⟩
      exact ⟨D, emptyToPropModel hprop M' (ρ 0), hfin,
        decidableEmptyToPropModel hprop hdec' (ρ 0), ρ,
        (emptyToPropForm_sat_iff hprop M' (ρ 0) ψ ρ).mpr hsat⟩
    · rintro ⟨D, M, hfin, hdec, ρ, hsat⟩
      let M' : FOModel (propOnlySig S.Preds) D :=
        { evalFunc := fun f => Empty.elim f
          evalPred := fun P => {v | (fun i => v (Fin.cast (hprop P) i)) ∈ M.evalPred P} }
      have hdec' : FOModelDecidable M' := fun P v => hdec P (fun i => v (Fin.cast (hprop P) i))
      refine ⟨D, M', hfin, hdec', ρ, ?_⟩
      have hsat' : (emptyToPropForm hprop ψ).Sat (emptyToPropModel hprop M' (ρ 0)) ρ := by
        refine (FOForm.sat_iff_of_eq_on_syms
          (M₁ := emptyToPropModel hprop M' (ρ 0)) (M₂ := M) ρ
          (fun f hf => by
            exfalso
            have : ∀ (χ : FOForm (propOnlySig S.Preds)),
                f ∈ (emptyToPropForm hprop χ).funcs → False := by
              intro χ hχ
              induction χ with
              | bot => simp [emptyToPropForm] at hχ
              | atom Q _ =>
                simp only [emptyToPropForm, FOForm.mem_funcs_atom_iff] at hχ
                obtain ⟨i, _⟩ := hχ
                exact (Fin.cast (hprop Q) i).elim0
              | bin _ χ₁ χ₂ ih₁ ih₂ =>
                simp only [emptyToPropForm, FOForm.funcs_bin, List.mem_append] at hχ
                rcases hχ with h1 | h2 <;> [exact ih₁ h1; exact ih₂ h2]
              | quant _ χ₁ ih₁ =>
                exact ih₁ hχ
            exact this ψ hf)
          (fun P _ v => by
            change _ ∈ M.evalPred P ↔ v ∈ M.evalPred P
            exact iff_of_eq (congrArg (· ∈ M.evalPred P)
              (funext fun i => (Fin.cast (hprop P) i).elim0)))).mpr hsat
      exact (emptyToPropForm_sat_iff hprop M' (ρ 0) ψ ρ).mp hsat'

/-! ### Theorem 5.7: Full Decidability of Discrete Monadic and Propositional `FSAT` -/

private def termToMonadic11 {n m : ℕ} {arF : Fin n → ℕ} {arP : Fin m → ℕ}
    (hArF : ∀ i, 1 = arF i) :
    FOTerm ⟨Fin n, Fin m, arF, arP⟩ → FOTerm (monadic11Sig n (Fin m))
  | .var x => .var x
  | .func f ts => .func f (fun i => termToMonadic11 hArF (ts (Fin.cast (hArF f) i)))

private def formToMonadic11 {n m : ℕ} {arF : Fin n → ℕ} {arP : Fin m → ℕ}
    (hArF : ∀ i, 1 = arF i) (hArP : ∀ j, 1 = arP j) :
    FOForm ⟨Fin n, Fin m, arF, arP⟩ → FOForm (monadic11Sig n (Fin m))
  | .bot => .bot
  | .atom j ts =>
    .atom j (fun i => termToMonadic11 hArF (ts (Fin.cast (hArP j) i)))
  | .bin op φ ψ =>
    .bin op (formToMonadic11 hArF hArP φ) (formToMonadic11 hArF hArP ψ)
  | .quant qt φ => .quant qt (formToMonadic11 hArF hArP φ)

private lemma termToMonadic11_eval {n m : ℕ} {arF : Fin n → ℕ} {arP : Fin m → ℕ}
    (hArF : ∀ i, 1 = arF i) {D : Type w}
    (M₁ : FOModel ⟨Fin n, Fin m, arF, arP⟩ D) (M₂ : FOModel (monadic11Sig n (Fin m)) D)
    (hfunc : ∀ f (v : Fin 1 → D),
      M₂.evalFunc f v = M₁.evalFunc f (fun k => v (Fin.cast (hArF f).symm k)))
    (ρ : ℕ → D) :
    ∀ t : FOTerm ⟨Fin n, Fin m, arF, arP⟩,
      (termToMonadic11 hArF t).eval M₂ ρ = t.eval M₁ ρ
  | .var _ => rfl
  | .func f ts => by
    simp only [termToMonadic11, FOTerm.eval_func]
    rw [hfunc f]
    refine congrArg (M₁.evalFunc f) (funext fun k => ?_)
    rw [termToMonadic11_eval hArF M₁ M₂ hfunc ρ]
    exact congrArg (fun i => (ts i).eval M₁ ρ) (Fin.ext rfl)

private lemma formToMonadic11_sat_iff {n m : ℕ} {arF : Fin n → ℕ} {arP : Fin m → ℕ}
    (hArF : ∀ i, 1 = arF i) (hArP : ∀ j, 1 = arP j) {D : Type w}
    (M₁ : FOModel ⟨Fin n, Fin m, arF, arP⟩ D) (M₂ : FOModel (monadic11Sig n (Fin m)) D)
    (hfunc : ∀ f (v : Fin 1 → D),
      M₂.evalFunc f v = M₁.evalFunc f (fun k => v (Fin.cast (hArF f).symm k)))
    (hpred : ∀ j (v : Fin 1 → D),
      v ∈ M₂.evalPred j ↔ (fun k => v (Fin.cast (hArP j).symm k)) ∈ M₁.evalPred j) :
    ∀ (χ : FOForm ⟨Fin n, Fin m, arF, arP⟩) (ρ : ℕ → D),
      (formToMonadic11 hArF hArP χ).Sat M₂ ρ ↔ χ.Sat M₁ ρ
  | .bot, _ => Iff.rfl
  | .atom j ts, ρ => by
    simp only [formToMonadic11, FOForm.sat_atom]
    refine (hpred j _).trans (iff_of_eq (congrArg (· ∈ M₁.evalPred j) (funext fun k => ?_)))
    rw [termToMonadic11_eval hArF M₁ M₂ hfunc ρ]
    exact congrArg (fun i => (ts i).eval M₁ ρ) (Fin.ext rfl)
  | .bin op φ ψ, ρ => by
    have hφ := formToMonadic11_sat_iff hArF hArP M₁ M₂ hfunc hpred φ ρ
    have hψ := formToMonadic11_sat_iff hArF hArP M₁ M₂ hfunc hpred ψ ρ
    cases op with
    | imp => exact imp_congr hφ hψ
    | conj => exact and_congr hφ hψ
    | disj => exact or_congr hφ hψ
  | .quant qt φ, ρ => by
    have hstep := fun a : D =>
      formToMonadic11_sat_iff hArF hArP M₁ M₂ hfunc hpred φ (deBruijnExt a ρ)
    cases qt with | all => exact forall_congr' hstep | ex => exact exists_congr hstep

private lemma fsat_finFOSig_iff_monadic11 {n m : ℕ} {arF : Fin n → ℕ} {arP : Fin m → ℕ}
    (hArF : ∀ i, 1 = arF i) (hArP : ∀ j, 1 = arP j)
    (φ : FOForm ⟨Fin n, Fin m, arF, arP⟩) :
    FSAT ⟨Fin n, Fin m, arF, arP⟩ φ ↔
    FSAT (monadic11Sig n (Fin m)) (formToMonadic11 hArF hArP φ) := by
  constructor
  · rintro ⟨D, M₁, hfin, hdec₁, ρ, hsat⟩
    let M₂ : FOModel (monadic11Sig n (Fin m)) D :=
      { evalFunc := fun f v => M₁.evalFunc f (fun k => v (Fin.cast (hArF f).symm k))
        evalPred := fun j => {v | (fun k => v (Fin.cast (hArP j).symm k)) ∈ M₁.evalPred j} }
    have hdec₂ : FOModelDecidable M₂ := fun j v => hdec₁ j _
    exact ⟨D, M₂, hfin, hdec₂, ρ,
      (formToMonadic11_sat_iff hArF hArP M₁ M₂ (fun _ _ => rfl) (fun _ _ => Iff.rfl) φ ρ).mpr
        hsat⟩
  · rintro ⟨D, M₂, hfin, hdec₂, ρ, hsat⟩
    let M₁ : FOModel ⟨Fin n, Fin m, arF, arP⟩ D :=
      { evalFunc := fun f v => M₂.evalFunc f (fun i => v (Fin.cast (hArF f) i))
        evalPred := fun j => {v | (fun i => v (Fin.cast (hArP j) i)) ∈ M₂.evalPred j} }
    have hdec₁ : FOModelDecidable M₁ := fun j v => hdec₂ j _
    refine ⟨D, M₁, hfin, hdec₁, ρ,
      (formToMonadic11_sat_iff hArF hArP M₁ M₂ (fun f v => ?_) (fun j v => ?_) φ ρ).mp hsat⟩
    · exact congrArg (M₂.evalFunc f) (funext fun i => congrArg v (Fin.ext rfl))
    · exact iff_of_eq (congrArg (· ∈ M₂.evalPred j) (funext fun i => congrArg v (Fin.ext rfl)))

/-- Theorem 5.7 (monadic case, `FULL_MONADIC`): Finite satisfiability over any discrete monadic
signature `S` is constructively decidable. -/
def fsat_monadic_discrete_dec (S : FOSig.{u, v}) [DecidableEq S.Funcs] [DecidableEq S.Preds]
    (hmon : S.IsMonadic) : SyntheticDecidable (FSAT S) where
  dec φ :=
    let φ₁ := (fsat_monadic_to_uniform_one S hmon).toFun φ
    let sig := sig_discrete_to_pos φ₁
    let ψ := formToMonadic11 sig.arF_eq sig.arP_eq sig.formula
    let γ := (fsat_monadic_remove_funcs sig.numFuncs (listFiniteFin sig.numPreds)).toFun ψ
    (fsat_monadic_rel_dec ((List (Fin sig.numFuncs) × Fin sig.numPreds) ⊕ Fin sig.numPreds)).dec γ
  spec φ := by
    dsimp only
    let r1 := fsat_monadic_to_uniform_one S hmon
    let φ₁ := r1.toFun φ
    let sig := sig_discrete_to_pos φ₁
    let ψ := formToMonadic11 sig.arF_eq sig.arP_eq sig.formula
    let r2 := fsat_monadic_remove_funcs sig.numFuncs (listFiniteFin sig.numPreds)
    let decRel := fsat_monadic_rel_dec
      ((List (Fin sig.numFuncs) × Fin sig.numPreds) ⊕ Fin sig.numPreds)
    exact (r1.spec φ).trans <| sig.fsat_iff.trans <|
      (fsat_finFOSig_iff_monadic11 sig.arF_eq sig.arP_eq sig.formula).trans <|
      (r2.spec ψ).trans (decRel.spec (r2.toFun ψ))

/-- Theorem 5.7 (propositional case, `FULL_MONADIC`): Finite satisfiability over any signature `S`
with discrete relation symbols of arity 0 is constructively decidable. -/
def fsat_prop_discrete_dec (S : FOSig.{u, v}) [DecidableEq S.Preds]
    (hprop : S.IsPropositional) : SyntheticDecidable (FSAT S) :=
  (fsat_prop_to_empty_funcs S hprop).decidable
    (fsat_monadic_discrete_dec (propOnlySig S.Preds) (propOnlySig_isMonadic S.Preds))

/-- Theorem 5.7 (`FULL_MONADIC`, `thm:monadic_fol`): Finite satisfiability over a discrete signature
`S` is constructively decidable whenever `S` is monadic or propositional. -/
def full_monadic_discrete (S : FOSig.{u, v}) [DecidableEq S.Funcs] [DecidableEq S.Preds]
    (h : PLift S.IsMonadic ⊕ PLift S.IsPropositional) : SyntheticDecidable (FSAT S) :=
  match h with
  | .inl hmon => fsat_monadic_discrete_dec S hmon.down
  | .inr hprop => fsat_prop_discrete_dec S hprop.down

end Papers.arxiv_2104_14445
