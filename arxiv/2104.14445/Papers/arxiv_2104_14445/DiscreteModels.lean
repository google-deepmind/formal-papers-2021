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
import all «Papers».arxiv_2104_14445.FirstOrder

/-!
# Discrete Finite Models, Quotienting, and Signature Finiteness

This module formalizes Sections 4.1, 4.2, and Lemma 4.8 of Kirst and Larchey-Wendling
(`arXiv:2104.14445v5`):
bounded first-order indistinguishability (`foIndist`, Definition 4.1), its bisimulation operator
(`fomOpF`, `fomOpP`, `fomOp`, Fact 4.2) and Kleene greatest fixpoint (`fomBisim`, Theorems
4.3–4.5), constructively quotienting finite models onto discrete domains `Fin n` (`FSAT ↔ FSAT'`,
Theorem 4.6) and un-interpreting equality (`FSATEQ ⪯ FSAT`, Theorem 4.7), and compressing
discrete signatures to finite positional signatures `(Fin n; Fin m)` (Lemma 4.8).

## Main declarations

- `Papers.arxiv_2104_14445.foIndist` (Definition 4.1, `fo_bisimilar`)
- `Papers.arxiv_2104_14445.fomOpF`, `fomOpP`, `fomOp`, `fomBisim` (Fact 4.2)
- `Papers.arxiv_2104_14445.fom_eq_fol_characterization` (Theorem 4.3)
- `Papers.arxiv_2104_14445.fom_eq_finite` (Theorem 4.4)
- `Papers.arxiv_2104_14445.decidableFoIndist`, `fo_bisimilar_dec_congr` (Theorem 4.5)
- `Papers.arxiv_2104_14445.quotModel`, `quotient_fsat`, `fsatAt_iff_fsat'`, `fsat_iff_fsat'`,
  `fsatAt_iff_fsat`, `fsat_reduces_fsat'`, `fsat'_reduces_fsat` (Theorem 4.6)
- `Papers.arxiv_2104_14445.folCongruence`, `fsateq_reduces_fsat` (Theorem 4.7)
- `Papers.arxiv_2104_14445.FinSigForm`, `sig_discrete_to_pos` (Lemma 4.8)
-/

public section

namespace Papers.arxiv_2104_14445

universe u v w

/-! ### Section 4.1: Bounded First-Order Indistinguishability and Bisimulation -/

/-- Bounded first-order indistinguishability up to function list `lf` and predicate list `lp`
(Definition 4.1, `fo_bisimilar`). -/
def foIndist {S : FOSig.{u, v}} {D : Type w} (M : FOModel S D)
    (lf : List S.Funcs) (lp : List S.Preds) (x y : D) : Prop :=
  ∀ (φ : FOForm S), (∀ f ∈ φ.funcs, f ∈ lf) → (∀ P ∈ φ.preds, P ∈ lp) →
    ∀ ρ : ℕ → D, φ.Sat M (deBruijnExt x ρ) ↔ φ.Sat M (deBruijnExt y ρ)

/-- Extensional characterization of `foIndist`. -/
lemma foIndist_iff {S : FOSig.{u, v}} {D : Type w} {M : FOModel S D}
    {lf : List S.Funcs} {lp : List S.Preds} {x y : D} :
    foIndist M lf lp x y ↔
    ∀ (φ : FOForm S), (∀ f ∈ φ.funcs, f ∈ lf) → (∀ P ∈ φ.preds, P ∈ lp) →
      ∀ ρ : ℕ → D, φ.Sat M (deBruijnExt x ρ) ↔ φ.Sat M (deBruijnExt y ρ) :=
  Iff.rfl

/-- Function-symbol step operator `F_Funcs` on binary relations over `D` (Section 4.1). -/
def fomOpF {S : FOSig.{u, v}} {D : Type w} (M : FOModel S D)
    (lf : List S.Funcs) (R : D → D → Prop) (x y : D) : Prop :=
  ∀ f ∈ lf, ∀ (v : Fin (S.arFuncs f) → D) (i : Fin (S.arFuncs f)),
    R (M.evalFunc f (fun j => if j = i then x else v j))
      (M.evalFunc f (fun j => if j = i then y else v j))

/-- Extensional characterization of `fomOpF`. -/
lemma fomOpF_iff {S : FOSig.{u, v}} {D : Type w} {M : FOModel S D}
    {lf : List S.Funcs} {R : D → D → Prop} {x y : D} :
    fomOpF M lf R x y ↔
    ∀ f ∈ lf, ∀ (v : Fin (S.arFuncs f) → D) (i : Fin (S.arFuncs f)),
      R (M.evalFunc f (fun j => if j = i then x else v j))
        (M.evalFunc f (fun j => if j = i then y else v j)) :=
  Iff.rfl

/-- Relation-symbol step condition `F_Preds` on pairs in `D` (Section 4.1). -/
def fomOpP {S : FOSig.{u, v}} {D : Type w} (M : FOModel S D)
    (lp : List S.Preds) (x y : D) : Prop :=
  ∀ P ∈ lp, ∀ (v : Fin (S.arPreds P) → D) (i : Fin (S.arPreds P)),
    (fun j => if j = i then x else v j) ∈ M.evalPred P ↔
    (fun j => if j = i then y else v j) ∈ M.evalPred P

/-- Extensional characterization of `fomOpP`. -/
lemma fomOpP_iff {S : FOSig.{u, v}} {D : Type w} {M : FOModel S D}
    {lp : List S.Preds} {x y : D} :
    fomOpP M lp x y ↔
    ∀ P ∈ lp, ∀ (v : Fin (S.arPreds P) → D) (i : Fin (S.arPreds P)),
      (fun j => if j = i then x else v j) ∈ M.evalPred P ↔
      (fun j => if j = i then y else v j) ∈ M.evalPred P :=
  Iff.rfl

/-- Combined bisimulation operator `F(R) = F_Funcs(R) ∩ F_Preds` (Fact 4.2, `fom_op`). -/
def fomOp {S : FOSig.{u, v}} {D : Type w} (M : FOModel S D)
    (lf : List S.Funcs) (lp : List S.Preds) (R : D → D → Prop) (x y : D) : Prop :=
  fomOpF M lf R x y ∧ fomOpP M lp x y

/-- Characterization of `fomOp`. -/
@[simp]
lemma fomOp_iff {S : FOSig.{u, v}} {D : Type w} {M : FOModel S D}
    {lf : List S.Funcs} {lp : List S.Preds} {R : D → D → Prop} {x y : D} :
    fomOp M lf lp R x y ↔ fomOpF M lf R x y ∧ fomOpP M lp x y :=
  Iff.rfl

/-! #### Fact 4.2: Properties of `fomOpF`, `fomOpP`, and `fomOp` -/

/-- Fact 4.2(1): Monotonicity of `fomOpF`. -/
lemma fomOpF_mono {S : FOSig.{u, v}} {D : Type w} {M : FOModel S D}
    {lf : List S.Funcs} {R R' : D → D → Prop} (hRR' : ∀ a b, R a b → R' a b)
    {x y : D} (h : fomOpF M lf R x y) : fomOpF M lf R' x y :=
  fun f hf v i => hRR' _ _ (h f hf v i)

/-- Fact 4.2(2): ω-continuity of `fomOpF`. -/
lemma fomOpF_continuous {S : FOSig.{u, v}} {D : Type w} {M : FOModel S D}
    {lf : List S.Funcs} {R : ℕ → D → D → Prop} {x y : D}
    (h : ∀ n, fomOpF M lf (R n) x y) : fomOpF M lf (fun a b => ∀ n, R n a b) x y :=
  fun f hf v i n => h n f hf v i

/-- Fact 4.2(3): `fomOpF` preserves reflexivity. -/
lemma fomOpF_refl {S : FOSig.{u, v}} {D : Type w} (M : FOModel S D)
    (lf : List S.Funcs) {R : D → D → Prop} (hrefl : ∀ a, R a a) (x : D) :
    fomOpF M lf R x x :=
  fun _ _ _ _ => hrefl _

/-- Fact 4.2(4): `fomOpF` preserves symmetry. -/
lemma fomOpF_symm {S : FOSig.{u, v}} {D : Type w} {M : FOModel S D}
    {lf : List S.Funcs} {R : D → D → Prop} {x y : D}
    (h : fomOpF M lf R y x) : fomOpF M lf (fun a b => R b a) x y :=
  fun f hf v i => h f hf v i

/-- Fact 4.2(5): `fomOpF` preserves relational composition / transitivity. -/
lemma fomOpF_comp {S : FOSig.{u, v}} {D : Type w} {M : FOModel S D}
    {lf : List S.Funcs} {R R' : D → D → Prop} {x y z : D}
    (h₁ : fomOpF M lf R x y) (h₂ : fomOpF M lf R' y z) :
    fomOpF M lf (fun a c => ∃ b, R a b ∧ R' b c) x z :=
  fun f hf v i => ⟨_, h₁ f hf v i, h₂ f hf v i⟩

/-- Fact 4.2(5): `fomOpF` preserves transitivity of a transitive relation `R`. -/
lemma fomOpF_trans {S : FOSig.{u, v}} {D : Type w} {M : FOModel S D}
    {lf : List S.Funcs} {R : D → D → Prop} (htrans : ∀ a b c, R a b → R b c → R a c)
    {x y z : D} (h₁ : fomOpF M lf R x y) (h₂ : fomOpF M lf R y z) : fomOpF M lf R x z :=
  fun f hf v i => htrans _ _ _ (h₁ f hf v i) (h₂ f hf v i)

/-- Fact 4.2(3): `fomOpP` is reflexive. -/
lemma fomOpP_refl {S : FOSig.{u, v}} {D : Type w} (M : FOModel S D)
    (lp : List S.Preds) (x : D) : fomOpP M lp x x :=
  fun _ _ _ _ => Iff.rfl

/-- Fact 4.2(4): `fomOpP` is symmetric. -/
lemma fomOpP_symm {S : FOSig.{u, v}} {D : Type w} {M : FOModel S D}
    {lp : List S.Preds} {x y : D} (h : fomOpP M lp x y) : fomOpP M lp y x :=
  fun P hP v i => (h P hP v i).symm

/-- Fact 4.2(5): `fomOpP` is transitive. -/
lemma fomOpP_trans {S : FOSig.{u, v}} {D : Type w} {M : FOModel S D}
    {lp : List S.Preds} {x y z : D}
    (h₁ : fomOpP M lp x y) (h₂ : fomOpP M lp y z) : fomOpP M lp x z :=
  fun P hP v i => (h₁ P hP v i).trans (h₂ P hP v i)

/-- Fact 4.2(1): Monotonicity of `fomOp`. -/
lemma fomOp_mono {S : FOSig.{u, v}} {D : Type w} {M : FOModel S D}
    {lf : List S.Funcs} {lp : List S.Preds} {R R' : D → D → Prop}
    (hRR' : ∀ a b, R a b → R' a b) {x y : D} (h : fomOp M lf lp R x y) :
    fomOp M lf lp R' x y :=
  ⟨fomOpF_mono hRR' h.1, h.2⟩

/-- Fact 4.2(2): ω-continuity of `fomOp`. -/
lemma fomOp_continuous {S : FOSig.{u, v}} {D : Type w} {M : FOModel S D}
    {lf : List S.Funcs} {lp : List S.Preds} {R : ℕ → D → D → Prop} {x y : D}
    (h : ∀ n, fomOp M lf lp (R n) x y) : fomOp M lf lp (fun a b => ∀ n, R n a b) x y :=
  ⟨fomOpF_continuous (fun n => (h n).1), (h 0).2⟩

/-- Fact 4.2(3): `fomOp` preserves reflexivity. -/
lemma fomOp_refl {S : FOSig.{u, v}} {D : Type w} (M : FOModel S D)
    (lf : List S.Funcs) (lp : List S.Preds) {R : D → D → Prop}
    (hrefl : ∀ a, R a a) (x : D) : fomOp M lf lp R x x :=
  ⟨fomOpF_refl M lf hrefl x, fomOpP_refl M lp x⟩

/-- Fact 4.2(4): `fomOp` preserves symmetry. -/
lemma fomOp_symm {S : FOSig.{u, v}} {D : Type w} {M : FOModel S D}
    {lf : List S.Funcs} {lp : List S.Preds} {R : D → D → Prop} {x y : D}
    (h : fomOp M lf lp R y x) : fomOp M lf lp (fun a b => R b a) x y :=
  ⟨fomOpF_symm h.1, fomOpP_symm h.2⟩

/-- Fact 4.2(5): `fomOp` preserves transitivity. -/
lemma fomOp_trans {S : FOSig.{u, v}} {D : Type w} {M : FOModel S D}
    {lf : List S.Funcs} {lp : List S.Preds} {R : D → D → Prop}
    (htrans : ∀ a b c, R a b → R b c → R a c) {x y z : D}
    (h₁ : fomOp M lf lp R x y) (h₂ : fomOp M lf lp R y z) : fomOp M lf lp R x z :=
  ⟨fomOpF_trans htrans h₁.1 h₂.1, fomOpP_trans h₁.2 h₂.2⟩

private def decidableForallMem {α : Type _} (l : List α) (p : α → Prop)
    (dp : ∀ a, Decidable (p a)) : Decidable (∀ a ∈ l, p a) :=
  match l with
  | [] => isTrue (fun _ h => nomatch h)
  | a :: l' =>
    match dp a, decidableForallMem l' p dp with
    | isTrue ha, isTrue hl =>
      isTrue fun x hx => (List.mem_cons.mp hx).elim (fun he => he ▸ ha) (hl x)
    | isFalse hna, _ => isFalse fun h => hna (h a (by simp))
    | _, isFalse hnl => isFalse fun h => hnl (fun x hx => h x (by simp [hx]))

private def decidableIff {P Q : Prop} (dP : Decidable P) (dQ : Decidable Q) :
    Decidable (P ↔ Q) :=
  match dP, dQ with
  | isTrue hp, isTrue hq => isTrue ⟨fun _ => hq, fun _ => hp⟩
  | isFalse hnp, isFalse hnq => isTrue ⟨fun hp => absurd hp hnp, fun hq => absurd hq hnq⟩
  | isTrue hp, isFalse hnq => isFalse fun h => hnq (h.mp hp)
  | isFalse hnp, isTrue hq => isFalse fun h => hnp (h.mpr hq)

private def decidableAnd {P Q : Prop} (dP : Decidable P) (dQ : Decidable Q) :
    Decidable (P ∧ Q) :=
  match dP, dQ with
  | isTrue hp, isTrue hq => isTrue ⟨hp, hq⟩
  | isFalse hnp, _ => isFalse fun h => hnp h.1
  | _, isFalse hnq => isFalse fun h => hnq h.2

/-- Fact 4.2(6): `fomOpF` preserves constructive decidability when `D` is finite. -/
@[instance_reducible]
def decidableFomOpF {S : FOSig.{u, v}} {D : Type w} (M : FOModel S D)
    (hfin : ListFinite D) (lf : List S.Funcs) (R : D → D → Prop)
    (dR : ∀ x y, Decidable (R x y)) (x y : D) : Decidable (fomOpF M lf R x y) :=
  decidableForallMem lf _ fun f =>
    (hfin.finFun (S.arFuncs f)).decidableForall fun v =>
      (listFiniteFin (S.arFuncs f)).decidableForall fun i =>
        dR (M.evalFunc f (fun j => if j = i then x else v j))
           (M.evalFunc f (fun j => if j = i then y else v j))

/-- Fact 4.2(6): `fomOpP` is constructively decidable for finite decidable models. -/
@[instance_reducible]
def decidableFomOpP {S : FOSig.{u, v}} {D : Type w} (M : FOModel S D)
    (hfin : ListFinite D) (hdec : FOModelDecidable M)
    (lp : List S.Preds) (x y : D) : Decidable (fomOpP M lp x y) :=
  decidableForallMem lp _ fun P =>
    (hfin.finFun (S.arPreds P)).decidableForall fun v =>
      (listFiniteFin (S.arPreds P)).decidableForall fun i =>
        decidableIff
          (hdec P (fun j => if j = i then x else v j))
          (hdec P (fun j => if j = i then y else v j))

/-- Fact 4.2(6): `fomOp` preserves constructive decidability for finite decidable models. -/
@[instance_reducible]
def decidableFomOp {S : FOSig.{u, v}} {D : Type w} (M : FOModel S D)
    (hfin : ListFinite D) (hdec : FOModelDecidable M)
    (lf : List S.Funcs) (lp : List S.Preds) (R : D → D → Prop)
    (dR : ∀ x y, Decidable (R x y)) (x y : D) : Decidable (fomOp M lf lp R x y) :=
  decidableAnd (decidableFomOpF M hfin lf R dR x y) (decidableFomOpP M hfin hdec lp x y)

/-- Constructive decidability of the `n`-fold iterate `(fomOp M lf lp)^[n] (fun _ _ => True)`. -/
@[instance_reducible]
def decidableFomOpIter {S : FOSig.{u, v}} {D : Type w} (M : FOModel S D)
    (hfin : ListFinite D) (hdec : FOModelDecidable M)
    (lf : List S.Funcs) (lp : List S.Preds) :
    ∀ (n : ℕ) (x y : D), Decidable ((fomOp M lf lp)^[n] (fun _ _ => True) x y)
  | 0, _, _ => isTrue trivial
  | n + 1, x, y =>
    let _ := decidableFomOp M hfin hdec lf lp _ (decidableFomOpIter M hfin hdec lf lp n) x y
    decidable_of_iff (fomOp M lf lp ((fomOp M lf lp)^[n] (fun _ _ => True)) x y)
      (by rw [Function.iterate_succ_apply'])

/-! #### Theorem 4.3: Kleene Bisimulation Characterization -/

/-- Kleene greatest fixpoint `x ≡_F y := ∀ n, F^[n] (λ _ _, True) x y` (Theorem 4.3). -/
def fomBisim {S : FOSig.{u, v}} {D : Type w} (M : FOModel S D)
    (lf : List S.Funcs) (lp : List S.Preds) (x y : D) : Prop :=
  ∀ n : ℕ, (fomOp M lf lp)^[n] (fun _ _ => True) x y

/-- Characterization of `fomBisim`. -/
lemma fomBisim_iff {S : FOSig.{u, v}} {D : Type w} {M : FOModel S D}
    {lf : List S.Funcs} {lp : List S.Preds} {x y : D} :
    fomBisim M lf lp x y ↔ ∀ n : ℕ, (fomOp M lf lp)^[n] (fun _ _ => True) x y :=
  Iff.rfl

private lemma foIndist_preFixpoint {S : FOSig.{u, v}} {D : Type w} (M : FOModel S D)
    (lf : List S.Funcs) (lp : List S.Preds) {x y : D} (hxy : foIndist M lf lp x y) :
    fomOp M lf lp (foIndist M lf lp) x y := by
  constructor
  · intro f hf v i φ hφf hφp ρ
    let σ : ℕ → FOTerm S := fun
      | 0 => .func f (fun j => if j = i then .var 0 else .var (j.1 + 1))
      | m + 1 => .var (m + S.arFuncs f + 1)
    have hσf : ∀ g ∈ (φ.subst σ).funcs, g ∈ lf := fun g hg => by
      rcases FOForm.mem_funcs_subst hg with hgφ | ⟨_ | m, hgk⟩
      · exact hφf g hgφ
      · simp only [σ, FOTerm.mem_funcs_func_iff] at hgk
        rcases hgk with rfl | ⟨j, hgj⟩
        · exact hf
        · split_ifs at hgj <;> simp at hgj
      · simp [σ] at hgk
    have hσp : ∀ Q ∈ (φ.subst σ).preds, Q ∈ lp := fun Q hQ => by
      rw [FOForm.preds_subst] at hQ; exact hφp Q hQ
    have heval : ∀ (z : D) (k : ℕ),
        (σ k).eval M (deBruijnExt z (prependVec v ρ)) =
        deBruijnExt (M.evalFunc f (fun j => if j = i then z else v j)) ρ k
      | z, 0 => by
        simp only [σ, FOTerm.eval_func, deBruijnExt_zero]; congr 1; funext j
        split_ifs with hji <;> simp [deBruijnExt_succ, prependVec_lt]
      | z, m + 1 => by
        simp only [σ, FOTerm.eval_var, deBruijnExt_succ]
        rw [Nat.add_comm m (S.arFuncs f), prependVec_add]
    have hsub := hxy (φ.subst σ) hσf hσp (prependVec v ρ)
    rw [FOForm.sat_subst, FOForm.sat_subst] at hsub
    rwa [funext (heval x), funext (heval y)] at hsub
  · intro P hP v i
    let ψ : FOForm S := .atom P (fun j => if j = i then .var 0 else .var (j.1 + 1))
    have hψf : ∀ g ∈ ψ.funcs, g ∈ lf := fun g hg => by
      obtain ⟨j, hgj⟩ := (FOForm.mem_funcs_atom_iff.mp hg)
      split_ifs at hgj <;> simp at hgj
    have hψp : ∀ Q ∈ ψ.preds, Q ∈ lp := fun Q hQ => by
      simp only [ψ, FOForm.preds_atom, List.mem_singleton] at hQ; subst hQ; exact hP
    have evalVec : ∀ z : D,
        (fun j => (if j = i then FOTerm.var 0 else FOTerm.var (j.1 + 1)).eval M
          (deBruijnExt z (prependVec v (fun _ => x)))) =
        fun j => if j = i then z else v j := fun z => by
      funext j; split_ifs <;> simp [prependVec_lt]
    simpa only [ψ, FOForm.sat_atom, evalVec] using hxy ψ hψf hψp (prependVec v (fun _ => x))

private lemma foIndist_to_fomBisim {S : FOSig.{u, v}} {D : Type w} (M : FOModel S D)
    (lf : List S.Funcs) (lp : List S.Preds) {x y : D}
    (hxy : foIndist M lf lp x y) : fomBisim M lf lp x y := by
  intro n; induction n generalizing x y with
  | zero => trivial
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact fomOp_mono (fun _ _ hab => ih hab) (foIndist_preFixpoint M lf lp hxy)

private lemma fomOpIter_refl {S : FOSig.{u, v}} {D : Type w} (M : FOModel S D)
    (lf : List S.Funcs) (lp : List S.Preds) :
    ∀ (n : ℕ) (x : D), (fomOp M lf lp)^[n] (fun _ _ => True) x x
  | 0, _ => trivial
  | n + 1, x => by
    rw [Function.iterate_succ_apply']; exact fomOp_refl M lf lp (fomOpIter_refl M lf lp n) x

private lemma fomOpIter_symm {S : FOSig.{u, v}} {D : Type w} (M : FOModel S D)
    (lf : List S.Funcs) (lp : List S.Preds) :
    ∀ (n : ℕ) {x y : D},
      (fomOp M lf lp)^[n] (fun _ _ => True) x y →
      (fomOp M lf lp)^[n] (fun _ _ => True) y x
  | 0, _, _, h => h
  | n + 1, x, y, h => by
    rw [Function.iterate_succ_apply'] at h ⊢
    exact fomOp_mono (fun _ _ hab => fomOpIter_symm M lf lp n hab) (fomOp_symm h)

private lemma fomOpIter_trans {S : FOSig.{u, v}} {D : Type w} (M : FOModel S D)
    (lf : List S.Funcs) (lp : List S.Preds) :
    ∀ (n : ℕ) {x y z : D},
      (fomOp M lf lp)^[n] (fun _ _ => True) x y →
      (fomOp M lf lp)^[n] (fun _ _ => True) y z →
      (fomOp M lf lp)^[n] (fun _ _ => True) x z
  | 0, _, _, _, _, _ => trivial
  | n + 1, x, y, z, h₁, h₂ => by
    rw [Function.iterate_succ_apply'] at h₁ h₂ ⊢
    exact fomOp_trans (R := (fomOp M lf lp)^[n] (fun _ _ => True))
      (fun _ _ _ => fomOpIter_trans M lf lp n) h₁ h₂

private lemma fomBisim_equiv {S : FOSig.{u, v}} {D : Type w} (M : FOModel S D)
    (lf : List S.Funcs) (lp : List S.Preds) : Equivalence (fomBisim M lf lp) where
  refl x n := fomOpIter_refl M lf lp n x
  symm h n := fomOpIter_symm M lf lp n (h n)
  trans h₁ h₂ n := fomOpIter_trans M lf lp n (h₁ n) (h₂ n)

private lemma fomBisim_fixpoint {S : FOSig.{u, v}} {D : Type w} (M : FOModel S D)
    (lf : List S.Funcs) (lp : List S.Preds) {x y : D}
    (h : fomBisim M lf lp x y) : fomOp M lf lp (fomBisim M lf lp) x y :=
  fomOp_continuous fun n => by have hn := h (n + 1); rwa [Function.iterate_succ_apply'] at hn

private def mixVec {D : Type w} {k : ℕ} (m : ℕ) (v w : Fin k → D) : Fin k → D :=
  fun j => if j.1 < m then w j else v j

private lemma mixVec_zero {D : Type w} {k : ℕ} (v w : Fin k → D) : mixVec 0 v w = v := by
  funext j; simp [mixVec]

private lemma mixVec_self {D : Type w} {k : ℕ} (v w : Fin k → D) : mixVec k v w = w := by
  funext j; simp [mixVec, j.2]

private lemma mixVec_left {D : Type w} {k : ℕ} (m : ℕ) (hm : m < k) (v w : Fin k → D) :
    mixVec m v w = (fun j => if j = ⟨m, hm⟩ then v ⟨m, hm⟩ else mixVec m v w j) := by
  funext j; split_ifs with h
  · subst h; simp [mixVec]
  · rfl

private lemma mixVec_right {D : Type w} {k : ℕ} (m : ℕ) (hm : m < k) (v w : Fin k → D) :
    mixVec (m + 1) v w = (fun j => if j = ⟨m, hm⟩ then w ⟨m, hm⟩ else mixVec m v w j) := by
  funext j; simp only [mixVec]
  rcases Nat.lt_trichotomy j.1 m with hlt | heq | hgt
  · have hne : j ≠ ⟨m, hm⟩ := fun h => by subst h; exact Nat.lt_irrefl _ hlt
    simp [hlt, Nat.lt_succ_of_lt hlt, hne]
  · have hj : j = ⟨m, hm⟩ := Fin.ext heq; subst hj; simp
  · have hne : j ≠ ⟨m, hm⟩ := fun h => by subst h; exact Nat.lt_irrefl _ hgt
    simp [Nat.not_lt.mpr (Nat.succ_le_of_lt hgt), Nat.not_lt.mpr (Nat.le_of_lt hgt), hne]

private lemma fomBisim_congr_func {S : FOSig.{u, v}} {D : Type w} (M : FOModel S D)
    (lf : List S.Funcs) (lp : List S.Preds) {f : S.Funcs} (hf : f ∈ lf)
    {v w : Fin (S.arFuncs f) → D} (hvw : ∀ i, fomBisim M lf lp (v i) (w i)) :
    fomBisim M lf lp (M.evalFunc f v) (M.evalFunc f w) := by
  have hprefix : ∀ m : ℕ, m ≤ S.arFuncs f →
      fomBisim M lf lp (M.evalFunc f (mixVec 0 v w)) (M.evalFunc f (mixVec m v w)) := by
    intro m hm; induction m with
    | zero => exact (fomBisim_equiv M lf lp).refl _
    | succ m ih =>
      have hm' : m < S.arFuncs f := by omega
      have hstep := (fomBisim_fixpoint M lf lp (hvw ⟨m, hm'⟩)).1 f hf (mixVec m v w) ⟨m, hm'⟩
      rw [← mixVec_left m hm' v w, ← mixVec_right m hm' v w] at hstep
      exact (fomBisim_equiv M lf lp).trans (ih (Nat.le_of_lt hm')) hstep
  simpa only [mixVec_zero, mixVec_self] using hprefix (S.arFuncs f) (Nat.le_refl _)

private lemma fomBisim_congr_pred {S : FOSig.{u, v}} {D : Type w} (M : FOModel S D)
    (lf : List S.Funcs) (lp : List S.Preds) {P : S.Preds} (hP : P ∈ lp)
    {v w : Fin (S.arPreds P) → D} (hvw : ∀ i, fomBisim M lf lp (v i) (w i)) :
    v ∈ M.evalPred P ↔ w ∈ M.evalPred P := by
  have hprefix : ∀ m : ℕ, m ≤ S.arPreds P →
      (mixVec 0 v w ∈ M.evalPred P ↔ mixVec m v w ∈ M.evalPred P) := by
    intro m hm; induction m with
    | zero => exact Iff.rfl
    | succ m ih =>
      have hm' : m < S.arPreds P := by omega
      have hstep := (fomBisim_fixpoint M lf lp (hvw ⟨m, hm'⟩)).2 P hP (mixVec m v w) ⟨m, hm'⟩
      rw [← mixVec_left m hm' v w, ← mixVec_right m hm' v w] at hstep
      exact (ih (Nat.le_of_lt hm')).trans hstep
  simpa only [mixVec_zero, mixVec_self] using hprefix (S.arPreds P) (Nat.le_refl _)

private lemma fomBisim_term {S : FOSig.{u, v}} {D : Type w} (M : FOModel S D)
    (lf : List S.Funcs) (lp : List S.Preds) :
    ∀ {t : FOTerm S} {ρ₁ ρ₂ : ℕ → D},
      (∀ f ∈ t.funcs, f ∈ lf) → (∀ n, fomBisim M lf lp (ρ₁ n) (ρ₂ n)) →
      fomBisim M lf lp (t.eval M ρ₁) (t.eval M ρ₂)
  | .var x, _, _, _, hρ => hρ x
  | .func f ts, _, _, hf, hρ => by
    simp only [FOTerm.eval_func]
    exact fomBisim_congr_func M lf lp (hf f (FOTerm.mem_funcs_func_iff.mpr (Or.inl rfl)))
      fun i => fomBisim_term M lf lp
        (fun g hg => hf g (FOTerm.mem_funcs_func_iff.mpr (Or.inr ⟨i, hg⟩))) hρ

private lemma fomBisim_sat {S : FOSig.{u, v}} {D : Type w} (M : FOModel S D)
    (lf : List S.Funcs) (lp : List S.Preds) :
    ∀ {φ : FOForm S} {ρ₁ ρ₂ : ℕ → D},
      (∀ f ∈ φ.funcs, f ∈ lf) → (∀ P ∈ φ.preds, P ∈ lp) →
      (∀ n, fomBisim M lf lp (ρ₁ n) (ρ₂ n)) →
      (φ.Sat M ρ₁ ↔ φ.Sat M ρ₂)
  | .bot, _, _, _, _, _ => Iff.rfl
  | .atom P ts, _, _, hf, hp, hρ => by
    simp only [FOForm.sat_atom]
    exact fomBisim_congr_pred M lf lp (hp P (by simp)) fun i =>
      fomBisim_term M lf lp (fun g hg => hf g (FOForm.mem_funcs_atom_iff.mpr ⟨i, hg⟩)) hρ
  | .bin op φ ψ, _, _, hf, hp, hρ => by
    have hφ := fomBisim_sat M lf lp (φ := φ)
      (fun f h => hf f (by simp [h])) (fun P h => hp P (by simp [h])) hρ
    have hψ := fomBisim_sat M lf lp (φ := ψ)
      (fun f h => hf f (by simp [h])) (fun P h => hp P (by simp [h])) hρ
    cases op <;> simp [FOForm.Sat, BinOp.eval, hφ, hψ]
  | .quant q φ, ρ₁, ρ₂, hf, hp, hρ => by
    have hstep : ∀ a : D, φ.Sat M (deBruijnExt a ρ₁) ↔ φ.Sat M (deBruijnExt a ρ₂) := fun a =>
      fomBisim_sat M lf lp (φ := φ) hf hp
        (fun | 0 => (fomBisim_equiv M lf lp).refl a | m + 1 => hρ m)
    cases q <;> simp [FOForm.Sat, Quant.eval, hstep]

private lemma fomBisim_to_foIndist {S : FOSig.{u, v}} {D : Type w} (M : FOModel S D)
    (lf : List S.Funcs) (lp : List S.Preds) {x y : D}
    (h : fomBisim M lf lp x y) : foIndist M lf lp x y := fun _ hf hp ρ =>
  fomBisim_sat M lf lp hf hp (fun | 0 => h | m + 1 => (fomBisim_equiv M lf lp).refl (ρ m))

/-- Theorem 4.3 (`fom_eq_fol_characterization`): Bounded first-order indistinguishability agrees
extensionally with the Kleene bisimulation greatest fixpoint `fomBisim`. -/
theorem fom_eq_fol_characterization {S : FOSig.{u, v}} {D : Type w} (M : FOModel S D)
    (lf : List S.Funcs) (lp : List S.Preds) (x y : D) :
    foIndist M lf lp x y ↔ fomBisim M lf lp x y :=
  ⟨foIndist_to_fomBisim M lf lp, fomBisim_to_foIndist M lf lp⟩

/-! #### Theorems 4.4 and 4.5: Finite Convergence and Decidability of `foIndist` -/

private lemma fomOpIter_antitone {S : FOSig.{u, v}} {D : Type w} (M : FOModel S D)
    (lf : List S.Funcs) (lp : List S.Preds) :
    ∀ (k : ℕ) (x y : D),
      (fomOp M lf lp)^[k + 1] (fun _ _ => True) x y →
      (fomOp M lf lp)^[k] (fun _ _ => True) x y
  | 0, _, _, _ => trivial
  | k + 1, x, y, h => by
    rw [Function.iterate_succ_apply'] at h ⊢
    exact fomOp_mono (fun a b hab => fomOpIter_antitone M lf lp k a b hab) h

private lemma fomOpIter_le_antitone {S : FOSig.{u, v}} {D : Type w} (M : FOModel S D)
    (lf : List S.Funcs) (lp : List S.Preds) {a b : ℕ} (hab : a ≤ b) :
    ∀ (x y : D),
      (fomOp M lf lp)^[b] (fun _ _ => True) x y →
      (fomOp M lf lp)^[a] (fun _ _ => True) x y := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction d with
  | zero => intro x y h; simpa using h
  | succ d ih =>
    intro x y h; rw [← Nat.add_assoc] at h
    exact ih (Nat.le_add_right a d) x y (fomOpIter_antitone M lf lp (a + d) x y h)

private lemma fomOpIter_stall {S : FOSig.{u, v}} {D : Type w} (M : FOModel S D)
    (lf : List S.Funcs) (lp : List S.Preds) (a : ℕ)
    (hstep : ∀ x y,
      (fomOp M lf lp)^[a] (fun _ _ => True) x y →
      (fomOp M lf lp)^[a + 1] (fun _ _ => True) x y) :
    ∀ (k : ℕ) (x y : D),
      (fomOp M lf lp)^[a] (fun _ _ => True) x y →
      (fomOp M lf lp)^[k] (fun _ _ => True) x y := by
  have hincr : ∀ (m : ℕ) (x y : D),
      (fomOp M lf lp)^[a + m] (fun _ _ => True) x y →
      (fomOp M lf lp)^[a + m + 1] (fun _ _ => True) x y := by
    intro m; induction m with
    | zero => exact hstep
    | succ m ih =>
      intro x y h
      have h1 : a + (m + 1) = (a + m) + 1 := by omega
      have h2 : a + (m + 1) + 1 = (a + m + 1) + 1 := by omega
      rw [h1, Function.iterate_succ_apply'] at h; rw [h2, Function.iterate_succ_apply']
      exact fomOp_mono ih h
  have hge : ∀ (m : ℕ) (x y : D),
      (fomOp M lf lp)^[a] (fun _ _ => True) x y →
      (fomOp M lf lp)^[a + m] (fun _ _ => True) x y := by
    intro m; induction m with
    | zero => intro x y h; simpa using h
    | succ m ih =>
      intro x y h; rw [show a + (m + 1) = a + m + 1 by omega]; exact hincr m x y (ih x y h)
  intro k x y ha
  by_cases hka : k ≤ a
  · exact fomOpIter_le_antitone M lf lp hka x y ha
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (by omega : a ≤ k); exact hge m x y ha

private lemma range_mem_lt : ∀ {m k : ℕ}, k ∈ List.range m → k < m
  | 0, _, h => by simp at h
  | m + 1, k, h => by
    rw [List.range_succ, List.mem_append, List.mem_singleton] at h
    exact h.elim (fun hk => Nat.lt_succ_of_lt (range_mem_lt hk))
      (fun he => he ▸ Nat.lt_succ_self _)

private lemma range_pairwise_lt : ∀ m : ℕ, (List.range m).Pairwise (· < ·)
  | 0 => List.Pairwise.nil
  | m + 1 => by
    rw [List.range_succ, List.pairwise_append]
    exact ⟨range_pairwise_lt m, List.pairwise_singleton _ _,
      fun x hx y hy => by rw [List.mem_singleton] at hy; subst hy; exact range_mem_lt hx⟩

private lemma pairwise_append_left {α : Type _} {R : α → α → Prop} :
    ∀ {l₁ l₂ : List α}, (l₁ ++ l₂).Pairwise R → ∀ x ∈ l₁, ∀ y ∈ l₂, R x y
  | [], _, _, _, hx, _, _ => nomatch hx
  | _ :: l₁, l₂, List.Pairwise.cons hall hrest, x, hx, y, hy =>
    (List.mem_cons.mp hx).elim (fun h => h ▸ hall y (List.mem_append_right l₁ hy))
      (fun hx' => pairwise_append_left hrest x hx' y hy)

private lemma range_split_lt {m a b : ℕ} {l₁ l₂ l₃ : List ℕ}
    (h : List.range m = l₁ ++ a :: l₂ ++ b :: l₃) : a < b ∧ b < m := by
  have hb : b ∈ List.range m := by rw [h]; simp
  have hpw : (List.range m).Pairwise (· < ·) := range_pairwise_lt m
  rw [h] at hpw
  exact ⟨pairwise_append_left hpw a (by simp) b (by simp), range_mem_lt hb⟩

/-- Theorem 4.4 (`fom_eq_finite`): For a finite decidable model, `fomBisim` stabilizes after a
constructively computable finite number of iterations `n` of `fomOp`. -/
def fom_eq_finite {S : FOSig.{u, v}} {D : Type w} (M : FOModel S D)
    (hfin : ListFinite D) (hdec : FOModelDecidable M)
    (lf : List S.Funcs) (lp : List S.Preds) :
    { n : ℕ // ∀ x y, fomBisim M lf lp x y ↔ (fomOp M lf lp)^[n] (fun _ _ => True) x y } :=
  let ⟨ll, _, hpow⟩ := finite_weak_dec_powerset (hfin.prod hfin)
  ⟨ll.length, fun x y => ⟨fun h => h ll.length, fun hlen k => by
    have htot : ∀ j ∈ List.range (ll.length + 1), ∃ q ∈ ll,
        ∀ z : D × D, (fomOp M lf lp)^[j] (fun _ _ => True) z.1 z.2 ↔ q z := fun j _ =>
      hpow (fun z : D × D => (fomOp M lf lp)^[j] (fun _ _ => True) z.1 z.2)
        (fun z => (decidableFomOpIter M hfin hdec lf lp j z.1 z.2).em)
    obtain ⟨l₁, l₂, l₃, a, b, q, hsplit, _, haq, hbq⟩ :=
      php_rel (fun j q => ∀ z : D × D, (fomOp M lf lp)^[j] (fun _ _ => True) z.1 z.2 ↔ q z)
        (by simp [List.length_range] : ll.length < (List.range (ll.length + 1)).length) htot
    obtain ⟨hab, hbm⟩ := range_split_lt hsplit
    have hstep : ∀ u v : D, (fomOp M lf lp)^[a] (fun _ _ => True) u v →
        (fomOp M lf lp)^[a + 1] (fun _ _ => True) u v := fun u v hauv =>
      fomOpIter_le_antitone M lf lp hab u v ((hbq (u, v)).mpr ((haq (u, v)).mp hauv))
    exact fomOpIter_stall M lf lp a hstep k x y
      (fomOpIter_le_antitone M lf lp (by omega : a ≤ ll.length) x y hlen)⟩⟩

/-- Bounded first-order indistinguishability `foIndist M lf lp` is an equivalence relation. -/
theorem foIndist_equiv {S : FOSig.{u, v}} {D : Type w} (M : FOModel S D)
    (lf : List S.Funcs) (lp : List S.Preds) : Equivalence (foIndist M lf lp) where
  refl _ _ _ _ _ := Iff.rfl
  symm h φ hf hp ρ := (h φ hf hp ρ).symm
  trans h₁ h₂ φ hf hp ρ := (h₁ φ hf hp ρ).trans (h₂ φ hf hp ρ)

/-- `foIndist M lf lp` is a congruence for all function symbols in `lf`. -/
theorem foIndist_congr_func {S : FOSig.{u, v}} {D : Type w} (M : FOModel S D)
    (lf : List S.Funcs) (lp : List S.Preds) {f : S.Funcs} (hf : f ∈ lf)
    {v w : Fin (S.arFuncs f) → D} (hvw : ∀ i, foIndist M lf lp (v i) (w i)) :
    foIndist M lf lp (M.evalFunc f v) (M.evalFunc f w) :=
  (fom_eq_fol_characterization M lf lp _ _).mpr
    (fomBisim_congr_func M lf lp hf fun i => (fom_eq_fol_characterization M lf lp _ _).mp (hvw i))

/-- `foIndist M lf lp` is a congruence for all relation symbols in `lp`. -/
theorem foIndist_congr_pred {S : FOSig.{u, v}} {D : Type w} (M : FOModel S D)
    (lf : List S.Funcs) (lp : List S.Preds) {P : S.Preds} (hP : P ∈ lp)
    {v w : Fin (S.arPreds P) → D} (hvw : ∀ i, foIndist M lf lp (v i) (w i)) :
    v ∈ M.evalPred P ↔ w ∈ M.evalPred P :=
  fomBisim_congr_pred M lf lp hP fun i => (fom_eq_fol_characterization M lf lp _ _).mp (hvw i)

/-- Theorem 4.5 (decidability): Constructive decidability of `foIndist M lf lp` for finite
decidable models. -/
@[instance_reducible]
def decidableFoIndist {S : FOSig.{u, v}} {D : Type w} (M : FOModel S D)
    (hfin : ListFinite D) (hdec : FOModelDecidable M)
    (lf : List S.Funcs) (lp : List S.Preds) (x y : D) : Decidable (foIndist M lf lp x y) :=
  let ⟨n, hn⟩ := fom_eq_finite M hfin hdec lf lp
  let _ := decidableFomOpIter M hfin hdec lf lp n x y
  decidable_of_iff ((fomOp M lf lp)^[n] (fun _ _ => True) x y)
    ((fom_eq_fol_characterization M lf lp x y).trans (hn x y)).symm

/-- Synthetic decidability witness for `foIndist M lf lp` (Theorem 4.5). -/
def foIndistDecidable {S : FOSig.{u, v}} {D : Type w} (M : FOModel S D)
    (hfin : ListFinite D) (hdec : FOModelDecidable M)
    (lf : List S.Funcs) (lp : List S.Preds) :
    SyntheticDecidable (fun p : D × D => foIndist M lf lp p.1 p.2) :=
  SyntheticDecidable.ofDecidablePred (fun p => decidableFoIndist M hfin hdec lf lp p.1 p.2)

/-- Theorem 4.5 (`fo_bisimilar_dec_congr`): Equivalence and congruence properties of
`foIndist M lf lp` for all symbols in `lf` and `lp`. -/
theorem fo_bisimilar_dec_congr {S : FOSig.{u, v}} {D : Type w} (M : FOModel S D)
    (lf : List S.Funcs) (lp : List S.Preds) :
    Equivalence (foIndist M lf lp) ∧
    (∀ f ∈ lf, ∀ v w : Fin (S.arFuncs f) → D,
      (∀ i, foIndist M lf lp (v i) (w i)) →
      foIndist M lf lp (M.evalFunc f v) (M.evalFunc f w)) ∧
    (∀ P ∈ lp, ∀ v w : Fin (S.arPreds P) → D,
      (∀ i, foIndist M lf lp (v i) (w i)) → (v ∈ M.evalPred P ↔ w ∈ M.evalPred P)) :=
  ⟨foIndist_equiv M lf lp,
   fun _ hf _ _ hvw => foIndist_congr_func M lf lp hf hvw,
   fun _ hP _ _ hvw => foIndist_congr_pred M lf lp hP hvw⟩

/-! ### Section 4.2: Removing Model Discreteness and Interpreted Equality -/

/-- Quotient `S`-model over `Fin q.card` induced by a `FinQuotient eqv` (Section 4.2). -/
def quotModel {S : FOSig.{u, v}} {D : Type w} (M : FOModel S D)
    {eqv : D → D → Prop} (q : FinQuotient eqv) : FOModel S (Fin q.card) where
  evalFunc f v := q.cls (M.evalFunc f (fun i => q.repr (v i)))
  evalPred P := {v | (fun i => q.repr (v i)) ∈ M.evalPred P}

/-- Function symbol evaluation in `quotModel M q`. -/
@[simp]
lemma quotModel_evalFunc {S : FOSig.{u, v}} {D : Type w} (M : FOModel S D)
    {eqv : D → D → Prop} (q : FinQuotient eqv) (f : S.Funcs)
    (v : Fin (S.arFuncs f) → Fin q.card) :
    (quotModel M q).evalFunc f v = q.cls (M.evalFunc f (fun i => q.repr (v i))) := by
  rfl

/-- Relation symbol evaluation in `quotModel M q`. -/
@[simp]
lemma quotModel_evalPred {S : FOSig.{u, v}} {D : Type w} (M : FOModel S D)
    {eqv : D → D → Prop} (q : FinQuotient eqv) (P : S.Preds)
    (v : Fin (S.arPreds P) → Fin q.card) :
    v ∈ (quotModel M q).evalPred P ↔ (fun i => q.repr (v i)) ∈ M.evalPred P := by
  rfl

/-- Decidability of `quotModel M q` given decidability of `M`. -/
@[instance_reducible]
def decidableQuotModel {S : FOSig.{u, v}} {D : Type w} {M : FOModel S D}
    (hdec : FOModelDecidable M) {eqv : D → D → Prop} (q : FinQuotient eqv) :
    FOModelDecidable (quotModel M q) :=
  fun P v => hdec P (fun i => q.repr (v i))

private lemma eqv_repr_cls {D : Type w} {eqv : D → D → Prop} (heqv : Equivalence eqv)
    (q : FinQuotient eqv) (x : D) : eqv x (q.repr (q.cls x)) :=
  heqv.symm ((q.eqv_iff (q.repr (q.cls x)) x).mpr (q.cls_repr (q.cls x)))

private lemma quotModel_eval_term {S : FOSig.{u, v}} {D : Type w} (M : FOModel S D)
    (lf : List S.Funcs) {eqv : D → D → Prop} (heqv : Equivalence eqv) (q : FinQuotient eqv)
    (hcf : ∀ f ∈ lf, ∀ v w : Fin (S.arFuncs f) → D,
      (∀ i, eqv (v i) (w i)) → eqv (M.evalFunc f v) (M.evalFunc f w)) :
    ∀ {t : FOTerm S} (ρ : ℕ → D), (∀ f ∈ t.funcs, f ∈ lf) →
      t.eval (quotModel M q) (fun x => q.cls (ρ x)) = q.cls (t.eval M ρ)
  | .var _, _, _ => rfl
  | .func f ts, ρ, hf => by
    simp only [FOTerm.eval_func, quotModel_evalFunc]
    refine ((q.eqv_iff _ _).mp (hcf f (hf f (FOTerm.mem_funcs_func_iff.mpr (Or.inl rfl))) _ _
      fun i => ?_)).symm
    rw [quotModel_eval_term M lf heqv q hcf ρ
      (fun g hg => hf g (FOTerm.mem_funcs_func_iff.mpr (Or.inr ⟨i, hg⟩)))]
    exact eqv_repr_cls heqv q ((ts i).eval M ρ)

/-- Formula satisfaction is preserved by quotienting along a congruence for `lf` and `lp`. -/
lemma quotModel_sat_iff {S : FOSig.{u, v}} {D : Type w} (M : FOModel S D)
    (lf : List S.Funcs) (lp : List S.Preds) {eqv : D → D → Prop} (heqv : Equivalence eqv)
    (q : FinQuotient eqv)
    (hcf : ∀ f ∈ lf, ∀ v w : Fin (S.arFuncs f) → D,
      (∀ i, eqv (v i) (w i)) → eqv (M.evalFunc f v) (M.evalFunc f w))
    (hcp : ∀ P ∈ lp, ∀ v w : Fin (S.arPreds P) → D,
      (∀ i, eqv (v i) (w i)) → (v ∈ M.evalPred P ↔ w ∈ M.evalPred P)) :
    ∀ {φ : FOForm S} (ρ : ℕ → D), (∀ f ∈ φ.funcs, f ∈ lf) → (∀ P ∈ φ.preds, P ∈ lp) →
      (φ.Sat (quotModel M q) (fun x => q.cls (ρ x)) ↔ φ.Sat M ρ)
  | .bot, _, _, _ => Iff.rfl
  | .atom P ts, ρ, hf, hp => by
    simp only [FOForm.sat_atom, quotModel_evalPred]
    refine (hcp P (hp P (by simp)) _ _ fun i => ?_).symm
    rw [quotModel_eval_term M lf heqv q hcf ρ
      (fun g hg => hf g (FOForm.mem_funcs_atom_iff.mpr ⟨i, hg⟩))]
    exact eqv_repr_cls heqv q ((ts i).eval M ρ)
  | .bin op φ ψ, ρ, hf, hp => by
    have hφ := quotModel_sat_iff M lf lp heqv q hcf hcp (φ := φ) ρ
      (fun f h => hf f (by simp [h])) (fun P h => hp P (by simp [h]))
    have hψ := quotModel_sat_iff M lf lp heqv q hcf hcp (φ := ψ) ρ
      (fun f h => hf f (by simp [h])) (fun P h => hp P (by simp [h]))
    cases op <;> simp [FOForm.Sat, BinOp.eval, hφ, hψ]
  | .quant qt φ, ρ, hf, hp => by
    have hstep : ∀ a : D,
        φ.Sat (quotModel M q) (deBruijnExt (q.cls a) (fun x => q.cls (ρ x))) ↔
        φ.Sat M (deBruijnExt a ρ) := fun a => by
      have hfun : (fun x => q.cls (deBruijnExt a ρ x)) =
          deBruijnExt (q.cls a) (fun x => q.cls (ρ x)) := by funext x; cases x <;> rfl
      rw [← hfun]
      exact quotModel_sat_iff M lf lp heqv q hcf hcp (deBruijnExt a ρ) hf hp
    cases qt with
    | all =>
      exact ⟨fun h a => (hstep a).mp (h (q.cls a)), fun h p => by
        have h' := (hstep (q.repr p)).mpr (h (q.repr p)); rwa [q.cls_repr p] at h'⟩
    | ex =>
      exact ⟨fun ⟨p, hp'⟩ => ⟨q.repr p, (hstep (q.repr p)).mp (by rwa [q.cls_repr p])⟩,
        fun ⟨a, ha⟩ => ⟨q.cls a, (hstep a).mpr ha⟩⟩

private def uliftModel {S : FOSig.{u, v}} {D : Type} (M : FOModel S D) :
    FOModel S (ULift.{w, 0} D) where
  evalFunc f v := ULift.up (M.evalFunc f (fun i => (v i).down))
  evalPred P := {v | (fun i => (v i).down) ∈ M.evalPred P}

private lemma uliftModel_eval_term {S : FOSig.{u, v}} {D : Type} (M : FOModel S D)
    (ρ : ℕ → D) : ∀ t : FOTerm S,
      t.eval (uliftModel.{u, v, w} M) (fun x => ULift.up (ρ x)) = ULift.up (t.eval M ρ)
  | .var _ => rfl
  | .func f ts => congrArg ULift.up (congrArg (M.evalFunc f)
      (funext fun i => congrArg ULift.down (uliftModel_eval_term M ρ (ts i))))

private lemma uliftModel_sat_iff {S : FOSig.{u, v}} {D : Type} (M : FOModel S D) :
    ∀ (φ : FOForm S) (ρ : ℕ → D),
      φ.Sat (uliftModel.{u, v, w} M) (fun x => ULift.up (ρ x)) ↔ φ.Sat M ρ
  | .bot, _ => Iff.rfl
  | .atom P ts, ρ => by
    simp only [FOForm.sat_atom]
    exact iff_of_eq (congrArg (· ∈ M.evalPred P) (funext fun i =>
      congrArg ULift.down (uliftModel_eval_term M ρ (ts i))))
  | .bin op φ ψ, ρ => by
    have hφ := uliftModel_sat_iff M φ ρ; have hψ := uliftModel_sat_iff M ψ ρ
    cases op <;> simp [FOForm.Sat, BinOp.eval, hφ, hψ]
  | .quant qt φ, ρ => by
    have hstep : ∀ a : D,
        φ.Sat (uliftModel.{u, v, w} M) (deBruijnExt (ULift.up a) (fun x => ULift.up (ρ x))) ↔
        φ.Sat M (deBruijnExt a ρ) := fun a => by
      have hfun : (fun x => ULift.up (deBruijnExt a ρ x)) =
          deBruijnExt (ULift.up a) (fun x => ULift.up (ρ x)) := by funext x; cases x <;> rfl
      rw [← hfun]; exact uliftModel_sat_iff M φ (deBruijnExt a ρ)
    cases qt with
    | all => exact ⟨fun h a => (hstep a).mp (h (ULift.up a)),
        fun h ⟨a⟩ => (hstep a).mpr (h a)⟩
    | ex => exact ⟨fun ⟨⟨a⟩, ha⟩ => ⟨a, (hstep a).mp ha⟩,
        fun ⟨a, ha⟩ => ⟨ULift.up a, (hstep a).mpr ha⟩⟩

/-- Theorem 4.6 (`quotient_fsat`): Quotienting any finite decidable model along `foIndist`
yields a finite discrete decidable model on `Fin n`. -/
theorem quotient_fsat {S : FOSig.{u, v}} {φ : FOForm S} :
    FSATAt.{u, v, w} S φ → FSAT' S φ := by
  rintro ⟨D, M, hfin, hdec, ρ, hsat⟩
  let eqv := foIndist M φ.funcs φ.preds
  have heqv := foIndist_equiv M φ.funcs φ.preds
  let q := decidable_equiv_fin_quotient eqv heqv (decidableFoIndist M hfin hdec φ.funcs φ.preds)
    hfin.elems (fun x => ⟨x, hfin.complete x, heqv.refl x⟩)
  exact ⟨Fin q.card, inferInstance, quotModel M q, listFiniteFin q.card, decidableQuotModel hdec q,
    fun x => q.cls (ρ x), (quotModel_sat_iff M φ.funcs φ.preds heqv q
      (fun _ hf _ _ hvw => foIndist_congr_func M φ.funcs φ.preds hf hvw)
      (fun _ hP _ _ hvw => foIndist_congr_pred M φ.funcs φ.preds hP hvw)
      ρ (fun _ h => h) (fun _ h => h)).mpr hsat⟩

/-- Theorem 4.6 (`fsatAt_iff_fsat'`): Universe-polymorphic finite satisfiability coincides with
discrete finite satisfiability. -/
theorem fsatAt_iff_fsat' {S : FOSig.{u, v}} {φ : FOForm S} :
    FSATAt.{u, v, w} S φ ↔ FSAT' S φ :=
  ⟨quotient_fsat, fun ⟨D, _, M, hfin, hdec, ρ, hsat⟩ =>
    ⟨ULift.{w, 0} D, uliftModel.{u, v, w} M,
      hfin.ofSurjective ULift.up (fun b => ⟨b.down, by cases b; rfl⟩),
      fun P v => hdec P (fun i => (v i).down), fun x => ULift.up (ρ x),
      (uliftModel_sat_iff M φ ρ).mpr hsat⟩⟩

/-- Theorem 4.6 (`fo_form_fin_dec_SAT_discr_equiv`, `fsat_iff_fsat'`): `FSAT` and `FSAT'` are
equivalent. -/
theorem fsat_iff_fsat' {S : FOSig.{u, v}} {φ : FOForm S} :
    FSAT S φ ↔ FSAT' S φ :=
  fsatAt_iff_fsat'.{u, v, 0}

/-- Theorem 4.6 (`fsatAt_iff_fsat`): `FSATAt.{u, v, w}` is independent of universe `w`. -/
theorem fsatAt_iff_fsat {S : FOSig.{u, v}} {φ : FOForm S} :
    FSATAt.{u, v, w} S φ ↔ FSAT S φ :=
  fsatAt_iff_fsat'.trans fsat_iff_fsat'.symm

/-- Theorem 4.6: Many-one reduction `FSAT S ⪯ FSAT' S`. -/
def fsat_reduces_fsat' (S : FOSig.{u, v}) : ManyOneRed (FSAT S) (FSAT' S) where
  toFun := id
  spec _ := fsat_iff_fsat'

/-- Theorem 4.6: Many-one reduction `FSAT' S ⪯ FSAT S`. -/
def fsat'_reduces_fsat (S : FOSig.{u, v}) : ManyOneRed (FSAT' S) (FSAT S) where
  toFun := id
  spec _ := fsat_iff_fsat'.symm

private def eqAtom {S : FOSig.{u, v}} (eqSym : S.Preds) (heq : S.arPreds eqSym = 2)
    (t₁ t₂ : FOTerm S) : FOForm S :=
  .atom eqSym (vec2 heq t₁ t₂)

private lemma eqAtom_sat_iff {S : FOSig.{u, v}} {D : Type w} (M : FOModel S D)
    (eqSym : S.Preds) (heq : S.arPreds eqSym = 2) (t₁ t₂ : FOTerm S) (ρ : ℕ → D) :
    (eqAtom eqSym heq t₁ t₂).Sat M ρ ↔
    vec2 heq (t₁.eval M ρ) (t₂.eval M ρ) ∈ M.evalPred eqSym := by
  simp [eqAtom, vec2_comp]

private def eqEquivForm {S : FOSig.{u, v}} (eqSym : S.Preds) (heq : S.arPreds eqSym = 2) :
    FOForm S :=
  let rF := FOForm.all (eqAtom eqSym heq (.var 0) (.var 0))
  let sF := FOForm.iterAll 2
    (FOForm.imp (eqAtom eqSym heq (.var 0) (.var 1)) (eqAtom eqSym heq (.var 1) (.var 0)))
  let tF := FOForm.iterAll 3 (FOForm.imp (eqAtom eqSym heq (.var 0) (.var 1))
    (FOForm.imp (eqAtom eqSym heq (.var 1) (.var 2)) (eqAtom eqSym heq (.var 0) (.var 2))))
  FOForm.conj rF (FOForm.conj sF tF)

private lemma eqEquivForm_sat_iff {S : FOSig.{u, v}} {D : Type w} (M : FOModel S D)
    (eqSym : S.Preds) (heq : S.arPreds eqSym = 2) (ρ : ℕ → D) :
    (eqEquivForm eqSym heq).Sat M ρ ↔
    Equivalence (fun x y : D => vec2 heq x y ∈ M.evalPred eqSym) := by
  simp only [eqEquivForm, FOForm.sat_conj, FOForm.sat_all, FOForm.sat_iterAll, FOForm.sat_imp,
    eqAtom_sat_iff, FOTerm.eval_var]
  constructor
  · rintro ⟨hrefl, hsymm, htrans⟩
    refine ⟨fun x => by simpa using hrefl x, fun {x y} hxy => ?_, fun {x y z} hxy hyz => ?_⟩
    · let v : Fin 2 → D := fun i => if i.1 = 0 then x else y
      have h0 : prependVec v ρ 0 = x := by simpa [v] using prependVec_lt v ρ ⟨0, by omega⟩
      have h1 : prependVec v ρ 1 = y := by simpa [v] using prependVec_lt v ρ ⟨1, by omega⟩
      have hs := hsymm v; simpa [h0, h1] using hs hxy
    · let v : Fin 3 → D := fun i => if i.1 = 0 then x else if i.1 = 1 then y else z
      have h0 : prependVec v ρ 0 = x := by simpa [v] using prependVec_lt v ρ ⟨0, by omega⟩
      have h1 : prependVec v ρ 1 = y := by simpa [v] using prependVec_lt v ρ ⟨1, by omega⟩
      have h2 : prependVec v ρ 2 = z := by simpa [v] using prependVec_lt v ρ ⟨2, by omega⟩
      have ht := htrans v; simpa [h0, h1, h2] using ht hxy hyz
  · intro heqv
    exact ⟨fun x => by simpa using heqv.refl x, fun v h => by simpa using heqv.symm h,
      fun v h1 h2 => by simpa using heqv.trans h1 h2⟩

private def funcCongrForm {S : FOSig.{u, v}} (eqSym : S.Preds) (heq : S.arPreds eqSym = 2)
    (f : S.Funcs) : FOForm S :=
  let k := S.arFuncs f
  let hyp := FOForm.bigConj ((List.finRange k).map fun i =>
    eqAtom eqSym heq (.var i.1) (.var (k + i.1)))
  let concl := eqAtom eqSym heq (.func f (fun i => .var i.1)) (.func f (fun i => .var (k + i.1)))
  FOForm.iterAll k (FOForm.iterAll k (FOForm.imp hyp concl))

private lemma funcCongrForm_sat_iff {S : FOSig.{u, v}} {D : Type w} (M : FOModel S D)
    (eqSym : S.Preds) (heq : S.arPreds eqSym = 2) (f : S.Funcs) (ρ : ℕ → D) :
    (funcCongrForm eqSym heq f).Sat M ρ ↔
    ∀ v w : Fin (S.arFuncs f) → D,
      (∀ i, vec2 heq (v i) (w i) ∈ M.evalPred eqSym) →
      vec2 heq (M.evalFunc f v) (M.evalFunc f w) ∈ M.evalPred eqSym := by
  simp only [funcCongrForm, FOForm.sat_iterAll, FOForm.sat_imp, FOForm.sat_bigConj,
    List.mem_map, List.mem_finRange, true_and, forall_exists_index, forall_apply_eq_imp_iff,
    eqAtom_sat_iff, FOTerm.eval_var, FOTerm.eval_func]
  have hvec : ∀ v w : Fin (S.arFuncs f) → D,
      (∀ i : Fin (S.arFuncs f), prependVec v (prependVec w ρ) i.1 = v i) ∧
      (∀ i : Fin (S.arFuncs f), prependVec v (prependVec w ρ) (S.arFuncs f + i.1) = w i) :=
    fun v w => ⟨prependVec_lt v _, fun i => by rw [prependVec_add, prependVec_lt]⟩
  exact ⟨fun h v w hvw => by simpa only [(hvec v w).1, (hvec v w).2] using h w v (by
      simpa only [(hvec v w).1, (hvec v w).2] using hvw),
    fun h w v hvw => by simpa only [(hvec v w).1, (hvec v w).2] using h v w (by
      simpa only [(hvec v w).1, (hvec v w).2] using hvw)⟩

private def predCongrForm {S : FOSig.{u, v}} (eqSym : S.Preds) (heq : S.arPreds eqSym = 2)
    (P : S.Preds) : FOForm S :=
  let k := S.arPreds P
  let hyp := FOForm.bigConj ((List.finRange k).map fun i =>
    eqAtom eqSym heq (.var i.1) (.var (k + i.1)))
  let concl := FOForm.iff (.atom P (fun i => .var i.1)) (.atom P (fun i => .var (k + i.1)))
  FOForm.iterAll k (FOForm.iterAll k (FOForm.imp hyp concl))

private lemma predCongrForm_sat_iff {S : FOSig.{u, v}} {D : Type w} (M : FOModel S D)
    (eqSym : S.Preds) (heq : S.arPreds eqSym = 2) (P : S.Preds) (ρ : ℕ → D) :
    (predCongrForm eqSym heq P).Sat M ρ ↔
    ∀ v w : Fin (S.arPreds P) → D,
      (∀ i, vec2 heq (v i) (w i) ∈ M.evalPred eqSym) →
      (v ∈ M.evalPred P ↔ w ∈ M.evalPred P) := by
  simp only [predCongrForm, FOForm.sat_iterAll, FOForm.sat_imp, FOForm.sat_bigConj,
    FOForm.sat_iff, FOForm.sat_atom, List.mem_map, List.mem_finRange, true_and,
    forall_exists_index, forall_apply_eq_imp_iff, eqAtom_sat_iff, FOTerm.eval_var]
  have hvec : ∀ v w : Fin (S.arPreds P) → D,
      (∀ i : Fin (S.arPreds P), prependVec v (prependVec w ρ) i.1 = v i) ∧
      (∀ i : Fin (S.arPreds P), prependVec v (prependVec w ρ) (S.arPreds P + i.1) = w i) :=
    fun v w => ⟨prependVec_lt v _, fun i => by rw [prependVec_add, prependVec_lt]⟩
  exact ⟨fun h v w hvw => by simpa only [(hvec v w).1, (hvec v w).2] using h w v (by
      simpa only [(hvec v w).1, (hvec v w).2] using hvw),
    fun h w v hvw => by simpa only [(hvec v w).1, (hvec v w).2] using h v w (by
      simpa only [(hvec v w).1, (hvec v w).2] using hvw)⟩

/-- First-order formula axiomatizing that `eqSym` is an equivalence relation and a congruence for
all function symbols in `lf` and predicate symbols in `lp` (Theorem 4.7, `fol_congruence`). -/
def folCongruence {S : FOSig.{u, v}} (lf : List S.Funcs) (lp : List S.Preds)
    (eqSym : S.Preds) (heq : S.arPreds eqSym = 2) : FOForm S :=
  FOForm.conj (eqEquivForm eqSym heq) (FOForm.conj
    (FOForm.bigConj (lf.map (funcCongrForm eqSym heq)))
    (FOForm.bigConj (lp.map (predCongrForm eqSym heq))))

private lemma funcs_conj {S : FOSig.{u, v}} (φ ψ : FOForm S) :
    (FOForm.conj φ ψ).funcs = φ.funcs ++ ψ.funcs := rfl
private lemma preds_conj {S : FOSig.{u, v}} (φ ψ : FOForm S) :
    (FOForm.conj φ ψ).preds = φ.preds ++ ψ.preds := rfl
private lemma funcs_imp {S : FOSig.{u, v}} (φ ψ : FOForm S) :
    (FOForm.imp φ ψ).funcs = φ.funcs ++ ψ.funcs := rfl
private lemma preds_imp {S : FOSig.{u, v}} (φ ψ : FOForm S) :
    (FOForm.imp φ ψ).preds = φ.preds ++ ψ.preds := rfl
private lemma funcs_iff {S : FOSig.{u, v}} (φ ψ : FOForm S) :
    (FOForm.iff φ ψ).funcs = (φ.funcs ++ ψ.funcs) ++ (ψ.funcs ++ φ.funcs) := rfl
private lemma preds_iff {S : FOSig.{u, v}} (φ ψ : FOForm S) :
    (FOForm.iff φ ψ).preds = (φ.preds ++ ψ.preds) ++ (ψ.preds ++ φ.preds) := rfl
private lemma funcs_all {S : FOSig.{u, v}} (φ : FOForm S) : (FOForm.all φ).funcs = φ.funcs := rfl
private lemma preds_all {S : FOSig.{u, v}} (φ : FOForm S) : (FOForm.all φ).preds = φ.preds := rfl

private lemma mem_funcs_bigConj {S : FOSig.{u, v}} {f : S.Funcs} :
    ∀ {l : List (FOForm S)}, f ∈ (FOForm.bigConj l).funcs → ∃ φ ∈ l, f ∈ φ.funcs
  | [], h => nomatch h
  | φ :: l, h => by
    change f ∈ (φ.conj (FOForm.bigConj l)).funcs at h
    rcases List.mem_append.mp h with h1 | h2
    · exact ⟨φ, by simp, h1⟩
    · obtain ⟨ψ, hm, hψ⟩ := mem_funcs_bigConj h2; exact ⟨ψ, by simp [hm], hψ⟩

private lemma mem_preds_bigConj {S : FOSig.{u, v}} {P : S.Preds} :
    ∀ {l : List (FOForm S)}, P ∈ (FOForm.bigConj l).preds → ∃ φ ∈ l, P ∈ φ.preds
  | [], h => nomatch h
  | φ :: l, h => by
    change P ∈ (φ.conj (FOForm.bigConj l)).preds at h
    rcases List.mem_append.mp h with h1 | h2
    · exact ⟨φ, by simp, h1⟩
    · obtain ⟨ψ, hm, hψ⟩ := mem_preds_bigConj h2; exact ⟨ψ, by simp [hm], hψ⟩

private lemma funcs_iterAll {S : FOSig.{u, v}} :
    ∀ (k : ℕ) (φ : FOForm S), (FOForm.iterAll k φ).funcs = φ.funcs
  | 0, _ => rfl | k + 1, φ => funcs_iterAll k φ

private lemma preds_iterAll {S : FOSig.{u, v}} :
    ∀ (k : ℕ) (φ : FOForm S), (FOForm.iterAll k φ).preds = φ.preds
  | 0, _ => rfl | k + 1, φ => preds_iterAll k φ

private lemma mem_funcs_eqAtom {S : FOSig.{u, v}} {eqSym : S.Preds} {heq : S.arPreds eqSym = 2}
    {t₁ t₂ : FOTerm S} {f : S.Funcs} (hf : f ∈ (eqAtom eqSym heq t₁ t₂).funcs) :
    f ∈ t₁.funcs ∨ f ∈ t₂.funcs := by
  obtain ⟨i, hi⟩ := FOForm.mem_funcs_atom_iff.mp hf
  rcases (by omega : i.1 = 0 ∨ i.1 = 1) with h0 | h1
  · have hi0 : i = ⟨0, by omega⟩ := Fin.ext h0; rw [hi0, vec2_zero] at hi; exact Or.inl hi
  · have hi1 : i = ⟨1, by omega⟩ := Fin.ext h1; rw [hi1, vec2_one] at hi; exact Or.inr hi

private lemma not_mem_eqAtom_var_funcs {S : FOSig.{u, v}} (eqSym : S.Preds)
    (heq : S.arPreds eqSym = 2) (x y : ℕ) {f : S.Funcs}
    (hf : f ∈ (eqAtom eqSym heq (.var x) (.var y)).funcs) : False := by
  rcases mem_funcs_eqAtom hf with hm | hm <;> nomatch hm

private lemma preds_eqAtom {S : FOSig.{u, v}} (eqSym : S.Preds) (heq : S.arPreds eqSym = 2)
    (t₁ t₂ : FOTerm S) : (eqAtom eqSym heq t₁ t₂).preds = [eqSym] := rfl

private lemma mem_funcs_eqAtom_hyp {S : FOSig.{u, v}} (eqSym : S.Preds)
    (heq : S.arPreds eqSym = 2) (k : ℕ) {f : S.Funcs} (hf : f ∈ (FOForm.bigConj
      ((List.finRange k).map fun i => eqAtom eqSym heq (.var i.1) (.var (k + i.1)))).funcs) :
    False := by
  obtain ⟨_, hχ, hf'⟩ := mem_funcs_bigConj hf
  simp only [List.mem_map] at hχ; obtain ⟨_, _, rfl⟩ := hχ
  exact not_mem_eqAtom_var_funcs eqSym heq _ _ hf'

private lemma mem_preds_eqAtom_hyp {S : FOSig.{u, v}} (eqSym : S.Preds)
    (heq : S.arPreds eqSym = 2) (k : ℕ) {P : S.Preds} (hP : P ∈ (FOForm.bigConj
      ((List.finRange k).map fun i => eqAtom eqSym heq (.var i.1) (.var (k + i.1)))).preds) :
    P = eqSym := by
  obtain ⟨_, hχ, hP'⟩ := mem_preds_bigConj hP
  simp only [List.mem_map] at hχ; obtain ⟨_, _, rfl⟩ := hχ
  rwa [preds_eqAtom, List.mem_singleton] at hP'

/-- Function symbols occurring in `folCongruence lf lp eqSym heq` all lie in `lf`
(`fol_congruence_syms`). -/
lemma folCongruence_funcs {S : FOSig.{u, v}} (lf : List S.Funcs) (lp : List S.Preds)
    (eqSym : S.Preds) (heq : S.arPreds eqSym = 2) :
    ∀ f ∈ (folCongruence lf lp eqSym heq).funcs, f ∈ lf := by
  intro f hf
  simp only [folCongruence, funcs_conj, List.mem_append] at hf
  rcases hf with h1 | h2 | h3
  · simp only [eqEquivForm, funcs_conj, funcs_all, funcs_imp, funcs_iterAll,
      List.mem_append] at h1
    rcases h1 with h | (h | h) | (h | h | h) <;>
      exact False.elim (not_mem_eqAtom_var_funcs eqSym heq _ _ h)
  · obtain ⟨χ, hχ, hfχ⟩ := mem_funcs_bigConj h2
    simp only [List.mem_map] at hχ; obtain ⟨g, hg, rfl⟩ := hχ
    simp only [funcCongrForm, funcs_iterAll, funcs_imp, List.mem_append] at hfχ
    rcases hfχ with hhyp | hconcl
    · exact False.elim (mem_funcs_eqAtom_hyp eqSym heq _ hhyp)
    · rcases mem_funcs_eqAtom hconcl with h | h <;>
        (rcases FOTerm.mem_funcs_func_iff.mp h with rfl | ⟨_, hi⟩; exact hg; simp at hi)
  · obtain ⟨χ, hχ, hfχ⟩ := mem_funcs_bigConj h3
    simp only [List.mem_map] at hχ; obtain ⟨P, _, rfl⟩ := hχ
    simp only [predCongrForm, funcs_iterAll, funcs_imp, List.mem_append] at hfχ
    rcases hfχ with hhyp | hconcl
    · exact False.elim (mem_funcs_eqAtom_hyp eqSym heq _ hhyp)
    · simp only [funcs_iff, FOForm.mem_funcs_atom_iff, List.mem_append] at hconcl
      rcases hconcl with (⟨_, h⟩ | ⟨_, h⟩) | (⟨_, h⟩ | ⟨_, h⟩) <;> simp at h

/-- Predicate symbols occurring in `folCongruence lf lp eqSym heq` all lie in `eqSym :: lp`
(`fol_congruence_rels`). -/
lemma folCongruence_preds {S : FOSig.{u, v}} (lf : List S.Funcs) (lp : List S.Preds)
    (eqSym : S.Preds) (heq : S.arPreds eqSym = 2) :
    ∀ P ∈ (folCongruence lf lp eqSym heq).preds, P = eqSym ∨ P ∈ lp := by
  intro P hP
  simp only [folCongruence, preds_conj, List.mem_append] at hP
  rcases hP with h1 | h2 | h3
  · simp only [eqEquivForm, preds_conj, preds_all, preds_imp, preds_iterAll,
      preds_eqAtom, List.mem_append, List.mem_singleton] at h1
    rcases h1 with h | (h | h) | (h | h | h) <;> exact Or.inl h
  · obtain ⟨χ, hχ, hPχ⟩ := mem_preds_bigConj h2
    simp only [List.mem_map] at hχ; obtain ⟨f, _, rfl⟩ := hχ
    simp only [funcCongrForm, preds_iterAll, preds_imp, List.mem_append] at hPχ
    rcases hPχ with hhyp | hconcl
    · exact Or.inl (mem_preds_eqAtom_hyp eqSym heq _ hhyp)
    · rw [preds_eqAtom, List.mem_singleton] at hconcl; exact Or.inl hconcl
  · obtain ⟨χ, hχ, hPχ⟩ := mem_preds_bigConj h3
    simp only [List.mem_map] at hχ; obtain ⟨Q, hQ, rfl⟩ := hχ
    simp only [predCongrForm, preds_iterAll, preds_imp, List.mem_append] at hPχ
    rcases hPχ with hhyp | hconcl
    · exact Or.inl (mem_preds_eqAtom_hyp eqSym heq _ hhyp)
    · simp only [preds_iff, FOForm.preds_atom, List.mem_append, List.mem_singleton] at hconcl
      rcases hconcl with (rfl | rfl) | (rfl | rfl) <;> exact Or.inr hQ

/-- Satisfaction characterization of `folCongruence` (`fol_sem_congruence`). -/
lemma folCongruence_sat_iff {S : FOSig.{u, v}} {D : Type w} (M : FOModel S D)
    (lf : List S.Funcs) (lp : List S.Preds) (eqSym : S.Preds) (heq : S.arPreds eqSym = 2)
    (ρ : ℕ → D) :
    (folCongruence lf lp eqSym heq).Sat M ρ ↔
    Equivalence (fun x y : D => vec2 heq x y ∈ M.evalPred eqSym) ∧
    (∀ f ∈ lf, ∀ v w : Fin (S.arFuncs f) → D,
      (∀ i, vec2 heq (v i) (w i) ∈ M.evalPred eqSym) →
      vec2 heq (M.evalFunc f v) (M.evalFunc f w) ∈ M.evalPred eqSym) ∧
    (∀ P ∈ lp, ∀ v w : Fin (S.arPreds P) → D,
      (∀ i, vec2 heq (v i) (w i) ∈ M.evalPred eqSym) →
      (v ∈ M.evalPred P ↔ w ∈ M.evalPred P)) := by
  simp only [folCongruence, FOForm.sat_conj, FOForm.sat_bigConj, List.mem_map,
    forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, eqEquivForm_sat_iff,
    funcCongrForm_sat_iff, predCongrForm_sat_iff]

/-- Theorem 4.7 (`FIN_DEC_EQ_SAT_FIN_DEC_SAT`, `thm:uninterpret`): Synthetic many-one reduction
from finite satisfiability with interpreted equality `FSATEQ S eqSym heq` to equality-free
`FSAT S`. -/
def fsateq_reduces_fsat (S : FOSig.{u, v}) (eqSym : S.Preds) (heq : S.arPreds eqSym = 2) :
    ManyOneRed (FSATEQ S eqSym heq) (FSAT S) where
  toFun φ := φ.conj (folCongruence φ.funcs (eqSym :: φ.preds) eqSym heq)
  spec φ := by
    constructor
    · rintro ⟨D, M, hfin, hdec, ρ, heqM, hsat⟩
      refine ⟨D, M, hfin, hdec, ρ, (FOForm.sat_conj _ _ _ _).mpr ⟨hsat,
        (folCongruence_sat_iff M φ.funcs (eqSym :: φ.preds) eqSym heq ρ).mpr
          ⟨⟨fun x => (heqM x x).mpr rfl, fun h => (heqM _ _).mpr ((heqM _ _).mp h).symm,
            fun h1 h2 => (heqM _ _).mpr (((heqM _ _).mp h1).trans ((heqM _ _).mp h2))⟩,
           fun f _ v w hvw => by
             have hvweq : v = w := funext fun i => (heqM _ _).mp (hvw i)
             subst hvweq; exact (heqM _ _).mpr rfl,
           fun P _ v w hvw => by
             have hvweq : v = w := funext fun i => (heqM _ _).mp (hvw i)
             subst hvweq; exact Iff.rfl⟩⟩⟩
    · rintro ⟨D, M, hfin, hdec, ρ, hsat⟩
      rw [FOForm.sat_conj, folCongruence_sat_iff] at hsat
      rcases hsat with ⟨hφ, heqv, hcf, hcp⟩
      let eqRel : D → D → Prop := fun x y => vec2 heq x y ∈ M.evalPred eqSym
      let q := decidable_equiv_fin_quotient eqRel heqv (fun x y => hdec eqSym (vec2 heq x y))
        hfin.elems (fun x => ⟨x, hfin.complete x, heqv.refl x⟩)
      refine ⟨Fin q.card, quotModel M q, listFiniteFin q.card, decidableQuotModel hdec q,
        fun x => q.cls (ρ x), fun p₁ p₂ => ?_, ?_⟩
      · simp only [quotModel_evalPred, vec2_comp]
        exact (q.eqv_iff (q.repr p₁) (q.repr p₂)).trans (by rw [q.cls_repr p₁, q.cls_repr p₂])
      · exact (quotModel_sat_iff M φ.funcs (eqSym :: φ.preds) heqv q hcf hcp
          ρ (fun _ h => h) (fun P h => List.mem_cons_of_mem eqSym h)).mpr hφ

/-! ### Lemma 4.8: From Discrete Signatures to Finite Positional Signatures -/

private def memDec {α : Type u} [DecidableEq α] (a : α) : List α → Bool
  | [] => false
  | x :: l => if x = a then true else memDec a l

private lemma memDec_eq_true_iff {α : Type u} [DecidableEq α] (a : α) :
    ∀ l : List α, memDec a l = true ↔ a ∈ l
  | [] => by simp [memDec]
  | x :: l => by
    simp only [memDec, List.mem_cons]
    split_ifs with h
    · subst h; exact ⟨fun _ => Or.inl rfl, fun _ => rfl⟩
    · exact (memDec_eq_true_iff a l).trans
        ⟨Or.inr, fun hm => hm.resolve_left (fun he => h he.symm)⟩

private def dedupList {α : Type u} [DecidableEq α] : List α → List α
  | [] => []
  | a :: l => let l' := dedupList l; if memDec a l' then l' else a :: l'

private lemma mem_dedupList_iff {α : Type u} [DecidableEq α] (a : α) :
    ∀ l : List α, a ∈ dedupList l ↔ a ∈ l
  | [] => by simp [dedupList]
  | x :: l => by
    simp only [dedupList, List.mem_cons]
    by_cases hmem : memDec x (dedupList l) = true
    · simp only [hmem, ↓reduceIte]
      have hx : x ∈ dedupList l := (memDec_eq_true_iff x (dedupList l)).mp hmem
      exact ⟨fun ha => Or.inr ((mem_dedupList_iff a l).mp ha),
        fun | Or.inl rfl => hx | Or.inr ha => (mem_dedupList_iff a l).mpr ha⟩
    · simp only [hmem, Bool.false_eq_true, ↓reduceIte, List.mem_cons]
      exact or_congr_right (mem_dedupList_iff a l)

private lemma pairwise_ne_dedupList {α : Type u} [DecidableEq α] :
    ∀ l : List α, (dedupList l).Pairwise (· ≠ ·)
  | [] => List.Pairwise.nil
  | x :: l => by
    simp only [dedupList]
    by_cases hmem : memDec x (dedupList l) = true
    · simp only [hmem, ↓reduceIte]; exact pairwise_ne_dedupList l
    · simp only [hmem, Bool.false_eq_true, ↓reduceIte]
      refine List.Pairwise.cons (fun y hy hxy => hmem ((memDec_eq_true_iff x _).mpr (hxy ▸ hy)))
        (pairwise_ne_dedupList l)

private lemma fin_ext_of_pairwise_ne {α : Type u} :
    ∀ {l : List α}, l.Pairwise (· ≠ ·) →
      ∀ {i j : Fin l.length}, l[i.1]'i.2 = l[j.1]'j.2 → i = j
  | [], _, i, _, _ => i.elim0
  | _ :: _, _, ⟨0, _⟩, ⟨0, _⟩, _ => rfl
  | _ :: l', List.Pairwise.cons hall _, ⟨0, _⟩, ⟨j + 1, hj⟩, heq =>
    absurd heq (hall (l'[j]'(Nat.lt_of_succ_lt_succ hj)) (List.getElem_mem _))
  | _ :: l', List.Pairwise.cons hall _, ⟨i + 1, hi⟩, ⟨0, _⟩, heq =>
    absurd heq.symm (hall (l'[i]'(Nat.lt_of_succ_lt_succ hi)) (List.getElem_mem _))
  | _ :: _, List.Pairwise.cons _ hrest, ⟨i + 1, hi⟩, ⟨j + 1, hj⟩, heq =>
    Fin.ext (congrArg Nat.succ (congrArg Fin.val (fin_ext_of_pairwise_ne hrest
      (i := ⟨i, Nat.lt_of_succ_lt_succ hi⟩) (j := ⟨j, Nat.lt_of_succ_lt_succ hj⟩) heq)))

/-- Canonical list of distinct function symbols occurring in `φ`. -/
def finFuncsList {S : FOSig.{u, v}} (φ : FOForm S) [DecidableEq S.Funcs] : List S.Funcs :=
  dedupList φ.funcs

/-- Canonical list of distinct relation symbols occurring in `φ`. -/
def finPredsList {S : FOSig.{u, v}} (φ : FOForm S) [DecidableEq S.Preds] : List S.Preds :=
  dedupList φ.preds

/-- Mapping from `Fin (finFuncsList φ).length` back to `S.Funcs`. -/
@[expose] def finFuncsMap {S : FOSig.{u, v}} (φ : FOForm S) [DecidableEq S.Funcs] :
    Fin (finFuncsList φ).length → S.Funcs :=
  fun i => (finFuncsList φ)[i.1]'i.2

/-- Mapping from `Fin (finPredsList φ).length` back to `S.Preds`. -/
@[expose] def finPredsMap {S : FOSig.{u, v}} (φ : FOForm S) [DecidableEq S.Preds] :
    Fin (finPredsList φ).length → S.Preds :=
  fun j => (finPredsList φ)[j.1]'j.2

/-- Injectivity of `finFuncsMap φ`. -/
theorem finFuncsMap_injective {S : FOSig.{u, v}} (φ : FOForm S) [DecidableEq S.Funcs] :
    Function.Injective (finFuncsMap φ) :=
  fun _ _ h => fin_ext_of_pairwise_ne (pairwise_ne_dedupList φ.funcs) h

/-- Injectivity of `finPredsMap φ`. -/
theorem finPredsMap_injective {S : FOSig.{u, v}} (φ : FOForm S) [DecidableEq S.Preds] :
    Function.Injective (finPredsMap φ) :=
  fun _ _ h => fin_ext_of_pairwise_ne (pairwise_ne_dedupList φ.preds) h

/-- Finite positional signature `(Fin n; Fin m)` associated with `φ` (Lemma 4.8). -/
abbrev finFOSig {S : FOSig.{u, v}} (φ : FOForm S) [DecidableEq S.Funcs] [DecidableEq S.Preds] :
    FOSig.{0, 0} where
  Funcs := Fin (finFuncsList φ).length
  Preds := Fin (finPredsList φ).length
  arFuncs i := S.arFuncs (finFuncsMap φ i)
  arPreds j := S.arPreds (finPredsMap φ j)

private def lookupFinIdx {α : Type u} [DecidableEq α] (a : α) :
    ∀ (l : List α), a ∈ l → { i : Fin l.length // l[i.1]'i.2 = a }
  | [], h => False.elim (nomatch h)
  | x :: l', h =>
    if hxa : x = a then ⟨⟨0, Nat.zero_lt_succ _⟩, hxa⟩
    else
      have hm : a ∈ l' := (List.mem_cons.mp h).resolve_left (fun he => hxa he.symm)
      let ⟨⟨i, hi⟩, heq⟩ := lookupFinIdx a l' hm
      ⟨⟨i + 1, Nat.succ_lt_succ hi⟩, heq⟩

private def transTerm {S : FOSig.{u, v}} [DecidableEq S.Funcs] [DecidableEq S.Preds]
    (φ : FOForm S) : ∀ (t : FOTerm S), (∀ f ∈ t.funcs, f ∈ finFuncsList φ) →
      FOTerm (finFOSig φ)
  | .var x, _ => .var x
  | .func f ts, hf =>
    let idx := lookupFinIdx f (finFuncsList φ) (hf f (FOTerm.mem_funcs_func_iff.mpr (Or.inl rfl)))
    .func idx.1 fun k => transTerm φ (ts (Fin.cast (congrArg S.arFuncs idx.2) k)) fun g hg =>
      hf g (FOTerm.mem_funcs_func_iff.mpr (Or.inr ⟨_, hg⟩))

private def transForm {S : FOSig.{u, v}} [DecidableEq S.Funcs] [DecidableEq S.Preds]
    (φ : FOForm S) : ∀ (χ : FOForm S),
      (∀ f ∈ χ.funcs, f ∈ finFuncsList φ) →
      (∀ P ∈ χ.preds, P ∈ finPredsList φ) → FOForm (finFOSig φ)
  | .bot, _, _ => .bot
  | .atom P ts, hf, hp =>
    let idx := lookupFinIdx P (finPredsList φ) (hp P (by simp))
    .atom idx.1 fun k => transTerm φ (ts (Fin.cast (congrArg S.arPreds idx.2) k)) fun g hg =>
      hf g (FOForm.mem_funcs_atom_iff.mpr ⟨_, hg⟩)
  | .bin op χ₁ χ₂, hf, hp =>
    .bin op
      (transForm φ χ₁ (fun f h => hf f (by simp [h])) (fun P h => hp P (by simp [h])))
      (transForm φ χ₂ (fun f h => hf f (by simp [h])) (fun P h => hp P (by simp [h])))
  | .quant q χ, hf, hp => .quant q (transForm φ χ hf hp)

/-- Translation of `φ` into the finite positional signature `finFOSig φ` (Lemma 4.8). -/
def toFinFOForm {S : FOSig.{u, v}} (φ : FOForm S) [DecidableEq S.Funcs] [DecidableEq S.Preds] :
    FOForm (finFOSig φ) :=
  transForm φ φ
    (fun f hf => (mem_dedupList_iff f φ.funcs).mpr hf)
    (fun P hp => (mem_dedupList_iff P φ.preds).mpr hp)

private def pullbackFinSigModel {S : FOSig.{u, v}} [DecidableEq S.Funcs] [DecidableEq S.Preds]
    (φ : FOForm S) {D : Type w} (M : FOModel S D) : FOModel (finFOSig φ) D where
  evalFunc i v := M.evalFunc (finFuncsMap φ i) v
  evalPred j := M.evalPred (finPredsMap φ j)

private lemma evalFunc_congr_sym {S : FOSig.{u, v}} {D : Type w} (M : FOModel S D)
    {f₁ f₂ : S.Funcs} (h : f₁ = f₂) (v : Fin (S.arFuncs f₁) → D) :
    M.evalFunc f₁ v = M.evalFunc f₂ (fun k => v (Fin.cast (congrArg S.arFuncs h.symm) k)) := by
  subst h; rfl

private lemma evalPred_congr_sym {S : FOSig.{u, v}} {D : Type w} (M : FOModel S D)
    {P₁ P₂ : S.Preds} (h : P₁ = P₂) (v : Fin (S.arPreds P₁) → D) :
    v ∈ M.evalPred P₁ ↔
    (fun k => v (Fin.cast (congrArg S.arPreds h.symm) k)) ∈ M.evalPred P₂ := by
  subst h; rfl

private lemma transTerm_pullback_eval {S : FOSig.{u, v}} [DecidableEq S.Funcs]
    [DecidableEq S.Preds] (φ : FOForm S) {D : Type w} (M : FOModel S D) (ρ : ℕ → D) :
    ∀ (t : FOTerm S) (hf : ∀ f ∈ t.funcs, f ∈ finFuncsList φ),
      (transTerm φ t hf).eval (pullbackFinSigModel φ M) ρ = t.eval M ρ
  | .var _, _ => rfl
  | .func f ts, hf => by
    let idx := lookupFinIdx f (finFuncsList φ) (hf f (FOTerm.mem_funcs_func_iff.mpr (Or.inl rfl)))
    have hi : finFuncsMap φ idx.1 = f := idx.2
    change M.evalFunc (finFuncsMap φ idx.1) _ = M.evalFunc f _
    rw [evalFunc_congr_sym M hi]
    congr 1; funext k
    exact (transTerm_pullback_eval φ M ρ _ _).trans
      (congrArg (fun i => (ts i).eval M ρ) (Fin.ext rfl))

private lemma transForm_pullback_sat_iff {S : FOSig.{u, v}} [DecidableEq S.Funcs]
    [DecidableEq S.Preds] (φ : FOForm S) {D : Type w} (M : FOModel S D) :
    ∀ (χ : FOForm S) (hf : ∀ f ∈ χ.funcs, f ∈ finFuncsList φ)
      (hp : ∀ P ∈ χ.preds, P ∈ finPredsList φ) (ρ : ℕ → D),
      (transForm φ χ hf hp).Sat (pullbackFinSigModel φ M) ρ ↔ χ.Sat M ρ
  | .bot, _, _, _ => Iff.rfl
  | .atom P ts, hf, hp, ρ => by
    let idx := lookupFinIdx P (finPredsList φ) (hp P (by simp))
    have hj : finPredsMap φ idx.1 = P := idx.2
    change _ ∈ M.evalPred (finPredsMap φ idx.1) ↔ _ ∈ M.evalPred P
    rw [evalPred_congr_sym M hj]
    exact iff_of_eq (congrArg (· ∈ M.evalPred P) (funext fun k =>
      (transTerm_pullback_eval φ M ρ _ _).trans
        (congrArg (fun i => (ts i).eval M ρ) (Fin.ext rfl))))
  | .bin op χ₁ χ₂, hf, hp, ρ => by
    have h₁ := transForm_pullback_sat_iff φ M χ₁
      (fun f h => hf f (by simp [h])) (fun P h => hp P (by simp [h])) ρ
    have h₂ := transForm_pullback_sat_iff φ M χ₂
      (fun f h => hf f (by simp [h])) (fun P h => hp P (by simp [h])) ρ
    cases op with
    | imp => exact imp_congr h₁ h₂
    | conj => exact and_congr h₁ h₂
    | disj => exact or_congr h₁ h₂
  | .quant q χ, hf, hp, ρ => by
    have hstep := fun a : D => transForm_pullback_sat_iff φ M χ hf hp (deBruijnExt a ρ)
    cases q with | all => exact forall_congr' hstep | ex => exact exists_congr hstep

private def pushforwardFinSigModel {S : FOSig.{u, v}} [DecidableEq S.Funcs] [DecidableEq S.Preds]
    (φ : FOForm S) {D : Type w} (M' : FOModel (finFOSig φ) D) (d₀ : D) : FOModel S D where
  evalFunc f v :=
    if hf : f ∈ finFuncsList φ then
      let idx := lookupFinIdx f (finFuncsList φ) hf
      M'.evalFunc idx.1 (fun k => v (Fin.cast (congrArg S.arFuncs idx.2) k))
    else d₀
  evalPred P :=
    if hp : P ∈ finPredsList φ then
      let idx := lookupFinIdx P (finPredsList φ) hp
      {v | (fun k => v (Fin.cast (congrArg S.arPreds idx.2) k)) ∈ M'.evalPred idx.1}
    else ∅

@[instance_reducible]
private def decidablePushforwardFinSigModel {S : FOSig.{u, v}} [DecidableEq S.Funcs]
    [DecidableEq S.Preds] (φ : FOForm S) {D : Type w} {M' : FOModel (finFOSig φ) D}
    (hdec' : FOModelDecidable M') (d₀ : D) :
    FOModelDecidable (pushforwardFinSigModel φ M' d₀) := by
  intro P v
  by_cases hp : P ∈ finPredsList φ
  · simp only [pushforwardFinSigModel, hp, ↓reduceDIte]; exact hdec' _ _
  · simp only [pushforwardFinSigModel, hp, ↓reduceDIte]; exact isFalse id

private lemma transTerm_pushforward_eval {S : FOSig.{u, v}} [DecidableEq S.Funcs]
    [DecidableEq S.Preds] (φ : FOForm S) {D : Type w} (M' : FOModel (finFOSig φ) D)
    (d₀ : D) (ρ : ℕ → D) :
    ∀ (t : FOTerm S) (hf : ∀ f ∈ t.funcs, f ∈ finFuncsList φ),
      t.eval (pushforwardFinSigModel φ M' d₀) ρ = (transTerm φ t hf).eval M' ρ
  | .var _, _ => rfl
  | .func f ts, hf => by
    have hf0 : f ∈ finFuncsList φ := hf f (FOTerm.mem_funcs_func_iff.mpr (Or.inl rfl))
    simp only [transTerm, FOTerm.eval_func, pushforwardFinSigModel, hf0, ↓reduceDIte]
    congr 1; funext k; exact transTerm_pushforward_eval φ M' d₀ ρ _ _

private lemma transForm_pushforward_sat_iff {S : FOSig.{u, v}} [DecidableEq S.Funcs]
    [DecidableEq S.Preds] (φ : FOForm S) {D : Type w} (M' : FOModel (finFOSig φ) D) (d₀ : D) :
    ∀ (χ : FOForm S) (hf : ∀ f ∈ χ.funcs, f ∈ finFuncsList φ)
      (hp : ∀ P ∈ χ.preds, P ∈ finPredsList φ) (ρ : ℕ → D),
      χ.Sat (pushforwardFinSigModel φ M' d₀) ρ ↔ (transForm φ χ hf hp).Sat M' ρ
  | .bot, _, _, _ => Iff.rfl
  | .atom P ts, hf, hp, ρ => by
    have hp0 : P ∈ finPredsList φ := hp P (by simp)
    simp only [transForm, FOForm.sat_atom, pushforwardFinSigModel, hp0, ↓reduceDIte]
    exact iff_of_eq (congrArg (· ∈ M'.evalPred _)
      (funext fun k => transTerm_pushforward_eval φ M' d₀ ρ _ _))
  | .bin op χ₁ χ₂, hf, hp, ρ => by
    have h₁ := transForm_pushforward_sat_iff φ M' d₀ χ₁
      (fun f h => hf f (by simp [h])) (fun P h => hp P (by simp [h])) ρ
    have h₂ := transForm_pushforward_sat_iff φ M' d₀ χ₂
      (fun f h => hf f (by simp [h])) (fun P h => hp P (by simp [h])) ρ
    cases op with
    | imp => exact imp_congr h₁ h₂
    | conj => exact and_congr h₁ h₂
    | disj => exact or_congr h₁ h₂
  | .quant q χ, hf, hp, ρ => by
    have hstep := fun a : D => transForm_pushforward_sat_iff φ M' d₀ χ hf hp (deBruijnExt a ρ)
    cases q with | all => exact forall_congr' hstep | ex => exact exists_congr hstep

/-- Equi-satisfiability between `φ` and `toFinFOForm φ` for `FSAT` (Lemma 4.8). -/
theorem fsat_toFinFOForm_iff {S : FOSig.{u, v}} (φ : FOForm S) [DecidableEq S.Funcs]
    [DecidableEq S.Preds] : FSAT S φ ↔ FSAT (finFOSig φ) (toFinFOForm φ) := by
  constructor
  · rintro ⟨D, M, hfin, hdec, ρ, hsat⟩
    exact ⟨D, pullbackFinSigModel φ M, hfin, fun j v => hdec (finPredsMap φ j) v, ρ,
      (transForm_pullback_sat_iff φ M φ _ _ ρ).mpr hsat⟩
  · rintro ⟨D, M', hfin, hdec', ρ, hsat⟩
    exact ⟨D, pushforwardFinSigModel φ M' (ρ 0), hfin,
      decidablePushforwardFinSigModel φ hdec' (ρ 0), ρ,
      (transForm_pushforward_sat_iff φ M' (ρ 0) φ _ _ ρ).mpr hsat⟩

/-- Equi-satisfiability between `φ` and `toFinFOForm φ` for `FSAT'` (Lemma 4.8). -/
theorem fsat'_toFinFOForm_iff {S : FOSig.{u, v}} (φ : FOForm S) [DecidableEq S.Funcs]
    [DecidableEq S.Preds] : FSAT' S φ ↔ FSAT' (finFOSig φ) (toFinFOForm φ) :=
  fsat_iff_fsat'.symm.trans ((fsat_toFinFOForm_iff φ).trans fsat_iff_fsat')

/-- Bundled result of Lemma 4.8 (`Sig_discrete_to_pos`): finite positional signature `(Fin n;
Fin m)`, arity-preserving embeddings into `S`, and an equi-satisfiable formula. -/
structure FinSigForm {S : FOSig.{u, v}} (φ : FOForm S) : Type (max u v) where
  /-- Number of distinct function symbols in `φ`. -/
  numFuncs : ℕ
  /-- Number of distinct predicate symbols in `φ`. -/
  numPreds : ℕ
  /-- Function symbol arities on `Fin numFuncs`. -/
  arF : Fin numFuncs → ℕ
  /-- Predicate symbol arities on `Fin numPreds`. -/
  arP : Fin numPreds → ℕ
  /-- Embedding from `Fin numFuncs` to `S.Funcs`. -/
  fMap : Fin numFuncs → S.Funcs
  /-- Embedding from `Fin numPreds` to `S.Preds`. -/
  pMap : Fin numPreds → S.Preds
  /-- Arity preservation for function symbols. -/
  arF_eq : ∀ i, S.arFuncs (fMap i) = arF i
  /-- Arity preservation for predicate symbols. -/
  arP_eq : ∀ j, S.arPreds (pMap j) = arP j
  /-- Formula over the finite positional signature `⟨Fin numFuncs, Fin numPreds, arF, arP⟩`. -/
  formula : FOForm ⟨Fin numFuncs, Fin numPreds, arF, arP⟩
  /-- Equi-satisfiability for `FSAT`. -/
  fsat_iff : FSAT S φ ↔ FSAT ⟨Fin numFuncs, Fin numPreds, arF, arP⟩ formula
  /-- Equi-satisfiability for `FSAT'`. -/
  fsat'_iff : FSAT' S φ ↔ FSAT' ⟨Fin numFuncs, Fin numPreds, arF, arP⟩ formula

/-- Lemma 4.8 (`Sig_discrete_to_pos`, `lem:signature_finite`): Any formula `φ` over a discrete
signature `S` computes a finite positional signature `⟨Fin n, Fin m, arF, arP⟩`, arity-preserving
maps back to `S`, and an equi-satisfiable formula `ψ`. -/
def sig_discrete_to_pos {S : FOSig.{u, v}} (φ : FOForm S) [DecidableEq S.Funcs]
    [DecidableEq S.Preds] : FinSigForm φ where
  numFuncs := (finFuncsList φ).length
  numPreds := (finPredsList φ).length
  arF := (finFOSig φ).arFuncs
  arP := (finFOSig φ).arPreds
  fMap := finFuncsMap φ
  pMap := finPredsMap φ
  arF_eq _ := rfl
  arP_eq _ := rfl
  formula := toFinFOForm φ
  fsat_iff := fsat_toFinFOForm_iff φ
  fsat'_iff := fsat'_toFinFOForm_iff φ

end Papers.arxiv_2104_14445
