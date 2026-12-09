/-
Copyright (c) 2026 Pedro Bonilla Nadal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Papers.bonilla_nadal_2021.Basic

/-!
# Master Thesis Ch. 5 (Seely 1984): The Syntactic Locally Cartesian Closed Category `C(M)`

Construction and properties of the syntactic category `C(M)` of an extensional
Martin-Löf theory `M`:

* `Theory.CM`: the syntactic category `C(M)` of closed types and closed function terms.
* `Theory.cartesianCM`: `C(M)` is Cartesian (terminal object `1` and binary products).
* `Theory.pullbacksCM`: pullbacks `Σ x:a. Σ y:c. I(f(x), g(y))` in `C(M)`.
* `Theory.cccCM`: `C(M)` is Cartesian closed, with explicit currying `phi`, `phiInv`, `evalArr`.
* `Theory.PM` and `Theory.cccPM`: the strict `C(M)`-indexed category `P(M)` of dependent
  families and its fiberwise Cartesian closed structure.
* `Theory.lemma531`, `Theory.lemma532`, `Theory.prop535`: the equivalence `C(M)/a ≃ P(M)(a)`.
* `Theory.lccCM`: `C(M)` is locally Cartesian closed (every slice is Cartesian closed),
  together with strict reindexing compatibility `Theory.beck_obj` and `Theory.beck_map`.
-/

public section

namespace Papers.bonilla_nadal_2021

universe u u' w₁ w₂ w₃

namespace Theory

variable {M : Theory.{u}}

/-! ## Def. 5.3.1: the category `C(M)` -/

/-- `1_a := λ x^a. x`. -/
@[expose] def idArr (A : M.Ty) : M.Tm (M.Arr A A) := M.lam (fun x => x)

/-- `g ∘ f := λ x^a. g(f(x))`. -/
@[expose] def comp {A B C : M.Ty} (g : M.Tm (M.Arr B C)) (f : M.Tm (M.Arr A B)) :
    M.Tm (M.Arr A C) :=
  M.lam (fun x => M.app g (M.app f x))

@[simp] theorem app_idArr {A : M.Ty} (x : M.Tm A) : M.app (idArr A) x = x := M.beta _ _

@[simp] theorem app_comp {A B C : M.Ty} (g : M.Tm (M.Arr B C)) (f : M.Tm (M.Arr A B))
    (x : M.Tm A) : M.app (comp g f) x = M.app g (M.app f x) := M.beta _ _

theorem app_eq_of_comp_eq {A B C D : M.Ty} {f : M.Tm (M.Arr B D)} {u : M.Tm (M.Arr A B)}
    {g : M.Tm (M.Arr C D)} {w : M.Tm (M.Arr A C)} (h : comp f u = comp g w) (x : M.Tm A) :
    M.app f (M.app u x) = M.app g (M.app w x) := by
  have := congrArg (fun k => M.app k x) h
  simpa using this

variable (M)

/-- Def. 5.3.1: objects of `C(M)` are the closed types, arrows `a → b` are the
    closed terms of type `a → b`. -/
@[expose, reducible] def CM : Cat.{u} where
  Obj := M.Ty
  Hom a b := M.Tm (M.Arr a b)
  id := idArr
  comp := comp
  id_comp f := fun_ext (fun x => by simp)
  comp_id f := fun_ext (fun x => by simp)
  assoc h g f := fun_ext (fun x => by simp)

variable {M}

@[simp] theorem CM_id (A : M.Ty) : (CM M).id A = idArr A := rfl

theorem CM_comp {A B C : M.Ty} (g : (CM M).Hom B C) (f : (CM M).Hom A B) :
    (CM M).comp g f = comp g f := rfl

/-! ## Prop. 5.3.1: `C(M)` is Cartesian -/

/-- The unique arrow `λ x^a. ∗ : a → 1`. -/
def toUnit (A : M.Ty) : M.Tm (M.Arr A M.Unit) := M.lam (fun _ => M.star)

def fstArr {A B : M.Ty} : M.Tm (M.Arr (M.Prod A B) A) := M.lam (fun c => M.fst c)
def sndArr {A B : M.Ty} : M.Tm (M.Arr (M.Prod A B) B) := M.lam (fun c => M.snd c)
def pairArr {Q A B : M.Ty} (f : M.Tm (M.Arr Q A)) (g : M.Tm (M.Arr Q B)) :
    M.Tm (M.Arr Q (M.Prod A B)) :=
  M.lam (fun q => M.pair (B := fun _ => B) (M.app f q) (M.app g q))

@[simp] theorem app_fstArr {A B : M.Ty} (c : M.Tm (M.Prod A B)) :
    M.app (fstArr (A := A) (B := B)) c = M.fst c := M.beta _ _
@[simp] theorem app_sndArr {A B : M.Ty} (c : M.Tm (M.Prod A B)) :
    M.app (sndArr (A := A) (B := B)) c = M.snd c := M.beta _ _
@[simp] theorem app_pairArr {Q A B : M.Ty} (f : M.Tm (M.Arr Q A)) (g : M.Tm (M.Arr Q B))
    (q : M.Tm Q) : M.app (pairArr f g) q = M.pair (B := fun _ => B) (M.app f q) (M.app g q) :=
  M.beta _ _

theorem toUnit_uniq {A : M.Ty} (f : M.Tm (M.Arr A M.Unit)) : f = toUnit A :=
  fun_ext (fun x => by unfold toUnit; rw [app_lam]; exact M.unit_eta _)

theorem fstArr_pairArr {Q A B : M.Ty} (f : M.Tm (M.Arr Q A)) (g : M.Tm (M.Arr Q B)) :
    comp fstArr (pairArr f g) = f := fun_ext (fun q => by simp)

theorem sndArr_pairArr {Q A B : M.Ty} (f : M.Tm (M.Arr Q A)) (g : M.Tm (M.Arr Q B)) :
    comp sndArr (pairArr f g) = g := fun_ext (fun q => by simp)

theorem pairArr_uniq {Q A B : M.Ty} (h : M.Tm (M.Arr Q (M.Prod A B))) :
    h = pairArr (comp fstArr h) (comp sndArr h) := fun_ext (fun q => by simp [M.sigma_eta])

/-- Prop. 5.3.1: `1` is terminal (`t : 1` implies `t = ∗`, so `λ x^a. ∗` is the
    only arrow `a → 1`) and `a × b` with `π`, `π'` is a product. -/
def cartesianCM : Cartesian (CM M) where
  term := M.Unit
  toTerm := toUnit
  toTerm_uniq f := toUnit_uniq f
  prod := M.Prod
  fst := fstArr
  snd := sndArr
  pair := pairArr
  fst_pair f g := fstArr_pairArr f g
  snd_pair f g := sndArr_pairArr f g
  pair_uniq h := pairArr_uniq h

/-! ## Prop. 5.3.2: pullbacks `a ×_b c := Σ x^a. Σ y^c. I(f(x), g(y))` -/

/-- The pullback object. -/
abbrev PbTy {A B C : M.Ty} (f : M.Tm (M.Arr A C)) (g : M.Tm (M.Arr B C)) : M.Ty :=
  M.Sigma A (fun x => M.Sigma B (fun y => M.Id (M.app f x) (M.app g y)))

/-- `p1 = π`. -/
@[expose] def pbP1 {A B C : M.Ty} (f : M.Tm (M.Arr A C)) (g : M.Tm (M.Arr B C)) :
    M.Tm (M.Arr (PbTy f g) A) := M.lam (fun w => M.fst w)

/-- `p2 = π ∘ π'`. -/
def pbP2 {A B C : M.Ty} (f : M.Tm (M.Arr A C)) (g : M.Tm (M.Arr B C)) :
    M.Tm (M.Arr (PbTy f g) B) := M.lam (fun w => M.fst (M.snd w))

/-- The mediating arrow `u = λ x^q. ⟨f'(x), ⟨g'(x), ρ(x)⟩⟩`. -/
def pbLift {Q A B C : M.Ty} (f : M.Tm (M.Arr A C)) (g : M.Tm (M.Arr B C))
    (u : M.Tm (M.Arr Q A)) (w : M.Tm (M.Arr Q B)) (h : comp f u = comp g w) :
    M.Tm (M.Arr Q (PbTy f g)) :=
  M.lam (fun q => M.pair (B := fun x => M.Sigma B (fun y => M.Id (M.app f x) (M.app g y)))
    (M.app u q) (M.pair (M.app w q) (ofEq (app_eq_of_comp_eq h q))))

@[simp] theorem app_pbP1 {A B C : M.Ty} (f : M.Tm (M.Arr A C)) (g : M.Tm (M.Arr B C))
    (w : M.Tm (PbTy f g)) : M.app (pbP1 f g) w = M.fst w := M.beta _ _

@[simp] theorem app_pbP2 {A B C : M.Ty} (f : M.Tm (M.Arr A C)) (g : M.Tm (M.Arr B C))
    (w : M.Tm (PbTy f g)) : M.app (pbP2 f g) w = M.fst (M.snd w) := M.beta _ _

/-- Elements of the pullback are determined by their two projections. -/
theorem pb_ext {A B C : M.Ty} {f : M.Tm (M.Arr A C)} {g : M.Tm (M.Arr B C)}
    {w w' : M.Tm (PbTy f g)} (h1 : M.fst w = M.fst w') (h2 : M.fst (M.snd w) = M.fst (M.snd w')) :
    w = w' :=
  sigma_ext h1 (sig_id_heq (congrArg (M.app f) h1) h2)

theorem pb_comm {A B C : M.Ty} (f : M.Tm (M.Arr A C)) (g : M.Tm (M.Arr B C)) :
    comp f (pbP1 f g) = comp g (pbP2 f g) :=
  fun_ext (fun w => by simpa using M.reflect (M.snd (M.snd w)))

theorem pbLift_p1 {Q A B C : M.Ty} (f : M.Tm (M.Arr A C)) (g : M.Tm (M.Arr B C))
    (u : M.Tm (M.Arr Q A)) (w : M.Tm (M.Arr Q B)) (h : comp f u = comp g w) :
    comp (pbP1 f g) (pbLift f g u w h) = u :=
  fun_ext (fun q => by simp [pbLift])

theorem pbLift_p2 {Q A B C : M.Ty} (f : M.Tm (M.Arr A C)) (g : M.Tm (M.Arr B C))
    (u : M.Tm (M.Arr Q A)) (w : M.Tm (M.Arr Q B)) (h : comp f u = comp g w) :
    comp (pbP2 f g) (pbLift f g u w h) = w :=
  fun_ext (fun q => by simp [pbLift])

theorem app_pbLift {Q A B C : M.Ty} (f : M.Tm (M.Arr A C)) (g : M.Tm (M.Arr B C))
    (u : M.Tm (M.Arr Q A)) (w : M.Tm (M.Arr Q B)) (h : comp f u = comp g w) (q : M.Tm Q) :
    M.app (pbLift f g u w h) q =
      M.pair (B := fun x => M.Sigma B (fun y => M.Id (M.app f x) (M.app g y)))
        (M.app u q) (M.pair (M.app w q) (ofEq (app_eq_of_comp_eq h q))) := by
  unfold pbLift; exact M.beta _ _

theorem pbLift_uniq {Q A B C : M.Ty} (f : M.Tm (M.Arr A C)) (g : M.Tm (M.Arr B C))
    (u : M.Tm (M.Arr Q A)) (w : M.Tm (M.Arr Q B)) (h : comp f u = comp g w)
    (m : M.Tm (M.Arr Q (PbTy f g))) (h1 : comp (pbP1 f g) m = u)
    (h2 : comp (pbP2 f g) m = w) : m = pbLift f g u w h :=
  fun_ext (fun q => by
    rw [app_pbLift]
    apply pb_ext
    · have := congrArg (fun k => M.app k q) h1; simpa using this
    · have := congrArg (fun k => M.app k q) h2; simpa using this)

/-- Prop. 5.3.2: `C(M)` has the pullbacks `Σ x. Σ y. I(f x, g y)`; the
    mediating arrow exists and is unique. -/
def pullbacksCM : Pullbacks (CM M) where
  pb f g := PbTy f g
  p1 f g := pbP1 f g
  p2 f g := pbP2 f g
  comm f g := pb_comm f g
  lift f g u w h := pbLift f g u w h
  lift_p1 f g u w h := pbLift_p1 f g u w h
  lift_p2 f g u w h := pbLift_p2 f g u w h
  lift_uniq f g u w h m h1 h2 := pbLift_uniq f g u w h m h1 h2

/-! ## Prop. 5.3.3: `C(M)` is Cartesian closed -/

/-- `ϕ(t) := λ x^a. λ y^b. t(⟨x, y⟩) : a → (b → c)` for `t : a × b → c`. -/
def phi {A B C : M.Ty} (t : M.Tm (M.Arr (M.Prod A B) C)) : M.Tm (M.Arr A (M.Arr B C)) :=
  M.lam (fun x => M.lam (fun y => M.app t (M.pair (B := fun _ => B) x y)))

/-- `ϕ⁻¹(s) := λ z^{a×b}. s(π z)(π' z) : a × b → c` for `s : a → c^b`. -/
def phiInv {A B C : M.Ty} (s : M.Tm (M.Arr A (M.Arr B C))) : M.Tm (M.Arr (M.Prod A B) C) :=
  M.lam (fun z => M.app (M.app s (M.fst z)) (M.snd z))

/-- Remark 5.3.2: the evaluation `ε := λ x^{c^b × b}. π(x)(π'(x))`. -/
def evalArr {B C : M.Ty} : M.Tm (M.Arr (M.Prod (M.Arr B C) B) C) :=
  M.lam (fun x => M.app (M.fst x) (M.snd x))

@[simp] theorem app_phi {A B C : M.Ty} (t : M.Tm (M.Arr (M.Prod A B) C)) (x : M.Tm A)
    (y : M.Tm B) : M.app (M.app (phi t) x) y = M.app t (M.pair (B := fun _ => B) x y) := by
  simp [phi]

@[simp] theorem app_phiInv {A B C : M.Ty} (s : M.Tm (M.Arr A (M.Arr B C)))
    (z : M.Tm (M.Prod A B)) : M.app (phiInv s) z = M.app (M.app s (M.fst z)) (M.snd z) := by
  simp [phiInv]

@[simp] theorem app_evalArr {B C : M.Ty} (x : M.Tm (M.Prod (M.Arr B C) B)) :
    M.app (evalArr (B := B) (C := C)) x = M.app (M.fst x) (M.snd x) := by
  simp [evalArr]

/-- `ϕ⁻¹ ∘ ϕ = 1`. -/
theorem phiInv_phi {A B C : M.Ty} (t : M.Tm (M.Arr (M.Prod A B) C)) : phiInv (phi t) = t :=
  fun_ext (fun z => by simp [M.sigma_eta])

/-- `ϕ ∘ ϕ⁻¹ = 1`. -/
theorem phi_phiInv {A B C : M.Ty} (s : M.Tm (M.Arr A (M.Arr B C))) : phi (phiInv s) = s :=
  fun_ext (fun x => fun_ext (fun y => by simp))

/-- `ϕ⁻¹(s) = ε ∘ (s × 1_b)`: the inverse of `ϕ` is "evaluate after `s`". -/
theorem phiInv_eq_eval {A B C : M.Ty} (s : M.Tm (M.Arr A (M.Arr B C))) :
    phiInv s = comp evalArr (pairArr (comp s fstArr) sndArr) :=
  fun_ext (fun z => by simp)

/-- Naturality of `ϕ` in `a`: `ϕ(t ∘ (h × 1)) = ϕ(t) ∘ h`. -/
theorem phi_natural {A A' B C : M.Ty} (t : M.Tm (M.Arr (M.Prod A B) C))
    (h : M.Tm (M.Arr A' A)) : phi (comp t (pairArr (comp h fstArr) sndArr)) = comp (phi t) h :=
  fun_ext (fun x => fun_ext (fun y => by simp))

theorem evalArr_phi {A B C : M.Ty} (t : M.Tm (M.Arr (M.Prod A B) C)) :
    comp evalArr (pairArr (comp (phi t) fstArr) sndArr) = t := by
  rw [← phiInv_eq_eval, phiInv_phi]

theorem phi_evalArr {A B C : M.Ty} (g : M.Tm (M.Arr A (M.Arr B C))) :
    phi (comp evalArr (pairArr (comp g fstArr) sndArr)) = g := by
  rw [← phiInv_eq_eval, phi_phiInv]

/-- Prop. 5.3.3: `C(M)` is Cartesian closed, with `c^b := b → c`, the bijection
    `ϕ` and the evaluation `ε`. -/
def cccCM : CCC (CM M) where
  toCartesian := cartesianCM
  exp B C := M.Arr B C
  ev := evalArr
  curry t := phi t
  ev_curry t := evalArr_phi t
  curry_uniq g := phi_evalArr g

/-! ## Def. 5.3.2: the `C(M)`-indexed category `P(M)` -/

variable (M)

/-- The fibre `P(M)(a)`: objects are the types `b(x^a)` depending only on `x^a`,
    arrows `b → c` are the terms `t(x^a) : b(x) → c(x)` depending only on `x^a`. -/
@[expose, reducible] def PFib (A : M.Ty) : Cat.{u} where
  Obj := M.Tm A → M.Ty
  Hom B C := (x : M.Tm A) → M.Tm (M.Arr (B x) (C x))
  id B := fun x => idArr (B x)
  comp g f := fun x => comp (g x) (f x)
  id_comp f := funext (fun x => (CM M).id_comp (f x))
  comp_id f := funext (fun x => (CM M).comp_id (f x))
  assoc h g f := funext (fun x => (CM M).assoc (h x) (g x) (f x))

variable {M}

/-- For `f : a → b`, `f^*` is precomposition: `f^*(e)(x^a) = e(f(x))`. -/
@[expose] def reindexP {A B : M.Ty} (f : M.Tm (M.Arr A B)) : Functor (PFib M B) (PFib M A) where
  obj X := fun x => X (M.app f x)
  map t := fun x => t (M.app f x)
  map_id _ := rfl
  map_comp _ _ := rfl

theorem heq_precomp {A B : M.Ty} {X Y : M.Tm B → M.Ty}
    (h : (y : M.Tm B) → M.Tm (M.Arr (X y) (Y y))) {k k' : M.Tm A → M.Tm B} (hk : k = k') :
    HEq (fun x => h (k x)) (fun x => h (k' x)) := by
  subst hk; rfl

theorem app_idArr_fun (A : M.Ty) : (fun x => M.app (idArr A) x) = (fun x => x) :=
  funext (fun x => app_idArr x)

theorem app_comp_fun {A B C : M.Ty} (g : M.Tm (M.Arr B C)) (f : M.Tm (M.Arr A B)) :
    (fun x => M.app (comp g f) x) = (fun x => M.app g (M.app f x)) :=
  funext (fun x => app_comp g f x)

variable (M)

/-- Def. 5.3.2: `P(M)` is a (strict) `C(M)`-indexed category. -/
def PM : IndexedCat (CM M) where
  fib A := PFib M A
  reindex f := reindexP f
  reindex_id_obj _ X := funext (fun x => congrArg X (app_idArr x))
  reindex_id_map A {X Y} h := heq_precomp (X := X) (Y := Y) h (app_idArr_fun A)
  reindex_comp_obj g f X := funext (fun x => congrArg X (app_comp g f x))
  reindex_comp_map := fun {_ _ _} g f {X Y} h =>
    heq_precomp (X := X) (Y := Y) h (app_comp_fun g f)

variable {M}

/-! ## Prop. 5.3.4: each `P(M)(a)` is Cartesian closed

    "Repeat the proofs of Prop. 5.3.1 and Prop. 5.3.3 step by step, considering
    in each term an extra parameter": every operation and every equation below
    is the corresponding one of `cccCM`, with the extra parameter `x^a`.

    Note (honest remark on the encoding): in the HOAS presentation a type
    `b(x^a)` is a meta-level function, so `P(M)(a)` is exactly the
    `M.Tm a`-indexed power of `C(M)`, and the structure is computed pointwise.
    The non-trivial content of the section is therefore in Prop. 5.3.5 and
    Thm. 5.3.3, which relate this fibre to the slice `C(M)/a`. -/

def cccPM (A : M.Ty) : CCC (PFib M A) where
  term := fun _ => M.Unit
  toTerm X := fun x => toUnit (X x)
  toTerm_uniq f := funext (fun x => toUnit_uniq (f x))
  prod X Y := fun x => M.Prod (X x) (Y x)
  fst := fun _ => fstArr
  snd := fun _ => sndArr
  pair f g := fun x => pairArr (f x) (g x)
  fst_pair f g := funext (fun x => fstArr_pairArr (f x) (g x))
  snd_pair f g := funext (fun x => sndArr_pairArr (f x) (g x))
  pair_uniq h := funext (fun x => pairArr_uniq (h x))
  exp X Y := fun x => M.Arr (X x) (Y x)
  ev := fun _ => evalArr
  curry t := fun x => phi (t x)
  ev_curry t := funext (fun x => evalArr_phi (t x))
  curry_uniq g := funext (fun x => phi_evalArr (g x))

/-! ## The functors `Φ : C(M)/a → P(M)(a)` and `Ψ : P(M)(a) → C(M)/a` -/

/-- `Φ(f)(x) := Σ y^b. I(x, f(y))` for `f : b → a`. -/
abbrev PhiTy {A B : M.Ty} (f : M.Tm (M.Arr B A)) (x : M.Tm A) : M.Ty :=
  M.Sigma B (fun y => M.Id x (M.app f y))

@[simp] theorem fst_snd_pair_phi {A B : M.Ty} (f : M.Tm (M.Arr B A)) (a : M.Tm A)
    (b : M.Tm (PhiTy f a)) : M.fst (M.snd (B := PhiTy f) (M.pair a b)) = M.fst b :=
  fst_snd_pair_id (F := fun x => x) (G := M.app f) a b

/-- `π : Σ x^a. b(x) → a`. -/
@[expose] def sigFst {A : M.Ty} (B : M.Tm A → M.Ty) : M.Tm (M.Arr (M.Sigma A B) A) :=
  M.lam (fun z => M.fst z)

@[simp] theorem app_sigFst {A : M.Ty} (B : M.Tm A → M.Ty) (z : M.Tm (M.Sigma A B)) :
    M.app (sigFst B) z = M.fst z := M.beta _ _

theorem slice_app {A B C : M.Ty} {β : M.Tm (M.Arr B A)} {γ : M.Tm (M.Arr C A)}
    {h : M.Tm (M.Arr B C)} (hh : comp γ h = β) (y : M.Tm B) :
    M.app γ (M.app h y) = M.app β y := by
  have := congrArg (fun k => M.app k y) hh
  simpa using this

theorem phiMap_eq {A B C : M.Ty} {β : M.Tm (M.Arr B A)} {γ : M.Tm (M.Arr C A)}
    {h : M.Tm (M.Arr B C)} (hh : comp γ h = β) (x : M.Tm A) (z : M.Tm (PhiTy β x)) :
    x = M.app γ (M.app h (M.fst z)) := by
  rw [slice_app hh]; exact M.reflect (M.snd z)

/-- `Φ(h) := λ z^{Φ(f)}. ⟨h(π z), ρ⟩`, with `ρ : I(x, g(h(π z)))` obtained from
    `π'(z) : I(x, f(π z))` and `g ∘ h = f`. -/
def phiMap {A B C : M.Ty} (β : M.Tm (M.Arr B A)) (γ : M.Tm (M.Arr C A))
    (h : M.Tm (M.Arr B C)) (hh : comp γ h = β) (x : M.Tm A) :
    M.Tm (M.Arr (PhiTy β x) (PhiTy γ x)) :=
  M.lam (fun z => M.pair (B := fun y => M.Id x (M.app γ y)) (M.app h (M.fst z))
    (ofEq (phiMap_eq hh x z)))

@[simp] theorem app_phiMap {A B C : M.Ty} (β : M.Tm (M.Arr B A)) (γ : M.Tm (M.Arr C A))
    (h : M.Tm (M.Arr B C)) (hh : comp γ h = β) (x : M.Tm A) (z : M.Tm (PhiTy β x)) :
    M.app (phiMap β γ h hh x) z =
      M.pair (B := fun y => M.Id x (M.app γ y)) (M.app h (M.fst z)) (ofEq (phiMap_eq hh x z)) :=
  M.beta _ _

/-- `Ψ(t) := λ z^{Σ x. b(x)}. ⟨π z, t(π z)(π' z)⟩`. -/
def psiMap {A : M.Ty} {B C : M.Tm A → M.Ty} (t : (x : M.Tm A) → M.Tm (M.Arr (B x) (C x))) :
    M.Tm (M.Arr (M.Sigma A B) (M.Sigma A C)) :=
  M.lam (fun z => M.pair (B := C) (M.fst z) (M.app (t (M.fst z)) (M.snd z)))

theorem app_psiMap {A : M.Ty} {B C : M.Tm A → M.Ty}
    (t : (x : M.Tm A) → M.Tm (M.Arr (B x) (C x))) (z : M.Tm (M.Sigma A B)) :
    M.app (psiMap t) z = M.pair (B := C) (M.fst z) (M.app (t (M.fst z)) (M.snd z)) :=
  M.beta _ _

@[simp] theorem app_psiMap_pair {A : M.Ty} {B C : M.Tm A → M.Ty}
    (t : (x : M.Tm A) → M.Tm (M.Arr (B x) (C x))) (x : M.Tm A) (b : M.Tm (B x)) :
    M.app (psiMap t) (M.pair x b) = M.pair (B := C) x (M.app (t x) b) := by
  rw [app_psiMap]
  exact congr_dep (fun x b => M.pair (B := C) x (M.app (t x) b)) (M.fst_pair x b)
    (M.snd_pair x b)

theorem psiMap_over {A : M.Ty} {B C : M.Tm A → M.Ty}
    (t : (x : M.Tm A) → M.Tm (M.Arr (B x) (C x))) : comp (sigFst C) (psiMap t) = sigFst B :=
  fun_ext (fun z => by simp [app_psiMap])

variable (M)

/-- The functor `Φ : C(M)/a → P(M)(a)`. -/
@[expose] def PhiF (A : M.Ty) : Functor (Slice (CM M) A) (PFib M A) where
  obj X := PhiTy X.hom
  map h := phiMap _ _ h.1 h.2
  map_id X := funext (fun x => fun_ext (fun z => by
    show M.app (phiMap X.hom X.hom (idArr X.dom) _ x) z = M.app (idArr (PhiTy X.hom x)) z
    exact sig_id_ext (by simp)))
  map_comp g f := funext (fun x => fun_ext (fun z => by
    show M.app (phiMap _ _ (comp g.1 f.1) _ x) z = M.app (comp (phiMap _ _ g.1 g.2 x)
      (phiMap _ _ f.1 f.2 x)) z
    exact sig_id_ext (by simp)))

/-- The functor `Ψ : P(M)(a) → C(M)/a`, `Ψ(b) := (π : Σ x^a. b(x) → a)`. -/
@[expose] def PsiF (A : M.Ty) : Functor (PFib M A) (Slice (CM M) A) where
  obj B := ⟨M.Sigma A B, sigFst B⟩
  map t := ⟨psiMap t, psiMap_over t⟩
  map_id B := Slice.hom_ext (fun_ext (fun z => by
    show M.app (psiMap (fun x => idArr (B x))) z = M.app (idArr (M.Sigma A B)) z
    simp [app_psiMap, M.sigma_eta]))
  map_comp g f := Slice.hom_ext (fun_ext (fun z => by
    show M.app (psiMap (fun x => comp (g x) (f x))) z = M.app (comp (psiMap g) (psiMap f)) z
    rw [app_comp, app_psiMap f z, app_psiMap_pair, app_psiMap]
    simp))

variable {M}

/-! ## Lemma 5.3.1 and Lemma 5.3.2 -/

/-- `j = λ⟨x, ⟨y, z⟩⟩. y : Σ x^a. Φ(f)(x) → b`. -/
def jArr {A B : M.Ty} (f : M.Tm (M.Arr B A)) : M.Tm (M.Arr (M.Sigma A (PhiTy f)) B) :=
  M.lam (fun w => M.fst (M.snd w))

/-- `i = λ y^b. ⟨f(y), ⟨y, r(f(y))⟩⟩ : b → Σ x^a. Φ(f)(x)`. -/
def iArr {A B : M.Ty} (f : M.Tm (M.Arr B A)) : M.Tm (M.Arr B (M.Sigma A (PhiTy f))) :=
  M.lam (fun y => M.pair (B := PhiTy f) (M.app f y) (M.pair y (M.refl (M.app f y))))

@[simp] theorem app_jArr {A B : M.Ty} (f : M.Tm (M.Arr B A)) (w : M.Tm (M.Sigma A (PhiTy f))) :
    M.app (jArr f) w = M.fst (M.snd w) := M.beta _ _

@[simp] theorem app_iArr {A B : M.Ty} (f : M.Tm (M.Arr B A)) (y : M.Tm B) :
    M.app (iArr f) y = M.pair (B := PhiTy f) (M.app f y) (M.pair y (M.refl (M.app f y))) :=
  M.beta _ _

theorem jArr_over {A B : M.Ty} (f : M.Tm (M.Arr B A)) : comp f (jArr f) = sigFst (PhiTy f) :=
  fun_ext (fun w => by simpa using (M.reflect (M.snd (M.snd w))).symm)

theorem iArr_over {A B : M.Ty} (f : M.Tm (M.Arr B A)) : comp (sigFst (PhiTy f)) (iArr f) = f :=
  fun_ext (fun y => by simp)

theorem jArr_iArr {A B : M.Ty} (f : M.Tm (M.Arr B A)) : comp (jArr f) (iArr f) = idArr B :=
  fun_ext (fun y => by simp)

theorem iArr_jArr {A B : M.Ty} (f : M.Tm (M.Arr B A)) :
    comp (iArr f) (jArr f) = idArr (M.Sigma A (PhiTy f)) :=
  fun_ext (fun w => by
    simp only [app_comp, app_jArr, app_iArr, app_idArr]
    apply sigma_ext
    · simpa using (M.reflect (M.snd (M.snd w))).symm
    · exact HEq.trans (M.snd_pair _ _)
        (sig_id_heq (M.reflect (M.snd (M.snd w))).symm (by simp)))

/-- Lemma 5.3.1: for `f : b → a`, `b ≅ Σ x^a. Φ(f)(x)`, as objects of `C(M)/a`
    (so `Ψ(Φ(f)) ≅ f`; the isomorphism commutes with the maps to `a`). -/
def lemma531 {A : M.Ty} (X : (Slice (CM M) A).Obj) :
    Iso (Slice (CM M) A) ((PsiF M A).obj ((PhiF M A).obj X)) X where
  hom := ⟨jArr X.hom, jArr_over X.hom⟩
  inv := ⟨iArr X.hom, iArr_over X.hom⟩
  hom_inv := Slice.hom_ext (iArr_jArr X.hom)
  inv_hom := Slice.hom_ext (jArr_iArr X.hom)

theorem lem532_eq {A : M.Ty} (B : M.Tm A → M.Ty) (x : M.Tm A)
    (w : M.Tm (PhiTy (sigFst B) x)) : M.fst (M.fst w) = x := by
  have := M.reflect (M.snd w)
  simp only [app_sigFst] at this
  exact this.symm

/-- `i(x^a) = λ z^{b(x)}. ⟨⟨x, z⟩, r(x)⟩ : b(x) → Σ y^{Σ x. b(x)}. I(x, π y)`. -/
def i532 {A : M.Ty} (B : M.Tm A → M.Ty) (x : M.Tm A) :
    M.Tm (M.Arr (B x) (PhiTy (sigFst B) x)) :=
  M.lam (fun z => M.pair (B := fun y => M.Id x (M.app (sigFst B) y)) (M.pair x z)
    (ofEq (by simp)))

/-- `j(x^a) = λ⟨⟨x', z⟩, v⟩. z : Σ y^{Σ x. b(x)}. I(x, π y) → b(x)`
    (`z : b(x')` is transported to `b(x)` along `v : I(x, x')`). -/
def j532 {A : M.Ty} (B : M.Tm A → M.Ty) (x : M.Tm A) :
    M.Tm (M.Arr (PhiTy (sigFst B) x) (B x)) :=
  M.lam (fun w => tr (fun x' => M.Tm (B x')) (lem532_eq B x w) (M.snd (M.fst w)))

theorem j532_i532 {A : M.Ty} (B : M.Tm A → M.Ty) (x : M.Tm A) :
    comp (j532 B x) (i532 B x) = idArr (B x) :=
  fun_ext (fun z => by
    simp only [app_comp, app_idArr, j532, i532, app_lam]
    apply eq_of_heq
    refine HEq.trans (tr_heq _ _ _) ?_
    refine HEq.trans (snd_heq_of_eq (M.fst_pair _ _)) ?_
    exact M.snd_pair _ _)

theorem i532_j532 {A : M.Ty} (B : M.Tm A → M.Ty) (x : M.Tm A) :
    comp (i532 B x) (j532 B x) = idArr (PhiTy (sigFst B) x) :=
  fun_ext (fun w => by
    simp only [app_comp, app_idArr, j532, i532, app_lam]
    exact sig_id_ext (by
      simp only [fst_pair']
      exact sigma_ext (by simp [lem532_eq B x w])
        (HEq.trans (M.snd_pair _ _) (tr_heq _ _ _))))

/-- Lemma 5.3.2: `b(x^a) ≅ Σ y^{Σ x. b(x)}. I(x, π y)` in `P(M)(a)`
    (so `b ≅ Φ(Ψ(b))`). -/
def lemma532 {A : M.Ty} (B : M.Tm A → M.Ty) :
    Iso (PFib M A) B ((PhiF M A).obj ((PsiF M A).obj B)) where
  hom := i532 B
  inv := j532 B
  hom_inv := funext (fun x => j532_i532 B x)
  inv_hom := funext (fun x => i532_j532 B x)

/-! ## Prop. 5.3.5: `C(M)/a ≃ P(M)(a)` -/

theorem counit_natural {A : M.Ty} {X Y : (Slice (CM M) A).Obj}
    (h : (Slice (CM M) A).Hom X Y) :
    comp h.1 (jArr X.hom) = comp (jArr Y.hom) (psiMap (phiMap X.hom Y.hom h.1 h.2)) :=
  fun_ext (fun w => by simp [app_psiMap])

theorem unit_natural {A : M.Ty} {B C : M.Tm A → M.Ty} (t : (PFib M A).Hom B C) (x : M.Tm A) :
    comp (phiMap (sigFst B) (sigFst C) (psiMap t) (psiMap_over t) x) (i532 B x) =
      comp (i532 C x) (t x) :=
  fun_ext (fun z => by
    simp only [app_comp, i532, app_lam, app_phiMap]
    exact sig_id_ext (by simp))

variable (M)

/-- Prop. 5.3.5: `C(M)/a ≃ P(M)(a)`.  The counit `Ψ ∘ Φ ≅ 1` is given by
    Lemma 5.3.1 and the unit `1 ≅ Φ ∘ Ψ` by Lemma 5.3.2; both are natural. -/
def prop535 (A : M.Ty) : CatEquiv (Slice (CM M) A) (PFib M A) where
  F := PhiF M A
  G := PsiF M A
  counit :=
    { app := fun X => (lemma531 X).hom
      inv := fun X => (lemma531 X).inv
      hom_inv := fun X => (lemma531 X).hom_inv
      inv_hom := fun X => (lemma531 X).inv_hom
      naturality := fun h => Slice.hom_ext (counit_natural h) }
  unit :=
    { app := fun B => (lemma532 B).hom
      inv := fun B => (lemma532 B).inv
      hom_inv := fun B => (lemma532 B).hom_inv
      inv_hom := fun B => (lemma532 B).inv_hom
      naturality := fun t => funext (fun x => unit_natural t x) }

variable {M}

/-! ## Thm. 5.3.3: `C(M)` is locally Cartesian closed -/

/-- The inverse of `Φ` on arrows: `g ↦ λ y^b. π(g(f(y))(⟨y, r(f(y))⟩))`. -/
def preArr {A B C : M.Ty} (β : M.Tm (M.Arr B A)) (γ : M.Tm (M.Arr C A))
    (g : (x : M.Tm A) → M.Tm (M.Arr (PhiTy β x) (PhiTy γ x))) : M.Tm (M.Arr B C) :=
  M.lam (fun y => M.fst (M.app (g (M.app β y)) (M.pair y (M.refl (M.app β y)))))

theorem preArr_over {A B C : M.Ty} (β : M.Tm (M.Arr B A)) (γ : M.Tm (M.Arr C A))
    (g : (x : M.Tm A) → M.Tm (M.Arr (PhiTy β x) (PhiTy γ x))) : comp γ (preArr β γ g) = β :=
  fun_ext (fun y => by
    simp only [app_comp, preArr, app_lam]
    exact (M.reflect (M.snd (M.app (g (M.app β y)) (M.pair y (M.refl (M.app β y)))))).symm)

theorem phi_preArr {A B C : M.Ty} (β : M.Tm (M.Arr B A)) (γ : M.Tm (M.Arr C A))
    (g : (x : M.Tm A) → M.Tm (M.Arr (PhiTy β x) (PhiTy γ x))) (x : M.Tm A)
    (z : M.Tm (PhiTy β x)) :
    M.app (phiMap β γ (preArr β γ g) (preArr_over β γ g) x) z = M.app (g x) z := by
  rw [app_phiMap]
  apply sig_id_ext
  simp only [fst_pair', preArr, app_lam]
  have hx : x = M.app β (M.fst z) := M.reflect (M.snd z)
  exact congr_dep (fun x u => M.fst (M.app (g x) u)) hx.symm (sig_id_heq hx.symm (by simp))

theorem preArr_phi {A B C : M.Ty} (β : M.Tm (M.Arr B A)) (γ : M.Tm (M.Arr C A))
    (h : M.Tm (M.Arr B C)) (hh : comp γ h = β) : preArr β γ (phiMap β γ h hh) = h :=
  fun_ext (fun y => by simp [preArr])

/-- `Φ` is fully faithful. -/
def phiFF (A : M.Ty) : FullyFaithful (PhiF M A) where
  pre {X Y} g := ⟨preArr X.hom Y.hom g, preArr_over X.hom Y.hom g⟩
  map_pre {X Y} g := funext (fun x => fun_ext (fun z => phi_preArr X.hom Y.hom g x z))
  pre_map {X Y} h := Slice.hom_ext (preArr_phi X.hom Y.hom h.1 h.2)

/-- `Φ` is essentially surjective: `Φ(Ψ(b)) ≅ b` (Lemma 5.3.2). -/
def phiES (A : M.Ty) : EssSurj (PhiF M A) where
  preObj B := (PsiF M A).obj B
  iso B :=
    { hom := (lemma532 B).inv
      inv := (lemma532 B).hom
      hom_inv := (lemma532 B).inv_hom
      inv_hom := (lemma532 B).hom_inv }

variable (M)

/-- Thm. 5.3.3: `C(M)` is locally Cartesian closed.  Finite limits come from
    Prop. 5.3.1 and Prop. 5.3.2; each slice `C(M)/a` is Cartesian closed because
    `C(M)/a ≃ P(M)(a)` (Prop. 5.3.5) and `P(M)(a)` is Cartesian closed
    (Prop. 5.3.4). -/
def lccCM : SliceLCC (CM M) where
  cart := cartesianCM
  pbs := pullbacksCM
  sliceCCC A := CCC.transport (phiFF A) (phiES A) (cccPM A)

variable {M}

theorem pbFunctor_eq {A B C : M.Ty} (f : M.Tm (M.Arr B A)) {β : M.Tm (M.Arr C A)}
    {C' : M.Ty} {γ : M.Tm (M.Arr C' A)} {h : M.Tm (M.Arr C C')} (hh : comp γ h = β) :
    comp f (pbP1 f β) = comp γ (comp h (pbP2 f β)) := by
  calc comp f (pbP1 f β) = comp β (pbP2 f β) := pb_comm f β
    _ = comp (comp γ h) (pbP2 f β) := by rw [hh]
    _ = comp γ (comp h (pbP2 f β)) := ((CM M).assoc γ h _).symm

theorem comp_assoc {A B C D : M.Ty} (h : M.Tm (M.Arr C D)) (g : M.Tm (M.Arr B C))
    (f : M.Tm (M.Arr A B)) : comp h (comp g f) = comp (comp h g) f := (CM M).assoc h g f

theorem pbLift_comp {A B X Y Z : M.Ty} (f : M.Tm (M.Arr B A)) (α : M.Tm (M.Arr X A))
    (β : M.Tm (M.Arr Y A)) (γ : M.Tm (M.Arr Z A)) (g : M.Tm (M.Arr Y Z))
    (k : M.Tm (M.Arr X Y)) (e1 : comp f (pbP1 f β) = comp γ (comp g (pbP2 f β)))
    (e2 : comp f (pbP1 f α) = comp β (comp k (pbP2 f α)))
    (e3 : comp f (pbP1 f α) = comp γ (comp (comp g k) (pbP2 f α))) :
    comp (pbLift f γ (pbP1 f β) (comp g (pbP2 f β)) e1)
      (pbLift f β (pbP1 f α) (comp k (pbP2 f α)) e2) =
    pbLift f γ (pbP1 f α) (comp (comp g k) (pbP2 f α)) e3 :=
  pbLift_uniq _ _ _ _ _ _
    (by rw [comp_assoc, pbLift_p1, pbLift_p1])
    (by rw [comp_assoc, pbLift_p2, ← comp_assoc, pbLift_p2, comp_assoc])

variable (M)

/-- The pullback functor `f^*_C : C(M)/a → C(M)/b` for `f : b → a`, defined with
    the chosen pullbacks of Prop. 5.3.2. -/
@[expose] def pbFunctor {A B : M.Ty} (f : M.Tm (M.Arr B A)) :
    Functor (Slice (CM M) A) (Slice (CM M) B) where
  obj X := ⟨PbTy f X.hom, pbP1 f X.hom⟩
  map {X Y} h := ⟨pbLift f Y.hom (pbP1 f X.hom) (comp h.1 (pbP2 f X.hom)) (pbFunctor_eq f h.2),
    pbLift_p1 _ _ _ _ _⟩
  map_id X := Slice.hom_ext (pbLift_uniq f X.hom (pbP1 f X.hom) (comp (idArr X.dom) (pbP2 f X.hom))
      (pbFunctor_eq f ((Slice (CM M) A).id X).2) (idArr _) ((CM M).comp_id _)
      (((CM M).comp_id _).trans ((CM M).id_comp _).symm)).symm
  map_comp {X Y Z} g k := Slice.hom_ext (pbLift_comp f X.hom Y.hom Z.hom g.1 k.1
    (pbFunctor_eq f g.2) (pbFunctor_eq f k.2) (pbFunctor_eq f ((Slice (CM M) A).comp g k).2)).symm

theorem beck_map_eq {A B : M.Ty} (f : M.Tm (M.Arr B A)) {X Y : (Slice (CM M) A).Obj}
    (h : (Slice (CM M) A).Hom X Y) :
    psiMap (fun x => phiMap X.hom Y.hom h.1 h.2 (M.app f x)) =
      pbLift f Y.hom (pbP1 f X.hom) (comp h.1 (pbP2 f X.hom)) (pbFunctor_eq f h.2) :=
  fun_ext (fun w => by
    rw [app_pbLift, app_psiMap]
    apply pb_ext <;> simp)

/-- Thm. 5.3.3, compatibility with reindexing, on objects:
    `Ψ(f^*_P(Φ(t))) = (π : Σ x^b. Σ y^c. I(f(x), t(y)) → b) = f^*_C(t)`. -/
theorem beck_obj {A B : M.Ty} (f : M.Tm (M.Arr B A)) (X : (Slice (CM M) A).Obj) :
    (Functor.comp (PsiF M B) (Functor.comp (reindexP f) (PhiF M A))).obj X =
      (pbFunctor M f).obj X := rfl

/-- Thm. 5.3.3, compatibility with reindexing, on arrows: so
    `Ψ ∘ f^*_P ∘ Φ = f^*_C` as functors `C(M)/a → C(M)/b`. -/
theorem beck_map {A B : M.Ty} (f : M.Tm (M.Arr B A)) {X Y : (Slice (CM M) A).Obj}
    (h : (Slice (CM M) A).Hom X Y) :
    (Functor.comp (PsiF M B) (Functor.comp (reindexP f) (PhiF M A))).map h =
      (pbFunctor M f).map h :=
  Slice.hom_ext (beck_map_eq M f h)

end Theory

end Papers.bonilla_nadal_2021
