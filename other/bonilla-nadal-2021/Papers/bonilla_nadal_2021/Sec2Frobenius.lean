/-
Copyright (c) 2026 Pedro Bonilla Nadal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Papers.bonilla_nadal_2021.Sec2Base

/-!
# Master Thesis §5.2: Frobenius Reciprocity and Exponential Preservation

Formalization of Chapter 5, Section 5.2 of Pedro Bonilla Nadal,
*"Dependent Typing through Closed Cartesian Categories"* (UAM, 2021).
-/

public section

universe u v u₁ v₁ u₂ v₂ u₃ v₃
namespace Papers.bonilla_nadal_2021.Sec2

/-!
# Frobenius reciprocity and preservation of exponentials

* `Exponentials.transfer`: exponentials for one choice of binary products give
  exponentials (with the same exponential objects) for any other choice.
* `rightAdjoint_preservesExponentials`: if `L ⊣ R` and the Frobenius map
  `L (w × R y) → L w × y` is invertible, then `R` preserves binary products and
  exponentials.
-/

namespace Frob

/-! ## Comparison of two choices of binary products -/

section Transfer

variable {C : Category.{u}} (P P' : BinProducts C)

/-- The canonical comparison `P'.prod x a → P.prod x a`. -/
def cmp (x a : C.Obj) : C.Hom (P'.prod x a) (P.prod x a) := P.pair P'.fst P'.snd

theorem cmp_cmp (x a : C.Obj) : cmp P P' x a ≫ cmp P' P x a = C.id (P'.prod x a) :=
  P'.hom_ext (by simp [cmp]) (by simp [cmp])

theorem map_cmp {x x' : C.Obj} (h : C.Hom x x') (a : C.Obj) :
    P'.map h (C.id a) ≫ cmp P P' x' a = cmp P P' x a ≫ P.map h (C.id a) :=
  P.hom_ext (by simp [cmp]) (by simp [cmp])

end Transfer

end Frob

/-- Exponentials with respect to the binary products `P`, re-expressed for another choice
`P'` of binary products. The exponential objects are the same. -/
@[expose] def Exponentials.transfer {C : Category.{u}} {P : BinProducts C} (E : Exponentials C P)
    (P' : BinProducts C) : Exponentials C P' where
  exp := E.exp
  ev := Frob.cmp P P' _ _ ≫ E.ev
  curry g := E.curry (Frob.cmp P' P _ _ ≫ g)
  ev_curry g := by
    rw [← C.assoc, Frob.map_cmp, C.assoc, E.ev_curry, ← C.assoc, Frob.cmp_cmp, C.id_comp]
  curry_uniq g h e := by
    apply E.curry_uniq
    rw [← e, ← C.assoc (P'.map _ _), Frob.map_cmp, C.assoc, ← C.assoc (Frob.cmp P' P _ _),
      Frob.cmp_cmp, C.id_comp]

theorem Exponentials.transfer_exp {C : Category.{u}} {P : BinProducts C}
    (E : Exponentials C P) (P' : BinProducts C) (a b : C.Obj) :
    (E.transfer P').exp a b = E.exp a b := rfl

namespace Frob

/-! ## General lemmas on products and exponentials -/

section ExpLemmas

variable {C : Category.{u}} {P : BinProducts C}

theorem map_comp_id {x x' x'' a : C.Obj} (f : C.Hom x x') (k : C.Hom x' x'') :
    P.map (f ≫ k) (C.id a) = P.map f (C.id a) ≫ P.map k (C.id a) :=
  P.hom_ext (by simp) (by simp)

theorem curry_comp (E : Exponentials C P) {x' x a b : C.Obj} (f : C.Hom x' x)
    (g : C.Hom (P.prod x a) b) : f ≫ E.curry g = E.curry (P.map f (C.id a) ≫ g) :=
  E.curry_uniq _ _ (by rw [map_comp_id, C.assoc, E.ev_curry])

theorem exp_ext (E : Exponentials C P) {x a b : C.Obj} {m m' : C.Hom x (E.exp a b)}
    (h : P.map m (C.id a) ≫ E.ev = P.map m' (C.id a) ≫ E.ev) : m = m' := by
  exact (E.curry_uniq _ m h).trans (E.curry_uniq _ m' rfl).symm

end ExpLemmas

/-! ## Adjunctions, products and the Frobenius map -/

section Adj

variable {C : Category.{u₁}} {D : Category.{u₂}} {L : Functor C D} {R : Functor D C}
  (adj : Adjunction L R) (PC : BinProducts C) (PD : BinProducts D)

theorem toFun_map_counit {c : C.Obj} {d : D.Obj} (f : C.Hom c (R.obj d)) :
    (adj.homEquiv c d).toFun (L.map f ≫ adj.counit d) = f := by
  rw [← adj.invFun_eq, (adj.homEquiv _ _).right_inv]

theorem invFun_id (d : D.Obj) :
    (adj.homEquiv (R.obj d) d).invFun (C.id (R.obj d)) = adj.counit d := rfl

/-- The transpose `L (R a × R b) → a × b` of the inverse product comparison. -/
def prodInvT (a b : D.Obj) : D.Hom (L.obj (PC.prod (R.obj a) (R.obj b))) (PD.prod a b) :=
  PD.pair (L.map PC.fst ≫ adj.counit a) (L.map PC.snd ≫ adj.counit b)

/-- The inverse `R a × R b → R (a × b)` of the product comparison of a right adjoint. -/
def prodInv (a b : D.Obj) : C.Hom (PC.prod (R.obj a) (R.obj b)) (R.obj (PD.prod a b)) :=
  (adj.homEquiv _ _).toFun (prodInvT adj PC PD a b)

theorem invFun_prodInv (a b : D.Obj) :
    (adj.homEquiv _ _).invFun (prodInv adj PC PD a b) = prodInvT adj PC PD a b :=
  (adj.homEquiv _ _).left_inv _

theorem prodInv_comp (a b : D.Obj) :
    prodInv adj PC PD a b ≫ prodComparison R PD PC a b = C.id _ := by
  apply PC.hom_ext
  · rw [C.assoc, prodComparison, PC.pair_fst, prodInv, ← adj.natR, prodInvT, PD.pair_fst,
      toFun_map_counit, C.id_comp]
  · rw [C.assoc, prodComparison, PC.pair_snd, prodInv, ← adj.natR, prodInvT, PD.pair_snd,
      toFun_map_counit, C.id_comp]

theorem comp_prodInv (a b : D.Obj) :
    prodComparison R PD PC a b ≫ prodInv adj PC PD a b = C.id _ := by
  apply adj.invFun_injective
  rw [adj.invFun_natL, invFun_prodInv, invFun_id]
  apply PD.hom_ext
  · rw [prodInvT, D.assoc, PD.pair_fst, ← D.assoc, ← L.map_comp, prodComparison, PC.pair_fst,
      adj.counit_naturality]
  · rw [prodInvT, D.assoc, PD.pair_snd, ← D.assoc, ← L.map_comp, prodComparison, PC.pair_snd,
      adj.counit_naturality]

/-- Naturality of the Frobenius map in the first variable. -/
theorem frob_nat {w w' : C.Obj} (f : C.Hom w w') (y : D.Obj) :
    L.map (PC.map f (C.id (R.obj y))) ≫ frobeniusMap adj PC PD w' y =
      frobeniusMap adj PC PD w y ≫ PD.map (L.map f) (D.id y) := by
  apply PD.hom_ext
  · simp only [frobeniusMap, D.assoc, PD.pair_fst, PD.map_fst, PD.pair_fst_assoc,
      ← L.map_comp, PC.map_fst]
  · simp only [frobeniusMap, D.assoc, PD.pair_snd, PD.map_snd, D.comp_id]
    rw [← D.assoc, ← L.map_comp, PC.map_snd, C.comp_id]

/-- Key computation: `L (e × 1) ≫ prodInvT = frob ≫ (e^♭ × 1)`. -/
theorem map_prodInvT {x : C.Obj} {a : D.Obj} (e : C.Hom x (R.obj a)) (y : D.Obj) :
    L.map (PC.map e (C.id (R.obj y))) ≫ prodInvT adj PC PD a y =
      frobeniusMap adj PC PD x y ≫ PD.map ((adj.homEquiv x a).invFun e) (D.id y) := by
  apply PD.hom_ext
  · rw [prodInvT, D.assoc, PD.pair_fst, ← D.assoc, ← L.map_comp, PC.map_fst, D.assoc,
      PD.map_fst, ← D.assoc, frobeniusMap, PD.pair_fst, adj.invFun_eq, L.map_comp, D.assoc]
  · rw [prodInvT, D.assoc, PD.pair_snd, ← D.assoc, ← L.map_comp, PC.map_snd, C.comp_id,
      D.assoc, PD.map_snd, ← D.assoc, frobeniusMap, PD.pair_snd, D.comp_id]

theorem prodInvT_eq (a y : D.Obj) :
    prodInvT adj PC PD a y =
      frobeniusMap adj PC PD (R.obj a) y ≫ PD.map (adj.counit a) (D.id y) := by
  have h := map_prodInvT adj PC PD (C.id (R.obj a)) y
  rw [PC.map_id, L.map_id, D.id_comp, invFun_id] at h
  exact h

/-! ## Exponentials -/

variable (EC : Exponentials C PC) (ED : Exponentials D PD)
  (frobInv : ∀ (w : C.Obj) (y : D.Obj), D.Hom (PD.prod (L.obj w) y) (L.obj (PC.prod w (R.obj y))))

/-- Naturality of the inverse Frobenius map in the first variable. -/
theorem frobInv_nat
    (h1 : ∀ w y, frobInv w y ≫ frobeniusMap adj PC PD w y = D.id _)
    (h2 : ∀ w y, frobeniusMap adj PC PD w y ≫ frobInv w y = D.id _)
    {w w' : C.Obj} (f : C.Hom w w') (y : D.Obj) :
    PD.map (L.map f) (D.id y) ≫ frobInv w' y = frobInv w y ≫ L.map (PC.map f (C.id (R.obj y))) := by
  calc PD.map (L.map f) (D.id y) ≫ frobInv w' y
      = (frobInv w y ≫ frobeniusMap adj PC PD w y) ≫ PD.map (L.map f) (D.id y) ≫ frobInv w' y := by
        rw [h1, D.id_comp]
    _ = frobInv w y ≫ (frobeniusMap adj PC PD w y ≫ PD.map (L.map f) (D.id y)) ≫ frobInv w' y := by
        simp only [D.assoc]
    _ = frobInv w y ≫ L.map (PC.map f (C.id (R.obj y))) ≫ frobeniusMap adj PC PD w' y ≫
          frobInv w' y := by
        rw [← frob_nat, D.assoc]
    _ = frobInv w y ≫ L.map (PC.map f (C.id (R.obj y))) := by
        rw [h2, D.comp_id]

/-- The transpose `L ((R z)^(R y)) → z^y` of the inverse exponential comparison. -/
def expInvT (y z : D.Obj) : D.Hom (L.obj (EC.exp (R.obj y) (R.obj z))) (ED.exp y z) :=
  ED.curry (frobInv _ y ≫ L.map EC.ev ≫ adj.counit z)

/-- The inverse `(R z)^(R y) → R (z^y)` of the exponential comparison. -/
def expInv (y z : D.Obj) : C.Hom (EC.exp (R.obj y) (R.obj z)) (R.obj (ED.exp y z)) :=
  (adj.homEquiv _ _).toFun (expInvT adj PC PD EC ED frobInv y z)

theorem expInv_comp
    (h2 : ∀ w y, frobeniusMap adj PC PD w y ≫ frobInv w y = D.id _) (y z : D.Obj) :
    expInv adj PC PD EC ED frobInv y z ≫
        EC.curry (prodInv adj PC PD (ED.exp y z) y ≫ R.map ED.ev) = C.id _ := by
  rw [curry_comp]
  refine (EC.curry_uniq _ _ ?_).symm
  rw [PC.map_id, C.id_comp]
  apply adj.invFun_injective
  rw [adj.invFun_natL, adj.invFun_natR, invFun_prodInv, adj.invFun_eq, ← D.assoc,
    map_prodInvT, expInv, (adj.homEquiv _ _).left_inv, D.assoc, expInvT, ED.ev_curry,
    ← D.assoc, h2, D.id_comp]

theorem comp_expInv
    (h1 : ∀ w y, frobInv w y ≫ frobeniusMap adj PC PD w y = D.id _)
    (h2 : ∀ w y, frobeniusMap adj PC PD w y ≫ frobInv w y = D.id _) (y z : D.Obj) :
    EC.curry (prodInv adj PC PD (ED.exp y z) y ≫ R.map ED.ev) ≫
        expInv adj PC PD EC ED frobInv y z = C.id _ := by
  apply adj.invFun_injective
  rw [adj.invFun_natL, expInv, (adj.homEquiv _ _).left_inv, invFun_id]
  apply exp_ext ED
  rw [map_comp_id, D.assoc, expInvT, ED.ev_curry, ← D.assoc,
    frobInv_nat adj PC PD frobInv h1 h2, D.assoc, ← D.assoc (L.map _) (L.map EC.ev),
    ← L.map_comp, EC.ev_curry, L.map_comp, D.assoc, adj.counit_naturality, ← D.assoc (L.map _),
    ← adj.invFun_eq, invFun_prodInv, prodInvT_eq, ← D.assoc, ← D.assoc, h1, D.id_comp]

end Adj

end Frob

/-- Right adjoints satisfying Frobenius reciprocity preserve binary products and
exponentials: if `L ⊣ R` and the Frobenius map `L (w × R y) → L w × y` is an isomorphism
(with inverse `frobInv`), then `R` preserves exponentials. -/
def rightAdjoint_preservesExponentials {C : Category.{u₁}} {D : Category.{u₂}}
    {L : Functor C D} {R : Functor D C} (adj : Adjunction L R) (PC : BinProducts C)
    (EC : Exponentials C PC) (PD : BinProducts D) (ED : Exponentials D PD)
    (frobInv : ∀ (w : C.Obj) (y : D.Obj),
      D.Hom (PD.prod (L.obj w) y) (L.obj (PC.prod w (R.obj y))))
    (h1 : ∀ w y, frobInv w y ≫ frobeniusMap adj PC PD w y = D.id _)
    (h2 : ∀ w y, frobeniusMap adj PC PD w y ≫ frobInv w y = D.id _) :
    PreservesExponentials R PD ED PC EC where
  prodInv := Frob.prodInv adj PC PD
  prodInv_comp := Frob.prodInv_comp adj PC PD
  comp_prodInv := Frob.comp_prodInv adj PC PD
  expInv := Frob.expInv adj PC PD EC ED frobInv
  expInv_comp := Frob.expInv_comp adj PC PD EC ED frobInv h2
  comp_expInv := Frob.comp_expInv adj PC PD EC ED frobInv h1 h2

end Papers.bonilla_nadal_2021.Sec2
