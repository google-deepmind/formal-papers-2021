module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization; shared prerequisite from arXiv:2501.14542
   imported by arxiv:2111.00482) from: Tom de Jong, Nicolai Kraus, Fredrik Nordvall Forsberg,
   Chuangjie Xu, "Constructive Ordinal Exponentiation", arXiv:2501.14542,
   https://arxiv.org/abs/2501.14542v6.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties.
   Modifications: mathematical statements and proofs formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_00482.Prerequisites.SetTheory.Ordinal.ConstructiveOrdinal.Basic

/-!
# Suprema and Arithmetic of Constructive Ordinals

Small suprema, binary joins, ordinal addition, left cancellation, ordinal multiplication,
trichotomous least-element decomposition, and concrete finite and countable ordinal identities
for constructive extensional well-founded ordinals (`ConstructiveOrdinal.ConstructiveOrd`),
following Taylor and Escardó:

- **Small suprema and binary joins** (`supPre`, `supPreMk`, `supPreInitSegIso`, `sup`, `sup₀`,
  `join`, `join_sup_eq_sup_option`): quotient construction of `supPre`, initial-segment isomorphism
  for `supPre`, universal property of `sup` and cross-universe `sup₀`, and binary join laws.
- **Ordinal addition** (`addPre`, `addPreInitSegInlIso`, `addPreInitSegInrIso`, `Add`, `add_assoc`,
  `add_sup`, `add_sup_of_nonempty`, `eq_sup_initSeg_add_one`, `add_eq_rec`,
  `simulation_add_left_spec`, `add_left_cancel`): disjoint-union pre-ordinal addition, initial
  segments of sums, supremum interaction, recursive characterization, and left cancellation.
- **Ordinal multiplication** (`mulPre`, `mulPreInitSegIso`, `Mul`, `mul_assoc`, `mul_add`,
  `mul_add_one`, `mul_sup`, `mul_eq_rec`): reverse-lexicographic product pre-ordinal, initial
  segments of products, right continuity over small suprema, and recursive characterization.
- **Trichotomous least-element decomposition and concrete arithmetic** (`posSubtypePre`,
  `relIsoOneAddPosSubtype`, `hasTrichotomousLeastOrd_iff_exists_one_add`,
  `eq_posSubtype_of_one_add`, `finOrd_add_one`, `one_add_one_eq_two`, `two_add_one_eq_three`,
  `omegaOrd_eq_sup_finOrd`): decomposition `α = 1 + α'` for ordinals with a trichotomous least
  element and finite/countable arithmetic identities.

## Main declarations

- `ConstructiveOrdinal.supPre`, `ConstructiveOrdinal.supPreMk`,
  `ConstructiveOrdinal.supPreInitSegIso`, `ConstructiveOrdinal.sup`, `ConstructiveOrdinal.sup₀`,
  `ConstructiveOrdinal.join`, `ConstructiveOrdinal.join_sup_eq_sup_option`
- `ConstructiveOrdinal.addPre`, `ConstructiveOrdinal.addPreCongr`,
  `ConstructiveOrdinal.addPreInitSegInlIso`, `ConstructiveOrdinal.addPreInitSegInrIso`,
  `ConstructiveOrdinal.add_sup`, `ConstructiveOrdinal.add_sup_of_nonempty`,
  `ConstructiveOrdinal.eq_sup_initSeg_add_one`, `ConstructiveOrdinal.add_eq_rec`,
  `ConstructiveOrdinal.simulation_add_left_spec`, `ConstructiveOrdinal.add_left_cancel`
- `ConstructiveOrdinal.mulPre`, `ConstructiveOrdinal.mulPreCongr`,
  `ConstructiveOrdinal.mulPreInitSegIso`, `ConstructiveOrdinal.mul_add`,
  `ConstructiveOrdinal.mul_sup`, `ConstructiveOrdinal.mul_eq_rec`
- `ConstructiveOrdinal.posSubtypePre`, `ConstructiveOrdinal.relIsoOneAddPosSubtype`,
  `ConstructiveOrdinal.hasTrichotomousLeastOrd_iff_exists_one_add`,
  `ConstructiveOrdinal.eq_posSubtype_of_one_add`, `ConstructiveOrdinal.finOrd_add_one`,
  `ConstructiveOrdinal.one_add_one_eq_two`, `ConstructiveOrdinal.two_add_one_eq_three`,
  `ConstructiveOrdinal.omegaOrd_eq_sup_finOrd`
-/

@[expose] public section

universe u v w u'

namespace ConstructiveOrdinal

/-! ### Preliminary Initial-Segment Lemmas -/

private theorem rep_exists (x : ConstructiveOrd.{u}) :
    ∃ α : ConstructivePreOrdinal.{u}, mk α = x := Quotient.exists_rep x

/-- Every ordinal strictly below `mk α` is the ordinal of an initial segment `initSeg α a`. -/
theorem exists_eq_mk_initSeg_of_lt {α : ConstructivePreOrdinal.{u}} {x : ConstructiveOrd.{u}}
    (h : x < mk α) : ∃ a : α, x = mk (initSeg α a) := by
  obtain ⟨γ, rfl⟩ := rep_exists x; obtain ⟨a, ⟨e⟩⟩ := lt_mk_iff.mp h; exact ⟨a, sound e⟩

/-- Strict ordering between initial segments of the same pre-ordinal reduces to `α.lt`. -/
theorem mk_initSeg_lt_iff (α : ConstructivePreOrdinal.{u}) (a b : α) :
    mk (initSeg α a) < mk (initSeg α b) ↔ α.lt a b := by
  constructor
  · intro h; obtain ⟨u, ⟨e⟩⟩ := lt_mk_iff.mp h
    exact (initSeg_relIso_eq (e.trans (initSegInitSeg α b u))) ▸ u.2
  · intro hab; exact ⟨⟨a, hab⟩, ⟨(initSegInitSeg α b ⟨a, hab⟩).symm⟩⟩

/-! ### Small Suprema and Binary Joins -/

/-- Setoid on `Σ i : I, F i` identifying pairs with isomorphic strict initial segments. -/
def supPreSetoid {I : Type u} (F : I → ConstructivePreOrdinal.{u}) : Setoid (Σ i : I, F i) where
  r p q := mk (initSeg (F p.1) p.2) = mk (initSeg (F q.1) q.2)
  iseqv := ⟨fun _ => rfl, fun h => h.symm, fun h₁ h₂ => h₁.trans h₂⟩

/-- Unfolding identity for `ConstructiveOrdinal.supPreSetoid`. -/
theorem supPreSetoid_def {I : Type u} (F : I → ConstructivePreOrdinal.{u}) :
    (supPreSetoid F).r =
      fun p q : Σ i : I, F i => mk (initSeg (F p.1) p.2) = mk (initSeg (F q.1) q.2) := rfl

/-- Equivalence in `supPreSetoid F` reduces to equality of initial-segment ordinals. -/
@[simp] theorem supPreSetoid_iff {I : Type u} (F : I → ConstructivePreOrdinal.{u})
    (p q : Σ i : I, F i) :
    (supPreSetoid F).r p q ↔ mk (initSeg (F p.1) p.2) = mk (initSeg (F q.1) q.2) := Iff.rfl

/-- Pre-ordinal supremum of a small family `F : I → ConstructivePreOrdinal.{u}`. -/
@[reducible]
def supPre {I : Type u} (F : I → ConstructivePreOrdinal.{u}) : ConstructivePreOrdinal.{u} where
  carrier := Quotient (supPreSetoid F)
  lt := Quotient.lift₂
    (fun p q : Σ i : I, F i => mk (initSeg (F p.1) p.2) < mk (initSeg (F q.1) q.2))
    fun _ _ _ _ hp hq => propext (by rw [hp, hq])
  trans {x y z} := by rcases x with ⟨p⟩; rcases y with ⟨q⟩; rcases z with ⟨r⟩; exact lt_trans
  ext {x y} h := by
    rcases x with ⟨⟨i, a⟩⟩; rcases y with ⟨⟨j, b⟩⟩; apply Quotient.sound
    refine preOrdinal.{u}.ext fun w => ⟨fun hw => ?_, fun hw => ?_⟩
    · obtain ⟨a', ha'⟩ := exists_eq_mk_initSeg_of_lt hw
      have h1 : mk (initSeg (F i) a'.1) = w :=
        (sound (initSegInitSeg (F i) a a')).symm.trans ha'.symm
      have hlt : mk (initSeg (F i) a'.1) < mk (initSeg (F i) a) := by
        rw [← sound (initSegInitSeg (F i) a a')]; exact mk_initSeg_lt (initSeg (F i) a) a'
      exact h1 ▸ (h (Quotient.mk (supPreSetoid F) ⟨i, a'.1⟩)).mp hlt
    · obtain ⟨b', hb'⟩ := exists_eq_mk_initSeg_of_lt hw
      have h1 : mk (initSeg (F j) b'.1) = w :=
        (sound (initSegInitSeg (F j) b b')).symm.trans hb'.symm
      have hlt : mk (initSeg (F j) b'.1) < mk (initSeg (F j) b) := by
        rw [← sound (initSegInitSeg (F j) b b')]; exact mk_initSeg_lt (initSeg (F j) b) b'
      exact h1 ▸ (h (Quotient.mk (supPreSetoid F) ⟨j, b'.1⟩)).mpr hlt
  wf := by
    let toOrd : Quotient (supPreSetoid F) → ConstructiveOrd.{u} :=
      Quotient.lift (fun p : Σ i : I, F i => mk (initSeg (F p.1) p.2)) fun _ _ h => h
    refine ⟨fun x => ?_⟩
    induction h : toOrd x using wf.induction generalizing x with
    | _ w IH =>
      subst h; refine Acc.intro x fun y hy => ?_
      have hy' : toOrd y < toOrd x := by rcases x with ⟨p⟩; rcases y with ⟨q⟩; exact hy
      exact IH (toOrd y) hy' y rfl

/-- Unfolding identity for `ConstructiveOrdinal.supPre`. -/
theorem supPre_def {I : Type u} (F : I → ConstructivePreOrdinal.{u}) :
    (supPre F).carrier = Quotient (supPreSetoid F) := rfl

/-- Canonical element of `supPre F` represented by `(i, x)`. -/
def supPreMk {I : Type u} (F : I → ConstructivePreOrdinal.{u}) (i : I) (x : F i) : supPre F :=
  Quotient.mk (supPreSetoid F) ⟨i, x⟩

/-- Unfolding identity for `ConstructiveOrdinal.supPreMk`. -/
theorem supPreMk_def {I : Type u} (F : I → ConstructivePreOrdinal.{u}) (i : I) (x : F i) :
    supPreMk F i x = Quotient.mk (supPreSetoid F) ⟨i, x⟩ := rfl

/-- Equality of `supPreMk` representatives reduces to equality of initial-segment ordinals. -/
@[simp] theorem supPreMk_eq_iff {I : Type u} (F : I → ConstructivePreOrdinal.{u})
    (i : I) (x : F i) (j : I) (y : F j) :
    supPreMk F i x = supPreMk F j y ↔ mk (initSeg (F i) x) = mk (initSeg (F j) y) :=
  Quotient.eq (r := supPreSetoid F)

/-- Strict ordering in `supPre F` reduces to strict ordering of initial-segment ordinals. -/
theorem supPre_lt_iff {I : Type u} (F : I → ConstructivePreOrdinal.{u})
    (i : I) (x : F i) (j : I) (y : F j) :
    (supPre F).lt (supPreMk F i x) (supPreMk F j y) ↔
      mk (initSeg (F i) x) < mk (initSeg (F j) y) := Iff.rfl

/-- Case-analysis principle for elements of `supPre F`. -/
@[elab_as_elim]
theorem supPre_cases {I : Type u} {F : I → ConstructivePreOrdinal.{u}} {motive : supPre F → Prop}
    (h : ∀ (i : I) (x : F i), motive (supPreMk F i x)) (q : supPre F) : motive q :=
  Quotient.ind (fun ⟨i, x⟩ => h i x) q

/-- Every element below `supPreMk F i x` in `supPre F` is represented by `supPreMk F i y.1`
for some `y` in `initSeg (F i) x`. -/
theorem supPreInitSeg_exists {I : Type u} (F : I → ConstructivePreOrdinal.{u})
    (i : I) (x : F i) (z : initSeg (supPre F) (supPreMk F i x)) :
    ∃ y : initSeg (F i) x, z.1 = supPreMk F i y.1 := by
  rcases z with ⟨q, hq⟩
  induction q using supPre_cases with
  | _ j w =>
    rw [supPre_lt_iff] at hq; obtain ⟨y, ⟨e⟩⟩ := lt_mk_iff.mp hq
    exact ⟨y, Quotient.sound (sound (e.trans (initSegInitSeg (F i) x y)))⟩

/-- Canonical relation isomorphism identifying `initSeg (supPre F) (supPreMk F i x)` with
`initSeg (F i) x`. -/
noncomputable def supPreInitSegIso {I : Type u} (F : I → ConstructivePreOrdinal.{u})
    (i : I) (x : F i) : (initSeg (supPre F) (supPreMk F i x)).lt ≃r (initSeg (F i) x).lt where
  toFun z := Classical.choose (supPreInitSeg_exists F i x z)
  invFun y := ⟨supPreMk F i y.1, by
    rw [supPre_lt_iff, ← sound (initSegInitSeg (F i) x y)]; exact mk_initSeg_lt (initSeg (F i) x) y⟩
  left_inv z := Subtype.ext (Classical.choose_spec (supPreInitSeg_exists F i x z)).symm
  right_inv y := by
    have h := Classical.choose_spec (supPreInitSeg_exists F i x ⟨supPreMk F i y.1, by
      rw [supPre_lt_iff, ← sound (initSegInitSeg (F i) x y)]
      exact mk_initSeg_lt (initSeg (F i) x) y⟩)
    dsimp only at h; rw [supPreMk_eq_iff] at h
    exact Subtype.ext (initSeg_relIso_eq (Classical.choice (exact h))).symm
  map_rel_iff' {z₁ z₂} := by
    have h₁ := Classical.choose_spec (supPreInitSeg_exists F i x z₁)
    have h₂ := Classical.choose_spec (supPreInitSeg_exists F i x z₂)
    set y₁ := Classical.choose (supPreInitSeg_exists F i x z₁)
    set y₂ := Classical.choose (supPreInitSeg_exists F i x z₂)
    change (initSeg (F i) x).lt y₁ y₂ ↔ (supPre F).lt z₁.1 z₂.1
    rw [h₁, h₂, supPre_lt_iff, mk_initSeg_lt_iff, initSeg_lt_iff]

/-- Unfolding identity for `ConstructiveOrdinal.supPreInitSegIso`. -/
theorem supPreInitSegIso_def {I : Type u} (F : I → ConstructivePreOrdinal.{u})
    (i : I) (x : F i) (y : initSeg (F i) x) :
    ((supPreInitSegIso F i x).symm y).1 = supPreMk F i y.1 := rfl

/-- Inverse application of `ConstructiveOrdinal.supPreInitSegIso`. -/
@[simp] theorem supPreInitSegIso_symm_apply {I : Type u} (F : I → ConstructivePreOrdinal.{u})
    (i : I) (x : F i) (y : initSeg (F i) x) :
    ((supPreInitSegIso F i x).symm y).1 = supPreMk F i y.1 := rfl

/-- Projecting `supPreInitSegIso F i x z` back via `supPreMk` recovers `z.1`. -/
@[simp] theorem supPreMk_supPreInitSegIso {I : Type u} (F : I → ConstructivePreOrdinal.{u})
    (i : I) (x : F i) (z : initSeg (supPre F) (supPreMk F i x)) :
    supPreMk F i (supPreInitSegIso F i x z).1 = z.1 :=
  congrArg Subtype.val ((supPreInitSegIso F i x).symm_apply_apply z)

/-- Evaluating `supPreInitSegIso F i x` on a `supPreMk` representative recovers `y`. -/
@[simp] theorem supPreInitSegIso_mk {I : Type u} (F : I → ConstructivePreOrdinal.{u})
    (i : I) (x : F i) (y : initSeg (F i) x)
    (hy : (supPre F).lt (supPreMk F i y.1) (supPreMk F i x)) :
    supPreInitSegIso F i x ⟨supPreMk F i y.1, hy⟩ = y :=
  (supPreInitSegIso F i x).apply_symm_apply y

private theorem supPre_congr {I : Type u} {F G : I → ConstructivePreOrdinal.{u}}
    (h : ∀ i, mk (F i) = mk (G i)) : mk (supPre F) = mk (supPre G) := by
  let e : ∀ i, (F i).lt ≃r (G i).lt := fun i => Classical.choice (exact (h i))
  have hresp : ∀ p q : Σ i : I, F i, (supPreSetoid F).r p q →
      (supPreSetoid G).r ⟨p.1, e p.1 p.2⟩ ⟨q.1, e q.1 q.2⟩ := by
    rintro ⟨i, x⟩ ⟨j, y⟩ hpq; rw [supPreSetoid_iff] at hpq ⊢
    rwa [← sound (initSegCongr (e i) x), ← sound (initSegCongr (e j) y)]
  have hrespinv : ∀ p q : Σ i : I, G i, (supPreSetoid G).r p q →
      (supPreSetoid F).r ⟨p.1, (e p.1).symm p.2⟩ ⟨q.1, (e q.1).symm q.2⟩ := by
    rintro ⟨i, x⟩ ⟨j, y⟩ hpq; rw [supPreSetoid_iff] at hpq ⊢
    rwa [← sound (initSegCongr (e i).symm x), ← sound (initSegCongr (e j).symm y)]
  refine sound {
    toFun := Quotient.map (fun p => ⟨p.1, e p.1 p.2⟩) hresp
    invFun := Quotient.map (fun p => ⟨p.1, (e p.1).symm p.2⟩) hrespinv
    left_inv := fun q => by
      induction q using supPre_cases with | _ i x => exact Quotient.sound (by simp)
    right_inv := fun q => by
      induction q using supPre_cases with | _ i x => exact Quotient.sound (by simp)
    map_rel_iff' := fun {q₁ q₂} => by
      induction q₁ using supPre_cases with
      | _ i x =>
        induction q₂ using supPre_cases with
        | _ j y =>
          change (supPre G).lt (supPreMk G i (e i x)) (supPreMk G j (e j y)) ↔
            (supPre F).lt (supPreMk F i x) (supPreMk F j y)
          rw [supPre_lt_iff, supPre_lt_iff, ← sound (initSegCongr (e i) x),
            ← sound (initSegCongr (e j) y)] }

/-- Supremum of a family `F : I → ConstructiveOrd.{u}` indexed by `I : Type u`. -/
noncomputable def sup {I : Type u} (F : I → ConstructiveOrd.{u}) : ConstructiveOrd.{u} :=
  mk (supPre fun i => Classical.choose (Quotient.exists_rep (F i)))

/-- Unfolding identity for `ConstructiveOrdinal.sup`. -/
theorem sup_def {I : Type u} (F : I → ConstructiveOrd.{u}) :
    sup F = mk (supPre fun i => Classical.choose (Quotient.exists_rep (F i))) := rfl

/-- Supremum of a family of quotient representatives `mk (F i)`. -/
@[simp] theorem sup_mk {I : Type u} (F : I → ConstructivePreOrdinal.{u}) :
    sup (fun i => mk (F i)) = mk (supPre F) :=
  supPre_congr fun i => Classical.choose_spec (Quotient.exists_rep (mk (F i)))

private theorem le_sup_mk {I : Type u} (F : I → ConstructivePreOrdinal.{u}) (i : I) :
    mk (F i) ≤ mk (supPre F) := by
  rw [le_mk_iff]
  refine ⟨⟨supPreMk F i, fun hxy => (supPre_lt_iff F i _ i _).mpr
    ((mk_initSeg_lt_iff (F i) _ _).mpr hxy), fun {x b} hb => ?_⟩⟩
  obtain ⟨y, hy⟩ := supPreInitSeg_exists F i x ⟨b, hb⟩; exact ⟨y.1, y.2, hy.symm⟩

/-- Every term of a family lies below its supremum. -/
theorem le_sup {I : Type u} (F : I → ConstructiveOrd.{u}) (i : I) : F i ≤ sup F := by
  obtain ⟨G, rfl⟩ : ∃ G : I → ConstructivePreOrdinal.{u}, F = fun j => mk (G j) :=
    ⟨fun j => Classical.choose (Quotient.exists_rep (F j)),
     funext fun j => (Classical.choose_spec (Quotient.exists_rep (F j))).symm⟩
  rw [sup_mk]; exact le_sup_mk G i

private theorem sup_mk_le {I : Type u} (F : I → ConstructivePreOrdinal.{u})
    (β : ConstructivePreOrdinal.{u}) (h : ∀ i, mk (F i) ≤ mk β) : mk (supPre F) ≤ mk β := by
  let f : ∀ i, Simulation (F i) β := fun i => Classical.choice (le_mk_iff.mp (h i))
  have hwd : ∀ p q : Σ i : I, F i, (supPreSetoid F).r p q → f p.1 p.2 = f q.1 q.2 := by
    intro p q hpq; cases p with | mk i x => cases q with | mk j y =>
    rw [supPreSetoid_iff] at hpq
    let e : (initSeg (F i) x).lt ≃r (initSeg (F j) y).lt := Classical.choice (exact hpq)
    have hsim : (f i).comp (Simulation.initSeg (F i) x) =
        ((f j).comp (Simulation.initSeg (F j) y)).comp (Simulation.ofRelIso e) :=
      Subsingleton.elim _ _
    refine β.ext fun b => ⟨fun hb => ?_, fun hb => ?_⟩
    · obtain ⟨x', hx', hfx'⟩ := (f i).exists_lt hb
      have hpt : f i x' = f j (e ⟨x', hx'⟩).1 := DFunLike.congr_fun hsim ⟨x', hx'⟩
      rw [← hfx']; change β.lt ((f i) x') ((f j) y); rw [hpt]; exact (f j).map_lt (e ⟨x', hx'⟩).2
    · obtain ⟨y', hy', hfy'⟩ := (f j).exists_lt hb
      have hpt1 : f i (e.symm ⟨y', hy'⟩).1 = f j (e (e.symm ⟨y', hy'⟩)).1 :=
        DFunLike.congr_fun hsim (e.symm ⟨y', hy'⟩)
      have hpt2 : (e (e.symm ⟨y', hy'⟩)).1 = y' :=
        congrArg Subtype.val (e.apply_symm_apply ⟨y', hy'⟩)
      rw [← hfy']; change β.lt ((f j) y') ((f i) x); rw [← hpt2, ← hpt1]
      exact (f i).map_lt (e.symm ⟨y', hy'⟩).2
  let g : supPre F → β := Quotient.lift (fun p : Σ i : I, F i => f p.1 p.2) hwd
  refine le_mk_iff.mpr ⟨⟨g, ?_, ?_⟩⟩
  · intro q₁ q₂
    induction q₁ using supPre_cases with
    | _ i x =>
      induction q₂ using supPre_cases with
      | _ j y =>
        intro hlt; rw [supPre_lt_iff] at hlt; obtain ⟨y', ⟨e⟩⟩ := lt_mk_iff.mp hlt
        have heq : supPreMk F i x = supPreMk F j y'.1 :=
          Quotient.sound (sound (e.trans (initSegInitSeg (F j) y y')))
        have hg1 : g (supPreMk F i x) = f j y'.1 := congrArg g heq
        have hg2 : g (supPreMk F j y) = f j y := rfl
        rw [hg1, hg2]; exact (f j).map_lt y'.2
  · intro q b
    induction q using supPre_cases with
    | _ i x =>
      intro hb; obtain ⟨x', hx', hfx'⟩ := (f i).exists_lt hb
      refine ⟨supPreMk F i x', ?_, hfx'⟩
      exact (supPre_lt_iff F i x' i x).mpr ((mk_initSeg_lt_iff (F i) x' x).mpr hx')

/-- Universal property of `sup`: `sup F ≤ b` whenever `F i ≤ b` for all `i`. -/
theorem sup_le {I : Type u} {F : I → ConstructiveOrd.{u}} {b : ConstructiveOrd.{u}}
    (h : ∀ i : I, F i ≤ b) : sup F ≤ b := by
  obtain ⟨G, rfl⟩ : ∃ G : I → ConstructivePreOrdinal.{u}, F = fun j => mk (G j) :=
    ⟨fun j => Classical.choose (Quotient.exists_rep (F j)),
     funext fun j => (Classical.choose_spec (Quotient.exists_rep (F j))).symm⟩
  obtain ⟨β, rfl⟩ := rep_exists b; rw [sup_mk]; exact sup_mk_le G β h

/-- Equivalence characterizing upper bounds of `sup F`. -/
@[simp] theorem sup_le_iff {I : Type u} (F : I → ConstructiveOrd.{u}) (b : ConstructiveOrd.{u}) :
    sup F ≤ b ↔ ∀ i : I, F i ≤ b := ⟨fun h i => le_trans (le_sup F i) h, sup_le⟩

/-- Every ordinal strictly below `sup (fun i => mk (F i))` is `mk (initSeg (F i) a)`. -/
theorem exists_eq_mk_initSeg_of_lt_sup {I : Type u} {F : I → ConstructivePreOrdinal.{u}}
    {x : ConstructiveOrd.{u}} (h : x < sup (fun i => mk (F i))) :
    ∃ (i : I) (a : F i), x = mk (initSeg (F i) a) := by
  rw [sup_mk] at h; obtain ⟨γ, rfl⟩ := rep_exists x; obtain ⟨q, ⟨e⟩⟩ := lt_mk_iff.mp h
  induction q using supPre_cases with
  | _ i a => exact ⟨i, a, sound (e.trans (supPreInitSegIso F i a))⟩

/-- Strict inequality `x < sup F` holds if and only if `x < F i` for some `i`. -/
@[simp] theorem lt_sup_iff {I : Type u} (x : ConstructiveOrd.{u}) (F : I → ConstructiveOrd.{u}) :
    x < sup F ↔ ∃ i : I, x < F i := by
  obtain ⟨G, rfl⟩ : ∃ G : I → ConstructivePreOrdinal.{u}, F = fun j => mk (G j) :=
    ⟨fun j => Classical.choose (Quotient.exists_rep (F j)),
     funext fun j => (Classical.choose_spec (Quotient.exists_rep (F j))).symm⟩
  constructor
  · intro h; obtain ⟨i, a, rfl⟩ := exists_eq_mk_initSeg_of_lt_sup h
    exact ⟨i, mk_initSeg_lt (G i) a⟩
  · rintro ⟨i, hi⟩; exact lt_of_lt_of_le hi (le_sup (fun j => mk (G j)) i)

/-- Pointwise equal families have equal suprema. -/
theorem sup_congr {I : Type u} {F G : I → ConstructiveOrd.{u}} (h : ∀ i : I, F i = G i) :
    sup F = sup G := congrArg sup (funext h)

/-- The supremum of an empty family is `0`. -/
@[simp] theorem sup_empty {I : Type u} [IsEmpty I] (F : I → ConstructiveOrd.{u}) : sup F = 0 :=
  le_antisymm (sup_le fun i => isEmptyElim i) (zero_le _)

/-- Cross-universe supremum of a small family `F : I → ConstructiveOrd.{u}` (`I : Type 0`). -/
noncomputable def sup₀ {I : Type 0} (F : I → ConstructiveOrd.{u}) : ConstructiveOrd.{u} :=
  sup (fun i : ULift.{u} I => F i.down)

/-- Unfolding identity for `ConstructiveOrdinal.sup₀`. -/
theorem sup₀_def {I : Type 0} (F : I → ConstructiveOrd.{u}) :
    sup₀ F = sup (fun i : ULift.{u} I => F i.down) := rfl

/-- Every term of a `Type 0`-indexed family lies below `sup₀ F`. -/
theorem le_sup₀ {I : Type 0} (F : I → ConstructiveOrd.{u}) (i : I) : F i ≤ sup₀ F :=
  le_sup (fun j : ULift.{u} I => F j.down) (ULift.up i)

/-- Universal property of `sup₀`. -/
theorem sup₀_le {I : Type 0} {F : I → ConstructiveOrd.{u}} {b : ConstructiveOrd.{u}}
    (h : ∀ i : I, F i ≤ b) : sup₀ F ≤ b := sup_le fun j : ULift.{u} I => h j.down

/-- Equivalence characterizing upper bounds of `sup₀ F`. -/
@[simp] theorem sup₀_le_iff {I : Type 0} (F : I → ConstructiveOrd.{u}) (b : ConstructiveOrd.{u}) :
    sup₀ F ≤ b ↔ ∀ i : I, F i ≤ b := ⟨fun h i => le_trans (le_sup₀ F i) h, sup₀_le⟩

/-- Strict inequality `x < sup₀ F` holds if and only if `x < F i` for some `i : I`. -/
@[simp] theorem lt_sup₀_iff {I : Type 0} (x : ConstructiveOrd.{u}) (F : I → ConstructiveOrd.{u}) :
    x < sup₀ F ↔ ∃ i : I, x < F i := by
  rw [sup₀_def, lt_sup_iff]; exact ⟨fun ⟨⟨i⟩, hi⟩ => ⟨i, hi⟩, fun ⟨i, hi⟩ => ⟨ULift.up i, hi⟩⟩

/-- Pointwise equal `Type 0`-indexed families have equal `sup₀`. -/
theorem sup₀_congr {I : Type 0} {F G : I → ConstructiveOrd.{u}} (h : ∀ i : I, F i = G i) :
    sup₀ F = sup₀ G := congrArg sup₀ (funext h)

/-- The `sup₀` of an empty `Type 0` family is `0`. -/
@[simp] theorem sup₀_empty {I : Type 0} [IsEmpty I] (F : I → ConstructiveOrd.{u}) : sup₀ F = 0 :=
  le_antisymm (sup₀_le fun i => isEmptyElim i) (zero_le _)

/-- Binary join `join x y` of two constructive ordinals via `Bool`. -/
noncomputable def join (x y : ConstructiveOrd.{u}) : ConstructiveOrd.{u} :=
  sup (fun b : ULift.{u} Bool => cond b.down x y)

/-- Unfolding identity for `ConstructiveOrdinal.join`. -/
theorem join_def (x y : ConstructiveOrd.{u}) :
    join x y = sup (fun b : ULift.{u} Bool => cond b.down x y) := rfl

/-- Left injection into binary join: `x ≤ join x y`. -/
theorem le_join_left (x y : ConstructiveOrd.{u}) : x ≤ join x y :=
  le_sup (fun b : ULift.{u} Bool => cond b.down x y) (ULift.up true)

/-- Right injection into binary join: `y ≤ join x y`. -/
theorem le_join_right (x y : ConstructiveOrd.{u}) : y ≤ join x y :=
  le_sup (fun b : ULift.{u} Bool => cond b.down x y) (ULift.up false)

/-- Universal property of binary join: `x ≤ z → y ≤ z → join x y ≤ z`. -/
theorem join_le {x y z : ConstructiveOrd.{u}} (hx : x ≤ z) (hy : y ≤ z) : join x y ≤ z := by
  refine sup_le fun b => ?_; rcases b with ⟨b⟩; cases b <;> assumption

/-- Characterization of upper bounds of `join x y`. -/
@[simp] theorem join_le_iff (x y z : ConstructiveOrd.{u}) : join x y ≤ z ↔ x ≤ z ∧ y ≤ z :=
  ⟨fun h => ⟨le_trans (le_join_left x y) h, le_trans (le_join_right x y) h⟩,
   fun ⟨hx, hy⟩ => join_le hx hy⟩

/-- Characterization of strict lower bounds of `join y z`. -/
@[simp] theorem lt_join_iff (x y z : ConstructiveOrd.{u}) : x < join y z ↔ x < y ∨ x < z := by
  rw [join_def, lt_sup_iff]
  constructor
  · rintro ⟨⟨b⟩, h⟩; cases b
    · exact Or.inr h
    · exact Or.inl h
  · rintro (h | h)
    · exact ⟨ULift.up true, h⟩
    · exact ⟨ULift.up false, h⟩

/-- Commutativity of binary join. -/
theorem join_comm (x y : ConstructiveOrd.{u}) : join x y = join y x :=
  le_antisymm (join_le (le_join_right y x) (le_join_left y x))
    (join_le (le_join_right x y) (le_join_left x y))

/-- Associativity of binary join. -/
theorem join_assoc (x y z : ConstructiveOrd.{u}) : join (join x y) z = join x (join y z) :=
  le_antisymm
    (join_le (join_le (le_join_left x _) (le_trans (le_join_left y z) (le_join_right x _)))
      (le_trans (le_join_right y z) (le_join_right x _)))
    (join_le (le_trans (le_join_left x y) (le_join_left _ z))
      (join_le (le_trans (le_join_right x y) (le_join_left _ z)) (le_join_right _ z)))

/-- Absorption of `join x y` to `x` when `y ≤ x`. -/
theorem join_eq_left {x y : ConstructiveOrd.{u}} (h : y ≤ x) : join x y = x :=
  le_antisymm (join_le le_rfl h) (le_join_left x y)

/-- Absorption of `join x y` to `y` when `x ≤ y`. -/
theorem join_eq_right {x y : ConstructiveOrd.{u}} (h : x ≤ y) : join x y = y :=
  le_antisymm (join_le h le_rfl) (le_join_right x y)

/-- Idempotence of binary join. -/
@[simp] theorem join_self (x : ConstructiveOrd.{u}) : join x x = x := join_eq_left le_rfl

/-- Left identity for binary join. -/
@[simp] theorem zero_join (x : ConstructiveOrd.{u}) : join 0 x = x := join_eq_right (zero_le x)

/-- Right identity for binary join. -/
@[simp] theorem join_zero (x : ConstructiveOrd.{u}) : join x 0 = x := join_eq_left (zero_le x)

/-- Binary join with a supremum equals the supremum over `Option`. -/
theorem join_sup_eq_sup_option {I : Type u} (a : ConstructiveOrd.{u})
    (F : I → ConstructiveOrd.{u}) : join a (sup F) = sup (fun x => Option.elim x a F) := by
  refine le_antisymm (join_le (le_sup _ none) (sup_le fun i => le_sup _ (some i))) (sup_le ?_)
  rintro (_ | i)
  · exact le_join_left a (sup F)
  · exact le_trans (le_sup F i) (le_join_right a (sup F))

/-! ### Ordinal Addition -/

/-- Disjoint-union pre-ordinal sum `addPre α β` in `ConstructivePreOrdinal.{max u v}`. -/
@[reducible]
def addPre (α : ConstructivePreOrdinal.{u}) (β : ConstructivePreOrdinal.{v}) :
    ConstructivePreOrdinal.{max u v} where
  carrier := α ⊕ β
  lt x y := match x, y with
    | Sum.inl a₁, Sum.inl a₂ => α.lt a₁ a₂
    | Sum.inl _,  Sum.inr _  => True
    | Sum.inr _,  Sum.inl _  => False
    | Sum.inr b₁, Sum.inr b₂ => β.lt b₁ b₂
  trans {x y z} hxy hyz := by
    rcases x with a₁ | b₁
    · rcases y with a₂ | b₂
      · rcases z with a₃ | b₃
        · exact α.trans hxy hyz
        · trivial
      · rcases z with a₃ | b₃
        · exact False.elim hyz
        · trivial
    · rcases y with a₂ | b₂
      · exact False.elim hxy
      · rcases z with a₃ | b₃
        · exact False.elim hyz
        · exact β.trans hxy hyz
  ext {x y} h := by
    rcases x with a₁ | b₁ <;> rcases y with a₂ | b₂
    · exact congrArg Sum.inl (α.ext fun a => h (Sum.inl a))
    · exact False.elim (irrefl α a₁ ((h (Sum.inl a₁)).mpr trivial))
    · exact False.elim (irrefl α a₂ ((h (Sum.inl a₂)).mp trivial))
    · exact congrArg Sum.inr (β.ext fun b => h (Sum.inr b))
  wf := by
    have hinl : ∀ a : α, Acc (fun x y : α ⊕ β => match x, y with
        | Sum.inl a₁, Sum.inl a₂ => α.lt a₁ a₂
        | Sum.inl _,  Sum.inr _  => True
        | Sum.inr _,  Sum.inl _  => False
        | Sum.inr b₁, Sum.inr b₂ => β.lt b₁ b₂) (Sum.inl a) := by
      intro a; refine α.wf.induction a fun a' IH => Acc.intro _ ?_
      rintro (a'' | b'') h
      · exact IH a'' h
      · exact False.elim h
    refine ⟨?_⟩
    rintro (a | b)
    · exact hinl a
    · refine β.wf.induction b fun b' IH => Acc.intro _ ?_
      rintro (a'' | b'') h
      · exact hinl a''
      · exact IH b'' h

/-- Unfolding identity for `ConstructiveOrdinal.addPre`. -/
theorem addPre_def (α : ConstructivePreOrdinal.{u}) (β : ConstructivePreOrdinal.{v}) :
    (addPre α β).carrier = (α ⊕ β) := rfl

/-- Strict ordering between two `Sum.inl` elements in `addPre α β`. -/
@[simp] theorem addPre_lt_inl_inl (α : ConstructivePreOrdinal.{u})
    (β : ConstructivePreOrdinal.{v}) (a₁ a₂ : α) :
    (addPre α β).lt (Sum.inl a₁) (Sum.inl a₂) ↔ α.lt a₁ a₂ := Iff.rfl

/-- Strict ordering from `Sum.inl` to `Sum.inr` in `addPre α β`. -/
@[simp] theorem addPre_lt_inl_inr (α : ConstructivePreOrdinal.{u})
    (β : ConstructivePreOrdinal.{v}) (a : α) (b : β) :
    (addPre α β).lt (Sum.inl a) (Sum.inr b) ↔ True := Iff.rfl

/-- Strict ordering from `Sum.inr` to `Sum.inl` in `addPre α β`. -/
@[simp] theorem addPre_lt_inr_inl (α : ConstructivePreOrdinal.{u})
    (β : ConstructivePreOrdinal.{v}) (b : β) (a : α) :
    (addPre α β).lt (Sum.inr b) (Sum.inl a) ↔ False := Iff.rfl

/-- Strict ordering between two `Sum.inr` elements in `addPre α β`. -/
@[simp] theorem addPre_lt_inr_inr (α : ConstructivePreOrdinal.{u})
    (β : ConstructivePreOrdinal.{v}) (b₁ b₂ : β) :
    (addPre α β).lt (Sum.inr b₁) (Sum.inr b₂) ↔ β.lt b₁ b₂ := Iff.rfl

/-- Congruence of `addPre` along relation isomorphisms. -/
def addPreCongr {α₁ : ConstructivePreOrdinal.{u}} {α₂ : ConstructivePreOrdinal.{v}}
    {β₁ : ConstructivePreOrdinal.{w}} {β₂ : ConstructivePreOrdinal.{u'}}
    (e₁ : α₁.lt ≃r α₂.lt) (e₂ : β₁.lt ≃r β₂.lt) : (addPre α₁ β₁).lt ≃r (addPre α₂ β₂).lt where
  toFun := Sum.map e₁ e₂
  invFun := Sum.map e₁.symm e₂.symm
  left_inv := by rintro (a | b) <;> simp
  right_inv := by rintro (a | b) <;> simp
  map_rel_iff' := by
    rintro (a₁ | b₁) (a₂ | b₂)
    · exact e₁.map_rel_iff
    · simp
    · simp
    · exact e₂.map_rel_iff

/-- Unfolding identity for `ConstructiveOrdinal.addPreCongr`. -/
theorem addPreCongr_def {α₁ : ConstructivePreOrdinal.{u}} {α₂ : ConstructivePreOrdinal.{v}}
    {β₁ : ConstructivePreOrdinal.{w}} {β₂ : ConstructivePreOrdinal.{u'}}
    (e₁ : α₁.lt ≃r α₂.lt) (e₂ : β₁.lt ≃r β₂.lt) :
    (addPreCongr e₁ e₂ : α₁ ⊕ β₁ → α₂ ⊕ β₂) = Sum.map e₁ e₂ := rfl

/-- Application of `addPreCongr` on `Sum.inl`. -/
@[simp] theorem addPreCongr_inl {α₁ : ConstructivePreOrdinal.{u}} {α₂ : ConstructivePreOrdinal.{v}}
    {β₁ : ConstructivePreOrdinal.{w}} {β₂ : ConstructivePreOrdinal.{u'}}
    (e₁ : α₁.lt ≃r α₂.lt) (e₂ : β₁.lt ≃r β₂.lt) (a : α₁) :
    addPreCongr e₁ e₂ (Sum.inl a) = Sum.inl (e₁ a) := rfl

/-- Application of `addPreCongr` on `Sum.inr`. -/
@[simp] theorem addPreCongr_inr {α₁ : ConstructivePreOrdinal.{u}} {α₂ : ConstructivePreOrdinal.{v}}
    {β₁ : ConstructivePreOrdinal.{w}} {β₂ : ConstructivePreOrdinal.{u'}}
    (e₁ : α₁.lt ≃r α₂.lt) (e₂ : β₁.lt ≃r β₂.lt) (b : β₁) :
    addPreCongr e₁ e₂ (Sum.inr b) = Sum.inr (e₂ b) := rfl

/-- Initial segment of `addPre α β` at `Sum.inl a` is isomorphic to `initSeg α a`. -/
def addPreInitSegInlIso (α : ConstructivePreOrdinal.{u}) (β : ConstructivePreOrdinal.{v})
    (a : α) : (initSeg (addPre α β) (Sum.inl a)).lt ≃r (initSeg α a).lt where
  toFun x := match x with | ⟨Sum.inl a', h⟩ => ⟨a', h⟩ | ⟨Sum.inr _, h⟩ => False.elim h
  invFun y := ⟨Sum.inl y.1, y.2⟩
  left_inv := by
    rintro ⟨a' | b, h⟩
    · rfl
    · exact False.elim h
  right_inv := by rintro ⟨a', h⟩; rfl
  map_rel_iff' := by
    rintro ⟨a₁ | b₁, h₁⟩ ⟨a₂ | b₂, h₂⟩
    · rfl
    · exact False.elim h₂
    · exact False.elim h₁
    · exact False.elim h₁

/-- Unfolding identity for `ConstructiveOrdinal.addPreInitSegInlIso`. -/
theorem addPreInitSegInlIso_def (α : ConstructivePreOrdinal.{u})
    (β : ConstructivePreOrdinal.{v}) (a a' : α) (h : α.lt a' a) :
    addPreInitSegInlIso α β a ⟨Sum.inl a', h⟩ = ⟨a', h⟩ := rfl

/-- Forward application of `addPreInitSegInlIso`. -/
@[simp] theorem addPreInitSegInlIso_apply (α : ConstructivePreOrdinal.{u})
    (β : ConstructivePreOrdinal.{v}) (a a' : α) (h : α.lt a' a) :
    addPreInitSegInlIso α β a ⟨Sum.inl a', h⟩ = ⟨a', h⟩ := rfl

/-- Inverse application of `addPreInitSegInlIso`. -/
@[simp] theorem addPreInitSegInlIso_symm_apply (α : ConstructivePreOrdinal.{u})
    (β : ConstructivePreOrdinal.{v}) (a : α) (y : initSeg α a) :
    (addPreInitSegInlIso α β a).symm y = ⟨Sum.inl y.1, y.2⟩ := rfl

/-- Initial segment of `addPre α β` at `Sum.inr b` is isomorphic to `addPre α (initSeg β b)`. -/
def addPreInitSegInrIso (α : ConstructivePreOrdinal.{u}) (β : ConstructivePreOrdinal.{v})
    (b : β) : (initSeg (addPre α β) (Sum.inr b)).lt ≃r (addPre α (initSeg β b)).lt where
  toFun x := match x with | ⟨Sum.inl a, _⟩ => Sum.inl a | ⟨Sum.inr b', h⟩ => Sum.inr ⟨b', h⟩
  invFun y := match y with | Sum.inl a => ⟨Sum.inl a, trivial⟩ | Sum.inr b' => ⟨Sum.inr b'.1, b'.2⟩
  left_inv := by rintro ⟨a | b', h⟩ <;> rfl
  right_inv := by rintro (a | ⟨b', h⟩) <;> rfl
  map_rel_iff' := by rintro ⟨a₁ | b₁, h₁⟩ ⟨a₂ | b₂, h₂⟩ <;> rfl

/-- Unfolding identity for `ConstructiveOrdinal.addPreInitSegInrIso`. -/
theorem addPreInitSegInrIso_def (α : ConstructivePreOrdinal.{u})
    (β : ConstructivePreOrdinal.{v}) (b : β) (a : α) :
    addPreInitSegInrIso α β b ⟨Sum.inl a, trivial⟩ = Sum.inl a := rfl

/-- Forward application of `addPreInitSegInrIso` on `Sum.inl`. -/
@[simp] theorem addPreInitSegInrIso_apply_inl (α : ConstructivePreOrdinal.{u})
    (β : ConstructivePreOrdinal.{v}) (b : β) (a : α) :
    addPreInitSegInrIso α β b ⟨Sum.inl a, trivial⟩ = Sum.inl a := rfl

/-- Forward application of `addPreInitSegInrIso` on `Sum.inr`. -/
@[simp] theorem addPreInitSegInrIso_apply_inr (α : ConstructivePreOrdinal.{u})
    (β : ConstructivePreOrdinal.{v}) (b b' : β) (h : β.lt b' b) :
    addPreInitSegInrIso α β b ⟨Sum.inr b', h⟩ = Sum.inr ⟨b', h⟩ := rfl

/-- Inverse application of `addPreInitSegInrIso` on `Sum.inl`. -/
@[simp] theorem addPreInitSegInrIso_symm_apply_inl (α : ConstructivePreOrdinal.{u})
    (β : ConstructivePreOrdinal.{v}) (b : β) (a : α) :
    (addPreInitSegInrIso α β b).symm (Sum.inl a) = ⟨Sum.inl a, trivial⟩ := rfl

/-- Inverse application of `addPreInitSegInrIso` on `Sum.inr`. -/
@[simp] theorem addPreInitSegInrIso_symm_apply_inr (α : ConstructivePreOrdinal.{u})
    (β : ConstructivePreOrdinal.{v}) (b : β) (b' : initSeg β b) :
    (addPreInitSegInrIso α β b).symm (Sum.inr b') = ⟨Sum.inr b'.1, b'.2⟩ := rfl

/-- Addition of constructive ordinals in universe `u`. -/
def add : ConstructiveOrd.{u} → ConstructiveOrd.{u} → ConstructiveOrd.{u} :=
  Quotient.lift₂ (fun α β => mk (addPre α β)) fun _ _ _ _ ⟨e₁⟩ ⟨e₂⟩ => sound (addPreCongr e₁ e₂)

instance : Add ConstructiveOrd.{u} := ⟨add.{u}⟩

/-- Unfolding identity for addition on `ConstructiveOrd`. -/
theorem add_def (x y : ConstructiveOrd.{u}) : x + y = add x y := rfl

/-- Addition on quotient representatives `mk α + mk β`. -/
@[simp] theorem mk_add_mk (α β : ConstructivePreOrdinal.{u}) : mk α + mk β = mk (addPre α β) := rfl

/-- Left additive identity `0 + x = x`. -/
@[simp] theorem zero_add (x : ConstructiveOrd.{u}) : 0 + x = x := by
  obtain ⟨α, rfl⟩ := rep_exists x; rw [zero_eq_mk, mk_add_mk]
  exact sound {
    toFun := fun z => match z with | Sum.inl a => PEmpty.elim a | Sum.inr b => b
    invFun := Sum.inr
    left_inv := by
      rintro (a | b)
      · exact a.elim
      · rfl
    right_inv := fun _ => rfl
    map_rel_iff' := by
      rintro (a₁ | b₁) (a₂ | b₂) <;> first | exact a₁.elim | exact a₂.elim | simp }

/-- Right additive identity `x + 0 = x`. -/
@[simp] theorem add_zero (x : ConstructiveOrd.{u}) : x + 0 = x := by
  obtain ⟨α, rfl⟩ := rep_exists x; rw [zero_eq_mk, mk_add_mk]
  exact sound {
    toFun := fun z => match z with | Sum.inl a => a | Sum.inr b => PEmpty.elim b
    invFun := Sum.inl
    left_inv := by
      rintro (a | b)
      · rfl
      · exact b.elim
    right_inv := fun _ => rfl
    map_rel_iff' := by
      rintro (a₁ | b₁) (a₂ | b₂) <;> first | exact b₁.elim | exact b₂.elim | simp }

/-- Associativity of constructive ordinal addition. -/
theorem add_assoc (x y z : ConstructiveOrd.{u}) : (x + y) + z = x + (y + z) := by
  obtain ⟨α, rfl⟩ := rep_exists x; obtain ⟨β, rfl⟩ := rep_exists y; obtain ⟨γ, rfl⟩ := rep_exists z
  simp only [mk_add_mk]
  exact sound {
    toEquiv := Equiv.sumAssoc α β γ
    map_rel_iff' := by rintro ((a₁ | b₁) | c₁) ((a₂ | b₂) | c₂) <;> rfl }

/-- Monotonicity of addition in the right addend: `x ≤ y → z + x ≤ z + y`. -/
theorem add_le_add_right {x y : ConstructiveOrd.{u}} (h : x ≤ y) (z : ConstructiveOrd.{u}) :
    z + x ≤ z + y := by
  obtain ⟨A, rfl⟩ := rep_exists z; obtain ⟨B, rfl⟩ := rep_exists x; obtain ⟨C, rfl⟩ := rep_exists y
  obtain ⟨g⟩ := le_mk_iff.mp h; rw [mk_add_mk, mk_add_mk, le_mk_iff]
  refine ⟨⟨Sum.map id g, ?_, ?_⟩⟩
  · rintro (a₁ | b₁) (a₂ | b₂) hlt
    · exact hlt
    · exact trivial
    · exact False.elim hlt
    · exact g.map_lt hlt
  · rintro (a | b) (a' | c') hlt
    · exact ⟨Sum.inl a', hlt, rfl⟩
    · exact False.elim hlt
    · exact ⟨Sum.inl a', trivial, rfl⟩
    · obtain ⟨b', hb', hgb'⟩ := g.exists_lt hlt; exact ⟨Sum.inr b', hb', congrArg Sum.inr hgb'⟩

/-- Every ordinal is bounded above by adding another on the right: `x ≤ x + y`. -/
theorem le_add_right (x y : ConstructiveOrd.{u}) : x ≤ x + y := by
  simpa only [add_zero] using add_le_add_right (zero_le y) x

/-- Strict monotonicity of addition in the right addend: `x < y → z + x < z + y`. -/
theorem add_lt_add_right {x y : ConstructiveOrd.{u}} (h : x < y) (z : ConstructiveOrd.{u}) :
    z + x < z + y := by
  obtain ⟨A, rfl⟩ := rep_exists z; obtain ⟨B, rfl⟩ := rep_exists x; obtain ⟨C, rfl⟩ := rep_exists y
  obtain ⟨c, ⟨e⟩⟩ := lt_mk_iff.mp h; rw [mk_add_mk, mk_add_mk]
  exact ⟨Sum.inr c, ⟨(addPreCongr (RelIso.refl A.lt) e).trans (addPreInitSegInrIso A C c).symm⟩⟩

/-- Strict increase upon adding `1`: `x < x + 1`. -/
theorem lt_add_one (x : ConstructiveOrd.{u}) : x < x + 1 := by
  simpa only [add_zero] using add_lt_add_right zero_lt_one x

/-- Adding `1` on the right never yields `0`. -/
theorem add_one_ne_zero (x : ConstructiveOrd.{u}) : x + 1 ≠ 0 := by
  obtain ⟨A, rfl⟩ := rep_exists x
  intro h0
  rw [one_eq_mk, mk_add_mk, zero_eq_mk] at h0
  obtain ⟨e⟩ := exact h0
  exact PEmpty.elim (e (Sum.inr PUnit.unit))

/-- Successor inequality equivalence `x + 1 ≤ y ↔ x < y`. -/
@[simp] theorem add_one_le_iff {x y : ConstructiveOrd.{u}} : x + 1 ≤ y ↔ x < y := by
  obtain ⟨A, rfl⟩ := rep_exists x; obtain ⟨B, rfl⟩ := rep_exists y
  rw [one_eq_mk, mk_add_mk, le_mk_iff, lt_mk_iff]
  constructor
  · rintro ⟨f⟩
    have ex_inl : ∀ z : initSeg B (f (Sum.inr PUnit.unit)), ∃ a : A, f (Sum.inl a) = z.1 := by
      intro z; obtain ⟨a | ⟨⟩, hlt, hfa⟩ := f.exists_lt z.2
      · exact ⟨a, hfa⟩
      · exact False.elim hlt
    refine ⟨f (Sum.inr PUnit.unit), ⟨{
      toFun := fun a => ⟨f (Sum.inl a), f.map_lt trivial⟩
      invFun := fun z => Classical.choose (ex_inl z)
      left_inv := fun a => Sum.inl.inj
        (f.injective (Classical.choose_spec (ex_inl ⟨f (Sum.inl a), f.map_lt trivial⟩)))
      right_inv := fun z => Subtype.ext (Classical.choose_spec (ex_inl z))
      map_rel_iff' := ⟨fun hlt => f.reflect_lt hlt, fun hlt => f.map_lt hlt⟩ }⟩⟩
  · rintro ⟨b, ⟨e⟩⟩
    refine ⟨⟨fun u => match u with | Sum.inl a => (e a).1 | Sum.inr _ => b, ?_, ?_⟩⟩
    · rintro (a₁ | ⟨⟩) (a₂ | ⟨⟩) hlt
      · exact e.map_rel_iff.mpr hlt
      · exact (e a₁).2
      · exact False.elim hlt
      · exact False.elim hlt
    · rintro (a | ⟨⟩) z hz
      · obtain ⟨a', ha'⟩ := e.surjective ⟨z, B.trans hz (e a).2⟩
        exact ⟨Sum.inl a', e.map_rel_iff.mp (by rw [ha']; exact hz), congrArg Subtype.val ha'⟩
      · obtain ⟨a', ha'⟩ := e.surjective ⟨z, hz⟩
        exact ⟨Sum.inl a', trivial, congrArg Subtype.val ha'⟩

/-- Constructive predecessor bound: `x < y + 1` implies `x ≤ y`. -/
theorem le_of_lt_add_one {x y : ConstructiveOrd.{u}} (h : x < y + 1) : x ≤ y := by
  obtain ⟨A, rfl⟩ := rep_exists x; obtain ⟨B, rfl⟩ := rep_exists y
  rw [one_eq_mk, mk_add_mk] at h; obtain ⟨w, ⟨e⟩⟩ := lt_mk_iff.mp h
  rcases w with b | u
  · exact le_of_lt ⟨b, ⟨e.trans (addPreInitSegInlIso B onePre b)⟩⟩
  · have hseg0 : mk (initSeg onePre.{u} u) = 0 := sound {
      toFun := fun x => False.elim x.2, invFun := PEmpty.elim
      left_inv := fun x => False.elim x.2, right_inv := fun x => x.elim
      map_rel_iff' := fun {x} => False.elim x.2 }
    have h0 : mk A = mk B + 0 :=
      (sound (e.trans (addPreInitSegInrIso B onePre u))).trans (by rw [← mk_add_mk, hseg0])
    rw [add_zero] at h0
    exact le_of_eq h0

/-- Interaction of addition with small suprema: `α + sup F = join α (sup (fun i => α + F i))`. -/
theorem add_sup {I : Type u} (α : ConstructiveOrd.{u}) (F : I → ConstructiveOrd.{u}) :
    α + sup F = join α (sup (fun i => α + F i)) := by
  refine le_antisymm ?_ (join_le (le_add_right α (sup F))
    (sup_le fun i => add_le_add_right (le_sup F i) α))
  obtain ⟨A, rfl⟩ := rep_exists α
  obtain ⟨B, rfl⟩ : ∃ B : I → ConstructivePreOrdinal.{u}, F = fun i => mk (B i) :=
    ⟨fun i => Classical.choose (Quotient.exists_rep (F i)),
     funext fun i => (Classical.choose_spec (Quotient.exists_rep (F i))).symm⟩
  simp only [sup_mk, mk_add_mk]
  let G : ULift.{u} Bool → ConstructivePreOrdinal.{u} :=
    fun b => cond b.down A (supPre fun i => addPre A (B i))
  have hjoin : join (mk A) (mk (supPre fun i => addPre A (B i))) = mk (supPre G) := by
    rw [join_def, ← sup_mk (fun i => addPre A (B i)), ← sup_mk G]
    refine sup_congr fun b => ?_
    rcases b with ⟨_ | _⟩
    · rw [sup_mk]; rfl
    · rfl
  rw [hjoin, le_mk_iff]
  have hinr_wd : ∀ p q : Σ i : I, B i, (supPreSetoid B).r p q →
      supPreMk G (ULift.up false) (supPreMk (fun i => addPre A (B i)) p.1 (Sum.inr p.2)) =
      supPreMk G (ULift.up false) (supPreMk (fun i => addPre A (B i)) q.1 (Sum.inr q.2)) := by
    rintro ⟨i, b₁⟩ ⟨j, b₂⟩ hpq; rw [supPreSetoid_iff] at hpq; rw [supPreMk_eq_iff]
    change mk (initSeg (supPre fun k => addPre A (B k))
        (supPreMk (fun k => addPre A (B k)) i (Sum.inr b₁))) =
      mk (initSeg (supPre fun k => addPre A (B k))
        (supPreMk (fun k => addPre A (B k)) j (Sum.inr b₂)))
    rw [sound (supPreInitSegIso (fun k => addPre A (B k)) i (Sum.inr b₁)),
      sound (supPreInitSegIso (fun k => addPre A (B k)) j (Sum.inr b₂)),
      sound (addPreInitSegInrIso A (B i) b₁), sound (addPreInitSegInrIso A (B j) b₂)]
    simp only [← mk_add_mk, hpq]
  let φ : addPre A (supPre B) → supPre G := fun u => match u with
    | Sum.inl a => supPreMk G (ULift.up true) a
    | Sum.inr q => Quotient.lift
        (fun p : Σ i : I, B i =>
          supPreMk G (ULift.up false) (supPreMk (fun i => addPre A (B i)) p.1 (Sum.inr p.2)))
        hinr_wd q
  refine ⟨⟨φ, ?_, ?_⟩⟩
  · rintro (a₁ | q₁) (a₂ | q₂) hlt
    · exact (supPre_lt_iff G (ULift.up true) a₁ (ULift.up true) a₂).mpr
        ((mk_initSeg_lt_iff A a₁ a₂).mpr hlt)
    · induction q₂ using supPre_cases with
      | _ j b₂ =>
        change (supPre G).lt (supPreMk G (ULift.up true) a₁)
          (supPreMk G (ULift.up false) (supPreMk (fun k => addPre A (B k)) j (Sum.inr b₂)))
        rw [supPre_lt_iff]
        change mk (initSeg A a₁) < mk (initSeg (supPre fun k => addPre A (B k))
          (supPreMk (fun k => addPre A (B k)) j (Sum.inr b₂)))
        rw [sound (supPreInitSegIso (fun k => addPre A (B k)) j (Sum.inr b₂)),
          sound (addPreInitSegInrIso A (B j) b₂),
          ← sound (addPreInitSegInlIso A (initSeg (B j) b₂) a₁)]
        exact mk_initSeg_lt (addPre A (initSeg (B j) b₂)) (Sum.inl a₁)
    · exact False.elim hlt
    · induction q₁ using supPre_cases with
      | _ i b₁ =>
        induction q₂ using supPre_cases with
        | _ j b₂ =>
          change (supPre G).lt
            (supPreMk G (ULift.up false) (supPreMk (fun k => addPre A (B k)) i (Sum.inr b₁)))
            (supPreMk G (ULift.up false) (supPreMk (fun k => addPre A (B k)) j (Sum.inr b₂)))
          rw [supPre_lt_iff, mk_initSeg_lt_iff]
          change (supPre fun k => addPre A (B k)).lt
              (supPreMk (fun k => addPre A (B k)) i (Sum.inr b₁))
              (supPreMk (fun k => addPre A (B k)) j (Sum.inr b₂))
          rw [supPre_lt_iff, sound (addPreInitSegInrIso A (B i) b₁),
            sound (addPreInitSegInrIso A (B j) b₂)]
          simp only [← mk_add_mk]
          exact add_lt_add_right ((supPre_lt_iff B i b₁ j b₂).mp hlt) (mk A)
  · rintro (a | q) z hz
    · obtain ⟨a', ha'⟩ := supPreInitSeg_exists G (ULift.up true) a ⟨z, hz⟩
      exact ⟨Sum.inl a'.1, a'.2, ha'.symm⟩
    · induction q using supPre_cases with
      | _ i b =>
        change (supPre G).lt z
          (supPreMk G (ULift.up false) (supPreMk (fun k => addPre A (B k)) i (Sum.inr b))) at hz
        obtain ⟨w, hw⟩ := supPreInitSeg_exists G (ULift.up false)
          (supPreMk (fun k => addPre A (B k)) i (Sum.inr b)) ⟨z, hz⟩
        obtain ⟨u, hu⟩ := supPreInitSeg_exists (fun k => addPre A (B k)) i (Sum.inr b) w
        have hzeq : z = supPreMk G (ULift.up false) w.1 := hw
        have hweq : w.1 = supPreMk (fun k => addPre A (B k)) i u.1 := hu
        rcases u with ⟨a | b', hub⟩
        · refine ⟨Sum.inl a, trivial, ?_⟩; rw [hzeq, hweq]
          change supPreMk G (ULift.up true) a =
            supPreMk G (ULift.up false) (supPreMk (fun k => addPre A (B k)) i (Sum.inl a))
          rw [supPreMk_eq_iff]
          change mk (initSeg A a) = mk (initSeg (supPre fun k => addPre A (B k))
            (supPreMk (fun k => addPre A (B k)) i (Sum.inl a)))
          rw [sound (supPreInitSegIso (fun k => addPre A (B k)) i (Sum.inl a)),
            sound (addPreInitSegInlIso A (B i) a)]
        · refine ⟨Sum.inr (supPreMk B i b'), ?_, ?_⟩
          · rw [addPre_lt_inr_inr, supPre_lt_iff, mk_initSeg_lt_iff]; exact hub
          · rw [hzeq, hweq]; rfl

/-- Addition distributes over nonempty small suprema. -/
theorem add_sup_of_nonempty {I : Type u} (h : Nonempty I)
    (α : ConstructiveOrd.{u}) (F : I → ConstructiveOrd.{u}) :
    α + sup F = sup (fun i => α + F i) := by
  rw [add_sup]; obtain ⟨i₀⟩ := h
  exact join_eq_right (le_trans (le_add_right α (F i₀)) (le_sup (fun i => α + F i) i₀))

/-- Every constructive ordinal `mk B` is the supremum of `mk (initSeg B b) + 1` over `b : B`. -/
theorem eq_sup_initSeg_add_one (B : ConstructivePreOrdinal.{u}) :
    mk B = sup (fun b : B => mk (initSeg B b) + 1) := by
  refine le_antisymm ?_ (sup_le fun b => add_one_le_iff.mpr (mk_initSeg_lt B b))
  let F : B → ConstructivePreOrdinal.{u} := fun b => addPre (initSeg B b) onePre.{u}
  have hsup : sup (fun b : B => mk (initSeg B b) + 1) = mk (supPre F) := by
    rw [← sup_mk]; exact sup_congr fun b => by rw [one_eq_mk, mk_add_mk]
  have hseg0 : mk (initSeg onePre.{u} PUnit.unit) = 0 := sound {
    toFun := fun x => False.elim x.2, invFun := PEmpty.elim
    left_inv := fun x => False.elim x.2, right_inv := fun x => x.elim
    map_rel_iff' := fun {x} => False.elim x.2 }
  rw [hsup, le_mk_iff]
  refine ⟨⟨fun b => supPreMk F b (Sum.inr PUnit.unit), ?_, ?_⟩⟩
  · intro b₁ b₂ hb; rw [supPre_lt_iff]
    change mk (initSeg (addPre (initSeg B b₁) onePre.{u}) (Sum.inr PUnit.unit)) <
      mk (initSeg (addPre (initSeg B b₂) onePre.{u}) (Sum.inr PUnit.unit))
    rw [sound (addPreInitSegInrIso (initSeg B b₁) onePre.{u} PUnit.unit),
      sound (addPreInitSegInrIso (initSeg B b₂) onePre.{u} PUnit.unit)]
    simp only [← mk_add_mk, hseg0, add_zero, mk_initSeg_lt_iff]; exact hb
  · intro b z hz
    obtain ⟨u, hu⟩ := supPreInitSeg_exists F b (Sum.inr PUnit.unit) ⟨z, hz⟩
    have hzeq : z = supPreMk F b u.1 := hu
    rcases u with ⟨⟨b', hb'⟩ | ⟨⟩, hub⟩
    · refine ⟨b', hb', ?_⟩; rw [hzeq]
      change supPreMk F b' (Sum.inr PUnit.unit) = supPreMk F b (Sum.inl ⟨b', hb'⟩)
      rw [supPreMk_eq_iff]
      change mk (initSeg (addPre (initSeg B b') onePre.{u}) (Sum.inr PUnit.unit)) =
        mk (initSeg (addPre (initSeg B b) onePre.{u}) (Sum.inl ⟨b', hb'⟩))
      rw [sound (addPreInitSegInrIso (initSeg B b') onePre.{u} PUnit.unit),
        sound (addPreInitSegInlIso (initSeg B b) onePre.{u} ⟨b', hb'⟩),
        sound (initSegInitSeg B b ⟨b', hb'⟩)]
      simp only [← mk_add_mk, hseg0, add_zero]
    · exact False.elim hub

/-- Recursive equation for constructive ordinal addition:
`α + mk B = join α (sup (fun b : B => (α + mk (initSeg B b)) + 1))`. -/
theorem add_eq_rec (α : ConstructiveOrd.{u}) (B : ConstructivePreOrdinal.{u}) :
    α + mk B = join α (sup (fun b : B => (α + mk (initSeg B b)) + 1)) := by
  rw [eq_sup_initSeg_add_one B, add_sup]; simp only [add_assoc]

/-- Decomposition of any simulation `addPre A B → addPre A C` as `id_A ⊕ h`. -/
theorem simulation_add_left_spec {A : ConstructivePreOrdinal.{u}}
    {B : ConstructivePreOrdinal.{v}} {C : ConstructivePreOrdinal.{w}}
    (f : Simulation (addPre A B) (addPre A C)) :
    ∃ h : Simulation B C,
      (∀ a : A, f (Sum.inl a) = Sum.inl a) ∧ (∀ b : B, f (Sum.inr b) = Sum.inr (h b)) := by
  let g₁ : Simulation A (addPre A C) := {
    toFun := fun a => f (Sum.inl a), map_lt := fun h => f.map_lt h
    exists_lt := fun {a y} hy => by
      obtain ⟨x, hx, hfx⟩ := f.exists_lt hy; rcases x with a' | b'
      · exact ⟨a', hx, hfx⟩
      · exact False.elim hx }
  let g₂ : Simulation A (addPre A C) := {
    toFun := Sum.inl, map_lt := fun h => h
    exists_lt := by
      rintro a (a' | c') hy
      · exact ⟨a', hy, rfl⟩
      · exact False.elim hy }
  have hinl : ∀ a : A, f (Sum.inl a) = Sum.inl a :=
    fun a => DFunLike.congr_fun (Subsingleton.elim g₁ g₂) a
  have hinr_aux : ∀ b : B, {c : C // f (Sum.inr b) = Sum.inr c} := fun b =>
    match hfb : f (Sum.inr b) with
    | Sum.inl a => False.elim (irrefl A a (by
        have hlt : (addPre A C).lt (f (Sum.inl a)) (f (Sum.inr b)) := f.map_lt trivial
        rw [hinl a, hfb] at hlt; exact hlt))
    | Sum.inr c => ⟨c, rfl⟩
  let h : Simulation B C := {
    toFun := fun b => (hinr_aux b).1
    map_lt := fun {b₁ b₂} hb => by
      have hlt : (addPre A C).lt (f (Sum.inr b₁)) (f (Sum.inr b₂)) := f.map_lt hb
      rw [(hinr_aux b₁).2, (hinr_aux b₂).2] at hlt; exact hlt
    exists_lt := fun {b c} hc => by
      have hlt : (addPre A C).lt (Sum.inr c) (f (Sum.inr b)) := by rw [(hinr_aux b).2]; exact hc
      obtain ⟨x, hx, hfx⟩ := f.exists_lt hlt; rcases x with a' | b'
      · change f (Sum.inl a') = Sum.inr c at hfx; rw [hinl a'] at hfx; cases hfx
      · exact ⟨b', hx, Sum.inr.inj ((hinr_aux b').2.symm.trans hfx)⟩ }
  exact ⟨h, hinl, fun b => (hinr_aux b).2⟩

/-- Left cancellation for weak inequality: `a + b ≤ a + c ↔ b ≤ c`. -/
@[simp] theorem add_le_add_left_iff {a b c : ConstructiveOrd.{u}} : a + b ≤ a + c ↔ b ≤ c := by
  refine ⟨fun h => ?_, fun h => add_le_add_right h a⟩
  obtain ⟨A, rfl⟩ := rep_exists a; obtain ⟨B, rfl⟩ := rep_exists b; obtain ⟨C, rfl⟩ := rep_exists c
  obtain ⟨f⟩ := le_mk_iff.mp h; obtain ⟨g, _⟩ := simulation_add_left_spec f
  exact le_mk_iff.mpr ⟨g⟩

/-- Left cancellation for constructive ordinal addition: `a + b = a + c → b = c`. -/
theorem add_left_cancel {a b c : ConstructiveOrd.{u}} (h : a + b = a + c) : b = c :=
  le_antisymm (add_le_add_left_iff.mp (le_of_eq h)) (add_le_add_left_iff.mp (ge_of_eq h))

/-- Left cancellation for strict inequality: `a + b < a + c ↔ b < c`. -/
@[simp] theorem add_lt_add_left_iff {a b c : ConstructiveOrd.{u}} : a + b < a + c ↔ b < c := by
  refine ⟨fun h => ?_, fun h => add_lt_add_right h a⟩
  obtain ⟨A, rfl⟩ := rep_exists a; obtain ⟨B, rfl⟩ := rep_exists b; obtain ⟨C, rfl⟩ := rep_exists c
  obtain ⟨w, ⟨e⟩⟩ := lt_mk_iff.mp h; rcases w with a₀ | c₀
  · have heq : mk A + mk B = mk (initSeg A a₀) := sound (e.trans (addPreInitSegInlIso A C a₀))
    have hle : mk A + mk B ≤ mk A + 0 := by
      rw [heq, add_zero]
      exact le_of_lt (mk_initSeg_lt A a₀)
    have hb0 : mk B = 0 := le_antisymm (add_le_add_left_iff.mp hle) (zero_le (mk B))
    rw [hb0, add_zero] at heq; exact False.elim (lt_irrefl (mk A) (heq ▸ mk_initSeg_lt A a₀))
  · have heq : mk A + mk B = mk A + mk (initSeg C c₀) :=
      sound (e.trans (addPreInitSegInrIso A C c₀))
    rw [add_left_cancel heq]; exact mk_initSeg_lt C c₀

/-! ### Ordinal Multiplication -/

/-- Reverse-lexicographic product pre-ordinal `mulPre α β` in
`ConstructivePreOrdinal.{max u v}`. -/
@[reducible]
def mulPre (α : ConstructivePreOrdinal.{u}) (β : ConstructivePreOrdinal.{v}) :
    ConstructivePreOrdinal.{max u v} where
  carrier := α × β
  lt x y := β.lt x.2 y.2 ∨ (x.2 = y.2 ∧ α.lt x.1 y.1)
  trans {x y z} hxy hyz := by
    rcases x with ⟨a₁, b₁⟩; rcases y with ⟨a₂, b₂⟩; rcases z with ⟨a₃, b₃⟩
    rcases hxy with hb₁₂ | ⟨rfl, ha₁₂⟩ <;> rcases hyz with hb₂₃ | ⟨rfl, ha₂₃⟩
    · exact Or.inl (β.trans hb₁₂ hb₂₃)
    · exact Or.inl hb₁₂
    · exact Or.inl hb₂₃
    · exact Or.inr ⟨rfl, α.trans ha₁₂ ha₂₃⟩
  ext {x y} h := by
    rcases x with ⟨a₁, b₁⟩; rcases y with ⟨a₂, b₂⟩
    have hb : b₁ = b₂ := by
      refine β.ext fun w => ⟨fun hw => ?_, fun hw => ?_⟩
      · rcases (h (a₁, w)).mp (Or.inl hw) with hwb₂ | ⟨rfl, _⟩
        · exact hwb₂
        · rcases (h (a₂, w)).mp (Or.inl hw) with hww | ⟨_, haa⟩
          · exact False.elim (irrefl β w hww)
          · exact False.elim (irrefl α a₂ haa)
      · rcases (h (a₂, w)).mpr (Or.inl hw) with hwb₁ | ⟨rfl, _⟩
        · exact hwb₁
        · rcases (h (a₁, w)).mpr (Or.inl hw) with hww | ⟨_, haa⟩
          · exact False.elim (irrefl β w hww)
          · exact False.elim (irrefl α a₁ haa)
    subst hb
    refine Prod.ext (α.ext fun u => ⟨fun hu => ?_, fun hu => ?_⟩) rfl
    · rcases (h (u, b₁)).mp (Or.inr ⟨rfl, hu⟩) with hbb | ⟨_, hua₂⟩
      · exact False.elim (irrefl β b₁ hbb)
      · exact hua₂
    · rcases (h (u, b₁)).mpr (Or.inr ⟨rfl, hu⟩) with hbb | ⟨_, hua₁⟩
      · exact False.elim (irrefl β b₁ hbb)
      · exact hua₁
  wf := by
    refine ⟨?_⟩; rintro ⟨a, b⟩
    induction b using β.wf.induction generalizing a with
    | _ b IHb =>
      induction a using α.wf.induction with
      | _ a IHa =>
        refine Acc.intro (a, b) ?_
        rintro ⟨a', b'⟩ (hb' | ⟨rfl, ha'⟩)
        · exact IHb b' hb' a'
        · exact IHa a' ha'

/-- Unfolding identity for `ConstructiveOrdinal.mulPre`. -/
theorem mulPre_def (α : ConstructivePreOrdinal.{u}) (β : ConstructivePreOrdinal.{v}) :
    (mulPre α β).carrier = (α × β) := rfl

/-- Strict ordering in `mulPre α β` reduces to reverse-lexicographic ordering on `α × β`. -/
@[simp] theorem mulPre_lt_iff (α : ConstructivePreOrdinal.{u})
    (β : ConstructivePreOrdinal.{v}) (x y : mulPre α β) :
    (mulPre α β).lt x y ↔ β.lt x.2 y.2 ∨ (x.2 = y.2 ∧ α.lt x.1 y.1) := Iff.rfl

/-- Congruence of `mulPre` along relation isomorphisms. -/
def mulPreCongr {α₁ : ConstructivePreOrdinal.{u}} {α₂ : ConstructivePreOrdinal.{v}}
    {β₁ : ConstructivePreOrdinal.{w}} {β₂ : ConstructivePreOrdinal.{u'}}
    (e₁ : α₁.lt ≃r α₂.lt) (e₂ : β₁.lt ≃r β₂.lt) : (mulPre α₁ β₁).lt ≃r (mulPre α₂ β₂).lt where
  toFun := Prod.map e₁ e₂
  invFun := Prod.map e₁.symm e₂.symm
  left_inv := fun ⟨a, b⟩ => Prod.ext (e₁.symm_apply_apply a) (e₂.symm_apply_apply b)
  right_inv := fun ⟨a, b⟩ => Prod.ext (e₁.apply_symm_apply a) (e₂.apply_symm_apply b)
  map_rel_iff' := by
    rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩; simp [e₁.map_rel_iff, e₂.map_rel_iff, e₂.injective.eq_iff]

/-- Unfolding identity for `ConstructiveOrdinal.mulPreCongr`. -/
theorem mulPreCongr_def {α₁ : ConstructivePreOrdinal.{u}} {α₂ : ConstructivePreOrdinal.{v}}
    {β₁ : ConstructivePreOrdinal.{w}} {β₂ : ConstructivePreOrdinal.{u'}}
    (e₁ : α₁.lt ≃r α₂.lt) (e₂ : β₁.lt ≃r β₂.lt) :
    (mulPreCongr e₁ e₂ : α₁ × β₁ → α₂ × β₂) = Prod.map e₁ e₂ := rfl

/-- Application of `mulPreCongr`. -/
@[simp] theorem mulPreCongr_apply {α₁ : ConstructivePreOrdinal.{u}}
    {α₂ : ConstructivePreOrdinal.{v}} {β₁ : ConstructivePreOrdinal.{w}}
    {β₂ : ConstructivePreOrdinal.{u'}} (e₁ : α₁.lt ≃r α₂.lt) (e₂ : β₁.lt ≃r β₂.lt)
    (x : α₁ × β₁) : mulPreCongr e₁ e₂ x = (e₁ x.1, e₂ x.2) := rfl

/-- Witness realizing each element of `initSeg (mulPre α β) (a, b)` inside
`addPre (mulPre α (initSeg β b)) (initSeg α a)`. -/
theorem mulPre_initSeg_exists (α : ConstructivePreOrdinal.{u})
    (β : ConstructivePreOrdinal.{v}) (a : α) (b : β)
    (x : initSeg (mulPre α β) (a, b)) :
    ∃ y : addPre (mulPre α (initSeg β b)) (initSeg α a),
      (match y with
        | Sum.inl (a', b') => (⟨(a', b'.1), Or.inl b'.2⟩ : initSeg (mulPre α β) (a, b))
        | Sum.inr a' => ⟨(a'.1, b), Or.inr ⟨rfl, a'.2⟩⟩) = x := by
  rcases x with ⟨⟨a', b'⟩, hb | ⟨heq, ha⟩⟩
  · exact ⟨Sum.inl (a', ⟨b', hb⟩), rfl⟩
  · dsimp only at heq ha; subst heq; exact ⟨Sum.inr ⟨a', ha⟩, rfl⟩

private theorem mulPre_inv_inj {α : ConstructivePreOrdinal.{u}}
    {β : ConstructivePreOrdinal.{v}} {a : α} {b : β}
    {y₁ y₂ : addPre (mulPre α (initSeg β b)) (initSeg α a)}
    (h : (match y₁ with
        | Sum.inl (a', b') => (⟨(a', b'.1), Or.inl b'.2⟩ : initSeg (mulPre α β) (a, b))
        | Sum.inr a' => ⟨(a'.1, b), Or.inr ⟨rfl, a'.2⟩⟩) =
      (match y₂ with
        | Sum.inl (a', b') => ⟨(a', b'.1), Or.inl b'.2⟩
        | Sum.inr a' => ⟨(a'.1, b), Or.inr ⟨rfl, a'.2⟩⟩)) : y₁ = y₂ := by
  rcases y₁ with ⟨a₁, ⟨b₁, hb₁⟩⟩ | ⟨a₁, ha₁⟩ <;>
    rcases y₂ with ⟨a₂, ⟨b₂, hb₂⟩⟩ | ⟨a₂, ha₂⟩ <;>
    dsimp only at h <;> cases Subtype.ext_iff.mp h
  · rfl
  · exact False.elim (irrefl β b hb₁)
  · exact False.elim (irrefl β b hb₂)
  · rfl

private theorem mulPre_inv_rel {α : ConstructivePreOrdinal.{u}}
    {β : ConstructivePreOrdinal.{v}} {a : α} {b : β}
    (y₁ y₂ : addPre (mulPre α (initSeg β b)) (initSeg α a)) :
    (addPre (mulPre α (initSeg β b)) (initSeg α a)).lt y₁ y₂ ↔
      (initSeg (mulPre α β) (a, b)).lt
        (match y₁ with
          | Sum.inl (a', b') => ⟨(a', b'.1), Or.inl b'.2⟩
          | Sum.inr a' => ⟨(a'.1, b), Or.inr ⟨rfl, a'.2⟩⟩)
        (match y₂ with
          | Sum.inl (a', b') => ⟨(a', b'.1), Or.inl b'.2⟩
          | Sum.inr a' => ⟨(a'.1, b), Or.inr ⟨rfl, a'.2⟩⟩) := by
  rcases y₁ with ⟨a₁, ⟨b₁, hb₁⟩⟩ | ⟨a₁, ha₁⟩ <;>
    rcases y₂ with ⟨a₂, ⟨b₂, hb₂⟩⟩ | ⟨a₂, ha₂⟩ <;> dsimp only
  · exact or_congr_right (and_congr_left' Subtype.ext_iff)
  · exact (iff_true_intro (Or.inl hb₁)).symm
  · refine (iff_false_intro ?_).symm; rintro (h | ⟨rfl, _⟩)
    exacts [asymm β hb₂ h, irrefl β b hb₂]
  · refine ⟨fun h => Or.inr ⟨rfl, h⟩, ?_⟩
    rintro (h | ⟨_, h⟩); exacts [False.elim (irrefl β b h), h]

/-- Canonical relation isomorphism identifying `(initSeg (mulPre α β) (a, b)).lt` with
`(addPre (mulPre α (initSeg β b)) (initSeg α a)).lt`. -/
noncomputable def mulPreInitSegIso (α : ConstructivePreOrdinal.{u})
    (β : ConstructivePreOrdinal.{v}) (a : α) (b : β) :
    (initSeg (mulPre α β) (a, b)).lt ≃r
      (addPre (mulPre α (initSeg β b)) (initSeg α a)).lt where
  toFun x := Classical.choose (mulPre_initSeg_exists α β a b x)
  invFun y := match y with
    | Sum.inl (a', b') => ⟨(a', b'.1), Or.inl b'.2⟩
    | Sum.inr a' => ⟨(a'.1, b), Or.inr ⟨rfl, a'.2⟩⟩
  left_inv x := Classical.choose_spec (mulPre_initSeg_exists α β a b x)
  right_inv y := by exact mulPre_inv_inj (Classical.choose_spec (mulPre_initSeg_exists α β a b _))
  map_rel_iff' {x₁ x₂} := by
    change (addPre (mulPre α (initSeg β b)) (initSeg α a)).lt
      (Classical.choose (mulPre_initSeg_exists α β a b x₁))
      (Classical.choose (mulPre_initSeg_exists α β a b x₂)) ↔ _
    rw [mulPre_inv_rel, Classical.choose_spec (mulPre_initSeg_exists α β a b x₁),
      Classical.choose_spec (mulPre_initSeg_exists α β a b x₂)]

/-- Unfolding identity for `ConstructiveOrdinal.mulPreInitSegIso`. -/
theorem mulPreInitSegIso_def (α : ConstructivePreOrdinal.{u}) (β : ConstructivePreOrdinal.{v})
    (a : α) (b : β) (a' : α) (b' : initSeg β b) :
    ((mulPreInitSegIso α β a b).symm (Sum.inl (a', b'))).1 = (a', b'.1) := rfl

/-- Inverse application of `mulPreInitSegIso` on `Sum.inl`. -/
@[simp] theorem mulPreInitSegIso_symm_inl (α : ConstructivePreOrdinal.{u})
    (β : ConstructivePreOrdinal.{v}) (a : α) (b : β) (a' : α) (b' : initSeg β b) :
    ((mulPreInitSegIso α β a b).symm (Sum.inl (a', b'))).1 = (a', b'.1) := rfl

/-- Inverse application of `mulPreInitSegIso` on `Sum.inr`. -/
@[simp] theorem mulPreInitSegIso_symm_inr (α : ConstructivePreOrdinal.{u})
    (β : ConstructivePreOrdinal.{v}) (a : α) (b : β) (a' : initSeg α a) :
    ((mulPreInitSegIso α β a b).symm (Sum.inr a')).1 = (a'.1, b) := rfl

/-- Forward application of `mulPreInitSegIso` on a `Sum.inl` witness. -/
@[simp] theorem mulPreInitSegIso_inl (α : ConstructivePreOrdinal.{u})
    (β : ConstructivePreOrdinal.{v}) (a : α) (b : β) (a' : α) (b' : β) (hb' : β.lt b' b) :
    mulPreInitSegIso α β a b ⟨(a', b'), Or.inl hb'⟩ = Sum.inl (a', ⟨b', hb'⟩) :=
  (mulPreInitSegIso α β a b).apply_symm_apply (Sum.inl (a', ⟨b', hb'⟩))

/-- Forward application of `mulPreInitSegIso` on a `Sum.inr` witness. -/
@[simp] theorem mulPreInitSegIso_inr (α : ConstructivePreOrdinal.{u})
    (β : ConstructivePreOrdinal.{v}) (a : α) (b : β) (a' : α) (ha' : α.lt a' a) :
    mulPreInitSegIso α β a b ⟨(a', b), Or.inr ⟨rfl, ha'⟩⟩ = Sum.inr ⟨a', ha'⟩ :=
  (mulPreInitSegIso α β a b).apply_symm_apply (Sum.inr ⟨a', ha'⟩)

/-- Multiplication of constructive ordinals in universe `u`. -/
def mul : ConstructiveOrd.{u} → ConstructiveOrd.{u} → ConstructiveOrd.{u} :=
  Quotient.lift₂ (fun α β => mk (mulPre α β)) fun _ _ _ _ ⟨e₁⟩ ⟨e₂⟩ => sound (mulPreCongr e₁ e₂)

instance : Mul ConstructiveOrd.{u} := ⟨mul.{u}⟩

/-- Unfolding identity for multiplication on `ConstructiveOrd`. -/
theorem mul_def (x y : ConstructiveOrd.{u}) : x * y = mul x y := rfl

/-- Multiplication on quotient representatives `mk α * mk β`. -/
@[simp] theorem mk_mul_mk (α β : ConstructivePreOrdinal.{u}) : mk α * mk β = mk (mulPre α β) := rfl

/-- Left multiplicative zero law `0 * x = 0`. -/
@[simp] theorem zero_mul (x : ConstructiveOrd.{u}) : 0 * x = 0 := by
  obtain ⟨α, rfl⟩ := rep_exists x; rw [zero_eq_mk, mk_mul_mk]
  exact sound {
    toFun := fun p => PEmpty.elim p.1, invFun := fun p => PEmpty.elim p
    left_inv := fun p => PEmpty.elim p.1, right_inv := fun p => PEmpty.elim p
    map_rel_iff' := fun {p} => PEmpty.elim p.1 }

/-- Right multiplicative zero law `x * 0 = 0`. -/
@[simp] theorem mul_zero (x : ConstructiveOrd.{u}) : x * 0 = 0 := by
  obtain ⟨α, rfl⟩ := rep_exists x; rw [zero_eq_mk, mk_mul_mk]
  exact sound {
    toFun := fun p => PEmpty.elim p.2, invFun := fun p => PEmpty.elim p
    left_inv := fun p => PEmpty.elim p.2, right_inv := fun p => PEmpty.elim p
    map_rel_iff' := fun {p} => PEmpty.elim p.2 }

/-- Left multiplicative unit law `1 * x = x`. -/
@[simp] theorem one_mul (x : ConstructiveOrd.{u}) : 1 * x = x := by
  obtain ⟨α, rfl⟩ := rep_exists x; rw [one_eq_mk, mk_mul_mk]
  exact sound {
    toFun := Prod.snd, invFun := fun b => (PUnit.unit, b)
    left_inv := fun ⟨⟨⟩, _⟩ => rfl, right_inv := fun _ => rfl
    map_rel_iff' := by rintro ⟨⟨⟩, b₁⟩ ⟨⟨⟩, b₂⟩; simp }

/-- Right multiplicative unit law `x * 1 = x`. -/
@[simp] theorem mul_one (x : ConstructiveOrd.{u}) : x * 1 = x := by
  obtain ⟨α, rfl⟩ := rep_exists x; rw [one_eq_mk, mk_mul_mk]
  exact sound {
    toFun := Prod.fst, invFun := fun a => (a, PUnit.unit)
    left_inv := fun ⟨_, ⟨⟩⟩ => rfl, right_inv := fun _ => rfl
    map_rel_iff' := by rintro ⟨a₁, ⟨⟩⟩ ⟨a₂, ⟨⟩⟩; simp }

/-- Associativity of constructive ordinal multiplication. -/
theorem mul_assoc (x y z : ConstructiveOrd.{u}) : (x * y) * z = x * (y * z) := by
  obtain ⟨α, rfl⟩ := rep_exists x; obtain ⟨β, rfl⟩ := rep_exists y; obtain ⟨γ, rfl⟩ := rep_exists z
  simp only [mk_mul_mk]
  exact sound {
    toEquiv := Equiv.prodAssoc α β γ
    map_rel_iff' := by
      rintro ⟨⟨a₁, b₁⟩, c₁⟩ ⟨⟨a₂, b₂⟩, c₂⟩; constructor
      · rintro (⟨hc | ⟨rfl, hb⟩⟩ | ⟨heq, ha⟩)
        · exact Or.inl hc
        · exact Or.inr ⟨rfl, Or.inl hb⟩
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq; exact Or.inr ⟨rfl, Or.inr ⟨rfl, ha⟩⟩
      · rintro (hc | ⟨rfl, hb | ⟨rfl, ha⟩⟩)
        exacts [Or.inl (Or.inl hc), Or.inl (Or.inr ⟨rfl, hb⟩), Or.inr ⟨rfl, ha⟩] }

/-- Left distributivity of multiplication over addition: `x * (y + z) = x * y + x * z`. -/
theorem mul_add (x y z : ConstructiveOrd.{u}) : x * (y + z) = x * y + x * z := by
  obtain ⟨α, rfl⟩ := rep_exists x; obtain ⟨β, rfl⟩ := rep_exists y; obtain ⟨γ, rfl⟩ := rep_exists z
  simp only [mk_add_mk, mk_mul_mk]
  exact sound {
    toEquiv := Equiv.prodSumDistrib α β γ
    map_rel_iff' := by rintro ⟨a₁, b₁ | c₁⟩ ⟨a₂, b₂ | c₂⟩ <;> simp }

/-- Multiplicative successor identity `x * (y + 1) = x * y + x`. -/
theorem mul_add_one (x y : ConstructiveOrd.{u}) : x * (y + 1) = x * y + x := by
  rw [mul_add, mul_one]

/-- Monotonicity of multiplication in the right factor: `x ≤ y → z * x ≤ z * y`. -/
theorem mul_le_mul_right {x y : ConstructiveOrd.{u}} (h : x ≤ y) (z : ConstructiveOrd.{u}) :
    z * x ≤ z * y := by
  obtain ⟨A, rfl⟩ := rep_exists z; obtain ⟨B, rfl⟩ := rep_exists x; obtain ⟨C, rfl⟩ := rep_exists y
  obtain ⟨g⟩ := le_mk_iff.mp h; rw [mk_mul_mk, mk_mul_mk, le_mk_iff]
  refine ⟨⟨Prod.map id g, ?_, ?_⟩⟩
  · rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ (hb | ⟨rfl, ha⟩)
    · exact Or.inl (g.map_lt hb)
    · exact Or.inr ⟨rfl, ha⟩
  · rintro ⟨a, b⟩ ⟨a', c'⟩ (hc | ⟨heq, ha⟩)
    · obtain ⟨b', hb', hgb'⟩ := g.exists_lt hc; exact ⟨(a', b'), Or.inl hb', Prod.ext rfl hgb'⟩
    · exact ⟨(a', b), Or.inr ⟨rfl, ha⟩, Prod.ext rfl heq.symm⟩

/-- Right continuity of multiplication over small suprema:
`α * sup F = sup (fun i => α * F i)`. -/
theorem mul_sup {I : Type u} (α : ConstructiveOrd.{u}) (F : I → ConstructiveOrd.{u}) :
    α * sup F = sup (fun i => α * F i) := by
  refine le_antisymm ?_ (sup_le fun i => mul_le_mul_right (le_sup F i) α)
  obtain ⟨A, rfl⟩ := rep_exists α
  obtain ⟨B, rfl⟩ : ∃ B : I → ConstructivePreOrdinal.{u}, F = fun i => mk (B i) :=
    ⟨fun i => Classical.choose (Quotient.exists_rep (F i)),
     funext fun i => (Classical.choose_spec (Quotient.exists_rep (F i))).symm⟩
  simp only [sup_mk, mk_mul_mk, le_mk_iff]
  let H : I → ConstructivePreOrdinal.{u} := fun i => mulPre A (B i)
  have hwd : ∀ a : A, ∀ p q : Σ i : I, B i, (supPreSetoid B).r p q →
      supPreMk H p.1 (a, p.2) = supPreMk H q.1 (a, q.2) := by
    rintro a ⟨i, b₁⟩ ⟨j, b₂⟩ hpq; rw [supPreSetoid_iff] at hpq; rw [supPreMk_eq_iff]
    change mk (initSeg (mulPre A (B i)) (a, b₁)) = mk (initSeg (mulPre A (B j)) (a, b₂))
    rw [sound (mulPreInitSegIso A (B i) a b₁), sound (mulPreInitSegIso A (B j) a b₂)]
    simp only [← mk_add_mk, ← mk_mul_mk, hpq]
  let ψ : mulPre A (supPre B) → supPre H := fun ⟨a, q⟩ =>
    Quotient.lift (fun p : Σ i : I, B i => supPreMk H p.1 (a, p.2)) (hwd a) q
  refine ⟨⟨ψ, ?_, ?_⟩⟩
  · rintro ⟨a₁, q₁⟩ ⟨a₂, q₂⟩ hlt
    induction q₁ using supPre_cases with
    | _ i b₁ =>
      induction q₂ using supPre_cases with
      | _ j b₂ =>
        change (supPre H).lt (supPreMk H i (a₁, b₁)) (supPreMk H j (a₂, b₂))
        rcases hlt with hb | ⟨heq, ha⟩
        · rw [supPre_lt_iff] at hb; obtain ⟨b', ⟨e⟩⟩ := lt_mk_iff.mp hb
          have hmk : supPreMk B i b₁ = supPreMk B j b'.1 :=
            Quotient.sound (sound (e.trans (initSegInitSeg (B j) b₂ b')))
          have hpsi : ψ (a₁, supPreMk B i b₁) = supPreMk H j (a₁, b'.1) :=
            congrArg (fun q => ψ (a₁, q)) hmk
          change supPreMk H i (a₁, b₁) = supPreMk H j (a₁, b'.1) at hpsi
          rw [hpsi, supPre_lt_iff, mk_initSeg_lt_iff]; exact Or.inl b'.2
        · have hpsi : ψ (a₁, supPreMk B i b₁) = supPreMk H j (a₁, b₂) :=
            congrArg (fun q => ψ (a₁, q)) heq
          change supPreMk H i (a₁, b₁) = supPreMk H j (a₁, b₂) at hpsi
          rw [hpsi, supPre_lt_iff, mk_initSeg_lt_iff]; exact Or.inr ⟨rfl, ha⟩
  · rintro ⟨a, q⟩ z hz
    induction q using supPre_cases with
    | _ i b =>
      change (supPre H).lt z (supPreMk H i (a, b)) at hz
      obtain ⟨w, hw⟩ := supPreInitSeg_exists H i (a, b) ⟨z, hz⟩
      obtain ⟨⟨a', b'⟩, hab'⟩ := w; have hzeq : z = supPreMk H i (a', b') := hw
      rcases hab' with hb' | ⟨heq, ha'⟩
      · exact ⟨(a', supPreMk B i b'),
          Or.inl ((supPre_lt_iff B i b' i b).mpr ((mk_initSeg_lt_iff (B i) b' b).mpr hb')),
          hzeq.symm⟩
      · dsimp only at heq ha'; refine ⟨(a', supPreMk B i b), Or.inr ⟨rfl, ha'⟩, ?_⟩
        rw [hzeq, heq]; rfl

/-- Recursive equation for constructive ordinal multiplication:
`α * mk B = sup (fun b : B => α * mk (initSeg B b) + α)`. -/
theorem mul_eq_rec (α : ConstructiveOrd.{u}) (B : ConstructivePreOrdinal.{u}) :
    α * mk B = sup (fun b : B => α * mk (initSeg B b) + α) := by
  rw [eq_sup_initSeg_add_one B, mul_sup]; simp only [mul_add_one]

/-! ### Trichotomous Least Element Decomposition and Concrete Arithmetic -/

/-- Positive subtype `PosSubtype α` equipped with `posRel α` as a `ConstructivePreOrdinal.{u}`
whenever `α` has a trichotomous least element. -/
@[reducible]
def posSubtypePre (α : ConstructivePreOrdinal.{u}) (h : HasTrichotomousLeast α) :
    ConstructivePreOrdinal.{u} where
  carrier := PosSubtype α
  lt := posRel α
  trans hxy hyz := α.trans hxy hyz
  ext {x y} hxy := by
    obtain ⟨x₀, hx₀, htri⟩ := h
    obtain ⟨x₁, hx₁, hx₁x⟩ := (mem_posSubtype_iff α x.1).mp x.2
    obtain ⟨y₁, hy₁, hy₁y⟩ := (mem_posSubtype_iff α y.1).mp y.2
    have hx₀x : α.lt x₀ x.1 := (IsLeast.eq hx₀ hx₁) ▸ hx₁x
    have hx₀y : α.lt x₀ y.1 := (IsLeast.eq hx₀ hy₁) ▸ hy₁y
    refine Subtype.ext (α.ext fun z => ?_)
    rcases htri z with rfl | hz
    · exact ⟨fun _ => hx₀y, fun _ => hx₀x⟩
    · let z' : PosSubtype α := ⟨z, (mem_posSubtype_iff α z).mpr ⟨x₀, hx₀, hz⟩⟩
      exact (posRel_iff α z' x).symm.trans ((hxy z').trans (posRel_iff α z' y))
  wf := InvImage.wf Subtype.val α.wf

/-- Unfolding identity for `ConstructiveOrdinal.posSubtypePre`. -/
theorem posSubtypePre_def (α : ConstructivePreOrdinal.{u}) (h : HasTrichotomousLeast α) :
    (posSubtypePre α h).carrier = PosSubtype α := rfl

/-- Strict ordering in `posSubtypePre α h` reduces to `α.lt` on underlying elements. -/
theorem posSubtypePre_lt_iff (α : ConstructivePreOrdinal.{u})
    (h : HasTrichotomousLeast α) (x y : posSubtypePre α h) :
    (posSubtypePre α h).lt x y ↔ α.lt x.1 y.1 := Iff.rfl

/-- Witness realizing each element of `α` inside `addPre onePre.{u} (posSubtypePre α h)`
using the trichotomous least decomposition. -/
theorem relIsoOneAdd_exists (α : ConstructivePreOrdinal.{u})
    (h : HasTrichotomousLeast α) (x : α) :
    ∃ y : addPre onePre.{u} (posSubtypePre α h),
      (match y with | Sum.inl _ => Classical.choose h | Sum.inr z => z.1) = x := by
  rcases (Classical.choose_spec h).2 x with rfl | hlt
  · exact ⟨Sum.inl PUnit.unit, rfl⟩
  · exact ⟨Sum.inr ⟨x, (mem_posSubtype_iff α x).mpr
      ⟨Classical.choose h, (Classical.choose_spec h).1, hlt⟩⟩, rfl⟩

private theorem relIsoOneAdd_inj {α : ConstructivePreOrdinal.{u}}
    {h : HasTrichotomousLeast α} {y₁ y₂ : addPre onePre.{u} (posSubtypePre α h)}
    (heq : (match y₁ with | Sum.inl _ => Classical.choose h | Sum.inr z => z.1) =
      (match y₂ with | Sum.inl _ => Classical.choose h | Sum.inr z => z.1)) : y₁ = y₂ := by
  rcases y₁ with ⟨⟩ | x₁ <;> rcases y₂ with ⟨⟩ | x₂ <;> dsimp only at heq
  · rfl
  · obtain ⟨x', hx', hx'lt⟩ := (mem_posSubtype_iff α x₂.1).mp x₂.2
    exact False.elim (α.ne_of_lt ((IsLeast.eq (Classical.choose_spec h).1 hx') ▸ hx'lt) heq)
  · obtain ⟨x', hx', hx'lt⟩ := (mem_posSubtype_iff α x₁.1).mp x₁.2
    exact False.elim (α.ne_of_lt ((IsLeast.eq (Classical.choose_spec h).1 hx') ▸ hx'lt) heq.symm)
  · exact congrArg Sum.inr (Subtype.ext heq)

private theorem relIsoOneAdd_rel {α : ConstructivePreOrdinal.{u}}
    {h : HasTrichotomousLeast α} (y₁ y₂ : addPre onePre.{u} (posSubtypePre α h)) :
    (addPre onePre.{u} (posSubtypePre α h)).lt y₁ y₂ ↔
      α.lt (match y₁ with | Sum.inl _ => Classical.choose h | Sum.inr z => z.1)
        (match y₂ with | Sum.inl _ => Classical.choose h | Sum.inr z => z.1) := by
  rcases y₁ with ⟨⟩ | x₁ <;> rcases y₂ with ⟨⟩ | x₂ <;> dsimp only
  · exact (iff_false_intro (irrefl α (Classical.choose h))).symm
  · obtain ⟨x', hx', hx'lt⟩ := (mem_posSubtype_iff α x₂.1).mp x₂.2
    exact (iff_true_intro ((IsLeast.eq (Classical.choose_spec h).1 hx') ▸ hx'lt)).symm
  · exact (iff_false_intro ((Classical.choose_spec h).1 x₁.1)).symm
  · exact Iff.rfl

/-- Canonical relation isomorphism `α.lt ≃r (addPre onePre.{u} (posSubtypePre α h)).lt` for a
pre-ordinal `α` possessing a trichotomous least element. -/
noncomputable def relIsoOneAddPosSubtype (α : ConstructivePreOrdinal.{u})
    (h : HasTrichotomousLeast α) :
    α.lt ≃r (addPre onePre.{u} (posSubtypePre α h)).lt where
  toFun x := Classical.choose (relIsoOneAdd_exists α h x)
  invFun y := match y with
    | Sum.inl _ => Classical.choose h
    | Sum.inr x => x.1
  left_inv x := Classical.choose_spec (relIsoOneAdd_exists α h x)
  right_inv y := by exact relIsoOneAdd_inj (Classical.choose_spec (relIsoOneAdd_exists α h _))
  map_rel_iff' {a₁ a₂} := by
    change (addPre onePre.{u} (posSubtypePre α h)).lt
      (Classical.choose (relIsoOneAdd_exists α h a₁))
      (Classical.choose (relIsoOneAdd_exists α h a₂)) ↔ α.lt a₁ a₂
    rw [relIsoOneAdd_rel, Classical.choose_spec (relIsoOneAdd_exists α h a₁),
      Classical.choose_spec (relIsoOneAdd_exists α h a₂)]

/-- Unfolding identity for `ConstructiveOrdinal.relIsoOneAddPosSubtype`. -/
theorem relIsoOneAddPosSubtype_def (α : ConstructivePreOrdinal.{u})
    (h : HasTrichotomousLeast α) (x : posSubtypePre α h) :
    (relIsoOneAddPosSubtype α h).symm (Sum.inr x) = x.1 := rfl

/-- Inverse application of `relIsoOneAddPosSubtype` on `Sum.inr`. -/
@[simp] theorem relIsoOneAddPosSubtype_symm_inr (α : ConstructivePreOrdinal.{u})
    (h : HasTrichotomousLeast α) (x : posSubtypePre α h) :
    (relIsoOneAddPosSubtype α h).symm (Sum.inr x) = x.1 := rfl

/-- The image of `Sum.inl PUnit.unit` under `(relIsoOneAddPosSubtype α h).symm` is a least
element of `α`. -/
theorem relIsoOneAddPosSubtype_symm_inl_isLeast (α : ConstructivePreOrdinal.{u})
    (h : HasTrichotomousLeast α) :
    IsLeast α ((relIsoOneAddPosSubtype α h).symm (Sum.inl PUnit.unit)) :=
  (Classical.choose_spec h).1

/-- A constructive ordinal has a trichotomous least element if and only if it decomposes as
`1 + α'`. -/
theorem hasTrichotomousLeastOrd_iff_exists_one_add (α : ConstructiveOrd.{u}) :
    HasTrichotomousLeastOrd α ↔ ∃ α' : ConstructiveOrd.{u}, α = 1 + α' := by
  obtain ⟨A, rfl⟩ := rep_exists α; rw [hasTrichotomousLeastOrd_mk_iff]
  constructor
  · intro hA
    exact ⟨mk (posSubtypePre A hA),
      by rw [one_eq_mk, mk_add_mk]; exact sound (relIsoOneAddPosSubtype A hA)⟩
  · rintro ⟨α', hα'⟩
    obtain ⟨B, rfl⟩ := rep_exists α'; rw [one_eq_mk, mk_add_mk] at hα'
    have htri : HasTrichotomousLeast (addPre onePre.{u} B) := by
      refine ⟨Sum.inl PUnit.unit, ?_, ?_⟩
      · rintro (⟨⟩ | b) hlt <;> exact hlt
      · rintro (⟨⟩ | b); exacts [Or.inl rfl, Or.inr trivial]
    exact (hasTrichotomousLeast_respects (addPre onePre.{u} B) A (exact hα'.symm)).mp htri

/-- Uniqueness of the complement `α'` in `mk α = 1 + α'` as `mk (posSubtypePre α h)`. -/
theorem eq_posSubtype_of_one_add {α : ConstructivePreOrdinal.{u}} (h : HasTrichotomousLeast α)
    {α' : ConstructiveOrd.{u}} (heq : mk α = 1 + α') : α' = mk (posSubtypePre α h) := by
  have heq' : mk α = 1 + mk (posSubtypePre α h) := by
    rw [one_eq_mk, mk_add_mk]; exact sound (relIsoOneAddPosSubtype α h)
  exact add_left_cancel (heq.symm.trans heq')

private def finOrdMk (n : ℕ) (i : Fin n) : finOrdPre.{u} n := ULift.up i

private def finOrdAddOneIso (n : ℕ) :
    (addPre (finOrdPre.{u} n) onePre.{u}).lt ≃r (finOrdPre.{u} (n + 1)).lt where
  toFun x := match x with
    | Sum.inl i => finOrdMk (n + 1) i.down.castSucc
    | Sum.inr _ => finOrdMk (n + 1) (Fin.last n)
  invFun y := Fin.lastCases (Sum.inr PUnit.unit) (fun i => Sum.inl (finOrdMk n i)) y.down
  left_inv x := by
    rcases x with i | ⟨⟩ <;> dsimp only [finOrdMk]
    · rw [Fin.lastCases_castSucc]; rfl
    · rw [Fin.lastCases_last]
  right_inv y := by
    rcases y with ⟨y⟩; dsimp only [finOrdMk]
    refine Fin.lastCases (by rw [Fin.lastCases_last]) (fun i => by rw [Fin.lastCases_castSucc]) y
  map_rel_iff' {x₁ x₂} := by
    simp only [Equiv.coe_fn_mk]
    rcases x₁ with i₁ | ⟨⟩ <;> rcases x₂ with i₂ | ⟨⟩ <;> dsimp only [finOrdMk]
    · exact Fin.lt_def
    · exact iff_true_intro (Fin.castSucc_lt_last i₁.down)
    · exact iff_false_intro (fun h => Nat.lt_asymm h (Fin.castSucc_lt_last i₂.down))
    · exact iff_false_intro (Nat.lt_irrefl n)

/-- Finite ordinal successor identity `finOrd n + 1 = finOrd (n + 1)`. -/
@[simp] theorem finOrd_add_one (n : ℕ) : finOrd.{u} n + 1 = finOrd.{u} (n + 1) := by
  rw [finOrd_def, one_eq_mk, mk_add_mk, finOrd_def]; exact sound (finOrdAddOneIso n)

/-- Concrete identity `1 + 1 = two`. -/
theorem one_add_one_eq_two : (1 : ConstructiveOrd.{u}) + 1 = two.{u} := by
  conv_lhs => arg 1; rw [← finOrd_one]
  rw [finOrd_add_one, two_eq_finOrd]

/-- Concrete identity `two + 1 = three`. -/
theorem two_add_one_eq_three : two.{u} + 1 = three.{u} := by
  rw [two_eq_finOrd, finOrd_add_one, three_eq_finOrd]

private def finOrdInitSegIso (n : ℕ) (j : Fin n) :
    (initSeg (finOrdPre.{u} n) (ULift.up j)).lt ≃r (finOrdPre.{u} j.val).lt where
  toFun x := ULift.up ⟨x.1.down.val, x.2⟩
  invFun y := ⟨ULift.up ⟨y.down.val, Nat.lt_trans y.down.isLt j.isLt⟩, y.down.isLt⟩
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl
  map_rel_iff' := Iff.rfl

/-- Characterization of `omegaOrd` as the supremum of all finite ordinals `finOrd n`. -/
theorem omegaOrd_eq_sup_finOrd : omegaOrd.{u} = sup₀ finOrd.{u} := by
  refine le_antisymm ?_ (sup₀_le fun n => le_of_lt (finOrd_lt_omegaOrd n))
  let F : ULift.{u} ℕ → ConstructivePreOrdinal.{u} := fun n => finOrdPre.{u} n.down
  have hsup : sup₀ finOrd.{u} = mk (supPre F) := by
    rw [sup₀_def, ← sup_mk]; exact sup_congr fun _ => rfl
  rw [omegaOrd_def, hsup, le_mk_iff]
  let f : omegaOrdPre.{u} → supPre F := fun k =>
    supPreMk F (ULift.up (k.down + 1)) (finOrdMk (k.down + 1) ⟨k.down, Nat.lt_succ_self k.down⟩)
  have hinit : ∀ k : ℕ,
      mk (initSeg (F (ULift.up (k + 1))) (finOrdMk (k + 1) ⟨k, Nat.lt_succ_self k⟩)) =
      finOrd.{u} k := fun k => sound (finOrdInitSegIso.{u} (k + 1) ⟨k, Nat.lt_succ_self k⟩)
  refine ⟨⟨f, ?_, ?_⟩⟩
  · rintro ⟨k₁⟩ ⟨k₂⟩ hk
    change (supPre F).lt
      (supPreMk F (ULift.up (k₁ + 1)) (finOrdMk (k₁ + 1) ⟨k₁, Nat.lt_succ_self k₁⟩))
      (supPreMk F (ULift.up (k₂ + 1)) (finOrdMk (k₂ + 1) ⟨k₂, Nat.lt_succ_self k₂⟩))
    rw [supPre_lt_iff, hinit k₁, hinit k₂, finOrd_lt_finOrd_iff]; exact hk
  · rintro ⟨k⟩ z hz
    obtain ⟨u, hu⟩ := supPreInitSeg_exists F (ULift.up (k + 1))
      (finOrdMk (k + 1) ⟨k, Nat.lt_succ_self k⟩) ⟨z, hz⟩
    refine ⟨ULift.up u.1.down.val, u.2, ?_⟩
    have hzeq : z = supPreMk F (ULift.up (k + 1)) u.1 := hu
    change supPreMk F (ULift.up (u.1.down.val + 1))
      (finOrdMk (u.1.down.val + 1) ⟨u.1.down.val, Nat.lt_succ_self u.1.down.val⟩) = z
    rw [hzeq, supPreMk_eq_iff, hinit u.1.down.val]
    exact (sound (finOrdInitSegIso.{u} (k + 1) u.1.down)).symm

end ConstructiveOrdinal
