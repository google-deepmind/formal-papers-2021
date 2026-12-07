module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrej Bauer, "Instance reducibility and
   Weihrauch degrees", arXiv:2106.01734 (v5), https://arxiv.org/abs/2106.01734, DOI:
   https://doi.org/10.46298/lmcs-18(3:20)2022. Original paper copyright (c) 2022 Andrej Bauer,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (Section 5; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2106_01734.ProjectiveParam

/-!
# Truth-Value Embeddings, Excluded Middle, and `¬¬`-Dense Degrees

This file formalizes Sections 2.6–2.7 of Andrej Bauer, *Instance reducibility and Weihrauch
degrees* (`arXiv:2106.01734v5`): the monotone embedding `monoTruth` (`Set.Iic trueUnit ≃o Prop`),
the anti-monotone embedding `truthDeg` above `trueUnit` and its Drinker characterization, the
equivalence between `ExcludedMiddleProp` and collapse to `{⊥, trueUnit, ⊤}` (with Heyting frame
non-collapse benchmarks), and `¬¬`-dense degrees as `Set.Iic lem`. Every declaration holds under
standard Lean axioms; all core declarations use `[propext, Quot.sound]` only (without
`Classical.choice`), while `exists_ne_three_degrees_upperSet_fin3` inherits `Classical.choice`
from Mathlib's `Fin` partial order.

## Main declarations

* `truthExtent`, `InstancePred.truePred`, `InstancePred.trueUnit`, `InstanceDegree.trueUnit`,
  `InstancePred.monoTruth`, `InstanceDegree.monoTruth`,
  `InstanceDegree.principalIdealTrueUnitOrderIso`: Monotone embedding and `Iic` `OrderIso`.
* `InstancePred.truthDeg`, `InstanceDegree.truthDeg`, `InstanceDegree.trueUnit_le_truthDeg`,
  `InstanceDegree.truthDegOrderEmbedding`, `InstancePred.truthDeg_forall_equiv_iSupPred_iff`,
  `InstanceDegree.truthDeg_forall_eq_iSup_iff`: Anti-monotone embedding and Drinker criterion.
* `ExcludedMiddleProp`, `InstanceDegree.bot_lt_trueUnit`, `InstanceDegree.trueUnit_lt_top`,
  `InstanceDegree.excludedMiddle_iff_three_degrees`, `exists_ne_three_degrees_upperSet_fin3`,
  `exists_incomparable_upperSet_bool_prod`: Excluded-middle collapse cycle and Heyting benchmarks.
* `InstancePred.IsNotNotDense`, `InstanceDegree.IsNotNotDense`, `InstanceDegree.lem`,
  `InstanceDegree.dne`, `InstanceDegree.dne_eq_lem`, `InstanceDegree.isNotNotDense_iff_le_lem`,
  `InstanceDegree.degree_hierarchy_summary`: `¬¬`-dense degrees and global degree hierarchy.

## Source correspondence

* Section 2.6 (`reducibility.tex`, ``): Proposition 2.10
  (``: `truthExtent`, `InstancePred.truePred`, `InstancePred.trueUnit`,
  `InstanceDegree.trueUnit`, `InstancePred.monoTruth`, `InstanceDegree.monoTruth`,
  `InstanceDegree.principalIdealTrueUnitOrderIso`), Proposition 2.11
  (``: `InstancePred.truthDeg`, `InstanceDegree.truthDeg`,
  `InstanceDegree.trueUnit_le_truthDeg`, `InstanceDegree.truthDegOrderEmbedding`,
  `InstancePred.truthDeg_true_equiv`, `InstancePred.truthDeg_false_equiv`,
  `InstancePred.truthDeg_or_equiv`, `InstancePred.truthDeg_exists_equiv`), Proposition 2.12
  (``: `InstancePred.truthDeg_and_equiv_isup_iff`,
  `InstancePred.truthDeg_forall_equiv_iSupPred_iff`, `InstanceDegree.truthDeg_forall_eq_iSup_iff`).
* Section 2.7 (`reducibility.tex`, ``): Proposition 2.13
  (``: `ExcludedMiddleProp`,
  `InstanceDegree.three_degrees_of_excludedMiddle`, `InstanceDegree.le_total_of_three_degrees`,
  `InstanceDegree.comparable_trueUnit_of_le_total`,
  `InstanceDegree.excludedMiddle_of_comparable_trueUnit`,
  `exists_ne_three_degrees_upperSet_fin3`, `exists_incomparable_upperSet_bool_prod`),
  Definition 2.14 and Proposition 2.15 (``:
  `InstancePred.IsNotNotDense`, `InstanceDegree.IsNotNotDense`, `InstancePred.lemPred`,
  `InstancePred.dnePred`, `InstanceDegree.lem`, `InstanceDegree.dne`,
  `InstanceDegree.dne_eq_lem`, `InstanceDegree.isNotNotDense_iff_le_lem`), and Figure 1
  (``: `InstanceDegree.bot_lt_trueUnit`, `InstanceDegree.trueUnit_le_lem`,
  `InstanceDegree.lem_lt_top`, `InstanceDegree.monoTruth_le_trueUnit`,
  `InstanceDegree.trueUnit_le_truthDeg`, `InstanceDegree.degree_hierarchy_summary`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2106_01734

universe u v

/-! ### Monotone and anti-monotone embeddings of truth values -/

/-- The *extent* `‖p‖` (`{ x ∈ 1 | p }`) of a proposition `p : Prop`, lifted to `Type u`. -/
@[expose] def truthExtent (p : Prop) : Type u := ULift.{u} { _u : PUnit.{1} // p }
theorem truthExtent_def (p : Prop) : truthExtent.{u} p = ULift.{u} { _u : PUnit.{1} // p } := rfl

/-- The extent `truthExtent.{u} p` is nonempty if and only if `p` holds. -/
@[simp, grind =] theorem nonempty_truthExtent_iff {p : Prop} : Nonempty (truthExtent.{u} p) ↔ p :=
  ⟨fun ⟨⟨⟨_, hp⟩⟩⟩ ↦ hp, fun hp ↦ ⟨⟨⟨PUnit.unit, hp⟩⟩⟩⟩

namespace InstancePred

/-- The identically true predicate `⊤_A` on a carrier `A : Type u`. -/
@[expose] def truePred (A : Type u) : InstancePred.{u} := ⟨A, fun _ ↦ True⟩
theorem truePred_def (A : Type u) : truePred A = ⟨A, fun _ ↦ True⟩ := rfl
@[simp, grind =] theorem truePred_carrier (A : Type u) : (truePred A).carrier = A := rfl
@[simp, grind =] theorem truePred_apply (A : Type u) (x : A) : truePred A x = True := rfl

/-- The identically true predicate `⊤_1` on the singleton type `PUnit.{u + 1}`. -/
@[expose] def trueUnit : InstancePred.{u} := truePred PUnit.{u + 1}
theorem trueUnit_def : trueUnit.{u} = truePred PUnit.{u + 1} := rfl
@[simp, grind =] theorem trueUnit_carrier : trueUnit.{u}.carrier = PUnit.{u + 1} := rfl
@[simp, grind =] theorem trueUnit_apply (x : PUnit.{u + 1}) : trueUnit.{u} x = True := rfl

/-- A predicate `P` reduces to `trueUnit` iff `P` holds universally on `P.carrier`. -/
theorem le_trueUnit_iff {P : InstancePred.{u}} : P ≤ trueUnit ↔ ∀ x : P.carrier, P x :=
  ⟨fun h x ↦ let ⟨_, hy⟩ := h x; hy trivial, fun h x ↦ ⟨PUnit.unit, fun _ ↦ h x⟩⟩

/-- `trueUnit` reduces to `P` iff `P.carrier` is nonempty. -/
theorem trueUnit_le_iff {P : InstancePred.{u}} : trueUnit ≤ P ↔ Nonempty P.carrier :=
  ⟨fun h ↦ let ⟨y, _⟩ := h PUnit.unit; ⟨y⟩, fun ⟨y⟩ _ ↦ ⟨y, fun _ ↦ trivial⟩⟩

/-- Reduction between identically true predicates is equivalent to carrier inhabitation transfer. -/
theorem truePred_le_truePred_iff {A B : Type u} :
    truePred A ≤ truePred B ↔ (Nonempty A → Nonempty B) :=
  ⟨fun h ⟨a⟩ ↦ let ⟨b, _⟩ := h a; ⟨b⟩, fun h a ↦ let ⟨b⟩ := h ⟨a⟩; ⟨b, fun _ ↦ trivial⟩⟩

/-- Every predicate `P` below `trueUnit` is instance-equivalent to `truePred P.carrier`. -/
theorem equiv_truePred_of_le_trueUnit {P : InstancePred.{u}} (h : P ≤ trueUnit) :
    P.InstanceEquiv (truePred P.carrier) :=
  ⟨fun x ↦ ⟨x, fun _ ↦ le_trueUnit_iff.mp h x⟩, fun x ↦ ⟨x, fun _ ↦ trivial⟩⟩

/-- Monotone embedding `p ↦ ⊤_{‖p‖}` of propositions into `InstancePred.{u}` via `truthExtent`. -/
@[expose] def monoTruth (p : Prop) : InstancePred.{u} := truePred (truthExtent.{u} p)
theorem monoTruth_def (p : Prop) : monoTruth.{u} p = truePred (truthExtent.{u} p) := rfl
@[simp, grind =] theorem monoTruth_carrier (p : Prop) :
    (monoTruth.{u} p).carrier = truthExtent.{u} p := rfl
@[simp, grind =] theorem monoTruth_apply (p : Prop) (x : truthExtent.{u} p) :
    monoTruth.{u} p x = True := rfl

/-- Every `monoTruth p` lies below `trueUnit`. -/
theorem monoTruth_le_trueUnit (p : Prop) : monoTruth.{u} p ≤ trueUnit :=
  le_trueUnit_iff.mpr fun _ ↦ trivial

/-- `monoTruth` embeds `Prop` ordered by implication monotonically and reflectively. -/
theorem monoTruth_le_iff {p q : Prop} : monoTruth.{u} p ≤ monoTruth.{u} q ↔ (p → q) := by
  rw [monoTruth_def, monoTruth_def, truePred_le_truePred_iff,
    nonempty_truthExtent_iff, nonempty_truthExtent_iff]

/-- `monoTruth False` is instance-equivalent to `ibot`. -/
theorem monoTruth_false_equiv_ibot : (monoTruth.{u} False).InstanceEquiv ibot :=
  ⟨fun ⟨⟨_, h⟩⟩ ↦ False.elim h, ibot_le _⟩

/-- `monoTruth True` is instance-equivalent to `trueUnit`. -/
theorem monoTruth_true_equiv_trueUnit : (monoTruth.{u} True).InstanceEquiv trueUnit :=
  ⟨monoTruth_le_trueUnit True, fun _ ↦ ⟨⟨⟨PUnit.unit, trivial⟩⟩, fun _ ↦ trivial⟩⟩

/-- `monoTruth` preserves binary conjunction as `iinf`. -/
theorem monoTruth_and_equiv_iinf (p q : Prop) :
    (monoTruth.{u} (p ∧ q)).InstanceEquiv ((monoTruth p).iinf (monoTruth q)) :=
  ⟨fun ⟨⟨_, hp, hq⟩⟩ ↦ ⟨(⟨⟨PUnit.unit, hp⟩⟩, ⟨⟨PUnit.unit, hq⟩⟩), fun _ ↦ trivial⟩,
   fun ⟨⟨⟨_, hp⟩⟩, ⟨⟨_, hq⟩⟩⟩ ↦ ⟨⟨⟨PUnit.unit, hp, hq⟩⟩, fun _ ↦ Or.inl trivial⟩⟩

/-- `monoTruth` preserves binary disjunction as `isup`. -/
theorem monoTruth_or_equiv_isup (p q : Prop) :
    (monoTruth.{u} (p ∨ q)).InstanceEquiv ((monoTruth p).isup (monoTruth q)) :=
  ⟨fun ⟨⟨_, hpq⟩⟩ ↦ hpq.elim (fun hp ↦ ⟨Sum.inl ⟨⟨PUnit.unit, hp⟩⟩, fun _ ↦ trivial⟩)
      (fun hq ↦ ⟨Sum.inr ⟨⟨PUnit.unit, hq⟩⟩, fun _ ↦ trivial⟩),
   fun | Sum.inl ⟨⟨_, hp⟩⟩ => ⟨⟨⟨PUnit.unit, Or.inl hp⟩⟩, fun _ ↦ trivial⟩
       | Sum.inr ⟨⟨_, hq⟩⟩ => ⟨⟨⟨PUnit.unit, Or.inr hq⟩⟩, fun _ ↦ trivial⟩⟩

/-- `monoTruth` preserves existential quantification as `iSupPred`. -/
theorem monoTruth_exists_equiv_iSupPred {A : Type u} (φ : A → Prop) :
    (monoTruth.{u} (∃ x : A, φ x)).InstanceEquiv (iSupPred fun x ↦ monoTruth (φ x)) :=
  ⟨fun ⟨⟨_, x, hx⟩⟩ ↦ ⟨⟨x, ⟨⟨PUnit.unit, hx⟩⟩⟩, fun _ ↦ trivial⟩,
   fun ⟨x, ⟨⟨_, hx⟩⟩⟩ ↦ ⟨⟨⟨PUnit.unit, x, hx⟩⟩, fun _ ↦ trivial⟩⟩

/-- Unconditional reduction `monoTruth (∀ x, φ x) ≤ iInfBasePred (fun x ↦ monoTruth (φ x))`. -/
theorem monoTruth_forall_le_iInfBasePred {A : Type u} (φ : A → Prop) :
    monoTruth.{u} (∀ x : A, φ x) ≤ iInfBasePred (fun x ↦ monoTruth (φ x)) :=
  fun ⟨⟨_, h⟩⟩ ↦ ⟨fun x ↦ ⟨⟨PUnit.unit, h x⟩⟩, fun _ ↦ trivial⟩

/-- Over an inhabited carrier `A`, `monoTruth` maps universal quantification to `iInfBasePred`. -/
theorem monoTruth_forall_equiv_iInfBasePred {A : Type u} [hA : Nonempty A] (φ : A → Prop) :
    (monoTruth.{u} (∀ x : A, φ x)).InstanceEquiv (iInfBasePred fun x ↦ monoTruth (φ x)) :=
  ⟨monoTruth_forall_le_iInfBasePred φ,
   fun f ↦ let ⟨a₀⟩ := hA; ⟨⟨⟨PUnit.unit, fun x ↦ (f x).down.2⟩⟩, fun _ ↦ ⟨a₀, trivial⟩⟩⟩

end InstancePred

namespace InstanceDegree

/-- The instance degree of `InstancePred.trueUnit` (`⊤_1`). -/
@[expose] def trueUnit : InstanceDegree.{u} := mk InstancePred.trueUnit
theorem trueUnit_def : trueUnit.{u} = mk InstancePred.trueUnit := rfl
@[simp, grind =] theorem mk_trueUnit : mk InstancePred.trueUnit.{u} = trueUnit.{u} := rfl

/-- Degree-level monotone embedding `p ↦ mk (monoTruth p)` of truth values below `trueUnit`. -/
@[expose] def monoTruth (p : Prop) : InstanceDegree.{u} := mk (InstancePred.monoTruth.{u} p)
theorem monoTruth_def (p : Prop) : monoTruth.{u} p = mk (InstancePred.monoTruth.{u} p) := rfl
@[simp, grind =] theorem mk_monoTruth (p : Prop) :
    mk (InstancePred.monoTruth.{u} p) = monoTruth.{u} p := rfl

/-- Every `monoTruth p` lies in the principal ideal `Set.Iic trueUnit`. -/
theorem monoTruth_le_trueUnit (p : Prop) : monoTruth.{u} p ≤ trueUnit :=
  mk_le_mk.mpr (InstancePred.monoTruth_le_trueUnit p)

@[simp, grind =] theorem monoTruth_le_monoTruth_iff {p q : Prop} :
    monoTruth.{u} p ≤ monoTruth.{u} q ↔ (p → q) := InstancePred.monoTruth_le_iff

@[simp] theorem monoTruth_false : monoTruth.{u} False = ⊥ :=
  mk_eq_mk.mpr InstancePred.monoTruth_false_equiv_ibot
@[simp] theorem monoTruth_true : monoTruth.{u} True = trueUnit :=
  mk_eq_mk.mpr InstancePred.monoTruth_true_equiv_trueUnit
@[simp] theorem monoTruth_and (p q : Prop) :
    monoTruth.{u} (p ∧ q) = monoTruth p ⊓ monoTruth q :=
  mk_eq_mk.mpr (InstancePred.monoTruth_and_equiv_iinf p q)
@[simp] theorem monoTruth_or (p q : Prop) :
    monoTruth.{u} (p ∨ q) = monoTruth p ⊔ monoTruth q :=
  mk_eq_mk.mpr (InstancePred.monoTruth_or_equiv_isup p q)

@[simp] theorem monoTruth_exists {A : Type u} (φ : A → Prop) :
    monoTruth.{u} (∃ x : A, φ x) = ⨆ x : A, monoTruth (φ x) := by
  rw [monoTruth_def, funext monoTruth_def, ← mk_iSupPred, mk_eq_mk]
  exact InstancePred.monoTruth_exists_equiv_iSupPred φ

/-- Monotone order embedding of `Prop` (ordered by implication) into `InstanceDegree.{u}`. -/
def monoTruthOrderEmbedding : Prop ↪o InstanceDegree.{u} where
  toFun := monoTruth.{u}
  inj' _ _ h := propext ⟨monoTruth_le_monoTruth_iff.mp h.le, monoTruth_le_monoTruth_iff.mp h.ge⟩
  map_rel_iff' := monoTruth_le_monoTruth_iff

@[simp, grind =] theorem monoTruthOrderEmbedding_apply (p : Prop) :
    monoTruthOrderEmbedding.{u} p = monoTruth.{u} p := by rfl

/-- Constructive order isomorphism between `Set.Iic trueUnit` and `Prop` ordered by implication. -/
def principalIdealTrueUnitOrderIso : Set.Iic (trueUnit.{u}) ≃o Prop where
  toFun d := Quotient.lift (fun P : InstancePred.{u} ↦ Nonempty P.carrier)
    (fun (P Q : InstancePred.{u}) (h : P ≈ Q) ↦ propext
      ⟨fun ⟨x⟩ ↦ let ⟨y, _⟩ := h.1 x; ⟨y⟩, fun ⟨y⟩ ↦ let ⟨x, _⟩ := h.2 y; ⟨x⟩⟩) d.1
  invFun p := ⟨monoTruth.{u} p, Set.mem_Iic.mpr (monoTruth_le_trueUnit p)⟩
  left_inv := fun ⟨d, hd⟩ ↦ by
    induction d using InstanceDegree.ind with
    | _ P =>
      apply Subtype.ext; dsimp only; rw [monoTruth_def, mk_eq_mk]
      have hP := InstancePred.le_trueUnit_iff.mp (mk_le_mk.mp (Set.mem_Iic.mp hd))
      exact ⟨fun ⟨⟨_, ⟨x⟩⟩⟩ ↦ ⟨x, fun _ ↦ trivial⟩, fun x ↦ ⟨⟨⟨PUnit.unit, ⟨x⟩⟩⟩, fun _ ↦ hP x⟩⟩
  right_inv _ := propext nonempty_truthExtent_iff
  map_rel_iff' := @fun ⟨a, ha⟩ ⟨b, _⟩ ↦ by
    induction a using InstanceDegree.ind with
    | _ P =>
      induction b using InstanceDegree.ind with
      | _ Q =>
        change (Nonempty P.carrier → Nonempty Q.carrier) ↔ mk P ≤ mk Q; rw [mk_le_mk]
        have hP := InstancePred.le_trueUnit_iff.mp (mk_le_mk.mp (Set.mem_Iic.mp ha))
        exact ⟨fun h x ↦ let ⟨y⟩ := h ⟨x⟩; ⟨y, fun _ ↦ hP x⟩,
          fun hPQ ⟨x⟩ ↦ let ⟨y, _⟩ := hPQ x; ⟨y⟩⟩

@[simp, grind =] theorem principalIdealTrueUnitOrderIso_apply_mk (P : InstancePred.{u})
    (hP : mk P ≤ trueUnit.{u}) :
    principalIdealTrueUnitOrderIso ⟨mk P, hP⟩ = Nonempty P.carrier := by rfl
@[simp, grind =] theorem principalIdealTrueUnitOrderIso_symm_apply (p : Prop) :
    (principalIdealTrueUnitOrderIso.{u}.symm p).1 = monoTruth.{u} p := by rfl

end InstanceDegree

namespace InstancePred

/-- Anti-monotone truth-value embedding `p ↦ p^⋆` on `PUnit.{u + 1}`. -/
@[expose] def truthDeg (p : Prop) : InstancePred.{u} := ⟨PUnit.{u + 1}, fun _ ↦ p⟩
theorem truthDeg_def (p : Prop) : truthDeg.{u} p = ⟨PUnit.{u + 1}, fun _ ↦ p⟩ := rfl
@[simp, grind =] theorem truthDeg_carrier (p : Prop) :
    (truthDeg.{u} p).carrier = PUnit.{u + 1} := rfl
@[simp, grind =] theorem truthDeg_apply (p : Prop) (x : PUnit.{u + 1}) :
    truthDeg.{u} p x = p := rfl

/-- `trueUnit` lies below `truthDeg p` for every proposition `p : Prop`. -/
theorem trueUnit_le_truthDeg (p : Prop) : trueUnit.{u} ≤ truthDeg.{u} p :=
  fun _ ↦ ⟨PUnit.unit, fun _ ↦ trivial⟩

/-- `truthDeg` reverses implication: `truthDeg p ≤ truthDeg q ↔ (q → p)`. -/
theorem truthDeg_le_truthDeg_iff {p q : Prop} : truthDeg.{u} p ≤ truthDeg.{u} q ↔ (q → p) :=
  ⟨fun h hq ↦ let ⟨_, hy⟩ := h PUnit.unit; hy hq, fun h _ ↦ ⟨PUnit.unit, h⟩⟩

/-- `True^⋆` is instance-equivalent to `trueUnit` (`⊤_1`). -/
theorem truthDeg_true_equiv : (truthDeg.{u} True).InstanceEquiv trueUnit := .refl _

/-- `False^⋆` is instance-equivalent to `itop`. -/
theorem truthDeg_false_equiv : (truthDeg.{u} False).InstanceEquiv itop := .refl _

/-- `(p ∨ q)^⋆` is instance-equivalent to `(p^⋆).iinf (q^⋆)`. -/
theorem truthDeg_or_equiv (p q : Prop) :
    (truthDeg.{u} (p ∨ q)).InstanceEquiv ((truthDeg p).iinf (truthDeg q)) :=
  ⟨fun _ ↦ ⟨(PUnit.unit, PUnit.unit), _root_.id⟩, fun _ ↦ ⟨PUnit.unit, _root_.id⟩⟩

/-- `(∃ x : A, φ x)^⋆` is instance-equivalent to `iInfPred (fun x ↦ (φ x)^⋆)`. -/
theorem truthDeg_exists_equiv {A : Type u} (φ : A → Prop) :
    (truthDeg.{u} (∃ x : A, φ x)).InstanceEquiv (iInfPred fun x ↦ truthDeg (φ x)) := by
  refine ⟨?_, ?_⟩ <;> rw [le_iff]
  · refine fun _ ↦ ⟨fun _ ↦ ⟨{PUnit.unit}, ⟨PUnit.unit, rfl⟩⟩, fun h ↦ ?_⟩
    obtain ⟨x, _, _, hx⟩ := (iInfPred_apply _ _).mp h; exact ⟨x, hx⟩
  · refine fun R ↦ ⟨PUnit.unit, fun ⟨x, hx⟩ ↦ ?_⟩
    obtain ⟨u, hu⟩ := (R x).2; exact (iInfPred_apply _ R).mpr ⟨x, u, hu, hx⟩

/-- Unconditional one-way reduction `(p^⋆).isup (q^⋆) ≤ (p ∧ q)^⋆`. -/
theorem isup_truthDeg_le_truthDeg_and (p q : Prop) :
    (truthDeg.{u} p).isup (truthDeg q) ≤ truthDeg (p ∧ q)
  | Sum.inl _ => ⟨PUnit.unit, And.left⟩
  | Sum.inr _ => ⟨PUnit.unit, And.right⟩

/-- Characterization of `(p ∧ q)^⋆ ≤ (p^⋆).isup (q^⋆)` via `(p → q) ∨ (q → p)`. -/
theorem truthDeg_and_le_isup_iff {p q : Prop} :
    truthDeg.{u} (p ∧ q) ≤ (truthDeg p).isup (truthDeg q) ↔ (p → q) ∨ (q → p) := by
  rw [le_iff]; refine ⟨fun h ↦ ?_, ?_⟩
  · obtain ⟨_ | _, hu⟩ := h PUnit.unit
    · exact Or.inl fun hp ↦ (hu hp).2
    · exact Or.inr fun hq ↦ (hu hq).1
  · rintro (hpq | hqp) _
    · exact ⟨Sum.inl PUnit.unit, fun hp ↦ ⟨hp, hpq hp⟩⟩
    · exact ⟨Sum.inr PUnit.unit, fun hq ↦ ⟨hqp hq, hq⟩⟩

/-- `(p ∧ q)^⋆` is instance-equivalent to `(p^⋆).isup (q^⋆)` iff `(p → q) ∨ (q → p)`. -/
theorem truthDeg_and_equiv_isup_iff {p q : Prop} :
    (truthDeg.{u} (p ∧ q)).InstanceEquiv ((truthDeg p).isup (truthDeg q)) ↔
      (p → q) ∨ (q → p) :=
  ⟨fun h ↦ truthDeg_and_le_isup_iff.mp h.1,
   fun h ↦ ⟨truthDeg_and_le_isup_iff.mpr h, isup_truthDeg_le_truthDeg_and p q⟩⟩

/-- Unconditional one-way reduction `iSupPred (fun x ↦ (φ x)^⋆) ≤ (∀ x, φ x)^⋆`. -/
theorem iSupPred_truthDeg_le_truthDeg_forall {A : Type u} (φ : A → Prop) :
    iSupPred (fun x : A ↦ truthDeg.{u} (φ x)) ≤ truthDeg (∀ x : A, φ x) :=
  fun ⟨x, _⟩ ↦ ⟨PUnit.unit, fun h ↦ h x⟩

/-- Drinker-paradox characterization of `(∀ x : A, φ x)^⋆ ≤ iSupPred (fun x ↦ (φ x)^⋆)`. -/
theorem truthDeg_forall_le_iSupPred_iff {A : Type u} {φ : A → Prop} :
    truthDeg.{u} (∀ x : A, φ x) ≤ iSupPred (fun x : A ↦ truthDeg (φ x)) ↔
      ∃ x : A, φ x → ∀ y : A, φ y :=
  ⟨fun h ↦ let ⟨⟨x, _⟩, hx⟩ := le_iff.mp h PUnit.unit; ⟨x, hx⟩,
   fun ⟨x, hx⟩ _ ↦ ⟨⟨x, PUnit.unit⟩, hx⟩⟩

/-- Drinker-paradox characterization: `(∀ x : A, φ x)^⋆` is instance-equivalent to
`iSupPred (fun x ↦ (φ x)^⋆)` if and only if `∃ x : A, φ x → ∀ y : A, φ y`. -/
theorem truthDeg_forall_equiv_iSupPred_iff {A : Type u} {φ : A → Prop} :
    (truthDeg.{u} (∀ x : A, φ x)).InstanceEquiv (iSupPred fun x : A ↦ truthDeg (φ x)) ↔
      ∃ x : A, φ x → ∀ y : A, φ y :=
  ⟨fun h ↦ truthDeg_forall_le_iSupPred_iff.mp h.1,
   fun h ↦ ⟨truthDeg_forall_le_iSupPred_iff.mpr h, iSupPred_truthDeg_le_truthDeg_forall φ⟩⟩

end InstancePred

namespace InstanceDegree

/-- Degree-level anti-monotone truth-value embedding `p ↦ mk (p^⋆)`. -/
@[expose] def truthDeg (p : Prop) : InstanceDegree.{u} := mk (InstancePred.truthDeg.{u} p)
theorem truthDeg_def (p : Prop) : truthDeg.{u} p = mk (InstancePred.truthDeg.{u} p) := rfl
@[simp, grind =] theorem mk_truthDeg (p : Prop) :
    mk (InstancePred.truthDeg.{u} p) = truthDeg.{u} p := rfl

/-- Every `truthDeg p` lies above `trueUnit` (`trueUnit ≤ truthDeg p` for all `p : Prop`). -/
theorem trueUnit_le_truthDeg (p : Prop) : trueUnit.{u} ≤ truthDeg.{u} p :=
  mk_le_mk.mpr (InstancePred.trueUnit_le_truthDeg p)

@[simp, grind =] theorem truthDeg_le_truthDeg_iff {p q : Prop} :
    truthDeg.{u} p ≤ truthDeg.{u} q ↔ (q → p) := InstancePred.truthDeg_le_truthDeg_iff
@[simp, grind =] theorem truthDeg_true : truthDeg.{u} True = trueUnit.{u} := rfl
@[simp, grind =] theorem truthDeg_false : truthDeg.{u} False = (⊤ : InstanceDegree.{u}) := rfl

@[simp] theorem truthDeg_or (p q : Prop) :
    truthDeg.{u} (p ∨ q) = truthDeg p ⊓ truthDeg q :=
  mk_eq_mk.mpr (InstancePred.truthDeg_or_equiv p q)

@[simp] theorem truthDeg_exists {A : Type u} (φ : A → Prop) :
    truthDeg.{u} (∃ x : A, φ x) = ⨅ x : A, truthDeg (φ x) := by
  rw [truthDeg_def, funext truthDeg_def, ← mk_iInfPred, mk_eq_mk]
  exact InstancePred.truthDeg_exists_equiv φ

/-- Anti-monotone order embedding of `Propᵒᵈ` into `InstanceDegree.{u}` via `truthDeg`. -/
def truthDegOrderEmbedding : Propᵒᵈ ↪o InstanceDegree.{u} where
  toFun p := truthDeg.{u} (OrderDual.ofDual p)
  inj' _ _ h := congrArg OrderDual.toDual <| propext
    ⟨truthDeg_le_truthDeg_iff.mp h.ge, truthDeg_le_truthDeg_iff.mp h.le⟩
  map_rel_iff' := truthDeg_le_truthDeg_iff

@[simp, grind =] theorem truthDegOrderEmbedding_apply (p : Propᵒᵈ) :
    truthDegOrderEmbedding.{u} p = truthDeg.{u} (OrderDual.ofDual p) := by rfl

/-- Binary Drinker characterization: `truthDeg (p ∧ q) = truthDeg p ⊔ truthDeg q` iff
`(p → q) ∨ (q → p)`. -/
theorem truthDeg_and_eq_sup_iff {p q : Prop} :
    truthDeg.{u} (p ∧ q) = truthDeg p ⊔ truthDeg q ↔ (p → q) ∨ (q → p) := by
  rw [truthDeg_def, truthDeg_def, truthDeg_def, ← mk_isup, mk_eq_mk]
  exact InstancePred.truthDeg_and_equiv_isup_iff

/-- Drinker characterization: `truthDeg (∀ x : A, φ x) = ⨆ x : A, truthDeg (φ x)` iff
`∃ x : A, φ x → ∀ y : A, φ y`. -/
theorem truthDeg_forall_eq_iSup_iff {A : Type u} {φ : A → Prop} :
    (truthDeg.{u} (∀ x : A, φ x) = ⨆ x : A, truthDeg (φ x)) ↔
      ∃ x : A, φ x → ∀ y : A, φ y := by
  rw [truthDeg_def, funext truthDeg_def, ← mk_iSupPred, mk_eq_mk]
  exact InstancePred.truthDeg_forall_equiv_iSupPred_iff

end InstanceDegree

/-! ### Excluded middle and `¬¬`-dense degrees -/

/-- The law of excluded middle stated as an explicit proposition `∀ p : Prop, p ∨ ¬ p`. -/
@[expose] def ExcludedMiddleProp : Prop := ∀ p : Prop, p ∨ ¬ p
theorem excludedMiddleProp_def : ExcludedMiddleProp ↔ ∀ p : Prop, p ∨ ¬ p := Iff.rfl
@[simp, grind =] theorem excludedMiddleProp_iff : ExcludedMiddleProp ↔ ∀ p : Prop, p ∨ ¬ p :=
  Iff.rfl

/-- Constructive derivation of the Drinker formula on an inhabited type `A` from
`ExcludedMiddleProp` without `Classical.choice`. -/
theorem exists_drinker_of_excludedMiddle {A : Type u} [hA : Nonempty A]
    (hEM : ExcludedMiddleProp) (φ : A → Prop) : ∃ x : A, φ x → ∀ y : A, φ y := by
  rcases hEM (∃ x : A, ¬ φ x) with ⟨x, hx⟩ | hnex
  · exact ⟨x, fun hφx ↦ False.elim (hx hφx)⟩
  · rcases hA with ⟨a₀⟩
    exact ⟨a₀, fun _ y ↦ (hEM (φ y)).elim _root_.id fun hny ↦ False.elim (hnex ⟨y, hny⟩)⟩

/-- Under `ExcludedMiddleProp` and `[Nonempty A]`, `InstanceDegree.truthDeg` turns universal
quantification over `A` into `⨆ x : A, truthDeg (φ x)`. -/
theorem InstanceDegree.truthDeg_forall_eq_iSup_of_excludedMiddle {A : Type u} [Nonempty A]
    (hEM : ExcludedMiddleProp) (φ : A → Prop) :
    InstanceDegree.truthDeg.{u} (∀ x : A, φ x) = ⨆ x : A, InstanceDegree.truthDeg (φ x) :=
  InstanceDegree.truthDeg_forall_eq_iSup_iff.mpr (exists_drinker_of_excludedMiddle hEM φ)

namespace InstancePred

/-- Strict separation `ibot < trueUnit` in `InstancePred.{u}` without any choice principle. -/
theorem ibot_lt_trueUnit : ibot.{u} < trueUnit.{u} :=
  lt_iff_le_not_ge.mpr ⟨ibot_le trueUnit, fun h ↦ let ⟨x, _⟩ := h PUnit.unit; PEmpty.elim x⟩

/-- Strict separation `trueUnit < itop` in `InstancePred.{u}` without any choice principle. -/
theorem trueUnit_lt_itop : trueUnit.{u} < itop.{u} :=
  lt_iff_le_not_ge.mpr ⟨le_itop trueUnit, fun h ↦ let ⟨_, hx⟩ := h PUnit.unit; hx trivial⟩

/-- Under `ExcludedMiddleProp`, every bundled predicate is instance-equivalent to `ibot`,
`trueUnit`, or `itop`. -/
theorem equiv_ibot_or_trueUnit_or_itop_of_excludedMiddle (hEM : ExcludedMiddleProp)
    (P : InstancePred.{u}) :
    P.InstanceEquiv ibot ∨ P.InstanceEquiv trueUnit ∨ P.InstanceEquiv itop := by
  rcases hEM (Nonempty P.carrier) with hne | hempty
  · rcases hEM (∃ x : P.carrier, ¬ P x) with hex | hnex
    · exact Or.inr (Or.inr (equiv_itop_iff_exists_not.mpr hex))
    · refine Or.inr (Or.inl ⟨le_trueUnit_iff.mpr fun x ↦ ?_, trueUnit_le_iff.mpr hne⟩)
      exact (hEM (P x)).elim _root_.id fun hnPx ↦ False.elim (hnex ⟨x, hnPx⟩)
  · exact Or.inl ⟨fun x ↦ False.elim (hempty ⟨x⟩), ibot_le P⟩

/-- If every predicate is equivalent to `ibot`, `trueUnit`, or `itop`, then `(≤)` is total. -/
theorem le_total_of_three_degrees
    (h : ∀ P : InstancePred.{u},
      P.InstanceEquiv ibot ∨ P.InstanceEquiv trueUnit ∨ P.InstanceEquiv itop)
    (P Q : InstancePred.{u}) : P ≤ Q ∨ Q ≤ P := by
  rcases h P with hP | hP | hP
  · exact Or.inl (hP.1.trans (ibot_le Q))
  · rcases h Q with hQ | hQ | hQ
    · exact Or.inr (hQ.1.trans (ibot_le P))
    · exact Or.inl (hP.1.trans hQ.2)
    · exact Or.inl ((le_itop P).trans hQ.2)
  · exact Or.inr ((le_itop Q).trans hP.2)

/-- Totality of instance reducibility implies every predicate is comparable with `trueUnit`. -/
theorem comparable_trueUnit_of_le_total
    (h : ∀ P Q : InstancePred.{u}, P ≤ Q ∨ Q ≤ P) (P : InstancePred.{u}) :
    P ≤ trueUnit ∨ trueUnit ≤ P := h P trueUnit

/-- Comparability of all predicates with `trueUnit` implies `ExcludedMiddleProp`. -/
theorem excludedMiddle_of_comparable_trueUnit
    (h : ∀ P : InstancePred.{u}, P ≤ trueUnit ∨ trueUnit ≤ P) : ExcludedMiddleProp := fun p ↦
  (h ⟨truthExtent.{u} p, fun _ ↦ False⟩).elim
    (fun hle ↦ Or.inr fun hp ↦ (le_trueUnit_iff.mp hle) ⟨⟨PUnit.unit, hp⟩⟩)
    (fun hge ↦ Or.inl (nonempty_truthExtent_iff.mp (trueUnit_le_iff.mp hge)))

/-- Equivalence between `ExcludedMiddleProp` and collapse to `{ibot, trueUnit, itop}`. -/
theorem excludedMiddle_iff_three_degrees :
    ExcludedMiddleProp ↔ ∀ P : InstancePred.{u},
      P.InstanceEquiv ibot ∨ P.InstanceEquiv trueUnit ∨ P.InstanceEquiv itop :=
  ⟨equiv_ibot_or_trueUnit_or_itop_of_excludedMiddle, fun h ↦
    excludedMiddle_of_comparable_trueUnit
      (comparable_trueUnit_of_le_total (le_total_of_three_degrees h))⟩

/-- Equivalence between `ExcludedMiddleProp` and totality of `(≤)` on `InstancePred.{u}`. -/
theorem excludedMiddle_iff_le_total :
    ExcludedMiddleProp ↔ ∀ P Q : InstancePred.{u}, P ≤ Q ∨ Q ≤ P :=
  ⟨fun hEM ↦ le_total_of_three_degrees (equiv_ibot_or_trueUnit_or_itop_of_excludedMiddle hEM),
   fun h ↦ excludedMiddle_of_comparable_trueUnit (comparable_trueUnit_of_le_total h)⟩

/-- Equivalence between `ExcludedMiddleProp` and comparability with `trueUnit`. -/
theorem excludedMiddle_iff_comparable_trueUnit :
    ExcludedMiddleProp ↔ ∀ P : InstancePred.{u}, P ≤ trueUnit ∨ trueUnit ≤ P :=
  ⟨fun hEM ↦ comparable_trueUnit_of_le_total
      (le_total_of_three_degrees (equiv_ibot_or_trueUnit_or_itop_of_excludedMiddle hEM)),
   excludedMiddle_of_comparable_trueUnit⟩

end InstancePred

namespace InstanceDegree

/-- Constructive strict inequality `(⊥ : InstanceDegree.{u}) < trueUnit`. -/
theorem bot_lt_trueUnit : (⊥ : InstanceDegree.{u}) < trueUnit.{u} :=
  lt_iff_le_not_ge.mpr ⟨bot_le, fun h ↦ InstancePred.ibot_lt_trueUnit.not_ge (mk_le_mk.mp h)⟩

/-- Constructive strict inequality `trueUnit < (⊤ : InstanceDegree.{u})`. -/
theorem trueUnit_lt_top : trueUnit.{u} < (⊤ : InstanceDegree.{u}) :=
  lt_iff_le_not_ge.mpr ⟨le_top, fun h ↦ InstancePred.trueUnit_lt_itop.not_ge (mk_le_mk.mp h)⟩

/-- Distinctness `(⊥ : InstanceDegree.{u}) ≠ trueUnit`. -/
theorem bot_ne_trueUnit : (⊥ : InstanceDegree.{u}) ≠ trueUnit.{u} := bot_lt_trueUnit.ne

/-- Distinctness `trueUnit ≠ (⊤ : InstanceDegree.{u})`. -/
theorem trueUnit_ne_top : trueUnit.{u} ≠ (⊤ : InstanceDegree.{u}) := trueUnit_lt_top.ne

/-- Under `ExcludedMiddleProp`, every instance degree equals `⊥`, `trueUnit`, or `⊤`. -/
theorem three_degrees_of_excludedMiddle (hEM : ExcludedMiddleProp) (d : InstanceDegree.{u}) :
    d = ⊥ ∨ d = trueUnit ∨ d = ⊤ := by
  induction d using InstanceDegree.ind with
  | _ P =>
    rcases InstancePred.equiv_ibot_or_trueUnit_or_itop_of_excludedMiddle hEM P with h | h | h
    · exact Or.inl (mk_eq_mk.mpr h)
    · exact Or.inr (Or.inl (mk_eq_mk.mpr h))
    · exact Or.inr (Or.inr (mk_eq_mk.mpr h))

/-- If every instance degree equals `⊥`, `trueUnit`, or `⊤`, then `(≤)` is a total order. -/
theorem le_total_of_three_degrees
    (h : ∀ d : InstanceDegree.{u}, d = ⊥ ∨ d = trueUnit ∨ d = ⊤)
    (d₁ d₂ : InstanceDegree.{u}) : d₁ ≤ d₂ ∨ d₂ ≤ d₁ := by
  rcases h d₁ with rfl | rfl | rfl
  · exact Or.inl bot_le
  · rcases h d₂ with rfl | rfl | rfl
    · exact Or.inr bot_le
    · exact Or.inl le_rfl
    · exact Or.inl le_top
  · exact Or.inr le_top

/-- Totality of `(≤)` on `InstanceDegree.{u}` implies every degree is comparable with `trueUnit`. -/
theorem comparable_trueUnit_of_le_total
    (h : ∀ d₁ d₂ : InstanceDegree.{u}, d₁ ≤ d₂ ∨ d₂ ≤ d₁) (d : InstanceDegree.{u}) :
    d ≤ trueUnit ∨ trueUnit ≤ d := h d trueUnit

/-- If every instance degree is below or above `trueUnit`, then `ExcludedMiddleProp` holds. -/
theorem excludedMiddle_of_comparable_trueUnit
    (h : ∀ d : InstanceDegree.{u}, d ≤ trueUnit ∨ trueUnit ≤ d) : ExcludedMiddleProp :=
  InstancePred.excludedMiddle_of_comparable_trueUnit fun P ↦
    (h (mk P)).elim (Or.inl ∘ mk_le_mk.mp) (Or.inr ∘ mk_le_mk.mp)

/-- Equivalence between `ExcludedMiddleProp` and collapse of `InstanceDegree.{u}` to
`{⊥, trueUnit, ⊤}`. -/
theorem excludedMiddle_iff_three_degrees :
    ExcludedMiddleProp ↔ ∀ d : InstanceDegree.{u}, d = ⊥ ∨ d = trueUnit ∨ d = ⊤ :=
  ⟨three_degrees_of_excludedMiddle, fun h ↦
    excludedMiddle_of_comparable_trueUnit
      (comparable_trueUnit_of_le_total (le_total_of_three_degrees h))⟩

/-- Equivalence between `ExcludedMiddleProp` and totality of `(≤)` on `InstanceDegree.{u}`. -/
theorem excludedMiddle_iff_le_total :
    ExcludedMiddleProp ↔ ∀ d₁ d₂ : InstanceDegree.{u}, d₁ ≤ d₂ ∨ d₂ ≤ d₁ :=
  ⟨fun hEM ↦ le_total_of_three_degrees (three_degrees_of_excludedMiddle hEM),
   fun h ↦ excludedMiddle_of_comparable_trueUnit (comparable_trueUnit_of_le_total h)⟩

/-- Equivalence between `ExcludedMiddleProp` and comparability of all degrees with `trueUnit`. -/
theorem excludedMiddle_iff_comparable_trueUnit :
    ExcludedMiddleProp ↔ ∀ d : InstanceDegree.{u}, d ≤ trueUnit ∨ trueUnit ≤ d :=
  ⟨fun hEM ↦ comparable_trueUnit_of_le_total
      (le_total_of_three_degrees (three_degrees_of_excludedMiddle hEM)),
   excludedMiddle_of_comparable_trueUnit⟩

end InstanceDegree

/-- File-local choice-free `BoundedOrder (UpperSet α)` instance. -/
local instance (priority := high) instBoundedOrderUpperSetConstructive
    {α : Type u} [LE α] : BoundedOrder (UpperSet α) where
  top := ⟨∅, fun _ _ _ h ↦ h⟩
  le_top _ _ h := False.elim h
  bot := ⟨Set.univ, fun _ _ _ _ ↦ trivial⟩
  bot_le _ _ _ := trivial

/-- Concrete Heyting-frame non-collapse benchmark on `Fin 3`: `(UpperSet (Fin 3))ᵒᵈ` admits
`OrderDual.toDual (Ici 1)` distinct from `⊥`, `OrderDual.toDual (Ici 2)`, and `⊤`. -/
theorem exists_ne_three_degrees_upperSet_fin3 :
    ∃ U : (UpperSet (Fin 3))ᵒᵈ,
      U ≠ ⊥ ∧ U ≠ OrderDual.toDual (UpperSet.Ici (2 : Fin 3)) ∧ U ≠ ⊤ := by
  refine ⟨OrderDual.toDual (UpperSet.Ici (1 : Fin 3)), fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · have h' : UpperSet.Ici (1 : Fin 3) = ⊤ := congrArg OrderDual.ofDual h
    exact (h' ▸ UpperSet.mem_Ici_iff.mpr le_rfl : (1 : Fin 3) ∈ (⊤ : UpperSet (Fin 3)))
  · have h' : UpperSet.Ici (1 : Fin 3) = UpperSet.Ici (2 : Fin 3) := congrArg OrderDual.ofDual h
    have hle : (2 : Fin 3) ≤ 1 := UpperSet.mem_Ici_iff.mp (h' ▸ UpperSet.mem_Ici_iff.mpr le_rfl)
    omega
  · have h' : UpperSet.Ici (1 : Fin 3) = ⊥ := congrArg OrderDual.ofDual h
    have hmem : (0 : Fin 3) ∈ UpperSet.Ici (1 : Fin 3) :=
      h'.symm ▸ (trivial : (0 : Fin 3) ∈ (⊥ : UpperSet (Fin 3)))
    have hle : (1 : Fin 3) ≤ 0 := UpperSet.mem_Ici_iff.mp hmem
    omega

/-- Concrete non-totality benchmark for `(UpperSet L)ᵒᵈ` on `Bool × Bool`. -/
theorem exists_incomparable_upperSet_bool_prod :
    ∃ U V : (UpperSet (Bool × Bool))ᵒᵈ, ¬ (U ≤ V) ∧ ¬ (V ≤ U) := by
  refine ⟨OrderDual.toDual (UpperSet.Ici (true, false)),
    OrderDual.toDual (UpperSet.Ici (false, true)), fun h ↦ ?_, fun h ↦ ?_⟩
  · have hle : true ≤ false := (UpperSet.mem_Ici_iff.mp (h (UpperSet.mem_Ici_iff.mpr le_rfl))).2
    exact Bool.false_ne_true (le_antisymm (Bool.false_le true) hle)
  · have hle : true ≤ false := (UpperSet.mem_Ici_iff.mp (h (UpperSet.mem_Ici_iff.mpr le_rfl))).1
    exact Bool.false_ne_true (le_antisymm (Bool.false_le true) hle)

/-! ### `¬¬`-dense predicates, excluded middle degree, and double-negation elimination -/

namespace InstancePred

/-- A bundled predicate `P` is *`¬¬`-dense* when `∀ x : P.carrier, ¬¬ P x` (no counterexample). -/
@[expose] def IsNotNotDense (P : InstancePred.{u}) : Prop := ∀ x : P.carrier, ¬¬ P x
theorem isNotNotDense_def (P : InstancePred.{u}) :
    P.IsNotNotDense ↔ ∀ x : P.carrier, ¬¬ P x := Iff.rfl
@[simp, grind =] theorem isNotNotDense_iff {P : InstancePred.{u}} :
    P.IsNotNotDense ↔ ∀ x : P.carrier, ¬¬ P x := Iff.rfl

/-- `P` is `¬¬`-dense iff it admits no counterexample `∃ x : P.carrier, ¬ P x`. -/
theorem isNotNotDense_iff_not_exists_not {P : InstancePred.{u}} :
    P.IsNotNotDense ↔ ¬ ∃ x : P.carrier, ¬ P x :=
  ⟨fun h ⟨x, hx⟩ ↦ h x hx, fun h x hx ↦ h ⟨x, hx⟩⟩

/-- `P` is `¬¬`-dense iff `itop` is not instance-reducible to `P`. -/
theorem isNotNotDense_iff_not_itop_le {P : InstancePred.{u}} :
    P.IsNotNotDense ↔ ¬ (itop ≤ P) := by
  rw [isNotNotDense_iff_not_exists_not, itop_le_iff_exists_not]

/-- `P` is `¬¬`-dense iff `P` is not instance-equivalent to `itop`. -/
theorem isNotNotDense_iff_not_equiv_itop {P : InstancePred.{u}} :
    P.IsNotNotDense ↔ ¬ P.InstanceEquiv itop := by
  rw [isNotNotDense_iff_not_exists_not, equiv_itop_iff_exists_not]

/-- Downward closure of `¬¬`-dense predicates under instance reducibility. -/
theorem IsNotNotDense.of_le {P Q : InstancePred.{u}} (hPQ : P ≤ Q) (hQ : Q.IsNotNotDense) :
    P.IsNotNotDense := fun x hnPx ↦ let ⟨y, hy⟩ := hPQ x; hQ y fun hQy ↦ hnPx (hy hQy)

/-- Mutual instance reducibility preserves `IsNotNotDense`. -/
theorem InstanceEquiv.isNotNotDense_iff {P Q : InstancePred.{u}} (h : P.InstanceEquiv Q) :
    P.IsNotNotDense ↔ Q.IsNotNotDense := ⟨fun hP ↦ hP.of_le h.2, fun hQ ↦ hQ.of_le h.1⟩

/-- `ibot` is `¬¬`-dense. -/
theorem isNotNotDense_ibot : ibot.{u}.IsNotNotDense := fun x ↦ PEmpty.elim x

/-- Every identically true predicate `truePred A` is `¬¬`-dense. -/
theorem isNotNotDense_truePred (A : Type u) : (truePred A).IsNotNotDense := fun _ hn ↦ hn trivial

/-- `trueUnit` is `¬¬`-dense. -/
theorem isNotNotDense_trueUnit : trueUnit.{u}.IsNotNotDense := isNotNotDense_truePred _

/-- Closure of `¬¬`-dense predicates under binary suprema `isup`. -/
theorem IsNotNotDense.isup {P Q : InstancePred.{u}}
    (hP : P.IsNotNotDense) (hQ : Q.IsNotNotDense) : (P.isup Q).IsNotNotDense
  | Sum.inl x => hP x
  | Sum.inr y => hQ y

/-- Closure of `¬¬`-dense predicates under set-indexed suprema `iSupPred`. -/
theorem isNotNotDense_iSupPred {I : Type u} {P : I → InstancePred.{u}}
    (h : ∀ i : I, (P i).IsNotNotDense) : (iSupPred P).IsNotNotDense := fun ⟨i, x⟩ ↦ h i x

/-- `iSupPred P` is `¬¬`-dense iff every `P i` is `¬¬`-dense. -/
theorem isNotNotDense_iSupPred_iff {I : Type u} {P : I → InstancePred.{u}} :
    (iSupPred P).IsNotNotDense ↔ ∀ i : I, (P i).IsNotNotDense :=
  ⟨fun h i ↦ h.of_le (le_iSupPred P i), isNotNotDense_iSupPred⟩

/-- Bundled predicate `LEM` on `ULift.{u} Prop` assigning `p ∨ ¬ p` to each proposition `p`. -/
@[expose] def lemPred : InstancePred.{u} := ⟨ULift.{u} Prop, fun p ↦ p.down ∨ ¬ p.down⟩
theorem lemPred_def : lemPred.{u} = ⟨ULift.{u} Prop, fun p ↦ p.down ∨ ¬ p.down⟩ := rfl
@[simp, grind =] theorem lemPred_carrier : lemPred.{u}.carrier = ULift.{u} Prop := rfl
@[simp, grind =] theorem lemPred_apply (p : ULift.{u} Prop) :
    lemPred.{u} p ↔ p.down ∨ ¬ p.down := Iff.rfl

/-- Bundled predicate `DNE` on `ULift.{u} Prop` assigning `¬¬ p → p` to each proposition `p`. -/
@[expose] def dnePred : InstancePred.{u} := ⟨ULift.{u} Prop, fun p ↦ ¬¬ p.down → p.down⟩
theorem dnePred_def : dnePred.{u} = ⟨ULift.{u} Prop, fun p ↦ ¬¬ p.down → p.down⟩ := rfl
@[simp, grind =] theorem dnePred_carrier : dnePred.{u}.carrier = ULift.{u} Prop := rfl
@[simp, grind =] theorem dnePred_apply (p : ULift.{u} Prop) :
    dnePred.{u} p ↔ (¬¬ p.down → p.down) := Iff.rfl

/-- Constructive instance equivalence between `lemPred` (`p ∨ ¬ p`) and `dnePred` (`¬¬ p → p`). -/
theorem lemPred_equiv_dnePred : lemPred.{u}.InstanceEquiv dnePred.{u} := by
  refine ⟨?_, ?_⟩ <;> rw [le_iff]
  · rintro ⟨p⟩
    exact ⟨⟨p ∨ ¬ p⟩, fun h ↦ ((dnePred_apply _).mp h) fun hn ↦ hn (Or.inr fun hp ↦ hn (Or.inl hp))⟩
  · rintro ⟨p⟩
    exact ⟨⟨p⟩, fun h hnnp ↦
      ((lemPred_apply _).mp h).elim _root_.id fun hnp ↦ False.elim (hnnp hnp)⟩

/-- `trueUnit` is instance-reducible to `lemPred`. -/
theorem trueUnit_le_lemPred : trueUnit.{u} ≤ lemPred.{u} := fun _ ↦ ⟨⟨True⟩, fun _ ↦ trivial⟩

/-- `dnePred` is `¬¬`-dense (`∀ p : Prop, ¬¬ (¬¬ p → p)`). -/
theorem isNotNotDense_dnePred : dnePred.{u}.IsNotNotDense :=
  fun ⟨_⟩ h ↦ h fun hnnp ↦ False.elim (hnnp fun hp ↦ h fun _ ↦ hp)

/-- `lemPred` is `¬¬`-dense (`∀ p : Prop, ¬¬ (p ∨ ¬ p)`). -/
theorem isNotNotDense_lemPred : lemPred.{u}.IsNotNotDense :=
  isNotNotDense_dnePred.of_le lemPred_equiv_dnePred.1

/-- A predicate `P` is `¬¬`-dense iff it reduces to `dnePred`, witnessed by `x ↦ ⟨P x⟩`. -/
theorem isNotNotDense_iff_le_dnePred {P : InstancePred.{u}} :
    P.IsNotNotDense ↔ P ≤ dnePred :=
  ⟨fun hP ↦ Witnesses.le (f := fun x ↦ ⟨P x⟩) fun x hdne ↦ hdne (hP x),
   fun h ↦ isNotNotDense_dnePred.of_le h⟩

/-- A predicate `P` is `¬¬`-dense iff it reduces to `lemPred`. -/
theorem isNotNotDense_iff_le_lemPred {P : InstancePred.{u}} :
    P.IsNotNotDense ↔ P ≤ lemPred :=
  ⟨fun hP ↦ (isNotNotDense_iff_le_dnePred.mp hP).trans lemPred_equiv_dnePred.2,
   fun h ↦ isNotNotDense_lemPred.of_le h⟩

end InstancePred

namespace InstanceDegree

/-- An instance degree `d` is *`¬¬`-dense* when represented by a `¬¬`-dense predicate. -/
@[expose] def IsNotNotDense (d : InstanceDegree.{u}) : Prop :=
  ∃ P : InstancePred.{u}, mk P = d ∧ P.IsNotNotDense
theorem isNotNotDense_def (d : InstanceDegree.{u}) :
    d.IsNotNotDense ↔ ∃ P : InstancePred.{u}, mk P = d ∧ P.IsNotNotDense := Iff.rfl
@[simp, grind =] theorem isNotNotDense_mk_iff {P : InstancePred.{u}} :
    (mk P).IsNotNotDense ↔ P.IsNotNotDense :=
  ⟨fun ⟨_, hQ, hQd⟩ ↦ hQd.of_le (mk_eq_mk_iff_le.mp hQ).2, fun hP ↦ ⟨P, rfl, hP⟩⟩

/-- At the quotient level `d.IsNotNotDense` is equivalent to `d ≠ ⊤`. -/
theorem isNotNotDense_iff_ne_top {d : InstanceDegree.{u}} : d.IsNotNotDense ↔ d ≠ ⊤ := by
  induction d using InstanceDegree.ind with
  | _ P =>
    rw [isNotNotDense_mk_iff, InstancePred.isNotNotDense_iff_not_equiv_itop,
      ← mk_itop, ne_eq, mk_eq_mk]

/-- Downward closure of `¬¬`-dense instance degrees. -/
theorem IsNotNotDense.of_le {d₁ d₂ : InstanceDegree.{u}} (h : d₁ ≤ d₂)
    (hd₂ : d₂.IsNotNotDense) : d₁.IsNotNotDense := by
  induction d₁ using InstanceDegree.ind with
  | _ P =>
    induction d₂ using InstanceDegree.ind with
    | _ Q => exact isNotNotDense_mk_iff.mpr ((isNotNotDense_mk_iff.mp hd₂).of_le (mk_le_mk.mp h))

/-- The instance degree of excluded middle (`InstancePred.lemPred`). -/
@[expose] def lem : InstanceDegree.{u} := mk InstancePred.lemPred
theorem lem_def : lem.{u} = mk InstancePred.lemPred := rfl
@[simp, grind =] theorem mk_lemPred : mk InstancePred.lemPred.{u} = lem.{u} := rfl

/-- The instance degree of double-negation elimination (`InstancePred.dnePred`). -/
@[expose] def dne : InstanceDegree.{u} := mk InstancePred.dnePred
theorem dne_def : dne.{u} = mk InstancePred.dnePred := rfl

/-- Double-negation elimination and excluded middle have the same instance degree. -/
@[simp, grind =] theorem dne_eq_lem : dne.{u} = lem.{u} :=
  mk_eq_mk.mpr InstancePred.lemPred_equiv_dnePred.symm
@[simp, grind =] theorem mk_dnePred : mk InstancePred.dnePred.{u} = lem.{u} :=
  mk_eq_mk.mpr InstancePred.lemPred_equiv_dnePred.symm

/-- `trueUnit` lies below `lem` in `InstanceDegree.{u}`. -/
theorem trueUnit_le_lem : trueUnit.{u} ≤ lem.{u} := mk_le_mk.mpr InstancePred.trueUnit_le_lemPred

/-- The degree `lem` of excluded middle is `¬¬`-dense. -/
theorem isNotNotDense_lem : lem.{u}.IsNotNotDense :=
  isNotNotDense_mk_iff.mpr InstancePred.isNotNotDense_lemPred

/-- Strict inequality `lem < ⊤` in `InstanceDegree.{u}`. -/
theorem lem_lt_top : lem.{u} < (⊤ : InstanceDegree.{u}) :=
  lt_of_le_of_ne le_top (isNotNotDense_iff_ne_top.mp isNotNotDense_lem)

/-- An instance degree `d` is `¬¬`-dense if and only if `d ≤ lem`. -/
theorem isNotNotDense_iff_le_lem {d : InstanceDegree.{u}} : d.IsNotNotDense ↔ d ≤ lem := by
  induction d using InstanceDegree.ind with
  | _ P =>
    rw [isNotNotDense_mk_iff, ← mk_lemPred, mk_le_mk, InstancePred.isNotNotDense_iff_le_lemPred]

/-- Set-indexed suprema in `InstanceDegree.{u}` preserve `¬¬`-density. -/
theorem isNotNotDense_sSup_iff {S : Set InstanceDegree.{u}} :
    (sSup S).IsNotNotDense ↔ ∀ d ∈ S, d.IsNotNotDense := by
  simp only [isNotNotDense_iff_le_lem, sSup_le_iff]

/-- Indexed suprema in `InstanceDegree.{u}` preserve `¬¬`-density. -/
theorem isNotNotDense_iSup_iff {I : Sort v} {d : I → InstanceDegree.{u}} :
    (⨆ i, d i).IsNotNotDense ↔ ∀ i, (d i).IsNotNotDense := by
  simp only [isNotNotDense_iff_le_lem, iSup_le_iff]

/-- The degree `lem` collapses to `trueUnit` if and only if `ExcludedMiddleProp` holds. -/
theorem lem_eq_trueUnit_iff_excludedMiddle : lem.{u} = trueUnit.{u} ↔ ExcludedMiddleProp := by
  refine ⟨fun h p ↦ ?_, fun hEM ↦ le_antisymm
    (mk_le_mk.mpr (InstancePred.le_trueUnit_iff.mpr fun ⟨p⟩ ↦ hEM p)) trueUnit_le_lem⟩
  have hle : InstancePred.lemPred.{u} ≤ InstancePred.trueUnit.{u} := by
    rw [← mk_le_mk, mk_lemPred, mk_trueUnit, h]
  exact InstancePred.le_trueUnit_iff.mp hle ⟨p⟩

/-- Global order summary of the distinguished regions in `InstanceDegree.{u}`:
`⊥ < trueUnit ≤ lem < ⊤`, every monotone truth degree `monoTruth p` lies in `Set.Iic trueUnit`,
and every anti-monotone truth degree `truthDeg p` lies in `Set.Ici trueUnit`. -/
theorem degree_hierarchy_summary :
    (⊥ : InstanceDegree.{u}) < trueUnit ∧ trueUnit.{u} ≤ lem ∧ lem.{u} < ⊤ ∧
      (∀ p : Prop, monoTruth.{u} p ≤ trueUnit) ∧ (∀ p : Prop, trueUnit.{u} ≤ truthDeg p) :=
  ⟨bot_lt_trueUnit, trueUnit_le_lem, lem_lt_top, monoTruth_le_trueUnit, trueUnit_le_truthDeg⟩

end InstanceDegree

end Papers.arxiv_2106_01734

end
