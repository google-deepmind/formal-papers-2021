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

public import Papers.arxiv_2106_01734.Frame

/-!
# Projective Sets, Aczel's Presentation Axiom, and I-Parameterization

This file formalizes Sections 2.4–2.5 of Andrej Bauer,
*Instance reducibility and Weihrauch degrees* (`arXiv:2106.01734v5`).

We develop projective index sets (`IsProjectiveSet`), their equivalence with dependent and
non-dependent relational choice, constructive projectivity of finite types, Aczel's presentation
axiom (`PresentationAxiom`) and reduction to projective carriers, the simplified product infimum
`InstancePred.iInfBasePred`, and the `I`-parameterization `InstancePred.param` (reduction to many
instances) together with its counterpart `SmythSet.param` on the reverse Smyth preorder. Every
declaration in this module holds under standard Lean axioms and avoids `Classical.choice`.

## Main declarations

* `IsProjectiveSet`, `isProjectiveSet_iff_forall_dep_rel_choice`,
  `isProjectiveSet_iff_forall_rel_choice`, `IsProjectiveSet.of_retract`,
  `isProjectiveSet_iff_of_equiv`: Projective sets, relational choice characterizations, retract
  closure, and invariance under type equivalence.
* `isProjectiveSet_pempty`, `isProjectiveSet_punit`, `isProjectiveSet_ulift_bool`,
  `isProjectiveSet_bool`, `isProjectiveSet_ulift_fin`, `isProjectiveSet_fin`: Constructive
  projectivity of empty, singleton, Boolean, and finite standard types.
* `PresentationAxiom`, `InstancePred.exists_projective_equiv_of_presentationAxiom`,
  `InstancePred.iInfBasePred`, `InstancePred.iInfBasePred_equiv_iInfPred`,
  `InstanceDegree.mk_iInfBasePred_of_isProjectiveSet`: Aczel's presentation axiom and simplified
  projective-indexed infima.
* `InstancePred.param`, `InstancePred.le_param_of_nonempty`,
  `InstancePred.param_le_param_of_retract`, `InstancePred.param_le_param_of_exists_retract`,
  `InstancePred.param_mono_of_isProjectiveSet`, `SmythSet.param`: Reduction to many instances,
  finite/variable-finite/countable unfoldings, and Smyth parameterization compatibility.

## Source correspondence

* Section 2.4 (`reducibility.tex`, ``):
  - Projective sets and relational choice (lines 340–348): `IsProjectiveSet`,
    `isProjectiveSet_iff_forall_dep_rel_choice`, `isProjectiveSet_iff_forall_rel_choice`.
  - Presentation axiom and Proposition 2.7 (``):
    `PresentationAxiom`, `InstancePred.exists_projective_equiv_of_presentationAxiom`.
  - Simplified projective infimum (lines 369–386): `InstancePred.iInfBasePred`,
    `InstancePred.iInfBasePred_le_iInfPred`, `InstancePred.iInfPred_le_iInfBasePred`,
    `InstancePred.iInfBasePred_equiv_iInfPred`,
    `InstanceDegree.mk_iInfBasePred_of_isProjectiveSet`.
* Section 2.5 (`reducibility.tex`, ``):
  - Definition 2.8 (lines 393–401): `InstancePred.param`.
  - Proposition 2.9 (lines 403–420): `InstancePred.le_param_of_nonempty`,
    `InstancePred.param_le_param_of_retract`, `InstancePred.param_le_param_of_exists_retract`,
    `InstancePred.param_mono_of_isProjectiveSet`.
  - Finite, variable-finite, countable, and Smyth parameterizations (lines 423–461):
    `InstancePred.le_param_ulift_bool_iff`, `InstancePred.le_param_bool_iff`,
    `InstancePred.le_param_fin_iff`, `InstancePred.le_iSup_param_fin_iff`,
    `InstancePred.le_param_nat_iff`, `SmythSet.param`, `InstancePred.toSmyth_ofSmyth_param`,
    `InstancePred.toSmyth_param_le`, `InstancePred.toSmyth_param_eq_of_isProjectiveSet`,
    `SmythSet.param_mono_of_isProjectiveSet`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2106_01734

universe u

/-! ### Projective sets and Aczel's presentation axiom -/

/-- A type `I : Type u` is *projective* (in universe `u`) when every `I`-indexed family of
nonempty types in `Type u` admits a choice function (`Nonempty (∀ i, A i)`). -/
@[expose] def IsProjectiveSet (I : Type u) : Prop :=
  ∀ (A : I → Type u), (∀ i, Nonempty (A i)) → Nonempty (∀ i, A i)

theorem isProjectiveSet_def (I : Type u) :
    IsProjectiveSet.{u} I ↔ ∀ (A : I → Type u), (∀ i, Nonempty (A i)) → Nonempty (∀ i, A i) :=
  Iff.rfl

@[simp, grind =] theorem isProjectiveSet_iff {I : Type u} :
    IsProjectiveSet.{u} I ↔ ∀ (A : I → Type u), (∀ i, Nonempty (A i)) → Nonempty (∀ i, A i) :=
  Iff.rfl

/-- Constructive equivalence between projectivity of `I` and dependent relational choice over `I`:
every total dependent relation `φ : ∀ i : I, A i → Prop` admits a section `f : ∀ i, A i`. -/
theorem isProjectiveSet_iff_forall_dep_rel_choice {I : Type u} :
    IsProjectiveSet.{u} I ↔
      ∀ (A : I → Type u) (φ : ∀ i, A i → Prop),
        (∀ i, ∃ x : A i, φ i x) → ∃ f : ∀ i, A i, ∀ i, φ i (f i) := by
  constructor
  · intro hI A φ hφ
    obtain ⟨g⟩ := hI (fun i ↦ { x : A i // φ i x }) fun i ↦ let ⟨x, hx⟩ := hφ i; ⟨⟨x, hx⟩⟩
    exact ⟨fun i ↦ (g i).1, fun i ↦ (g i).2⟩
  · intro hchoice A hA
    obtain ⟨f, _⟩ := hchoice A (fun _ _ ↦ True) fun i ↦ let ⟨x⟩ := hA i; ⟨x, trivial⟩
    exact ⟨f⟩

/-- Constructive equivalence between projectivity of `I` and non-dependent relational choice:
`∀ A φ, (∀ i : I, ∃ x : A, φ i x) → ∃ f : I → A, ∀ i, φ i (f i)`. -/
theorem isProjectiveSet_iff_forall_rel_choice {I : Type u} :
    IsProjectiveSet.{u} I ↔
      ∀ (A : Type u) (φ : I → A → Prop),
        (∀ i, ∃ x : A, φ i x) → ∃ f : I → A, ∀ i, φ i (f i) := by
  rw [isProjectiveSet_iff_forall_dep_rel_choice]
  refine ⟨fun hdep A φ hφ ↦ hdep (fun _ ↦ A) φ hφ, fun hrel A φ hφ ↦ ?_⟩
  let φ' : I → (Σ j : I, A j) → Prop := fun i u ↦ u.1 = i ∧ ∀ e : u.1 = i, φ i (e ▸ u.2)
  have htotal : ∀ i : I, ∃ u : Σ j : I, A j, φ' i u := fun i ↦ by
    obtain ⟨x, hx⟩ := hφ i
    exact ⟨⟨i, x⟩, rfl, fun e ↦ by cases e; exact hx⟩
  obtain ⟨g, hg⟩ := hrel (Σ j : I, A j) φ' htotal
  exact ⟨fun i ↦ (hg i).1 ▸ (g i).2, fun i ↦ (hg i).2 (hg i).1⟩

/-- Retracts of projective types are projective. -/
theorem IsProjectiveSet.of_retract {I J : Type u} {r : J → I} {s : I → J}
    (hrs : Function.LeftInverse r s) (hJ : IsProjectiveSet.{u} J) : IsProjectiveSet.{u} I := by
  intro A hA
  obtain ⟨g⟩ := hJ (fun j ↦ A (r j)) fun j ↦ hA (r j)
  exact ⟨fun i ↦ hrs i ▸ g (s i)⟩

/-- Projectivity is invariant under type equivalence in the same universe. -/
theorem isProjectiveSet_iff_of_equiv {I J : Type u} (e : I ≃ J) :
    IsProjectiveSet.{u} I ↔ IsProjectiveSet.{u} J :=
  ⟨fun hI ↦ hI.of_retract e.symm.left_inv, fun hJ ↦ hJ.of_retract e.left_inv⟩

/-- The empty type `PEmpty.{u + 1}` is projective without any choice principle. -/
theorem isProjectiveSet_pempty : IsProjectiveSet.{u} PEmpty.{u + 1} :=
  fun _ _ ↦ ⟨fun x ↦ PEmpty.elim x⟩

/-- The unit type `PUnit.{u + 1}` is projective without any choice principle. -/
theorem isProjectiveSet_punit : IsProjectiveSet.{u} PUnit.{u + 1} :=
  fun _ hA ↦ let ⟨a⟩ := hA PUnit.unit; ⟨fun _ ↦ a⟩

/-- `ULift.{u} Bool` is projective in universe `u` without any choice principle. -/
theorem isProjectiveSet_ulift_bool : IsProjectiveSet.{u} (ULift.{u} Bool) := by
  intro A hA
  obtain ⟨af⟩ := hA ⟨false⟩
  obtain ⟨at_⟩ := hA ⟨true⟩
  exact ⟨fun | ⟨false⟩ => af | ⟨true⟩ => at_⟩

/-- `Bool` is projective in universe `0` without any choice principle. -/
theorem isProjectiveSet_bool : IsProjectiveSet.{0} Bool :=
  (isProjectiveSet_iff_of_equiv (Equiv.ulift (α := Bool))).mp isProjectiveSet_ulift_bool

/-- `ULift.{u} (Fin n)` is projective in universe `u` for every `n : ℕ` without choice. -/
theorem isProjectiveSet_ulift_fin (n : ℕ) : IsProjectiveSet.{u} (ULift.{u} (Fin n)) := by
  induction n with
  | zero => exact fun _ _ ↦ ⟨fun k ↦ Fin.elim0 k.down⟩
  | succ n ih =>
    intro A hA
    obtain ⟨a₀⟩ := hA ⟨0⟩
    obtain ⟨f⟩ := ih (fun k ↦ A ⟨k.down.succ⟩) (fun k ↦ hA ⟨k.down.succ⟩)
    exact ⟨fun k ↦ Fin.cases (motive := fun j ↦ A ⟨j⟩) a₀ (fun j ↦ f ⟨j⟩) k.down⟩

/-- Every finite standard ordinal `Fin n` is projective in universe `0` without choice. -/
theorem isProjectiveSet_fin (n : ℕ) : IsProjectiveSet.{0} (Fin n) :=
  (isProjectiveSet_iff_of_equiv (Equiv.ulift (α := Fin n))).mp (isProjectiveSet_ulift_fin n)

/-- Aczel's *Presentation Axiom* in universe `u`: every type in `Type u` is covered by a
surjection from a projective type in `Type u`. -/
@[expose] def PresentationAxiom : Prop :=
  ∀ A : Type u, ∃ (B : Type u) (e : B → A), IsProjectiveSet.{u} B ∧ Function.Surjective e

theorem presentationAxiom_def :
    PresentationAxiom.{u} ↔
      ∀ A : Type u, ∃ (B : Type u) (e : B → A), IsProjectiveSet.{u} B ∧ Function.Surjective e :=
  Iff.rfl

@[simp, grind =] theorem presentationAxiom_iff :
    PresentationAxiom.{u} ↔
      ∀ A : Type u, ∃ (B : Type u) (e : B → A), IsProjectiveSet.{u} B ∧ Function.Surjective e :=
  Iff.rfl

namespace InstancePred

/-- Under Aczel's presentation axiom, every bundled predicate is instance-equivalent to a
predicate whose carrier is projective, obtained by pulling back along a projective cover. -/
theorem exists_projective_equiv_of_presentationAxiom (hPA : PresentationAxiom.{u})
    (P : InstancePred.{u}) :
    ∃ Q : InstancePred.{u}, IsProjectiveSet.{u} Q.carrier ∧ P.InstanceEquiv Q := by
  obtain ⟨B, e, hB, he⟩ := hPA P.carrier
  exact ⟨P.pullback e, hB, (P.pullback_equiv_of_surjective he).symm⟩

/-- Simplified indexed infimum `⨅' i, P i` on the dependent product `∀ i : I, (P i).carrier` with
existential evaluation `f ↦ ∃ i : I, P i (f i)`. -/
@[expose] def iInfBasePred {I : Type u} (P : I → InstancePred.{u}) : InstancePred.{u} :=
  ⟨∀ i : I, (P i).carrier, fun f ↦ ∃ i : I, P i (f i)⟩

theorem iInfBasePred_def {I : Type u} (P : I → InstancePred.{u}) :
    iInfBasePred P = ⟨∀ i : I, (P i).carrier, fun f ↦ ∃ i : I, P i (f i)⟩ := rfl

@[simp, grind =] theorem iInfBasePred_carrier {I : Type u} (P : I → InstancePred.{u}) :
    (iInfBasePred P).carrier = ∀ i : I, (P i).carrier := rfl

@[simp, grind =] theorem iInfBasePred_apply {I : Type u} (P : I → InstancePred.{u})
    (f : ∀ i : I, (P i).carrier) : (iInfBasePred P) f ↔ ∃ i : I, P i (f i) := Iff.rfl

/-- Lower-bound law `iInfBasePred P ≤ P j` witnessed by evaluation at `j`. -/
theorem iInfBasePred_le {I : Type u} (P : I → InstancePred.{u}) (j : I) :
    iInfBasePred P ≤ P j :=
  Witnesses.le (f := fun f ↦ f j) fun _ hPj ↦ ⟨j, hPj⟩

/-- Unconditional instance reduction `iInfBasePred P ≤ iInfPred P`, witnessed by sending a choice
function `f` to the family of singleton subsets `i ↦ {f i}`. -/
theorem iInfBasePred_le_iInfPred {I : Type u} (P : I → InstancePred.{u}) :
    iInfBasePred P ≤ iInfPred P := by
  rw [le_iff]
  refine fun f ↦ ⟨fun i ↦ ⟨{f i}, ⟨f i, rfl⟩⟩, fun h ↦ ?_⟩
  obtain ⟨i, x, hx, hPx⟩ := (iInfPred_apply P _).mp h
  exact ⟨i, Set.mem_singleton_iff.mp hx ▸ hPx⟩

/-- When `I` is projective, `iInfPred P` reduces to `iInfBasePred P`. -/
theorem iInfPred_le_iInfBasePred {I : Type u} (hI : IsProjectiveSet.{u} I)
    (P : I → InstancePred.{u}) : iInfPred P ≤ iInfBasePred P := by
  rw [le_iff]
  intro g
  obtain ⟨c, hc⟩ := isProjectiveSet_iff_forall_dep_rel_choice.mp hI
    (fun i ↦ (P i).carrier) (fun i x ↦ x ∈ (g i).1) (fun i ↦ (g i).2)
  exact ⟨c, fun h ↦ let ⟨j, hPj⟩ := (iInfBasePred_apply P c).mp h
    (iInfPred_apply P g).mpr ⟨j, c j, hc j, hPj⟩⟩

/-- Over a projective index type `I`, `iInfBasePred P` is instance-equivalent to `iInfPred P`. -/
theorem iInfBasePred_equiv_iInfPred {I : Type u} (hI : IsProjectiveSet.{u} I)
    (P : I → InstancePred.{u}) : (iInfBasePred P).InstanceEquiv (iInfPred P) :=
  ⟨iInfBasePred_le_iInfPred P, iInfPred_le_iInfBasePred hI P⟩

end InstancePred

namespace InstanceDegree

/-- Over a projective index type `I`, `InstancePred.iInfBasePred P` represents `⨅ i, mk (P i)` in
`InstanceDegree.{u}`. -/
theorem mk_iInfBasePred_of_isProjectiveSet {I : Type u} (hI : IsProjectiveSet.{u} I)
    (P : I → InstancePred.{u}) : mk (InstancePred.iInfBasePred P) = ⨅ i, mk (P i) := by
  rw [← mk_iInfPred, mk_eq_mk]
  exact InstancePred.iInfBasePred_equiv_iInfPred hI P

end InstanceDegree

/-! ### Reduction to many instances (`I`-parameterization) -/

namespace InstancePred

/-- The `I`-parameterization `P^{(I)}` of a bundled predicate `P`, defined on the function space
`I → P.carrier` by universal quantification `f ↦ ∀ i : I, P (f i)`. -/
@[expose] def param (P : InstancePred.{u}) (I : Type u) : InstancePred.{u} :=
  ⟨I → P.carrier, fun f ↦ ∀ i : I, P (f i)⟩

theorem param_def (P : InstancePred.{u}) (I : Type u) :
    P.param I = ⟨I → P.carrier, fun f ↦ ∀ i : I, P (f i)⟩ := rfl

@[simp, grind =] theorem param_carrier (P : InstancePred.{u}) (I : Type u) :
    (P.param I).carrier = (I → P.carrier) := rfl

@[simp, grind =] theorem param_apply (P : InstancePred.{u}) (I : Type u) (f : I → P.carrier) :
    (P.param I) f ↔ ∀ i : I, P (f i) := Iff.rfl

/-- When `I` is inhabited, the constant-function map `x ↦ fun _ ↦ x` witnesses `P ≤ P.param I`. -/
theorem witnesses_param_const (P : InstancePred.{u}) (I : Type u) [hI : Nonempty I] :
    P.Witnesses (P.param I) (fun x _ ↦ x) :=
  let ⟨i₀⟩ := hI; fun _ h ↦ h i₀

/-- If `I` is inhabited, every predicate `P` is instance-reducible to `P.param I`. -/
theorem le_param_of_nonempty (P : InstancePred.{u}) (I : Type u) [Nonempty I] : P ≤ P.param I :=
  (witnesses_param_const P I).le

/-- Precomposition `f ↦ f ∘ r` along a retraction `r : J → I` with section `s : I → J`
(`Function.LeftInverse r s`) witnesses `P.param I ≤ P.param J`. -/
theorem witnesses_param_of_retract (P : InstancePred.{u}) {I J : Type u} {r : J → I} {s : I → J}
    (hrs : Function.LeftInverse r s) : (P.param I).Witnesses (P.param J) (fun f ↦ f ∘ r) :=
  fun _ h i ↦ hrs i ▸ h (s i)

/-- If `r : J → I` has a right inverse `s : I → J`, then `P.param I ≤ P.param J`. -/
theorem param_le_param_of_retract (P : InstancePred.{u}) {I J : Type u} {r : J → I} {s : I → J}
    (hrs : Function.LeftInverse r s) : P.param I ≤ P.param J :=
  (witnesses_param_of_retract P hrs).le

/-- Existential retract form: if `I` is a retract of `J`, then `P.param I ≤ P.param J`. -/
theorem param_le_param_of_exists_retract (P : InstancePred.{u}) {I J : Type u}
    (h : ∃ (r : J → I) (s : I → J), Function.LeftInverse r s) : P.param I ≤ P.param J :=
  let ⟨_, _, hrs⟩ := h; param_le_param_of_retract P hrs

/-- If `I` is projective, `I`-parameterization is monotone with respect to instance reducibility:
`P ≤ Q` implies `P.param I ≤ Q.param I`. -/
theorem param_mono_of_isProjectiveSet {P Q : InstancePred.{u}} {I : Type u}
    (hI : IsProjectiveSet.{u} I) (hPQ : P ≤ Q) : P.param I ≤ Q.param I := by
  rw [le_iff]
  intro f
  obtain ⟨g, hg⟩ := isProjectiveSet_iff_forall_rel_choice.mp hI
    Q.carrier (fun i y ↦ Q y → P (f i)) (fun i ↦ hPQ (f i))
  exact ⟨g, fun hQg i ↦ hg i (hQg i)⟩

/-- Over a projective index type `I`, `I`-parameterization preserves `InstanceEquiv`. -/
theorem InstanceEquiv.param {P Q : InstancePred.{u}} {I : Type u}
    (hI : IsProjectiveSet.{u} I) (hPQ : P.InstanceEquiv Q) :
    (P.param I).InstanceEquiv (Q.param I) :=
  ⟨param_mono_of_isProjectiveSet hI hPQ.1, param_mono_of_isProjectiveSet hI hPQ.2⟩

/-- Reduction to `Q.param (ULift.{u} Bool)` unfolds to using two instances of `Q`. -/
theorem le_param_ulift_bool_iff {P Q : InstancePred.{u}} :
    P ≤ Q.param (ULift.{u} Bool) ↔
      ∀ x : P.carrier, ∃ y₁ y₂ : Q.carrier, Q y₁ ∧ Q y₂ → P x := by
  rw [le_iff]
  exact ⟨fun h x ↦ let ⟨f, hf⟩ := h x
      ⟨f ⟨false⟩, f ⟨true⟩, fun ⟨h₁, h₂⟩ ↦ hf fun | ⟨false⟩ => h₁ | ⟨true⟩ => h₂⟩,
    fun h x ↦ let ⟨y₁, y₂, hy⟩ := h x
      ⟨fun | ⟨false⟩ => y₁ | ⟨true⟩ => y₂, fun hf ↦ hy ⟨hf ⟨false⟩, hf ⟨true⟩⟩⟩⟩

/-- Reduction to `Q.param Bool` in universe `0` unfolds to using two instances of `Q`. -/
theorem le_param_bool_iff {P Q : InstancePred.{0}} :
    P ≤ Q.param Bool ↔ ∀ x : P.carrier, ∃ y₁ y₂ : Q.carrier, Q y₁ ∧ Q y₂ → P x := by
  rw [le_iff]
  exact ⟨fun h x ↦ let ⟨f, hf⟩ := h x
      ⟨f false, f true, fun ⟨h₁, h₂⟩ ↦ hf fun | false => h₁ | true => h₂⟩,
    fun h x ↦ let ⟨y₁, y₂, hy⟩ := h x
      ⟨fun | false => y₁ | true => y₂, fun hf ↦ hy ⟨hf false, hf true⟩⟩⟩

/-- Reduction of `P` to a fixed finite number `n` of instances of `Q` via
`Q.param (ULift.{u} (Fin n))`. -/
theorem le_param_fin_iff {P Q : InstancePred.{u}} {n : ℕ} :
    P ≤ Q.param (ULift.{u} (Fin n)) ↔
      ∀ x : P.carrier, ∃ y : Fin n → Q.carrier, (∀ k : Fin n, Q (y k)) → P x := by
  rw [le_iff]
  exact ⟨fun h x ↦ let ⟨f, hf⟩ := h x; ⟨fun k ↦ f ⟨k⟩, fun hk ↦ hf fun ⟨k⟩ ↦ hk k⟩,
    fun h x ↦ let ⟨y, hy⟩ := h x; ⟨fun k ↦ y k.down, fun hf ↦ hy fun k ↦ hf ⟨k⟩⟩⟩

/-- Reduction of `P` to a variable finite number of instances of `Q`, expressed via
`iSupPred (fun n : ULift.{u} ℕ ↦ Q.param (ULift.{u} (Fin n.down)))`. -/
theorem le_iSup_param_fin_iff {P Q : InstancePred.{u}} :
    P ≤ iSupPred (fun n : ULift.{u} ℕ ↦ Q.param (ULift.{u} (Fin n.down))) ↔
      ∀ x : P.carrier, ∃ (n : ℕ) (y : Fin n → Q.carrier), (∀ k : Fin n, Q (y k)) → P x := by
  rw [le_iff]
  exact ⟨fun h x ↦ let ⟨⟨⟨n⟩, f⟩, hf⟩ := h x; ⟨n, fun k ↦ f ⟨k⟩, fun hk ↦ hf fun ⟨k⟩ ↦ hk k⟩,
    fun h x ↦ let ⟨n, y, hy⟩ := h x; ⟨⟨⟨n⟩, fun k ↦ y k.down⟩, fun hf ↦ hy fun k ↦ hf ⟨k⟩⟩⟩

/-- Reduction of `P` to countably many instances of `Q` via `Q.param (ULift.{u} ℕ)`. -/
theorem le_param_nat_iff {P Q : InstancePred.{u}} :
    P ≤ Q.param (ULift.{u} ℕ) ↔
      ∀ x : P.carrier, ∃ y : ℕ → Q.carrier, (∀ n : ℕ, Q (y n)) → P x := by
  rw [le_iff]
  exact ⟨fun h x ↦ let ⟨f, hf⟩ := h x; ⟨fun n ↦ f ⟨n⟩, fun hn ↦ hf fun ⟨n⟩ ↦ hn n⟩,
    fun h x ↦ let ⟨y, hy⟩ := h x; ⟨fun n ↦ y n.down, fun hf ↦ hy fun n ↦ hf ⟨n⟩⟩⟩

end InstancePred

namespace SmythSet

/-- The `I`-parameterization `S^{(I)}` of a subset `S : SmythSet Prop` of truth values,
consisting of all `I`-indexed conjunctions `∀ i : I, (f i).1` for `f : I → S.toSet`. -/
@[expose] def param (S : SmythSet Prop) (I : Type u) : SmythSet Prop :=
  ⟨{ p : Prop | ∃ f : I → S.toSet, p ↔ ∀ i : I, (f i).1 }⟩

theorem param_def (S : SmythSet Prop) (I : Type u) :
    S.param I = ⟨{ p : Prop | ∃ f : I → S.toSet, p ↔ ∀ i : I, (f i).1 }⟩ := rfl

@[simp, grind =] theorem mem_param_iff {S : SmythSet Prop} {I : Type u} {p : Prop} :
    p ∈ (S.param I).toSet ↔ ∃ f : I → S.toSet, p ↔ ∀ i : I, (f i).1 := Iff.rfl

end SmythSet

namespace InstancePred

/-- The Smyth image of `((ofSmyth S).param I)` coincides with `S.param I`. -/
@[simp, grind =] theorem toSmyth_ofSmyth_param (S : SmythSet Prop) (I : Type u) :
    ((ofSmyth.{u} S).param I).toSmyth = S.param I := by
  ext p
  simp only [mem_toSmyth_iff, param_carrier, SmythSet.mem_param_iff]
  exact ⟨fun ⟨g, h⟩ ↦ h ▸ ⟨fun i ↦ (g i).down, Iff.rfl⟩,
    fun ⟨f, hp⟩ ↦ ⟨fun i ↦ ⟨f i⟩, propext hp.symm⟩⟩

/-- For any predicate `P` and index type `I`, `(P.param I).toSmyth ≤ P.toSmyth.param I` in the
reverse Smyth preorder. -/
theorem toSmyth_param_le (P : InstancePred.{u}) (I : Type u) :
    (P.param I).toSmyth ≤ P.toSmyth.param I := by
  rw [smythSet_le_iff]
  rintro p ⟨g, rfl⟩
  exact ⟨∀ i : I, P (g i), ⟨fun i ↦ ⟨P (g i), ⟨g i, rfl⟩⟩, Iff.rfl⟩, le_rfl⟩

/-- When `I` is projective, `(P.param I).toSmyth` equals `P.toSmyth.param I`. -/
theorem toSmyth_param_eq_of_isProjectiveSet {I : Type u} (hI : IsProjectiveSet.{u} I)
    (P : InstancePred.{u}) : (P.param I).toSmyth = P.toSmyth.param I := by
  ext p
  simp only [mem_toSmyth_iff, param_carrier, SmythSet.mem_param_iff]
  refine ⟨fun ⟨g, h⟩ ↦ h ▸ ⟨fun i ↦ ⟨P (g i), ⟨g i, rfl⟩⟩, Iff.rfl⟩, fun ⟨f, hp⟩ ↦ ?_⟩
  obtain ⟨g, hg⟩ := isProjectiveSet_iff_forall_rel_choice.mp hI
    P.carrier (fun i x ↦ P x = (f i).1) (fun i ↦ (f i).2)
  exact ⟨g, propext ⟨fun h ↦ hp.mpr fun j ↦ hg j ▸ h j, fun h i ↦ hg i ▸ (hp.mp h i)⟩⟩

end InstancePred

/-- Over a projective index type `I`, `SmythSet.param · I` is monotone with respect to the
reverse Smyth preorder. -/
theorem SmythSet.param_mono_of_isProjectiveSet {I : Type u} (hI : IsProjectiveSet.{u} I)
    {S T : SmythSet Prop} (hST : S ≤ T) : S.param I ≤ T.param I := by
  rw [← InstancePred.toSmyth_ofSmyth_param.{u} S I, ← InstancePred.toSmyth_ofSmyth_param.{u} T I]
  exact InstancePred.toSmyth_mono
    (InstancePred.param_mono_of_isProjectiveSet hI (InstancePred.ofSmyth_mono hST))

end Papers.arxiv_2106_01734

end
