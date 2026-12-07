module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Labib Haddad, "A propos des nombres de
   Conway: Lettre \`a un ami", arXiv:2101.11790 (v2), https://arxiv.org/abs/2101.11790. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_11790.Generations
import Mathlib.SetTheory.Ordinal.Family

/-!
# Conway Numbers, Generations, Negation, and Ordinal Embedding

This module formalizes Sections 2 and 3 of Labib Haddad's *A propos des nombres de Conway :
Lettre à un ami* (`arXiv:2101.11790v2`) on the quotient type `SurrealNumber.{u}` of valid
ordinal-indexed Dedekind cut trees.

## Main declarations

- `SurrealNumber`, `not_small_surrealNumber`: the proper class `S` of Conway numbers in
  `Type (u + 1)` with generation indicator `gen : SurrealNumber.{u} → Ordinal.{u}` and
  `LinearOrder`.
- `Total`, `Gen`, `cutOf`, `ofCut`, `genCutIso`, `totalSuccAmalgamIso`: the cumulative generation
  `T_α = {x | gen x < α}`, the `α`-th generation `S_α = {x | gen x = α}`, the order isomorphism
  `genCutIso α : Gen α ≃o Cut (Total α)`, and the amalgamation isomorphism
  `totalSuccAmalgamIso α : Total (α + 1) ≃o Amalgam (Total α)`.
- `instNeg`, `instInvolutiveNeg`: recursive negation `-(A | B) = (-B | -A)`, proving `-0 = 0`,
  `-(-x) = x`, and order reversal `x ≤ y ↔ -y ≤ -x`.
- `zero`, `one`, `negOne`, `two`, `negTwo`, `half`, `negHalf`, `gen_le_two_chain`: the explicit
  numbers of generations `0`, `1`, and `2` ordered `-2 < -1 < -1/2 < 0 < 1/2 < 1 < 2`.
- `ordinalToSurreal`: the order embedding `Ordinal.{u} ↪o SurrealNumber.{u}` sending `α` to
  `(T_α | ∅)`, proving `T_{α + 1} ⊆ [-α, α]` and mutual cofinality with `SurrealNumber.{u}`.

## Source correspondence

- `Conway.tex` lines 187, 866: `S` is a proper class (`¬ Small.{u} SurrealNumber.{u}`).
- `Conway.tex` lines 351–363: `S_α = C(T_α)`, `T_{α + 1} = T_α ∪ S_α ≃o Amalgam T_α`, and
  `g(a) = α`.
- `Conway.tex` lines 369–380: explicit generations `0`, `1`, and `2`
  (`-2 < -1 < -1/2 < 0 < 1/2 < 1 < 2`).
- `Conway.tex` line 397: recursive negation `-x = (-B | -A)`, `-0 = 0`, `-1`, `-2`, and `-(-x) = x`.
- `Conway.tex` lines 401–405: ordinal embedding `O ↪ S`, cofinality, and `T_{α + 1} ⊆ [-α, α]`.

## Formalization Notes

None in this module; see `README.md#formalization-notes` for the cut-label shift in the
displayed chain at `Conway.tex` line 379 (repaired here by `gen_le_two_chain`).
-/

public section

namespace Papers.arxiv_2101_11790

universe u

/-- The class `S` (`SurrealNumber.{u} : Type (u + 1)`) of Conway numbers constructed by ordinal
generations of Dedekind cuts. -/
def SurrealNumber : Type (u + 1) := Quotient SurrealRaw.validSetoid.{u}

namespace SurrealNumber

/-- Projects a valid raw cut tree to its equivalence class in `SurrealNumber.{u}`. -/
def mk (x : SurrealRaw.{u}) (hx : x.IsValid) : SurrealNumber.{u} :=
  Quotient.mk SurrealRaw.validSetoid ⟨x, hx⟩

/-- Chosen representative of a Conway number in `SurrealRaw.ValidRaw.{u}`. -/
noncomputable def out (s : SurrealNumber.{u}) : SurrealRaw.ValidRaw.{u} :=
  @Quotient.out SurrealRaw.ValidRaw.{u} SurrealRaw.validSetoid.{u} s

@[simp]
theorem mk_out (s : SurrealNumber.{u}) : mk (out s).1 (out s).2 = s :=
  @Quotient.out_eq SurrealRaw.ValidRaw.{u} SurrealRaw.validSetoid.{u} s

/-- Descends a function on `ValidRaw.{u}` respecting `EquivCut` to `SurrealNumber.{u}`. -/
def lift {α : Sort*} (f : SurrealRaw.ValidRaw.{u} → α)
    (hf : ∀ a b, SurrealRaw.EquivCut a.1 b.1 → f a = f b) : SurrealNumber.{u} → α :=
  Quotient.lift f (fun a b h ↦ hf a b (SurrealRaw.validSetoid_r.mp h))

/-- Descends a binary function on `ValidRaw.{u}` respecting `EquivCut` to `SurrealNumber.{u}`. -/
def lift₂ {α : Sort*} (f : SurrealRaw.ValidRaw.{u} → SurrealRaw.ValidRaw.{u} → α)
    (hf : ∀ a₁ b₁ a₂ b₂, SurrealRaw.EquivCut a₁.1 a₂.1 → SurrealRaw.EquivCut b₁.1 b₂.1 →
      f a₁ b₁ = f a₂ b₂) : SurrealNumber.{u} → SurrealNumber.{u} → α :=
  Quotient.lift₂ f (fun a₁ b₁ a₂ b₂ h₁ h₂ ↦
    hf a₁ b₁ a₂ b₂ (SurrealRaw.validSetoid_r.mp h₁) (SurrealRaw.validSetoid_r.mp h₂))

@[elab_as_elim]
private theorem ind {C : SurrealNumber.{u} → Prop}
    (h : ∀ (x : SurrealRaw.{u}) (hx : x.IsValid), C (mk x hx)) (s : SurrealNumber.{u}) : C s :=
  Quotient.ind (fun ⟨x, hx⟩ ↦ h x hx) s

theorem mk_eq_mk {x y : SurrealRaw.{u}} {hx : x.IsValid} {hy : y.IsValid} :
    mk x hx = mk y hy ↔ SurrealRaw.EquivCut x y :=
  (@Quotient.eq SurrealRaw.ValidRaw.{u} SurrealRaw.validSetoid.{u} ⟨x, hx⟩ ⟨y, hy⟩).trans
    SurrealRaw.validSetoid_r

/-- The generation ordinal `g(x) : Ordinal.{u}` of a Conway number `x`. -/
def gen : SurrealNumber.{u} → Ordinal.{u} :=
  lift (fun x ↦ x.1.gen) (fun _ _ h ↦ (SurrealRaw.equivCut_iff.mp h).1)

@[simp]
theorem gen_mk (x : SurrealRaw.{u}) (hx : x.IsValid) : gen (mk x hx) = x.gen := by
  rfl

noncomputable instance instLinearOrder : LinearOrder SurrealNumber.{u} where
  le := lift₂ (fun x y ↦ SurrealRaw.leRaw x.1 y.1)
    (fun _ _ _ _ hx hy ↦ propext (SurrealRaw.leRaw_congr hx hy))
  le_refl x := by
    exact ind (fun a ha ↦ by
      change SurrealRaw.leRaw a a
      exact SurrealRaw.leRaw_refl a) x
  le_trans x y z := by
    refine ind (fun a ha ↦ ind (fun b hb ↦ ind (fun c hc ↦ ?_) z) y) x
    exact SurrealRaw.leRaw_trans ha hb hc
  le_antisymm x y := by
    refine ind (fun a ha ↦ ind (fun b hb h1 h2 ↦ ?_) y) x
    exact mk_eq_mk.mpr (SurrealRaw.equivCut_of_leRaw_antisymm h1 h2)
  le_total x y := by
    refine ind (fun a ha ↦ ind (fun b hb ↦ ?_) y) x
    exact SurrealRaw.leRaw_total_aux (max a.gen b.gen) a b le_rfl ha hb
  toDecidableLE := Classical.decRel _

@[simp]
theorem mk_le_mk {x y : SurrealRaw.{u}} {hx : x.IsValid} {hy : y.IsValid} :
    mk x hx ≤ mk y hy ↔ SurrealRaw.leRaw x y := by
  change SurrealRaw.leRaw x y ↔ SurrealRaw.leRaw x y
  exact Iff.rfl

/-- Extensionality for two Conway numbers of the same generation: equal left cuts imply equality. -/
theorem ext_of_gen_eq {x y : SurrealNumber.{u}} (hgen : gen x = gen y)
    (hleft : ∀ w : SurrealNumber.{u}, gen w < gen x → (w ≤ x ↔ w ≤ y)) : x = y := by
  refine ind (fun a ha ↦ ind (fun b hb hgen hleft ↦ ?_) y) x hgen hleft
  rw [mk_eq_mk, SurrealRaw.equivCut_iff]
  refine ⟨hgen, ?_, ?_⟩
  · intro z hz
    have hlt := SurrealRaw.gen_lt_of_mem_rawLeft ha hz
    have hzv := SurrealRaw.isValid_of_mem_rawLeft ha hz
    have hle : mk z hzv ≤ mk a ha :=
      mk_le_mk.mpr ((SurrealRaw.leRaw_of_lt hlt).mpr (SurrealRaw.memLeft_of_mem_rawLeft hz))
    have hle' := (hleft (mk z hzv) hlt).mp hle
    exact SurrealRaw.memLeft_iff.mp
      ((SurrealRaw.leRaw_of_lt (lt_of_lt_of_eq hlt hgen)).mp (mk_le_mk.mp hle'))
  · intro z hz
    have hlt := SurrealRaw.gen_lt_of_mem_rawLeft hb hz
    have hzv := SurrealRaw.isValid_of_mem_rawLeft hb hz
    have hle : mk z hzv ≤ mk b hb :=
      mk_le_mk.mpr ((SurrealRaw.leRaw_of_lt hlt).mpr (SurrealRaw.memLeft_of_mem_rawLeft hz))
    have hle' := (hleft (mk z hzv) (lt_of_lt_of_eq hlt hgen.symm)).mpr hle
    obtain ⟨w, hwa, hzw⟩ := SurrealRaw.memLeft_iff.mp
      ((SurrealRaw.leRaw_of_lt (lt_of_lt_of_eq hlt hgen.symm)).mp (mk_le_mk.mp hle'))
    exact ⟨w, hwa, SurrealRaw.equivCut_symm hzw⟩

/-- For `x` of generation `α` and `w` of generation `< α`, `w ≤ x` implies `w < x`. -/
theorem lt_of_le_of_gen_lt {w x : SurrealNumber.{u}} (hgen : gen w < gen x) (hle : w ≤ x) :
    w < x :=
  lt_of_le_of_ne hle (fun h ↦ ne_of_lt hgen (congrArg gen h))

/-- For `x` of generation `α` and `w` of generation `< α`, `x ≤ w` implies `x < w`. -/
theorem lt_of_le_of_gen_gt {x w : SurrealNumber.{u}} (hgen : gen w < gen x) (hle : x ≤ w) :
    x < w :=
  lt_of_le_of_ne hle (fun h ↦ ne_of_gt hgen (congrArg gen h))

/-! ### Cumulative Generations `T_α` and Generations `S_α` -/

/-- The cumulative generation `T_α = {x | gen x < α}`. -/
@[ext]
structure Total (α : Ordinal.{u}) : Type (u + 1) where
  /-- The underlying Conway number. -/
  val : SurrealNumber.{u}
  /-- Witness that `gen val < α`. -/
  gen_lt : gen val < α

noncomputable instance instLinearOrderTotal (α : Ordinal.{u}) : LinearOrder (Total α) :=
  LinearOrder.lift' Total.val (fun _ _ h ↦ Total.ext h)

/-- Every cumulative generation `Total α` is `Small.{u}` because its elements inject into
`rawLeft (topRaw α)`. -/
instance instSmallTotal (α : Ordinal.{u}) : Small.{u} (Total α) := by
  have hrep : ∀ w : Total α, ∃ z ∈ SurrealRaw.rawLeft (SurrealRaw.topRaw α),
      ∃ (hz : z.IsValid), mk z hz = w.val := by
    intro w
    rcases w with ⟨s, hs⟩
    induction s using ind with
    | h a ha =>
      obtain ⟨z, hz_top, haz⟩ :=
        SurrealRaw.memLeft_iff.mp ((SurrealRaw.topRaw_properties α).2 a ha hs)
      have hzv : z.IsValid := (SurrealRaw.isValid_congr haz).mp ha
      exact ⟨z, hz_top, hzv, mk_eq_mk.mpr (SurrealRaw.equivCut_symm haz)⟩
  choose f hf_top hf_val hf_eq using hrep
  refine small_of_injective (f := fun w : Total α ↦ (⟨f w, hf_top w⟩ :
    SurrealRaw.rawLeft (SurrealRaw.topRaw α))) ?_
  intro w₁ w₂ h
  have h1 : f w₁ = f w₂ := congrArg Subtype.val h
  apply Total.ext
  rw [← hf_eq w₁, ← hf_eq w₂]
  exact mk_eq_mk.mpr (h1 ▸ SurrealRaw.equivCut_refl _)

/-- The `α`-th generation `S_α = {x | gen x = α}`. -/
@[ext]
structure Gen (α : Ordinal.{u}) : Type (u + 1) where
  /-- The underlying Conway number. -/
  val : SurrealNumber.{u}
  /-- Witness that `gen val = α`. -/
  gen_eq : gen val = α

noncomputable instance instLinearOrderGen (α : Ordinal.{u}) : LinearOrder (Gen α) :=
  LinearOrder.lift' Gen.val (fun _ _ h ↦ Gen.ext h)

/-- The left set `A ⊆ T_{g(x)}` of a Conway number `x = (A | B)`. -/
def leftSet (x : SurrealNumber.{u}) : Set (Total (gen x)) :=
  {w | w.val ≤ x}

/-- The right set `B ⊆ T_{g(x)}` of a Conway number `x = (A | B)`. -/
def rightSet (x : SurrealNumber.{u}) : Set (Total (gen x)) :=
  {w | x < w.val}

theorem mem_leftSet_iff {x : SurrealNumber.{u}} {w : Total (gen x)} :
    w ∈ leftSet x ↔ w.val ≤ x :=
  Iff.rfl

theorem mem_rightSet_iff {x : SurrealNumber.{u}} {w : Total (gen x)} :
    w ∈ rightSet x ↔ x < w.val :=
  Iff.rfl

/-- Every Conway number `x` defines a Dedekind partition cut `cutOf x : Cut (Total (gen x))`. -/
def cutOf (x : SurrealNumber.{u}) : Cut (Total (gen x)) where
  left := leftSet x
  right := rightSet x
  le_of_mem a ha b hb := by
    change a.val ≤ b.val
    exact le_of_lt (lt_of_le_of_lt (ha : a.val ≤ x) (hb : x < b.val))
  disjoint := Set.disjoint_left.mpr (fun w ha hb ↦ by
    change w.val ≤ x at ha
    change x < w.val at hb
    exact not_lt_of_ge ha hb)
  union_eq := by
    ext w
    simp only [Set.mem_union, leftSet, rightSet, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact le_or_gt w.val x

@[simp]
theorem cutOf_left (x : SurrealNumber.{u}) : (cutOf x).left = leftSet x := by
  rfl

@[simp]
theorem cutOf_right (x : SurrealNumber.{u}) : (cutOf x).right = rightSet x := by
  rfl

theorem mem_cutOf_left_iff {x : SurrealNumber.{u}} {w : Total (gen x)} :
    w ∈ (cutOf x).left ↔ w.val ≤ x := by
  rfl

theorem mem_cutOf_right_iff {x : SurrealNumber.{u}} {w : Total (gen x)} :
    w ∈ (cutOf x).right ↔ x < w.val := by
  rfl

/-- Constructs the unique Conway number in `Gen α` corresponding to a cut `c : Cut (Total α)`. -/
noncomputable def ofCut (α : Ordinal.{u}) (c : Cut (Total α)) : Gen α := by
  let emb : Total α → SurrealRaw.{u} := fun w ↦ (out w.val).1
  have hemb_mk : ∀ w : Total α, mk (emb w) (out w.val).2 = w.val :=
    fun w ↦ mk_out w.val
  have hemb_gen : ∀ w : Total α, (emb w).gen < α :=
    fun w ↦ (congrArg gen (hemb_mk w)).trans_lt w.gen_lt
  let L : Set SurrealRaw.{u} := emb '' c.left
  have hv : (SurrealRaw.mkOfSet α L).IsValid := by
    rw [SurrealRaw.isValid_iff, SurrealRaw.rawLeft_mkOfSet, SurrealRaw.gen_mkOfSet]
    refine ⟨?_, ?_⟩
    · rintro _ ⟨w, _, rfl⟩
      exact ⟨hemb_gen w, (out w.val).2⟩
    · rintro z _ hlt hzv ⟨u, hu, rfl⟩ hzw
      let z' : Total α := ⟨mk z hzv, hlt⟩
      have hz'u : z' ≤ u := by
        change mk z hzv ≤ u.val
        rw [← hemb_mk u]
        exact mk_le_mk.mpr hzw
      have hz'_mem : z' ∈ c.left := c.mem_left_of_le hu hz'u
      rw [SurrealRaw.memLeft_iff, SurrealRaw.rawLeft_mkOfSet]
      refine ⟨emb z', ⟨z', hz'_mem, rfl⟩, ?_⟩
      exact mk_eq_mk.mp (hemb_mk z').symm
  exact ⟨mk (SurrealRaw.mkOfSet α L) hv, SurrealRaw.gen_mkOfSet α L⟩

@[simp]
theorem gen_ofCut (α : Ordinal.{u}) (c : Cut (Total α)) : gen (ofCut α c).val = α :=
  (ofCut α c).gen_eq

theorem mem_leftSet_ofCut_iff (α : Ordinal.{u}) (c : Cut (Total α)) (w : Total α) :
    w.val ≤ (ofCut α c).val ↔ w ∈ c.left := by
  let emb : Total α → SurrealRaw.{u} := fun u ↦ (out u.val).1
  have hemb_mk : ∀ u : Total α, mk (emb u) (out u.val).2 = u.val :=
    fun u ↦ mk_out u.val
  have hemb_gen : ∀ u : Total α, (emb u).gen < α :=
    fun u ↦ (congrArg gen (hemb_mk u)).trans_lt u.gen_lt
  have hlt_mk : (emb w).gen < (SurrealRaw.mkOfSet α (emb '' c.left)).gen := by
    rw [SurrealRaw.gen_mkOfSet]
    exact hemb_gen w
  change w.val ≤ mk (SurrealRaw.mkOfSet α (emb '' c.left)) _ ↔ w ∈ c.left
  rw [← hemb_mk w, mk_le_mk, SurrealRaw.leRaw_of_lt hlt_mk, SurrealRaw.memLeft_iff,
    SurrealRaw.rawLeft_mkOfSet]
  constructor
  · rintro ⟨_, ⟨u, hu, rfl⟩, hwu⟩
    have heq : w = u := Total.ext ((hemb_mk w).symm.trans ((mk_eq_mk.mpr hwu).trans (hemb_mk u)))
    rwa [heq]
  · intro hw
    exact ⟨emb w, ⟨w, hw, rfl⟩, SurrealRaw.equivCut_refl _⟩

/-- Order isomorphism between `Gen α` (`S_α`) and `Cut (Total α)` (`C(T_α)`). -/
noncomputable def genCutIso (α : Ordinal.{u}) : Gen α ≃o Cut (Total α) where
  toFun x :=
    { left := {w | w.val ≤ x.val}
      right := {w | x.val < w.val}
      le_of_mem := fun a ha b hb ↦ by
        change a.val ≤ b.val
        exact le_of_lt (lt_of_le_of_lt (ha : a.val ≤ x.val) (hb : x.val < b.val))
      disjoint := Set.disjoint_left.mpr (fun w ha hb ↦ by
        change w.val ≤ x.val at ha
        change x.val < w.val at hb
        exact not_lt_of_ge ha hb)
      union_eq := by
        ext w
        simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        exact le_or_gt w.val x.val }
  invFun := ofCut α
  left_inv x := by
    apply Gen.ext
    refine ext_of_gen_eq ((gen_ofCut α _).trans x.gen_eq.symm) (fun w hw ↦ ?_)
    let w' : Total α := ⟨w, gen_ofCut α _ ▸ hw⟩
    exact mem_leftSet_ofCut_iff α _ w'
  right_inv c := by
    ext w
    · exact mem_leftSet_ofCut_iff α c w
    · rw [Cut.mem_right_iff_notMem_left]
      change ¬ (w.val ≤ (ofCut α c).val) ↔ w ∈ c.right
      rw [mem_leftSet_ofCut_iff, Cut.mem_right_iff_notMem_left]
  map_rel_iff' {x y} := by
    change ({w : Total α | w.val ≤ x.val} ⊆ {w : Total α | w.val ≤ y.val}) ↔ x.val ≤ y.val
    constructor
    · intro hsub
      induction x with
      | mk sx hgx =>
        induction y with
        | mk sy hgy =>
          induction sx using ind with
          | h a ha =>
            induction sy using ind with
            | h b hb =>
              rw [mk_le_mk, SurrealRaw.leRaw_of_eq (hgx.trans hgy.symm)]
              intro z hz
              have hlt := SurrealRaw.gen_lt_of_mem_rawLeft ha hz
              have hzv := SurrealRaw.isValid_of_mem_rawLeft ha hz
              let w : Total α := ⟨mk z hzv, lt_of_lt_of_eq hlt hgx⟩
              have hwx : w.val ≤ mk a ha :=
                mk_le_mk.mpr ((SurrealRaw.leRaw_of_lt hlt).mpr
                  (SurrealRaw.memLeft_of_mem_rawLeft hz))
              have hwy : w.val ≤ mk b hb :=
                @hsub w (show w.val ≤ mk a ha from hwx)
              exact (SurrealRaw.leRaw_of_lt (lt_of_lt_of_eq hlt (hgx.trans hgy.symm))).mp
                (mk_le_mk.mp hwy)
    · intro hxy w hwx
      exact le_trans hwx hxy

private noncomputable def amalgamToTotalSuccFun (α : Ordinal.{u}) :
    Amalgam (Total α) → Total (α + 1)
  | .ofEl w => ⟨w.val, lt_trans w.gen_lt (Order.lt_add_one_iff.mpr le_rfl)⟩
  | .ofCut c => ⟨(ofCut α c).val, by rw [gen_ofCut]; exact Order.lt_add_one_iff.mpr le_rfl⟩

private noncomputable def totalSuccToAmalgamFun (α : Ordinal.{u}) (w : Total (α + 1)) :
    Amalgam (Total α) := by
  classical
  exact if h : gen w.val < α then Amalgam.ofEl ⟨w.val, h⟩
    else Amalgam.ofCut (genCutIso α ⟨w.val,
      le_antisymm (Order.lt_add_one_iff.mp w.gen_lt) (not_lt.mp h)⟩)

private noncomputable def amalgamTotalSuccIso (α : Ordinal.{u}) :
    Amalgam (Total α) ≃o Total (α + 1) where
  toFun := amalgamToTotalSuccFun α
  invFun := totalSuccToAmalgamFun α
  left_inv a := by
    cases a with
    | ofEl w =>
      dsimp only [amalgamToTotalSuccFun, totalSuccToAmalgamFun]
      rw [dite_eq_left_of_eq_true (eq_true w.gen_lt)]
    | ofCut c =>
      dsimp only [amalgamToTotalSuccFun, totalSuccToAmalgamFun]
      have hnot : ¬ gen (ofCut α c).val < α := by
        rw [gen_ofCut]
        exact lt_irrefl α
      rw [dite_eq_right_of_eq_false (eq_false hnot)]
      congr 1
      have hgen : gen (ofCut α c).val = α := gen_ofCut α c
      have hof : (⟨(ofCut α c).val, hgen⟩ : Gen α) = (genCutIso α).symm c :=
        Gen.ext rfl
      rw [hof, (genCutIso α).apply_symm_apply c]
  right_inv w := by
    dsimp only [totalSuccToAmalgamFun]
    by_cases h : gen w.val < α
    · rw [dite_eq_left_of_eq_true (eq_true h)]
      exact Total.ext rfl
    · rw [dite_eq_right_of_eq_false (eq_false h)]
      dsimp only [amalgamToTotalSuccFun]
      apply Total.ext
      dsimp only
      have hα : gen w.val = α := le_antisymm (Order.lt_add_one_iff.mp w.gen_lt) (not_lt.mp h)
      rw [show (ofCut α (genCutIso α ⟨w.val, _⟩)).val =
          ((genCutIso α).symm (genCutIso α ⟨w.val, hα⟩)).val from rfl,
        (genCutIso α).symm_apply_apply]
  map_rel_iff' {a b} := by
    cases a with
    | ofEl x =>
      cases b with
      | ofEl y =>
        change x ≤ y ↔ Amalgam.ofEl x ≤ Amalgam.ofEl y
        exact (@Amalgam.ofEl_le_ofEl_iff (Total α) _ x y).symm
      | ofCut c =>
        change x.val ≤ (ofCut α c).val ↔ Amalgam.ofEl x ≤ Amalgam.ofCut c
        rw [mem_leftSet_ofCut_iff α c x, Amalgam.ofEl_le_ofCut_iff]
    | ofCut c =>
      cases b with
      | ofEl y =>
        change (ofCut α c).val ≤ y.val ↔ Amalgam.ofCut c ≤ Amalgam.ofEl y
        rw [Amalgam.ofCut_le_ofEl_iff, Cut.mem_right_iff_notMem_left, ← mem_leftSet_ofCut_iff α c y]
        have hne : (ofCut α c).val ≠ y.val := fun heq ↦ by
          have hg := congrArg gen heq
          rw [gen_ofCut] at hg
          exact (ne_of_gt y.gen_lt) hg
        exact ⟨fun hle hle' ↦ hne (le_antisymm hle hle'),
          fun hnot ↦ le_of_lt (lt_of_not_ge hnot)⟩
      | ofCut c₂ =>
        change (ofCut α c).val ≤ (ofCut α c₂).val ↔ Amalgam.ofCut c ≤ Amalgam.ofCut c₂
        rw [Amalgam.ofCut_le_ofCut_iff]
        exact (genCutIso α).symm.map_rel_iff

/-- Order isomorphism `Total (α + 1) ≃o Amalgam (Total α)` exhibiting `T_{α + 1} = T_α ∪ S_α`
as the amalgamation of `Total α` and `Cut (Total α)` (`Conway.tex` lines 241–245, 351, 355). -/
noncomputable def totalSuccAmalgamIso (α : Ordinal.{u}) : Total (α + 1) ≃o Amalgam (Total α) :=
  (amalgamTotalSuccIso α).symm

@[simp]
theorem totalSuccAmalgamIso_symm_ofEl (α : Ordinal.{u}) (w : Total α) :
    ((totalSuccAmalgamIso α).symm (Amalgam.ofEl w)).val = w.val := by
  rfl

@[simp]
theorem totalSuccAmalgamIso_symm_ofCut (α : Ordinal.{u}) (c : Cut (Total α)) :
    ((totalSuccAmalgamIso α).symm (Amalgam.ofCut c)).val = (ofCut α c).val := by
  rfl

theorem totalSuccAmalgamIso_symm_elEmbedding (α : Ordinal.{u}) (w : Total α) :
    ((totalSuccAmalgamIso α).symm (Amalgam.elEmbedding w)).val = w.val := by
  rw [Amalgam.elEmbedding_apply, totalSuccAmalgamIso_symm_ofEl]

theorem totalSuccAmalgamIso_symm_cutEmbedding_genCutIso (α : Ordinal.{u}) (x : Gen α) :
    ((totalSuccAmalgamIso α).symm (Amalgam.cutEmbedding (genCutIso α x))).val = x.val := by
  rw [Amalgam.cutEmbedding_apply, totalSuccAmalgamIso_symm_ofCut]
  change ((genCutIso α).symm (genCutIso α x)).val = x.val
  rw [(genCutIso α).symm_apply_apply]

theorem totalSuccAmalgamIso_of_lt {α : Ordinal.{u}} (w : Total (α + 1)) (h : gen w.val < α) :
    totalSuccAmalgamIso α w = Amalgam.ofEl ⟨w.val, h⟩ := by
  change totalSuccToAmalgamFun α w = _
  dsimp only [totalSuccToAmalgamFun]
  exact dite_eq_left_of_eq_true (eq_true h)

theorem totalSuccAmalgamIso_of_eq {α : Ordinal.{u}} (w : Total (α + 1)) (h : gen w.val = α) :
    totalSuccAmalgamIso α w = Amalgam.ofCut (genCutIso α ⟨w.val, h⟩) := by
  change totalSuccToAmalgamFun α w = _
  dsimp only [totalSuccToAmalgamFun]
  exact dite_eq_right_of_eq_false (eq_false (not_lt_of_ge (le_of_eq h.symm)))

/-! ### Negation Instance and Order-Reversal Properties (Section 3) -/

/-- Negation `-x` on `SurrealNumber.{u}` defined recursively by `-(A | B) = (-B | -A)`. -/
noncomputable instance instNeg : Neg SurrealNumber.{u} where
  neg := lift (fun x ↦
    mk (SurrealRaw.negRaw x.1) ((SurrealRaw.negRaw_properties x.1.gen).1 x.1 le_rfl x.2))
    (fun x y hxy ↦ mk_eq_mk.mpr ((SurrealRaw.negRaw_properties (max x.1.gen y.1.gen)).2.1
      x.1 y.1 (le_max_left _ _) (le_max_right _ _) x.2 y.2 hxy))

@[simp]
theorem gen_neg (x : SurrealNumber.{u}) : gen (-x) = gen x := by
  exact ind (fun a _ ↦ SurrealRaw.gen_negRaw a) x

noncomputable instance instInvolutiveNeg : InvolutiveNeg SurrealNumber.{u} where
  neg_neg x := by
    exact ind (fun a ha ↦ by
      change mk (SurrealRaw.negRaw (SurrealRaw.negRaw a)) _ = mk a ha
      exact mk_eq_mk.mpr ((SurrealRaw.negRaw_properties a.gen).2.2.1 a le_rfl ha)) x

/-- Negation reverses the order: `-y ≤ -x ↔ x ≤ y`. -/
theorem neg_le_neg_iff {x y : SurrealNumber.{u}} : -y ≤ -x ↔ x ≤ y := by
  refine ind (fun a ha ↦ ind (fun b hb ↦ ?_) y) x
  exact ((SurrealRaw.negRaw_properties (max a.gen b.gen)).2.2.2 a b
    (le_max_left _ _) (le_max_right _ _) ha hb).symm

/-- Negation reverses the strict order: `-y < -x ↔ x < y`. -/
theorem neg_lt_neg_iff {x y : SurrealNumber.{u}} : -y < -x ↔ x < y := by
  simp only [lt_iff_le_not_ge, neg_le_neg_iff]

/-- Left-cut characterization of negation: `w ≤ -x ↔ x ≤ -w`. -/
theorem le_neg_iff_le_neg {w x : SurrealNumber.{u}} : w ≤ -x ↔ x ≤ -w := by
  calc
    w ≤ -x ↔ -(-x) ≤ -w := neg_le_neg_iff.symm
    _ ↔ x ≤ -w := by rw [neg_neg]

/-! ### Explicit Generations 0, 1, and 2 (Sections 2 & 3) -/

/-- The unique number `0 = (∅ | ∅)` of generation `0`. -/
noncomputable def zero : SurrealNumber.{u} :=
  (ofCut 0 (Cut.ofIsLowerSet ∅ isLowerSet_empty)).val

noncomputable instance instZero : Zero SurrealNumber.{u} where
  zero := zero

@[simp]
theorem gen_zero : gen (0 : SurrealNumber.{u}) = 0 :=
  gen_ofCut 0 (Cut.ofIsLowerSet ∅ isLowerSet_empty)

/-- Every number `x` of generation `0` equals `0`. -/
theorem eq_zero_of_gen_eq_zero {x : SurrealNumber.{u}} (hx : gen x = 0) : x = 0 := by
  refine ext_of_gen_eq (hx.trans gen_zero.symm) (fun w hw ↦ ?_)
  rw [hx] at hw
  exact False.elim (not_lt_zero hw)

/-- `-0 = 0` (`Conway.tex` line 397). -/
theorem neg_zero : -(0 : SurrealNumber.{u}) = 0 :=
  eq_zero_of_gen_eq_zero ((gen_neg 0).trans gen_zero)

/-- The number `1 = ({0} | ∅)` of generation `1`. -/
noncomputable def one : SurrealNumber.{u} :=
  (ofCut 1 (Cut.ofIsLowerSet Set.univ isLowerSet_univ)).val

noncomputable instance instOne : One SurrealNumber.{u} where
  one := one

@[simp]
theorem gen_one : gen (1 : SurrealNumber.{u}) = 1 :=
  gen_ofCut 1 (Cut.ofIsLowerSet Set.univ isLowerSet_univ)

theorem zero_lt_one : (0 : SurrealNumber.{u}) < 1 := by
  refine lt_of_le_of_gen_lt (by simp) ?_
  exact (mem_leftSet_ofCut_iff 1 (Cut.ofIsLowerSet Set.univ isLowerSet_univ)
    ⟨0, by simp⟩).mpr (by rw [Cut.left_ofIsLowerSet]; exact Set.mem_univ _)

/-- The number `-1 = (∅ | {0})` of generation `1` (`Conway.tex` lines 371, 397). -/
noncomputable def negOne : SurrealNumber.{u} :=
  (ofCut 1 (Cut.ofIsLowerSet ∅ isLowerSet_empty)).val

@[simp]
theorem gen_negOne : gen (negOne : SurrealNumber.{u}) = 1 :=
  gen_ofCut 1 (Cut.ofIsLowerSet ∅ isLowerSet_empty)

theorem negOne_eq_neg_one : (negOne : SurrealNumber.{u}) = -1 := by
  refine ext_of_gen_eq (by simp) (fun w hw ↦ ?_)
  rw [gen_negOne, Order.lt_one_iff] at hw
  have hw0 : w = 0 := eq_zero_of_gen_eq_zero hw
  subst hw0
  constructor
  · intro h0
    have hmem := (mem_leftSet_ofCut_iff 1 (Cut.ofIsLowerSet ∅ isLowerSet_empty)
      ⟨0, by simp⟩).mp h0
    rw [Cut.left_ofIsLowerSet] at hmem
    exact False.elim hmem
  · intro h0
    rw [le_neg_iff_le_neg, neg_zero] at h0
    exact False.elim (not_lt_of_ge h0 zero_lt_one)

theorem negOne_lt_zero : (negOne : SurrealNumber.{u}) < 0 := by
  rw [negOne_eq_neg_one]
  simpa only [neg_zero] using neg_lt_neg_iff.mpr zero_lt_one

private theorem ord_one_lt_two : (1 : Ordinal.{u}) < 2 := by
  exact_mod_cast (by decide : (1 : ℕ) < 2)

/-- The number `2 = ({-1, 0, 1} | ∅)` of generation `2` (`Conway.tex` line 377). -/
noncomputable def two : SurrealNumber.{u} :=
  (ofCut 2 (Cut.ofIsLowerSet Set.univ isLowerSet_univ)).val

@[simp]
theorem gen_two : gen (two : SurrealNumber.{u}) = 2 :=
  gen_ofCut 2 (Cut.ofIsLowerSet Set.univ isLowerSet_univ)

theorem one_lt_two : (1 : SurrealNumber.{u}) < two := by
  refine lt_of_le_of_gen_lt (by rw [gen_one, gen_two]; exact ord_one_lt_two) ?_
  exact (mem_leftSet_ofCut_iff 2 (Cut.ofIsLowerSet Set.univ isLowerSet_univ)
    ⟨1, by rw [gen_one]; exact ord_one_lt_two⟩).mpr
      (by rw [Cut.left_ofIsLowerSet]; exact Set.mem_univ _)

private noncomputable def halfCut : Cut (Total 2) :=
  Cut.ofIsLowerSet {w : Total 2 | w.val ≤ 0}
    (by intro a b hba (ha : a.val ≤ 0); exact show b.val ≤ 0 from le_trans hba ha :
      IsLowerSet {w : Total 2 | w.val ≤ 0})

private theorem mem_halfCut_iff (w : Total 2) : w ∈ halfCut.left ↔ w.val ≤ 0 := by
  have h := Cut.left_ofIsLowerSet {w : Total 2 | w.val ≤ 0}
    (by intro a b hba (ha : a.val ≤ 0); exact show b.val ≤ 0 from le_trans hba ha)
  change w ∈ (Cut.ofIsLowerSet {w : Total 2 | w.val ≤ 0} _).left ↔ w.val ≤ 0
  rw [h]
  rfl

/-- The number `1/2 = ({-1, 0} | {1})` of generation `2` (`Conway.tex` lines 377–380). -/
noncomputable def half : SurrealNumber.{u} :=
  (ofCut 2 halfCut).val

@[simp]
theorem gen_half : gen (half : SurrealNumber.{u}) = 2 :=
  gen_ofCut 2 halfCut

theorem zero_lt_half : (0 : SurrealNumber.{u}) < half := by
  refine lt_of_le_of_gen_lt (by simp) ?_
  exact (mem_leftSet_ofCut_iff 2 halfCut ⟨0, by simp⟩).mpr
    ((mem_halfCut_iff _).mpr le_rfl)

theorem half_lt_one : (half : SurrealNumber.{u}) < 1 := by
  by_contra h1
  push Not at h1
  have hmem := (mem_halfCut_iff _).mp
    ((mem_leftSet_ofCut_iff 2 halfCut ⟨1, by rw [gen_one]; exact ord_one_lt_two⟩).mp h1)
  exact not_lt_of_ge hmem zero_lt_one

/-- The number `-1/2 = ({-1} | {0, 1})` of generation `2` (`Conway.tex` lines 377–380). -/
noncomputable def negHalf : SurrealNumber.{u} := -half

@[simp]
theorem gen_negHalf : gen (negHalf : SurrealNumber.{u}) = 2 :=
  (gen_neg half).trans gen_half

/-- The number `-2 = (∅ | {-1, 0, 1})` of generation `2` (`Conway.tex` lines 377, 397). -/
noncomputable def negTwo : SurrealNumber.{u} :=
  (ofCut 2 (Cut.ofIsLowerSet ∅ isLowerSet_empty)).val

@[simp]
theorem gen_negTwo : gen (negTwo : SurrealNumber.{u}) = 2 :=
  gen_ofCut 2 (Cut.ofIsLowerSet ∅ isLowerSet_empty)

theorem negTwo_eq_neg_two : (negTwo : SurrealNumber.{u}) = -two := by
  refine ext_of_gen_eq (by simp) (fun w hw ↦ ?_)
  rw [gen_negTwo] at hw
  constructor
  · intro h
    have hmem := (mem_leftSet_ofCut_iff 2 (Cut.ofIsLowerSet ∅ isLowerSet_empty) ⟨w, hw⟩).mp h
    rw [Cut.left_ofIsLowerSet] at hmem
    exact False.elim hmem
  · intro h
    rw [le_neg_iff_le_neg] at h
    have hwtwo : -w ≤ two :=
      (mem_leftSet_ofCut_iff 2 (Cut.ofIsLowerSet Set.univ isLowerSet_univ)
        ⟨-w, by rwa [gen_neg]⟩).mpr (by rw [Cut.left_ofIsLowerSet]; exact Set.mem_univ _)
    have heq : -w = two := le_antisymm hwtwo h
    have hgen_eq : gen (-w) = gen two := congrArg gen heq
    rw [gen_neg, gen_two] at hgen_eq
    exact False.elim (ne_of_lt hw hgen_eq)

/-- Complete strict ordering of generations 0, 1, and 2 (`Conway.tex` line 380):
`-2 < -1 < -1/2 < 0 < 1/2 < 1 < 2`. -/
theorem gen_le_two_chain :
    (negTwo : SurrealNumber.{u}) < negOne ∧
    negOne < negHalf ∧
    negHalf < 0 ∧
    (0 : SurrealNumber.{u}) < half ∧
    half < 1 ∧
    (1 : SurrealNumber.{u}) < two := by
  refine ⟨?_, ?_, ?_, zero_lt_half, half_lt_one, one_lt_two⟩
  · rw [negTwo_eq_neg_two, negOne_eq_neg_one]
    exact neg_lt_neg_iff.mpr one_lt_two
  · rw [negOne_eq_neg_one, negHalf]
    exact neg_lt_neg_iff.mpr half_lt_one
  · rw [negHalf]
    simpa only [neg_zero] using neg_lt_neg_iff.mpr zero_lt_half

/-! ### Ordinal Embedding and Cofinality (Section 3, Remark) -/

/-- Canonical order embedding `Ordinal.{u} ↪o SurrealNumber.{u}` sending `α` to the greatest
element `(T_α | ∅)` of generation `α` (`Conway.tex` line 401). -/
noncomputable def ordinalToSurreal : Ordinal.{u} ↪o SurrealNumber.{u} where
  toFun α := (ofCut α (Cut.ofIsLowerSet Set.univ isLowerSet_univ)).val
  inj' α β h := by
    have hg := congrArg gen h
    simpa [gen_ofCut] using hg
  map_rel_iff' {α β} := by
    constructor
    · intro hle
      by_contra hlt
      push Not at hlt
      let xα := (ofCut α (Cut.ofIsLowerSet Set.univ isLowerSet_univ)).val
      let xβ := (ofCut β (Cut.ofIsLowerSet Set.univ isLowerSet_univ)).val
      have hmem : xβ ≤ xα :=
        (mem_leftSet_ofCut_iff α (Cut.ofIsLowerSet Set.univ isLowerSet_univ)
          ⟨xβ, (gen_ofCut β _).trans_lt hlt⟩).mpr
            (by rw [Cut.left_ofIsLowerSet]; exact Set.mem_univ _)
      have heq : xα = xβ := le_antisymm hle hmem
      have hg : α = β := by simpa [xα, xβ, gen_ofCut] using congrArg gen heq
      exact ne_of_gt hlt hg
    · intro hab
      rcases eq_or_lt_of_le hab with rfl | hlt
      · exact le_rfl
      · exact (mem_leftSet_ofCut_iff β (Cut.ofIsLowerSet Set.univ isLowerSet_univ)
          ⟨(ofCut α (Cut.ofIsLowerSet Set.univ isLowerSet_univ)).val,
            (gen_ofCut α _).trans_lt hlt⟩).mpr
              (by rw [Cut.left_ofIsLowerSet]; exact Set.mem_univ _)

@[simp]
theorem gen_ordinalToSurreal (α : Ordinal.{u}) : gen (ordinalToSurreal α) = α :=
  gen_ofCut α (Cut.ofIsLowerSet Set.univ isLowerSet_univ)

@[simp]
theorem ordinalToSurreal_zero : ordinalToSurreal (0 : Ordinal.{u}) = 0 :=
  eq_zero_of_gen_eq_zero (gen_ordinalToSurreal 0)

@[simp]
theorem ordinalToSurreal_one : ordinalToSurreal (1 : Ordinal.{u}) = 1 := by
  refine ext_of_gen_eq ((gen_ordinalToSurreal 1).trans gen_one.symm) (fun w hw ↦ ?_)
  rw [gen_ordinalToSurreal, Order.lt_one_iff] at hw
  have hw0 : w = 0 := eq_zero_of_gen_eq_zero hw
  subst hw0
  have h01 : (0 : SurrealNumber.{u}) < ordinalToSurreal 1 := by
    rw [← ordinalToSurreal_zero]
    exact ordinalToSurreal.lt_iff_lt.mpr _root_.zero_lt_one
  exact iff_of_true (le_of_lt h01) (le_of_lt zero_lt_one)

/-- Every number `x` of generation `≤ α` satisfies `x ≤ ordinalToSurreal α`. -/
theorem le_ordinalToSurreal_of_gen_le {x : SurrealNumber.{u}} {α : Ordinal.{u}}
    (hx : gen x ≤ α) : x ≤ ordinalToSurreal α := by
  rcases lt_or_eq_of_le hx with hlt | rfl
  · exact (mem_leftSet_ofCut_iff α (Cut.ofIsLowerSet Set.univ isLowerSet_univ)
      ⟨x, hlt⟩).mpr (by rw [Cut.left_ofIsLowerSet]; exact Set.mem_univ _)
  · by_contra hnot
    push Not at hnot
    let gx : Gen (gen x) := ⟨x, rfl⟩
    let gtop : Gen (gen x) := ⟨ordinalToSurreal (gen x), gen_ordinalToSurreal (gen x)⟩
    have hsub : (genCutIso (gen x) gx).left ⊆ (genCutIso (gen x) gtop).left := by
      intro w _
      change w.val ≤ (ofCut (gen x) (Cut.ofIsLowerSet Set.univ isLowerSet_univ)).val
      exact (mem_leftSet_ofCut_iff (gen x) (Cut.ofIsLowerSet Set.univ isLowerSet_univ) w).mpr
        (by rw [Cut.left_ofIsLowerSet]; exact Set.mem_univ _)
    have hle : x ≤ ordinalToSurreal (gen x) :=
      (genCutIso (gen x)).map_rel_iff.mp hsub
    exact not_lt_of_ge hle hnot

/-- Every number `x` of generation `≤ α` lies in the closed interval `[-α, α]`
(`Conway.tex` line 405). -/
theorem mem_closedInterval_ordinalToSurreal {x : SurrealNumber.{u}} {α : Ordinal.{u}}
    (hx : gen x ≤ α) :
    x ∈ closedInterval (-ordinalToSurreal α) (ordinalToSurreal α) := by
  rw [mem_closedInterval_iff]
  refine ⟨?_, le_ordinalToSurreal_of_gen_le hx⟩
  have hrev : -ordinalToSurreal α ≤ x ↔ -x ≤ ordinalToSurreal α := by
    rw [← neg_le_neg_iff, neg_neg]
  rw [hrev]
  exact le_ordinalToSurreal_of_gen_le ((gen_neg x).trans_le hx)

/-- Every element of generation `α` lies between `-ordinalToSurreal α` (least element `(∅ | T_α)`)
and `ordinalToSurreal α` (greatest element `(T_α | ∅)`). -/
theorem ordinalToSurreal_extremal {α : Ordinal.{u}} {x : SurrealNumber.{u}} (hx : gen x = α) :
    -ordinalToSurreal α ≤ x ∧ x ≤ ordinalToSurreal α :=
  mem_closedInterval_iff.mp (mem_closedInterval_ordinalToSurreal (le_of_eq hx))

/-- The image of `Ordinal.{u}` and the whole class `SurrealNumber.{u}` are mutually cofinal
(`Conway.tex` lines 332, 401). -/
theorem mutuallyCofinal_range_ordinalToSurreal :
    MutuallyCofinal (Set.range (ordinalToSurreal : Ordinal.{u} → SurrealNumber.{u})) Set.univ := by
  rw [mutuallyCofinal_iff, isCofinalTo_iff, isCofinalTo_iff]
  refine ⟨fun x _ ↦ ⟨x, Set.mem_univ x, le_rfl⟩, fun x _ ↦ ?_⟩
  exact ⟨ordinalToSurreal (gen x), ⟨gen x, rfl⟩, le_ordinalToSurreal_of_gen_le le_rfl⟩

/-- The class `SurrealNumber.{u}` is not `Small.{u}` (a proper class rather than a set;
`Conway.tex` lines 187, 866). -/
theorem not_small_surrealNumber : ¬ Small.{u} SurrealNumber.{u} := by
  intro hsmall
  let g : Ordinal.{u} → @Shrink.{u} SurrealNumber.{u} hsmall :=
    fun α ↦ @equivShrink _ hsmall (ordinalToSurreal α)
  have hg_inj : Function.Injective g := fun α β h ↦
    ordinalToSurreal.injective ((@equivShrink _ hsmall).injective h)
  let invG : @Shrink.{u} SurrealNumber.{u} hsmall → Ordinal.{u} := fun t ↦ by
    classical
    exact if ht : ∃ α, g α = t then ht.choose else 0
  let μ : Ordinal.{u} := Order.succ (⨆ t, invG t)
  have hinvG_eq : invG (g μ) = μ := by
    classical
    have hex : ∃ α, g α = g μ := ⟨μ, rfl⟩
    change (if ht : ∃ α, g α = g μ then ht.choose else 0) = μ
    rw [dite_eq_left hex]
    exact hg_inj hex.choose_spec
  have hle : invG (g μ) ≤ ⨆ t, invG t := Ordinal.le_iSup invG (g μ)
  rw [hinvG_eq] at hle
  exact not_lt_of_ge hle (Order.lt_succ (⨆ t, invG t))

end SurrealNumber

end Papers.arxiv_2101_11790
