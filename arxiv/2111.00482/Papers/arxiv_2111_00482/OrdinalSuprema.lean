module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tom de Jong, Martín Hötzel Escardó, "On
   Small Types in Univalent Foundations", arXiv:2111.00482 (v5),
   https://arxiv.org/abs/2111.00482, DOI: https://doi.org/10.46298/lmcs-19(2:8)2023. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.SetTheory.Ordinal.Basic
public import Papers.arxiv_2111_00482.Prerequisites.SetTheory.Ordinal.ConstructiveOrdinal.Basic
public import Papers.arxiv_2111_00482.Prerequisites.SetTheory.Ordinal.ConstructiveOrdinal.Arithmetic
public import Papers.arxiv_2111_00482.LiftingAndTarski
public import Papers.arxiv_2111_00482.SetReplacement

/-!
# Small Suprema of Small Ordinals and Large Tarski (`arXiv:2111.00482v5`, §5 & §5.2)

This module formalizes Section 5.2 ("Small Suprema of Small Ordinals in Univalent Foundations")
and the §5 preamble / §5.1 closing counterexamples (falsity of Tarski's fixed point theorem,
infima duality, and Zorn's lemma for large locally small sup-lattices) of Tom de Jong and Martín
Hötzel Escardó, *On Small Types in Univalent Foundations* (`arXiv:2111.00482v5`), on top of the
canonical constructive ordinal carriers `ConstructiveOrdinal.ConstructivePreOrdinal` and
`ConstructiveOrdinal.ConstructiveOrd`:

- Canonical bridge from Mathlib's `WellOrder` and `Ordinal` into
  `ConstructiveOrdinal.ConstructivePreOrdinal` and `ConstructiveOrdinal.ConstructiveOrd`, with
  injectivity.
- Local $\mathcal{V}$-smallness and locally $\mathcal{V}$-small partial order on
  `ConstructiveOrdinal.ConstructiveOrd.{v}`, initial-segment order characterization, simulation
  characterization of the weak order, absence of maximal elements, and Burali-Forti impossibility
  of an isomorphism between `ConstructiveOrdinal.preOrdinal.{v}` and any universe-lifted small
  pre-ordinal.
- Two proofs that `ConstructiveOrdinal.ConstructiveOrd.{v}` has all $\mathcal{V}$-suprema: via
  small set quotients (`HasSmallSetQuotients`) and via set replacement (`SetReplacement`) with
  weakly constant factorization through `Trunc.lift`.
- Refutation of $\mathrm{Tarski's\text{-}Theorem}_{\mathcal{V},\mathcal{V}^+,\mathcal{V}}$ via
  `ConstructiveOrdinal.ConstructiveOrd.{v}` under small set quotients, under set replacement, and
  unconditionally via Lean's universe-preserving `Quotient`, together with the infima-duality and
  Zorn's-lemma counterexamples (`not_ord_hasAllInfima`, `not_zorn_locallySmall_supLattice`).

## Main declarations

- `Papers.arxiv_2111_00482.WellOrder.toConstructivePreOrdinal`
- `Papers.arxiv_2111_00482.Ordinal.toConstructiveOrd`
- `Papers.arxiv_2111_00482.Ordinal.toConstructiveOrd_injective`
- `Papers.arxiv_2111_00482.constructiveOrdLocallySmall`
- `Papers.arxiv_2111_00482.constructiveOrdPartialOrder`
- `Papers.arxiv_2111_00482.constructiveOrdLocallySmallOrder`
- `Papers.arxiv_2111_00482.mk_initSeg_lt_iff`
- `Papers.arxiv_2111_00482.simulationOfForallLT`
- `Papers.arxiv_2111_00482.exists_simulation_iff_forall_lt`
- `Papers.arxiv_2111_00482.constructiveOrd_le_iff_forall_lt`
- `Papers.arxiv_2111_00482.not_relIso_liftPre`
- `Papers.arxiv_2111_00482.no_maximal`, `Papers.arxiv_2111_00482.not_isMaximalEl`,
  `Papers.arxiv_2111_00482.not_exists_isMaximalEl`
- `Papers.arxiv_2111_00482.initSegEquivRel`, `Papers.arxiv_2111_00482.quotSupRelOmega`,
  `Papers.arxiv_2111_00482.quotSupPreOrdinal`,
  `Papers.arxiv_2111_00482.ord_hasSuprema_of_hasSmallSetQuotients`
- `Papers.arxiv_2111_00482.initSegMap`, `Papers.arxiv_2111_00482.mapImageInitSegEquiv`,
  `Papers.arxiv_2111_00482.fiberBoundMap_isWeaklyConstant`,
  `Papers.arxiv_2111_00482.imageSupPreOrdinal`,
  `Papers.arxiv_2111_00482.ord_hasSuprema_of_setReplacement`
- `Papers.arxiv_2111_00482.not_ord_hasAllInfima`,
  `Papers.arxiv_2111_00482.not_zorn_locallySmall_supLattice`,
  `Papers.arxiv_2111_00482.ordSupLatticeOfHasSuprema`,
  `Papers.arxiv_2111_00482.not_tarski_of_ord_supLattice`,
  `Papers.arxiv_2111_00482.not_tarski_of_hasSmallSetQuotients`,
  `Papers.arxiv_2111_00482.not_tarski_of_setReplacement`,
  `Papers.arxiv_2111_00482.leanSmallSetQuotient`,
  `Papers.arxiv_2111_00482.hasSmallSetQuotients_of_leanQuotient`,
  `Papers.arxiv_2111_00482.not_tarski_succ`

## Source correspondence

- Section 5.2 preamble (HoTT Book §10.3, Theorem 10.3.20, Lemma 10.3.21, Burali-Forti):
  `ConstructiveOrdinal.ConstructivePreOrdinal`, `ConstructiveOrdinal.initSeg`,
  `ConstructiveOrdinal.ConstructiveOrd`, `ConstructiveOrdinal.wf`,
  `ConstructiveOrdinal.preOrdinal`, `ConstructiveOrdinal.preOrdinalInitSegIso`,
  `WellOrder.toConstructivePreOrdinal`, `Ordinal.toConstructiveOrd`,
  `Ordinal.toConstructiveOrd_injective`, `constructiveOrdLocallySmall`, `no_maximal`,
  `not_isMaximalEl`, `not_exists_isMaximalEl`, `not_relIso_liftPre`.
- Lemma 5.5: `mk_initSeg_lt_iff` (recalling `ConstructiveOrdinal.mk_initSeg_lt_iff`).
- Definition 5.6 (Simulation): `ConstructiveOrdinal.Simulation`,
  `ConstructiveOrdinal.Simulation.injective`, `ConstructiveOrdinal.Simulation.subsingleton`,
  `ConstructiveOrdinal.Simulation.initSeg`, `ConstructiveOrdinal.Simulation.initSegIso`.
- Lemma 5.7: `simulationOfForallLT`, `exists_simulation_iff_forall_lt`,
  `constructiveOrd_le_iff_forall_lt`, `constructiveOrdPartialOrder`,
  `constructiveOrdLocallySmallOrder`.
- Theorem 5.8 (extending HoTT Book Lemma 10.3.22, using small set quotients):
  `initSegEquivRel`, `quotSupRelOmega`, `quotSupPreOrdinal`, `quotSupPreOrdinal_sim`,
  `quotSupDesc`, `quotSupPreOrdinal_le`, `ord_hasSuprema_of_hasSmallSetQuotients`.
- Theorem 5.9 (alternative proof using set replacement and Kraus et al. Theorem 5.4):
  `initSegMap`, `mapImageInitSegEquiv`, `fiberBoundMap`, `fiberBoundMap_isWeaklyConstant`,
  `mapImageBoundMap`, `imageSupPreOrdinal`, `imageSupPreOrdinal_sim`, `imageSupPreOrdinal_le`,
  `ord_hasSuprema_of_setReplacement`.
- Section 5 preamble & Section 5.1 closing counterexamples (`Tarski's-Theorem`, Zorn's lemma,
  infima duality): `not_ord_hasAllInfima`, `not_zorn_locallySmall_supLattice`,
  `ordSupLatticeOfHasSuprema`, `not_tarski_of_ord_supLattice`,
  `not_tarski_of_hasSmallSetQuotients`, `not_tarski_of_setReplacement`, `leanSmallSetQuotient`,
  `hasSmallSetQuotients_of_leanQuotient`, `not_tarski_succ`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2111_00482

open ConstructiveOrdinal (ConstructivePreOrdinal ConstructiveOrd)

universe v u t

/-! ### Bridge from Mathlib `WellOrder` and `Ordinal` -/

/-- Every Mathlib well-order `WellOrder.{v}` canonically defines a constructive pre-ordinal
`ConstructivePreOrdinal.{v}`, with extensionality derived from trichotomy and irreflexivity. -/
def WellOrder.toConstructivePreOrdinal (w : WellOrder.{v}) : ConstructivePreOrdinal.{v} where
  carrier := w.α
  lt := w.r
  trans h₁ h₂ := _root_.trans h₁ h₂
  ext {x y} h := by
    rcases trichotomous_of w.r x y with hxy | rfl | hyx
    · exact False.elim (irrefl_of w.r x ((h x).mpr hxy))
    · rfl
    · exact False.elim (irrefl_of w.r y ((h y).mp hyx))
  wf := w.wo.wf

/-- Canonical embedding of Mathlib's `Ordinal.{v}` into `ConstructiveOrd.{v}`. -/
def Ordinal.toConstructiveOrd : Ordinal.{v} → ConstructiveOrd.{v} :=
  Quotient.map WellOrder.toConstructivePreOrdinal fun _ _ ⟨e⟩ ↦ ⟨e⟩

/-- The canonical map `Ordinal.toConstructiveOrd` from Mathlib's `Ordinal.{v}` into
`ConstructiveOrd.{v}` is injective. -/
theorem Ordinal.toConstructiveOrd_injective : Function.Injective Ordinal.toConstructiveOrd.{v} :=
  fun o₁ o₂ h ↦
    Quotient.inductionOn₂ o₁ o₂ (fun _ _ h' ↦ Quotient.sound (ConstructiveOrdinal.exact h')) h

/-! ### Local Smallness, Order Characterization, Burali-Forti, and No Maximal Element -/

/-- $\Omega_{\mathcal{V}}$-valued equality relation on `ConstructiveOrd.{v}` given by relation
isomorphism of pre-ordinal representatives. -/
def constructiveOrdEqOmega : ConstructiveOrd.{v} → ConstructiveOrd.{v} → Omega.{v} :=
  Quotient.lift₂ (fun α β : ConstructivePreOrdinal.{v} ↦ Omega.ofType (α.lt ≃r β.lt))
    fun _ _ _ _ ⟨e₁⟩ ⟨e₂⟩ ↦
      Omega.ext ⟨fun ⟨e⟩ ↦ ⟨(e₁.symm.trans e).trans e₂⟩,
        fun ⟨e⟩ ↦ ⟨(e₁.trans e).trans e₂.symm⟩⟩

/-- $\Omega_{\mathcal{V}}$-valued weak order $\alpha \preceq \beta$ on `ConstructiveOrd.{v}` given
by existence of a simulation. -/
def constructiveOrdLeOmega : ConstructiveOrd.{v} → ConstructiveOrd.{v} → Omega.{v} :=
  Quotient.lift₂
    (fun α β : ConstructivePreOrdinal.{v} ↦ Omega.ofType (ConstructiveOrdinal.Simulation α β))
    fun _ _ _ _ ⟨e₁⟩ ⟨e₂⟩ ↦
      Omega.ext
        ⟨fun ⟨f⟩ ↦ ⟨((ConstructiveOrdinal.Simulation.ofRelIso e₂).comp f).comp
            (ConstructiveOrdinal.Simulation.ofRelIso e₁.symm)⟩,
         fun ⟨f⟩ ↦ ⟨((ConstructiveOrdinal.Simulation.ofRelIso e₂.symm).comp f).comp
            (ConstructiveOrdinal.Simulation.ofRelIso e₁)⟩⟩

/-- `ConstructiveOrd.{v}` is constructively locally $\mathcal{V}$-small, witnessed by relation
isomorphisms between pre-ordinals. -/
def constructiveOrdLocallySmall : LocallySmall.{v, v + 1} ConstructiveOrd.{v} := fun a b ↦
  ⟨(constructiveOrdEqOmega a b).Carrier, equivOfSubsingleton
    (fun h ↦ ⟨⟨Quotient.inductionOn₂ a b
      (fun _ _ ⟨e⟩ ↦ ConstructiveOrdinal.sound e) h.down.down⟩⟩)
    (fun h ↦ ⟨⟨Quotient.inductionOn₂ a b
      (fun _ _ h' ↦ ConstructiveOrdinal.exact h') h.down.down⟩⟩)⟩

/-- Explicit non-instance `PartialOrder` structure on `ConstructiveOrd.{v}` induced by the
simulation weak order `ConstructiveOrdinal.le`. Kept as a `def` rather than a global `instance`
to avoid any `LT` diamond with `ConstructiveOrdinal.instLTConstructiveOrd`. -/
@[instance_reducible]
def constructiveOrdPartialOrder : PartialOrder ConstructiveOrd.{v} where
  le := ConstructiveOrdinal.le
  lt a b := ConstructiveOrdinal.le a b ∧ ¬ ConstructiveOrdinal.le b a
  le_refl := ConstructiveOrdinal.le_refl
  le_trans _ _ _ := ConstructiveOrdinal.le_trans
  le_antisymm _ _ := ConstructiveOrdinal.le_antisymm
  lt_iff_le_not_ge _ _ := Iff.rfl

/-- `ConstructiveOrd.{v}` has a constructively locally $\mathcal{V}$-small partial order, witnessed
by simulations between pre-ordinals. -/
def constructiveOrdLocallySmallOrder :
    @LocallySmallOrder.{v, v + 1} ConstructiveOrd.{v} constructiveOrdPartialOrder :=
  @LocallySmallOrder.mk.{v, v + 1} ConstructiveOrd.{v} constructiveOrdPartialOrder
    (fun a b ↦ (constructiveOrdLeOmega a b).Carrier)
    (fun _ _ ↦ inferInstance)
    (fun a b ↦ equivOfSubsingleton
      (fun h ↦ ⟨⟨Quotient.inductionOn₂ a b (fun _ _ h' ↦ h') h.down⟩⟩)
      (fun h ↦ ⟨Quotient.inductionOn₂ a b (fun _ _ h' ↦ h') h.down.down⟩))

/-- For any elements $x, y$ of a constructive pre-ordinal $\alpha$, the initial segments satisfy
$\alpha \downarrow x < \alpha \downarrow y$ in `ConstructiveOrd.{v}` if and only if $x \prec y$ in
$\alpha$. -/
theorem mk_initSeg_lt_iff (α : ConstructivePreOrdinal.{v}) (x y : α) :
    ConstructiveOrdinal.mk (ConstructiveOrdinal.initSeg α x) <
      ConstructiveOrdinal.mk (ConstructiveOrdinal.initSeg α y) ↔ α.lt x y :=
  ConstructiveOrdinal.mk_initSeg_lt_iff α x y

/-- Build a simulation $\alpha \to \beta$ from a witness transporting every strict predecessor
$\gamma < \alpha$ to $\gamma < \beta$. -/
noncomputable def simulationOfForallLT {α β : ConstructivePreOrdinal.{v}}
    (H : ∀ γ : ConstructivePreOrdinal.{v},
      ConstructiveOrdinal.mk γ < ConstructiveOrdinal.mk α →
        ConstructiveOrdinal.mk γ < ConstructiveOrdinal.mk β) :
    ConstructiveOrdinal.Simulation α β :=
  let hEx (x : α) : ∃ y : β,
      Nonempty ((ConstructiveOrdinal.initSeg α x).lt ≃r (ConstructiveOrdinal.initSeg β y).lt) :=
    ConstructiveOrdinal.lt_mk_iff.mp
      (H (ConstructiveOrdinal.initSeg α x) (ConstructiveOrdinal.mk_initSeg_lt α x))
  let f (x : α) : β := Classical.choose (hEx x)
  let iso (x : α) :
      (ConstructiveOrdinal.initSeg α x).lt ≃r (ConstructiveOrdinal.initSeg β (f x)).lt :=
    Classical.choice (Classical.choose_spec (hEx x))
  { toFun := f
    map_lt := fun {x y} hxy ↦ by
      have hlt :
          ConstructiveOrdinal.mk (ConstructiveOrdinal.initSeg β (f x)) <
            ConstructiveOrdinal.mk (ConstructiveOrdinal.initSeg β (f y)) := by
        rw [← ConstructiveOrdinal.sound (iso x), ← ConstructiveOrdinal.sound (iso y)]
        exact (ConstructiveOrdinal.mk_initSeg_lt_iff α x y).mpr hxy
      exact (ConstructiveOrdinal.mk_initSeg_lt_iff β (f x) (f y)).mp hlt
    exists_lt := fun {x b} hb ↦ by
      let u : ConstructiveOrdinal.initSeg β (f x) := ⟨b, hb⟩
      let v : ConstructiveOrdinal.initSeg α x := (iso x).symm u
      refine ⟨v.1, v.2, ?_⟩
      have hEq :
          ConstructiveOrdinal.mk (ConstructiveOrdinal.initSeg β (f v.1)) =
            ConstructiveOrdinal.mk (ConstructiveOrdinal.initSeg β b) := by
        calc
          ConstructiveOrdinal.mk (ConstructiveOrdinal.initSeg β (f v.1))
              = ConstructiveOrdinal.mk (ConstructiveOrdinal.initSeg α v.1) :=
            ConstructiveOrdinal.sound (iso v.1).symm
          _ = ConstructiveOrdinal.mk
                (ConstructiveOrdinal.initSeg (ConstructiveOrdinal.initSeg α x) v) :=
            ConstructiveOrdinal.sound (ConstructiveOrdinal.initSegInitSeg α x v).symm
          _ = ConstructiveOrdinal.mk
                (ConstructiveOrdinal.initSeg (ConstructiveOrdinal.initSeg β (f x)) (iso x v)) :=
            ConstructiveOrdinal.sound (ConstructiveOrdinal.initSegCongr (iso x) v)
          _ = ConstructiveOrdinal.mk
                (ConstructiveOrdinal.initSeg (ConstructiveOrdinal.initSeg β (f x)) u) := by
            rw [(iso x).apply_symm_apply u]
          _ = ConstructiveOrdinal.mk (ConstructiveOrdinal.initSeg β b) :=
            ConstructiveOrdinal.sound (ConstructiveOrdinal.initSegInitSeg β (f x) u)
      obtain ⟨e⟩ := ConstructiveOrdinal.exact hEq
      exact ConstructiveOrdinal.initSeg_relIso_eq e }

/-- There exists a (necessarily unique) simulation from $\alpha$ to $\beta$ if and only if every
small ordinal $\gamma < \alpha$ also satisfies $\gamma < \beta$. -/
theorem exists_simulation_iff_forall_lt (α β : ConstructivePreOrdinal.{v}) :
    Nonempty (ConstructiveOrdinal.Simulation α β) ↔
      ∀ γ : ConstructivePreOrdinal.{v},
        ConstructiveOrdinal.mk γ < ConstructiveOrdinal.mk α →
          ConstructiveOrdinal.mk γ < ConstructiveOrdinal.mk β :=
  ⟨fun ⟨f⟩ _ h ↦ ConstructiveOrdinal.lt_of_lt_of_le h (ConstructiveOrdinal.le_mk_iff.mpr ⟨f⟩),
   fun H ↦ ⟨simulationOfForallLT H⟩⟩

/-- Weak order characterization on `ConstructiveOrd.{v}`: $a \le b$ iff every $c < a$ satisfies
$c < b$. -/
theorem constructiveOrd_le_iff_forall_lt (a b : ConstructiveOrd.{v}) :
    a ≤ b ↔ ∀ c : ConstructiveOrd.{v}, c < a → c < b :=
  Quotient.inductionOn₂ a b fun α β ↦ (exists_simulation_iff_forall_lt α β).trans
    ⟨fun h c ↦ Quotient.inductionOn c fun γ ↦ h γ, fun h γ ↦ h (ConstructiveOrdinal.mk γ)⟩

/-- Burali-Forti: the large pre-ordinal `ConstructiveOrdinal.preOrdinal.{v}` is not relation
isomorphic to the universe lift of any small pre-ordinal in $\mathcal{V}$. -/
theorem not_relIso_liftPre (α : ConstructivePreOrdinal.{v}) :
    ¬ Nonempty (ConstructiveOrdinal.preOrdinal.{v}.lt ≃r
      (ConstructiveOrdinal.liftPre.{v + 1, v} α).lt) := fun ⟨e⟩ ↦
  ConstructiveOrdinal.initSeg_relIso_self
    (e.trans ((ConstructiveOrdinal.liftPreRelIso.{v + 1, v} α).symm.trans
      (ConstructiveOrdinal.preOrdinalInitSegIso α)))

/-- `ConstructiveOrd.{v}` has no greatest strict element: every ordinal satisfies $a < a + 1$. -/
theorem no_maximal : ∀ a : ConstructiveOrd.{v}, ∃ b : ConstructiveOrd.{v}, a < b :=
  fun a ↦ ⟨a + 1, ConstructiveOrdinal.lt_add_one a⟩

/-- No element of `ConstructiveOrd.{v}` is maximal with respect to the simulation partial order. -/
theorem not_isMaximalEl (a : ConstructiveOrd.{v}) :
    ¬ @IsMaximalEl _ constructiveOrdPartialOrder a :=
  fun hm ↦ ConstructiveOrdinal.ne_of_lt (ConstructiveOrdinal.lt_add_one a)
    (hm (a + 1) (ConstructiveOrdinal.le_of_lt (ConstructiveOrdinal.lt_add_one a)))

/-- `ConstructiveOrd.{v}` has no maximal element. -/
theorem not_exists_isMaximalEl :
    ¬ ∃ m : ConstructiveOrd.{v}, @IsMaximalEl _ constructiveOrdPartialOrder m :=
  fun ⟨m, hm⟩ ↦ not_isMaximalEl m hm

private theorem ord_isLUB_of_preOrdinal_sup {I : Type v} {α : I → ConstructiveOrd.{v}}
    {α' : I → ConstructivePreOrdinal.{v}} (hOut : ∀ i, ConstructiveOrdinal.mk (α' i) = α i)
    (s : ConstructivePreOrdinal.{v})
    (hUb : ∀ i, ConstructiveOrdinal.Simulation (α' i) s)
    (hLub : ∀ β : ConstructivePreOrdinal.{v},
      (∀ i, ConstructiveOrdinal.Simulation (α' i) β) → ConstructiveOrdinal.Simulation s β) :
    @IsLUB _ constructiveOrdPartialOrder.toLE (Set.range α) (ConstructiveOrdinal.mk s) :=
  ⟨by
     rintro _ ⟨i, rfl⟩
     rw [← hOut i]
     exact ConstructiveOrdinal.le_mk_iff.mpr ⟨hUb i⟩,
   fun u hu ↦ Quotient.inductionOn u (fun β hβ ↦
     ConstructiveOrdinal.le_mk_iff.mpr
       ⟨hLub β fun i ↦ Classical.choice (by
         have hi : α i ≤ ConstructiveOrdinal.mk β := hβ ⟨i, rfl⟩
         rwa [← hOut i] at hi)⟩) hu⟩

/-! ### Small Suprema of Ordinals from Small Set Quotients -/

section SupremaFromQuotients

/-- There is at most one strict initial-segment embedding witness from $\alpha$ into $\beta$. -/
lemma subsingleton_ltWitness (α β : ConstructivePreOrdinal.{v}) :
    Subsingleton (Σ y : β, α.lt ≃r (ConstructiveOrdinal.initSeg β y).lt) :=
  ⟨fun ⟨y₁, e₁⟩ ⟨y₂, e₂⟩ ↦ by
    cases ConstructiveOrdinal.initSeg_relIso_eq (e₁.symm.trans e₂)
    exact congrArg (Sigma.mk y₁) (Subsingleton.elim e₁ e₂)⟩

/-- The $\mathcal{V}$-valued equivalence relation on $\Sigma_{i : I} \alpha_i$ identifying
$(i, x) \approx (j, y)$ when $\alpha_i \downarrow x \simeq \alpha_j \downarrow y$. -/
def initSegEquivRel {I : Type v} (α : I → ConstructivePreOrdinal.{v}) :
    TypeEquivRel.{v, v} (Σ i : I, α i) :=
  ⟨fun p q ↦ (ConstructiveOrdinal.initSeg (α p.1) p.2).lt ≃r
      (ConstructiveOrdinal.initSeg (α q.1) q.2).lt,
   fun _ _ ↦ inferInstance, fun _ ↦ RelIso.refl _, fun e ↦ e.symm, fun e₁ e₂ ↦ e₁.trans e₂⟩

/-- Right-hand quotient descent for the strict order on the quotient supremum pre-ordinal. -/
def quotSupRightRel {I : Type v} (α : I → ConstructivePreOrdinal.{v})
    (Q : AbstractSetQuotient.{v, v, v, v + 1} (initSegEquivRel α))
    (p : Σ i : I, α i) : Q.Carrier → Omega.{v} :=
  Q.desc
    (fun q ↦
      have := subsingleton_ltWitness
        (ConstructiveOrdinal.initSeg (α p.1) p.2) (ConstructiveOrdinal.initSeg (α q.1) q.2)
      Omega.ofType (Σ y : ConstructiveOrdinal.initSeg (α q.1) q.2,
        (ConstructiveOrdinal.initSeg (α p.1) p.2).lt ≃r
          (ConstructiveOrdinal.initSeg (ConstructiveOrdinal.initSeg (α q.1) q.2) y).lt))
    (show RespectsEquivRel (initSegEquivRel α) _ from fun q₁ q₂ e ↦
      Omega.ext <|
        have hEq :
            ConstructiveOrdinal.mk (ConstructiveOrdinal.initSeg (α q₁.1) q₁.2) =
              ConstructiveOrdinal.mk (ConstructiveOrdinal.initSeg (α q₂.1) q₂.2) :=
          ConstructiveOrdinal.sound e
        ⟨fun ⟨⟨y, h⟩⟩ ↦ by
          obtain ⟨y', ⟨h'⟩⟩ := ConstructiveOrdinal.lt_mk_iff.mp
            (hEq ▸ ConstructiveOrdinal.lt_mk_iff.mpr ⟨y, ⟨h⟩⟩)
          exact ⟨⟨y', h'⟩⟩,
         fun ⟨⟨y, h⟩⟩ ↦ by
          obtain ⟨y', ⟨h'⟩⟩ := ConstructiveOrdinal.lt_mk_iff.mp
            (hEq.symm ▸ ConstructiveOrdinal.lt_mk_iff.mpr ⟨y, ⟨h⟩⟩)
          exact ⟨⟨y', h'⟩⟩⟩)

/-- Evaluation of `quotSupRightRel α Q p` at `Q.eta q` characterizes `initSeg` strict order. -/
lemma quotSupRightRel_eta_holds {I : Type v} (α : I → ConstructivePreOrdinal.{v})
    (Q : AbstractSetQuotient.{v, v, v, v + 1} (initSegEquivRel α))
    (p q : Σ i : I, α i) :
    (quotSupRightRel α Q p (Q.eta q)).Holds ↔
      ConstructiveOrdinal.mk (ConstructiveOrdinal.initSeg (α p.1) p.2) <
        ConstructiveOrdinal.mk (ConstructiveOrdinal.initSeg (α q.1) q.2) := by
  dsimp only [quotSupRightRel]
  rw [Q.desc_eta]
  exact ⟨fun ⟨⟨y, e⟩⟩ ↦ ⟨y, ⟨e⟩⟩, fun ⟨y, ⟨e⟩⟩ ↦ ⟨⟨y, e⟩⟩⟩

/-- The lifted $\Omega_{\mathcal{V}}$-valued strict order on an axiomatic small set quotient of
$\Sigma_{i : I} \alpha_i$ by initial-segment isomorphism. -/
def quotSupRelOmega {I : Type v} (α : I → ConstructivePreOrdinal.{v})
    (Q : AbstractSetQuotient.{v, v, v, v + 1} (initSegEquivRel α)) :
    Q.Carrier → Q.Carrier → Omega.{v} :=
  Q.desc (quotSupRightRel α Q)
    (show RespectsEquivRel (initSegEquivRel α) (quotSupRightRel α Q) from fun p₁ p₂ e ↦
      funext fun q ↦ Q.indProp (fun q' ↦ quotSupRightRel α Q p₁ q' = quotSupRightRel α Q p₂ q')
        (fun r ↦ Omega.ext <| by
          rw [quotSupRightRel_eta_holds, quotSupRightRel_eta_holds,
            ConstructiveOrdinal.sound e]) q)

/-- Evaluation of `quotSupRelOmega α Q` at quotient classes `Q.eta p` and `Q.eta q`. -/
lemma quotSupRelOmega_eta {I : Type v} (α : I → ConstructivePreOrdinal.{v})
    (Q : AbstractSetQuotient.{v, v, v, v + 1} (initSegEquivRel α))
    (p q : Σ i : I, α i) :
    (quotSupRelOmega α Q (Q.eta p) (Q.eta q)).Holds ↔
      ConstructiveOrdinal.mk (ConstructiveOrdinal.initSeg (α p.1) p.2) <
        ConstructiveOrdinal.mk (ConstructiveOrdinal.initSeg (α q.1) q.2) := by
  have h : quotSupRelOmega α Q (Q.eta p) = quotSupRightRel α Q p := by
    dsimp only [quotSupRelOmega]
    exact Q.desc_eta _ _ p
  rw [h, quotSupRightRel_eta_holds]

/-- The quotient pre-ordinal $\hat{\alpha} : \mathrm{ConstructivePreOrdinal}_{\mathcal{V}}$ of a
small family $\alpha : I \to \mathrm{ConstructivePreOrdinal}_{\mathcal{V}}$ constructed from a
small set quotient `Q`. -/
def quotSupPreOrdinal {I : Type v} (α : I → ConstructivePreOrdinal.{v})
    (Q : AbstractSetQuotient.{v, v, v, v + 1} (initSegEquivRel α)) :
    ConstructivePreOrdinal.{v} where
  carrier := Q.Carrier
  lt a b := (quotSupRelOmega α Q a b).Holds
  trans {a b c} h₁ h₂ := by
    revert h₁ h₂
    refine Q.indProp (fun a' ↦ (quotSupRelOmega α Q a' b).Holds →
      (quotSupRelOmega α Q b c).Holds → (quotSupRelOmega α Q a' c).Holds)
      (fun p ↦ Q.indProp (fun b' ↦ (quotSupRelOmega α Q (Q.eta p) b').Holds →
        (quotSupRelOmega α Q b' c).Holds → (quotSupRelOmega α Q (Q.eta p) c).Holds)
        (fun q ↦ Q.indProp (fun c' ↦ (quotSupRelOmega α Q (Q.eta p) (Q.eta q)).Holds →
          (quotSupRelOmega α Q (Q.eta q) c').Holds → (quotSupRelOmega α Q (Q.eta p) c').Holds)
          (fun r hpq hqr ↦ (quotSupRelOmega_eta α Q p r).mpr
            (ConstructiveOrdinal.lt_trans ((quotSupRelOmega_eta α Q p q).mp hpq)
              ((quotSupRelOmega_eta α Q q r).mp hqr))) c) b) a
  ext {a b} h := by
    have hDir : ∀ p q : Σ i : I, α i,
        (∀ z, (quotSupRelOmega α Q z (Q.eta p)).Holds →
          (quotSupRelOmega α Q z (Q.eta q)).Holds) →
        ∀ γ : ConstructiveOrd.{v},
          γ < ConstructiveOrdinal.mk (ConstructiveOrdinal.initSeg (α p.1) p.2) →
            γ < ConstructiveOrdinal.mk (ConstructiveOrdinal.initSeg (α q.1) q.2) := by
      intro p q hpq γ hγ
      obtain ⟨u, hu⟩ := ConstructiveOrdinal.exists_eq_mk_initSeg_of_lt hγ
      have hγEq :
          ConstructiveOrdinal.mk (ConstructiveOrdinal.initSeg (α p.1) u.1) = γ :=
        (ConstructiveOrdinal.sound (ConstructiveOrdinal.initSegInitSeg (α p.1) p.2 u)).symm.trans
          hu.symm
      have h1 : (quotSupRelOmega α Q (Q.eta ⟨p.1, u.1⟩) (Q.eta p)).Holds :=
        (quotSupRelOmega_eta α Q ⟨p.1, u.1⟩ p).mpr
          ((ConstructiveOrdinal.mk_initSeg_lt_iff (α p.1) u.1 p.2).mpr u.2)
      exact hγEq ▸ (quotSupRelOmega_eta α Q ⟨p.1, u.1⟩ q).mp (hpq _ h1)
    revert h
    refine Q.indProp (fun a' ↦ (∀ z, (quotSupRelOmega α Q z a').Holds ↔
        (quotSupRelOmega α Q z b).Holds) → a' = b)
      (fun p ↦ Q.indProp (fun b' ↦ (∀ z, (quotSupRelOmega α Q z (Q.eta p)).Holds ↔
          (quotSupRelOmega α Q z b').Holds) → Q.eta p = b')
        (fun q hpq ↦ by
          have hOrdEq :
              ConstructiveOrdinal.mk (ConstructiveOrdinal.initSeg (α p.1) p.2) =
                ConstructiveOrdinal.mk (ConstructiveOrdinal.initSeg (α q.1) q.2) :=
            ConstructiveOrdinal.preOrdinal.ext fun γ ↦
              ⟨hDir p q (fun z ↦ (hpq z).mp) γ, hDir q p (fun z ↦ (hpq z).mpr) γ⟩
          obtain ⟨e⟩ := ConstructiveOrdinal.exact hOrdEq
          exact Q.eta_respects p q e) b) a
  wf := by
    let toOrd : Q.Carrier → ConstructiveOrd.{v} :=
      Q.desc (fun p ↦ ConstructiveOrdinal.mk (ConstructiveOrdinal.initSeg (α p.1) p.2))
        (fun _ _ e ↦ ConstructiveOrdinal.sound e)
    have hSub : ∀ {a b : Q.Carrier}, (quotSupRelOmega α Q a b).Holds → toOrd a < toOrd b := by
      intro a b
      refine Q.indProp (fun a' ↦ (quotSupRelOmega α Q a' b).Holds → toOrd a' < toOrd b)
        (fun p ↦ Q.indProp (fun b' ↦
            (quotSupRelOmega α Q (Q.eta p) b').Holds → toOrd (Q.eta p) < toOrd b')
          (fun q hlt ↦ by
            have hp : toOrd (Q.eta p) =
                ConstructiveOrdinal.mk (ConstructiveOrdinal.initSeg (α p.1) p.2) :=
              Q.desc_eta _ _ p
            have hq : toOrd (Q.eta q) =
                ConstructiveOrdinal.mk (ConstructiveOrdinal.initSeg (α q.1) q.2) :=
              Q.desc_eta _ _ q
            rw [hp, hq]
            exact (quotSupRelOmega_eta α Q p q).mp hlt) b) a
    exact Subrelation.wf hSub (InvImage.wf toOrd ConstructiveOrdinal.wf)

/-- Each pre-ordinal $\alpha_i$ embeds as a simulation into the quotient supremum pre-ordinal
$\hat{\alpha}$, showing $\hat{\alpha}$ is an upper bound of the family $\alpha$. -/
def quotSupPreOrdinal_sim {I : Type v} (α : I → ConstructivePreOrdinal.{v})
    (Q : AbstractSetQuotient.{v, v, v, v + 1} (initSegEquivRel α)) (i : I) :
    ConstructiveOrdinal.Simulation (α i) (quotSupPreOrdinal α Q) where
  toFun x := Q.eta ⟨i, x⟩
  map_lt {x y} hxy :=
    (quotSupRelOmega_eta α Q ⟨i, x⟩ ⟨i, y⟩).mpr
      ((ConstructiveOrdinal.mk_initSeg_lt_iff (α i) x y).mpr hxy)
  exists_lt {x q} hq := by
    revert hq
    refine Q.indProp (fun q' ↦ (quotSupPreOrdinal α Q).lt q' (Q.eta ⟨i, x⟩) →
        ∃ y : α i, (α i).lt y x ∧ Q.eta ⟨i, y⟩ = q')
      (fun ⟨j, y⟩ hlt ↦ by
        obtain ⟨u, ⟨e⟩⟩ := ConstructiveOrdinal.lt_mk_iff.mp
          ((quotSupRelOmega_eta α Q ⟨j, y⟩ ⟨i, x⟩).mp hlt)
        exact ⟨u.1, u.2, Q.eta_respects ⟨i, u.1⟩ ⟨j, y⟩
          (e.trans (ConstructiveOrdinal.initSegInitSeg (α i) x u)).symm⟩) q

/-- Induced map $\hat{f} : \hat{\alpha} \to \beta$ obtained by descending $(i, x) \mapsto f_i(x)$
across `Q` for any upper bound $\beta$ with simulations $f_i : \alpha_i \to \beta$. -/
noncomputable def quotSupDesc {I : Type v} (α : I → ConstructivePreOrdinal.{v})
    (Q : AbstractSetQuotient.{v, v, v, v + 1} (initSegEquivRel α))
    {β : ConstructivePreOrdinal.{v}} (f : ∀ i : I, ConstructiveOrdinal.Simulation (α i) β)
    (q : Q.Carrier) : β :=
  (Q.desc (fun p ↦ ULift.up.{v + 1} (f p.1 p.2))
    (show RespectsEquivRel (initSegEquivRel α) _ from fun p₁ p₂ e ↦ congrArg ULift.up <|
      ConstructiveOrdinal.initSeg_relIso_eq <|
        ((f p₁.1).initSegIso p₁.2).symm.trans (e.trans ((f p₂.1).initSegIso p₂.2))) q).down

@[simp]
lemma quotSupDesc_eta {I : Type v} (α : I → ConstructivePreOrdinal.{v})
    (Q : AbstractSetQuotient.{v, v, v, v + 1} (initSegEquivRel α))
    {β : ConstructivePreOrdinal.{v}} (f : ∀ i : I, ConstructiveOrdinal.Simulation (α i) β)
    (p : Σ i : I, α i) :
    quotSupDesc α Q f (Q.eta p) = f p.1 p.2 :=
  congrArg ULift.down (Q.desc_eta _ _ p)

/-- The descended map $\hat{f} : \hat{\alpha} \to \beta$ is injective. -/
theorem quotSupDesc_injective {I : Type v} (α : I → ConstructivePreOrdinal.{v})
    (Q : AbstractSetQuotient.{v, v, v, v + 1} (initSegEquivRel α))
    {β : ConstructivePreOrdinal.{v}} (f : ∀ i : I, ConstructiveOrdinal.Simulation (α i) β) :
    Function.Injective (quotSupDesc α Q f) := fun q₁ q₂ hEq ↦
  Q.indProp (fun a ↦ quotSupDesc α Q f a = quotSupDesc α Q f q₂ → a = q₂)
    (fun p ↦ Q.indProp (fun b ↦ quotSupDesc α Q f (Q.eta p) = quotSupDesc α Q f b → Q.eta p = b)
      (fun r h ↦ by
        rw [quotSupDesc_eta, quotSupDesc_eta] at h
        exact Q.eta_respects p r
          (((f p.1).initSegIso p.2).trans (h ▸ ((f r.1).initSegIso r.2).symm))) q₂) q₁ hEq

/-- The descended map $\hat{f} : \hat{\alpha} \to \beta$ is a simulation, proving that
$\hat{\alpha}$ is the least upper bound of the family $\alpha$. -/
noncomputable def quotSupPreOrdinal_le {I : Type v} (α : I → ConstructivePreOrdinal.{v})
    (Q : AbstractSetQuotient.{v, v, v, v + 1} (initSegEquivRel α))
    {β : ConstructivePreOrdinal.{v}} (f : ∀ i : I, ConstructiveOrdinal.Simulation (α i) β) :
    ConstructiveOrdinal.Simulation (quotSupPreOrdinal α Q) β where
  toFun := quotSupDesc α Q f
  map_lt {q₁ q₂} h := by
    revert h
    refine Q.indProp (fun a ↦ (quotSupPreOrdinal α Q).lt a q₂ →
        β.lt (quotSupDesc α Q f a) (quotSupDesc α Q f q₂))
      (fun p ↦ Q.indProp (fun b ↦ (quotSupPreOrdinal α Q).lt (Q.eta p) b →
          β.lt (quotSupDesc α Q f (Q.eta p)) (quotSupDesc α Q f b))
        (fun r hlt ↦ by
          rw [quotSupDesc_eta, quotSupDesc_eta]
          have h1 := (quotSupRelOmega_eta α Q p r).mp hlt
          rw [ConstructiveOrdinal.sound ((f p.1).initSegIso p.2),
            ConstructiveOrdinal.sound ((f r.1).initSegIso r.2)] at h1
          exact (ConstructiveOrdinal.mk_initSeg_lt_iff β _ _).mp h1) q₂) q₁
  exists_lt {q b} hb := by
    revert hb
    refine Q.indProp (fun q' ↦ β.lt b (quotSupDesc α Q f q') →
        ∃ r : Q.Carrier, (quotSupPreOrdinal α Q).lt r q' ∧ quotSupDesc α Q f r = b)
      (fun ⟨i, x⟩ hlt ↦ by
        rw [quotSupDesc_eta] at hlt
        obtain ⟨y, hyx, hfy⟩ := (f i).exists_lt hlt
        exact ⟨Q.eta ⟨i, y⟩,
          (quotSupRelOmega_eta α Q ⟨i, y⟩ ⟨i, x⟩).mpr
            ((ConstructiveOrdinal.mk_initSeg_lt_iff (α i) y x).mpr hyx),
          (quotSupDesc_eta α Q f ⟨i, y⟩).trans hfy⟩) q

/-- Assuming small set quotients, the large ordinal `ConstructiveOrd.{v}` has suprema of all
families indexed by types in $\mathcal{V}$. -/
theorem ord_hasSuprema_of_hasSmallSetQuotients
    (hQ : HasSmallSetQuotients.{v, v, v + 1}) {I : Type v} (α : I → ConstructiveOrd.{v}) :
    ∃ s : ConstructiveOrd.{v},
      @IsLUB _ constructiveOrdPartialOrder.toLE (Set.range α) s := by
  let α' : I → ConstructivePreOrdinal.{v} := fun i ↦ Quotient.out (α i)
  obtain ⟨Q⟩ := hQ (Σ i : I, α' i) (initSegEquivRel α')
  exact ⟨ConstructiveOrdinal.mk (quotSupPreOrdinal α' Q),
    ord_isLUB_of_preOrdinal_sup (fun i ↦ Quotient.out_eq (α i)) (quotSupPreOrdinal α' Q)
      (quotSupPreOrdinal_sim α' Q) (fun _ ↦ quotSupPreOrdinal_le α' Q)⟩

end SupremaFromQuotients

/-! ### Small Suprema of Ordinals from Set Replacement -/

section SupremaFromReplacement

/-- The map $e : (\Sigma_{i : I} \alpha_i) \to \mathrm{Ord}_{\mathcal{V}}$ sending $(i, x)$ to
the initial segment $\alpha_i \downarrow x$. -/
def initSegMap {I : Type v} (α : I → ConstructivePreOrdinal.{v}) :
    (Σ i : I, α i) → ConstructiveOrd.{v} :=
  fun p ↦ ConstructiveOrdinal.mk (ConstructiveOrdinal.initSeg (α p.1) p.2)

/-- The image of $e(i, x) = \alpha_i \downarrow x$ in `ConstructiveOrd.{v}` is equivalent to the
type of ordinals $\gamma : \mathrm{Ord}_{\mathcal{V}}$ strictly below some $\alpha_i$. -/
noncomputable def mapImageInitSegEquiv {I : Type v} (α : I → ConstructivePreOrdinal.{v}) :
    MapImage (initSegMap α) ≃
      Σ γ : ConstructiveOrd.{v},
        MereExists (fun i : I ↦ PLift (γ < ConstructiveOrdinal.mk (α i))) :=
  Equiv.sigmaCongrRight fun _ ↦ equivOfSubsingleton
    (truncElim fun ⟨⟨i, x⟩, hx⟩ ↦
      MereExists.mk i ⟨hx ▸ ConstructiveOrdinal.mk_initSeg_lt (α i) x⟩)
    (fun h ↦ h.elim fun i ⟨hlt⟩ ↦
      let hEx := ConstructiveOrdinal.exists_eq_mk_initSeg_of_lt hlt
      Trunc.mk ⟨⟨i, Classical.choose hEx⟩, (Classical.choose_spec hEx).symm⟩)

/-- For simulations $f_i : \alpha_i \to \beta$ and $\gamma : \mathrm{Ord}_{\mathcal{V}}$, the
fiber map sending $(i, x, p) : \mathrm{fib}_e(\gamma)$ to $f_i(x) : \beta$. -/
def fiberBoundMap {I : Type v} (α : I → ConstructivePreOrdinal.{v})
    {β : ConstructivePreOrdinal.{v}} (f : ∀ i : I, ConstructiveOrdinal.Simulation (α i) β)
    (γ : ConstructiveOrd.{v}) : HoTTFiber (initSegMap α) γ → β :=
  fun s ↦ f s.1.1 s.1.2

/-- The fiber map $(i, x, p) \mapsto f_i(x)$ is weakly constant on every fiber of `initSegMap α`,
allowing factorization through propositional truncation via `Trunc.lift`. -/
theorem fiberBoundMap_isWeaklyConstant {I : Type v} (α : I → ConstructivePreOrdinal.{v})
    {β : ConstructivePreOrdinal.{v}} (f : ∀ i : I, ConstructiveOrdinal.Simulation (α i) β)
    (γ : ConstructiveOrd.{v}) :
    IsWeaklyConstant (fiberBoundMap α f γ) := fun ⟨⟨i, x⟩, hx⟩ ⟨⟨j, y⟩, hy⟩ ↦
  let ⟨e⟩ := ConstructiveOrdinal.exact (hx.trans hy.symm)
  ConstructiveOrdinal.initSeg_relIso_eq
    (((f i).initSegIso x).symm.trans (e.trans ((f j).initSegIso y)))

/-- The map $\mathrm{im}(e) \to \beta$ induced by factoring the weakly constant fiber maps
through `Trunc` via `Trunc.lift`. -/
def mapImageBoundMap {I : Type v} (α : I → ConstructivePreOrdinal.{v})
    {β : ConstructivePreOrdinal.{v}} (f : ∀ i : I, ConstructiveOrdinal.Simulation (α i) β)
    (p : MapImage (initSegMap α)) : β :=
  Trunc.lift (fiberBoundMap α f p.1) (fiberBoundMap_isWeaklyConstant α f p.1) p.2

@[simp]
lemma mapImageBoundMap_corestriction {I : Type v} (α : I → ConstructivePreOrdinal.{v})
    {β : ConstructivePreOrdinal.{v}} (f : ∀ i : I, ConstructiveOrdinal.Simulation (α i) β)
    (i : I) (x : α i) :
    mapImageBoundMap α f (corestriction (initSegMap α) ⟨i, x⟩) = f i x :=
  rfl

/-- The induced map $\mathrm{im}(e) \to \beta$ is injective. -/
theorem mapImageBoundMap_injective {I : Type v} (α : I → ConstructivePreOrdinal.{v})
    {β : ConstructivePreOrdinal.{v}} (f : ∀ i : I, ConstructiveOrdinal.Simulation (α i) β) :
    Function.Injective (mapImageBoundMap α f) := fun ⟨γ₁, h₁⟩ ⟨γ₂, h₂⟩ hEq ↦
  MapImage.ext <| truncIndProp (P := fun t₁ ↦ mapImageBoundMap α f ⟨γ₁, t₁⟩ =
      mapImageBoundMap α f ⟨γ₂, h₂⟩ → γ₁ = γ₂)
    (fun ⟨⟨i, x⟩, hx⟩ ↦ truncIndProp (P := fun t₂ ↦
        mapImageBoundMap α f ⟨γ₁, Trunc.mk ⟨⟨i, x⟩, hx⟩⟩ = mapImageBoundMap α f ⟨γ₂, t₂⟩ →
          γ₁ = γ₂)
      (fun ⟨⟨j, y⟩, hy⟩ h ↦
        have h' : f i x = f j y := h
        hx.symm.trans <| (ConstructiveOrdinal.sound
          (((f i).initSegIso x).trans (h' ▸ ((f j).initSegIso y).symm))).trans hy) h₂) h₁ hEq

/-- Transport the ordinal structure on $\mathrm{im}(e) \subseteq \mathrm{Ord}_{\mathcal{V}}$ across
a $\mathcal{V}$-smallness witness to obtain a small pre-ordinal in
`ConstructivePreOrdinal.{v}`. -/
def imageSupPreOrdinal {I : Type v} (α : I → ConstructivePreOrdinal.{v})
    (w : SmallType.{v, v + 1} (MapImage (initSegMap α))) : ConstructivePreOrdinal.{v} where
  carrier := w.1
  lt a b := (w.2 a).1 < (w.2 b).1
  trans := ConstructiveOrdinal.lt_trans
  ext {a b} h := by
    have hDir : ∀ u v : w.1,
        (∀ c : w.1, (w.2 c).1 < (w.2 u).1 → (w.2 c).1 < (w.2 v).1) →
        ∀ γ : ConstructiveOrd.{v}, γ < (w.2 u).1 → γ < (w.2 v).1 := fun u v huv γ hγ ↦ by
      have ⟨tγ⟩ : Nonempty (Trunc (HoTTFiber (initSegMap α) γ)) :=
        truncIndProp (P := fun _ ↦ Nonempty (Trunc (HoTTFiber (initSegMap α) γ)))
          (fun ⟨⟨i, x⟩, hx⟩ ↦ by
            have hγ' : γ < ConstructiveOrdinal.mk (ConstructiveOrdinal.initSeg (α i) x) := by
              change γ < initSegMap α ⟨i, x⟩; rwa [hx]
            exact ⟨((mapImageInitSegEquiv α).symm ⟨γ, MereExists.mk i
              ⟨ConstructiveOrdinal.lt_trans hγ'
                (ConstructiveOrdinal.mk_initSeg_lt (α i) x)⟩⟩).2⟩) (w.2 u).2
      let c : w.1 := w.2.symm ⟨γ, tγ⟩
      have hc : (w.2 c).1 = γ := congrArg Sigma.fst (Equiv.apply_symm_apply w.2 ⟨γ, tγ⟩)
      exact hc ▸ huv c (hc ▸ hγ)
    exact w.2.injective <| MapImage.ext <| ConstructiveOrdinal.preOrdinal.ext fun γ ↦
      ⟨hDir a b (fun c ↦ (h c).mp) γ, hDir b a (fun c ↦ (h c).mpr) γ⟩
  wf := InvImage.wf (fun a : w.1 ↦ (w.2 a).1) ConstructiveOrdinal.wf

/-- Each pre-ordinal $\alpha_i$ embeds as a simulation into the small image pre-ordinal
`imageSupPreOrdinal α w`. -/
def imageSupPreOrdinal_sim {I : Type v} (α : I → ConstructivePreOrdinal.{v})
    (w : SmallType.{v, v + 1} (MapImage (initSegMap α))) (i : I) :
    ConstructiveOrdinal.Simulation (α i) (imageSupPreOrdinal α w) where
  toFun x := w.2.symm (corestriction (initSegMap α) ⟨i, x⟩)
  map_lt {x y} hxy := by
    change (w.2 (w.2.symm _)).1 < (w.2 (w.2.symm _)).1
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact (ConstructiveOrdinal.mk_initSeg_lt_iff (α i) x y).mpr hxy
  exists_lt {x a} ha := by
    have hlt : (w.2 a).1 < ConstructiveOrdinal.mk (ConstructiveOrdinal.initSeg (α i) x) := by
      change (w.2 a).1 < (w.2 (w.2.symm _)).1 at ha
      rwa [Equiv.apply_symm_apply] at ha
    obtain ⟨u, hu⟩ := ConstructiveOrdinal.exists_eq_mk_initSeg_of_lt hlt
    have hEqOrd :
        ConstructiveOrdinal.mk (ConstructiveOrdinal.initSeg (α i) u.1) = (w.2 a).1 :=
      (ConstructiveOrdinal.sound (ConstructiveOrdinal.initSegInitSeg (α i) x u)).symm.trans
        hu.symm
    exact ⟨u.1, u.2, (congrArg w.2.symm (MapImage.ext hEqOrd)).trans
      (Equiv.symm_apply_apply w.2 a)⟩

/-- The factored map `mapImageBoundMap α f` transported along `w` is a simulation from
`imageSupPreOrdinal α w` to any upper bound $\beta$. -/
def imageSupPreOrdinal_le {I : Type v} (α : I → ConstructivePreOrdinal.{v})
    (w : SmallType.{v, v + 1} (MapImage (initSegMap α)))
    {β : ConstructivePreOrdinal.{v}} (f : ∀ i : I, ConstructiveOrdinal.Simulation (α i) β) :
    ConstructiveOrdinal.Simulation (imageSupPreOrdinal α w) β where
  toFun a := mapImageBoundMap α f (w.2 a)
  map_lt {a b} h := by
    have hlt : (w.2 a).1 < (w.2 b).1 := h
    rcases hp : w.2 a with ⟨γ₁, t₁⟩
    rcases hq : w.2 b with ⟨γ₂, t₂⟩
    rw [hp, hq] at hlt
    refine truncIndProp (P := fun s₁ ↦
        β.lt (mapImageBoundMap α f ⟨γ₁, s₁⟩) (mapImageBoundMap α f ⟨γ₂, t₂⟩))
      (fun ⟨⟨i, x⟩, hx⟩ ↦ truncIndProp (P := fun s₂ ↦
          β.lt (mapImageBoundMap α f ⟨γ₁, Trunc.mk ⟨⟨i, x⟩, hx⟩⟩)
            (mapImageBoundMap α f ⟨γ₂, s₂⟩))
        (fun ⟨⟨j, y⟩, hy⟩ ↦ by
          change β.lt (f i x) (f j y)
          have hlt' :
              ConstructiveOrdinal.mk (ConstructiveOrdinal.initSeg (α i) x) <
                ConstructiveOrdinal.mk (ConstructiveOrdinal.initSeg (α j) y) := by
            rw [show ConstructiveOrdinal.mk (ConstructiveOrdinal.initSeg (α i) x) = γ₁ from hx,
              show ConstructiveOrdinal.mk (ConstructiveOrdinal.initSeg (α j) y) = γ₂ from hy]
            exact hlt
          rw [ConstructiveOrdinal.sound ((f i).initSegIso x),
            ConstructiveOrdinal.sound ((f j).initSegIso y)] at hlt'
          exact (ConstructiveOrdinal.mk_initSeg_lt_iff β _ _).mp hlt') t₂) t₁
  exists_lt {a b} hb := by
    let p := w.2 a
    refine truncIndProp (P := fun t ↦ β.lt b (mapImageBoundMap α f ⟨p.1, t⟩) →
        ∃ a' : w.1, (w.2 a').1 < p.1 ∧ mapImageBoundMap α f (w.2 a') = b)
      (fun ⟨⟨i, x⟩, hx⟩ hlt ↦ by
        obtain ⟨y, hyx, hfy⟩ := (f i).exists_lt hlt
        let a' : w.1 := w.2.symm (corestriction (initSegMap α) ⟨i, y⟩)
        have hlt' : (w.2 a').1 < p.1 := by
          change (w.2 (w.2.symm (corestriction (initSegMap α) ⟨i, y⟩))).1 < p.1
          rw [Equiv.apply_symm_apply]
          change ConstructiveOrdinal.mk (ConstructiveOrdinal.initSeg (α i) y) < p.1
          rw [← hx]
          exact (ConstructiveOrdinal.mk_initSeg_lt_iff (α i) y x).mpr hyx
        have hfEq : mapImageBoundMap α f (w.2 a') = b := by
          change mapImageBoundMap α f (w.2 (w.2.symm (corestriction (initSegMap α) ⟨i, y⟩))) = b
          rw [Equiv.apply_symm_apply, mapImageBoundMap_corestriction]
          exact hfy
        exact ⟨a', hlt', hfEq⟩) p.2 hb

/-- Alternative proof assuming set replacement: the large ordinal `ConstructiveOrd.{v}` has
suprema of all families indexed by types in $\mathcal{V}$. -/
theorem ord_hasSuprema_of_setReplacement
    (hSR : SetReplacement.{v, v, v, v + 1}) {I : Type v} (α : I → ConstructiveOrd.{v}) :
    ∃ s : ConstructiveOrd.{v},
      @IsLUB _ constructiveOrdPartialOrder.toLE (Set.range α) s := by
  let α' : I → ConstructivePreOrdinal.{v} := fun i ↦ Quotient.out (α i)
  have hImgSmall : Small.{v} (MapImage (initSegMap α')) :=
    hSR (initSegMap α') ((nonempty_smallType_iff_small _).mp ⟨SmallType.refl _⟩)
      constructiveOrdLocallySmall.isLocallySmall
  obtain ⟨w⟩ := (nonempty_smallType_iff_small _).mpr hImgSmall
  exact ⟨ConstructiveOrdinal.mk (imageSupPreOrdinal α' w),
    ord_isLUB_of_preOrdinal_sup (fun i ↦ Quotient.out_eq (α i)) (imageSupPreOrdinal α' w)
      (imageSupPreOrdinal_sim α' w) (fun _ ↦ imageSupPreOrdinal_le α' w)⟩

end SupremaFromReplacement

/-! ### Falsity of Tarski's Fixed Point Theorem for Large Posets -/

section RefutationOfLargeTarski

/-- Package existence of all $\mathcal{V}$-suprema in `ConstructiveOrd.{v}` into a `SupLattice`
structure. -/
noncomputable def ordSupLatticeOfHasSuprema
    (hSup : ∀ {I : Type v} (α : I → ConstructiveOrd.{v}),
      ∃ s : ConstructiveOrd.{v},
        @IsLUB _ constructiveOrdPartialOrder.toLE (Set.range α) s) :
    @SupLattice.{v, v + 1} ConstructiveOrd.{v} constructiveOrdPartialOrder :=
  @SupLattice.mk.{v, v + 1} ConstructiveOrd.{v} constructiveOrdPartialOrder fun α ↦
    Classical.choice (let ⟨s, hs⟩ := hSup α; ⟨⟨s, hs⟩⟩)

/-- `ConstructiveOrd.{v}` is not a $\mathcal{V}$-inf-lattice (the empty family has no greatest
lower bound, since `ConstructiveOrd.{v}` has no greatest element). -/
theorem not_ord_hasAllInfima :
    ¬ @HasAllInfima.{v, v + 1} ConstructiveOrd.{v} constructiveOrdPartialOrder := fun hInf ↦
  let ⟨g, hg⟩ := hInf (I := PEmpty.{v + 1}) PEmpty.elim
  not_isMaximalEl g
    (@IsGreatestEl.isMaximalEl _ constructiveOrdPartialOrder g fun x ↦
      hg.2 (by rintro _ ⟨i, _⟩; exact PEmpty.elim i))

/-- Any $\mathcal{V}$-sup-lattice structure on `ConstructiveOrd.{v}` refutes
$\mathrm{Tarski's\text{-}Theorem}_{\mathcal{V},\mathcal{V}^+,\mathcal{V}}$, because the identity
map has no greatest fixed point in `ConstructiveOrd.{v}`. -/
theorem not_tarski_of_ord_supLattice
    (sl : @SupLattice.{v, v + 1} ConstructiveOrd.{v} constructiveOrdPartialOrder) :
    ¬ TarskiGreatestFixpointPrinciple.{v, v + 1, v} := fun hTarski ↦
  let ⟨m, _, hm⟩ :=
    @hTarski ConstructiveOrd.{v} constructiveOrdPartialOrder sl
      constructiveOrdLocallySmallOrder id
      (@monotone_id _ constructiveOrdPartialOrder.toPreorder)
  not_isMaximalEl m (@IsGreatestEl.isMaximalEl _ constructiveOrdPartialOrder m fun x ↦ hm x rfl)

/-- Assuming small set quotients,
$\mathrm{Tarski's\text{-}Theorem}_{\mathcal{V},\mathcal{V}^+,\mathcal{V}}$ is false, falsified
by the large $\mathcal{V}$-sup-lattice `ConstructiveOrd.{v}`. -/
theorem not_tarski_of_hasSmallSetQuotients (hQ : HasSmallSetQuotients.{v, v, v + 1}) :
    ¬ TarskiGreatestFixpointPrinciple.{v, v + 1, v} :=
  not_tarski_of_ord_supLattice
    (ordSupLatticeOfHasSuprema (ord_hasSuprema_of_hasSmallSetQuotients hQ))

/-- Assuming set replacement,
$\mathrm{Tarski's\text{-}Theorem}_{\mathcal{V},\mathcal{V}^+,\mathcal{V}}$ is false, falsified
by the large $\mathcal{V}$-sup-lattice `ConstructiveOrd.{v}`. -/
theorem not_tarski_of_setReplacement (hSR : SetReplacement.{v, v, v, v + 1}) :
    ¬ TarskiGreatestFixpointPrinciple.{v, v + 1, v} :=
  not_tarski_of_ord_supLattice
    (ordSupLatticeOfHasSuprema (ord_hasSuprema_of_setReplacement hSR))

/-- View a type-valued equivalence relation `TypeEquivRel` as a Lean `Setoid`. -/
def TypeEquivRel.toSetoid {X : Type u} (R : TypeEquivRel.{v, u} X) : Setoid X where
  r x y := Nonempty (R.rel x y)
  iseqv := ⟨fun x ↦ ⟨R.refl x⟩, fun ⟨h⟩ ↦ ⟨R.symm h⟩, fun ⟨h₁⟩ ⟨h₂⟩ ↦ ⟨R.trans h₁ h₂⟩⟩

/-- Lean's built-in universe-preserving `Quotient` constructs an axiomatic small set quotient for
every `TypeEquivRel` without resizing axioms. -/
def leanSmallSetQuotient {X : Type u} (R : TypeEquivRel.{v, u} X) :
    AbstractSetQuotient.{v, u, max u v, t} R :=
  AbstractSetQuotient.mkOfUP
    (ULift.{v, u} (Quotient R.toSetoid))
    (fun x ↦ ULift.up (Quotient.mk R.toSetoid x))
    (fun _ _ h ↦ congrArg ULift.up (@Quotient.sound _ R.toSetoid _ _ ⟨h⟩))
    (fun f hf q ↦ Quotient.lift (s := R.toSetoid) f (fun x y ⟨h⟩ ↦ hf x y h) q.down)
    (fun _ _ _ ↦ rfl)
    (fun _ _ _ hg ↦ funext fun | ULift.up q' => Quotient.inductionOn q' hg)

/-- Small set quotients hold unconditionally in Lean's type theory via `Quotient`. -/
theorem hasSmallSetQuotients_of_leanQuotient : HasSmallSetQuotients.{u, v, t} :=
  fun _ R ↦ ⟨leanSmallSetQuotient R⟩

/-- $\mathrm{Tarski's\text{-}Theorem}_{\mathcal{V},\mathcal{V}^+,\mathcal{V}}$ is provably
false for every universe $\mathcal{V}$, falsified by the large $\mathcal{V}$-sup-lattice
`ConstructiveOrd.{v}` of small ordinals. -/
theorem not_tarski_succ : ¬ TarskiGreatestFixpointPrinciple.{v, v + 1, v} :=
  not_tarski_of_hasSmallSetQuotients hasSmallSetQuotients_of_leanQuotient

/-- Zorn's lemma generalized to locally small $\mathcal{V}$-sup-lattices (even in $\mathcal{V}^+$)
is provably false, falsified by `ConstructiveOrd.{v}` having no maximal element. -/
theorem not_zorn_locallySmall_supLattice :
    ¬ (∀ (X : Type (v + 1)) [PartialOrder X],
        SupLattice.{v, v + 1} X → LocallySmallOrder.{v, v + 1} X →
        ∃ m : X, IsMaximalEl m) := fun hZorn ↦
  let sl := ordSupLatticeOfHasSuprema
    (ord_hasSuprema_of_hasSmallSetQuotients hasSmallSetQuotients_of_leanQuotient.{v, v, v + 1})
  let ⟨m, hm⟩ :=
    @hZorn ConstructiveOrd.{v} constructiveOrdPartialOrder sl constructiveOrdLocallySmallOrder
  not_isMaximalEl m hm

end RefutationOfLargeTarski

end Papers.arxiv_2111_00482

end
