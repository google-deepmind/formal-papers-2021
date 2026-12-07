module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew de Brecht, "Constructing the space
   of valuations of a quasi-Polish space as a space of ideals", arXiv:2106.15780 (v2),
   https://arxiv.org/abs/2106.15780. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.Order.ScottTopology
public import Mathlib.Topology.Sets.Opens
public import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Space of Valuations on a Topological Space

This module formalizes valuations and the space of valuations `ValuationSpace X` on an arbitrary
topological space `X` equipped with the weak topology, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2106_15780.ValuationSpace`: bundled Scott-continuous, strict, modular maps
  from `TopologicalSpace.Opens X` to `ℝ≥0∞`, with `FunLike` coercion and extensionality.
- `Papers.arxiv_2106_15780.ValuationSpace.scottContinuous`,
  `Papers.arxiv_2106_15780.ValuationSpace.monotone`,
  `Papers.arxiv_2106_15780.ValuationSpace.mkOfScottContinuous`,
  `Papers.arxiv_2106_15780.ValuationSpace.map_sup_le`,
  `Papers.arxiv_2106_15780.ValuationSpace.map_finset_sup_le`,
  `Papers.arxiv_2106_15780.ValuationSpace.map_iSup_eq_iSup`: Scott continuity, monotonicity,
  finite subadditivity, and directed join preservation.
- `Papers.arxiv_2106_15780.ValuationSpace.subbasicOpen`,
  `Papers.arxiv_2106_15780.ValuationSpace.instTopologicalSpace`,
  `Papers.arxiv_2106_15780.ValuationSpace.continuous_iff_subbasicOpen`,
  `Papers.arxiv_2106_15780.ValuationSpace.continuous_eval_withScott`,
  `Papers.arxiv_2106_15780.ValuationSpace.continuous_iff_eval_withScott`,
  `Papers.arxiv_2106_15780.ValuationSpace.instT0Space`: the weak topology on `ValuationSpace X`,
  its coordinatewise Scott-continuity characterization, and $T_0$ separation.
- `Papers.arxiv_2106_15780.ValuationSpace.homeomorphCongr`: functorial homeomorphism on
  valuation spaces induced by a homeomorphism of base spaces.
- `Papers.arxiv_2106_15780.ValuationSpace.zero`,
  `Papers.arxiv_2106_15780.ValuationSpace.dirac`,
  `Papers.arxiv_2106_15780.ValuationSpace.add`,
  `Papers.arxiv_2106_15780.ValuationSpace.smul`: zero, Dirac, sum, and scalar-multiple
  valuations, together with `Nontrivial` and $T_0$ separation witnesses.

## Source correspondence

- `Arxiv_Valuations.tex` (`arXiv:2106.15780v2`), Section 2,
  Definition 1 (lines 94–108): `ValuationSpace`, `ValuationSpace.subbasicOpen`, and
  `ValuationSpace.instTopologicalSpace`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Function Set Topology TopologicalSpace
open scoped ENNReal

namespace Papers.arxiv_2106_15780

/-- A valuation on a topological space `X`: a Scott-continuous function from the lattice of open
subsets of `X` to `[0, ∞]` satisfying strictness (`ν ⊥ = 0`) and modularity
(`ν U + ν V = ν (U ⊔ V) + ν (U ⊓ V)`). -/
structure ValuationSpace (X : Type*) [TopologicalSpace X] where
  /-- The underlying function mapping open subsets of `X` to `[0, ∞]`. -/
  toFun : Opens X → ℝ≥0∞
  /-- Continuity with respect to the Scott topologies on `Opens X` and `ℝ≥0∞`. -/
  continuous' : Continuous (fun U : WithScott (Opens X) ↦
    WithScott.toScott (toFun (WithScott.ofScott U)))
  /-- Strictness: the empty open set has valuation `0`. -/
  map_bot' : toFun ⊥ = 0
  /-- Modularity: `ν U + ν V = ν (U ⊔ V) + ν (U ⊓ V)` for all open sets `U` and `V`. -/
  modular' : ∀ U V : Opens X, toFun U + toFun V = toFun (U ⊔ V) + toFun (U ⊓ V)

namespace ValuationSpace

section Basic

variable {X : Type*} [TopologicalSpace X]

/-- `FunLike` coercion from valuations `ValuationSpace X` to functions `Opens X → ℝ≥0∞`. -/
instance instFunLike : FunLike (ValuationSpace X) (Opens X) ℝ≥0∞ where
  coe ν := ν.toFun
  coe_injective ν₁ ν₂ h := by cases ν₁; cases ν₂; congr

/-- The underlying map `toFun` equals the `FunLike` coercion. -/
@[simp]
theorem toFun_eq_coe {ν : ValuationSpace X} : ν.toFun = (ν : Opens X → ℝ≥0∞) :=
  rfl

/-- Applying a valuation constructed by `ValuationSpace.mk` reduces to applying its underlying
function. -/
@[simp, grind =]
theorem coeFn_mk (f : Opens X → ℝ≥0∞)
    (hf : Continuous (fun U : WithScott (Opens X) ↦
      WithScott.toScott (f (WithScott.ofScott U))))
    (hbot : f ⊥ = 0) (hmod : ∀ U V : Opens X, f U + f V = f (U ⊔ V) + f (U ⊓ V)) :
    ⇑(mk f hf hbot hmod) = f :=
  rfl

/-- The `FunLike` coercion from `ValuationSpace X` to `Opens X → ℝ≥0∞` is injective. -/
theorem coe_injective : Injective (DFunLike.coe : ValuationSpace X → Opens X → ℝ≥0∞) :=
  DFunLike.coe_injective

/-- Two valuations on `X` are equal if and only if they agree on all open subsets of `X`. -/
@[ext]
theorem ext {ν₁ ν₂ : ValuationSpace X} (h : ∀ U, ν₁ U = ν₂ U) : ν₁ = ν₂ :=
  DFunLike.ext ν₁ ν₂ h

/-- A valuation is continuous as a map between the Scott topologies on `Opens X` and `ℝ≥0∞`. -/
theorem continuous_withScott (ν : ValuationSpace X) :
    Continuous (fun U : WithScott (Opens X) ↦ WithScott.toScott (ν (WithScott.ofScott U))) :=
  ν.continuous'

/-- Strictness of a valuation: `ν ⊥ = 0`. -/
@[simp, grind =]
theorem map_bot (ν : ValuationSpace X) : ν ⊥ = 0 :=
  ν.map_bot'

/-- Modularity of a valuation: `ν U + ν V = ν (U ⊔ V) + ν (U ⊓ V)`. -/
theorem modular (ν : ValuationSpace X) (U V : Opens X) :
    ν U + ν V = ν (U ⊔ V) + ν (U ⊓ V) :=
  ν.modular' U V

end Basic

section ScottAndLattice

variable {X : Type*} [TopologicalSpace X]

/-- Scott continuity of `f : Opens X → ℝ≥0∞` is equivalent to continuity between the Scott
topologies `WithScott (Opens X)` and `WithScott ℝ≥0∞`. -/
theorem scottContinuous_iff_continuous_withScott {f : Opens X → ℝ≥0∞} :
    ScottContinuous f ↔
      Continuous (fun U : WithScott (Opens X) ↦
        WithScott.toScott (f (WithScott.ofScott U))) := by
  rw [← Topology.IsScott.scottContinuousOn_iff_continuous (D := Set.univ) (fun _ _ _ ↦ trivial),
    scottContinuousOn_univ]
  rfl

/-- Every valuation on `X` is Scott-continuous as a function `Opens X → ℝ≥0∞`. -/
theorem scottContinuous (ν : ValuationSpace X) : ScottContinuous (ν : Opens X → ℝ≥0∞) :=
  scottContinuous_iff_continuous_withScott.mpr ν.continuous'

/-- Every valuation on `X` is monotone with respect to open-set inclusion. -/
theorem monotone (ν : ValuationSpace X) : Monotone (ν : Opens X → ℝ≥0∞) :=
  ν.scottContinuous.monotone

/-- Monotonicity of a valuation `ν` applied to an inclusion `U ≤ V` of open sets. -/
@[gcongr]
theorem mono {ν : ValuationSpace X} {U V : Opens X} (h : U ≤ V) : ν U ≤ ν V :=
  ν.monotone h

/-- Constructs a valuation from a Scott-continuous, strict, modular function on `Opens X`. -/
def mkOfScottContinuous (f : Opens X → ℝ≥0∞) (hf : ScottContinuous f) (hbot : f ⊥ = 0)
    (hmod : ∀ U V : Opens X, f U + f V = f (U ⊔ V) + f (U ⊓ V)) : ValuationSpace X where
  toFun := f
  continuous' := scottContinuous_iff_continuous_withScott.mp hf
  map_bot' := hbot
  modular' := hmod

/-- The underlying function of `mkOfScottContinuous f hf hbot hmod` is `f`. -/
@[simp, grind =]
theorem coe_mkOfScottContinuous (f : Opens X → ℝ≥0∞) (hf : ScottContinuous f)
    (hbot : f ⊥ = 0) (hmod : ∀ U V : Opens X, f U + f V = f (U ⊔ V) + f (U ⊓ V)) :
    ⇑(mkOfScottContinuous f hf hbot hmod) = f :=
  rfl

/-- Binary subadditivity of a valuation: `ν (U ⊔ V) ≤ ν U + ν V`. -/
theorem map_sup_le (ν : ValuationSpace X) (U V : Opens X) : ν (U ⊔ V) ≤ ν U + ν V :=
  calc
    ν (U ⊔ V) ≤ ν (U ⊔ V) + ν (U ⊓ V) := le_self_add
    _ = ν U + ν V := (ν.modular U V).symm

/-- Finite subadditivity of a valuation over finite joins of open sets. -/
theorem map_finset_sup_le (ν : ValuationSpace X) {ι : Type*} (s : Finset ι)
    (f : ι → Opens X) : ν (s.sup f) ≤ ∑ i ∈ s, ν (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sup_insert, Finset.sum_insert ha]
      exact (ν.map_sup_le (f a) (s.sup f)).trans (add_le_add_right ih _)

/-- A valuation preserves directed suprema of nonempty families of open sets. -/
theorem map_sSup_eq_sSup (ν : ValuationSpace X) {S : Set (Opens X)} (hne : S.Nonempty)
    (hdir : DirectedOn (· ≤ ·) S) : ν (sSup S) = sSup (ν '' S) :=
  (ν.scottContinuous hne hdir (isLUB_sSup S)).unique (isLUB_sSup (ν '' S))

/-- A valuation preserves directed indexed joins of nonempty families of open sets. -/
theorem map_iSup_eq_iSup (ν : ValuationSpace X) {ι : Type*} [Nonempty ι] {f : ι → Opens X}
    (hf : Directed (· ≤ ·) f) : ν (⨆ i, f i) = ⨆ i, ν (f i) := by
  have hLUB := ν.scottContinuous (Set.range_nonempty f) (directedOn_range.mpr hf)
    (isLUB_iSup (f := f))
  rw [← Set.range_comp] at hLUB
  exact hLUB.unique (isLUB_iSup (f := fun i ↦ ν (f i)))

end ScottAndLattice

section WeakTopology

variable {X : Type*} [TopologicalSpace X]

/-- The subbasic open set `{ν : ValuationSpace X | q < ν U}` of the weak topology. -/
def subbasicOpen (U : Opens X) (q : ℝ≥0∞) : Set (ValuationSpace X) :=
  {ν | q < ν U}

/-- Definitional unfolding of `ValuationSpace.subbasicOpen`. -/
theorem subbasicOpen_def (U : Opens X) (q : ℝ≥0∞) :
    subbasicOpen U q = {ν : ValuationSpace X | q < ν U} :=
  rfl

/-- Membership characterization for `ValuationSpace.subbasicOpen`. -/
@[simp, grind =]
theorem mem_subbasicOpen_iff {U : Opens X} {q : ℝ≥0∞} {ν : ValuationSpace X} :
    ν ∈ subbasicOpen U q ↔ q < ν U :=
  Iff.rfl

/-- The subbasic set at threshold `⊤` is empty. -/
@[simp, grind =]
theorem subbasicOpen_top (U : Opens X) : subbasicOpen U ⊤ = ∅ := by
  ext ν
  simp

/-- The weak topology on `ValuationSpace X`, generated by `{ν | q < ν U}` for open `U` and
finite threshold `q ≠ ⊤`. -/
instance instTopologicalSpace : TopologicalSpace (ValuationSpace X) :=
  TopologicalSpace.generateFrom
    {S | ∃ (U : Opens X) (q : ℝ≥0∞), q ≠ ⊤ ∧ S = subbasicOpen U q}

/-- Every `subbasicOpen U q` is open in the weak topology on `ValuationSpace X`. -/
theorem isOpen_subbasicOpen (U : Opens X) (q : ℝ≥0∞) : IsOpen (subbasicOpen U q) := by
  by_cases hq : q = ⊤
  · subst hq
    simp [isOpen_empty]
  · exact TopologicalSpace.isOpen_generateFrom_of_mem ⟨U, q, hq, rfl⟩

/-- Continuity into `ValuationSpace X` is equivalent to preimages of subbasic open sets
`subbasicOpen U q` (`q ≠ ⊤`) being open. -/
theorem continuous_iff_subbasicOpen {Y : Type*} [TopologicalSpace Y] {f : Y → ValuationSpace X} :
    Continuous f ↔
      ∀ (U : Opens X) (q : ℝ≥0∞), q ≠ ⊤ → IsOpen (f ⁻¹' subbasicOpen U q) := by
  rw [continuous_generateFrom_iff]
  constructor
  · intro h U q hq
    exact h (subbasicOpen U q) ⟨U, q, hq, rfl⟩
  · rintro h S ⟨U, q, hq, rfl⟩
    exact h U q hq

/-- Evaluation at a fixed open set `U` is continuous into `WithScott ℝ≥0∞`. -/
theorem continuous_eval_withScott (U : Opens X) :
    Continuous (fun ν : ValuationSpace X ↦ WithScott.toScott (ν U)) := by
  rw [continuous_def]
  intro S hS
  let _ : TopologicalSpace ℝ≥0∞ := Topology.scott ℝ≥0∞ Set.univ
  have hScott : Topology.IsScott ℝ≥0∞ Set.univ := ⟨rfl⟩
  have hS' : IsOpen (WithScott.toScott ⁻¹' S) := hS
  rcases (Topology.IsScott.isOpen_iff_Iic_compl_or_univ (WithScott.toScott ⁻¹' S)).mp hS' with
    huniv | ⟨q, hq⟩
  · have hpre : (fun ν : ValuationSpace X ↦ WithScott.toScott (ν U)) ⁻¹' S = Set.univ := by
      ext ν
      have hν : ν U ∈ WithScott.toScott ⁻¹' S := by
        rw [huniv]
        trivial
      simpa using hν
    rw [hpre]
    exact isOpen_univ
  · have hpre : (fun ν : ValuationSpace X ↦ WithScott.toScott (ν U)) ⁻¹' S =
        subbasicOpen U q := by
      ext ν
      have hiff : ν U ∈ WithScott.toScott ⁻¹' S ↔ ν U ∈ (Set.Iic q)ᶜ := by rw [hq]
      simpa [Set.mem_compl_iff, Set.mem_Iic, not_le] using hiff
    rw [hpre]
    exact isOpen_subbasicOpen U q

/-- Continuity into `ValuationSpace X` is equivalent to continuity of each evaluation map into
`WithScott ℝ≥0∞`. -/
theorem continuous_iff_eval_withScott {Y : Type*} [TopologicalSpace Y]
    {f : Y → ValuationSpace X} :
    Continuous f ↔ ∀ U : Opens X, Continuous (fun y ↦ WithScott.toScott (f y U)) := by
  constructor
  · intro hf U
    exact (continuous_eval_withScott U).comp hf
  · intro h
    rw [continuous_iff_subbasicOpen]
    intro U q _
    have hopen : IsOpen ((Set.Iic (WithScott.toScott q))ᶜ : Set (WithScott ℝ≥0∞)) :=
      isClosed_Iic.isOpen_compl
    have hpre : f ⁻¹' subbasicOpen U q =
        (fun y ↦ WithScott.toScott (f y U)) ⁻¹' (Set.Iic (WithScott.toScott q))ᶜ := by
      ext y
      simp only [Set.mem_preimage, mem_subbasicOpen_iff, Set.mem_compl_iff, Set.mem_Iic]
      change q < f y U ↔ ¬ f y U ≤ q
      exact not_le.symm
    rw [hpre]
    exact hopen.preimage (h U)

/-- `ValuationSpace X` equipped with the weak topology is a $T_0$ space. -/
instance instT0Space : T0Space (ValuationSpace X) := by
  rw [t0Space_iff_inseparable]
  intro ν₁ ν₂ h
  ext U
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have hmem : ν₁ ∈ subbasicOpen U (ν₁ U) ↔ ν₂ ∈ subbasicOpen U (ν₁ U) :=
      (inseparable_iff_forall_isOpen.mp h) (subbasicOpen U (ν₁ U))
        (isOpen_subbasicOpen U (ν₁ U))
    exact lt_irrefl (ν₁ U) (hmem.mpr hlt)
  · have hmem : ν₁ ∈ subbasicOpen U (ν₂ U) ↔ ν₂ ∈ subbasicOpen U (ν₂ U) :=
      (inseparable_iff_forall_isOpen.mp h) (subbasicOpen U (ν₂ U))
        (isOpen_subbasicOpen U (ν₂ U))
    exact lt_irrefl (ν₂ U) (hmem.mp hlt)

end WeakTopology

section Functoriality

/-- A homeomorphism `e : X ≃ₜ Y` induces a homeomorphism `ValuationSpace X ≃ₜ ValuationSpace Y`
via pullback along `Opens.comap`. -/
def homeomorphCongr {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) :
    ValuationSpace X ≃ₜ ValuationSpace Y where
  toFun ν :=
    mkOfScottContinuous (fun V ↦ ν (Opens.comap (e : C(X, Y)) V))
      (ScottContinuous.comp (f := e.opensCongr.symm) (g := ν)
        (fun _ _ _ _ ha ↦ e.opensCongr.symm.isLUB_image'.mpr ha) ν.scottContinuous)
      (by simp)
      (fun U V ↦ ν.modular _ _)
  invFun μ :=
    mkOfScottContinuous (fun U ↦ μ (Opens.comap (e.symm : C(Y, X)) U))
      (ScottContinuous.comp (f := e.opensCongr) (g := μ)
        (fun _ _ _ _ ha ↦ e.opensCongr.isLUB_image'.mpr ha) μ.scottContinuous)
      (by simp)
      (fun U V ↦ μ.modular _ _)
  left_inv ν := by
    ext U
    exact DFunLike.congr_arg ν (e.opensCongr.left_inv U)
  right_inv μ := by
    ext V
    exact DFunLike.congr_arg μ (e.opensCongr.right_inv V)
  continuous_toFun := by
    rw [continuous_iff_subbasicOpen]
    intro V q _
    have hpre : (fun ν : ValuationSpace X ↦
        mkOfScottContinuous (fun W ↦ ν (Opens.comap (e : C(X, Y)) W))
          (ScottContinuous.comp (f := e.opensCongr.symm) (g := ν)
            (fun _ _ _ _ ha ↦ e.opensCongr.symm.isLUB_image'.mpr ha) ν.scottContinuous)
          (by simp) (fun U W ↦ ν.modular _ _)) ⁻¹' subbasicOpen V q =
        subbasicOpen (Opens.comap (e : C(X, Y)) V) q := by
      ext ν
      exact Iff.rfl
    rw [hpre]
    exact isOpen_subbasicOpen _ _
  continuous_invFun := by
    rw [continuous_iff_subbasicOpen]
    intro U q _
    have hpre : (fun μ : ValuationSpace Y ↦
        mkOfScottContinuous (fun W ↦ μ (Opens.comap (e.symm : C(Y, X)) W))
          (ScottContinuous.comp (f := e.opensCongr) (g := μ)
            (fun _ _ _ _ ha ↦ e.opensCongr.isLUB_image'.mpr ha) μ.scottContinuous)
          (by simp) (fun W₁ W₂ ↦ μ.modular _ _)) ⁻¹' subbasicOpen U q =
        subbasicOpen (Opens.comap (e.symm : C(Y, X)) U) q := by
      ext μ
      exact Iff.rfl
    rw [hpre]
    exact isOpen_subbasicOpen _ _

/-- Evaluation formula for `homeomorphCongr e`. -/
@[simp, grind =]
theorem homeomorphCongr_apply {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (ν : ValuationSpace X) (V : Opens Y) :
    homeomorphCongr e ν V = ν (Opens.comap (e : C(X, Y)) V) :=
  rfl

/-- Evaluation formula for `(homeomorphCongr e).symm`. -/
@[simp, grind =]
theorem homeomorphCongr_symm_apply {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (μ : ValuationSpace Y) (U : Opens X) :
    (homeomorphCongr e).symm μ U = μ (Opens.comap (e.symm : C(Y, X)) U) :=
  rfl

/-- The inverse of `homeomorphCongr e` is `homeomorphCongr e.symm`. -/
theorem homeomorphCongr_symm {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) : (homeomorphCongr e).symm = homeomorphCongr e.symm :=
  rfl

end Functoriality

section Constructions

/-- The zero valuation on `X`, assigning `0` to every open set. -/
def zero (X : Type*) [TopologicalSpace X] : ValuationSpace X :=
  mkOfScottContinuous (fun _ ↦ 0) (ScottContinuous.const 0) rfl (fun _ _ ↦ by simp)

section

variable {X : Type*} [TopologicalSpace X]

/-- `Zero` instance on `ValuationSpace X` given by `ValuationSpace.zero X`. -/
instance instZero : Zero (ValuationSpace X) :=
  ⟨zero X⟩

/-- Applying `ValuationSpace.zero X` to any open set gives `0`. -/
@[simp, grind =]
theorem zero_apply (U : Opens X) : zero X U = 0 :=
  rfl

/-- Applying `0 : ValuationSpace X` to any open set gives `0`. -/
@[simp, grind =]
theorem coe_zero_apply (U : Opens X) : (0 : ValuationSpace X) U = 0 :=
  rfl

/-- The Dirac valuation concentrated at `x : X`, assigning `1` to open sets containing `x` and
`0` otherwise. -/
def dirac (x : X) : ValuationSpace X :=
  mkOfScottContinuous (fun U : Opens X ↦ (U : Set X).indicator 1 x)
    (by
      intro d _ _ U hU
      have hUsup : U = sSup d := hU.sSup_eq.symm
      refine ⟨?_, fun b hb ↦ ?_⟩
      · rintro _ ⟨V, hVd, rfl⟩
        by_cases hxV : x ∈ V
        · have hxU : x ∈ U := hU.1 hVd hxV
          simp [hxV, hxU]
        · simp [hxV]
      · by_cases hxU : x ∈ U
        · have hmem : ∃ V ∈ d, x ∈ V := by
            rw [hUsup] at hxU
            exact Opens.mem_sSup.mp hxU
          obtain ⟨V, hVd, hxV⟩ := hmem
          have h1 : (V : Set X).indicator 1 x ≤ b := hb ⟨V, hVd, rfl⟩
          simpa [hxU, hxV] using h1
        · simp [hxU])
    (by simp)
    (by
      intro U V
      by_cases hxU : x ∈ U <;> by_cases hxV : x ∈ V <;>
        simp [hxU, hxV, add_comm])

/-- Evaluation formula for the Dirac valuation `dirac x`. -/
@[simp, grind =]
theorem dirac_apply (x : X) (U : Opens X) : dirac x U = (U : Set X).indicator 1 x :=
  rfl

/-- When `x ∈ U`, the Dirac valuation `dirac x` assigns `1` to `U`. -/
theorem dirac_apply_of_mem {x : X} {U : Opens X} (hx : x ∈ U) : dirac x U = 1 := by
  simp [hx]

/-- When `x ∉ U`, the Dirac valuation `dirac x` assigns `0` to `U`. -/
theorem dirac_apply_of_notMem {x : X} {U : Opens X} (hx : x ∉ U) : dirac x U = 0 := by
  simp [hx]

/-- The Dirac embedding `x ↦ dirac x` is continuous into `ValuationSpace X`. -/
theorem continuous_dirac : Continuous (dirac : X → ValuationSpace X) := by
  rw [continuous_iff_subbasicOpen]
  intro U q _
  by_cases hq1 : q < 1
  · have hpre : (dirac : X → ValuationSpace X) ⁻¹' subbasicOpen U q = (U : Set X) := by
      ext x
      by_cases hx : x ∈ U
      · simp [hx, hq1]
      · simp [hx]
    rw [hpre]
    exact U.isOpen
  · have h1q : 1 ≤ q := le_of_not_gt hq1
    have hpre : (dirac : X → ValuationSpace X) ⁻¹' subbasicOpen U q = ∅ := by
      ext x
      by_cases hx : x ∈ U
      · simp [hx, not_lt_of_ge h1q]
      · simp [hx]
    rw [hpre]
    exact isOpen_empty

/-- On a $T_0$ space `X`, the Dirac map `x ↦ dirac x` is injective. -/
theorem dirac_injective [T0Space X] : Injective (dirac : X → ValuationSpace X) := by
  intro x y hxy
  rw [← inseparable_iff_eq, inseparable_iff_forall_isOpen]
  intro U hU
  have hval := DFunLike.congr_fun hxy ⟨U, hU⟩
  by_cases hx : x ∈ U <;> by_cases hy : y ∈ U
  · simp [hx, hy]
  · exfalso
    simp [hx, hy] at hval
  · exfalso
    simp [hx, hy] at hval
  · simp [hx, hy]

/-- Distinct points in a $T_0$ space induce distinct Dirac valuations. -/
theorem dirac_ne_dirac_of_t0 [T0Space X] {x y : X} (hxy : x ≠ y) : dirac x ≠ dirac y :=
  fun h ↦ hxy (dirac_injective h)

/-- The pointwise sum of two valuations on `X`. -/
def add (ν₁ ν₂ : ValuationSpace X) : ValuationSpace X :=
  mkOfScottContinuous (fun U ↦ ν₁ U + ν₂ U)
    (by
      intro d hne hdir U hU
      have : Nonempty d := hne.to_subtype
      have hdir' : Directed (· ≤ ·) (Subtype.val : d → Opens X) := fun a b ↦ by
        obtain ⟨c, hcd, hac, hbc⟩ := hdir a.1 a.2 b.1 b.2
        exact ⟨⟨c, hcd⟩, hac, hbc⟩
      have h₁ : ν₁ U = ⨆ V : d, ν₁ V.1 := by
        rw [← ν₁.map_iSup_eq_iSup hdir']
        congr 1
        rw [← hU.sSup_eq, sSup_eq_iSup']
      have h₂ : ν₂ U = ⨆ V : d, ν₂ V.1 := by
        rw [← ν₂.map_iSup_eq_iSup hdir']
        congr 1
        rw [← hU.sSup_eq, sSup_eq_iSup']
      have hadd : ν₁ U + ν₂ U = ⨆ V : d, (ν₁ V.1 + ν₂ V.1) := by
        rw [h₁, h₂]
        refine ENNReal.iSup_add_iSup fun a b ↦ ?_
        obtain ⟨c, hcd, hac, hbc⟩ := hdir a.1 a.2 b.1 b.2
        exact ⟨⟨c, hcd⟩, add_le_add (ν₁.mono hac) (ν₂.mono hbc)⟩
      dsimp only
      rw [hadd]
      have hLUB : IsLUB (Set.range (fun V : d ↦ ν₁ V.1 + ν₂ V.1))
          (⨆ V : d, (ν₁ V.1 + ν₂ V.1)) := isLUB_iSup
      convert hLUB using 1
      ext y
      simp)
    (by simp)
    (by
      intro U V
      calc
        (ν₁ U + ν₂ U) + (ν₁ V + ν₂ V) = (ν₁ U + ν₁ V) + (ν₂ U + ν₂ V) := by
          ac_rfl
        _ = (ν₁ (U ⊔ V) + ν₁ (U ⊓ V)) + (ν₂ (U ⊔ V) + ν₂ (U ⊓ V)) := by
          rw [ν₁.modular U V, ν₂.modular U V]
        _ = (ν₁ (U ⊔ V) + ν₂ (U ⊔ V)) + (ν₁ (U ⊓ V) + ν₂ (U ⊓ V)) := by
          ac_rfl)

/-- `Add` instance on `ValuationSpace X` given by pointwise addition `ValuationSpace.add`. -/
instance instAdd : Add (ValuationSpace X) :=
  ⟨add⟩

/-- Evaluation formula for `ValuationSpace.add`. -/
@[simp, grind =]
theorem add_apply (ν₁ ν₂ : ValuationSpace X) (U : Opens X) :
    add ν₁ ν₂ U = ν₁ U + ν₂ U :=
  rfl

/-- Evaluation formula for addition `ν₁ + ν₂` of valuations. -/
@[simp, grind =]
theorem hadd_apply (ν₁ ν₂ : ValuationSpace X) (U : Opens X) :
    (ν₁ + ν₂) U = ν₁ U + ν₂ U :=
  rfl

/-- Scalar multiplication of a valuation on `X` by a factor `c : ℝ≥0∞`. -/
def smul (c : ℝ≥0∞) (ν : ValuationSpace X) : ValuationSpace X :=
  mkOfScottContinuous (fun U ↦ c * ν U)
    (by
      intro d hne hdir U hU
      have hν : ν U = sSup (ν '' d) := ν.map_sSup_eq_sSup hne hdir ▸ hU.sSup_eq ▸ rfl
      have hmul : c * ν U = ⨆ V ∈ d, c * ν V := by
        rw [hν, ENNReal.mul_sSup, iSup_image]
      dsimp only
      rw [hmul]
      have hLUB : IsLUB (Set.range (fun V : d ↦ c * ν V.1))
          (⨆ V : d, c * ν V.1) := isLUB_iSup
      convert hLUB using 1
      · ext y
        simp
      · rw [iSup_subtype'])
    (by simp)
    (by
      intro U V
      calc
        c * ν U + c * ν V = c * (ν U + ν V) := (mul_add c (ν U) (ν V)).symm
        _ = c * (ν (U ⊔ V) + ν (U ⊓ V)) := by rw [ν.modular U V]
        _ = c * ν (U ⊔ V) + c * ν (U ⊓ V) := mul_add c _ _)

/-- `SMul ℝ≥0∞` instance on `ValuationSpace X` given by pointwise scaling `ValuationSpace.smul`.
-/
instance instSMul : SMul ℝ≥0∞ (ValuationSpace X) :=
  ⟨smul⟩

/-- Evaluation formula for `ValuationSpace.smul`. -/
@[simp, grind =]
theorem smul_apply (c : ℝ≥0∞) (ν : ValuationSpace X) (U : Opens X) :
    smul c ν U = c * ν U :=
  rfl

/-- Evaluation formula for scalar multiplication `c • ν` of a valuation. -/
@[simp, grind =]
theorem hsmul_apply (c : ℝ≥0∞) (ν : ValuationSpace X) (U : Opens X) :
    (c • ν) U = c * ν U :=
  rfl

/-- Any nonempty topological space has a nontrivial space of valuations. -/
theorem nontrivial_valuationSpace_of_nonempty [Nonempty X] : Nontrivial (ValuationSpace X) := by
  obtain ⟨x⟩ := ‹Nonempty X›
  refine ⟨⟨0, dirac x, fun h ↦ ?_⟩⟩
  have hval := DFunLike.congr_fun h (⊤ : Opens X)
  simp at hval

/-- `Nontrivial` instance for `ValuationSpace X` whenever `X` is nonempty. -/
instance instNontrivial [Nonempty X] : Nontrivial (ValuationSpace X) :=
  nontrivial_valuationSpace_of_nonempty

end

/-- The space of valuations on `Bool` is nontrivial. -/
theorem nontrivial_valuationSpace_bool : Nontrivial (ValuationSpace Bool) :=
  nontrivial_valuationSpace_of_nonempty

/-- The Dirac valuations at `true` and `false` on `Bool` are distinct. -/
theorem dirac_true_ne_dirac_false_bool : dirac true ≠ dirac false :=
  dirac_ne_dirac_of_t0 Bool.false_ne_true.symm

end Constructions

end ValuationSpace

end Papers.arxiv_2106_15780
