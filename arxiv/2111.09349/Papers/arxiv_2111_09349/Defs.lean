module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Svenja Huntemann, Lexi A. Nash, "The
   Polynomial Profile of Distance Games on Paths and Cycles", arXiv:2111.09349,
   https://arxiv.org/abs/2111.09349. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Domination.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Distance Games, Polynomial Profiles, and Auxiliary Boards

Foundational definitions and structural API for distance games on finite simple graphs,
following Section 2 of *The Polynomial Profile of Distance Games on Paths and Cycles*
(Svenja Huntemann and Lexi A. Nash, `arXiv:2111.09349v1`), under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2111_09349

/-! ### 1. Players and Polynomial Variables -/

section Players

/-- The two players in a distance game: Left (blue) and Right (red). -/
inductive Player
  /-- The first player, Left (blue). -/
  | left
  /-- The second player, Right (red). -/
  | right
  deriving DecidableEq, Repr

/-- Explicit `Fintype` instance for `Player`. -/
instance instFintypePlayer : Fintype Player where
  elems := {.left, .right}
  complete p := by cases p <;> simp

theorem Player.univ_eq : (Finset.univ : Finset Player) = {.left, .right} := by rfl
@[simp] theorem Player.fintype_card : Fintype.card Player = 2 := by
  rw [← Finset.card_univ, Player.univ_eq, Finset.card_pair (by decide)]
theorem card_player : Fintype.card Player = 2 := Player.fintype_card

theorem Player.forall (P : Player → Prop) : (∀ p : Player, P p) ↔ P .left ∧ P .right :=
  ⟨fun h ↦ ⟨h .left, h .right⟩, fun ⟨hl, hr⟩ p ↦ by cases p <;> assumption⟩
theorem Player.exists (P : Player → Prop) : (∃ p : Player, P p) ↔ P .left ∨ P .right :=
  ⟨fun ⟨p, hp⟩ ↦ by cases p <;> [exact Or.inl hp; exact Or.inr hp],
    fun h ↦ h.elim (fun hl ↦ ⟨.left, hl⟩) (fun hr ↦ ⟨.right, hr⟩)⟩
theorem Player.sum {M : Type*} [AddCommMonoid M] (f : Player → M) :
    ∑ p : Player, f p = f .left + f .right := by rw [Player.univ_eq, Finset.sum_pair (by decide)]
theorem Player.prod {M : Type*} [CommMonoid M] (f : Player → M) :
    ∏ p : Player, f p = f .left * f .right := by rw [Player.univ_eq, Finset.prod_pair (by decide)]
theorem Option.sum_player {M : Type*} [AddCommMonoid M] (f : Option Player → M) :
    ∑ o : Option Player, f o = f none + f (some .left) + f (some .right) := by
  rw [Fintype.sum_option, Player.sum, add_assoc]
theorem Option.prod_player {M : Type*} [CommMonoid M] (f : Option Player → M) :
    ∏ o : Option Player, f o = f none * f (some .left) * f (some .right) := by
  rw [Fintype.prod_option, Player.prod, mul_assoc]

/-- Indeterminate `x` tracking Left pieces in the bivariate polynomial profile. -/
noncomputable def varX : MvPolynomial Player ℤ := MvPolynomial.X .left
theorem varX_def : varX = MvPolynomial.X .left := by rfl
@[simp] theorem eval_varX (v : Player → ℤ) : MvPolynomial.eval v varX = v .left :=
  varX_def ▸ MvPolynomial.eval_X _

/-- Indeterminate `y` tracking Right pieces in the bivariate polynomial profile. -/
noncomputable def varY : MvPolynomial Player ℤ := MvPolynomial.X .right
theorem varY_def : varY = MvPolynomial.X .right := by rfl
@[simp] theorem eval_varY (v : Player → ℤ) : MvPolynomial.eval v varY = v .right :=
  varY_def ▸ MvPolynomial.eval_X _

/-- Indeterminate `e` tracking empty vertices in the refined polynomial profile. -/
noncomputable def varE : MvPolynomial (Option Player) ℤ := MvPolynomial.X none
theorem varE_def : varE = MvPolynomial.X none := by rfl
@[simp] theorem eval_varE (v : Option Player → ℤ) : MvPolynomial.eval v varE = v none :=
  varE_def ▸ MvPolynomial.eval_X _

/-- Indeterminate `x` tracking Left pieces in the refined polynomial profile. -/
noncomputable def rVarX : MvPolynomial (Option Player) ℤ := MvPolynomial.X (some .left)
theorem rVarX_def : rVarX = MvPolynomial.X (some .left) := by rfl
@[simp] theorem eval_rVarX (v : Option Player → ℤ) :
    MvPolynomial.eval v rVarX = v (some .left) := rVarX_def ▸ MvPolynomial.eval_X _

/-- Indeterminate `y` tracking Right pieces in the refined polynomial profile. -/
noncomputable def rVarY : MvPolynomial (Option Player) ℤ := MvPolynomial.X (some .right)
theorem rVarY_def : rVarY = MvPolynomial.X (some .right) := by rfl
@[simp] theorem eval_rVarY (v : Option Player → ℤ) :
    MvPolynomial.eval v rVarY = v (some .right) := rVarY_def ▸ MvPolynomial.eval_X _

end Players

/-! ### 2. Distance Games -/

section DistanceGames

/-- A **distance game** specified by forbidden distances `sameDist` between distinct pieces of
the same color and `oppDist` between pieces of opposite colors. -/
@[ext]
structure DistanceGame where
  /-- Forbidden graph distances between distinct pieces of the same color. -/
  sameDist : Set ℕ
  /-- Forbidden graph distances between pieces of opposite colors. -/
  oppDist : Set ℕ

/-- The distance game `Col`, with `S = {1}` and `D = ∅`. -/
def colGame : DistanceGame := ⟨{1}, ∅⟩
@[simp] theorem colGame_sameDist : colGame.sameDist = {1} := by rfl
@[simp] theorem colGame_oppDist : colGame.oppDist = ∅ := by rfl
/-- The distance game `Snort`, with `S = ∅` and `D = {1}`. -/
def snortGame : DistanceGame := ⟨∅, {1}⟩
@[simp] theorem snortGame_sameDist : snortGame.sameDist = ∅ := by rfl
@[simp] theorem snortGame_oppDist : snortGame.oppDist = {1} := by rfl
/-- The distance game `Cis`, with `S = {1}` and `D = {1}`. -/
def cisGame : DistanceGame := ⟨{1}, {1}⟩
@[simp] theorem cisGame_sameDist : cisGame.sameDist = {1} := by rfl
@[simp] theorem cisGame_oppDist : cisGame.oppDist = {1} := by rfl
/-- The generalized game `EnCol(k)`, with `S = {1, ..., k}` and `D = ∅`. -/
def enColGame (k : ℕ) : DistanceGame := ⟨Set.Icc 1 k, ∅⟩
@[simp] theorem enColGame_sameDist (k : ℕ) : (enColGame k).sameDist = Set.Icc 1 k := by rfl
@[simp] theorem enColGame_oppDist (k : ℕ) : (enColGame k).oppDist = ∅ := by rfl
/-- The generalized game `EnSnort(k)`, with `S = ∅` and `D = {1, ..., k}`. -/
def enSnortGame (k : ℕ) : DistanceGame := ⟨∅, Set.Icc 1 k⟩
@[simp] theorem enSnortGame_sameDist (k : ℕ) : (enSnortGame k).sameDist = ∅ := by rfl
@[simp] theorem enSnortGame_oppDist (k : ℕ) : (enSnortGame k).oppDist = Set.Icc 1 k := by rfl
/-- The generalized game `EnCis(k)`, with `S = D = {1, ..., k}`. -/
def enCisGame (k : ℕ) : DistanceGame := ⟨Set.Icc 1 k, Set.Icc 1 k⟩
@[simp] theorem enCisGame_sameDist (k : ℕ) : (enCisGame k).sameDist = Set.Icc 1 k := by rfl
@[simp] theorem enCisGame_oppDist (k : ℕ) : (enCisGame k).oppDist = Set.Icc 1 k := by rfl
/-- The distance-2 game `Cis_2`, with `S = D = {2}`. -/
def cis2Game : DistanceGame := ⟨{2}, {2}⟩
@[simp] theorem cis2Game_sameDist : cis2Game.sameDist = {2} := by rfl
@[simp] theorem cis2Game_oppDist : cis2Game.oppDist = {2} := by rfl

theorem enColGame_one : enColGame 1 = colGame := by ext d <;> simp
theorem enSnortGame_one : enSnortGame 1 = snortGame := by ext d <;> simp
theorem enCisGame_one : enCisGame 1 = cisGame := by ext d <;> simp

end DistanceGames

/-! ### 3. Legal Positions and Legal Colorings -/

section Positions

variable {V : Type*}

/-- A pair `(left, right)` of finite vertex subsets is a **legal position** for `G` on `B` if
`left` and `right` are disjoint, distinct same-colored pieces avoid `G.sameDist`, and
opposite-colored pieces avoid `G.oppDist`. -/
def IsLegalPosition (G : DistanceGame) (B : SimpleGraph V) (left right : Finset V) : Prop :=
  Disjoint left right ∧
    (∀ u ∈ left, ∀ v ∈ left, u ≠ v → ∀ d ∈ G.sameDist, B.edist u v ≠ (d : ℕ∞)) ∧
    (∀ u ∈ right, ∀ v ∈ right, u ≠ v → ∀ d ∈ G.sameDist, B.edist u v ≠ (d : ℕ∞)) ∧
    (∀ u ∈ left, ∀ v ∈ right, ∀ d ∈ G.oppDist, B.edist u v ≠ (d : ℕ∞))

theorem isLegalPosition_iff (G : DistanceGame) (B : SimpleGraph V) (left right : Finset V) :
    IsLegalPosition G B left right ↔
      Disjoint left right ∧
        (∀ u ∈ left, ∀ v ∈ left, u ≠ v → ∀ d ∈ G.sameDist, B.edist u v ≠ (d : ℕ∞)) ∧
        (∀ u ∈ right, ∀ v ∈ right, u ≠ v → ∀ d ∈ G.sameDist, B.edist u v ≠ (d : ℕ∞)) ∧
        (∀ u ∈ left, ∀ v ∈ right, ∀ d ∈ G.oppDist, B.edist u v ≠ (d : ℕ∞)) := by rfl

@[simp] theorem isLegalPosition_empty (G : DistanceGame) (B : SimpleGraph V) :
    IsLegalPosition G B ∅ ∅ := by simp [isLegalPosition_iff]
@[simp] theorem isLegalPosition_singleton_left (G : DistanceGame) (B : SimpleGraph V) (u : V) :
    IsLegalPosition G B {u} ∅ := by simp [isLegalPosition_iff]
@[simp] theorem isLegalPosition_singleton_right (G : DistanceGame) (B : SimpleGraph V) (u : V) :
    IsLegalPosition G B ∅ {u} := by simp [isLegalPosition_iff]
theorem IsLegalPosition.disjoint {G : DistanceGame} {B : SimpleGraph V} {left right : Finset V}
    (h : IsLegalPosition G B left right) : Disjoint left right := h.1
theorem IsLegalPosition.mono {G : DistanceGame} {B : SimpleGraph V} {L₁ L₂ R₁ R₂ : Finset V}
    (h : IsLegalPosition G B L₂ R₂) (hL : L₁ ⊆ L₂) (hR : R₁ ⊆ R₂) :
    IsLegalPosition G B L₁ R₁ :=
  ⟨h.1.mono hL hR, fun u hu v hv huv d hd ↦ h.2.1 u (hL hu) v (hL hv) huv d hd,
    fun u hu v hv huv d hd ↦ h.2.2.1 u (hR hu) v (hR hv) huv d hd,
    fun u hu v hv d hd ↦ h.2.2.2 u (hL hu) v (hR hv) d hd⟩
theorem isLegalPosition_swap_iff (G : DistanceGame) (B : SimpleGraph V) (left right : Finset V) :
    IsLegalPosition G B right left ↔ IsLegalPosition G B left right := by
  simp only [isLegalPosition_iff, disjoint_comm]
  refine ⟨fun ⟨hd, hr, hl, ho⟩ ↦ ⟨hd, hl, hr, fun u hu v hv d h ↦ B.edist_comm ▸ ho v hv u hu d h⟩,
    fun ⟨hd, hl, hr, ho⟩ ↦ ⟨hd, hr, hl, fun u hu v hv d h ↦ B.edist_comm ▸ ho v hv u hu d h⟩⟩

/-- A vertex coloring `f : V → Option Player` is a **legal coloring** for `G` on `B` if
no two distinct vertices violate the forbidden same-color or opposite-color distance rules. -/
def IsLegalColoring (G : DistanceGame) (B : SimpleGraph V) (f : V → Option Player) : Prop :=
  (∀ u v : V, u ≠ v → f u = some .left → f v = some .left →
    ∀ d ∈ G.sameDist, B.edist u v ≠ (d : ℕ∞)) ∧
  (∀ u v : V, u ≠ v → f u = some .right → f v = some .right →
    ∀ d ∈ G.sameDist, B.edist u v ≠ (d : ℕ∞)) ∧
  (∀ u v : V, f u = some .left → f v = some .right →
    ∀ d ∈ G.oppDist, B.edist u v ≠ (d : ℕ∞))

theorem isLegalColoring_iff (G : DistanceGame) (B : SimpleGraph V) (f : V → Option Player) :
    IsLegalColoring G B f ↔
      (∀ u v : V, u ≠ v → f u = some .left → f v = some .left →
        ∀ d ∈ G.sameDist, B.edist u v ≠ (d : ℕ∞)) ∧
      (∀ u v : V, u ≠ v → f u = some .right → f v = some .right →
        ∀ d ∈ G.sameDist, B.edist u v ≠ (d : ℕ∞)) ∧
      (∀ u v : V, f u = some .left → f v = some .right →
        ∀ d ∈ G.oppDist, B.edist u v ≠ (d : ℕ∞)) := by rfl

/-- Pairwise case-split characterization of `IsLegalColoring`. -/
theorem isLegalColoring_iff_forall (G : DistanceGame) (B : SimpleGraph V)
    (f : V → Option Player) :
    IsLegalColoring G B f ↔
      ∀ u v : V, u ≠ v →
        match f u, f v with
        | some .left, some .left => ∀ d ∈ G.sameDist, B.edist u v ≠ (d : ℕ∞)
        | some .right, some .right => ∀ d ∈ G.sameDist, B.edist u v ≠ (d : ℕ∞)
        | some .left, some .right => ∀ d ∈ G.oppDist, B.edist u v ≠ (d : ℕ∞)
        | some .right, some .left => ∀ d ∈ G.oppDist, B.edist u v ≠ (d : ℕ∞)
        | _, _ => True := by
  refine ⟨fun ⟨hL, hR, hO⟩ u v huv ↦ ?_, fun h ↦ ⟨?_, ?_, ?_⟩⟩
  · cases hu : f u with
    | none => simp
    | some pu => cases hv : f v with
      | none => simp
      | some pv =>
        cases pu <;> cases pv
        · exact hL u v huv hu hv
        · exact hO u v hu hv
        · exact fun d hd ↦ B.edist_comm ▸ hO v u hv hu d hd
        · exact hR u v huv hu hv
  · intro u v huv hu hv; simpa [hu, hv] using h u v huv
  · intro u v huv hu hv; simpa [hu, hv] using h u v huv
  · intro u v hu hv
    simpa [hu, hv] using h u v (fun heq ↦ by subst heq; simp [hu] at hv)

@[simp] theorem isLegalColoring_empty (G : DistanceGame) (B : SimpleGraph V) :
    IsLegalColoring G B (fun _ ↦ none) := by simp [isLegalColoring_iff]

/-- The finset of all legal positions `(left, right)` of `G` on a finite board `B`. -/
noncomputable def legalPositions [Fintype V] (G : DistanceGame) (B : SimpleGraph V) :
    Finset (Finset V × Finset V) := by
  classical exact Finset.univ.filter fun p ↦ IsLegalPosition G B p.1 p.2
@[simp] theorem mem_legalPositions [Fintype V] (G : DistanceGame) (B : SimpleGraph V)
    (p : Finset V × Finset V) :
    p ∈ legalPositions G B ↔ IsLegalPosition G B p.1 p.2 := by classical simp [legalPositions]
theorem empty_mem_legalPositions [Fintype V] (G : DistanceGame) (B : SimpleGraph V) :
    ((∅ : Finset V), (∅ : Finset V)) ∈ legalPositions G B := by simp

/-- The finset of all legal colorings `V → Option Player` of `G` on a finite board `B`. -/
noncomputable def legalColorings [Fintype V] (G : DistanceGame) (B : SimpleGraph V) :
    Finset (V → Option Player) := by
  classical exact Finset.univ.filter fun f ↦ IsLegalColoring G B f
@[simp] theorem mem_legalColorings [Fintype V] (G : DistanceGame) (B : SimpleGraph V)
    (f : V → Option Player) :
    f ∈ legalColorings G B ↔ IsLegalColoring G B f := by classical simp [legalColorings]
theorem empty_mem_legalColorings [Fintype V] (G : DistanceGame) (B : SimpleGraph V) :
    (fun _ : V ↦ (none : Option Player)) ∈ legalColorings G B := by simp

private noncomputable def posToColor {V : Type*} (L R : Finset V) (v : V) : Option Player := by
  classical exact if v ∈ L then some .left else if v ∈ R then some .right else none
private lemma posToColor_eq_left {V : Type*} {L R : Finset V} {v : V} :
    posToColor L R v = some .left ↔ v ∈ L := by
  classical simp only [posToColor]; split_ifs <;> simp_all
private lemma posToColor_eq_right {V : Type*} {L R : Finset V} (hd : Disjoint L R) {v : V} :
    posToColor L R v = some .right ↔ v ∈ R := by
  classical simp only [posToColor]; split_ifs with hL hR <;> simp_all [Finset.disjoint_left.mp hd]
private noncomputable def colorToPos {V : Type*} [Fintype V] (f : V → Option Player) :
    Finset V × Finset V :=
  (Finset.univ.filter fun v ↦ f v = some .left, Finset.univ.filter fun v ↦ f v = some .right)

/-- Bijection between `legalPositions G B` and `legalColorings G B`. -/
noncomputable def legalPositionsEquivColorings [Fintype V]
    (G : DistanceGame) (B : SimpleGraph V) :
    {p // p ∈ legalPositions G B} ≃ {f // f ∈ legalColorings G B} where
  toFun p := ⟨posToColor p.1.1 p.1.2, by
    have hp := (mem_legalPositions G B p.1).mp p.2
    rw [mem_legalColorings, isLegalColoring_iff]
    exact ⟨fun u v huv hu hv ↦ hp.2.1 u (posToColor_eq_left.mp hu) v (posToColor_eq_left.mp hv) huv,
      fun u v huv hu hv ↦ hp.2.2.1 u ((posToColor_eq_right hp.1).mp hu) v
        ((posToColor_eq_right hp.1).mp hv) huv,
      fun u v hu hv ↦ hp.2.2.2 u (posToColor_eq_left.mp hu) v ((posToColor_eq_right hp.1).mp hv)⟩⟩
  invFun f := ⟨colorToPos f.1, by
    have hf := (mem_legalColorings G B f.1).mp f.2
    simp only [mem_legalPositions, isLegalPosition_iff, colorToPos, Finset.disjoint_left,
      Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun v hL hR ↦ by simp [hL] at hR, fun u hu v hv huv ↦ hf.1 u v huv hu hv,
      fun u hu v hv huv ↦ hf.2.1 u v huv hu hv, fun u hu v hv ↦ hf.2.2 u v hu hv⟩⟩
  left_inv p := by
    have hp := (mem_legalPositions G B p.1).mp p.2
    apply Subtype.ext; ext v <;> simp [colorToPos, posToColor_eq_left, posToColor_eq_right hp.1]
  right_inv f := by
    apply Subtype.ext; funext v; classical
    simp only [colorToPos, posToColor, Finset.mem_filter, Finset.mem_univ, true_and]
    cases hv : f.1 v with | none => simp | some q => cases q <;> simp

@[simp] theorem legalPositionsEquivColorings_apply_eq_left [Fintype V]
    {G : DistanceGame} {B : SimpleGraph V} (p : {p // p ∈ legalPositions G B}) (v : V) :
    (legalPositionsEquivColorings G B p).1 v = some .left ↔ v ∈ p.1.1 := posToColor_eq_left
@[simp] theorem legalPositionsEquivColorings_apply_eq_right [Fintype V]
    {G : DistanceGame} {B : SimpleGraph V} (p : {p // p ∈ legalPositions G B}) (v : V) :
    (legalPositionsEquivColorings G B p).1 v = some .right ↔ v ∈ p.1.2 :=
  posToColor_eq_right ((mem_legalPositions G B p.1).mp p.2).1
@[simp] theorem legalPositionsEquivColorings_apply_eq_none [Fintype V]
    {G : DistanceGame} {B : SimpleGraph V} (p : {p // p ∈ legalPositions G B}) (v : V) :
    (legalPositionsEquivColorings G B p).1 v = none ↔ v ∉ p.1.1 ∧ v ∉ p.1.2 := by
  rw [← not_iff_not, not_and_or, not_not, not_not,
    ← legalPositionsEquivColorings_apply_eq_left, ← legalPositionsEquivColorings_apply_eq_right]
  cases (legalPositionsEquivColorings G B p).1 v with | none => simp | some q => cases q <;> simp
@[simp] theorem mem_fst_legalPositionsEquivColorings_symm [Fintype V]
    {G : DistanceGame} {B : SimpleGraph V} (f : {f // f ∈ legalColorings G B}) (v : V) :
    v ∈ ((legalPositionsEquivColorings G B).symm f).1.1 ↔ f.1 v = some .left := by
  simp [legalPositionsEquivColorings, colorToPos]
@[simp] theorem mem_snd_legalPositionsEquivColorings_symm [Fintype V]
    {G : DistanceGame} {B : SimpleGraph V} (f : {f // f ∈ legalColorings G B}) (v : V) :
    v ∈ ((legalPositionsEquivColorings G B).symm f).1.2 ↔ f.1 v = some .right := by
  simp [legalPositionsEquivColorings, colorToPos]

theorem card_left_legalPositionsEquivColorings [Fintype V]
    {G : DistanceGame} {B : SimpleGraph V} (p : {p // p ∈ legalPositions G B}) :
    (Finset.univ.filter fun v ↦ (legalPositionsEquivColorings G B p).1 v = some .left).card =
      p.1.1.card := by congr 1; ext v; simp
theorem card_right_legalPositionsEquivColorings [Fintype V]
    {G : DistanceGame} {B : SimpleGraph V} (p : {p // p ∈ legalPositions G B}) :
    (Finset.univ.filter fun v ↦ (legalPositionsEquivColorings G B p).1 v = some .right).card =
      p.1.2.card := by congr 1; ext v; simp
theorem card_none_legalPositionsEquivColorings [Fintype V]
    {G : DistanceGame} {B : SimpleGraph V} (p : {p // p ∈ legalPositions G B}) :
    (Finset.univ.filter fun v ↦ (legalPositionsEquivColorings G B p).1 v = none).card =
      Fintype.card V - p.1.1.card - p.1.2.card := by
  classical
  have hdisj : Disjoint p.1.1 p.1.2 := ((mem_legalPositions G B p.1).mp p.2).1
  rw [show (Finset.univ.filter fun v ↦ (legalPositionsEquivColorings G B p).1 v = none) =
      (p.1.1 ∪ p.1.2)ᶜ by ext v; simp, Finset.card_compl, Finset.card_union_of_disjoint hdisj,
    Nat.sub_sub]

end Positions

/-! ### 4. Polynomial Profile, Specializations, and Alternating Play -/

section Profiles

variable {V : Type*}

/-- The number $f_{j,r}$ of legal positions with `j` Left pieces and `r` Right pieces. -/
noncomputable def countPositions [Fintype V] (G : DistanceGame) (B : SimpleGraph V)
    (j r : ℕ) : ℕ :=
  ((legalPositions G B).filter fun p ↦ p.1.card = j ∧ p.2.card = r).card
theorem countPositions_def [Fintype V] (G : DistanceGame) (B : SimpleGraph V) (j r : ℕ) :
    countPositions G B j r =
      ((legalPositions G B).filter fun p ↦ p.1.card = j ∧ p.2.card = r).card := by rfl

/-- The **bivariate polynomial profile** $P_{G,B}(x,y)$ of `G` on `B`. -/
noncomputable def polynomialProfile [Fintype V] (G : DistanceGame) (B : SimpleGraph V) :
    MvPolynomial Player ℤ :=
  ∑ p ∈ legalPositions G B, varX ^ p.1.card * varY ^ p.2.card
theorem polynomialProfile_def [Fintype V] (G : DistanceGame) (B : SimpleGraph V) :
    polynomialProfile G B = ∑ p ∈ legalPositions G B, varX ^ p.1.card * varY ^ p.2.card := by rfl

private lemma prod_option_player [Fintype V] {R : Type*} [CommMonoid R]
    (g : Option Player → R) (f : V → Option Player) :
    (∏ v : V, g (f v)) =
      g none ^ (Finset.univ.filter fun v ↦ f v = none).card *
        g (some .left) ^ (Finset.univ.filter fun v ↦ f v = some .left).card *
        g (some .right) ^ (Finset.univ.filter fun v ↦ f v = some .right).card := by
  rw [← Finset.prod_fiberwise Finset.univ f (fun v ↦ g (f v)), Option.prod_player]
  refine congrArg₂ (· * ·) (congrArg₂ (· * ·) ?_ ?_) ?_ <;>
  · rw [Finset.prod_congr rfl fun v hv ↦ by rw [(Finset.mem_filter.mp hv).2], Finset.prod_const]

/-- Expressing `polynomialProfile` as a sum over legal colorings. -/
theorem polynomialProfile_eq_sum_colorings [Fintype V] (G : DistanceGame) (B : SimpleGraph V) :
    polynomialProfile G B =
      ∑ f ∈ legalColorings G B,
        ∏ v : V, match f v with | none => 1 | some .left => varX | some .right => varY := by
  rw [polynomialProfile_def, ← Finset.sum_coe_sort (legalPositions G B),
    ← Finset.sum_coe_sort (legalColorings G B)]
  refine Fintype.sum_equiv (legalPositionsEquivColorings G B) _ _ fun p ↦ ?_
  have hp := prod_option_player
    (fun o ↦ match o with
      | none => (1 : MvPolynomial Player ℤ) | some .left => varX | some .right => varY)
    (legalPositionsEquivColorings G B p).1
  dsimp only at hp ⊢
  rw [hp, one_pow, one_mul, card_left_legalPositionsEquivColorings,
    card_right_legalPositionsEquivColorings]

/-- Double-sum expansion $\sum_{k=0}^n \sum_{j=0}^k f_{j, k-j} x^j y^{k-j}$ of the polynomial
profile. -/
theorem polynomialProfile_eq_double_sum [Fintype V] (G : DistanceGame) (B : SimpleGraph V) :
    polynomialProfile G B =
      ∑ k ∈ Finset.Icc 0 (Fintype.card V), ∑ j ∈ Finset.Icc 0 k,
        MvPolynomial.C (countPositions G B j (k - j) : ℤ) * varX ^ j * varY ^ (k - j) := by
  classical
  rw [polynomialProfile_def, ← Finset.sum_fiberwise_of_maps_to (g := fun p ↦ p.1.card + p.2.card)
    (t := Finset.Icc 0 (Fintype.card V)) fun p hp ↦ Finset.mem_Icc.mpr ⟨Nat.zero_le _, by
      rw [← Finset.card_union_of_disjoint ((mem_legalPositions G B p).mp hp).1]
      exact Finset.card_le_univ _⟩]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun p ↦ p.1.card) (t := Finset.Icc 0 k)
    fun p hp ↦ by rw [Finset.mem_filter] at hp; exact Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjk : j ≤ k := (Finset.mem_Icc.mp hj).2
  have hcard : (((legalPositions G B).filter fun p ↦ p.1.card + p.2.card = k).filter
      fun p ↦ p.1.card = j).card = countPositions G B j (k - j) := by
    rw [countPositions_def]; congr 1; ext p; simp only [Finset.mem_filter, and_assoc]
    exact and_congr_right fun _ ↦ ⟨fun ⟨h1, h2⟩ ↦ ⟨h2, by omega⟩, fun ⟨h1, h2⟩ ↦ ⟨by omega, h1⟩⟩
  trans (∑ _p ∈ ((legalPositions G B).filter fun p ↦ p.1.card + p.2.card = k).filter
      (fun p ↦ p.1.card = j), varX ^ j * varY ^ (k - j))
  · refine Finset.sum_congr rfl fun p hp ↦ ?_
    simp only [Finset.mem_filter] at hp; rw [hp.2, show p.2.card = k - j by omega]
  · rw [Finset.sum_const, hcard, nsmul_eq_mul, MvPolynomial.C_eq_natCast, mul_assoc]

/-- Ring homomorphism setting `x = y = Polynomial.X` to pass from bivariate to univariate
polynomials. -/
noncomputable def bivariateToUnivariate : MvPolynomial Player ℤ →+* Polynomial ℤ :=
  MvPolynomial.eval₂Hom Polynomial.C (fun _ ↦ Polynomial.X)
theorem bivariateToUnivariate_def :
    bivariateToUnivariate = MvPolynomial.eval₂Hom Polynomial.C (fun _ ↦ Polynomial.X) := by rfl
theorem bivariateToUnivariate_C (n : ℤ) :
    bivariateToUnivariate (MvPolynomial.C n) = Polynomial.C n :=
  bivariateToUnivariate_def ▸ MvPolynomial.eval₂Hom_C _ _ _
@[simp] theorem bivariateToUnivariate_X (p : Player) :
    bivariateToUnivariate (MvPolynomial.X p) = Polynomial.X :=
  bivariateToUnivariate_def ▸ MvPolynomial.eval₂Hom_X' _ _ _
@[simp] theorem bivariateToUnivariate_varX : bivariateToUnivariate varX = Polynomial.X := by
  rw [varX_def, bivariateToUnivariate_X]
@[simp] theorem bivariateToUnivariate_varY : bivariateToUnivariate varY = Polynomial.X := by
  rw [varY_def, bivariateToUnivariate_X]

/-- Ring homomorphism setting `x = y = 1` to obtain the total count of positions. -/
noncomputable def bivariateToTotal : MvPolynomial Player ℤ →+* ℤ :=
  MvPolynomial.eval (fun _ ↦ (1 : ℤ))
theorem bivariateToTotal_def : bivariateToTotal = MvPolynomial.eval (fun _ ↦ (1 : ℤ)) := by rfl
theorem bivariateToTotal_C (n : ℤ) : bivariateToTotal (MvPolynomial.C n) = n := by
  rw [bivariateToTotal_def]; simp
@[simp] theorem bivariateToTotal_X (p : Player) : bivariateToTotal (MvPolynomial.X p) = 1 := by
  rw [bivariateToTotal_def]; simp
@[simp] theorem bivariateToTotal_varX : bivariateToTotal varX = 1 := by
  rw [varX_def, bivariateToTotal_X]
@[simp] theorem bivariateToTotal_varY : bivariateToTotal varY = 1 := by
  rw [varY_def, bivariateToTotal_X]
theorem bivariateToTotal_eq_eval_one_univariate (p : MvPolynomial Player ℤ) :
    bivariateToTotal p = (bivariateToUnivariate p).eval 1 := by
  change bivariateToTotal p = (Polynomial.evalRingHom 1).comp bivariateToUnivariate p
  congr 1; apply MvPolynomial.ringHom_ext <;> simp

/-- Ring homomorphism setting the empty-vertex indeterminate `e` to `1`. -/
noncomputable def dropEmpty : MvPolynomial (Option Player) ℤ →+* MvPolynomial Player ℤ :=
  MvPolynomial.eval₂Hom MvPolynomial.C
    (fun o ↦ match o with | none => 1 | some p => MvPolynomial.X p)
theorem dropEmpty_def :
    dropEmpty = MvPolynomial.eval₂Hom MvPolynomial.C
      (fun o ↦ match o with | none => 1 | some p => MvPolynomial.X p) := by rfl
theorem dropEmpty_C (n : ℤ) : dropEmpty (MvPolynomial.C n) = MvPolynomial.C n :=
  dropEmpty_def ▸ MvPolynomial.eval₂Hom_C _ _ _
@[simp] theorem dropEmpty_X_none : dropEmpty (MvPolynomial.X none) = 1 :=
  dropEmpty_def ▸ MvPolynomial.eval₂Hom_X' _ _ _
@[simp] theorem dropEmpty_X_some (p : Player) :
    dropEmpty (MvPolynomial.X (some p)) = MvPolynomial.X p :=
  dropEmpty_def ▸ MvPolynomial.eval₂Hom_X' _ _ _
@[simp] theorem dropEmpty_varE : dropEmpty varE = 1 := by rw [varE_def, dropEmpty_X_none]
@[simp] theorem dropEmpty_rVarX : dropEmpty rVarX = varX := by
  rw [rVarX_def, varX_def, dropEmpty_X_some]
@[simp] theorem dropEmpty_rVarY : dropEmpty rVarY = varY := by
  rw [rVarY_def, varY_def, dropEmpty_X_some]

/-- The **univariate polynomial profile** $P_{G,B}(x) = P_{G,B}(x, x)$. -/
noncomputable def univariateProfile [Fintype V] (G : DistanceGame) (B : SimpleGraph V) :
    Polynomial ℤ :=
  bivariateToUnivariate (polynomialProfile G B)
theorem univariateProfile_eq_map [Fintype V] (G : DistanceGame) (B : SimpleGraph V) :
    univariateProfile G B = bivariateToUnivariate (polynomialProfile G B) := by rfl
theorem univariateProfile_eq_sum [Fintype V] (G : DistanceGame) (B : SimpleGraph V) :
    univariateProfile G B = ∑ p ∈ legalPositions G B, Polynomial.X ^ (p.1.card + p.2.card) := by
  rw [univariateProfile_eq_map, polynomialProfile_def, map_sum]
  exact Finset.sum_congr rfl fun p _ ↦ by simp [pow_add]
theorem univariateProfile_eq_sum_colorings [Fintype V] (G : DistanceGame) (B : SimpleGraph V) :
    univariateProfile G B =
      ∑ f ∈ legalColorings G B,
        ∏ v : V, match f v with | none => (1 : Polynomial ℤ) | some _ => Polynomial.X := by
  rw [univariateProfile_eq_map, polynomialProfile_eq_sum_colorings, map_sum]
  refine Finset.sum_congr rfl fun f _ ↦ ?_; rw [map_prod]
  exact Finset.prod_congr rfl fun v _ ↦ by
    cases f v with | none => simp | some p => cases p <;> simp

/-- The **total number of legal positions** of `G` on `B`. -/
noncomputable def totalPositions [Fintype V] (G : DistanceGame) (B : SimpleGraph V) : ℕ :=
  (legalPositions G B).card
theorem totalPositions_def [Fintype V] (G : DistanceGame) (B : SimpleGraph V) :
    totalPositions G B = (legalPositions G B).card := by rfl
theorem totalPositions_eq_card_legalColorings [Fintype V]
    (G : DistanceGame) (B : SimpleGraph V) :
    totalPositions G B = (legalColorings G B).card := by
  rw [totalPositions_def, ← Fintype.card_coe, ← Fintype.card_coe]
  exact Fintype.card_congr (legalPositionsEquivColorings G B)
theorem totalPositions_eq_eval_one [Fintype V] (G : DistanceGame) (B : SimpleGraph V) :
    (totalPositions G B : ℤ) = (univariateProfile G B).eval 1 := by
  rw [totalPositions_def, univariateProfile_eq_sum, Polynomial.eval_finsetSum]; simp
theorem totalPositions_eq_bivariateToTotal [Fintype V] (G : DistanceGame) (B : SimpleGraph V) :
    (totalPositions G B : ℤ) = bivariateToTotal (polynomialProfile G B) := by
  rw [totalPositions_eq_eval_one, univariateProfile_eq_map, bivariateToTotal_eq_eval_one_univariate]
theorem one_le_totalPositions [Fintype V] (G : DistanceGame) (B : SimpleGraph V) :
    1 ≤ totalPositions G B := Finset.card_pos.mpr ⟨(∅, ∅), empty_mem_legalPositions G B⟩

/-- Legal positions reachable under alternating play, i.e., with `|j - r| ≤ 1`. -/
noncomputable def alternatingLegalPositions [Fintype V]
    (G : DistanceGame) (B : SimpleGraph V) : Finset (Finset V × Finset V) :=
  (legalPositions G B).filter fun p ↦ Int.natAbs ((p.1.card : ℤ) - p.2.card) ≤ 1
@[simp] theorem mem_alternatingLegalPositions [Fintype V] (G : DistanceGame) (B : SimpleGraph V)
    (p : Finset V × Finset V) :
    p ∈ alternatingLegalPositions G B ↔
      IsLegalPosition G B p.1 p.2 ∧ Int.natAbs ((p.1.card : ℤ) - p.2.card) ≤ 1 := by
  simp [alternatingLegalPositions]

/-- The alternating-play polynomial profile, retaining terms where `|deg_x - deg_y| ≤ 1`. -/
noncomputable def alternatingProfile [Fintype V] (G : DistanceGame) (B : SimpleGraph V) :
    MvPolynomial Player ℤ :=
  ∑ p ∈ alternatingLegalPositions G B, varX ^ p.1.card * varY ^ p.2.card
theorem alternatingProfile_def [Fintype V] (G : DistanceGame) (B : SimpleGraph V) :
    alternatingProfile G B =
      ∑ p ∈ alternatingLegalPositions G B, varX ^ p.1.card * varY ^ p.2.card := by rfl

/-- The **refined polynomial profile** $P_{G,B}(e, x, y)$ tracking empty vertices with `e`. -/
noncomputable def refinedProfile [Fintype V] (G : DistanceGame) (B : SimpleGraph V) :
    MvPolynomial (Option Player) ℤ :=
  ∑ p ∈ legalPositions G B,
    varE ^ (Fintype.card V - p.1.card - p.2.card) * rVarX ^ p.1.card * rVarY ^ p.2.card
theorem refinedProfile_def [Fintype V] (G : DistanceGame) (B : SimpleGraph V) :
    refinedProfile G B =
      ∑ p ∈ legalPositions G B,
        varE ^ (Fintype.card V - p.1.card - p.2.card) * rVarX ^ p.1.card * rVarY ^ p.2.card := by
  rfl

/-- Expressing `refinedProfile` as a sum over legal colorings. -/
theorem refinedProfile_eq_sum_colorings [Fintype V] (G : DistanceGame) (B : SimpleGraph V) :
    refinedProfile G B = ∑ f ∈ legalColorings G B, ∏ v : V, MvPolynomial.X (f v) := by
  rw [refinedProfile_def, ← Finset.sum_coe_sort (legalPositions G B),
    ← Finset.sum_coe_sort (legalColorings G B)]
  refine Fintype.sum_equiv (legalPositionsEquivColorings G B) _ _ fun p ↦ ?_
  rw [prod_option_player MvPolynomial.X, ← varE_def, ← rVarX_def, ← rVarY_def,
    card_none_legalPositionsEquivColorings, card_left_legalPositionsEquivColorings,
    card_right_legalPositionsEquivColorings]

theorem dropEmpty_refinedProfile [Fintype V] (G : DistanceGame) (B : SimpleGraph V) :
    dropEmpty (refinedProfile G B) = polynomialProfile G B := by
  rw [refinedProfile_def, polynomialProfile_def, map_sum]
  exact Finset.sum_congr rfl fun p _ ↦ by simp

end Profiles

/-! ### 5. Generating Functions -/

section GeneratingFunctions

/-- The bivariate polynomial profile generating function $GF_{G, B}(x, y, t)$. -/
noncomputable def profileGF (G : DistanceGame) (B : ∀ n : ℕ, SimpleGraph (Fin n)) :
    PowerSeries (MvPolynomial Player ℤ) := PowerSeries.mk fun n ↦ polynomialProfile G (B n)
theorem profileGF_def (G : DistanceGame) (B : ∀ n : ℕ, SimpleGraph (Fin n)) :
    profileGF G B = PowerSeries.mk fun n ↦ polynomialProfile G (B n) := by rfl
@[simp] theorem coeff_profileGF (G : DistanceGame) (B : ∀ n : ℕ, SimpleGraph (Fin n)) (n : ℕ) :
    PowerSeries.coeff n (profileGF G B) = polynomialProfile G (B n) := by
  rw [profileGF_def, PowerSeries.coeff_mk]

/-- The refined polynomial profile generating function $GF_{G, B}(e, x, y, t)$. -/
noncomputable def refinedProfileGF (G : DistanceGame) (B : ∀ n : ℕ, SimpleGraph (Fin n)) :
    PowerSeries (MvPolynomial (Option Player) ℤ) := PowerSeries.mk fun n ↦ refinedProfile G (B n)
theorem refinedProfileGF_def (G : DistanceGame) (B : ∀ n : ℕ, SimpleGraph (Fin n)) :
    refinedProfileGF G B = PowerSeries.mk fun n ↦ refinedProfile G (B n) := by rfl
@[simp] theorem coeff_refinedProfileGF (G : DistanceGame)
    (B : ∀ n : ℕ, SimpleGraph (Fin n)) (n : ℕ) :
    PowerSeries.coeff n (refinedProfileGF G B) = refinedProfile G (B n) := by
  rw [refinedProfileGF_def, PowerSeries.coeff_mk]
theorem map_dropEmpty_refinedProfileGF (G : DistanceGame) (B : ∀ n : ℕ, SimpleGraph (Fin n)) :
    PowerSeries.map dropEmpty (refinedProfileGF G B) = profileGF G B := by
  ext n
  rw [PowerSeries.coeff_map, coeff_refinedProfileGF, coeff_profileGF, dropEmpty_refinedProfile]

/-- The total-position generating function $GF_{G, B}(1, 1, t)$. -/
noncomputable def totalGF (G : DistanceGame) (B : ∀ n : ℕ, SimpleGraph (Fin n)) :
    PowerSeries ℤ := PowerSeries.mk fun n ↦ (totalPositions G (B n) : ℤ)
theorem totalGF_def (G : DistanceGame) (B : ∀ n : ℕ, SimpleGraph (Fin n)) :
    totalGF G B = PowerSeries.mk fun n ↦ (totalPositions G (B n) : ℤ) := by rfl
@[simp] theorem coeff_totalGF (G : DistanceGame) (B : ∀ n : ℕ, SimpleGraph (Fin n)) (n : ℕ) :
    PowerSeries.coeff n (totalGF G B) = (totalPositions G (B n) : ℤ) := by
  rw [totalGF_def, PowerSeries.coeff_mk]
theorem map_bivariateToTotal_profileGF (G : DistanceGame) (B : ∀ n : ℕ, SimpleGraph (Fin n)) :
    PowerSeries.map bivariateToTotal (profileGF G B) = totalGF G B := by
  ext n
  rw [PowerSeries.coeff_map, coeff_profileGF, coeff_totalGF, totalPositions_eq_bivariateToTotal]

/-- Characterization of rational formal power series `f = num * den⁻¹` when `den(0) = 1`. -/
theorem eq_mul_invOfUnit_one_iff {R : Type*} [CommRing R] {f num den : PowerSeries R}
    (hd : PowerSeries.constantCoeff den = 1) :
    f = num * PowerSeries.invOfUnit den 1 ↔ f * den = num := by
  have hd' : PowerSeries.constantCoeff den = ((1 : Rˣ) : R) := by simpa using hd
  refine ⟨?_, ?_⟩
  · rintro rfl; rw [mul_assoc, PowerSeries.invOfUnit_mul den 1 hd', mul_one]
  · intro h; rw [← h, mul_assoc, PowerSeries.mul_invOfUnit den 1 hd', mul_one]

/-- Coefficient-ring homomorphisms commute with `PowerSeries.invOfUnit · 1`. -/
theorem map_invOfUnit_one {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    {den : PowerSeries R} (hd : PowerSeries.constantCoeff den = 1) :
    PowerSeries.map φ (PowerSeries.invOfUnit den 1) =
      PowerSeries.invOfUnit (PowerSeries.map φ den) 1 := by
  have hmap : PowerSeries.constantCoeff (PowerSeries.map φ den) = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, hd, φ.map_one]
  have hd' : PowerSeries.constantCoeff den = ((1 : Rˣ) : R) := by simpa using hd
  rw [← one_mul (PowerSeries.invOfUnit (PowerSeries.map φ den) 1),
    eq_mul_invOfUnit_one_iff hmap, ← map_mul, PowerSeries.invOfUnit_mul den 1 hd', map_one]

end GeneratingFunctions

/-! ### 6. Auxiliary Board and Independence Polynomials -/

section AuxiliaryBoard

variable {V : Type*}

/-- The **auxiliary board** $\Gamma_{G,B}$ on `V × Player` whose edges connect conflicting
placements: same vertex with opposite players, or distinct vertices at a forbidden distance. -/
def auxiliaryBoard (G : DistanceGame) (B : SimpleGraph V) : SimpleGraph (V × Player) where
  Adj x y :=
    (x.1 = y.1 ∧ x.2 ≠ y.2) ∨
      (x.1 ≠ y.1 ∧
        ((x.2 = y.2 ∧ ∃ d ∈ G.sameDist, B.edist x.1 y.1 = (d : ℕ∞)) ∨
          (x.2 ≠ y.2 ∧ ∃ d ∈ G.oppDist, B.edist x.1 y.1 = (d : ℕ∞))))
  symm := ⟨fun x y h ↦ by
    rcases h with ⟨h1, h2⟩ | ⟨h1, ⟨h2, d, hd, hed⟩ | ⟨h2, d, hd, hed⟩⟩
    · exact Or.inl ⟨h1.symm, h2.symm⟩
    · exact Or.inr ⟨h1.symm, Or.inl ⟨h2.symm, d, hd, B.edist_comm.trans hed⟩⟩
    · exact Or.inr ⟨h1.symm, Or.inr ⟨h2.symm, d, hd, B.edist_comm.trans hed⟩⟩⟩
  loopless := ⟨fun x h ↦ by rcases h with ⟨_, h2⟩ | ⟨h1, _⟩ <;> [exact h2 rfl; exact h1 rfl]⟩

@[simp] theorem auxiliaryBoard_adj (G : DistanceGame) (B : SimpleGraph V) (x y : V × Player) :
    (auxiliaryBoard G B).Adj x y ↔
      (x.1 = y.1 ∧ x.2 ≠ y.2) ∨
        (x.1 ≠ y.1 ∧
          ((x.2 = y.2 ∧ ∃ d ∈ G.sameDist, B.edist x.1 y.1 = (d : ℕ∞)) ∨
            (x.2 ≠ y.2 ∧ ∃ d ∈ G.oppDist, B.edist x.1 y.1 = (d : ℕ∞)))) := by rfl

/-- Embedding a pair `(L, R)` of vertex finsets into `Finset (V × Player)`. -/
noncomputable def positionToAuxFinset (L R : Finset V) : Finset (V × Player) := by
  classical exact L.image (·, .left) ∪ R.image (·, .right)
@[simp] theorem mem_positionToAuxFinset (L R : Finset V) (x : V × Player) :
    x ∈ positionToAuxFinset L R ↔ (x.2 = .left ∧ x.1 ∈ L) ∨ (x.2 = .right ∧ x.1 ∈ R) := by
  classical simp only [positionToAuxFinset, Finset.mem_union, Finset.mem_image]
  rcases x with ⟨u, p⟩; cases p <;> simp
@[simp] theorem card_positionToAuxFinset (L R : Finset V) :
    (positionToAuxFinset L R).card = L.card + R.card := by
  classical
  have hd : Disjoint (L.image (·, Player.left)) (R.image (·, Player.right)) := by
    rw [Finset.disjoint_left]; rintro _ hL hR
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hL
    obtain ⟨_, _, h⟩ := Finset.mem_image.mp hR; simp at h
  rw [positionToAuxFinset, Finset.card_union_of_disjoint hd,
    Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1),
    Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1)]

/-- A pair `(L, R)` is a legal position iff `positionToAuxFinset L R` is an independent set
in `auxiliaryBoard G B`. -/
theorem isLegalPosition_iff_isIndepSet_auxiliaryBoard (G : DistanceGame) (B : SimpleGraph V)
    (L R : Finset V) :
    IsLegalPosition G B L R ↔
      (auxiliaryBoard G B).IsIndepSet (positionToAuxFinset L R : Set (V × Player)) := by
  refine ⟨fun h x hx y hy hxy hadj ↦ ?_, fun h ↦ ?_⟩
  · simp only [Finset.mem_coe, mem_positionToAuxFinset] at hx hy
    rw [auxiliaryBoard_adj] at hadj
    rcases hx with ⟨hx2, hxL⟩ | ⟨hx2, hxR⟩ <;> rcases hy with ⟨hy2, hyL⟩ | ⟨hy2, hyR⟩ <;>
      rcases hadj with ⟨h1, h2⟩ | ⟨h1, ⟨h2, d, hd, hed⟩ | ⟨h2, d, hd, hed⟩⟩ <;>
      first
      | exact h2 (hx2.trans hy2.symm)
      | exact absurd (hx2.symm.trans (h2.trans hy2)) (by decide)
      | exact Finset.disjoint_left.mp h.1 hxL (h1 ▸ hyR)
      | exact Finset.disjoint_left.mp h.1 hyL (h1 ▸ hxR)
      | exact h.2.1 x.1 hxL y.1 hyL h1 d hd hed
      | exact h.2.2.1 x.1 hxR y.1 hyR h1 d hd hed
      | exact h.2.2.2 x.1 hxL y.1 hyR d hd hed
      | exact h.2.2.2 y.1 hyL x.1 hxR d hd (B.edist_comm.trans hed)
  · refine ⟨Finset.disjoint_left.mpr fun u hL hR ↦
        h (x := (u, .left)) (y := (u, .right)) (by simp [hL]) (by simp [hR]) (by simp) (by simp),
      fun u hu v hv huv d hd hed ↦ h (x := (u, .left)) (y := (v, .left))
        (by simp [hu]) (by simp [hv]) (by simp [huv]) (by simp [huv, hd, hed]),
      fun u hu v hv huv d hd hed ↦ h (x := (u, .right)) (y := (v, .right))
        (by simp [hu]) (by simp [hv]) (by simp [huv]) (by simp [huv, hd, hed]),
      fun u hu v hv d hd hed ↦ h (x := (u, .left)) (y := (v, .right)) (by simp [hu])
        (by simp [hv]) (by simp) (by simp [show u ≠ v from fun heq ↦ by
          subst heq; exact h (x := (u, .left)) (y := (u, .right))
            (by simp [hu]) (by simp [hv]) (by simp) (by simp), hd, hed])⟩

private noncomputable def auxFinsetToPosition (I : Finset (V × Player)) : Finset V × Finset V := by
  classical
  exact ((I.filter fun x ↦ x.2 = .left).image Prod.fst,
    (I.filter fun x ↦ x.2 = .right).image Prod.fst)
private lemma auxFinsetToPosition_positionToAuxFinset (L R : Finset V) :
    auxFinsetToPosition (positionToAuxFinset L R) = (L, R) := by
  classical ext v <;> simp [auxFinsetToPosition]
private lemma positionToAuxFinset_auxFinsetToPosition (I : Finset (V × Player)) :
    positionToAuxFinset (auxFinsetToPosition I).1 (auxFinsetToPosition I).2 = I := by
  classical ext ⟨u, p⟩; cases p <;> simp [auxFinsetToPosition]

/-- Bijection between `legalPositions G B` and `(auxiliaryBoard G B).indepFinsets`. -/
noncomputable def legalPositionsEquivIndepFinsets [Fintype V]
    (G : DistanceGame) (B : SimpleGraph V) :
    {p // p ∈ legalPositions G B} ≃ {I // I ∈ (auxiliaryBoard G B).indepFinsets} where
  toFun p := ⟨positionToAuxFinset p.1.1 p.1.2, by
    rw [SimpleGraph.mem_indepFinsets, ← isLegalPosition_iff_isIndepSet_auxiliaryBoard]
    exact (mem_legalPositions G B p.1).mp p.2⟩
  invFun I := ⟨auxFinsetToPosition I.1, by
    rw [mem_legalPositions, isLegalPosition_iff_isIndepSet_auxiliaryBoard,
      positionToAuxFinset_auxFinsetToPosition]
    exact (SimpleGraph.mem_indepFinsets _ _).mp I.2⟩
  left_inv p := Subtype.ext (auxFinsetToPosition_positionToAuxFinset p.1.1 p.1.2)
  right_inv I := Subtype.ext (positionToAuxFinset_auxFinsetToPosition I.1)

@[simp] theorem coe_legalPositionsEquivIndepFinsets_apply [Fintype V]
    (G : DistanceGame) (B : SimpleGraph V) (p : {p // p ∈ legalPositions G B}) :
    (legalPositionsEquivIndepFinsets G B p).1 = positionToAuxFinset p.1.1 p.1.2 := by rfl
theorem card_legalPositionsEquivIndepFinsets [Fintype V]
    (G : DistanceGame) (B : SimpleGraph V) (p : {p // p ∈ legalPositions G B}) :
    (legalPositionsEquivIndepFinsets G B p).1.card = p.1.1.card + p.1.2.card := by simp

/-- The univariate polynomial profile equals the independence polynomial of the auxiliary board. -/
theorem univariateProfile_eq_independencePolynomial [Fintype V]
    (G : DistanceGame) (B : SimpleGraph V) :
    univariateProfile G B = (auxiliaryBoard G B).independencePolynomial := by
  rw [univariateProfile_eq_sum, SimpleGraph.independencePolynomial_def,
    ← Finset.sum_coe_sort (legalPositions G B),
    ← Finset.sum_coe_sort (auxiliaryBoard G B).indepFinsets]
  exact Fintype.sum_equiv (legalPositionsEquivIndepFinsets G B) _ _ fun p ↦ by
    rw [card_legalPositionsEquivIndepFinsets]

/-- The total number of legal positions equals the Merrifield–Simmons index of the auxiliary
board. -/
theorem totalPositions_eq_merrifieldSimmonsIndex [Fintype V]
    (G : DistanceGame) (B : SimpleGraph V) :
    totalPositions G B = (auxiliaryBoard G B).merrifieldSimmonsIndex := by
  rw [totalPositions_def, SimpleGraph.merrifieldSimmonsIndex_def,
    ← Fintype.card_coe, ← Fintype.card_coe]
  exact Fintype.card_congr (legalPositionsEquivIndepFinsets G B)

end AuxiliaryBoard

/-! ### 7. Graph Isomorphism Invariance -/

section IsoInvariance

variable {V W : Type*}

theorem Iso.isLegalPosition_iff {B₁ : SimpleGraph V} {B₂ : SimpleGraph W} (e : B₁ ≃g B₂)
    (G : DistanceGame) (L R : Finset V) :
    IsLegalPosition G B₂ (L.map e.toEquiv.toEmbedding) (R.map e.toEquiv.toEmbedding) ↔
      IsLegalPosition G B₁ L R := by
  simp only [Papers.arxiv_2111_09349.isLegalPosition_iff, Finset.disjoint_map,
    Finset.mem_map, Equiv.coe_toEmbedding, RelIso.coe_fn_toEquiv]
  refine ⟨fun ⟨hd, hL, hR, hO⟩ ↦ ⟨hd, ?_, ?_, ?_⟩, fun ⟨hd, hL, hR, hO⟩ ↦ ⟨hd, ?_, ?_, ?_⟩⟩
  · exact fun u hu v hv huv d hd' ↦
      e.edist_eq u v ▸ hL _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ (e.injective.ne huv) d hd'
  · exact fun u hu v hv huv d hd' ↦
      e.edist_eq u v ▸ hR _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ (e.injective.ne huv) d hd'
  · exact fun u hu v hv d hd' ↦
      e.edist_eq u v ▸ hO _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ d hd'
  · rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ huv d hd'
    exact (e.edist_eq u v).symm ▸ hL u hu v hv (fun h ↦ huv (congrArg e h)) d hd'
  · rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ huv d hd'
    exact (e.edist_eq u v).symm ▸ hR u hu v hv (fun h ↦ huv (congrArg e h)) d hd'
  · rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ d hd'
    exact (e.edist_eq u v).symm ▸ hO u hu v hv d hd'

theorem Iso.isLegalColoring_iff {B₁ : SimpleGraph V} {B₂ : SimpleGraph W} (e : B₁ ≃g B₂)
    (G : DistanceGame) (f : V → Option Player) :
    IsLegalColoring G B₂ (fun w ↦ f (e.symm w)) ↔ IsLegalColoring G B₁ f := by
  simp only [isLegalColoring_iff_forall]
  refine ⟨fun h u v huv ↦ ?_, fun h u₂ v₂ huv ↦ ?_⟩
  · simpa [e.edist_eq] using h (e u) (e v) (e.injective.ne huv)
  · simpa [e.symm.edist_eq] using h (e.symm u₂) (e.symm v₂) (e.symm.injective.ne huv)

private lemma finset_map_iso_symm {B₁ : SimpleGraph V} {B₂ : SimpleGraph W} (e : B₁ ≃g B₂)
    (s : Finset V) :
    (s.map e.toEquiv.toEmbedding).map e.symm.toEquiv.toEmbedding = s := by
  ext v; simp only [Finset.mem_map, Equiv.coe_toEmbedding, RelIso.coe_fn_toEquiv]
  exact ⟨fun ⟨_, ⟨u, hu, rfl⟩, h⟩ ↦ (e.symm_apply_apply u ▸ h) ▸ hu,
    fun hv ↦ ⟨e v, ⟨v, hv, rfl⟩, e.symm_apply_apply v⟩⟩

/-- A graph isomorphism induces an equivalence of legal positions. -/
noncomputable def Iso.legalPositionsEquiv [Fintype V] [Fintype W]
    {B₁ : SimpleGraph V} {B₂ : SimpleGraph W} (e : B₁ ≃g B₂) (G : DistanceGame) :
    {p // p ∈ legalPositions G B₁} ≃ {q // q ∈ legalPositions G B₂} where
  toFun p := ⟨(p.1.1.map e.toEquiv.toEmbedding, p.1.2.map e.toEquiv.toEmbedding), by
    rw [mem_legalPositions, Iso.isLegalPosition_iff e]; exact (mem_legalPositions G B₁ p.1).mp p.2⟩
  invFun q := ⟨(q.1.1.map e.symm.toEquiv.toEmbedding, q.1.2.map e.symm.toEquiv.toEmbedding), by
    rw [mem_legalPositions, Iso.isLegalPosition_iff e.symm]
    exact (mem_legalPositions G B₂ q.1).mp q.2⟩
  left_inv p := Subtype.ext <| Prod.ext
    (finset_map_iso_symm e p.1.1) (finset_map_iso_symm e p.1.2)
  right_inv q := Subtype.ext <| Prod.ext
    (finset_map_iso_symm e.symm q.1.1) (finset_map_iso_symm e.symm q.1.2)

@[simp] theorem Iso.card_fst_legalPositionsEquiv [Fintype V] [Fintype W]
    {B₁ : SimpleGraph V} {B₂ : SimpleGraph W} (e : B₁ ≃g B₂) (G : DistanceGame)
    (p : {p // p ∈ legalPositions G B₁}) :
    (Iso.legalPositionsEquiv e G p).1.1.card = p.1.1.card := Finset.card_map _
@[simp] theorem Iso.card_snd_legalPositionsEquiv [Fintype V] [Fintype W]
    {B₁ : SimpleGraph V} {B₂ : SimpleGraph W} (e : B₁ ≃g B₂) (G : DistanceGame)
    (p : {p // p ∈ legalPositions G B₁}) :
    (Iso.legalPositionsEquiv e G p).1.2.card = p.1.2.card := Finset.card_map _

private lemma countPositions_eq_sum_ite {U : Type*} [Fintype U]
    (G : DistanceGame) (B : SimpleGraph U) (j r : ℕ) :
    countPositions G B j r = ∑ p ∈ legalPositions G B,
      if p.1.card = j ∧ p.2.card = r then 1 else 0 := by
  rw [countPositions_def, Finset.card_eq_sum_ones, Finset.sum_filter]

theorem Iso.countPositions_eq [Fintype V] [Fintype W]
    {B₁ : SimpleGraph V} {B₂ : SimpleGraph W} (e : B₁ ≃g B₂) (G : DistanceGame) (j r : ℕ) :
    countPositions G B₁ j r = countPositions G B₂ j r := by
  rw [countPositions_eq_sum_ite, countPositions_eq_sum_ite,
    ← Finset.sum_coe_sort (legalPositions G B₁), ← Finset.sum_coe_sort (legalPositions G B₂)]
  exact Fintype.sum_equiv (Iso.legalPositionsEquiv e G) _ _ fun p ↦ by simp

theorem Iso.polynomialProfile_eq [Fintype V] [Fintype W]
    {B₁ : SimpleGraph V} {B₂ : SimpleGraph W} (e : B₁ ≃g B₂) (G : DistanceGame) :
    polynomialProfile G B₁ = polynomialProfile G B₂ := by
  rw [polynomialProfile_def, polynomialProfile_def,
    ← Finset.sum_coe_sort (legalPositions G B₁), ← Finset.sum_coe_sort (legalPositions G B₂)]
  exact Fintype.sum_equiv (Iso.legalPositionsEquiv e G) _ _ fun p ↦ by simp

theorem Iso.univariateProfile_eq [Fintype V] [Fintype W]
    {B₁ : SimpleGraph V} {B₂ : SimpleGraph W} (e : B₁ ≃g B₂) (G : DistanceGame) :
    univariateProfile G B₁ = univariateProfile G B₂ := by
  rw [univariateProfile_eq_map, univariateProfile_eq_map, Iso.polynomialProfile_eq e G]

theorem Iso.totalPositions_eq [Fintype V] [Fintype W]
    {B₁ : SimpleGraph V} {B₂ : SimpleGraph W} (e : B₁ ≃g B₂) (G : DistanceGame) :
    totalPositions G B₁ = totalPositions G B₂ := by
  rw [totalPositions_def, totalPositions_def, ← Fintype.card_coe, ← Fintype.card_coe]
  exact Fintype.card_congr (Iso.legalPositionsEquiv e G)

private lemma alternatingProfile_eq_sum_ite {U : Type*} [Fintype U]
    (G : DistanceGame) (B : SimpleGraph U) :
    alternatingProfile G B = ∑ p ∈ legalPositions G B,
      if Int.natAbs ((p.1.card : ℤ) - p.2.card) ≤ 1
      then varX ^ p.1.card * varY ^ p.2.card else 0 := by
  rw [alternatingProfile_def, alternatingLegalPositions, Finset.sum_filter]

theorem Iso.alternatingProfile_eq [Fintype V] [Fintype W]
    {B₁ : SimpleGraph V} {B₂ : SimpleGraph W} (e : B₁ ≃g B₂) (G : DistanceGame) :
    alternatingProfile G B₁ = alternatingProfile G B₂ := by
  rw [alternatingProfile_eq_sum_ite, alternatingProfile_eq_sum_ite,
    ← Finset.sum_coe_sort (legalPositions G B₁), ← Finset.sum_coe_sort (legalPositions G B₂)]
  exact Fintype.sum_equiv (Iso.legalPositionsEquiv e G) _ _ fun p ↦ by simp

theorem Iso.refinedProfile_eq [Fintype V] [Fintype W]
    {B₁ : SimpleGraph V} {B₂ : SimpleGraph W} (e : B₁ ≃g B₂) (G : DistanceGame) :
    refinedProfile G B₁ = refinedProfile G B₂ := by
  rw [refinedProfile_def, refinedProfile_def,
    ← Finset.sum_coe_sort (legalPositions G B₁), ← Finset.sum_coe_sort (legalPositions G B₂)]
  exact Fintype.sum_equiv (Iso.legalPositionsEquiv e G) _ _ fun p ↦ by
    simp [Fintype.card_congr e.toEquiv]

/-- A graph isomorphism induces an isomorphism of auxiliary boards. -/
def Iso.auxiliaryBoardIso {B₁ : SimpleGraph V} {B₂ : SimpleGraph W} (e : B₁ ≃g B₂)
    (G : DistanceGame) : auxiliaryBoard G B₁ ≃g auxiliaryBoard G B₂ where
  toEquiv := Equiv.prodCongr e.toEquiv (Equiv.refl Player)
  map_rel_iff' := by
    intro ⟨u, p⟩ ⟨v, q⟩; simp [auxiliaryBoard_adj, e.edist_eq, e.injective.eq_iff]

end IsoInvariance

/-! ### 8. Nontrivial Witnesses -/

section Witnesses

/-- Sanity witness: playing `Col` on $K_2$ yields `7` legal positions. -/
theorem totalPositions_colGame_top_fin_two :
    totalPositions colGame (⊤ : SimpleGraph (Fin 2)) = 7 := by
  have hpos : legalPositions colGame (⊤ : SimpleGraph (Fin 2)) =
      Finset.univ.filter fun p : Finset (Fin 2) × Finset (Fin 2) ↦
        Disjoint p.1 p.2 ∧ (∀ u ∈ p.1, ∀ v ∈ p.1, u = v) ∧ (∀ u ∈ p.2, ∀ v ∈ p.2, u = v) := by
    ext ⟨L, R⟩; simp [isLegalPosition_iff]
  rw [totalPositions_def, hpos]; decide

/-- Sanity witness: playing `Cis` on $P_2$ yields `5` legal positions. -/
theorem totalPositions_cisGame_pathGraph_two :
    totalPositions cisGame (SimpleGraph.pathGraph 2) = 5 := by
  have hpos : legalPositions cisGame (SimpleGraph.pathGraph 2) =
      Finset.univ.filter fun p : Finset (Fin 2) × Finset (Fin 2) ↦
        Disjoint p.1 p.2 ∧ (∀ u ∈ p.1, ∀ v ∈ p.1, u = v) ∧
          (∀ u ∈ p.2, ∀ v ∈ p.2, u = v) ∧ (∀ u ∈ p.1, ∀ v ∈ p.2, u = v) := by
    rw [SimpleGraph.pathGraph_two_eq_top]; ext ⟨L, R⟩; simp [isLegalPosition_iff]
  rw [totalPositions_def, hpos]; decide

end Witnesses

end Papers.arxiv_2111_09349
