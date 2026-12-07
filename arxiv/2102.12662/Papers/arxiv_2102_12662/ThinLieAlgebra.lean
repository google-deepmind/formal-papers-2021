module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sandro Mattarei, "A sandwich in thin Lie
   algebras", arXiv:2102.12662 (v2), https://arxiv.org/abs/2102.12662 (Proc. Edinb. Math. Soc.,
   II. Ser. 65 (2022), 136-145). Original paper copyright (c) 2021 Sandro Mattarei, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Algebra.Lie.Graded
public import Mathlib.FieldTheory.IsAlgClosed.Basic

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Thin Lie Algebras, Covering Property, and Diamonds

Foundational definitions and structural lemmas for positively $\mathbb{N}$-graded thin Lie
algebras, adapted from Sections 1 and 2 and Remark 6 of Sandro Mattarei, *A sandwich in thin Lie
algebras* (`arXiv:2102.12662v2` / `arXiv:2102.12662`, `Sandwiches.tex`).

## Main declarations

- **Graded bracket submodules and centralizers**: `IsPosGradedLieAlgebra`,
  `bracketRightSubmodule`, `bracketSubmodule`, `gradedCentralizer`, together with membership and
  monotonicity APIs.
- **Thin Lie algebras and diamonds**: `HasCoveringProperty`, `IsThinCoveringLieAlgebra`,
  `IsThinLieAlgebra`, `IsDiamond`, `IsSecondDiamond`, `IsSecondDiamond.unique`, and
  `IsThinLieAlgebra.exists_isSecondDiamond`.
- **Structural dimension and centralizer lemmas**:
  `bracketSubmodule_succ_eq_of_lieSpan_one`,
  `IsThinCoveringLieAlgebra.finiteDimensional_comp`,
  `IsThinCoveringLieAlgebra.ne_bot_of_pos`,
  `IsThinCoveringLieAlgebra.finrank_le_two`,
  `IsThinCoveringLieAlgebra.finrank_pos`,
  `IsThinCoveringLieAlgebra.finrank_eq_one_or_two`,
  `IsThinCoveringLieAlgebra.finrank_two_eq_one`,
  `IsThinCoveringLieAlgebra.finrank_gradedCentralizer_one_two_of_finrank_three_eq_one`,
  `IsThinCoveringLieAlgebra.gradedCentralizer_one_two_eq_bot_of_finrank_three_eq_two`,
  `IsThinCoveringLieAlgebra.exists_basis_of_span_gradedCentralizer`, and
  `IsSecondDiamond.finrank_eq_one`.
- **Adjoint restriction and algebraically closed base fields**: `adRestrictionMap`,
  `IsThinCoveringLieAlgebra.adRestrictionMap_injective`,
  `IsThinCoveringLieAlgebra.surjective_adRestrictionMap_apply`,
  `IsThinCoveringLieAlgebra.finrank_range_adRestrictionMap`, and
  `IsThinCoveringLieAlgebra.not_isDiamond_succ_of_isAlgClosed`.

## Source correspondence

- Section 1 (`Sandwiches.tex`): positive grading, covering
  property, infinite-dimensionality, homogeneous component dimension bounds (`1` or `2`), diamonds,
  and uniqueness/existence of the second diamond.
- Section 2 (`Sandwiches.tex`): $\dim L_2 = 1$,
  dichotomy for $C_{L_1}(L_2)$ according to $\dim L_3 \in \{1, 2\}$, and basis extension $\{x, y\}$
  of $L_1$ from $y \in C_{L_1}(L_2) \setminus \{0\}$.
- Remark 6 (`Sandwiches.tex`): adjoint restriction map
  $\psi_j : L_j \to \mathrm{Hom}_F(L_1, L_{j+1})$ and impossibility of consecutive diamonds over an
  algebraically closed field.
-/

@[expose] public section

namespace Papers.arxiv_2102_12662

open LieAlgebra

section GradedOperations

/-- A positively $\mathbb{N}$-graded Lie algebra over a field $F$, i.e., a graded Lie algebra
$L = \bigoplus_{i=0}^\infty L_i$ whose degree-$0$ component $L_0$ vanishes. -/
class IsPosGradedLieAlgebra (F L : Type*) [Field F] [LieRing L] [LieAlgebra F L]
    (ℒ : ℕ → Submodule F L) [GradedLieAlgebra ℒ] : Prop where
  /-- The degree-$0$ homogeneous component vanishes. -/
  zero_eq_bot : ℒ 0 = ⊥

/-- Definitional characterization of `IsPosGradedLieAlgebra`. -/
theorem isPosGradedLieAlgebra_def (F L : Type*) [Field F] [LieRing L] [LieAlgebra F L]
    (ℒ : ℕ → Submodule F L) [GradedLieAlgebra ℒ] :
    IsPosGradedLieAlgebra F L ℒ ↔ ℒ 0 = ⊥ :=
  ⟨fun h ↦ h.zero_eq_bot, fun h ↦ ⟨h⟩⟩

private lemma graded_bracket_mem {F L : Type*} [Field F] [LieRing L] [LieAlgebra F L]
    {ℒ : ℕ → Submodule F L} [GradedLieAlgebra ℒ] {i j : ℕ} {x y : L}
    (hx : x ∈ ℒ i) (hy : y ∈ ℒ j) : ⁅x, y⁆ ∈ ℒ (i + j) :=
  SetLike.GradedBracket.bracket_mem hx hy

/-- The submodule $[U, z] = \{[w, z] \mid w \in U\} = \{[z, w] \mid w \in U\}$ obtained by
bracketing elements of $U$ with $z$. -/
def bracketRightSubmodule (R L : Type*) [CommRing R] [LieRing L] [LieAlgebra R L]
    (z : L) (U : Submodule R L) : Submodule R L :=
  U.map (-ad R L z)

/-- Definitional unfolding of `bracketRightSubmodule`. -/
theorem bracketRightSubmodule_def (R L : Type*) [CommRing R] [LieRing L] [LieAlgebra R L]
    (z : L) (U : Submodule R L) :
    bracketRightSubmodule R L z U = U.map (-ad R L z) :=
  rfl

/-- Membership characterization for `bracketRightSubmodule` in terms of left
bracketing $\llbracket z, w \rrbracket$. -/
theorem mem_bracketRightSubmodule_left_iff {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    {z : L} {U : Submodule R L} {y : L} :
    y ∈ bracketRightSubmodule R L z U ↔ ∃ w ∈ U, ⁅z, w⁆ = y := by
  simp [bracketRightSubmodule]

/-- Membership characterization for `bracketRightSubmodule` in terms of right
bracketing $\llbracket w, z \rrbracket$. -/
@[simp, grind =]
theorem mem_bracketRightSubmodule_iff {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    {z : L} {U : Submodule R L} {y : L} :
    y ∈ bracketRightSubmodule R L z U ↔ ∃ w ∈ U, ⁅w, z⁆ = y := by
  rw [mem_bracketRightSubmodule_left_iff]
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact ⟨-w, U.neg_mem hw, by rw [neg_lie, lie_skew]⟩
  · rintro ⟨w, hw, rfl⟩
    exact ⟨-w, U.neg_mem hw, by rw [lie_neg, lie_skew]⟩

/-- Right bracketing with $z$ maps elements of $U$ into `bracketRightSubmodule R L z U`. -/
theorem lie_mem_bracketRightSubmodule {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    {z w : L} {U : Submodule R L} (hw : w ∈ U) :
    ⁅w, z⁆ ∈ bracketRightSubmodule R L z U :=
  mem_bracketRightSubmodule_iff.mpr ⟨w, hw, rfl⟩

/-- Left bracketing with $z$ maps elements of $U$ into `bracketRightSubmodule R L z U`. -/
theorem lie_left_mem_bracketRightSubmodule {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    {z w : L} {U : Submodule R L} (hw : w ∈ U) :
    ⁅z, w⁆ ∈ bracketRightSubmodule R L z U :=
  mem_bracketRightSubmodule_left_iff.mpr ⟨w, hw, rfl⟩

/-- Monotonicity of `bracketRightSubmodule` in the submodule argument. -/
theorem bracketRightSubmodule_mono {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    {z : L} {U V : Submodule R L} (hUV : U ≤ V) :
    bracketRightSubmodule R L z U ≤ bracketRightSubmodule R L z V :=
  Submodule.map_mono hUV

/-- Right bracketing the zero submodule yields `⊥`. -/
@[simp]
theorem bracketRightSubmodule_bot (R L : Type*) [CommRing R] [LieRing L] [LieAlgebra R L]
    (z : L) :
    bracketRightSubmodule R L z ⊥ = ⊥ :=
  Submodule.map_bot _

/-- In a graded Lie algebra, `bracketRightSubmodule F L z U` for $z \in L_i$ and $U \subseteq L_j$
lies inside $L_{i+j}$. -/
theorem bracketRightSubmodule_le_graded {F L : Type*} [Field F] [LieRing L] [LieAlgebra F L]
    {ℒ : ℕ → Submodule F L} [GradedLieAlgebra ℒ] {i j : ℕ} {z : L} {U : Submodule F L}
    (hz : z ∈ ℒ i) (hU : U ≤ ℒ j) :
    bracketRightSubmodule F L z U ≤ ℒ (i + j) := by
  intro y hy
  obtain ⟨w, hw, rfl⟩ := mem_bracketRightSubmodule_iff.mp hy
  simpa [Nat.add_comm] using graded_bracket_mem (hU hw) hz

/-- Bracketing the span of a set $s$ with $z$ equals the span of $\{[w, z] \mid w \in s\}$. -/
theorem bracketRightSubmodule_span {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    (z : L) (s : Set L) :
    bracketRightSubmodule R L z (Submodule.span R s) =
      Submodule.span R ((fun w ↦ ⁅w, z⁆) '' s) := by
  rw [bracketRightSubmodule_def, Submodule.map_span]
  congr 1
  ext y
  simp

/-- Bracketing a one-dimensional span $R \cdot w$ with $z$ yields $R \cdot [w, z]$. -/
theorem bracketRightSubmodule_span_singleton {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    (z w : L) :
    bracketRightSubmodule R L z (Submodule.span R {w}) = Submodule.span R {⁅w, z⁆} := by
  rw [bracketRightSubmodule_span, Set.image_singleton]

/-- The submodule $[U, V]$ spanned by all Lie brackets $[u, v]$ with $u \in U$ and $v \in V$. -/
def bracketSubmodule (R L : Type*) [CommRing R] [LieRing L] [LieAlgebra R L]
    (U V : Submodule R L) : Submodule R L :=
  Submodule.span R {x | ∃ u ∈ U, ∃ v ∈ V, ⁅u, v⁆ = x}

/-- Definitional unfolding of `bracketSubmodule`. -/
theorem bracketSubmodule_def (R L : Type*) [CommRing R] [LieRing L] [LieAlgebra R L]
    (U V : Submodule R L) :
    bracketSubmodule R L U V = Submodule.span R {x | ∃ u ∈ U, ∃ v ∈ V, ⁅u, v⁆ = x} :=
  rfl

/-- Brackets of elements $u \in U$ and $v \in V$ belong to `bracketSubmodule R L U V`. -/
theorem lie_mem_bracketSubmodule {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    {U V : Submodule R L} {u v : L} (hu : u ∈ U) (hv : v ∈ V) :
    ⁅u, v⁆ ∈ bracketSubmodule R L U V :=
  Submodule.subset_span ⟨u, hu, v, hv, rfl⟩

/-- Monotonicity of `bracketSubmodule` in both submodule arguments. -/
theorem bracketSubmodule_mono {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    {U₁ U₂ V₁ V₂ : Submodule R L} (hU : U₁ ≤ U₂) (hV : V₁ ≤ V₂) :
    bracketSubmodule R L U₁ V₁ ≤ bracketSubmodule R L U₂ V₂ :=
  Submodule.span_mono fun _ ⟨u, hu, v, hv, hx⟩ ↦ ⟨u, hU hu, v, hV hv, hx⟩

/-- Symmetry of `bracketSubmodule`. -/
theorem bracketSubmodule_comm (R L : Type*) [CommRing R] [LieRing L] [LieAlgebra R L]
    (U V : Submodule R L) :
    bracketSubmodule R L U V = bracketSubmodule R L V U := by
  refine le_antisymm ?_ ?_ <;>
  · rw [bracketSubmodule_def, Submodule.span_le]
    rintro _ ⟨u, hu, v, hv, rfl⟩
    rw [← lie_skew]
    exact Submodule.neg_mem _ (lie_mem_bracketSubmodule hv hu)

/-- Bracketing `⊥` on the left yields `⊥`. -/
@[simp]
theorem bracketSubmodule_bot_left (R L : Type*) [CommRing R] [LieRing L] [LieAlgebra R L]
    (V : Submodule R L) :
    bracketSubmodule R L ⊥ V = ⊥ := by
  rw [eq_bot_iff, bracketSubmodule_def, Submodule.span_le]
  rintro _ ⟨u, hu, v, -, rfl⟩
  rw [(Submodule.mem_bot R).mp hu, zero_lie]
  exact Submodule.zero_mem ⊥

/-- Bracketing `⊥` on the right yields `⊥`. -/
@[simp]
theorem bracketSubmodule_bot_right (R L : Type*) [CommRing R] [LieRing L] [LieAlgebra R L]
    (U : Submodule R L) :
    bracketSubmodule R L U ⊥ = ⊥ := by
  rw [bracketSubmodule_comm, bracketSubmodule_bot_left]

/-- For $z \in V$, `bracketRightSubmodule R L z U` is contained in `bracketSubmodule R L U V`. -/
theorem bracketRightSubmodule_le_bracketSubmodule {R L : Type*} [CommRing R] [LieRing L]
    [LieAlgebra R L] {z : L} {U V : Submodule R L} (hz : z ∈ V) :
    bracketRightSubmodule R L z U ≤ bracketSubmodule R L U V := by
  intro y hy
  obtain ⟨w, hw, rfl⟩ := mem_bracketRightSubmodule_iff.mp hy
  exact lie_mem_bracketSubmodule hw hz

/-- In a graded Lie algebra, `bracketSubmodule F L U V` for $U \subseteq L_i$ and $V \subseteq L_j$
lies inside $L_{i+j}$. -/
theorem bracketSubmodule_le_graded {F L : Type*} [Field F] [LieRing L] [LieAlgebra F L]
    {ℒ : ℕ → Submodule F L} [GradedLieAlgebra ℒ] {i j : ℕ} {U V : Submodule F L}
    (hU : U ≤ ℒ i) (hV : V ≤ ℒ j) :
    bracketSubmodule F L U V ≤ ℒ (i + j) := by
  rw [bracketSubmodule_def, Submodule.span_le]
  rintro _ ⟨u, hu, v, hv, rfl⟩
  exact graded_bracket_mem (hU hu) (hV hv)

/-- The graded centralizer $C_{L_i}(L_j) = \{u \in L_i \mid [u, v] = 0 \text{ for all } v \in L_j\}$
as a submodule of $L$. -/
def gradedCentralizer (R L : Type*) [CommRing R] [LieRing L] [LieAlgebra R L]
    (ℒ : ℕ → Submodule R L) (i j : ℕ) : Submodule R L where
  carrier := {u ∈ ℒ i | ∀ v ∈ ℒ j, ⁅u, v⁆ = 0}
  zero_mem' := ⟨(ℒ i).zero_mem, fun _ _ ↦ zero_lie _⟩
  add_mem' ha hb :=
    ⟨(ℒ i).add_mem ha.1 hb.1, fun v hv ↦ by rw [add_lie, ha.2 v hv, hb.2 v hv, add_zero]⟩
  smul_mem' c u hu :=
    ⟨(ℒ i).smul_mem c hu.1, fun v hv ↦ by rw [smul_lie, hu.2 v hv, smul_zero]⟩

/-- Definitional carrier characterization of `gradedCentralizer`. -/
theorem gradedCentralizer_def (R L : Type*) [CommRing R] [LieRing L] [LieAlgebra R L]
    (ℒ : ℕ → Submodule R L) (i j : ℕ) :
    (gradedCentralizer R L ℒ i j : Set L) = {u ∈ ℒ i | ∀ v ∈ ℒ j, ⁅u, v⁆ = 0} :=
  rfl

/-- Membership characterization for `gradedCentralizer`. -/
@[simp, grind =]
theorem mem_gradedCentralizer_iff {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    {ℒ : ℕ → Submodule R L} {i j : ℕ} {u : L} :
    u ∈ gradedCentralizer R L ℒ i j ↔ u ∈ ℒ i ∧ ∀ v ∈ ℒ j, ⁅u, v⁆ = 0 :=
  Iff.rfl

/-- The graded centralizer $C_{L_i}(L_j)$ is a submodule of $L_i$. -/
theorem gradedCentralizer_le (R L : Type*) [CommRing R] [LieRing L] [LieAlgebra R L]
    (ℒ : ℕ → Submodule R L) (i j : ℕ) :
    gradedCentralizer R L ℒ i j ≤ ℒ i :=
  fun _ hu ↦ hu.1

end GradedOperations

section ThinDefinitions

/-- The covering property for an $\mathbb{N}$-graded Lie algebra: for every $i \ge 1$ and every
nonzero $z \in L_i$, bracketing $z$ with $L_1$ covers $L_{i+1}$, i.e., $[z L_1] = L_{i+1}$. -/
class HasCoveringProperty (F L : Type*) [Field F] [LieRing L] [LieAlgebra F L]
    (ℒ : ℕ → Submodule F L) : Prop where
  /-- Every nonzero homogeneous element of positive degree $i \ge 1$ covers $L_{i+1}$ via
  bracketing with $L_1$. -/
  covering : ∀ i : ℕ, 1 ≤ i → ∀ z ∈ ℒ i, z ≠ 0 → bracketRightSubmodule F L z (ℒ 1) = ℒ (i + 1)

/-- Definitional characterization of `HasCoveringProperty`. -/
theorem hasCoveringProperty_def (F L : Type*) [Field F] [LieRing L] [LieAlgebra F L]
    (ℒ : ℕ → Submodule F L) :
    HasCoveringProperty F L ℒ ↔
      ∀ i : ℕ, 1 ≤ i → ∀ z ∈ ℒ i, z ≠ 0 → bracketRightSubmodule F L z (ℒ 1) = ℒ (i + 1) :=
  ⟨fun h ↦ h.covering, fun h ↦ ⟨h⟩⟩

/-- An infinite-dimensional positively graded Lie algebra with $\dim L_1 = 2$, $L_1$ generating $L$,
and the covering property (covering both thin Lie algebras and graded Lie algebras of maximal
class). -/
class IsThinCoveringLieAlgebra (F L : Type*) [Field F] [LieRing L] [LieAlgebra F L]
    (ℒ : ℕ → Submodule F L) [GradedLieAlgebra ℒ] : Prop extends
    IsPosGradedLieAlgebra F L ℒ, HasCoveringProperty F L ℒ where
  /-- The first homogeneous component $L_1$ has dimension $2$. -/
  finrank_one : Module.finrank F (ℒ 1) = 2
  /-- The first homogeneous component $L_1$ generates $L$ as a Lie algebra. -/
  lieSpan_one : LieSubalgebra.lieSpan F L (ℒ 1 : Set L) = ⊤
  /-- The Lie algebra $L$ is infinite-dimensional over $F$. -/
  infinite_dimensional : ¬ FiniteDimensional F L

/-- An infinite-dimensional thin Lie algebra: a positively graded Lie algebra with $\dim L_1 = 2$,
$L_1$ generating $L$, the covering property, infinite dimension, and at least one diamond $L_k$
with $k > 1$. -/
class IsThinLieAlgebra (F L : Type*) [Field F] [LieRing L] [LieAlgebra F L]
    (ℒ : ℕ → Submodule F L) [GradedLieAlgebra ℒ] : Prop extends
    IsThinCoveringLieAlgebra F L ℒ where
  /-- Existence of at least one diamond beyond degree $1$. -/
  exists_diamond : ∃ k : ℕ, 1 < k ∧ Module.finrank F (ℒ k) = 2

/-- A homogeneous component $L_k$ of a graded Lie algebra is a *diamond* if $\dim_F L_k = 2$. -/
def IsDiamond (F L : Type*) [Field F] [LieRing L] [LieAlgebra F L]
    (ℒ : ℕ → Submodule F L) (k : ℕ) : Prop :=
  Module.finrank F (ℒ k) = 2

/-- Definitional unfolding of `IsDiamond`. -/
theorem isDiamond_def (F L : Type*) [Field F] [LieRing L] [LieAlgebra F L]
    (ℒ : ℕ → Submodule F L) (k : ℕ) :
    IsDiamond F L ℒ k ↔ Module.finrank F (ℒ k) = 2 :=
  Iff.rfl

/-- Characterization of `IsDiamond` in terms of `Module.finrank`. -/
@[simp, grind =]
theorem isDiamond_iff {F L : Type*} [Field F] [LieRing L] [LieAlgebra F L]
    {ℒ : ℕ → Submodule F L} {k : ℕ} :
    IsDiamond F L ℒ k ↔ Module.finrank F (ℒ k) = 2 :=
  Iff.rfl

/-- A homogeneous component $L_k$ is the *second diamond* if $k > 1$, $L_k$ is a diamond, and
no $L_j$ with $1 < j < k$ is a diamond. -/
def IsSecondDiamond (F L : Type*) [Field F] [LieRing L] [LieAlgebra F L]
    (ℒ : ℕ → Submodule F L) (k : ℕ) : Prop :=
  1 < k ∧ IsDiamond F L ℒ k ∧ ∀ j : ℕ, 1 < j → j < k → ¬ IsDiamond F L ℒ j

/-- Definitional unfolding of `IsSecondDiamond`. -/
theorem isSecondDiamond_def (F L : Type*) [Field F] [LieRing L] [LieAlgebra F L]
    (ℒ : ℕ → Submodule F L) (k : ℕ) :
    IsSecondDiamond F L ℒ k ↔
      1 < k ∧ IsDiamond F L ℒ k ∧ ∀ j : ℕ, 1 < j → j < k → ¬ IsDiamond F L ℒ j :=
  Iff.rfl

/-- Equivalence characterization of `IsSecondDiamond`. -/
theorem isSecondDiamond_iff {F L : Type*} [Field F] [LieRing L] [LieAlgebra F L]
    {ℒ : ℕ → Submodule F L} {k : ℕ} :
    IsSecondDiamond F L ℒ k ↔
      1 < k ∧ IsDiamond F L ℒ k ∧ ∀ j : ℕ, 1 < j → j < k → ¬ IsDiamond F L ℒ j :=
  Iff.rfl

/-- The degree of the second diamond is unique. -/
theorem IsSecondDiamond.unique {F L : Type*} [Field F] [LieRing L] [LieAlgebra F L]
    {ℒ : ℕ → Submodule F L} {k₁ k₂ : ℕ}
    (h₁ : IsSecondDiamond F L ℒ k₁) (h₂ : IsSecondDiamond F L ℒ k₂) :
    k₁ = k₂ := by
  rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
  · exact absurd h₁.2.1 (h₂.2.2 k₁ h₁.1 hlt)
  · rfl
  · exact absurd h₂.2.1 (h₁.2.2 k₂ h₂.1 hgt)

/-- Every thin Lie algebra possesses a second diamond. -/
theorem IsThinLieAlgebra.exists_isSecondDiamond (F L : Type*) [Field F] [LieRing L]
    [LieAlgebra F L] (ℒ : ℕ → Submodule F L) [GradedLieAlgebra ℒ] [IsThinLieAlgebra F L ℒ] :
    ∃ k : ℕ, IsSecondDiamond F L ℒ k := by
  classical
  have hex : ∃ k : ℕ, 1 < k ∧ IsDiamond F L ℒ k := IsThinLieAlgebra.exists_diamond
  refine ⟨Nat.find hex, ?_, ?_, ?_⟩
  · exact (Nat.find_spec hex).1
  · exact (Nat.find_spec hex).2
  · intro j hj₁ hjk hd
    exact Nat.find_min hex hjk ⟨hj₁, hd⟩

end ThinDefinitions

section StructureLemmas

private def genPiece {F L : Type*} [Field F] [LieRing L] [LieAlgebra F L]
    (ℒ : ℕ → Submodule F L) : ℕ → Submodule F L
  | 0 => ⊥
  | 1 => ℒ 1
  | i + 2 => bracketSubmodule F L (genPiece ℒ (i + 1)) (ℒ 1)

private lemma genPiece_le {F L : Type*} [Field F] [LieRing L] [LieAlgebra F L]
    (ℒ : ℕ → Submodule F L) [GradedLieAlgebra ℒ] [IsPosGradedLieAlgebra F L ℒ] (i : ℕ) :
    genPiece ℒ i ≤ ℒ i := by
  induction i with
  | zero => rw [genPiece, IsPosGradedLieAlgebra.zero_eq_bot (ℒ := ℒ)]
  | succ i ih =>
    cases i with
    | zero => exact le_rfl
    | succ k =>
      rw [genPiece]
      exact bracketSubmodule_le_graded ih le_rfl

private lemma lie_mem_genPiece_one {F L : Type*} [Field F] [LieRing L] [LieAlgebra F L]
    (ℒ : ℕ → Submodule F L) (i : ℕ) {x y : L} (hx : x ∈ genPiece ℒ i) (hy : y ∈ ℒ 1) :
    ⁅x, y⁆ ∈ genPiece ℒ (i + 1) := by
  cases i with
  | zero =>
    rw [genPiece, Submodule.mem_bot] at hx
    rw [hx, zero_lie]
    exact Submodule.zero_mem _
  | succ k =>
    rw [genPiece]
    exact lie_mem_bracketSubmodule hx hy

private lemma lie_mem_genPiece {F L : Type*} [Field F] [LieRing L] [LieAlgebra F L]
    (ℒ : ℕ → Submodule F L) (j : ℕ) :
    ∀ (i : ℕ) {x y : L}, x ∈ genPiece ℒ i → y ∈ genPiece ℒ j → ⁅x, y⁆ ∈ genPiece ℒ (i + j) := by
  induction j with
  | zero =>
    intro i x y _ hy
    rw [genPiece, Submodule.mem_bot] at hy
    rw [hy, lie_zero]
    exact Submodule.zero_mem _
  | succ j ih =>
    cases j with
    | zero =>
      intro i x y hx hy
      exact lie_mem_genPiece_one ℒ i hx hy
    | succ k =>
      intro i x y hx hy
      rw [genPiece, bracketSubmodule_def] at hy
      refine Submodule.span_induction (p := fun y _ ↦ ⁅x, y⁆ ∈ genPiece ℒ (i + (k + 2)))
        ?_ ?_ ?_ ?_ hy
      · rintro _ ⟨u, hu, v, hv, rfl⟩
        rw [leibniz_lie]
        refine Submodule.add_mem _ ?_ ?_
        · have hxu : ⁅x, u⁆ ∈ genPiece ℒ (i + (k + 1)) := ih i hx hu
          simpa [Nat.add_assoc] using lie_mem_genPiece_one ℒ (i + (k + 1)) hxu hv
        · rw [← lie_skew]
          refine Submodule.neg_mem _ ?_
          have hxv : ⁅x, v⁆ ∈ genPiece ℒ (i + 1) := lie_mem_genPiece_one ℒ i hx hv
          have hxvu : ⁅⁅x, v⁆, u⁆ ∈ genPiece ℒ ((i + 1) + (k + 1)) := ih (i + 1) hxv hu
          simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hxvu
      · rw [lie_zero]
        exact Submodule.zero_mem _
      · intro a b _ _ ha hb
        rw [lie_add]
        exact Submodule.add_mem _ ha hb
      · intro c a _ ha
        rw [lie_smul]
        exact Submodule.smul_mem _ c ha

/-- If a positively $\mathbb{N}$-graded Lie algebra $L$ is generated by $L_1$, then
$[L_i, L_1] = L_{i+1}$ for every $i \ge 1$. -/
theorem bracketSubmodule_succ_eq_of_lieSpan_one {F L : Type*} [Field F] [LieRing L] [LieAlgebra F L]
    (ℒ : ℕ → Submodule F L) [GradedLieAlgebra ℒ] [IsPosGradedLieAlgebra F L ℒ]
    (hspan : LieSubalgebra.lieSpan F L (ℒ 1 : Set L) = ⊤) {i : ℕ} (hi : 1 ≤ i) :
    bracketSubmodule F L (ℒ i) (ℒ 1) = ℒ (i + 1) := by
  let S : Submodule F L := ⨆ n : ℕ, genPiece ℒ n
  have hS_lie : ∀ {x y : L}, x ∈ S → y ∈ S → ⁅x, y⁆ ∈ S := by
    intro x y hx hy
    refine Submodule.iSup_induction _ (motive := fun x ↦ ⁅x, y⁆ ∈ S) hx ?_ ?_ ?_
    · intro n x hxn
      refine Submodule.iSup_induction _ (motive := fun y ↦ ⁅x, y⁆ ∈ S) hy ?_ ?_ ?_
      · intro m y hym
        exact Submodule.mem_iSup_of_mem (n + m) (lie_mem_genPiece ℒ m n hxn hym)
      · rw [lie_zero]
        exact S.zero_mem
      · intro y₁ y₂ hy₁ hy₂
        rw [lie_add]
        exact S.add_mem hy₁ hy₂
    · rw [zero_lie]
      exact S.zero_mem
    · intro x₁ x₂ hx₁ hx₂
      rw [add_lie]
      exact S.add_mem hx₁ hx₂
  let K : LieSubalgebra F L := { S with lie_mem' := hS_lie }
  have hL1_le_K : (ℒ 1 : Set L) ⊆ K := by
    intro x hx
    exact Submodule.mem_iSup_of_mem 1 hx
  have hK_top : K = ⊤ :=
    eq_top_iff.mpr (hspan ▸ (LieSubalgebra.lieSpan_le.mpr hL1_le_K))
  have hS_top : S = ⊤ := by
    simpa [K] using congrArg LieSubalgebra.toSubmodule hK_top
  have hdecomp : ∀ (w : L) (n : ℕ), ((DirectSum.decompose ℒ w n : ℒ n) : L) ∈ genPiece ℒ n := by
    intro w n
    have hw : w ∈ S := hS_top ▸ Submodule.mem_top
    refine Submodule.iSup_induction _
      (motive := fun w ↦ ((DirectSum.decompose ℒ w n : ℒ n) : L) ∈ genPiece ℒ n) hw ?_ ?_ ?_
    · intro m y hym
      by_cases hmn : m = n
      · subst hmn
        rw [DirectSum.decompose_of_mem_same ℒ (genPiece_le ℒ m hym)]
        exact hym
      · rw [DirectSum.decompose_of_mem_ne ℒ (genPiece_le ℒ m hym) hmn]
        exact (genPiece ℒ n).zero_mem
    · simp only [DirectSum.decompose_zero, DirectSum.zero_apply, ZeroMemClass.coe_zero,
        Submodule.zero_mem]
    · intro a b ha hb
      rw [DirectSum.decompose_add, DirectSum.add_apply, Submodule.coe_add]
      exact (genPiece ℒ n).add_mem ha hb
  have hgen_eq : ∀ n : ℕ, genPiece ℒ n = ℒ n := by
    intro n
    refine le_antisymm (genPiece_le ℒ n) fun w hw ↦ ?_
    have hmem := hdecomp w n
    rwa [DirectSum.decompose_of_mem_same ℒ hw] at hmem
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hi
  rw [← hgen_eq (k + 1), ← hgen_eq (k + 2), genPiece]

/-- In a `IsThinCoveringLieAlgebra`, $[L_i, L_1] = L_{i+1}$ for every $i \ge 1$. -/
theorem IsThinCoveringLieAlgebra.bracketSubmodule_succ_eq {F L : Type*} [Field F] [LieRing L]
    [LieAlgebra F L] (ℒ : ℕ → Submodule F L) [GradedLieAlgebra ℒ]
    [IsThinCoveringLieAlgebra F L ℒ] {i : ℕ} (hi : 1 ≤ i) :
    bracketSubmodule F L (ℒ i) (ℒ 1) = ℒ (i + 1) :=
  bracketSubmodule_succ_eq_of_lieSpan_one ℒ IsThinCoveringLieAlgebra.lieSpan_one hi

private lemma finiteDimensional_and_finrank_le_two_aux {F L : Type*} [Field F] [LieRing L]
    [LieAlgebra F L] (ℒ : ℕ → Submodule F L) [GradedLieAlgebra ℒ]
    [IsThinCoveringLieAlgebra F L ℒ] (n : ℕ) :
    FiniteDimensional F (ℒ n) ∧ Module.finrank F (ℒ n) ≤ 2 := by
  match n with
  | 0 =>
    rw [IsPosGradedLieAlgebra.zero_eq_bot (ℒ := ℒ)]
    exact ⟨inferInstance, by simp⟩
  | 1 =>
    have hdim : Module.finrank F (ℒ 1) = 2 := IsThinCoveringLieAlgebra.finrank_one
    have hfd : FiniteDimensional F (ℒ 1) := FiniteDimensional.of_finrank_pos (by omega)
    exact ⟨hfd, by omega⟩
  | k + 2 =>
    by_cases hbot : ℒ (k + 1) = ⊥
    · have hnext : ℒ (k + 2) = ⊥ := by
        rw [← IsThinCoveringLieAlgebra.bracketSubmodule_succ_eq ℒ (by omega : 1 ≤ k + 1),
          hbot, bracketSubmodule_bot_left]
      rw [hnext]
      exact ⟨inferInstance, by simp⟩
    · obtain ⟨z, hz, hzne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
      have hcov : bracketRightSubmodule F L z (ℒ 1) = ℒ (k + 2) :=
        HasCoveringProperty.covering (k + 1) (by omega) z hz hzne
      have : FiniteDimensional F (ℒ 1) :=
        FiniteDimensional.of_finrank_pos (by rw [IsThinCoveringLieAlgebra.finrank_one]; omega)
      have hfd_map : FiniteDimensional F (bracketRightSubmodule F L z (ℒ 1)) := by
        rw [bracketRightSubmodule_def]
        infer_instance
      have hdim_map : Module.finrank F (bracketRightSubmodule F L z (ℒ 1)) ≤ 2 := by
        rw [bracketRightSubmodule_def]
        exact (Submodule.finrank_map_le _ _).trans_eq IsThinCoveringLieAlgebra.finrank_one
      rw [← hcov]
      exact ⟨hfd_map, hdim_map⟩

/-- Every homogeneous component $L_i$ of a `IsThinCoveringLieAlgebra` is finite-dimensional. -/
theorem IsThinCoveringLieAlgebra.finiteDimensional_comp {F L : Type*} [Field F] [LieRing L]
    [LieAlgebra F L] (ℒ : ℕ → Submodule F L) [GradedLieAlgebra ℒ]
    [IsThinCoveringLieAlgebra F L ℒ] (i : ℕ) :
    FiniteDimensional F (ℒ i) :=
  (finiteDimensional_and_finrank_le_two_aux ℒ i).1

/-- Every positive-degree homogeneous component $L_i$ ($i \ge 1$) of a `IsThinCoveringLieAlgebra`
is nonzero. -/
theorem IsThinCoveringLieAlgebra.ne_bot_of_pos {F L : Type*} [Field F] [LieRing L] [LieAlgebra F L]
    (ℒ : ℕ → Submodule F L) [GradedLieAlgebra ℒ] [IsThinCoveringLieAlgebra F L ℒ]
    {i : ℕ} (hi : 1 ≤ i) :
    ℒ i ≠ ⊥ := by
  intro hbot
  have htail : ∀ d : ℕ, ℒ (i + d) = ⊥ := by
    intro d
    induction d with
    | zero => simpa using hbot
    | succ d ih =>
      have hsucc := IsThinCoveringLieAlgebra.bracketSubmodule_succ_eq ℒ
        (i := i + d) (by omega)
      rw [← Nat.add_assoc, ← hsucc, ih, bracketSubmodule_bot_left]
  have hge_bot : ∀ j : ℕ, i ≤ j → ℒ j = ⊥ := by
    intro j hij
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
    exact htail d
  let φ : L →ₗ[F] (j : Fin i) → ℒ j.1 :=
    { toFun := fun x j ↦ DirectSum.decompose ℒ x j.1
      map_add' := fun x y ↦ by ext j; simp
      map_smul' := fun c x ↦ by
        ext j
        simp only [RingHom.id_apply, Pi.smul_apply, DirectSum.decompose_smul,
          DirectSum.smul_apply, SetLike.val_smul] }
  have hφ_inj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    apply (DirectSum.decompose ℒ).injective
    rw [DirectSum.decompose_zero]
    ext j
    by_cases hj : j < i
    · have := congr_fun hx ⟨j, hj⟩
      simpa [φ] using this
    · have hbot_j : ℒ j = ⊥ := hge_bot j (Nat.le_of_not_lt hj)
      have : Subsingleton (ℒ j) := by
        rw [hbot_j]
        infer_instance
      have h0 : DirectSum.decompose ℒ x j = 0 := Subsingleton.elim _ _
      rw [h0]
      rfl
  have : ∀ j : Fin i, FiniteDimensional F (ℒ j.1) :=
    fun j ↦ IsThinCoveringLieAlgebra.finiteDimensional_comp ℒ j.1
  have hfd_L : FiniteDimensional F L := FiniteDimensional.of_injective φ hφ_inj
  exact IsThinCoveringLieAlgebra.infinite_dimensional (ℒ := ℒ) hfd_L

/-- Every positive-degree homogeneous component $L_i$ ($i \ge 1$) of a `IsThinCoveringLieAlgebra`
is nontrivial. -/
theorem IsThinCoveringLieAlgebra.nontrivial_comp {F L : Type*} [Field F] [LieRing L]
    [LieAlgebra F L] (ℒ : ℕ → Submodule F L) [GradedLieAlgebra ℒ]
    [IsThinCoveringLieAlgebra F L ℒ] {i : ℕ} (hi : 1 ≤ i) :
    Nontrivial (ℒ i) :=
  (Submodule.nontrivial_iff_ne_bot).mpr (IsThinCoveringLieAlgebra.ne_bot_of_pos ℒ hi)

/-- Every positive-degree homogeneous component $L_i$ ($i \ge 1$) of a `IsThinCoveringLieAlgebra`
contains a nonzero element. -/
theorem IsThinCoveringLieAlgebra.exists_ne_zero_mem {F L : Type*} [Field F] [LieRing L]
    [LieAlgebra F L] (ℒ : ℕ → Submodule F L) [GradedLieAlgebra ℒ]
    [IsThinCoveringLieAlgebra F L ℒ] {i : ℕ} (hi : 1 ≤ i) :
    ∃ z ∈ ℒ i, z ≠ 0 :=
  Submodule.exists_mem_ne_zero_of_ne_bot (IsThinCoveringLieAlgebra.ne_bot_of_pos ℒ hi)

/-- Every positive-degree homogeneous component $L_i$ ($i \ge 1$) of a `IsThinCoveringLieAlgebra`
has dimension at most $2$. -/
theorem IsThinCoveringLieAlgebra.finrank_le_two {F L : Type*} [Field F] [LieRing L]
    [LieAlgebra F L] (ℒ : ℕ → Submodule F L) [GradedLieAlgebra ℒ]
    [IsThinCoveringLieAlgebra F L ℒ] {i : ℕ} (hi : 1 ≤ i) :
    Module.finrank F (ℒ i) ≤ 2 := by
  rcases Nat.eq_or_lt_of_le hi with rfl | hlt
  · rw [IsThinCoveringLieAlgebra.finrank_one]
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
    have hj : 1 ≤ j := by omega
    obtain ⟨z, hz, hzne⟩ := IsThinCoveringLieAlgebra.exists_ne_zero_mem ℒ hj
    have hcov : bracketRightSubmodule F L z (ℒ 1) = ℒ (j + 1) :=
      HasCoveringProperty.covering j hj z hz hzne
    have : FiniteDimensional F (ℒ 1) := IsThinCoveringLieAlgebra.finiteDimensional_comp ℒ 1
    rw [← hcov, bracketRightSubmodule_def]
    exact (Submodule.finrank_map_le _ _).trans_eq IsThinCoveringLieAlgebra.finrank_one

/-- Every positive-degree homogeneous component $L_i$ ($i \ge 1$) of a `IsThinCoveringLieAlgebra`
has strictly positive dimension. -/
theorem IsThinCoveringLieAlgebra.finrank_pos {F L : Type*} [Field F] [LieRing L] [LieAlgebra F L]
    (ℒ : ℕ → Submodule F L) [GradedLieAlgebra ℒ] [IsThinCoveringLieAlgebra F L ℒ]
    {i : ℕ} (hi : 1 ≤ i) :
    0 < Module.finrank F (ℒ i) := by
  have := IsThinCoveringLieAlgebra.finiteDimensional_comp ℒ i
  have := IsThinCoveringLieAlgebra.nontrivial_comp ℒ hi
  exact Module.finrank_pos

/-- Every positive-degree homogeneous component $L_i$ ($i \ge 1$) of a `IsThinCoveringLieAlgebra`
has dimension $1$ or $2$. -/
theorem IsThinCoveringLieAlgebra.finrank_eq_one_or_two {F L : Type*} [Field F] [LieRing L]
    [LieAlgebra F L] (ℒ : ℕ → Submodule F L) [GradedLieAlgebra ℒ]
    [IsThinCoveringLieAlgebra F L ℒ] {i : ℕ} (hi : 1 ≤ i) :
    Module.finrank F (ℒ i) = 1 ∨ Module.finrank F (ℒ i) = 2 := by
  have hpos := IsThinCoveringLieAlgebra.finrank_pos ℒ hi
  have hle := IsThinCoveringLieAlgebra.finrank_le_two ℒ hi
  omega

/-- The second homogeneous component $L_2$ of a `IsThinCoveringLieAlgebra` is one-dimensional. -/
theorem IsThinCoveringLieAlgebra.finrank_two_eq_one {F L : Type*} [Field F] [LieRing L]
    [LieAlgebra F L] (ℒ : ℕ → Submodule F L) [GradedLieAlgebra ℒ]
    [IsThinCoveringLieAlgebra F L ℒ] :
    Module.finrank F (ℒ 2) = 1 := by
  obtain ⟨z, hz, hzne⟩ := IsThinCoveringLieAlgebra.exists_ne_zero_mem ℒ (i := 1) le_rfl
  have hcov : bracketRightSubmodule F L z (ℒ 1) = ℒ 2 :=
    HasCoveringProperty.covering 1 le_rfl z hz hzne
  let f : ℒ 1 →ₗ[F] L := (-ad F L z).comp (ℒ 1).subtype
  have hrange : LinearMap.range f = ℒ 2 := by
    rw [← hcov, bracketRightSubmodule_def]
    ext y
    simp [f]
  have hker_ne : LinearMap.ker f ≠ ⊥ := by
    intro hbot
    have hmem : (⟨z, hz⟩ : ℒ 1) ∈ LinearMap.ker f := by
      rw [LinearMap.mem_ker]
      simp [f]
    rw [hbot, Submodule.mem_bot, Subtype.mk_eq_mk] at hmem
    exact hzne hmem
  have : FiniteDimensional F (ℒ 1) := IsThinCoveringLieAlgebra.finiteDimensional_comp ℒ 1
  have hker_pos : 0 < Module.finrank F (LinearMap.ker f) := by
    have : Nontrivial (LinearMap.ker f) := (Submodule.nontrivial_iff_ne_bot).mpr hker_ne
    exact Module.finrank_pos
  have hrn := f.finrank_range_add_finrank_ker
  rw [hrange, IsThinCoveringLieAlgebra.finrank_one] at hrn
  have h2_pos : 0 < Module.finrank F (ℒ 2) := IsThinCoveringLieAlgebra.finrank_pos ℒ (by decide)
  omega

private lemma gradedCentralizer_one_two_finrank_add_finrank_three {F L : Type*} [Field F]
    [LieRing L] [LieAlgebra F L] (ℒ : ℕ → Submodule F L) [GradedLieAlgebra ℒ]
    [IsThinCoveringLieAlgebra F L ℒ] :
    Module.finrank F (ℒ 3) + Module.finrank F (gradedCentralizer F L ℒ 1 2) = 2 := by
  obtain ⟨w, hw, hwne⟩ := IsThinCoveringLieAlgebra.exists_ne_zero_mem ℒ (i := 2) (by decide)
  have : FiniteDimensional F (ℒ 1) := IsThinCoveringLieAlgebra.finiteDimensional_comp ℒ 1
  have : FiniteDimensional F (ℒ 2) := IsThinCoveringLieAlgebra.finiteDimensional_comp ℒ 2
  have hspan2 : Submodule.span F {w} = ℒ 2 := by
    refine Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hw)) ?_
    rw [finrank_span_singleton hwne, IsThinCoveringLieAlgebra.finrank_two_eq_one]
  let g : ℒ 1 →ₗ[F] ℒ 3 :=
    { toFun := fun u ↦ ⟨⁅u.1, w⁆, graded_bracket_mem u.2 hw⟩
      map_add' := fun u₁ u₂ ↦ Subtype.ext (add_lie u₁.1 u₂.1 w)
      map_smul' := fun c u ↦ Subtype.ext (smul_lie c u.1 w) }
  have hg_surj : Function.Surjective g := by
    intro ⟨y, hy⟩
    have hcov : bracketRightSubmodule F L w (ℒ 1) = ℒ 3 :=
      HasCoveringProperty.covering 2 (by decide) w hw hwne
    rw [← hcov] at hy
    obtain ⟨u, hu, huy⟩ := mem_bracketRightSubmodule_iff.mp hy
    exact ⟨⟨u, hu⟩, Subtype.ext huy⟩
  have hrange_top : LinearMap.range g = ⊤ := LinearMap.range_eq_top.mpr hg_surj
  have hker_equiv : LinearMap.ker g ≃ₗ[F] gradedCentralizer F L ℒ 1 2 :=
    { toFun := fun u ↦ ⟨u.1.1, by
        refine mem_gradedCentralizer_iff.mpr ⟨u.1.2, fun v hv ↦ ?_⟩
        rw [← hspan2, Submodule.mem_span_singleton] at hv
        obtain ⟨c, rfl⟩ := hv
        have hu0 : ⁅u.1.1, w⁆ = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp u.2)
        rw [lie_smul, hu0, smul_zero]⟩
      invFun := fun u ↦ ⟨⟨u.1, gradedCentralizer_le F L ℒ 1 2 u.2⟩, by
        rw [LinearMap.mem_ker]
        exact Subtype.ext ((mem_gradedCentralizer_iff.mp u.2).2 w hw)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hrn := g.finrank_range_add_finrank_ker
  rw [hrange_top, finrank_top, hker_equiv.finrank_eq, IsThinCoveringLieAlgebra.finrank_one] at hrn
  exact hrn

/-- When $\dim L_3 = 1$ in a `IsThinCoveringLieAlgebra`, the centralizer $C_{L_1}(L_2)$ is
one-dimensional. -/
theorem IsThinCoveringLieAlgebra.finrank_gradedCentralizer_one_two_of_finrank_three_eq_one
    {F L : Type*} [Field F] [LieRing L] [LieAlgebra F L]
    (ℒ : ℕ → Submodule F L) [GradedLieAlgebra ℒ] [IsThinCoveringLieAlgebra F L ℒ]
    (h3 : Module.finrank F (ℒ 3) = 1) :
    Module.finrank F (gradedCentralizer F L ℒ 1 2) = 1 := by
  have hsum := gradedCentralizer_one_two_finrank_add_finrank_three ℒ
  omega

/-- When $\dim L_3 = 2$ in a `IsThinCoveringLieAlgebra`, the centralizer $C_{L_1}(L_2)$
vanishes. -/
theorem IsThinCoveringLieAlgebra.gradedCentralizer_one_two_eq_bot_of_finrank_three_eq_two
    {F L : Type*} [Field F] [LieRing L] [LieAlgebra F L]
    (ℒ : ℕ → Submodule F L) [GradedLieAlgebra ℒ] [IsThinCoveringLieAlgebra F L ℒ]
    (h3 : Module.finrank F (ℒ 3) = 2) :
    gradedCentralizer F L ℒ 1 2 = ⊥ := by
  have hsum := gradedCentralizer_one_two_finrank_add_finrank_three ℒ
  have hzero : Module.finrank F (gradedCentralizer F L ℒ 1 2) = 0 := by omega
  have : FiniteDimensional F (ℒ 1) := IsThinCoveringLieAlgebra.finiteDimensional_comp ℒ 1
  have : FiniteDimensional F (gradedCentralizer F L ℒ 1 2) :=
    Submodule.finiteDimensional_of_le (gradedCentralizer_le F L ℒ 1 2)
  exact Submodule.finrank_eq_zero.mp hzero

/-- Any nonzero element $y \in C_{L_1}(L_2)$ in a `IsThinCoveringLieAlgebra` spans
$C_{L_1}(L_2)$. -/
theorem IsThinCoveringLieAlgebra.span_eq_gradedCentralizer_one_two {F L : Type*} [Field F]
    [LieRing L] [LieAlgebra F L] (ℒ : ℕ → Submodule F L) [GradedLieAlgebra ℒ]
    [IsThinCoveringLieAlgebra F L ℒ] {y : L} (hy₀ : y ≠ 0)
    (hy : y ∈ gradedCentralizer F L ℒ 1 2) :
    Submodule.span F {y} = gradedCentralizer F L ℒ 1 2 := by
  have : FiniteDimensional F (ℒ 1) := IsThinCoveringLieAlgebra.finiteDimensional_comp ℒ 1
  have : FiniteDimensional F (gradedCentralizer F L ℒ 1 2) :=
    Submodule.finiteDimensional_of_le (gradedCentralizer_le F L ℒ 1 2)
  have hne : gradedCentralizer F L ℒ 1 2 ≠ ⊥ := by
    intro hbot
    rw [hbot, Submodule.mem_bot] at hy
    exact hy₀ hy
  have h3_ne : Module.finrank F (ℒ 3) ≠ 2 := by
    intro h3
    exact hne (IsThinCoveringLieAlgebra.gradedCentralizer_one_two_eq_bot_of_finrank_three_eq_two
      ℒ h3)
  have h3 : Module.finrank F (ℒ 3) = 1 := by
    rcases IsThinCoveringLieAlgebra.finrank_eq_one_or_two ℒ (by decide : 1 ≤ 3) with h | h
    · exact h
    · exact absurd h h3_ne
  refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hy))
    ?_
  rw [finrank_span_singleton hy₀,
    IsThinCoveringLieAlgebra.finrank_gradedCentralizer_one_two_of_finrank_three_eq_one ℒ h3]

/-- If $y$ spans $C_{L_1}(L_2)$ when $\dim L_3 = 1$, then $y \ne 0$ and $y \in C_{L_1}(L_2)$. -/
theorem IsThinCoveringLieAlgebra.mem_gradedCentralizer_of_span_eq {F L : Type*} [Field F]
    [LieRing L] [LieAlgebra F L] (ℒ : ℕ → Submodule F L) [GradedLieAlgebra ℒ]
    [IsThinCoveringLieAlgebra F L ℒ] {y : L} (h3 : Module.finrank F (ℒ 3) = 1)
    (hspan : Submodule.span F {y} = gradedCentralizer F L ℒ 1 2) :
    y ≠ 0 ∧ y ∈ gradedCentralizer F L ℒ 1 2 := by
  have hy : y ∈ gradedCentralizer F L ℒ 1 2 := hspan ▸ Submodule.subset_span rfl
  have hy₀ : y ≠ 0 := by
    intro h0
    have hdim := congrArg (fun S : Submodule F L ↦ Module.finrank F S) hspan
    rw [h0, Submodule.span_zero_singleton, finrank_bot,
      IsThinCoveringLieAlgebra.finrank_gradedCentralizer_one_two_of_finrank_three_eq_one ℒ h3]
      at hdim
    omega
  exact ⟨hy₀, hy⟩

/-- When $\dim L_3 = 1$ in a `IsThinCoveringLieAlgebra`, there exists a nonzero element $y$
spanning $C_{L_1}(L_2)$. -/
theorem IsThinCoveringLieAlgebra.exists_span_gradedCentralizer_one_two {F L : Type*} [Field F]
    [LieRing L] [LieAlgebra F L] (ℒ : ℕ → Submodule F L) [GradedLieAlgebra ℒ]
    [IsThinCoveringLieAlgebra F L ℒ] (h3 : Module.finrank F (ℒ 3) = 1) :
    ∃ y ∈ gradedCentralizer F L ℒ 1 2,
      y ≠ 0 ∧ Submodule.span F {y} = gradedCentralizer F L ℒ 1 2 := by
  have hne : gradedCentralizer F L ℒ 1 2 ≠ ⊥ := by
    intro hbot
    have h1 := IsThinCoveringLieAlgebra.finrank_gradedCentralizer_one_two_of_finrank_three_eq_one
      ℒ h3
    rw [hbot, finrank_bot] at h1
    omega
  obtain ⟨y, hy, hy₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  exact ⟨y, hy, hy₀, IsThinCoveringLieAlgebra.span_eq_gradedCentralizer_one_two ℒ hy₀ hy⟩

/-- Given a nonzero element $y \in C_{L_1}(L_2)$ in a `IsThinCoveringLieAlgebra`, there exists
$x \in L_1$ such that $\{x, y\}$ is a basis of $L_1$,
$\llbracket \llbracket x, y \rrbracket, y \rrbracket = 0$, and $\llbracket x, y \rrbracket \ne 0$
spans $L_2$. -/
theorem IsThinCoveringLieAlgebra.exists_basis_of_span_gradedCentralizer {F L : Type*} [Field F]
    [LieRing L] [LieAlgebra F L] (ℒ : ℕ → Submodule F L) [GradedLieAlgebra ℒ]
    [IsThinCoveringLieAlgebra F L ℒ] {y : L} (hy₀ : y ≠ 0)
    (hy : y ∈ gradedCentralizer F L ℒ 1 2) :
    ∃ x ∈ ℒ 1, Submodule.span F ({x, y} : Set L) = ℒ 1 ∧ LinearIndependent F ![x, y] ∧
      ⁅⁅x, y⁆, y⁆ = 0 ∧ ⁅x, y⁆ ≠ 0 ∧ Submodule.span F {⁅x, y⁆} = ℒ 2 := by
  have hy₁ : y ∈ ℒ 1 := gradedCentralizer_le F L ℒ 1 2 hy
  have : FiniteDimensional F (ℒ 1) := IsThinCoveringLieAlgebra.finiteDimensional_comp ℒ 1
  have : FiniteDimensional F (ℒ 2) := IsThinCoveringLieAlgebra.finiteDimensional_comp ℒ 2
  have hlt : Submodule.span F {y} < ℒ 1 := by
    refine lt_of_le_of_ne (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hy₁)) ?_
    intro heq
    have hdim := congrArg (fun S : Submodule F L ↦ Module.finrank F S) heq
    rw [finrank_span_singleton hy₀, IsThinCoveringLieAlgebra.finrank_one] at hdim
    omega
  obtain ⟨x, hx₁, hx_not_mem⟩ := IsConcreteLE.exists_of_lt hlt
  have hli : LinearIndependent F ![x, y] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    rw [Fin.sum_univ_two] at hc
    have hc0 : c 0 = 0 := by
      by_contra h0
      have hx_eq : x = (-(c 0)⁻¹ * c 1) • y := by
        have hsum : c 0 • x = -(c 1 • y) := eq_neg_of_add_eq_zero_left hc
        calc
          x = (c 0)⁻¹ • (c 0 • x) := by rw [smul_smul, inv_mul_cancel₀ h0, one_smul]
          _ = (c 0)⁻¹ • (-(c 1 • y)) := by rw [hsum]
          _ = (-(c 0)⁻¹ * c 1) • y := by
            rw [smul_neg, smul_smul, neg_mul, neg_smul]
      exact hx_not_mem (hx_eq ▸ Submodule.smul_mem _ _ (Submodule.subset_span rfl))
    have hc1 : c 1 = 0 := by
      rw [hc0, zero_smul, zero_add, smul_eq_zero] at hc
      exact hc.resolve_right hy₀
    fin_cases i <;> assumption
  have hrange_eq : Set.range ![x, y] = ({x, y} : Set L) := by
    ext z
    simp [or_comm]
  have hspan1 : Submodule.span F ({x, y} : Set L) = ℒ 1 := by
    refine Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_le.mpr (Set.insert_subset hx₁ (Set.singleton_subset_iff.mpr hy₁))) ?_
    rw [← hrange_eq, finrank_span_eq_card hli, Fintype.card_fin,
      IsThinCoveringLieAlgebra.finrank_one]
  have hxy_mem2 : ⁅x, y⁆ ∈ ℒ 2 := graded_bracket_mem hx₁ hy₁
  have hyxy : ⁅⁅x, y⁆, y⁆ = 0 := by
    have h0 : ⁅y, ⁅x, y⁆⁆ = 0 := (mem_gradedCentralizer_iff.mp hy).2 ⁅x, y⁆ hxy_mem2
    rw [← lie_skew, h0, neg_zero]
  have hxy_ne : ⁅x, y⁆ ≠ 0 := by
    intro h0
    have hcov : bracketRightSubmodule F L y (ℒ 1) = ℒ 2 :=
      HasCoveringProperty.covering 1 le_rfl y hy₁ hy₀
    have hbot : bracketRightSubmodule F L y (ℒ 1) = ⊥ := by
      rw [eq_bot_iff]
      intro w hw
      obtain ⟨u, hu, rfl⟩ := mem_bracketRightSubmodule_iff.mp hw
      rw [← hspan1, Submodule.mem_span_pair] at hu
      obtain ⟨a, b, rfl⟩ := hu
      rw [add_lie, smul_lie, smul_lie, h0, lie_self, smul_zero, smul_zero, add_zero]
      exact Submodule.zero_mem ⊥
    rw [hbot] at hcov
    exact IsThinCoveringLieAlgebra.ne_bot_of_pos ℒ (by decide : 1 ≤ 2) hcov.symm
  have hspan2 : Submodule.span F {⁅x, y⁆} = ℒ 2 := by
    refine Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hxy_mem2)) ?_
    rw [finrank_span_singleton hxy_ne, IsThinCoveringLieAlgebra.finrank_two_eq_one]
  exact ⟨x, hx₁, hspan1, hli, hyxy, hxy_ne, hspan2⟩

/-- In a `IsThinCoveringLieAlgebra`, every homogeneous component strictly between degree $1$ and the
second diamond $L_k$ has dimension $1$. -/
theorem IsSecondDiamond.finrank_eq_one {F L : Type*} [Field F] [LieRing L] [LieAlgebra F L]
    {ℒ : ℕ → Submodule F L} [GradedLieAlgebra ℒ] [IsThinCoveringLieAlgebra F L ℒ]
    {k j : ℕ} (hk : IsSecondDiamond F L ℒ k) (hj₁ : 1 < j) (hjk : j < k) :
    Module.finrank F (ℒ j) = 1 := by
  rcases IsThinCoveringLieAlgebra.finrank_eq_one_or_two ℒ (by omega : 1 ≤ j) with h | h
  · exact h
  · exact absurd (isDiamond_iff.mpr h) (hk.2.2 j hj₁ hjk)

end StructureLemmas

section FieldExtensions

open scoped Polynomial

/-- The adjoint restriction map $\psi_j : L_j \to \mathrm{Hom}_F(L_1, L_{j+1})$ sending $z \in L_j$
to $w \mapsto \llbracket z, w \rrbracket$. -/
def adRestrictionMap (F L : Type*) [Field F] [LieRing L] [LieAlgebra F L]
    (ℒ : ℕ → Submodule F L) [GradedLieAlgebra ℒ] (j : ℕ) :
    ℒ j →ₗ[F] (ℒ 1 →ₗ[F] ℒ (j + 1)) where
  toFun z :=
    { toFun := fun w ↦ ⟨⁅z.1, w.1⁆, SetLike.GradedBracket.bracket_mem z.2 w.2⟩
      map_add' := fun w₁ w₂ ↦ Subtype.ext (lie_add z.1 w₁.1 w₂.1)
      map_smul' := fun c w ↦ Subtype.ext (lie_smul c z.1 w.1) }
  map_add' z₁ z₂ := LinearMap.ext fun w ↦ Subtype.ext (add_lie z₁.1 z₂.1 w.1)
  map_smul' c z := LinearMap.ext fun w ↦ Subtype.ext (smul_lie c z.1 w.1)

/-- Evaluation formula for `adRestrictionMap`. -/
@[simp, grind =]
theorem coe_adRestrictionMap_apply_apply {F L : Type*} [Field F] [LieRing L] [LieAlgebra F L]
    (ℒ : ℕ → Submodule F L) [GradedLieAlgebra ℒ] (j : ℕ) (z : ℒ j) (w : ℒ 1) :
    (adRestrictionMap F L ℒ j z w : L) = ⁅(z : L), (w : L)⁆ :=
  rfl

/-- For every nonzero $z \in L_j$ ($j \ge 1$) in a `IsThinCoveringLieAlgebra`, the linear map
$\psi_j(z) : L_1 \to L_{j+1}$ is surjective. -/
theorem IsThinCoveringLieAlgebra.surjective_adRestrictionMap_apply {F L : Type*} [Field F]
    [LieRing L] [LieAlgebra F L] {ℒ : ℕ → Submodule F L} [GradedLieAlgebra ℒ]
    [IsThinCoveringLieAlgebra F L ℒ] {j : ℕ} (hj : 1 ≤ j) (z : ℒ j) (hz : z ≠ 0) :
    Function.Surjective (adRestrictionMap F L ℒ j z) := by
  intro ⟨y, hy⟩
  have hzne : (z : L) ≠ 0 := mt (fun h ↦ Subtype.ext h) hz
  have hcov : bracketRightSubmodule F L (z : L) (ℒ 1) = ℒ (j + 1) :=
    HasCoveringProperty.covering j hj z.1 z.2 hzne
  rw [← hcov] at hy
  obtain ⟨w, hw, hzw⟩ := mem_bracketRightSubmodule_left_iff.mp hy
  exact ⟨⟨w, hw⟩, Subtype.ext hzw⟩

/-- For $j \ge 1$ in a `IsThinCoveringLieAlgebra`, the adjoint restriction map
$\psi_j : L_j \to \mathrm{Hom}_F(L_1, L_{j+1})$ is injective. -/
theorem IsThinCoveringLieAlgebra.adRestrictionMap_injective {F L : Type*} [Field F] [LieRing L]
    [LieAlgebra F L] (ℒ : ℕ → Submodule F L) [GradedLieAlgebra ℒ]
    [IsThinCoveringLieAlgebra F L ℒ] {j : ℕ} (hj : 1 ≤ j) :
    Function.Injective (adRestrictionMap F L ℒ j) := by
  rw [injective_iff_map_eq_zero]
  intro z hz
  by_contra hzne
  have hsurj := IsThinCoveringLieAlgebra.surjective_adRestrictionMap_apply hj z hzne
  obtain ⟨u, hu, hune⟩ := IsThinCoveringLieAlgebra.exists_ne_zero_mem ℒ (i := j + 1) (by omega)
  obtain ⟨w, hw⟩ := hsurj ⟨u, hu⟩
  rw [hz, LinearMap.zero_apply] at hw
  exact hune (congrArg Subtype.val hw).symm

/-- When $L_j$ ($j \ge 1$) is a diamond in a `IsThinCoveringLieAlgebra`, the image of
`adRestrictionMap F L ℒ j` has dimension $2$. -/
theorem IsThinCoveringLieAlgebra.finrank_range_adRestrictionMap {F L : Type*} [Field F]
    [LieRing L] [LieAlgebra F L] (ℒ : ℕ → Submodule F L) [GradedLieAlgebra ℒ]
    [IsThinCoveringLieAlgebra F L ℒ] {j : ℕ} (hj : 1 ≤ j) (hd : IsDiamond F L ℒ j) :
    Module.finrank F (LinearMap.range (adRestrictionMap F L ℒ j)) = 2 := by
  rw [LinearMap.finrank_range_of_inj (IsThinCoveringLieAlgebra.adRestrictionMap_injective ℒ hj)]
  exact isDiamond_iff.mp hd

/-- Over an algebraically closed field $F$, no two diamonds of a `IsThinCoveringLieAlgebra` can
occur in consecutive degrees $j$ and $j + 1$. -/
theorem IsThinCoveringLieAlgebra.not_isDiamond_succ_of_isAlgClosed {F L : Type*} [Field F]
    [IsAlgClosed F] [LieRing L] [LieAlgebra F L] (ℒ : ℕ → Submodule F L) [GradedLieAlgebra ℒ]
    [IsThinCoveringLieAlgebra F L ℒ] {j : ℕ} (hd : IsDiamond F L ℒ j) :
    ¬ IsDiamond F L ℒ (j + 1) := by
  intro hd_succ
  have hj : 1 ≤ j := by
    rcases j with _ | j
    · have h0 : Module.finrank F (ℒ 0) = 2 := isDiamond_iff.mp hd
      rw [IsPosGradedLieAlgebra.zero_eq_bot (ℒ := ℒ), finrank_bot] at h0
      omega
    · omega
  have : FiniteDimensional F (ℒ 1) := IsThinCoveringLieAlgebra.finiteDimensional_comp ℒ 1
  have : FiniteDimensional F (ℒ j) := IsThinCoveringLieAlgebra.finiteDimensional_comp ℒ j
  have : FiniteDimensional F (ℒ (j + 1)) :=
    IsThinCoveringLieAlgebra.finiteDimensional_comp ℒ (j + 1)
  let b₁ : Module.Basis (Fin 2) F (ℒ 1) :=
    Module.finBasisOfFinrankEq F (ℒ 1) IsThinCoveringLieAlgebra.finrank_one
  let b₂ : Module.Basis (Fin 2) F (ℒ (j + 1)) :=
    Module.finBasisOfFinrankEq F (ℒ (j + 1)) (isDiamond_iff.mp hd_succ)
  let bⱼ : Module.Basis (Fin 2) F (ℒ j) :=
    Module.finBasisOfFinrankEq F (ℒ j) (isDiamond_iff.mp hd)
  let u₁ : ℒ j := bⱼ 0
  let u₂ : ℒ j := bⱼ 1
  let T₁ : ℒ 1 →ₗ[F] ℒ (j + 1) := adRestrictionMap F L ℒ j u₁
  let T₂ : ℒ 1 →ₗ[F] ℒ (j + 1) := adRestrictionMap F L ℒ j u₂
  let A : Matrix (Fin 2) (Fin 2) F := LinearMap.toMatrix b₁ b₂ T₁
  let B : Matrix (Fin 2) (Fin 2) F := LinearMap.toMatrix b₁ b₂ T₂
  have hdet_ne_zero : ∀ z : ℒ j, z ≠ 0 →
      (LinearMap.toMatrix b₁ b₂ (adRestrictionMap F L ℒ j z)).det ≠ 0 := by
    intro z hzne
    have hsurj := IsThinCoveringLieAlgebra.surjective_adRestrictionMap_apply hj z hzne
    have hdim_eq : Module.finrank F (ℒ 1) = Module.finrank F (ℒ (j + 1)) := by
      rw [IsThinCoveringLieAlgebra.finrank_one, isDiamond_iff.mp hd_succ]
    have hinj : Function.Injective (adRestrictionMap F L ℒ j z) :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim_eq).mpr hsurj
    exact (LinearEquiv.isUnit_det (LinearEquiv.ofBijective _ ⟨hinj, hsurj⟩) b₁ b₂).ne_zero
  have hu₁_ne : u₁ ≠ 0 := bⱼ.ne_zero 0
  have hA_ne : A.det ≠ 0 := hdet_ne_zero u₁ hu₁_ne
  let P : Matrix (Fin 2) (Fin 2) F[X] :=
    Matrix.of fun r s ↦ Polynomial.C (A r s) * Polynomial.X + Polynomial.C (B r s)
  let p : F[X] := P.det
  let a₁ : F := A 0 0 * B 1 1 + B 0 0 * A 1 1 - A 0 1 * B 1 0 - B 0 1 * A 1 0
  have hp_eq : p = Polynomial.C A.det * Polynomial.X ^ 2 +
      (Polynomial.C a₁ * Polynomial.X + Polynomial.C B.det) := by
    simp only [p, P, a₁, Matrix.det_fin_two, Matrix.of_apply, map_sub, map_mul, map_add]
    ring
  have hp_natDeg : p.natDegree = 2 := by
    rw [hp_eq]
    have hlow : (Polynomial.C a₁ * Polynomial.X + Polynomial.C B.det).natDegree ≤ 1 := by
      refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (by simp))
      simpa using Polynomial.natDegree_C_mul_X_pow_le a₁ 1
    have htop : (Polynomial.C A.det * Polynomial.X ^ 2).natDegree = 2 :=
      Polynomial.natDegree_C_mul_X_pow 2 A.det hA_ne
    have hlt : (Polynomial.C a₁ * Polynomial.X + Polynomial.C B.det).natDegree <
        (Polynomial.C A.det * Polynomial.X ^ 2).natDegree := by omega
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt, htop]
  have hp_deg_ne : p.degree ≠ 0 :=
    Polynomial.degree_ne_of_natDegree_ne (by omega : p.natDegree ≠ 0)
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_root p hp_deg_ne
  have heval : p.eval t = (t • A + B).det := by
    rw [hp_eq]
    simp only [a₁, Matrix.det_fin_two, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X]
    ring
  have hcombo_ne : t • u₁ + u₂ ≠ 0 := by
    intro h0
    have hcoeff := (Fintype.linearIndependent_iff.mp bⱼ.linearIndependent)
      (![t, 1] : Fin 2 → F) (by simpa [u₁, u₂, Fin.sum_univ_two] using h0) 1
    simp at hcoeff
  have hcomb_det : (t • A + B).det ≠ 0 := by
    have hmat : t • A + B = LinearMap.toMatrix b₁ b₂ (adRestrictionMap F L ℒ j (t • u₁ + u₂)) := by
      simp [A, B, T₁, T₂, map_add, map_smul]
    rw [hmat]
    exact hdet_ne_zero _ hcombo_ne
  exact hcomb_det (heval.symm.trans ht)

end FieldExtensions

end Papers.arxiv_2102_12662
