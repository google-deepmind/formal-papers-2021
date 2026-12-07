module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
John T. Griesmer, "Separating topological recurrence from measurable recurrence: exposition and
extension of Kriz's example", arXiv:2108.01642 (v4), https://arxiv.org/abs/2108.01642.
Original paper copyright (c) 2021 John T. Griesmer, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2108_01642.CayleyLifting
public import Papers.arxiv_2108_01642.ModelSetting
public import Papers.arxiv_2108_01642.TorusBoxes
public import Papers.arxiv_2108_01642.UniformDistribution

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

/-!
# Approximate Hamming Balls on the Torus and Lifting Nonrecurrence

This module formalizes Section 4 and the Section 5 proofs of
Lemma `\label{lem:TildeHproperties}` Parts (ii)–(iii) of John T. Griesmer,
*Separating topological recurrence from measurable recurrence: exposition and extension of Kriz's
example* (`arXiv:2108.01642v4`), under standard Lean axioms:

1. **Dyadic $2$-torsion subgroup $G_d = \{0, 1/2\}^d \subseteq \mathbb{T}^d$**:
   `zmodTwoToTorus`, `dyadicTorusSubgroup`, `zmodTwoEquivDyadicTorus`, `allHalves`, and
   `dyadicHammingBall`.
2. **Open zero-neighborhoods and $\varepsilon$-copies of Hamming balls**:
   `torusZeroBall` ($V_\varepsilon$) and `tildeH` ($\tilde{H}(\bm\alpha; k, \varepsilon)$).
3. **Shrunk half-cubes $I_\varepsilon^d$, disjoint translates, and box unions
   $A_\varepsilon^\square$**: `shrunkHalfCube`, `pairwiseDisjoint_translate_shrunkHalfCube`,
   `dyadicBoxUnion`, `volume_real_dyadicBoxUnion`, `dyadicBoxUnion_inter_add_singleton`, and
   `disjoint_dyadicBoxUnion_add_of_disjoint`.
4. **Lifting nonrecurrence from $\mathbb{T}^d$ and $G_d$ to $\mathbb{Z}$**:
   `isIntNonrecurrent_of_dense_orbit_boxes`, `isIntNonrecurrent_preimage_thickening_uniform`, and
   `isIntNonrecurrent_preimage_thickening`.
5. **Key properties of $\tilde{H}(\bm\alpha; k, \varepsilon)$**:
   `tildeH_eventually_exists_isIntNonrecurrent`,
   `exists_finset_subset_tildeH_isChromaticRecurrentK`, and
   `exists_finset_subset_tildeH_inter_sub_isChromaticRecurrentK`.

## Main declarations

- **Dyadic subgroup & Hamming balls**: `Papers.arxiv_2108_01642.zmodTwoToTorus`,
  `Papers.arxiv_2108_01642.dyadicTorusSubgroup`,
  `Papers.arxiv_2108_01642.zmodTwoEquivDyadicTorus`, `Papers.arxiv_2108_01642.allHalves`,
  `Papers.arxiv_2108_01642.dyadicHammingBall`.
- **Zero-ball & Bohr-Hamming $\varepsilon$-copy**: `Papers.arxiv_2108_01642.torusZeroBall`,
  `Papers.arxiv_2108_01642.tildeH`.
- **Shrunk cubes & box unions**: `Papers.arxiv_2108_01642.shrunkHalfCube`,
  `Papers.arxiv_2108_01642.pairwiseDisjoint_translate_shrunkHalfCube`,
  `Papers.arxiv_2108_01642.dyadicBoxUnion`,
  `Papers.arxiv_2108_01642.volume_real_dyadicBoxUnion`,
  `Papers.arxiv_2108_01642.dyadicBoxUnion_inter_add_singleton`,
  `Papers.arxiv_2108_01642.disjoint_dyadicBoxUnion_add_of_disjoint`.
- **Lifting nonrecurrence & chromatic recurrence**:
  `Papers.arxiv_2108_01642.isIntNonrecurrent_of_dense_orbit_boxes`,
  `Papers.arxiv_2108_01642.isIntNonrecurrent_preimage_thickening_uniform`,
  `Papers.arxiv_2108_01642.isIntNonrecurrent_preimage_thickening`,
  `Papers.arxiv_2108_01642.tildeH_eventually_exists_isIntNonrecurrent`,
  `Papers.arxiv_2108_01642.exists_finset_subset_tildeH_isChromaticRecurrentK`,
  `Papers.arxiv_2108_01642.exists_finset_subset_tildeH_inter_sub_isChromaticRecurrentK`.

## Source correspondence

Corresponds to John T. Griesmer, *Separating topological recurrence from measurable recurrence:
exposition and extension of Kriz's example*, `arXiv:2108.01642v4`:

- `\label{sec:BH}` (L527): `zmodTwoToTorus`, `dyadicTorusSubgroup`, `zmodTwoEquivDyadicTorus`,
  `allHalves`, `dyadicHammingBall`.
- `\label{eqn:BHdef}` (L530–533): `torusZeroBall`, `tildeH`.
- `\label{lem:TildeHproperties}` Parts (i)–(iii) (L540–547, L597–599, L762–766):
  `tildeH_eventually_exists_isIntNonrecurrent`,
  `exists_finset_subset_tildeH_isChromaticRecurrentK`,
  `exists_finset_subset_tildeH_inter_sub_isChromaticRecurrentK`.
- `\label{eqn:Tile}` (L551–553): `shrunkHalfCube`, `pairwiseDisjoint_translate_shrunkHalfCube`.
- `\label{eqn:SquareMeasure}` (L555–557): `dyadicBoxUnion`, `volume_real_dyadicBoxUnion`.
- `\label{lem:BoxIntersections}` (L562–571): `dyadicBoxUnion_inter_add_singleton`,
  `disjoint_dyadicBoxUnion_add_of_disjoint`.
- `\label{lem:LiftNonrecurrence1}` (L581–587): `isIntNonrecurrent_of_dense_orbit_boxes`.
- `\label{lem:LiftNonrecurrence2}` (L589–595): `isIntNonrecurrent_preimage_thickening_uniform`,
  `isIntNonrecurrent_preimage_thickening`.

## Formalization Notes

In the proof of Lemma `\label{lem:LiftNonrecurrence2}` (`KrizInDiff_revised_denseness.tex`,
L594–595 of `arXiv:2108.01642v4`), Lemma `\label{lem:LiftNonrecurrence1}` is invoked for an
arbitrary $\bm\alpha \in \mathbb{T}^d$, whereas Lemma `\label{lem:LiftNonrecurrence1}` requires
$\mathbb{Z}\bm\alpha$ to be dense in $\mathbb{T}^d$ (which fails, e.g., for $\bm\alpha = 0$ in
$d \ge 1$). Lemma `\label{lem:LiftNonrecurrence2}` itself holds unconditionally (and uniformly)
for all $\bm\alpha \in \mathbb{T}^d$; here we establish this general statement via Haar
translation invariance and reverse Fatou's lemma (`MeasureTheory.limsup_lintegral_le`), while also
formalizing Lemma `\label{lem:LiftNonrecurrence1}` under its stated dense-orbit hypothesis.
-/

public section

open Filter Finset MeasureTheory Set Topology
open scoped ENNReal Pointwise

namespace Papers.arxiv_2108_01642

/-! ### 1. Dyadic $2$-Torsion Subgroup $G_d \subseteq \mathbb{T}^d$ -/

section DyadicTorusSubgroup

/-- Coordinatewise additive homomorphism $(\mathbb{Z}/2\mathbb{Z})^d \to \mathbb{T}^d$ sending
$0 \mapsto 0$ and $1 \mapsto 1/2 \pmod 1$ in each coordinate. -/
noncomputable def zmodTwoToTorus (d : ℕ) : (Fin d → ZMod 2) →+ UnitAddTorus (Fin d) where
  toFun x j := ZMod.toAddCircle (x j)
  map_zero' := by ext j; simp
  map_add' x y := by ext j; simp

/-- Unfolding lemma for `zmodTwoToTorus`. -/
lemma zmodTwoToTorus_def (d : ℕ) (x : Fin d → ZMod 2) :
    zmodTwoToTorus d x = fun j ↦ ZMod.toAddCircle (x j) := by rfl

/-- Coordinatewise evaluation of `zmodTwoToTorus`. -/
@[simp, grind =]
lemma zmodTwoToTorus_apply {d : ℕ} (x : Fin d → ZMod 2) (j : Fin d) :
    zmodTwoToTorus d x j = ZMod.toAddCircle (x j) := by rfl

/-- `zmodTwoToTorus d` is injective. -/
theorem zmodTwoToTorus_injective (d : ℕ) : Function.Injective (zmodTwoToTorus d) := by
  intro _ _ h
  exact funext fun j ↦ ZMod.toAddCircle_injective (N := 2) (by simpa using congr_fun h j)

/-- The dyadic $2$-torsion subgroup $G_d = \{0, 1/2\}^d \subseteq \mathbb{T}^d$, defined as the
range of `zmodTwoToTorus d`. -/
noncomputable def dyadicTorusSubgroup (d : ℕ) : AddSubgroup (UnitAddTorus (Fin d)) :=
  (zmodTwoToTorus d).range

/-- Unfolding lemma for `dyadicTorusSubgroup`. -/
lemma dyadicTorusSubgroup_def (d : ℕ) : dyadicTorusSubgroup d = (zmodTwoToTorus d).range := by rfl

/-- Membership characterization for `dyadicTorusSubgroup`. -/
@[simp]
lemma mem_dyadicTorusSubgroup_iff {d : ℕ} {y : UnitAddTorus (Fin d)} :
    y ∈ dyadicTorusSubgroup d ↔ ∃ x : Fin d → ZMod 2, zmodTwoToTorus d x = y := by exact Iff.rfl

/-- Canonical additive isomorphism $(\mathbb{Z}/2\mathbb{Z})^d \simeq+ G_d$. -/
noncomputable def zmodTwoEquivDyadicTorus (d : ℕ) :
    (Fin d → ZMod 2) ≃+ dyadicTorusSubgroup d :=
  { Equiv.ofInjective (zmodTwoToTorus d) (zmodTwoToTorus_injective d) with
    map_add' := fun x y ↦ Subtype.ext (map_add (zmodTwoToTorus d) x y) }

/-- Coercion of `zmodTwoEquivDyadicTorus d x` to `UnitAddTorus (Fin d)` agrees with
`zmodTwoToTorus d x`. -/
@[simp]
lemma coe_zmodTwoEquivDyadicTorus_apply {d : ℕ} (x : Fin d → ZMod 2) :
    ((zmodTwoEquivDyadicTorus d x : dyadicTorusSubgroup d) : UnitAddTorus (Fin d)) =
      zmodTwoToTorus d x := by
  exact congrArg Subtype.val
    (Equiv.ofInjective_apply (zmodTwoToTorus d) (zmodTwoToTorus_injective d) x)

/-- `Fintype` instance on `dyadicTorusSubgroup d` transported from `Fin d → ZMod 2`. -/
noncomputable instance instFintypeDyadicTorusSubgroup (d : ℕ) :
    Fintype (dyadicTorusSubgroup d) :=
  Fintype.ofEquiv (Fin d → ZMod 2) (zmodTwoEquivDyadicTorus d).toEquiv

/-- The dyadic subgroup $G_d \subseteq \mathbb{T}^d$ has cardinality $2^d$. -/
theorem card_dyadicTorusSubgroup (d : ℕ) :
    Fintype.card (dyadicTorusSubgroup d) = 2 ^ d := by
  rw [← Fintype.card_congr (zmodTwoEquivDyadicTorus d).toEquiv]
  simp [ZMod.card]

private lemma toAddCircle_one_zmod_two :
    ZMod.toAddCircle (1 : ZMod 2) = ((1 / 2 : ℝ) : UnitAddCircle) := by
  simpa using ZMod.toAddCircle_intCast (N := 2) 1

/-- The element $(1/2, \dots, 1/2) \in G_d$ corresponding to `allOnes d`. -/
noncomputable def allHalves (d : ℕ) : dyadicTorusSubgroup d :=
  zmodTwoEquivDyadicTorus d (allOnes d)

/-- Unfolding lemma for `allHalves`. -/
lemma allHalves_def (d : ℕ) : allHalves d = zmodTwoEquivDyadicTorus d (allOnes d) := by rfl

/-- Every coordinate of `allHalves d` in `UnitAddTorus (Fin d)` equals `1 / 2` modulo $1$. -/
@[simp]
lemma coe_allHalves_apply {d : ℕ} (j : Fin d) :
    ((allHalves d : dyadicTorusSubgroup d) : UnitAddTorus (Fin d)) j =
      ((1 / 2 : ℝ) : UnitAddCircle) := by
  rw [allHalves_def, coe_zmodTwoEquivDyadicTorus_apply, zmodTwoToTorus_apply, allOnes_apply,
    toAddCircle_one_zmod_two]

/-- The Hamming ball of radius $k$ centered at $y \in G_d$, transported from
$(\mathbb{Z}/2\mathbb{Z})^d$ via `zmodTwoEquivDyadicTorus d`. -/
noncomputable def dyadicHammingBall {d : ℕ} (k : ℕ) (y : dyadicTorusSubgroup d) :
    Set (dyadicTorusSubgroup d) :=
  zmodTwoEquivDyadicTorus d ''
    (TauCeti.hammingBall ((zmodTwoEquivDyadicTorus d).symm y) k : Set (Fin d → ZMod 2))

/-- Unfolding lemma for `dyadicHammingBall`. -/
lemma dyadicHammingBall_def {d : ℕ} (k : ℕ) (y : dyadicTorusSubgroup d) :
    dyadicHammingBall k y =
      zmodTwoEquivDyadicTorus d ''
        (TauCeti.hammingBall ((zmodTwoEquivDyadicTorus d).symm y) k : Set (Fin d → ZMod 2)) := by
  rfl

/-- The image of `dyadicHammingBall k (allHalves d)` in $\mathbb{T}^d$ equals the image of
`TauCeti.hammingBall (allOnes d) k` under `zmodTwoToTorus d`. -/
@[simp]
theorem image_coe_dyadicHammingBall_allHalves (d k : ℕ) :
    ((↑) : dyadicTorusSubgroup d → UnitAddTorus (Fin d)) '' dyadicHammingBall k (allHalves d) =
      zmodTwoToTorus d '' (TauCeti.hammingBall (allOnes d) k : Set (Fin d → ZMod 2)) := by
  rw [dyadicHammingBall_def, allHalves_def, AddEquiv.symm_apply_apply, ← Set.image_comp]
  ext y; simp

end DyadicTorusSubgroup

/-! ### 2. Open Zero-Neighborhood $V_\varepsilon$ and $\varepsilon$-Copy $\tilde{H}$ -/

section TorusZeroBallAndTildeH

/-- The open zero-neighborhood $V_\varepsilon = \{x \in \mathbb{T}^d : \forall j,\, \|x_j\| <
\varepsilon\}$ in $\mathbb{T}^d$. -/
def torusZeroBall (d : ℕ) (ε : ℝ) : Set (UnitAddTorus (Fin d)) :=
  {x | ∀ j : Fin d, ‖x j‖ < ε}

/-- Unfolding lemma for `torusZeroBall`. -/
lemma torusZeroBall_def (d : ℕ) (ε : ℝ) :
    torusZeroBall d ε = {x | ∀ j : Fin d, ‖x j‖ < ε} := by rfl

/-- Membership characterization for `torusZeroBall`. -/
@[simp, grind =]
lemma mem_torusZeroBall {d : ℕ} {ε : ℝ} {x : UnitAddTorus (Fin d)} :
    x ∈ torusZeroBall d ε ↔ ∀ j : Fin d, ‖x j‖ < ε := by exact Iff.rfl

/-- For $\varepsilon > 0$, `torusZeroBall d ε` coincides with the open metric ball
`Metric.ball 0 ε` in the sup-metric on `UnitAddTorus (Fin d)`. -/
theorem torusZeroBall_eq_ball {d : ℕ} {ε : ℝ} (hε : 0 < ε) :
    torusZeroBall d ε = Metric.ball (0 : UnitAddTorus (Fin d)) ε := by
  ext x
  rw [mem_torusZeroBall, Metric.mem_ball, dist_pi_lt_iff hε]
  exact forall_congr' fun j ↦ by rw [Pi.zero_apply, dist_zero_right]

/-- For $\varepsilon > 0$, `torusZeroBall d ε` is open in $\mathbb{T}^d$. -/
theorem isOpen_torusZeroBall {d : ℕ} {ε : ℝ} (hε : 0 < ε) : IsOpen (torusZeroBall d ε) := by
  exact torusZeroBall_eq_ball hε ▸ Metric.isOpen_ball

/-- For $\varepsilon > 0$, $0 \in V_\varepsilon$. -/
theorem zero_mem_torusZeroBall {d : ℕ} {ε : ℝ} (hε : 0 < ε) :
    (0 : UnitAddTorus (Fin d)) ∈ torusZeroBall d ε := by
  exact torusZeroBall_eq_ball hε ▸ Metric.mem_ball_self hε

/-- The $\varepsilon$-copy $\tilde{H}(\alpha; k, \varepsilon) =
\{n \in \mathbb{Z} : n\alpha \in H_k(1/2, \dots, 1/2) + V_\varepsilon\}$ of $H_k(\mathbf{1})$. -/
noncomputable def tildeH {d : ℕ} (α : UnitAddTorus (Fin d)) (k : ℕ) (ε : ℝ) : Set ℤ :=
  {n : ℤ | n • α ∈
    ((↑) : dyadicTorusSubgroup d → UnitAddTorus (Fin d)) '' dyadicHammingBall k (allHalves d) +
      torusZeroBall d ε}

/-- Unfolding lemma for `tildeH`. -/
lemma tildeH_def {d : ℕ} (α : UnitAddTorus (Fin d)) (k : ℕ) (ε : ℝ) :
    tildeH α k ε = {n : ℤ | n • α ∈
      ((↑) : dyadicTorusSubgroup d → UnitAddTorus (Fin d)) '' dyadicHammingBall k (allHalves d) +
        torusZeroBall d ε} := by rfl

/-- Membership characterization for `tildeH`. -/
@[simp, grind =]
lemma mem_tildeH {d : ℕ} {α : UnitAddTorus (Fin d)} {k : ℕ} {ε : ℝ} {n : ℤ} :
    n ∈ tildeH α k ε ↔ n • α ∈
      ((↑) : dyadicTorusSubgroup d → UnitAddTorus (Fin d)) '' dyadicHammingBall k (allHalves d) +
        torusZeroBall d ε := by exact Iff.rfl

end TorusZeroBallAndTildeH

/-! ### 3. Shrunk Half-Cubes $I_\varepsilon^d$ and Dyadic Box Unions $A_\varepsilon^\square$ -/

section ShrunkHalfCubesAndBoxUnions

/-- The closed shrunk half-cube $I_\varepsilon^d = [\varepsilon, 1/2 - \varepsilon]^d \subseteq
\mathbb{T}^d$. -/
noncomputable def shrunkHalfCube (d : ℕ) (ε : ℝ) : Set (UnitAddTorus (Fin d)) :=
  closedTorusBox (fun _ ↦ ε) (fun _ ↦ 1 / 2 - ε)

/-- Unfolding lemma for `shrunkHalfCube`. -/
lemma shrunkHalfCube_def (d : ℕ) (ε : ℝ) :
    shrunkHalfCube d ε = closedTorusBox (fun _ ↦ ε) (fun _ ↦ 1 / 2 - ε) := by rfl

private lemma zmod_two_sub_eq_one_of_ne {a b : ZMod 2} (hab : a ≠ b) : a - b = 1 := by
  fin_cases a <;> fin_cases b
  · exact absurd rfl hab
  · decide
  · decide
  · exact absurd rfl hab

/-- For $\varepsilon > 0$, the translates $t + I_\varepsilon^d$ ($t \in G_d$) are pairwise
disjoint in $\mathbb{T}^d$. -/
theorem pairwiseDisjoint_translate_shrunkHalfCube {d : ℕ} {ε : ℝ} (hε : 0 < ε) :
    (Set.univ : Set (dyadicTorusSubgroup d)).PairwiseDisjoint
      fun t ↦ {(t : UnitAddTorus (Fin d))} + shrunkHalfCube d ε := by
  intro t₁ _ t₂ _ hne
  rw [Function.onFun, Set.disjoint_left]
  rintro y ⟨_, rfl, u₁, hu₁, rfl⟩ ⟨_, rfl, u₂, hu₂, hy⟩
  obtain ⟨x₁, hx₁⟩ := t₁.2
  obtain ⟨x₂, hx₂⟩ := t₂.2
  have hx_ne : x₁ ≠ x₂ := fun h ↦ hne (Subtype.ext (hx₁.symm.trans (h ▸ hx₂)))
  have ⟨j, hj⟩ : ∃ j : Fin d, x₁ j ≠ x₂ j := Function.ne_iff.mp hx_ne
  rw [shrunkHalfCube_def, mem_closedTorusBox] at hu₁ hu₂
  obtain ⟨r₁, ⟨hr₁_lo, hr₁_hi⟩, hr₁_eq⟩ := mem_closedCircleInterval.mp (hu₁ j)
  obtain ⟨r₂, ⟨hr₂_lo, hr₂_hi⟩, hr₂_eq⟩ := mem_closedCircleInterval.mp (hu₂ j)
  have hcoord : (t₁ : UnitAddTorus (Fin d)) j + u₁ j = (t₂ : UnitAddTorus (Fin d)) j + u₂ j :=
    congr_fun hy.symm j
  have hdiff : ((t₁ : UnitAddTorus (Fin d)) j - (t₂ : UnitAddTorus (Fin d)) j) + u₁ j = u₂ j := by
    calc ((t₁ : UnitAddTorus (Fin d)) j - (t₂ : UnitAddTorus (Fin d)) j) + u₁ j
        = ((t₁ : UnitAddTorus (Fin d)) j + u₁ j) - (t₂ : UnitAddTorus (Fin d)) j := by abel
      _ = ((t₂ : UnitAddTorus (Fin d)) j + u₂ j) - (t₂ : UnitAddTorus (Fin d)) j := by rw [hcoord]
      _ = u₂ j := by abel
  have ht_sub : (t₁ : UnitAddTorus (Fin d)) j - (t₂ : UnitAddTorus (Fin d)) j =
      ((1 / 2 : ℝ) : UnitAddCircle) := by
    rw [← hx₁, ← hx₂, ← Pi.sub_apply, ← map_sub (zmodTwoToTorus d), zmodTwoToTorus_apply,
      Pi.sub_apply, zmod_two_sub_eq_one_of_ne hj, toAddCircle_one_zmod_two]
  rw [ht_sub, ← hr₁_eq, ← hr₂_eq, ← AddCircle.coe_add] at hdiff
  obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.mp (QuotientAddGroup.eq_iff_sub_mem.mp hdiff)
  simp only [zsmul_eq_mul, mul_one] at hm
  have hm_pos : (0 : ℤ) < m := by exact_mod_cast (by linarith : (0 : ℝ) < (m : ℝ))
  have hm_lt1 : m < 1 := by exact_mod_cast (by linarith : (m : ℝ) < 1)
  omega

/-- The union of translated shrunk cubes $A_\varepsilon^\square = A + I_\varepsilon^d \subseteq
\mathbb{T}^d$ associated to $A \subseteq G_d$. -/
noncomputable def dyadicBoxUnion {d : ℕ} (ε : ℝ) (A : Set (dyadicTorusSubgroup d)) :
    Set (UnitAddTorus (Fin d)) :=
  ((↑) '' A) + shrunkHalfCube d ε

/-- Unfolding lemma for `dyadicBoxUnion`. -/
lemma dyadicBoxUnion_def {d : ℕ} (ε : ℝ) (A : Set (dyadicTorusSubgroup d)) :
    dyadicBoxUnion ε A = ((↑) '' A) + shrunkHalfCube d ε := by rfl

private lemma dyadicBoxUnion_eq_biUnion {d : ℕ} (ε : ℝ) (A : Set (dyadicTorusSubgroup d)) :
    dyadicBoxUnion ε A =
      ⋃ t ∈ A, ({(t : UnitAddTorus (Fin d))} + shrunkHalfCube d ε) := by
  ext x
  simp only [dyadicBoxUnion_def, Set.mem_add, Set.mem_image, exists_exists_and_eq_and,
    Set.mem_iUnion, Set.mem_singleton_iff, exists_eq_left]
  exact ⟨fun ⟨t, ht, u, hu, h⟩ ↦ ⟨t, ht, u, hu, h⟩, fun ⟨t, ht, u, hu, h⟩ ↦ ⟨t, ht, u, hu, h⟩⟩

/-- `dyadicBoxUnion ε A` is compact for every $\varepsilon \in \mathbb{R}$ and $A \subseteq G_d$. -/
theorem isCompact_dyadicBoxUnion {d : ℕ} (ε : ℝ) (A : Set (dyadicTorusSubgroup d)) :
    IsCompact (dyadicBoxUnion ε A) := by
  rw [dyadicBoxUnion_def, shrunkHalfCube_def]
  exact ((Set.toFinite A).image _).isCompact.add (isCompact_closedTorusBox _ _)

/-- For $\varepsilon > 0$, `dyadicBoxUnion ε A` is a finite disjoint union of torus boxes. -/
theorem isFiniteDisjointUnionOfBoxes_dyadicBoxUnion {d : ℕ} {ε : ℝ} (hε : 0 < ε)
    (A : Set (dyadicTorusSubgroup d)) :
    IsFiniteDisjointUnionOfBoxes (dyadicBoxUnion ε A) := by
  classical
  let boxOf : dyadicTorusSubgroup d → Set (UnitAddTorus (Fin d)) :=
    fun t ↦ {(t : UnitAddTorus (Fin d))} + shrunkHalfCube d ε
  rw [isFiniteDisjointUnionOfBoxes_iff]
  refine ⟨A.toFinset.image boxOf, ?_, ?_, ?_⟩
  · intro B hB
    obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp hB
    have htrans : boxOf t = ((t : UnitAddTorus (Fin d)) + ·) '' shrunkHalfCube d ε := by
      simp [boxOf, Set.singleton_add]
    rw [htrans, shrunkHalfCube_def]
    exact isTorusBox_translate (isTorusBox_closedTorusBox _ _) _
  · intro B₁ hB₁ B₂ hB₂ hne
    obtain ⟨t₁, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hB₁)
    obtain ⟨t₂, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hB₂)
    exact pairwiseDisjoint_translate_shrunkHalfCube hε (Set.mem_univ t₁) (Set.mem_univ t₂)
      (fun h ↦ hne (congrArg boxOf h))
  · rw [dyadicBoxUnion_eq_biUnion]
    ext x; simp [boxOf]

private lemma isAddLeftInvariant_volume_torus (d : ℕ) :
    Measure.IsAddLeftInvariant (volume : Measure (UnitAddTorus (Fin d))) := by
  rw [TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle]
  infer_instance

/-- For $0 < \varepsilon \le 1/4$ and any finite set $A \subseteq G_d$, the Haar probability
measure of $A_\varepsilon^\square$ equals $|A| (1/2 - 2\varepsilon)^d$. -/
theorem volume_real_dyadicBoxUnion {d : ℕ} {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε ≤ 1 / 4)
    (A : Finset (dyadicTorusSubgroup d)) :
    volume.real (dyadicBoxUnion ε (A : Set (dyadicTorusSubgroup d))) =
      (A.card : ℝ) * (1 / 2 - 2 * ε) ^ d := by
  have := isAddLeftInvariant_volume_torus d
  have hbox_meas : ∀ t : dyadicTorusSubgroup d,
      MeasurableSet ({(t : UnitAddTorus (Fin d))} + shrunkHalfCube d ε) := fun t ↦ by
    rw [shrunkHalfCube_def]
    exact ((isCompact_singleton.add (isCompact_closedTorusBox _ _)).isClosed).measurableSet
  have hbox_vol : ∀ t : dyadicTorusSubgroup d,
      volume ({(t : UnitAddTorus (Fin d))} + shrunkHalfCube d ε) =
        volume (shrunkHalfCube d ε) := fun t ↦ by
    rw [Set.singleton_add, Set.image_add_left,
      measure_preimage_add volume (-(t : UnitAddTorus (Fin d))) (shrunkHalfCube d ε)]
  have hdisj : (A : Set (dyadicTorusSubgroup d)).PairwiseDisjoint
      (fun t ↦ {(t : UnitAddTorus (Fin d))} + shrunkHalfCube d ε) :=
    (pairwiseDisjoint_translate_shrunkHalfCube hε₀).subset (Set.subset_univ _)
  have hvol_union : volume (dyadicBoxUnion ε (A : Set (dyadicTorusSubgroup d))) =
      (A.card : ℝ≥0∞) * volume (shrunkHalfCube d ε) := by
    rw [dyadicBoxUnion_eq_biUnion, Finset.set_biUnion_coe,
      measure_biUnion_finset hdisj (fun t _ ↦ hbox_meas t),
      Finset.sum_congr rfl fun t _ ↦ hbox_vol t, Finset.sum_const, nsmul_eq_mul]
  have hvol_cube : volume.real (shrunkHalfCube d ε) = (1 / 2 - 2 * ε) ^ d := by
    rw [shrunkHalfCube_def,
      volume_real_closedTorusBox (fun _ ↦ by linarith) (fun _ ↦ by linarith),
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    congr 1; ring
  rw [Measure.real_def, hvol_union,
    ENNReal.toReal_mul, ENNReal.toReal_natCast, ← Measure.real_def, hvol_cube]

/-- Intersection formula for dyadic box unions: for $\varepsilon > 0$, $t \in G_d$, and
$A \subseteq G_d$, $A_\varepsilon^\square \cap (A_\varepsilon^\square + \{t\}) =
(A \cap (A + \{t\}))_\varepsilon^\square$. -/
theorem dyadicBoxUnion_inter_add_singleton {d : ℕ} {ε : ℝ} (hε : 0 < ε)
    (t : dyadicTorusSubgroup d) (A : Set (dyadicTorusSubgroup d)) :
    dyadicBoxUnion ε A ∩ (dyadicBoxUnion ε A + {(t : UnitAddTorus (Fin d))}) =
      dyadicBoxUnion ε (A ∩ (A + {t})) := by
  ext x
  constructor
  · rintro ⟨⟨_, ⟨a, haA, rfl⟩, u₁, hu₁, rfl⟩, ⟨y, ⟨_, ⟨a', ha'A, rfl⟩, u₂, hu₂, rfl⟩,
      b, hb, hy⟩⟩
    rw [Set.mem_singleton_iff] at hb
    dsimp only at hy
    rw [hb] at hy
    have hx₁ : (a : UnitAddTorus (Fin d)) + u₁ ∈
        {(a : UnitAddTorus (Fin d))} + shrunkHalfCube d ε := ⟨_, rfl, u₁, hu₁, rfl⟩
    have hx₂ : (a : UnitAddTorus (Fin d)) + u₁ ∈
        {((a' + t : dyadicTorusSubgroup d) : UnitAddTorus (Fin d))} + shrunkHalfCube d ε := by
      refine ⟨_, rfl, u₂, hu₂, ?_⟩
      dsimp only
      rw [AddSubgroup.coe_add, ← hy]
      abel
    have heq : a = a' + t := by
      by_contra hne
      exact Set.disjoint_left.mp
        (pairwiseDisjoint_translate_shrunkHalfCube hε (Set.mem_univ a)
          (Set.mem_univ (a' + t)) hne) hx₁ hx₂
    exact ⟨(a : UnitAddTorus (Fin d)), ⟨a, ⟨haA, ⟨a', ha'A, t, rfl, heq.symm⟩⟩, rfl⟩, u₁, hu₁, rfl⟩
  · rintro ⟨_, ⟨a, ⟨haA, haAt⟩, rfl⟩, u, hu, rfl⟩
    refine ⟨⟨_, ⟨a, haA, rfl⟩, u, hu, rfl⟩, ?_⟩
    obtain ⟨a', ha'A, b, hb, hab⟩ := haAt
    rw [Set.mem_singleton_iff] at hb
    dsimp only at hab ⊢
    rw [hb] at hab
    refine ⟨(a' : UnitAddTorus (Fin d)) + u, ⟨_, ⟨a', ha'A, rfl⟩, u, hu, rfl⟩,
      (t : UnitAddTorus (Fin d)), rfl, ?_⟩
    dsimp only
    rw [← hab, AddSubgroup.coe_add]
    abel

/-- If $A, R \subseteq G_d$ satisfy $A \cap (A + R) = \varnothing$ and $\varepsilon > 0$, then
$A_\varepsilon^\square$ and $A_\varepsilon^\square + R$ are disjoint in $\mathbb{T}^d$. -/
theorem disjoint_dyadicBoxUnion_add_of_disjoint {d : ℕ} {ε : ℝ} (hε : 0 < ε)
    {A R : Set (dyadicTorusSubgroup d)} (hAR : Disjoint A (A + R)) :
    Disjoint (dyadicBoxUnion ε A) (dyadicBoxUnion ε A + ((↑) '' R)) := by
  rw [Set.disjoint_left]
  rintro x hxA ⟨y, hyA, _, ⟨r, hrR, rfl⟩, rfl⟩
  have hmem : y + (r : UnitAddTorus (Fin d)) ∈
      dyadicBoxUnion ε A ∩ (dyadicBoxUnion ε A + {(r : UnitAddTorus (Fin d))}) :=
    ⟨hxA, ⟨y, hyA, _, rfl, rfl⟩⟩
  rw [dyadicBoxUnion_inter_add_singleton hε r A] at hmem
  obtain ⟨_, ⟨a, ⟨haA, haAr⟩, rfl⟩, -, -, -⟩ := hmem
  obtain ⟨a', ha'A, b, hb, hab⟩ := haAr
  rw [Set.mem_singleton_iff] at hb
  dsimp only at hab
  rw [hb] at hab
  exact Set.disjoint_left.mp hAR haA ⟨a', ha'A, r, hrR, hab⟩

end ShrunkHalfCubesAndBoxUnions

/-! ### 4. Lifting Nonrecurrence from $\mathbb{T}^d$ and $G_d$ to $\mathbb{Z}$ -/

section LiftingNonrecurrence

/-- If $\mathbb{Z}\alpha$ is dense in $\mathbb{T}^d$ and $B \subseteq \mathbb{T}^d$ is a finite
disjoint union of boxes with $\mu(B) > \delta$ and $B \cap (B + U) = \varnothing$, then
$\{n \in \mathbb{Z} : n\alpha \in U\}$ is $\delta$-nonrecurrent in $\mathbb{Z}$. -/
theorem isIntNonrecurrent_of_dense_orbit_boxes {d : ℕ} {α : UnitAddTorus (Fin d)}
    (hα : Dense (Set.range fun n : ℤ ↦ n • α)) {B U : Set (UnitAddTorus (Fin d))}
    (hB : IsFiniteDisjointUnionOfBoxes B) {δ : ℝ} (hμ : δ < volume.real B)
    (hdisj : Disjoint B (B + U)) :
    IsIntNonrecurrent δ {n : ℤ | n • α ∈ U} := by
  let C : Set ℤ := {n : ℤ | n • α ∈ B}
  have hdens : HasIntDensity C (volume.real B) := hasIntDensity_zsmul_of_dense_orbit hα hB
  rw [isIntNonrecurrent_def]
  refine ⟨C, hdens.intUpperDensity_eq.symm ▸ hμ, Set.disjoint_left.mpr ?_⟩
  rintro m ⟨n₁, hn₁, n₂, hn₂, rfl⟩ hmU
  have hn₁_eq : n₁ • α = n₂ • α + (n₁ - n₂) • α := by rw [← add_zsmul, add_sub_cancel]
  exact Set.disjoint_left.mp hdisj hn₁ ⟨n₂ • α, hn₂, (n₁ - n₂) • α, hmU, hn₁_eq.symm⟩

private lemma isIntNonrecurrent_of_measurableSet_disjoint {d : ℕ}
    (α : UnitAddTorus (Fin d)) {B U : Set (UnitAddTorus (Fin d))}
    (hB : MeasurableSet B) {δ : ℝ} (hμ : δ < volume.real B)
    (hdisj : Disjoint B (B + U)) :
    IsIntNonrecurrent δ {n : ℤ | n • α ∈ U} := by
  rcases lt_or_ge δ 0 with hδ_neg | hδ_nonneg
  · rw [isIntNonrecurrent_def]
    exact ⟨∅, by simpa using hδ_neg, by simp⟩
  · classical
    have := isAddLeftInvariant_volume_torus d
    let μ : Measure (UnitAddTorus (Fin d)) := volume
    have hδ_lt : ENNReal.ofReal δ < μ B :=
      (ENNReal.ofReal_lt_iff_lt_toReal hδ_nonneg (measure_ne_top μ B)).mpr hμ
    let oneB : UnitAddTorus (Fin d) → ℝ≥0∞ := B.indicator 1
    have honeB_meas : Measurable oneB := measurable_const.indicator hB
    have honeB_le : ∀ z, oneB z ≤ 1 := fun z ↦ by
      simp only [oneB, Set.indicator_apply, Pi.one_apply]; split_ifs <;> norm_num
    let f : ℕ → UnitAddTorus (Fin d) → ℝ≥0∞ := fun N y ↦
      if N = 0 then 0 else (N : ℝ≥0∞)⁻¹ * ∑ n ∈ Finset.Icc 1 N, oneB ((n : ℤ) • α + y)
    have hf_meas : ∀ N : ℕ, Measurable (f N) := fun N ↦ by
      by_cases hN : N = 0
      · simp [f, hN, measurable_const]
      · simp only [f, hN, ↓reduceIte]
        exact (Finset.measurable_sum _ fun n _ ↦
          honeB_meas.comp (measurable_const.add measurable_id)).const_mul _
    have hf_le : ∀ (N : ℕ) (y : UnitAddTorus (Fin d)), f N y ≤ 1 := fun N y ↦ by
      by_cases hN : N = 0
      · simp [f, hN]
      · simp only [f, hN, ↓reduceIte]
        have hsum : (∑ n ∈ Finset.Icc 1 N, oneB ((n : ℤ) • α + y)) ≤ (N : ℝ≥0∞) :=
          (Finset.sum_le_sum fun n _ ↦ honeB_le _).trans_eq (by simp [Nat.card_Icc])
        calc (N : ℝ≥0∞)⁻¹ * ∑ n ∈ Finset.Icc 1 N, oneB ((n : ℤ) • α + y)
            ≤ (N : ℝ≥0∞)⁻¹ * (N : ℝ≥0∞) :=
              mul_le_mul_of_nonneg_left hsum (by positivity)
          _ = 1 := ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hN) (ENNReal.natCast_ne_top N)
    have hint_eq : ∀ N : ℕ, 1 ≤ N → ∫⁻ y, f N y ∂μ = μ B := fun N hN ↦ by
      have hN0 : N ≠ 0 := by omega
      have hterm_meas : ∀ n ∈ Finset.Icc 1 N,
          Measurable fun y ↦ oneB ((n : ℤ) • α + y) :=
        fun _ _ ↦ honeB_meas.comp (measurable_const.add measurable_id)
      have hmul : ∫⁻ y, f N y ∂μ =
          (N : ℝ≥0∞)⁻¹ * ∫⁻ y, (∑ n ∈ Finset.Icc 1 N, oneB ((n : ℤ) • α + y)) ∂μ := by
        simp only [f, hN0, ↓reduceIte]
        exact lintegral_const_mul (N : ℝ≥0∞)⁻¹ (Finset.measurable_sum _ hterm_meas)
      rw [hmul, MeasureTheory.lintegral_finsetSum (Finset.Icc 1 N) hterm_meas]
      have hterm : ∀ n : ℕ, ∫⁻ y, oneB ((n : ℤ) • α + y) ∂μ = μ B := fun n ↦ by
        rw [lintegral_add_left_eq_self oneB ((n : ℤ) • α)]
        exact lintegral_indicator_one hB
      simp only [hterm, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
      rw [← mul_assoc, ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hN0)
        (ENNReal.natCast_ne_top N), one_mul]
    have hlimsup_int : Filter.limsup (fun N ↦ ∫⁻ y, f N y ∂μ) Filter.atTop = μ B := by
      have hev : (fun N ↦ ∫⁻ y, f N y ∂μ) =ᶠ[Filter.atTop] fun _ ↦ μ B := by
        filter_upwards [Filter.eventually_ge_atTop 1] with N hN using hint_eq N hN
      rw [Filter.limsup_congr hev, Filter.limsup_const]
    have hfatou : μ B ≤ ∫⁻ y, Filter.limsup (fun N ↦ f N y) Filter.atTop ∂μ := by
      rw [← hlimsup_int]
      exact MeasureTheory.limsup_lintegral_le (fun _ ↦ (1 : ℝ≥0∞)) hf_meas
        (fun N ↦ Filter.Eventually.of_forall (hf_le N)) (by simp [μ])
    obtain ⟨y₀, hy₀⟩ : ∃ y₀ : UnitAddTorus (Fin d),
        ENNReal.ofReal δ < Filter.limsup (fun N ↦ f N y₀) Filter.atTop := by
      by_contra! hall
      have hle : ∫⁻ y, Filter.limsup (fun N ↦ f N y) Filter.atTop ∂μ ≤ ENNReal.ofReal δ :=
        (lintegral_mono hall).trans_eq (by simp [μ])
      exact not_lt_of_ge (hfatou.trans hle) hδ_lt
    let C : Set ℤ := {n : ℤ | n • α + y₀ ∈ B}
    let SA : Set ℕ := {n : ℕ | (n : ℤ) ∈ C}
    have hf_eq_ofReal : ∀ N : ℕ,
        f N y₀ = ENNReal.ofReal ((Dynamics.prefixCardIcc SA N : ℝ) / (N : ℝ)) := fun N ↦ by
      by_cases hN : N = 0
      · simp [f, hN]
      · simp only [f, hN, ↓reduceIte]
        rw [Dynamics.prefixCardIcc_eq_card_filter, div_eq_inv_mul,
          ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)),
          ENNReal.ofReal_natCast, ENNReal.ofReal_natCast, Finset.card_filter, Nat.cast_sum]
        congr 1
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        simp only [SA, C, oneB, Set.mem_ofPred_eq, natCast_zsmul, Set.indicator_apply,
          Pi.one_apply]
        split_ifs <;> simp
    have hL_ne_top : Filter.limsup (fun N ↦ f N y₀) Filter.atTop ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top
        (Filter.limsup_le_of_le (h := Filter.Eventually.of_forall fun N ↦ hf_le N y₀))
    have hδ_lt_toReal : δ < (Filter.limsup (fun N ↦ f N y₀) Filter.atTop).toReal :=
      (ENNReal.ofReal_lt_iff_lt_toReal hδ_nonneg hL_ne_top).mp hy₀
    have hdens_gt : δ < intUpperDensity C := by
      by_contra! hle
      rw [intUpperDensity_def, Dynamics.upperNaturalDensity_def] at hle
      let L : ℝ := (Filter.limsup (fun N ↦ f N y₀) Filter.atTop).toReal
      have hev := Filter.eventually_lt_of_limsup_lt (by linarith : _ < (δ + L) / 2)
        (Dynamics.isBoundedUnder_prefixCardIcc_div SA)
      have hL_le : Filter.limsup (fun N ↦ f N y₀) Filter.atTop ≤
          ENNReal.ofReal ((δ + L) / 2) := by
        refine Filter.limsup_le_of_le (h := ?_)
        filter_upwards [hev] with N hN
        rw [hf_eq_ofReal N]
        exact ENNReal.ofReal_le_ofReal hN.le
      have htoReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hL_le
      rw [ENNReal.toReal_ofReal (by linarith)] at htoReal
      linarith
    rw [isIntNonrecurrent_def]
    refine ⟨C, hdens_gt, Set.disjoint_left.mpr ?_⟩
    rintro m ⟨n₁, hn₁, n₂, hn₂, rfl⟩ hmU
    have hn₁_eq : n₁ • α + y₀ = (n₂ • α + y₀) + (n₁ - n₂) • α := by
      have h1 : n₁ • α = n₂ • α + (n₁ - n₂) • α := by rw [← add_zsmul, add_sub_cancel]
      rw [h1]; abel
    exact Set.disjoint_left.mp hdisj hn₁ ⟨n₂ • α + y₀, hn₂, (n₁ - n₂) • α, hmU, hn₁_eq.symm⟩

/-- Uniform lifting of nonrecurrence from $G_d$ to $\mathbb{Z}$: if $R \subseteq G_d$ is
$\delta$-nonrecurrent, then for all sufficiently small $\varepsilon > 0$ and every
$\alpha \in \mathbb{T}^d$, $\{n \in \mathbb{Z} : n\alpha \in R + V_\varepsilon\}$ is
$\delta$-nonrecurrent in $\mathbb{Z}$. -/
theorem isIntNonrecurrent_preimage_thickening_uniform {d : ℕ} {δ : ℝ}
    {R : Set (dyadicTorusSubgroup d)} (hR : IsFinNonrecurrent δ R) :
    ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0), ∀ α : UnitAddTorus (Fin d),
      IsIntNonrecurrent δ
        {n : ℤ | n • α ∈ ((↑) : dyadicTorusSubgroup d → UnitAddTorus (Fin d)) '' R +
          torusZeroBall d ε} := by
  obtain ⟨A, hAcard, hAdisj⟩ := (isFinNonrecurrent_def δ R).mp hR
  rw [card_dyadicTorusSubgroup] at hAcard
  have hAR : Disjoint (A : Set (dyadicTorusSubgroup d)) ((A : Set _) + R) := by
    rw [Set.disjoint_left]
    rintro a haA ⟨a', ha'A, r, hrR, rfl⟩
    exact Set.disjoint_left.mp hAdisj ⟨a' + r, haA, a', ha'A, add_sub_cancel_left a' r⟩ hrR
  have hlim_val : δ < (A.card : ℝ) * (1 / 2 - 2 * (0 : ℝ)) ^ d := by
    have h2d : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
    have hpow : ((1 / 2 : ℝ) - 2 * 0) ^ d = ((2 : ℝ) ^ d)⁻¹ := by
      rw [mul_zero, sub_zero, one_div, inv_pow]
    rw [hpow, ← div_eq_mul_inv, lt_div_iff₀ h2d]
    simpa [Nat.cast_pow, Nat.cast_ofNat] using hAcard
  have hcont : Continuous fun t : ℝ ↦ (A.card : ℝ) * (1 / 2 - 2 * t) ^ d := by fun_prop
  have hev_within : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0),
      0 < t ∧ t ≤ 1 / 4 ∧ δ < (A.card : ℝ) * (1 / 2 - 2 * t) ^ d := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Iio_mem_nhds (by positivity : (0 : ℝ) < 1 / 4)),
      nhdsWithin_le_nhds (hcont.continuousAt.eventually (lt_mem_nhds hlim_val))] with t ht0 ht4 hδt
    exact ⟨ht0, ht4.le, hδt⟩
  obtain ⟨ε', hε'0, hε'1, hδ_lt⟩ := hev_within.exists
  let B : Set (UnitAddTorus (Fin d)) := dyadicBoxUnion ε' (A : Set (dyadicTorusSubgroup d))
  let K : Set (UnitAddTorus (Fin d)) :=
    B + ((↑) : dyadicTorusSubgroup d → UnitAddTorus (Fin d)) '' R
  have hB_compact : IsCompact B := isCompact_dyadicBoxUnion ε' _
  have hK_compact : IsCompact K := hB_compact.add (((Set.toFinite R).image _).isCompact)
  have hBK_disj : Disjoint B K := disjoint_dyadicBoxUnion_add_of_disjoint hε'0 hAR
  have hB_vol : δ < volume.real B := by rwa [volume_real_dyadicBoxUnion hε'0 hε'1 A]
  have hsub_eq : B - K =
      (fun p : UnitAddTorus (Fin d) × UnitAddTorus (Fin d) ↦ p.1 - p.2) '' (B ×ˢ K) := by
    ext z; simp [Set.mem_sub]
  have hsub_closed : IsClosed (B - K) := by
    rw [hsub_eq]
    exact ((hB_compact.prod hK_compact).image (continuous_fst.sub continuous_snd)).isClosed
  have h0_not_mem : (0 : UnitAddTorus (Fin d)) ∉ B - K := by
    rintro ⟨b, hbB, k, hkK, hbk⟩
    exact Set.disjoint_left.mp hBK_disj hbB (sub_eq_zero.mp hbk ▸ hkK)
  obtain ⟨ε₀, hε₀_pos, hball_sub⟩ := Metric.isOpen_iff.mp hsub_closed.isOpen_compl 0 h0_not_mem
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Iio_mem_nhds hε₀_pos)] with ε hε_pos hε_lt α
  have hdisj_ε : Disjoint B
      (B + (((↑) : dyadicTorusSubgroup d → UnitAddTorus (Fin d)) '' R + torusZeroBall d ε)) := by
    rw [← add_assoc, Set.disjoint_left]
    rintro b hbB ⟨k, hkK, v, hv, rfl⟩
    rw [torusZeroBall_eq_ball hε_pos] at hv
    exact hball_sub (Metric.ball_subset_ball hε_lt.le hv)
      ⟨k + v, hbB, k, hkK, add_sub_cancel_left k v⟩
  exact isIntNonrecurrent_of_measurableSet_disjoint α hB_compact.isClosed.measurableSet hB_vol
    hdisj_ε

/-- Pointwise-in-$\alpha$ lifting of nonrecurrence from $G_d$ to $\mathbb{Z}$: if $R \subseteq G_d$
is $\delta$-nonrecurrent and $\alpha \in \mathbb{T}^d$, then for all sufficiently small
$\varepsilon > 0$, $\{n \in \mathbb{Z} : n\alpha \in R + V_\varepsilon\}$ is $\delta$-nonrecurrent
in $\mathbb{Z}$. -/
theorem isIntNonrecurrent_preimage_thickening {d : ℕ} {δ : ℝ}
    {R : Set (dyadicTorusSubgroup d)} (hR : IsFinNonrecurrent δ R)
    (α : UnitAddTorus (Fin d)) :
    ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0),
      IsIntNonrecurrent δ
        {n : ℤ | n • α ∈ ((↑) : dyadicTorusSubgroup d → UnitAddTorus (Fin d)) '' R +
          torusZeroBall d ε} := by
  exact (isIntNonrecurrent_preimage_thickening_uniform hR).mono fun _ h ↦ h α

end LiftingNonrecurrence

/-! ### 5. Key Properties of $\tilde{H}(\bm\alpha; k, \varepsilon)$ -/

section TildeHProperties

/-- For every $\delta < 1/2$ and $k \in \mathbb{N}$, for all sufficiently large $d \in \mathbb{N}$
there exists $\varepsilon > 0$ such that for all $\alpha \in \mathbb{T}^d$,
$\tilde{H}(\alpha; k, \varepsilon)$ is $\delta$-nonrecurrent in $\mathbb{Z}$. -/
theorem tildeH_eventually_exists_isIntNonrecurrent {δ : ℝ} (hδ : δ < 1 / 2) (k : ℕ) :
    ∀ᶠ d : ℕ in Filter.atTop, ∃ ε > 0, ∀ α : UnitAddTorus (Fin d),
      IsIntNonrecurrent δ (tildeH α k ε) := by
  filter_upwards [isFinNonrecurrent_hammingBall_allOnes k hδ] with d hd
  have hd_dyadic : IsFinNonrecurrent δ (dyadicHammingBall k (allHalves d)) := by
    rw [dyadicHammingBall_def, allHalves_def, AddEquiv.symm_apply_apply]
    exact isFinNonrecurrent_of_addEquiv (zmodTwoEquivDyadicTorus d) hd
  have hev : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0),
      0 < ε ∧ ∀ α : UnitAddTorus (Fin d), IsIntNonrecurrent δ (tildeH α k ε) := by
    filter_upwards [self_mem_nhdsWithin,
      isIntNonrecurrent_preimage_thickening_uniform hd_dyadic] with ε hε hnonrec
    exact ⟨hε, hnonrec⟩
  obtain ⟨ε, hε_pos, hε_nonrec⟩ := hev.exists
  exact ⟨ε, hε_pos, hε_nonrec⟩

/-- If $E \subseteq \mathbb{Z}$ satisfies that $\{n\alpha : n \in E\}$ is dense in $\mathbb{T}^d$
and $\varepsilon > 0$, then there exists a finite subset $S_0 \subseteq
\tilde{H}(\alpha; 2k + 1, \varepsilon) \cap (E - E)$ that is $2k$-chromatically recurrent. -/
theorem exists_finset_subset_tildeH_inter_sub_isChromaticRecurrentK {d k : ℕ}
    {E : Set ℤ} {α : UnitAddTorus (Fin d)} (hEα : Dense ((fun n : ℤ ↦ n • α) '' E))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ S₀ : Finset ℤ, (S₀ : Set ℤ) ⊆ tildeH α (2 * k + 1) ε ∩ (E - E) ∧
      IsChromaticRecurrentK (2 * k) (S₀ : Set ℤ) := by
  by_cases hle : d ≤ 2 * k + 1
  · obtain ⟨_, ⟨n₀, hn₀E, rfl⟩⟩ := hEα.nonempty
    have h0_H :
        (0 : Fin d → ZMod 2) ∈
          (TauCeti.hammingBall (allOnes d) (2 * k + 1) : Set (Fin d → ZMod 2)) := by
      rw [Finset.mem_coe, TauCeti.mem_hammingBall]
      exact hammingDist_le_card_fintype.trans (by simpa using hle)
    have h0_tilde : (0 : ℤ) ∈ tildeH α (2 * k + 1) ε := by
      rw [mem_tildeH, image_coe_dyadicHammingBall_allHalves, zero_zsmul]
      exact ⟨0, ⟨0, h0_H, map_zero _⟩, 0, zero_mem_torusZeroBall hε, add_zero 0⟩
    refine ⟨{0}, ?_, isChromaticRecurrentK_of_zero_mem (2 * k) (by simp)⟩
    intro n hn
    rw [Finset.mem_coe, Finset.mem_singleton] at hn
    exact hn ▸ ⟨h0_tilde, Set.Nonempty.zero_mem_sub ⟨n₀, hn₀E⟩⟩
  · have hkd : 2 * k ≤ d := by omega
    let H₁ : Set (Fin d → ZMod 2) :=
      (TauCeti.hammingBall (allOnes d) (2 * k + 1) : Set (Fin d → ZMod 2))
    have h0_not_H₁ : (0 : Fin d → ZMod 2) ∉ H₁ := by
      rw [Finset.mem_coe, TauCeti.mem_hammingBall, hammingDist_zero_right]
      have hall : hammingNorm (allOnes d) = d := by
        change (Finset.univ.filter fun j : Fin d ↦ allOnes d j ≠ 0).card = d
        rw [show (Finset.univ.filter fun j : Fin d ↦ allOnes d j ≠ 0) = Finset.univ by
            ext j; simp,
          Finset.card_univ, Fintype.card_fin]
      rw [hall]
      omega
    have hchrom_lt : ((2 * k : ℕ) : ℕ∞) < (SimpleGraph.addCayley H₁).chromaticNumber :=
      (isChromaticRecurrentK_iff_lt_chromaticNumber_addCayley h0_not_H₁).mp
        (isChromaticRecurrentK_hammingBall_allOnes hkd)
    have hchrom_le : ((2 * k + 1 : ℕ) : ℕ∞) ≤ (SimpleGraph.addCayley H₁).chromaticNumber := by
      rw [show ((2 * k + 1 : ℕ) : ℕ∞) = (2 * k : ℕ) + 1 by norm_cast]
      exact (ENat.add_one_le_iff (ENat.natCast_ne_top _)).mpr hchrom_lt
    let U : Set (UnitAddTorus (Fin d)) :=
      ((↑) : dyadicTorusSubgroup d → UnitAddTorus (Fin d)) ''
        dyadicHammingBall (2 * k + 1) (allHalves d) + torusZeroBall d ε
    have hU_open : IsOpen U := (isOpen_torusZeroBall hε).add_left
    have hsub_U : zmodTwoToTorus d '' H₁ ⊆ U := by
      rintro _ ⟨x, hx, rfl⟩
      refine ⟨zmodTwoToTorus d x, ?_, 0, zero_mem_torusZeroBall hε, add_zero _⟩
      rw [image_coe_dyadicHammingBall_allHalves]
      exact ⟨x, hx, rfl⟩
    let φ : SimpleGraph.Copy (SimpleGraph.addCayley H₁) (SimpleGraph.addCayley U) :=
      { toHom :=
          { toFun := zmodTwoToTorus d
            map_rel' := fun {x y} hadj ↦ by
              rw [SimpleGraph.addCayley_adj] at hadj ⊢
              refine ⟨(zmodTwoToTorus_injective d).ne hadj.1, ?_⟩
              rcases hadj.2 with h1 | h2
              · exact Or.inl ((map_add (zmodTwoToTorus d) (-x) y).trans
                  (by rw [map_neg]) ▸ hsub_U ⟨-x + y, h1, rfl⟩)
              · exact Or.inr ((map_add (zmodTwoToTorus d) (-y) x).trans
                  (by rw [map_neg]) ▸ hsub_U ⟨-y + x, h2, rfl⟩) }
        injective' := zmodTwoToTorus_injective d }
    let ρ : ℤ →+ UnitAddTorus (Fin d) := zmultiplesHom (UnitAddTorus (Fin d)) α
    obtain ⟨S₀, hS₀_sub, h0_not_S₀, hS₀_chrom⟩ :=
      exists_finset_chromaticNumber_le_addCayley_of_copy (ρ := ρ) hEα hU_open φ hchrom_le
    refine ⟨S₀, fun n hn ↦ hS₀_sub hn, ?_⟩
    have h0_coe : (0 : ℤ) ∉ (S₀ : Set ℤ) := by simpa using h0_not_S₀
    rw [isChromaticRecurrentK_iff_lt_chromaticNumber_addCayley h0_coe]
    exact lt_of_lt_of_le (by norm_cast; omega : ((2 * k : ℕ) : ℕ∞) < (2 * k + 1 : ℕ)) hS₀_chrom

/-- If $\mathbb{Z}\alpha$ is dense in $\mathbb{T}^d$ and $\varepsilon > 0$, then there exists a
finite subset $S_0 \subseteq \tilde{H}(\alpha; 2k + 1, \varepsilon)$ that is $2k$-chromatically
recurrent. -/
theorem exists_finset_subset_tildeH_isChromaticRecurrentK {d k : ℕ}
    {α : UnitAddTorus (Fin d)} (hα : Dense (Set.range fun n : ℤ ↦ n • α))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ S₀ : Finset ℤ, (S₀ : Set ℤ) ⊆ tildeH α (2 * k + 1) ε ∧
      IsChromaticRecurrentK (2 * k) (S₀ : Set ℤ) := by
  have huniv : Dense ((fun n : ℤ ↦ n • α) '' (Set.univ : Set ℤ)) := by rwa [Set.image_univ]
  obtain ⟨S₀, hsub, hchrom⟩ :=
    exists_finset_subset_tildeH_inter_sub_isChromaticRecurrentK huniv hε
  exact ⟨S₀, hsub.trans Set.inter_subset_left, hchrom⟩

end TildeHProperties

end Papers.arxiv_2108_01642
