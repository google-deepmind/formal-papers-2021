module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
John T. Griesmer, "Separating topological recurrence from measurable recurrence: exposition and
extension of Kriz's example", arXiv:2108.01642 (v4), https://arxiv.org/abs/2108.01642.
Original paper copyright (c) 2021 John T. Griesmer, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Mathlib.Analysis.Fourier.AddCircleMulti
public import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

import Mathlib.MeasureTheory.Group.AddCircle

/-!
# Intervals, Boxes, and Haar Measure on the Unit Torus

Circle intervals on $\mathbb{T} = \mathbb{R}/\mathbb{Z}$, open and closed boxes on
$\mathbb{T}^d$, finite disjoint unions of boxes, translation invariance, compactness/openness,
Haar measure calculations, and Haar-null frontiers, formalized under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2108_01642.closedCircleInterval`,
  `Papers.arxiv_2108_01642.openCircleInterval`,
  `Papers.arxiv_2108_01642.IsCircleInterval`,
  `Papers.arxiv_2108_01642.mem_closedCircleInterval`,
  `Papers.arxiv_2108_01642.mem_openCircleInterval`.
- `Papers.arxiv_2108_01642.closedTorusBox`,
  `Papers.arxiv_2108_01642.openTorusBox`,
  `Papers.arxiv_2108_01642.IsTorusBox`,
  `Papers.arxiv_2108_01642.IsOpenTorusBox`,
  `Papers.arxiv_2108_01642.mem_closedTorusBox`,
  `Papers.arxiv_2108_01642.mem_openTorusBox`,
  `Papers.arxiv_2108_01642.IsFiniteDisjointUnionOfBoxes`.
- `Papers.arxiv_2108_01642.volume_frontier_eq_zero_of_isFiniteDisjointUnionOfBoxes`,
  `Papers.arxiv_2108_01642.volume_closedTorusBox`,
  `Papers.arxiv_2108_01642.volume_real_closedTorusBox`.

## Source correspondence

Corresponds to John T. Griesmer, *Separating topological recurrence from measurable recurrence:
exposition and extension of Kriz's example*, `arXiv:2108.01642v4`:

- Section 4: circle intervals, boxes, and finite disjoint unions of boxes.
- Section 7: Haar measures and null frontiers of boxes.

## Formalization Notes

None.
-/

public section

open MeasureTheory Set Topology
open scoped ENNReal

namespace Papers.arxiv_2108_01642

section CircleIntervalsAndTorusBoxes

/-- The image in $\mathbb{T} = \mathbb{R}/\mathbb{Z}$ of the closed real interval $[a, b]$. -/
def closedCircleInterval (a b : ℝ) : Set UnitAddCircle :=
  ((↑) : ℝ → UnitAddCircle) '' Set.Icc a b

/-- Unfolding equation for `closedCircleInterval`. -/
lemma closedCircleInterval_def (a b : ℝ) :
    closedCircleInterval a b = ((↑) : ℝ → UnitAddCircle) '' Set.Icc a b := by
  rfl

/-- Membership characterization for `closedCircleInterval`. -/
@[simp, grind =]
lemma mem_closedCircleInterval {a b : ℝ} {x : UnitAddCircle} :
    x ∈ closedCircleInterval a b ↔ ∃ r ∈ Set.Icc a b, (r : UnitAddCircle) = x := by
  rw [closedCircleInterval_def]
  exact Iff.rfl

/-- The image in $\mathbb{T} = \mathbb{R}/\mathbb{Z}$ of the open real interval $(a, b)$. -/
def openCircleInterval (a b : ℝ) : Set UnitAddCircle :=
  ((↑) : ℝ → UnitAddCircle) '' Set.Ioo a b

/-- Unfolding equation for `openCircleInterval`. -/
lemma openCircleInterval_def (a b : ℝ) :
    openCircleInterval a b = ((↑) : ℝ → UnitAddCircle) '' Set.Ioo a b := by
  rfl

/-- Membership characterization for `openCircleInterval`. -/
@[simp, grind =]
lemma mem_openCircleInterval {a b : ℝ} {x : UnitAddCircle} :
    x ∈ openCircleInterval a b ↔ ∃ r ∈ Set.Ioo a b, (r : UnitAddCircle) = x := by
  rw [openCircleInterval_def]
  exact Iff.rfl

/-- A subset $J \subseteq \mathbb{T}$ is a circle interval if it is the image of an
order-connected subset (interval) of $\mathbb{R}$ under the quotient map
$\mathbb{R} \to \mathbb{T}$. -/
def IsCircleInterval (J : Set UnitAddCircle) : Prop :=
  ∃ I : Set ℝ, I.OrdConnected ∧ J = ((↑) : ℝ → UnitAddCircle) '' I

/-- Unfolding equation for `IsCircleInterval`. -/
lemma isCircleInterval_def (J : Set UnitAddCircle) :
    IsCircleInterval J = ∃ I : Set ℝ, I.OrdConnected ∧ J = ((↑) : ℝ → UnitAddCircle) '' I := by
  rfl

/-- Characterization of `IsCircleInterval`. -/
@[simp, grind =]
lemma isCircleInterval_iff {J : Set UnitAddCircle} :
    IsCircleInterval J ↔ ∃ I : Set ℝ, I.OrdConnected ∧ J = ((↑) : ℝ → UnitAddCircle) '' I := by
  exact Iff.rfl

/-- The closed box $\prod_{j=1}^d [a_j, b_j]$ in $\mathbb{T}^d$. -/
def closedTorusBox {d : ℕ} (a b : Fin d → ℝ) : Set (UnitAddTorus (Fin d)) :=
  Set.univ.pi fun j ↦ closedCircleInterval (a j) (b j)

/-- Unfolding equation for `closedTorusBox`. -/
lemma closedTorusBox_def {d : ℕ} (a b : Fin d → ℝ) :
    closedTorusBox a b = Set.univ.pi fun j ↦ closedCircleInterval (a j) (b j) := by
  rfl

/-- Membership characterization for `closedTorusBox`. -/
@[simp, grind =]
lemma mem_closedTorusBox {d : ℕ} {a b : Fin d → ℝ} {x : UnitAddTorus (Fin d)} :
    x ∈ closedTorusBox a b ↔ ∀ j : Fin d, x j ∈ closedCircleInterval (a j) (b j) := by
  rw [closedTorusBox_def]
  simp

/-- The open box $\prod_{j=1}^d (a_j, b_j)$ in $\mathbb{T}^d$. -/
def openTorusBox {d : ℕ} (a b : Fin d → ℝ) : Set (UnitAddTorus (Fin d)) :=
  Set.univ.pi fun j ↦ openCircleInterval (a j) (b j)

/-- Unfolding equation for `openTorusBox`. -/
lemma openTorusBox_def {d : ℕ} (a b : Fin d → ℝ) :
    openTorusBox a b = Set.univ.pi fun j ↦ openCircleInterval (a j) (b j) := by
  rfl

/-- Membership characterization for `openTorusBox`. -/
@[simp, grind =]
lemma mem_openTorusBox {d : ℕ} {a b : Fin d → ℝ} {x : UnitAddTorus (Fin d)} :
    x ∈ openTorusBox a b ↔ ∀ j : Fin d, x j ∈ openCircleInterval (a j) (b j) := by
  rw [openTorusBox_def]
  simp

/-- A subset $B \subseteq \mathbb{T}^d$ is a torus box if it is a Cartesian product of circle
intervals. -/
def IsTorusBox {d : ℕ} (B : Set (UnitAddTorus (Fin d))) : Prop :=
  ∃ J : Fin d → Set UnitAddCircle, (∀ j, IsCircleInterval (J j)) ∧ B = Set.univ.pi J

/-- Unfolding equation for `IsTorusBox`. -/
lemma isTorusBox_def {d : ℕ} (B : Set (UnitAddTorus (Fin d))) :
    IsTorusBox B =
      ∃ J : Fin d → Set UnitAddCircle, (∀ j, IsCircleInterval (J j)) ∧ B = Set.univ.pi J := by
  rfl

/-- Characterization of `IsTorusBox`. -/
@[simp, grind =]
lemma isTorusBox_iff {d : ℕ} {B : Set (UnitAddTorus (Fin d))} :
    IsTorusBox B ↔
      ∃ J : Fin d → Set UnitAddCircle, (∀ j, IsCircleInterval (J j)) ∧ B = Set.univ.pi J := by
  exact Iff.rfl

/-- A subset $B \subseteq \mathbb{T}^d$ is a (nonempty) open torus box if it has the form
$\prod_{j=1}^d (a_j, b_j)$ with $a_j < b_j$ for every $j$. -/
def IsOpenTorusBox {d : ℕ} (B : Set (UnitAddTorus (Fin d))) : Prop :=
  ∃ a b : Fin d → ℝ, (∀ j, a j < b j) ∧ B = openTorusBox a b

/-- Unfolding equation for `IsOpenTorusBox`. -/
lemma isOpenTorusBox_def {d : ℕ} (B : Set (UnitAddTorus (Fin d))) :
    IsOpenTorusBox B = ∃ a b : Fin d → ℝ, (∀ j, a j < b j) ∧ B = openTorusBox a b := by
  rfl

/-- Characterization of `IsOpenTorusBox`. -/
@[simp, grind =]
lemma isOpenTorusBox_iff {d : ℕ} {B : Set (UnitAddTorus (Fin d))} :
    IsOpenTorusBox B ↔ ∃ a b : Fin d → ℝ, (∀ j, a j < b j) ∧ B = openTorusBox a b := by
  exact Iff.rfl

/-- A subset $A \subseteq \mathbb{T}^d$ is a finite disjoint union of boxes if it is the union
of a finite pairwise disjoint collection of torus boxes. -/
def IsFiniteDisjointUnionOfBoxes {d : ℕ} (A : Set (UnitAddTorus (Fin d))) : Prop :=
  ∃ s : Finset (Set (UnitAddTorus (Fin d))),
    (∀ B ∈ s, IsTorusBox B) ∧ (s : Set (Set (UnitAddTorus (Fin d)))).PairwiseDisjoint id ∧
      A = ⋃ B ∈ s, B

/-- Unfolding equation for `IsFiniteDisjointUnionOfBoxes`. -/
lemma isFiniteDisjointUnionOfBoxes_def {d : ℕ} (A : Set (UnitAddTorus (Fin d))) :
    IsFiniteDisjointUnionOfBoxes A =
      ∃ s : Finset (Set (UnitAddTorus (Fin d))),
        (∀ B ∈ s, IsTorusBox B) ∧ (s : Set (Set (UnitAddTorus (Fin d)))).PairwiseDisjoint id ∧
          A = ⋃ B ∈ s, B := by
  rfl

/-- Characterization of `IsFiniteDisjointUnionOfBoxes`. -/
@[simp, grind =]
lemma isFiniteDisjointUnionOfBoxes_iff {d : ℕ} {A : Set (UnitAddTorus (Fin d))} :
    IsFiniteDisjointUnionOfBoxes A ↔
      ∃ s : Finset (Set (UnitAddTorus (Fin d))),
        (∀ B ∈ s, IsTorusBox B) ∧ (s : Set (Set (UnitAddTorus (Fin d)))).PairwiseDisjoint id ∧
          A = ⋃ B ∈ s, B := by
  exact Iff.rfl

/-- Every closed circle interval is a circle interval. -/
theorem isCircleInterval_closedCircleInterval (a b : ℝ) :
    IsCircleInterval (closedCircleInterval a b) :=
  ⟨Set.Icc a b, Set.ordConnected_Icc, rfl⟩

/-- Every open circle interval is a circle interval. -/
theorem isCircleInterval_openCircleInterval (a b : ℝ) :
    IsCircleInterval (openCircleInterval a b) :=
  ⟨Set.Ioo a b, Set.ordConnected_Ioo, rfl⟩

/-- Every closed torus box is a torus box. -/
theorem isTorusBox_closedTorusBox {d : ℕ} (a b : Fin d → ℝ) :
    IsTorusBox (closedTorusBox a b) :=
  ⟨fun j ↦ closedCircleInterval (a j) (b j),
    fun j ↦ isCircleInterval_closedCircleInterval (a j) (b j), rfl⟩

/-- Every open torus box is a torus box. -/
theorem isTorusBox_openTorusBox {d : ℕ} (a b : Fin d → ℝ) :
    IsTorusBox (openTorusBox a b) :=
  ⟨fun j ↦ openCircleInterval (a j) (b j),
    fun j ↦ isCircleInterval_openCircleInterval (a j) (b j), rfl⟩

/-- Every translate of a circle interval is a circle interval. -/
theorem isCircleInterval_translate {J : Set UnitAddCircle} (hJ : IsCircleInterval J)
    (t : UnitAddCircle) : IsCircleInterval ((t + ·) '' J) := by
  rcases hJ with ⟨I, hI, rfl⟩
  obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective t
  refine ⟨(r + ·) '' I, ?_, ?_⟩
  · rw [Set.ordConnected_iff]
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxy z ⟨hxz, hzy⟩
    refine ⟨z - r, hI.out hx hy ⟨by linarith, by linarith⟩, by ring⟩
  · ext u
    simp only [Set.mem_image, exists_exists_and_eq_and]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, (AddCircle.coe_add 1 r x).symm⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, AddCircle.coe_add 1 r x⟩

/-- Every translate of a torus box is a torus box. -/
theorem isTorusBox_translate {d : ℕ} {B : Set (UnitAddTorus (Fin d))} (hB : IsTorusBox B)
    (t : UnitAddTorus (Fin d)) : IsTorusBox ((t + ·) '' B) := by
  rcases hB with ⟨J, hJ, rfl⟩
  refine ⟨fun j ↦ (t j + ·) '' J j, fun j ↦ isCircleInterval_translate (hJ j) (t j), ?_⟩
  ext x
  simp only [Set.mem_image, Set.mem_pi, Set.mem_univ, true_implies]
  constructor
  · rintro ⟨y, hy, rfl⟩ j
    exact ⟨y j, hy j, rfl⟩
  · intro hx
    choose y hy hty using hx
    exact ⟨y, hy, funext hty⟩

/-- Every closed circle interval is compact. -/
theorem isCompact_closedCircleInterval (a b : ℝ) : IsCompact (closedCircleInterval a b) :=
  isCompact_Icc.image (AddCircle.continuous_mk' 1)

/-- Every closed circle interval is closed. -/
theorem isClosed_closedCircleInterval (a b : ℝ) : IsClosed (closedCircleInterval a b) :=
  (isCompact_closedCircleInterval a b).isClosed

/-- Every open circle interval is open. -/
theorem isOpen_openCircleInterval (a b : ℝ) : IsOpen (openCircleInterval a b) :=
  QuotientAddGroup.isOpenQuotientMap_mk.isOpenMap _ isOpen_Ioo

/-- Every closed torus box is compact. -/
theorem isCompact_closedTorusBox {d : ℕ} (a b : Fin d → ℝ) : IsCompact (closedTorusBox a b) :=
  isCompact_univ_pi fun j ↦ isCompact_closedCircleInterval (a j) (b j)

/-- Every closed torus box is closed. -/
theorem isClosed_closedTorusBox {d : ℕ} (a b : Fin d → ℝ) : IsClosed (closedTorusBox a b) :=
  (isCompact_closedTorusBox a b).isClosed

/-- Every open torus box is open. -/
theorem isOpen_openTorusBox {d : ℕ} (a b : Fin d → ℝ) : IsOpen (openTorusBox a b) :=
  isOpen_set_pi Set.finite_univ fun j _ ↦ isOpen_openCircleInterval (a j) (b j)

/-- An open torus box with $a_j < b_j$ in every coordinate is nonempty. -/
theorem nonempty_openTorusBox {d : ℕ} {a b : Fin d → ℝ} (hab : ∀ j, a j < b j) :
    (openTorusBox a b).Nonempty :=
  ⟨fun j ↦ (((a j + b j) / 2 : ℝ) : UnitAddCircle), fun j _ ↦
    ⟨(a j + b j) / 2, ⟨by linarith [hab j], by linarith [hab j]⟩, rfl⟩⟩

private lemma volume_singleton_unitAddCircle (x : UnitAddCircle) :
    volume ({x} : Set UnitAddCircle) = 0 := by
  have hsub : ({x} : Set UnitAddCircle) ⊆ Metric.closedBall x 0 := by
    intro y hy
    simp [Set.mem_singleton_iff.mp hy]
  have hzero : volume (Metric.closedBall x 0) = 0 := by
    rw [AddCircle.volume_closedBall]
    simp
  exact measure_mono_null hsub hzero

private lemma image_Icc_length_one_eq_univ (x₀ : ℝ) :
    ((↑) : ℝ → UnitAddCircle) '' Set.Icc x₀ (x₀ + 1) = Set.univ := by
  ext z
  simp only [Set.mem_image, Set.mem_Icc, Set.mem_univ, iff_true]
  obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective z
  obtain ⟨k, hk, -⟩ := existsUnique_add_zsmul_mem_Ioc (one_pos (α := ℝ)) r x₀
  refine ⟨r + k • (1 : ℝ), ⟨hk.1.le, hk.2⟩, ?_⟩
  simp

/-- The topological frontier of any circle interval has Haar measure $0$. -/
theorem volume_frontier_eq_zero_of_isCircleInterval {J : Set UnitAddCircle}
    (hJ : IsCircleInterval J) : volume (frontier J) = 0 := by
  rcases hJ with ⟨I, hI, rfl⟩
  by_cases hne : I.Nonempty
  · by_cases hbdd : BddBelow I ∧ BddAbove I
    · rcases hbdd with ⟨hbl, hbu⟩
      let a := sInf I
      let b := sSup I
      have hIoo : Set.Ioo a b ⊆ I := fun x ⟨hax, hxb⟩ ↦ by
        obtain ⟨u, huI, hux⟩ := exists_lt_of_csInf_lt hne hax
        obtain ⟨v, hvI, hxv⟩ := exists_lt_of_lt_csSup hne hxb
        exact hI.out huI hvI ⟨hux.le, hxv.le⟩
      have hIcc : I ⊆ Set.Icc a b := fun x hx ↦ ⟨csInf_le hbl hx, le_csSup hbu hx⟩
      have hopen : openCircleInterval a b ⊆ interior (((↑) : ℝ → UnitAddCircle) '' I) :=
        interior_maximal (Set.image_mono hIoo) (isOpen_openCircleInterval a b)
      have hclosed : closure (((↑) : ℝ → UnitAddCircle) '' I) ⊆ closedCircleInterval a b :=
        closure_minimal (Set.image_mono hIcc) (isClosed_closedCircleInterval a b)
      have hfront : frontier (((↑) : ℝ → UnitAddCircle) '' I) ⊆
          {((a : ℝ) : UnitAddCircle), ((b : ℝ) : UnitAddCircle)} := by
        rintro y ⟨hyc, hyi⟩
        obtain ⟨x, ⟨hax, hxb⟩, rfl⟩ := hclosed hyc
        rcases eq_or_lt_of_le hax with rfl | hax'
        · exact Or.inl rfl
        · rcases eq_or_lt_of_le hxb with rfl | hxb'
          · exact Or.inr rfl
          · exact False.elim (hyi (hopen ⟨x, ⟨hax', hxb'⟩, rfl⟩))
      refine measure_mono_null hfront ?_
      rw [Set.insert_eq, measure_union_null_iff]
      exact ⟨volume_singleton_unitAddCircle _, volume_singleton_unitAddCircle _⟩
    · have huniv : ((↑) : ℝ → UnitAddCircle) '' I = Set.univ := by
        rcases hne with ⟨x₀, hx₀⟩
        by_cases hbu : BddAbove I
        · have hbl : ¬ BddBelow I := fun h ↦ hbdd ⟨h, hbu⟩
          rw [not_bddBelow_iff] at hbl
          obtain ⟨y, hyI, hy⟩ := hbl (x₀ - 1)
          have hsub : Set.Icc (x₀ - 1) (x₀ - 1 + 1) ⊆ I := by
            intro z ⟨hz1, hz2⟩
            exact hI.out hyI hx₀ ⟨by linarith, by linarith⟩
          exact Set.eq_univ_of_subset (Set.image_mono hsub) (image_Icc_length_one_eq_univ (x₀ - 1))
        · rw [not_bddAbove_iff] at hbu
          obtain ⟨y, hyI, hy⟩ := hbu (x₀ + 1)
          have hsub : Set.Icc x₀ (x₀ + 1) ⊆ I := fun z ⟨hz1, hz2⟩ ↦
            hI.out hx₀ hyI ⟨hz1, by linarith⟩
          exact Set.eq_univ_of_subset (Set.image_mono hsub) (image_Icc_length_one_eq_univ x₀)
      rw [huniv, frontier_univ, measure_empty]
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Set.image_empty, frontier_empty, measure_empty]

/-- The topological frontier of any torus box has Haar measure $0$. -/
theorem volume_frontier_eq_zero_of_isTorusBox {d : ℕ} {B : Set (UnitAddTorus (Fin d))}
    (hB : IsTorusBox B) : volume (frontier B) = 0 := by
  rcases hB with ⟨J, hJ, rfl⟩
  have hsub : frontier (Set.univ.pi J) ⊆
      ⋃ j : Fin d, Set.univ.pi (Function.update (fun _ : Fin d ↦ Set.univ) j (frontier (J j))) := by
    intro x ⟨hxcl, hxint⟩
    rw [closure_pi_set] at hxcl
    rw [interior_pi_set Set.finite_univ] at hxint
    simp only [Set.mem_pi, Set.mem_univ, true_implies, not_forall] at hxcl hxint
    obtain ⟨j, hj⟩ := hxint
    refine Set.mem_iUnion.mpr ⟨j, ?_⟩
    intro i _
    by_cases hij : i = j
    · subst hij
      simpa using ⟨hxcl i, hj⟩
    · simp [hij]
  refine measure_mono_null hsub (measure_iUnion_null fun j ↦ ?_)
  rw [MeasureTheory.volume_pi_pi]
  refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
  simpa using volume_frontier_eq_zero_of_isCircleInterval (hJ j)

/-- The topological frontier of a finite disjoint union of torus boxes has Haar measure $0$. -/
theorem volume_frontier_eq_zero_of_isFiniteDisjointUnionOfBoxes {d : ℕ}
    {A : Set (UnitAddTorus (Fin d))} (hA : IsFiniteDisjointUnionOfBoxes A) :
    volume (frontier A) = 0 := by
  rcases hA with ⟨s, hs, _, rfl⟩
  have hsub : ∀ t : Finset (Set (UnitAddTorus (Fin d))),
      frontier (⋃ B ∈ t, B) ⊆ ⋃ B ∈ t, frontier B := by
    classical
    intro t
    induction t using Finset.induction_on with
    | empty => simp
    | insert B t hBt ih =>
      rw [Finset.set_biUnion_insert, Finset.set_biUnion_insert]
      have hfu : frontier (B ∪ ⋃ C ∈ t, C) ⊆ frontier B ∪ frontier (⋃ C ∈ t, C) :=
        (frontier_union_subset B (⋃ C ∈ t, C)).trans
          (Set.union_subset_union Set.inter_subset_left Set.inter_subset_right)
      exact hfu.trans (Set.union_subset_union_right _ ih)
  refine measure_mono_null (hsub s) ?_
  have hcoe : (⋃ B ∈ s, frontier B) = ⋃ B ∈ (s : Set (Set (UnitAddTorus (Fin d)))), frontier B :=
    rfl
  rw [hcoe, measure_biUnion_null_iff s.finite_toSet.countable]
  exact fun B hB ↦ volume_frontier_eq_zero_of_isTorusBox (hs B hB)

/-- The real-valued Haar measure of a closed circle interval $[a, b] \subseteq \mathbb{T}$ with
$a \le b$ and $b - a \le 1$ is $b - a$. -/
theorem volume_real_closedCircleInterval {a b : ℝ} (hab : a ≤ b) (h1 : b - a ≤ 1) :
    volume.real (closedCircleInterval a b) = b - a := by
  have hvol : volume (closedCircleInterval a b) = ENNReal.ofReal (b - a) := by
    rw [AddCircle.add_projection_respects_measure 1 a
      (isClosed_closedCircleInterval a b).measurableSet]
    have hlo : Set.Ioc a b ⊆
        QuotientAddGroup.mk ⁻¹' closedCircleInterval a b ∩ Set.Ioc a (a + 1) := by
      intro x ⟨hax, hxb⟩
      exact ⟨⟨x, ⟨hax.le, hxb⟩, rfl⟩, ⟨hax, by linarith⟩⟩
    have hhi : QuotientAddGroup.mk ⁻¹' closedCircleInterval a b ∩ Set.Ioc a (a + 1) ⊆
        Set.Ioc a b ∪ {a + 1} := by
      rintro x ⟨⟨y, ⟨hay, hyb⟩, hyx⟩, ⟨hax, hxa1⟩⟩
      obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp
        (QuotientAddGroup.eq_iff_sub_mem.mp hyx.symm)
      simp only [zsmul_eq_mul, mul_one] at hk
      have hk_gt : (-1 : ℝ) < (k : ℝ) := by linarith
      have hk_le : (k : ℝ) ≤ 1 := by linarith
      have hk_ge0 : (0 : ℤ) ≤ k := by
        have : (-1 : ℤ) < k := by exact_mod_cast hk_gt
        omega
      have hk_le1 : k ≤ 1 := by exact_mod_cast hk_le
      have hk_cases : k = 0 ∨ k = 1 := by omega
      rcases hk_cases with rfl | rfl
      · left
        simp only [Int.cast_zero] at hk
        exact ⟨hax, by linarith⟩
      · right
        simp only [Int.cast_one] at hk
        exact Set.mem_singleton_iff.mpr (by linarith)
    refine le_antisymm ?_ ?_
    · calc volume (QuotientAddGroup.mk ⁻¹' closedCircleInterval a b ∩ Set.Ioc a (a + 1))
          ≤ volume (Set.Ioc a b ∪ {a + 1}) := measure_mono hhi
        _ ≤ volume (Set.Ioc a b) + volume ({a + 1} : Set ℝ) := measure_union_le _ _
        _ = ENNReal.ofReal (b - a) := by simp [Real.volume_Ioc]
    · calc ENNReal.ofReal (b - a) = volume (Set.Ioc a b) := (Real.volume_Ioc).symm
        _ ≤ volume (QuotientAddGroup.mk ⁻¹' closedCircleInterval a b ∩ Set.Ioc a (a + 1)) :=
          measure_mono hlo
  rw [Measure.real_def, hvol, ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]

/-- The Haar measure of a closed circle interval $[a, b] \subseteq \mathbb{T}$ of length
$b - a \le 1$ is $\mathrm{ofReal}(b - a)$. -/
theorem volume_closedCircleInterval {a b : ℝ} (hab : a ≤ b) (h1 : b - a ≤ 1) :
    volume (closedCircleInterval a b) = ENNReal.ofReal (b - a) := by
  rw [← ENNReal.ofReal_toReal (measure_ne_top volume (closedCircleInterval a b)),
    ← Measure.real_def, volume_real_closedCircleInterval hab h1]

/-- The Haar measure of a closed torus box $\prod_{j} [a_j, b_j]$ with $0 \le b_j - a_j \le 1$
in every coordinate is $\prod_j \mathrm{ofReal}(b_j - a_j)$. -/
theorem volume_closedTorusBox {d : ℕ} {a b : Fin d → ℝ}
    (hab : ∀ j, a j ≤ b j) (h1 : ∀ j, b j - a j ≤ 1) :
    volume (closedTorusBox a b) = ∏ j : Fin d, ENNReal.ofReal (b j - a j) := by
  rw [closedTorusBox_def, MeasureTheory.volume_pi_pi]
  exact Finset.prod_congr rfl fun j _ ↦ volume_closedCircleInterval (hab j) (h1 j)

/-- The real-valued Haar measure of a closed torus box $\prod_{j} [a_j, b_j]$ with
$0 \le b_j - a_j \le 1$ in every coordinate is $\prod_j (b_j - a_j)$. -/
theorem volume_real_closedTorusBox {d : ℕ} {a b : Fin d → ℝ}
    (hab : ∀ j, a j ≤ b j) (h1 : ∀ j, b j - a j ≤ 1) :
    volume.real (closedTorusBox a b) = ∏ j : Fin d, (b j - a j) := by
  rw [Measure.real_def, volume_closedTorusBox hab h1, ENNReal.toReal_prod]
  exact Finset.prod_congr rfl fun j _ ↦ ENNReal.toReal_ofReal (sub_nonneg.mpr (hab j))

end CircleIntervalsAndTorusBoxes

end Papers.arxiv_2108_01642
