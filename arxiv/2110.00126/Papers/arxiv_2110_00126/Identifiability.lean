module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antoine Legat, Julien M. Hendrickx,
   "Path-Based Conditions for Local Network Identifiability -- Full Version", arXiv:2110.00126,
   https://arxiv.org/abs/2110.00126. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Papers.arxiv_2110_00126.Network

import PaperLib.AlgebraicGeometry.Variety.ComplexZeroSet
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Generic Global and Local Network Identifiability

Formalization of Section 2 (Definitions 1 and 2, Equations `(2)`–`(3)`, genericity via Lebesgue
measure-zero / empty-interior complements, and concrete `Fin 2` witnesses) of Antoine Legat and
Julien M. Hendrickx, *Path-Based Conditions for Local Network Identifiability -- Full Version*
(`arXiv:2110.00126v1`, 2021-09-30).

## Main declarations

- **Genericity & identifiability**: `Papers.arxiv_2110_00126.AlmostAllOn`,
  `Papers.arxiv_2110_00126.almostAllOn_of_mvPolynomial_ne_zero`,
  `Papers.arxiv_2110_00126.AlmostAllOn.exists`, `Papers.arxiv_2110_00126.AlmostAllOn.and`,
  `Papers.arxiv_2110_00126.AlmostAllOn.mono`,
  `Papers.arxiv_2110_00126.AlmostAllOn.not_forall_not`,
  `Papers.arxiv_2110_00126.IsGenericProperty`, `Papers.arxiv_2110_00126.IsEdgeIdentifiableAt`,
  `Papers.arxiv_2110_00126.IsIdentifiableAt`,
  `Papers.arxiv_2110_00126.isIdentifiableAt_iff_forall_edge`,
  `Papers.arxiv_2110_00126.IsGenericallyIdentifiable`,
  `Papers.arxiv_2110_00126.IsEdgeLocallyIdentifiableAt`,
  `Papers.arxiv_2110_00126.isEdgeLocallyIdentifiableAt_iff_wellPosed_conclusion`,
  `Papers.arxiv_2110_00126.IsLocallyIdentifiableAt`,
  `Papers.arxiv_2110_00126.isLocallyIdentifiableAt_iff_forall_edge`,
  `Papers.arxiv_2110_00126.IsGenericallyLocallyIdentifiable`,
  `Papers.arxiv_2110_00126.IsIdentifiableAt.isLocallyIdentifiableAt`,
  `Papers.arxiv_2110_00126.IsGenericallyIdentifiable.isGenericallyLocallyIdentifiable`.
- **Concrete `Fin 2` witnesses**: `Papers.arxiv_2110_00126.fin2SingleEdgeNetwork`,
  `Papers.arxiv_2110_00126.fin2SingleEdgeNetwork_isIdentifiableAt`,
  `Papers.arxiv_2110_00126.fin2SingleEdgeNetwork_isLocallyIdentifiableAt`,
  `Papers.arxiv_2110_00126.fin2UnreachableEdgeNetwork`,
  `Papers.arxiv_2110_00126.fin2UnreachableEdgeNetwork_not_isLocallyIdentifiableAt`,
  `Papers.arxiv_2110_00126.fin2UnreachableEdgeNetwork_not_isIdentifiableAt`.

## Source correspondence

- `2-local-identif.tex`: Definition 1 (Eq. `(2)`): `IsEdgeIdentifiableAt`, `IsIdentifiableAt`.
  Definition 2 (Eq. `(3)`): `IsEdgeLocallyIdentifiableAt`, `IsLocallyIdentifiableAt`,
  `IsIdentifiableAt.isLocallyIdentifiableAt`. Genericity: `AlmostAllOn`, `IsGenericProperty`,
  `IsGenericallyIdentifiable`, `IsGenericallyLocallyIdentifiable`,
  `IsGenericallyIdentifiable.isGenericallyLocallyIdentifiable`.

## Implementation notes

None.
-/

public section

namespace Papers.arxiv_2110_00126

open Complex MeasureTheory Matrix

/-! ### 3. Genericity, identifiability (Definition 1), and local identifiability (Definition 2) -/

section Genericity

variable {ι : Type*} [Fintype ι]

private lemma volume_univ_complex_pi_ne_zero :
    (MeasureTheory.volume : MeasureTheory.Measure (ι → ℂ)) Set.univ ≠ 0 := by
  by_cases hι : IsEmpty ι
  · change Measure.pi (fun _ : ι ↦ (volume : Measure ℂ)) Set.univ ≠ 0
    rw [Measure.pi_empty_univ]; exact one_ne_zero
  · rw [not_isEmpty_iff] at hι
    intro hzero
    have hball : (MeasureTheory.volume : MeasureTheory.Measure (ι → ℂ))
        (Metric.ball (0 : ι → ℂ) 1) = 0 := measure_mono_null (Set.subset_univ _) hzero
    rw [MeasureTheory.volume_pi_ball (0 : ι → ℂ) zero_lt_one, Finset.prod_eq_zero_iff] at hball
    obtain ⟨i, -, hi⟩ := hball
    exact (Metric.measure_ball_pos volume (0 : ℂ) zero_lt_one).ne' hi

private lemma interior_eq_empty_of_volume_eq_zero {S : Set (ι → ℂ)}
    (hS : (MeasureTheory.volume : MeasureTheory.Measure (ι → ℂ)) S = 0) : interior S = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]; intro x hx
  by_cases hι : IsEmpty ι
  · exact volume_univ_complex_pi_ne_zero (measure_mono_null
      (fun y _ ↦ Subsingleton.elim y x ▸ interior_subset hx) hS)
  · rw [not_isEmpty_iff] at hι
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
    have hzero : (MeasureTheory.volume : MeasureTheory.Measure (ι → ℂ)) (Metric.ball x r) = 0 :=
      measure_mono_null (hball.trans interior_subset) hS
    rw [MeasureTheory.volume_pi_ball x hr, Finset.prod_eq_zero_iff] at hzero
    obtain ⟨i, -, hi⟩ := hzero
    exact (Metric.measure_ball_pos volume (x i) hr).ne' hi

/-- Predicate `P` holds for almost all `x : ι → ℂ` if its failure set has Lebesgue measure zero
and empty interior. -/
@[expose] def AlmostAllOn (P : (ι → ℂ) → Prop) : Prop :=
  (MeasureTheory.volume : MeasureTheory.Measure (ι → ℂ)) {x | ¬ P x} = 0 ∧
    interior {x | ¬ P x} = ∅

lemma almostAllOn_def (P : (ι → ℂ) → Prop) :
    AlmostAllOn P ↔ (MeasureTheory.volume : MeasureTheory.Measure (ι → ℂ)) {x | ¬ P x} = 0 ∧
      interior {x | ¬ P x} = ∅ := Iff.rfl

/-- A Lebesgue measure-zero failure set in `ι → ℂ` implies `AlmostAllOn P`. -/
theorem almostAllOn_of_volume_eq_zero {P : (ι → ℂ) → Prop}
    (h : (MeasureTheory.volume : MeasureTheory.Measure (ι → ℂ)) {x | ¬ P x} = 0) :
    AlmostAllOn P := ⟨h, interior_eq_empty_of_volume_eq_zero h⟩

/-- `AlmostAllOn P` implies `P` holds almost everywhere with respect to `volume`. -/
theorem AlmostAllOn.ae {P : (ι → ℂ) → Prop} (h : AlmostAllOn P) :
    ∀ᵐ x ∂(MeasureTheory.volume : MeasureTheory.Measure (ι → ℂ)), P x := ae_iff.mpr h.1

/-- `AlmostAllOn P` implies `{x | P x}` is dense in `ι → ℂ`. -/
theorem AlmostAllOn.dense {P : (ι → ℂ) → Prop} (h : AlmostAllOn P) : Dense {x | P x} := by
  rw [dense_iff_closure_eq]
  have hcompl : ({x : ι → ℂ | P x})ᶜ = {x | ¬ P x} := rfl
  rw [← Set.compl_empty, ← h.2, ← hcompl, interior_compl, compl_compl]

/-- If `AlmostAllOn P`, then there exists at least one parameter vector satisfying `P`. -/
theorem AlmostAllOn.exists {P : (ι → ℂ) → Prop} (h : AlmostAllOn P) : ∃ x, P x := by
  by_contra! hnot
  have huniv : {x : ι → ℂ | ¬ P x} = Set.univ := by ext x; simp [hnot x]
  exact volume_univ_complex_pi_ne_zero (by simpa [huniv] using h.1)

/-- `AlmostAllOn` is closed under finite conjunction. -/
theorem AlmostAllOn.and {P Q : (ι → ℂ) → Prop} (hP : AlmostAllOn P) (hQ : AlmostAllOn Q) :
    AlmostAllOn fun x ↦ P x ∧ Q x := by
  have hsub : {x | ¬ (P x ∧ Q x)} = {x | ¬ P x} ∪ {x | ¬ Q x} := by
    ext x; simp only [Set.mem_union, Set.mem_ofPred_eq]; tauto
  exact almostAllOn_of_volume_eq_zero (by rw [hsub]; exact measure_union_null hP.1 hQ.1)

/-- `AlmostAllOn` is monotone under pointwise implication. -/
theorem AlmostAllOn.mono {P Q : (ι → ℂ) → Prop} (hP : AlmostAllOn P) (hPQ : ∀ x, P x → Q x) :
    AlmostAllOn Q := by
  have hsub : {x | ¬ Q x} ⊆ {x | ¬ P x} := fun _ hnx hx ↦ hnx (hPQ _ hx)
  exact ⟨measure_mono_null hsub hP.1,
    Set.eq_empty_of_subset_empty ((interior_mono hsub).trans_eq hP.2)⟩

/-- Any property holding outside the zero locus of a nonzero complex multivariate polynomial
holds for almost all `x : ι → ℂ`. -/
theorem almostAllOn_of_mvPolynomial_ne_zero {P : (ι → ℂ) → Prop}
    (Q : MvPolynomial ι ℂ) (hQ : Q ≠ 0)
    (himp : ∀ x : ι → ℂ, MvPolynomial.eval x Q ≠ 0 → P x) :
    AlmostAllOn P := by
  refine (almostAllOn_of_volume_eq_zero ?_).mono himp
  simpa using MvPolynomial.volume_setOf_eval_complex_eq_zero hQ

/-- If `AlmostAllOn P`, it cannot be that `P` fails for all parameter vectors. -/
theorem AlmostAllOn.not_forall_not {P : (ι → ℂ) → Prop} (h : AlmostAllOn P) : ¬ ∀ x, ¬ P x :=
  fun hnot ↦ let ⟨x, hx⟩ := h.exists; hnot x hx

@[simp] theorem almostAllOn_true : AlmostAllOn fun _ : ι → ℂ ↦ True := by simp [AlmostAllOn]

@[simp] theorem not_almostAllOn_false : ¬ AlmostAllOn fun _ : ι → ℂ ↦ False :=
  fun h ↦ let ⟨_, hx⟩ := h.exists; hx

/-- A property `P` on `ι → ℂ` is generic if it holds either for almost all `x` or for no `x`. -/
@[expose] def IsGenericProperty (P : (ι → ℂ) → Prop) : Prop := AlmostAllOn P ∨ ∀ x, ¬ P x

lemma isGenericProperty_def (P : (ι → ℂ) → Prop) :
    IsGenericProperty P ↔ AlmostAllOn P ∨ ∀ x, ¬ P x := Iff.rfl

/-- For a generic property, holding at a single point implies holding almost everywhere. -/
theorem IsGenericProperty.almostAllOn_of_exists {P : (ι → ℂ) → Prop}
    (hgen : IsGenericProperty P) (hex : ∃ x, P x) : AlmostAllOn P :=
  hgen.resolve_right fun hnot ↦ let ⟨x, hx⟩ := hex; hnot x hx

theorem IsGenericProperty.almostAllOn_iff_exists {P : (ι → ℂ) → Prop}
    (hgen : IsGenericProperty P) : AlmostAllOn P ↔ ∃ x, P x :=
  ⟨AlmostAllOn.exists, hgen.almostAllOn_of_exists⟩

end Genericity

section GlobalIdentifiability

variable {V B C : Type*} [Fintype V] [DecidableEq V]

/-- Edge `α` is globally identifiable at `G` if `G` is a well-posed network matrix and every
well-posed `Gtilde` with the same zero/known entries and closed-loop matrix agrees on `α`. -/
def IsEdgeIdentifiableAt (N : NetworkTopology V B C) (G : Matrix V V ℂ)
    (α : UnknownEdge N) : Prop :=
  IsWellPosed G ∧ IsSupportedOn N.totalDigraph G ∧
    ∀ Gtilde, IsWellPosed Gtilde → HasSameKnownAndZero N G Gtilde →
      closedLoopMatrix N Gtilde = closedLoopMatrix N G → Gtilde α.1.2 α.1.1 = G α.1.2 α.1.1

lemma isEdgeIdentifiableAt_def (N : NetworkTopology V B C) (G : Matrix V V ℂ)
    (α : UnknownEdge N) :
    IsEdgeIdentifiableAt N G α ↔
      IsWellPosed G ∧ IsSupportedOn N.totalDigraph G ∧
        ∀ Gtilde, IsWellPosed Gtilde → HasSameKnownAndZero N G Gtilde →
          closedLoopMatrix N Gtilde = closedLoopMatrix N G →
            Gtilde α.1.2 α.1.1 = G α.1.2 α.1.1 := by rfl

/-- Network matrix `G` is globally identifiable at `G` if `G` is a well-posed network matrix
uniquely determined among well-posed matrices with same zero/known entries by `C T(G) B`. -/
def IsIdentifiableAt (N : NetworkTopology V B C) (G : Matrix V V ℂ) : Prop :=
  IsWellPosed G ∧ IsSupportedOn N.totalDigraph G ∧
    ∀ Gtilde, IsWellPosed Gtilde → HasSameKnownAndZero N G Gtilde →
      closedLoopMatrix N Gtilde = closedLoopMatrix N G → Gtilde = G

lemma isIdentifiableAt_def (N : NetworkTopology V B C) (G : Matrix V V ℂ) :
    IsIdentifiableAt N G ↔
      IsWellPosed G ∧ IsSupportedOn N.totalDigraph G ∧
        ∀ Gtilde, IsWellPosed Gtilde → HasSameKnownAndZero N G Gtilde →
          closedLoopMatrix N Gtilde = closedLoopMatrix N G → Gtilde = G := by rfl

/-- `IsIdentifiableAt N G` implies `IsWellPosed G`. -/
theorem IsIdentifiableAt.isWellPosed {N : NetworkTopology V B C} {G : Matrix V V ℂ}
    (h : IsIdentifiableAt N G) : IsWellPosed G := h.1

/-- `IsIdentifiableAt N G` implies `IsSupportedOn N.totalDigraph G`. -/
theorem IsIdentifiableAt.isSupportedOn {N : NetworkTopology V B C} {G : Matrix V V ℂ}
    (h : IsIdentifiableAt N G) : IsSupportedOn N.totalDigraph G := h.2.1

/-- `IsIdentifiableAt N G` implies `IsEdgeIdentifiableAt N G α` for every unknown edge `α`. -/
theorem IsIdentifiableAt.isEdgeIdentifiableAt {N : NetworkTopology V B C} {G : Matrix V V ℂ}
    (h : IsIdentifiableAt N G) (α : UnknownEdge N) : IsEdgeIdentifiableAt N G α :=
  ⟨h.1, h.2.1, fun Gtilde hGt hsame hcl ↦ congrFun (congrFun (h.2.2 Gtilde hGt hsame hcl) _) _⟩

/-- Characterization of `IsIdentifiableAt N G` via equality on every unknown edge entry. -/
theorem isIdentifiableAt_iff_unknown_eq (N : NetworkTopology V B C) (G : Matrix V V ℂ) :
    IsIdentifiableAt N G ↔
      IsWellPosed G ∧ IsSupportedOn N.totalDigraph G ∧
        ∀ Gtilde, IsWellPosed Gtilde → HasSameKnownAndZero N G Gtilde →
          closedLoopMatrix N Gtilde = closedLoopMatrix N G →
            ∀ α : UnknownEdge N, Gtilde α.1.2 α.1.1 = G α.1.2 α.1.1 := by
  refine ⟨fun h ↦ ⟨h.1, h.2.1, fun Gtilde hGt hsame hcl α ↦
      (h.isEdgeIdentifiableAt α).2.2 Gtilde hGt hsame hcl⟩, fun h ↦ ⟨h.1, h.2.1, ?_⟩⟩
  intro Gtilde hGt hsame hcl; ext i j; by_cases hadj : N.unknownEdges.Adj j i
  · exact h.2.2 Gtilde hGt hsame hcl ⟨(j, i), hadj⟩
  · exact hsame.eq_of_not_unknownAdj hadj

/-- For well-posed `G` supported on `N.totalDigraph`, `IsIdentifiableAt N G` holds iff every
unknown edge is identifiable at `G`. -/
theorem isIdentifiableAt_iff_forall_edge {N : NetworkTopology V B C} {G : Matrix V V ℂ}
    (hG : IsWellPosed G) (hsupp : IsSupportedOn N.totalDigraph G) :
    IsIdentifiableAt N G ↔ ∀ α : UnknownEdge N, IsEdgeIdentifiableAt N G α := by
  refine ⟨IsIdentifiableAt.isEdgeIdentifiableAt, fun h ↦ ?_⟩
  rw [isIdentifiableAt_iff_unknown_eq]
  exact ⟨hG, hsupp, fun Gtilde hGt hsame hcl α ↦ (h α).2.2 Gtilde hGt hsame hcl⟩

theorem isIdentifiableAt_iff_forall_edge_of_nonempty {N : NetworkTopology V B C}
    [hne : Nonempty (UnknownEdge N)] (G : Matrix V V ℂ) :
    IsIdentifiableAt N G ↔ ∀ α : UnknownEdge N, IsEdgeIdentifiableAt N G α := by
  refine ⟨IsIdentifiableAt.isEdgeIdentifiableAt, fun h ↦ ?_⟩
  obtain ⟨α₀⟩ := hne; exact (isIdentifiableAt_iff_forall_edge (h α₀).1 (h α₀).2.1).mpr h

theorem isIdentifiableAt_networkMatrix_iff (N : NetworkTopology V B C)
    (g0 : KnownEdge N → ℂ) (x : UnknownEdge N → ℂ) :
    IsIdentifiableAt N (N.networkMatrix g0 x) ↔
      IsWellPosed (N.networkMatrix g0 x) ∧
        ∀ δ : UnknownEdge N → ℂ, IsWellPosed (N.networkMatrix g0 δ) →
          closedLoopMatrix N (N.networkMatrix g0 δ) =
            closedLoopMatrix N (N.networkMatrix g0 x) → δ = x := by
  constructor
  · intro h; refine ⟨h.1, fun δ hδ hcl ↦ (networkMatrix_eq_iff N g0 δ x).mp ?_⟩
    exact h.2.2 (N.networkMatrix g0 δ) hδ (networkMatrix_hasSameKnownAndZero N g0 x δ) hcl
  · intro h; refine ⟨h.1, networkMatrix_isSupportedOn N g0 x, fun Gtilde hGt hsame hcl ↦ ?_⟩
    obtain ⟨δ, rfl⟩ := (hasSameKnownAndZero_networkMatrix_iff N g0 x Gtilde).mp hsame
    rw [h.2 δ hGt hcl]

/-- Topology `N` with known weights `g0` is generically identifiable if `N.networkMatrix g0 x` is
identifiable for almost all `x : UnknownEdge N → ℂ`. -/
def IsGenericallyIdentifiable (N : NetworkTopology V B C) (g0 : KnownEdge N → ℂ) : Prop := by
  classical
  exact AlmostAllOn fun (x : UnknownEdge N → ℂ) ↦ IsIdentifiableAt N (N.networkMatrix g0 x)

theorem isGenericallyIdentifiable_iff (N : NetworkTopology V B C)
    [Fintype (UnknownEdge N)] (g0 : KnownEdge N → ℂ) :
    IsGenericallyIdentifiable N g0 ↔
      AlmostAllOn fun (x : UnknownEdge N → ℂ) ↦ IsIdentifiableAt N (N.networkMatrix g0 x) := by
  dsimp only [IsGenericallyIdentifiable]
  exact iff_of_eq (congrArg
    (fun inst ↦ @AlmostAllOn (UnknownEdge N) inst
      fun x ↦ IsIdentifiableAt N (N.networkMatrix g0 x))
    (Subsingleton.elim _ _))

theorem isGenericallyIdentifiable_iff_forall_edge (N : NetworkTopology V B C)
    [Fintype (UnknownEdge N)] [Nonempty (UnknownEdge N)] (g0 : KnownEdge N → ℂ) :
    IsGenericallyIdentifiable N g0 ↔
      ∀ α : UnknownEdge N,
        AlmostAllOn fun (x : UnknownEdge N → ℂ) ↦
          IsEdgeIdentifiableAt N (N.networkMatrix g0 x) α := by
  rw [isGenericallyIdentifiable_iff]
  refine ⟨fun h α ↦ h.mono fun _ hx ↦ hx.isEdgeIdentifiableAt α, fun h ↦ ?_⟩
  classical
  have hfin : ∀ s : Finset (UnknownEdge N), AlmostAllOn fun (x : UnknownEdge N → ℂ) ↦
      ∀ α ∈ s, IsEdgeIdentifiableAt N (N.networkMatrix g0 x) α := by
    intro s; induction s using Finset.induction with
    | empty => simp [almostAllOn_true]
    | @insert a s _ ih =>
        refine ((h a).and ih).mono fun x hx α hα ↦ ?_
        rcases Finset.mem_insert.mp hα with rfl | hmem <;> [exact hx.1; exact hx.2 α hmem]
  exact (hfin Finset.univ).mono fun x hx ↦
    (isIdentifiableAt_iff_forall_edge_of_nonempty (N.networkMatrix g0 x)).mpr
      (fun α ↦ hx α (Finset.mem_univ α))

end GlobalIdentifiability

section LocalIdentifiability

open scoped Matrix.Norms.Frobenius

variable {V B C : Type*} [Fintype V] [DecidableEq V]

private lemma frobenius_norm_lt_of_forall_entry_lt {A : Matrix V V ℂ} {ε : ℝ} (hε : 0 < ε)
    (hA : ∀ i j, ‖A i j‖ < ε / (Fintype.card V + 1)) : ‖A‖ < ε := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]; refine (Real.sqrt_lt' hε).2 ?_
  have hc : (0 : ℝ) < Fintype.card V + 1 := by positivity
  have hbound : ∑ i : V, ∑ j : V, ‖A i j‖ ^ (2 : ℝ) ≤
      ((Fintype.card V : ℝ) ^ 2) * (ε / (Fintype.card V + 1)) ^ 2 := by
    calc ∑ i : V, ∑ j : V, ‖A i j‖ ^ (2 : ℝ)
        ≤ ∑ _i : V, ∑ _j : V, (ε / (Fintype.card V + 1)) ^ 2 := by
            refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
            rw [Real.rpow_two]
            exact sq_le_sq' (by linarith [norm_nonneg (A i j), div_pos hε hc]) (hA i j).le
      _ = ((Fintype.card V : ℝ) ^ 2) * (ε / (Fintype.card V + 1)) ^ 2 := by
            simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  refine hbound.trans_lt ?_
  have hn : (Fintype.card V : ℝ) ^ 2 < (Fintype.card V + 1 : ℝ) ^ 2 := by gcongr; linarith
  calc ((Fintype.card V : ℝ) ^ 2) * (ε / (Fintype.card V + 1)) ^ 2
      = ((Fintype.card V : ℝ) ^ 2 / (Fintype.card V + 1 : ℝ) ^ 2) * ε ^ 2 := by rw [div_pow]; ring
    _ < 1 * ε ^ 2 := by gcongr; exact (div_lt_one (by positivity)).2 hn
    _ = ε ^ 2 := one_mul _

omit [Fintype V] [DecidableEq V] in
private lemma eventually_nhds_matrix_iff_forall_entry_lt [Finite V] {G : Matrix V V ℂ}
    {P : Matrix V V ℂ → Prop} :
    (∀ᶠ Gtilde in nhds G, P Gtilde) ↔
      ∃ ε > 0, ∀ Gtilde, (∀ i j, ‖Gtilde i j - G i j‖ < ε) → P Gtilde := by
  cases nonempty_fintype V; let G₀ : V → V → ℂ := G
  have h_iff : ({Gtilde : V → V → ℂ | P Gtilde} ∈ @nhds (V → V → ℂ) Pi.topologicalSpace G₀) ↔
      ∃ ε > 0, ∀ Gtilde : V → V → ℂ, (∀ i j, ‖Gtilde i j - G₀ i j‖ < ε) → P Gtilde := by
    constructor
    · intro h; have hG₀ : P G₀ := mem_of_mem_nhds h
      rw [nhds_pi, Filter.mem_pi'] at h; rcases h with ⟨I, t, ht, hsub⟩
      have hball : ∀ i : V, ∃ r : V → ℝ, (∀ j, 0 < r j) ∧
          ∀ row : V → ℂ, (∀ j, ‖row j - G₀ i j‖ < r j) → row ∈ t i := by
        intro i; have hti := ht i; rw [nhds_pi, Filter.mem_pi'] at hti
        rcases hti with ⟨J, u, hu, husub⟩
        choose r hr hru using fun j ↦ Metric.mem_nhds_iff.mp (hu j)
        exact ⟨r, hr, fun row hrow ↦ husub fun j _ ↦ hru j
          (by simpa [Metric.mem_ball, dist_eq_norm] using hrow j)⟩
      choose r hr hru using hball
      by_cases hne : (Finset.univ : Finset (V × V)).Nonempty
      · refine ⟨Finset.univ.inf' hne fun p : V × V ↦ r p.1 p.2,
          (Finset.lt_inf'_iff hne).2 fun p _ ↦ hr p.1 p.2,
          fun Gtilde hlt ↦ hsub fun i _ ↦ hru i (Gtilde i) fun j ↦ lt_of_lt_of_le (hlt i j)
            (Finset.inf'_le (fun p : V × V ↦ r p.1 p.2) (Finset.mem_univ (i, j)))⟩
      · rw [Finset.not_nonempty_iff_eq_empty, Finset.univ_eq_empty_iff] at hne
        have hV : IsEmpty V := ⟨fun v ↦ hne.false (v, v)⟩
        exact ⟨1, zero_lt_one, fun Gtilde _ ↦ Subsingleton.elim Gtilde G₀ ▸ hG₀⟩
    · rintro ⟨ε, hε, hP⟩; rw [nhds_pi, Filter.mem_pi']
      refine ⟨Finset.univ, fun i ↦ {row : V → ℂ | ∀ j, ‖row j - G₀ i j‖ < ε}, fun i ↦ ?_,
        fun Gtilde hmem ↦ hP Gtilde fun i j ↦ hmem i (Finset.mem_univ i) j⟩
      rw [nhds_pi, Filter.mem_pi']
      exact ⟨Finset.univ, fun j ↦ Metric.ball (G₀ i j) ε,
        fun j ↦ Metric.ball_mem_nhds (G₀ i j) hε,
        fun row hrow j ↦ by simpa [Metric.mem_ball, dist_eq_norm] using hrow j (Finset.mem_univ j)⟩
  exact h_iff

private lemma IsWellPosed.exists_entry_lt_isWellPosed {G : Matrix V V ℂ} (hG : IsWellPosed G) :
    ∃ δ > 0, ∀ Gtilde, (∀ i j, ‖Gtilde i j - G i j‖ < δ) → IsWellPosed Gtilde :=
  eventually_nhds_matrix_iff_forall_entry_lt.mp hG.eventually_isWellPosed

private lemma IsWellPosed.exists_frobenius_lt_isWellPosed {G : Matrix V V ℂ} (hG : IsWellPosed G) :
    ∃ δ > 0, ∀ Gtilde, ‖Gtilde - G‖ < δ → IsWellPosed Gtilde := by
  obtain ⟨δ, hδ, hball⟩ := hG.exists_entry_lt_isWellPosed
  exact ⟨δ, hδ, fun Gtilde hnorm ↦ hball Gtilde fun i j ↦
    (Matrix.norm_apply_le_frobenius_norm (Gtilde - G) i j).trans_lt hnorm⟩

/-- Edge `α` is locally identifiable at `G` if `G` is a well-posed network matrix and locally
uniquely determined on `α` among well-posed matrices sharing its zero/known entries and
closed-loop transfer matrix. -/
def IsEdgeLocallyIdentifiableAt (N : NetworkTopology V B C) (G : Matrix V V ℂ)
    (α : UnknownEdge N) : Prop :=
  IsWellPosed G ∧ IsSupportedOn N.totalDigraph G ∧
    ∃ ε > 0, ∀ Gtilde, IsWellPosed Gtilde → HasSameKnownAndZero N G Gtilde → ‖Gtilde - G‖ < ε →
      closedLoopMatrix N Gtilde = closedLoopMatrix N G → Gtilde α.1.2 α.1.1 = G α.1.2 α.1.1

lemma isEdgeLocallyIdentifiableAt_def (N : NetworkTopology V B C) (G : Matrix V V ℂ)
    (α : UnknownEdge N) :
    IsEdgeLocallyIdentifiableAt N G α ↔
      IsWellPosed G ∧ IsSupportedOn N.totalDigraph G ∧
        ∃ ε > 0, ∀ Gtilde, IsWellPosed Gtilde → HasSameKnownAndZero N G Gtilde →
          ‖Gtilde - G‖ < ε → closedLoopMatrix N Gtilde = closedLoopMatrix N G →
            Gtilde α.1.2 α.1.1 = G α.1.2 α.1.1 := by rfl

/-- Equivalence placing `IsWellPosed Gtilde` in the conclusion of `IsEdgeLocallyIdentifiableAt`. -/
theorem isEdgeLocallyIdentifiableAt_iff_wellPosed_conclusion (N : NetworkTopology V B C)
    (G : Matrix V V ℂ) (α : UnknownEdge N) :
    IsEdgeLocallyIdentifiableAt N G α ↔
      IsWellPosed G ∧ IsSupportedOn N.totalDigraph G ∧
        ∃ ε > 0, ∀ Gtilde, HasSameKnownAndZero N G Gtilde → ‖Gtilde - G‖ < ε →
          IsWellPosed Gtilde ∧
            (closedLoopMatrix N Gtilde = closedLoopMatrix N G →
              Gtilde α.1.2 α.1.1 = G α.1.2 α.1.1) := by
  constructor
  · rintro ⟨hG, hsupp, ε, hε, hloc⟩
    obtain ⟨δ, hδ, hball⟩ := hG.exists_frobenius_lt_isWellPosed
    refine ⟨hG, hsupp, min ε δ, lt_min hε hδ, fun Gtilde hsame hnorm ↦ ?_⟩
    have hGt_wp : IsWellPosed Gtilde := hball Gtilde (lt_of_lt_of_le hnorm (min_le_right _ _))
    exact ⟨hGt_wp, hloc Gtilde hGt_wp hsame (lt_of_lt_of_le hnorm (min_le_left _ _))⟩
  · rintro ⟨hG, hsupp, ε, hε, hloc⟩
    exact ⟨hG, hsupp, ε, hε, fun Gtilde _ hsame hnorm hcl ↦ (hloc Gtilde hsame hnorm).2 hcl⟩

theorem isEdgeLocallyIdentifiableAt_iff_forall_entry_lt (N : NetworkTopology V B C)
    (G : Matrix V V ℂ) (α : UnknownEdge N) :
    IsEdgeLocallyIdentifiableAt N G α ↔
      IsWellPosed G ∧ IsSupportedOn N.totalDigraph G ∧
        ∃ ε > 0, ∀ Gtilde, IsWellPosed Gtilde → HasSameKnownAndZero N G Gtilde →
          (∀ i j, ‖Gtilde i j - G i j‖ < ε) →
            closedLoopMatrix N Gtilde = closedLoopMatrix N G →
              Gtilde α.1.2 α.1.1 = G α.1.2 α.1.1 := by
  constructor
  · rintro ⟨hG, hsupp, ε, hε, hloc⟩
    refine ⟨hG, hsupp, ε / (Fintype.card V + 1), div_pos hε (by positivity),
      fun Gtilde hGt hsame hent ↦
        hloc Gtilde hGt hsame (frobenius_norm_lt_of_forall_entry_lt hε hent)⟩
  · rintro ⟨hG, hsupp, ε, hε, hloc⟩
    exact ⟨hG, hsupp, ε, hε, fun Gtilde hGt hsame hnorm ↦ hloc Gtilde hGt hsame fun i j ↦
      (Matrix.norm_apply_le_frobenius_norm (Gtilde - G) i j).trans_lt hnorm⟩

theorem isEdgeLocallyIdentifiableAt_iff_nhds (N : NetworkTopology V B C)
    (G : Matrix V V ℂ) (α : UnknownEdge N) :
    IsEdgeLocallyIdentifiableAt N G α ↔
      IsWellPosed G ∧ IsSupportedOn N.totalDigraph G ∧
        ∀ᶠ Gtilde in nhds G, HasSameKnownAndZero N G Gtilde →
          IsWellPosed Gtilde ∧
            (closedLoopMatrix N Gtilde = closedLoopMatrix N G →
              Gtilde α.1.2 α.1.1 = G α.1.2 α.1.1) := by
  rw [isEdgeLocallyIdentifiableAt_iff_forall_entry_lt]
  constructor
  · rintro ⟨hG, hsupp, ε, hε, hloc⟩
    obtain ⟨δ, hδ, hball⟩ := hG.exists_entry_lt_isWellPosed
    refine ⟨hG, hsupp, eventually_nhds_matrix_iff_forall_entry_lt.mpr
      ⟨min ε δ, lt_min hε hδ, fun Gtilde hent hsame ↦ ?_⟩⟩
    have hGt_wp : IsWellPosed Gtilde :=
      hball Gtilde fun i j ↦ (hent i j).trans_le (min_le_right _ _)
    exact ⟨hGt_wp, hloc Gtilde hGt_wp hsame fun i j ↦ (hent i j).trans_le (min_le_left _ _)⟩
  · rintro ⟨hG, hsupp, hev⟩
    obtain ⟨ε, hε, hP⟩ := eventually_nhds_matrix_iff_forall_entry_lt.mp hev
    exact ⟨hG, hsupp, ε, hε, fun Gtilde _ hsame hent hcl ↦ (hP Gtilde hent hsame).2 hcl⟩

theorem isEdgeLocallyIdentifiableAt_iff_elementwise (N : NetworkTopology V B C)
    (G : Matrix V V ℂ) (α : UnknownEdge N) :
    IsEdgeLocallyIdentifiableAt N G α ↔
      IsWellPosed G ∧ IsSupportedOn N.totalDigraph G ∧
        ∃ ε > 0, ∀ Gtilde, IsWellPosed Gtilde → HasSameKnownAndZero N G Gtilde →
          @Norm.norm (Matrix V V ℂ) Matrix.normedAddCommGroup.toNorm (Gtilde - G) < ε →
            closedLoopMatrix N Gtilde = closedLoopMatrix N G →
              Gtilde α.1.2 α.1.1 = G α.1.2 α.1.1 := by
  rw [isEdgeLocallyIdentifiableAt_iff_forall_entry_lt]
  have hiff : ∀ {ε : ℝ} (hε : 0 < ε) (A : Matrix V V ℂ),
      @Norm.norm (Matrix V V ℂ) Matrix.normedAddCommGroup.toNorm A < ε ↔ ∀ i j, ‖A i j‖ < ε := by
    intro ε hε A; let _ : NormedAddCommGroup (Matrix V V ℂ) := Matrix.normedAddCommGroup
    exact Matrix.norm_lt_iff hε
  constructor <;> rintro ⟨hG, hsupp, ε, hε, hloc⟩ <;>
      refine ⟨hG, hsupp, ε, hε, fun Gtilde hGt hsame hnorm ↦ hloc Gtilde hGt hsame ?_⟩
  · exact (hiff hε (Gtilde - G)).1 hnorm
  · exact (hiff hε (Gtilde - G)).2 hnorm

/-- Network matrix `G` is locally identifiable at `G` if `G` is a well-posed network matrix
uniquely determined in a neighborhood of `G` among well-posed matrices sharing its zero/known
entries by `C T(G) B`. -/
def IsLocallyIdentifiableAt (N : NetworkTopology V B C) (G : Matrix V V ℂ) : Prop :=
  IsWellPosed G ∧ IsSupportedOn N.totalDigraph G ∧
    ∃ ε > 0, ∀ Gtilde, IsWellPosed Gtilde → HasSameKnownAndZero N G Gtilde → ‖Gtilde - G‖ < ε →
      closedLoopMatrix N Gtilde = closedLoopMatrix N G → Gtilde = G

lemma isLocallyIdentifiableAt_def (N : NetworkTopology V B C) (G : Matrix V V ℂ) :
    IsLocallyIdentifiableAt N G ↔
      IsWellPosed G ∧ IsSupportedOn N.totalDigraph G ∧
        ∃ ε > 0, ∀ Gtilde, IsWellPosed Gtilde → HasSameKnownAndZero N G Gtilde →
          ‖Gtilde - G‖ < ε → closedLoopMatrix N Gtilde = closedLoopMatrix N G → Gtilde = G := by rfl

/-- `IsLocallyIdentifiableAt N G` implies `IsWellPosed G`. -/
theorem IsLocallyIdentifiableAt.isWellPosed {N : NetworkTopology V B C} {G : Matrix V V ℂ}
    (h : IsLocallyIdentifiableAt N G) : IsWellPosed G := h.1

/-- `IsLocallyIdentifiableAt N G` implies `IsSupportedOn N.totalDigraph G`. -/
theorem IsLocallyIdentifiableAt.isSupportedOn {N : NetworkTopology V B C} {G : Matrix V V ℂ}
    (h : IsLocallyIdentifiableAt N G) : IsSupportedOn N.totalDigraph G := h.2.1

theorem isLocallyIdentifiableAt_iff_wellPosed_conclusion (N : NetworkTopology V B C)
    (G : Matrix V V ℂ) :
    IsLocallyIdentifiableAt N G ↔
      IsWellPosed G ∧ IsSupportedOn N.totalDigraph G ∧
        ∃ ε > 0, ∀ Gtilde, HasSameKnownAndZero N G Gtilde → ‖Gtilde - G‖ < ε →
          IsWellPosed Gtilde ∧
            (closedLoopMatrix N Gtilde = closedLoopMatrix N G → Gtilde = G) := by
  constructor
  · rintro ⟨hG, hsupp, ε, hε, hloc⟩
    obtain ⟨δ, hδ, hball⟩ := hG.exists_frobenius_lt_isWellPosed
    refine ⟨hG, hsupp, min ε δ, lt_min hε hδ, fun Gtilde hsame hnorm ↦ ?_⟩
    have hGt_wp : IsWellPosed Gtilde := hball Gtilde (lt_of_lt_of_le hnorm (min_le_right _ _))
    exact ⟨hGt_wp, hloc Gtilde hGt_wp hsame (lt_of_lt_of_le hnorm (min_le_left _ _))⟩
  · rintro ⟨hG, hsupp, ε, hε, hloc⟩
    exact ⟨hG, hsupp, ε, hε, fun Gtilde _ hsame hnorm hcl ↦ (hloc Gtilde hsame hnorm).2 hcl⟩

theorem isLocallyIdentifiableAt_iff_nhds (N : NetworkTopology V B C) (G : Matrix V V ℂ) :
    IsLocallyIdentifiableAt N G ↔
      IsWellPosed G ∧ IsSupportedOn N.totalDigraph G ∧
        ∀ᶠ Gtilde in nhds G, HasSameKnownAndZero N G Gtilde →
          IsWellPosed Gtilde ∧ (closedLoopMatrix N Gtilde = closedLoopMatrix N G → Gtilde = G) := by
  rw [isLocallyIdentifiableAt_iff_wellPosed_conclusion]
  constructor
  · rintro ⟨hG, hsupp, ε, hε, hloc⟩
    refine ⟨hG, hsupp, eventually_nhds_matrix_iff_forall_entry_lt.mpr
      ⟨ε / (Fintype.card V + 1), div_pos hε (by positivity), fun Gtilde hent hsame ↦
        hloc Gtilde hsame (frobenius_norm_lt_of_forall_entry_lt hε hent)⟩⟩
  · rintro ⟨hG, hsupp, hev⟩
    obtain ⟨ε, hε, hP⟩ := eventually_nhds_matrix_iff_forall_entry_lt.mp hev
    exact ⟨hG, hsupp, ε, hε, fun Gtilde hsame hnorm ↦ hP Gtilde
      (fun i j ↦ (Matrix.norm_apply_le_frobenius_norm (Gtilde - G) i j).trans_lt hnorm) hsame⟩

/-- `IsLocallyIdentifiableAt N G` implies `IsEdgeLocallyIdentifiableAt N G α` for every `α`. -/
theorem IsLocallyIdentifiableAt.isEdgeLocallyIdentifiableAt {N : NetworkTopology V B C}
    {G : Matrix V V ℂ} (h : IsLocallyIdentifiableAt N G) (α : UnknownEdge N) :
    IsEdgeLocallyIdentifiableAt N G α := by
  obtain ⟨hG, hsupp, ε, hε, hloc⟩ := h
  exact ⟨hG, hsupp, ε, hε, fun Gtilde hGt hsame hnorm hcl ↦
    congrFun (congrFun (hloc Gtilde hGt hsame hnorm hcl) _) _⟩

theorem isLocallyIdentifiableAt_iff_unknown_eq (N : NetworkTopology V B C) (G : Matrix V V ℂ) :
    IsLocallyIdentifiableAt N G ↔
      IsWellPosed G ∧ IsSupportedOn N.totalDigraph G ∧
        ∃ ε > 0, ∀ Gtilde, IsWellPosed Gtilde → HasSameKnownAndZero N G Gtilde →
          ‖Gtilde - G‖ < ε → closedLoopMatrix N Gtilde = closedLoopMatrix N G →
            ∀ α : UnknownEdge N, Gtilde α.1.2 α.1.1 = G α.1.2 α.1.1 := by
  constructor
  · rintro ⟨hG, hsupp, ε, hε, hloc⟩
    exact ⟨hG, hsupp, ε, hε, fun Gtilde hGt hsame hnorm hcl α ↦
      congrFun (congrFun (hloc Gtilde hGt hsame hnorm hcl) _) _⟩
  · rintro ⟨hG, hsupp, ε, hε, hloc⟩
    refine ⟨hG, hsupp, ε, hε, fun Gtilde hGt hsame hnorm hcl ↦ ?_⟩
    ext i j; by_cases hadj : N.unknownEdges.Adj j i
    · exact hloc Gtilde hGt hsame hnorm hcl ⟨(j, i), hadj⟩
    · exact hsame.eq_of_not_unknownAdj hadj

/-- Because `UnknownEdge N` is finite, for well-posed `G` supported on `N.totalDigraph`,
`IsLocallyIdentifiableAt N G` holds iff every unknown edge is locally identifiable at `G`. -/
theorem isLocallyIdentifiableAt_iff_forall_edge {N : NetworkTopology V B C} {G : Matrix V V ℂ}
    (hG : IsWellPosed G) (hsupp : IsSupportedOn N.totalDigraph G) :
    IsLocallyIdentifiableAt N G ↔ ∀ α : UnknownEdge N, IsEdgeLocallyIdentifiableAt N G α := by
  classical
  refine ⟨IsLocallyIdentifiableAt.isEdgeLocallyIdentifiableAt, fun h ↦ ?_⟩
  rw [isLocallyIdentifiableAt_iff_unknown_eq]; refine ⟨hG, hsupp, ?_⟩
  have hex : ∀ α : UnknownEdge N, ∃ ε > 0, ∀ Gtilde, IsWellPosed Gtilde →
      HasSameKnownAndZero N G Gtilde → ‖Gtilde - G‖ < ε →
        closedLoopMatrix N Gtilde = closedLoopMatrix N G →
          Gtilde α.1.2 α.1.1 = G α.1.2 α.1.1 := fun α ↦ (h α).2.2
  choose ε hε hloc using hex
  by_cases hne : (Finset.univ : Finset (UnknownEdge N)).Nonempty
  · refine ⟨Finset.univ.inf' hne ε, (Finset.lt_inf'_iff hne).2 fun α _ ↦ hε α,
      fun Gtilde hGt hsame hnorm hcl α ↦ hloc α Gtilde hGt hsame
        (lt_of_lt_of_le hnorm (Finset.inf'_le ε (Finset.mem_univ α))) hcl⟩
  · rw [Finset.not_nonempty_iff_eq_empty, Finset.univ_eq_empty_iff] at hne
    exact ⟨1, zero_lt_one, fun _ _ _ _ _ α ↦ isEmptyElim α⟩

theorem isLocallyIdentifiableAt_iff_forall_edge_of_nonempty {N : NetworkTopology V B C}
    [hne : Nonempty (UnknownEdge N)] (G : Matrix V V ℂ) :
    IsLocallyIdentifiableAt N G ↔ ∀ α : UnknownEdge N, IsEdgeLocallyIdentifiableAt N G α := by
  refine ⟨IsLocallyIdentifiableAt.isEdgeLocallyIdentifiableAt, fun h ↦ ?_⟩
  obtain ⟨α₀⟩ := hne; exact (isLocallyIdentifiableAt_iff_forall_edge (h α₀).1 (h α₀).2.1).mpr h

/-- Topology `N` with known weights `g0` is generically locally identifiable if
`N.networkMatrix g0 x` is locally identifiable for almost all `x : UnknownEdge N → ℂ`. -/
def IsGenericallyLocallyIdentifiable (N : NetworkTopology V B C) (g0 : KnownEdge N → ℂ) : Prop := by
  classical
  exact AlmostAllOn fun (x : UnknownEdge N → ℂ) ↦ IsLocallyIdentifiableAt N (N.networkMatrix g0 x)

theorem isGenericallyLocallyIdentifiable_iff (N : NetworkTopology V B C)
    [Fintype (UnknownEdge N)] (g0 : KnownEdge N → ℂ) :
    IsGenericallyLocallyIdentifiable N g0 ↔
      AlmostAllOn fun (x : UnknownEdge N → ℂ) ↦
        IsLocallyIdentifiableAt N (N.networkMatrix g0 x) := by
  dsimp only [IsGenericallyLocallyIdentifiable]
  exact iff_of_eq (congrArg
    (fun inst ↦ @AlmostAllOn (UnknownEdge N) inst
      fun x ↦ IsLocallyIdentifiableAt N (N.networkMatrix g0 x))
    (Subsingleton.elim _ _))

theorem isGenericallyLocallyIdentifiable_iff_forall_edge (N : NetworkTopology V B C)
    [Fintype (UnknownEdge N)] [Nonempty (UnknownEdge N)] (g0 : KnownEdge N → ℂ) :
    IsGenericallyLocallyIdentifiable N g0 ↔
      ∀ α : UnknownEdge N,
        AlmostAllOn fun (x : UnknownEdge N → ℂ) ↦
          IsEdgeLocallyIdentifiableAt N (N.networkMatrix g0 x) α := by
  rw [isGenericallyLocallyIdentifiable_iff]
  refine ⟨fun h α ↦ h.mono fun _ hx ↦ hx.isEdgeLocallyIdentifiableAt α, fun h ↦ ?_⟩
  classical
  have hfin : ∀ s : Finset (UnknownEdge N), AlmostAllOn fun (x : UnknownEdge N → ℂ) ↦
      ∀ α ∈ s, IsEdgeLocallyIdentifiableAt N (N.networkMatrix g0 x) α := by
    intro s; induction s using Finset.induction with
    | empty => simp [almostAllOn_true]
    | @insert a s _ ih =>
        refine ((h a).and ih).mono fun x hx α hα ↦ ?_
        rcases Finset.mem_insert.mp hα with rfl | hmem <;> [exact hx.1; exact hx.2 α hmem]
  exact (hfin Finset.univ).mono fun x hx ↦
    (isLocallyIdentifiableAt_iff_forall_edge_of_nonempty (N.networkMatrix g0 x)).mpr
      (fun α ↦ hx α (Finset.mem_univ α))

/-- Global identifiability of an unknown edge `α` at `G` implies local identifiability. -/
theorem IsEdgeIdentifiableAt.isEdgeLocallyIdentifiableAt {N : NetworkTopology V B C}
    {G : Matrix V V ℂ} {α : UnknownEdge N} (h : IsEdgeIdentifiableAt N G α) :
    IsEdgeLocallyIdentifiableAt N G α :=
  ⟨h.1, h.2.1, 1, zero_lt_one, fun Gtilde hGt hsame _ hcl ↦ h.2.2 Gtilde hGt hsame hcl⟩

/-- Global identifiability at `G` implies local identifiability at `G`. -/
theorem IsIdentifiableAt.isLocallyIdentifiableAt {N : NetworkTopology V B C} {G : Matrix V V ℂ}
    (h : IsIdentifiableAt N G) : IsLocallyIdentifiableAt N G :=
  ⟨h.1, h.2.1, 1, zero_lt_one, fun Gtilde hGt hsame _ hcl ↦ h.2.2 Gtilde hGt hsame hcl⟩

/-- Generic identifiability implies generic local identifiability. -/
theorem IsGenericallyIdentifiable.isGenericallyLocallyIdentifiable {N : NetworkTopology V B C}
    {g0 : KnownEdge N → ℂ} (h : IsGenericallyIdentifiable N g0) :
    IsGenericallyLocallyIdentifiable N g0 := by
  classical
  rw [isGenericallyIdentifiable_iff] at h
  rw [isGenericallyLocallyIdentifiable_iff]
  exact h.mono fun _ hx ↦ hx.isLocallyIdentifiableAt

end LocalIdentifiability

/-! ### 4. Concrete `Fin 2` witnesses -/

section Witnesses

private lemma fin2_lowerTri_sq_eq_zero {G : Matrix (Fin 2) (Fin 2) ℂ}
    (h00 : G 0 0 = 0) (h01 : G 0 1 = 0) (h11 : G 1 1 = 0) : G * G = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, h00, h01, h11]

private lemma fin2_lowerTri_isWellPosed {G : Matrix (Fin 2) (Fin 2) ℂ}
    (h00 : G 0 0 = 0) (h01 : G 0 1 = 0) (h11 : G 1 1 = 0) : IsWellPosed G := by
  rw [isWellPosed_iff, Matrix.det_fin_two]; simp [h00, h01, h11]

private lemma fin2_lowerTri_transferMatrix {G : Matrix (Fin 2) (Fin 2) ℂ}
    (h00 : G 0 0 = 0) (h01 : G 0 1 = 0) (h11 : G 1 1 = 0) : transferMatrix G = 1 + G := by
  rw [transferMatrix_def]; refine Matrix.inv_eq_right_inv ?_
  calc (1 - G) * (1 + G) = 1 - G * G := by noncomm_ring
    _ = 1 := by rw [fin2_lowerTri_sq_eq_zero h00 h01 h11, sub_zero]

/-- Concrete 2-node network with unknown edge `0 → 1`, node `0` excited, and node `1` measured. -/
def fin2SingleEdgeNetwork : NetworkTopology (Fin 2) (Fin 1) (Fin 1) where
  excNode := ⟨fun _ ↦ 0, fun _ _ _ ↦ Subsingleton.elim _ _⟩
  measNode := ⟨fun _ ↦ 1, fun _ _ _ ↦ Subsingleton.elim _ _⟩
  knownEdges := ⊥
  unknownEdges := ⟨fun u v ↦ u = 0 ∧ v = 1⟩
  disjoint_edges := disjoint_bot_left

/-- Every matrix supported on `fin2SingleEdgeNetwork.totalDigraph` is well-posed. -/
theorem fin2SingleEdgeNetwork_isWellPosed {G : Matrix (Fin 2) (Fin 2) ℂ}
    (hsupp : IsSupportedOn fin2SingleEdgeNetwork.totalDigraph G) : IsWellPosed G :=
  fin2_lowerTri_isWellPosed (hsupp 0 0 (by simp [fin2SingleEdgeNetwork]))
    (hsupp 0 1 (by simp [fin2SingleEdgeNetwork])) (hsupp 1 1 (by simp [fin2SingleEdgeNetwork]))

/-- Closed-loop transfer entry of `G` supported on `fin2SingleEdgeNetwork` equals `G 1 0`. -/
theorem fin2SingleEdgeNetwork_closedLoopMatrix {G : Matrix (Fin 2) (Fin 2) ℂ}
    (hsupp : IsSupportedOn fin2SingleEdgeNetwork.totalDigraph G) :
    closedLoopMatrix fin2SingleEdgeNetwork G 0 0 = G 1 0 := by
  have hinv := fin2_lowerTri_transferMatrix (hsupp 0 0 (by simp [fin2SingleEdgeNetwork]))
    (hsupp 0 1 (by simp [fin2SingleEdgeNetwork])) (hsupp 1 1 (by simp [fin2SingleEdgeNetwork]))
  have hexc : fin2SingleEdgeNetwork.excNode 0 = 0 := rfl
  have hmeas : fin2SingleEdgeNetwork.measNode 0 = 1 := rfl
  simp [closedLoopMatrix_def, hinv, Matrix.mul_apply, excitationMatrix_apply,
    measurementMatrix_apply, hexc, hmeas]

/-- Every network matrix of `fin2SingleEdgeNetwork` is globally identifiable. -/
theorem fin2SingleEdgeNetwork_isIdentifiableAt (g0 : KnownEdge fin2SingleEdgeNetwork → ℂ)
    (x : UnknownEdge fin2SingleEdgeNetwork → ℂ) :
    IsIdentifiableAt fin2SingleEdgeNetwork (fin2SingleEdgeNetwork.networkMatrix g0 x) := by
  have hsupp := networkMatrix_isSupportedOn fin2SingleEdgeNetwork g0 x
  refine ⟨fin2SingleEdgeNetwork_isWellPosed hsupp, hsupp, fun Gtilde _ hsame hcl ↦ ?_⟩
  have h10 : Gtilde 1 0 = fin2SingleEdgeNetwork.networkMatrix g0 x 1 0 := by
    have hcl00 := congrFun (congrFun hcl 0) 0
    rwa [fin2SingleEdgeNetwork_closedLoopMatrix hsame.isSupportedOn,
      fin2SingleEdgeNetwork_closedLoopMatrix hsupp] at hcl00
  ext i j; fin_cases i <;> fin_cases j
  · exact hsame.eq_of_not_unknownAdj (by simp [fin2SingleEdgeNetwork])
  · exact hsame.eq_of_not_unknownAdj (by simp [fin2SingleEdgeNetwork])
  · exact h10
  · exact hsame.eq_of_not_unknownAdj (by simp [fin2SingleEdgeNetwork])

/-- Every network matrix of `fin2SingleEdgeNetwork` is locally identifiable. -/
theorem fin2SingleEdgeNetwork_isLocallyIdentifiableAt (g0 : KnownEdge fin2SingleEdgeNetwork → ℂ)
    (x : UnknownEdge fin2SingleEdgeNetwork → ℂ) :
    IsLocallyIdentifiableAt fin2SingleEdgeNetwork (fin2SingleEdgeNetwork.networkMatrix g0 x) :=
  (fin2SingleEdgeNetwork_isIdentifiableAt g0 x).isLocallyIdentifiableAt

/-- `fin2SingleEdgeNetwork` is generically identifiable. -/
theorem fin2SingleEdgeNetwork_isGenericallyIdentifiable
    (g0 : KnownEdge fin2SingleEdgeNetwork → ℂ) :
    IsGenericallyIdentifiable fin2SingleEdgeNetwork g0 := by
  classical rw [isGenericallyIdentifiable_iff]; refine almostAllOn_of_volume_eq_zero ?_
  have hempty : {x : UnknownEdge fin2SingleEdgeNetwork → ℂ |
      ¬ IsIdentifiableAt fin2SingleEdgeNetwork (fin2SingleEdgeNetwork.networkMatrix g0 x)} = ∅ := by
    ext x; simp [fin2SingleEdgeNetwork_isIdentifiableAt g0 x]
  simp [hempty]

/-- `fin2SingleEdgeNetwork` is generically locally identifiable. -/
theorem fin2SingleEdgeNetwork_isGenericallyLocallyIdentifiable
    (g0 : KnownEdge fin2SingleEdgeNetwork → ℂ) :
    IsGenericallyLocallyIdentifiable fin2SingleEdgeNetwork g0 :=
  (fin2SingleEdgeNetwork_isGenericallyIdentifiable g0).isGenericallyLocallyIdentifiable

/-- Concrete 2-node network with unknown edge `0 → 1`, node `1` excited, and node `0` measured. -/
def fin2UnreachableEdgeNetwork : NetworkTopology (Fin 2) (Fin 1) (Fin 1) where
  excNode := ⟨fun _ ↦ 1, fun _ _ _ ↦ Subsingleton.elim _ _⟩
  measNode := ⟨fun _ ↦ 0, fun _ _ _ ↦ Subsingleton.elim _ _⟩
  knownEdges := ⊥
  unknownEdges := ⟨fun u v ↦ u = 0 ∧ v = 1⟩
  disjoint_edges := disjoint_bot_left

/-- Every matrix supported on `fin2UnreachableEdgeNetwork.totalDigraph` is well-posed. -/
theorem fin2UnreachableEdgeNetwork_isWellPosed {G : Matrix (Fin 2) (Fin 2) ℂ}
    (hsupp : IsSupportedOn fin2UnreachableEdgeNetwork.totalDigraph G) : IsWellPosed G :=
  fin2_lowerTri_isWellPosed (hsupp 0 0 (by simp [fin2UnreachableEdgeNetwork]))
    (hsupp 0 1 (by simp [fin2UnreachableEdgeNetwork]))
    (hsupp 1 1 (by simp [fin2UnreachableEdgeNetwork]))

/-- Closed-loop transfer matrix of `fin2UnreachableEdgeNetwork` vanishes identically. -/
theorem fin2UnreachableEdgeNetwork_closedLoopMatrix_eq_zero {G : Matrix (Fin 2) (Fin 2) ℂ}
    (hsupp : IsSupportedOn fin2UnreachableEdgeNetwork.totalDigraph G) :
    closedLoopMatrix fin2UnreachableEdgeNetwork G = 0 := by
  have h01 : G 0 1 = 0 := hsupp 0 1 (by simp [fin2UnreachableEdgeNetwork])
  have hinv := fin2_lowerTri_transferMatrix (hsupp 0 0 (by simp [fin2UnreachableEdgeNetwork]))
    h01 (hsupp 1 1 (by simp [fin2UnreachableEdgeNetwork]))
  have hexc : fin2UnreachableEdgeNetwork.excNode 0 = 1 := rfl
  have hmeas : fin2UnreachableEdgeNetwork.measNode 0 = 0 := rfl
  ext i j; fin_cases i; fin_cases j
  simp [closedLoopMatrix_def, hinv, Matrix.mul_apply, excitationMatrix_apply,
    measurementMatrix_apply, hexc, hmeas, h01]

open scoped Matrix.Norms.Frobenius in
/-- No network matrix of `fin2UnreachableEdgeNetwork` is locally identifiable. -/
theorem fin2UnreachableEdgeNetwork_not_isLocallyIdentifiableAt
    (g0 : KnownEdge fin2UnreachableEdgeNetwork → ℂ)
    (x : UnknownEdge fin2UnreachableEdgeNetwork → ℂ) :
    ¬ IsLocallyIdentifiableAt fin2UnreachableEdgeNetwork
      (fin2UnreachableEdgeNetwork.networkMatrix g0 x) := by
  let α : UnknownEdge fin2UnreachableEdgeNetwork := ⟨(0, 1), ⟨rfl, rfl⟩⟩
  intro hloc; rw [isLocallyIdentifiableAt_iff_unknown_eq] at hloc
  obtain ⟨_, _, ε, hε, huniq⟩ := hloc
  let δ : UnknownEdge fin2UnreachableEdgeNetwork → ℂ := fun e ↦ x e + ((ε / 4 : ℝ) : ℂ)
  set Gtilde := fin2UnreachableEdgeNetwork.networkMatrix g0 δ
  have hGt_supp := networkMatrix_isSupportedOn fin2UnreachableEdgeNetwork g0 δ
  have hcl : closedLoopMatrix fin2UnreachableEdgeNetwork Gtilde =
      closedLoopMatrix fin2UnreachableEdgeNetwork
        (fin2UnreachableEdgeNetwork.networkMatrix g0 x) := by
    rw [fin2UnreachableEdgeNetwork_closedLoopMatrix_eq_zero hGt_supp,
      fin2UnreachableEdgeNetwork_closedLoopMatrix_eq_zero
        (networkMatrix_isSupportedOn fin2UnreachableEdgeNetwork g0 x)]
  have hnorm : ‖Gtilde - fin2UnreachableEdgeNetwork.networkMatrix g0 x‖ < ε := by
    refine frobenius_norm_lt_of_forall_entry_lt hε fun i j ↦ ?_
    have hn00 : ¬ fin2UnreachableEdgeNetwork.totalDigraph.Adj 0 0 := by
      simp [fin2UnreachableEdgeNetwork]
    have hn10 : ¬ fin2UnreachableEdgeNetwork.totalDigraph.Adj 1 0 := by
      simp [fin2UnreachableEdgeNetwork]
    have hn11 : ¬ fin2UnreachableEdgeNetwork.totalDigraph.Adj 1 1 := by
      simp [fin2UnreachableEdgeNetwork]
    fin_cases i <;> fin_cases j <;> dsimp <;> dsimp only [Gtilde]
    · rw [networkMatrix_apply_of_not_totalAdj g0 δ hn00,
        networkMatrix_apply_of_not_totalAdj g0 x hn00, sub_zero, norm_zero]; positivity
    · rw [networkMatrix_apply_of_not_totalAdj g0 δ hn10,
        networkMatrix_apply_of_not_totalAdj g0 x hn10, sub_zero, norm_zero]; positivity
    · rw [networkMatrix_apply_of_unknownAdj g0 δ ⟨rfl, rfl⟩,
        networkMatrix_apply_of_unknownAdj g0 x ⟨rfl, rfl⟩]
      have hdiff : δ ⟨(0, 1), ⟨rfl, rfl⟩⟩ - x ⟨(0, 1), ⟨rfl, rfl⟩⟩ = ((ε / 4 : ℝ) : ℂ) := by
        dsimp [δ]; ring
      rw [hdiff, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
      norm_num; linarith
    · rw [networkMatrix_apply_of_not_totalAdj g0 δ hn11,
        networkMatrix_apply_of_not_totalAdj g0 x hn11, sub_zero, norm_zero]; positivity
  have heq := huniq Gtilde (fin2UnreachableEdgeNetwork_isWellPosed hGt_supp)
    (networkMatrix_hasSameKnownAndZero fin2UnreachableEdgeNetwork g0 x δ) hnorm hcl α
  dsimp [Gtilde] at heq
  rw [networkMatrix_apply_of_unknownAdj g0 δ ⟨rfl, rfl⟩,
    networkMatrix_apply_of_unknownAdj g0 x ⟨rfl, rfl⟩] at heq
  have hzero : ((ε / 4 : ℝ) : ℂ) = 0 := by dsimp [δ] at heq; exact add_eq_left.mp heq
  have hre := congrArg Complex.re hzero
  simp only [Complex.ofReal_re, Complex.zero_re] at hre; linarith

/-- No network matrix of `fin2UnreachableEdgeNetwork` is globally identifiable. -/
theorem fin2UnreachableEdgeNetwork_not_isIdentifiableAt
    (g0 : KnownEdge fin2UnreachableEdgeNetwork → ℂ)
    (x : UnknownEdge fin2UnreachableEdgeNetwork → ℂ) :
    ¬ IsIdentifiableAt fin2UnreachableEdgeNetwork
      (fin2UnreachableEdgeNetwork.networkMatrix g0 x) :=
  fun h ↦ fin2UnreachableEdgeNetwork_not_isLocallyIdentifiableAt g0 x h.isLocallyIdentifiableAt

/-- `fin2UnreachableEdgeNetwork` is not generically locally identifiable. -/
theorem fin2UnreachableEdgeNetwork_not_isGenericallyLocallyIdentifiable
    (g0 : KnownEdge fin2UnreachableEdgeNetwork → ℂ) :
    ¬ IsGenericallyLocallyIdentifiable fin2UnreachableEdgeNetwork g0 := by
  classical
  rw [isGenericallyLocallyIdentifiable_iff]
  intro h; obtain ⟨x, hx⟩ := h.exists
  exact fin2UnreachableEdgeNetwork_not_isLocallyIdentifiableAt g0 x hx

/-- `fin2UnreachableEdgeNetwork` is not generically identifiable. -/
theorem fin2UnreachableEdgeNetwork_not_isGenericallyIdentifiable
    (g0 : KnownEdge fin2UnreachableEdgeNetwork → ℂ) :
    ¬ IsGenericallyIdentifiable fin2UnreachableEdgeNetwork g0 :=
  fun h ↦ fin2UnreachableEdgeNetwork_not_isGenericallyLocallyIdentifiable g0
    h.isGenericallyLocallyIdentifiable

end Witnesses


end Papers.arxiv_2110_00126
