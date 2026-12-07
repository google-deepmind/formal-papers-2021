module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Magali Bardet, Rocco Mora, Jean-Pierre
   Tillich, "Decoding Reed-Solomon codes by solving a bilinear system with a Gr\"obner basis
   approach", arXiv:2102.02544 (v3), https://arxiv.org/abs/2102.02544. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.RingTheory.MvPolynomial.MonomialOrder
public import Mathlib.RingTheory.Nullstellensatz
public import TauCeti.Data.Finsupp.MonomialOrder.DegRevLex
public import TauCeti.LinearAlgebra.Matrix.Echelon.RowReduce
public import TauCeti.RingTheory.MvPolynomial.Groebner.Reduced

/-!
# Graded Monomial Orders, Degree Falls, and Macaulay Matrices

This module formalizes the Section 2 background on graded monomial orders, reduced Gröbner bases
of linear vanishing ideals, degree falls, Macaulay matrices $\mathcal{M}^{\mathrm{acaulay}}_D$,
and reduced row-echelon polynomial extraction.

## Main declarations

- **Graded monomial orders**: `Papers.«arxiv-2102.02544».IsGradedMonomialOrder`,
  `Papers.«arxiv-2102.02544».isGradedMonomialOrder_def`,
  `Papers.«arxiv-2102.02544».IsGradedMonomialOrder.lt_of_degree_lt`,
  `Papers.«arxiv-2102.02544».IsGradedMonomialOrder.degree_le_of_le`,
  `Papers.«arxiv-2102.02544».isGradedMonomialOrder_degRevLex`,
  `Papers.«arxiv-2102.02544».isGradedMonomialOrder_degLex`,
  `Papers.«arxiv-2102.02544».totalDegree_eq_degree_leadingMonomial`,
  `Papers.«arxiv-2102.02544».totalDegree_le_of_mem_span_distinct_leading`.
- **Macaulay matrices and row-echelon polynomials**:
  `Papers.«arxiv-2102.02544».monomialsDegLE`, `Papers.«arxiv-2102.02544».monomialsDegLE_def`,
  `Papers.«arxiv-2102.02544».mem_monomialsDegLE`,
  `Papers.«arxiv-2102.02544».sortedMonomialsDegLE`,
  `Papers.«arxiv-2102.02544».sortedMonomialsDegLE_def`,
  `Papers.«arxiv-2102.02544».sortedMonomialsDegLE_nodup`,
  `Papers.«arxiv-2102.02544».mem_sortedMonomialsDegLE`,
  `Papers.«arxiv-2102.02544».pairwise_sortedMonomialsDegLE`,
  `Papers.«arxiv-2102.02544».macaulayRowToPoly`, `Papers.«arxiv-2102.02544».macaulayRowList`,
  `Papers.«arxiv-2102.02544».macaulayRowList_def`,
  `Papers.«arxiv-2102.02544».macaulayMatrix`, `Papers.«arxiv-2102.02544».echelonPolys`,
  `Papers.«arxiv-2102.02544».echelonPolys_def`,
  `Papers.«arxiv-2102.02544».ne_zero_of_mem_echelonPolys`,
  `Papers.«arxiv-2102.02544».totalDegree_le_of_mem_echelonPolys`,
  `Papers.«arxiv-2102.02544».pairwise_echelonPolys`,
  `Papers.«arxiv-2102.02544».span_echelonPolys_eq`,
  `Papers.«arxiv-2102.02544».finrank_span_echelonPolys_le`,
  `Papers.«arxiv-2102.02544».span_le_span_echelonPolys`.
- **Linear vanishing ideals and degree falls**:
  `Papers.«arxiv-2102.02544».mem_ideal_span_X_sub_C_iff_eval_eq_zero`,
  `Papers.«arxiv-2102.02544».ideal_eq_span_X_sub_C_of_isRadical_zeroLocus_eq_singleton`,
  `Papers.«arxiv-2102.02544».ideal_eq_span_X_sub_C_of_isRadical_zeroLocus_algebraicClosure`,
  `Papers.«arxiv-2102.02544».isReducedGroebnerBasis_singleton_sub`,
  `Papers.«arxiv-2102.02544».isReducedGroebnerBasis_of_isRadical_zeroLocus_eq_singleton`,
  `Papers.«arxiv-2102.02544».isReducedGroebnerBasis_of_isRadical_zeroLocus_algebraicClosure`,
  `Papers.«arxiv-2102.02544».IsDegreeFall`, `Papers.«arxiv-2102.02544».isDegreeFall_def`,
  `Papers.«arxiv-2102.02544».IsDegreeFall.pos`,
  `Papers.«arxiv-2102.02544».IsDegreeFall.totalDegree_eq`,
  `Papers.«arxiv-2102.02544».IsDegreeFall.lt_sup`,
  `Papers.«arxiv-2102.02544».IsDegreeFall.exists_lt`.

## Source correspondence

- `arXiv:2102.02544v3` (`main.tex`, Section 2,
  `\label{sec:algorithm}`):
  - Reduced Gröbner basis of a radical ideal with unique solution:
    `Papers.«arxiv-2102.02544».mem_ideal_span_X_sub_C_iff_eval_eq_zero`,
    `Papers.«arxiv-2102.02544».ideal_eq_span_X_sub_C_of_isRadical_zeroLocus_eq_singleton`,
    `Papers.«arxiv-2102.02544».ideal_eq_span_X_sub_C_of_isRadical_zeroLocus_algebraicClosure`,
    `Papers.«arxiv-2102.02544».isReducedGroebnerBasis_singleton_sub`,
    `Papers.«arxiv-2102.02544».isReducedGroebnerBasis_of_isRadical_zeroLocus_eq_singleton`,
    `Papers.«arxiv-2102.02544».isReducedGroebnerBasis_of_isRadical_zeroLocus_algebraicClosure`.
  - Macaulay matrices $\mathcal{M}^{\mathrm{acaulay}}_D(\mathcal{S})$ and row-echelon
    polynomials: `Papers.«arxiv-2102.02544».monomialsDegLE`,
    `Papers.«arxiv-2102.02544».sortedMonomialsDegLE`,
    `Papers.«arxiv-2102.02544».macaulayRowList`, `Papers.«arxiv-2102.02544».macaulayMatrix`,
    `Papers.«arxiv-2102.02544».echelonPolys`, `Papers.«arxiv-2102.02544».span_echelonPolys_eq`,
    `Papers.«arxiv-2102.02544».finrank_span_echelonPolys_le`,
    `Papers.«arxiv-2102.02544».span_le_span_echelonPolys`.
  - Degree falls: `Papers.«arxiv-2102.02544».IsDegreeFall`,
    `Papers.«arxiv-2102.02544».isDegreeFall_def`, `Papers.«arxiv-2102.02544».IsDegreeFall.pos`,
    `Papers.«arxiv-2102.02544».IsDegreeFall.lt_sup`.
  - Graded monomial orders: `Papers.«arxiv-2102.02544».IsGradedMonomialOrder`,
    `Papers.«arxiv-2102.02544».isGradedMonomialOrder_degRevLex`,
    `Papers.«arxiv-2102.02544».isGradedMonomialOrder_degLex`,
    `Papers.«arxiv-2102.02544».totalDegree_eq_degree_leadingMonomial`,
    `Papers.«arxiv-2102.02544».totalDegree_le_of_mem_span_distinct_leading`.
-/

@[expose] public section

namespace Papers.arxiv_2102_02544

open scoped MonomialOrder

/-! ### Part 1: Graded Monomial Orders -/

section GradedMonomialOrder

/-- A monomial order `m` on `σ →₀ ℕ` is graded if strictly smaller total degree implies strictly
smaller `m`-order. -/
def IsGradedMonomialOrder {σ : Type*} (m : MonomialOrder σ) : Prop :=
  ∀ α β : σ →₀ ℕ, α.degree < β.degree → m.toSyn α < m.toSyn β

theorem isGradedMonomialOrder_def {σ : Type*} (m : MonomialOrder σ) :
    IsGradedMonomialOrder m =
      (∀ α β : σ →₀ ℕ, α.degree < β.degree → m.toSyn α < m.toSyn β) :=
  rfl

/-- Strictly smaller exponent degree implies strictly smaller `m`-order for a graded monomial
order `m`. -/
theorem IsGradedMonomialOrder.lt_of_degree_lt {σ : Type*} {m : MonomialOrder σ}
    (hm : IsGradedMonomialOrder m) {α β : σ →₀ ℕ} (h : α.degree < β.degree) :
    α ≺[m] β :=
  hm α β h

/-- Weak `m`-inequality `α ≼[m] β` implies `α.degree ≤ β.degree` for a graded monomial
order `m`. -/
theorem IsGradedMonomialOrder.degree_le_of_le {σ : Type*} {m : MonomialOrder σ}
    (hm : IsGradedMonomialOrder m) {α β : σ →₀ ℕ} (h : α ≼[m] β) :
    α.degree ≤ β.degree :=
  not_lt.mp fun hlt ↦ not_lt.mpr h (hm β α hlt)

/-- The graded reverse lexicographic monomial order `TauCeti.MonomialOrder.degRevLex` is graded.
-/
theorem isGradedMonomialOrder_degRevLex {σ : Type*} [LinearOrder σ] [WellFoundedGT σ] :
    IsGradedMonomialOrder (TauCeti.MonomialOrder.degRevLex (σ := σ)) := fun _ _ hdeg ↦
  TauCeti.MonomialOrder.degRevLex_lt_iff.mpr (TauCeti.DegRevLex.lt_iff.mpr (Or.inl hdeg))

/-- The graded lexicographic monomial order `MonomialOrder.degLex` is graded. -/
theorem isGradedMonomialOrder_degLex {σ : Type*} [LinearOrder σ] [WellFoundedGT σ] :
    IsGradedMonomialOrder (MonomialOrder.degLex (σ := σ)) := fun _ _ hdeg ↦
  Finsupp.DegLex.lt_iff.mpr (Or.inl hdeg)

/-- For a nonzero multivariate polynomial `f` and a graded monomial order `m`, the total degree of
`f` equals the degree of its `m`-leading monomial `m.degree f`. -/
theorem totalDegree_eq_degree_leadingMonomial {σ R : Type*} [CommSemiring R]
    {m : MonomialOrder σ} (hm : IsGradedMonomialOrder m) {f : MvPolynomial σ R} (hf : f ≠ 0) :
    f.totalDegree = (m.degree f).degree := by
  apply le_antisymm
  · exact Finset.sup_le fun u hu ↦ hm.degree_le_of_le (m.le_degree hu)
  · exact MvPolynomial.le_totalDegree (m.degree_mem_support hf)

/-- Any `F`-linear combination of nonzero polynomials with pairwise distinct `m`-leading monomials
for a graded monomial order `m` has `totalDegree` at least the `totalDegree` of every active
summand. -/
theorem totalDegree_le_of_mem_span_distinct_leading {σ F ι : Type*} [Field F]
    {m : MonomialOrder σ} (hm : IsGradedMonomialOrder m) (s : Finset ι) (c : ι → F)
    (g : ι → MvPolynomial σ F) (hg0 : ∀ i ∈ s, g i ≠ 0)
    (hdist : Set.Pairwise (s : Set ι) fun i j ↦ m.degree (g i) ≠ m.degree (g j))
    {i : ι} (hi : i ∈ s) (hci : c i ≠ 0) :
    (g i).totalDegree ≤ (∑ j ∈ s, c j • g j).totalDegree := by
  classical
  let s' := s.filter fun j ↦ c j ≠ 0
  have his' : i ∈ s' := Finset.mem_filter.mpr ⟨hi, hci⟩
  obtain ⟨j₀, hj₀s', hj₀max⟩ := s'.exists_max_image (fun j ↦ m.toSyn (m.degree (g j))) ⟨i, his'⟩
  have hj₀s : j₀ ∈ s := (Finset.mem_filter.mp hj₀s').1
  have hcj₀ : c j₀ ≠ 0 := (Finset.mem_filter.mp hj₀s').2
  have hcoeff_ne : (∑ j ∈ s, c j • g j).coeff (m.degree (g j₀)) ≠ 0 := by
    rw [MvPolynomial.coeff_sum, Finset.sum_eq_single j₀]
    · rw [MvPolynomial.coeff_smul, smul_eq_mul]
      exact mul_ne_zero hcj₀ (m.leadingCoeff_ne_zero_iff.mpr (hg0 j₀ hj₀s))
    · intro j hjs hjj₀
      by_cases hcj : c j = 0
      · simp [hcj]
      · have hjs' : j ∈ s' := Finset.mem_filter.mpr ⟨hjs, hcj⟩
        have hlt : m.degree (g j) ≺[m] m.degree (g j₀) :=
          lt_of_le_of_ne (hj₀max j hjs') (m.toSyn.injective.ne (hdist hjs hj₀s hjj₀))
        rw [MvPolynomial.coeff_smul, m.coeff_eq_zero_of_lt hlt, smul_zero]
    · intro hnot
      exact absurd hj₀s hnot
  calc
    (g i).totalDegree = (m.degree (g i)).degree :=
      totalDegree_eq_degree_leadingMonomial hm (hg0 i hi)
    _ ≤ (m.degree (g j₀)).degree := hm.degree_le_of_le (hj₀max i his')
    _ ≤ (∑ j ∈ s, c j • g j).totalDegree :=
      MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hcoeff_ne)

end GradedMonomialOrder

/-! ### Part 2: Macaulay Matrix and Reduced Row-Echelon Polynomials -/

section MacaulayMatrix

/-- The finite set of exponent vectors `u : σ →₀ ℕ` of total degree at most `D`. -/
def monomialsDegLE (σ : Type*) [Fintype σ] [DecidableEq σ] (D : ℕ) : Finset (σ →₀ ℕ) :=
  (Finset.range (D + 1)).biUnion fun d ↦ (Finset.univ : Finset σ).finsuppAntidiag d

theorem monomialsDegLE_def (σ : Type*) [Fintype σ] [DecidableEq σ] (D : ℕ) :
    monomialsDegLE σ D =
      (Finset.range (D + 1)).biUnion fun d ↦ (Finset.univ : Finset σ).finsuppAntidiag d :=
  rfl

@[simp, grind =]
theorem mem_monomialsDegLE {σ : Type*} [Fintype σ] [DecidableEq σ] {D : ℕ} {u : σ →₀ ℕ} :
    u ∈ monomialsDegLE σ D ↔ u.degree ≤ D := by
  simp only [monomialsDegLE, Finset.mem_biUnion, Finset.mem_range, Nat.lt_succ_iff,
    Finset.mem_finsuppAntidiag', Finset.subset_univ, and_true]
  exact ⟨fun ⟨_, hd, hu⟩ ↦ by change u.degree = _ at hu; exact hu ▸ hd, fun hu ↦ ⟨_, hu, rfl⟩⟩

/-- The list of exponent vectors `u : σ →₀ ℕ` of degree at most `D`, sorted in strictly descending
order with respect to `m.toSyn`. -/
noncomputable def sortedMonomialsDegLE {σ : Type*} [Fintype σ] [DecidableEq σ]
    (m : MonomialOrder σ) (D : ℕ) : List (σ →₀ ℕ) :=
  (((monomialsDegLE σ D).map ⟨fun a ↦ OrderDual.toDual (m.toSyn a),
      fun _ _ h ↦ m.toSyn.injective (OrderDual.ofDual_inj.mp h)⟩).sort (· ≤ ·)).map
    fun x ↦ m.toSyn.symm (OrderDual.ofDual x)

/-- Defining formula for `sortedMonomialsDegLE`. -/
theorem sortedMonomialsDegLE_def {σ : Type*} [Fintype σ] [DecidableEq σ]
    (m : MonomialOrder σ) (D : ℕ) :
    sortedMonomialsDegLE m D =
      (((monomialsDegLE σ D).map ⟨fun a ↦ OrderDual.toDual (m.toSyn a),
          fun _ _ h ↦ m.toSyn.injective (OrderDual.ofDual_inj.mp h)⟩).sort (· ≤ ·)).map
        fun x ↦ m.toSyn.symm (OrderDual.ofDual x) :=
  rfl

/-- `sortedMonomialsDegLE m D` has no duplicate exponent vectors. -/
theorem sortedMonomialsDegLE_nodup {σ : Type*} [Fintype σ] [DecidableEq σ]
    (m : MonomialOrder σ) (D : ℕ) : (sortedMonomialsDegLE m D).Nodup := by
  refine (((monomialsDegLE σ D).map ⟨fun a ↦ OrderDual.toDual (m.toSyn a),
      fun _ _ h ↦ m.toSyn.injective (OrderDual.ofDual_inj.mp h)⟩).sort_nodup (· ≤ ·)).map ?_
  intro x y h
  exact OrderDual.ofDual.injective (m.toSyn.symm.injective h)

@[simp, grind =]
theorem mem_sortedMonomialsDegLE {σ : Type*} [Fintype σ] [DecidableEq σ]
    (m : MonomialOrder σ) (D : ℕ) (u : σ →₀ ℕ) :
    u ∈ sortedMonomialsDegLE m D ↔ u.degree ≤ D := by
  rw [sortedMonomialsDegLE_def]
  simp only [List.mem_map, Finset.mem_sort, Finset.mem_map, mem_monomialsDegLE]
  exact ⟨fun ⟨_, ⟨a, ha, rfl⟩, h⟩ ↦ by
      change m.toSyn.symm (m.toSyn a) = u at h
      rw [m.toSyn.symm_apply_apply] at h
      exact h ▸ ha,
    fun hu ↦ ⟨OrderDual.toDual (m.toSyn u), ⟨u, hu, rfl⟩, m.toSyn.symm_apply_apply u⟩⟩

/-- `sortedMonomialsDegLE m D` is sorted in strictly descending `m`-order. -/
theorem pairwise_sortedMonomialsDegLE {σ : Type*} [Fintype σ] [DecidableEq σ]
    (m : MonomialOrder σ) (D : ℕ) :
    (sortedMonomialsDegLE m D).Pairwise fun a b ↦ b ≺[m] a := by
  rw [sortedMonomialsDegLE_def, List.pairwise_map]
  have hle := ((monomialsDegLE σ D).map ⟨fun a ↦ OrderDual.toDual (m.toSyn a),
      fun _ _ h ↦ m.toSyn.injective (OrderDual.ofDual_inj.mp h)⟩).pairwise_sort (· ≤ ·)
  have hnodup := ((monomialsDegLE σ D).map ⟨fun a ↦ OrderDual.toDual (m.toSyn a),
      fun _ _ h ↦ m.toSyn.injective (OrderDual.ofDual_inj.mp h)⟩).sort_nodup (· ≤ ·)
  refine (hle.and hnodup).imp fun {x y} ⟨hxy, hne⟩ ↦ ?_
  have hlt : OrderDual.ofDual y < OrderDual.ofDual x :=
    lt_of_le_of_ne hxy (Ne.symm hne)
  simpa using hlt

private theorem strictAnti_get_sortedMonomialsDegLE {σ : Type*} [Fintype σ] [DecidableEq σ]
    (m : MonomialOrder σ) (D : ℕ) :
    StrictAnti fun j : Fin (sortedMonomialsDegLE m D).length ↦
      m.toSyn (sortedMonomialsDegLE m D)[j] := by
  intro j₁ j₂ hj
  exact (List.pairwise_iff_get.mp (pairwise_sortedMonomialsDegLE m D)) j₁ j₂ hj

/-- Linear map decoding a coordinate row vector indexed by `Fin cols.length` back into a
multivariate polynomial supported on `cols`. -/
noncomputable def macaulayRowToPoly {σ F : Type*} [CommSemiring F] (cols : List (σ →₀ ℕ)) :
    (Fin cols.length → F) →ₗ[F] MvPolynomial σ F where
  toFun v := ∑ j : Fin cols.length, MvPolynomial.monomial cols[j] (v j)
  map_add' u v := by simp [Finset.sum_add_distrib]
  map_smul' c v := by simp [Finset.smul_sum, MvPolynomial.smul_monomial]

theorem macaulayRowToPoly_def {σ F : Type*} [CommSemiring F] (cols : List (σ →₀ ℕ))
    (v : Fin cols.length → F) :
    macaulayRowToPoly cols v = ∑ j : Fin cols.length, MvPolynomial.monomial cols[j] (v j) :=
  rfl

@[simp, grind =]
theorem macaulayRowToPoly_apply {σ F : Type*} [CommSemiring F] (cols : List (σ →₀ ℕ))
    (v : Fin cols.length → F) :
    macaulayRowToPoly cols v = ∑ j : Fin cols.length, MvPolynomial.monomial cols[j] (v j) :=
  rfl

private theorem coeff_macaulayRowToPoly_get {σ F : Type*} [CommSemiring F]
    {cols : List (σ →₀ ℕ)} (hnodup : cols.Nodup) (v : Fin cols.length → F)
    (j : Fin cols.length) :
    (macaulayRowToPoly cols v).coeff cols[j] = v j := by
  classical
  have hsum : (∑ k : Fin cols.length, MvPolynomial.monomial cols[k] (v k)).coeff cols[j] =
      ∑ k : Fin cols.length, (MvPolynomial.monomial cols[k] (v k)).coeff cols[j] :=
    MvPolynomial.coeff_sum Finset.univ _ _
  rw [macaulayRowToPoly_apply, hsum, Finset.sum_eq_single j]
  · simp
  · intro k _ hkj
    rw [MvPolynomial.coeff_monomial]
    exact ite_eq_right (hnodup.get_inj_iff.ne.mpr hkj)
  · intro h
    exact absurd (Finset.mem_univ j) h

private theorem mem_cols_of_mem_support_macaulayRowToPoly {σ F : Type*} [CommSemiring F]
    (cols : List (σ →₀ ℕ)) (v : Fin cols.length → F) {u : σ →₀ ℕ}
    (hu : u ∈ (macaulayRowToPoly cols v).support) : u ∈ cols := by
  classical
  have hsum : (∑ k : Fin cols.length, MvPolynomial.monomial cols[k] (v k)).coeff u =
      ∑ k : Fin cols.length, (MvPolynomial.monomial cols[k] (v k)).coeff u :=
    MvPolynomial.coeff_sum Finset.univ _ _
  rw [MvPolynomial.mem_support_iff, macaulayRowToPoly_apply, hsum] at hu
  obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hu
  have hcol : cols[j] = u := by
    by_contra hne
    rw [MvPolynomial.coeff_monomial, ite_eq_right hne] at hj
    exact hj rfl
  exact hcol ▸ List.get_mem _ _

private theorem macaulayRowToPoly_polyToRow {σ F : Type*} [CommSemiring F]
    {cols : List (σ →₀ ℕ)} (hnodup : cols.Nodup) {p : MvPolynomial σ F}
    (hp : ∀ u ∈ p.support, u ∈ cols) :
    macaulayRowToPoly cols (fun j : Fin cols.length ↦ p.coeff cols[j]) = p := by
  classical
  ext u
  by_cases hu : u ∈ cols
  · obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hu
    exact coeff_macaulayRowToPoly_get hnodup _ j
  · have hu1 : u ∉ (macaulayRowToPoly cols fun j : Fin cols.length ↦ p.coeff cols[j]).support :=
      fun h ↦ hu (mem_cols_of_mem_support_macaulayRowToPoly cols _ h)
    have hu2 : u ∉ p.support := fun h ↦ hu (hp u h)
    rw [MvPolynomial.notMem_support_iff.mp hu1, MvPolynomial.notMem_support_iff.mp hu2]

/-- The list of row vectors of the degree-`D` Macaulay matrix of `S`, consisting of the
coordinate vectors of `MvPolynomial.monomial t 1 * f` for nonzero `f ∈ S` and monomials `t` with
`t.degree + f.totalDegree ≤ D` relative to `sortedMonomialsDegLE m D`. -/
noncomputable def macaulayRowList {σ F : Type*} [CommSemiring F] [Fintype σ] [DecidableEq σ]
    (m : MonomialOrder σ) (D : ℕ) (S : List (MvPolynomial σ F)) :
    List (Fin (sortedMonomialsDegLE m D).length → F) :=
  let _ := Classical.decEq (MvPolynomial σ F)
  (S.filter fun f ↦ f ≠ 0).flatMap fun f ↦
    ((sortedMonomialsDegLE m D).filter fun t ↦ t.degree + f.totalDegree ≤ D).map fun t ↦
      fun j : Fin (sortedMonomialsDegLE m D).length ↦
        (MvPolynomial.monomial t (1 : F) * f).coeff (sortedMonomialsDegLE m D)[j]

/-- Defining formula for `macaulayRowList`. -/
theorem macaulayRowList_def {σ F : Type*} [CommSemiring F] [Fintype σ] [DecidableEq σ]
    (m : MonomialOrder σ) (D : ℕ) (S : List (MvPolynomial σ F)) :
    macaulayRowList m D S =
      let _ := Classical.decEq (MvPolynomial σ F)
      (S.filter fun f ↦ f ≠ 0).flatMap fun f ↦
        ((sortedMonomialsDegLE m D).filter fun t ↦ t.degree + f.totalDegree ≤ D).map fun t ↦
          fun j : Fin (sortedMonomialsDegLE m D).length ↦
            (MvPolynomial.monomial t (1 : F) * f).coeff (sortedMonomialsDegLE m D)[j] :=
  rfl

/-- The degree-`D` Macaulay matrix $\mathcal{M}^{\mathrm{acaulay}}_D(\mathcal{S})$ of `S`
with respect to monomial order `m`. -/
noncomputable def macaulayMatrix {σ F : Type*} [CommSemiring F] [Fintype σ] [DecidableEq σ]
    (m : MonomialOrder σ) (D : ℕ) (S : List (MvPolynomial σ F)) :
    Matrix (Fin (macaulayRowList m D S).length) (Fin (sortedMonomialsDegLE m D).length) F :=
  Matrix.of fun i ↦ (macaulayRowList m D S)[i]

theorem macaulayMatrix_def {σ F : Type*} [CommSemiring F] [Fintype σ] [DecidableEq σ]
    (m : MonomialOrder σ) (D : ℕ) (S : List (MvPolynomial σ F)) :
    macaulayMatrix m D S = Matrix.of fun i ↦ (macaulayRowList m D S)[i] :=
  rfl

@[simp, grind =]
theorem macaulayMatrix_apply {σ F : Type*} [CommSemiring F] [Fintype σ] [DecidableEq σ]
    (m : MonomialOrder σ) (D : ℕ) (S : List (MvPolynomial σ F))
    (i : Fin (macaulayRowList m D S).length) (j : Fin (sortedMonomialsDegLE m D).length) :
    macaulayMatrix m D S i j = (macaulayRowList m D S)[i] j :=
  rfl

/-- The list of nonzero polynomials represented by the reduced row-echelon form of
`macaulayMatrix m D S`, computed via `TauCeti.rowReduce`. -/
noncomputable def echelonPolys {σ F : Type*} [Field F] [Fintype σ] [DecidableEq σ]
    (m : MonomialOrder σ) (D : ℕ) (S : List (MvPolynomial σ F)) :
    List (MvPolynomial σ F) :=
  let _ := Classical.decEq F
  (TauCeti.rowReduce (macaulayRowList m D S)).map fun q ↦
    macaulayRowToPoly (sortedMonomialsDegLE m D) q.2

/-- Defining formula for `echelonPolys`. -/
theorem echelonPolys_def {σ F : Type*} [Field F] [Fintype σ] [DecidableEq σ]
    (m : MonomialOrder σ) (D : ℕ) (S : List (MvPolynomial σ F)) :
    echelonPolys m D S =
      let _ := Classical.decEq F
      (TauCeti.rowReduce (macaulayRowList m D S)).map fun q ↦
        macaulayRowToPoly (sortedMonomialsDegLE m D) q.2 :=
  rfl

private theorem degree_macaulayRowToPoly_of_mem_rowReduce {σ F : Type*} [Field F] [DecidableEq F]
    [Fintype σ] [DecidableEq σ] (m : MonomialOrder σ) (D : ℕ)
    (L : List (Fin (sortedMonomialsDegLE m D).length → F))
    {q : Fin (sortedMonomialsDegLE m D).length × (Fin (sortedMonomialsDegLE m D).length → F)}
    (hq : q ∈ TauCeti.rowReduce L) :
    m.degree (macaulayRowToPoly (sortedMonomialsDegLE m D) q.2) =
      (sortedMonomialsDegLE m D)[q.1] := by
  let cols := sortedMonomialsDegLE m D
  have hnodup := sortedMonomialsDegLE_nodup m D
  have hanti := strictAnti_get_sortedMonomialsDegLE m D
  have hpivot : cols[q.1] ∈ (macaulayRowToPoly cols q.2).support := by
    rw [MvPolynomial.mem_support_iff, coeff_macaulayRowToPoly_get hnodup,
      TauCeti.rowReduce_self L hq]
    exact one_ne_zero
  apply m.toSyn.injective
  apply le_antisymm _ (m.le_degree hpivot)
  rw [m.degree_le_iff]
  intro u hu
  obtain ⟨d, rfl⟩ := List.mem_iff_get.mp
    (mem_cols_of_mem_support_macaulayRowToPoly cols q.2 hu)
  have hne : q.2 d ≠ 0 := by
    rw [← coeff_macaulayRowToPoly_get hnodup q.2 d]
    exact MvPolynomial.mem_support_iff.mp hu
  have hle : q.1 ≤ d := not_lt.mp fun hlt ↦ hne (TauCeti.rowReduce_eq_zero_of_lt L hq hlt)
  rcases eq_or_lt_of_le hle with rfl | hlt
  · exact le_rfl
  · exact (hanti hlt).le

/-- Every polynomial in `echelonPolys m D S` is nonzero. -/
theorem ne_zero_of_mem_echelonPolys {σ F : Type*} [Field F] [Fintype σ] [DecidableEq σ]
    (m : MonomialOrder σ) (D : ℕ) (S : List (MvPolynomial σ F))
    {g : MvPolynomial σ F} (hg : g ∈ echelonPolys m D S) : g ≠ 0 := by
  let _ := Classical.decEq F
  rw [echelonPolys_def] at hg
  rw [List.mem_map] at hg
  obtain ⟨q, hq, rfl⟩ := hg
  intro hzero
  have h1 := coeff_macaulayRowToPoly_get (sortedMonomialsDegLE_nodup m D) q.2 q.1
  rw [hzero, AddMonoidAlgebra.coeff_zero,
    TauCeti.rowReduce_self (macaulayRowList m D S) hq] at h1
  exact one_ne_zero h1.symm

/-- Every polynomial in `echelonPolys m D S` has total degree at most `D`. -/
theorem totalDegree_le_of_mem_echelonPolys {σ F : Type*} [Field F] [Fintype σ] [DecidableEq σ]
    (m : MonomialOrder σ) (D : ℕ) (S : List (MvPolynomial σ F))
    {g : MvPolynomial σ F} (hg : g ∈ echelonPolys m D S) : g.totalDegree ≤ D := by
  let _ := Classical.decEq F
  rw [echelonPolys_def] at hg
  rw [List.mem_map] at hg
  obtain ⟨q, _, rfl⟩ := hg
  refine Finset.sup_le fun u hu ↦ ?_
  exact (mem_sortedMonomialsDegLE m D u).mp
    (mem_cols_of_mem_support_macaulayRowToPoly _ q.2 hu)

/-- The `m`-leading monomials of `echelonPolys m D S` strictly decrease along the list (and hence
are pairwise distinct). -/
theorem pairwise_echelonPolys {σ F : Type*} [Field F] [Fintype σ] [DecidableEq σ]
    (m : MonomialOrder σ) (D : ℕ) (S : List (MvPolynomial σ F)) :
    (echelonPolys m D S).Pairwise fun g₁ g₂ ↦ m.degree g₂ ≺[m] m.degree g₁ := by
  let _ := Classical.decEq F
  rw [echelonPolys_def, List.pairwise_iff_get]
  intro i₁ i₂ hi
  simp only [List.get_eq_getElem, List.getElem_map]
  have hq₁ : (TauCeti.rowReduce (macaulayRowList m D S))[i₁.1] ∈
      TauCeti.rowReduce (macaulayRowList m D S) :=
    List.getElem_mem _
  have hq₂ : (TauCeti.rowReduce (macaulayRowList m D S))[i₂.1] ∈
      TauCeti.rowReduce (macaulayRowList m D S) :=
    List.getElem_mem _
  rw [degree_macaulayRowToPoly_of_mem_rowReduce m D _ hq₁,
    degree_macaulayRowToPoly_of_mem_rowReduce m D _ hq₂]
  exact strictAnti_get_sortedMonomialsDegLE m D
    (TauCeti.strictMono_fst_get_rowReduce (macaulayRowList m D S) hi)

private theorem mem_cols_of_mem_support_monomial_mul {σ F : Type*} [Field F]
    [Fintype σ] [DecidableEq σ] (m : MonomialOrder σ) (D : ℕ)
    {f : MvPolynomial σ F} {t : σ →₀ ℕ} (hdeg : t.degree + f.totalDegree ≤ D)
    {u : σ →₀ ℕ} (hu : u ∈ (MvPolynomial.monomial t (1 : F) * f).support) :
    u ∈ sortedMonomialsDegLE m D := by
  rw [mem_sortedMonomialsDegLE]
  calc
    u.degree ≤ (MvPolynomial.monomial t (1 : F) * f).totalDegree :=
      MvPolynomial.le_totalDegree hu
    _ ≤ (MvPolynomial.monomial t (1 : F)).totalDegree + f.totalDegree :=
      MvPolynomial.totalDegree_mul _ _
    _ = t.degree + f.totalDegree := by
      rw [MvPolynomial.totalDegree_monomial _ one_ne_zero]
      rfl
    _ ≤ D := hdeg

/-- The `F`-linear span of `echelonPolys m D S` equals the `F`-linear span of all monomial
multiples `MvPolynomial.monomial t 1 * f` with `f ∈ S`, `f ≠ 0`, and
`t.degree + f.totalDegree ≤ D`. -/
theorem span_echelonPolys_eq {σ F : Type*} [Field F] [Fintype σ] [DecidableEq σ]
    (m : MonomialOrder σ) (D : ℕ) (S : List (MvPolynomial σ F)) :
    Submodule.span F {g | g ∈ echelonPolys m D S} =
      Submodule.span F {p | ∃ f ∈ S, ∃ t : σ →₀ ℕ,
        f ≠ 0 ∧ t.degree + f.totalDegree ≤ D ∧ p = MvPolynomial.monomial t 1 * f} := by
  let _ := Classical.decEq F
  let cols := sortedMonomialsDegLE m D
  let L := macaulayRowList m D S
  have hspan_map : Submodule.span F {g | g ∈ echelonPolys m D S} =
      (Submodule.span F {v | v ∈ L}).map (macaulayRowToPoly cols) := by
    rw [← TauCeti.span_rowReduce L, Submodule.map_span]
    congr 1
    ext g
    simp only [Set.mem_ofPred_eq, Set.mem_image, List.mem_map, echelonPolys, cols, L]
    exact ⟨fun ⟨q, hq, hqg⟩ ↦ ⟨q.2, ⟨q, hq, rfl⟩, hqg⟩,
      fun ⟨v, ⟨q, hq, hqv⟩, hvg⟩ ↦ ⟨q, hq, hqv.symm ▸ hvg⟩⟩
  rw [hspan_map, Submodule.map_span]
  congr 1
  ext p
  simp only [Set.mem_image, Set.mem_ofPred_eq, L, macaulayRowList, List.mem_flatMap,
    List.mem_filter, decide_eq_true_eq, List.mem_map]
  constructor
  · rintro ⟨v, ⟨f, ⟨hfS, hf0⟩, t, ⟨_, hdeg⟩, rfl⟩, rfl⟩
    exact ⟨f, hfS, t, hf0, hdeg,
      macaulayRowToPoly_polyToRow (sortedMonomialsDegLE_nodup m D)
        fun _ hu ↦ mem_cols_of_mem_support_monomial_mul m D hdeg hu⟩
  · rintro ⟨f, hfS, t, hf0, hdeg, rfl⟩
    have ht : t ∈ cols := (mem_sortedMonomialsDegLE m D t).mpr (Nat.le_of_add_right_le hdeg)
    exact ⟨_, ⟨f, ⟨hfS, hf0⟩, t, ⟨ht, hdeg⟩, rfl⟩,
      macaulayRowToPoly_polyToRow (sortedMonomialsDegLE_nodup m D)
        fun _ hu ↦ mem_cols_of_mem_support_monomial_mul m D hdeg hu⟩

/-- The `F`-vector space dimension of the span of `echelonPolys m D S` is at most the number of
monomials of total degree at most `D`. -/
theorem finrank_span_echelonPolys_le {σ F : Type*} [Field F] [Fintype σ] [DecidableEq σ]
    (m : MonomialOrder σ) (D : ℕ) (S : List (MvPolynomial σ F)) :
    Module.finrank F (Submodule.span F {g | g ∈ echelonPolys m D S}) ≤
      (sortedMonomialsDegLE m D).length := by
  let _ := Classical.decEq F
  let cols := sortedMonomialsDegLE m D
  let L := macaulayRowList m D S
  have hle : Module.finrank F (Submodule.span F {g | g ∈ echelonPolys m D S}) ≤
      Module.finrank F (Submodule.span F (Set.range (TauCeti.rowReduceMatrix L))) := by
    have hmap : Submodule.span F {g | g ∈ echelonPolys m D S} =
        (Submodule.span F (Set.range (TauCeti.rowReduceMatrix L))).map
          (macaulayRowToPoly cols) := by
      have hr := TauCeti.range_row_rowReduceMatrix L
      rw [Matrix.row_def] at hr
      rw [hr, Submodule.map_span]
      congr 1
      ext g
      simp only [Set.mem_ofPred_eq, Set.mem_image, List.mem_map, echelonPolys, cols, L]
      exact ⟨fun ⟨q, hq, hqg⟩ ↦ ⟨q.2, ⟨q, hq, rfl⟩, hqg⟩,
        fun ⟨v, ⟨q, hq, hqv⟩, hvg⟩ ↦ ⟨q, hq, hqv.symm ▸ hvg⟩⟩
    rw [hmap]
    exact Submodule.finrank_map_le _ _
  have hfin : Module.finrank F (Submodule.span F (Set.range (TauCeti.rowReduceMatrix L))) =
      (TauCeti.rowReduce L).length := by
    have hrank := TauCeti.rank_rowReduceMatrix L
    rw [Matrix.rank_eq_finrank_span_row, Matrix.row_def] at hrank
    exact hrank
  have hrow : (TauCeti.rowReduce L).length ≤ cols.length := by
    simpa only [Fintype.card_fin] using
      Fintype.card_le_of_injective _ (TauCeti.strictMono_fst_get_rowReduce L).injective
  exact hle.trans (hfin.le.trans hrow)

/-- If every polynomial in `S` has total degree at most `D`, then the `F`-span of `S` is
contained in the `F`-span of `echelonPolys m D S`. -/
theorem span_le_span_echelonPolys {σ F : Type*} [Field F] [Fintype σ] [DecidableEq σ]
    (m : MonomialOrder σ) (D : ℕ) {S : List (MvPolynomial σ F)}
    (hdeg : ∀ f ∈ S, f.totalDegree ≤ D) :
    Submodule.span F {f | f ∈ S} ≤ Submodule.span F {g | g ∈ echelonPolys m D S} := by
  refine Submodule.span_le.mpr fun f hf ↦ ?_
  by_cases hf0 : f = 0
  · rw [hf0]
    exact zero_mem _
  · rw [span_echelonPolys_eq]
    refine Submodule.subset_span ⟨f, hf, 0, hf0, ?_, by simp⟩
    simpa using hdeg f hf

end MacaulayMatrix

/-! ### Part 3: Degree Falls and Linear Vanishing Ideals -/

section DegreeFallAndReducedBasis

/-- A polynomial combination `∑ i ∈ s, g i * f i` of a family `f : ι → MvPolynomial σ F`
exhibits a degree fall of positive degree `d` if `0 < d`, `(∑ i ∈ s, g i * f i).totalDegree = d`,
and `d < s.sup (fun i ↦ (g i * f i).totalDegree)`. -/
def IsDegreeFall {σ F ι : Type*} [CommSemiring F] (s : Finset ι)
    (f g : ι → MvPolynomial σ F) (d : ℕ) : Prop :=
  0 < d ∧ (∑ i ∈ s, g i * f i).totalDegree = d ∧
    d < s.sup (fun i ↦ (g i * f i).totalDegree)

theorem isDegreeFall_def {σ F ι : Type*} [CommSemiring F] (s : Finset ι)
    (f g : ι → MvPolynomial σ F) (d : ℕ) :
    IsDegreeFall s f g d =
      (0 < d ∧ (∑ i ∈ s, g i * f i).totalDegree = d ∧
        d < s.sup (fun i ↦ (g i * f i).totalDegree)) :=
  rfl

/-- A degree fall has strictly positive degree. -/
theorem IsDegreeFall.pos {σ F ι : Type*} [CommSemiring F] {s : Finset ι}
    {f g : ι → MvPolynomial σ F} {d : ℕ} (h : IsDegreeFall s f g d) : 0 < d :=
  h.1

/-- The degree of a degree fall equals the total degree of the polynomial combination. -/
theorem IsDegreeFall.totalDegree_eq {σ F ι : Type*} [CommSemiring F] {s : Finset ι}
    {f g : ι → MvPolynomial σ F} {d : ℕ} (h : IsDegreeFall s f g d) :
    (∑ i ∈ s, g i * f i).totalDegree = d :=
  h.2.1

/-- The degree of a degree fall is strictly smaller than the supremum of the total degrees of the
summands `g i * f i`. -/
theorem IsDegreeFall.lt_sup {σ F ι : Type*} [CommSemiring F] {s : Finset ι}
    {f g : ι → MvPolynomial σ F} {d : ℕ} (h : IsDegreeFall s f g d) :
    d < s.sup (fun i ↦ (g i * f i).totalDegree) :=
  h.2.2

/-- A degree fall witnesses at least one summand `g i * f i` whose total degree exceeds `d`. -/
theorem IsDegreeFall.exists_lt {σ F ι : Type*} [CommSemiring F] {s : Finset ι}
    {f g : ι → MvPolynomial σ F} {d : ℕ} (h : IsDegreeFall s f g d) :
    ∃ i ∈ s, d < (g i * f i).totalDegree := by
  have hne : s.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hlt := h.lt_sup
    simp [hempty] at hlt
  obtain ⟨i, hi, himax⟩ := s.exists_mem_eq_sup hne fun i ↦ (g i * f i).totalDegree
  exact ⟨i, hi, himax ▸ h.lt_sup⟩

private theorem sub_C_eval_mem_ideal_span_X_sub_C {σ F : Type*} [CommRing F]
    (r : σ → F) (p : MvPolynomial σ F) :
    p - MvPolynomial.C (MvPolynomial.eval r p) ∈
      Ideal.span (Set.range fun i : σ ↦ MvPolynomial.X i - MvPolynomial.C (r i)) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    have heq : p + q - MvPolynomial.C (MvPolynomial.eval r (p + q)) =
        (p - MvPolynomial.C (MvPolynomial.eval r p)) +
          (q - MvPolynomial.C (MvPolynomial.eval r q)) := by
      simp only [map_add]
      ring
    rw [heq]
    exact add_mem hp hq
  | mul_X p i hp =>
    have heq : p * MvPolynomial.X i - MvPolynomial.C (MvPolynomial.eval r (p * MvPolynomial.X i)) =
        p * (MvPolynomial.X i - MvPolynomial.C (r i)) +
          MvPolynomial.C (r i) * (p - MvPolynomial.C (MvPolynomial.eval r p)) := by
      simp only [map_mul, MvPolynomial.eval_X]
      ring
    rw [heq]
    exact add_mem
      (Ideal.mul_mem_left _ p (Ideal.subset_span ⟨i, rfl⟩))
      (Ideal.mul_mem_left _ _ hp)

/-- A polynomial belongs to the ideal generated by `{X i - C (r i) | i : σ}` if and only if it
vanishes at `r`. -/
theorem mem_ideal_span_X_sub_C_iff_eval_eq_zero {σ F : Type*} [CommRing F]
    (r : σ → F) (p : MvPolynomial σ F) :
    p ∈ Ideal.span (Set.range fun i : σ ↦ MvPolynomial.X i - MvPolynomial.C (r i)) ↔
      MvPolynomial.eval r p = 0 := by
  constructor
  · intro hp
    have hle : Ideal.span (Set.range fun i : σ ↦ MvPolynomial.X i - MvPolynomial.C (r i)) ≤
        RingHom.ker (MvPolynomial.eval r) := by
      refine Ideal.span_le.mpr ?_
      rintro _ ⟨i, rfl⟩
      simp [RingHom.mem_ker]
    exact hle hp
  · intro hp
    simpa [hp] using sub_C_eval_mem_ideal_span_X_sub_C r p

/-- For any monomial order `m` and point `r : σ → F`, the linear binomials `X i - C (r i)` form
the reduced monic Gröbner basis of the ideal they generate. -/
theorem isReducedGroebnerBasis_singleton_sub {σ F : Type*} [CommRing F] [Nontrivial F]
    (m : MonomialOrder σ) (r : σ → F) :
    m.IsReducedGroebnerBasis
      (Set.range fun i : σ ↦ MvPolynomial.X i - MvPolynomial.C (r i))
      (Ideal.span (Set.range fun i : σ ↦ MvPolynomial.X i - MvPolynomial.C (r i))) := by
  classical
  let g : σ → MvPolynomial σ F := fun i ↦ MvPolynomial.X i - MvPolynomial.C (r i)
  have hne : ∀ i : σ, g i ≠ 0 := fun i ↦ (m.monic_X_sub_C i (r i)).ne_zero
  have hmonic : ∀ i : σ, m.Monic (g i) := fun i ↦ m.monic_X_sub_C i (r i)
  have hdeg : ∀ i : σ, m.degree (g i) = Finsupp.single i 1 := fun i ↦ m.degree_X_sub_C i (r i)
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine (MonomialOrder.isGroebnerBasis_iff_forall_exists_degree_le_degree ?_).mpr
      ⟨Ideal.subset_span, ?_⟩
    · rintro _ ⟨i, rfl⟩ _
      rw [(hmonic i).leadingCoeff_eq_one]
      exact isUnit_one
    · intro p hp hp0
      have heval : MvPolynomial.eval r p = 0 :=
        (mem_ideal_span_X_sub_C_iff_eval_eq_zero r p).mp hp
      have hmdeg : m.degree p ≠ 0 := by
        intro hzero
        have hpC := m.eq_C_of_degree_eq_zero hzero
        have hlc : m.leadingCoeff p = 0 := by
          have h := congrArg (MvPolynomial.eval r) hpC
          simpa [heval] using h.symm
        exact (m.leadingCoeff_ne_zero_iff.mpr hp0) hlc
      obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hmdeg
      have hi_pos : 1 ≤ m.degree p i :=
        Nat.succ_le_of_lt (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi))
      exact ⟨g i, ⟨i, rfl⟩, hne i, by rw [hdeg i]; exact Finsupp.single_le_iff.mpr hi_pos⟩
  · rintro _ ⟨i, rfl⟩
    exact hne i
  · rintro _ ⟨i, rfl⟩
    exact hmonic i
  · rintro _ ⟨i, rfl⟩ c hc _ ⟨j, rfl⟩ hji hle
    have hij : j ≠ i := fun h ↦ hji (by rw [h])
    rw [hdeg j, Finsupp.single_le_iff] at hle
    rcases Finset.mem_union.mp (MvPolynomial.support_sub σ _ _ hc) with hcX | hcC
    · have hci : c = Finsupp.single i 1 := by
        have hsub := MvPolynomial.support_monomial_subset
          (show c ∈ (MvPolynomial.monomial (Finsupp.single i 1) (1 : F)).support from hcX)
        exact Finset.mem_singleton.mp hsub
      rw [hci, Finsupp.single_eq_of_ne hij] at hle
      exact Nat.not_succ_le_zero 0 hle
    · have hc0 : c = 0 := by
        have hsub := MvPolynomial.support_monomial_subset
          (show c ∈ (MvPolynomial.monomial (0 : σ →₀ ℕ) (r i)).support from hcC)
        exact Finset.mem_singleton.mp hsub
      rw [hc0, Finsupp.coe_zero, Pi.zero_apply] at hle
      exact Nat.not_succ_le_zero 0 hle

/-- If `I : Ideal (MvPolynomial σ F)` is radical in finitely many variables and its zero locus
over an algebraically closed extension `K` of `F` is the singleton
`{fun i ↦ algebraMap F K (r i)}` for a ground-field point `r : σ → F`, then `I` equals the ideal
generated by `{X i - C (r i) | i : σ}`. -/
theorem ideal_eq_span_X_sub_C_of_isRadical_zeroLocus_eq_singleton
    {σ F : Type*} (K : Type*) [Field F] [Field K] [Algebra F K] [IsAlgClosed K] [Finite σ]
    {I : Ideal (MvPolynomial σ F)} (hI : I.IsRadical) (r : σ → F)
    (hzero : MvPolynomial.zeroLocus K I = {fun i ↦ algebraMap F K (r i)}) :
    I = Ideal.span (Set.range fun i : σ ↦ MvPolynomial.X i - MvPolynomial.C (r i)) := by
  have hrad : I.radical = I := le_antisymm (hI.radical_le_iff.mpr le_rfl) Ideal.le_radical
  have hvan : I = MvPolynomial.vanishingIdeal F (MvPolynomial.zeroLocus K I) := by
    rw [MvPolynomial.vanishingIdeal_zeroLocus_eq_radical, hrad]
  rw [hvan, hzero]
  ext p
  rw [MvPolynomial.mem_vanishingIdeal_singleton_iff, mem_ideal_span_X_sub_C_iff_eval_eq_zero]
  have haeval : MvPolynomial.aeval (fun i ↦ algebraMap F K (r i)) p =
      algebraMap F K (MvPolynomial.eval r p) := by
    induction p using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp [hp, hq]
    | mul_X p i hp => simp [hp]
  rw [haeval]
  exact map_eq_zero_iff (algebraMap F K) (FaithfulSMul.algebraMap_injective F K)

/-- If `I : Ideal (MvPolynomial σ F)` is radical in finitely many variables and its zero locus
over `AlgebraicClosure F` is the singleton `{fun i ↦ algebraMap F (AlgebraicClosure F) (r i)}` for
a ground-field point `r : σ → F`, then `I` equals the ideal generated by `{X i - C (r i) | i : σ}`.
-/
theorem ideal_eq_span_X_sub_C_of_isRadical_zeroLocus_algebraicClosure
    {σ F : Type*} [Field F] [Finite σ] {I : Ideal (MvPolynomial σ F)} (hI : I.IsRadical)
    (r : σ → F)
    (hzero : MvPolynomial.zeroLocus (AlgebraicClosure F) I =
      {fun i ↦ algebraMap F (AlgebraicClosure F) (r i)}) :
    I = Ideal.span (Set.range fun i : σ ↦ MvPolynomial.X i - MvPolynomial.C (r i)) :=
  ideal_eq_span_X_sub_C_of_isRadical_zeroLocus_eq_singleton (AlgebraicClosure F) hI r hzero

/-- For any monomial order `m`, finitely many variables `σ`, a radical ideal
`I : Ideal (MvPolynomial σ F)`, and an algebraically closed extension `K` over which
`zeroLocus K I` is the singleton `{fun i ↦ algebraMap F K (r i)}` for `r : σ → F`, the reduced
monic Gröbner basis of `I` with respect to `m` is `{X i - C (r i) | i : σ}`. -/
theorem isReducedGroebnerBasis_of_isRadical_zeroLocus_eq_singleton
    {σ F : Type*} (K : Type*) [Field F] [Field K] [Algebra F K] [IsAlgClosed K] [Finite σ]
    (m : MonomialOrder σ) {I : Ideal (MvPolynomial σ F)} (hI : I.IsRadical) (r : σ → F)
    (hzero : MvPolynomial.zeroLocus K I = {fun i ↦ algebraMap F K (r i)}) :
    m.IsReducedGroebnerBasis
      (Set.range fun i : σ ↦ MvPolynomial.X i - MvPolynomial.C (r i)) I := by
  rw [ideal_eq_span_X_sub_C_of_isRadical_zeroLocus_eq_singleton K hI r hzero]
  exact isReducedGroebnerBasis_singleton_sub m r

/-- For any monomial order `m`, finitely many variables `σ`, and a radical ideal
`I : Ideal (MvPolynomial σ F)` whose zero locus over `AlgebraicClosure F` is the singleton
`{fun i ↦ algebraMap F (AlgebraicClosure F) (r i)}` for `r : σ → F`, the reduced monic Gröbner
basis of `I` with respect to `m` is `{X i - C (r i) | i : σ}`. -/
theorem isReducedGroebnerBasis_of_isRadical_zeroLocus_algebraicClosure
    {σ F : Type*} [Field F] [Finite σ] (m : MonomialOrder σ)
    {I : Ideal (MvPolynomial σ F)} (hI : I.IsRadical) (r : σ → F)
    (hzero : MvPolynomial.zeroLocus (AlgebraicClosure F) I =
      {fun i ↦ algebraMap F (AlgebraicClosure F) (r i)}) :
    m.IsReducedGroebnerBasis
      (Set.range fun i : σ ↦ MvPolynomial.X i - MvPolynomial.C (r i)) I :=
  isReducedGroebnerBasis_of_isRadical_zeroLocus_eq_singleton (AlgebraicClosure F) m hI r hzero

end DegreeFallAndReducedBasis

end Papers.arxiv_2102_02544
