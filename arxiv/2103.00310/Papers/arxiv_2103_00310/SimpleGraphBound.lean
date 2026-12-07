module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. V. Chelpanov, "Alternative proof of
   upper bound of spanning trees in a graph", arXiv:2103.00310 (v3),
   https://arxiv.org/abs/2103.00310. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.Karamata
public import PaperLib.Combinatorics.SpectralGraph.LaplacianComplement

import PaperLib.Combinatorics.MatrixTree.SpectralKirchhoff

/-!
# Spectral-Majorization Upper Bound on Spanning Trees of Simple Graphs

This module formalizes Sections 1–4 (up to Section 4.1) of K. V. Chelpanov, *"Alternative proof
of upper bound for spanning trees in a graph"* (`arXiv:2103.00310v3`), under standard Lean axioms.

Given a finite simple graph `G : SimpleGraph V` on a nonempty vertex set `V` of cardinality
`n = Fintype.card V` with sorted ascending vertex degrees `d₁ ≤ ⋯ ≤ dₙ` (`sortedDegree G`) and
ascending Laplacian spectrum `0 = μ₁ ≤ μ₂ ≤ ⋯ ≤ μₙ` (`G.ascLapEigenvalue`), Chelpanov proves the
degree-product spanning-tree bound
$$\tau(G) \le \frac{\prod_{v \in V} (1 + \deg_G(v))}{n^2}$$
by combining Kirchhoff's spectral spanning-tree formula, the Laplacian spectrum of the graph
complement `Gᶜ`, Schur's diagonal-eigenvalue majorization inequality on `Gᶜ`, and Karamata's
multiplicative inequality on the augmented descending spectrum `(n, μₙ, …, μ₂)` (`augLapSpectrum G`)
against `(1 + dₙ, …, 1 + d₁)`. We also establish the simple-graph equality characterization
(`τ(G) = (∏ v, (1 + deg(v))) / n² ↔ G = ⊤`) and concrete `Fin 3` witnesses (`pathGraph 3` strict
inequality and `⊤ : SimpleGraph (Fin 3)` equality).

## Main declarations

- **Sorted ascending degree sequence**: `sortedDegree`, `sortedDegree_def`,
  `sortedDegree_eq_incSort`, `sortedDegree_monotone`, `exists_equiv_sortedDegree`,
  `eq_sortedDegree_of_monotone`, `sum_sortedDegree_eq_sum_degree`,
  `prod_one_add_sortedDegree_eq_prod_degree`, `sortedDegree_compl`.
- **Augmented descending Laplacian spectrum**: `augLapSpectrum`, `augLapSpectrum_def`,
  `augLapSpectrum_zero`, `augLapSpectrum_succ`, `augLapSpectrum_nonneg`,
  `augLapSpectrum_antitone`, `prod_augLapSpectrum`, `sum_augLapSpectrum_eq_card_add_trace`,
  `sum_augLapSpectrum_eq_sum_one_add_degree`,
  `sum_augLapSpectrum_eq_sum_one_add_sortedDegree_rev`.
- **Complement Schur prefix chain and majorization**: `compl_schur_prefix_le`,
  `sum_ascLapEigenvalue_shift_le_sum_one_add_sortedDegree`,
  `sum_one_add_sortedDegree_rev_prefix_le_sum_augLapSpectrum`,
  `one_add_sortedDegree_rev_majorizedBy_augLapSpectrum`,
  `one_add_degree_majorizedBy_augLapSpectrum`.
- **Spanning-tree upper bound and equality case**:
  `card_spanningTree_mul_card_sq_le_prod_one_add_degree`,
  `card_spanningTree_le_prod_one_add_degree_div_card_sq`,
  `card_spanningTree_le_prod_one_add_sortedDegree_div_card_sq`,
  `card_spanningTree_le_prod_one_add_of_monotone_degree`,
  `card_spanningTree_eq_prod_one_add_degree_div_card_sq_iff`,
  `card_spanningTree_eq_prod_one_add_sortedDegree_div_card_sq_iff`.
- **Concrete `Fin 3` witnesses**: `pathGraph_three_spanningTree_bound_strict`,
  `completeGraph_three_spanningTree_bound_eq`.

## Source correspondence

- **Section 1, Theorem 1.1 (`main.tex:54–59`) & Section 4, Theorem 4.1 (`main.tex:136–141`)**:
  `card_spanningTree_le_prod_one_add_sortedDegree_div_card_sq`,
  `card_spanningTree_le_prod_one_add_of_monotone_degree`, and coordinate-free
  `card_spanningTree_le_prod_one_add_degree_div_card_sq`.
- **Section 2, Definition (`main.tex:64–70`), Lemma 2.1 & Corollary (`main.tex:72–90`),
  Lemma 2.2 (`main.tex:92–94`)**: canonical upstream prerequisites `TauCeti.MajorizedBy`,
  `TauCeti.MajorizedBy.sum_comp_le_of_convexOn`,
  `TauCeti.MajorizedBy.sum_comp_eq_iff_decSort_eq_of_strictConvexOn`,
  `Convex.prod_le_prod_of_majorizedBy`, and `Matrix.IsHermitian.diag_majorizedBy_eigenvalues₀` /
  `SimpleGraph.deg_majorizedBy_ascLapEigenvalue`.
- **Section 3, Definition (`main.tex:98–107`), Propositions 1–2 (`main.tex:109–121`),
  Theorem 3.1 & Corollary (`main.tex:123–129`)**: canonical upstream prerequisites
  `SimpleGraph.lapMatrix`, `SimpleGraph.ascLapEigenvalue_nonneg`,
  `SimpleGraph.ascLapEigenvalue_le_card`, `SimpleGraph.ascLapEigenvalue_compl`,
  `SimpleGraph.adjugate_lapMatrix_eq_card_spanningTree`, and
  `SimpleGraph.card_spanningTree_eq_prod_ascLapEigenvalue_div`.
- **Section 4 proof steps (`main.tex:142–170`)**: Kirchhoff product rewriting `prod_augLapSpectrum`
  (`main.tex:143–150`), trace/degree sum identity `sum_augLapSpectrum_eq_card_add_trace` and
  `sum_augLapSpectrum_eq_sum_one_add_sortedDegree_rev` (`main.tex:152–155`), complement degree
  sequence `sortedDegree_compl` (`main.tex:157`), Schur prefix bound on `Gᶜ`
  `compl_schur_prefix_le` (`main.tex:159`), equivalent eigenvalue prefix bound
  `sum_ascLapEigenvalue_shift_le_sum_one_add_sortedDegree` (`main.tex:162–163`), top-prefix
  inequality `sum_one_add_sortedDegree_rev_prefix_le_sum_augLapSpectrum` (`main.tex:166–168`),
  and majorization `one_add_sortedDegree_rev_majorizedBy_augLapSpectrum` (`main.tex:169`).
- **Section 4.1, Statement 1 (`main.tex:217–224`, simple-graph `Δ = 1` specialization)**:
  `card_spanningTree_eq_prod_one_add_degree_div_card_sq_iff` and
  `card_spanningTree_eq_prod_one_add_sortedDegree_div_card_sq_iff`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2103_00310

open SimpleGraph

/-! ### 1. Sorted Ascending Degree Sequence -/

/-- The ascendingly sorted vertex degree sequence `d₁ ≤ ⋯ ≤ dₙ` of a finite simple graph
`G : SimpleGraph V`, indexed by `Fin (Fintype.card V)`. -/
noncomputable def sortedDegree {V : Type*} [Fintype V] (G : SimpleGraph V) :
    Fin (Fintype.card V) → ℕ :=
  let _ := Classical.decRel G.Adj
  TauCeti.incSort (fun i ↦ G.degree ((Fintype.equivFin V).symm i))

/-- Definitional unfolding of `sortedDegree` in terms of `TauCeti.incSort` and
`(Fintype.equivFin V).symm`. -/
theorem sortedDegree_def {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    sortedDegree G = TauCeti.incSort (fun i ↦ G.degree ((Fintype.equivFin V).symm i)) := by
  unfold sortedDegree
  congr!

/-- For any vertex-indexing equivalence `e : Fin (Fintype.card V) ≃ V`, `sortedDegree G` agrees
with `TauCeti.incSort` applied to `i ↦ G.degree (e i)`. -/
theorem sortedDegree_eq_incSort {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (e : Fin (Fintype.card V) ≃ V) :
    sortedDegree G = TauCeti.incSort (fun i ↦ G.degree (e i)) := by
  rw [sortedDegree_def]
  let σ : Equiv.Perm (Fin (Fintype.card V)) := e.trans (Fintype.equivFin V)
  have hcomp : (fun i ↦ G.degree (e i)) =
      (fun i ↦ G.degree ((Fintype.equivFin V).symm i)) ∘ σ := by
    ext i
    dsimp only [Function.comp_apply, σ]
    rw [Equiv.trans_apply, Equiv.symm_apply_apply]
  rw [hcomp, TauCeti.incSort_comp_perm]

/-- The sorted vertex degree sequence `sortedDegree G` is monotone nondecreasing. -/
theorem sortedDegree_monotone {V : Type*} [Fintype V] (G : SimpleGraph V) :
    Monotone (sortedDegree G) := by
  classical
  rw [sortedDegree_def]
  exact TauCeti.incSort_monotone _

/-- There exists an indexing equivalence `e : Fin (Fintype.card V) ≃ V` enumerating the vertices
of `G` in nondecreasing order of degree (`sortedDegree G i = G.degree (e i)`). -/
theorem exists_equiv_sortedDegree {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    ∃ e : Fin (Fintype.card V) ≃ V, ∀ i, sortedDegree G i = G.degree (e i) := by
  obtain ⟨σ, hσ⟩ :=
    TauCeti.exists_perm_incSort (fun i ↦ G.degree ((Fintype.equivFin V).symm i))
  refine ⟨σ.trans (Fintype.equivFin V).symm, fun i ↦ ?_⟩
  rw [sortedDegree_def, hσ]
  rfl

/-- Uniqueness of `sortedDegree G`: any monotone sequence `d : Fin (Fintype.card V) → ℕ` realized
by `G.degree` along a bijection `Fin (Fintype.card V) ≃ V` coincides with `sortedDegree G`. -/
theorem eq_sortedDegree_of_monotone {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d : Fin (Fintype.card V) → ℕ} (hd : Monotone d)
    (he : ∃ e : Fin (Fintype.card V) ≃ V, ∀ i, d i = G.degree (e i)) :
    d = sortedDegree G := by
  obtain ⟨e, he⟩ := he
  have hfun : d = fun i ↦ G.degree (e i) := funext he
  rw [sortedDegree_eq_incSort G e, ← hfun, TauCeti.incSort_eq_self_of_monotone hd]

/-- Every entry of `sortedDegree G` is strictly less than `Fintype.card V`. -/
theorem sortedDegree_lt_card {V : Type*} [Fintype V] (G : SimpleGraph V)
    (i : Fin (Fintype.card V)) :
    sortedDegree G i < Fintype.card V := by
  classical
  obtain ⟨e, he⟩ := exists_equiv_sortedDegree G
  rw [he i]
  exact G.degree_lt_card_verts (e i)

/-- Every entry of `sortedDegree G` is bounded above by `Fintype.card V - 1`. -/
theorem sortedDegree_le_card_sub_one {V : Type*} [Fintype V] (G : SimpleGraph V)
    (i : Fin (Fintype.card V)) :
    sortedDegree G i ≤ Fintype.card V - 1 :=
  Nat.le_sub_one_of_lt (sortedDegree_lt_card G i)

/-- The sum of `sortedDegree G` equals the sum of vertex degrees `∑ v : V, G.degree v`. -/
theorem sum_sortedDegree_eq_sum_degree {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    ∑ i : Fin (Fintype.card V), sortedDegree G i = ∑ v : V, G.degree v := by
  obtain ⟨e, he⟩ := exists_equiv_sortedDegree G
  simp_rw [he]
  exact Equiv.sum_comp e (fun v ↦ G.degree v)

/-- The shifted degree product `∏ i, (1 + (sortedDegree G i : ℝ))` equals the coordinate-free
product `∏ v : V, (1 + (G.degree v : ℝ))`. -/
theorem prod_one_add_sortedDegree_eq_prod_degree {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    ∏ i : Fin (Fintype.card V), (1 + (sortedDegree G i : ℝ)) =
      ∏ v : V, (1 + (G.degree v : ℝ)) := by
  obtain ⟨e, he⟩ := exists_equiv_sortedDegree G
  simp_rw [he]
  exact Equiv.prod_comp e (fun v ↦ 1 + (G.degree v : ℝ))

/-- The sorted ascending degree sequence of the complement graph `Gᶜ` reverses and subtracts
`sortedDegree G` from `Fintype.card V - 1`. -/
theorem sortedDegree_compl {V : Type*} [Fintype V] (G : SimpleGraph V)
    (i : Fin (Fintype.card V)) :
    sortedDegree Gᶜ i = Fintype.card V - 1 - sortedDegree G i.rev := by
  classical
  obtain ⟨e, he⟩ := exists_equiv_sortedDegree G
  let d' : Fin (Fintype.card V) → ℕ := fun j ↦ Fintype.card V - 1 - sortedDegree G j.rev
  have hd'_mono : Monotone d' := fun j₁ j₂ hj ↦
    Nat.sub_le_sub_left (sortedDegree_monotone G (Fin.rev_le_rev.mpr hj)) _
  have hd'_eq : d' = sortedDegree Gᶜ := by
    refine eq_sortedDegree_of_monotone Gᶜ hd'_mono ⟨Fin.revPerm.trans e, fun j ↦ ?_⟩
    dsimp [d']
    rw [he j.rev, ← G.degree_compl]
    rfl
  exact (congr_fun hd'_eq i).symm

/-! ### 2. Augmented Descending Laplacian Spectrum -/

/-- The augmented descending Laplacian spectrum `(n, μₙ, μₙ₋₁, …, μ₂)` of a finite simple graph
`G : SimpleGraph V`, placing `Fintype.card V` at index `0` and the nontrivial Laplacian
eigenvalues `G.ascLapEigenvalue` in descending order at indices `1, …, |V| - 1`. -/
noncomputable def augLapSpectrum {V : Type*} [Fintype V] (G : SimpleGraph V) :
    Fin (Fintype.card V) → ℝ :=
  fun j ↦ if hj : j.1 = 0 then (Fintype.card V : ℝ)
    else G.ascLapEigenvalue ⟨Fintype.card V - j.1, by have := j.2; omega⟩

/-- Definitional unfolding of `augLapSpectrum`. -/
theorem augLapSpectrum_def {V : Type*} [Fintype V] (G : SimpleGraph V) :
    augLapSpectrum G = fun j ↦
      if hj : j.1 = 0 then (Fintype.card V : ℝ)
      else G.ascLapEigenvalue ⟨Fintype.card V - j.1, by have := j.2; omega⟩ := by
  unfold augLapSpectrum
  rfl

/-- At index `0`, `augLapSpectrum G` equals `(Fintype.card V : ℝ)`. -/
@[simp]
theorem augLapSpectrum_zero {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V) :
    augLapSpectrum G 0 = (Fintype.card V : ℝ) := by
  simp [augLapSpectrum]

/-- At positive index `k.1 + 1` (`k : Fin (Fintype.card V - 1)`), `augLapSpectrum G` equals the
`(Fintype.card V - 1 - k)`-th ascending Laplacian eigenvalue of `G`. -/
@[simp]
theorem augLapSpectrum_succ {V : Type*} [Fintype V] (G : SimpleGraph V)
    (k : Fin (Fintype.card V - 1)) :
    augLapSpectrum G ⟨k.1 + 1, Nat.add_lt_of_lt_sub k.2⟩ =
      G.ascLapEigenvalue ⟨Fintype.card V - 1 - k.1, by omega⟩ := by
  simp only [augLapSpectrum, Nat.add_one_ne_zero, ↓reduceDIte]
  congr 1
  ext
  dsimp only
  omega

/-- Every entry of `augLapSpectrum G` is nonnegative. -/
theorem augLapSpectrum_nonneg {V : Type*} [Fintype V] (G : SimpleGraph V)
    (i : Fin (Fintype.card V)) :
    0 ≤ augLapSpectrum G i := by
  simp only [augLapSpectrum]
  split_ifs
  · exact Nat.cast_nonneg _
  · exact G.ascLapEigenvalue_nonneg _

/-- The augmented Laplacian spectrum `augLapSpectrum G` is antitone (monotone nonincreasing). -/
theorem augLapSpectrum_antitone {V : Type*} [Fintype V] (G : SimpleGraph V) :
    Antitone (augLapSpectrum G) := by
  intro i j hij
  simp only [augLapSpectrum]
  split_ifs with hj hi hi
  · exact le_rfl
  · have : i.1 ≤ j.1 := hij
    omega
  · have : Nonempty V := Fintype.card_pos_iff.mp (by have := j.isLt; omega)
    let k : Fin (Fintype.card V - 1) := ⟨j.1 - 1, by have := j.isLt; omega⟩
    have hcompl := PaperLib.SimpleGraph.ascLapEigenvalue_compl G k
    have hnn := Gᶜ.ascLapEigenvalue_nonneg ⟨k.1 + 1, Nat.add_lt_of_lt_sub k.2⟩
    have hidx : (⟨Fintype.card V - 1 - k.1, by omega⟩ : Fin (Fintype.card V)) =
        ⟨Fintype.card V - j.1, by have := j.isLt; omega⟩ := by
      ext; dsimp [k]; omega
    rw [hidx] at hcompl
    linarith
  · refine G.ascLapEigenvalue_mono (Fin.mk_le_mk.mpr ?_)
    have : i.1 ≤ j.1 := hij
    omega

private lemma sum_fin_card_split {V M : Type*} [Fintype V] [Nonempty V] [AddCommMonoid M]
    (f : Fin (Fintype.card V) → M) :
    ∑ i : Fin (Fintype.card V), f i =
      f 0 +
        ∑ k : Fin (Fintype.card V - 1), f ⟨k.1 + 1, Nat.add_lt_of_lt_sub k.2⟩ := by
  let e : Fin (Fintype.card V - 1 + 1) ≃ Fin (Fintype.card V) :=
    finCongr (Nat.sub_add_cancel Fintype.card_pos)
  rw [← Equiv.sum_comp e f, Fin.sum_univ_succ]
  congr 1

private lemma prod_fin_card_split {V M : Type*} [Fintype V] [Nonempty V] [CommMonoid M]
    (f : Fin (Fintype.card V) → M) :
    ∏ i : Fin (Fintype.card V), f i =
      f 0 *
        ∏ k : Fin (Fintype.card V - 1), f ⟨k.1 + 1, Nat.add_lt_of_lt_sub k.2⟩ := by
  let e : Fin (Fintype.card V - 1 + 1) ≃ Fin (Fintype.card V) :=
    finCongr (Nat.sub_add_cancel Fintype.card_pos)
  rw [← Equiv.prod_comp e f, Fin.prod_univ_succ]
  congr 1

private lemma rev_index_eq {n : ℕ} (k : Fin (n - 1)) :
    (⟨(Fin.revPerm k).1 + 1, Nat.add_lt_of_lt_sub (Fin.revPerm k).2⟩ : Fin n) =
      ⟨n - 1 - k.1, by omega⟩ := by
  ext
  simp only [Fin.revPerm_apply, Fin.val_rev]
  have := k.isLt
  omega

/-- Product identity for `augLapSpectrum G`: on a nonempty finite vertex set `V`, the product of
`(n, μₙ, …, μ₂)` equals `|V|² * |G.SpanningTree|`. -/
theorem prod_augLapSpectrum {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V) :
    ∏ i : Fin (Fintype.card V), augLapSpectrum G i =
      (Fintype.card V : ℝ) ^ 2 * (Fintype.card G.SpanningTree : ℝ) := by
  rw [prod_fin_card_split, augLapSpectrum_zero]
  simp_rw [augLapSpectrum_succ]
  have hrev :
      (∏ k : Fin (Fintype.card V - 1),
        G.ascLapEigenvalue ⟨Fintype.card V - 1 - k.1, by omega⟩) =
      ∏ k : Fin (Fintype.card V - 1),
        G.ascLapEigenvalue ⟨k.1 + 1, Nat.add_lt_of_lt_sub k.2⟩ := by
    rw [← Equiv.prod_comp Fin.revPerm
      (fun k : Fin (Fintype.card V - 1) ↦
        G.ascLapEigenvalue ⟨k.1 + 1, Nat.add_lt_of_lt_sub k.2⟩)]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [rev_index_eq]
  rw [hrev, ← PaperLib.SimpleGraph.card_spanningTree_mul_card_eq_prod_ascLapEigenvalue G]
  ring

private lemma sum_augLapSpectrum_eq_card_add_sum_asc {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) :
    ∑ i : Fin (Fintype.card V), augLapSpectrum G i =
      (Fintype.card V : ℝ) + ∑ i : Fin (Fintype.card V), G.ascLapEigenvalue i := by
  rw [sum_fin_card_split (augLapSpectrum G), augLapSpectrum_zero,
    sum_fin_card_split G.ascLapEigenvalue, show G.ascLapEigenvalue 0 = 0 from
      G.ascLapEigenvalue_zero, zero_add]
  simp_rw [augLapSpectrum_succ]
  congr 1
  rw [← Equiv.sum_comp Fin.revPerm
    (fun k : Fin (Fintype.card V - 1) ↦
      G.ascLapEigenvalue ⟨k.1 + 1, Nat.add_lt_of_lt_sub k.2⟩)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [rev_index_eq]

/-- Trace identity for `augLapSpectrum G`: `∑ i, augLapSpectrum G i = |V| + Tr(L(G))`. -/
theorem sum_augLapSpectrum_eq_card_add_trace {V : Type*} [Fintype V] [Nonempty V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∑ i : Fin (Fintype.card V), augLapSpectrum G i =
      (Fintype.card V : ℝ) + (G.lapMatrix ℝ).trace := by
  rw [sum_augLapSpectrum_eq_card_add_sum_asc,
    PaperLib.SimpleGraph.sum_ascLapEigenvalue_eq_sum_degree G,
    PaperLib.SimpleGraph.trace_lapMatrix G ℝ]

/-- Coordinate-free sum identity for `augLapSpectrum G`:
`∑ i, augLapSpectrum G i = ∑ v : V, (1 + (G.degree v : ℝ))`. -/
theorem sum_augLapSpectrum_eq_sum_one_add_degree {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∑ i : Fin (Fintype.card V), augLapSpectrum G i =
      ∑ v : V, (1 + (G.degree v : ℝ)) := by
  rw [sum_augLapSpectrum_eq_card_add_sum_asc,
    PaperLib.SimpleGraph.sum_ascLapEigenvalue_eq_sum_degree G,
    Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]

/-- Reversed sorted-degree sum identity for `augLapSpectrum G`:
`∑ i, augLapSpectrum G i = ∑ i, (1 + (sortedDegree G i.rev : ℝ))`. -/
theorem sum_augLapSpectrum_eq_sum_one_add_sortedDegree_rev {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) :
    ∑ i : Fin (Fintype.card V), augLapSpectrum G i =
      ∑ i : Fin (Fintype.card V), (1 + (sortedDegree G i.rev : ℝ)) := by
  classical
  rw [sum_augLapSpectrum_eq_sum_one_add_degree G]
  have hrev :
      (∑ i : Fin (Fintype.card V), (1 + (sortedDegree G i.rev : ℝ))) =
        ∑ i : Fin (Fintype.card V), (1 + (sortedDegree G i : ℝ)) :=
    Equiv.sum_comp Fin.revPerm (fun i : Fin (Fintype.card V) ↦ 1 + (sortedDegree G i : ℝ))
  rw [hrev]
  obtain ⟨e, he⟩ := exists_equiv_sortedDegree G
  simp_rw [he]
  exact (Equiv.sum_comp e (fun v ↦ 1 + (G.degree v : ℝ))).symm

/-! ### 3. Complement Schur Prefix Step and Majorization -/

/-- Schur's diagonal-eigenvalue prefix inequality applied to the complement Laplacian `L(Gᶜ)`:
for every `m ≤ |V| - 1`, the sum of the `m` largest complement degrees `(n - 1 - d₁) + ⋯ +
(n - 1 - dₘ)` is at most the sum of the `m` largest complement Laplacian eigenvalues
`(n - μ₂) + ⋯ + (n - μₘ₊₁)`. -/
theorem compl_schur_prefix_le {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V)
    {m : ℕ} (hm : m ≤ Fintype.card V - 1) :
    ∑ j : Fin m, ((Fintype.card V : ℝ) - 1 - (sortedDegree G ⟨j.1, by omega⟩ : ℝ)) ≤
      ∑ j : Fin m, ((Fintype.card V : ℝ) - G.ascLapEigenvalue ⟨j.1 + 1, by omega⟩) := by
  classical
  let e : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
  have hmlt : m ≤ Fintype.card V := by omega
  have hschur :=
    (Gᶜ.isHermitian_lapMatrix ℝ).sum_decSort_re_diag_prefix_le_sum_eigenvalues₀ e m
  rw [TauCeti.prefixSum_eq_sum_castLE hmlt, TauCeti.prefixSum_eq_sum_castLE hmlt] at hschur
  have hdiag_fn :
      (fun i : Fin (Fintype.card V) ↦ RCLike.re (Gᶜ.lapMatrix ℝ (e i) (e i))) =
        (Nat.cast : ℕ → ℝ) ∘ fun i ↦ Gᶜ.degree (e i) := by
    ext i
    simp [PaperLib.SimpleGraph.lapMatrix_apply_same]
  have hdec :
      TauCeti.decSort (fun i ↦ RCLike.re (Gᶜ.lapMatrix ℝ (e i) (e i))) =
        fun i ↦ (sortedDegree Gᶜ i.rev : ℝ) := by
    rw [hdiag_fn, TauCeti.decSort_def,
      TauCeti.incSort_comp_monotone (fun _ _ h ↦ (Nat.cast_le.mpr h : (_ : ℝ) ≤ _)),
      ← sortedDegree_eq_incSort Gᶜ e]
    rfl
  have hL :
      (∑ j : Fin m,
        TauCeti.decSort (fun i ↦ RCLike.re (Gᶜ.lapMatrix ℝ (e i) (e i)))
          (Fin.castLE hmlt j)) =
      ∑ j : Fin m, ((Fintype.card V : ℝ) - 1 - (sortedDegree G ⟨j.1, by omega⟩ : ℝ)) := by
    rw [hdec]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only
    have h1 : 1 ≤ Fintype.card V := Fintype.card_pos
    have hd : sortedDegree G ⟨j.1, by omega⟩ ≤ Fintype.card V - 1 :=
      sortedDegree_le_card_sub_one G ⟨j.1, by omega⟩
    have hc : sortedDegree Gᶜ (Fin.castLE hmlt j).rev =
        Fintype.card V - 1 - sortedDegree G ⟨j.1, by omega⟩ := by
      rw [sortedDegree_compl, Fin.rev_rev]
      rfl
    rw [hc, Nat.cast_sub hd, Nat.cast_sub h1, Nat.cast_one]
  have hR :
      (∑ j : Fin m, (Gᶜ.isHermitian_lapMatrix ℝ).eigenvalues₀ (Fin.castLE hmlt j)) =
        ∑ j : Fin m, ((Fintype.card V : ℝ) - G.ascLapEigenvalue ⟨j.1 + 1, by omega⟩) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    let k : Fin (Fintype.card V - 1) := ⟨Fintype.card V - 2 - j.1, by omega⟩
    have hrev_eq : (Fin.castLE hmlt j).rev =
        ⟨k.1 + 1, Nat.add_lt_of_lt_sub k.2⟩ := by
      ext
      simp only [Fin.val_rev, Fin.val_castLE, k]
      omega
    have heig : (Gᶜ.isHermitian_lapMatrix ℝ).eigenvalues₀ (Fin.castLE hmlt j) =
        Gᶜ.ascLapEigenvalue (Fin.castLE hmlt j).rev := by
      rw [Gᶜ.ascLapEigenvalue_apply, Fin.rev_rev]
    rw [heig, hrev_eq, PaperLib.SimpleGraph.ascLapEigenvalue_compl G k]
    congr 2
    ext
    simp only [k]
    omega
  linarith

/-- Canceling `m * |V|` from the complement Schur prefix bound yields the ascending eigenvalue
prefix bound `μ₂ + ⋯ + μₘ₊₁ ≤ (1 + d₁) + ⋯ + (1 + dₘ)` for all `m ≤ |V| - 1`. -/
theorem sum_ascLapEigenvalue_shift_le_sum_one_add_sortedDegree {V : Type*} [Fintype V]
    [Nonempty V] (G : SimpleGraph V) {m : ℕ} (hm : m ≤ Fintype.card V - 1) :
    ∑ j : Fin m, G.ascLapEigenvalue ⟨j.1 + 1, by omega⟩ ≤
      ∑ j : Fin m, (1 + (sortedDegree G ⟨j.1, by omega⟩ : ℝ)) := by
  have h := compl_schur_prefix_le G hm
  have hL :
      (∑ j : Fin m, ((Fintype.card V : ℝ) - 1 - (sortedDegree G ⟨j.1, by omega⟩ : ℝ))) =
        (m : ℝ) * (Fintype.card V : ℝ) -
          ∑ j : Fin m, (1 + (sortedDegree G ⟨j.1, by omega⟩ : ℝ)) := by
    have hsub : ∀ j : Fin m,
        (Fintype.card V : ℝ) - 1 - (sortedDegree G ⟨j.1, by omega⟩ : ℝ) =
          (Fintype.card V : ℝ) - (1 + (sortedDegree G ⟨j.1, by omega⟩ : ℝ)) := fun _ ↦ by ring
    simp_rw [hsub, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  have hR :
      (∑ j : Fin m, ((Fintype.card V : ℝ) - G.ascLapEigenvalue ⟨j.1 + 1, by omega⟩)) =
        (m : ℝ) * (Fintype.card V : ℝ) -
          ∑ j : Fin m, G.ascLapEigenvalue ⟨j.1 + 1, by omega⟩ := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  linarith

private lemma incSort_augLapSpectrum {V : Type*} [Fintype V] (G : SimpleGraph V) :
    TauCeti.incSort (augLapSpectrum G) = augLapSpectrum G ∘ Fin.rev := by
  have hmono : Monotone (augLapSpectrum G ∘ Fin.rev) := fun i j hij ↦
    augLapSpectrum_antitone G (Fin.rev_le_rev.mpr hij)
  calc
    TauCeti.incSort (augLapSpectrum G)
        = TauCeti.incSort ((augLapSpectrum G ∘ Fin.rev) ∘ Fin.revPerm) := by
          congr 1; ext i; simp
    _ = TauCeti.incSort (augLapSpectrum G ∘ Fin.rev) :=
          TauCeti.incSort_comp_perm _ Fin.revPerm
    _ = augLapSpectrum G ∘ Fin.rev :=
          TauCeti.incSort_eq_self_of_monotone hmono

private lemma incSort_one_add_sortedDegree_rev {V : Type*} [Fintype V] (G : SimpleGraph V) :
    TauCeti.incSort (fun i : Fin (Fintype.card V) ↦ 1 + (sortedDegree G i.rev : ℝ)) =
      fun i ↦ 1 + (sortedDegree G i : ℝ) := by
  have hmono : Monotone (fun i : Fin (Fintype.card V) ↦ 1 + (sortedDegree G i : ℝ)) :=
    fun i j hij ↦ by
      have := sortedDegree_monotone G hij
      exact add_le_add_right (Nat.cast_le.mpr this) 1
  calc
    TauCeti.incSort (fun i : Fin (Fintype.card V) ↦ 1 + (sortedDegree G i.rev : ℝ))
        = TauCeti.incSort ((fun i : Fin (Fintype.card V) ↦ 1 + (sortedDegree G i : ℝ)) ∘
            Fin.revPerm) := rfl
    _ = TauCeti.incSort (fun i : Fin (Fintype.card V) ↦ 1 + (sortedDegree G i : ℝ)) :=
          TauCeti.incSort_comp_perm _ Fin.revPerm
    _ = fun i ↦ 1 + (sortedDegree G i : ℝ) :=
          TauCeti.incSort_eq_self_of_monotone hmono

/-- Top-prefix inequality between `(1 + dₙ, …, 1 + d₁)` and `(n, μₙ, …, μ₂)`: for every
`k ≤ |V|`, the sum of the first `k` entries `(1 + dₙ) + ⋯ + (1 + dₙ₋ₖ₊₁)` is bounded above by
`n + μₙ + ⋯ + μₙ₋ₖ₊₂`. -/
theorem sum_one_add_sortedDegree_rev_prefix_le_sum_augLapSpectrum {V : Type*} [Fintype V]
    [Nonempty V] (G : SimpleGraph V) {k : ℕ} (hk : k ≤ Fintype.card V) :
    ∑ j : Fin k, (1 + (sortedDegree G (Fin.castLE hk j).rev : ℝ)) ≤
      ∑ j : Fin k, augLapSpectrum G (Fin.castLE hk j) := by
  let x : Fin (Fintype.card V) → ℝ := fun i ↦ 1 + (sortedDegree G i.rev : ℝ)
  let y : Fin (Fintype.card V) → ℝ := augLapSpectrum G
  have hx_anti : Antitone x := fun i j hij ↦ by
    have := sortedDegree_monotone G (Fin.rev_le_rev.mpr hij)
    exact add_le_add_right (Nat.cast_le.mpr this) 1
  have hy_anti : Antitone y := augLapSpectrum_antitone G
  rw [← TauCeti.prefixSum_eq_sum_castLE hk x, ← TauCeti.prefixSum_eq_sum_castLE hk y]
  by_cases hk0 : k = 0
  · subst hk0
    simp
  · have hsub_le : Fintype.card V - k ≤ Fintype.card V - 1 := by omega
    have hbot := sum_ascLapEigenvalue_shift_le_sum_one_add_sortedDegree G hsub_le
    have hsplit_x := TauCeti.prefixSum_decSort_add_prefixSum_incSort hk x
    have hsplit_y := TauCeti.prefixSum_decSort_add_prefixSum_incSort hk y
    rw [TauCeti.decSort_eq_self_of_antitone hx_anti,
      incSort_one_add_sortedDegree_rev G] at hsplit_x
    rw [TauCeti.decSort_eq_self_of_antitone hy_anti, incSort_augLapSpectrum G] at hsplit_y
    have hmk : Fintype.card V - k ≤ Fintype.card V := Nat.sub_le _ _
    rw [TauCeti.prefixSum_eq_sum_castLE hmk] at hsplit_x hsplit_y
    have hy_bot :
        (∑ j : Fin (Fintype.card V - k), (augLapSpectrum G ∘ Fin.rev) (Fin.castLE hmk j)) =
          ∑ j : Fin (Fintype.card V - k), G.ascLapEigenvalue ⟨j.1 + 1, by omega⟩ := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hpos : 1 ≤ (Fin.castLE hmk j).rev.1 := by
        simp only [Fin.val_rev, Fin.val_castLE]; omega
      let r : Fin (Fintype.card V - 1) := ⟨(Fin.castLE hmk j).rev.1 - 1, by
        simp only [Fin.val_rev, Fin.val_castLE]; omega⟩
      have hrev_eq : (Fin.castLE hmk j).rev = ⟨r.1 + 1, Nat.add_lt_of_lt_sub r.2⟩ := by
        ext; dsimp [r]; omega
      rw [Function.comp_apply, hrev_eq, augLapSpectrum_succ]
      congr 1
      ext
      dsimp only [r]
      simp only [Fin.val_rev, Fin.val_castLE]
      omega
    rw [hy_bot] at hsplit_y
    have htot : ∑ i, x i = ∑ i, y i := (sum_augLapSpectrum_eq_sum_one_add_sortedDegree_rev G).symm
    have hx_bot :
        (∑ j : Fin (Fintype.card V - k), (1 + (sortedDegree G (Fin.castLE hmk j) : ℝ))) =
          ∑ j : Fin (Fintype.card V - k), (1 + (sortedDegree G ⟨j.1, by omega⟩ : ℝ)) := rfl
    rw [hx_bot] at hsplit_x
    linarith

/-- Majorization of the descending shifted degree tuple `(1 + dₙ, …, 1 + d₁)` by the augmented
descending Laplacian spectrum `(n, μₙ, …, μ₂)`. -/
theorem one_add_sortedDegree_rev_majorizedBy_augLapSpectrum {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) :
    TauCeti.MajorizedBy (fun i : Fin (Fintype.card V) ↦ 1 + (sortedDegree G i.rev : ℝ))
      (augLapSpectrum G) := by
  let x : Fin (Fintype.card V) → ℝ := fun i ↦ 1 + (sortedDegree G i.rev : ℝ)
  let y : Fin (Fintype.card V) → ℝ := augLapSpectrum G
  have hx_anti : Antitone x := fun i j hij ↦ by
    have := sortedDegree_monotone G (Fin.rev_le_rev.mpr hij)
    exact add_le_add_right (Nat.cast_le.mpr this) 1
  have hy_anti : Antitone y := augLapSpectrum_antitone G
  have hsum : ∑ i, x i = ∑ i, y i := (sum_augLapSpectrum_eq_sum_one_add_sortedDegree_rev G).symm
  rw [TauCeti.majorizedBy_iff_weaklySubmajorizedBy_and_sum_eq]
  refine ⟨TauCeti.weaklySubmajorizedBy_iff.mpr fun k ↦ ?_, hsum⟩
  rw [TauCeti.decSort_eq_self_of_antitone hx_anti, TauCeti.decSort_eq_self_of_antitone hy_anti]
  by_cases hk : k ≤ Fintype.card V
  · rw [TauCeti.prefixSum_eq_sum_castLE hk, TauCeti.prefixSum_eq_sum_castLE hk]
    exact sum_one_add_sortedDegree_rev_prefix_le_sum_augLapSpectrum G hk
  · have hle : Fintype.card V ≤ k := Nat.le_of_not_ge hk
    rw [TauCeti.prefixSum_of_le hle, TauCeti.prefixSum_of_le hle, hsum]

/-- Coordinate-free majorization: for any vertex indexing `e : Fin (Fintype.card V) ≃ V`, the
shifted degree tuple `i ↦ 1 + (G.degree (e i) : ℝ)` is majorized by `augLapSpectrum G`. -/
theorem one_add_degree_majorizedBy_augLapSpectrum {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (e : Fin (Fintype.card V) ≃ V) :
    TauCeti.MajorizedBy (fun i : Fin (Fintype.card V) ↦ 1 + (G.degree (e i) : ℝ))
      (augLapSpectrum G) := by
  obtain ⟨e₀, he₀⟩ := exists_equiv_sortedDegree G
  let σ : Equiv.Perm (Fin (Fintype.card V)) := (e.trans e₀.symm).trans Fin.revPerm
  have hperm : (fun i : Fin (Fintype.card V) ↦ 1 + (G.degree (e i) : ℝ)) =
      (fun i : Fin (Fintype.card V) ↦ 1 + (sortedDegree G i.rev : ℝ)) ∘ σ := by
    ext i
    dsimp only [Function.comp_apply, σ, Equiv.trans_apply]
    rw [Fin.revPerm_apply, Fin.rev_rev, he₀, Equiv.apply_symm_apply]
  rw [hperm]
  exact (one_add_sortedDegree_rev_majorizedBy_augLapSpectrum G).comp_perm_left σ

/-! ### 4. Spanning-Tree Degree Upper Bound and Equality Characterization -/

/-- Multiplicative form of the spanning-tree degree upper bound on a nonempty finite simple graph:
`|G.SpanningTree| * |V|² ≤ ∏ v : V, (1 + deg(v))`. -/
theorem card_spanningTree_mul_card_sq_le_prod_one_add_degree {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (Fintype.card G.SpanningTree : ℝ) * (Fintype.card V : ℝ) ^ 2 ≤
      ∏ v : V, (1 + (G.degree v : ℝ)) := by
  have hmaj := one_add_sortedDegree_rev_majorizedBy_augLapSpectrum G
  have hprod := Convex.prod_le_prod_of_majorizedBy_nonneg hmaj (augLapSpectrum_nonneg G)
  rw [prod_augLapSpectrum G, mul_comm] at hprod
  have hdeg :
      (∏ i : Fin (Fintype.card V), (1 + (sortedDegree G i.rev : ℝ))) =
        ∏ v : V, (1 + (G.degree v : ℝ)) := by
    change (∏ i : Fin (Fintype.card V), (1 + (sortedDegree G (Fin.revPerm i) : ℝ))) = _
    rw [Equiv.prod_comp Fin.revPerm (fun i : Fin (Fintype.card V) ↦ 1 + (sortedDegree G i : ℝ)),
      prod_one_add_sortedDegree_eq_prod_degree G]
  rwa [hdeg] at hprod

/-- Coordinate-free spanning-tree degree upper bound on a nonempty finite simple graph:
`|G.SpanningTree| ≤ (∏ v : V, (1 + deg(v))) / |V|²`. -/
theorem card_spanningTree_le_prod_one_add_degree_div_card_sq {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (Fintype.card G.SpanningTree : ℝ) ≤
      (∏ v : V, (1 + (G.degree v : ℝ))) / (Fintype.card V : ℝ) ^ 2 := by
  have hsq_pos : 0 < (Fintype.card V : ℝ) ^ 2 :=
    sq_pos_of_pos (Nat.cast_pos.mpr Fintype.card_pos)
  exact (le_div_iff₀ hsq_pos).mpr (card_spanningTree_mul_card_sq_le_prod_one_add_degree G)

/-- Sorted-degree spanning-tree upper bound on a nonempty finite simple graph: for `d₁ ≤ ⋯ ≤ dₙ`
given by `sortedDegree G`, `|G.SpanningTree| ≤ (∏ i, (1 + dᵢ)) / |V|²`. -/
theorem card_spanningTree_le_prod_one_add_sortedDegree_div_card_sq {V : Type*} [Fintype V]
    [Nonempty V] (G : SimpleGraph V) :
    (Fintype.card G.SpanningTree : ℝ) ≤
      (∏ i : Fin (Fintype.card V), (1 + (sortedDegree G i : ℝ))) /
        (Fintype.card V : ℝ) ^ 2 := by
  classical
  rw [prod_one_add_sortedDegree_eq_prod_degree G]
  exact card_spanningTree_le_prod_one_add_degree_div_card_sq G

/-- Spanning-tree upper bound for an arbitrary monotone degree sequence `d : Fin (Fintype.card V) →
ℕ` enumerating the vertex degrees of `G`. -/
theorem card_spanningTree_le_prod_one_add_of_monotone_degree {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (d : Fin (Fintype.card V) → ℕ) (hd_mono : Monotone d)
    (hd_deg : ∃ e : Fin (Fintype.card V) ≃ V, ∀ i, d i = G.degree (e i)) :
    (Fintype.card G.SpanningTree : ℝ) ≤
      (∏ i : Fin (Fintype.card V), (1 + (d i : ℝ))) / (Fintype.card V : ℝ) ^ 2 := by
  rw [eq_sortedDegree_of_monotone G hd_mono hd_deg]
  exact card_spanningTree_le_prod_one_add_sortedDegree_div_card_sq G

private lemma sum_sq_augLapSpectrum {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    ∑ i : Fin (Fintype.card V), augLapSpectrum G i ^ 2 =
      (Fintype.card V : ℝ) ^ 2 + ∑ v : V, ((G.degree v : ℝ) ^ 2 + (G.degree v : ℝ)) := by
  rw [sum_fin_card_split (fun i ↦ augLapSpectrum G i ^ 2), augLapSpectrum_zero,
    ← PaperLib.SimpleGraph.sum_sq_ascLapEigenvalue_eq_sum_degree_sq_add_degree G,
    sum_fin_card_split (fun i ↦ G.ascLapEigenvalue i ^ 2),
    show G.ascLapEigenvalue 0 = 0 from G.ascLapEigenvalue_zero, zero_pow
      (by norm_num), zero_add]
  simp_rw [augLapSpectrum_succ]
  congr 1
  rw [← Equiv.sum_comp Fin.revPerm
    (fun k : Fin (Fintype.card V - 1) ↦
      G.ascLapEigenvalue ⟨k.1 + 1, Nat.add_lt_of_lt_sub k.2⟩ ^ 2)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [rev_index_eq]

private lemma degree_top_eq_card_sub_one {V : Type*} [Fintype V]
    [DecidableRel (⊤ : SimpleGraph V).Adj] (v : V) :
    (⊤ : SimpleGraph V).degree v = Fintype.card V - 1 := by
  classical
  convert SimpleGraph.complete_graph_degree v

/-- Equality characterization for the simple-graph spanning-tree bound: on a nonempty finite
vertex set `V`, `|G.SpanningTree| = (∏ v, (1 + deg(v))) / |V|²` holds if and only if `G` is the
complete graph `⊤`. -/
theorem card_spanningTree_eq_prod_one_add_degree_div_card_sq_iff {V : Type*} [Fintype V]
    [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    (Fintype.card G.SpanningTree : ℝ) =
      (∏ v : V, (1 + (G.degree v : ℝ))) / (Fintype.card V : ℝ) ^ 2 ↔ G = ⊤ := by
  have hn_pos : 0 < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hsq_ne : (Fintype.card V : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 hn_pos.ne'
  constructor
  · intro heq
    have hmul : (Fintype.card V : ℝ) ^ 2 * (Fintype.card G.SpanningTree : ℝ) =
        ∏ v : V, (1 + (G.degree v : ℝ)) := by
      rw [heq, mul_div_cancel₀ _ hsq_ne]
    let x : Fin (Fintype.card V) → ℝ := fun i ↦ 1 + (sortedDegree G i.rev : ℝ)
    let y : Fin (Fintype.card V) → ℝ := augLapSpectrum G
    have hx_prod : ∏ i, x i = ∏ v : V, (1 + (G.degree v : ℝ)) := by
      change (∏ i : Fin (Fintype.card V), (1 + (sortedDegree G (Fin.revPerm i) : ℝ))) = _
      rw [Equiv.prod_comp Fin.revPerm
        (fun i : Fin (Fintype.card V) ↦ 1 + (sortedDegree G i : ℝ)),
        prod_one_add_sortedDegree_eq_prod_degree G]
    have hyx_prod : ∏ i, y i = ∏ i, x i := by
      rw [prod_augLapSpectrum G, hmul, hx_prod]
    have hx_pos : 0 < ∏ i, x i :=
      Finset.prod_pos fun i _ ↦ by positivity
    have hy_pos : ∀ i, 0 < y i := fun i ↦ by
      by_contra hle
      push Not at hle
      have hy0 : y i = 0 := le_antisymm hle (augLapSpectrum_nonneg G i)
      have hp0 : ∏ j, y j = 0 := Finset.prod_eq_zero (Finset.mem_univ i) hy0
      linarith
    have hx_anti : Antitone x := fun i j hij ↦ by
      have := sortedDegree_monotone G (Fin.rev_le_rev.mpr hij)
      exact add_le_add_right (Nat.cast_le.mpr this) 1
    have hxy_eq : x = y :=
      (Convex.prod_eq_prod_iff_eq_of_antitone_of_majorizedBy
        (one_add_sortedDegree_rev_majorizedBy_augLapSpectrum G) hx_anti
        (augLapSpectrum_antitone G) hy_pos).mp hyx_prod
    have hsq_sum : ∑ i, x i ^ 2 = ∑ i, y i ^ 2 := by rw [hxy_eq]
    have hx_sq : ∑ i, x i ^ 2 =
        (Fintype.card V : ℝ) + 2 * ∑ v : V, (G.degree v : ℝ) +
          ∑ v : V, (G.degree v : ℝ) ^ 2 := by
      have hrev : ∑ i, x i ^ 2 =
          ∑ i : Fin (Fintype.card V), (1 + (sortedDegree G i : ℝ)) ^ 2 :=
        Equiv.sum_comp Fin.revPerm
          (fun i : Fin (Fintype.card V) ↦ (1 + (sortedDegree G i : ℝ)) ^ 2)
      obtain ⟨e, he⟩ := exists_equiv_sortedDegree G
      have hdeg_sq : ∑ i, x i ^ 2 = ∑ v : V, (1 + (G.degree v : ℝ)) ^ 2 := by
        rw [hrev]
        simp_rw [he]
        exact Equiv.sum_comp e (fun v ↦ (1 + (G.degree v : ℝ)) ^ 2)
      rw [hdeg_sq]
      have hexp : ∀ v : V,
          (1 + (G.degree v : ℝ)) ^ 2 =
            (1 + 2 * (G.degree v : ℝ)) + (G.degree v : ℝ) ^ 2 := fun _ ↦ by ring
      simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, mul_one]
    have hy_sq : ∑ i, y i ^ 2 =
        (Fintype.card V : ℝ) ^ 2 + ∑ v : V, (G.degree v : ℝ) ^ 2 +
          ∑ v : V, (G.degree v : ℝ) := by
      rw [sum_sq_augLapSpectrum G, Finset.sum_add_distrib, ← add_assoc]
    have hsum_deg_real :
        ∑ v : V, (G.degree v : ℝ) = (Fintype.card V : ℝ) ^ 2 - (Fintype.card V : ℝ) := by
      linarith
    have h1 : 1 ≤ Fintype.card V := Fintype.card_pos
    have hsum_deg_nat : ∑ v : V, G.degree v = ∑ _v : V, (Fintype.card V - 1) := by
      have hcast :
          ((∑ v : V, G.degree v : ℕ) : ℝ) = ((∑ _v : V, (Fintype.card V - 1) : ℕ) : ℝ) := by
        rw [Nat.cast_sum, hsum_deg_real, Finset.sum_const, Finset.card_univ, smul_eq_mul,
          Nat.cast_mul, Nat.cast_sub h1, Nat.cast_one]
        ring
      exact Nat.cast_injective hcast
    have hdeg_all : ∀ v : V, G.degree v = Fintype.card V - 1 := fun v ↦
      (Finset.sum_eq_sum_iff_of_le fun u _ ↦
        Nat.le_sub_one_of_lt (G.degree_lt_card_verts u)).mp hsum_deg_nat v (Finset.mem_univ v)
    ext u v
    constructor
    · intro huv
      exact G.ne_of_adj huv
    · intro huv
      have huniv : G.IsUniversal u := by
        by_contra hnot
        have hlt := (G.degree_lt_card_sub_one u).mpr hnot
        have hu_eq := hdeg_all u
        omega
      exact huniv huv
  · intro htop
    subst htop
    have haug_top : ∀ i : Fin (Fintype.card V),
        augLapSpectrum (⊤ : SimpleGraph V) i = (Fintype.card V : ℝ) := fun i ↦ by
      simp only [augLapSpectrum]
      split_ifs with hi
      · rfl
      · rw [PaperLib.SimpleGraph.ascLapEigenvalue_top]
        have hne : Fintype.card V - i.1 ≠ 0 := by omega
        simp [hne]
    have hprod_aug : ∏ i : Fin (Fintype.card V), augLapSpectrum (⊤ : SimpleGraph V) i =
        (Fintype.card V : ℝ) ^ Fintype.card V := by
      simp_rw [haug_top, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have h1 : 1 ≤ Fintype.card V := Fintype.card_pos
    have hprod_deg : ∏ v : V, (1 + ((⊤ : SimpleGraph V).degree v : ℝ)) =
        (Fintype.card V : ℝ) ^ Fintype.card V := by
      have hterm : ∀ v : V,
          1 + ((⊤ : SimpleGraph V).degree v : ℝ) = (Fintype.card V : ℝ) := fun v ↦ by
        rw [degree_top_eq_card_sub_one v, Nat.cast_sub h1, Nat.cast_one]
        ring
      simp_rw [hterm, Finset.prod_const, Finset.card_univ]
    have hmul := prod_augLapSpectrum (⊤ : SimpleGraph V)
    rw [hprod_aug, ← hprod_deg] at hmul
    exact eq_div_of_mul_eq hsq_ne (by linarith)

/-- Sorted-degree equality characterization on a nonempty finite simple graph:
`|G.SpanningTree| = (∏ i, (1 + sortedDegree G i)) / |V|² ↔ G = ⊤`. -/
theorem card_spanningTree_eq_prod_one_add_sortedDegree_div_card_sq_iff {V : Type*} [Fintype V]
    [Nonempty V] (G : SimpleGraph V) :
    (Fintype.card G.SpanningTree : ℝ) =
      (∏ i : Fin (Fintype.card V), (1 + (sortedDegree G i : ℝ))) /
        (Fintype.card V : ℝ) ^ 2 ↔ G = ⊤ := by
  classical
  rw [prod_one_add_sortedDegree_eq_prod_degree G]
  exact card_spanningTree_eq_prod_one_add_degree_div_card_sq_iff G

/-! ### 5. Concrete `Fin 3` Non-Vacuity Witnesses -/

/-- Concrete strict-inequality witness on `Fin 3`: the 3-vertex path graph `pathGraph 3` has `1`
spanning tree, sorted degree sequence `![1, 1, 2]`, degree upper bound `(2 * 2 * 3) / 3² = 4 / 3`,
and satisfies strict inequality `1 < 4 / 3`. -/
theorem pathGraph_three_spanningTree_bound_strict :
    let P₃ : SimpleGraph (Fin 3) := pathGraph 3
    Fintype.card P₃.SpanningTree = 1 ∧
      sortedDegree P₃ = ![1, 1, 2] ∧
      (∏ v : Fin 3, (1 + (P₃.degree v : ℝ))) / (Fintype.card (Fin 3) : ℝ) ^ 2 = 4 / 3 ∧
      (Fintype.card P₃.SpanningTree : ℝ) <
        (∏ v : Fin 3, (1 + (P₃.degree v : ℝ))) / (Fintype.card (Fin 3) : ℝ) ^ 2 := by
  intro P₃
  have htree : Fintype.card P₃.SpanningTree = 1 := by
    rw [← SimpleGraph.spanningTreeCount_eq_fintype_card]
    exact SimpleGraph.spanningTreeCount_pathGraph (by decide : 1 ≤ 3)
  have hd0 : P₃.degree 0 = 1 := by decide
  have hd1 : P₃.degree 1 = 2 := by decide
  have hd2 : P₃.degree 2 = 1 := by decide
  have h0 : Equiv.swap (1 : Fin 3) 2 0 = 0 := by decide
  have h1 : Equiv.swap (1 : Fin 3) 2 1 = 2 := by decide
  have h2 : Equiv.swap (1 : Fin 3) 2 2 = 1 := by decide
  have hsort : sortedDegree P₃ = ![1, 1, 2] := by
    symm
    refine eq_sortedDegree_of_monotone P₃ ?_ ⟨Equiv.swap 1 2, ?_⟩
    · intro i j hij
      fin_cases i <;> fin_cases j <;> first | exact (by decide) | exact absurd hij (by decide)
    · intro i
      fin_cases i
      · change (1 : ℕ) = P₃.degree ((Equiv.swap (1 : Fin 3) 2) 0)
        rw [h0, hd0]
      · change (1 : ℕ) = P₃.degree ((Equiv.swap (1 : Fin 3) 2) 1)
        rw [h1, hd2]
      · change (2 : ℕ) = P₃.degree ((Equiv.swap (1 : Fin 3) 2) 2)
        rw [h2, hd1]
  have hrhs :
      (∏ v : Fin 3, (1 + (P₃.degree v : ℝ))) / (Fintype.card (Fin 3) : ℝ) ^ 2 = 4 / 3 := by
    rw [Fin.prod_univ_three, hd0, hd1, hd2, Fintype.card_fin]
    norm_num
  refine ⟨htree, hsort, hrhs, ?_⟩
  rw [htree, hrhs]
  norm_num

/-- Concrete equality witness on `Fin 3`: the complete graph `⊤ : SimpleGraph (Fin 3)` has `3`
spanning trees, sorted degree sequence `![2, 2, 2]`, and attains equality `3 = 27 / 9 = 3` in the
spanning-tree degree bound. -/
theorem completeGraph_three_spanningTree_bound_eq :
    let K₃ : SimpleGraph (Fin 3) := ⊤
    Fintype.card K₃.SpanningTree = 3 ∧
      sortedDegree K₃ = ![2, 2, 2] ∧
      (∏ v : Fin 3, (1 + (K₃.degree v : ℝ))) / (Fintype.card (Fin 3) : ℝ) ^ 2 = 3 ∧
      (Fintype.card K₃.SpanningTree : ℝ) =
        (∏ v : Fin 3, (1 + (K₃.degree v : ℝ))) / (Fintype.card (Fin 3) : ℝ) ^ 2 := by
  intro K₃
  have htree : Fintype.card K₃.SpanningTree = 3 := by
    rw [← SimpleGraph.spanningTreeCount_eq_fintype_card]
    exact SimpleGraph.spanningTreeCount_top_fin_three
  have hdeg : ∀ v : Fin 3, K₃.degree v = 2 := fun v ↦ by
    change (⊤ : SimpleGraph (Fin 3)).degree v = 2
    rw [degree_top_eq_card_sub_one v]
    rfl
  have hsort : sortedDegree K₃ = ![2, 2, 2] := by
    symm
    refine eq_sortedDegree_of_monotone K₃ ?_ ⟨Equiv.refl (Fin 3), ?_⟩
    · intro i j _
      fin_cases i <;> fin_cases j <;> exact (by decide)
    · intro i
      fin_cases i
      · change (2 : ℕ) = K₃.degree 0; exact (hdeg 0).symm
      · change (2 : ℕ) = K₃.degree 1; exact (hdeg 1).symm
      · change (2 : ℕ) = K₃.degree 2; exact (hdeg 2).symm
  have heq : (Fintype.card K₃.SpanningTree : ℝ) =
      (∏ v : Fin 3, (1 + (K₃.degree v : ℝ))) / (Fintype.card (Fin 3) : ℝ) ^ 2 :=
    (card_spanningTree_eq_prod_one_add_degree_div_card_sq_iff K₃).mpr rfl
  have hrhs :
      (∏ v : Fin 3, (1 + (K₃.degree v : ℝ))) / (Fintype.card (Fin 3) : ℝ) ^ 2 = 3 := by
    rw [← heq, htree]
    norm_num
  exact ⟨htree, hsort, hrhs, heq⟩

end Papers.arxiv_2103_00310
