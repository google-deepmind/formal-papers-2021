module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jürgen Jost, Raffaella Mulas, Dong Zhang,
   "Petals and Books: The largest Laplacian spectral gap from 1", arXiv:2110.08751,
   https://arxiv.org/abs/2110.08751, DOI: https://doi.org/10.1002/jgt.22999. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Jürgen Jost, Raffaella Mulas, and Dong Zhang,
"Petals and books: The largest Laplacian spectral gap from 1", arXiv:2110.08751 (v5),
https://arxiv.org/abs/2110.08751 (Journal of Graph Theory, https://doi.org/10.1002/jgt.22999).
Original paper copyright (c) 2023 Jürgen Jost, Raffaella Mulas, and Dong Zhang, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
or copyright holders is implied. See README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.NormalizedLaplacianSpectrum

import TauCeti.Analysis.InnerProductSpace.CourantFischer

/-!
# Normalized Laplacian Spectral Gap from 1, Variational Formula, and Symmetric-Difference Bounds

This module formalizes the foundational definitions, variational Rayleigh characterization,
extremal non-harmonic spectral distance bounds, gap-achieving eigenfunctions, and parameterized
symmetric-difference degree inequalities in Jürgen Jost, Raffaella Mulas, and Dong Zhang,
*Petals and books: The largest Laplacian spectral gap from 1* (`arXiv:2110.08751v5`):

1. **Spectral gap from `1` (`normLapGapFromOne`)**: defined for any finite simple graph
   as `min_i |1 - λ_i|` over the ascending normalized Laplacian spectrum (guarded by `0` on empty
   vertex types), together with isomorphism and cospectrality invariance, connected-component
   infimum decomposition, evaluation on `K₂` (`ε = 1`), and vanishing (`ε = 0`) in the presence of
   duplicate vertices sharing a nonempty open neighborhood.
2. **Maximum non-harmonic distance from `1` (`maxNormLapDistFromOne`)**: sharp bounds
   `1 / (|V| - 1) ≤ max_{i ≠ 0} |λ_i - 1| ≤ 1` for connected graphs on `|V| ≥ 2` vertices, with
   lower equality if and only if `G = ⊤` and upper equality if and only if `G.IsBipartite`.
3. **Variational characterization of `ε²` and gap-achieving eigenfunctions**: defines the numerator
   `normLapGapNum`, degree-weighted denominator `normLapGapDen`, and
   quotient `normLapGapRayleigh`, proves the common-neighbor entry formula for
   `(1 - G.normLapMatrix) ^ 2`, establishes `ε² = min_{f ≠ 0} normLapGapRayleigh G f` (`IsLeast`
   and `sInf`) whenever all vertex degrees are positive (and hence for connected graphs on `|V| ≥ 2`
   or `|V| ≥ 3` vertices), and constructs nonzero random-walk eigenfunctions achieving `|μ| = ε`.
4. **Parameterized Rayleigh and symmetric-difference inequalities**: deduces strict and non-strict
   degree-sum bounds over `symmDiff (G.neighborFinset u) (G.neighborFinset v)` for any threshold
   `c` (`c = 1 / 2` or `c = √(d - 1) / d`) bounded by `G.normLapGapFromOne`.

## Main declarations

- **Spectral gap from `1`**: `normLapGapFromOne`, `normLapGapFromOne_def`,
  `normLapGapFromOne_eq_inf'`, `normLapGapFromOne_isEmpty`,
  `normLapGapFromOne_nonneg`, `normLapGapFromOne_le_abs_one_sub`,
  `normLapGapFromOne_le_of_mem_range`,
  `exists_ascNormLapEigenvalue_abs_one_sub_eq`, `Iso.normLapGapFromOne_eq`,
  `normLapGapFromOne_eq_of_charpoly_eq`,
  `normLapGapFromOne_eq_inf'_connectedComponent`,
  `normLapGapFromOne_top_fin_two`,
  `normLapGapFromOne_eq_zero_of_neighborSet_eq`,
  `Connected.normLapGapFromOne_eq_zero_of_neighborSet_eq`.
- **Maximum non-harmonic distance from `1`**: `maxNormLapDistFromOne`,
  `maxNormLapDistFromOne_def`, `maxNormLapDistFromOne_eq_sup'`,
  `maxNormLapDistFromOne_le_one`,
  `Connected.one_div_card_sub_one_le_maxNormLapDistFromOne`,
  `Connected.maxNormLapDistFromOne_le_one`,
  `Connected.maxNormLapDistFromOne_eq_one_div_card_sub_one_iff`,
  `Connected.maxNormLapDistFromOne_eq_one_iff`,
  `Connected.one_div_card_sub_one_le_maxNormLapDistFromOne_of_two_le`,
  `Connected.maxNormLapDistFromOne_le_one_of_two_le`,
  `Connected.maxNormLapDistFromOne_eq_one_div_card_sub_one_iff_of_two_le`,
  `Connected.maxNormLapDistFromOne_eq_one_iff_of_two_le`,
  `Connected.maxNormLapDistFromOne_bounds_and_eq_iff`.
- **Variational quotient and gap-achieving eigenfunctions**: `normLapGapNum`,
  `normLapGapDen`, `normLapGapRayleigh`,
  `normLapGapDen_pos_of_ne_zero`, `one_sub_normLapMatrix_sq_apply`,
  `isLeast_normLapGapRayleigh_of_degree_pos`,
  `normLapGapFromOne_sq_eq_sInf_of_degree_pos`,
  `Connected.isLeast_normLapGapRayleigh_of_two_le`,
  `Connected.normLapGapFromOne_sq_eq_sInf_of_two_le`,
  `Connected.isLeast_normLapGapRayleigh`,
  `Connected.normLapGapFromOne_sq_eq_sInf`,
  `exists_eigenfunction_normLapGapFromOne`,
  `normLapGapNum_eq_of_rwNormLap_eq_one_sub_smul`,
  `normLapGapRayleigh_eq_sq_of_rwNormLap_eq_one_sub_smul`.
- **Parameterized Rayleigh and symmetric-difference bounds**:
  `mul_normLapGapDen_le_normLapGapNum`,
  `Connected.mul_normLapGapDen_le_normLapGapNum`,
  `mul_normLapGapDen_lt_normLapGapNum`,
  `Connected.mul_normLapGapDen_lt_normLapGapNum`,
  `normLapGapDen_single_one`, `normLapGapNum_single_one`,
  `normLapGapDen_single_sub_single`, `normLapGapNum_single_sub_single`,
  `symmDiff_neighborFinset_nonempty_of_lt_normLapGapFromOne`,
  `two_mul_sq_mul_card_inter_lt_sum_symmDiff_of_lt_normLapGapFromOne`,
  `two_mul_sq_lt_sum_symmDiff_of_lt_normLapGapFromOne`,
  `symmDiff_neighborFinset_nonempty_of_le_normLapGapFromOne`,
  `two_mul_sq_mul_card_inter_le_sum_symmDiff_of_le_normLapGapFromOne`,
  `two_mul_sq_le_sum_symmDiff_of_le_normLapGapFromOne`.

## Source correspondence

Corresponds to `arXiv:2110.08751v5` (`Gap1.tex`):
- Section 1 (line 86, `K₂` gap) and Section 2 (``, lines 95–98, spectral gap `ε`
  and duplicate-vertex remark): `normLapGapFromOne` and its structural/component/twin
  API, `normLapGapFromOne_top_fin_two`,
  `normLapGapFromOne_eq_zero_of_neighborSet_eq`.
- Section 2, Proposition 2 (``, lines 158–171):
  `maxNormLapDistFromOne` and `Connected.maxNormLapDistFromOne_*`.
- Section 2, Lemma 3 (``, lines 175–197) and Section 3.2.3 (lines 993–1040,
  gap-achieving eigenfunctions on induced subgraphs): `normLapGapNum`,
  `normLapGapDen`, `normLapGapRayleigh`,
  `one_sub_normLapMatrix_sq_apply`,
  `isLeast_normLapGapRayleigh_of_degree_pos`,
  `Connected.isLeast_normLapGapRayleigh`,
  `exists_eigenfunction_normLapGapFromOne`.
- Section 3.1 (``, `\eqref{eq:important}`, Lemma 8 ``
  `\eqref{eq:repeat-key}`) and Section 3.2 (``, `\eqref{eq:important-equa}`,
  Lemma 15 `\eqref{eq:repeat-key-opti}`, Lemma 17 `\eqref{eq:important-equa-d}` and
  `\eqref{eq:repeat-key-opti-d}`): `mul_normLapGapDen_le_normLapGapNum`,
  `mul_normLapGapDen_lt_normLapGapNum`, and the `symmDiff_neighborFinset_*` /
  `two_mul_sq_*_sum_symmDiff_*` family.

## Implementation notes

- Lemma 3 (``, line 176) writes "For any graph `Γ`" under the section's standing
  hypothesis (line 90) that `Γ` is finite, simple, and connected on `N ≥ 3` vertices; its proof
  conjugates by `D^{1/2}` and `D^{-1/2}`, which requires `deg w > 0` for all `w ∈ V` (and `V`
  nonempty so the minimum over `f ≠ 0` is non-vacuous). We formalize both the general
  positive-degree statement (`hdeg : ∀ w, 0 < G.degree w`, `[Nonempty V]`) and the connected
  statements for `2 ≤ Fintype.card V` and `3 ≤ Fintype.card V`.
- In the duplicate-vertex remark (line 97, "vertices that have the same neighbours"), `1` is an
  eigenvalue whenever two distinct vertices `u ≠ v` share a nonempty neighborhood (`0 < G.degree u`,
  automatic for connected graphs on `|V| ≥ 2` vertices; on `K̄₂`, both isolated vertices have empty
  neighborhood and `ε = 1`).
- In Lemma 8 (``, lines 269–278), "Given two vertices `u` and `v`" implicitly
  means distinct vertices `u ≠ v` so that `f(v) = 1`, `f(u) = -1` is well-defined (`u = v` has
  empty symmetric difference).

## Formalization Notes

None.
-/

@[expose] public section

open Finset Matrix
open scoped InnerProductSpace symmDiff

namespace Papers.arxiv_2110_08751

open SimpleGraph

/-! ### 1. Spectral Gap from `1` (`normLapGapFromOne`) -/

section NormLapGapFromOne

variable {V : Type*} [Fintype V]

/-- The spectral gap `ε(G) = min_i |1 - λ_i|` of the normalized Laplacian spectrum of a finite
simple graph `G` from the value `1`, evaluating to `0` when `V` is empty. -/
noncomputable def normLapGapFromOne (G : SimpleGraph V) : ℝ :=
  if h : (Finset.univ : Finset (Fin (Fintype.card V))).Nonempty then
    Finset.univ.inf' h fun i ↦ |1 - G.ascNormLapEigenvalue i|
  else 0

/-- Definitional expansion of `normLapGapFromOne`. -/
theorem normLapGapFromOne_def (G : SimpleGraph V) :
    (normLapGapFromOne G) =
      if h : (Finset.univ : Finset (Fin (Fintype.card V))).Nonempty then
        Finset.univ.inf' h fun i ↦ |1 - G.ascNormLapEigenvalue i|
      else 0 :=
  rfl

@[simp, grind =]
theorem normLapGapFromOne_eq_inf' [Nonempty V] (G : SimpleGraph V) :
    (normLapGapFromOne G) =
      Finset.univ.inf' Finset.univ_nonempty fun i ↦ |1 - G.ascNormLapEigenvalue i| := by
  simp [normLapGapFromOne_def, Finset.univ_nonempty]

/-- On an empty vertex type, `normLapGapFromOne` evaluates to `0`. -/
@[simp]
theorem normLapGapFromOne_isEmpty [IsEmpty V] (G : SimpleGraph V) :
    (normLapGapFromOne G) = 0 := by
  simp [normLapGapFromOne_def]

/-- The normalized Laplacian spectral gap from `1` is nonnegative for every finite simple graph. -/
theorem normLapGapFromOne_nonneg (G : SimpleGraph V) : 0 ≤ (normLapGapFromOne G) := by
  rw [normLapGapFromOne_def]
  split_ifs with h
  · exact Finset.le_inf' h _ fun _ _ ↦ abs_nonneg _
  · exact le_rfl

/-- Every ascending normalized Laplacian eigenvalue `λ_i` satisfies
`G.normLapGapFromOne ≤ |1 - λ_i|`. -/
theorem normLapGapFromOne_le_abs_one_sub (G : SimpleGraph V) (i : Fin (Fintype.card V)) :
    (normLapGapFromOne G) ≤ |1 - G.ascNormLapEigenvalue i| := by
  have : Nonempty V := Fintype.card_pos_iff.mp i.pos
  rw [normLapGapFromOne_eq_inf' G]
  exact Finset.inf'_le _ (Finset.mem_univ i)

/-- Every `μ` in the normalized Laplacian spectrum `Set.range G.ascNormLapEigenvalue` satisfies
`G.normLapGapFromOne ≤ |1 - μ|`. -/
theorem normLapGapFromOne_le_of_mem_range {G : SimpleGraph V} {μ : ℝ}
    (hμ : μ ∈ Set.range G.ascNormLapEigenvalue) :
    (normLapGapFromOne G) ≤ |1 - μ| := by
  obtain ⟨i, rfl⟩ := hμ
  exact (normLapGapFromOne_le_abs_one_sub G) i

/-- On any nonempty finite vertex set, `G.normLapGapFromOne` is attained by `|1 - λ_i|` at some
index `i : Fin (Fintype.card V)`. -/
theorem exists_ascNormLapEigenvalue_abs_one_sub_eq [Nonempty V] (G : SimpleGraph V) :
    ∃ i : Fin (Fintype.card V), |1 - G.ascNormLapEigenvalue i| = (normLapGapFromOne G) := by
  rw [normLapGapFromOne_eq_inf' G]
  obtain ⟨i, _, hi⟩ :=
    Finset.exists_mem_eq_inf' Finset.univ_nonempty fun i ↦ |1 - G.ascNormLapEigenvalue i|
  exact ⟨i, hi.symm⟩

/-- Isomorphic finite simple graphs have equal normalized Laplacian spectral gap from `1`. -/
theorem Iso.normLapGapFromOne_eq {W : Type*} [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) :
    (normLapGapFromOne G) = (normLapGapFromOne H) := by
  rcases isEmpty_or_nonempty V with hV | hV
  · have : IsEmpty W := e.toEquiv.symm.isEmpty
    simp
  · have : Nonempty W := Nonempty.map e.toEquiv hV
    let c := finCongr (Fintype.card_congr e.toEquiv).symm
    refine le_antisymm ?_ ?_
    · rw [normLapGapFromOne_eq_inf' H]
      refine Finset.le_inf' _ _ fun j _ ↦ ?_
      rw [e.ascNormLapEigenvalue_eq, Function.comp_apply]
      exact (normLapGapFromOne_le_abs_one_sub G) (c j)
    · rw [normLapGapFromOne_eq_inf' G]
      refine Finset.le_inf' _ _ fun i _ ↦ ?_
      have hi : G.ascNormLapEigenvalue i = H.ascNormLapEigenvalue (c.symm i) := by
        rw [e.ascNormLapEigenvalue_eq, Function.comp_apply, Equiv.apply_symm_apply]
      rw [hi]
      exact (normLapGapFromOne_le_abs_one_sub H) (c.symm i)

/-- Finite simple graphs with equal normalized Laplacian characteristic polynomials have equal
spectral gap from `1`. -/
theorem normLapGapFromOne_eq_of_charpoly_eq {W : Type*} [Fintype W] [DecidableEq V]
    [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj]
    [DecidableRel H.Adj] (h : G.normLapMatrix.charpoly = H.normLapMatrix.charpoly) :
    (normLapGapFromOne G) = (normLapGapFromOne H) := by
  have hcard : Fintype.card V = Fintype.card W := by
    simpa [Matrix.charpoly_natDegree_eq_dim] using congrArg Polynomial.natDegree h
  rcases isEmpty_or_nonempty V with hV | hV
  · have hW0 : Fintype.card W = 0 := hcard ▸ Fintype.card_eq_zero
    have : IsEmpty W := Fintype.card_eq_zero_iff.mp hW0
    simp
  · have : Nonempty W := Fintype.card_pos_iff.mp (hcard ▸ Fintype.card_pos)
    have hlist :
        List.ofFn H.isHermitian_normLapMatrix.eigenvalues₀ =
          List.ofFn G.isHermitian_normLapMatrix.eigenvalues₀ := by
      rw [← H.isHermitian_normLapMatrix.sort_roots_charpoly_eq_eigenvalues₀,
        ← G.isHermitian_normLapMatrix.sort_roots_charpoly_eq_eigenvalues₀, h]
    let c : Fin (Fintype.card W) ≃ Fin (Fintype.card V) := finCongr hcard.symm
    have heig : ∀ j : Fin (Fintype.card W),
        H.ascNormLapEigenvalue j = G.ascNormLapEigenvalue (c j) := fun j ↦ by
      rw [ascNormLapEigenvalue_apply, ascNormLapEigenvalue_apply]
      have hk : j.rev.val = (c j).rev.val := by simp [c, hcard]
      have hget := congrArg (fun l : List ℝ ↦ l[j.rev.val]?) hlist
      have hlt : j.rev.val < Fintype.card V := hk ▸ (c j).rev.isLt
      simp only [List.getElem?_ofFn, j.rev.isLt, hlt, ↓reduceDIte, Option.some.injEq] at hget
      exact hget.trans (congrArg G.isHermitian_normLapMatrix.eigenvalues₀ (Fin.ext hk))
    refine le_antisymm ?_ ?_
    · rw [normLapGapFromOne_eq_inf' H]
      exact Finset.le_inf' _ _ fun j _ ↦ heig j ▸ (normLapGapFromOne_le_abs_one_sub G) (c j)
    · rw [normLapGapFromOne_eq_inf' G]
      refine Finset.le_inf' _ _ fun i _ ↦ ?_
      have hi : G.ascNormLapEigenvalue i = H.ascNormLapEigenvalue (c.symm i) := by
        rw [heig (c.symm i), Equiv.apply_symm_apply]
      exact hi ▸ (normLapGapFromOne_le_abs_one_sub H) (c.symm i)

/-- On any nonempty finite graph `G`, `G.normLapGapFromOne` equals the minimum of
`(G.induce c.supp).normLapGapFromOne` over the connected components `c : G.ConnectedComponent`. -/
theorem normLapGapFromOne_eq_inf'_connectedComponent [Nonempty V] (G : SimpleGraph V)
    [Fintype G.ConnectedComponent] [∀ c : G.ConnectedComponent, Fintype c.supp] :
    (normLapGapFromOne G) =
      Finset.univ.inf' Finset.univ_nonempty
        fun c : G.ConnectedComponent ↦ normLapGapFromOne (G.induce c.supp) := by
  refine le_antisymm ?_ ?_
  · refine Finset.le_inf' _ _ fun c _ ↦ ?_
    have : Nonempty c.supp := c.nonempty_supp.to_subtype
    obtain ⟨j, hj⟩ := exists_ascNormLapEigenvalue_abs_one_sub_eq (G.induce c.supp)
    have hmem : (G.induce c.supp).ascNormLapEigenvalue j ∈ Set.range G.ascNormLapEigenvalue :=
      (G.mem_range_ascNormLapEigenvalue_iff_exists_connectedComponent _).mpr ⟨c, j, rfl⟩
    exact hj ▸ normLapGapFromOne_le_of_mem_range hmem
  · obtain ⟨i, hi⟩ := (exists_ascNormLapEigenvalue_abs_one_sub_eq G)
    obtain ⟨c, hc⟩ :=
      (G.mem_range_ascNormLapEigenvalue_iff_exists_connectedComponent _).mp ⟨i, rfl⟩
    calc Finset.univ.inf' Finset.univ_nonempty
            (fun c' : G.ConnectedComponent ↦ normLapGapFromOne (G.induce c'.supp))
        ≤ normLapGapFromOne (G.induce c.supp) := Finset.inf'_le _ (Finset.mem_univ c)
      _ ≤ |1 - G.ascNormLapEigenvalue i| := normLapGapFromOne_le_of_mem_range hc
      _ = (normLapGapFromOne G) := hi

/-- For the complete graph `K₂` on two vertices, the normalized Laplacian eigenvalues are `0` and
`2`, so the spectral gap from `1` equals `1`. -/
theorem normLapGapFromOne_top_fin_two :
    normLapGapFromOne (⊤ : SimpleGraph (Fin 2)) = 1 := by
  have h0 : (⊤ : SimpleGraph (Fin 2)).ascNormLapEigenvalue 0 = 0 :=
    (⊤ : SimpleGraph (Fin 2)).ascNormLapEigenvalue_zero
  have h1 : (⊤ : SimpleGraph (Fin 2)).ascNormLapEigenvalue 1 = 2 := by
    have h := ascNormLapEigenvalue_top_of_ne_zero (V := Fin 2)
      (i := (1 : Fin (Fintype.card (Fin 2)))) (by decide)
    norm_num at h ⊢
    exact h
  refine le_antisymm ?_ ?_
  · calc normLapGapFromOne (⊤ : SimpleGraph (Fin 2))
        ≤ |1 - (⊤ : SimpleGraph (Fin 2)).ascNormLapEigenvalue 0| :=
          normLapGapFromOne_le_abs_one_sub (⊤ : SimpleGraph (Fin 2)) 0
      _ = 1 := by rw [h0]; norm_num
  · rw [normLapGapFromOne_eq_inf' (⊤ : SimpleGraph (Fin 2))]
    refine Finset.le_inf' _ _ fun i _ ↦ ?_
    let c : Fin 2 ≃ Fin (Fintype.card (Fin 2)) := finCongr (Fintype.card_fin 2).symm
    obtain ⟨k, rfl⟩ := c.surjective i
    fin_cases k
    · change 1 ≤ |1 - (⊤ : SimpleGraph (Fin 2)).ascNormLapEigenvalue 0|
      rw [h0]; norm_num
    · change 1 ≤ |1 - (⊤ : SimpleGraph (Fin 2)).ascNormLapEigenvalue 1|
      rw [h1]; norm_num

/-- If a finite simple graph `G` has two distinct non-isolated duplicate vertices `u ≠ v` with the
same open neighborhood (`G.neighborSet u = G.neighborSet v`), then `1` is an eigenvalue of
`G.normLapMatrix` (with eigenvector `e_u - e_v`) and `G.normLapGapFromOne = 0`. -/
theorem normLapGapFromOne_eq_zero_of_neighborSet_eq {G : SimpleGraph V} [DecidableRel G.Adj]
    {u v : V} (huv : u ≠ v) (hdu : 0 < G.degree u) (hnb : G.neighborSet u = G.neighborSet v) :
    (normLapGapFromOne G) = 0 := by
  let _ := Classical.decEq V
  have hdeg_eq : G.degree u = G.degree v := by
    rw [← G.card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree]
    congr 1
    ext w
    simp [mem_neighborFinset, ← mem_neighborSet, hnb]
  have hdv : 0 < G.degree v := hdeg_eq ▸ hdu
  have hnadj : ¬ G.Adj u v := by
    intro hadj
    have hv_in : v ∈ G.neighborSet v := hnb ▸ hadj
    exact G.loopless.irrefl v hv_in
  let y : V → ℝ := Pi.single u 1 - Pi.single v 1
  have hy0 : y ≠ 0 := by
    intro h0
    have hu := congr_fun h0 u
    simp [y, huv] at hu
  have heig : G.normLapMatrix *ᵥ y = (1 : ℝ) • y := by
    rw [one_smul]
    ext w
    have hmul : (G.normLapMatrix *ᵥ y) w = G.normLapMatrix w u - G.normLapMatrix w v := by
      simp [y, Matrix.mulVec_sub, Matrix.mulVec_single]
    rw [hmul]
    by_cases hwu : w = u
    · subst hwu
      rw [normLapMatrix_apply_self_of_degree_pos G hdu,
        normLapMatrix_apply_of_ne_not_adj G huv hnadj]
      simp [y, huv]
    · by_cases hwv : w = v
      · subst hwv
        have hnadj' : ¬ G.Adj w u := fun h ↦ hnadj h.symm
        rw [normLapMatrix_apply_of_ne_not_adj G huv.symm hnadj',
          normLapMatrix_apply_self_of_degree_pos G hdv]
        simp [y, huv.symm]
      · have hadj_iff : G.Adj w u ↔ G.Adj w v := by
          rw [G.adj_comm w u, G.adj_comm w v, ← mem_neighborSet, ← mem_neighborSet, hnb]
        by_cases hadj : G.Adj w u
        · have hadj' : G.Adj w v := hadj_iff.mp hadj
          rw [normLapMatrix_apply_of_adj G hadj, normLapMatrix_apply_of_adj G hadj', hdeg_eq,
            sub_self]
          simp [y, hwu, hwv]
        · have hnadj' : ¬ G.Adj w v := fun h ↦ hadj (hadj_iff.mpr h)
          rw [normLapMatrix_apply_of_ne_not_adj G hwu hadj,
            normLapMatrix_apply_of_ne_not_adj G hwv hnadj', sub_zero]
          simp [y, hwu, hwv]
  have h1_mem : (1 : ℝ) ∈ Set.range G.ascNormLapEigenvalue :=
    (G.mem_range_ascNormLapEigenvalue_iff 1).mpr ⟨y, hy0, heig⟩
  have hle : (normLapGapFromOne G) ≤ 0 := by
    simpa using normLapGapFromOne_le_of_mem_range h1_mem
  exact le_antisymm hle (normLapGapFromOne_nonneg G)

private lemma connected_degree_pos [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) (v : V) : 0 < G.degree v := by
  obtain ⟨w, hw⟩ := exists_ne v
  obtain ⟨p⟩ := hG.preconnected v w
  cases p with
  | nil => exact absurd rfl hw
  | cons hadj _ =>
    rw [← G.card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨_, (G.mem_neighborFinset _ _).mpr hadj⟩

/-- On a connected finite simple graph, any pair of distinct vertices sharing the same open
neighborhood forces `G.normLapGapFromOne = 0`. -/
theorem Connected.normLapGapFromOne_eq_zero_of_neighborSet_eq {G : SimpleGraph V}
    (hG : G.Connected) {u v : V} (huv : u ≠ v) (hnb : G.neighborSet u = G.neighborSet v) :
    (normLapGapFromOne G) = 0 := by
  let _ := Classical.decRel G.Adj
  have : Nontrivial V := ⟨⟨u, v, huv⟩⟩
  exact arxiv_2110_08751.normLapGapFromOne_eq_zero_of_neighborSet_eq huv
    (connected_degree_pos hG u) hnb

end NormLapGapFromOne

/-! ### 2. Maximum Non-Harmonic Distance from `1` (`maxNormLapDistFromOne`) -/

section MaxNormLapDistFromOne

variable {V : Type*} [Fintype V]

/-- The maximum distance `max_{i ≠ 0} |λ_i - 1|` from `1` among the non-initial ascending
normalized Laplacian eigenvalues of `G` (evaluating to `0` when `Fintype.card V ≤ 1`). -/
noncomputable def maxNormLapDistFromOne (G : SimpleGraph V) : ℝ :=
  let S := Finset.univ.filter fun i : Fin (Fintype.card V) ↦ (i : ℕ) ≠ 0
  if h : S.Nonempty then
    S.sup' h fun i ↦ |G.ascNormLapEigenvalue i - 1|
  else 0

/-- Definitional expansion of `maxNormLapDistFromOne`. -/
theorem maxNormLapDistFromOne_def (G : SimpleGraph V) :
    (maxNormLapDistFromOne G) =
      if h : (Finset.univ.filter fun i : Fin (Fintype.card V) ↦ (i : ℕ) ≠ 0).Nonempty then
        (Finset.univ.filter fun i : Fin (Fintype.card V) ↦ (i : ℕ) ≠ 0).sup' h
          fun i ↦ |G.ascNormLapEigenvalue i - 1|
      else 0 :=
  rfl

@[simp, grind =]
theorem maxNormLapDistFromOne_eq_sup' [Nontrivial V] (G : SimpleGraph V) :
    (maxNormLapDistFromOne G) =
      (Finset.univ.filter fun i : Fin (Fintype.card V) ↦ (i : ℕ) ≠ 0).sup'
        ⟨⟨1, Fintype.one_lt_card⟩, by simp⟩
        fun i ↦ |G.ascNormLapEigenvalue i - 1| := by
  rw [maxNormLapDistFromOne_def]
  split_ifs with h
  · rfl
  · exfalso
    exact h ⟨⟨1, Fintype.one_lt_card⟩, by simp⟩

/-- For every finite simple graph `G`, `G.maxNormLapDistFromOne ≤ 1`. -/
theorem maxNormLapDistFromOne_le_one (G : SimpleGraph V) : (maxNormLapDistFromOne G) ≤ 1 := by
  rw [maxNormLapDistFromOne_def]
  split_ifs with h
  · refine Finset.sup'_le h _ fun i _ ↦ abs_le.mpr ⟨?_, ?_⟩
    · linarith [G.ascNormLapEigenvalue_nonneg i]
    · linarith [G.ascNormLapEigenvalue_le_two i]
  · norm_num

private lemma filter_ne_zero_eq_erase_zero [Nonempty V] :
    (Finset.univ.filter fun i : Fin (Fintype.card V) ↦ (i : ℕ) ≠ 0) =
      Finset.univ.erase ⟨0, Fintype.card_pos⟩ := by
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq, Fin.ext_iff,
    and_true]

private lemma sum_ascNormLapEigenvalue_sub_one_filter [Nontrivial V] {G : SimpleGraph V}
    (hG : G.Connected) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card V) ↦ (i : ℕ) ≠ 0),
        (G.ascNormLapEigenvalue i - 1) = 1 := by
  let i₀ : Fin (Fintype.card V) := ⟨0, Fintype.card_pos⟩
  rw [filter_ne_zero_eq_erase_zero, Finset.sum_sub_distrib]
  have hsum := hG.sum_ascNormLapEigenvalue
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), G.ascNormLapEigenvalue_zero, zero_add]
    at hsum
  have hcard : #(Finset.univ.erase i₀) = Fintype.card V - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin]
  rw [hsum, Finset.sum_const, hcard, nsmul_eq_mul, mul_one, Nat.cast_sub Fintype.card_pos,
    Nat.cast_one]
  ring

/-- For any connected graph `G` on a nontrivial finite vertex set `V`,
`1 / (|V| - 1) ≤ G.maxNormLapDistFromOne`. -/
theorem Connected.one_div_card_sub_one_le_maxNormLapDistFromOne [Nontrivial V]
    {G : SimpleGraph V} (hG : G.Connected) :
    1 / ((Fintype.card V : ℝ) - 1) ≤ (maxNormLapDistFromOne G) := by
  let S := Finset.univ.filter fun i : Fin (Fintype.card V) ↦ (i : ℕ) ≠ 0
  have hS_card : (#S : ℝ) = (Fintype.card V : ℝ) - 1 := by
    dsimp only [S]
    rw [filter_ne_zero_eq_erase_zero, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin, Nat.cast_sub Fintype.card_pos, Nat.cast_one]
  have hnm1_pos : (0 : ℝ) < (Fintype.card V : ℝ) - 1 := by
    have : (1 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.one_lt_card (α := V)
    linarith
  have h1_le : (1 : ℝ) ≤ ((Fintype.card V : ℝ) - 1) * (maxNormLapDistFromOne G) := by
    calc (1 : ℝ)
        = ∑ i ∈ S, (G.ascNormLapEigenvalue i - 1) :=
          (sum_ascNormLapEigenvalue_sub_one_filter hG).symm
      _ ≤ ∑ i ∈ S, |G.ascNormLapEigenvalue i - 1| := Finset.sum_le_sum fun i _ ↦ le_abs_self _
      _ ≤ ∑ _i ∈ S, (maxNormLapDistFromOne G) := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          rw [maxNormLapDistFromOne_eq_sup' G]
          exact Finset.le_sup' (fun j ↦ |G.ascNormLapEigenvalue j - 1|) hi
      _ = ((Fintype.card V : ℝ) - 1) * (maxNormLapDistFromOne G) := by
          rw [Finset.sum_const, nsmul_eq_mul, hS_card]
  exact (div_le_iff₀' hnm1_pos).mpr h1_le

/-- For any connected graph `G` on a nontrivial finite vertex set `V`,
`G.maxNormLapDistFromOne ≤ 1`. -/
theorem Connected.maxNormLapDistFromOne_le_one [Nontrivial V] {G : SimpleGraph V}
    (hG : G.Connected) :
    (maxNormLapDistFromOne G) ≤ 1 := by
  have hpos1 : 0 < G.ascNormLapEigenvalue ⟨1, Fintype.one_lt_card⟩ :=
    G.ascNormLapEigenvalue_one_pos_iff_connected.mpr hG
  rw [maxNormLapDistFromOne_eq_sup' G]
  refine Finset.sup'_le _ _ fun i hi ↦ ?_
  have h1le : (⟨1, Fintype.one_lt_card⟩ : Fin (Fintype.card V)) ≤ i := by
    have hi0 : (i : ℕ) ≠ 0 := (Finset.mem_filter.mp hi).2
    change 1 ≤ i.val; omega
  exact abs_le.mpr ⟨by linarith [G.ascNormLapEigenvalue_mono h1le],
    by linarith [G.ascNormLapEigenvalue_le_two i]⟩

/-- For a connected graph `G` on a nontrivial finite vertex set `V`,
`G.maxNormLapDistFromOne = 1 / (|V| - 1)` if and only if `G = ⊤`. -/
theorem Connected.maxNormLapDistFromOne_eq_one_div_card_sub_one_iff [Nontrivial V]
    {G : SimpleGraph V} (hG : G.Connected) :
    (maxNormLapDistFromOne G) = 1 / ((Fintype.card V : ℝ) - 1) ↔ G = ⊤ := by
  let S := Finset.univ.filter fun i : Fin (Fintype.card V) ↦ (i : ℕ) ≠ 0
  have hnm1_pos : (0 : ℝ) < (Fintype.card V : ℝ) - 1 := by
    have : (1 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.one_lt_card (α := V)
    linarith
  constructor
  · intro heq
    rw [← hG.forall_ascNormLapEigenvalue_eq_div_iff_eq_top]
    have hle_each : ∀ i ∈ S,
        0 ≤ 1 / ((Fintype.card V : ℝ) - 1) - (G.ascNormLapEigenvalue i - 1) := by
      intro i hi
      have hsup : |G.ascNormLapEigenvalue i - 1| ≤ (maxNormLapDistFromOne G) := by
        rw [maxNormLapDistFromOne_eq_sup' G]
        exact Finset.le_sup' (fun j ↦ |G.ascNormLapEigenvalue j - 1|) hi
      linarith [le_abs_self (G.ascNormLapEigenvalue i - 1)]
    have hsum_zero :
        ∑ i ∈ S, (1 / ((Fintype.card V : ℝ) - 1) - (G.ascNormLapEigenvalue i - 1)) = 0 := by
      have hS_card : (#S : ℝ) = (Fintype.card V : ℝ) - 1 := by
        dsimp only [S]
        rw [filter_ne_zero_eq_erase_zero, Finset.card_erase_of_mem (Finset.mem_univ _),
          Finset.card_univ, Fintype.card_fin, Nat.cast_sub Fintype.card_pos, Nat.cast_one]
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hS_card,
        sum_ascNormLapEigenvalue_sub_one_filter hG, mul_one_div_cancel hnm1_pos.ne', sub_self]
    have hall_zero := (Finset.sum_eq_zero_iff_of_nonneg hle_each).mp hsum_zero
    intro i hi
    have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, fun h0 ↦ hi (Fin.ext h0)⟩
    have hi_eq := hall_zero i hiS
    field_simp [hnm1_pos.ne'] at hi_eq ⊢
    linarith
  · rintro rfl
    rw [maxNormLapDistFromOne_eq_sup' (⊤ : SimpleGraph V)]
    have hterm : ∀ i ∈ S,
        |(⊤ : SimpleGraph V).ascNormLapEigenvalue i - 1| = 1 / ((Fintype.card V : ℝ) - 1) := by
      intro i hi
      have hi0 : i ≠ ⟨0, Fintype.card_pos⟩ :=
        fun h ↦ (Finset.mem_filter.mp hi).2 (congrArg Fin.val h)
      rw [ascNormLapEigenvalue_top_of_ne_zero hi0]
      have hsub :
          (Fintype.card V : ℝ) / ((Fintype.card V : ℝ) - 1) - 1 =
            1 / ((Fintype.card V : ℝ) - 1) := by
        field_simp [hnm1_pos.ne']; ring
      rw [hsub, abs_of_pos (one_div_pos.mpr hnm1_pos)]
    refine le_antisymm (Finset.sup'_le _ _ fun i hi ↦ (hterm i hi).le) ?_
    have hi₁ : (⟨1, Fintype.one_lt_card⟩ : Fin (Fintype.card V)) ∈ S := by simp [S]
    exact (hterm _ hi₁).symm.le.trans
      (Finset.le_sup' (fun j ↦ |(⊤ : SimpleGraph V).ascNormLapEigenvalue j - 1|) hi₁)

/-- For a connected graph `G` on a nontrivial finite vertex set `V`,
`G.maxNormLapDistFromOne = 1` if and only if `G.IsBipartite`. -/
theorem Connected.maxNormLapDistFromOne_eq_one_iff [Nontrivial V] {G : SimpleGraph V}
    (hG : G.Connected) :
    (maxNormLapDistFromOne G) = 1 ↔ G.IsBipartite := by
  let S := Finset.univ.filter fun i : Fin (Fintype.card V) ↦ (i : ℕ) ≠ 0
  let lastIdx : Fin (Fintype.card V) :=
    ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  have hlast_mem : lastIdx ∈ S := by
    have hn2 : 2 ≤ Fintype.card V := Fintype.one_lt_card
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, lastIdx]
    omega
  constructor
  · intro heq
    rw [maxNormLapDistFromOne_eq_sup' G] at heq
    obtain ⟨i, hiS, hi_eq⟩ :=
      Finset.exists_mem_eq_sup' (s := S) ⟨⟨1, Fintype.one_lt_card⟩, by simp [S]⟩
        (fun j ↦ |G.ascNormLapEigenvalue j - 1|)
    rw [heq] at hi_eq
    have hpos1 : 0 < G.ascNormLapEigenvalue ⟨1, Fintype.one_lt_card⟩ :=
      G.ascNormLapEigenvalue_one_pos_iff_connected.mpr hG
    have h1le : (⟨1, Fintype.one_lt_card⟩ : Fin (Fintype.card V)) ≤ i := by
      have hi0 : (i : ℕ) ≠ 0 := (Finset.mem_filter.mp hiS).2
      change 1 ≤ i.val; omega
    have hi_pos : 0 < G.ascNormLapEigenvalue i :=
      hpos1.trans_le (G.ascNormLapEigenvalue_mono h1le)
    have hi_two : G.ascNormLapEigenvalue i = 2 := by
      rcases eq_or_eq_neg_of_abs_eq hi_eq.symm with h1 | h2 <;> linarith
    have hi_le_last : i ≤ lastIdx := by change i.val ≤ Fintype.card V - 1; omega
    have hlast_two : G.ascNormLapEigenvalue lastIdx = 2 :=
      le_antisymm (G.ascNormLapEigenvalue_le_two lastIdx)
        (hi_two ▸ G.ascNormLapEigenvalue_mono hi_le_last)
    exact hG.ascNormLapEigenvalue_last_eq_two_iff_isBipartite.mp hlast_two
  · intro hbip
    have hlast_two : G.ascNormLapEigenvalue lastIdx = 2 :=
      hG.ascNormLapEigenvalue_last_eq_two_iff_isBipartite.mpr hbip
    refine le_antisymm (maxNormLapDistFromOne_le_one hG) ?_
    rw [maxNormLapDistFromOne_eq_sup' G]
    have hval : |G.ascNormLapEigenvalue lastIdx - 1| = 1 := by rw [hlast_two]; norm_num
    exact hval.symm.le.trans
      (Finset.le_sup' (fun j ↦ |G.ascNormLapEigenvalue j - 1|) hlast_mem)

/-- Cardinality-binder form of `Connected.one_div_card_sub_one_le_maxNormLapDistFromOne` for
`2 ≤ Fintype.card V`. -/
theorem Connected.one_div_card_sub_one_le_maxNormLapDistFromOne_of_two_le {G : SimpleGraph V}
    (hG : G.Connected) (hN : 2 ≤ Fintype.card V) :
    1 / ((Fintype.card V : ℝ) - 1) ≤ (maxNormLapDistFromOne G) := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp hN
  exact (Connected.one_div_card_sub_one_le_maxNormLapDistFromOne hG)

/-- Cardinality-binder form of `Connected.maxNormLapDistFromOne_le_one` for `2 ≤ Fintype.card V`. -/
theorem Connected.maxNormLapDistFromOne_le_one_of_two_le {G : SimpleGraph V}
    (hG : G.Connected) (hN : 2 ≤ Fintype.card V) :
    (maxNormLapDistFromOne G) ≤ 1 := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp hN
  exact (maxNormLapDistFromOne_le_one hG)

/-- Cardinality-binder form of `Connected.maxNormLapDistFromOne_eq_one_div_card_sub_one_iff` for
`2 ≤ Fintype.card V`. -/
theorem Connected.maxNormLapDistFromOne_eq_one_div_card_sub_one_iff_of_two_le {G : SimpleGraph V}
    (hG : G.Connected) (hN : 2 ≤ Fintype.card V) :
    (maxNormLapDistFromOne G) = 1 / ((Fintype.card V : ℝ) - 1) ↔ G = ⊤ := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp hN
  exact (Connected.maxNormLapDistFromOne_eq_one_div_card_sub_one_iff hG)

/-- Cardinality-binder form of `Connected.maxNormLapDistFromOne_eq_one_iff` for
`2 ≤ Fintype.card V`. -/
theorem Connected.maxNormLapDistFromOne_eq_one_iff_of_two_le {G : SimpleGraph V}
    (hG : G.Connected) (hN : 2 ≤ Fintype.card V) :
    (maxNormLapDistFromOne G) = 1 ↔ G.IsBipartite := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp hN
  exact (Connected.maxNormLapDistFromOne_eq_one_iff hG)

/-- Combined sharp bounds and equality characterizations for `G.maxNormLapDistFromOne` on any
connected graph `G` with `2 ≤ Fintype.card V`. -/
theorem Connected.maxNormLapDistFromOne_bounds_and_eq_iff {G : SimpleGraph V}
    (hG : G.Connected) (hN : 2 ≤ Fintype.card V) :
    1 / ((Fintype.card V : ℝ) - 1) ≤ (maxNormLapDistFromOne G) ∧
      (maxNormLapDistFromOne G) ≤ 1 ∧
      ((maxNormLapDistFromOne G) = 1 / ((Fintype.card V : ℝ) - 1) ↔ G = ⊤) ∧
      ((maxNormLapDistFromOne G) = 1 ↔ G.IsBipartite) :=
  ⟨(Connected.one_div_card_sub_one_le_maxNormLapDistFromOne_of_two_le hG) hN,
    (Connected.maxNormLapDistFromOne_le_one_of_two_le hG) hN,
    (Connected.maxNormLapDistFromOne_eq_one_div_card_sub_one_iff_of_two_le hG) hN,
    (Connected.maxNormLapDistFromOne_eq_one_iff_of_two_le hG) hN⟩

end MaxNormLapDistFromOne

/-! ### 3. Variational Rayleigh Formula for `ε²` and Gap-Achieving Eigenfunctions -/

section VariationalAndEigenfunction

variable {V : Type*} [Fintype V]

/-- Numerator `∑ w, (deg w)⁻¹ * (∑ v ∈ N(w), f v)^2` of the variational quotient for the squared
normalized Laplacian spectral gap from `1`. -/
noncomputable def normLapGapNum (G : SimpleGraph V) (f : V → ℝ) : ℝ :=
  let _ := Classical.decRel G.Adj
  ∑ w : V, (G.degree w : ℝ)⁻¹ * (∑ v ∈ G.neighborFinset w, f v) ^ 2

/-- Definitional expansion of `normLapGapNum`. -/
theorem normLapGapNum_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    (normLapGapNum G) = fun f ↦
      ∑ w : V, (G.degree w : ℝ)⁻¹ * (∑ v ∈ G.neighborFinset w, f v) ^ 2 := by
  unfold normLapGapNum; congr!

@[simp, grind =]
theorem normLapGapNum_apply (G : SimpleGraph V) [DecidableRel G.Adj] (f : V → ℝ) :
    (normLapGapNum G) f =
      ∑ w : V, (G.degree w : ℝ)⁻¹ * (∑ v ∈ G.neighborFinset w, f v) ^ 2 :=
  congr_fun ((normLapGapNum_def G)) f

/-- Degree-weighted denominator `∑ w, (deg w) * f(w)^2` of the variational quotient for the
squared normalized Laplacian spectral gap from `1`. -/
noncomputable def normLapGapDen (G : SimpleGraph V) (f : V → ℝ) : ℝ :=
  let _ := Classical.decRel G.Adj
  ∑ w : V, (G.degree w : ℝ) * f w ^ 2

/-- Definitional expansion of `normLapGapDen`. -/
theorem normLapGapDen_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    (normLapGapDen G) = fun f ↦ ∑ w : V, (G.degree w : ℝ) * f w ^ 2 := by
  unfold normLapGapDen; congr!

@[simp, grind =]
theorem normLapGapDen_apply (G : SimpleGraph V) [DecidableRel G.Adj] (f : V → ℝ) :
    (normLapGapDen G) f = ∑ w : V, (G.degree w : ℝ) * f w ^ 2 :=
  congr_fun ((normLapGapDen_def G)) f

/-- Rayleigh quotient `G.normLapGapNum f / G.normLapGapDen f` characterizing the squared normalized
Laplacian spectral gap `G.normLapGapFromOne ^ 2`. -/
noncomputable def normLapGapRayleigh (G : SimpleGraph V) (f : V → ℝ) : ℝ :=
  (normLapGapNum G) f / (normLapGapDen G) f

/-- Definitional expansion of `normLapGapRayleigh`. -/
theorem normLapGapRayleigh_def (G : SimpleGraph V) :
    (normLapGapRayleigh G) = fun f ↦ (normLapGapNum G) f / (normLapGapDen G) f :=
  rfl

@[simp, grind =]
theorem normLapGapRayleigh_apply (G : SimpleGraph V) (f : V → ℝ) :
    (normLapGapRayleigh G) f = (normLapGapNum G) f / (normLapGapDen G) f :=
  rfl

/-- `G.normLapGapNum f` is nonnegative for every `f : V → ℝ`. -/
theorem normLapGapNum_nonneg (G : SimpleGraph V) (f : V → ℝ) : 0 ≤ (normLapGapNum G) f := by
  let _ := Classical.decRel G.Adj
  rw [(normLapGapNum_apply G)]
  exact Finset.sum_nonneg fun _ _ ↦ by positivity

/-- `G.normLapGapDen f` is nonnegative for every `f : V → ℝ`. -/
theorem normLapGapDen_nonneg (G : SimpleGraph V) (f : V → ℝ) : 0 ≤ (normLapGapDen G) f := by
  let _ := Classical.decRel G.Adj
  rw [(normLapGapDen_apply G)]
  exact Finset.sum_nonneg fun _ _ ↦ by positivity

/-- When every vertex of `G` has positive degree, `G.normLapGapDen f` is strictly positive for
every nonzero function `f : V → ℝ`. -/
theorem normLapGapDen_pos_of_ne_zero {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ w : V, 0 < G.degree w) {f : V → ℝ} (hf : f ≠ 0) :
    0 < (normLapGapDen G) f := by
  obtain ⟨w₀, hw₀⟩ := Function.ne_iff.mp hf
  rw [(normLapGapDen_apply G)]
  refine Finset.sum_pos' (fun w _ ↦ by positivity) ⟨w₀, Finset.mem_univ w₀, ?_⟩
  exact mul_pos (Nat.cast_pos.mpr (hdeg w₀)) (sq_pos_of_ne_zero hw₀)

private lemma one_sub_normLapMatrix_apply [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hdeg : ∀ w : V, 0 < G.degree w) (u v : V) :
    (1 - G.normLapMatrix) u v =
      if G.Adj u v then (Real.sqrt ((G.degree u : ℝ) * G.degree v))⁻¹ else 0 := by
  rw [Matrix.sub_apply]
  by_cases huv : u = v
  · subst huv
    rw [Matrix.one_apply_eq, normLapMatrix_apply_self_of_degree_pos G (hdeg u)]
    simp
  · rw [Matrix.one_apply_ne huv, zero_sub]
    by_cases hadj : G.Adj u v
    · rw [normLapMatrix_apply_of_adj G hadj, neg_neg]
      simp [hadj]
    · rw [normLapMatrix_apply_of_ne_not_adj G huv hadj, neg_zero]
      simp [hadj]

/-- Common-neighbor entry formula for `(1 - G.normLapMatrix) ^ 2` when every vertex of `G` has
positive degree:
`((1 - G.normLapMatrix) ^ 2) u v = ∑ w ∈ N(u) ∩ N(v), (deg w * √(deg u * deg v))⁻¹`. -/
theorem one_sub_normLapMatrix_sq_apply [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ w : V, 0 < G.degree w) (u v : V) :
    (((1 : Matrix V V ℝ) - G.normLapMatrix) ^ 2) u v =
      ∑ w ∈ G.neighborFinset u ∩ G.neighborFinset v,
        ((G.degree w : ℝ) * Real.sqrt ((G.degree u : ℝ) * G.degree v))⁻¹ := by
  rw [sq, Matrix.mul_apply]
  simp_rw [one_sub_normLapMatrix_apply hdeg]
  have hfilter :
      ∑ w : V,
          (if G.Adj u w then (Real.sqrt ((G.degree u : ℝ) * G.degree w))⁻¹ else 0) *
            (if G.Adj w v then (Real.sqrt ((G.degree w : ℝ) * G.degree v))⁻¹ else 0) =
        ∑ w ∈ G.neighborFinset u ∩ G.neighborFinset v,
          (Real.sqrt ((G.degree u : ℝ) * G.degree w))⁻¹ *
            (Real.sqrt ((G.degree w : ℝ) * G.degree v))⁻¹ := by
    have hite : ∀ w : V,
        (if G.Adj u w then (Real.sqrt ((G.degree u : ℝ) * G.degree w))⁻¹ else 0) *
          (if G.Adj w v then (Real.sqrt ((G.degree w : ℝ) * G.degree v))⁻¹ else 0) =
          if G.Adj u w ∧ G.Adj w v then
            (Real.sqrt ((G.degree u : ℝ) * G.degree w))⁻¹ *
              (Real.sqrt ((G.degree w : ℝ) * G.degree v))⁻¹
          else 0 := fun w ↦ by
      by_cases huw : G.Adj u w <;> by_cases hwv : G.Adj w v <;> simp [huw, hwv]
    simp_rw [hite, ← Finset.sum_filter]
    exact Finset.sum_congr
      (by ext w; simp [Finset.mem_inter, mem_neighborFinset, G.adj_comm w v]) fun _ _ ↦ rfl
  rw [hfilter]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_mul (Nat.cast_nonneg _),
    Real.sqrt_mul (Nat.cast_nonneg _), ← mul_inv]
  congr 1
  have hsq : Real.sqrt (G.degree w) * Real.sqrt (G.degree w) = G.degree w :=
    Real.mul_self_sqrt (Nat.cast_nonneg _)
  calc (Real.sqrt (G.degree u) * Real.sqrt (G.degree w)) *
        (Real.sqrt (G.degree w) * Real.sqrt (G.degree v))
      = (Real.sqrt (G.degree w) * Real.sqrt (G.degree w)) *
          (Real.sqrt (G.degree u) * Real.sqrt (G.degree v)) := by ring
    _ = (G.degree w : ℝ) * (Real.sqrt (G.degree u) * Real.sqrt (G.degree v)) := by rw [hsq]

private lemma normLapGapDen_eq_dotProduct_sqrtDeg [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (f : V → ℝ) :
    (normLapGapDen G) f = (G.sqrtDegMatrix *ᵥ f) ⬝ᵥ (G.sqrtDegMatrix *ᵥ f) := by
  rw [(normLapGapDen_apply G)]
  simp only [dotProduct, sqrtDegMatrix_mulVec_apply]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  have hsq : Real.sqrt (G.degree w) * Real.sqrt (G.degree w) = G.degree w :=
    Real.mul_self_sqrt (Nat.cast_nonneg _)
  calc (G.degree w : ℝ) * f w ^ 2
      = (Real.sqrt (G.degree w) * Real.sqrt (G.degree w)) * (f w * f w) := by rw [hsq, sq]
    _ = (Real.sqrt (G.degree w) * f w) * (Real.sqrt (G.degree w) * f w) := by ring

private lemma one_sub_normLapMatrix_mulVec_sqrtDeg_apply [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hdeg : ∀ w : V, 0 < G.degree w) (f : V → ℝ) (w : V) :
    (((1 - G.normLapMatrix) *ᵥ (G.sqrtDegMatrix *ᵥ f)) w) =
      (Real.sqrt (G.degree w))⁻¹ * ∑ v ∈ G.neighborFinset w, f v := by
  rw [Matrix.mulVec, dotProduct]
  simp only [one_sub_normLapMatrix_apply hdeg, sqrtDegMatrix_mulVec_apply]
  have hsum :
      ∑ v : V,
          (if G.Adj w v then (Real.sqrt ((G.degree w : ℝ) * G.degree v))⁻¹ else 0) *
            (Real.sqrt (G.degree v) * f v) =
        ∑ v ∈ G.neighborFinset w,
          (Real.sqrt ((G.degree w : ℝ) * G.degree v))⁻¹ * (Real.sqrt (G.degree v) * f v) := by
    simp_rw [ite_mul, zero_mul, ← Finset.sum_filter]
    exact Finset.sum_congr (by ext v; simp [mem_neighborFinset]) fun _ _ ↦ rfl
  rw [hsum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  have hdv : Real.sqrt (G.degree v) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (hdeg v))).ne'
  rw [Real.sqrt_mul (Nat.cast_nonneg _), mul_inv, mul_assoc, inv_mul_cancel_left₀ hdv]

private lemma normLapGapNum_eq_dotProduct_one_sub_normLapMatrix [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hdeg : ∀ w : V, 0 < G.degree w) (f : V → ℝ) :
    (normLapGapNum G) f =
      ((1 - G.normLapMatrix) *ᵥ (G.sqrtDegMatrix *ᵥ f)) ⬝ᵥ
        ((1 - G.normLapMatrix) *ᵥ (G.sqrtDegMatrix *ᵥ f)) := by
  rw [(normLapGapNum_apply G)]
  simp only [dotProduct, one_sub_normLapMatrix_mulVec_sqrtDeg_apply hdeg]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  have hpos : (0 : ℝ) < G.degree w := Nat.cast_pos.mpr (hdeg w)
  have hsq : (Real.sqrt (G.degree w))⁻¹ * (Real.sqrt (G.degree w))⁻¹ = (G.degree w : ℝ)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt hpos.le]
  calc (G.degree w : ℝ)⁻¹ * (∑ v ∈ G.neighborFinset w, f v) ^ 2
      = ((Real.sqrt (G.degree w))⁻¹ * (Real.sqrt (G.degree w))⁻¹) *
          ((∑ v ∈ G.neighborFinset w, f v) * (∑ v ∈ G.neighborFinset w, f v)) := by rw [hsq, sq]
    _ = ((Real.sqrt (G.degree w))⁻¹ * ∑ v ∈ G.neighborFinset w, f v) *
          ((Real.sqrt (G.degree w))⁻¹ * ∑ v ∈ G.neighborFinset w, f v) := by ring

private lemma sq_normLapGapFromOne_mul_den_le_num {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ w : V, 0 < G.degree w) (f : V → ℝ) :
    (normLapGapFromOne G) ^ 2 * (normLapGapDen G) f ≤ (normLapGapNum G) f := by
  let _ := Classical.decEq V
  let hH := G.isHermitian_normLapMatrix
  let q := hH.eigenvectorBasis
  let y : V → ℝ := G.sqrtDegMatrix *ᵥ f
  let x : EuclideanSpace ℝ V := WithLp.toLp 2 y
  let P : Matrix V V ℝ := 1 - G.normLapMatrix
  have hden : (normLapGapDen G) f = ∑ v : V, (q.repr x v) ^ 2 := by
    calc (normLapGapDen G) f = y ⬝ᵥ y := normLapGapDen_eq_dotProduct_sqrtDeg f
      _ = ‖x‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]; simp [x, dotProduct, sq, Real.norm_eq_abs]
      _ = ‖q.repr x‖ ^ 2 := by rw [LinearIsometryEquiv.norm_map]
      _ = ∑ v : V, (q.repr x v) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
  have hPsymm : P.IsSymm := Matrix.isSymm_one.sub G.isSymm_normLapMatrix
  have hPeig : ∀ v : V, P *ᵥ ⇑(q v) = (1 - hH.eigenvalues v) • ⇑(q v) := fun v ↦ by
    dsimp [P]
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, hH.mulVec_eigenvectorBasis v, sub_smul, one_smul]
  have hreprP : ∀ v : V,
      q.repr (WithLp.toLp 2 (P *ᵥ y)) v = (1 - hH.eigenvalues v) * q.repr x v := fun v ↦ by
    rw [q.repr_apply_apply, q.repr_apply_apply]
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, x]
    rw [dotProduct_comm, ← hPsymm.dotProduct_mulVec_comm, hPeig v, dotProduct_smul, smul_eq_mul,
      dotProduct_comm]
  have hnum : (normLapGapNum G) f = ∑ v : V, (1 - hH.eigenvalues v) ^ 2 * (q.repr x v) ^ 2 := by
    calc (normLapGapNum G) f = (P *ᵥ y) ⬝ᵥ (P *ᵥ y) :=
            normLapGapNum_eq_dotProduct_one_sub_normLapMatrix hdeg f
      _ = ‖WithLp.toLp 2 (P *ᵥ y)‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, sq, Real.norm_eq_abs]
      _ = ‖q.repr (WithLp.toLp 2 (P *ᵥ y))‖ ^ 2 := by rw [LinearIsometryEquiv.norm_map]
      _ = ∑ v : V, (1 - hH.eigenvalues v) ^ 2 * (q.repr x v) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          simp only [Real.norm_eq_abs, sq_abs, hreprP]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hden, hnum, Finset.mul_sum]
  refine Finset.sum_le_sum fun v _ ↦ ?_
  have hmem : hH.eigenvalues v ∈ Set.range G.ascNormLapEigenvalue := by
    refine (G.mem_range_ascNormLapEigenvalue_iff (hH.eigenvalues v)).mpr ⟨⇑(q v), ?_,
      hH.mulVec_eigenvectorBasis v⟩
    intro h0
    have hnorm := q.orthonormal.1 v
    have hz : q v = 0 := by ext w; exact congr_fun h0 w
    simp [hz] at hnorm
  have hgap : (normLapGapFromOne G) ≤ |1 - hH.eigenvalues v| :=
    normLapGapFromOne_le_of_mem_range hmem
  have hsq : (normLapGapFromOne G) ^ 2 ≤ (1 - hH.eigenvalues v) ^ 2 := by
    rw [← sq_abs (1 - hH.eigenvalues v)]
    exact pow_le_pow_left₀ (normLapGapFromOne_nonneg G) hgap 2
  exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)

/-- If `G.rwNormLap f = (1 - μ) • f` on a positive-degree graph `G`, then
`G.normLapGapNum f = μ ^ 2 * G.normLapGapDen f`. -/
theorem normLapGapNum_eq_of_rwNormLap_eq_one_sub_smul {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ w : V, 0 < G.degree w) {f : V → ℝ} {μ : ℝ}
    (hf : G.rwNormLap f = (1 - μ) • f) :
    (normLapGapNum G) f = μ ^ 2 * (normLapGapDen G) f := by
  rw [(normLapGapNum_apply G), (normLapGapDen_apply G), Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  have hw := congr_fun hf w
  rw [G.rwNormLap_apply_of_degree_pos f (hdeg w), Pi.smul_apply, smul_eq_mul] at hw
  have hpos : (0 : ℝ) < G.degree w := Nat.cast_pos.mpr (hdeg w)
  have hsum_w : ∑ v ∈ G.neighborFinset w, f v = μ * (G.degree w : ℝ) * f w := by
    have h1 : (G.degree w : ℝ)⁻¹ * ∑ v ∈ G.neighborFinset w, f v = μ * f w := by linarith
    calc ∑ v ∈ G.neighborFinset w, f v
        = (G.degree w : ℝ) * ((G.degree w : ℝ)⁻¹ * ∑ v ∈ G.neighborFinset w, f v) := by
            rw [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]
      _ = (G.degree w : ℝ) * (μ * f w) := by rw [h1]
      _ = μ * (G.degree w : ℝ) * f w := by ring
  rw [hsum_w]
  field_simp [hpos.ne']

/-- If `f ≠ 0` satisfies `G.rwNormLap f = (1 - μ) • f` on a positive-degree graph `G`, then
`G.normLapGapRayleigh f = μ ^ 2`. -/
theorem normLapGapRayleigh_eq_sq_of_rwNormLap_eq_one_sub_smul {G : SimpleGraph V}
    [DecidableRel G.Adj] (hdeg : ∀ w : V, 0 < G.degree w) {f : V → ℝ} {μ : ℝ} (hf0 : f ≠ 0)
    (hf : G.rwNormLap f = (1 - μ) • f) :
    (normLapGapRayleigh G) f = μ ^ 2 := by
  rw [normLapGapRayleigh_apply, normLapGapNum_eq_of_rwNormLap_eq_one_sub_smul hdeg hf,
    mul_div_cancel_right₀ _ (normLapGapDen_pos_of_ne_zero hdeg hf0).ne']

/-- On any nonempty finite graph `G` without isolated vertices, there exist a nonzero function
`f : V → ℝ` and a real scalar `μ` with `|μ| = G.normLapGapFromOne` such that
`G.rwNormLap f = (1 - μ) • f` and `∑ x ∈ G.neighborFinset w, f x = μ * deg(w) * f(w)` for all
`w : V`. -/
theorem exists_eigenfunction_normLapGapFromOne [Nonempty V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hdeg : ∀ w : V, 0 < G.degree w) :
    ∃ (f : V → ℝ) (μ : ℝ),
      f ≠ 0 ∧ |μ| = (normLapGapFromOne G) ∧ G.rwNormLap f = (1 - μ) • f ∧
        ∀ w : V, ∑ x ∈ G.neighborFinset w, f x = μ * (G.degree w : ℝ) * f w := by
  obtain ⟨i, hi⟩ := (exists_ascNormLapEigenvalue_abs_one_sub_eq G)
  let lam := G.ascNormLapEigenvalue i
  let μ : ℝ := 1 - lam
  have hlam_mem : lam ∈ Set.range G.ascNormLapEigenvalue := ⟨i, rfl⟩
  obtain ⟨f, hf0, hfeig⟩ :=
    (G.mem_range_ascNormLapEigenvalue_iff_exists_rwNormLap hdeg lam).mp hlam_mem
  have h1μ : 1 - μ = lam := by dsimp [μ]; ring
  have hfeig' : G.rwNormLap f = (1 - μ) • f := by rwa [h1μ]
  refine ⟨f, μ, hf0, hi, hfeig', fun w ↦ ?_⟩
  have hw := congr_fun hfeig' w
  rw [G.rwNormLap_apply_of_degree_pos f (hdeg w), Pi.smul_apply, smul_eq_mul] at hw
  have hpos : (0 : ℝ) < G.degree w := Nat.cast_pos.mpr (hdeg w)
  have h1 : (G.degree w : ℝ)⁻¹ * ∑ x ∈ G.neighborFinset w, f x = μ * f w := by linarith
  calc ∑ x ∈ G.neighborFinset w, f x
      = (G.degree w : ℝ) * ((G.degree w : ℝ)⁻¹ * ∑ x ∈ G.neighborFinset w, f x) := by
          rw [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]
    _ = (G.degree w : ℝ) * (μ * f w) := by rw [h1]
    _ = μ * (G.degree w : ℝ) * f w := by ring

/-- Variational characterization of `G.normLapGapFromOne ^ 2` as the least value (`IsLeast`) of
`G.normLapGapRayleigh f` over all nonzero `f : V → ℝ` when every vertex of `G` has positive
degree. -/
theorem isLeast_normLapGapRayleigh_of_degree_pos [Nonempty V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hdeg : ∀ w : V, 0 < G.degree w) :
    IsLeast {q : ℝ | ∃ f : V → ℝ, f ≠ 0 ∧ q = (normLapGapRayleigh G) f}
      ((normLapGapFromOne G) ^ 2) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨f, μ, hf0, hμ, hfeig, _⟩ := exists_eigenfunction_normLapGapFromOne hdeg
    refine ⟨f, hf0, ?_⟩
    rw [normLapGapRayleigh_eq_sq_of_rwNormLap_eq_one_sub_smul hdeg hf0 hfeig, ← sq_abs μ, hμ]
  · rintro q ⟨f, hf0, rfl⟩
    rw [normLapGapRayleigh_apply, le_div_iff₀ (normLapGapDen_pos_of_ne_zero hdeg hf0)]
    exact sq_normLapGapFromOne_mul_den_le_num hdeg f

/-- Infimum (`sInf`) form of the variational formula for `G.normLapGapFromOne ^ 2` when every
vertex of `G` has positive degree. -/
theorem normLapGapFromOne_sq_eq_sInf_of_degree_pos [Nonempty V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hdeg : ∀ w : V, 0 < G.degree w) :
    (normLapGapFromOne G) ^ 2 =
      sInf {q : ℝ | ∃ f : V → ℝ, f ≠ 0 ∧ q = (normLapGapRayleigh G) f} :=
  (isLeast_normLapGapRayleigh_of_degree_pos hdeg).csInf_eq.symm

/-- Connected variational minimum (`IsLeast`) for `G.normLapGapFromOne ^ 2` on graphs with
`2 ≤ Fintype.card V`. -/
theorem Connected.isLeast_normLapGapRayleigh_of_two_le {G : SimpleGraph V}
    (hG : G.Connected) (hN : 2 ≤ Fintype.card V) :
    IsLeast {q : ℝ | ∃ f : V → ℝ, f ≠ 0 ∧ q = (normLapGapRayleigh G) f}
      ((normLapGapFromOne G) ^ 2) := by
  let _ := Classical.decRel G.Adj
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp hN
  exact isLeast_normLapGapRayleigh_of_degree_pos fun w ↦ connected_degree_pos hG w

/-- Connected infimum (`sInf`) formula for `G.normLapGapFromOne ^ 2` on graphs with
`2 ≤ Fintype.card V`. -/
theorem Connected.normLapGapFromOne_sq_eq_sInf_of_two_le {G : SimpleGraph V}
    (hG : G.Connected) (hN : 2 ≤ Fintype.card V) :
    (normLapGapFromOne G) ^ 2 =
      sInf {q : ℝ | ∃ f : V → ℝ, f ≠ 0 ∧ q = (normLapGapRayleigh G) f} :=
  ((Connected.isLeast_normLapGapRayleigh_of_two_le hG) hN).csInf_eq.symm

/-- Connected variational minimum (`IsLeast`) for `G.normLapGapFromOne ^ 2` on graphs with
`3 ≤ Fintype.card V`. -/
theorem Connected.isLeast_normLapGapRayleigh {G : SimpleGraph V}
    (hG : G.Connected) (hN : 3 ≤ Fintype.card V) :
    IsLeast {q : ℝ | ∃ f : V → ℝ, f ≠ 0 ∧ q = (normLapGapRayleigh G) f}
      ((normLapGapFromOne G) ^ 2) :=
  (Connected.isLeast_normLapGapRayleigh_of_two_le hG) (by omega)

/-- Connected infimum (`sInf`) formula for `G.normLapGapFromOne ^ 2` on graphs with
`3 ≤ Fintype.card V`. -/
theorem Connected.normLapGapFromOne_sq_eq_sInf {G : SimpleGraph V}
    (hG : G.Connected) (hN : 3 ≤ Fintype.card V) :
    (normLapGapFromOne G) ^ 2 =
      sInf {q : ℝ | ∃ f : V → ℝ, f ≠ 0 ∧ q = (normLapGapRayleigh G) f} :=
  (Connected.normLapGapFromOne_sq_eq_sInf_of_two_le hG) (by omega)

end VariationalAndEigenfunction

/-! ### 4. Parameterized Rayleigh and Symmetric-Difference Degree Inequalities -/

section SymmetricDifferenceInequalities

variable {V : Type*} [Fintype V]

/-- Non-strict Rayleigh inequality: whenever every vertex of `G` has positive degree and
`c ^ 2 ≤ G.normLapGapFromOne ^ 2`, every `f : V → ℝ` satisfies
`c ^ 2 * G.normLapGapDen f ≤ G.normLapGapNum f`. -/
theorem mul_normLapGapDen_le_normLapGapNum {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ w : V, 0 < G.degree w) {c : ℝ} (hc : c ^ 2 ≤ (normLapGapFromOne G) ^ 2)
    (f : V → ℝ) :
    c ^ 2 * (normLapGapDen G) f ≤ (normLapGapNum G) f :=
  (mul_le_mul_of_nonneg_right hc ((normLapGapDen_nonneg G) f)).trans
    (sq_normLapGapFromOne_mul_den_le_num hdeg f)

/-- Connected non-strict Rayleigh inequality for `2 ≤ Fintype.card V`. -/
theorem Connected.mul_normLapGapDen_le_normLapGapNum {G : SimpleGraph V}
    (hG : G.Connected) (hN : 2 ≤ Fintype.card V) {c : ℝ}
    (hc : c ^ 2 ≤ (normLapGapFromOne G) ^ 2) (f : V → ℝ) :
    c ^ 2 * (normLapGapDen G) f ≤ (normLapGapNum G) f := by
  let _ := Classical.decRel G.Adj
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp hN
  exact arxiv_2110_08751.mul_normLapGapDen_le_normLapGapNum
    (fun w ↦ connected_degree_pos hG w) hc f

/-- Strict Rayleigh inequality: whenever every vertex of `G` has positive degree and
`0 ≤ c < G.normLapGapFromOne`, every nonzero `f : V → ℝ` satisfies
`c ^ 2 * G.normLapGapDen f < G.normLapGapNum f`. -/
theorem mul_normLapGapDen_lt_normLapGapNum {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ w : V, 0 < G.degree w) {c : ℝ} (hc0 : 0 ≤ c) (hc : c < (normLapGapFromOne G))
    {f : V → ℝ} (hf : f ≠ 0) :
    c ^ 2 * (normLapGapDen G) f < (normLapGapNum G) f := by
  have hcsq : c ^ 2 < (normLapGapFromOne G) ^ 2 := pow_lt_pow_left₀ hc hc0 two_ne_zero
  exact (mul_lt_mul_of_pos_right hcsq (normLapGapDen_pos_of_ne_zero hdeg hf)).trans_le
    (sq_normLapGapFromOne_mul_den_le_num hdeg f)

/-- Connected strict Rayleigh inequality for `2 ≤ Fintype.card V`. -/
theorem Connected.mul_normLapGapDen_lt_normLapGapNum {G : SimpleGraph V}
    (hG : G.Connected) (hN : 2 ≤ Fintype.card V) {c : ℝ} (hc0 : 0 ≤ c)
    (hc : c < (normLapGapFromOne G)) {f : V → ℝ} (hf : f ≠ 0) :
    c ^ 2 * (normLapGapDen G) f < (normLapGapNum G) f := by
  let _ := Classical.decRel G.Adj
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp hN
  exact arxiv_2110_08751.mul_normLapGapDen_lt_normLapGapNum
    (fun w ↦ connected_degree_pos hG w) hc0 hc hf

/-- Evaluation of `G.normLapGapDen` at a single-vertex indicator `Pi.single v 1`. -/
theorem normLapGapDen_single_one [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    (normLapGapDen G) (Pi.single v 1) = G.degree v := by
  rw [(normLapGapDen_apply G), Finset.sum_eq_single v]
  · simp
  · intro w _ hwv; simp [hwv]
  · intro hv; exact absurd (Finset.mem_univ v) hv

/-- Evaluation of `G.normLapGapNum` at a single-vertex indicator `Pi.single v 1`. -/
theorem normLapGapNum_single_one [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    (normLapGapNum G) (Pi.single v 1) = ∑ w ∈ G.neighborFinset v, (G.degree w : ℝ)⁻¹ := by
  rw [(normLapGapNum_apply G)]
  have hterm : ∀ w : V,
      (G.degree w : ℝ)⁻¹ * (∑ x ∈ G.neighborFinset w, (Pi.single v (1 : ℝ)) x) ^ 2 =
        if w ∈ G.neighborFinset v then (G.degree w : ℝ)⁻¹ else 0 := fun w ↦ by
    have hsum : ∑ x ∈ G.neighborFinset w, (Pi.single v (1 : ℝ)) x =
        if v ∈ G.neighborFinset w then 1 else 0 := by
      by_cases hv : v ∈ G.neighborFinset w
      · rw [Finset.sum_eq_single v]
        · simp [hv]
        · intro x _ hxv; simp [hxv]
        · intro hnot; exact absurd hv hnot
      · rw [Finset.sum_eq_zero]
        · simp [hv]
        · intro x hx
          have hxv : x ≠ v := fun h ↦ hv (h ▸ hx)
          simp [hxv]
    have hcomm : v ∈ G.neighborFinset w ↔ w ∈ G.neighborFinset v := by
      simp [mem_neighborFinset, G.adj_comm]
    rw [hsum]
    by_cases hw : w ∈ G.neighborFinset v
    · simp [hcomm.mpr hw, hw]
    · have hnv : v ∉ G.neighborFinset w := fun h ↦ hw (hcomm.mp h)
      simp [hnv, hw]
  simp_rw [hterm, ← Finset.sum_filter]
  exact Finset.sum_congr (by ext w; simp) fun _ _ ↦ rfl

/-- Evaluation of `G.normLapGapDen` at `Pi.single v 1 - Pi.single u 1` for `u ≠ v`. -/
theorem normLapGapDen_single_sub_single [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {u v : V} (huv : u ≠ v) :
    (normLapGapDen G) (Pi.single v 1 - Pi.single u 1) = (G.degree u : ℝ) + G.degree v := by
  let f : V → ℝ := Pi.single v 1 - Pi.single u 1
  rw [(normLapGapDen_apply G), ← Finset.add_sum_erase _ _ (Finset.mem_univ u),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩)]
  have hrest : ∑ w ∈ (Finset.univ.erase u).erase v, (G.degree w : ℝ) * f w ^ 2 = 0 := by
    refine Finset.sum_eq_zero fun w hw ↦ ?_
    have hwv : w ≠ v := (Finset.mem_erase.mp hw).1
    have hwu : w ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).1
    simp [f, hwu, hwv]
  rw [hrest, add_zero]
  simp [huv, huv.symm]

/-- Evaluation of `G.normLapGapNum` at `Pi.single v 1 - Pi.single u 1` in terms of
`symmDiff (G.neighborFinset u) (G.neighborFinset v)`. -/
theorem normLapGapNum_single_sub_single [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (u v : V) :
    (normLapGapNum G) (Pi.single v 1 - Pi.single u 1) =
      ∑ w ∈ symmDiff (G.neighborFinset u) (G.neighborFinset v), (G.degree w : ℝ)⁻¹ := by
  let f : V → ℝ := Pi.single v 1 - Pi.single u 1
  rw [(normLapGapNum_apply G)]
  have hsum_f : ∀ w : V,
      ∑ x ∈ G.neighborFinset w, f x =
        (if w ∈ G.neighborFinset v then (1 : ℝ) else 0) -
          (if w ∈ G.neighborFinset u then (1 : ℝ) else 0) := fun w ↦ by
    have h1 : ∀ z : V,
        ∑ x ∈ G.neighborFinset w, (Pi.single z (1 : ℝ)) x =
          if w ∈ G.neighborFinset z then 1 else 0 := fun z ↦ by
      have hz_comm : z ∈ G.neighborFinset w ↔ w ∈ G.neighborFinset z := by
        simp [mem_neighborFinset, G.adj_comm]
      by_cases hwz : w ∈ G.neighborFinset z
      · rw [Finset.sum_eq_single z]
        · simp [hwz]
        · intro x _ hxz; simp [hxz]
        · intro hnot; exact absurd (hz_comm.mpr hwz) hnot
      · rw [Finset.sum_eq_zero]
        · simp [hwz]
        · intro x hx
          have hxz : x ≠ z := fun h ↦ hwz (hz_comm.mp (h ▸ hx))
          simp [hxz]
    simp only [f, Pi.sub_apply, Finset.sum_sub_distrib, h1]
  have hterm : ∀ w : V,
      (G.degree w : ℝ)⁻¹ * (∑ x ∈ G.neighborFinset w, f x) ^ 2 =
        if w ∈ symmDiff (G.neighborFinset u) (G.neighborFinset v) then (G.degree w : ℝ)⁻¹ else 0 :=
    fun w ↦ by
      rw [hsum_f w]
      by_cases hwu : w ∈ G.neighborFinset u <;> by_cases hwv : w ∈ G.neighborFinset v <;>
        norm_num [Finset.mem_symmDiff, hwu, hwv]
  change ∑ w : V, (G.degree w : ℝ)⁻¹ * (∑ x ∈ G.neighborFinset w, f x) ^ 2 = _
  simp_rw [hterm, ← Finset.sum_filter]
  exact Finset.sum_congr (by ext w; simp) fun _ _ ↦ rfl

omit [Fintype V] in
private lemma card_add_card_eq_card_symmDiff_add_two_mul_card_inter [DecidableEq V]
    (A B : Finset V) :
    (A.card : ℝ) + B.card = (symmDiff A B).card + 2 * (A ∩ B).card := by
  have hA : A.card = (A \ B).card + (A ∩ B).card := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_sdiff_inter A B),
      Finset.sdiff_union_inter]
  have hB : B.card = (B \ A).card + (A ∩ B).card := by
    rw [Finset.inter_comm, ← Finset.card_union_of_disjoint (Finset.disjoint_sdiff_inter B A),
      Finset.sdiff_union_inter]
  have hsymm : (symmDiff A B).card = (A \ B).card + (B \ A).card := by
    rw [Finset.symmDiff_def, Finset.card_union_of_disjoint disjoint_sdiff_sdiff]
  have hnat : A.card + B.card = (symmDiff A B).card + 2 * (A ∩ B).card := by omega
  exact_mod_cast hnat

private lemma num_sub_mul_den_single_sub_single [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {u v : V} (huv : u ≠ v) (c : ℝ) :
    (normLapGapNum G) (Pi.single v 1 - Pi.single u 1) -
        c ^ 2 * (normLapGapDen G) (Pi.single v 1 - Pi.single u 1) =
      (∑ w ∈ symmDiff (G.neighborFinset u) (G.neighborFinset v),
          ((G.degree w : ℝ)⁻¹ - c ^ 2)) -
        2 * c ^ 2 * ((G.neighborFinset u ∩ G.neighborFinset v).card : ℝ) := by
  rw [(normLapGapNum_single_sub_single G) u v, (normLapGapDen_single_sub_single G) huv,
    ← G.card_neighborFinset_eq_degree u, ← G.card_neighborFinset_eq_degree v,
    card_add_card_eq_card_symmDiff_add_two_mul_card_inter, Finset.sum_sub_distrib,
    Finset.sum_const, nsmul_eq_mul]
  ring

/-- Strict symmetric-difference degree inequality with intersection multiplicity: if every vertex
of `G` has positive degree, `0 ≤ c < G.normLapGapFromOne`, and `u ≠ v`, then
`2 * c ^ 2 * |N(u) ∩ N(v)| < ∑ w ∈ N(u) ∆ N(v), ((deg w)⁻¹ - c ^ 2)`. -/
theorem two_mul_sq_mul_card_inter_lt_sum_symmDiff_of_lt_normLapGapFromOne [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hdeg : ∀ w : V, 0 < G.degree w) {c : ℝ}
    (hc0 : 0 ≤ c) (hc : c < (normLapGapFromOne G)) {u v : V} (huv : u ≠ v) :
    2 * c ^ 2 * ((G.neighborFinset u ∩ G.neighborFinset v).card : ℝ) <
      ∑ w ∈ symmDiff (G.neighborFinset u) (G.neighborFinset v), ((G.degree w : ℝ)⁻¹ - c ^ 2) := by
  let f : V → ℝ := Pi.single v 1 - Pi.single u 1
  have hf0 : f ≠ 0 := fun h0 ↦ by
    have hv := congr_fun h0 v
    simp [f, huv.symm] at hv
  have hlt := mul_normLapGapDen_lt_normLapGapNum hdeg hc0 hc hf0
  have hid := num_sub_mul_den_single_sub_single G huv c
  linarith

/-- If every vertex of `G` has positive degree, `0 ≤ c < G.normLapGapFromOne`, and `u ≠ v`, then
`symmDiff (G.neighborFinset u) (G.neighborFinset v)` is nonempty. -/
theorem symmDiff_neighborFinset_nonempty_of_lt_normLapGapFromOne [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hdeg : ∀ w : V, 0 < G.degree w) {c : ℝ}
    (hc0 : 0 ≤ c) (hc : c < (normLapGapFromOne G)) {u v : V} (huv : u ≠ v) :
    (symmDiff (G.neighborFinset u) (G.neighborFinset v)).Nonempty := by
  have hlt := two_mul_sq_mul_card_inter_lt_sum_symmDiff_of_lt_normLapGapFromOne hdeg hc0 hc huv
  have hnn : 0 ≤ 2 * c ^ 2 * ((G.neighborFinset u ∩ G.neighborFinset v).card : ℝ) := by positivity
  refine Finset.nonempty_iff_ne_empty.mpr fun hemp ↦ ?_
  rw [hemp, Finset.sum_empty] at hlt
  linarith

/-- Strict symmetric-difference degree inequality when `N(u) ∩ N(v)` is nonempty:
`2 * c ^ 2 < ∑ w ∈ N(u) ∆ N(v), ((deg w)⁻¹ - c ^ 2)`. -/
theorem two_mul_sq_lt_sum_symmDiff_of_lt_normLapGapFromOne [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hdeg : ∀ w : V, 0 < G.degree w) {c : ℝ}
    (hc0 : 0 ≤ c) (hc : c < (normLapGapFromOne G)) {u v : V} (huv : u ≠ v)
    (hinter : (G.neighborFinset u ∩ G.neighborFinset v).Nonempty) :
    2 * c ^ 2 <
      ∑ w ∈ symmDiff (G.neighborFinset u) (G.neighborFinset v), ((G.degree w : ℝ)⁻¹ - c ^ 2) := by
  have h1 : (1 : ℝ) ≤ (G.neighborFinset u ∩ G.neighborFinset v).card := by
    exact_mod_cast Finset.card_pos.mpr hinter
  have hle : 2 * c ^ 2 ≤ 2 * c ^ 2 * ((G.neighborFinset u ∩ G.neighborFinset v).card : ℝ) := by
    nlinarith [sq_nonneg c]
  exact hle.trans_lt
    (two_mul_sq_mul_card_inter_lt_sum_symmDiff_of_lt_normLapGapFromOne hdeg hc0 hc huv)

/-- Non-strict symmetric-difference degree inequality with intersection multiplicity: if every
vertex of `G` has positive degree, `0 ≤ c ≤ G.normLapGapFromOne`, and `u ≠ v`, then
`2 * c ^ 2 * |N(u) ∩ N(v)| ≤ ∑ w ∈ N(u) ∆ N(v), ((deg w)⁻¹ - c ^ 2)`. -/
theorem two_mul_sq_mul_card_inter_le_sum_symmDiff_of_le_normLapGapFromOne [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hdeg : ∀ w : V, 0 < G.degree w) {c : ℝ}
    (hc0 : 0 ≤ c) (hc : c ≤ (normLapGapFromOne G)) {u v : V} (huv : u ≠ v) :
    2 * c ^ 2 * ((G.neighborFinset u ∩ G.neighborFinset v).card : ℝ) ≤
      ∑ w ∈ symmDiff (G.neighborFinset u) (G.neighborFinset v), ((G.degree w : ℝ)⁻¹ - c ^ 2) := by
  have hcsq : c ^ 2 ≤ (normLapGapFromOne G) ^ 2 := pow_le_pow_left₀ hc0 hc 2
  have hle := mul_normLapGapDen_le_normLapGapNum hdeg hcsq (Pi.single v 1 - Pi.single u 1)
  have hid := num_sub_mul_den_single_sub_single G huv c
  linarith

/-- Non-strict symmetric-difference degree inequality when `N(u) ∩ N(v)` is nonempty:
`2 * c ^ 2 ≤ ∑ w ∈ N(u) ∆ N(v), ((deg w)⁻¹ - c ^ 2)`. -/
theorem two_mul_sq_le_sum_symmDiff_of_le_normLapGapFromOne [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hdeg : ∀ w : V, 0 < G.degree w) {c : ℝ}
    (hc0 : 0 ≤ c) (hc : c ≤ (normLapGapFromOne G)) {u v : V} (huv : u ≠ v)
    (hinter : (G.neighborFinset u ∩ G.neighborFinset v).Nonempty) :
    2 * c ^ 2 ≤
      ∑ w ∈ symmDiff (G.neighborFinset u) (G.neighborFinset v), ((G.degree w : ℝ)⁻¹ - c ^ 2) := by
  have h1 : (1 : ℝ) ≤ (G.neighborFinset u ∩ G.neighborFinset v).card := by
    exact_mod_cast Finset.card_pos.mpr hinter
  have hle : 2 * c ^ 2 ≤ 2 * c ^ 2 * ((G.neighborFinset u ∩ G.neighborFinset v).card : ℝ) := by
    nlinarith [sq_nonneg c]
  exact hle.trans
    (two_mul_sq_mul_card_inter_le_sum_symmDiff_of_le_normLapGapFromOne hdeg hc0 hc huv)

/-- If every vertex of `G` has positive degree, `0 < c ≤ G.normLapGapFromOne`, and `u ≠ v`, then
`symmDiff (G.neighborFinset u) (G.neighborFinset v)` is nonempty. -/
theorem symmDiff_neighborFinset_nonempty_of_le_normLapGapFromOne [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hdeg : ∀ w : V, 0 < G.degree w) {c : ℝ}
    (hc0 : 0 < c) (hc : c ≤ (normLapGapFromOne G)) {u v : V} (huv : u ≠ v) :
    (symmDiff (G.neighborFinset u) (G.neighborFinset v)).Nonempty := by
  rw [Finset.symmDiff_nonempty]
  intro heq
  have hnb : G.neighborSet u = G.neighborSet v := by
    ext w
    simpa [mem_neighborFinset] using Finset.ext_iff.mp heq w
  have h0 := normLapGapFromOne_eq_zero_of_neighborSet_eq huv (hdeg u) hnb
  linarith

end SymmetricDifferenceInequalities

end Papers.arxiv_2110_08751
