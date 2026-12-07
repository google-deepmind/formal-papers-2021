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
public import Papers.arxiv_2110_08751.PetalBookGraphs

import PaperLib.Combinatorics.SpectralGraph.CanonicalGraphSpectra

/-!
# Exact Normalized Laplacian Spectra of Petal, Book, and Cycle Graphs

This module computes the complete normalized Laplacian spectra, explicit eigenfunctions,
nowhere-zero gap eigenfunctions, and trigonometric cycle spectral-gap bounds for Jürgen Jost,
Raffaella Mulas, and Dong Zhang, *Petals and books: The largest Laplacian spectral gap from 1*
(`arXiv:2110.08751v5`):

1. **Petal graphs (`SimpleGraph.friendshipGraph m`, `1 ≤ m`)**: explicit random-walk normalized
   Laplacian (`SimpleGraph.rwNormLap`) eigenfunctions for eigenvalues `0` (multiplicity `1`),
   `1 / 2` (multiplicity `m - 1`), and `3 / 2` (multiplicity `m + 1`, including the nowhere-zero
   eigenfunction `petalNowhereZeroEigenvec`), orthonormal diagonalization of
   `normLapMatrix`, exact sorted spectrum `ascNormLapEigenvalue_friendshipGraph`,
   spectral gap `1 / 2` from `1`, and isomorphism transfer to any `IsPetalGraph`.
2. **Bipartite book graphs (`bipartiteBookGraph m`, `1 ≤ m`)**: explicit `rwNormLap`
   eigenfunctions for eigenvalues `0` (multiplicity `1`), `1 / 2` (multiplicity `m`, including the
   nowhere-zero eigenfunction `bookNowhereZeroHalfEigenvec`), `3 / 2` (multiplicity `m`,
   including the nowhere-zero eigenfunction `bookNowhereZeroThreeHalvesEigenvec`), and
   `2` (multiplicity `1`), orthonormal diagonalization of `normLapMatrix`, exact sorted spectrum
   `ascNormLapEigenvalue_bipartiteBookGraph`, spectral gap `1 / 2` from `1`, and
   isomorphism transfer to any `IsBipartiteBookGraph`.
3. **Cycle graphs (`SimpleGraph.cycleGraph N`, `3 ≤ N`)**: cosine characterization
   `mem_range_ascNormLapEigenvalue_cycleGraph_iff` of normalized Laplacian eigenvalues
   `1 - cos(2π k / N)` and strict sub-`1 / 2` gap witnesses for every `N ≥ 3` with `N ∉ {3, 6}`
   (`exists_lt_abs_cos_lt_half_of_cycle`,
   `exists_ascNormLapEigenvalue_cycleGraph_abs_one_sub_lt_half`, and
   `exists_ascNormLapEigenvalue_cycleGraph_four_eq_one`).

## Main declarations

- `petalConstEigenvec`, `petalAntiBladeEigenvec`,
  `petalNowhereZeroEigenvec`, `petalSymBladeEigenvec`,
  `ascNormLapEigenvalue_friendshipGraph`,
  `mem_range_ascNormLapEigenvalue_friendshipGraph_iff`,
  `inf_abs_one_sub_ascNormLapEigenvalue_friendshipGraph`,
  `IsPetalGraph.exists_nowhere_zero_rwNormLap_three_halves`,
  `IsPetalGraph.inf_abs_one_sub_ascNormLapEigenvalue`:
  petal-graph eigenfunctions, sorted spectrum, spectral gap `1 / 2`, and `IsPetalGraph` transfers.
- `bookConstEigenvec`, `bookAltEigenvec`,
  `bookNowhereZeroHalfEigenvec`, `bookNowhereZeroThreeHalvesEigenvec`,
  `bookSymPageEigenvec`, `bookAntiPageEigenvec`,
  `ascNormLapEigenvalue_bipartiteBookGraph`,
  `mem_range_ascNormLapEigenvalue_bipartiteBookGraph_iff`,
  `inf_abs_one_sub_ascNormLapEigenvalue_bipartiteBookGraph`,
  `IsBipartiteBookGraph.exists_nowhere_zero_rwNormLap_half`,
  `IsBipartiteBookGraph.exists_nowhere_zero_rwNormLap_three_halves`,
  `IsBipartiteBookGraph.inf_abs_one_sub_ascNormLapEigenvalue`:
  book-graph eigenfunctions, sorted spectrum, spectral gap `1 / 2`, and `IsBipartiteBookGraph`
  transfers.
- `mem_range_ascNormLapEigenvalue_cycleGraph_iff`,
  `exists_lt_abs_cos_lt_half_of_cycle`,
  `exists_ascNormLapEigenvalue_cycleGraph_abs_one_sub_lt_half`,
  `exists_ascNormLapEigenvalue_cycleGraph_four_eq_one`:
  cycle-graph normalized Laplacian spectrum and strict gap `< 1 / 2` for `N ∉ {3, 6}`.

## Source correspondence

Corresponds to `arXiv:2110.08751v5` (`Gap1.tex`):
- Section 2 (``), lines 117–118 (petal graph eigenvalues and eigenfunctions) and
  Remark 1, lines 135–141 (book graph eigenvalues and eigenfunctions):
  `ascNormLapEigenvalue_friendshipGraph`,
  `ascNormLapEigenvalue_bipartiteBookGraph`, and associated eigenfunction APIs.
- Section 3.2.2 (``), Proposition 23 (``):
  `mem_range_ascNormLapEigenvalue_cycleGraph_iff`,
  `exists_lt_abs_cos_lt_half_of_cycle`,
  `exists_ascNormLapEigenvalue_cycleGraph_abs_one_sub_lt_half`,
  `exists_ascNormLapEigenvalue_cycleGraph_four_eq_one`.
- Section 3.2.3 (``), lines 1079–1084 (nowhere-zero eigenfunctions on petal and
  book graphs): `IsPetalGraph.exists_nowhere_zero_rwNormLap_three_halves`,
  `IsBipartiteBookGraph.exists_nowhere_zero_rwNormLap_half`,
  `IsBipartiteBookGraph.exists_nowhere_zero_rwNormLap_three_halves`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset Matrix
open scoped InnerProductSpace

namespace Papers.arxiv_2110_08751

open SimpleGraph

/-! ### Shared Mean-Zero Basis, Degree-Weighted Orthonormalization, and Isomorphism Helpers -/

section SharedHelpers

private def helmholtzRaw (m : ℕ) (r : Fin (m - 1)) (i : Fin m) : ℝ :=
  if (i : ℕ) ≤ (r : ℕ) then 1
  else if (i : ℕ) = (r : ℕ) + 1 then -(((r : ℕ) : ℝ) + 1)
  else 0

private lemma sum_helmholtzRaw (m : ℕ) (r : Fin (m - 1)) :
    ∑ i : Fin m, helmholtzRaw m r i = 0 := by
  let r₀ : ℕ := (r : ℕ)
  have hr₀ : r₀ + 2 ≤ m := by have := r.isLt; dsimp [r₀]; omega
  let φ : ℕ → ℝ := fun k ↦
    if k ≤ r₀ then 1 else if k = r₀ + 1 then -((r₀ : ℝ) + 1) else 0
  rw [show (∑ i : Fin m, helmholtzRaw m r i) = ∑ k ∈ Finset.range m, φ k from
    Fin.sum_univ_eq_sum_range φ m]
  conv_lhs => rw [show m = (r₀ + 2) + (m - (r₀ + 2)) by omega]
  rw [Finset.sum_range_add]
  have htail : ∑ x ∈ Finset.range (m - (r₀ + 2)), φ ((r₀ + 2) + x) = 0 :=
    Finset.sum_eq_zero fun x _ ↦ by
      have h1 : ¬ ((r₀ + 2) + x ≤ r₀) := by omega
      have h2 : (r₀ + 2) + x ≠ r₀ + 1 := by omega
      simp [φ, h1, h2]
  have hmid : φ (r₀ + 1) = -((r₀ : ℝ) + 1) := by
    have h1 : ¬ (r₀ + 1 ≤ r₀) := by omega
    simp [φ, h1]
  rw [htail, add_zero, Finset.sum_range_succ, hmid]
  have hhead : ∑ x ∈ Finset.range (r₀ + 1), φ x = (r₀ : ℝ) + 1 := by
    trans ∑ _ ∈ Finset.range (r₀ + 1), (1 : ℝ)
    · refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hle : x ≤ r₀ := by have := Finset.mem_range.mp hx; omega
      simp [φ, hle]
    · simp
  rw [hhead]; ring

private lemma dotProduct_helmholtzRaw_of_lt {m : ℕ} {r s : Fin (m - 1)} (hrs : r < s) :
    helmholtzRaw m r ⬝ᵥ helmholtzRaw m s = 0 := by
  have hrs' : (r : ℕ) < (s : ℕ) := hrs
  have hpt : ∀ i : Fin m, helmholtzRaw m r i * helmholtzRaw m s i = helmholtzRaw m r i := fun i ↦ by
    dsimp [helmholtzRaw]; split_ifs <;> first | omega | ring
  simpa only [dotProduct, hpt] using sum_helmholtzRaw m r

private lemma dotProduct_helmholtzRaw_self (m : ℕ) (r : Fin (m - 1)) :
    helmholtzRaw m r ⬝ᵥ helmholtzRaw m r = (((r : ℕ) : ℝ) + 1) * (((r : ℕ) : ℝ) + 2) := by
  let r₀ : ℕ := (r : ℕ)
  have hr₀ : r₀ + 2 ≤ m := by have := r.isLt; dsimp [r₀]; omega
  let ψ : ℕ → ℝ := fun k ↦
    (if k ≤ r₀ then (1 : ℝ) else if k = r₀ + 1 then -((r₀ : ℝ) + 1) else 0) *
      (if k ≤ r₀ then 1 else if k = r₀ + 1 then -((r₀ : ℝ) + 1) else 0)
  rw [dotProduct, show (∑ i : Fin m, helmholtzRaw m r i * helmholtzRaw m r i) =
    ∑ k ∈ Finset.range m, ψ k from Fin.sum_univ_eq_sum_range ψ m]
  conv_lhs => rw [show m = (r₀ + 2) + (m - (r₀ + 2)) by omega]
  rw [Finset.sum_range_add]
  have htail : ∑ x ∈ Finset.range (m - (r₀ + 2)), ψ ((r₀ + 2) + x) = 0 :=
    Finset.sum_eq_zero fun x _ ↦ by
      have h1 : ¬ ((r₀ + 2) + x ≤ r₀) := by omega
      have h2 : (r₀ + 2) + x ≠ r₀ + 1 := by omega
      simp [ψ, h1, h2]
  have hmid : ψ (r₀ + 1) = (-((r₀ : ℝ) + 1)) * (-((r₀ : ℝ) + 1)) := by
    have h1 : ¬ (r₀ + 1 ≤ r₀) := by omega
    simp [ψ, h1]
  rw [htail, add_zero, Finset.sum_range_succ, hmid]
  have hhead : ∑ x ∈ Finset.range (r₀ + 1), ψ x = (r₀ : ℝ) + 1 := by
    trans ∑ _ ∈ Finset.range (r₀ + 1), (1 : ℝ)
    · refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hle : x ≤ r₀ := by have := Finset.mem_range.mp hx; omega
      simp [ψ, hle]
    · simp
  rw [hhead]; dsimp [r₀]; ring

/-- Explicit normalized Helmholtz basis of the `(m - 1)`-dimensional subspace of mean-zero vectors
on `Fin m`: for `r : Fin (m - 1)`, the vector takes value `1` on `0, ..., r`, `-(r + 1)` at
`r + 1`, and `0` above `r + 1`, normalized to unit Euclidean length. -/
noncomputable def meanZeroBasis (m : ℕ) (r : Fin (m - 1)) (i : Fin m) : ℝ :=
  (Real.sqrt ((((r : ℕ) : ℝ) + 1) * (((r : ℕ) : ℝ) + 2)))⁻¹ *
    if (i : ℕ) ≤ (r : ℕ) then 1
    else if (i : ℕ) = (r : ℕ) + 1 then -(((r : ℕ) : ℝ) + 1)
    else 0

/-- Every basis vector `meanZeroBasis m r` has coordinate sum equal to `0`. -/
theorem sum_meanZeroBasis (m : ℕ) (r : Fin (m - 1)) :
    ∑ i : Fin m, meanZeroBasis m r i = 0 := by
  change ∑ i : Fin m,
    (Real.sqrt ((((r : ℕ) : ℝ) + 1) * (((r : ℕ) : ℝ) + 2)))⁻¹ * helmholtzRaw m r i = 0
  rw [← Finset.mul_sum, sum_helmholtzRaw, mul_zero]

/-- Orthonormality of `meanZeroBasis` with respect to the standard dot product on
`Fin m → ℝ`. -/
theorem dotProduct_meanZeroBasis (m : ℕ) (r s : Fin (m - 1)) :
    meanZeroBasis m r ⬝ᵥ meanZeroBasis m s = if r = s then 1 else 0 := by
  set cr : ℝ := (Real.sqrt ((((r : ℕ) : ℝ) + 1) * (((r : ℕ) : ℝ) + 2)))⁻¹
  set cs : ℝ := (Real.sqrt ((((s : ℕ) : ℝ) + 1) * (((s : ℕ) : ℝ) + 2)))⁻¹
  have hmul : meanZeroBasis m r ⬝ᵥ meanZeroBasis m s =
      cr * cs * (helmholtzRaw m r ⬝ᵥ helmholtzRaw m s) := by
    simp only [dotProduct, meanZeroBasis, helmholtzRaw, cr, cs]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hmul]
  rcases lt_trichotomy r s with hrs | rfl | hsr
  · rw [dotProduct_helmholtzRaw_of_lt hrs, mul_zero]
    simp [hrs.ne]
  · simp only [↓reduceIte, dotProduct_helmholtzRaw_self]
    have hpos : (0 : ℝ) < (((r : ℕ) : ℝ) + 1) * (((r : ℕ) : ℝ) + 2) := by positivity
    dsimp [cr]
    rw [← mul_inv, Real.mul_self_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
  · rw [dotProduct_comm, dotProduct_helmholtzRaw_of_lt hsr, mul_zero]
    simp [hsr.ne']

private lemma fin_two_one_eq_zero : ((1 : Fin 2) = 0) ↔ False := by decide

private lemma sum_four_meanZeroBasis (m : ℕ) (r s : Fin (m - 1)) :
    ∑ i : Fin m,
        (2 * meanZeroBasis m r i * meanZeroBasis m s i +
          2 * meanZeroBasis m r i * meanZeroBasis m s i) =
      if r = s then 4 else 0 := by
  have hdot := dotProduct_meanZeroBasis m r s
  rw [dotProduct] at hdot
  calc ∑ i : Fin m,
        (2 * meanZeroBasis m r i * meanZeroBasis m s i +
          2 * meanZeroBasis m r i * meanZeroBasis m s i)
      = 4 * ∑ i : Fin m, meanZeroBasis m r i * meanZeroBasis m s i := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = if r = s then 4 else 0 := by rw [hdot]; split_ifs <;> ring

private lemma sum_four_neg_meanZeroBasis (m : ℕ) (r s : Fin (m - 1)) :
    ∑ i : Fin m,
        (2 * meanZeroBasis m r i * meanZeroBasis m s i +
          2 * (-meanZeroBasis m r i) * (-meanZeroBasis m s i)) =
      if r = s then 4 else 0 := by
  simpa only [mul_neg, neg_mul, neg_neg] using sum_four_meanZeroBasis m r s

private lemma dotProduct_eq_zero_of_isSymm_mulVec {V : Type*} [Fintype V] {A : Matrix V V ℝ}
    (hA : A.IsSymm) {u v : V → ℝ} {μ₁ μ₂ : ℝ} (hu : A *ᵥ u = μ₁ • u) (hv : A *ᵥ v = μ₂ • v)
    (hne : μ₁ ≠ μ₂) : u ⬝ᵥ v = 0 := by
  have h1 : (A *ᵥ u) ⬝ᵥ v = μ₁ * (u ⬝ᵥ v) := by rw [hu, smul_dotProduct, smul_eq_mul]
  have h2 : (A *ᵥ u) ⬝ᵥ v = μ₂ * (u ⬝ᵥ v) := by
    rw [dotProduct_comm (A *ᵥ u) v, hA.dotProduct_mulVec_comm, hv, dotProduct_smul, smul_eq_mul,
      dotProduct_comm]
  have hsub : (μ₁ - μ₂) * (u ⬝ᵥ v) = 0 := by linarith
  exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hne)

/-- Constructs an `OrthonormalBasis` of `EuclideanSpace ℝ V` from `D^{1/2}`-scaled eigenvectors of
`G.rwNormLap` and deduces `G.ascNormLapEigenvalue = lam`. -/
private lemma ascNormLapEigenvalue_eq_of_rwNormLap_system {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hdeg : ∀ v : V, 0 < G.degree v)
    (lam : Fin (Fintype.card V) → ℝ) (hlam : Monotone lam)
    (F : Fin (Fintype.card V) → V → ℝ) (sc : Fin (Fintype.card V) → ℝ)
    (heig : ∀ k, G.rwNormLap (F k) = lam k • F k)
    (hdiag : ∀ k, sc k ^ 2 * (∑ v : V, (G.degree v : ℝ) * F k v * F k v) = 1)
    (hoff : ∀ j k, j ≠ k → lam j = lam k → ∑ v : V, (G.degree v : ℝ) * F j v * F k v = 0) :
    G.ascNormLapEigenvalue = lam := by
  let _ := Classical.decEq V
  let b : Fin (Fintype.card V) → EuclideanSpace ℝ V :=
    fun k ↦ WithLp.toLp 2 (sc k • (G.sqrtDegMatrix *ᵥ F k))
  have hb_eig : ∀ k, G.normLapMatrix *ᵥ ⇑(b k) = lam k • ⇑(b k) := fun k ↦ by
    change G.normLapMatrix *ᵥ (sc k • (G.sqrtDegMatrix *ᵥ F k)) =
      lam k • (sc k • (G.sqrtDegMatrix *ᵥ F k))
    rw [Matrix.mulVec_smul, (rwNormLap_eq_smul_iff_normLapMatrix hdeg (F k) (lam k)).mp (heig k),
      smul_comm]
  have hb_dot : ∀ j k, ⇑(b j) ⬝ᵥ ⇑(b k) =
      sc j * sc k * ∑ v : V, (G.degree v : ℝ) * F j v * F k v := fun j k ↦ by
    change (sc j • (G.sqrtDegMatrix *ᵥ F j)) ⬝ᵥ (sc k • (G.sqrtDegMatrix *ᵥ F k)) = _
    simp only [dotProduct, Pi.smul_apply, smul_eq_mul, sqrtDegMatrix_mulVec_apply]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    have hsq : Real.sqrt (G.degree v) * Real.sqrt (G.degree v) = (G.degree v : ℝ) :=
      Real.mul_self_sqrt (Nat.cast_nonneg _)
    calc (sc j * (Real.sqrt (G.degree v) * F j v)) * (sc k * (Real.sqrt (G.degree v) * F k v))
        = sc j * sc k * ((Real.sqrt (G.degree v) * Real.sqrt (G.degree v)) * F j v * F k v) := by
            ring
      _ = sc j * sc k * ((G.degree v : ℝ) * F j v * F k v) := by rw [hsq]
  have hb_ortho : Orthonormal ℝ b := by
    rw [orthonormal_iff_ite]
    intro j k
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
    by_cases hjk : j = k
    · subst hjk
      simp only [↓reduceIte, hb_dot]
      simpa [sq] using hdiag j
    · simp only [hjk, ↓reduceIte]
      by_cases hμ : lam j = lam k
      · rw [hb_dot, hoff j k hjk hμ, mul_zero]
      · exact dotProduct_eq_zero_of_isSymm_mulVec G.isSymm_normLapMatrix (hb_eig j) (hb_eig k) hμ
  let B : OrthonormalBasis (Fin (Fintype.card V)) ℝ (EuclideanSpace ℝ V) :=
    OrthonormalBasis.mk hb_ortho
      (hb_ortho.linearIndependent.span_eq_top_of_card_eq_finrank'
        (by rw [finrank_euclideanSpace, Fintype.card_fin])).ge
  have hB_eig : ∀ k, G.normLapMatrix *ᵥ ⇑(B k) = lam k • ⇑(B k) := fun k ↦ by
    simpa [B, OrthonormalBasis.coe_mk] using hb_eig k
  exact G.ascNormLapEigenvalue_eq_of_orthonormalBasis B lam hlam hB_eig

private lemma iso_rwNormLap_comp {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (f : W → ℝ) :
    G.rwNormLap (f ∘ e) = H.rwNormLap f ∘ e := by
  classical
  ext v
  have hdeg : G.degree v = H.degree (e v) := by
    rw [← card_neighborSet_eq_degree, ← card_neighborSet_eq_degree]
    exact Fintype.card_congr (e.mapNeighborSet v)
  rw [Function.comp_apply, rwNormLap_apply, rwNormLap_apply, hdeg]
  by_cases hv : H.degree (e v) = 0
  · simp [hv]
  · simp only [hv, ↓reduceIte, Function.comp_apply]
    congr 2
    exact Finset.sum_bij (fun w _ ↦ e w)
      (fun w hw ↦ (H.mem_neighborFinset _ _).mpr
        (e.map_adj_iff.mpr ((G.mem_neighborFinset _ _).mp hw)))
      (fun _ _ _ _ h ↦ e.injective h)
      (fun u hu ↦ ⟨e.symm u, (G.mem_neighborFinset _ _).mpr
        (by simpa using e.symm.map_adj_iff.mpr ((H.mem_neighborFinset _ _).mp hu)),
        e.apply_symm_apply u⟩)
      (fun _ _ ↦ rfl)

private lemma iso_inf_abs_one_sub_ascNormLapEigenvalue {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (hH : (∀ k, (1 / 2 : ℝ) ≤ |1 - H.ascNormLapEigenvalue k|) ∧
      ∃ k, |1 - H.ascNormLapEigenvalue k| = 1 / 2) :
    (∀ k, (1 / 2 : ℝ) ≤ |1 - G.ascNormLapEigenvalue k|) ∧
      ∃ k, |1 - G.ascNormLapEigenvalue k| = 1 / 2 := by
  have heq := e.ascNormLapEigenvalue_eq
  refine ⟨fun k ↦ ?_, ?_⟩
  · have hk := hH.1 (finCongr (Fintype.card_congr e.toEquiv) k)
    rw [heq] at hk
    simpa using hk
  · obtain ⟨k, hk⟩ := hH.2
    refine ⟨finCongr (Fintype.card_congr e.toEquiv).symm k, ?_⟩
    rw [heq] at hk
    simpa using hk

end SharedHelpers

/-! ### 1. Exact Normalized Laplacian Spectrum and Eigenfunctions of Petal Graphs -/

section PetalGraphSpectra

private lemma sum_friendship_verts {m : ℕ} (φ : (Fin 1 ⊕ Σ _ : Fin m, Fin 2) → ℝ) :
    ∑ v, φ v = φ (.inl 0) + ∑ i : Fin m, (φ (.inr ⟨i, 0⟩) + φ (.inr ⟨i, 1⟩)) := by
  rw [Fintype.sum_sum_type, Fin.sum_univ_one]
  congr 1
  rw [Fintype.sum_sigma]
  exact Finset.sum_congr rfl fun i _ ↦ Fin.sum_univ_two fun b ↦ φ (.inr ⟨i, b⟩)

private lemma sum_neighborFinset_friendshipGraph_inl {m : ℕ} (u : Fin 1)
    (f : (Fin 1 ⊕ Σ _ : Fin m, Fin 2) → ℝ) :
    ∑ w ∈ (friendshipGraph m).neighborFinset (.inl u), f w =
      ∑ i : Fin m, (f (.inr ⟨i, 0⟩) + f (.inr ⟨i, 1⟩)) := by
  have hset : (friendshipGraph m).neighborFinset (.inl u) =
      Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩ := by
    ext x
    rcases x with v | p <;> simp
  rw [hset, Finset.sum_map, Fintype.sum_sigma]
  exact Finset.sum_congr rfl fun i _ ↦ Fin.sum_univ_two fun b ↦ f (.inr ⟨i, b⟩)

private lemma neighborFinset_friendshipGraph_inr {m : ℕ} (i : Fin m) (b : Fin 2) :
    (friendshipGraph m).neighborFinset (.inr ⟨i, b⟩) = {.inl 0, .inr ⟨i, 1 - b⟩} := by
  ext x
  rcases x with u | ⟨j, c⟩
  · simp [Subsingleton.elim u 0]
  · simp only [mem_neighborFinset, friendshipGraph_adj_inr, ne_eq, Sigma.mk.injEq,
      Finset.mem_insert, Finset.mem_singleton, Sum.inr.injEq, reduceCtorEq, false_or]
    refine ⟨fun ⟨hne, hij⟩ ↦ ?_, fun ⟨hij, hc⟩ ↦ ?_⟩
    · subst hij
      refine ⟨rfl, ?_⟩
      fin_cases b <;> fin_cases c
      · exact (hne ⟨rfl, HEq.rfl⟩).elim
      · rfl
      · rfl
      · exact (hne ⟨rfl, HEq.rfl⟩).elim
    · subst hij
      subst hc
      refine ⟨fun ⟨_, hbc⟩ ↦ ?_, rfl⟩
      have hbc' : b = 1 - b := eq_of_heq hbc
      fin_cases b <;> simp at hbc'

private lemma rwNormLap_friendshipGraph_inl {m : ℕ} (hm : 1 ≤ m)
    (f : (Fin 1 ⊕ Σ _ : Fin m, Fin 2) → ℝ) (u : Fin 1) :
    (friendshipGraph m).rwNormLap f (.inl u) =
      f (.inl u) - ((2 * m : ℕ) : ℝ)⁻¹ * ∑ i : Fin m, (f (.inr ⟨i, 0⟩) + f (.inr ⟨i, 1⟩)) := by
  have hd : 0 < (friendshipGraph m).degree (.inl u) := by
    rw [degree_friendshipGraph_inl]; omega
  rw [rwNormLap_apply_of_degree_pos _ f hd, degree_friendshipGraph_inl,
    sum_neighborFinset_friendshipGraph_inl]

private lemma rwNormLap_friendshipGraph_inr {m : ℕ}
    (f : (Fin 1 ⊕ Σ _ : Fin m, Fin 2) → ℝ) (i : Fin m) (b : Fin 2) :
    (friendshipGraph m).rwNormLap f (.inr ⟨i, b⟩) =
      f (.inr ⟨i, b⟩) - 2⁻¹ * (f (.inl 0) + f (.inr ⟨i, 1 - b⟩)) := by
  have hd : 0 < (friendshipGraph m).degree (.inr ⟨i, b⟩) := by
    rw [degree_friendshipGraph_inr]; decide
  rw [rwNormLap_apply_of_degree_pos _ f hd, degree_friendshipGraph_inr,
    neighborFinset_friendshipGraph_inr, Finset.sum_pair (by simp)]
  norm_num

/-- Constant eigenfunction `1` of `(friendshipGraph m).rwNormLap` for eigenvalue `0`. -/
def petalConstEigenvec (m : ℕ) : (Fin 1 ⊕ Σ _ : Fin m, Fin 2) → ℝ := fun _ ↦ 1

/-- Definitional unfolding of `petalConstEigenvec`. -/
theorem petalConstEigenvec_def (m : ℕ) : petalConstEigenvec m = fun _ ↦ 1 := rfl

@[simp, grind =]
theorem petalConstEigenvec_apply (m : ℕ) (x : Fin 1 ⊕ Σ _ : Fin m, Fin 2) :
    petalConstEigenvec m x = 1 := rfl

/-- `petalConstEigenvec m` (`1 ≤ m`) is an eigenfunction of `(friendshipGraph m).rwNormLap` with
eigenvalue `0`. -/
theorem rwNormLap_petalConstEigenvec {m : ℕ} (hm : 1 ≤ m) :
    (friendshipGraph m).rwNormLap (petalConstEigenvec m) = (0 : ℝ) • petalConstEigenvec m := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  ext x
  rcases x with u | ⟨i, b⟩
  · rw [rwNormLap_friendshipGraph_inl hm]
    simp only [petalConstEigenvec_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat, Pi.smul_apply, zero_smul]
    field_simp [hm0]
    ring
  · rw [rwNormLap_friendshipGraph_inr]
    simp only [petalConstEigenvec_apply, Pi.smul_apply, zero_smul]
    ring

/-- Antisymmetric `i`-th blade eigenfunction of `(friendshipGraph m).rwNormLap` for eigenvalue
`3 / 2`, equal to `1` at `.inr ⟨i, 0⟩`, `-1` at `.inr ⟨i, 1⟩`, and `0` elsewhere. -/
def petalAntiBladeEigenvec (m : ℕ) (i : Fin m) : (Fin 1 ⊕ Σ _ : Fin m, Fin 2) → ℝ
  | .inl _ => 0
  | .inr ⟨j, b⟩ => if j = i then (if b = 0 then 1 else -1) else 0

/-- Definitional unfolding of `petalAntiBladeEigenvec`. -/
theorem petalAntiBladeEigenvec_def (m : ℕ) (i : Fin m) :
    petalAntiBladeEigenvec m i = fun x ↦
      match x with
      | .inl _ => 0
      | .inr ⟨j, b⟩ => if j = i then (if b = 0 then 1 else -1) else 0 := rfl

@[simp, grind =]
theorem petalAntiBladeEigenvec_apply_inl (m : ℕ) (i : Fin m) (u : Fin 1) :
    petalAntiBladeEigenvec m i (.inl u) = 0 := rfl

@[simp, grind =]
theorem petalAntiBladeEigenvec_apply_inr (m : ℕ) (i j : Fin m) (b : Fin 2) :
    petalAntiBladeEigenvec m i (.inr ⟨j, b⟩) =
      if j = i then (if b = 0 then 1 else -1) else 0 := rfl

/-- Each `petalAntiBladeEigenvec m i` is an eigenfunction of `(friendshipGraph m).rwNormLap` for
eigenvalue `3 / 2`. -/
theorem rwNormLap_petalAntiBladeEigenvec (m : ℕ) (i : Fin m) :
    (friendshipGraph m).rwNormLap (petalAntiBladeEigenvec m i) =
      (3 / 2 : ℝ) • petalAntiBladeEigenvec m i := by
  have hm : 1 ≤ m := Fin.pos i
  ext x
  rcases x with u | ⟨j, b⟩
  · rw [rwNormLap_friendshipGraph_inl hm]
    simp only [petalAntiBladeEigenvec_apply_inl, petalAntiBladeEigenvec_apply_inr, Pi.smul_apply,
      smul_zero]
    have hsum0 : ∑ k : Fin m,
        ((if k = i then (1 : ℝ) else 0) + (if k = i then (-1 : ℝ) else 0)) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by split_ifs <;> ring
    simp [hsum0]
  · rw [rwNormLap_friendshipGraph_inr]
    simp only [petalAntiBladeEigenvec_apply_inl, petalAntiBladeEigenvec_apply_inr, Pi.smul_apply,
      smul_eq_mul, zero_add]
    by_cases hji : j = i
    · subst hji
      fin_cases b <;> norm_num
    · simp [hji]

/-- Nowhere-zero hub-blade eigenfunction of `(friendshipGraph m).rwNormLap` for eigenvalue `3 / 2`,
equal to `-2` at the hub `.inl 0` and `1` at every blade vertex `.inr _`. -/
def petalNowhereZeroEigenvec (m : ℕ) : (Fin 1 ⊕ Σ _ : Fin m, Fin 2) → ℝ
  | .inl _ => -2
  | .inr _ => 1

/-- Definitional unfolding of `petalNowhereZeroEigenvec`. -/
theorem petalNowhereZeroEigenvec_def (m : ℕ) :
    petalNowhereZeroEigenvec m = fun x ↦
      match x with
      | .inl _ => -2
      | .inr _ => 1 := rfl

@[simp, grind =]
theorem petalNowhereZeroEigenvec_apply_inl (m : ℕ) (u : Fin 1) :
    petalNowhereZeroEigenvec m (.inl u) = -2 := rfl

@[simp, grind =]
theorem petalNowhereZeroEigenvec_apply_inr (m : ℕ) (p : Σ _ : Fin m, Fin 2) :
    petalNowhereZeroEigenvec m (.inr p) = 1 := rfl

/-- `petalNowhereZeroEigenvec m` is nowhere zero on `Fin 1 ⊕ Σ _ : Fin m, Fin 2`. -/
theorem petalNowhereZeroEigenvec_ne_zero (m : ℕ) (x : Fin 1 ⊕ Σ _ : Fin m, Fin 2) :
    petalNowhereZeroEigenvec m x ≠ 0 := by
  rcases x with _ | _ <;> norm_num

/-- For `1 ≤ m`, `petalNowhereZeroEigenvec m` is an eigenfunction of `(friendshipGraph m).rwNormLap`
with eigenvalue `3 / 2`. -/
theorem rwNormLap_petalNowhereZeroEigenvec {m : ℕ} (hm : 1 ≤ m) :
    (friendshipGraph m).rwNormLap (petalNowhereZeroEigenvec m) =
      (3 / 2 : ℝ) • petalNowhereZeroEigenvec m := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  ext x
  rcases x with u | ⟨i, b⟩
  · rw [rwNormLap_friendshipGraph_inl hm]
    simp only [petalNowhereZeroEigenvec_apply_inl, petalNowhereZeroEigenvec_apply_inr,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul,
      Nat.cast_ofNat, Pi.smul_apply, smul_eq_mul]
    field_simp [hm0]
    ring
  · rw [rwNormLap_friendshipGraph_inr]
    simp only [petalNowhereZeroEigenvec_apply_inl, petalNowhereZeroEigenvec_apply_inr,
      Pi.smul_apply, smul_eq_mul]
    ring

/-- Mean-zero symmetric blade eigenfunctions of `(friendshipGraph m).rwNormLap` for eigenvalue
`1 / 2`, vanishing at `.inl 0` and taking value `meanZeroBasis m r i` on both vertices of blade
`i`. -/
noncomputable def petalSymBladeEigenvec (m : ℕ) (r : Fin (m - 1)) :
    (Fin 1 ⊕ Σ _ : Fin m, Fin 2) → ℝ
  | .inl _ => 0
  | .inr ⟨i, _⟩ => meanZeroBasis m r i

/-- Definitional unfolding of `petalSymBladeEigenvec`. -/
theorem petalSymBladeEigenvec_def (m : ℕ) (r : Fin (m - 1)) :
    petalSymBladeEigenvec m r = fun x ↦
      match x with
      | .inl _ => 0
      | .inr ⟨i, _⟩ => meanZeroBasis m r i := rfl

@[simp, grind =]
theorem petalSymBladeEigenvec_apply_inl (m : ℕ) (r : Fin (m - 1)) (u : Fin 1) :
    petalSymBladeEigenvec m r (.inl u) = 0 := rfl

@[simp, grind =]
theorem petalSymBladeEigenvec_apply_inr (m : ℕ) (r : Fin (m - 1)) (i : Fin m) (b : Fin 2) :
    petalSymBladeEigenvec m r (.inr ⟨i, b⟩) = meanZeroBasis m r i := rfl

/-- Each `petalSymBladeEigenvec m r` is an eigenfunction of `(friendshipGraph m).rwNormLap` for
eigenvalue `1 / 2`. -/
theorem rwNormLap_petalSymBladeEigenvec (m : ℕ) (r : Fin (m - 1)) :
    (friendshipGraph m).rwNormLap (petalSymBladeEigenvec m r) =
      (1 / 2 : ℝ) • petalSymBladeEigenvec m r := by
  have hm : 1 ≤ m := by have := r.isLt; omega
  ext x
  rcases x with u | ⟨i, b⟩
  · rw [rwNormLap_friendshipGraph_inl hm]
    simp only [petalSymBladeEigenvec_apply_inl, petalSymBladeEigenvec_apply_inr,
      ← two_mul, ← Finset.mul_sum, sum_meanZeroBasis m r, mul_zero, sub_zero, Pi.smul_apply,
      smul_zero]
  · rw [rwNormLap_friendshipGraph_inr]
    simp only [petalSymBladeEigenvec_apply_inl, petalSymBladeEigenvec_apply_inr, zero_add,
      Pi.smul_apply, smul_eq_mul]
    ring

/-- Exact ascending normalized Laplacian eigenvalues of the `m`-petal graph
`SimpleGraph.friendshipGraph m` (`1 ≤ m`): `0` with multiplicity `1`, `1 / 2` with multiplicity
`m - 1`, and `3 / 2` with multiplicity `m + 1`. -/
theorem ascNormLapEigenvalue_friendshipGraph {m : ℕ} (hm : 1 ≤ m)
    (k : Fin (Fintype.card (Fin 1 ⊕ Σ _ : Fin m, Fin 2))) :
    (friendshipGraph m).ascNormLapEigenvalue k =
      if (k : ℕ) = 0 then 0 else if (k : ℕ) < m then 1 / 2 else 3 / 2 := by
  let V := Fin 1 ⊕ Σ _ : Fin m, Fin 2
  have hcard : Fintype.card V = 2 * m + 1 := card_friendshipGraph_verts m
  have hdeg : ∀ v : V, 0 < (friendshipGraph m).degree v := fun v ↦ by
    rcases v with u | p
    · rw [degree_friendshipGraph_inl]; omega
    · rw [degree_friendshipGraph_inr]; decide
  let lam : Fin (Fintype.card V) → ℝ := fun j ↦
    if (j : ℕ) = 0 then 0 else if (j : ℕ) < m then 1 / 2 else 3 / 2
  have hlam : Monotone lam := fun i j hij ↦ by
    have hij' : (i : ℕ) ≤ (j : ℕ) := hij
    dsimp [lam]
    split_ifs <;> first | omega | norm_num
  let F : Fin (Fintype.card V) → V → ℝ := fun j ↦
    if hj0 : (j : ℕ) = 0 then petalConstEigenvec m
    else if hjm : (j : ℕ) < m then petalSymBladeEigenvec m ⟨(j : ℕ) - 1, by omega⟩
    else if hjeq : (j : ℕ) = m then petalNowhereZeroEigenvec m
    else petalAntiBladeEigenvec m ⟨(j : ℕ) - (m + 1), by have := j.isLt; omega⟩
  let sc : Fin (Fintype.card V) → ℝ := fun j ↦
    if (j : ℕ) = 0 then (Real.sqrt (6 * m))⁻¹
    else if (j : ℕ) < m then 1 / 2
    else if (j : ℕ) = m then (Real.sqrt (12 * m))⁻¹
    else 1 / 2
  have heig : ∀ j, (friendshipGraph m).rwNormLap (F j) = lam j • F j := fun j ↦ by
    dsimp [F, lam]
    split_ifs with hj0 hjm hjeq
    · exact rwNormLap_petalConstEigenvec hm
    · exact rwNormLap_petalSymBladeEigenvec m _
    · exact rwNormLap_petalNowhereZeroEigenvec hm
    · exact rwNormLap_petalAntiBladeEigenvec m _
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hsum_deg : ∀ f g : V → ℝ,
      ∑ v : V, ((friendshipGraph m).degree v : ℝ) * f v * g v =
        (2 * (m : ℝ)) * f (.inl 0) * g (.inl 0) +
          ∑ i : Fin m, (2 * f (.inr ⟨i, 0⟩) * g (.inr ⟨i, 0⟩) +
            2 * f (.inr ⟨i, 1⟩) * g (.inr ⟨i, 1⟩)) := fun f g ↦ by
    rw [sum_friendship_verts]
    simp [degree_friendshipGraph_inl, degree_friendshipGraph_inr]
  have hdiag : ∀ j, sc j ^ 2 *
      (∑ v : V, ((friendshipGraph m).degree v : ℝ) * F j v * F j v) = 1 := fun j ↦ by
    rw [hsum_deg]
    dsimp [F, sc]
    split_ifs with hj0 hjm hjeq
    · simp only [petalConstEigenvec_apply, mul_one, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, inv_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 6 * m)]
      field_simp [hm_pos.ne']
      ring
    · simp only [petalSymBladeEigenvec_apply_inl, petalSymBladeEigenvec_apply_inr, mul_zero,
        zero_add]
      rw [sum_four_meanZeroBasis]
      simp only [↓reduceIte]
      norm_num
    · simp only [petalNowhereZeroEigenvec_apply_inl, petalNowhereZeroEigenvec_apply_inr,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, inv_pow,
        Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 12 * m)]
      field_simp [hm_pos.ne']
      ring
    · set i₀ : Fin m := ⟨(j : ℕ) - (m + 1), by have := j.isLt; omega⟩
      have h4 : ∑ i : Fin m,
          (2 * petalAntiBladeEigenvec m i₀ (.inr ⟨i, 0⟩) *
              petalAntiBladeEigenvec m i₀ (.inr ⟨i, 0⟩) +
            2 * petalAntiBladeEigenvec m i₀ (.inr ⟨i, 1⟩) *
              petalAntiBladeEigenvec m i₀ (.inr ⟨i, 1⟩)) = 4 := by
        rw [Finset.sum_eq_single i₀]
        · simp; norm_num
        · intro i _ hi; simp [hi]
        · intro hi; exact (hi (Finset.mem_univ i₀)).elim
      simp only [petalAntiBladeEigenvec_apply_inl, mul_zero, zero_add, h4]
      norm_num
  have hoff : ∀ j₁ j₂, j₁ ≠ j₂ → lam j₁ = lam j₂ →
      ∑ v : V, ((friendshipGraph m).degree v : ℝ) * F j₁ v * F j₂ v = 0 := by
    intro j₁ j₂ hne hμ
    have hj_ne : (j₁ : ℕ) ≠ (j₂ : ℕ) := fun h ↦ hne (Fin.ext h)
    rw [hsum_deg]
    dsimp [lam] at hμ
    by_cases h10 : (j₁ : ℕ) = 0
    · by_cases h20 : (j₂ : ℕ) = 0
      · exact (hj_ne (h10.trans h20.symm)).elim
      · simp only [h10, h20, ↓reduceIte] at hμ
        split_ifs at hμ <;> norm_num at hμ
    · by_cases h20 : (j₂ : ℕ) = 0
      · simp only [h10, h20, ↓reduceIte] at hμ
        split_ifs at hμ <;> norm_num at hμ
      · by_cases h1m : (j₁ : ℕ) < m
        · have h2m : (j₂ : ℕ) < m := by
            by_contra h2m
            simp only [h10, h20, h1m, h2m, ↓reduceIte] at hμ
            norm_num at hμ
          simp only [F, h10, h20, h1m, h2m, ↓reduceDIte, petalSymBladeEigenvec_apply_inl,
            petalSymBladeEigenvec_apply_inr, mul_zero, zero_add]
          rw [sum_four_meanZeroBasis]
          have hr_ne : (⟨(j₁ : ℕ) - 1, by omega⟩ : Fin (m - 1)) ≠ ⟨(j₂ : ℕ) - 1, by omega⟩ :=
            fun h ↦ hj_ne (by have := congrArg Fin.val h; dsimp at this; omega)
          simp only [hr_ne, ↓reduceIte]
        · have h2m : ¬ (j₂ : ℕ) < m := fun h2m ↦ by
            simp only [h10, h20, h1m, h2m, ↓reduceIte] at hμ
            norm_num at hμ
          simp only [F, h10, h20, h1m, h2m, ↓reduceDIte]
          by_cases h1eq : (j₁ : ℕ) = m <;> by_cases h2eq : (j₂ : ℕ) = m
          · exact (hj_ne (h1eq.trans h2eq.symm)).elim
          · set i₂ : Fin m := ⟨(j₂ : ℕ) - (m + 1), by have := j₂.isLt; omega⟩
            simp only [h1eq, h2eq, ↓reduceDIte, petalNowhereZeroEigenvec_apply_inl,
              petalNowhereZeroEigenvec_apply_inr, petalAntiBladeEigenvec_apply_inl,
              petalAntiBladeEigenvec_apply_inr, mul_zero, zero_add]
            refine Finset.sum_eq_zero fun i _ ↦ ?_
            by_cases hi : i = i₂
            · subst hi; simp
            · simp [hi]
          · set i₁ : Fin m := ⟨(j₁ : ℕ) - (m + 1), by have := j₁.isLt; omega⟩
            simp only [h1eq, h2eq, ↓reduceDIte, petalNowhereZeroEigenvec_apply_inl,
              petalNowhereZeroEigenvec_apply_inr, petalAntiBladeEigenvec_apply_inl,
              petalAntiBladeEigenvec_apply_inr, mul_zero, zero_mul, zero_add]
            refine Finset.sum_eq_zero fun i _ ↦ ?_
            by_cases hi : i = i₁
            · subst hi; simp
            · simp [hi]
          · set i₁ : Fin m := ⟨(j₁ : ℕ) - (m + 1), by have := j₁.isLt; omega⟩
            set i₂ : Fin m := ⟨(j₂ : ℕ) - (m + 1), by have := j₂.isLt; omega⟩
            have hi_ne : i₁ ≠ i₂ := fun h ↦ hj_ne (by
              have := congrArg Fin.val h; dsimp [i₁, i₂] at this; omega)
            simp only [h1eq, h2eq, ↓reduceDIte, petalAntiBladeEigenvec_apply_inl,
              petalAntiBladeEigenvec_apply_inr, mul_zero, zero_add]
            refine Finset.sum_eq_zero fun i _ ↦ ?_
            by_cases hi1 : i = i₁
            · subst hi1; simp [hi_ne]
            · simp [hi1]
  exact congr_fun
    (ascNormLapEigenvalue_eq_of_rwNormLap_system (friendshipGraph m) hdeg lam hlam F sc heig
      hdiag hoff) k

/-- Range characterization of `(friendshipGraph m).ascNormLapEigenvalue` (`1 ≤ m`): `0` and `3 / 2`
always occur, and `1 / 2` occurs if and only if `2 ≤ m`. -/
theorem mem_range_ascNormLapEigenvalue_friendshipGraph_iff {m : ℕ} (hm : 1 ≤ m) (μ : ℝ) :
    μ ∈ Set.range (friendshipGraph m).ascNormLapEigenvalue ↔
      μ = 0 ∨ (2 ≤ m ∧ μ = 1 / 2) ∨ μ = 3 / 2 := by
  have hcard : Fintype.card (Fin 1 ⊕ Σ _ : Fin m, Fin 2) = 2 * m + 1 :=
    card_friendshipGraph_verts m
  constructor
  · rintro ⟨k, rfl⟩
    rw [ascNormLapEigenvalue_friendshipGraph hm k]
    split_ifs with hk0 hkm
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨by omega, rfl⟩)
    · exact Or.inr (Or.inr rfl)
  · rintro (rfl | ⟨hm2, rfl⟩ | rfl)
    · refine ⟨⟨0, by omega⟩, ?_⟩
      rw [ascNormLapEigenvalue_friendshipGraph hm]
      simp
    · refine ⟨⟨1, by omega⟩, ?_⟩
      rw [ascNormLapEigenvalue_friendshipGraph hm]
      have h1m : 1 < m := by omega
      simp [h1m]
    · refine ⟨⟨m, by omega⟩, ?_⟩
      rw [ascNormLapEigenvalue_friendshipGraph hm]
      have hm0 : m ≠ 0 := by omega
      simp [hm0]

/-- For `1 ≤ m`, the normalized Laplacian spectral gap of `friendshipGraph m` from `1` is achieved
at `1 / 2`: every eigenvalue has distance at least `1 / 2` from `1`, and some eigenvalue attains
distance `1 / 2`. -/
theorem inf_abs_one_sub_ascNormLapEigenvalue_friendshipGraph {m : ℕ} (hm : 1 ≤ m) :
    (∀ k, (1 / 2 : ℝ) ≤ |1 - (friendshipGraph m).ascNormLapEigenvalue k|) ∧
      ∃ k, |1 - (friendshipGraph m).ascNormLapEigenvalue k| = 1 / 2 := by
  have hcard : Fintype.card (Fin 1 ⊕ Σ _ : Fin m, Fin 2) = 2 * m + 1 :=
    card_friendshipGraph_verts m
  refine ⟨fun k ↦ ?_, ⟨⟨m, by omega⟩, ?_⟩⟩
  · rw [ascNormLapEigenvalue_friendshipGraph hm k]
    split_ifs <;> norm_num
  · rw [ascNormLapEigenvalue_friendshipGraph hm]
    have hm0 : m ≠ 0 := by omega
    simp only [hm0, lt_irrefl, ↓reduceIte]
    norm_num

/-- Every finite petal graph admits a nowhere-zero eigenfunction of `G.rwNormLap` with eigenvalue
`3 / 2`. -/
theorem IsPetalGraph.exists_nowhere_zero_rwNormLap_three_halves {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hG : (IsPetalGraph G)) :
    ∃ f : V → ℝ, (∀ v : V, f v ≠ 0) ∧ G.rwNormLap f = (3 / 2 : ℝ) • f := by
  obtain ⟨m, hm, ⟨e⟩⟩ := hG
  refine ⟨petalNowhereZeroEigenvec m ∘ e, fun v ↦ petalNowhereZeroEigenvec_ne_zero m (e v), ?_⟩
  rw [iso_rwNormLap_comp e, rwNormLap_petalNowhereZeroEigenvec hm]
  rfl

/-- Every finite petal graph has normalized Laplacian spectral gap from `1` equal to `1 / 2`. -/
theorem IsPetalGraph.inf_abs_one_sub_ascNormLapEigenvalue {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hG : (IsPetalGraph G)) :
    (∀ k, (1 / 2 : ℝ) ≤ |1 - G.ascNormLapEigenvalue k|) ∧
      ∃ k, |1 - G.ascNormLapEigenvalue k| = 1 / 2 := by
  obtain ⟨m, hm, ⟨e⟩⟩ := hG
  exact iso_inf_abs_one_sub_ascNormLapEigenvalue e
    (inf_abs_one_sub_ascNormLapEigenvalue_friendshipGraph hm)

end PetalGraphSpectra

/-! ### 2. Exact Normalized Laplacian Spectrum and Eigenfunctions of Bipartite Book Graphs -/

section BipartiteBookGraphSpectra

private lemma sum_bipartiteBook_verts {m : ℕ} (φ : (Fin 2 ⊕ (Fin m × Fin 2)) → ℝ) :
    ∑ v, φ v = φ (.inl 0) + φ (.inl 1) + ∑ i : Fin m, (φ (.inr (i, 0)) + φ (.inr (i, 1))) := by
  rw [Fintype.sum_sum_type, Fin.sum_univ_two]
  congr 1
  rw [Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun i _ ↦ Fin.sum_univ_two fun b ↦ φ (.inr (i, b))

private lemma rwNormLap_bipartiteBookGraph_inl {m : ℕ} (hm : 1 ≤ m)
    (f : (Fin 2 ⊕ (Fin m × Fin 2)) → ℝ) (b : Fin 2) :
    (bipartiteBookGraph m).rwNormLap f (.inl b) =
      f (.inl b) - (m : ℝ)⁻¹ * ∑ i : Fin m, f (.inr (i, b)) := by
  have hd : 0 < (bipartiteBookGraph m).degree (.inl b) := by
    rw [degree_bipartiteBookGraph_inl]; exact hm
  rw [rwNormLap_apply_of_degree_pos _ f hd, degree_bipartiteBookGraph_inl,
    neighborFinset_bipartiteBookGraph_inl, Finset.sum_map]
  rfl

private lemma rwNormLap_bipartiteBookGraph_inr {m : ℕ}
    (f : (Fin 2 ⊕ (Fin m × Fin 2)) → ℝ) (i : Fin m) (b : Fin 2) :
    (bipartiteBookGraph m).rwNormLap f (.inr (i, b)) =
      f (.inr (i, b)) - 2⁻¹ * (f (.inl b) + f (.inr (i, 1 - b))) := by
  have hd : 0 < (bipartiteBookGraph m).degree (.inr (i, b)) := by
    rw [degree_bipartiteBookGraph_inr]; decide
  rw [rwNormLap_apply_of_degree_pos _ f hd, degree_bipartiteBookGraph_inr,
    neighborFinset_bipartiteBookGraph_inr, Finset.sum_pair (by simp)]
  norm_num

/-- Constant eigenfunction `1` of `(bipartiteBookGraph m).rwNormLap` for eigenvalue `0`. -/
def bookConstEigenvec (m : ℕ) : (Fin 2 ⊕ (Fin m × Fin 2)) → ℝ := fun _ ↦ 1

/-- Definitional unfolding of `bookConstEigenvec`. -/
theorem bookConstEigenvec_def (m : ℕ) : bookConstEigenvec m = fun _ ↦ 1 := rfl

@[simp, grind =]
theorem bookConstEigenvec_apply (m : ℕ) (x : Fin 2 ⊕ (Fin m × Fin 2)) :
    bookConstEigenvec m x = 1 := rfl

/-- For `1 ≤ m`, `bookConstEigenvec m` is an eigenfunction of `(bipartiteBookGraph m).rwNormLap`
with eigenvalue `0`. -/
theorem rwNormLap_bookConstEigenvec {m : ℕ} (hm : 1 ≤ m) :
    (bipartiteBookGraph m).rwNormLap (bookConstEigenvec m) = (0 : ℝ) • bookConstEigenvec m := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  ext x
  rcases x with b | ⟨i, b⟩
  · rw [rwNormLap_bipartiteBookGraph_inl hm]
    simp only [bookConstEigenvec_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, Pi.smul_apply, zero_smul]
    field_simp [hm0]
    ring
  · rw [rwNormLap_bipartiteBookGraph_inr]
    simp only [bookConstEigenvec_apply, Pi.smul_apply, zero_smul]
    ring

/-- Bipartite alternating eigenfunction of `(bipartiteBookGraph m).rwNormLap` for eigenvalue `2`,
taking values `1` on `{.inl 0} ∪ {.inr (i, 1)}` and `-1` on `{.inl 1} ∪ {.inr (i, 0)}`. -/
def bookAltEigenvec (m : ℕ) : (Fin 2 ⊕ (Fin m × Fin 2)) → ℝ
  | .inl b => if b = 0 then 1 else -1
  | .inr (_, b) => if b = 0 then -1 else 1

/-- Definitional unfolding of `bookAltEigenvec`. -/
theorem bookAltEigenvec_def (m : ℕ) :
    bookAltEigenvec m = fun x ↦
      match x with
      | .inl b => if b = 0 then 1 else -1
      | .inr (_, b) => if b = 0 then -1 else 1 := rfl

@[simp, grind =]
theorem bookAltEigenvec_apply_inl (m : ℕ) (b : Fin 2) :
    bookAltEigenvec m (.inl b) = if b = 0 then 1 else -1 := rfl

@[simp, grind =]
theorem bookAltEigenvec_apply_inr (m : ℕ) (p : Fin m × Fin 2) :
    bookAltEigenvec m (.inr p) = if p.2 = 0 then -1 else 1 := rfl

/-- For `1 ≤ m`, `bookAltEigenvec m` is an eigenfunction of `(bipartiteBookGraph m).rwNormLap` with
eigenvalue `2`. -/
theorem rwNormLap_bookAltEigenvec {m : ℕ} (hm : 1 ≤ m) :
    (bipartiteBookGraph m).rwNormLap (bookAltEigenvec m) = (2 : ℝ) • bookAltEigenvec m := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  ext x
  rcases x with b | ⟨i, b⟩
  · rw [rwNormLap_bipartiteBookGraph_inl hm]
    fin_cases b <;> dsimp <;>
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] <;>
      field_simp [hm0] <;> ring
  · rw [rwNormLap_bipartiteBookGraph_inr]
    fin_cases b <;> norm_num

/-- Nowhere-zero eigenfunction of `(bipartiteBookGraph m).rwNormLap` for eigenvalue `1 / 2`, equal
to `2` at `.inl 0`, `-2` at `.inl 1`, `1` at `.inr (i, 0)`, and `-1` at `.inr (i, 1)`. -/
def bookNowhereZeroHalfEigenvec (m : ℕ) : (Fin 2 ⊕ (Fin m × Fin 2)) → ℝ
  | .inl b => if b = 0 then 2 else -2
  | .inr (_, b) => if b = 0 then 1 else -1

/-- Definitional unfolding of `bookNowhereZeroHalfEigenvec`. -/
theorem bookNowhereZeroHalfEigenvec_def (m : ℕ) :
    bookNowhereZeroHalfEigenvec m = fun x ↦
      match x with
      | .inl b => if b = 0 then 2 else -2
      | .inr (_, b) => if b = 0 then 1 else -1 := rfl

@[simp, grind =]
theorem bookNowhereZeroHalfEigenvec_apply_inl (m : ℕ) (b : Fin 2) :
    bookNowhereZeroHalfEigenvec m (.inl b) = if b = 0 then 2 else -2 := rfl

@[simp, grind =]
theorem bookNowhereZeroHalfEigenvec_apply_inr (m : ℕ) (p : Fin m × Fin 2) :
    bookNowhereZeroHalfEigenvec m (.inr p) = if p.2 = 0 then 1 else -1 := rfl

/-- `bookNowhereZeroHalfEigenvec m` is nowhere zero on `Fin 2 ⊕ (Fin m × Fin 2)`. -/
theorem bookNowhereZeroHalfEigenvec_ne_zero (m : ℕ) (x : Fin 2 ⊕ (Fin m × Fin 2)) :
    bookNowhereZeroHalfEigenvec m x ≠ 0 := by
  rcases x with b | ⟨_, b⟩ <;> fin_cases b <;> norm_num

/-- For `1 ≤ m`, `bookNowhereZeroHalfEigenvec m` is an eigenfunction of
`(bipartiteBookGraph m).rwNormLap` with eigenvalue `1 / 2`. -/
theorem rwNormLap_bookNowhereZeroHalfEigenvec {m : ℕ} (hm : 1 ≤ m) :
    (bipartiteBookGraph m).rwNormLap (bookNowhereZeroHalfEigenvec m) =
      (1 / 2 : ℝ) • bookNowhereZeroHalfEigenvec m := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  ext x
  rcases x with b | ⟨i, b⟩
  · rw [rwNormLap_bipartiteBookGraph_inl hm]
    fin_cases b <;> dsimp <;>
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] <;>
      field_simp [hm0] <;> ring
  · rw [rwNormLap_bipartiteBookGraph_inr]
    fin_cases b <;> norm_num

/-- Nowhere-zero eigenfunction of `(bipartiteBookGraph m).rwNormLap` for eigenvalue `3 / 2`, equal
to `2` on both hubs `.inl _` and `-1` on every page vertex `.inr _`. -/
def bookNowhereZeroThreeHalvesEigenvec (m : ℕ) : (Fin 2 ⊕ (Fin m × Fin 2)) → ℝ
  | .inl _ => 2
  | .inr _ => -1

/-- Definitional unfolding of `bookNowhereZeroThreeHalvesEigenvec`. -/
theorem bookNowhereZeroThreeHalvesEigenvec_def (m : ℕ) :
    bookNowhereZeroThreeHalvesEigenvec m = fun x ↦
      match x with
      | .inl _ => 2
      | .inr _ => -1 := rfl

@[simp, grind =]
theorem bookNowhereZeroThreeHalvesEigenvec_apply_inl (m : ℕ) (b : Fin 2) :
    bookNowhereZeroThreeHalvesEigenvec m (.inl b) = 2 := rfl

@[simp, grind =]
theorem bookNowhereZeroThreeHalvesEigenvec_apply_inr (m : ℕ) (p : Fin m × Fin 2) :
    bookNowhereZeroThreeHalvesEigenvec m (.inr p) = -1 := rfl

/-- `bookNowhereZeroThreeHalvesEigenvec m` is nowhere zero on
`Fin 2 ⊕ (Fin m × Fin 2)`. -/
theorem bookNowhereZeroThreeHalvesEigenvec_ne_zero (m : ℕ) (x : Fin 2 ⊕ (Fin m × Fin 2)) :
    bookNowhereZeroThreeHalvesEigenvec m x ≠ 0 := by
  rcases x with _ | _ <;> norm_num

/-- For `1 ≤ m`, `bookNowhereZeroThreeHalvesEigenvec m` is an eigenfunction of
`(bipartiteBookGraph m).rwNormLap` with eigenvalue `3 / 2`. -/
theorem rwNormLap_bookNowhereZeroThreeHalvesEigenvec {m : ℕ} (hm : 1 ≤ m) :
    (bipartiteBookGraph m).rwNormLap (bookNowhereZeroThreeHalvesEigenvec m) =
      (3 / 2 : ℝ) • bookNowhereZeroThreeHalvesEigenvec m := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  ext x
  rcases x with b | ⟨i, b⟩
  · rw [rwNormLap_bipartiteBookGraph_inl hm]
    simp only [bookNowhereZeroThreeHalvesEigenvec_apply_inl,
      bookNowhereZeroThreeHalvesEigenvec_apply_inr, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Pi.smul_apply, smul_eq_mul]
    field_simp [hm0]
    ring
  · rw [rwNormLap_bipartiteBookGraph_inr]
    simp only [bookNowhereZeroThreeHalvesEigenvec_apply_inl,
      bookNowhereZeroThreeHalvesEigenvec_apply_inr, Pi.smul_apply, smul_eq_mul]
    ring

/-- Mean-zero symmetric page eigenfunctions of `(bipartiteBookGraph m).rwNormLap` for eigenvalue
`1 / 2`, vanishing on both hubs and taking value `meanZeroBasis m r i` on both vertices
`.inr (i, 0)` and `.inr (i, 1)` of page `i`. -/
noncomputable def bookSymPageEigenvec (m : ℕ) (r : Fin (m - 1)) :
    (Fin 2 ⊕ (Fin m × Fin 2)) → ℝ
  | .inl _ => 0
  | .inr (i, _) => meanZeroBasis m r i

/-- Definitional unfolding of `bookSymPageEigenvec`. -/
theorem bookSymPageEigenvec_def (m : ℕ) (r : Fin (m - 1)) :
    bookSymPageEigenvec m r = fun x ↦
      match x with
      | .inl _ => 0
      | .inr (i, _) => meanZeroBasis m r i := rfl

@[simp, grind =]
theorem bookSymPageEigenvec_apply_inl (m : ℕ) (r : Fin (m - 1)) (b : Fin 2) :
    bookSymPageEigenvec m r (.inl b) = 0 := rfl

@[simp, grind =]
theorem bookSymPageEigenvec_apply_inr (m : ℕ) (r : Fin (m - 1)) (i : Fin m) (b : Fin 2) :
    bookSymPageEigenvec m r (.inr (i, b)) = meanZeroBasis m r i := rfl

/-- Each `bookSymPageEigenvec m r` is an eigenfunction of `(bipartiteBookGraph m).rwNormLap` for
eigenvalue `1 / 2`. -/
theorem rwNormLap_bookSymPageEigenvec (m : ℕ) (r : Fin (m - 1)) :
    (bipartiteBookGraph m).rwNormLap (bookSymPageEigenvec m r) =
      (1 / 2 : ℝ) • bookSymPageEigenvec m r := by
  have hm : 1 ≤ m := by have := r.isLt; omega
  ext x
  rcases x with b | ⟨i, b⟩
  · rw [rwNormLap_bipartiteBookGraph_inl hm]
    simp [sum_meanZeroBasis m r]
  · rw [rwNormLap_bipartiteBookGraph_inr]
    simp only [bookSymPageEigenvec_apply_inl, bookSymPageEigenvec_apply_inr, zero_add,
      Pi.smul_apply, smul_eq_mul]
    ring

/-- Mean-zero antisymmetric page eigenfunctions of `(bipartiteBookGraph m).rwNormLap` for
eigenvalue `3 / 2`, vanishing on both hubs and taking values `meanZeroBasis m r i` at `.inr (i, 0)`
and `-meanZeroBasis m r i` at `.inr (i, 1)`. -/
noncomputable def bookAntiPageEigenvec (m : ℕ) (r : Fin (m - 1)) :
    (Fin 2 ⊕ (Fin m × Fin 2)) → ℝ
  | .inl _ => 0
  | .inr (i, b) => if b = 0 then meanZeroBasis m r i else -meanZeroBasis m r i

/-- Definitional unfolding of `bookAntiPageEigenvec`. -/
theorem bookAntiPageEigenvec_def (m : ℕ) (r : Fin (m - 1)) :
    bookAntiPageEigenvec m r = fun x ↦
      match x with
      | .inl _ => 0
      | .inr (i, b) => if b = 0 then meanZeroBasis m r i else -meanZeroBasis m r i := rfl

@[simp, grind =]
theorem bookAntiPageEigenvec_apply_inl (m : ℕ) (r : Fin (m - 1)) (b : Fin 2) :
    bookAntiPageEigenvec m r (.inl b) = 0 := rfl

@[simp, grind =]
theorem bookAntiPageEigenvec_apply_inr (m : ℕ) (r : Fin (m - 1)) (i : Fin m) (b : Fin 2) :
    bookAntiPageEigenvec m r (.inr (i, b)) =
      if b = 0 then meanZeroBasis m r i else -meanZeroBasis m r i := rfl

/-- Each `bookAntiPageEigenvec m r` is an eigenfunction of `(bipartiteBookGraph m).rwNormLap` for
eigenvalue `3 / 2`. -/
theorem rwNormLap_bookAntiPageEigenvec (m : ℕ) (r : Fin (m - 1)) :
    (bipartiteBookGraph m).rwNormLap (bookAntiPageEigenvec m r) =
      (3 / 2 : ℝ) • bookAntiPageEigenvec m r := by
  have hm : 1 ≤ m := by have := r.isLt; omega
  ext x
  rcases x with b | ⟨i, b⟩
  · rw [rwNormLap_bipartiteBookGraph_inl hm]
    fin_cases b <;> simp [Finset.sum_neg_distrib, sum_meanZeroBasis m r]
  · rw [rwNormLap_bipartiteBookGraph_inr]
    fin_cases b
    · change bookAntiPageEigenvec m r (.inr (i, 0)) -
          2⁻¹ * (bookAntiPageEigenvec m r (.inl 0) +
            bookAntiPageEigenvec m r (.inr (i, 1))) =
        (3 / 2 : ℝ) * bookAntiPageEigenvec m r (.inr (i, 0))
      simp only [bookAntiPageEigenvec_apply_inl, bookAntiPageEigenvec_apply_inr,
        fin_two_one_eq_zero, ↓reduceIte, zero_add]
      ring
    · change bookAntiPageEigenvec m r (.inr (i, 1)) -
          2⁻¹ * (bookAntiPageEigenvec m r (.inl 1) +
            bookAntiPageEigenvec m r (.inr (i, 0))) =
        (3 / 2 : ℝ) * bookAntiPageEigenvec m r (.inr (i, 1))
      simp only [bookAntiPageEigenvec_apply_inl, bookAntiPageEigenvec_apply_inr,
        fin_two_one_eq_zero, ↓reduceIte, zero_add]
      ring

private noncomputable def bipartiteBookEigenvecSystem {m : ℕ} (hm : 1 ≤ m)
    (j : Fin (Fintype.card (Fin 2 ⊕ (Fin m × Fin 2)))) : (Fin 2 ⊕ (Fin m × Fin 2)) → ℝ :=
  if _ : (j : ℕ) = 0 then bookConstEigenvec m
  else if _ : (j : ℕ) = 1 then bookNowhereZeroHalfEigenvec m
  else if _ : (j : ℕ) ≤ m then bookSymPageEigenvec m ⟨(j : ℕ) - 2, by omega⟩
  else if _ : (j : ℕ) = m + 1 then bookNowhereZeroThreeHalvesEigenvec m
  else if _ : (j : ℕ) ≤ 2 * m then bookAntiPageEigenvec m ⟨(j : ℕ) - (m + 2), by omega⟩
  else bookAltEigenvec m

private lemma sum_deg_bipartiteBookGraph {m : ℕ} (f g : (Fin 2 ⊕ (Fin m × Fin 2)) → ℝ) :
    ∑ v, ((bipartiteBookGraph m).degree v : ℝ) * f v * g v =
      (m : ℝ) * f (.inl 0) * g (.inl 0) + (m : ℝ) * f (.inl 1) * g (.inl 1) +
        ∑ i : Fin m, (2 * f (.inr (i, 0)) * g (.inr (i, 0)) +
          2 * f (.inr (i, 1)) * g (.inr (i, 1))) := by
  rw [sum_bipartiteBook_verts]
  simp [degree_bipartiteBookGraph_inl, degree_bipartiteBookGraph_inr]

private lemma bipartiteBookEigenvecSystem_orthog {m : ℕ} (hm : 1 ≤ m)
    {j₁ j₂ : Fin (Fintype.card (Fin 2 ⊕ (Fin m × Fin 2)))} (hne : j₁ ≠ j₂)
    (hμ : (if (j₁ : ℕ) = 0 then (0 : ℝ) else if (j₁ : ℕ) ≤ m then 1 / 2
            else if (j₁ : ℕ) ≤ 2 * m then 3 / 2 else 2) =
          (if (j₂ : ℕ) = 0 then (0 : ℝ) else if (j₂ : ℕ) ≤ m then 1 / 2
            else if (j₂ : ℕ) ≤ 2 * m then 3 / 2 else 2)) :
    ∑ v, ((bipartiteBookGraph m).degree v : ℝ) *
      bipartiteBookEigenvecSystem hm j₁ v * bipartiteBookEigenvecSystem hm j₂ v = 0 := by
  have hcard : Fintype.card (Fin 2 ⊕ (Fin m × Fin 2)) = 2 * m + 2 :=
    card_bipartiteBookGraph_verts m
  have hj_ne : (j₁ : ℕ) ≠ (j₂ : ℕ) := fun h ↦ hne (Fin.ext h)
  rw [sum_deg_bipartiteBookGraph]
  by_cases h10 : (j₁ : ℕ) = 0
  · by_cases h20 : (j₂ : ℕ) = 0
    · exact (hj_ne (h10.trans h20.symm)).elim
    · simp only [h10, h20, ↓reduceIte] at hμ; split_ifs at hμ <;> norm_num at hμ
  · by_cases h20 : (j₂ : ℕ) = 0
    · simp only [h10, h20, ↓reduceIte] at hμ; split_ifs at hμ <;> norm_num at hμ
    · by_cases h1m : (j₁ : ℕ) ≤ m
      · have h2m : (j₂ : ℕ) ≤ m := by
          by_contra h2m
          simp only [h10, h20, h1m, h2m, ↓reduceIte] at hμ; split_ifs at hμ <;> norm_num at hμ
        simp only [bipartiteBookEigenvecSystem, h10, h20, h1m, h2m, ↓reduceDIte]
        by_cases h11 : (j₁ : ℕ) = 1 <;> by_cases h21 : (j₂ : ℕ) = 1
        · exact (hj_ne (h11.trans h21.symm)).elim
        · simp only [h11, h21, ↓reduceDIte, bookNowhereZeroHalfEigenvec_apply_inl,
            bookNowhereZeroHalfEigenvec_apply_inr, bookSymPageEigenvec_apply_inl,
            bookSymPageEigenvec_apply_inr, fin_two_one_eq_zero, ↓reduceIte, mul_zero, add_zero,
            zero_add]
          exact Finset.sum_eq_zero fun _ _ ↦ by ring
        · simp only [h11, h21, ↓reduceDIte, bookNowhereZeroHalfEigenvec_apply_inl,
            bookNowhereZeroHalfEigenvec_apply_inr, bookSymPageEigenvec_apply_inl,
            bookSymPageEigenvec_apply_inr, fin_two_one_eq_zero, ↓reduceIte, mul_zero, zero_mul,
            add_zero, zero_add]
          exact Finset.sum_eq_zero fun _ _ ↦ by ring
        · simp only [h11, h21, ↓reduceDIte, bookSymPageEigenvec_apply_inl,
            bookSymPageEigenvec_apply_inr, mul_zero, add_zero, zero_add]
          rw [sum_four_meanZeroBasis]
          have hr_ne : (⟨(j₁ : ℕ) - 2, by omega⟩ : Fin (m - 1)) ≠ ⟨(j₂ : ℕ) - 2, by omega⟩ :=
            fun h ↦ hj_ne (by have := congrArg Fin.val h; dsimp at this; omega)
          simp only [hr_ne, ↓reduceIte]
      · have h2m : ¬ (j₂ : ℕ) ≤ m := fun h2m ↦ by
          simp only [h10, h20, h1m, h2m, ↓reduceIte] at hμ; split_ifs at hμ <;> norm_num at hμ
        by_cases h12m : (j₁ : ℕ) ≤ 2 * m
        · have h22m : (j₂ : ℕ) ≤ 2 * m := by
            by_contra h22m
            simp only [h10, h20, h1m, h2m, h12m, h22m, ↓reduceIte] at hμ; norm_num at hμ
          simp only [bipartiteBookEigenvecSystem, h10, h20,
            show (j₁ : ℕ) ≠ 1 by omega, show (j₂ : ℕ) ≠ 1 by omega, h1m, h2m, h12m, h22m,
            ↓reduceDIte]
          by_cases h1mp1 : (j₁ : ℕ) = m + 1 <;> by_cases h2mp1 : (j₂ : ℕ) = m + 1
          · exact (hj_ne (h1mp1.trans h2mp1.symm)).elim
          · simp only [h1mp1, h2mp1, ↓reduceDIte, bookNowhereZeroThreeHalvesEigenvec_apply_inl,
              bookNowhereZeroThreeHalvesEigenvec_apply_inr, bookAntiPageEigenvec_apply_inl,
              bookAntiPageEigenvec_apply_inr, fin_two_one_eq_zero, ↓reduceIte, mul_zero, add_zero,
              zero_add]
            exact Finset.sum_eq_zero fun _ _ ↦ by ring
          · simp only [h1mp1, h2mp1, ↓reduceDIte, bookNowhereZeroThreeHalvesEigenvec_apply_inl,
              bookNowhereZeroThreeHalvesEigenvec_apply_inr, bookAntiPageEigenvec_apply_inl,
              bookAntiPageEigenvec_apply_inr, fin_two_one_eq_zero, ↓reduceIte, mul_zero, zero_mul,
              add_zero, zero_add]
            exact Finset.sum_eq_zero fun _ _ ↦ by ring
          · simp only [h1mp1, h2mp1, ↓reduceDIte, bookAntiPageEigenvec_apply_inl,
              bookAntiPageEigenvec_apply_inr, fin_two_one_eq_zero, ↓reduceIte, mul_zero, add_zero,
              zero_add]
            rw [sum_four_neg_meanZeroBasis]
            have hr_ne :
                (⟨(j₁ : ℕ) - (m + 2), by omega⟩ : Fin (m - 1)) ≠ ⟨(j₂ : ℕ) - (m + 2), by omega⟩ :=
              fun h ↦ hj_ne (by have := congrArg Fin.val h; dsimp at this; omega)
            simp only [hr_ne, ↓reduceIte]
        · have h22m : ¬ (j₂ : ℕ) ≤ 2 * m := fun h22m ↦ by
            simp only [h10, h20, h1m, h2m, h12m, h22m, ↓reduceIte] at hμ; norm_num at hμ
          have h1lt := j₁.isLt
          have h2lt := j₂.isLt
          omega

/-- Exact ascending normalized Laplacian eigenvalues of the `m`-book graph
`bipartiteBookGraph m` (`1 ≤ m`): `0` with multiplicity `1`, `1 / 2` with multiplicity
`m`, `3 / 2` with multiplicity `m`, and `2` with multiplicity `1`. -/
theorem ascNormLapEigenvalue_bipartiteBookGraph {m : ℕ} (hm : 1 ≤ m)
    (k : Fin (Fintype.card (Fin 2 ⊕ (Fin m × Fin 2)))) :
    (bipartiteBookGraph m).ascNormLapEigenvalue k =
      if (k : ℕ) = 0 then 0
      else if (k : ℕ) ≤ m then 1 / 2
      else if (k : ℕ) ≤ 2 * m then 3 / 2
      else 2 := by
  let V := Fin 2 ⊕ (Fin m × Fin 2)
  have hdeg : ∀ v : V, 0 < (bipartiteBookGraph m).degree v := fun v ↦ by
    rcases v with b | p
    · rw [degree_bipartiteBookGraph_inl]; exact hm
    · rw [degree_bipartiteBookGraph_inr]; decide
  let lam : Fin (Fintype.card V) → ℝ := fun j ↦
    if (j : ℕ) = 0 then 0
    else if (j : ℕ) ≤ m then 1 / 2
    else if (j : ℕ) ≤ 2 * m then 3 / 2
    else 2
  have hlam : Monotone lam := fun i j hij ↦ by
    have hij' : (i : ℕ) ≤ (j : ℕ) := hij
    dsimp [lam]; split_ifs <;> first | omega | norm_num
  let sc : Fin (Fintype.card V) → ℝ := fun j ↦
    if (j : ℕ) = 0 then (Real.sqrt (6 * m))⁻¹
    else if (j : ℕ) = 1 then (Real.sqrt (12 * m))⁻¹
    else if (j : ℕ) ≤ m then 1 / 2
    else if (j : ℕ) = m + 1 then (Real.sqrt (12 * m))⁻¹
    else if (j : ℕ) ≤ 2 * m then 1 / 2
    else (Real.sqrt (6 * m))⁻¹
  have heig : ∀ j, (bipartiteBookGraph m).rwNormLap (bipartiteBookEigenvecSystem hm j) =
      lam j • bipartiteBookEigenvecSystem hm j := fun j ↦ by
    dsimp only [bipartiteBookEigenvecSystem]
    split_ifs with hj0 hj1 hjm hjmp1 hj2m
    · simp only [lam, hj0, ↓reduceIte]
      exact rwNormLap_bookConstEigenvec hm
    · have hjm : (j : ℕ) ≤ m := by omega
      simp only [lam, hj0, hjm, ↓reduceIte]
      exact rwNormLap_bookNowhereZeroHalfEigenvec hm
    · simp only [lam, hj0, hjm, ↓reduceIte]
      exact rwNormLap_bookSymPageEigenvec m _
    · have hj2m : (j : ℕ) ≤ 2 * m := by omega
      simp only [lam, hj0, hjm, hj2m, ↓reduceIte]
      exact rwNormLap_bookNowhereZeroThreeHalvesEigenvec hm
    · simp only [lam, hj0, hjm, hj2m, ↓reduceIte]
      exact rwNormLap_bookAntiPageEigenvec m _
    · simp only [lam, hj0, hjm, hj2m, ↓reduceIte]
      exact rwNormLap_bookAltEigenvec hm
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hdiag : ∀ j, sc j ^ 2 *
      (∑ v : V, ((bipartiteBookGraph m).degree v : ℝ) *
        bipartiteBookEigenvecSystem hm j v * bipartiteBookEigenvecSystem hm j v) = 1 := fun j ↦ by
    rw [sum_deg_bipartiteBookGraph]
    dsimp [bipartiteBookEigenvecSystem, sc]
    split_ifs with hj0 hj1 hjm hjmp1 hj2m
    · simp only [bookConstEigenvec_apply, mul_one, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, inv_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 6 * m)]
      field_simp [hm_pos.ne']; ring
    · simp only [bookNowhereZeroHalfEigenvec_apply_inl, bookNowhereZeroHalfEigenvec_apply_inr,
        fin_two_one_eq_zero, ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, inv_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 12 * m)]
      field_simp [hm_pos.ne']; ring
    · simp only [bookSymPageEigenvec_apply_inl, bookSymPageEigenvec_apply_inr, mul_zero,
        add_zero, zero_add]
      rw [sum_four_meanZeroBasis]
      simp only [↓reduceIte]
      norm_num
    · simp only [bookNowhereZeroThreeHalvesEigenvec_apply_inl,
        bookNowhereZeroThreeHalvesEigenvec_apply_inr, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, inv_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 12 * m)]
      field_simp [hm_pos.ne']; ring
    · simp only [bookAntiPageEigenvec_apply_inl, bookAntiPageEigenvec_apply_inr,
        fin_two_one_eq_zero, ↓reduceIte, mul_zero, add_zero, zero_add]
      rw [sum_four_neg_meanZeroBasis]
      simp only [↓reduceIte]
      norm_num
    · simp only [bookAltEigenvec_apply_inl, bookAltEigenvec_apply_inr, fin_two_one_eq_zero,
        ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, inv_pow,
        Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 6 * m)]
      field_simp [hm_pos.ne']; ring
  exact congr_fun
    (ascNormLapEigenvalue_eq_of_rwNormLap_system (bipartiteBookGraph m) hdeg lam hlam
      (bipartiteBookEigenvecSystem hm) sc heig hdiag
      (fun _ _ hne hμ ↦ bipartiteBookEigenvecSystem_orthog hm hne hμ)) k

/-- Range characterization of `(bipartiteBookGraph m).ascNormLapEigenvalue` (`1 ≤ m`): its distinct
eigenvalues are precisely `0`, `1 / 2`, `3 / 2`, and `2`. -/
theorem mem_range_ascNormLapEigenvalue_bipartiteBookGraph_iff {m : ℕ} (hm : 1 ≤ m) (μ : ℝ) :
    μ ∈ Set.range (bipartiteBookGraph m).ascNormLapEigenvalue ↔
      μ = 0 ∨ μ = 1 / 2 ∨ μ = 3 / 2 ∨ μ = 2 := by
  have hcard : Fintype.card (Fin 2 ⊕ (Fin m × Fin 2)) = 2 * m + 2 :=
    card_bipartiteBookGraph_verts m
  constructor
  · rintro ⟨k, rfl⟩
    rw [ascNormLapEigenvalue_bipartiteBookGraph hm k]
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
  · rintro (rfl | rfl | rfl | rfl)
    · refine ⟨⟨0, by omega⟩, ?_⟩
      rw [ascNormLapEigenvalue_bipartiteBookGraph hm]; simp
    · refine ⟨⟨1, by omega⟩, ?_⟩
      rw [ascNormLapEigenvalue_bipartiteBookGraph hm]; simp [hm]
    · refine ⟨⟨m + 1, by omega⟩, ?_⟩
      rw [ascNormLapEigenvalue_bipartiteBookGraph hm]
      have hle : m + 1 ≤ 2 * m := by omega
      simp [hle]
    · refine ⟨⟨2 * m + 1, by omega⟩, ?_⟩
      rw [ascNormLapEigenvalue_bipartiteBookGraph hm]
      have hnot1 : ¬ (2 * m + 1 ≤ m) := by omega
      simp [hnot1]

/-- For `1 ≤ m`, the normalized Laplacian spectral gap of `bipartiteBookGraph m` from `1` is
achieved at `1 / 2`: every eigenvalue has distance at least `1 / 2` from `1`, and some eigenvalue
attains distance `1 / 2`. -/
theorem inf_abs_one_sub_ascNormLapEigenvalue_bipartiteBookGraph {m : ℕ} (hm : 1 ≤ m) :
    (∀ k, (1 / 2 : ℝ) ≤ |1 - (bipartiteBookGraph m).ascNormLapEigenvalue k|) ∧
      ∃ k, |1 - (bipartiteBookGraph m).ascNormLapEigenvalue k| = 1 / 2 := by
  have hcard : Fintype.card (Fin 2 ⊕ (Fin m × Fin 2)) = 2 * m + 2 :=
    card_bipartiteBookGraph_verts m
  refine ⟨fun k ↦ ?_, ⟨⟨1, by omega⟩, ?_⟩⟩
  · rw [ascNormLapEigenvalue_bipartiteBookGraph hm k]
    split_ifs <;> norm_num
  · rw [ascNormLapEigenvalue_bipartiteBookGraph hm]
    have h10 : (1 : ℕ) ≠ 0 := by decide
    simp only [h10, hm, ↓reduceIte]
    norm_num

/-- Every finite bipartite book graph admits a nowhere-zero eigenfunction of `G.rwNormLap` with
eigenvalue `1 / 2`. -/
theorem IsBipartiteBookGraph.exists_nowhere_zero_rwNormLap_half {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hG : (IsBipartiteBookGraph G)) :
    ∃ f : V → ℝ, (∀ v : V, f v ≠ 0) ∧ G.rwNormLap f = (1 / 2 : ℝ) • f := by
  obtain ⟨m, hm, ⟨e⟩⟩ := hG
  refine ⟨bookNowhereZeroHalfEigenvec m ∘ e,
    fun v ↦ bookNowhereZeroHalfEigenvec_ne_zero m (e v), ?_⟩
  rw [iso_rwNormLap_comp e, rwNormLap_bookNowhereZeroHalfEigenvec hm]
  rfl

/-- Every finite bipartite book graph admits a nowhere-zero eigenfunction of `G.rwNormLap` with
eigenvalue `3 / 2`. -/
theorem IsBipartiteBookGraph.exists_nowhere_zero_rwNormLap_three_halves {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hG : (IsBipartiteBookGraph G)) :
    ∃ f : V → ℝ, (∀ v : V, f v ≠ 0) ∧ G.rwNormLap f = (3 / 2 : ℝ) • f := by
  obtain ⟨m, hm, ⟨e⟩⟩ := hG
  refine ⟨bookNowhereZeroThreeHalvesEigenvec m ∘ e,
    fun v ↦ bookNowhereZeroThreeHalvesEigenvec_ne_zero m (e v), ?_⟩
  rw [iso_rwNormLap_comp e, rwNormLap_bookNowhereZeroThreeHalvesEigenvec hm]
  rfl

/-- Every finite bipartite book graph has normalized Laplacian spectral gap from `1` equal to
`1 / 2`. -/
theorem IsBipartiteBookGraph.inf_abs_one_sub_ascNormLapEigenvalue {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hG : (IsBipartiteBookGraph G)) :
    (∀ k, (1 / 2 : ℝ) ≤ |1 - G.ascNormLapEigenvalue k|) ∧
      ∃ k, |1 - G.ascNormLapEigenvalue k| = 1 / 2 := by
  obtain ⟨m, hm, ⟨e⟩⟩ := hG
  exact iso_inf_abs_one_sub_ascNormLapEigenvalue e
    (inf_abs_one_sub_ascNormLapEigenvalue_bipartiteBookGraph hm)

end BipartiteBookGraphSpectra

/-! ### 3. Cycle Graph Normalized Laplacian Spectrum and Trigonometric Gap Bounds -/

section CycleGraphGap

/-- For `3 ≤ N`, the normalized Laplacian eigenvalues of `SimpleGraph.cycleGraph N` are precisely
`1 - Real.cos (2 * Real.pi * k / N)` for `0 ≤ k < N`. -/
theorem mem_range_ascNormLapEigenvalue_cycleGraph_iff {N : ℕ} (hN : 3 ≤ N) (μ : ℝ) :
    μ ∈ Set.range (cycleGraph N).ascNormLapEigenvalue ↔
      ∃ k : ℕ, k < N ∧ μ = 1 - Real.cos (2 * Real.pi * (k : ℝ) / (N : ℝ)) := by
  rw [(isRegularOfDegree_cycleGraph hN).mem_range_ascNormLapEigenvalue_iff_charpoly
    (by decide : 0 < 2) μ]
  constructor
  · rintro ⟨θ, hθ, rfl⟩
    obtain ⟨j, hj, rfl⟩ := (mem_roots_charpoly_cycleGraph_iff hN θ).mp hθ
    refine ⟨j, by omega, ?_⟩
    ring
  · rintro ⟨k, hk, rfl⟩
    by_cases hk2 : 2 * k ≤ N
    · refine ⟨2 * Real.cos (2 * Real.pi * (k : ℝ) / (N : ℝ)),
        (mem_roots_charpoly_cycleGraph_iff hN _).mpr ⟨k, hk2, rfl⟩, by ring⟩
    · refine ⟨2 * Real.cos (2 * Real.pi * ((N - k : ℕ) : ℝ) / (N : ℝ)),
        (mem_roots_charpoly_cycleGraph_iff hN _).mpr ⟨N - k, by omega, rfl⟩, ?_⟩
      have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have harg : 2 * Real.pi * ((N - k : ℕ) : ℝ) / (N : ℝ) =
          2 * Real.pi - 2 * Real.pi * (k : ℝ) / (N : ℝ) := by
        rw [Nat.cast_sub hk.le]
        field_simp [hN0]
      rw [harg, Real.cos_two_pi_sub]
      ring

/-- For every `N ≥ 3` with `N ≠ 3` and `N ≠ 6`, there exists a frequency `k < N` such that
`|Real.cos (2 * Real.pi * k / N)| < 1 / 2`. -/
theorem exists_lt_abs_cos_lt_half_of_cycle {N : ℕ} (hN : 3 ≤ N) (h3 : N ≠ 3) (h6 : N ≠ 6) :
    ∃ k : ℕ, k < N ∧ |Real.cos (2 * Real.pi * (k : ℝ) / (N : ℝ))| < 1 / 2 := by
  let k : ℕ := (N + 1) / 4
  have hk_bounds : k < N ∧ N < 6 * k ∧ 3 * k < N := by
    dsimp [k]
    omega
  obtain ⟨hkN, hlow_nat, hhigh_nat⟩ := hk_bounds
  refine ⟨k, hkN, ?_⟩
  set x : ℝ := 2 * Real.pi * (k : ℝ) / (N : ℝ)
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hlow_real : (N : ℝ) < 6 * (k : ℝ) := by exact_mod_cast hlow_nat
  have hhigh_real : 3 * (k : ℝ) < (N : ℝ) := by exact_mod_cast hhigh_nat
  have hx_gt : Real.pi / 3 < x := by
    dsimp [x]
    rw [div_lt_div_iff₀ (by norm_num) hN_pos]
    nlinarith
  have hx_lt : x < 2 * Real.pi / 3 := by
    dsimp [x]
    rw [div_lt_div_iff₀ hN_pos (by norm_num)]
    nlinarith
  have hx_mem : x ∈ Set.Icc 0 Real.pi := ⟨by linarith, by linarith⟩
  have hcos_lt : Real.cos x < 1 / 2 := by
    rw [← Real.cos_pi_div_three]
    exact Real.strictAntiOn_cos ⟨by positivity, by linarith⟩ hx_mem hx_gt
  have hcos_gt : -(1 / 2 : ℝ) < Real.cos x := by
    have h2pi3 : Real.cos (2 * Real.pi / 3) = -(1 / 2 : ℝ) := by
      rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
        Real.cos_pi_div_three]
    rw [← h2pi3]
    exact Real.strictAntiOn_cos hx_mem ⟨by positivity, by linarith⟩ hx_lt
  exact abs_lt.mpr ⟨hcos_gt, hcos_lt⟩

/-- For every `N ≥ 3` with `N ≠ 3` and `N ≠ 6`, `SimpleGraph.cycleGraph N` possesses a normalized
Laplacian eigenvalue strictly within distance `1 / 2` of `1`. -/
theorem exists_ascNormLapEigenvalue_cycleGraph_abs_one_sub_lt_half {N : ℕ} (hN : 3 ≤ N)
    (h3 : N ≠ 3) (h6 : N ≠ 6) :
    ∃ i : Fin (Fintype.card (Fin N)), |1 - (cycleGraph N).ascNormLapEigenvalue i| < 1 / 2 := by
  obtain ⟨k, hkN, hcos⟩ := exists_lt_abs_cos_lt_half_of_cycle hN h3 h6
  obtain ⟨i, hi⟩ := (mem_range_ascNormLapEigenvalue_cycleGraph_iff hN
    (1 - Real.cos (2 * Real.pi * (k : ℝ) / (N : ℝ)))).mpr ⟨k, hkN, rfl⟩
  refine ⟨i, ?_⟩
  rw [hi, sub_sub_cancel]
  exact hcos

/-- On `SimpleGraph.cycleGraph 4`, `1` is a normalized Laplacian eigenvalue (so the spectral gap
from `1` is `0`). -/
theorem exists_ascNormLapEigenvalue_cycleGraph_four_eq_one :
    ∃ i : Fin (Fintype.card (Fin 4)), (cycleGraph 4).ascNormLapEigenvalue i = 1 := by
  refine (mem_range_ascNormLapEigenvalue_cycleGraph_iff (by decide : 3 ≤ 4) 1).mpr
    ⟨1, by decide, ?_⟩
  rw [show 2 * Real.pi * ((1 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) = Real.pi / 2 by push_cast; ring,
    Real.cos_pi_div_two, sub_zero]

end CycleGraphGap

end Papers.arxiv_2110_08751
