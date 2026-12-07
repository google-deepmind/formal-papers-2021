module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seyed Ahmad Mojallal, Ji-Hwan Jung, Gi-Sang
   Cheon, Suh-Ryung Kim, Bumtle Kang, "Structural properties of Toeplitz graphs",
   arXiv:2112.14371v1, https://arxiv.org/abs/2112.14371v1. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.TopologicalIndex.Degree
public import PaperLib.NumericalAnalysis.LinearAlgebra.DiagonalSparsity.Diagonals
public import Mathlib.Combinatorics.SimpleGraph.Circulant
public import Mathlib.LinearAlgebra.Matrix.Circulant

/-!
# Toeplitz Graphs, Circulant Graphs, Weak Perfection, Components, and Clique Characterizations

Foundational definitions and clique/component characterizations for Toeplitz graphs:

1. **Finite and infinite Toeplitz graphs and jump sets**: `toeplitzGraph`,
   `IsToeplitzGraph`, `toeplitzJumpSet`, `infiniteToeplitzGraph`, and
   `toeplitzGraphEmbeddingInfinite`.
2. **Weakly perfect and circulant graphs**: `IsWeaklyPerfect`,
   `IsPerfect.isWeaklyPerfect`, `isToeplitz_circulant`, `IsCirculantGraph`,
   circulant vector symmetry, equivalences with `SimpleGraph.circulantGraph`, and
   `IsCirculantGraph.isRegular`.
3. **Adjacency, reachability, components, and cliques**: positive-jump adjacency criteria, modular
   reachability and explicit component decompositions for $\{t, 2t, \ldots, kt\}$, left-translation
   of cliques to vertex `0`, $K_q$-free and triangle-free characterizations, arithmetic progression
   rigidity, and $\omega(G) \le k + 1$ with equality characterization.
4. **Benchmark witness**: adjacency matrix, $\omega = 3 < 4$, and non-circulancy of
   $G_5\langle 1, 2, 4 \rangle$.

## Main declarations

- `toeplitzGraph`, `IsToeplitzGraph`, `isToeplitzGraph_iff_adjMatrix_isToeplitz`,
  `toeplitzJumpSet`, `IsToeplitzGraph.eq_toeplitzGraph`, `infiniteToeplitzGraph`,
  `toeplitzGraphEmbeddingInfinite`.
- `isToeplitz_circulant`, `IsWeaklyPerfect`, `IsPerfect.isWeaklyPerfect`,
  `IsCirculantGraph`, `IsCirculantGraph.isRegular`.
- `toeplitzGraph_adj_range_iff`, `toeplitzGraph_mul_reachable_iff_dvd`,
  `toeplitzMulConnectedComponentEquiv`, `toeplitzMulComponentIso`,
  `exists_isNClique_cliqueNum_zero_mem`, `toeplitzGraph_cliqueFree_iff`,
  `toeplitzGraph_cliqueFree_three_iff`, `toeplitz_abs_sub_mem_range_iff`,
  `cliqueNum_toeplitzGraph_range_le`, `cliqueNum_toeplitzGraph_range_eq_iff`.

## Source correspondence

- `Subgraph_characterizations_of_Toeplitz_graphs_R2_.tex`:
  - Section 1: `toeplitzGraph`, `IsToeplitzGraph`, `isToeplitzGraph_iff_adjMatrix_isToeplitz`,
    `isToeplitzGraph_toeplitzGraph`, `toeplitzJumpSet`, `toeplitzJumpSet_toeplitzGraph`,
    `IsToeplitzGraph.eq_toeplitzGraph`, `isToeplitzGraph_iff_exists_toeplitzGraph`,
    `infiniteToeplitzGraph`, `toeplitzGraphEmbeddingInfinite`, `IsWeaklyPerfect`,
    `IsPerfect.isWeaklyPerfect`.
  - Figure 1: `adjMatrix_toeplitzGraph_five_one_two_four`,
    `cliqueNum_toeplitzGraph_five_one_two_four`,
    `not_isCirculantGraph_toeplitzGraph_five_one_two_four`.
  - Eq. (2): `isToeplitz_circulant`, `IsCirculantGraph`,
    `isToeplitzGraph_of_adjMatrix_eq_circulant`, `circulant_zero_eq_zero_of_adjMatrix_eq`,
    `circulant_coeff_zero_of_adjMatrix_eq`, `circulant_coeff_symm_and_binary_of_adjMatrix_eq`,
    `isCirculantGraph_fin_iff_exists_circulantGraph_fin`,
    `isCirculantGraph_fin_iff_exists_circulantGraph_zmod`, `IsCirculantGraph.isRegular`.
  - Proposition 2.1: `toeplitzGraph_adj_iff_of_zero_notMem`,
    `toeplitzGraph_adj_finset_iff`, `toeplitzGraph_adj_range_iff`.
  - Lemma 2.2: `toeplitzGraph_mul_reachable_iff_dvd`, `toeplitzGraph_mul_reachable_iff_mod_eq`.
  - Proposition 2.3: `toeplitzMulConnectedComponentEquiv`,
    `natCard_connectedComponent_toeplitzGraph_mul`, `card_connectedComponent_toeplitzGraph_mul`,
    `card_connectedComponent_toeplitzGraph_mul_of_lt`, `supp_toeplitzMulConnectedComponentEquiv`,
    `toeplitzMulComponentEquiv`, `toeplitzMulComponentIso`.
  - Lemma 2.4: `exists_isNClique_zero_mem_of_isNClique`,
    `exists_isNClique_cliqueNum_zero_mem`, `exists_isNClique_cliqueNum_zero_mem_range`.
  - Theorem 2.5: `toeplitzGraph_cliqueFree_iff`.
  - Corollary 2.6: `toeplitzGraph_cliqueFree_three_iff`, `toeplitzGraph_cliqueFree_three_iff_ne`.
  - Lemma 2.7: `toeplitz_abs_sub_mem_range_iff`.
  - Theorem 2.8: `cliqueNum_toeplitzGraph_finset_le`, `cliqueNum_toeplitzGraph_range_le`,
    `cliqueNum_toeplitzGraph_range_eq_iff`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2112_14371

open SimpleGraph

/-- Every circulant matrix indexed by `Fin m` is a Toeplitz matrix. -/
theorem isToeplitz_circulant {R : Type*} {m : ℕ} (c : Fin m → R) :
    (Matrix.circulant c).IsToeplitz := by
  rw [Matrix.isToeplitz_def]; intro i₁ j₁ i₂ j₂ h
  cases m with
  | zero => exact Fin.elim0 i₁
  | succ m =>
    simp only [Matrix.circulant_apply]; congr 1; rw [sub_eq_sub_iff_add_eq_add]; ext
    simp only [Fin.val_add, show i₁.val + j₂.val = i₂.val + j₁.val by omega]

/-! ### 1. Finite and Infinite Toeplitz Graphs and Jump Sets -/

/-- The finite Toeplitz graph on `Fin n` with jump set `S : Set ℕ`, in which distinct vertices `u`
and `v` are adjacent iff `|(u : ℤ) - (v : ℤ)|` belongs to `S`. -/
@[expose] def toeplitzGraph (n : ℕ) (S : Set ℕ) : SimpleGraph (Fin n) where
  Adj u v := u ≠ v ∧ Int.natAbs ((u : ℤ) - (v : ℤ)) ∈ S
  symm := ⟨fun u v h ↦ ⟨h.1.symm,
    (show Int.natAbs ((v : ℤ) - (u : ℤ)) = Int.natAbs ((u : ℤ) - (v : ℤ)) by
      rw [← Int.natAbs_neg]; ring_nf) ▸ h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

theorem toeplitzGraph_def (n : ℕ) (S : Set ℕ) :
    (toeplitzGraph n S).Adj = fun u v : Fin n ↦ u ≠ v ∧ Int.natAbs ((u : ℤ) - (v : ℤ)) ∈ S := rfl

@[scoped simp, grind =] theorem toeplitzGraph_adj {n : ℕ} {S : Set ℕ} {u v : Fin n} :
    (toeplitzGraph n S).Adj u v ↔ u ≠ v ∧ Int.natAbs ((u : ℤ) - (v : ℤ)) ∈ S := Iff.rfl

/-- Decidable adjacency on `toeplitzGraph n S` from decidable membership in `S`. -/
scoped instance instDecidableRelToeplitzGraphAdj (n : ℕ) (S : Set ℕ)
    [DecidablePred (· ∈ S)] :
    DecidableRel (toeplitzGraph n S).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u ≠ v ∧ Int.natAbs ((u : ℤ) - (v : ℤ)) ∈ S))

/-- `toeplitzGraph n S` is monotone with respect to inclusion of the jump set `S`. -/
@[gcongr] theorem toeplitzGraph_mono {n : ℕ} {S T : Set ℕ} (h : S ⊆ T) :
    toeplitzGraph n S ≤ toeplitzGraph n T := fun _ _ ⟨hne, hmem⟩ ↦ ⟨hne, h hmem⟩

/-- The finite Toeplitz graph with empty jump set is edgeless. -/
@[scoped simp] theorem toeplitzGraph_empty (n : ℕ) : toeplitzGraph n ∅ = ⊥ := by ext u v; simp

/-- If every jump in `S` is at least `n`, then `toeplitzGraph n S` has no edges. -/
theorem toeplitzGraph_eq_bot_of_forall_ge {n : ℕ} {S : Set ℕ} (hS : ∀ s ∈ S, n ≤ s) :
    toeplitzGraph n S = ⊥ := by
  ext u v; simp only [toeplitzGraph_adj, bot_adj, iff_false, not_and]
  intro _ hmem; have := hS _ hmem; omega

/-- Intersecting the jump set `S` with `{1, ..., n - 1}` leaves `toeplitzGraph n S` unchanged. -/
theorem toeplitzGraph_inter_Icc (n : ℕ) (S : Set ℕ) :
    toeplitzGraph n (S ∩ Set.Icc 1 (n - 1)) = toeplitzGraph n S := by
  ext u v; simp only [toeplitzGraph_adj, Set.mem_inter_iff, Set.mem_Icc]
  refine ⟨fun ⟨hne, hmem, _⟩ ↦ ⟨hne, hmem⟩, fun ⟨hne, hmem⟩ ↦ ⟨hne, hmem, ?_⟩⟩
  have := Fin.val_ne_of_ne hne; omega

/-- Complementing the jump set complements the finite Toeplitz graph. -/
@[scoped simp] theorem compl_toeplitzGraph (n : ℕ) (S : Set ℕ) :
    (toeplitzGraph n S)ᶜ = toeplitzGraph n Sᶜ := by
  ext u v; simp only [compl_adj, toeplitzGraph_adj, Set.mem_compl_iff, not_and]
  exact ⟨fun ⟨hne, h⟩ ↦ ⟨hne, h hne⟩, fun ⟨hne, h⟩ ↦ ⟨hne, fun _ ↦ h⟩⟩

/-- Canonical induced embedding of `toeplitzGraph m S` into `toeplitzGraph n S` for `m ≤ n`. -/
@[expose] def toeplitzGraphEmbeddingOfLE {m n : ℕ} (hmn : m ≤ n) (S : Set ℕ) :
    toeplitzGraph m S ↪g toeplitzGraph n S where
  toFun := Fin.castLE hmn
  inj' := Fin.castLE_injective hmn
  map_rel_iff' := by simp [Fin.ext_iff]

theorem toeplitzGraphEmbeddingOfLE_def {m n : ℕ} (hmn : m ≤ n) (S : Set ℕ) :
    (toeplitzGraphEmbeddingOfLE hmn S : Fin m → Fin n) = Fin.castLE hmn := rfl

@[scoped simp, grind =] theorem toeplitzGraphEmbeddingOfLE_apply {m n : ℕ} (hmn : m ≤ n)
    (S : Set ℕ) (u : Fin m) : toeplitzGraphEmbeddingOfLE hmn S u = Fin.castLE hmn u := rfl

/-- A simple graph `G` on `Fin n` is a **Toeplitz graph** if its adjacency relation is represented
by a `(0, 1)`-valued symmetric Toeplitz matrix with zero main diagonal. -/
@[expose] def IsToeplitzGraph {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∃ A : Matrix (Fin n) (Fin n) ℕ,
    A.IsToeplitz ∧ (∀ i j, A i j = 0 ∨ A i j = 1) ∧ A.IsSymm ∧ (∀ i, A i i = 0) ∧
      ∀ i j, G.Adj i j ↔ A i j = 1

lemma isToeplitzGraph_def {n : ℕ} (G : SimpleGraph (Fin n)) :
    IsToeplitzGraph G = ∃ A : Matrix (Fin n) (Fin n) ℕ,
      A.IsToeplitz ∧ (∀ i j, A i j = 0 ∨ A i j = 1) ∧ A.IsSymm ∧ (∀ i, A i i = 0) ∧
        ∀ i j, G.Adj i j ↔ A i j = 1 := rfl

@[grind =] theorem isToeplitzGraph_iff {n : ℕ} {G : SimpleGraph (Fin n)} :
    IsToeplitzGraph G ↔ ∃ A : Matrix (Fin n) (Fin n) ℕ,
      A.IsToeplitz ∧ (∀ i j, A i j = 0 ∨ A i j = 1) ∧ A.IsSymm ∧ (∀ i, A i i = 0) ∧
        ∀ i j, G.Adj i j ↔ A i j = 1 := Iff.rfl

/-- A simple graph `G` on `Fin n` is a Toeplitz graph iff `G.adjMatrix ℕ` is Toeplitz. -/
theorem isToeplitzGraph_iff_adjMatrix_isToeplitz {n : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] : IsToeplitzGraph G ↔ (G.adjMatrix ℕ).IsToeplitz := by
  rw [isToeplitzGraph_iff]; refine ⟨fun ⟨A, hToep, h01, _, _, hadj⟩ ↦ ?_, fun hToep ↦ ?_⟩
  · suffices hEq : G.adjMatrix ℕ = A by rwa [hEq]
    ext i j; rw [adjMatrix_apply]; split_ifs with hij
    · exact ((hadj i j).mp hij).symm
    · exact (h01 i j).elim Eq.symm fun h1 ↦ absurd ((hadj i j).mpr h1) hij
  · exact ⟨G.adjMatrix ℕ, hToep, (G.isAdjMatrix_adjMatrix ℕ).zero_or_one,
      G.isSymm_adjMatrix, (G.isAdjMatrix_adjMatrix ℕ).apply_diag, fun _ _ ↦ by simp⟩

/-- Every graph `toeplitzGraph n S` satisfies `IsToeplitzGraph`. -/
@[scoped simp] theorem isToeplitzGraph_toeplitzGraph (n : ℕ) (S : Set ℕ) :
    IsToeplitzGraph (toeplitzGraph n S) := by
  classical
  rw [isToeplitzGraph_iff_adjMatrix_isToeplitz, Matrix.isToeplitz_def]; intro i₁ j₁ i₂ j₂ h
  simp only [adjMatrix_apply, toeplitzGraph_adj]
  have hne : (i₁ ≠ j₁) ↔ (i₂ ≠ j₂) := by simp only [ne_eq, Fin.ext_iff]; omega
  have habs : Int.natAbs ((i₁ : ℤ) - (j₁ : ℤ)) = Int.natAbs ((i₂ : ℤ) - (j₂ : ℤ)) := by
    congr 1; omega
  exact if_congr (and_congr hne (by rw [habs])) rfl rfl

/-- The jump set $B(G) \subseteq \{1, \ldots, n - 1\}$ of `G` on `Fin n`, consisting of indices `t`
for which vertex `0` is adjacent to vertex `t`. -/
noncomputable def toeplitzJumpSet {n : ℕ} (G : SimpleGraph (Fin n)) : Finset ℕ := by
  classical exact {t ∈ Finset.Icc 1 (n - 1) | ∃ h : t < n, G.Adj ⟨0, by omega⟩ ⟨t, h⟩}

theorem toeplitzJumpSet_def {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    toeplitzJumpSet G = {t ∈ Finset.Icc 1 (n - 1) | ∃ h : t < n, G.Adj ⟨0, by omega⟩ ⟨t, h⟩} := by
  ext t; simp [toeplitzJumpSet]

@[scoped simp, grind =] theorem mem_toeplitzJumpSet_iff {n : ℕ} {G : SimpleGraph (Fin n)} {t : ℕ} :
    t ∈ toeplitzJumpSet G ↔ ∃ h : t < n, G.Adj ⟨0, by omega⟩ ⟨t, h⟩ := by
  simp only [toeplitzJumpSet, Finset.mem_filter, Finset.mem_Icc]
  refine ⟨fun ⟨_, h⟩ ↦ h, fun ⟨htn, hadj⟩ ↦ ⟨⟨?_, by omega⟩, htn, hadj⟩⟩
  have h0 : 0 ≠ t := fun h0 ↦ hadj.ne (Fin.ext h0); omega

/-- Every element of `toeplitzJumpSet G` lies in `Finset.Icc 1 (n - 1)`. -/
theorem toeplitzJumpSet_subset_Icc {n : ℕ} (G : SimpleGraph (Fin n)) :
    toeplitzJumpSet G ⊆ Finset.Icc 1 (n - 1) := by
  intro t ht; rcases mem_toeplitzJumpSet_iff.mp ht with ⟨htn, hadj⟩
  have h0 : 0 ≠ t := fun h0 ↦ hadj.ne (Fin.ext h0); rw [Finset.mem_Icc]; omega

/-- The jump set of `toeplitzGraph n S` as a set equals `S ∩ Set.Icc 1 (n - 1)`. -/
theorem coe_toeplitzJumpSet_toeplitzGraph (n : ℕ) (S : Set ℕ) :
    (toeplitzJumpSet (toeplitzGraph n S) : Set ℕ) = S ∩ Set.Icc 1 (n - 1) := by
  ext t; simp only [Finset.mem_coe, mem_toeplitzJumpSet_iff, toeplitzGraph_adj, Set.mem_inter_iff,
    Set.mem_Icc, Nat.cast_zero, zero_sub, Int.natAbs_neg, Int.natAbs_natCast]
  refine ⟨fun ⟨htn, hne, hmem⟩ ↦ ?_, fun ⟨hmem, ht1, htn1⟩ ↦ ⟨by omega, ?_, hmem⟩⟩
  · have h0 : 0 ≠ t := fun h0 ↦ hne (Fin.ext h0); exact ⟨hmem, by omega, by omega⟩
  · intro h; have : 0 = t := Fin.mk.inj h; omega

/-- Recovering the jump finset `B ⊆ Finset.Icc 1 (n - 1)` from `toeplitzGraph n B`. -/
theorem toeplitzJumpSet_toeplitzGraph {n : ℕ} {B : Finset ℕ} (hB : B ⊆ Finset.Icc 1 (n - 1)) :
    toeplitzJumpSet (toeplitzGraph n (B : Set ℕ)) = B := by
  apply Finset.coe_injective
  rw [coe_toeplitzJumpSet_toeplitzGraph, Set.inter_eq_left]; intro t ht; simpa using hB ht

/-- For `1 ≤ t i < n`, the jump set of `toeplitzGraph n (Set.range t)` is `Finset.univ.image t`. -/
theorem toeplitzJumpSet_toeplitzGraph_range {n k : ℕ} {t : Fin k → ℕ}
    (ht1 : ∀ i, 1 ≤ t i) (htn : ∀ i, t i < n) :
    toeplitzJumpSet (toeplitzGraph n (Set.range t)) = Finset.univ.image t := by
  rw [show Set.range t = ((Finset.univ.image t : Finset ℕ) : Set ℕ) by simp]
  refine toeplitzJumpSet_toeplitzGraph fun x hx ↦ ?_
  rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
  exact Finset.mem_Icc.mpr ⟨ht1 i, Nat.le_sub_one_of_lt (htn i)⟩

/-- Every Toeplitz graph `G` on `Fin n` is canonically reconstructed from `toeplitzJumpSet G`. -/
theorem IsToeplitzGraph.eq_toeplitzGraph {n : ℕ} {G : SimpleGraph (Fin n)}
    (hG : IsToeplitzGraph G) : G = toeplitzGraph n (toeplitzJumpSet G : Set ℕ) := by
  classical
  have hToep := Matrix.isToeplitz_def _ |>.mp (isToeplitzGraph_iff_adjMatrix_isToeplitz.mp hG)
  have step {u v : Fin n} (huv : u < v) :
      G.Adj u v ↔ (toeplitzGraph n (toeplitzJumpSet G : Set ℕ)).Adj u v := by
    have hlt : v.val - u.val < n := by omega
    have h0 : 0 < n := by omega
    have hmat := hToep u v ⟨0, h0⟩ ⟨v.val - u.val, hlt⟩ (by simp; omega)
    have hadj : G.Adj u v ↔ G.Adj ⟨0, h0⟩ ⟨v.val - u.val, hlt⟩ := by
      simp only [adjMatrix_apply] at hmat; split_ifs at hmat <;> simp_all
    simp only [toeplitzGraph_adj, Finset.mem_coe, mem_toeplitzJumpSet_iff]
    rw [show Int.natAbs ((u : ℤ) - (v : ℤ)) = v.val - u.val by omega]
    exact ⟨fun h ↦ ⟨huv.ne, hlt, hadj.mp h⟩, fun ⟨_, _, h⟩ ↦ hadj.mpr h⟩
  ext u v; rcases lt_trichotomy u v with huv | rfl | hvu
  · exact step huv
  · simp
  · rw [G.adj_comm, (toeplitzGraph n _).adj_comm]; exact step hvu

/-- `G` on `Fin n` satisfies `IsToeplitzGraph` iff `G = toeplitzGraph n S` for some `S : Set ℕ`. -/
theorem isToeplitzGraph_iff_exists_toeplitzGraph {n : ℕ} {G : SimpleGraph (Fin n)} :
    IsToeplitzGraph G ↔ ∃ S : Set ℕ, G = toeplitzGraph n S :=
  ⟨fun hG ↦ ⟨toeplitzJumpSet G, hG.eq_toeplitzGraph⟩,
    fun ⟨S, hS⟩ ↦ hS ▸ isToeplitzGraph_toeplitzGraph n S⟩

/-- The infinite Toeplitz graph on `ℕ` with jump set `S : Set ℕ`. -/
@[expose] def infiniteToeplitzGraph (S : Set ℕ) : SimpleGraph ℕ where
  Adj u v := u ≠ v ∧ Int.natAbs ((u : ℤ) - (v : ℤ)) ∈ S
  symm := ⟨fun u v h ↦ ⟨h.1.symm,
    (show Int.natAbs ((v : ℤ) - (u : ℤ)) = Int.natAbs ((u : ℤ) - (v : ℤ)) by
      rw [← Int.natAbs_neg]; ring_nf) ▸ h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

theorem infiniteToeplitzGraph_def (S : Set ℕ) :
    (infiniteToeplitzGraph S).Adj = fun u v : ℕ ↦ u ≠ v ∧ Int.natAbs ((u : ℤ) - (v : ℤ)) ∈ S := rfl

@[scoped simp, grind =] theorem infiniteToeplitzGraph_adj {S : Set ℕ} {u v : ℕ} :
    (infiniteToeplitzGraph S).Adj u v ↔ u ≠ v ∧ Int.natAbs ((u : ℤ) - (v : ℤ)) ∈ S := Iff.rfl

/-- Decidable adjacency on `infiniteToeplitzGraph S` from decidable membership in `S`. -/
scoped instance instDecidableRelInfiniteToeplitzGraphAdj (S : Set ℕ)
    [DecidablePred (· ∈ S)] :
    DecidableRel (infiniteToeplitzGraph S).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u ≠ v ∧ Int.natAbs ((u : ℤ) - (v : ℤ)) ∈ S))

/-- Canonical induced graph embedding from `toeplitzGraph n S` into `infiniteToeplitzGraph S`. -/
@[expose] def toeplitzGraphEmbeddingInfinite (n : ℕ) (S : Set ℕ) :
    toeplitzGraph n S ↪g infiniteToeplitzGraph S where
  toFun := Fin.val
  inj' := Fin.val_injective
  map_rel_iff' := by simp [Fin.ext_iff]

theorem toeplitzGraphEmbeddingInfinite_def (n : ℕ) (S : Set ℕ) :
    (toeplitzGraphEmbeddingInfinite n S : Fin n → ℕ) = Fin.val := rfl

@[scoped simp, grind =] theorem toeplitzGraphEmbeddingInfinite_apply (n : ℕ) (S : Set ℕ)
    (u : Fin n) : toeplitzGraphEmbeddingInfinite n S u = u.val := rfl

/-! ### 2. Weakly Perfect Graphs and Circulant Graphs -/

/-- A simple graph `G` is **weakly perfect** if `G.chromaticNumber = (G.cliqueNum : ℕ∞)`. -/
@[expose] def IsWeaklyPerfect {V : Type*} (G : SimpleGraph V) : Prop :=
  G.chromaticNumber = (G.cliqueNum : ℕ∞)

lemma isWeaklyPerfect_def {V : Type*} (G : SimpleGraph V) :
    IsWeaklyPerfect G = (G.chromaticNumber = (G.cliqueNum : ℕ∞)) := rfl

@[scoped simp, grind =] theorem isWeaklyPerfect_iff {V : Type*} {G : SimpleGraph V} :
    IsWeaklyPerfect G ↔ G.chromaticNumber = (G.cliqueNum : ℕ∞) := Iff.rfl

/-- Weak perfection is invariant under graph isomorphism. -/
theorem Iso.isWeaklyPerfect_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : IsWeaklyPerfect G ↔ IsWeaklyPerfect H := by
  unfold IsWeaklyPerfect
  rw [chromaticNumber_congr e, cliqueNum_congr e]

/-- Every finite Berge-perfect graph is weakly perfect. -/
theorem IsPerfect.isWeaklyPerfect {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.IsPerfect) : IsWeaklyPerfect G := by
  let iso : G.induce (Set.univ : Set V) ≃g G :=
    { toEquiv := Equiv.Set.univ V, map_rel_iff' := Iff.rfl }
  have huniv := isPerfect_iff_forall_set.mp hG Set.univ
  rwa [chromaticNumber_congr iso, cliqueNum_congr iso] at huniv

/-- A simple graph `G` is a **circulant graph** if it is isomorphic to a simple graph on `Fin m`
whose `ℕ`-valued adjacency matrix is `Matrix.circulant c` for some `c : Fin m → ℕ`. -/
@[expose] def IsCirculantGraph {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ (m : ℕ) (H : SimpleGraph (Fin m)) (_ : DecidableRel H.Adj) (c : Fin m → ℕ),
    H.adjMatrix ℕ = Matrix.circulant c ∧ Nonempty (G ≃g H)

lemma isCirculantGraph_def {V : Type*} (G : SimpleGraph V) :
    IsCirculantGraph G = ∃ (m : ℕ) (H : SimpleGraph (Fin m)) (_ : DecidableRel H.Adj)
      (c : Fin m → ℕ), H.adjMatrix ℕ = Matrix.circulant c ∧ Nonempty (G ≃g H) := rfl

@[grind =] theorem isCirculantGraph_iff {V : Type*} {G : SimpleGraph V} :
    IsCirculantGraph G ↔ ∃ (m : ℕ) (H : SimpleGraph (Fin m)) (_ : DecidableRel H.Adj)
      (c : Fin m → ℕ), H.adjMatrix ℕ = Matrix.circulant c ∧ Nonempty (G ≃g H) := Iff.rfl

/-- `IsCirculantGraph` is invariant under graph isomorphism. -/
theorem Iso.isCirculantGraph_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : IsCirculantGraph G ↔ IsCirculantGraph H := by
  unfold IsCirculantGraph
  exact ⟨fun ⟨m, K, hDec, c, hc, ⟨eK⟩⟩ ↦ ⟨m, K, hDec, c, hc, ⟨e.symm.trans eK⟩⟩,
    fun ⟨m, K, hDec, c, hc, ⟨eK⟩⟩ ↦ ⟨m, K, hDec, c, hc, ⟨e.trans eK⟩⟩⟩

/-- Any graph `H` on `Fin m` whose adjacency matrix is `Matrix.circulant c` is a Toeplitz graph. -/
theorem isToeplitzGraph_of_adjMatrix_eq_circulant {m : ℕ} {H : SimpleGraph (Fin m)}
    [DecidableRel H.Adj] {c : Fin m → ℕ} (hc : H.adjMatrix ℕ = Matrix.circulant c) :
    IsToeplitzGraph H := by
  rw [isToeplitzGraph_iff_adjMatrix_isToeplitz, hc]; exact isToeplitz_circulant c

/-- If `H.adjMatrix ℕ = Matrix.circulant c` on `Fin m` with `0 < m`, then `c ⟨0, hm⟩ = 0`. -/
theorem circulant_coeff_zero_of_adjMatrix_eq {m : ℕ} {H : SimpleGraph (Fin m)}
    [DecidableRel H.Adj] {c : Fin m → ℕ} (hc : H.adjMatrix ℕ = Matrix.circulant c) (hm : 0 < m) :
    c ⟨0, hm⟩ = 0 := by
  cases m with
  | zero => omega
  | succ m =>
    have h0 : (⟨0, hm⟩ : Fin (m + 1)) = 0 := rfl
    simpa [h0, Matrix.circulant_apply] using (congr_fun (congr_fun hc 0) 0).symm

/-- `NeZero m` form of `circulant_coeff_zero_of_adjMatrix_eq`: `c 0 = 0`. -/
theorem circulant_zero_eq_zero_of_adjMatrix_eq {m : ℕ} [NeZero m] {H : SimpleGraph (Fin m)}
    [DecidableRel H.Adj] {c : Fin m → ℕ} (hc : H.adjMatrix ℕ = Matrix.circulant c) : c 0 = 0 :=
  circulant_coeff_zero_of_adjMatrix_eq hc (NeZero.pos m)

/-- If `H.adjMatrix ℕ = Matrix.circulant c`, then `c (-x) = c x` and `c x ∈ {0, 1}` on `Fin m`. -/
theorem circulant_neg_eq_and_binary_of_adjMatrix_eq {m : ℕ} {H : SimpleGraph (Fin m)}
    [DecidableRel H.Adj] {c : Fin m → ℕ} (hc : H.adjMatrix ℕ = Matrix.circulant c) (x : Fin m) :
    c (-x) = c x ∧ (c x = 0 ∨ c x = 1) := by
  refine ⟨Matrix.Fin.circulant_isSymm_apply (hc ▸ H.isSymm_adjMatrix) x, ?_⟩
  cases m with
  | zero => exact Fin.elim0 x
  | succ m =>
    have hx := congr_fun (congr_fun hc x) 0; simp only [Matrix.circulant_apply, sub_zero] at hx
    exact hx ▸ (H.isAdjMatrix_adjMatrix ℕ).zero_or_one x 0

/-- If `H.adjMatrix ℕ = Matrix.circulant c` on `Fin m`, then `c ⟨i, him⟩ = c ⟨m - i, _⟩` and
`c ⟨i, him⟩ ∈ {0, 1}` for every `1 ≤ i < m`. -/
theorem circulant_coeff_symm_and_binary_of_adjMatrix_eq {m : ℕ} {H : SimpleGraph (Fin m)}
    [DecidableRel H.Adj] {c : Fin m → ℕ} (hc : H.adjMatrix ℕ = Matrix.circulant c)
    {i : ℕ} (hi1 : 1 ≤ i) (him : i < m) :
    c ⟨i, him⟩ = c ⟨m - i, by omega⟩ ∧ (c ⟨i, him⟩ = 0 ∨ c ⟨i, him⟩ = 1) := by
  obtain ⟨hneg, h01⟩ := circulant_neg_eq_and_binary_of_adjMatrix_eq hc ⟨i, him⟩
  refine ⟨hneg ▸ congrArg c ?_, h01⟩
  cases m with
  | zero => omega
  | succ m =>
    rw [neg_eq_iff_add_eq_zero]; ext; simp [Fin.val_add, show i + (m + 1 - i) = m + 1 by omega]

private def circulantGraphIsoOfAddEquiv {A B : Type*} [AddGroup A] [AddGroup B] (φ : A ≃+ B)
    (S : Set A) : circulantGraph S ≃g circulantGraph (φ '' S) where
  toEquiv := φ.toEquiv
  map_rel_iff' {u v} := by
    simp only [circulantGraph_adj]
    change φ u ≠ φ v ∧ (φ u - φ v ∈ φ '' S ∨ φ v - φ u ∈ φ '' S) ↔ _
    rw [φ.injective.ne_iff, ← map_sub, ← map_sub, φ.injective.mem_set_image,
      φ.injective.mem_set_image]

/-- Every `SimpleGraph.circulantGraph S` over `Fin n` (`[NeZero n]`) satisfies
`IsCirculantGraph`. -/
theorem isCirculantGraph_circulantGraph_fin {n : ℕ} [NeZero n] (S : Set (Fin n)) :
    IsCirculantGraph (circulantGraph S) := by
  classical
  refine ⟨n, circulantGraph S, inferInstance,
    fun x ↦ if x ≠ 0 ∧ (x ∈ S ∨ -x ∈ S) then 1 else 0, ?_, ⟨Iso.refl⟩⟩
  ext i j; simp only [adjMatrix_apply, circulantGraph_adj, Matrix.circulant_apply]
  exact if_congr (and_congr sub_ne_zero.symm (by rw [neg_sub])) rfl rfl

/-- Every `SimpleGraph.circulantGraph S` over `ZMod n` (`[NeZero n]`) satisfies
`IsCirculantGraph`. -/
theorem isCirculantGraph_circulantGraph_zmod {n : ℕ} [NeZero n] (S : Set (ZMod n)) :
    IsCirculantGraph (circulantGraph S) := by
  let φ : ZMod n ≃+ Fin n := (ZMod.finEquiv n).symm.toAddEquiv
  exact (Iso.isCirculantGraph_iff (circulantGraphIsoOfAddEquiv φ S)).mpr
    (isCirculantGraph_circulantGraph_fin (φ '' S))

/-- For `[NeZero n]`, `G` on `Fin n` satisfies `IsCirculantGraph` iff it is isomorphic to
`SimpleGraph.circulantGraph S` for some `S : Set (Fin n)`. -/
theorem isCirculantGraph_fin_iff_exists_circulantGraph_fin {n : ℕ} [NeZero n]
    {G : SimpleGraph (Fin n)} :
    IsCirculantGraph G ↔ ∃ S : Set (Fin n), Nonempty (G ≃g circulantGraph S) := by
  refine ⟨fun ⟨m, H, hDec, c, hc, ⟨e⟩⟩ ↦ ?_,
    fun ⟨S, ⟨e⟩⟩ ↦ (Iso.isCirculantGraph_iff e).mpr (isCirculantGraph_circulantGraph_fin S)⟩
  have hmn : n = m := by simpa using Fintype.card_eq.mpr ⟨e.toEquiv⟩
  subst hmn
  suffices hEq : H = circulantGraph {x : Fin n | c x = 1} from
    ⟨{x : Fin n | c x = 1}, ⟨hEq ▸ e⟩⟩
  ext i j
  have hsymm := fun x ↦ (circulant_neg_eq_and_binary_of_adjMatrix_eq hc x).1
  have hij := congr_fun (congr_fun hc i) j
  simp only [adjMatrix_apply, Matrix.circulant_apply] at hij
  simp only [circulantGraph_adj, Set.mem_ofPred_eq]
  rw [show c (j - i) = c (i - j) by simpa [neg_sub] using hsymm (i - j), or_self]
  by_cases hne : i = j
  · subst hne; simp
  · simp only [hne, not_false_eq_true, true_and]; split_ifs at hij with hadj
    · exact ⟨fun _ ↦ hij.symm, fun _ ↦ hadj⟩
    · exact ⟨fun h ↦ absurd h hadj, fun h1 ↦ absurd (hij.trans h1) zero_ne_one⟩

/-- For `[NeZero n]`, `G` on `Fin n` satisfies `IsCirculantGraph` iff it is isomorphic to
`SimpleGraph.circulantGraph S` for some `S : Set (ZMod n)`. -/
theorem isCirculantGraph_fin_iff_exists_circulantGraph_zmod {n : ℕ} [NeZero n]
    {G : SimpleGraph (Fin n)} :
    IsCirculantGraph G ↔ ∃ S : Set (ZMod n), Nonempty (G ≃g circulantGraph S) := by
  let φ : Fin n ≃+ ZMod n := (ZMod.finEquiv n).toAddEquiv
  rw [isCirculantGraph_fin_iff_exists_circulantGraph_fin]
  exact ⟨fun ⟨S, ⟨e⟩⟩ ↦ ⟨φ '' S, ⟨e.trans (circulantGraphIsoOfAddEquiv φ S)⟩⟩,
    fun ⟨S, ⟨e⟩⟩ ↦ ⟨φ.symm '' S, ⟨e.trans (circulantGraphIsoOfAddEquiv φ.symm S)⟩⟩⟩

/-- Every finite circulant graph is regular. -/
theorem IsCirculantGraph.isRegular {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : IsCirculantGraph G) : G.IsRegular := by
  rcases hG with ⟨m, H, hDec, c, hc, ⟨e⟩⟩; rw [e.isRegular_iff]
  cases m with
  | zero => exact ⟨0, fun v ↦ Fin.elim0 v⟩
  | succ m =>
    refine ⟨H.degree 0, fun u ↦ ?_⟩
    let shift : H ≃g H :=
      { toEquiv := Equiv.addRight u
        map_rel_iff' := fun {x y} ↦ by
          have h1 := congr_fun (congr_fun hc (x + u)) (y + u)
          have h2 := congr_fun (congr_fun hc x) y
          simp only [adjMatrix_apply, Matrix.circulant_apply, add_sub_add_right_eq_sub] at h1 h2
          have hEq := h1.trans h2.symm; split_ifs at hEq <;> simp_all }
    rw [← (zero_add u : shift 0 = u)]; exact shift.degree_eq 0

/-! ### 3. Section 2: Adjacency, Reachability, Components, and Cliques in Toeplitz Graphs -/

/-- When `0 ∉ S`, adjacency in `toeplitzGraph n S` reduces to `|(u : ℤ) - (v : ℤ)| ∈ S`. -/
theorem toeplitzGraph_adj_iff_of_zero_notMem {n : ℕ} {S : Set ℕ} (h0 : 0 ∉ S) {u v : Fin n} :
    (toeplitzGraph n S).Adj u v ↔ Int.natAbs ((u : ℤ) - (v : ℤ)) ∈ S := by
  rw [toeplitzGraph_adj]; refine ⟨And.right, fun hmem ↦ ⟨?_, hmem⟩⟩; rintro rfl; simp [h0] at hmem

/-- Adjacency characterization for `toeplitzGraph n B` when `∀ s ∈ B, 1 ≤ s`. -/
theorem toeplitzGraph_adj_finset_iff {n : ℕ} {B : Finset ℕ} (hB : ∀ s ∈ B, 1 ≤ s) {u v : Fin n} :
    (toeplitzGraph n (B : Set ℕ)).Adj u v ↔ Int.natAbs ((u : ℤ) - (v : ℤ)) ∈ B := by
  rw [toeplitzGraph_adj_iff_of_zero_notMem]; · simp
  simp only [Finset.mem_coe]; intro h0; have := hB 0 h0; omega

/-- Adjacency characterization for `toeplitzGraph n (Set.range t)` when `∀ a, 1 ≤ t a`. -/
theorem toeplitzGraph_adj_range_iff {n k : ℕ} {t : Fin k → ℕ} (ht : ∀ a, 1 ≤ t a) {u v : Fin n} :
    (toeplitzGraph n (Set.range t)).Adj u v ↔ Int.natAbs ((u : ℤ) - (v : ℤ)) ∈ Set.range t := by
  apply toeplitzGraph_adj_iff_of_zero_notMem; rintro ⟨a, ha⟩; have := ht a; omega

private lemma toeplitzGraph_mul_reachable_add_mul {n t k : ℕ} (ht : 1 ≤ t) (hk : 1 ≤ k) :
    ∀ (m : ℕ) {u v : Fin n}, v.val = u.val + m * t →
      (toeplitzGraph n ((Finset.Icc 1 k).image (· * t) : Set ℕ)).Reachable u v
  | 0, u, v, huv => (Fin.ext (by omega) : u = v) ▸ Reachable.rfl
  | m + 1, u, v, huv => by
    have hstep : (m + 1) * t = m * t + t := by ring
    let w : Fin n := ⟨u.val + m * t, by have := v.isLt; omega⟩
    have huw := toeplitzGraph_mul_reachable_add_mul ht hk m (u := u) (v := w) rfl
    have hwv : (toeplitzGraph n ((Finset.Icc 1 k).image (· * t) : Set ℕ)).Adj w v := by
      rw [toeplitzGraph_adj]; refine ⟨fun h ↦ ?_, ?_⟩
      · have hval : u.val + m * t = v.val := congrArg Fin.val h; omega
      · simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_Icc]
        refine ⟨1, ⟨le_rfl, hk⟩, ?_⟩
        have hsub : (w : ℤ) - (v : ℤ) = -(t : ℤ) := by
          change (u.val + m * t : ℤ) - (v.val : ℤ) = -(t : ℤ); rw [huv, hstep]; push_cast; ring
        rw [hsub, Int.natAbs_neg, Int.natAbs_natCast, one_mul]
    exact huw.trans hwv.reachable

/-- In `toeplitzGraph n ((Finset.Icc 1 k).image (· * t))` (`1 ≤ t`, `1 ≤ k`), vertices `u` and `v`
are connected iff `(t : ℤ)` divides `(v : ℤ) - (u : ℤ)`. -/
theorem toeplitzGraph_mul_reachable_iff_dvd {n t k : ℕ} (ht : 1 ≤ t) (hk : 1 ≤ k) {u v : Fin n} :
    (toeplitzGraph n ((Finset.Icc 1 k).image (· * t) : Set ℕ)).Reachable u v ↔
      (t : ℤ) ∣ ((v : ℤ) - (u : ℤ)) := by
  constructor
  · rintro ⟨p⟩; induction p with
    | nil => simp
    | @cons a b c hadj _ ih =>
      rcases Finset.mem_image.mp (toeplitzGraph_adj.mp hadj).2 with ⟨m, _, hm⟩
      have hdvd_abs : (t : ℤ) ∣ (Int.natAbs ((a : ℤ) - (b : ℤ)) : ℤ) := by
        rw [← hm, Nat.cast_mul]; exact dvd_mul_left (t : ℤ) (m : ℤ)
      have hdvd_ab : (t : ℤ) ∣ ((b : ℤ) - (a : ℤ)) :=
        (show (b : ℤ) - (a : ℤ) = -((a : ℤ) - (b : ℤ)) by ring) ▸
          dvd_neg.mpr (Int.dvd_natAbs.mp hdvd_abs)
      exact (show (c : ℤ) - (a : ℤ) = ((c : ℤ) - (b : ℤ)) + ((b : ℤ) - (a : ℤ)) by ring) ▸
        dvd_add ih hdvd_ab
  · intro hdvd; rcases le_or_gt u.val v.val with huv | hvu
    · have hnat : t ∣ v.val - u.val := by
        rw [← Int.natCast_dvd_natCast]
        rwa [show ((v.val - u.val : ℕ) : ℤ) = (v : ℤ) - (u : ℤ) by omega]
      rcases hnat with ⟨m, hm⟩; rw [Nat.mul_comm] at hm
      exact toeplitzGraph_mul_reachable_add_mul ht hk m (by omega)
    · have hnat : t ∣ u.val - v.val := by
        rw [← Int.natCast_dvd_natCast]
        rw [show ((u.val - v.val : ℕ) : ℤ) = -((v : ℤ) - (u : ℤ)) by omega]
        exact dvd_neg.mpr hdvd
      rcases hnat with ⟨m, hm⟩; rw [Nat.mul_comm] at hm
      exact (toeplitzGraph_mul_reachable_add_mul ht hk m (u := v) (v := u) (by omega)).symm

/-- Modular form of reachability in `toeplitzGraph n ((Finset.Icc 1 k).image (· * t))`. -/
theorem toeplitzGraph_mul_reachable_iff_mod_eq {n t k : ℕ} (ht : 1 ≤ t) (hk : 1 ≤ k)
    {u v : Fin n} :
    (toeplitzGraph n ((Finset.Icc 1 k).image (· * t) : Set ℕ)).Reachable u v ↔
      u.val % t = v.val % t := by
  rw [toeplitzGraph_mul_reachable_iff_dvd ht hk, ← Int.modEq_iff_dvd, Int.natCast_modEq_iff]; rfl

/-- Explicit equivalence between `Fin t` and the connected components of
`toeplitzGraph n ((Finset.Icc 1 k).image (· * t))` for `1 ≤ t`, `1 ≤ k`, and `t ≤ n`. -/
@[expose] def toeplitzMulConnectedComponentEquiv {n t k : ℕ} (ht : 1 ≤ t) (hk : 1 ≤ k)
    (htn : t ≤ n) :
    Fin t ≃ (toeplitzGraph n ((Finset.Icc 1 k).image (· * t) : Set ℕ)).ConnectedComponent where
  toFun r := (toeplitzGraph n ((Finset.Icc 1 k).image (· * t) : Set ℕ)).connectedComponentMk
    ⟨r.val, lt_of_lt_of_le r.isLt htn⟩
  invFun := ConnectedComponent.lift (fun v : Fin n ↦ ⟨v.val % t, Nat.mod_lt _ ht⟩)
    (fun _ _ p _ ↦ Fin.ext <| (toeplitzGraph_mul_reachable_iff_mod_eq ht hk).mp p.reachable)
  left_inv r := Fin.ext (Nat.mod_eq_of_lt r.isLt)
  right_inv c := ConnectedComponent.ind (fun v ↦ by
    simp only [ConnectedComponent.lift_mk, ConnectedComponent.eq,
      toeplitzGraph_mul_reachable_iff_mod_eq ht hk]
    exact Nat.mod_mod v.val t) c

theorem toeplitzMulConnectedComponentEquiv_def {n t k : ℕ} (ht : 1 ≤ t) (hk : 1 ≤ k)
    (htn : t ≤ n) (r : Fin t) : toeplitzMulConnectedComponentEquiv ht hk htn r =
      (toeplitzGraph n ((Finset.Icc 1 k).image (· * t) : Set ℕ)).connectedComponentMk
        ⟨r.val, lt_of_lt_of_le r.isLt htn⟩ := rfl

@[scoped simp, grind =] theorem toeplitzMulConnectedComponentEquiv_apply {n t k : ℕ} (ht : 1 ≤ t)
    (hk : 1 ≤ k) (htn : t ≤ n) (r : Fin t) : toeplitzMulConnectedComponentEquiv ht hk htn r =
      (toeplitzGraph n ((Finset.Icc 1 k).image (· * t) : Set ℕ)).connectedComponentMk
        ⟨r.val, lt_of_lt_of_le r.isLt htn⟩ := rfl

@[scoped simp, grind =] theorem toeplitzMulConnectedComponentEquiv_symm_apply_mk {n t k : ℕ}
    (ht : 1 ≤ t) (hk : 1 ≤ k) (htn : t ≤ n) (v : Fin n) :
    (toeplitzMulConnectedComponentEquiv ht hk htn).symm
      ((toeplitzGraph n ((Finset.Icc 1 k).image (· * t) : Set ℕ)).connectedComponentMk v) =
      ⟨v.val % t, Nat.mod_lt _ ht⟩ := rfl

/-- `Nat.card` of connected components of `toeplitzGraph n ((Finset.Icc 1 k).image (· * t))`. -/
theorem natCard_connectedComponent_toeplitzGraph_mul {n t k : ℕ} (ht : 1 ≤ t) (hk : 1 ≤ k)
    (htn : t ≤ n) :
    Nat.card (toeplitzGraph n ((Finset.Icc 1 k).image (· * t) : Set ℕ)).ConnectedComponent = t := by
  simpa using Nat.card_congr (toeplitzMulConnectedComponentEquiv ht hk htn).symm

/-- `Fintype.card` of connected components of `toeplitzGraph n ((Finset.Icc 1 k).image (· * t))`. -/
theorem card_connectedComponent_toeplitzGraph_mul {n t k : ℕ} (ht : 1 ≤ t) (hk : 1 ≤ k)
    (htn : t ≤ n) :
    Fintype.card
      (toeplitzGraph n ((Finset.Icc 1 k).image (· * t) : Set ℕ)).ConnectedComponent = t := by
  simpa using Fintype.card_congr (toeplitzMulConnectedComponentEquiv ht hk htn).symm

/-- Specialization under `k * t < n`: `toeplitzGraph n ((Finset.Icc 1 k).image (· * t))` has `t`
connected components. -/
theorem card_connectedComponent_toeplitzGraph_mul_of_lt {n t k : ℕ} (ht : 1 ≤ t) (hk : 1 ≤ k)
    (hkt : k * t < n) :
    Fintype.card
      (toeplitzGraph n ((Finset.Icc 1 k).image (· * t) : Set ℕ)).ConnectedComponent = t := by
  have := Nat.mul_le_mul_right t hk
  exact card_connectedComponent_toeplitzGraph_mul ht hk (by omega)

/-- The vertex support of the `r`-th connected component `toeplitzMulConnectedComponentEquiv`. -/
@[grind =] theorem supp_toeplitzMulConnectedComponentEquiv {n t k : ℕ} (ht : 1 ≤ t)
    (hk : 1 ≤ k) (htn : t ≤ n) (r : Fin t) :
    (toeplitzMulConnectedComponentEquiv ht hk htn r).supp = {s : Fin n | s.val % t = r.val} := by
  ext s; simp only [ConnectedComponent.mem_supp_iff, toeplitzMulConnectedComponentEquiv_apply,
    ConnectedComponent.eq, toeplitzGraph_mul_reachable_iff_mod_eq ht hk, Set.mem_ofPred_eq,
    Nat.mod_eq_of_lt r.isLt]

/-- Vertex bijection between `{s : Fin n | s.val % t = r.val}` and
`Fin ((n - (r.val + 1)) / t + 1)` (`1 ≤ t ≤ n`). -/
@[expose] def toeplitzMulComponentEquiv {n t : ℕ} (ht : 1 ≤ t) (htn : t ≤ n) (r : Fin t) :
    {s : Fin n | s.val % t = r.val} ≃ Fin ((n - (r.val + 1)) / t + 1) where
  toFun s := ⟨s.1.val / t, by
    have hdiv : t * (s.1.val / t) + r.val = s.1.val := by
      have h := Nat.div_add_mod s.1.val t; rwa [s.2] at h
    have hmul : (s.1.val / t) * t ≤ n - (r.val + 1) := by
      have := s.1.isLt; have := Nat.mul_comm (s.1.val / t) t; omega
    exact Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le ht).mpr hmul)⟩
  invFun q := ⟨⟨r.val + q.val * t, by
    have hmul : q.val * t ≤ n - (r.val + 1) :=
      (Nat.mul_le_mul_right t (Nat.le_of_lt_succ q.isLt)).trans (Nat.div_mul_le_self _ _)
    omega⟩, by
    change (r.val + q.val * t) % t = r.val
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt r.isLt]⟩
  left_inv s := by
    ext; simp only; have h := Nat.mod_add_div s.1.val t; rw [s.2, Nat.mul_comm t] at h; exact h
  right_inv q := by
    ext; simp only; rw [Nat.add_mul_div_right _ _ ht, Nat.div_eq_of_lt r.isLt, zero_add]

@[scoped simp, grind =] theorem toeplitzMulComponentEquiv_apply {n t : ℕ} (ht : 1 ≤ t)
    (htn : t ≤ n) (r : Fin t) (s : {s : Fin n | s.val % t = r.val}) :
    (toeplitzMulComponentEquiv ht htn r s).val = s.1.val / t := rfl

@[scoped simp, grind =] theorem toeplitzMulComponentEquiv_symm_apply {n t : ℕ} (ht : 1 ≤ t)
    (htn : t ≤ n) (r : Fin t) (q : Fin ((n - (r.val + 1)) / t + 1)) :
    ((toeplitzMulComponentEquiv ht htn r).symm q).1.val = r.val + q.val * t := rfl

/-- Explicit graph isomorphism from the `r`-th residue-class induced subgraph
`G.induce {s : Fin n | s.val % t = r.val}` of `G = toeplitzGraph n ((Finset.Icc 1 k).image (· * t))`
to `toeplitzGraph ((n - (r.val + 1)) / t + 1) (Finset.Icc 1 k)`. -/
@[expose] def toeplitzMulComponentIso {n t k : ℕ} (ht : 1 ≤ t) (htn : t ≤ n) (r : Fin t) :
    (toeplitzGraph n ((Finset.Icc 1 k).image (· * t) : Set ℕ)).induce
        {s : Fin n | s.val % t = r.val} ≃g
      toeplitzGraph ((n - (r.val + 1)) / t + 1) (Finset.Icc 1 k : Set ℕ) where
  toEquiv := toeplitzMulComponentEquiv ht htn r
  map_rel_iff' {s₁ s₂} := by
    let q₁ : ℕ := s₁.1.val / t; let q₂ : ℕ := s₂.1.val / t
    have hval₁ : s₁.1.val = r.val + q₁ * t := by
      have h := (Nat.mod_add_div s₁.1.val t).symm; rwa [s₁.2, Nat.mul_comm t] at h
    have hval₂ : s₂.1.val = r.val + q₂ * t := by
      have h := (Nat.mod_add_div s₂.1.val t).symm; rwa [s₂.2, Nat.mul_comm t] at h
    simp only [induce_adj, toeplitzGraph_adj, ne_eq, Fin.ext_iff,
      toeplitzMulComponentEquiv_apply, Finset.mem_coe, Finset.mem_image]
    change ¬q₁ = q₂ ∧ Int.natAbs ((q₁ : ℤ) - (q₂ : ℤ)) ∈ Finset.Icc 1 k ↔ _
    have hne : (q₁ = q₂) ↔ (s₁.1.val = s₂.1.val) :=
      ⟨fun h ↦ by rw [hval₁, hval₂, h], fun h ↦ by dsimp [q₁, q₂]; rw [h]⟩
    have habs : Int.natAbs ((s₁.1 : ℤ) - (s₂.1 : ℤ)) = Int.natAbs ((q₁ : ℤ) - (q₂ : ℤ)) * t := by
      rw [show (s₁.1 : ℤ) - (s₂.1 : ℤ) = ((q₁ : ℤ) - (q₂ : ℤ)) * (t : ℤ) by
        rw [hval₁, hval₂]; push_cast; ring, Int.natAbs_mul, Int.natAbs_natCast]
    rw [hne, habs]
    refine and_congr_right fun _ ↦ ⟨fun hmem ↦ ⟨_, hmem, rfl⟩, fun ⟨m, hm, hmul⟩ ↦ ?_⟩
    rwa [← Nat.eq_of_mul_eq_mul_right ht hmul]

theorem toeplitzMulComponentIso_def {n t k : ℕ} (ht : 1 ≤ t) (htn : t ≤ n) (r : Fin t)
    (s : {s : Fin n | s.val % t = r.val}) :
    (toeplitzMulComponentIso (k := k) ht htn r s).val = s.1.val / t := rfl

@[scoped simp, grind =] theorem toeplitzMulComponentIso_apply {n t k : ℕ} (ht : 1 ≤ t)
    (htn : t ≤ n) (r : Fin t) (s : {s : Fin n | s.val % t = r.val}) :
    (toeplitzMulComponentIso (k := k) ht htn r s).val = s.1.val / t := rfl

@[scoped simp, grind =] theorem toeplitzMulComponentIso_symm_apply {n t k : ℕ} (ht : 1 ≤ t)
    (htn : t ≤ n) (r : Fin t) (q : Fin ((n - (r.val + 1)) / t + 1)) :
    ((toeplitzMulComponentIso (k := k) ht htn r).symm q).1.val = r.val + q.val * t := rfl

/-- Every nonempty `q`-clique (`1 ≤ q`) in `toeplitzGraph n S` (`0 < n`) can be translated left so
that it contains vertex `⟨0, hn⟩` while preserving its cardinality `q`. -/
theorem exists_isNClique_zero_mem_of_isNClique {n q : ℕ} (hn : 0 < n) (hq : 1 ≤ q) {S : Set ℕ}
    {C₀ : Finset (Fin n)} (hC₀ : (toeplitzGraph n S).IsNClique q C₀) :
    ∃ C : Finset (Fin n), (toeplitzGraph n S).IsNClique q C ∧ ⟨0, hn⟩ ∈ C := by
  have hne : C₀.Nonempty := Finset.card_pos.mp (by rw [hC₀.card_eq]; omega)
  let m : Fin n := C₀.min' hne
  let shift : Fin n → Fin n := fun x ↦ ⟨x.val - m.val, by omega⟩
  have hinj : Set.InjOn shift (C₀ : Set (Fin n)) := fun x hx y hy hxy ↦ by
    have := C₀.min'_le x hx; have := C₀.min'_le y hy
    have : x.val - m.val = y.val - m.val := congrArg Fin.val hxy; exact Fin.ext (by omega)
  refine ⟨C₀.image shift, ⟨?_, Finset.card_image_of_injOn hinj ▸ hC₀.card_eq⟩,
    Finset.mem_image.mpr ⟨m, C₀.min'_mem hne, by ext; simp [shift]⟩⟩
  rw [Finset.coe_image, isClique_iff]; rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne'
  have hadj := hC₀.isClique hx hy (fun h ↦ hne' (congrArg shift h))
  rw [toeplitzGraph_adj] at hadj ⊢
  have := C₀.min'_le x hx; have := C₀.min'_le y hy
  have hsub : ((shift x : Fin n) : ℤ) - ((shift y : Fin n) : ℤ) = (x : ℤ) - (y : ℤ) := by
    change ((x.val - m.val : ℕ) : ℤ) - ((y.val - m.val : ℕ) : ℤ) = (x.val : ℤ) - (y.val : ℤ); omega
  exact ⟨hne', hsub ▸ hadj.2⟩

/-- For `0 < n`, `toeplitzGraph n S` possesses a maximum clique containing vertex `⟨0, hn⟩`. -/
theorem exists_isNClique_cliqueNum_zero_mem {n : ℕ} (hn : 0 < n) (S : Set ℕ) :
    ∃ C : Finset (Fin n),
      (toeplitzGraph n S).IsNClique (toeplitzGraph n S).cliqueNum C ∧ ⟨0, hn⟩ ∈ C := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨C₀, hC₀⟩ := (toeplitzGraph n S).exists_isNClique_cliqueNum
  exact exists_isNClique_zero_mem_of_isNClique hn
    (Nat.pos_of_ne_zero (toeplitzGraph n S).cliqueNum_ne_zero_of_finite) hC₀

/-- Specialization of `exists_isNClique_cliqueNum_zero_mem` to `toeplitzGraph n (Set.range t)`. -/
theorem exists_isNClique_cliqueNum_zero_mem_range {n k : ℕ} {t : Fin k → ℕ}
    (hk : 0 < k) (htn : ∀ i, t i < n) :
    ∃ C : Finset (Fin n),
      (toeplitzGraph n (Set.range t)).IsNClique (toeplitzGraph n (Set.range t)).cliqueNum C ∧
        ⟨0, lt_of_le_of_lt (Nat.zero_le _) (htn ⟨0, hk⟩)⟩ ∈ C :=
  exists_isNClique_cliqueNum_zero_mem (lt_of_le_of_lt (Nat.zero_le _) (htn ⟨0, hk⟩)) (Set.range t)

/-- Characterization of $K_q$-free Toeplitz graphs (`2 ≤ q`): for strictly increasing jumps
`t : Fin k → ℕ` with `1 ≤ t i < n`, `toeplitzGraph n (Set.range t)` is `CliqueFree q` iff every
`(q - 1)`-element subset `S : Finset (Fin k)` contains distinct `a, b ∈ S` with
`|(t a : ℤ) - (t b : ℤ)| ∉ Set.range t`. -/
theorem toeplitzGraph_cliqueFree_iff {n k q : ℕ} {t : Fin k → ℕ}
    (ht_mono : StrictMono t) (ht1 : ∀ i, 1 ≤ t i) (htn : ∀ i, t i < n) (hq : 2 ≤ q) :
    (toeplitzGraph n (Set.range t)).CliqueFree q ↔
      ∀ S : Finset (Fin k), S.card = q - 1 →
        ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ Int.natAbs ((t a : ℤ) - (t b : ℤ)) ∉ Set.range t := by
  let emb : Fin k ↪ Fin n :=
    ⟨fun i ↦ ⟨t i, htn i⟩, fun i j hij ↦ ht_mono.injective (congrArg Fin.val hij)⟩
  constructor
  · intro hCF S hScard; by_contra! hcl
    obtain ⟨i₀, _⟩ : S.Nonempty := Finset.card_pos.mp (by omega)
    let v₀ : Fin n := ⟨0, lt_of_le_of_lt (Nat.zero_le _) (htn i₀)⟩
    have hv₀_notMem : v₀ ∉ S.map emb := by
      simp only [Finset.mem_map, emb, Fin.ext_iff]
      rintro ⟨i, _, hi⟩; change t i = 0 at hi; have := ht1 i; omega
    refine hCF (insert v₀ (S.map emb)) ⟨?_, ?_⟩
    · rw [Finset.coe_insert, isClique_iff]; rintro x (rfl | hx) y (rfl | hy) hxy
      · exact absurd rfl hxy
      · rcases Finset.mem_map.mp hy with ⟨j, _, rfl⟩; rw [toeplitzGraph_adj_range_iff ht1]
        exact (show Int.natAbs ((0 : ℤ) - (t j : ℤ)) = t j by omega) ▸ ⟨j, rfl⟩
      · rcases Finset.mem_map.mp hx with ⟨i, _, rfl⟩; rw [toeplitzGraph_adj_range_iff ht1]
        exact (show Int.natAbs ((t i : ℤ) - (0 : ℤ)) = t i by omega) ▸ ⟨i, rfl⟩
      · rcases Finset.mem_map.mp hx with ⟨a, ha, rfl⟩
        rcases Finset.mem_map.mp hy with ⟨b, hb, rfl⟩
        exact (toeplitzGraph_adj_range_iff ht1).mpr
          (hcl a ha b hb fun h ↦ hxy (congrArg emb h))
    · rw [Finset.card_insert_of_notMem hv₀_notMem, Finset.card_map, hScard]; omega
  · intro hcond C₀ hC₀
    obtain ⟨w, _⟩ : C₀.Nonempty := Finset.card_pos.mp (by rw [hC₀.card_eq]; omega)
    obtain ⟨C, hC, hv₀⟩ := exists_isNClique_zero_mem_of_isNClique w.pos (by omega) hC₀
    let v₀ : Fin n := ⟨0, w.pos⟩
    let S : Finset (Fin k) := Finset.univ.filter fun i ↦ emb i ∈ C.erase v₀
    have hmap : S.map emb = C.erase v₀ := by
      ext u; simp only [S, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun ⟨i, hi, heq⟩ ↦ heq ▸ hi, fun hu ↦ ?_⟩
      obtain ⟨hu_ne, hu_mem⟩ := Finset.mem_erase.mp hu
      have hadj := (toeplitzGraph_adj_range_iff ht1).mp (hC.isClique hv₀ hu_mem hu_ne.symm)
      rw [show Int.natAbs ((v₀ : ℤ) - (u : ℤ)) = u.val by
        change Int.natAbs ((0 : ℤ) - (u.val : ℤ)) = u.val; omega] at hadj
      rcases hadj with ⟨i, hi⟩; exact ⟨i, (Fin.ext hi : emb i = u) ▸ hu, Fin.ext hi⟩
    obtain ⟨a, ha, b, hb, hab, hnotMem⟩ := hcond S (by
      rw [← Finset.card_map emb, hmap, Finset.card_erase_of_mem hv₀, hC.card_eq])
    exact hnotMem ((toeplitzGraph_adj_range_iff ht1).mp (hC.isClique
      (Finset.erase_subset v₀ C (Finset.mem_filter.mp ha).2)
      (Finset.erase_subset v₀ C (Finset.mem_filter.mp hb).2) (emb.injective.ne hab)))

/-- Triangle-free (`CliqueFree 3`) characterization for Toeplitz graphs with distinct indices. -/
theorem toeplitzGraph_cliqueFree_three_iff_ne {n k : ℕ} {t : Fin k → ℕ}
    (ht_mono : StrictMono t) (ht1 : ∀ i, 1 ≤ t i) (htn : ∀ i, t i < n) :
    (toeplitzGraph n (Set.range t)).CliqueFree 3 ↔
      ∀ i j : Fin k, i ≠ j → Int.natAbs ((t i : ℤ) - (t j : ℤ)) ∉ Set.range t := by
  rw [toeplitzGraph_cliqueFree_iff ht_mono ht1 htn (by decide : 2 ≤ 3)]
  refine ⟨fun h i j hij ↦ ?_, fun h S hS ↦ ?_⟩
  · obtain ⟨a, ha, b, hb, hab, hnot⟩ := h {i, j} (Finset.card_pair hij)
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with ha | ha <;> rcases hb with hb | hb <;> (subst a; subst b)
    · exact absurd rfl hab
    · exact hnot
    · rwa [← show Int.natAbs ((t j : ℤ) - (t i : ℤ)) = Int.natAbs ((t i : ℤ) - (t j : ℤ)) by
        rw [← Int.natAbs_neg]; ring_nf]
    · exact absurd rfl hab
  · obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp hS
    exact ⟨i, Finset.mem_insert_self i {j}, j,
      Finset.mem_insert_of_mem (Finset.mem_singleton_self j), hij, h i j hij⟩

/-- Triangle-free (`CliqueFree 3`) characterization for Toeplitz graphs: for strictly increasing
jumps `t : Fin k → ℕ` with `1 ≤ t i < n`, `toeplitzGraph n (Set.range t)` is triangle-free iff
`|(t i : ℤ) - (t j : ℤ)| ∉ Set.range t` for every pair `i, j : Fin k`. -/
theorem toeplitzGraph_cliqueFree_three_iff {n k : ℕ} {t : Fin k → ℕ}
    (ht_mono : StrictMono t) (ht1 : ∀ i, 1 ≤ t i) (htn : ∀ i, t i < n) :
    (toeplitzGraph n (Set.range t)).CliqueFree 3 ↔
      ∀ i j : Fin k, Int.natAbs ((t i : ℤ) - (t j : ℤ)) ∉ Set.range t := by
  rw [toeplitzGraph_cliqueFree_three_iff_ne ht_mono ht1 htn]
  refine ⟨fun h i j ↦ ?_, fun h i j _ ↦ h i j⟩
  by_cases hij : i = j
  · subst hij; simp only [sub_self, Int.natAbs_zero]; rintro ⟨a, ha⟩; have := ht1 a; omega
  · exact h i j hij

/-- Arithmetic progression characterization of difference-closed jump sequences: for `0 < k` and
strictly increasing positive jumps `t : Fin k → ℕ`, `|(t i : ℤ) - (t j : ℤ)| ∈ Set.range t` holds
for all `i ≠ j` if and only if `t i = (i.val + 1) * t ⟨0, hk⟩` for all `i : Fin k`. -/
theorem toeplitz_abs_sub_mem_range_iff {k : ℕ} (hk : 0 < k) {t : Fin k → ℕ}
    (ht_mono : StrictMono t) (ht1 : ∀ i, 1 ≤ t i) :
    (∀ i j : Fin k, i ≠ j → Int.natAbs ((t i : ℤ) - (t j : ℤ)) ∈ Set.range t) ↔
      ∀ i : Fin k, t i = (i.val + 1) * t ⟨0, hk⟩ := by
  constructor
  · intro h
    suffices key : ∀ m : ℕ, (hm : m < k) → t ⟨m, hm⟩ = (m + 1) * t ⟨0, hk⟩ from
      fun i ↦ key i.val i.isLt
    intro m; induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hm; cases m with
      | zero => simp
      | succ m =>
        have h0_lt : (⟨0, hk⟩ : Fin k) < ⟨m + 1, hm⟩ := by simp [Fin.lt_def]
        have ht0_lt := ht_mono h0_lt
        have hmem := h ⟨m + 1, hm⟩ ⟨0, hk⟩ h0_lt.ne'
        rw [show Int.natAbs ((t ⟨m + 1, hm⟩ : ℤ) - (t ⟨0, hk⟩ : ℤ)) =
          t ⟨m + 1, hm⟩ - t ⟨0, hk⟩ by omega] at hmem
        rcases hmem with ⟨a, ha⟩
        have ht0_pos := ht1 ⟨0, hk⟩
        have ha_idx_lt : a < ⟨m + 1, hm⟩ := ht_mono.lt_iff_lt.mp (by omega)
        have ha_eq : t a = (a.val + 1) * t ⟨0, hk⟩ := ih a.val ha_idx_lt a.isLt
        have hm_eq : t ⟨m, by omega⟩ = (m + 1) * t ⟨0, hk⟩ := ih m (Nat.lt_succ_self m) (by omega)
        have hm_lt := ht_mono (show (⟨m, by omega⟩ : Fin k) < ⟨m + 1, hm⟩ by simp [Fin.lt_def])
        have hmul_lt : m * t ⟨0, hk⟩ < (a.val + 1) * t ⟨0, hk⟩ := by
          have : (m + 1) * t ⟨0, hk⟩ = m * t ⟨0, hk⟩ + t ⟨0, hk⟩ := by ring
          omega
        have ha_val : a.val = m := le_antisymm (Nat.le_of_lt_succ ha_idx_lt)
          (Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_right hmul_lt))
        rw [ha_val] at ha_eq
        have : (m + 1) * t ⟨0, hk⟩ + t ⟨0, hk⟩ = (m + 1 + 1) * t ⟨0, hk⟩ := by ring
        omega
  · intro h i j hij
    have step {a b : Fin k} (hab : b < a) :
        Int.natAbs ((t a : ℤ) - (t b : ℤ)) ∈ Set.range t := by
      let r : Fin k := ⟨a.val - b.val - 1, by omega⟩
      refine ⟨r, ?_⟩; rw [h r, h a, h b]
      have hr : r.val + 1 = a.val - b.val := by
        change a.val - b.val - 1 + 1 = a.val - b.val; have : b.val < a.val := hab; omega
      rw [hr, show (((a.val + 1) * t ⟨0, hk⟩ : ℕ) : ℤ) - (((b.val + 1) * t ⟨0, hk⟩ : ℕ) : ℤ) =
          (((a.val - b.val) * t ⟨0, hk⟩ : ℕ) : ℤ) by push_cast [Nat.cast_sub hab.le]; ring,
        Int.natAbs_natCast]
    rcases lt_or_gt_of_ne hij with hij' | hji'
    · exact (show Int.natAbs ((t i : ℤ) - (t j : ℤ)) = Int.natAbs ((t j : ℤ) - (t i : ℤ)) by
        rw [← Int.natAbs_neg]; ring_nf) ▸ step hij'
    · exact step hji'

/-- For any finite jump set `B : Finset ℕ`, `(toeplitzGraph n B).cliqueNum ≤ B.card + 1`. -/
theorem cliqueNum_toeplitzGraph_finset_le (n : ℕ) (B : Finset ℕ) :
    (toeplitzGraph n (B : Set ℕ)).cliqueNum ≤ B.card + 1 := by
  cases n with
  | zero => simp
  | succ n =>
    let v₀ : Fin (n + 1) := ⟨0, Nat.zero_lt_succ n⟩
    obtain ⟨C, hC, hv₀⟩ : ∃ C, (toeplitzGraph (n + 1) (B : Set ℕ)).IsNClique
        (toeplitzGraph (n + 1) (B : Set ℕ)).cliqueNum C ∧ v₀ ∈ C :=
      exists_isNClique_cliqueNum_zero_mem (Nat.zero_lt_succ n) (B : Set ℕ)
    have hsub : (C.erase v₀).image Fin.val ⊆ B := by
      intro x hx; rcases Finset.mem_image.mp hx with ⟨u, hu, rfl⟩
      obtain ⟨hu_ne, hu_mem⟩ := Finset.mem_erase.mp hu
      have hadj := (toeplitzGraph_adj.mp (hC.isClique hv₀ hu_mem hu_ne.symm)).2
      have habs : Int.natAbs ((v₀ : ℤ) - (u : ℤ)) = u.val := by
        change Int.natAbs ((0 : ℤ) - (u.val : ℤ)) = u.val; omega
      simpa [habs] using hadj
    have hcard : (C.erase v₀).card ≤ B.card := by
      rw [← Finset.card_image_of_injective _ Fin.val_injective]; exact Finset.card_le_card hsub
    have := hC.card_eq; have := Finset.card_erase_add_one hv₀; omega

/-- For any `t : Fin k → ℕ`, `(toeplitzGraph n (Set.range t)).cliqueNum ≤ k + 1`. -/
theorem cliqueNum_toeplitzGraph_range_le (n : ℕ) {k : ℕ} (t : Fin k → ℕ) :
    (toeplitzGraph n (Set.range t)).cliqueNum ≤ k + 1 := by
  rw [show Set.range t = ((Finset.univ.image t : Finset ℕ) : Set ℕ) by simp]
  exact (cliqueNum_toeplitzGraph_finset_le n (Finset.univ.image t)).trans
    (Nat.add_le_add_right (Finset.card_image_le.trans (by simp)) 1)

/-- Equality characterization for the clique number of a Toeplitz graph: for `0 < k` and strictly
increasing jumps `t : Fin k → ℕ` with `1 ≤ t i < n`,
`(toeplitzGraph n (Set.range t)).cliqueNum = k + 1` iff `t i = (i.val + 1) * t ⟨0, hk⟩` for all
`i : Fin k`. -/
theorem cliqueNum_toeplitzGraph_range_eq_iff {n k : ℕ} (hk : 0 < k) {t : Fin k → ℕ}
    (ht_mono : StrictMono t) (ht1 : ∀ i, 1 ≤ t i) (htn : ∀ i, t i < n) :
    (toeplitzGraph n (Set.range t)).cliqueNum = k + 1 ↔
      ∀ i : Fin k, t i = (i.val + 1) * t ⟨0, hk⟩ := by
  rw [← toeplitz_abs_sub_mem_range_iff hk ht_mono ht1]
  have hCF := toeplitzGraph_cliqueFree_iff ht_mono ht1 htn (q := k + 1) (by omega)
  constructor
  · intro hcl i j hij
    obtain ⟨C, hC⟩ := (toeplitzGraph n (Set.range t)).exists_isNClique_cliqueNum; rw [hcl] at hC
    have hnotCF : ¬ (toeplitzGraph n (Set.range t)).CliqueFree (k + 1) := fun h ↦ h C hC
    rw [hCF] at hnotCF; push Not at hnotCF; obtain ⟨S, hScard, hS⟩ := hnotCF
    have hSuniv : S = Finset.univ := Finset.eq_univ_of_card S (by simpa using hScard)
    exact hS i (hSuniv ▸ Finset.mem_univ i) j (hSuniv ▸ Finset.mem_univ j) hij
  · intro hall
    have hnotCF : ¬ (toeplitzGraph n (Set.range t)).CliqueFree (k + 1) := by
      rw [hCF]; push Not; exact ⟨Finset.univ, by simp, fun a _ b _ hab ↦ hall a b hab⟩
    simp only [CliqueFree, not_forall, Classical.not_not] at hnotCF; obtain ⟨C, hC⟩ := hnotCF
    exact le_antisymm (cliqueNum_toeplitzGraph_range_le n t)
      (hC.card_eq ▸ hC.isClique.card_le_cliqueNum)

/-! ### 4. Benchmark Non-Vacuity Witness: $G_5\langle 1, 2, 4 \rangle$ -/

/-- The `5 × 5` adjacency matrix of $G_5\langle 1, 2, 4 \rangle =
\mathrm{toeplitzGraph}\ 5\ \{1, 2, 4\}$. -/
theorem adjMatrix_toeplitzGraph_five_one_two_four :
    (toeplitzGraph 5 ({1, 2, 4} : Set ℕ)).adjMatrix ℕ =
      Matrix.of ![![0, 1, 1, 0, 1], ![1, 0, 1, 1, 0], ![1, 1, 0, 1, 1],
                  ![0, 1, 1, 0, 1], ![1, 0, 1, 1, 0]] := by
  ext i j; fin_cases i <;> fin_cases j <;> decide

/-- The benchmark Toeplitz graph $G_5\langle 1, 2, 4 \rangle$ has clique number `3` (strictly below
the arithmetic-progression upper bound `3 + 1 = 4`). -/
theorem cliqueNum_toeplitzGraph_five_one_two_four :
    (toeplitzGraph 5 ({1, 2, 4} : Set ℕ)).cliqueNum = 3 := by
  let t : Fin 3 → ℕ := ![1, 2, 4]
  have hrange : ({1, 2, 4} : Set ℕ) = Set.range t := by
    ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range,
      Fin.exists_fin_succ, IsEmpty.exists_iff, or_false, t, Matrix.cons_val_zero,
      Matrix.cons_val_succ]; tauto
  have ht_mono : StrictMono t := by intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [t]
  have ht1 : ∀ i, 1 ≤ t i := by intro i; fin_cases i <;> decide
  have htn : ∀ i, t i < 5 := by intro i; fin_cases i <;> decide
  have hle : (toeplitzGraph 5 ({1, 2, 4} : Set ℕ)).cliqueNum ≤ 4 :=
    hrange ▸ cliqueNum_toeplitzGraph_range_le 5 t
  have hne4 : (toeplitzGraph 5 ({1, 2, 4} : Set ℕ)).cliqueNum ≠ 4 := by
    rw [hrange]; change (toeplitzGraph 5 (Set.range t)).cliqueNum ≠ 3 + 1
    rw [ne_eq, cliqueNum_toeplitzGraph_range_eq_iff (by decide : 0 < 3) ht_mono ht1 htn]
    intro hall; have h2 := hall 2; simp [t] at h2
  have hcl : (toeplitzGraph 5 ({1, 2, 4} : Set ℕ)).IsClique
      (({0, 1, 2} : Finset (Fin 5)) : Set (Fin 5)) := by decide
  have hge3 : 3 ≤ (toeplitzGraph 5 ({1, 2, 4} : Set ℕ)).cliqueNum := by
    simpa using hcl.card_le_cliqueNum
  omega

/-- The benchmark Toeplitz graph $G_5\langle 1, 2, 4 \rangle$ is not a circulant graph (vertex `0`
has degree `3` whereas vertex `2` has degree `4`). -/
theorem not_isCirculantGraph_toeplitzGraph_five_one_two_four :
    ¬ IsCirculantGraph (toeplitzGraph 5 ({1, 2, 4} : Set ℕ)) := by
  intro hcirc; obtain ⟨d, hd⟩ := hcirc.isRegular
  have h0 : (toeplitzGraph 5 ({1, 2, 4} : Set ℕ)).degree 0 = 3 := by decide
  have h2 : (toeplitzGraph 5 ({1, 2, 4} : Set ℕ)).degree 2 = 4 := by decide
  have := (hd 0).trans (hd 2).symm; omega

end Papers.arxiv_2112_14371
