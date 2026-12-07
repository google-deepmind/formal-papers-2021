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

public import Papers.arxiv_2112_14371.Basic

/-!
# Degree Sequences and Regularity–Circulancy Equivalence of Toeplitz Graphs

Formalization of the degree-sequence theory and regularity characterization for finite Toeplitz
graphs (`degreeSeq`, `toeplitzJumpCount`, closed-form vertex degrees, Homoon Ryu's counterexample
family, the 4-condition degree-sequence characterization `exists_isToeplitzGraph_degreeSeq_eq_iff`,
and regularity–circulancy equivalence).

## Main declarations

- `degreeSeq`, `antitone_degreeSeq`, `exists_perm_degreeSeq`, `degreeSeq_eq_iff`,
  `Iso.degreeSeq_eq`.
- `toeplitzJumpCount`, `toeplitzJumpCount_succ_sub_eq_one_iff`,
  `IsToeplitzGraph.degree_eq_toeplitzJumpCount_add`,
  `IsToeplitzGraph.degree_rev`, `IsToeplitzGraph.even_degree_mid`.
- `IsToeplitzGraph.natAbs_degree_succ_sub_le_one`,
  `IsToeplitzGraph.degree_eq_degree_succ_iff`,
  `IsToeplitzGraph.degree_add_one_eq_degree_succ_iff`,
  `IsToeplitzGraph.degree_sub_one_eq_degree_succ_iff`.
- `not_exists_isToeplitzGraph_degreeSeq_ryu_family`,
  `not_exists_isToeplitzGraph_degreeSeq_four_three_two_one`,
  `exists_isToeplitzGraph_degreeSeq_eq_iff`.
- `IsToeplitzGraph.isRegular_iff_isCirculantGraph`,
  `isRegular_toeplitzGraph_iff_isCirculantGraph`,
  `isCirculantGraph_toeplitzGraph_range_iff`.

## Source correspondence

- `Subgraph_characterizations_of_Toeplitz_graphs_R2_.tex`:
  - Section 4 & Eq. (8): `degreeSeq`, `antitone_degreeSeq`, `exists_perm_degreeSeq`,
    `degreeSeq_eq_iff`, `Iso.degreeSeq_eq`, `toeplitzJumpCount`,
    `toeplitzJumpCount_succ_sub_eq_one_iff`, `toeplitzJumpCount_succ_sub_eq_zero_iff`.
  - Theorem 4.1 & Corollary 4.2:
    `IsToeplitzGraph.ncard_neighborSet_eq_toeplitzJumpCount_add`,
    `IsToeplitzGraph.degree_eq_toeplitzJumpCount_add`,
    `degree_toeplitzGraph`, `degree_toeplitzGraph_range`,
    `IsToeplitzGraph.degree_zero_eq_card_toeplitzJumpSet`,
    `IsToeplitzGraph.degree_rev`, `IsToeplitzGraph.even_degree_mid`.
  - Lemma 4.3: `IsToeplitzGraph.natAbs_degree_succ_sub_le_one`,
    `IsToeplitzGraph.degree_eq_degree_succ_iff`,
    `IsToeplitzGraph.degree_eq_degree_succ_iff_mem_iff`,
    `IsToeplitzGraph.degree_add_one_eq_degree_succ_iff`,
    `IsToeplitzGraph.degree_sub_one_eq_degree_succ_iff`,
    `IsToeplitzGraph.degree_eq_degree_succ_add_one_iff`.
  - Lines 697–698 & Theorem 4.4: `antitone_ryu_family`,
    `not_exists_isToeplitzGraph_degreeSeq_ryu_family`,
    `antitone_four_three_two_one`,
    `not_exists_isToeplitzGraph_degreeSeq_four_three_two_one`,
    `exists_isToeplitzGraph_degreeSeq_eq_iff`.
  - Lemma 4.5 & Theorem 4.6: `isCirculantGraph_toeplitzGraph_range_iff`,
    `IsToeplitzGraph.isCirculantGraph_iff_mem_toeplitzJumpSet_comm`,
    `IsToeplitzGraph.isRegular_iff_isCirculantGraph`,
    `isRegular_toeplitzGraph_iff_isCirculantGraph`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2112_14371

open SimpleGraph

/-! ### 1. Sorted Nonincreasing Degree Sequence -/

/-- The monotonic nonincreasing **degree sequence** of `G` on `Fin n`, obtained by sorting vertex
neighborhood cardinalities in nonincreasing order without decidability hypotheses. -/
@[expose] noncomputable def degreeSeq {n : ℕ} (G : SimpleGraph (Fin n)) : Fin n → ℕ :=
  fun i ↦ (G.neighborSet
    (Tuple.sort (fun j : Fin n ↦ OrderDual.toDual (G.neighborSet j).ncard) i)).ncard
theorem degreeSeq_def {n : ℕ} (G : SimpleGraph (Fin n)) :
    degreeSeq G = fun i ↦ (G.neighborSet
      (Tuple.sort (fun j : Fin n ↦ OrderDual.toDual (G.neighborSet j).ncard) i)).ncard := rfl
private lemma ncard_neighborSet_eq_degree_aux {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) : (G.neighborSet v).ncard = G.degree v := by
  have h := Set.ncard_coe_finset (G.neighborFinset v)
  rwa [G.coe_neighborFinset v, G.card_neighborFinset_eq_degree] at h
/-- The degree sequence `degreeSeq G` is monotonically nonincreasing (`Antitone`). -/
theorem antitone_degreeSeq {n : ℕ} (G : SimpleGraph (Fin n)) : Antitone (degreeSeq G) :=
  fun _ _ hij ↦ Tuple.monotone_sort (fun j : Fin n ↦ OrderDual.toDual (G.neighborSet j).ncard) hij
/-- Some permutation `π` of `Fin n` reindexes `degreeSeq G` to `(G.neighborSet i).ncard`. -/
theorem exists_perm_degreeSeq_ncard {n : ℕ} (G : SimpleGraph (Fin n)) :
    ∃ π : Equiv.Perm (Fin n), ∀ i : Fin n, degreeSeq G (π i) = (G.neighborSet i).ncard :=
  ⟨(Tuple.sort (fun j : Fin n ↦ OrderDual.toDual (G.neighborSet j).ncard)).symm,
    fun _ ↦ by simp [degreeSeq_def]⟩
/-- Under `[DecidableRel G.Adj]`, some `π` satisfies `degreeSeq G (π i) = G.degree i`. -/
theorem exists_perm_degreeSeq {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    ∃ π : Equiv.Perm (Fin n), ∀ i : Fin n, degreeSeq G (π i) = G.degree i :=
  (exists_perm_degreeSeq_ncard G).imp fun _ hπ i ↦
    (hπ i).trans (ncard_neighborSet_eq_degree_aux G i)
/-- For `Antitone d`, `degreeSeq G = d` iff `d` permutes `(G.neighborSet i).ncard`. -/
theorem degreeSeq_eq_iff_exists_perm_ncard {n : ℕ} {G : SimpleGraph (Fin n)} {d : Fin n → ℕ}
    (hd : Antitone d) :
    degreeSeq G = d ↔ ∃ π : Equiv.Perm (Fin n), ∀ i : Fin n, d (π i) = (G.neighborSet i).ncard := by
  refine ⟨fun h ↦ h ▸ exists_perm_degreeSeq_ncard G, fun ⟨π, hπ⟩ ↦ ?_⟩
  let f : Fin n → OrderDual ℕ := fun j ↦ OrderDual.toDual (G.neighborSet j).ncard
  have hcomp : f ∘ π.symm = fun j ↦ OrderDual.toDual (d j) := by
    ext k; simp only [Function.comp_apply, f]
    exact congrArg OrderDual.toDual ((hπ (π.symm k)).symm.trans (congrArg d (π.apply_symm_apply k)))
  have hunique := Tuple.unique_monotone (Tuple.monotone_sort f)
    (hcomp ▸ fun _ _ hij ↦ hd hij : Monotone (f ∘ π.symm))
  rw [hcomp] at hunique; ext k; exact congrArg OrderDual.ofDual (congr_fun hunique k)
/-- `degreeSeq G = d` iff `Antitone d` and `d` permutes `(G.neighborSet i).ncard`. -/
theorem degreeSeq_eq_iff_ncard {n : ℕ} {G : SimpleGraph (Fin n)} {d : Fin n → ℕ} :
    degreeSeq G = d ↔
      Antitone d ∧ ∃ π : Equiv.Perm (Fin n), ∀ i : Fin n, d (π i) = (G.neighborSet i).ncard :=
  ⟨fun h ↦ ⟨h ▸ antitone_degreeSeq G, h ▸ exists_perm_degreeSeq_ncard G⟩,
    fun ⟨hd, hπ⟩ ↦ (degreeSeq_eq_iff_exists_perm_ncard hd).mpr hπ⟩
/-- Under `[DecidableRel G.Adj]` and `Antitone d`, `degreeSeq G = d` iff `d` permutes `G.degree`. -/
theorem degreeSeq_eq_iff_exists_perm {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {d : Fin n → ℕ} (hd : Antitone d) :
    degreeSeq G = d ↔ ∃ π : Equiv.Perm (Fin n), ∀ i : Fin n, d (π i) = G.degree i := by
  rw [degreeSeq_eq_iff_exists_perm_ncard hd]; simp only [ncard_neighborSet_eq_degree_aux]
/-- Under `[DecidableRel G.Adj]`, `degreeSeq G = d` iff `Antitone d` and `d` permutes `G.degree`. -/
theorem degreeSeq_eq_iff {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {d : Fin n → ℕ} :
    degreeSeq G = d ↔
      Antitone d ∧ ∃ π : Equiv.Perm (Fin n), ∀ i : Fin n, d (π i) = G.degree i := by
  rw [degreeSeq_eq_iff_ncard]; simp only [ncard_neighborSet_eq_degree_aux]
/-- Isomorphic simple graphs on `Fin n` have identical degree sequences. -/
theorem Iso.degreeSeq_eq {n : ℕ} {G H : SimpleGraph (Fin n)} (e : G ≃g H) :
    degreeSeq G = degreeSeq H := by
  rw [degreeSeq_eq_iff_exists_perm_ncard (antitone_degreeSeq H)]
  obtain ⟨π, hπ⟩ := exists_perm_degreeSeq_ncard H; refine ⟨e.toEquiv.trans π, fun i ↦ ?_⟩
  have himg : e.toEquiv '' G.neighborSet i = H.neighborSet (e i) := by
    ext w; simp only [Set.mem_image, mem_neighborSet]
    refine ⟨fun ⟨u, hu, hw⟩ ↦ hw ▸ e.map_rel_iff.mpr hu, fun hw ↦ ⟨e.symm w, ?_, by simp⟩⟩
    simpa using (e.map_rel_iff (a := i) (b := e.symm w)).mp (by simpa using hw)
  rw [Equiv.trans_apply, show e.toEquiv i = e i from rfl, hπ (e i), ← himg,
    Set.ncard_image_of_injective _ e.toEquiv.injective]

/-! ### 2. Prefix Jump Count $\ell_G$ -/

/-- `toeplitzJumpCount G m` counts the elements in `toeplitzJumpSet G` strictly less than `m`. -/
@[expose] noncomputable def toeplitzJumpCount {n : ℕ} (G : SimpleGraph (Fin n)) (m : ℕ) : ℕ :=
  ((toeplitzJumpSet G).filter (· < m)).card
theorem toeplitzJumpCount_def {n : ℕ} (G : SimpleGraph (Fin n)) (m : ℕ) :
    toeplitzJumpCount G m = ((toeplitzJumpSet G).filter (· < m)).card := rfl
@[scoped simp] theorem toeplitzJumpCount_zero {n : ℕ} (G : SimpleGraph (Fin n)) :
    toeplitzJumpCount G 0 = 0 := by simp [toeplitzJumpCount_def]
@[scoped simp] theorem toeplitzJumpCount_one {n : ℕ} (G : SimpleGraph (Fin n)) :
    toeplitzJumpCount G 1 = 0 := by
  rw [toeplitzJumpCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro t ht; have := Finset.mem_Icc.mp (toeplitzJumpSet_subset_Icc G ht); omega
/-- For `n ≤ m`, `toeplitzJumpCount G m` equals `(toeplitzJumpSet G).card`. -/
theorem toeplitzJumpCount_eq_card_of_ge {n m : ℕ} (G : SimpleGraph (Fin n)) (hm : n ≤ m) :
    toeplitzJumpCount G m = (toeplitzJumpSet G).card := by
  rw [toeplitzJumpCount_def]; congr 1; rw [Finset.filter_eq_self]
  intro t ht; obtain ⟨htn, _⟩ := mem_toeplitzJumpSet_iff.mp ht; omega
@[scoped simp] theorem toeplitzJumpCount_self {n : ℕ} (G : SimpleGraph (Fin n)) :
    toeplitzJumpCount G n = (toeplitzJumpSet G).card :=
  toeplitzJumpCount_eq_card_of_ge G le_rfl
/-- `toeplitzJumpCount G` is monotone in its threshold argument. -/
theorem toeplitzJumpCount_mono {n : ℕ} (G : SimpleGraph (Fin n)) :
    Monotone (toeplitzJumpCount G) := fun _ _ hab ↦ Finset.card_le_card fun _ ht ↦ by
  simp only [Finset.mem_filter] at ht ⊢; exact ⟨ht.1, lt_of_lt_of_le ht.2 hab⟩

/-- If `j ∈ toeplitzJumpSet G`, then `toeplitzJumpCount G (j + 1) = toeplitzJumpCount G j + 1`. -/
theorem toeplitzJumpCount_succ_of_mem {n j : ℕ} {G : SimpleGraph (Fin n)}
    (hj : j ∈ toeplitzJumpSet G) :
    toeplitzJumpCount G (j + 1) = toeplitzJumpCount G j + 1 := by
  rw [toeplitzJumpCount_def, toeplitzJumpCount_def]
  have hfilt : (toeplitzJumpSet G).filter (· < j + 1) =
      insert j ((toeplitzJumpSet G).filter (· < j)) := by
    ext t; simp only [Finset.mem_filter, Finset.mem_insert]
    refine ⟨fun ⟨ht, hlt⟩ ↦ (Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hlt)).imp_right (⟨ht, ·⟩), ?_⟩
    rintro (rfl | ⟨ht, hlt⟩); exacts [⟨hj, Nat.lt_succ_self t⟩, ⟨ht, Nat.lt_succ_of_lt hlt⟩]
  rw [hfilt, Finset.card_insert_of_notMem]; simp
/-- If `j ∉ toeplitzJumpSet G`, then `toeplitzJumpCount G (j + 1) = toeplitzJumpCount G j`. -/
theorem toeplitzJumpCount_succ_of_notMem {n j : ℕ} {G : SimpleGraph (Fin n)}
    (hj : j ∉ toeplitzJumpSet G) :
    toeplitzJumpCount G (j + 1) = toeplitzJumpCount G j := by
  rw [toeplitzJumpCount_def, toeplitzJumpCount_def]; congr 1; ext t; simp only [Finset.mem_filter]
  refine ⟨fun ⟨ht, hlt⟩ ↦ ⟨ht, ?_⟩, fun ⟨ht, hlt⟩ ↦ ⟨ht, by omega⟩⟩
  have : t ≠ j := fun h ↦ hj (h ▸ ht); omega
/-- Consecutive values of `toeplitzJumpCount G` increase by at most `1`. -/
theorem toeplitzJumpCount_succ_le {n : ℕ} (G : SimpleGraph (Fin n)) (j : ℕ) :
    toeplitzJumpCount G (j + 1) ≤ toeplitzJumpCount G j + 1 := by
  by_cases hj : j ∈ toeplitzJumpSet G
  · exact (toeplitzJumpCount_succ_of_mem hj).le
  · exact (toeplitzJumpCount_succ_of_notMem hj).le.trans (Nat.le_succ _)
/-- `toeplitzJumpCount G (j + 1) - toeplitzJumpCount G j = 1` iff `j ∈ toeplitzJumpSet G`. -/
theorem toeplitzJumpCount_succ_sub_eq_one_iff {n j : ℕ} {G : SimpleGraph (Fin n)} :
    toeplitzJumpCount G (j + 1) - toeplitzJumpCount G j = 1 ↔ j ∈ toeplitzJumpSet G := by
  by_cases hj : j ∈ toeplitzJumpSet G
  · simp [hj, toeplitzJumpCount_succ_of_mem hj]
  · simp [hj, toeplitzJumpCount_succ_of_notMem hj]
/-- `toeplitzJumpCount G (j + 1) - toeplitzJumpCount G j = 0` iff `j ∉ toeplitzJumpSet G`. -/
theorem toeplitzJumpCount_succ_sub_eq_zero_iff {n j : ℕ} {G : SimpleGraph (Fin n)} :
    toeplitzJumpCount G (j + 1) - toeplitzJumpCount G j = 0 ↔ j ∉ toeplitzJumpSet G := by
  by_cases hj : j ∈ toeplitzJumpSet G
  · simp [hj, toeplitzJumpCount_succ_of_mem hj]
  · simp [hj, toeplitzJumpCount_succ_of_notMem hj]

/-! ### 3. Closed-Form Vertex Degree Formula and Symmetries -/

/-- In any Toeplitz graph `G` on `Fin n`, `(G.neighborSet i).ncard` equals
`toeplitzJumpCount G (i.val + 1) + toeplitzJumpCount G (n - i.val)`. -/
theorem IsToeplitzGraph.ncard_neighborSet_eq_toeplitzJumpCount_add {n : ℕ}
    {G : SimpleGraph (Fin n)} (hG : IsToeplitzGraph G) (i : Fin n) :
    (G.neighborSet i).ncard =
      toeplitzJumpCount G (i.val + 1) + toeplitzJumpCount G (n - i.val) := by
  classical
  rw [ncard_neighborSet_eq_degree_aux, ← G.card_neighborFinset_eq_degree]
  have hadj_iff : ∀ u : Fin n,
      G.Adj i u ↔ u ≠ i ∧ Int.natAbs ((i : ℤ) - (u : ℤ)) ∈ toeplitzJumpSet G := fun u ↦ by
    conv_lhs => rw [hG.eq_toeplitzGraph]
    rw [toeplitzGraph_adj, Finset.mem_coe, ne_comm]
  let L : Finset (Fin n) := (G.neighborFinset i).filter (· < i)
  let R : Finset (Fin n) := (G.neighborFinset i).filter (i < ·)
  have hpart : G.neighborFinset i = L ∪ R := by
    ext u; simp only [L, R, Finset.mem_union, Finset.mem_filter, mem_neighborFinset]
    refine ⟨fun hadj ↦ ?_, fun h ↦ h.elim And.left And.left⟩
    rcases lt_trichotomy u i with hlt | rfl | hgt
    · exact Or.inl ⟨hadj, hlt⟩
    · exact absurd hadj (G.loopless.irrefl _)
    · exact Or.inr ⟨hadj, hgt⟩
  have hdisj : Disjoint L R := Finset.disjoint_left.mpr fun u huL huR ↦ by
    simp only [L, R, Finset.mem_filter] at huL huR; exact lt_asymm huL.2 huR.2
  rw [hpart, Finset.card_union_of_disjoint hdisj, toeplitzJumpCount_def, toeplitzJumpCount_def]
  congr 1
  · refine Finset.card_bij (fun u _ ↦ i.val - u.val) ?_ ?_ ?_
    · intro u hu; simp only [L, Finset.mem_filter, mem_neighborFinset, hadj_iff] at hu
      obtain ⟨⟨_, hmem⟩, hlt⟩ := hu; have : u.val < i.val := hlt; rw [Finset.mem_filter]
      exact ⟨by rwa [show Int.natAbs ((i : ℤ) - (u : ℤ)) = i.val - u.val by omega] at hmem,
        by omega⟩
    · intro u₁ hu₁ u₂ hu₂ heq; simp only [L, Finset.mem_filter] at hu₁ hu₂
      have : u₁.val < i.val := hu₁.2; have : u₂.val < i.val := hu₂.2; exact Fin.ext (by omega)
    · intro t ht; rw [Finset.mem_filter] at ht
      have ht1 : 1 ≤ t := (Finset.mem_Icc.mp (toeplitzJumpSet_subset_Icc G ht.1)).1
      refine ⟨⟨i.val - t, by omega⟩, ?_, by simp; omega⟩
      simp only [L, Finset.mem_filter, mem_neighborFinset, hadj_iff, ne_eq, Fin.ext_iff, Fin.lt_def]
      refine ⟨⟨by omega, ?_⟩, by omega⟩
      rw [show Int.natAbs ((i : ℤ) - ((i.val - t : ℕ) : ℤ)) = t by omega]; exact ht.1
  · refine Finset.card_bij (fun u _ ↦ u.val - i.val) ?_ ?_ ?_
    · intro u hu; simp only [R, Finset.mem_filter, mem_neighborFinset, hadj_iff] at hu
      obtain ⟨⟨_, hmem⟩, hgt⟩ := hu; have : i.val < u.val := hgt; rw [Finset.mem_filter]
      exact ⟨by rwa [show Int.natAbs ((i : ℤ) - (u : ℤ)) = u.val - i.val by omega] at hmem,
        by omega⟩
    · intro u₁ hu₁ u₂ hu₂ heq; simp only [R, Finset.mem_filter] at hu₁ hu₂
      have : i.val < u₁.val := hu₁.2; have : i.val < u₂.val := hu₂.2; exact Fin.ext (by omega)
    · intro t ht; rw [Finset.mem_filter] at ht
      have ht1 : 1 ≤ t := (Finset.mem_Icc.mp (toeplitzJumpSet_subset_Icc G ht.1)).1
      refine ⟨⟨i.val + t, by omega⟩, ?_, by simp⟩
      simp only [R, Finset.mem_filter, mem_neighborFinset, hadj_iff, ne_eq, Fin.ext_iff, Fin.lt_def]
      refine ⟨⟨by omega, ?_⟩, by omega⟩
      rw [show Int.natAbs ((i : ℤ) - ((i.val + t : ℕ) : ℤ)) = t by omega]; exact ht.1
/-- In any Toeplitz graph `G` on `Fin n` (`[DecidableRel G.Adj]`), `G.degree i` equals
`toeplitzJumpCount G (i.val + 1) + toeplitzJumpCount G (n - i.val)`. -/
theorem IsToeplitzGraph.degree_eq_toeplitzJumpCount_add {n : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] (hG : IsToeplitzGraph G) (i : Fin n) :
    G.degree i = toeplitzJumpCount G (i.val + 1) + toeplitzJumpCount G (n - i.val) := by
  rw [← ncard_neighborSet_eq_degree_aux, hG.ncard_neighborSet_eq_toeplitzJumpCount_add]
/-- Closed-form vertex degree formula for `toeplitzGraph n S`. -/
theorem degree_toeplitzGraph {n : ℕ} (S : Set ℕ) [DecidableRel (toeplitzGraph n S).Adj]
    (i : Fin n) :
    (toeplitzGraph n S).degree i = toeplitzJumpCount (toeplitzGraph n S) (i.val + 1) +
      toeplitzJumpCount (toeplitzGraph n S) (n - i.val) :=
  (isToeplitzGraph_toeplitzGraph n S).degree_eq_toeplitzJumpCount_add i
/-- Closed-form vertex degree formula for `toeplitzGraph n (Set.range t)`. -/
theorem degree_toeplitzGraph_range {n k : ℕ} (t : Fin k → ℕ)
    [DecidableRel (toeplitzGraph n (Set.range t)).Adj] (i : Fin n) :
    (toeplitzGraph n (Set.range t)).degree i =
      toeplitzJumpCount (toeplitzGraph n (Set.range t)) (i.val + 1) +
        toeplitzJumpCount (toeplitzGraph n (Set.range t)) (n - i.val) :=
  degree_toeplitzGraph (Set.range t) i
/-- In any Toeplitz graph `G` on `Fin n` (`0 < n`), `(G.neighborSet ⟨0, hn⟩).ncard` equals
`(toeplitzJumpSet G).card`. -/
theorem IsToeplitzGraph.ncard_neighborSet_zero_eq_card_toeplitzJumpSet {n : ℕ}
    {G : SimpleGraph (Fin n)} (hG : IsToeplitzGraph G) (hn : 0 < n) :
    (G.neighborSet ⟨0, hn⟩).ncard = (toeplitzJumpSet G).card := by
  simp [hG.ncard_neighborSet_eq_toeplitzJumpCount_add]
/-- In any Toeplitz graph `G` on `Fin n` (`[DecidableRel G.Adj]`, `0 < n`), `G.degree ⟨0, hn⟩`
equals `(toeplitzJumpSet G).card`. -/
theorem IsToeplitzGraph.degree_zero_eq_card_toeplitzJumpSet {n : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] (hG : IsToeplitzGraph G) (hn : 0 < n) :
    G.degree ⟨0, hn⟩ = (toeplitzJumpSet G).card := by
  simp [hG.degree_eq_toeplitzJumpCount_add]
/-- Reversal symmetry of neighborhood cardinalities:
`(G.neighborSet i.rev).ncard = (G.neighborSet i).ncard`. -/
theorem IsToeplitzGraph.ncard_neighborSet_rev {n : ℕ} {G : SimpleGraph (Fin n)}
    (hG : IsToeplitzGraph G) (i : Fin n) :
    (G.neighborSet i.rev).ncard = (G.neighborSet i).ncard := by
  rw [hG.ncard_neighborSet_eq_toeplitzJumpCount_add, hG.ncard_neighborSet_eq_toeplitzJumpCount_add,
    Fin.val_rev, show n - (i.val + 1) + 1 = n - i.val by omega,
    show n - (n - (i.val + 1)) = i.val + 1 by omega, add_comm]
/-- Reversal symmetry of vertex degrees in a Toeplitz graph: `G.degree i.rev = G.degree i`. -/
theorem IsToeplitzGraph.degree_rev {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hG : IsToeplitzGraph G) (i : Fin n) :
    G.degree i.rev = G.degree i := by
  rw [← ncard_neighborSet_eq_degree_aux, ← ncard_neighborSet_eq_degree_aux,
    hG.ncard_neighborSet_rev]
/-- For odd `n`, the middle vertex `⟨n / 2, _⟩` of a Toeplitz graph has even degree. -/
theorem IsToeplitzGraph.even_degree_mid {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hG : IsToeplitzGraph G) (hn : Odd n) :
    Even (G.degree ⟨n / 2, Nat.div_lt_self hn.pos (by decide)⟩) := by
  rw [hG.degree_eq_toeplitzJumpCount_add]; obtain ⟨m, rfl⟩ := hn
  rw [show (2 * m + 1) / 2 + 1 = m + 1 by omega, show 2 * m + 1 - (2 * m + 1) / 2 = m + 1 by omega]
  exact ⟨toeplitzJumpCount G (m + 1), rfl⟩

/-! ### 4. Consecutive-Vertex Degree Differences -/

private lemma degree_succ_sub_eq_int {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hG : IsToeplitzGraph G) {j : ℕ} (hj1 : 1 ≤ j) (hjn : j < n) :
    (G.degree ⟨j, hjn⟩ : ℤ) - (G.degree ⟨j - 1, by omega⟩ : ℤ) =
      (if j ∈ toeplitzJumpSet G then 1 else 0) -
        (if n - j ∈ toeplitzJumpSet G then 1 else 0) := by
  rw [hG.degree_eq_toeplitzJumpCount_add ⟨j, hjn⟩,
    hG.degree_eq_toeplitzJumpCount_add ⟨j - 1, by omega⟩]
  simp only [show j - 1 + 1 = j by omega, show n - (j - 1) = n - j + 1 by omega]
  have hstep (x : ℕ) : (toeplitzJumpCount G (x + 1) : ℤ) - (toeplitzJumpCount G x : ℤ) =
      if x ∈ toeplitzJumpSet G then 1 else 0 := by
    by_cases hx : x ∈ toeplitzJumpSet G
    · simp [hx, toeplitzJumpCount_succ_of_mem hx]
    · simp [hx, toeplitzJumpCount_succ_of_notMem hx]
  have := hstep j; have := hstep (n - j); omega

/-- Consecutive vertex degrees `G.degree ⟨j - 1, _⟩` and `G.degree ⟨j, hjn⟩` (`1 ≤ j < n`) in a
Toeplitz graph differ by at most `1`. -/
theorem IsToeplitzGraph.natAbs_degree_succ_sub_le_one {n : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] (hG : IsToeplitzGraph G) {j : ℕ} (hj1 : 1 ≤ j) (hjn : j < n) :
    Int.natAbs ((G.degree ⟨j, hjn⟩ : ℤ) - (G.degree ⟨j - 1, by omega⟩ : ℤ)) ≤ 1 := by
  rw [degree_succ_sub_eq_int hG hj1 hjn]; split_ifs <;> decide
/-- `G.degree ⟨j - 1, _⟩ = G.degree ⟨j, hjn⟩` (`1 ≤ j < n`) iff `j` and `n - j` have identical
membership in `toeplitzJumpSet G`. -/
theorem IsToeplitzGraph.degree_eq_degree_succ_iff_mem_iff {n : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] (hG : IsToeplitzGraph G) {j : ℕ} (hj1 : 1 ≤ j) (hjn : j < n) :
    G.degree ⟨j - 1, by omega⟩ = G.degree ⟨j, hjn⟩ ↔
      (j ∈ toeplitzJumpSet G ↔ n - j ∈ toeplitzJumpSet G) := by
  have h := degree_succ_sub_eq_int hG hj1 hjn; split_ifs at h with hj hnj hnj
  · exact ⟨fun _ ↦ ⟨fun _ ↦ hnj, fun _ ↦ hj⟩, fun _ ↦ by omega⟩
  · exact ⟨fun _ ↦ by omega, fun hiff ↦ absurd (hiff.mp hj) hnj⟩
  · exact ⟨fun _ ↦ by omega, fun hiff ↦ absurd (hiff.mpr hnj) hj⟩
  · exact ⟨fun _ ↦ ⟨fun h1 ↦ absurd h1 hj, fun h2 ↦ absurd h2 hnj⟩, fun _ ↦ by omega⟩
/-- `G.degree ⟨j - 1, _⟩ = G.degree ⟨j, hjn⟩` (`1 ≤ j < n`) iff `{j, n - j} ⊆ toeplitzJumpSet G`
or `{j, n - j} ⊆ Finset.Icc 1 (n - 1) \ toeplitzJumpSet G`. -/
theorem IsToeplitzGraph.degree_eq_degree_succ_iff {n : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] (hG : IsToeplitzGraph G) {j : ℕ} (hj1 : 1 ≤ j) (hjn : j < n) :
    G.degree ⟨j - 1, by omega⟩ = G.degree ⟨j, hjn⟩ ↔
      ({j, n - j} : Finset ℕ) ⊆ toeplitzJumpSet G ∨
        ({j, n - j} : Finset ℕ) ⊆ Finset.Icc 1 (n - 1) \ toeplitzJumpSet G := by
  rw [hG.degree_eq_degree_succ_iff_mem_iff hj1 hjn]
  have hjIcc : j ∈ Finset.Icc 1 (n - 1) := Finset.mem_Icc.mpr ⟨hj1, by omega⟩
  have hnjIcc : n - j ∈ Finset.Icc 1 (n - 1) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff, Finset.mem_sdiff, hjIcc,
    hnjIcc, true_and]; tauto
/-- `G.degree ⟨j - 1, _⟩ + 1 = G.degree ⟨j, hjn⟩` (`1 ≤ j < n`) iff `j ∈ toeplitzJumpSet G` and
`n - j ∉ toeplitzJumpSet G`. -/
theorem IsToeplitzGraph.degree_add_one_eq_degree_succ_iff {n : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] (hG : IsToeplitzGraph G) {j : ℕ} (hj1 : 1 ≤ j) (hjn : j < n) :
    G.degree ⟨j - 1, by omega⟩ + 1 = G.degree ⟨j, hjn⟩ ↔
      j ∈ toeplitzJumpSet G ∧ n - j ∉ toeplitzJumpSet G := by
  have h := degree_succ_sub_eq_int hG hj1 hjn; split_ifs at h with hj hnj hnj
  · exact ⟨fun _ ↦ by omega, fun ⟨_, h2⟩ ↦ absurd hnj h2⟩
  · exact ⟨fun _ ↦ ⟨hj, hnj⟩, fun _ ↦ by omega⟩
  · exact ⟨fun _ ↦ by omega, fun ⟨h1, _⟩ ↦ absurd h1 hj⟩
  · exact ⟨fun _ ↦ by omega, fun ⟨h1, _⟩ ↦ absurd h1 hj⟩
/-- Integer subtraction form: `(G.degree ⟨j - 1, _⟩ : ℤ) - 1 = (G.degree ⟨j, hjn⟩ : ℤ)`
(`1 ≤ j < n`) holds in a Toeplitz graph iff `n - j ∈ toeplitzJumpSet G` and
`j ∉ toeplitzJumpSet G`. -/
theorem IsToeplitzGraph.degree_sub_one_eq_degree_succ_iff {n : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] (hG : IsToeplitzGraph G) {j : ℕ} (hj1 : 1 ≤ j) (hjn : j < n) :
    (G.degree ⟨j - 1, by omega⟩ : ℤ) - 1 = (G.degree ⟨j, hjn⟩ : ℤ) ↔
      n - j ∈ toeplitzJumpSet G ∧ j ∉ toeplitzJumpSet G := by
  have h := degree_succ_sub_eq_int hG hj1 hjn; split_ifs at h with hj hnj hnj
  · exact ⟨fun _ ↦ by omega, fun ⟨_, h2⟩ ↦ absurd hj h2⟩
  · exact ⟨fun _ ↦ by omega, fun ⟨h1, _⟩ ↦ absurd h1 hnj⟩
  · exact ⟨fun _ ↦ ⟨hnj, hj⟩, fun _ ↦ by omega⟩
  · exact ⟨fun _ ↦ by omega, fun ⟨h1, _⟩ ↦ absurd h1 hnj⟩
/-- Addition form: `G.degree ⟨j - 1, _⟩ = G.degree ⟨j, hjn⟩ + 1` (`1 ≤ j < n`) holds in a Toeplitz
graph iff `n - j ∈ toeplitzJumpSet G` and `j ∉ toeplitzJumpSet G`. -/
theorem IsToeplitzGraph.degree_eq_degree_succ_add_one_iff {n : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] (hG : IsToeplitzGraph G) {j : ℕ} (hj1 : 1 ≤ j) (hjn : j < n) :
    G.degree ⟨j - 1, by omega⟩ = G.degree ⟨j, hjn⟩ + 1 ↔
      n - j ∈ toeplitzJumpSet G ∧ j ∉ toeplitzJumpSet G := by
  rw [← hG.degree_sub_one_eq_degree_succ_iff hj1 hjn]; omega

/-! ### 5. Homoon Ryu Counterexample and Infinite Family -/

private lemma degree_sub_le_val_sub {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hG : IsToeplitzGraph G) {a b : ℕ} (hab : a ≤ b) (hbn : b < n) :
    (G.degree ⟨b, hbn⟩ : ℤ) - (G.degree ⟨a, by omega⟩ : ℤ) ≤ (b : ℤ) - (a : ℤ) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction d with
  | zero => simp only [Nat.add_zero, add_zero, sub_self, le_refl]
  | succ d ih =>
    have hstep := hG.natAbs_degree_succ_sub_le_one (j := a + (d + 1)) (by omega) hbn
    have hih := ih (by omega) (by omega)
    rw [show (⟨a + (d + 1) - 1, by omega⟩ : Fin n) = ⟨a + d, by omega⟩ from
      Fin.ext (by dsimp only; omega)] at hstep
    push_cast at hih ⊢; omega

/-- For every `m : ℕ`, `fun i : Fin (4 * m - 1) ↦ 2 * m - (i.val + 1) / 2` is `Antitone`. -/
theorem antitone_ryu_family (m : ℕ) :
    Antitone (fun i : Fin (4 * m - 1) ↦ 2 * m - (i.val + 1) / 2) :=
  fun _ _ hij ↦ Nat.sub_le_sub_left (Nat.div_le_div_right (Nat.add_le_add_right hij 1)) (2 * m)
/-- For every `m ≥ 2`, the nonincreasing sequence `fun i ↦ 2 * m - (i.val + 1) / 2` on
`Fin (4 * m - 1)` is not the degree sequence of any Toeplitz graph. -/
theorem not_exists_isToeplitzGraph_degreeSeq_ryu_family {m : ℕ} (hm : 2 ≤ m) :
    ¬ ∃ G : SimpleGraph (Fin (4 * m - 1)),
      IsToeplitzGraph G ∧ degreeSeq G = fun i ↦ 2 * m - (i.val + 1) / 2 := by
  rintro ⟨G, hG, hdG⟩; classical
  obtain ⟨π, hπ⟩ := (degreeSeq_eq_iff_exists_perm (antitone_ryu_family m)).mp hdG
  let k₀ : Fin (4 * m - 1) := ⟨0, by omega⟩
  let uₘ : Fin (4 * m - 1) := π.symm k₀
  have hdeg_um : G.degree uₘ = 2 * m := by
    have h := (hπ uₘ).symm; rw [show π uₘ = k₀ from π.apply_symm_apply k₀] at h
    change G.degree uₘ = 2 * m - (0 + 1) / 2 at h; omega
  have hd_eq_max : ∀ k : Fin (4 * m - 1), 2 * m - (k.val + 1) / 2 = 2 * m → k = k₀ := fun k hk ↦ by
    ext; simp only [k₀]; have := k.isLt; omega
  have hum_val : uₘ.val = 2 * m - 1 := by
    have h1 : 2 * m - ((π uₘ.rev).val + 1) / 2 = 2 * m := by rw [hπ, hG.degree_rev, hdeg_um]
    have h := congrArg Fin.val (π.injective ((hd_eq_max _ h1).trans (π.apply_symm_apply k₀).symm))
    rw [Fin.val_rev] at h; have := uₘ.isLt; omega
  let k₁ : Fin (4 * m - 1) := ⟨4 * m - 2, by omega⟩
  let v : Fin (4 * m - 1) := π.symm k₁
  have hdeg_v : G.degree v = 1 := by
    have h := (hπ v).symm; rw [show π v = k₁ from π.apply_symm_apply k₁] at h
    change G.degree v = 2 * m - (4 * m - 2 + 1) / 2 at h; omega
  have hv_ne : v.val ≠ 2 * m - 1 := fun heq ↦ by
    have : v = uₘ := Fin.ext (heq.trans hum_val.symm); rw [this, hdeg_um] at hdeg_v; omega
  obtain ⟨w, hw_lt, hdeg_w⟩ : ∃ w : Fin (4 * m - 1), w.val < 2 * m - 1 ∧ G.degree w = 1 := by
    rcases lt_or_gt_of_ne hv_ne with hlt | hgt
    · exact ⟨v, hlt, hdeg_v⟩
    · exact ⟨v.rev, by rw [Fin.val_rev]; have := v.isLt; omega, (hG.degree_rev v).trans hdeg_v⟩
  have hmid : G.degree ⟨2 * m - 1, by omega⟩ = 2 * m := by
    rwa [show (⟨2 * m - 1, by omega⟩ : Fin (4 * m - 1)) = uₘ from Fin.ext hum_val.symm]
  have hbound := degree_sub_le_val_sub hG (a := w.val) (b := 2 * m - 1) (by omega) (by omega)
  rw [Fin.eta, hdeg_w, hmid] at hbound
  have hdeg0 : G.degree ⟨0, by omega⟩ = 1 := by
    rwa [show (⟨0, by omega⟩ : Fin (4 * m - 1)) = w from Fin.ext (by dsimp only; omega)]
  have hdeg1 : G.degree ⟨1, by omega⟩ = 2 := by
    have hb1 := degree_sub_le_val_sub hG (a := 0) (b := 1) (by omega) (by omega)
    have hb2 := degree_sub_le_val_sub hG (a := 1) (b := 2 * m - 1) (by omega) (by omega)
    rw [hdeg0] at hb1; rw [hmid] at hb2; omega
  have hdeg2 : G.degree ⟨2, by omega⟩ = 3 := by
    have hb1 := degree_sub_le_val_sub hG (a := 1) (b := 2) (by omega) (by omega)
    have hb2 := degree_sub_le_val_sub hG (a := 2) (b := 2 * m - 1) (by omega) (by omega)
    rw [hdeg1] at hb1; rw [hmid] at hb2; omega
  have h1mem : 1 ∈ toeplitzJumpSet G := ((hG.degree_add_one_eq_degree_succ_iff (j := 1) le_rfl
    (by omega)).mp (by simp [hdeg0, hdeg1])).1
  have h2mem : 2 ∈ toeplitzJumpSet G := ((hG.degree_add_one_eq_degree_succ_iff (j := 2) (by decide)
    (by omega)).mp (by simp [hdeg1, hdeg2])).1
  have hcard_ge : 2 ≤ (toeplitzJumpSet G).card := (Finset.card_pair (by decide : 1 ≠ 2)) ▸
    Finset.card_le_card (Finset.insert_subset h1mem (Finset.singleton_subset_iff.mpr h2mem))
  have hcard_eq := hG.degree_zero_eq_card_toeplitzJumpSet (by omega); omega
private lemma ryu_seven_eq : (![4, 3, 3, 2, 2, 1, 1] : Fin 7 → ℕ) =
    fun i ↦ 2 * 2 - (i.val + 1) / 2 := by ext i; fin_cases i <;> rfl
/-- Homoon Ryu's sequence `![4, 3, 3, 2, 2, 1, 1] : Fin 7 → ℕ` is `Antitone`. -/
theorem antitone_four_three_two_one : Antitone (![4, 3, 3, 2, 2, 1, 1] : Fin 7 → ℕ) :=
  ryu_seven_eq ▸ antitone_ryu_family 2
/-- Homoon Ryu's counterexample: `![4, 3, 3, 2, 2, 1, 1] : Fin 7 → ℕ` is not the degree sequence of
any Toeplitz graph on `Fin 7`. -/
theorem not_exists_isToeplitzGraph_degreeSeq_four_three_two_one :
    ¬ ∃ G : SimpleGraph (Fin 7), IsToeplitzGraph G ∧ degreeSeq G = ![4, 3, 3, 2, 2, 1, 1] :=
  ryu_seven_eq ▸ not_exists_isToeplitzGraph_degreeSeq_ryu_family (m := 2) le_rfl

/-! ### 6. Characterization of Degree Sequences of Toeplitz Graphs -/

private lemma fin_sum_telescoping_int (f : ℕ → ℤ) :
    ∀ m : ℕ, ∑ i : Fin m, (f (i.val + 1) - f i.val) = f m - f 0
  | 0 => by simp
  | m + 1 => by
    rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]
    rw [fin_sum_telescoping_int f m]; ring
private lemma even_sum_int {α : Type*} (s : Finset α) (g : α → ℤ)
    (h : ∀ x ∈ s, Even (g x)) : Even (∑ x ∈ s, g x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun x hx ↦ h x (Finset.mem_insert_of_mem hx))
private lemma exists_perm_of_isToeplitzGraph_degreeSeq {n : ℕ} (hn : 1 ≤ n) {d : Fin n → ℕ}
    (hd : Antitone d) {G : SimpleGraph (Fin n)} (hG : IsToeplitzGraph G) (hdG : degreeSeq G = d) :
    ∃ π : Equiv.Perm (Fin n),
      let s := (Finset.univ.filter (fun i : Fin ((n - 1) / 2) ↦
        d (π ⟨i.val + 1, by omega⟩) ≠ d (π ⟨i.val, by omega⟩))).card
      (∀ i : Fin (n - 1),
        Int.natAbs ((d (π ⟨i.val + 1, by omega⟩) : ℤ) - (d (π ⟨i.val, by omega⟩) : ℤ)) ≤ 1) ∧
      (∀ i : Fin n, d (π i) = d (π i.rev)) ∧
      (s ≤ d (π ⟨0, hn⟩) ∧ d (π ⟨0, hn⟩) ≤ n - 1 - s) ∧
      (Odd n → (Even (d (π ⟨0, hn⟩)) ↔ Even s)) := by
  classical
  obtain ⟨π, hπ⟩ := (degreeSeq_eq_iff_exists_perm hd).mp hdG
  refine ⟨π, ?_⟩; dsimp only
  let Sdiff : Finset (Fin ((n - 1) / 2)) := Finset.univ.filter (fun i : Fin ((n - 1) / 2) ↦
    d (π ⟨i.val + 1, by omega⟩) ≠ d (π ⟨i.val, by omega⟩))
  have ha : ∀ i : Fin (n - 1),
      Int.natAbs ((d (π ⟨i.val + 1, by omega⟩) : ℤ) - (d (π ⟨i.val, by omega⟩) : ℤ)) ≤ 1 :=
    fun i ↦ by rw [hπ, hπ]; simpa using
      hG.natAbs_degree_succ_sub_le_one (j := i.val + 1) (by omega) (by omega)
  have hb : ∀ i : Fin n, d (π i) = d (π i.rev) := fun i ↦ by rw [hπ, hπ, hG.degree_rev]
  have hk0 : d (π ⟨0, hn⟩) = (toeplitzJumpSet G).card :=
    (hπ ⟨0, hn⟩).trans (hG.degree_zero_eq_card_toeplitzJumpSet hn)
  have hc : Sdiff.card ≤ d (π ⟨0, hn⟩) ∧ d (π ⟨0, hn⟩) ≤ n - 1 - Sdiff.card := by
    let φ₁ : Fin ((n - 1) / 2) → ℕ := fun i ↦
      if i.val + 1 ∈ toeplitzJumpSet G then i.val + 1 else n - (i.val + 1)
    let φ₂ : Fin ((n - 1) / 2) → ℕ := fun i ↦
      if i.val + 1 ∈ toeplitzJumpSet G then n - (i.val + 1) else i.val + 1
    have hinj₁ : Function.Injective φ₁ := fun i₁ i₂ heq ↦ by
      dsimp [φ₁] at heq; have := i₁.isLt; have := i₂.isLt
      split_ifs at heq <;> exact Fin.ext (by omega)
    have hinj₂ : Function.Injective φ₂ := fun i₁ i₂ heq ↦ by
      dsimp [φ₂] at heq; have := i₁.isLt; have := i₂.isLt
      split_ifs at heq <;> exact Fin.ext (by omega)
    have hmem_xor : ∀ i ∈ Sdiff,
        ¬ (i.val + 1 ∈ toeplitzJumpSet G ↔ n - (i.val + 1) ∈ toeplitzJumpSet G) := fun i hi ↦ by
      have hne := (Finset.mem_filter.mp hi).2; rw [hπ, hπ] at hne
      exact fun hiff ↦ hne ((hG.degree_eq_degree_succ_iff_mem_iff
        (j := i.val + 1) (by omega) (by omega)).mpr hiff).symm
    have hsub₁ : Sdiff.image φ₁ ⊆ toeplitzJumpSet G := fun x hx ↦ by
      rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
      have := hmem_xor i hi; dsimp [φ₁]; split_ifs with hmem <;> tauto
    have hsub₂ : Sdiff.image φ₂ ⊆ Finset.Icc 1 (n - 1) \ toeplitzJumpSet G := fun x hx ↦ by
      rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
      have := hmem_xor i hi; have := i.isLt; rw [Finset.mem_sdiff, Finset.mem_Icc]
      dsimp [φ₂]; split_ifs with hmem <;> refine ⟨⟨by omega, by omega⟩, ?_⟩ <;> tauto
    have hs1 : Sdiff.card ≤ (toeplitzJumpSet G).card :=
      (Finset.card_image_of_injective Sdiff hinj₁) ▸ Finset.card_le_card hsub₁
    have hs2 : Sdiff.card ≤ (Finset.Icc 1 (n - 1) \ toeplitzJumpSet G).card :=
      (Finset.card_image_of_injective Sdiff hinj₂) ▸ Finset.card_le_card hsub₂
    have hB_le : (toeplitzJumpSet G).card ≤ n - 1 := by
      simpa using Finset.card_le_card (toeplitzJumpSet_subset_Icc G)
    rw [Finset.card_sdiff_of_subset (toeplitzJumpSet_subset_Icc G), Nat.card_Icc] at hs2
    have hs_le : Sdiff.card ≤ (n - 1) / 2 := (Finset.card_filter_le _ _).trans (by simp)
    rw [hk0]; exact ⟨hs1, by omega⟩
  have hd_par : Odd n → (Even (d (π ⟨0, hn⟩)) ↔ Even Sdiff.card) := fun hn_odd ↦ by
    have hmid_eq : n / 2 = (n - 1) / 2 := by obtain ⟨r, rfl⟩ := hn_odd; omega
    have heven_mid : Even (d (π ⟨(n - 1) / 2, by omega⟩)) := by
      rw [hπ]; convert hG.even_degree_mid hn_odd using 2; exact Fin.ext hmid_eq.symm
    let f : ℕ → ℤ := fun u ↦ if hu : u < n then (d (π ⟨u, hu⟩) : ℤ) else 0
    have hterm_even : ∀ i ∈ (Finset.univ : Finset (Fin ((n - 1) / 2))),
        Even ((f (i.val + 1) - f i.val) - if i ∈ Sdiff then (1 : ℤ) else 0) := fun i _ ↦ by
      have hi_lt := i.isLt
      have hi1 : i.val + 1 < n := by omega
      have hi0 : i.val < n := by omega
      simp only [f, hi1, hi0, ↓reduceDIte]
      have habs := ha ⟨i.val, by omega⟩; dsimp only at habs
      by_cases hmem : i ∈ Sdiff
      · have hne := (Finset.mem_filter.mp hmem).2; simp only [hmem, ↓reduceIte]
        rcases (show (d (π ⟨i.val + 1, hi1⟩) : ℤ) - (d (π ⟨i.val, hi0⟩) : ℤ) = 1 ∨
            (d (π ⟨i.val + 1, hi1⟩) : ℤ) - (d (π ⟨i.val, hi0⟩) : ℤ) = -1 by omega) with h1 | hm1
        · rw [h1]; exact ⟨0, by ring⟩
        · rw [hm1]; exact ⟨-1, by ring⟩
      · have heq : d (π ⟨i.val + 1, hi1⟩) = d (π ⟨i.val, hi0⟩) := by
          by_contra hne; exact hmem (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
        simp [hmem, heq]
    have hsum_even := even_sum_int Finset.univ _ hterm_even
    rw [Finset.sum_sub_distrib, fin_sum_telescoping_int f ((n - 1) / 2)] at hsum_even
    have hcard_sum : (∑ i : Fin ((n - 1) / 2), if i ∈ Sdiff then (1 : ℤ) else 0) =
        (Sdiff.card : ℤ) := by simp
    have hmid_lt : (n - 1) / 2 < n := by omega
    have hf_m : f ((n - 1) / 2) = (d (π ⟨(n - 1) / 2, hmid_lt⟩) : ℤ) := by simp [f, hmid_lt]
    have hf_0 : f 0 = (d (π ⟨0, hn⟩) : ℤ) := by
      dsimp only [f]; split_ifs with h0; exacts [rfl, absurd hn h0]
    rw [hcard_sum, hf_m, hf_0] at hsum_even
    obtain ⟨q₁, hq₁⟩ := heven_mid; obtain ⟨q₂, hq₂⟩ := hsum_even
    rw [← Int.even_natCast, ← Int.even_natCast]
    exact ⟨fun ⟨r, hr⟩ ↦ ⟨q₁ - r - q₂, by omega⟩, fun ⟨r, hr⟩ ↦ ⟨q₁ - r - q₂, by omega⟩⟩
  exact ⟨ha, hb, hc, hd_par⟩
private lemma exists_jumpFinset_of_seq_cond {n s : ℕ} (hn : 1 ≤ n) (g : ℕ → ℕ)
    (hs_eq : s = (Finset.univ.filter (fun i : Fin ((n - 1) / 2) ↦ g (i.val + 1) ≠ g i.val)).card)
    (ha : ∀ j, 1 ≤ j → j ≤ (n - 1) / 2 →
      g (j - 1) + 1 = g j ∨ g (j - 1) = g j + 1 ∨ g (j - 1) = g j)
    (hc : s ≤ g 0 ∧ g 0 ≤ n - 1 - s) (hd_par : Odd n → (Even (g 0) ↔ Even s)) :
    ∃ B : Finset ℕ, B ⊆ Finset.Icc 1 (n - 1) ∧ B.card = g 0 ∧
      (∀ j, 1 ≤ j → j ≤ (n - 1) / 2 → g (j - 1) + 1 = g j → j ∈ B ∧ n - j ∉ B) ∧
      (∀ j, 1 ≤ j → j ≤ (n - 1) / 2 → g (j - 1) = g j + 1 → n - j ∈ B ∧ j ∉ B) ∧
      (∀ j, 1 ≤ j → j ≤ (n - 1) / 2 → g (j - 1) = g j → (j ∈ B ↔ n - j ∈ B)) := by
  classical
  let m : ℕ := (n - 1) / 2
  let B₁ : Finset ℕ := (Finset.Icc 1 m).filter (fun j ↦ g (j - 1) + 1 = g j)
  let B₂ : Finset ℕ := (Finset.Icc 1 m).filter (fun j ↦ g (j - 1) = g j + 1)
  let B₃ : Finset ℕ := (Finset.Icc 1 m).filter (fun j ↦ g (j - 1) = g j)
  have htri : ∀ j ∈ Finset.Icc 1 m,
      g (j - 1) + 1 = g j ∨ g (j - 1) = g j + 1 ∨ g (j - 1) = g j :=
    fun j hj ↦ ha j (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2
  have hdisj12 : Disjoint B₁ B₂ := Finset.disjoint_left.mpr fun j hj1 hj2 ↦ by
    simp only [B₁, B₂, Finset.mem_filter] at hj1 hj2; omega
  have hdisj12_3 : Disjoint (B₁ ∪ B₂) B₃ := Finset.disjoint_left.mpr fun j hj12 hj3 ↦ by
    simp only [B₁, B₂, B₃, Finset.mem_union, Finset.mem_filter] at hj12 hj3; omega
  have hunion123 : B₁ ∪ B₂ ∪ B₃ = Finset.Icc 1 m := by
    ext j; simp only [B₁, B₂, B₃, Finset.mem_union, Finset.mem_filter]
    refine ⟨fun h ↦ by rcases h with (⟨hj, _⟩ | ⟨hj, _⟩) | ⟨hj, _⟩ <;> exact hj, fun hj ↦ ?_⟩
    rcases htri j hj with h1 | h2 | h3
    exacts [Or.inl (Or.inl ⟨hj, h1⟩), Or.inl (Or.inr ⟨hj, h2⟩), Or.inr ⟨hj, h3⟩]
  have hcard12 : (B₁ ∪ B₂).card = s := by
    rw [hs_eq]; symm; refine Finset.card_bij (fun (i : Fin m) _ ↦ i.val + 1) ?_ ?_ ?_
    · intro i hi; have hne := (Finset.mem_filter.mp hi).2
      have hjIcc : i.val + 1 ∈ Finset.Icc 1 m := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      rcases htri (i.val + 1) hjIcc with h1 | h2 | h3
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hjIcc, h1⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hjIcc, h2⟩)
      · rw [Nat.add_sub_cancel] at h3; exact absurd h3.symm hne
    · intro _ _ _ _ heq; exact Fin.ext (by omega)
    · intro j hj
      have hjIcc : j ∈ Finset.Icc 1 m := (Finset.mem_union.mp hj).elim
        (fun h ↦ (Finset.mem_filter.mp h).1) (fun h ↦ (Finset.mem_filter.mp h).1)
      obtain ⟨hj1, hjm⟩ := Finset.mem_Icc.mp hjIcc
      refine ⟨⟨j - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
        by dsimp only; omega⟩
      dsimp only; rw [show j - 1 + 1 = j by omega]
      rcases Finset.mem_union.mp hj with h1 | h2
      · have := (Finset.mem_filter.mp h1).2; omega
      · have := (Finset.mem_filter.mp h2).2; omega
  have hcard1_add_2 : B₁.card + B₂.card = s := by
    rw [← Finset.card_union_of_disjoint hdisj12, hcard12]
  have hcard3 : B₃.card = m - s := by
    have hc123 : (B₁ ∪ B₂ ∪ B₃).card = m := by simp [hunion123]
    rw [Finset.card_union_of_disjoint hdisj12_3, hcard12] at hc123; omega
  obtain ⟨B₃star, hB₃star_sub, hB₃star_card⟩ :=
    Finset.exists_subset_card_eq (show (g 0 - s) / 2 ≤ B₃.card by rw [hcard3]; omega)
  let B₀ : Finset ℕ := (B₁ ∪ B₃star) ∪ (B₂.image (n - ·) ∪ B₃star.image (n - ·))
  have hsub_le_m : ∀ x ∈ B₁ ∪ B₃star, 1 ≤ x ∧ x ≤ m := fun x hx ↦ Finset.mem_Icc.mp
    ((Finset.mem_union.mp hx).elim (fun h ↦ (Finset.mem_filter.mp h).1)
      (fun h ↦ (Finset.mem_filter.mp (hB₃star_sub h)).1))
  have hsub_gt_m : ∀ x ∈ B₂.image (n - ·) ∪ B₃star.image (n - ·), n - m ≤ x ∧ x ≤ n - 1 := by
    intro x hx; rcases Finset.mem_union.mp hx with h2 | h3
    · rcases Finset.mem_image.mp h2 with ⟨j, hj, rfl⟩
      have := Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1; exact ⟨by omega, by omega⟩
    · rcases Finset.mem_image.mp h3 with ⟨j, hj, rfl⟩
      have := Finset.mem_Icc.mp (Finset.mem_filter.mp (hB₃star_sub hj)).1
      exact ⟨by omega, by omega⟩
  have hdisj_halves : Disjoint (B₁ ∪ B₃star) (B₂.image (n - ·) ∪ B₃star.image (n - ·)) :=
    Finset.disjoint_left.mpr fun x hxL hxR ↦ by
      have := hsub_le_m x hxL; have := hsub_gt_m x hxR; omega
  have hdisj_B1_3s : Disjoint B₁ B₃star :=
    (hdisj12_3.mono_left Finset.subset_union_left).mono_right hB₃star_sub
  have hdisj_B2_3s : Disjoint (B₂.image (n - ·)) (B₃star.image (n - ·)) :=
    Finset.disjoint_left.mpr fun x hx2 hx3 ↦ by
      rcases Finset.mem_image.mp hx2 with ⟨j₂, hj₂, rfl⟩
      rcases Finset.mem_image.mp hx3 with ⟨j₃, hj₃, heq⟩
      have := Finset.mem_Icc.mp (Finset.mem_filter.mp hj₂).1
      have := Finset.mem_Icc.mp (Finset.mem_filter.mp (hB₃star_sub hj₃)).1
      exact Finset.disjoint_left.mp
        ((hdisj12_3.mono_left Finset.subset_union_right).mono_right hB₃star_sub) hj₂
        ((show j₂ = j₃ by omega) ▸ hj₃)
  have hinj_on_Icc : Set.InjOn (n - ·) (Finset.Icc 1 m : Set ℕ) := fun j₁ hj₁ j₂ hj₂ heq ↦ by
    dsimp only at heq; have := Finset.mem_Icc.mp hj₁; have := Finset.mem_Icc.mp hj₂; omega
  have hcard_B2_img : (B₂.image (n - ·)).card = B₂.card :=
    Finset.card_image_of_injOn (hinj_on_Icc.mono fun j hj ↦ (Finset.mem_filter.mp hj).1)
  have hcard_B3s_img : (B₃star.image (n - ·)).card = B₃star.card :=
    Finset.card_image_of_injOn (hinj_on_Icc.mono fun j hj ↦
      (Finset.mem_filter.mp (hB₃star_sub hj)).1)
  have hcard_B₀ : B₀.card = s + 2 * ((g 0 - s) / 2) := by
    have hc0 : B₀.card = (B₁.card + B₃star.card) +
        ((B₂.image (n - ·)).card + (B₃star.image (n - ·)).card) := by
      dsimp only [B₀]; rw [Finset.card_union_of_disjoint hdisj_halves,
        Finset.card_union_of_disjoint hdisj_B1_3s, Finset.card_union_of_disjoint hdisj_B2_3s]
    rw [hc0, hcard_B2_img, hcard_B3s_img, hB₃star_card]; omega
  have hB₀_sub : B₀ ⊆ Finset.Icc 1 (n - 1) := fun x hx ↦ Finset.mem_Icc.mpr <|
    (Finset.mem_union.mp hx).elim (fun h ↦ by have := hsub_le_m x h; omega)
      (fun h ↦ by have := hsub_gt_m x h; omega)
  have hnot_even_imp :
      ¬ Even (g 0 - s) → Even n ∧ n / 2 ∉ B₀ ∧ n / 2 ∈ Finset.Icc 1 (n - 1) := fun hneven ↦ by
    have hnot_odd : ¬ Odd n := fun hodd ↦ hneven <| by
      have hpar := hd_par hodd
      by_cases hes : Even s
      · obtain ⟨q₁, hq₁⟩ := hpar.mpr hes; obtain ⟨q₂, hq₂⟩ := hes; exact ⟨q₁ - q₂, by omega⟩
      · obtain ⟨q₁, hq₁⟩ := Nat.not_even_iff_odd.mp (fun hk ↦ hes (hpar.mp hk))
        obtain ⟨q₂, hq₂⟩ := Nat.not_even_iff_odd.mp hes; exact ⟨q₁ - q₂, by omega⟩
    obtain ⟨r, hr⟩ := Nat.not_odd_iff_even.mp hnot_odd
    refine ⟨⟨r, hr⟩, fun hmem ↦ ?_, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
    rcases Finset.mem_union.mp hmem with hxL | hxR
    · have := hsub_le_m (n / 2) hxL; omega
    · have := hsub_gt_m (n / 2) hxR; omega
  let B : Finset ℕ := if Even (g 0 - s) then B₀ else insert (n / 2) B₀
  have hB_sub : B ⊆ Finset.Icc 1 (n - 1) := by
    dsimp only [B]; split_ifs with hev
    · exact hB₀_sub
    · exact Finset.insert_subset (hnot_even_imp hev).2.2 hB₀_sub
  have hB_card : B.card = g 0 := by
    dsimp only [B]; split_ifs with hev
    · obtain ⟨q, hq⟩ := hev; rw [hcard_B₀]; omega
    · rw [Finset.card_insert_of_notMem (hnot_even_imp hev).2.1, hcard_B₀]
      obtain ⟨q, hq⟩ := Nat.not_even_iff_odd.mp hev; omega
  have hmem_j : ∀ j ∈ Finset.Icc 1 m, j ∈ B ↔ j ∈ B₁ ∨ j ∈ B₃star := fun j hj ↦ by
    obtain ⟨hj1, hjm⟩ := Finset.mem_Icc.mp hj
    have hj_B₀ : j ∈ B₀ ↔ j ∈ B₁ ∨ j ∈ B₃star := by
      dsimp only [B₀]; rw [Finset.mem_union, Finset.mem_union]
      exact ⟨fun h ↦ h.elim id fun hR ↦ by have := hsub_gt_m j hR; omega, Or.inl⟩
    dsimp only [B]; split_ifs with hev
    · exact hj_B₀
    · obtain ⟨⟨r, hr⟩, _, _⟩ := hnot_even_imp hev
      rw [Finset.mem_insert, or_iff_right (by omega : j ≠ n / 2), hj_B₀]
  have hmem_nj : ∀ j ∈ Finset.Icc 1 m, n - j ∈ B ↔ j ∈ B₂ ∨ j ∈ B₃star := fun j hj ↦ by
    obtain ⟨hj1, hjm⟩ := Finset.mem_Icc.mp hj
    have hnj_B₀ : n - j ∈ B₀ ↔ j ∈ B₂ ∨ j ∈ B₃star := by
      refine ⟨fun hB₀ ↦ ?_, fun h ↦ ?_⟩
      · rcases Finset.mem_union.mp hB₀ with hL | hR
        · have := hsub_le_m (n - j) hL; omega
        · rcases Finset.mem_union.mp hR with h2 | h3
          · rcases Finset.mem_image.mp h2 with ⟨j', hj', heq⟩
            have := Finset.mem_Icc.mp (Finset.mem_filter.mp hj').1
            exact Or.inl ((show j = j' by omega) ▸ hj')
          · rcases Finset.mem_image.mp h3 with ⟨j', hj', heq⟩
            have := Finset.mem_Icc.mp (Finset.mem_filter.mp (hB₃star_sub hj')).1
            exact Or.inr ((show j = j' by omega) ▸ hj')
      · exact h.elim (fun h2 ↦ Finset.mem_union_right _
            (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨j, h2, rfl⟩)))
          (fun h3 ↦ Finset.mem_union_right _
            (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, h3, rfl⟩)))
    dsimp only [B]; split_ifs with hev
    · exact hnj_B₀
    · obtain ⟨⟨r, hr⟩, _, _⟩ := hnot_even_imp hev
      rw [Finset.mem_insert, or_iff_right (by omega : n - j ≠ n / 2), hnj_B₀]
  refine ⟨B, hB_sub, hB_card, fun j hj1 hjm hstep ↦ ?_, fun j hj1 hjm hstep ↦ ?_,
    fun j hj1 hjm hstep ↦ ?_⟩
  · have hjIcc : j ∈ Finset.Icc 1 m := Finset.mem_Icc.mpr ⟨hj1, hjm⟩
    have hjB1 : j ∈ B₁ := Finset.mem_filter.mpr ⟨hjIcc, hstep⟩
    exact ⟨(hmem_j j hjIcc).mpr (Or.inl hjB1), fun hnj ↦ ((hmem_nj j hjIcc).mp hnj).elim
      (Finset.disjoint_left.mp hdisj12 hjB1) (Finset.disjoint_left.mp hdisj_B1_3s hjB1)⟩
  · have hjIcc : j ∈ Finset.Icc 1 m := Finset.mem_Icc.mpr ⟨hj1, hjm⟩
    have hjB2 : j ∈ B₂ := Finset.mem_filter.mpr ⟨hjIcc, hstep⟩
    exact ⟨(hmem_nj j hjIcc).mpr (Or.inl hjB2), fun hj ↦ ((hmem_j j hjIcc).mp hj).elim
      (Finset.disjoint_right.mp hdisj12 hjB2) fun h3s ↦ Finset.disjoint_left.mp
        ((hdisj12_3.mono_left Finset.subset_union_right).mono_right hB₃star_sub) hjB2 h3s⟩
  · have hjIcc : j ∈ Finset.Icc 1 m := Finset.mem_Icc.mpr ⟨hj1, hjm⟩
    have hjB3 : j ∈ B₃ := Finset.mem_filter.mpr ⟨hjIcc, hstep⟩
    have : j ∉ B₁ := fun h1 ↦ Finset.disjoint_right.mp hdisj12_3 hjB3 (Finset.mem_union_left _ h1)
    have : j ∉ B₂ := fun h2 ↦ Finset.disjoint_right.mp hdisj12_3 hjB3 (Finset.mem_union_right _ h2)
    rw [hmem_j j hjIcc, hmem_nj j hjIcc]; tauto
/-- Necessary and sufficient condition for a monotone nonincreasing sequence `d : Fin n → ℕ`
(`1 ≤ n`) to be the degree sequence of a Toeplitz graph on `Fin n`. -/
theorem exists_isToeplitzGraph_degreeSeq_eq_iff {n : ℕ} (hn : 1 ≤ n) {d : Fin n → ℕ}
    (hd : Antitone d) :
    (∃ G : SimpleGraph (Fin n), IsToeplitzGraph G ∧ degreeSeq G = d) ↔
      ∃ π : Equiv.Perm (Fin n),
        let s := (Finset.univ.filter (fun i : Fin ((n - 1) / 2) ↦
          d (π ⟨i.val + 1, by omega⟩) ≠ d (π ⟨i.val, by omega⟩))).card
        (∀ i : Fin (n - 1),
          Int.natAbs ((d (π ⟨i.val + 1, by omega⟩) : ℤ) - (d (π ⟨i.val, by omega⟩) : ℤ)) ≤ 1) ∧
        (∀ i : Fin n, d (π i) = d (π i.rev)) ∧
        (s ≤ d (π ⟨0, hn⟩) ∧ d (π ⟨0, hn⟩) ≤ n - 1 - s) ∧
        (Odd n → (Even (d (π ⟨0, hn⟩)) ↔ Even s)) := by
  refine ⟨fun ⟨G, hG, hdG⟩ ↦ exists_perm_of_isToeplitzGraph_degreeSeq hn hd hG hdG, ?_⟩
  rintro ⟨π, ha, hb, hc, hd_par⟩; classical
  let g : ℕ → ℕ := fun u ↦ if hu : u < n then d (π ⟨u, hu⟩) else 0
  have hg_eq : ∀ (u : ℕ) (hu : u < n), g u = d (π ⟨u, hu⟩) := fun u hu ↦ by simp [g, hu]
  have hs_eq : (Finset.univ.filter (fun i : Fin ((n - 1) / 2) ↦
      d (π ⟨i.val + 1, by omega⟩) ≠ d (π ⟨i.val, by omega⟩))).card =
      (Finset.univ.filter (fun i : Fin ((n - 1) / 2) ↦ g (i.val + 1) ≠ g i.val)).card := by
    congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hg_eq (i.val + 1) (by omega), hg_eq i.val (by omega)]
  have ha_g : ∀ j, 1 ≤ j → j ≤ (n - 1) / 2 →
      g (j - 1) + 1 = g j ∨ g (j - 1) = g j + 1 ∨ g (j - 1) = g j := fun j hj1 hjm ↦ by
    have habs := ha ⟨j - 1, by omega⟩; simp only [show j - 1 + 1 = j by omega] at habs
    rw [hg_eq (j - 1) (by omega), hg_eq j (by omega)]; omega
  rw [← hg_eq 0 hn] at hc hd_par
  obtain ⟨B, hB_sub, hB_card, hstep1, hstep2, hstep3⟩ :=
    exists_jumpFinset_of_seq_cond hn g hs_eq ha_g hc hd_par
  let G : SimpleGraph (Fin n) := toeplitzGraph n (B : Set ℕ)
  have hG : IsToeplitzGraph G := isToeplitzGraph_toeplitzGraph n (B : Set ℕ)
  have hBG : toeplitzJumpSet G = B := toeplitzJumpSet_toeplitzGraph hB_sub
  have hdeg_le : ∀ u : ℕ, (hu : u ≤ (n - 1) / 2) → G.degree ⟨u, by omega⟩ = g u := by
    intro u; induction u with
    | zero => intro _; rw [hG.degree_zero_eq_card_toeplitzJumpSet hn, hBG, hB_card]
    | succ u ih =>
      intro hum; have hprev := ih (by omega)
      rcases ha_g (u + 1) (by omega) hum with h1 | h2 | h3
      · have hdeg := (hG.degree_add_one_eq_degree_succ_iff (j := u + 1) (by omega)
          (by omega)).mpr (hBG ▸ hstep1 (u + 1) (by omega) hum h1)
        rw [show (⟨u + 1 - 1, by omega⟩ : Fin n) = ⟨u, by omega⟩ from rfl, hprev] at hdeg
        simp only [Nat.add_sub_cancel] at h1; omega
      · have hdeg := (hG.degree_eq_degree_succ_add_one_iff (j := u + 1) (by omega)
          (by omega)).mpr (hBG ▸ hstep2 (u + 1) (by omega) hum h2)
        rw [show (⟨u + 1 - 1, by omega⟩ : Fin n) = ⟨u, by omega⟩ from rfl, hprev] at hdeg
        simp only [Nat.add_sub_cancel] at h2; omega
      · have hdeg := (hG.degree_eq_degree_succ_iff_mem_iff (j := u + 1) (by omega)
          (by omega)).mpr (hBG ▸ hstep3 (u + 1) (by omega) hum h3)
        rw [show (⟨u + 1 - 1, by omega⟩ : Fin n) = ⟨u, by omega⟩ from rfl, hprev] at hdeg
        simp only [Nat.add_sub_cancel] at h3; exact hdeg.symm.trans h3
  refine ⟨G, hG, (degreeSeq_eq_iff_exists_perm hd).mpr ⟨π, fun v ↦ ?_⟩⟩
  by_cases hvm : v.val ≤ (n - 1) / 2
  · rw [← hg_eq v.val v.isLt, ← hdeg_le v.val hvm]
  · have hrev_le : v.rev.val ≤ (n - 1) / 2 := by rw [Fin.val_rev]; have := v.isLt; omega
    rw [hb v, ← hg_eq v.rev.val v.rev.isLt, ← hdeg_le v.rev.val hrev_le, hG.degree_rev v]

/-! ### 7. Regularity and Circulant Characterization of Toeplitz Graphs -/

private lemma adjMatrix_eq_circulant_of_jump_symm {n : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] (hG : IsToeplitzGraph G)
    (hsym : ∀ j, 1 ≤ j → j < n → (j ∈ toeplitzJumpSet G ↔ n - j ∈ toeplitzJumpSet G)) :
    ∃ c : Fin n → ℕ, G.adjMatrix ℕ = Matrix.circulant c := by
  cases n with
  | zero => exact ⟨Fin.elim0, by ext i; exact Fin.elim0 i⟩
  | succ m =>
    classical
    refine ⟨fun x ↦ if x.val ∈ toeplitzJumpSet G then 1 else 0, ?_⟩
    ext i j; simp only [adjMatrix_apply, Matrix.circulant_apply]
    have hadj_iff : G.Adj i j ↔ i ≠ j ∧ Int.natAbs ((i : ℤ) - (j : ℤ)) ∈ toeplitzJumpSet G := by
      conv_lhs => rw [hG.eq_toeplitzGraph]
      rw [toeplitzGraph_adj, Finset.mem_coe]
    let d : Fin (m + 1) := i - j
    have hd_add : (d.val + j.val) % (m + 1) = i.val := by
      have h : d + j = i := sub_add_cancel i j; simpa [Fin.val_add] using congrArg Fin.val h
    rcases lt_trichotomy i j with hij | rfl | hji
    · have hlt : i.val < j.val := hij
      have hd_val : d.val = m + 1 - (j.val - i.val) := by
        have := d.isLt; have := j.isLt
        by_cases hsum : d.val + j.val < m + 1
        · rw [Nat.mod_eq_of_lt hsum] at hd_add; omega
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hd_add; omega
      have habs : Int.natAbs ((i : ℤ) - (j : ℤ)) = j.val - i.val := by omega
      have hmem : d.val ∈ toeplitzJumpSet G ↔ j.val - i.val ∈ toeplitzJumpSet G :=
        hd_val ▸ (hsym (j.val - i.val) (by omega) (by omega)).symm
      exact if_congr (by rw [hadj_iff, and_iff_right hij.ne, habs, hmem]) rfl rfl
    · have h0 : (0 : ℕ) ∉ toeplitzJumpSet G := fun h0 ↦ by
        have := Finset.mem_Icc.mp (toeplitzJumpSet_subset_Icc G h0); omega
      simp [sub_self, h0]
    · have hgt : j.val < i.val := hji
      have hd_val : d.val = i.val - j.val := by
        have := d.isLt; have := i.isLt
        by_cases hsum : d.val + j.val < m + 1
        · rw [Nat.mod_eq_of_lt hsum] at hd_add; omega
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hd_add; omega
      have habs : Int.natAbs ((i : ℤ) - (j : ℤ)) = i.val - j.val := by omega
      exact if_congr (by rw [hadj_iff, and_iff_right hji.ne', habs, hd_val]) rfl rfl
/-- A Toeplitz graph `G` on `Fin n` (`[DecidableRel G.Adj]`) is regular iff it is circulant. -/
theorem IsToeplitzGraph.isRegular_iff_isCirculantGraph {n : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] (hG : IsToeplitzGraph G) :
    G.IsRegular ↔ IsCirculantGraph G := by
  refine ⟨fun ⟨r, hr⟩ ↦ ?_, IsCirculantGraph.isRegular⟩
  have hsym : ∀ j, 1 ≤ j → j < n → (j ∈ toeplitzJumpSet G ↔ n - j ∈ toeplitzJumpSet G) :=
    fun j hj1 hjn ↦ (hG.degree_eq_degree_succ_iff_mem_iff hj1 hjn).mp
      ((hr ⟨j - 1, by omega⟩).trans (hr ⟨j, hjn⟩).symm)
  obtain ⟨c, hc⟩ := adjMatrix_eq_circulant_of_jump_symm hG hsym
  exact ⟨n, G, inferInstance, c, hc, ⟨Iso.refl⟩⟩
/-- `toeplitzGraph n S` (`[DecidableRel (toeplitzGraph n S).Adj]`) is regular iff circulant. -/
theorem isRegular_toeplitzGraph_iff_isCirculantGraph {n : ℕ} (S : Set ℕ)
    [DecidableRel (toeplitzGraph n S).Adj] :
    (toeplitzGraph n S).IsRegular ↔ IsCirculantGraph (toeplitzGraph n S) :=
  (isToeplitzGraph_toeplitzGraph n S).isRegular_iff_isCirculantGraph
/-- A Toeplitz graph `G` on `Fin n` is circulant iff its jump set is closed under `j ↦ n - j` on
`1 ≤ j < n`. -/
theorem IsToeplitzGraph.isCirculantGraph_iff_mem_toeplitzJumpSet_comm {n : ℕ}
    {G : SimpleGraph (Fin n)} (hG : IsToeplitzGraph G) :
    IsCirculantGraph G ↔
      ∀ j, 1 ≤ j → j < n → (j ∈ toeplitzJumpSet G ↔ n - j ∈ toeplitzJumpSet G) := by
  classical
  rw [← hG.isRegular_iff_isCirculantGraph]
  refine ⟨fun ⟨r, hr⟩ j hj1 hjn ↦ (hG.degree_eq_degree_succ_iff_mem_iff hj1 hjn).mp
    ((hr ⟨j - 1, by omega⟩).trans (hr ⟨j, hjn⟩).symm), fun hsym ↦ ?_⟩
  cases n with
  | zero => exact ⟨0, fun v ↦ Fin.elim0 v⟩
  | succ m =>
    refine ⟨G.degree ⟨0, Nat.zero_lt_succ m⟩, fun v ↦ ?_⟩
    suffices key : ∀ u : ℕ, (hu : u < m + 1) → G.degree ⟨u, hu⟩ = G.degree ⟨0, Nat.zero_lt_succ m⟩
      from key v.val v.isLt
    intro u; induction u with
    | zero => intro _; rfl
    | succ u ih =>
      intro hu
      exact ((hG.degree_eq_degree_succ_iff_mem_iff (j := u + 1) (by omega) hu).mpr
        (hsym (u + 1) (by omega) hu)).symm.trans (ih (by omega))
/-- For strictly increasing jumps `t : Fin k → ℕ` with `1 ≤ t i < n`,
`toeplitzGraph n (Set.range t)` is circulant iff `t i.rev = n - t i` for all `i : Fin k`. -/
theorem isCirculantGraph_toeplitzGraph_range_iff {n k : ℕ} {t : Fin k → ℕ}
    (ht_mono : StrictMono t) (ht1 : ∀ i, 1 ≤ t i) (htn : ∀ i, t i < n) :
    IsCirculantGraph (toeplitzGraph n (Set.range t)) ↔ ∀ i : Fin k, t i.rev = n - t i := by
  rw [(isToeplitzGraph_toeplitzGraph n (Set.range t)).isCirculantGraph_iff_mem_toeplitzJumpSet_comm,
    toeplitzJumpSet_toeplitzGraph_range ht1 htn]
  constructor
  · intro hsym
    let u : Fin k → ℕ := fun i ↦ n - t i.rev
    have hu_mono : StrictMono u := fun a b hab ↦ by
      have := ht_mono (Fin.rev_lt_rev.mpr hab); have := htn a.rev; dsimp [u]; omega
    have hu_mem : ∀ i : Fin k, ∃ j : Fin k, t j = u i := fun i ↦ by
      rcases Finset.mem_image.mp ((hsym (t i.rev) (ht1 i.rev) (htn i.rev)).mp
        (Finset.mem_image_of_mem t (Finset.mem_univ _))) with ⟨j, _, hj⟩
      exact ⟨j, hj⟩
    let f : Fin k → Fin k := fun i ↦ Classical.choose (hu_mem i)
    have hf_spec : ∀ i : Fin k, t (f i) = u i := fun i ↦ Classical.choose_spec (hu_mem i)
    have hf_inj : Function.Injective f := fun a b hab ↦
      hu_mono.injective ((hf_spec a).symm.trans ((congrArg t hab).trans (hf_spec b)))
    let σ : Equiv.Perm (Fin k) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
    have hcomp : t ∘ σ = u := funext hf_spec
    have heq : t ∘ σ = t ∘ Equiv.refl (Fin k) :=
      Tuple.unique_monotone (hcomp ▸ hu_mono.monotone) ht_mono.monotone
    rw [hcomp] at heq
    intro i; have hi := congr_fun heq i.rev; dsimp [u] at hi; rw [Fin.rev_rev] at hi
    have := htn i; omega
  · intro hrev j _ _
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨i.rev, by rw [hrev i, hi]⟩,
      fun ⟨i, hi⟩ ↦ ⟨i.rev, by rw [hrev i, hi]; have := htn i; omega⟩⟩

/-! ### 8. Non-Vacuity Witnesses on Non-Degenerate Toeplitz Graphs -/

/-- The degree sequence of $G_5\langle 1, 2, 4 \rangle$ is `![4, 3, 3, 3, 3]`. -/
theorem degreeSeq_toeplitzGraph_five_one_two_four :
    degreeSeq (toeplitzGraph 5 ({1, 2, 4} : Set ℕ)) = ![4, 3, 3, 3, 3] := by
  rw [degreeSeq_eq_iff]
  refine ⟨fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all,
    ⟨Equiv.swap (0 : Fin 5) 2, fun i ↦ by fin_cases i <;> decide⟩⟩
/-- Concrete verification of `exists_isToeplitzGraph_degreeSeq_eq_iff` on `![4, 3, 3, 3, 3]`. -/
theorem exists_perm_toeplitzDegreeSeq_five_one_two_four :
    let d : Fin 5 → ℕ := ![4, 3, 3, 3, 3]
    ∃ π : Equiv.Perm (Fin 5),
      let s := (Finset.univ.filter (fun i : Fin 2 ↦
        d (π ⟨i.val + 1, by omega⟩) ≠ d (π ⟨i.val, by omega⟩))).card
      (∀ i : Fin 4,
        Int.natAbs ((d (π ⟨i.val + 1, by omega⟩) : ℤ) - (d (π ⟨i.val, by omega⟩) : ℤ)) ≤ 1) ∧
      (∀ i : Fin 5, d (π i) = d (π i.rev)) ∧
      (s ≤ d (π ⟨0, by decide⟩) ∧ d (π ⟨0, by decide⟩) ≤ 4 - s) ∧
      (Odd 5 → (Even (d (π ⟨0, by decide⟩)) ↔ Even s)) :=
  (exists_isToeplitzGraph_degreeSeq_eq_iff (by decide : 1 ≤ 5)
    (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all)).mp
    ⟨toeplitzGraph 5 ({1, 2, 4} : Set ℕ), isToeplitzGraph_toeplitzGraph 5 _,
      degreeSeq_toeplitzGraph_five_one_two_four⟩
/-- The benchmark Toeplitz graph $G_5\langle 1, 2, 4 \rangle$ is not regular. -/
theorem not_isRegular_toeplitzGraph_five_one_two_four :
    ¬ (toeplitzGraph 5 ({1, 2, 4} : Set ℕ)).IsRegular :=
  (isRegular_toeplitzGraph_iff_isCirculantGraph _).not.mpr
    not_isCirculantGraph_toeplitzGraph_five_one_two_four
/-- $G_6\langle 1, 3, 5 \rangle$ is circulant via jump reversal on `![1, 3, 5]`. -/
theorem isCirculantGraph_toeplitzGraph_six_one_three_five :
    IsCirculantGraph (toeplitzGraph 6 ({1, 3, 5} : Set ℕ)) := by
  let t : Fin 3 → ℕ := ![1, 3, 5]
  have hrange : ({1, 3, 5} : Set ℕ) = Set.range t := by
    ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range,
      Fin.exists_fin_succ, IsEmpty.exists_iff, or_false, t, Matrix.cons_val_zero,
      Matrix.cons_val_succ]; tauto
  rw [hrange, isCirculantGraph_toeplitzGraph_range_iff
    (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [t])
    (fun i ↦ by fin_cases i <;> decide) (fun i ↦ by fin_cases i <;> decide)]
  intro i; fin_cases i <;> rfl
/-- The circulant Toeplitz graph $G_6\langle 1, 3, 5 \rangle$ is `3`-regular. -/
theorem isRegularOfDegree_toeplitzGraph_six_one_three_five :
    (toeplitzGraph 6 ({1, 3, 5} : Set ℕ)).IsRegularOfDegree 3 := by
  intro v; fin_cases v <;> decide
/-- The circulant Toeplitz graph $G_6\langle 1, 3, 5 \rangle$ satisfies `IsRegular`. -/
theorem isRegular_toeplitzGraph_six_one_three_five :
    (toeplitzGraph 6 ({1, 3, 5} : Set ℕ)).IsRegular :=
  (isRegular_toeplitzGraph_iff_isCirculantGraph ({1, 3, 5} : Set ℕ)).mpr
    isCirculantGraph_toeplitzGraph_six_one_three_five
/-- The degree sequence of $G_6\langle 1, 3, 5 \rangle$ is `![3, 3, 3, 3, 3, 3]`. -/
theorem degreeSeq_toeplitzGraph_six_one_three_five :
    degreeSeq (toeplitzGraph 6 ({1, 3, 5} : Set ℕ)) = ![3, 3, 3, 3, 3, 3] := by
  rw [degreeSeq_eq_iff]
  refine ⟨fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all,
    ⟨Equiv.refl (Fin 6), fun i ↦ by fin_cases i <;> decide⟩⟩

end Papers.arxiv_2112_14371
