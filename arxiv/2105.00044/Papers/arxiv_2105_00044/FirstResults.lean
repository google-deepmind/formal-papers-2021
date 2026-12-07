module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hortensia Galeana-Sánchez, Miguel
   Tecpa-Galván, "On $(k,l,H)$-kernels by walks and the H-class digraph", arXiv:2105.00044 (v2),
   https://arxiv.org/abs/2105.00044. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_00044.WalkObstructions

/-!
# Section 3 Results: $H$-Subdigraphs, Connectivity, and Obstruction-Free Kernels

This module formalizes Lemmas 3.2–3.5, Theorem 3.6, and Corollaries 3.7–3.8 of Section 3 of
Hortensia Galeana-Sánchez and Miguel Tecpa-Galván, *On $(k,l,H)$-kernels by walks and the
$H$-class digraph* (`arXiv:2105.00044v2`):

1. **Lemma 3.2 (`\label{c1.l1}`)**: `isHDigraph_arcInduce_sUnion_of_isPairwiseIndep` — if
   $\mathcal{S}$ is independent in $C_{\mathscr{F}}(D)$, then $D\langle \bigcup_{F \in \mathcal{S}}
   F \rangle$ is an $H$-subdigraph of $D$.
2. **Lemma 3.3 (`\label{c1.l2}`)**: `IsStronglyConnected.hClassDigraph` — strong connectivity of
   $D$ implies strong connectivity of $C_{\mathscr{F}}(D)$.
3. **Lemma 3.4 (`\label{unilateral.lema}`)**: `ne_of_mem_isPathKernel_arcInduce_of_isUnilateral` —
   two distinct vertices in a path-kernel of $D\langle \bigcup_{F \in \mathcal{S}} F \rangle$,
   where every $D\langle F \rangle$ ($F \in \mathcal{S}$) is unilateral, cannot belong to the same
   $V(D\langle F \rangle)$.
4. **Lemma 3.5 (`\label{lemmastronglyconnected}`)**: when every $D\langle F \rangle$
   ($F \in \mathscr{F}$) is strongly connected, (a) $\mathscr{F}$ is walk-preservative
   (`isWalkPreservative_of_forall_isStronglyConnected`), (b) $C_{\mathscr{F}}(D)$ is symmetric
   (`isSymmetric_hClassDigraph_of_forall_isStronglyConnected`), and (c) distinct classes in an
   independent set of $C_{\mathscr{F}}(D)$ have vertex-disjoint arc-induced subdigraphs
   (`disjoint_arcSpanVerts_of_isPairwiseIndep_of_forall_isStronglyConnected`).
5. **Theorem 3.6 (`\label{classlema}`) & Corollaries 3.7–3.8**:
   `exists_isHKernelByWalks_of_forall_exists_obstructionFree_hWalk`,
   `exists_isKernelByMonochromaticPaths_of_forall_exists_walk`, and
   `exists_isKernelByAlternatingWalks_of_forall_exists_walk`.

## Main declarations

- `isHDigraph_arcInduce_sUnion_of_isPairwiseIndep`
- `IsStronglyConnected.hClassDigraph`
- `ne_of_mem_isPathKernel_arcInduce_of_isUnilateral`
- `isWalkPreservative_of_forall_isStronglyConnected`,
  `isSymmetric_hClassDigraph_of_forall_isStronglyConnected`,
  `disjoint_arcSpanVerts_of_isPairwiseIndep_of_forall_isStronglyConnected`
- `isHKernelByWalks_of_obstructionFree_pairwiseKernel`,
  `exists_isHKernelByWalks_of_forall_exists_obstructionFree_hWalk`,
  `exists_isKernelByMonochromaticPaths_of_forall_exists_walk`,
  `exists_isKernelByAlternatingWalks_of_forall_exists_walk`

## Source correspondence

- `main.tex` (`arXiv:2105.00044v2`, Section 3, lines 189–271):
  - `\label{c1.l1}` (Lemma 3.2): `isHDigraph_arcInduce_sUnion_of_isPairwiseIndep`
  - `\label{c1.l2}` (Lemma 3.3): `IsStronglyConnected.hClassDigraph`
  - `\label{unilateral.lema}` (Lemma 3.4): `ne_of_mem_isPathKernel_arcInduce_of_isUnilateral`
  - `\label{lemmastronglyconnected}` (Lemma 3.5(a)–(c)):
    `isWalkPreservative_of_forall_isStronglyConnected`,
    `isSymmetric_hClassDigraph_of_forall_isStronglyConnected`,
    `disjoint_arcSpanVerts_of_isPairwiseIndep_of_forall_isStronglyConnected`
  - `\label{classlema}` (Theorem 3.6):
    `exists_isHKernelByWalks_of_forall_exists_obstructionFree_hWalk`
  - Corollaries 3.7–3.8 (lines 258–270):
    `exists_isKernelByMonochromaticPaths_of_forall_exists_walk`,
    `exists_isKernelByAlternatingWalks_of_forall_exists_walk`

## Formalization notes

None in this module (see `Papers/arxiv-2105.00044/README.md` `## Formalization Notes` for Lemma
3.1(b)).
-/

@[expose] public section

open Finset Function Relation TauCeti

namespace Papers.arxiv_2105_00044

/-! ### 1. Lemma 3.2, Lemma 3.3, Lemma 3.4, and Lemma 3.5 -/
section SectionThreeBasic
variable {V C : Type*}

/-- If `𝒮` is an independent set in `C_ℱ(D)`, then `D⟨⋃_{F ∈ 𝒮} F⟩` is an `H`-subdigraph of `D`. -/
theorem isHDigraph_arcInduce_sUnion_of_isPairwiseIndep {D : Digraph V} {H : Digraph C}
    {ρ : V → V → C} {ℱ : Set (Set (V × V))} (hℱ : IsHClassPartition D H ρ ℱ) {𝒮 : Set ℱ}
    (hindep : (hClassDigraph D ℱ).IsPairwiseIndep 𝒮) :
    IsHDigraph (D.arcInduce (⋃₀ (Subtype.val '' 𝒮))) H
      (restrictColor ρ (D.arcSpanVerts (⋃₀ (Subtype.val '' 𝒮)))) := by
  intro u v w huv hvw
  obtain ⟨duv, _, ⟨F, hF𝒮, rfl⟩, huvF⟩ := Digraph.arcInduce_adj.mp huv
  obtain ⟨dvw, _, ⟨G, hG𝒮, rfl⟩, hvwG⟩ := Digraph.arcInduce_adj.mp hvw
  have hFG : F = G := by
    by_contra hne
    exact hindep hF𝒮 hG𝒮 hne ⟨u.1, v.1, w.1, duv, dvw, huvF, hvwG⟩
  rw [← hFG] at hvwG
  rw [restrictColor_apply, restrictColor_apply]
  exact (hℱ.2.2.2.2 duv dvw).mpr ⟨F.1, F.2, huvF, hvwG⟩

/-- Extract a walk in `C_ℱ(D)` between the classes of the first and last arcs of any walk `W` of
length `≥ 2` (open or closed) when those classes are distinct. -/
private theorem exists_hClassWalk_of_first_last_ne {D : Digraph V} {H : Digraph C} {ρ : V → V → C}
    {ℱ : Set (Set (V × V))} (hℱ : IsHClassPartition D H ρ ℱ) {a b : V}
    (W : ArrowWalk D.AdjHom a b) (hlen : 2 ≤ W.length) {F F' : ℱ} (hne : F ≠ F')
    (hfirst : (walkVertex W 0, walkVertex W 1) ∈ F.1)
    (hlast : (walkVertex W (W.length - 1), walkVertex W W.length) ∈ F'.1) :
    ReflTransGen (hClassDigraph D ℱ).Adj F F' := by
  classical
  let internalObs : Finset ℕ := (Finset.Ico 1 W.length).filter fun i ↦
    ¬ H.Adj (ρ (walkVertex W (i - 1)) (walkVertex W i))
      (ρ (walkVertex W i) (walkVertex W (i + 1)))
  have hno_iff : ∀ m : ℕ, 0 < m → m ≤ W.length - 1 →
      (m ∉ walkObstructionFinset H ρ W ↔ m ∉ internalObs) := by
    intro m hm0 hm_le
    by_cases hab : a = b
    · rw [mem_walkObstructionFinset_of_eq hab W]
      have h1 : predMod W.length m = m - 1 := by
        rw [predMod_def]; exact ite_eq_right_iff.mpr (fun h ↦ (Nat.ne_of_gt hm0 h).elim)
      have hv_succ : walkVertex W (succMod W.length m) = walkVertex W (m + 1) := by
        rw [succMod_def]
        split_ifs with hlast_m
        · rw [walkVertex_zero, hlast_m, walkVertex_length, hab]
        · rfl
      rw [h1, hv_succ]
      simp only [internalObs, Finset.mem_filter, Finset.mem_Ico]
      exact not_iff_not.mpr ⟨fun h ↦ ⟨⟨hm0, h.1⟩, h.2⟩, fun h ↦ ⟨h.1.2, h.2⟩⟩
    · rw [mem_walkObstructionFinset_of_ne hab W]
      simp only [internalObs, Finset.mem_filter, Finset.mem_Ico]
      exact not_iff_not.mpr and_assoc.symm
  have hne_obs : internalObs.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hlast' : (walkVertex W (W.length - 1), walkVertex W (W.length - 1 + 1)) ∈ F'.1 := by
      have hlen1 : W.length - 1 + 1 = W.length := by omega
      rw [hlen1]; exact hlast
    have heq : F = F' := eq_class_of_no_obstruction_between hℱ W
      (Nat.zero_le (W.length - 1)) (by omega)
      (fun m hm0 hm_le ↦ (hno_iff m hm0 hm_le).mpr (by rw [hemp]; exact Finset.notMem_empty m))
      hfirst hlast'
    exact hne heq
  let αs := internalObs.sort (· ≤ ·)
  have hmem : ∀ m : ℕ, m ∈ αs ↔ m ∈ internalObs := fun _ ↦ Finset.mem_sort (· ≤ ·)
  have hpos : 1 ≤ αs.length := by
    rw [Finset.length_sort]
    exact Finset.Nonempty.card_pos hne_obs
  have hsort : αs.Pairwise (· < ·) :=
    ((Finset.pairwise_sort internalObs (· ≤ ·)).and
      (List.nodup_iff_pairwise_ne.mp (Finset.sort_nodup internalObs (· ≤ ·)))).imp
      (fun h ↦ lt_of_le_of_ne h.1 h.2)
  let α₀ := αs[0]
  have hobs₀ : α₀ ∈ internalObs := (hmem α₀).mp (List.getElem_mem hpos)
  obtain ⟨hmem_ico₀, _⟩ := Finset.mem_filter.mp hobs₀
  obtain ⟨h1_α₀, hlt_α₀⟩ := Finset.mem_Ico.mp hmem_ico₀
  have hadj_prev₀ : D.Adj (walkVertex W (α₀ - 1)) (walkVertex W α₀) := by
    conv_rhs => rw [← Nat.sub_add_cancel h1_α₀]
    exact walkVertex_adj_succ W (by omega)
  have hadj_next₀ : D.Adj (walkVertex W α₀) (walkVertex W (α₀ + 1)) :=
    walkVertex_adj_succ W hlt_α₀
  obtain ⟨Fprev₀, ⟨hFprev₀, hprev₀_mem⟩, -⟩ := hℱ.existsUnique_mem hadj_prev₀
  obtain ⟨Fnext₀, ⟨hFnext₀, hnext₀_mem⟩, -⟩ := hℱ.existsUnique_mem hadj_next₀
  have hno_before₀ : ∀ m : ℕ, 0 < m → m ≤ α₀ - 1 → m ∉ walkObstructionFinset H ρ W := by
    intro m hm0 hm2
    refine (hno_iff m hm0 (by omega)).mpr fun hm_obs ↦ ?_
    obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp ((hmem m).mpr hm_obs)
    have hle : α₀ ≤ αs[r] := by
      rcases Nat.eq_zero_or_pos r with rfl | hrpos
      · exact le_rfl
      · exact le_of_lt (List.Pairwise.rel_get_of_lt hsort hrpos)
    omega
  have hprev₀_mem' : (walkVertex W (α₀ - 1), walkVertex W (α₀ - 1 + 1)) ∈ Fprev₀ :=
    (Nat.sub_add_cancel h1_α₀).symm ▸ hprev₀_mem
  have hF_eq : F = ⟨Fprev₀, hFprev₀⟩ :=
    eq_class_of_no_obstruction_between hℱ W (Nat.zero_le _) (by omega) hno_before₀ hfirst
      hprev₀_mem'
  have hadjC₀ : (hClassDigraph D ℱ).Adj F ⟨Fnext₀, hFnext₀⟩ := by
    rw [hF_eq]
    exact ⟨walkVertex W (α₀ - 1), walkVertex W α₀, walkVertex W (α₀ + 1),
      hadj_prev₀, hadj_next₀, hprev₀_mem, hnext₀_mem⟩
  suffices hchain : ∀ (k : ℕ) (hk : k < αs.length) (Fk : ℱ),
      (walkVertex W αs[k], walkVertex W (αs[k] + 1)) ∈ Fk.1 →
      ReflTransGen (hClassDigraph D ℱ).Adj Fk F' by
    exact ReflTransGen.head hadjC₀ (hchain 0 hpos ⟨Fnext₀, hFnext₀⟩ hnext₀_mem)
  intro k hk Fk hFk
  generalize hd : αs.length - 1 - k = d
  induction d generalizing k Fk with
  | zero =>
    have hk_last : k = αs.length - 1 := by omega
    let αlast := αs[αs.length - 1]
    have hobslast : αlast ∈ internalObs := (hmem αlast).mp (List.getElem_mem (by omega))
    obtain ⟨hmem_icolast, _⟩ := Finset.mem_filter.mp hobslast
    obtain ⟨h1_αlast, _⟩ := Finset.mem_Ico.mp hmem_icolast
    have hno_after : ∀ m : ℕ, αlast < m → m ≤ W.length - 1 →
        m ∉ walkObstructionFinset H ρ W := by
      intro m hm1 hm2
      refine (hno_iff m (by omega) hm2).mpr fun hm_obs ↦ ?_
      obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp ((hmem m).mpr hm_obs)
      have hle : αs[r] ≤ αlast := by
        rcases lt_or_eq_of_le (show r ≤ αs.length - 1 by omega) with hlt' | heq
        · exact le_of_lt (List.Pairwise.rel_get_of_lt hsort hlt')
        · simp [αlast, heq]
      omega
    have hlast' : (walkVertex W (W.length - 1), walkVertex W (W.length - 1 + 1)) ∈ F'.1 := by
      have hlen1 : W.length - 1 + 1 = W.length := by omega
      rw [hlen1]; exact hlast
    have hFlast_eq : Fk = F' :=
      eq_class_of_no_obstruction_between hℱ W (by omega : αlast ≤ W.length - 1)
        (by omega : W.length - 1 < W.length) hno_after (by simpa [hk_last, αlast] using hFk) hlast'
    exact hFlast_eq ▸ .refl
  | succ d ih =>
    have hk1 : k + 1 < αs.length := by omega
    let idx₁ := αs[k]
    let idx₂ := αs[k + 1]
    have hlt : idx₁ < idx₂ := List.Pairwise.rel_get_of_lt hsort (by omega : k < k + 1)
    have hobs₂ : idx₂ ∈ internalObs := (hmem idx₂).mp (List.getElem_mem hk1)
    obtain ⟨hmem_ico₂, _⟩ := Finset.mem_filter.mp hobs₂
    obtain ⟨h1_idx₂, hlt_idx₂⟩ := Finset.mem_Ico.mp hmem_ico₂
    have hadj_prev : D.Adj (walkVertex W (idx₂ - 1)) (walkVertex W idx₂) := by
      conv_rhs => rw [← Nat.sub_add_cancel h1_idx₂]
      exact walkVertex_adj_succ W (by omega)
    have hadj_next : D.Adj (walkVertex W idx₂) (walkVertex W (idx₂ + 1)) :=
      walkVertex_adj_succ W hlt_idx₂
    obtain ⟨Fprev, ⟨hFprev, hprev_mem⟩, -⟩ := hℱ.existsUnique_mem hadj_prev
    obtain ⟨Fnext, ⟨hFnext, hnext_mem⟩, -⟩ := hℱ.existsUnique_mem hadj_next
    have hno_between : ∀ m : ℕ, idx₁ < m → m ≤ idx₂ - 1 → m ∉ walkObstructionFinset H ρ W := by
      intro m hm1 hm2
      refine (hno_iff m (by omega) (by omega)).mpr fun hm_obs ↦ ?_
      obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp ((hmem m).mpr hm_obs)
      by_cases hrk : r ≤ k
      · have hle : αs[r] ≤ idx₁ := by
          rcases lt_or_eq_of_le hrk with hlt' | rfl
          · exact le_of_lt (List.Pairwise.rel_get_of_lt hsort hlt')
          · exact le_rfl
        omega
      · have hge : idx₂ ≤ αs[r] := by
          rcases lt_or_eq_of_le (show k + 1 ≤ r by omega) with hlt' | rfl
          · exact le_of_lt (List.Pairwise.rel_get_of_lt hsort hlt')
          · exact le_rfl
        omega
    have hprev_mem' : (walkVertex W (idx₂ - 1), walkVertex W (idx₂ - 1 + 1)) ∈ Fprev :=
      (Nat.sub_add_cancel h1_idx₂).symm ▸ hprev_mem
    have hFk_eq : Fk = ⟨Fprev, hFprev⟩ :=
      eq_class_of_no_obstruction_between hℱ W (by omega : idx₁ ≤ idx₂ - 1)
        (by omega : idx₂ - 1 < W.length) hno_between hFk hprev_mem'
    have hadjC : (hClassDigraph D ℱ).Adj Fk ⟨Fnext, hFnext⟩ := by
      rw [hFk_eq]
      exact ⟨walkVertex W (idx₂ - 1), walkVertex W idx₂, walkVertex W (idx₂ + 1),
        hadj_prev, hadj_next, hprev_mem, hnext_mem⟩
    exact ReflTransGen.head hadjC
      (ih (k + 1) hk1 ⟨Fnext, hFnext⟩ (by simpa [idx₂] using hnext_mem) (by omega))

/-- If `D` is strongly connected and `ℱ` is an `H`-class partition of `A(D)`, then `C_ℱ(D)` is
strongly connected. -/
theorem IsStronglyConnected.hClassDigraph {D : Digraph V} {H : Digraph C} {ρ : V → V → C}
    {ℱ : Set (Set (V × V))} (hℱ : IsHClassPartition D H ρ ℱ) (hD : D.IsStronglyConnected) :
    (hClassDigraph D ℱ).IsStronglyConnected := by
  intro F F'
  by_cases hFF' : F = F'
  · exact hFF' ▸ .refl
  · obtain ⟨⟨x₀, x₁⟩, hx_mem⟩ := hℱ.2.1 F.1 F.2
    obtain ⟨⟨z₀, z₁⟩, hz_mem⟩ := hℱ.2.1 F'.1 F'.2
    have hx_adj : D.Adj x₀ x₁ := hℱ.1 F.1 F.2 hx_mem
    have hz_adj : D.Adj z₀ z₁ := hℱ.1 F'.1 F'.2 hz_mem
    obtain ⟨P⟩ := D.nonempty_arrowWalk_iff_reflTransGen.mpr (hD.reflTransGen x₁ z₀)
    let step₀ : ArrowWalk D.AdjHom x₀ x₁ := (ArrowWalk.nil x₀).cons ⟨hx_adj⟩
    let tail : ArrowWalk D.AdjHom x₁ z₁ := P.cons ⟨hz_adj⟩
    let W : ArrowWalk D.AdjHom x₀ z₁ := step₀.comp tail
    have hWlen : W.length = P.length + 2 := by
      dsimp [W]
      rw [length_comp_eq]
      change 1 + (P.length + 1) = P.length + 2
      omega
    have hfirst : (walkVertex W 0, walkVertex W 1) ∈ F.1 := by
      have hv0 : walkVertex W 0 = x₀ := walkVertex_zero W
      have hv1 : walkVertex W 1 = x₁ := by
        dsimp [W]
        rw [walkVertex_comp_left (i := 1) step₀ tail (le_rfl)]
        exact walkVertex_length step₀
      rw [hv0, hv1]
      exact hx_mem
    have hlast : (walkVertex W (W.length - 1), walkVertex W W.length) ∈ F'.1 := by
      have hv_end : walkVertex W W.length = z₁ := walkVertex_length W
      have hv_prev : walkVertex W (W.length - 1) = z₀ := by
        have heq_idx : W.length - 1 = step₀.length + P.length := by
          change W.length - 1 = 1 + P.length
          omega
        dsimp [W]
        rw [heq_idx, walkVertex_comp_right (j := P.length) step₀ tail (Nat.le_succ P.length)]
        exact (walkVertex_cons_of_le P ⟨hz_adj⟩ le_rfl).trans (walkVertex_length P)
      rw [hv_prev, hv_end]
      exact hz_mem
    exact exists_hClassWalk_of_first_last_ne hℱ W (by omega) hFF' hfirst hlast

/-- Let `𝒮 : Set ℱ` be a subset such that `D.arcInduce F.1` is unilateral for every `F ∈ 𝒮`, and
let `K` be a kernel by paths in `D⟨⋃_{F ∈ 𝒮} F⟩`. If `x, z ∈ K` are distinct (`x ≠ z`) with
`x.1 ∈ D.arcSpanVerts F₁.1` and `z.1 ∈ D.arcSpanVerts F₂.1` for `F₁ ∈ 𝒮` and `F₂ : ℱ`, then
`F₁ ≠ F₂`. -/
theorem ne_of_mem_isPathKernel_arcInduce_of_isUnilateral {D : Digraph V} {ℱ : Set (Set (V × V))}
    {𝒮 : Set ℱ} (huni : ∀ F ∈ 𝒮, (D.arcInduce F.1).IsUnilateral)
    {K : Set (D.arcSpanVerts (⋃₀ (Subtype.val '' 𝒮)))}
    (hK : (D.arcInduce (⋃₀ (Subtype.val '' 𝒮))).IsPathKernel K)
    {x z : D.arcSpanVerts (⋃₀ (Subtype.val '' 𝒮))} (hxK : x ∈ K) (hzK : z ∈ K) (hxz : x ≠ z)
    {F₁ F₂ : ℱ} (hF₁ : F₁ ∈ 𝒮)
    (hxF₁ : x.1 ∈ D.arcSpanVerts F₁.1) (hzF₂ : z.1 ∈ D.arcSpanVerts F₂.1) : F₁ ≠ F₂ := by
  intro heq
  subst heq
  have hsub : F₁.1 ⊆ ⋃₀ (Subtype.val '' 𝒮) :=
    Set.subset_sUnion_of_mem ⟨F₁, hF₁, rfl⟩
  have hne' : (⟨x.1, hxF₁⟩ : D.arcSpanVerts F₁.1) ≠ ⟨z.1, hzF₂⟩ :=
    fun h ↦ hxz (Subtype.ext (congrArg (Subtype.val : D.arcSpanVerts F₁.1 → V) h))
  rcases huni F₁ hF₁ ⟨x.1, hxF₁⟩ ⟨z.1, hzF₂⟩ hne' with hreach | hreach
  · exact hK.isIndepByPaths hxK hzK hxz (Digraph.reflTransGen_arcInduce_mono hsub hreach)
  · exact hK.isIndepByPaths hzK hxK hxz.symm (Digraph.reflTransGen_arcInduce_mono hsub hreach)

/-- If `D⟨F⟩` is strongly connected for every `F ∈ ℱ`, then `ℱ` is walk-preservative. -/
theorem isWalkPreservative_of_forall_isStronglyConnected {D : Digraph V} {ℱ : Set (Set (V × V))}
    (hsc : ∀ F ∈ ℱ, (D.arcInduce F).IsStronglyConnected) :
    IsWalkPreservative D ℱ := by
  intro F G hadj z
  obtain ⟨u, v, w, huv, hvw, huF, hvG⟩ := hadj
  have hvF : v ∈ D.arcSpanVerts F.1 := Digraph.mem_arcSpanVerts_right huv huF
  have hvG' : v ∈ D.arcSpanVerts G.1 := Digraph.mem_arcSpanVerts_left hvw hvG
  exact ⟨⟨v, hvF⟩, hvG', (hsc F.1 F.2).reflTransGen z ⟨v, hvF⟩⟩

private theorem IsStronglyConnected.exists_adj_out_of_adj {D : Digraph V}
    (hsc : D.IsStronglyConnected) {a b : V} (hab : D.Adj a b) (x : V) :
    ∃ y : V, D.Adj x y := by
  by_cases hxa : x = a
  · exact ⟨b, hxa ▸ hab⟩
  · cases (hsc.reflTransGen x a).cases_head with
    | inl heq => exact (hxa heq).elim
    | inr h => obtain ⟨y, hxy, _⟩ := h; exact ⟨y, hxy⟩

private theorem IsStronglyConnected.exists_adj_in_of_adj {D : Digraph V}
    (hsc : D.IsStronglyConnected) {a b : V} (hab : D.Adj a b) (x : V) :
    ∃ y : V, D.Adj y x := by
  by_cases hxb : x = b
  · exact ⟨a, hxb ▸ hab⟩
  · cases (hsc.reflTransGen b x).cases_tail with
    | inl heq => exact (hxb heq).elim
    | inr h => obtain ⟨y, _, hyx⟩ := h; exact ⟨y, hyx⟩

/-- If `D⟨F⟩` is strongly connected for every `F ∈ ℱ`, then `C_ℱ(D)` is a symmetric digraph. -/
theorem isSymmetric_hClassDigraph_of_forall_isStronglyConnected {D : Digraph V}
    {ℱ : Set (Set (V × V))} (hsc : ∀ F ∈ ℱ, (D.arcInduce F).IsStronglyConnected) :
    (hClassDigraph D ℱ).IsSymmetric := by
  refine Digraph.isSymmetric_iff.mpr fun F₁ F₂ hadj ↦ ?_
  obtain ⟨u, v, w, huv, hvw, huF₁, hvF₂⟩ := hadj
  have hu_span : u ∈ D.arcSpanVerts F₁.1 := Digraph.mem_arcSpanVerts_left huv huF₁
  have hv_span₁ : v ∈ D.arcSpanVerts F₁.1 := Digraph.mem_arcSpanVerts_right huv huF₁
  have hv_span₂ : v ∈ D.arcSpanVerts F₂.1 := Digraph.mem_arcSpanVerts_left hvw hvF₂
  have hw_span : w ∈ D.arcSpanVerts F₂.1 := Digraph.mem_arcSpanVerts_right hvw hvF₂
  obtain ⟨u', hu'⟩ := IsStronglyConnected.exists_adj_out_of_adj (hsc F₁.1 F₁.2)
    (a := ⟨u, hu_span⟩) (b := ⟨v, hv_span₁⟩) ⟨huv, huF₁⟩ ⟨v, hv_span₁⟩
  obtain ⟨w', hw'⟩ := IsStronglyConnected.exists_adj_in_of_adj (hsc F₂.1 F₂.2)
    (a := ⟨v, hv_span₂⟩) (b := ⟨w, hw_span⟩) ⟨hvw, hvF₂⟩ ⟨v, hv_span₂⟩
  exact ⟨w'.1, v, u'.1, hw'.1, hu'.1, hw'.2, hu'.2⟩

/-- If `D⟨F⟩` is strongly connected for every `F ∈ ℱ` and `𝒮` is an independent set in `C_ℱ(D)`,
then any two distinct classes `F₁ ≠ F₂` in `𝒮` satisfy
`Disjoint (D.arcSpanVerts F₁.1) (D.arcSpanVerts F₂.1)`. -/
theorem disjoint_arcSpanVerts_of_isPairwiseIndep_of_forall_isStronglyConnected
    {D : Digraph V} {ℱ : Set (Set (V × V))}
    (hsc : ∀ F ∈ ℱ, (D.arcInduce F).IsStronglyConnected) {𝒮 : Set ℱ}
    (hindep : (hClassDigraph D ℱ).IsPairwiseIndep 𝒮) {F₁ F₂ : ℱ}
    (hF₁ : F₁ ∈ 𝒮) (hF₂ : F₂ ∈ 𝒮) (hne : F₁ ≠ F₂) :
    Disjoint (D.arcSpanVerts F₁.1) (D.arcSpanVerts F₂.1) := by
  rw [Set.disjoint_left]
  intro x hxF₁ hxF₂
  obtain ⟨w₁, h₁⟩ := Digraph.mem_arcSpanVerts_iff.mp hxF₁
  obtain ⟨w₂, h₂⟩ := Digraph.mem_arcSpanVerts_iff.mp hxF₂
  have hex₁ : ∃ u v : D.arcSpanVerts F₁.1, (D.arcInduce F₁.1).Adj u v := by
    rcases h₁ with ⟨h, hm⟩ | ⟨h, hm⟩
    · exact ⟨⟨x, hxF₁⟩, ⟨w₁, Digraph.mem_arcSpanVerts_right h hm⟩, h, hm⟩
    · exact ⟨⟨w₁, Digraph.mem_arcSpanVerts_left h hm⟩, ⟨x, hxF₁⟩, h, hm⟩
  have hex₂ : ∃ u v : D.arcSpanVerts F₂.1, (D.arcInduce F₂.1).Adj u v := by
    rcases h₂ with ⟨h, hm⟩ | ⟨h, hm⟩
    · exact ⟨⟨x, hxF₂⟩, ⟨w₂, Digraph.mem_arcSpanVerts_right h hm⟩, h, hm⟩
    · exact ⟨⟨w₂, Digraph.mem_arcSpanVerts_left h hm⟩, ⟨x, hxF₂⟩, h, hm⟩
  obtain ⟨a₁, b₁, hab₁⟩ := hex₁
  obtain ⟨a₂, b₂, hab₂⟩ := hex₂
  obtain ⟨u', hu'⟩ := IsStronglyConnected.exists_adj_in_of_adj (hsc F₁.1 F₁.2) hab₁ ⟨x, hxF₁⟩
  obtain ⟨z', hz'⟩ := IsStronglyConnected.exists_adj_out_of_adj (hsc F₂.1 F₂.2) hab₂ ⟨x, hxF₂⟩
  exact hindep hF₁ hF₂ hne ⟨u'.1, x, z'.1, hu'.1, hz'.1, hu'.2, hz'.2⟩

end SectionThreeBasic

/-! ### 2. Theorem 3.6 and Corollaries 3.7–3.8 -/
section ObstructionFreeKernel
variable {V C : Type*}

/-- Auxiliary digraph on obstruction-free vertices of `(D, ρ)` where `(x, z)` is an arc iff there
exists an `xz`-`H`-walk in `D`. -/
def obstructionFreeReachDigraph (D : Digraph V) (H : Digraph C) (ρ : V → V → C) :
    Digraph {w : V // IsObstructionFree D H ρ w} where
  Adj x z := ∃ W : ArrowWalk D.AdjHom x.1 z.1, IsHWalk H ρ W

private theorem walkVertex_adj_of_eq {U : Type*} {G : Digraph U} {a b : U}
    (W : ArrowWalk G.AdjHom a b) {i : ℕ} (hi : i < W.length) {x : U}
    (hx : walkVertex W (i + 1) = x) : G.Adj (walkVertex W i) x :=
  hx ▸ walkVertex_adj_succ W hi

private theorem walkVertex_adj_of_start_eq {U : Type*} {G : Digraph U} {a b : U}
    (W : ArrowWalk G.AdjHom a b) {i : ℕ} (hi : i < W.length) {x : U}
    (hx : walkVertex W i = x) : G.Adj x (walkVertex W (i + 1)) :=
  hx ▸ walkVertex_adj_succ W hi

private theorem predMod_eq_sub_one {n k : ℕ} (hk : 1 ≤ k) : predMod n k = k - 1 := by
  rw [predMod_def]; exact ite_eq_right_iff.mpr (fun h ↦ by omega)

private theorem succMod_eq_add_one {n k : ℕ} (hk : k + 1 < n) : succMod n k = k + 1 := by
  rw [succMod_def]; exact ite_eq_right_iff.mpr (fun h ↦ by omega)

private theorem IsHWalk.comp_of_ne_of_isObstructionFree {D : Digraph V} {H : Digraph C}
    {ρ : V → V → C} {u v w : V} (huw : u ≠ w) (hv : IsObstructionFree D H ρ v)
    {W₁ : ArrowWalk D.AdjHom u v} {W₂ : ArrowWalk D.AdjHom v w}
    (hW₁ : IsHWalk H ρ W₁) (hW₂ : IsHWalk H ρ W₂) :
    IsHWalk H ρ (W₁.comp W₂) := by
  ext i
  rw [mem_walkObstructionFinset_of_ne huw]
  simp only [Finset.notMem_empty, iff_false, not_and, not_not]
  intro hi1 hilt
  have hlenComp : (W₁.comp W₂).length = W₁.length + W₂.length := length_comp_eq W₁ W₂
  by_cases hilt₁ : i < W₁.length
  · rw [walkVertex_comp_left (i := i - 1) W₁ W₂ (by omega),
      walkVertex_comp_left (i := i) W₁ W₂ (by omega),
      walkVertex_comp_left (i := i + 1) W₁ W₂ (by omega)]
    by_cases huv : u = v
    · have hnot := (mem_walkObstructionFinset_of_eq huv W₁).not.mp
        (by rw [isHWalk_iff.mp hW₁]; exact Finset.notMem_empty i)
      have hv_succ₁ : walkVertex W₁ (succMod W₁.length i) = walkVertex W₁ (i + 1) := by
        rw [succMod_def]
        split_ifs with hlast₁
        · rw [walkVertex_zero, hlast₁, walkVertex_length, huv]
        · rfl
      rw [predMod_eq_sub_one hi1, hv_succ₁] at hnot
      by_contra hno
      exact hnot ⟨hilt₁, hno⟩
    · have hnot := (mem_walkObstructionFinset_of_ne huv W₁).not.mp
        (by rw [isHWalk_iff.mp hW₁]; exact Finset.notMem_empty i)
      by_contra hno
      exact hnot ⟨hi1, hilt₁, hno⟩
  · by_cases hieq : i = W₁.length
    · subst hieq
      have hW₁pos : 1 ≤ W₁.length := hi1
      have hW₂pos : 1 ≤ W₂.length := by omega
      rw [walkVertex_comp_left (i := W₁.length - 1) W₁ W₂ (by omega),
        walkVertex_comp_left (i := W₁.length) W₁ W₂ le_rfl,
        walkVertex_comp_right (j := 1) W₁ W₂ (by omega), walkVertex_length]
      have hv_end : walkVertex W₁ (W₁.length - 1 + 1) = v := by
        rw [Nat.sub_add_cancel hW₁pos, walkVertex_length]
      have hadj1 : D.Adj (walkVertex W₁ (W₁.length - 1)) v :=
        walkVertex_adj_of_eq W₁ (by omega) hv_end
      have hadj2 : D.Adj v (walkVertex W₂ 1) :=
        walkVertex_adj_of_start_eq W₂ (by omega) (walkVertex_zero W₂)
      exact hv hadj1 hadj2
    · let j := i - W₁.length
      have hj1 : 1 ≤ j := by omega
      have hjlt : j < W₂.length := by omega
      have hi_eq : i = W₁.length + j := by omega
      have hi_sub : i - 1 = W₁.length + (j - 1) := by omega
      rw [hi_sub, hi_eq, Nat.add_assoc,
        walkVertex_comp_right (j := j - 1) W₁ W₂ (by omega),
        walkVertex_comp_right (j := j) W₁ W₂ (by omega),
        walkVertex_comp_right (j := j + 1) W₁ W₂ (by omega)]
      by_cases hvw : v = w
      · have hnot := (mem_walkObstructionFinset_of_eq hvw W₂).not.mp
          (by rw [isHWalk_iff.mp hW₂]; exact Finset.notMem_empty j)
        have hv_succ₂ : walkVertex W₂ (succMod W₂.length j) = walkVertex W₂ (j + 1) := by
          rw [succMod_def]
          split_ifs with hlast₂
          · rw [walkVertex_zero, hlast₂, walkVertex_length, hvw]
          · rfl
        rw [predMod_eq_sub_one hj1, hv_succ₂] at hnot
        by_contra hno
        exact hnot ⟨hjlt, hno⟩
      · have hnot := (mem_walkObstructionFinset_of_ne hvw W₂).not.mp
          (by rw [isHWalk_iff.mp hW₂]; exact Finset.notMem_empty j)
        by_contra hno
        exact hnot ⟨hj1, hjlt, hno⟩

/-- The auxiliary reachability digraph `obstructionFreeReachDigraph D H ρ` on obstruction-free
vertices has transitive adjacency. -/
theorem isTransitive_obstructionFreeReachDigraph (D : Digraph V) (H : Digraph C) (ρ : V → V → C) :
    IsTrans _ (obstructionFreeReachDigraph D H ρ).Adj := by
  refine ⟨fun u v w ⟨W₁, hW₁⟩ ⟨W₂, hW₂⟩ ↦ ?_⟩
  refine ⟨W₁.comp W₂, ?_⟩
  by_cases huw : u.1 = w.1
  · ext i
    rw [mem_walkObstructionFinset_of_eq huw]
    simp only [Finset.notMem_empty, iff_false, not_and, not_not]
    intro hi
    have hn : 1 ≤ (W₁.comp W₂).length := by omega
    have hadj_prev : D.Adj (walkVertex (W₁.comp W₂) (predMod (W₁.comp W₂).length i))
        (walkVertex (W₁.comp W₂) i) := by
      by_cases hi0 : i = 0
      · subst hi0; rw [predMod_def]; simp only [↓reduceIte]
        have hlen : ((W₁.comp W₂).length - 1) + 1 = (W₁.comp W₂).length := Nat.sub_add_cancel hn
        have heq0 : walkVertex (W₁.comp W₂) 0 = walkVertex (W₁.comp W₂) (W₁.comp W₂).length := by
          rw [walkVertex_zero, walkVertex_length, huw]
        rw [heq0]; conv_rhs => rw [← hlen]
        exact walkVertex_adj_succ (W₁.comp W₂) (Nat.sub_lt hn Nat.zero_lt_one)
      · have hi1 : 1 ≤ i := by omega
        rw [predMod_eq_sub_one hi1]
        conv_rhs => rw [← Nat.sub_add_cancel hi1]
        exact walkVertex_adj_succ (W₁.comp W₂) (by omega)
    have hadj_next : D.Adj (walkVertex (W₁.comp W₂) i)
        (walkVertex (W₁.comp W₂) (succMod (W₁.comp W₂).length i)) := by
      by_cases hil : i + 1 = (W₁.comp W₂).length
      · rw [succMod_def]; simp only [hil, ↓reduceIte]
        have heq0 : walkVertex (W₁.comp W₂) 0 = walkVertex (W₁.comp W₂) (i + 1) := by
          rw [walkVertex_zero, hil, walkVertex_length, huw]
        rw [heq0]; exact walkVertex_adj_succ (W₁.comp W₂) hi
      · rw [succMod_eq_add_one (by omega)]; exact walkVertex_adj_succ (W₁.comp W₂) hi
    have hlenComp : (W₁.comp W₂).length = W₁.length + W₂.length := length_comp_eq W₁ W₂
    by_cases hilt : i < W₁.length
    · by_cases hi0 : i = 0
      · subst hi0
        by_cases hW₂zero : W₂.length = 0
        · have hvw : v.1 = w.1 := by
            calc v.1 = walkVertex W₂ 0 := (walkVertex_zero W₂).symm
              _ = walkVertex W₂ W₂.length := by rw [hW₂zero]
              _ = w.1 := walkVertex_length W₂
          have huv : u.1 = v.1 := huw.trans hvw.symm
          have hp₀ : predMod (W₁.comp W₂).length 0 = W₁.length - 1 := by
            rw [predMod_def]; simp only [↓reduceIte, hlenComp, hW₂zero, Nat.add_zero]
          have hv_next₀ : walkVertex (W₁.comp W₂) (succMod (W₁.comp W₂).length 0) =
              walkVertex W₁ 1 := by
            rw [succMod_def]
            split_ifs with hlen1
            · have hW₁_eq1 : W₁.length = 1 := by omega
              calc walkVertex (W₁.comp W₂) 0 = u.1 := walkVertex_zero _
                _ = v.1 := huv
                _ = walkVertex W₁ W₁.length := (walkVertex_length W₁).symm
                _ = walkVertex W₁ 1 := by rw [hW₁_eq1]
            · exact walkVertex_comp_left (i := 1) W₁ W₂ (by omega)
          rw [hp₀, walkVertex_comp_left (i := W₁.length - 1) W₁ W₂ (by omega), walkVertex_zero,
            hv_next₀]
          have hv_end : walkVertex W₁ (W₁.length - 1 + 1) = u.1 := by
            rw [Nat.sub_add_cancel hilt, walkVertex_length, ← huv]
          have hadj1 : D.Adj (walkVertex W₁ (W₁.length - 1)) u.1 :=
            walkVertex_adj_of_eq W₁ (by omega) hv_end
          have hadj2 : D.Adj u.1 (walkVertex W₁ 1) :=
            walkVertex_adj_of_start_eq W₁ hilt (walkVertex_zero W₁)
          exact u.2 hadj1 hadj2
        · have hW₂pos : 1 ≤ W₂.length := Nat.one_le_iff_ne_zero.mpr hW₂zero
          have hp : predMod (W₁.comp W₂).length 0 = W₁.length + (W₂.length - 1) := by
            rw [predMod_def]; simp only [↓reduceIte, hlenComp]; omega
          have hs : succMod (W₁.comp W₂).length 0 = 1 :=
            succMod_eq_add_one (by omega)
          rw [hp, walkVertex_comp_right (j := W₂.length - 1) W₁ W₂ (by omega), walkVertex_zero,
            hs, walkVertex_comp_left (i := 1) W₁ W₂ hilt]
          have hv_end : walkVertex W₂ (W₂.length - 1 + 1) = u.1 := by
            rw [Nat.sub_add_cancel hW₂pos, walkVertex_length, ← huw]
          have hadj1 : D.Adj (walkVertex W₂ (W₂.length - 1)) u.1 :=
            walkVertex_adj_of_eq W₂ (by omega) hv_end
          have hadj2 : D.Adj u.1 (walkVertex W₁ 1) :=
            walkVertex_adj_of_start_eq W₁ hilt (walkVertex_zero W₁)
          exact u.2 hadj1 hadj2
      · have hi1 : 1 ≤ i := Nat.one_le_iff_ne_zero.mpr hi0
        have hv_next : walkVertex (W₁.comp W₂) (succMod (W₁.comp W₂).length i) =
            walkVertex W₁ (i + 1) := by
          rw [succMod_def]
          split_ifs with hlast
          · have hW₂0 : W₂.length = 0 := by omega
            have hv_end : walkVertex W₂ 0 = walkVertex W₂ W₂.length := by rw [hW₂0]
            have hvw : v.1 = w.1 := by
              calc v.1 = walkVertex W₂ 0 := (walkVertex_zero W₂).symm
                _ = walkVertex W₂ W₂.length := hv_end
                _ = w.1 := walkVertex_length W₂
            have hi1_eq : i + 1 = W₁.length := by omega
            calc walkVertex (W₁.comp W₂) 0 = u.1 := walkVertex_zero _
              _ = w.1 := huw
              _ = v.1 := hvw.symm
              _ = walkVertex W₁ W₁.length := (walkVertex_length W₁).symm
              _ = walkVertex W₁ (i + 1) := by rw [hi1_eq]
          · exact walkVertex_comp_left (i := i + 1) W₁ W₂ (Nat.succ_le_of_lt hilt)
        rw [predMod_eq_sub_one hi1,
          walkVertex_comp_left (i := i - 1) W₁ W₂ ((Nat.sub_le i 1).trans (le_of_lt hilt)),
          walkVertex_comp_left (i := i) W₁ W₂ (le_of_lt hilt), hv_next]
        by_cases huv : u.1 = v.1
        · have hnot := (mem_walkObstructionFinset_of_eq huv W₁).not.mp
            (by rw [isHWalk_iff.mp hW₁]; exact Finset.notMem_empty i)
          have hv_succ₁ : walkVertex W₁ (succMod W₁.length i) = walkVertex W₁ (i + 1) := by
            rw [succMod_def]
            split_ifs with hlast₁
            · rw [walkVertex_zero, hlast₁, walkVertex_length, huv]
            · rfl
          rw [predMod_eq_sub_one hi1, hv_succ₁] at hnot
          by_contra hno
          exact hnot ⟨hilt, hno⟩
        · have hnot := (mem_walkObstructionFinset_of_ne huv W₁).not.mp
            (by rw [isHWalk_iff.mp hW₁]; exact Finset.notMem_empty i)
          by_contra hno
          exact hnot ⟨hi1, hilt, hno⟩
    · by_cases hieq : i = W₁.length
      · subst hieq
        by_cases hW₁zero : W₁.length = 0
        · have huv : u.1 = v.1 := by
            calc u.1 = walkVertex W₁ 0 := (walkVertex_zero W₁).symm
              _ = walkVertex W₁ W₁.length := by rw [hW₁zero]
              _ = v.1 := walkVertex_length W₁
          have hvw : v.1 = w.1 := huv.symm.trans huw
          have hW₂pos : 1 ≤ W₂.length := by omega
          have hp : predMod (W₁.comp W₂).length W₁.length = W₁.length + (W₂.length - 1) := by
            rw [predMod_def]; simp only [hW₁zero, ↓reduceIte, hlenComp]; omega
          have hv_next₀ : walkVertex (W₁.comp W₂) (succMod (W₁.comp W₂).length W₁.length) =
              walkVertex W₂ 1 := by
            rw [succMod_def]
            split_ifs with hlen1
            · have hW₂_eq1 : W₂.length = 1 := by omega
              calc walkVertex (W₁.comp W₂) 0 = u.1 := walkVertex_zero _
                _ = w.1 := huw
                _ = walkVertex W₂ W₂.length := (walkVertex_length W₂).symm
                _ = walkVertex W₂ 1 := by rw [hW₂_eq1]
            · exact walkVertex_comp_right (j := 1) W₁ W₂ (by omega)
          rw [hp, walkVertex_comp_right (j := W₂.length - 1) W₁ W₂ (by omega),
            walkVertex_comp_left (i := W₁.length) W₁ W₂ le_rfl, hv_next₀, walkVertex_length]
          have hv_end : walkVertex W₂ (W₂.length - 1 + 1) = v.1 := by
            rw [Nat.sub_add_cancel hW₂pos, walkVertex_length, ← hvw]
          have hadj1 : D.Adj (walkVertex W₂ (W₂.length - 1)) v.1 :=
            walkVertex_adj_of_eq W₂ (by omega) hv_end
          have hadj2 : D.Adj v.1 (walkVertex W₂ 1) :=
            walkVertex_adj_of_start_eq W₂ hW₂pos (walkVertex_zero W₂)
          exact v.2 hadj1 hadj2
        · have hW₁pos : 1 ≤ W₁.length := Nat.one_le_iff_ne_zero.mpr hW₁zero
          have hW₂pos : 1 ≤ W₂.length := by omega
          have hv_next : walkVertex (W₁.comp W₂) (succMod (W₁.comp W₂).length W₁.length) =
              walkVertex W₂ 1 := by
            rw [succMod_def]
            split_ifs with hlast
            · have hW₂_eq1 : W₂.length = 1 := by omega
              calc walkVertex (W₁.comp W₂) 0 = u.1 := walkVertex_zero _
                _ = w.1 := huw
                _ = walkVertex W₂ W₂.length := (walkVertex_length W₂).symm
                _ = walkVertex W₂ 1 := by rw [hW₂_eq1]
            · exact walkVertex_comp_right (j := 1) W₁ W₂ hW₂pos
          rw [predMod_eq_sub_one hW₁pos,
            walkVertex_comp_left (i := W₁.length - 1) W₁ W₂ (Nat.sub_le W₁.length 1),
            walkVertex_comp_left (i := W₁.length) W₁ W₂ le_rfl, hv_next, walkVertex_length]
          have hv_end : walkVertex W₁ (W₁.length - 1 + 1) = v.1 := by
            rw [Nat.sub_add_cancel hW₁pos, walkVertex_length]
          have hadj1 : D.Adj (walkVertex W₁ (W₁.length - 1)) v.1 :=
            walkVertex_adj_of_eq W₁ (by omega) hv_end
          have hadj2 : D.Adj v.1 (walkVertex W₂ 1) :=
            walkVertex_adj_of_start_eq W₂ hW₂pos (walkVertex_zero W₂)
          exact v.2 hadj1 hadj2
      · let j := i - W₁.length
        have hj1 : 1 ≤ j := by omega
        have hjlt : j < W₂.length := by omega
        have hi_eq : i = W₁.length + j := by omega
        have hp : predMod (W₁.comp W₂).length i = W₁.length + (j - 1) := by
          rw [predMod_eq_sub_one (by omega)]; omega
        by_cases hj_last : j + 1 = W₂.length
        · have hs : succMod (W₁.comp W₂).length i = 0 := by
            rw [succMod_def]; exact ite_eq_left (by omega)
          rw [hp, hs, hi_eq, walkVertex_comp_right (j := j - 1) W₁ W₂ (by omega),
            walkVertex_comp_right (j := j) W₁ W₂ (by omega), walkVertex_zero]
          have hv_end : walkVertex W₂ (j + 1) = u.1 := by
            rw [hj_last, walkVertex_length, ← huw]
          have hadj1 : D.Adj (walkVertex W₂ (j - 1)) (walkVertex W₂ j) := by
            conv_rhs => rw [← Nat.sub_add_cancel hj1]
            exact walkVertex_adj_succ W₂ (by omega)
          have hadj2 : D.Adj (walkVertex W₂ j) u.1 :=
            walkVertex_adj_of_eq W₂ hjlt hv_end
          by_cases hvw : v.1 = w.1
          · have hnot := (mem_walkObstructionFinset_of_eq hvw W₂).not.mp
              (by rw [isHWalk_iff.mp hW₂]; exact Finset.notMem_empty j)
            have hs₂ : succMod W₂.length j = 0 := by
              rw [succMod_def]; exact ite_eq_left hj_last
            have huv : u.1 = v.1 := huw.trans hvw.symm
            rw [predMod_eq_sub_one hj1, hs₂, walkVertex_zero] at hnot
            rw [huv]
            by_contra hno
            exact hnot ⟨hjlt, hno⟩
          · have hnot := (mem_walkObstructionFinset_of_ne hvw W₂).not.mp
              (by rw [isHWalk_iff.mp hW₂]; exact Finset.notMem_empty j)
            rw [hv_end] at hnot
            by_contra hno
            exact hnot ⟨hj1, hjlt, hno⟩
        · have hs : succMod (W₁.comp W₂).length i = W₁.length + (j + 1) := by
            rw [succMod_eq_add_one (by omega)]; omega
          rw [hp, hs, hi_eq, walkVertex_comp_right (j := j - 1) W₁ W₂ (by omega),
            walkVertex_comp_right (j := j) W₁ W₂ (by omega),
            walkVertex_comp_right (j := j + 1) W₁ W₂ (by omega)]
          by_cases hvw : v.1 = w.1
          · have hnot := (mem_walkObstructionFinset_of_eq hvw W₂).not.mp
              (by rw [isHWalk_iff.mp hW₂]; exact Finset.notMem_empty j)
            have hp₂ : predMod W₂.length j = j - 1 := by
              rw [predMod_def]; exact ite_eq_right_iff.mpr (fun _ ↦ by omega)
            have hs₂ : succMod W₂.length j = j + 1 := by
              rw [succMod_def]; exact ite_eq_right_iff.mpr (fun _ ↦ by omega)
            rw [hp₂, hs₂] at hnot
            by_contra hno
            exact hnot ⟨hjlt, hno⟩
          · have hnot := (mem_walkObstructionFinset_of_ne hvw W₂).not.mp
              (by rw [isHWalk_iff.mp hW₂]; exact Finset.notMem_empty j)
            by_contra hno
            exact hnot ⟨hj1, hjlt, hno⟩
  · exact hW₁.comp_of_ne_of_isObstructionFree huw v.2 hW₂

/-- If every vertex `x` admits an `xw`-`H`-walk to an obstruction-free vertex `w` and
`obstructionFreeReachDigraph D H ρ` admits a pairwise kernel `K₀`, then `Subtype.val '' K₀` is a
kernel by `H`-walks in `D`. -/
theorem isHKernelByWalks_of_obstructionFree_pairwiseKernel {D : Digraph V} {H : Digraph C}
    {ρ : V → V → C}
    (hreach : ∀ x : V, ∃ w : V, IsObstructionFree D H ρ w ∧
      ∃ W : ArrowWalk D.AdjHom x w, IsHWalk H ρ W)
    {K₀ : Set {w : V // IsObstructionFree D H ρ w}}
    (hK₀ : (obstructionFreeReachDigraph D H ρ).IsPairwiseKernel K₀) :
    IsHKernelByWalks D H ρ (Subtype.val '' K₀) := by
  refine ⟨⟨le_rfl, fun u ⟨u', hu', hu_eq⟩ v ⟨v', hv', hv_eq⟩ huv W ↦ ?_⟩, ⟨le_rfl, fun x hx ↦ ?_⟩⟩
  · subst hu_eq; subst hv_eq
    rw [hLength_of_ne H ρ huv]
    by_contra hlt
    have hzero : (walkObstructionFinset H ρ W).card = 0 := by omega
    exact hK₀.isPairwiseIndep hu' hv' (fun h ↦ huv (congrArg Subtype.val h))
      ⟨W, isHWalk_iff.mpr (Finset.card_eq_zero.mp hzero)⟩
  · by_cases hx_obs : IsObstructionFree D H ρ x
    · have hxK₀ : (⟨x, hx_obs⟩ : {w : V // IsObstructionFree D H ρ w}) ∉ K₀ :=
        fun hm ↦ hx ⟨⟨x, hx_obs⟩, hm, rfl⟩
      obtain ⟨w', hw'K₀, W, hW⟩ := hK₀.isAbsorbent hxK₀
      have hxw : x ≠ w'.1 := fun heq ↦ hx ⟨w', hw'K₀, heq.symm⟩
      refine ⟨w'.1, ⟨w', hw'K₀, rfl⟩, W, ?_⟩
      rw [hW.hLength_eq_one_of_ne hxw]
    · obtain ⟨z, hz_obs, W₁, hW₁⟩ := hreach x
      by_cases hzK₀ : (⟨z, hz_obs⟩ : {w : V // IsObstructionFree D H ρ w}) ∈ K₀
      · have hxz : x ≠ z := fun heq ↦ hx ⟨⟨z, hz_obs⟩, hzK₀, heq.symm⟩
        refine ⟨z, ⟨⟨z, hz_obs⟩, hzK₀, rfl⟩, W₁, ?_⟩
        rw [hW₁.hLength_eq_one_of_ne hxz]
      · obtain ⟨w', hw'K₀, W₂, hW₂⟩ := hK₀.isAbsorbent hzK₀
        have hxw : x ≠ w'.1 := fun heq ↦ hx ⟨w', hw'K₀, heq.symm⟩
        have hW₁₂ := hW₁.comp_of_ne_of_isObstructionFree hxw hz_obs hW₂
        refine ⟨w'.1, ⟨w', hw'K₀, rfl⟩, W₁.comp W₂, ?_⟩
        rw [hW₁₂.hLength_eq_one_of_ne hxw]

/-- If `D` is a finite `H`-colored digraph such that for every vertex `x ∈ V(D)` there exists an
`xw`-`H`-walk to some obstruction-free vertex `w` in `D`, then `D` admits a kernel by `H`-walks. -/
theorem exists_isHKernelByWalks_of_forall_exists_obstructionFree_hWalk [Finite V]
    {D : Digraph V} {H : Digraph C} {ρ : V → V → C}
    (hreach : ∀ x : V, ∃ w : V, IsObstructionFree D H ρ w ∧
      ∃ W : ArrowWalk D.AdjHom x w, IsHWalk H ρ W) :
    ∃ K : Set V, IsHKernelByWalks D H ρ K := by
  obtain ⟨K₀, hK₀⟩ :=
    Digraph.exists_isPairwiseKernel_of_isTrans (isTransitive_obstructionFreeReachDigraph D H ρ)
  exact ⟨Subtype.val '' K₀, isHKernelByWalks_of_obstructionFree_pairwiseKernel hreach hK₀⟩

/-- If `D` is a finite `C`-colored digraph such that for every vertex `x`, there exist `w`, `c`,
and an `xw`-walk `W` all of whose arcs have color `c` where every arc incident to `w` has color
`c`, then `D` admits a kernel by monochromatic paths. -/
theorem exists_isKernelByMonochromaticPaths_of_forall_exists_walk [Finite V]
    {D : Digraph V} {ρ : V → V → C}
    (hreach : ∀ x : V, ∃ (w : V) (c : C) (W : ArrowWalk D.AdjHom x w),
      (∀ i < W.length, ρ (walkVertex W i) (walkVertex W (i + 1)) = c) ∧
      ∀ u v : V, D.Adj u v → (u = w ∨ v = w) → ρ u v = c) :
    ∃ K : Set V, IsKernelByMonochromaticPaths D ρ K := by
  have hex : ∃ K : Set V, IsHKernelByWalks D (monochromaticDigraph C) ρ K := by
    refine exists_isHKernelByWalks_of_forall_exists_obstructionFree_hWalk fun x ↦ ?_
    obtain ⟨w, c, W, hW, hc⟩ := hreach x
    refine ⟨w, fun u v huw hwv ↦ ?_, W,
      isMonochromaticWalk_iff_forall_eq.mpr fun i hi j hj ↦ (hW i hi).trans (hW j hj).symm⟩
    exact (hc u w huw (.inr rfl)).trans (hc w v hwv (.inl rfl)).symm
  obtain ⟨K, hK⟩ := hex
  exact ⟨K, isHKernelByWalks_monochromatic_iff_isKernelByMonochromaticPaths.mp hK⟩

/-- If `D` is a finite `C`-colored digraph such that for every vertex `x`, there exist `w` and an
alternating `xw`-walk (`IsAlternatingWalk ρ W`) where incoming and outgoing arcs at `w` have no
colors in common, then `D` admits a kernel by alternating walks. -/
theorem exists_isKernelByAlternatingWalks_of_forall_exists_walk [Finite V]
    {D : Digraph V} {ρ : V → V → C}
    (hreach : ∀ x : V, ∃ (w : V) (W : ArrowWalk D.AdjHom x w),
      IsAlternatingWalk ρ W ∧ ∀ u v : V, D.Adj u w → D.Adj w v → ρ u w ≠ ρ w v) :
    ∃ K : Set V, IsKernelByAlternatingWalks D ρ K := by
  obtain ⟨K, hK⟩ := exists_isHKernelByWalks_of_forall_exists_obstructionFree_hWalk
    (H := alternatingDigraph C) fun x ↦
      let ⟨w, W, hW, halt⟩ := hreach x
      ⟨w, halt, W, hW⟩
  exact ⟨K, isHKernelByWalks_alternating_iff_isKernelByAlternatingWalks.mp hK⟩

end ObstructionFreeKernel

end Papers.arxiv_2105_00044
