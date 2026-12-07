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

public import Papers.arxiv_2105_00044.Defs
import Papers.arxiv_2105_00044.WalkObstructions
import Papers.arxiv_2105_00044.FirstResults
import Papers.arxiv_2105_00044.MainResults

/-!
# Section 5 Consequences: Existence Theorems for $(k, l, H)$- and $(k, H)$-Kernels by Walks

This module formalizes all five main existence theorems of Section 5 of Hortensia
Galeana-Sánchez and Miguel Tecpa-Galván, *On $(k,l,H)$-kernels by walks and the $H$-class
digraph* (`arXiv:2105.00044v2`), together with concrete finite non-vacuity and sharpness
witnesses:

1. **Theorem 5.1 (line 510)**:
   `exists_isKLHKernelByWalks_of_outClassNeighborSet_eq_empty` — if $\mathscr{F}$ is a
   walk-preservative $H$-class partition of $A(D)$ and $C_{\mathscr{F}}(D)$ has a
   $(k, l)$-kernel $\mathcal{S}$ ($k \geq 2$, $l \geq 1$) with $N^{+}(\mathcal{S}) = \emptyset$,
   then $D$ admits a $(k, l + 1, H)$-kernel by walks.
2. **Theorem 5.2 (`\label{propgird}`)**:
   `exists_isKLHKernelByWalks_of_isStronglyConnected_of_girth` — if $D$ is strongly connected,
   $\mathscr{F}$ is a walk-preservative $H$-class partition of $A(D)$, and $C_{\mathscr{F}}(D)$
   has a $(k, l)$-kernel $\mathcal{S}$ satisfying the cycle-length condition (a) and the
   in-neighborhood condition (b), then $D$ admits a $(k, l + 1, H)$-kernel by walks.
3. **Theorem 5.3 (`\label{corunilat}`)**:
   `exists_isKLHKernelByWalks_pred_succ_of_forall_isUnilateral` — if $\mathscr{F}$ is a
   walk-preservative $H$-class partition of $A(D)$ such that every $D\langle F \rangle$
   ($F \in \mathscr{F}$) is unilateral and sink-free, and $C_{\mathscr{F}}(D)$ has a
   $(k, l)$-kernel ($k \geq 3$, $l \geq 1$), then $D$ admits a $(k - 1, l + 1, H)$-kernel by
   walks.
4. **Theorem 5.4 (`\label{Teostrong}`)**:
   `exists_isKLHKernelByWalks_of_forall_isStronglyConnected` — if every $D\langle F \rangle$
   ($F \in \mathscr{F}$) is strongly connected, then for every $k \geq 2$ and $l \geq k + 1$,
   $D$ admits a $(k, l, H)$-kernel by walks.
5. **Theorem 5.5 (`\label{teostrong2}`)**:
   `exists_isKHKernelByWalks_of_forall_isStronglyConnected_obstructionFree` — if every
   $D\langle F \rangle$ ($F \in \mathscr{F}$) is strongly connected and contains an
   obstruction-free vertex in $D$, then for every $k \geq 2$, $D$ admits a $(k, H)$-kernel by
   walks.
6. **Non-vacuity and sharpness witnesses**:
   `proposition4_4_counterexample` (9-vertex finite counterexample showing Proposition 4.4 fails
   without `IsWalkPreservative D ℱ`) and `sectionFive_nonvacuity_witness` (8-vertex finite
   non-trivial $H$-colored digraph jointly satisfying all hypotheses of Theorems 5.4 and 5.5).

## Main declarations

- `exists_isKLHKernelByWalks_of_outClassNeighborSet_eq_empty`
- `exists_isKLHKernelByWalks_of_isStronglyConnected_of_girth`
- `exists_isKLHKernelByWalks_pred_succ_of_forall_isUnilateral`
- `exists_isKLHKernelByWalks_of_forall_isStronglyConnected`
- `exists_isKHKernelByWalks_of_forall_isStronglyConnected_obstructionFree`
- `proposition4_4_counterexample`, `sectionFive_nonvacuity_witness`

## Source correspondence

- `main.tex` (`arXiv:2105.00044v2`, Section 5, lines 506–560):
  - Theorem 5.1 (lines 510–515): `exists_isKLHKernelByWalks_of_outClassNeighborSet_eq_empty`
  - `\label{propgird}` (Theorem 5.2, lines 518–529):
    `exists_isKLHKernelByWalks_of_isStronglyConnected_of_girth`
  - `\label{corunilat}` (Theorem 5.3, lines 532–539):
    `exists_isKLHKernelByWalks_pred_succ_of_forall_isUnilateral`
  - `\label{Teostrong}` (Theorem 5.4, lines 542–550):
    `exists_isKLHKernelByWalks_of_forall_isStronglyConnected`
  - `\label{teostrong2}` (Theorem 5.5, lines 554–559):
    `exists_isKHKernelByWalks_of_forall_isStronglyConnected_obstructionFree`

## Formalization notes

- `proposition4_4_counterexample` witnesses the necessity of `IsWalkPreservative D ℱ` in
  Proposition 4.4 (`\label{propstrong2}`, lines 473–476; proof line 488) on a 9-vertex loopless
  digraph without isolated vertices (see `Papers/arxiv-2105.00044/README.md`
  `## Formalization Notes`).
- Theorem 5.1 (lines 510–512) states the $(k, l + 1, H)$-kernel conclusion proved in
  `exists_isKLHKernelByWalks_of_outClassNeighborSet_eq_empty` (matching Proposition 4.2,
  `\label{emptyoutneighborhood}`); the two-sentence proof prose on line 514 has a typographical
  omission writing "$(k, l, H)$-kernel by walks" instead of "$(k, l + 1, H)$-kernel by walks".
-/

public section

open Finset Function Relation TauCeti

namespace Papers.arxiv_2105_00044

/-! ### 1. Section 5 Existence Theorems (Theorems 5.1–5.5) -/
section SectionFiveTheorems
variable {V C : Type*}

private theorem lift_arcInduce_reflTransGen_nonIsolated {D : Digraph V} {H : Digraph C}
    {ρ : V → V → C} {ℱ : Set (Set (V × V))} (hℱ : IsHClassPartition D H ρ ℱ) (F : ℱ)
    {p q : D.arcSpanVerts F.1} (hr : ReflTransGen (D.arcInduce F.1).Adj p q)
    (hp : p.1 ∈ D.nonIsolatedSet) (hq : q.1 ∈ D.nonIsolatedSet)
    (hp' : (⟨p.1, hp⟩ : D.nonIsolatedSet) ∈
      (D.induce D.nonIsolatedSet).arcSpanVerts ((hClassDigraphNonIsolatedIso hℱ).symm F).1)
    (hq' : (⟨q.1, hq⟩ : D.nonIsolatedSet) ∈
      (D.induce D.nonIsolatedSet).arcSpanVerts ((hClassDigraphNonIsolatedIso hℱ).symm F).1) :
    ReflTransGen ((D.induce D.nonIsolatedSet).arcInduce
        ((hClassDigraphNonIsolatedIso hℱ).symm F).1).Adj
      ⟨⟨p.1, hp⟩, hp'⟩ ⟨⟨q.1, hq⟩, hq'⟩ := by
  induction hr with
  | refl => exact .refl
  | @tail x y _ hxy ih =>
    have hx_noniso : x.1 ∈ D.nonIsolatedSet :=
      Digraph.arcSpanVerts_subset_nonIsolatedSet D F.1 (Digraph.mem_arcSpanVerts_left hxy.1 hxy.2)
    have hx_span' : (⟨x.1, hx_noniso⟩ : D.nonIsolatedSet) ∈
        (D.induce D.nonIsolatedSet).arcSpanVerts ((hClassDigraphNonIsolatedIso hℱ).symm F).1 :=
      Digraph.mem_arcSpanVerts_iff.mpr
        ⟨⟨y.1, hq⟩, .inl ⟨Digraph.induce_adj.mpr hxy.1, hxy.2⟩⟩
    exact (ih hx_noniso hx_span').tail ⟨Digraph.induce_adj.mpr hxy.1, hxy.2⟩

private theorem isSinkFree_arcInduce_of_isStronglyConnected {D : Digraph V} {H : Digraph C}
    {ρ : V → V → C} {ℱ : Set (Set (V × V))}
    (hℱ : IsHClassPartition D H ρ ℱ) (F : ℱ)
    (hsc : (D.arcInduce F.1).IsStronglyConnected) :
    (D.arcInduce F.1).IsSinkFree := by
  rw [Digraph.isSinkFree_iff]
  intro a
  obtain ⟨⟨u, v⟩, huvF⟩ := hℱ.2.1 F.1 F.2
  have hadj_uv : D.Adj u v := hℱ.1 F.1 F.2 huvF
  have huF : u ∈ D.arcSpanVerts F.1 := Digraph.mem_arcSpanVerts_left hadj_uv huvF
  have hvF : v ∈ D.arcSpanVerts F.1 := Digraph.mem_arcSpanVerts_right hadj_uv huvF
  have hab_ind : (D.arcInduce F.1).Adj ⟨u, huF⟩ ⟨v, hvF⟩ := ⟨hadj_uv, huvF⟩
  by_cases hau : a = ⟨u, huF⟩
  · exact ⟨⟨v, hvF⟩, hau ▸ hab_ind⟩
  · rcases (hsc.reflTransGen a ⟨u, huF⟩).cases_head with rfl | ⟨y, hxy, _⟩
    · exact (hau rfl).elim
    · exact ⟨y, hxy⟩

private theorem isHWalk_of_forall_mem_class {D : Digraph V} {H : Digraph C} {ρ : V → V → C}
    {ℱ : Set (Set (V × V))} (hℱ : IsHClassPartition D H ρ ℱ) (F : ℱ)
    {s t : V} (W : ArrowWalk D.AdjHom s t)
    (hW : ∀ i < W.length, (walkVertex W i, walkVertex W (i + 1)) ∈ F.1) :
    IsHWalk H ρ W := by
  ext i
  by_cases hst : s = t
  · rw [mem_walkObstructionFinset_of_eq hst W]
    simp only [Finset.notMem_empty, iff_false, not_and, not_not]
    intro hi
    have hlen : 1 ≤ W.length := by omega
    have hprev : D.Adj (walkVertex W (predMod W.length i)) (walkVertex W i) ∧
        (walkVertex W (predMod W.length i), walkVertex W i) ∈ F.1 := by
      rw [predMod_def]
      split_ifs with hi0
      · subst hi0
        have hi_sub_lt : W.length - 1 < W.length := Nat.sub_lt hlen Nat.zero_lt_one
        have hsub1 : W.length - 1 + 1 = W.length := Nat.sub_add_cancel hlen
        have h0_eq_len : walkVertex W 0 = walkVertex W W.length := by
          rw [walkVertex_zero, walkVertex_length, hst]
        rw [h0_eq_len]
        have ha := walkVertex_adj_succ W hi_sub_lt
        have hm := hW (W.length - 1) hi_sub_lt
        rw [hsub1] at ha hm
        exact ⟨ha, hm⟩
      · have hi1 : 1 ≤ i := Nat.one_le_iff_ne_zero.mpr hi0
        have hsub1 : i - 1 + 1 = i := Nat.sub_add_cancel hi1
        have ha := walkVertex_adj_succ W (by omega : i - 1 < W.length)
        have hm := hW (i - 1) (by omega : i - 1 < W.length)
        rw [hsub1] at ha hm
        exact ⟨ha, hm⟩
    have hnext : D.Adj (walkVertex W i) (walkVertex W (succMod W.length i)) ∧
        (walkVertex W i, walkVertex W (succMod W.length i)) ∈ F.1 := by
      rw [succMod_def]
      split_ifs with hlast
      · have h0_eq_len : walkVertex W 0 = walkVertex W (i + 1) := by
          rw [walkVertex_zero, hlast, walkVertex_length, hst]
        rw [h0_eq_len]
        exact ⟨walkVertex_adj_succ W hi, hW i hi⟩
      · exact ⟨walkVertex_adj_succ W hi, hW i hi⟩
    exact (hℱ.2.2.2.2 hprev.1 hnext.1).mpr ⟨F.1, F.2, hprev.2, hnext.2⟩
  · rw [mem_walkObstructionFinset_of_ne hst W]
    simp only [Finset.notMem_empty, iff_false, not_and, not_not]
    intro hi1 hilt
    have hadj1 : D.Adj (walkVertex W (i - 1)) (walkVertex W i) := by
      have ha := walkVertex_adj_succ W (by omega : i - 1 < W.length)
      have hsub1 : i - 1 + 1 = i := Nat.sub_add_cancel hi1
      rwa [hsub1] at ha
    have hmem1 : (walkVertex W (i - 1), walkVertex W i) ∈ F.1 := by
      have hm := hW (i - 1) (by omega : i - 1 < W.length)
      have hsub1 : i - 1 + 1 = i := Nat.sub_add_cancel hi1
      rwa [hsub1] at hm
    exact (hℱ.2.2.2.2 hadj1 (walkVertex_adj_succ W hilt)).mpr ⟨F.1, F.2, hmem1, hW i hilt⟩

private theorem exists_hWalk_of_arcInduce_reflTransGen {D : Digraph V}
    {ℱ : Set (Set (V × V))} (F : ℱ)
    {p q : D.arcSpanVerts F.1} (hr : ReflTransGen (D.arcInduce F.1).Adj p q) :
    ∃ W : ArrowWalk D.AdjHom p.1 q.1,
      ∀ i < W.length, (walkVertex W i, walkVertex W (i + 1)) ∈ F.1 := by
  induction hr with
  | refl =>
    exact ⟨ArrowWalk.nil p.1, fun i hi ↦ by simp at hi⟩
  | @tail x y _ hxy ih =>
    obtain ⟨W₀, hW₀⟩ := ih
    refine ⟨ArrowWalk.cons W₀ ⟨hxy.1⟩, fun i hi ↦ ?_⟩
    by_cases hilt : i < W₀.length
    · rw [walkVertex_cons_of_le W₀ ⟨hxy.1⟩ (le_of_lt hilt),
        walkVertex_cons_of_le W₀ ⟨hxy.1⟩ (Nat.succ_le_of_lt hilt)]
      exact hW₀ i hilt
    · have hieq : i = W₀.length := by
        change i < W₀.length + 1 at hi
        omega
      subst hieq
      have hv1 : walkVertex (ArrowWalk.cons W₀ ⟨hxy.1⟩) W₀.length = x.1 :=
        (walkVertex_cons_of_le W₀ ⟨hxy.1⟩ le_rfl).trans (walkVertex_length W₀)
      have hv2 : walkVertex (ArrowWalk.cons W₀ ⟨hxy.1⟩) (W₀.length + 1) = y.1 :=
        walkVertex_length (ArrowWalk.cons W₀ ⟨hxy.1⟩)
      rw [hv1, hv2]
      exact hxy.2

/-- Let $D$ be a finite $H$-colored digraph, $\mathscr{F}$ a walk-preservative $H$-class partition
of $A(D)$, and $k, l \in \mathbb{N}$ with $k \geq 2$ and $l \geq 1$. If $\mathcal{S}$ is a
$(k, l)$-kernel in $C_{\mathscr{F}}(D)$ such that $N^{+}(\mathcal{S}) = \emptyset$, then $D$ has a
$(k, l + 1, H)$-kernel by walks. -/
theorem exists_isKLHKernelByWalks_of_outClassNeighborSet_eq_empty [Finite V] {D : Digraph V}
    {H : Digraph C} {ρ : V → V → C} {ℱ : Set (Set (V × V))} (hℱ : IsHClassPartition D H ρ ℱ)
    (hwp : IsWalkPreservative D ℱ) {k l : ℕ} (hk : 2 ≤ k) (hl : 1 ≤ l) {𝒮 : Set ℱ}
    (h𝒮 : (hClassDigraph D ℱ).IsKLKernel k l 𝒮) (hemp : outClassNeighborSet D ℱ 𝒮 = ∅) :
    ∃ K : Set V, IsKLHKernelByWalks D H ρ k (l + 1) K := by
  let D' := D.induce D.nonIsolatedSet
  let ρ' := restrictColor ρ D.nonIsolatedSet
  let ℱ' := nonIsolatedClassPartition D ℱ
  have hℱ' : IsHClassPartition D' H ρ' ℱ' := isHClassPartition_nonIsolatedClassPartition hℱ
  have hwp' : IsWalkPreservative D' ℱ' := hwp.nonIsolated hℱ
  let iso := hClassDigraphNonIsolatedIso hℱ
  let 𝒮' : Set ℱ' := iso.symm '' 𝒮
  have h𝒮' : (hClassDigraph D' ℱ').IsKLKernel k l 𝒮' :=
    (Digraph.Iso.isKLKernel_image_iff iso.symm).mpr h𝒮
  have hemp' : outClassNeighborSet D' ℱ' 𝒮' = ∅ := by
    ext G'
    simp only [mem_outClassNeighborSet_iff, Set.mem_empty_iff_false, iff_false, not_and,
      not_exists]
    intro hG'_not𝒮' F' ⟨F, hF𝒮, hF'_eq⟩ hadj'
    have hG_not𝒮 : iso G' ∉ 𝒮 := fun hmem ↦
      hG'_not𝒮' ⟨iso G', hmem, iso.symm_apply_apply G'⟩
    have hadj_FG : (hClassDigraph D ℱ).Adj F (iso G') := by
      have h1 := iso.map_rel_iff.mpr hadj'
      rw [← hF'_eq, iso.apply_symm_apply] at h1
      exact h1
    have hmem_empty : iso G' ∈ outClassNeighborSet D ℱ 𝒮 := ⟨hG_not𝒮, F, hF𝒮, hadj_FG⟩
    rw [hemp] at hmem_empty
    exact Set.notMem_empty (iso G') hmem_empty
  obtain ⟨K', hK'⟩ :=
    Digraph.exists_isPathKernel (D'.arcInduce (⋃₀ (Subtype.val '' 𝒮')))
  have hK'_klh : IsKLHKernelByWalks D' H ρ' k (l + 1) (Subtype.val '' K') :=
    isKLHKernelByWalks_succ_of_outClassNeighborSet_eq_empty
      Digraph.not_isIsolatedVertex_induce_nonIsolatedSet hℱ' hwp'
      h𝒮'.1.isPairwiseIndep h𝒮'.2 hemp' hk hK'
  exact ⟨(Subtype.val '' (Subtype.val '' K')) ∪ {x : V | D.IsIsolatedVertex x},
    isKLHKernelByWalks_union_isolated_of_induce hk (by omega) hK'_klh⟩

/-- Let $D$ be a finite strongly connected $H$-colored digraph and $\mathscr{F}$ a
walk-preservative $H$-class partition of $A(D)$ such that $C_{\mathscr{F}}(D)$ has a $(k, l)$-kernel
$\mathcal{S}$. If every non-loop cycle in $C_{\mathscr{F}}(D)$ has length at least $k$ and
$N^{-}_{\mathscr{F}}(x) \subseteq \mathcal{S}$ whenever $N_{\mathscr{F}}(x)$ meets both
$\mathcal{S}$ and $N^{+}(\mathcal{S})$, then $D$ has a $(k, l + 1, H)$-kernel by walks. -/
theorem exists_isKLHKernelByWalks_of_isStronglyConnected_of_girth [Finite V] {D : Digraph V}
    {H : Digraph C} {ρ : V → V → C} (hD : D.IsStronglyConnected) {ℱ : Set (Set (V × V))}
    (hℱ : IsHClassPartition D H ρ ℱ) (hwp : IsWalkPreservative D ℱ) {k l : ℕ} {𝒮 : Set ℱ}
    (h𝒮 : (hClassDigraph D ℱ).IsKLKernel k l 𝒮)
    (hgirth : ∀ L : List ℱ, (hClassDigraph D ℱ).IsDirectedCycle L → 2 ≤ L.length → k ≤ L.length)
    (hinc : ∀ x : V, (∃ F ∈ 𝒮, F.1 ∈ incClassSet ℱ x) →
      (∃ G ∈ outClassNeighborSet D ℱ 𝒮, G.1 ∈ incClassSet ℱ x) →
      ∀ F : ℱ, F.1 ∈ inClassSet ℱ x → F ∈ 𝒮) :
    ∃ K : Set V, IsKLHKernelByWalks D H ρ k (l + 1) K := by
  by_cases hH : IsHDigraph D H ρ
  · obtain ⟨K, hK⟩ := Digraph.exists_isPathKernel D
    exact ⟨K, hH.isKLHKernelByWalks_of_isPathKernel hK h𝒮.1.two_le (by omega)⟩
  · have hC_sc : (hClassDigraph D ℱ).IsStronglyConnected :=
      IsStronglyConnected.hClassDigraph hℱ hD
    have hℱ_nontriv : Nontrivial ℱ := by
      rw [nontrivial_iff]
      by_contra hnot
      push Not at hnot
      apply hH
      intro u v w huv hvw
      obtain ⟨F₁, ⟨hF₁, huvF₁⟩, -⟩ := hℱ.existsUnique_mem huv
      obtain ⟨F₂, ⟨hF₂, hvwF₂⟩, -⟩ := hℱ.existsUnique_mem hvw
      have hF_eq : (⟨F₁, hF₁⟩ : ℱ) = ⟨F₂, hF₂⟩ := hnot _ _
      have hF12 : F₁ = F₂ := congrArg Subtype.val hF_eq
      exact (hℱ.2.2.2.2 huv hvw).mpr ⟨F₁, hF₁, huvF₁, hF12 ▸ hvwF₂⟩
    have hsinks : (hClassDigraph D ℱ).IsLoopedSinkFree := by
      rw [Digraph.isLoopedSinkFree_iff]
      intro F
      obtain ⟨G, hGF⟩ := exists_ne F
      suffices hstep : ∀ {a : ℱ}, ReflTransGen (hClassDigraph D ℱ).Adj F a → F ≠ a →
          ∃ a' : ℱ, a' ≠ F ∧ (hClassDigraph D ℱ).Adj F a' from
        hstep (hC_sc.reflTransGen F G) hGF.symm
      intro a hr
      induction hr with
      | refl => intro h; exact (h rfl).elim
      | @tail x y hFx hxy ih =>
        intro hFy
        by_cases hxF : x = F
        · subst hxF; exact ⟨y, hFy.symm, hxy⟩
        · exact ih (Ne.symm hxF)
    exact exists_isKLHKernelByWalks_of_girth hℱ hwp h𝒮 hsinks hgirth hinc

/-- Let $D$ be a finite $H$-colored digraph and $\mathscr{F}$ a walk-preservative $H$-class
partition of $A(D)$ such that for every $F \in \mathscr{F}$, $D\langle F \rangle$ is unilateral
and has no sinks. If $C_{\mathscr{F}}(D)$ has a $(k, l)$-kernel for some $k \geq 3$ and $l \geq 1$,
then $D$ has a $(k - 1, l + 1, H)$-kernel by walks. -/
theorem exists_isKLHKernelByWalks_pred_succ_of_forall_isUnilateral [Finite V] {D : Digraph V}
    {H : Digraph C} {ρ : V → V → C} {ℱ : Set (Set (V × V))} (hℱ : IsHClassPartition D H ρ ℱ)
    (hwp : IsWalkPreservative D ℱ)
    (hunil : ∀ F : ℱ, (D.arcInduce F.1).IsUnilateral)
    (hsinks : ∀ F : ℱ, (D.arcInduce F.1).IsSinkFree)
    {k l : ℕ} (hk : 3 ≤ k) (hl : 1 ≤ l)
    (hex : ∃ 𝒮 : Set ℱ, (hClassDigraph D ℱ).IsKLKernel k l 𝒮) :
    ∃ K : Set V, IsKLHKernelByWalks D H ρ (k - 1) (l + 1) K := by
  obtain ⟨𝒮, h𝒮⟩ := hex
  let D' := D.induce D.nonIsolatedSet
  let ρ' := restrictColor ρ D.nonIsolatedSet
  let ℱ' := nonIsolatedClassPartition D ℱ
  have hℱ' : IsHClassPartition D' H ρ' ℱ' := isHClassPartition_nonIsolatedClassPartition hℱ
  have hwp' : IsWalkPreservative D' ℱ' := hwp.nonIsolated hℱ
  let iso := hClassDigraphNonIsolatedIso hℱ
  let 𝒮' : Set ℱ' := iso.symm '' 𝒮
  have h𝒮' : (hClassDigraph D' ℱ').IsKLKernel k l 𝒮' :=
    (Digraph.Iso.isKLKernel_image_iff iso.symm).mpr h𝒮
  have huni' : ∀ F' ∈ 𝒮',
      (D'.arcInduce F'.1).IsUnilateral ∧ (D'.arcInduce F'.1).IsSinkFree := by
    rintro _ ⟨F, _, rfl⟩
    refine ⟨?_, ?_⟩
    · intro a b hab
      have haF : a.1.1 ∈ D.arcSpanVerts F.1 := by
        obtain ⟨u, hau | hua⟩ := Digraph.mem_arcSpanVerts_iff.mp a.2
        · exact Digraph.mem_arcSpanVerts_left (Digraph.induce_adj.mp hau.1) hau.2
        · exact Digraph.mem_arcSpanVerts_right (Digraph.induce_adj.mp hua.1) hua.2
      have hbF : b.1.1 ∈ D.arcSpanVerts F.1 := by
        obtain ⟨u, hbu | hub⟩ := Digraph.mem_arcSpanVerts_iff.mp b.2
        · exact Digraph.mem_arcSpanVerts_left (Digraph.induce_adj.mp hbu.1) hbu.2
        · exact Digraph.mem_arcSpanVerts_right (Digraph.induce_adj.mp hub.1) hub.2
      have hne : (⟨a.1.1, haF⟩ : D.arcSpanVerts F.1) ≠ ⟨b.1.1, hbF⟩ :=
        fun h ↦ hab (Subtype.ext (Subtype.ext (congrArg (Subtype.val : D.arcSpanVerts F.1 → V) h)))
      rcases hunil F ⟨a.1.1, haF⟩ ⟨b.1.1, hbF⟩ hne with h1 | h2
      · exact .inl (lift_arcInduce_reflTransGen_nonIsolated hℱ F h1 a.1.2 b.1.2 a.2 b.2)
      · exact .inr (lift_arcInduce_reflTransGen_nonIsolated hℱ F h2 b.1.2 a.1.2 b.2 a.2)
    · rw [Digraph.isSinkFree_iff]
      intro a
      have haF : a.1.1 ∈ D.arcSpanVerts F.1 := by
        obtain ⟨u, hau | hua⟩ := Digraph.mem_arcSpanVerts_iff.mp a.2
        · exact Digraph.mem_arcSpanVerts_left (Digraph.induce_adj.mp hau.1) hau.2
        · exact Digraph.mem_arcSpanVerts_right (Digraph.induce_adj.mp hua.1) hua.2
      obtain ⟨y, hadj⟩ := Digraph.isSinkFree_iff.mp (hsinks F) ⟨a.1.1, haF⟩
      have hy_noniso : y.1 ∈ D.nonIsolatedSet :=
        Digraph.arcSpanVerts_subset_nonIsolatedSet D F.1
          (Digraph.mem_arcSpanVerts_right hadj.1 hadj.2)
      have hy_span' : (⟨y.1, hy_noniso⟩ : D.nonIsolatedSet) ∈
          D'.arcSpanVerts (iso.symm F).1 :=
        Digraph.mem_arcSpanVerts_iff.mpr
          ⟨a.1, .inr ⟨Digraph.induce_adj.mpr hadj.1, hadj.2⟩⟩
      exact ⟨⟨⟨y.1, hy_noniso⟩, hy_span'⟩, ⟨Digraph.induce_adj.mpr hadj.1, hadj.2⟩⟩
  obtain ⟨K', hK'⟩ :=
    Digraph.exists_isPathKernel (D'.arcInduce (⋃₀ (Subtype.val '' 𝒮')))
  have hK'_klh : IsKLHKernelByWalks D' H ρ' (k - 1) (l + 1) (Subtype.val '' K') :=
    isKLHKernelByWalks_pred_succ_of_forall_isUnilateral
      Digraph.not_isIsolatedVertex_induce_nonIsolatedSet hℱ' hwp' h𝒮' hk huni' hK'
  exact ⟨(Subtype.val '' (Subtype.val '' K')) ∪ {x : V | D.IsIsolatedVertex x},
    isKLHKernelByWalks_union_isolated_of_induce (by omega) (by omega) hK'_klh⟩

/-- Let $D$ be a finite $H$-colored digraph and $\mathscr{F}$ an $H$-class partition of $A(D)$.
If for every $F \in \mathscr{F}$ we have that $D\langle F \rangle$ is strongly connected, then for
every $k \geq 2$ and $l \geq k + 1$, $D$ has a $(k, l, H)$-kernel by walks. -/
theorem exists_isKLHKernelByWalks_of_forall_isStronglyConnected [Finite V]
    {D : Digraph V} {H : Digraph C} {ρ : V → V → C}
    {ℱ : Set (Set (V × V))} (hℱ : IsHClassPartition D H ρ ℱ)
    (hsc : ∀ F : ℱ, (D.arcInduce F.1).IsStronglyConnected)
    {k l : ℕ} (hk : 2 ≤ k) (hl : k + 1 ≤ l) :
    ∃ K : Set V, IsKLHKernelByWalks D H ρ k l K := by
  have hwp : IsWalkPreservative D ℱ :=
    isWalkPreservative_of_forall_isStronglyConnected (fun F hF ↦ hsc ⟨F, hF⟩)
  have hsym : (hClassDigraph D ℱ).IsSymmetric :=
    isSymmetric_hClassDigraph_of_forall_isStronglyConnected (fun F hF ↦ hsc ⟨F, hF⟩)
  obtain ⟨𝒮, h𝒮⟩ := isSymmetric_exists_klKernel hsym (k := k + 1) (l := l - 1) (by omega) (by omega)
  have hunil : ∀ F : ℱ, (D.arcInduce F.1).IsUnilateral := fun F ↦ (hsc F).isUnilateral
  have hsinks : ∀ F : ℱ, (D.arcInduce F.1).IsSinkFree :=
    fun F ↦ isSinkFree_arcInduce_of_isStronglyConnected hℱ F (hsc F)
  obtain ⟨K, hK⟩ := exists_isKLHKernelByWalks_pred_succ_of_forall_isUnilateral
    hℱ hwp hunil hsinks (k := k + 1) (l := l - 1) (by omega) (by omega) ⟨𝒮, h𝒮⟩
  have hk_eq : (k + 1) - 1 = k := by omega
  have hl_eq : (l - 1) + 1 = l := by omega
  rw [hk_eq, hl_eq] at hK
  exact ⟨K, hK⟩

/-- Let $D$ be a finite $H$-colored digraph and $\mathscr{F}$ an $H$-class partition of $A(D)$
such that for every $F \in \mathscr{F}$, $D\langle F \rangle$ is strongly connected and has an
obstruction-free vertex in $D$. Then for every $k \geq 2$, $D$ has a $(k, H)$-kernel by walks. -/
theorem exists_isKHKernelByWalks_of_forall_isStronglyConnected_obstructionFree [Finite V]
    {D : Digraph V} {H : Digraph C} {ρ : V → V → C} {ℱ : Set (Set (V × V))}
    (hℱ : IsHClassPartition D H ρ ℱ)
    (hsc : ∀ F : ℱ, (D.arcInduce F.1).IsStronglyConnected ∧
      ∃ z ∈ D.arcSpanVerts F.1, IsObstructionFree D H ρ z)
    {k : ℕ} (hk : 2 ≤ k) :
    ∃ K : Set V, IsKHKernelByWalks D H ρ k K := by
  by_cases hk2 : k = 2
  · subst hk2
    suffices h : ∃ K : Set V, IsHKernelByWalks D H ρ K by
      obtain ⟨K, hK⟩ := h
      exact ⟨K, le_rfl, hK⟩
    refine exists_isHKernelByWalks_of_forall_exists_obstructionFree_hWalk ?_
    intro u
    by_cases hiso : D.IsIsolatedVertex u
    · refine ⟨u, fun a b hau _ ↦ ((Digraph.isIsolatedVertex_iff.mp hiso a).2 hau).elim,
        ArrowWalk.nil u, ?_⟩
      ext i
      rw [mem_walkObstructionFinset_of_eq rfl (ArrowWalk.nil u)]
      simp
    · rw [Digraph.isIsolatedVertex_iff, not_forall] at hiso
      obtain ⟨v, hv⟩ := hiso
      by_cases huv : D.Adj u v
      · obtain ⟨F_set, ⟨hF_set, huvF⟩, -⟩ := hℱ.existsUnique_mem huv
        let F : ℱ := ⟨F_set, hF_set⟩
        obtain ⟨hF_sc, z, hzF, hz_obs⟩ := hsc F
        have huF : u ∈ D.arcSpanVerts F.1 := Digraph.mem_arcSpanVerts_left huv huvF
        obtain ⟨W₁, hW₁F⟩ := exists_hWalk_of_arcInduce_reflTransGen F
          (hF_sc.reflTransGen ⟨u, huF⟩ ⟨z, hzF⟩)
        exact ⟨z, hz_obs, W₁, isHWalk_of_forall_mem_class hℱ F W₁ hW₁F⟩
      · have hvu : D.Adj v u := Classical.byContradiction (fun h ↦ hv ⟨huv, h⟩)
        obtain ⟨F_set, ⟨hF_set, hvuF⟩, -⟩ := hℱ.existsUnique_mem hvu
        let F : ℱ := ⟨F_set, hF_set⟩
        obtain ⟨hF_sc, z, hzF, hz_obs⟩ := hsc F
        have huF : u ∈ D.arcSpanVerts F.1 := Digraph.mem_arcSpanVerts_right hvu hvuF
        obtain ⟨W₁, hW₁F⟩ := exists_hWalk_of_arcInduce_reflTransGen F
          (hF_sc.reflTransGen ⟨u, huF⟩ ⟨z, hzF⟩)
        exact ⟨z, hz_obs, W₁, isHWalk_of_forall_mem_class hℱ F W₁ hW₁F⟩
  · have hk3 : 3 ≤ k := by omega
    have hwp : IsWalkPreservative D ℱ :=
      isWalkPreservative_of_forall_isStronglyConnected (fun F hF ↦ (hsc ⟨F, hF⟩).1)
    have hsym : (hClassDigraph D ℱ).IsSymmetric :=
      isSymmetric_hClassDigraph_of_forall_isStronglyConnected (fun F hF ↦ (hsc ⟨F, hF⟩).1)
    obtain ⟨𝒮, h𝒮⟩ := (isSymmetric_exists_kKernel hsym (k := k - 1) (by omega)).2
    obtain ⟨K, hK⟩ := exists_isKLHKernelByWalks_succ_of_forall_isStronglyConnected_of_two_le
      hℱ hwp h𝒮.2 (by omega) (fun F _ ↦ hsc F)
    rw [show (k - 1) + 1 = k by omega, show (k - 1) - 1 + 1 = k - 1 by omega] at hK
    exact ⟨K, hk, hK⟩

end SectionFiveTheorems

/-! ### 2. Sharpness Counterexample for Proposition 4.4 and Section 5 Non-Vacuity Witness -/
section Witnesses

/-- On the 9-vertex loopless digraph `D` on `Fin 9` without isolated vertices, with classes
`F₁ = {(0, 1), (1, 2), (2, 0)}` (color `0`), `F₂ = {(3, 1), (5, 6), (7, 8)}` (color `2`), and
`F₃ = {(4, 2), (6, 7), (8, 5)}` (color `3`), where `H` on `Fin 4` has only the loop `(0, 0)`,
`𝒮 = {F₁}` is a `(3, 1)`-kernel of `C_ℱ(D)` such that `D⟨F₁⟩` is strongly connected and
`0 ∈ V(D⟨F₁⟩)` is obstruction-free in `D`, yet `ℱ` is not walk-preservative and `D` admits no
`(4, 2, H)`-kernel by walks (every walk on the alternating 4-cycle `5 → 6 → 7 → 8 → 5` violates
either `4`-independence or `2`-absorbency). -/
theorem proposition4_4_counterexample :
    ∃ (D : Digraph (Fin 9)) (H : Digraph (Fin 4)) (ρ : Fin 9 → Fin 9 → Fin 4)
      (ℱ : Set (Set (Fin 9 × Fin 9))) (𝒮 : Set ℱ),
      D.IsLoopless ∧
      (∀ v : Fin 9, ¬ D.IsIsolatedVertex v) ∧
      IsHClassPartition D H ρ ℱ ∧
      ¬ IsWalkPreservative D ℱ ∧
      (hClassDigraph D ℱ).IsKLKernel 3 1 𝒮 ∧
      (∀ F ∈ 𝒮, (D.arcInduce F.1).IsStronglyConnected ∧
        ∃ z ∈ D.arcSpanVerts F.1, IsObstructionFree D H ρ z) ∧
      ¬ ∃ K : Set (Fin 9), IsKLHKernelByWalks D H ρ 4 2 K := by
  let inF₁ : Fin 9 → Fin 9 → Bool := fun u v ↦
    (u == 0 && v == 1) || (u == 1 && v == 2) || (u == 2 && v == 0)
  let inF₂ : Fin 9 → Fin 9 → Bool := fun u v ↦
    (u == 3 && v == 1) || (u == 5 && v == 6) || (u == 7 && v == 8)
  let inF₃ : Fin 9 → Fin 9 → Bool := fun u v ↦
    (u == 4 && v == 2) || (u == 6 && v == 7) || (u == 8 && v == 5)
  let F₁ : Set (Fin 9 × Fin 9) := {e | inF₁ e.1 e.2 = true}
  let F₂ : Set (Fin 9 × Fin 9) := {e | inF₂ e.1 e.2 = true}
  let F₃ : Set (Fin 9 × Fin 9) := {e | inF₃ e.1 e.2 = true}
  let D : Digraph (Fin 9) := { Adj u v := (inF₁ u v || inF₂ u v || inF₃ u v) = true }
  let H : Digraph (Fin 4) := { Adj c₁ c₂ := (c₁ == 0 && c₂ == 0) = true }
  let ρ' : Fin 9 → Fin 9 → Fin 4 := fun u v ↦
    if inF₁ u v then 0 else if inF₂ u v then 2 else 3
  let ℱ : Set (Set (Fin 9 × Fin 9)) := {F₁, F₂, F₃}
  have hpart : IsHClassPartition D H ρ' ℱ := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro F hF ⟨u, v⟩ he
      rcases hF with rfl | rfl | rfl <;> change _ = true at he ⊢ <;>
        revert u v <;> decide
    · intro F hF; rcases hF with rfl | rfl | rfl
      · exact ⟨(0, 1), by decide⟩
      · exact ⟨(3, 1), by decide⟩
      · exact ⟨(4, 2), by decide⟩
    · intro A hA B hB hne
      rw [Set.disjoint_left]; intro ⟨u, v⟩ heA heB
      rcases hA with rfl | rfl | rfl <;> rcases hB with rfl | rfl | rfl <;>
        first | exact (hne rfl).elim |
          (change _ = true at heA heB; revert u v; decide)
    · ext ⟨u, v⟩
      simp only [ℱ, Set.sUnion_insert, Set.sUnion_singleton, Set.mem_union,
        Digraph.mem_arcSet_iff]
      change (inF₁ u v = true ∨ inF₂ u v = true ∨ inF₃ u v = true) ↔
        (inF₁ u v || inF₂ u v || inF₃ u v) = true
      revert u v; decide
    · intro u v w _ _
      constructor
      · intro hcol
        change (ρ' u v == 0 && ρ' v w == 0) = true at hcol
        have hall : ∀ a b c : Fin 9, (ρ' a b == 0 && ρ' b c == 0) = true →
            (inF₁ a b = true ∧ inF₁ b c = true) ∨
            (inF₂ a b = true ∧ inF₂ b c = true) ∨
            (inF₃ a b = true ∧ inF₃ b c = true) := by
          dsimp only [inF₁, inF₂, inF₃, ρ']
          decide
        rcases hall u v w hcol with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨F₁, .inl rfl, h1, h2⟩
        · exact ⟨F₂, .inr (.inl rfl), h1, h2⟩
        · exact ⟨F₃, .inr (.inr rfl), h1, h2⟩
      · rintro ⟨F, hF, h1, h2⟩
        have hall' : ∀ a b c : Fin 9,
            ((inF₁ a b = true ∧ inF₁ b c = true) ∨
             (inF₂ a b = true ∧ inF₂ b c = true) ∨
             (inF₃ a b = true ∧ inF₃ b c = true)) →
            (ρ' a b == 0 && ρ' b c == 0) = true := by
          dsimp only [inF₁, inF₂, inF₃, ρ']
          decide
        change (ρ' u v == 0 && ρ' v w == 0) = true
        refine hall' u v w ?_
        rcases hF with rfl | rfl | rfl
        · exact .inl ⟨h1, h2⟩
        · exact .inr (.inl ⟨h1, h2⟩)
        · exact .inr (.inr ⟨h1, h2⟩)
  let F₁' : ℱ := ⟨F₁, .inl rfl⟩
  let 𝒮 : Set ℱ := {F₁'}
  have hnot_wp : ¬ IsWalkPreservative D ℱ := by
    intro hwp
    have hadj23 : (hClassDigraph D ℱ).Adj ⟨F₂, .inr (.inl rfl)⟩ ⟨F₃, .inr (.inr rfl)⟩ :=
      ⟨5, 6, 7, by decide, by decide, by decide, by decide⟩
    have h3_span : (3 : Fin 9) ∈ D.arcSpanVerts F₂ :=
      Digraph.mem_arcSpanVerts_left (by decide : D.Adj 3 1) (by decide : ((3 : Fin 9), 1) ∈ F₂)
    obtain ⟨w, hw3, hreach⟩ := hwp hadj23 ⟨3, h3_span⟩
    have hw_eq31 : w.1 = 3 ∨ w.1 = 1 := by
      suffices h : ∀ {a b : D.arcSpanVerts F₂},
          ReflTransGen (D.arcInduce F₂).Adj a b → (a.1 = 3 ∨ a.1 = 1) → (b.1 = 3 ∨ b.1 = 1) from
        h hreach (.inl rfl)
      intro a b hr ha31
      induction hr with
      | refl => exact ha31
      | @tail x y _ hxy ih =>
        obtain ⟨_, hyF₂⟩ := Digraph.arcInduce_adj.mp hxy
        have hx31 : x.1 = 3 ∨ x.1 = 1 := ih
        change inF₂ x.1 y.1 = true at hyF₂
        have hallF₂ : ∀ a b : Fin 9, (a = 3 ∨ a = 1) → inF₂ a b = true → (b = 3 ∨ b = 1) := by
          dsimp only [inF₂]; decide
        exact hallF₂ x.1 y.1 hx31 hyF₂
    obtain ⟨y, hy | hy⟩ := Digraph.mem_arcSpanVerts_iff.mp hw3
    · have hwy : inF₃ w.1 y = true := hy.2
      have hallF₃ : ∀ a z : Fin 9, (a = 3 ∨ a = 1) → inF₃ a z = true → False := by
        dsimp only [inF₃]; decide
      exact hallF₃ w.1 y hw_eq31 hwy
    · have hyw : inF₃ y w.1 = true := hy.2
      have hallF₃' : ∀ a z : Fin 9, (a = 3 ∨ a = 1) → inF₃ z a = true → False := by
        dsimp only [inF₃]; decide
      exact hallF₃' w.1 y hw_eq31 hyw
  have h𝒮_kl : (hClassDigraph D ℱ).IsKLKernel 3 1 𝒮 := by
    refine ⟨⟨by omega, fun u hu v hv huv _ ↦ (huv (hu.trans hv.symm)).elim⟩,
      ⟨le_rfl, fun G hG_not𝒮 ↦ ?_⟩⟩
    refine ⟨F₁', rfl, ?_⟩
    rcases G with ⟨G_set, hG_mem⟩
    rcases hG_mem with rfl | rfl | rfl
    · exact (hG_not𝒮 rfl).elim
    · have hadj21 : (hClassDigraph D ℱ).Adj ⟨F₂, .inr (.inl rfl)⟩ F₁' :=
        ⟨3, 1, 2, by decide, by decide, by decide, by decide⟩
      exact ⟨ArrowWalk.cons (ArrowWalk.nil _) ⟨hadj21⟩, by simp⟩
    · have hadj31 : (hClassDigraph D ℱ).Adj ⟨F₃, .inr (.inr rfl)⟩ F₁' :=
        ⟨4, 2, 0, by decide, by decide, by decide, by decide⟩
      exact ⟨ArrowWalk.cons (ArrowWalk.nil _) ⟨hadj31⟩, by simp⟩
  have hsc : ∀ F ∈ 𝒮, (D.arcInduce F.1).IsStronglyConnected ∧
      ∃ z ∈ D.arcSpanVerts F.1, IsObstructionFree D H ρ' z := by
    rintro F rfl
    refine ⟨?_, 0, Digraph.mem_arcSpanVerts_left (by decide : D.Adj 0 1)
      (by decide : ((0 : Fin 9), 1) ∈ F₁), ?_⟩
    · intro a b
      have hallF₁L : ∀ x y : Fin 9, inF₁ x y = true → x = 0 ∨ x = 1 ∨ x = 2 := by
        dsimp only [inF₁]; decide
      have hallF₁R : ∀ x y : Fin 9, inF₁ y x = true → x = 0 ∨ x = 1 ∨ x = 2 := by
        dsimp only [inF₁]; decide
      have ha : a.1 = 0 ∨ a.1 = 1 ∨ a.1 = 2 := by
        obtain ⟨u, h | h⟩ := Digraph.mem_arcSpanVerts_iff.mp a.2
        · exact hallF₁L a.1 u h.2
        · exact hallF₁R a.1 u h.2
      have hb : b.1 = 0 ∨ b.1 = 1 ∨ b.1 = 2 := by
        obtain ⟨u, h | h⟩ := Digraph.mem_arcSpanVerts_iff.mp b.2
        · exact hallF₁L b.1 u h.2
        · exact hallF₁R b.1 u h.2
      have h0 : (0 : Fin 9) ∈ D.arcSpanVerts F₁ :=
        Digraph.mem_arcSpanVerts_left (by decide : D.Adj 0 1) (by decide : ((0 : Fin 9), 1) ∈ F₁)
      have h1 : (1 : Fin 9) ∈ D.arcSpanVerts F₁ :=
        Digraph.mem_arcSpanVerts_right (by decide : D.Adj 0 1) (by decide : ((0 : Fin 9), 1) ∈ F₁)
      have h2 : (2 : Fin 9) ∈ D.arcSpanVerts F₁ :=
        Digraph.mem_arcSpanVerts_right (by decide : D.Adj 1 2) (by decide : ((1 : Fin 9), 2) ∈ F₁)
      have hadj01 : (D.arcInduce F₁).Adj ⟨0, h0⟩ ⟨1, h1⟩ :=
        ⟨(by decide : D.Adj 0 1), (by decide : ((0 : Fin 9), 1) ∈ F₁)⟩
      have hadj12 : (D.arcInduce F₁).Adj ⟨1, h1⟩ ⟨2, h2⟩ :=
        ⟨(by decide : D.Adj 1 2), (by decide : ((1 : Fin 9), 2) ∈ F₁)⟩
      have hadj20 : (D.arcInduce F₁).Adj ⟨2, h2⟩ ⟨0, h0⟩ :=
        ⟨(by decide : D.Adj 2 0), (by decide : ((2 : Fin 9), 0) ∈ F₁)⟩
      have ha' : a = ⟨0, h0⟩ ∨ a = ⟨1, h1⟩ ∨ a = ⟨2, h2⟩ := by
        rcases ha with h | h | h
        · exact .inl (Subtype.ext h)
        · exact .inr (.inl (Subtype.ext h))
        · exact .inr (.inr (Subtype.ext h))
      have hb' : b = ⟨0, h0⟩ ∨ b = ⟨1, h1⟩ ∨ b = ⟨2, h2⟩ := by
        rcases hb with h | h | h
        · exact .inl (Subtype.ext h)
        · exact .inr (.inl (Subtype.ext h))
        · exact .inr (.inr (Subtype.ext h))
      rcases ha' with rfl | rfl | rfl <;> rcases hb' with rfl | rfl | rfl
      · exact .refl
      · exact .single hadj01
      · exact (ReflTransGen.single hadj01).tail hadj12
      · exact (ReflTransGen.single hadj12).tail hadj20
      · exact .refl
      · exact .single hadj12
      · exact .single hadj20
      · exact (ReflTransGen.single hadj20).tail hadj01
      · exact .refl
    · intro u w hu0 h0w
      change (inF₁ u 0 || inF₂ u 0 || inF₃ u 0) = true at hu0
      change (inF₁ 0 w || inF₂ 0 w || inF₃ 0 w) = true at h0w
      change (ρ' u 0 == 0 && ρ' 0 w == 0) = true
      have hall0 : ∀ a b : Fin 9,
          (inF₁ a 0 || inF₂ a 0 || inF₃ a 0) = true →
          (inF₁ 0 b || inF₂ 0 b || inF₃ 0 b) = true →
          (ρ' a 0 == 0 && ρ' 0 b == 0) = true := by
        dsimp only [inF₁, inF₂, inF₃, ρ']; decide
      exact hall0 u w hu0 h0w
  have hloopless : D.IsLoopless :=
    Digraph.isLoopless_iff.mpr (by dsimp only [D, inF₁, inF₂, inF₃]; decide)
  have hnoiso : ∀ v : Fin 9, ¬ D.IsIsolatedVertex v := by
    intro v hv
    simp only [Digraph.isIsolatedVertex_iff] at hv
    revert v hv
    dsimp only [D, inF₁, inF₂, inF₃]
    decide
  refine ⟨D, H, ρ', ℱ, 𝒮, hloopless, hnoiso, hpart, hnot_wp, h𝒮_kl, hsc, ?_⟩
  rintro ⟨K, ⟨_, hindep⟩, ⟨_, habs⟩⟩
  let inCycle : Fin 9 → Bool := fun x ↦ x == 5 || x == 6 || x == 7 || x == 8
  have hallIn : ∀ x : Fin 9, inCycle x = true → x = 5 ∨ x = 6 ∨ x = 7 ∨ x = 8 := by
    dsimp only [inCycle]; decide
  have h_no_exit : ∀ {a b : Fin 9}, ReflTransGen D.Adj a b →
      inCycle a = true → inCycle b = true := by
    intro a b hr ha
    induction hr with
    | refl => exact ha
    | @tail x y _ hxy ih =>
      have hx := ih
      change (inF₁ x y || inF₂ x y || inF₃ x y) = true at hxy
      have hallCyc : ∀ p q : Fin 9, inCycle p = true →
          (inF₁ p q || inF₂ p q || inF₃ p q) = true → inCycle q = true := by
        dsimp only [inCycle, inF₁, inF₂, inF₃]; decide
      exact hallCyc x y hx hxy
  have hK_meet : ∃ z : Fin 9, inCycle z = true ∧ z ∈ K := by
    by_cases h5K : (5 : Fin 9) ∈ K
    · exact ⟨5, by decide, h5K⟩
    · obtain ⟨y, hyK, W, _⟩ := habs h5K
      exact ⟨y, h_no_exit ((D.nonempty_arrowWalk_iff_reflTransGen).mp ⟨W⟩) (by decide), hyK⟩
  have h5_forbids : (5 : Fin 9) ∈ K → (6 : Fin 9) ∉ K ∧ (7 : Fin 9) ∉ K ∧ (8 : Fin 9) ∉ K := by
    intro h5K
    refine ⟨?_, ?_, ?_⟩
    · intro h6K
      let W56 : ArrowWalk D.AdjHom 5 6 :=
        ArrowWalk.cons (ArrowWalk.nil 5) ⟨(by decide : D.Adj 5 6)⟩
      have h56_ne : (5 : Fin 9) ≠ 6 := by decide
      have hk := hindep h5K h6K h56_ne W56
      have hle := hLength_le_length_of_ne H ρ' h56_ne W56
      change hLength H ρ' W56 ≤ 1 at hle
      omega
    · intro h7K
      let W57 : ArrowWalk D.AdjHom 5 7 :=
        ArrowWalk.cons (ArrowWalk.cons (ArrowWalk.nil 5) ⟨(by decide : D.Adj 5 6)⟩)
          ⟨(by decide : D.Adj 6 7)⟩
      have h57_ne : (5 : Fin 9) ≠ 7 := by decide
      have hk := hindep h5K h7K h57_ne W57
      have hle := hLength_le_length_of_ne H ρ' h57_ne W57
      change hLength H ρ' W57 ≤ 2 at hle
      omega
    · intro h8K
      let W58 : ArrowWalk D.AdjHom 5 8 :=
        ArrowWalk.cons
          (ArrowWalk.cons (ArrowWalk.cons (ArrowWalk.nil 5) ⟨(by decide : D.Adj 5 6)⟩)
            ⟨(by decide : D.Adj 6 7)⟩)
          ⟨(by decide : D.Adj 7 8)⟩
      have h58_ne : (5 : Fin 9) ≠ 8 := by decide
      have hk := hindep h5K h8K h58_ne W58
      have hle := hLength_le_length_of_ne H ρ' h58_ne W58
      change hLength H ρ' W58 ≤ 3 at hle
      omega
  have h6_forbids : (6 : Fin 9) ∈ K → (7 : Fin 9) ∉ K ∧ (8 : Fin 9) ∉ K ∧ (5 : Fin 9) ∉ K := by
    intro h6K
    refine ⟨?_, ?_, ?_⟩
    · intro h7K
      let W67 : ArrowWalk D.AdjHom 6 7 :=
        ArrowWalk.cons (ArrowWalk.nil 6) ⟨(by decide : D.Adj 6 7)⟩
      have h67_ne : (6 : Fin 9) ≠ 7 := by decide
      have hk := hindep h6K h7K h67_ne W67
      have hle := hLength_le_length_of_ne H ρ' h67_ne W67
      change hLength H ρ' W67 ≤ 1 at hle
      omega
    · intro h8K
      let W68 : ArrowWalk D.AdjHom 6 8 :=
        ArrowWalk.cons (ArrowWalk.cons (ArrowWalk.nil 6) ⟨(by decide : D.Adj 6 7)⟩)
          ⟨(by decide : D.Adj 7 8)⟩
      have h68_ne : (6 : Fin 9) ≠ 8 := by decide
      have hk := hindep h6K h8K h68_ne W68
      have hle := hLength_le_length_of_ne H ρ' h68_ne W68
      change hLength H ρ' W68 ≤ 2 at hle
      omega
    · intro h5K
      exact (h5_forbids h5K).1 h6K
  have h7_forbids : (7 : Fin 9) ∈ K → (8 : Fin 9) ∉ K ∧ (5 : Fin 9) ∉ K ∧ (6 : Fin 9) ∉ K := by
    intro h7K
    refine ⟨?_, ?_, ?_⟩
    · intro h8K
      let W78 : ArrowWalk D.AdjHom 7 8 :=
        ArrowWalk.cons (ArrowWalk.nil 7) ⟨(by decide : D.Adj 7 8)⟩
      have h78_ne : (7 : Fin 9) ≠ 8 := by decide
      have hk := hindep h7K h8K h78_ne W78
      have hle := hLength_le_length_of_ne H ρ' h78_ne W78
      change hLength H ρ' W78 ≤ 1 at hle
      omega
    · intro h5K
      exact (h5_forbids h5K).2.1 h7K
    · intro h6K
      exact (h6_forbids h6K).1 h7K
  have h8_forbids : (8 : Fin 9) ∈ K → (5 : Fin 9) ∉ K ∧ (6 : Fin 9) ∉ K ∧ (7 : Fin 9) ∉ K := by
    intro h8K
    refine ⟨fun h5K ↦ (h5_forbids h5K).2.2 h8K, fun h6K ↦ (h6_forbids h6K).2.1 h8K,
      fun h7K ↦ (h7_forbids h7K).1 h8K⟩
  have hcycle_no_abs : ∀ (a b c d : Fin 9),
      b ≠ a → c ≠ a → d ≠ a →
      (∀ y : Fin 9, D.Adj b y ↔ y = c) →
      (∀ y : Fin 9, D.Adj c y ↔ y = d) →
      (∀ y : Fin 9, D.Adj d y ↔ y = a) →
      ¬ H.Adj (ρ' b c) (ρ' c d) →
      ¬ H.Adj (ρ' c d) (ρ' d a) →
      ∀ W : ArrowWalk D.AdjHom b a, ¬ (hLength H ρ' W ≤ 2) := by
    intro a b c d hba hca hda hDb hDc hDd hno1 hno2 W hlen
    have hWlen : 3 ≤ W.length := by
      by_contra hlt3
      have hlen_cases : W.length = 0 ∨ W.length = 1 ∨ W.length = 2 := by omega
      rcases hlen_cases with h0 | h1 | h2
      · have hv0 : walkVertex W 0 = walkVertex W W.length := by rw [h0]
        exact hba ((walkVertex_zero W).symm.trans (hv0.trans (walkVertex_length W)))
      · have ha01 := walkVertex_adj_succ W (by omega : 0 < W.length)
        have hv0 : walkVertex W 0 = b := walkVertex_zero W
        have hv1 : walkVertex W 1 = a := by
          have heq : walkVertex W 1 = walkVertex W W.length := by rw [h1]
          exact heq.trans (walkVertex_length W)
        rw [hv0, hv1] at ha01
        exact hca ((hDb a).mp ha01).symm
      · have ha01 := walkVertex_adj_succ W (by omega : 0 < W.length)
        have ha12 := walkVertex_adj_succ W (by omega : 1 < W.length)
        have hv0 : walkVertex W 0 = b := walkVertex_zero W
        have hv2 : walkVertex W 2 = a := by
          have heq : walkVertex W 2 = walkVertex W W.length := by rw [h2]
          exact heq.trans (walkVertex_length W)
        rw [hv0] at ha01
        have hv1 : walkVertex W 1 = c := (hDb (walkVertex W 1)).mp ha01
        rw [hv1, hv2] at ha12
        exact hda ((hDc a).mp ha12).symm
    have hv0 : walkVertex W 0 = b := walkVertex_zero W
    have hv1 : walkVertex W 1 = c := by
      have ha := walkVertex_adj_succ W (by omega : 0 < W.length)
      rw [hv0] at ha
      exact (hDb (walkVertex W 1)).mp ha
    have hv2 : walkVertex W 2 = d := by
      have ha := walkVertex_adj_succ W (by omega : 1 < W.length)
      rw [hv1] at ha
      exact (hDc (walkVertex W 2)).mp ha
    have hv3 : walkVertex W 3 = a := by
      have ha := walkVertex_adj_succ W (by omega : 2 < W.length)
      rw [hv2] at ha
      exact (hDd (walkVertex W 3)).mp ha
    have hobs_1 : 1 ∈ walkObstructionFinset H ρ' W := by
      rw [mem_walkObstructionFinset_of_ne hba W]
      refine ⟨le_rfl, by omega, ?_⟩
      rw [hv0, hv1, hv2]; exact hno1
    have hobs_2 : 2 ∈ walkObstructionFinset H ρ' W := by
      rw [mem_walkObstructionFinset_of_ne hba W]
      refine ⟨by omega, by omega, ?_⟩
      rw [hv1, hv2, hv3]; exact hno2
    have hcard : 2 ≤ (walkObstructionFinset H ρ' W).card := by
      have hsub : ({1, 2} : Finset ℕ) ⊆ walkObstructionFinset H ρ' W := by
        intro m hm
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl <;> assumption
      calc 2 = ({1, 2} : Finset ℕ).card := by decide
        _ ≤ (walkObstructionFinset H ρ' W).card := Finset.card_le_card hsub
    rw [hLength_of_ne H ρ' hba W] at hlen
    omega
  have hD5 : ∀ y : Fin 9, D.Adj 5 y ↔ y = 6 := by intro y; revert y; decide
  have hD6 : ∀ y : Fin 9, D.Adj 6 y ↔ y = 7 := by intro y; revert y; decide
  have hD7 : ∀ y : Fin 9, D.Adj 7 y ↔ y = 8 := by intro y; revert y; decide
  have hD8 : ∀ y : Fin 9, D.Adj 8 y ↔ y = 5 := by intro y; revert y; decide
  obtain ⟨z, hz_in, hzK⟩ := hK_meet
  rcases hallIn z hz_in with rfl | rfl | rfl | rfl
  · obtain ⟨h6not, h7not, h8not⟩ := h5_forbids hzK
    obtain ⟨y, hyK, W, hWlen⟩ := habs h6not
    have hy_in := h_no_exit ((D.nonempty_arrowWalk_iff_reflTransGen).mp ⟨W⟩) (by decide)
    rcases hallIn y hy_in with rfl | rfl | rfl | rfl
    · exact hcycle_no_abs 5 6 7 8 (by decide) (by decide) (by decide)
        hD6 hD7 hD8 (by decide) (by decide) W hWlen
    · exact h6not hyK
    · exact h7not hyK
    · exact h8not hyK
  · obtain ⟨h7not, h8not, h5not⟩ := h6_forbids hzK
    obtain ⟨y, hyK, W, hWlen⟩ := habs h7not
    have hy_in := h_no_exit ((D.nonempty_arrowWalk_iff_reflTransGen).mp ⟨W⟩) (by decide)
    rcases hallIn y hy_in with rfl | rfl | rfl | rfl
    · exact h5not hyK
    · exact hcycle_no_abs 6 7 8 5 (by decide) (by decide) (by decide)
        hD7 hD8 hD5 (by decide) (by decide) W hWlen
    · exact h7not hyK
    · exact h8not hyK
  · obtain ⟨h8not, h5not, h6not⟩ := h7_forbids hzK
    obtain ⟨y, hyK, W, hWlen⟩ := habs h8not
    have hy_in := h_no_exit ((D.nonempty_arrowWalk_iff_reflTransGen).mp ⟨W⟩) (by decide)
    rcases hallIn y hy_in with rfl | rfl | rfl | rfl
    · exact h5not hyK
    · exact h6not hyK
    · exact hcycle_no_abs 7 8 5 6 (by decide) (by decide) (by decide)
        hD8 hD5 hD6 (by decide) (by decide) W hWlen
    · exact h8not hyK
  · obtain ⟨h5not, h6not, h7not⟩ := h8_forbids hzK
    obtain ⟨y, hyK, W, hWlen⟩ := habs h5not
    have hy_in := h_no_exit ((D.nonempty_arrowWalk_iff_reflTransGen).mp ⟨W⟩) (by decide)
    rcases hallIn y hy_in with rfl | rfl | rfl | rfl
    · exact h5not hyK
    · exact h6not hyK
    · exact h7not hyK
    · exact hcycle_no_abs 8 5 6 7 (by decide) (by decide) (by decide)
        hD5 hD6 hD7 (by decide) (by decide) W hWlen

/-- On the 8-vertex loopless digraph `D` on `Fin 8` partitioned into four directed 3-cycles
`F₀ = {(0, 1), (1, 4), (4, 0)}`, `F₁ = {(1, 2), (2, 5), (5, 1)}`,
`F₂ = {(2, 3), (3, 6), (6, 2)}`, and `F₃ = {(3, 0), (0, 7), (7, 3)}` colored by `0, 1, 2, 3`
respectively in `H = Digraph.ofArcSet {(0,0),(1,1),(2,2),(3,3)}`, every `D⟨Fᵢ⟩` is strongly
connected and contains an obstruction-free vertex `4 + i` in `D`, while `D` is not an
`H`-digraph (`(0, 1)` and `(1, 2)` have non-adjacent colors `0` and `1`). -/
theorem sectionFive_nonvacuity_witness :
    ∃ (D : Digraph (Fin 8)) (H : Digraph (Fin 4)) (ρ : Fin 8 → Fin 8 → Fin 4)
      (ℱ : Set (Set (Fin 8 × Fin 8))),
      D.IsLoopless ∧
      ¬ IsHDigraph D H ρ ∧
      IsHClassPartition D H ρ ℱ ∧
      (∀ F : ℱ, (D.arcInduce F.1).IsStronglyConnected ∧
        ∃ z ∈ D.arcSpanVerts F.1, IsObstructionFree D H ρ z) := by
  let inF₀ : Fin 8 → Fin 8 → Bool := fun u v ↦
    (u == 0 && v == 1) || (u == 1 && v == 4) || (u == 4 && v == 0)
  let inF₁ : Fin 8 → Fin 8 → Bool := fun u v ↦
    (u == 1 && v == 2) || (u == 2 && v == 5) || (u == 5 && v == 1)
  let inF₂ : Fin 8 → Fin 8 → Bool := fun u v ↦
    (u == 2 && v == 3) || (u == 3 && v == 6) || (u == 6 && v == 2)
  let inF₃ : Fin 8 → Fin 8 → Bool := fun u v ↦
    (u == 3 && v == 0) || (u == 0 && v == 7) || (u == 7 && v == 3)
  let F₀ : Set (Fin 8 × Fin 8) := {e | inF₀ e.1 e.2 = true}
  let F₁ : Set (Fin 8 × Fin 8) := {e | inF₁ e.1 e.2 = true}
  let F₂ : Set (Fin 8 × Fin 8) := {e | inF₂ e.1 e.2 = true}
  let F₃ : Set (Fin 8 × Fin 8) := {e | inF₃ e.1 e.2 = true}
  let D : Digraph (Fin 8) := { Adj u v := (inF₀ u v || inF₁ u v || inF₂ u v || inF₃ u v) = true }
  let H : Digraph (Fin 4) := { Adj c₁ c₂ := (c₁ == c₂) = true }
  let ρ : Fin 8 → Fin 8 → Fin 4 := fun u v ↦
    if inF₀ u v then 0 else if inF₁ u v then 1 else if inF₂ u v then 2 else 3
  let ℱ : Set (Set (Fin 8 × Fin 8)) := {F₀, F₁, F₂, F₃}
  have hloopless : D.IsLoopless := by
    refine Digraph.isLoopless_iff.mpr fun u hu ↦ ?_
    change (inF₀ u u || inF₁ u u || inF₂ u u || inF₃ u u) = true at hu
    revert u hu; decide
  have hnotH : ¬ IsHDigraph D H ρ := by
    intro hH
    have h01 : (ρ 0 1 == ρ 1 2) = true := hH (by decide : D.Adj 0 1) (by decide : D.Adj 1 2)
    revert h01; decide
  have hpart : IsHClassPartition D H ρ ℱ := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro F hF ⟨u, v⟩ he
      rcases hF with rfl | rfl | rfl | rfl <;> change _ = true at he ⊢ <;>
        revert u v <;> decide
    · intro F hF; rcases hF with rfl | rfl | rfl | rfl
      · exact ⟨(0, 1), by decide⟩
      · exact ⟨(1, 2), by decide⟩
      · exact ⟨(2, 3), by decide⟩
      · exact ⟨(3, 0), by decide⟩
    · intro A hA B hB hne
      rw [Set.disjoint_left]; intro ⟨u, v⟩ heA heB
      rcases hA with rfl | rfl | rfl | rfl <;> rcases hB with rfl | rfl | rfl | rfl <;>
        first | exact (hne rfl).elim |
          (change _ = true at heA heB; revert u v; decide)
    · ext ⟨u, v⟩
      simp only [ℱ, Set.sUnion_insert, Set.sUnion_singleton, Set.mem_union,
        Digraph.mem_arcSet_iff]
      change (inF₀ u v = true ∨ inF₁ u v = true ∨ inF₂ u v = true ∨ inF₃ u v = true) ↔
        (inF₀ u v || inF₁ u v || inF₂ u v || inF₃ u v) = true
      revert u v; decide
    · intro u v w _ _
      constructor
      · intro hcol
        change (ρ u v == ρ v w) = true at hcol
        have h0123 : (inF₀ u v = true ∧ inF₀ v w = true) ∨
            (inF₁ u v = true ∧ inF₁ v w = true) ∨
            (inF₂ u v = true ∧ inF₂ v w = true) ∨
            (inF₃ u v = true ∧ inF₃ v w = true) := by
          revert u v w hcol; decide
        rcases h0123 with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨F₀, .inl rfl, h1, h2⟩
        · exact ⟨F₁, .inr (.inl rfl), h1, h2⟩
        · exact ⟨F₂, .inr (.inr (.inl rfl)), h1, h2⟩
        · exact ⟨F₃, .inr (.inr (.inr rfl)), h1, h2⟩
      · rintro ⟨F, hF, h1, h2⟩
        rcases hF with rfl | rfl | rfl | rfl <;>
          (change _ = true at h1 h2; change (ρ u v == ρ v w) = true;
           revert u v w h1 h2; decide)
  have h3cycle_sc : ∀ {a b c : Fin 8} {inF : Fin 8 → Fin 8 → Bool},
      (∀ u v : Fin 8, inF u v = true ↔ (u = a ∧ v = b) ∨ (u = b ∧ v = c) ∨ (u = c ∧ v = a)) →
      D.Adj a b → D.Adj b c → D.Adj c a →
      (D.arcInduce {e : Fin 8 × Fin 8 | inF e.1 e.2 = true}).IsStronglyConnected := by
    intro a b c inF hinF hab hbc hca x y
    let E : Set (Fin 8 × Fin 8) := {e | inF e.1 e.2 = true}
    have habE : (a, b) ∈ E := (hinF a b).mpr (.inl ⟨rfl, rfl⟩)
    have hbcE : (b, c) ∈ E := (hinF b c).mpr (.inr (.inl ⟨rfl, rfl⟩))
    have hcaE : (c, a) ∈ E := (hinF c a).mpr (.inr (.inr ⟨rfl, rfl⟩))
    have ha : a ∈ D.arcSpanVerts E := Digraph.mem_arcSpanVerts_left hab habE
    have hb : b ∈ D.arcSpanVerts E := Digraph.mem_arcSpanVerts_right hab habE
    have hc : c ∈ D.arcSpanVerts E := Digraph.mem_arcSpanVerts_right hbc hbcE
    have e_ab : (D.arcInduce E).Adj ⟨a, ha⟩ ⟨b, hb⟩ := ⟨hab, habE⟩
    have e_bc : (D.arcInduce E).Adj ⟨b, hb⟩ ⟨c, hc⟩ := ⟨hbc, hbcE⟩
    have e_ca : (D.arcInduce E).Adj ⟨c, hc⟩ ⟨a, ha⟩ := ⟨hca, hcaE⟩
    have hx : x = ⟨a, ha⟩ ∨ x = ⟨b, hb⟩ ∨ x = ⟨c, hc⟩ := by
      obtain ⟨u, h | h⟩ := Digraph.mem_arcSpanVerts_iff.mp x.2
      · rcases (hinF x.1 u).mp h.2 with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
        · exact .inl (Subtype.ext h1)
        · exact .inr (.inl (Subtype.ext h1))
        · exact .inr (.inr (Subtype.ext h1))
      · rcases (hinF u x.1).mp h.2 with ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩
        · exact .inr (.inl (Subtype.ext h2))
        · exact .inr (.inr (Subtype.ext h2))
        · exact .inl (Subtype.ext h2)
    have hy : y = ⟨a, ha⟩ ∨ y = ⟨b, hb⟩ ∨ y = ⟨c, hc⟩ := by
      obtain ⟨u, h | h⟩ := Digraph.mem_arcSpanVerts_iff.mp y.2
      · rcases (hinF y.1 u).mp h.2 with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
        · exact .inl (Subtype.ext h1)
        · exact .inr (.inl (Subtype.ext h1))
        · exact .inr (.inr (Subtype.ext h1))
      · rcases (hinF u y.1).mp h.2 with ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩
        · exact .inr (.inl (Subtype.ext h2))
        · exact .inr (.inr (Subtype.ext h2))
        · exact .inl (Subtype.ext h2)
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    · exact ReflTransGen.refl
    · exact ReflTransGen.single e_ab
    · exact (ReflTransGen.single e_ab).tail e_bc
    · exact (ReflTransGen.single e_bc).tail e_ca
    · exact ReflTransGen.refl
    · exact ReflTransGen.single e_bc
    · exact ReflTransGen.single e_ca
    · exact (ReflTransGen.single e_ca).tail e_ab
    · exact ReflTransGen.refl
  refine ⟨D, H, ρ, ℱ, hloopless, hnotH, hpart, fun ⟨F, hF⟩ ↦ ?_⟩
  rcases hF with rfl | rfl | rfl | rfl
  · refine ⟨h3cycle_sc (a := 0) (b := 1) (c := 4)
        (by intro u v; revert u v; decide) (by decide) (by decide) (by decide),
      4, Digraph.mem_arcSpanVerts_left (by decide : D.Adj 4 0) (by decide : ((4 : Fin 8), 0) ∈ F₀),
      fun u w hu4 h4w ↦ ?_⟩
    change (inF₀ u 4 || inF₁ u 4 || inF₂ u 4 || inF₃ u 4) = true at hu4
    change (inF₀ 4 w || inF₁ 4 w || inF₂ 4 w || inF₃ 4 w) = true at h4w
    change (ρ u 4 == ρ 4 w) = true
    revert u w hu4 h4w; decide
  · refine ⟨h3cycle_sc (a := 1) (b := 2) (c := 5)
        (by intro u v; revert u v; decide) (by decide) (by decide) (by decide),
      5, Digraph.mem_arcSpanVerts_left (by decide : D.Adj 5 1) (by decide : ((5 : Fin 8), 1) ∈ F₁),
      fun u w hu5 h5w ↦ ?_⟩
    change (inF₀ u 5 || inF₁ u 5 || inF₂ u 5 || inF₃ u 5) = true at hu5
    change (inF₀ 5 w || inF₁ 5 w || inF₂ 5 w || inF₃ 5 w) = true at h5w
    change (ρ u 5 == ρ 5 w) = true
    revert u w hu5 h5w; decide
  · refine ⟨h3cycle_sc (a := 2) (b := 3) (c := 6)
        (by intro u v; revert u v; decide) (by decide) (by decide) (by decide),
      6, Digraph.mem_arcSpanVerts_left (by decide : D.Adj 6 2) (by decide : ((6 : Fin 8), 2) ∈ F₂),
      fun u w hu6 h6w ↦ ?_⟩
    change (inF₀ u 6 || inF₁ u 6 || inF₂ u 6 || inF₃ u 6) = true at hu6
    change (inF₀ 6 w || inF₁ 6 w || inF₂ 6 w || inF₃ 6 w) = true at h6w
    change (ρ u 6 == ρ 6 w) = true
    revert u w hu6 h6w; decide
  · refine ⟨h3cycle_sc (a := 3) (b := 0) (c := 7)
        (by intro u v; revert u v; decide) (by decide) (by decide) (by decide),
      7, Digraph.mem_arcSpanVerts_left (by decide : D.Adj 7 3) (by decide : ((7 : Fin 8), 3) ∈ F₃),
      fun u w hu7 h7w ↦ ?_⟩
    change (inF₀ u 7 || inF₁ u 7 || inF₂ u 7 || inF₃ u 7) = true at hu7
    change (inF₀ 7 w || inF₁ 7 w || inF₂ 7 w || inF₃ 7 w) = true at h7w
    change (ρ u 7 == ρ 7 w) = true
    revert u w hu7 h7w; decide

end Witnesses

end Papers.arxiv_2105_00044
