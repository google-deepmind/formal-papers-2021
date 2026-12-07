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
import Papers.arxiv_2105_00044.Absorbency

/-!
# Section 4 Main Results: Existence of $(k, l, H)$-Kernels by Walks via $C_{\mathscr{F}}(D)$

This module formalizes all results of Section 4 of Hortensia Galeana-Sánchez and Miguel
Tecpa-Galván, *On $(k,l,H)$-kernels by walks and the $H$-class digraph* (`arXiv:2105.00044v2`):

1. **Proposition 4.1 (`\label{propgird2}`) and Remark (line 416)**:
   `isKLHKernelByWalks_succ_of_girth_of_subset_outClassNeighborSet` (showing on arbitrary vertex
   types without isolated vertices that every path-kernel $K$ of
   $D\langle \bigcup_{F \in \mathcal{S}} F \rangle$ contained in
   $V(D\langle \bigcup_{G \in N^{+}(\mathcal{S})} G \rangle)$ is a $(k, l+1, H)$-kernel by walks
   in $D$ when every non-loop cycle in $C_{\mathscr{F}}(D)$ has length at least $k$ and
   $N^{-}_{\mathscr{F}}(x) \subseteq \mathcal{S}$ whenever $N_{\mathscr{F}}(x)$ meets both
   $\mathcal{S}$ and $N^{+}(\mathcal{S})$), together with `exists_isKLHKernelByWalks_of_girth`
   (for finite digraphs, possibly with isolated vertices).
2. **Proposition 4.2 (`\label{emptyoutneighborhood}`)**:
   `isKLHKernelByWalks_succ_of_outClassNeighborSet_eq_empty` — if $N^{+}(\mathcal{S}) = \emptyset$
   and $k \geq 2$, every path-kernel of $D\langle \bigcup_{F \in \mathcal{S}} F \rangle$ is a
   $(k, l+1, H)$-kernel by walks in $D$.
3. **Proposition 4.3 (`\label{unilateraltheorem}`)**:
   `isKLHKernelByWalks_pred_succ_of_forall_isUnilateral` — if $\mathcal{S}$ is a $(k, l)$-kernel
   of $C_{\mathscr{F}}(D)$ with $k \geq 3$, $l \geq 1$, and every $D\langle F \rangle$
   ($F \in \mathcal{S}$) is unilateral and sink-free, then every path-kernel of
   $D\langle \bigcup_{F \in \mathcal{S}} F \rangle$ is a $(k-1, l+1, H)$-kernel by walks in $D$.
4. **Proposition 4.4 (`\label{propstrong2}`)**:
   `exists_isKLHKernelByWalks_succ_of_forall_isStronglyConnected_of_two_le` ($k \geq 2$) and
   `exists_isKLHKernelByWalks_succ_of_forall_isStronglyConnected` ($k \geq 3$), repaired with the
   walk-preservativeness hypothesis `IsWalkPreservative D ℱ` (with the 9-vertex finite sharpness
   counterexample `proposition4_4_counterexample` formalized in `Consequences.lean`).

## Main declarations

- `isKLHKernelByWalks_succ_of_girth_of_subset_outClassNeighborSet`,
  `exists_isKLHKernelByWalks_of_girth`
- `isKLHKernelByWalks_succ_of_outClassNeighborSet_eq_empty`
- `isKLHKernelByWalks_pred_succ_of_forall_isUnilateral`
- `exists_isKLHKernelByWalks_succ_of_forall_isStronglyConnected_of_two_le`,
  `exists_isKLHKernelByWalks_succ_of_forall_isStronglyConnected`

## Source correspondence

- `main.tex` (`arXiv:2105.00044v2`, Section 4, lines 360–505):
  - `\label{propgird2}` (Proposition 4.1 & Remark):
    `isKLHKernelByWalks_succ_of_girth_of_subset_outClassNeighborSet`,
    `exists_isKLHKernelByWalks_of_girth`
  - `\label{emptyoutneighborhood}` (Proposition 4.2):
    `isKLHKernelByWalks_succ_of_outClassNeighborSet_eq_empty`
  - `\label{unilateraltheorem}` (Proposition 4.3):
    `isKLHKernelByWalks_pred_succ_of_forall_isUnilateral`
  - `\label{propstrong2}` (Proposition 4.4, repaired):
    `exists_isKLHKernelByWalks_succ_of_forall_isStronglyConnected_of_two_le`,
    `exists_isKLHKernelByWalks_succ_of_forall_isStronglyConnected`

## Formalization notes

- Proposition 4.4 (`\label{propstrong2}`) assumes $D\langle F \rangle$ is strongly connected only
  for $F \in \mathcal{S}$ rather than for all $F \in \mathscr{F}$, yet invokes Lemma 3.5(a) in its
  proof to deduce that $\mathscr{F}$ is walk-preservative. `proposition4_4_counterexample` (in
  `Consequences.lean`) exhibits a 9-vertex finite $H$-colored digraph satisfying every stated
  hypothesis of Proposition 4.4 that admits no $(4, 2, H)$-kernel by walks; adding
  `IsWalkPreservative D ℱ` yields the sharp theorem
  `exists_isKLHKernelByWalks_succ_of_forall_isStronglyConnected`.
-/

public section

open Finset Function Relation TauCeti

namespace Papers.arxiv_2105_00044

/-! ### 1. Walk Lifting, Closed-Walk Casting, and Proposition 4.1 (`\label{propgird2}`) -/
section PropositionFourOne
variable {V C : Type*}

private def closeWalk {U : Type*} {G : Digraph U} {a b : U} (hab : a = b)
    (W : ArrowWalk G.AdjHom a b) : ArrowWalk G.AdjHom a a :=
  hab ▸ W

private theorem length_closeWalk {U : Type*} {G : Digraph U} {a b : U} (hab : a = b)
    (W : ArrowWalk G.AdjHom a b) : (closeWalk hab W).length = W.length := by
  subst hab; rfl

private theorem walkVertex_closeWalk {U : Type*} {G : Digraph U} {a b : U} (hab : a = b)
    (W : ArrowWalk G.AdjHom a b) (i : ℕ) :
    walkVertex (closeWalk hab W) i = walkVertex W i := by
  subst hab; rfl

private theorem exists_arcInduce_arrowWalk_of_forall_mem {D : Digraph V} {E : Set (V × V)}
    {s t : V} (W : ArrowWalk D.AdjHom s t) (hlen : 1 ≤ W.length)
    (hE : ∀ i < W.length, (walkVertex W i, walkVertex W (i + 1)) ∈ E) :
    ∃ (hs : s ∈ D.arcSpanVerts E) (ht : t ∈ D.arcSpanVerts E),
      Nonempty (ArrowWalk (D.arcInduce E).AdjHom ⟨s, hs⟩ ⟨t, ht⟩) := by
  induction hn : W.length generalizing s t with
  | zero => omega
  | succ n ih =>
    cases W with
    | nil => simp at hn
    | @cons b _ p e =>
      have hp_len : ArrowWalk.length p = n := by
        change ArrowWalk.length p + 1 = n + 1 at hn
        omega
      have hbtE : (b, t) ∈ E := by
        have hm := hE n (by omega)
        have hv1 : walkVertex (ArrowWalk.cons p e) n = b := by
          rw [← hp_len]
          exact (walkVertex_cons_of_le p e le_rfl).trans (walkVertex_length p)
        have hv2 : walkVertex (ArrowWalk.cons p e) (n + 1) = t := by
          rw [← hp_len]
          exact walkVertex_length (ArrowWalk.cons p e)
        rwa [hv1, hv2] at hm
      have hb : b ∈ D.arcSpanVerts E := Digraph.mem_arcSpanVerts_left e.down hbtE
      have ht : t ∈ D.arcSpanVerts E := Digraph.mem_arcSpanVerts_right e.down hbtE
      cases n with
      | zero =>
        cases p with
        | nil =>
          exact ⟨hb, ht, ⟨ArrowWalk.cons (ArrowWalk.nil (⟨s, hb⟩ : D.arcSpanVerts E))
            (⟨e.down, hbtE⟩ : (D.arcInduce E).AdjHom ⟨s, hb⟩ ⟨t, ht⟩)⟩⟩
        | cons _ _ => simp at hp_len
      | succ m =>
        have hpE : ∀ i < ArrowWalk.length p,
            (walkVertex p i, walkVertex p (i + 1)) ∈ E := by
          intro i hi
          have hm := hE i (by omega)
          rwa [walkVertex_cons_of_le p e (le_of_lt hi),
            walkVertex_cons_of_le p e (Nat.succ_le_of_lt hi)] at hm
        obtain ⟨hs, hb', ⟨P'⟩⟩ := ih p (by omega) hpE hp_len
        have hb_eq : (⟨b, hb'⟩ : D.arcSpanVerts E) = ⟨b, hb⟩ := rfl
        exact ⟨hs, ht, ⟨ArrowWalk.cons (hb_eq ▸ P') ⟨e.down, hbtE⟩⟩⟩

/-- On an arbitrary $H$-colored digraph $D$ without isolated vertices, if $\mathscr{F}$ is a
walk-preservative $H$-class partition of $A(D)$, $\mathcal{S}$ is a $(k, l)$-kernel of
$C_{\mathscr{F}}(D)$ such that every non-loop cycle in $C_{\mathscr{F}}(D)$ has length at least
$k$ and $N^{-}_{\mathscr{F}}(x) \subseteq \mathcal{S}$ whenever $N_{\mathscr{F}}(x)$ meets
both $\mathcal{S}$ and $N^{+}(\mathcal{S})$, then every kernel by paths $K$ in
$D\langle \bigcup_{F \in \mathcal{S}} F \rangle$ contained in
$V(D\langle \bigcup_{G \in N^{+}(\mathcal{S})} G \rangle)$ is a $(k, l + 1, H)$-kernel by
walks in $D$. -/
theorem isKLHKernelByWalks_succ_of_girth_of_subset_outClassNeighborSet {D : Digraph V}
    {H : Digraph C} {ρ : V → V → C} (hD : ∀ v : V, ¬ D.IsIsolatedVertex v)
    {ℱ : Set (Set (V × V))} (hℱ : IsHClassPartition D H ρ ℱ) (hwp : IsWalkPreservative D ℱ)
    {k l : ℕ} {𝒮 : Set ℱ} (h𝒮 : (hClassDigraph D ℱ).IsKLKernel k l 𝒮)
    (hgirth : ∀ L : List ℱ, (hClassDigraph D ℱ).IsDirectedCycle L → 2 ≤ L.length → k ≤ L.length)
    (hinc : ∀ x : V, (∃ F ∈ 𝒮, F.1 ∈ incClassSet ℱ x) →
      (∃ G ∈ outClassNeighborSet D ℱ 𝒮, G.1 ∈ incClassSet ℱ x) →
      ∀ F : ℱ, F.1 ∈ inClassSet ℱ x → F ∈ 𝒮)
    {K : Set (D.arcSpanVerts (⋃₀ (Subtype.val '' 𝒮)))}
    (hK : (D.arcInduce (⋃₀ (Subtype.val '' 𝒮))).IsPathKernel K)
    (hKsub : Subtype.val '' K ⊆
      D.arcSpanVerts (⋃₀ (Subtype.val '' outClassNeighborSet D ℱ 𝒮))) :
    IsKLHKernelByWalks D H ρ k (l + 1) (Subtype.val '' K) := by
  refine ⟨⟨h𝒮.1.two_le, ?_⟩,
    isLAbsorbentByHWalks_succ_of_isPathKernel hD hℱ hwp h𝒮.1.isPairwiseIndep h𝒮.2 hK⟩
  have hclaim1 : ∀ {x : V}, x ∈ Subtype.val '' K → ∀ {u : V}, D.Adj u x →
      ∀ {F' : ℱ}, (u, x) ∈ F'.1 → F' ∈ 𝒮 := by
    intro x hxK u hux F' huxF'
    obtain ⟨y, hyK, rfl⟩ := hxK
    obtain ⟨w₁, ⟨hadj₁, ⟨_, ⟨F, hF𝒮, rfl⟩, hmem₁⟩⟩ | ⟨hadj₁, ⟨_, ⟨F, hF𝒮, rfl⟩, hmem₁⟩⟩⟩ :=
      Digraph.mem_arcSpanVerts_iff.mp y.2
    · have hF_inc : F.1 ∈ incClassSet ℱ y.1 :=
        (hℱ.mem_incClassSet_iff_mem_arcSpanVerts F.2).mpr
          (Digraph.mem_arcSpanVerts_left hadj₁ hmem₁)
      obtain ⟨w₂, ⟨hadj₂, ⟨_, ⟨G, hG_out, rfl⟩, hmem₂⟩⟩ | ⟨hadj₂, ⟨_, ⟨G, hG_out, rfl⟩, hmem₂⟩⟩⟩ :=
        Digraph.mem_arcSpanVerts_iff.mp (hKsub ⟨y, hyK, rfl⟩)
      · have hG_inc : G.1 ∈ incClassSet ℱ y.1 :=
          (hℱ.mem_incClassSet_iff_mem_arcSpanVerts G.2).mpr
            (Digraph.mem_arcSpanVerts_left hadj₂ hmem₂)
        exact hinc y.1 ⟨F, hF𝒮, hF_inc⟩ ⟨G, hG_out, hG_inc⟩ F' ⟨F'.2, u, huxF'⟩
      · have hG_inc : G.1 ∈ incClassSet ℱ y.1 :=
          (hℱ.mem_incClassSet_iff_mem_arcSpanVerts G.2).mpr
            (Digraph.mem_arcSpanVerts_right hadj₂ hmem₂)
        exact hinc y.1 ⟨F, hF𝒮, hF_inc⟩ ⟨G, hG_out, hG_inc⟩ F' ⟨F'.2, u, huxF'⟩
    · have hF_inc : F.1 ∈ incClassSet ℱ y.1 :=
        (hℱ.mem_incClassSet_iff_mem_arcSpanVerts F.2).mpr
          (Digraph.mem_arcSpanVerts_right hadj₁ hmem₁)
      obtain ⟨w₂, ⟨hadj₂, ⟨_, ⟨G, hG_out, rfl⟩, hmem₂⟩⟩ | ⟨hadj₂, ⟨_, ⟨G, hG_out, rfl⟩, hmem₂⟩⟩⟩ :=
        Digraph.mem_arcSpanVerts_iff.mp (hKsub ⟨y, hyK, rfl⟩)
      · have hG_inc : G.1 ∈ incClassSet ℱ y.1 :=
          (hℱ.mem_incClassSet_iff_mem_arcSpanVerts G.2).mpr
            (Digraph.mem_arcSpanVerts_left hadj₂ hmem₂)
        exact hinc y.1 ⟨F, hF𝒮, hF_inc⟩ ⟨G, hG_out, hG_inc⟩ F' ⟨F'.2, u, huxF'⟩
      · have hG_inc : G.1 ∈ incClassSet ℱ y.1 :=
          (hℱ.mem_incClassSet_iff_mem_arcSpanVerts G.2).mpr
            (Digraph.mem_arcSpanVerts_right hadj₂ hmem₂)
        exact hinc y.1 ⟨F, hF𝒮, hF_inc⟩ ⟨G, hG_out, hG_inc⟩ F' ⟨F'.2, u, huxF'⟩
  intro x₀ hx₀ xₙ hxₙ hx₀xₙ T
  have hTlen : 1 ≤ T.length := by
    cases T with
    | nil => exact (hx₀xₙ rfl).elim
    | cons _ _ => simp
  have hobs : (walkObstructionFinset H ρ T).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hT_hwalk : IsHWalk H ρ T := hemp
    obtain ⟨F', hF'_arcs, -⟩ := IsHWalk.existsUnique_subset_of_length_pos hℱ hT_hwalk hTlen
    have hlast_idx : T.length - 1 < T.length := Nat.sub_lt hTlen Nat.zero_lt_one
    have hlast_mem : (walkVertex T (T.length - 1), xₙ) ∈ F'.1 := by
      have hm := hF'_arcs (T.length - 1) hlast_idx
      have hv_end : walkVertex T (T.length - 1 + 1) = xₙ := by
        rw [Nat.sub_add_cancel hTlen, walkVertex_length]
      rwa [hv_end] at hm
    have hlast_adj : D.Adj (walkVertex T (T.length - 1)) xₙ := by
      have ha := walkVertex_adj_succ T hlast_idx
      have hv_end : walkVertex T (T.length - 1 + 1) = xₙ := by
        rw [Nat.sub_add_cancel hTlen, walkVertex_length]
      rwa [hv_end] at ha
    have hF'𝒮 : F' ∈ 𝒮 := hclaim1 hxₙ hlast_adj hlast_mem
    have hT_sUnion : ∀ i < T.length,
        (walkVertex T i, walkVertex T (i + 1)) ∈ ⋃₀ (Subtype.val '' 𝒮) :=
      fun i hi ↦ ⟨F'.1, ⟨F', hF'𝒮, rfl⟩, hF'_arcs i hi⟩
    obtain ⟨hx₀E, hxₙE, ⟨T'⟩⟩ := exists_arcInduce_arrowWalk_of_forall_mem T hTlen hT_sUnion
    obtain ⟨y₀, hy₀K, hy₀_eq⟩ := hx₀
    obtain ⟨yₙ, hyₙK, hyₙ_eq⟩ := hxₙ
    have hy₀_sub : y₀ = ⟨x₀, hx₀E⟩ := Subtype.ext hy₀_eq
    have hyₙ_sub : yₙ = ⟨xₙ, hxₙE⟩ := Subtype.ext hyₙ_eq
    exact hK.isIndepByPaths (hy₀_sub ▸ hy₀K) (hyₙ_sub ▸ hyₙK)
      (fun h ↦ hx₀xₙ (congrArg Subtype.val h))
      ((D.arcInduce (⋃₀ (Subtype.val '' 𝒮))).nonempty_arrowWalk_iff_reflTransGen.mp ⟨T'⟩)
  obtain ⟨F₀_set, ⟨hF₀_set, hF₀_mem⟩, -⟩ :=
    hℱ.existsUnique_mem (walkVertex_adj_succ T (by omega : 0 < T.length))
  rw [Nat.zero_add] at hF₀_mem
  let F₀ : ℱ := ⟨F₀_set, hF₀_set⟩
  obtain ⟨Flast, C', hC'len, hFlast_mem, hC'pos, hC'v1⟩ :=
    exists_hClassWalk_of_nonempty_walkObstructionFinset hℱ hx₀xₙ T hobs (F₀ := F₀) hF₀_mem
  have hFlast_adj : D.Adj (walkVertex T (T.length - 1)) xₙ := by
    have ha := walkVertex_adj_succ T (Nat.sub_lt hTlen Nat.zero_lt_one)
    have hv_end : walkVertex T (T.length - 1 + 1) = xₙ := by
      rw [Nat.sub_add_cancel hTlen, walkVertex_length]
    rwa [hv_end] at ha
  have hFlast_mem' : (walkVertex T (T.length - 1), xₙ) ∈ Flast.1 := by
    rwa [walkVertex_length] at hFlast_mem
  have hFlast𝒮 : Flast ∈ 𝒮 := hclaim1 hxₙ hFlast_adj hFlast_mem'
  have hhLen : hLength H ρ T = C'.length + 1 := by
    rw [hLength_of_ne H ρ hx₀xₙ T, hC'len]
  by_cases hF₀𝒮 : F₀ ∈ 𝒮
  · by_cases hF₀_eq : F₀ = Flast
    · let C_closed := closeWalk hF₀_eq C'
      have hC_len : C_closed.length = C'.length := length_closeWalk hF₀_eq C'
      have hC_v1 : walkVertex C_closed 1 ≠ F₀ := by
        rw [walkVertex_closeWalk]; exact hC'v1
      obtain ⟨L, hL, hL2, hLle⟩ :=
        exists_isDirectedCycle_of_closed_walk_of_ne C_closed (by omega) hC_v1
      have hkL := hgirth L hL hL2
      omega
    · have hkC' := h𝒮.1.2 hF₀𝒮 hFlast𝒮 hF₀_eq C'
      omega
  · obtain ⟨y₀, hy₀K, hy₀_eq⟩ := hx₀
    obtain ⟨F, hF𝒮, _, u, huF⟩ := exists_inClassSet_inter_nonempty_of_isPathKernel hK hy₀K
    rw [hy₀_eq] at huF
    have hadj_ux₀ : D.Adj u x₀ := hℱ.1 F.1 F.2 huF
    have hadj_x₀1 : D.Adj x₀ (walkVertex T 1) := by
      have ha := walkVertex_adj_succ T (by omega : 0 < T.length)
      rwa [walkVertex_zero] at ha
    have hx₀1_mem : (x₀, walkVertex T 1) ∈ F₀.1 := by
      have hm := hF₀_mem
      rwa [walkVertex_zero] at hm
    have hadjFF₀ : (hClassDigraph D ℱ).Adj F F₀ :=
      ⟨u, x₀, walkVertex T 1, hadj_ux₀, hadj_x₀1, huF, hx₀1_mem⟩
    let step₀ : ArrowWalk (hClassDigraph D ℱ).AdjHom F F₀ :=
      (ArrowWalk.nil F).cons ⟨hadjFF₀⟩
    let C'' : ArrowWalk (hClassDigraph D ℱ).AdjHom F Flast := step₀.comp C'
    have hC''len : C''.length = 1 + C'.length := length_comp_eq step₀ C'
    have hC''v1 : walkVertex C'' 1 = F₀ := by
      dsimp [C'']
      rw [walkVertex_comp_left (i := 1) step₀ C' le_rfl]
      exact walkVertex_length step₀
    have hC''v1_ne : walkVertex C'' 1 ≠ F := by
      rw [hC''v1]; exact fun heq ↦ hF₀𝒮 (heq ▸ hF𝒮)
    by_cases hF_eq : F = Flast
    · let C_closed := closeWalk hF_eq C''
      have hC_len : C_closed.length = C''.length := length_closeWalk hF_eq C''
      have hC_v1 : walkVertex C_closed 1 ≠ F := by
        rw [walkVertex_closeWalk]; exact hC''v1_ne
      obtain ⟨L, hL, hL2, hLle⟩ :=
        exists_isDirectedCycle_of_closed_walk_of_ne C_closed (by omega) hC_v1
      have hkL := hgirth L hL hL2
      omega
    · have hkC'' := h𝒮.1.2 hF𝒮 hFlast𝒮 hF_eq C''
      omega

private theorem IsDirectedCycle.map_iso {U₁ U₂ : Type*} {G₁ : Digraph U₁} {G₂ : Digraph U₂}
    (iso : G₁.Iso G₂) {L : List U₁} (hL : G₁.IsDirectedCycle L) :
    G₂.IsDirectedCycle (L.map iso) := by
  refine ⟨fun h ↦ hL.ne_nil (List.map_eq_nil_iff.mp h), hL.nodup.map iso.injective, ?_, ?_⟩
  · rw [List.isChain_map]
    exact hL.isChain.imp fun _ _ h ↦ iso.map_rel_iff.mpr h
  · have hne : L ≠ [] := hL.ne_nil
    have hmap_ne : L.map iso ≠ [] := fun h ↦ hne (List.map_eq_nil_iff.mp h)
    have hlast : (L.map iso).getLast hmap_ne = iso (L.getLast hne) := List.getLast_map hmap_ne
    have hhead : (L.map iso).head hmap_ne = iso (L.head hne) := List.head_map hmap_ne
    rw [hlast, hhead]
    exact iso.map_rel_iff.mpr hL.adj_getLast_head

private theorem IsLoopedSinkFree.of_iso {U₁ U₂ : Type*} {G₁ : Digraph U₁} {G₂ : Digraph U₂}
    (iso : G₁.Iso G₂) (hG₂ : G₂.IsLoopedSinkFree) : G₁.IsLoopedSinkFree := by
  rw [Digraph.isLoopedSinkFree_iff] at hG₂ ⊢
  intro u
  obtain ⟨v₂, hv₂_ne, hadj₂⟩ := hG₂ (iso u)
  refine ⟨iso.symm v₂, fun h ↦ hv₂_ne ?_, ?_⟩
  · calc v₂ = iso (iso.symm v₂) := (iso.apply_symm_apply v₂).symm
      _ = iso u := congrArg iso h
  · rw [← iso.map_rel_iff, iso.apply_symm_apply]
    exact hadj₂

/-- Let $D$ be a finite $H$-colored digraph and $\mathscr{F}$ a walk-preservative $H$-class
partition of $A(D)$ such that $C_{\mathscr{F}}(D)$ has a $(k, l)$-kernel $\mathcal{S}$. If
$C_{\mathscr{F}}(D)$ has no sinks, every non-loop cycle in $C_{\mathscr{F}}(D)$ has length at
least $k$, and $N^{-}_{\mathscr{F}}(x) \subseteq \mathcal{S}$ whenever $N_{\mathscr{F}}(x)$
meets both $\mathcal{S}$ and $N^{+}(\mathcal{S})$, then $D$ admits a $(k, l + 1, H)$-kernel by
walks. -/
theorem exists_isKLHKernelByWalks_of_girth [Finite V] {D : Digraph V} {H : Digraph C}
    {ρ : V → V → C} {ℱ : Set (Set (V × V))} (hℱ : IsHClassPartition D H ρ ℱ)
    (hwp : IsWalkPreservative D ℱ) {k l : ℕ} {𝒮 : Set ℱ}
    (h𝒮 : (hClassDigraph D ℱ).IsKLKernel k l 𝒮)
    (hsinks : (hClassDigraph D ℱ).IsLoopedSinkFree)
    (hgirth : ∀ L : List ℱ, (hClassDigraph D ℱ).IsDirectedCycle L → 2 ≤ L.length → k ≤ L.length)
    (hinc : ∀ x : V, (∃ F ∈ 𝒮, F.1 ∈ incClassSet ℱ x) →
      (∃ G ∈ outClassNeighborSet D ℱ 𝒮, G.1 ∈ incClassSet ℱ x) →
      ∀ F : ℱ, F.1 ∈ inClassSet ℱ x → F ∈ 𝒮) :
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
  have hsinks' : (hClassDigraph D' ℱ').IsLoopedSinkFree := IsLoopedSinkFree.of_iso iso hsinks
  have hgirth' : ∀ L : List ℱ',
      (hClassDigraph D' ℱ').IsDirectedCycle L → 2 ≤ L.length → k ≤ L.length := by
    intro L hL hL2
    have hmap := hgirth (L.map iso) (IsDirectedCycle.map_iso iso hL) (by simpa using hL2)
    simpa using hmap
  have hinc' : ∀ x : D.nonIsolatedSet, (∃ F ∈ 𝒮', F.1 ∈ incClassSet ℱ' x) →
      (∃ G ∈ outClassNeighborSet D' ℱ' 𝒮', G.1 ∈ incClassSet ℱ' x) →
      ∀ F : ℱ', F.1 ∈ inClassSet ℱ' x → F ∈ 𝒮' := by
    intro x ⟨F', ⟨F, hF𝒮, hF'_eq⟩, hF'_inc⟩
      ⟨G', ⟨hG'_not𝒮', F₁', ⟨F₁, hF₁𝒮, hF₁'_eq⟩, hadj'⟩, hG'_inc⟩ A' hA'_in
    have hF_inc : F.1 ∈ incClassSet ℱ x.1 := by
      rw [← hF'_eq] at hF'_inc
      obtain ⟨_, y, h | h⟩ := mem_incClassSet_iff.mp hF'_inc
      · exact mem_incClassSet_iff.mpr ⟨F.2, y.1, .inl h⟩
      · exact mem_incClassSet_iff.mpr ⟨F.2, y.1, .inr h⟩
    have hG_not𝒮 : iso G' ∉ 𝒮 := fun hmem ↦
      hG'_not𝒮' ⟨iso G', hmem, iso.symm_apply_apply G'⟩
    have hadj_FG : (hClassDigraph D ℱ).Adj F₁ (iso G') := by
      have h1 := iso.map_rel_iff.mpr hadj'
      rw [← hF₁'_eq, iso.apply_symm_apply] at h1
      exact h1
    have hG_inc : (iso G').1 ∈ incClassSet ℱ x.1 := by
      obtain ⟨_, y, h | h⟩ := mem_incClassSet_iff.mp hG'_inc
      · obtain ⟨G, rfl⟩ := (nonIsolatedClassEquiv hℱ).surjective G'
        have hG_eq : iso (nonIsolatedClassEquiv hℱ G) = G :=
          (nonIsolatedClassEquiv hℱ).symm_apply_apply G
        rw [hG_eq]
        exact mem_incClassSet_iff.mpr ⟨G.2, y.1, .inl h⟩
      · obtain ⟨G, rfl⟩ := (nonIsolatedClassEquiv hℱ).surjective G'
        have hG_eq : iso (nonIsolatedClassEquiv hℱ G) = G :=
          (nonIsolatedClassEquiv hℱ).symm_apply_apply G
        rw [hG_eq]
        exact mem_incClassSet_iff.mpr ⟨G.2, y.1, .inr h⟩
    obtain ⟨A, rfl⟩ := (nonIsolatedClassEquiv hℱ).surjective A'
    have hA_in : A.1 ∈ inClassSet ℱ x.1 := by
      obtain ⟨_, y, h⟩ := mem_inClassSet_iff.mp hA'_in
      exact mem_inClassSet_iff.mpr ⟨A.2, y.1, h⟩
    have hA𝒮 : A ∈ 𝒮 :=
      hinc x.1 ⟨F, hF𝒮, hF_inc⟩ ⟨iso G', ⟨hG_not𝒮, F₁, hF₁𝒮, hadj_FG⟩, hG_inc⟩ A hA_in
    exact ⟨A, hA𝒮, rfl⟩
  obtain ⟨K', hK', hK'sub⟩ :=
    exists_isPathKernel_subset_arcSpanVerts_outClassNeighborSet
      hwp' hsinks' h𝒮'.1.isPairwiseIndep
  have hK'_klh : IsKLHKernelByWalks D' H ρ' k (l + 1) (Subtype.val '' K') :=
    isKLHKernelByWalks_succ_of_girth_of_subset_outClassNeighborSet
      Digraph.not_isIsolatedVertex_induce_nonIsolatedSet hℱ' hwp' h𝒮' hgirth' hinc' hK' hK'sub
  exact ⟨(Subtype.val '' (Subtype.val '' K')) ∪ {x : V | D.IsIsolatedVertex x},
    isKLHKernelByWalks_union_isolated_of_induce h𝒮.1.two_le (by omega) hK'_klh⟩

end PropositionFourOne

/-! ### 2. Proposition 4.2 (`\label{emptyoutneighborhood}`) -/
section PropositionFourTwo
variable {V C : Type*}

/-- Let $D$ be an $H$-colored digraph without isolated vertices, $\mathscr{F}$ a walk-preservative
$H$-class partition of $A(D)$, and $\mathcal{S} \subseteq V(C_{\mathscr{F}}(D))$ an independent
and $l$-absorbent set in $C_{\mathscr{F}}(D)$ for some $l \geq 1$. If
$N^{+}(\mathcal{S}) = \emptyset$ and $k \geq 2$, then every kernel by paths in
$D\langle \bigcup_{F \in \mathcal{S}} F \rangle$ is a $(k, l + 1, H)$-kernel by walks in $D$. -/
theorem isKLHKernelByWalks_succ_of_outClassNeighborSet_eq_empty {D : Digraph V} {H : Digraph C}
    {ρ : V → V → C} (hD : ∀ v : V, ¬ D.IsIsolatedVertex v) {ℱ : Set (Set (V × V))}
    (hℱ : IsHClassPartition D H ρ ℱ) (hwp : IsWalkPreservative D ℱ) {𝒮 : Set ℱ}
    (hindep : (hClassDigraph D ℱ).IsPairwiseIndep 𝒮) {l : ℕ}
    (hl : (hClassDigraph D ℱ).IsLAbsorbent l 𝒮) (hemp : outClassNeighborSet D ℱ 𝒮 = ∅)
    {k : ℕ} (hk : 2 ≤ k) {K : Set (D.arcSpanVerts (⋃₀ (Subtype.val '' 𝒮)))}
    (hK : (D.arcInduce (⋃₀ (Subtype.val '' 𝒮))).IsPathKernel K) :
    IsKLHKernelByWalks D H ρ k (l + 1) (Subtype.val '' K) := by
  classical
  refine ⟨⟨hk, fun x₁ hx₁ xₙ hxₙ hx₁xₙ T' ↦ False.elim ?_⟩,
    isLAbsorbentByHWalks_succ_of_isPathKernel hD hℱ hwp hindep hl hK⟩
  have hT'len : 1 ≤ T'.length := by
    cases T' with
    | nil => exact (hx₁xₙ rfl).elim
    | cons _ _ => simp
  obtain ⟨y₁, hy₁K, hy₁_eq⟩ := hx₁
  obtain ⟨yₙ, hyₙK, hyₙ_eq⟩ := hxₙ
  obtain ⟨F₀, hF₀𝒮, _, x₀, hx₀F₀⟩ := exists_inClassSet_inter_nonempty_of_isPathKernel hK hy₁K
  rw [hy₁_eq] at hx₀F₀
  have hnot_all : ¬ ∀ i < T'.length, (walkVertex T' i, walkVertex T' (i + 1)) ∈ F₀.1 := by
    intro hall
    have hall_sUnion : ∀ i < T'.length,
        (walkVertex T' i, walkVertex T' (i + 1)) ∈ ⋃₀ (Subtype.val '' 𝒮) :=
      fun i hi ↦ ⟨F₀.1, ⟨F₀, hF₀𝒮, rfl⟩, hall i hi⟩
    obtain ⟨hx₁E, hxₙE, ⟨P'⟩⟩ := exists_arcInduce_arrowWalk_of_forall_mem T' hT'len hall_sUnion
    have hy₁_sub : y₁ = ⟨x₁, hx₁E⟩ := Subtype.ext hy₁_eq
    have hyₙ_sub : yₙ = ⟨xₙ, hxₙE⟩ := Subtype.ext hyₙ_eq
    exact hK.isIndepByPaths (hy₁_sub ▸ hy₁K) (hyₙ_sub ▸ hyₙK)
      (fun h ↦ hx₁xₙ (congrArg Subtype.val h))
      ((D.arcInduce (⋃₀ (Subtype.val '' 𝒮))).nonempty_arrowWalk_iff_reflTransGen.mp ⟨P'⟩)
  push Not at hnot_all
  let t := Nat.find hnot_all
  have ht_spec : t < T'.length ∧ (walkVertex T' t, walkVertex T' (t + 1)) ∉ F₀.1 :=
    Nat.find_spec hnot_all
  obtain ⟨G_set, ⟨hG_set, htG⟩, -⟩ := hℱ.existsUnique_mem (walkVertex_adj_succ T' ht_spec.1)
  let G : ℱ := ⟨G_set, hG_set⟩
  have hFG_ne : F₀ ≠ G := fun heq ↦ ht_spec.2 (heq ▸ htG)
  have hadjFG : (hClassDigraph D ℱ).Adj F₀ G := by
    by_cases ht0 : t = 0
    · have htG₀ : (x₀, x₁) ∈ F₀.1 := hx₀F₀
      have htG₁ : (x₁, walkVertex T' 1) ∈ G.1 := by
        have h1 := ht0 ▸ htG
        rwa [walkVertex_zero] at h1
      exact ⟨x₀, x₁, walkVertex T' 1, hℱ.1 F₀.1 F₀.2 htG₀, hℱ.1 G.1 G.2 htG₁, htG₀, htG₁⟩
    · have ht_pos : 0 < t := Nat.pos_of_ne_zero ht0
      have hprev_F₀ : (walkVertex T' (t - 1), walkVertex T' (t - 1 + 1)) ∈ F₀.1 := by
        by_contra hnot
        exact Nat.find_min hnot_all (Nat.sub_lt ht_pos Nat.zero_lt_one)
          ⟨Nat.lt_trans (Nat.sub_lt ht_pos Nat.zero_lt_one) ht_spec.1, hnot⟩
      have hprev_F₀' : (walkVertex T' (t - 1), walkVertex T' t) ∈ F₀.1 := by
        rwa [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr ht0)] at hprev_F₀
      exact ⟨walkVertex T' (t - 1), walkVertex T' t, walkVertex T' (t + 1),
        hℱ.1 F₀.1 F₀.2 hprev_F₀', hℱ.1 G.1 G.2 htG, hprev_F₀', htG⟩
  have hG_not𝒮 : G ∉ 𝒮 := fun hG𝒮 ↦ hindep hF₀𝒮 hG𝒮 hFG_ne hadjFG
  have hG_out : G ∈ outClassNeighborSet D ℱ 𝒮 := ⟨hG_not𝒮, F₀, hF₀𝒮, hadjFG⟩
  rw [hemp] at hG_out
  exact Set.notMem_empty G hG_out

end PropositionFourTwo

/-! ### 3. Proposition 4.3 (`\label{unilateraltheorem}`) -/
section PropositionFourThree
variable {V C : Type*}

/-- Let $D$ be an $H$-colored digraph without isolated vertices, $\mathscr{F}$ a walk-preservative
$H$-class partition of $A(D)$, and $\mathcal{S}$ a $(k, l)$-kernel in $C_{\mathscr{F}}(D)$ with
$k \geq 3$ and $l \geq 1$. If for every $F \in \mathcal{S}$, $D\langle F \rangle$ is unilateral
and has no sinks, then every kernel by paths in $D\langle \bigcup_{F \in \mathcal{S}} F \rangle$
is a $(k - 1, l + 1, H)$-kernel by walks in $D$. -/
theorem isKLHKernelByWalks_pred_succ_of_forall_isUnilateral {D : Digraph V} {H : Digraph C}
    {ρ : V → V → C} (hD : ∀ v : V, ¬ D.IsIsolatedVertex v) {ℱ : Set (Set (V × V))}
    (hℱ : IsHClassPartition D H ρ ℱ) (hwp : IsWalkPreservative D ℱ) {k l : ℕ} {𝒮 : Set ℱ}
    (h𝒮 : (hClassDigraph D ℱ).IsKLKernel k l 𝒮) (hk : 3 ≤ k)
    (huni : ∀ F ∈ 𝒮, (D.arcInduce F.1).IsUnilateral ∧ (D.arcInduce F.1).IsSinkFree)
    {K : Set (D.arcSpanVerts (⋃₀ (Subtype.val '' 𝒮)))}
    (hK : (D.arcInduce (⋃₀ (Subtype.val '' 𝒮))).IsPathKernel K) :
    IsKLHKernelByWalks D H ρ (k - 1) (l + 1) (Subtype.val '' K) := by
  refine ⟨⟨by omega, ?_⟩,
    isLAbsorbentByHWalks_succ_of_isPathKernel hD hℱ hwp h𝒮.1.isPairwiseIndep h𝒮.2 hK⟩
  have huni_only : ∀ F ∈ 𝒮, (D.arcInduce F.1).IsUnilateral := fun F hF ↦ (huni F hF).1
  intro x₀ hx₀ xₙ hxₙ hx₀xₙ W
  have hWlen : 1 ≤ W.length := by
    cases W with
    | nil => exact (hx₀xₙ rfl).elim
    | cons _ _ => simp
  obtain ⟨y₀, hy₀K, hy₀_eq⟩ := hx₀
  obtain ⟨yₙ, hyₙK, hyₙ_eq⟩ := hxₙ
  obtain ⟨F', hF'𝒮, _, u, huF'⟩ := exists_inClassSet_inter_nonempty_of_isPathKernel hK hy₀K
  rw [hy₀_eq] at huF'
  have hadj_ux₀ : D.Adj u x₀ := hℱ.1 F'.1 F'.2 huF'
  have hx₀F' : x₀ ∈ D.arcSpanVerts F'.1 :=
    Digraph.mem_arcSpanVerts_right hadj_ux₀ huF'
  have ⟨F'', hF''𝒮, hxₙF''⟩ : ∃ F'' ∈ 𝒮, xₙ ∈ D.arcSpanVerts F''.1 := by
    obtain ⟨w₁, ⟨hadj₁, ⟨_, ⟨F'', hF''𝒮, rfl⟩, hmem₁⟩⟩ | ⟨hadj₁, ⟨_, ⟨F'', hF''𝒮, rfl⟩, hmem₁⟩⟩⟩ :=
      Digraph.mem_arcSpanVerts_iff.mp yₙ.2
    · exact ⟨F'', hF''𝒮, hyₙ_eq ▸ Digraph.mem_arcSpanVerts_left hadj₁ hmem₁⟩
    · exact ⟨F'', hF''𝒮, hyₙ_eq ▸ Digraph.mem_arcSpanVerts_right hadj₁ hmem₁⟩
  obtain ⟨z', hadj_out⟩ := Digraph.isSinkFree_iff.mp (huni F'' hF''𝒮).2 ⟨xₙ, hxₙF''⟩
  have hxₙ_out : (xₙ, z'.1) ∈ F''.1 := hadj_out.2
  have hF'F''_ne : F' ≠ F'' :=
    ne_of_mem_isPathKernel_arcInduce_of_isUnilateral huni_only hK hy₀K hyₙK
      (fun h ↦ hx₀xₙ (hy₀_eq.symm.trans ((congrArg Subtype.val h).trans hyₙ_eq)))
      hF'𝒮 (hy₀_eq ▸ hx₀F') (hyₙ_eq ▸ hxₙF'')
  have hobs : (walkObstructionFinset H ρ W).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    obtain ⟨F, hF_arcs, -⟩ := IsHWalk.existsUnique_subset_of_length_pos hℱ hemp hWlen
    have h0_mem : (x₀, walkVertex W 1) ∈ F.1 := by
      have hm := hF_arcs 0 (by omega); rwa [walkVertex_zero] at hm
    have hlast_idx : W.length - 1 < W.length := Nat.sub_lt hWlen Nat.zero_lt_one
    have hlast_mem : (walkVertex W (W.length - 1), xₙ) ∈ F.1 := by
      have hm := hF_arcs (W.length - 1) hlast_idx
      have hv_end : walkVertex W (W.length - 1 + 1) = xₙ := by
        rw [Nat.sub_add_cancel hWlen, walkVertex_length]
      rwa [hv_end] at hm
    have hadj_F'F : (hClassDigraph D ℱ).Adj F' F :=
      ⟨u, x₀, walkVertex W 1, hℱ.1 F'.1 F'.2 huF', hℱ.1 F.1 F.2 h0_mem, huF', h0_mem⟩
    have hadj_FF'' : (hClassDigraph D ℱ).Adj F F'' :=
      ⟨walkVertex W (W.length - 1), xₙ, z'.1,
        hℱ.1 F.1 F.2 hlast_mem, hℱ.1 F''.1 F''.2 hxₙ_out, hlast_mem, hxₙ_out⟩
    let P2 : ArrowWalk (hClassDigraph D ℱ).AdjHom F' F'' :=
      ((ArrowWalk.nil F').cons ⟨hadj_F'F⟩).cons ⟨hadj_FF''⟩
    have hkP2 := h𝒮.1.2 hF'𝒮 hF''𝒮 hF'F''_ne P2
    change k ≤ 2 at hkP2
    omega
  obtain ⟨F₀_set, ⟨hF₀_set, hF₀_mem⟩, -⟩ :=
    hℱ.existsUnique_mem (walkVertex_adj_succ W (by omega : 0 < W.length))
  rw [Nat.zero_add] at hF₀_mem
  let F₀ : ℱ := ⟨F₀_set, hF₀_set⟩
  obtain ⟨Ft, C₀, hC₀len, hFt_mem, _, _⟩ :=
    exists_hClassWalk_of_nonempty_walkObstructionFinset hℱ hx₀xₙ W hobs (F₀ := F₀) hF₀_mem
  have hhLen : hLength H ρ W = C₀.length + 1 := by
    rw [hLength_of_ne H ρ hx₀xₙ W, hC₀len]
  have hx₀_F₀ : x₀ ∈ D.arcSpanVerts F₀.1 := by
    have ha := walkVertex_adj_succ W (by omega : 0 < W.length)
    have hm := hF₀_mem
    rw [walkVertex_zero] at ha hm
    exact Digraph.mem_arcSpanVerts_left ha hm
  have hxₙ_Ft : xₙ ∈ D.arcSpanVerts Ft.1 := by
    have ha := walkVertex_adj_succ W (Nat.sub_lt hWlen Nat.zero_lt_one)
    have hm := hFt_mem
    have hv_end : walkVertex W (W.length - 1 + 1) = xₙ := by
      rw [Nat.sub_add_cancel hWlen, walkVertex_length]
    rw [hv_end] at ha
    rw [walkVertex_length] at hm
    exact Digraph.mem_arcSpanVerts_right ha hm
  by_cases hF₀𝒮 : F₀ ∈ 𝒮
  · by_cases hFt𝒮 : Ft ∈ 𝒮
    · have hne : F₀ ≠ Ft :=
        ne_of_mem_isPathKernel_arcInduce_of_isUnilateral huni_only hK hy₀K hyₙK
          (fun h ↦ hx₀xₙ (hy₀_eq.symm.trans ((congrArg Subtype.val h).trans hyₙ_eq)))
          hF₀𝒮 (hy₀_eq ▸ hx₀_F₀) (hyₙ_eq ▸ hxₙ_Ft)
      have hkC₀ := h𝒮.1.2 hF₀𝒮 hFt𝒮 hne C₀
      omega
    · have hlast_mem : (walkVertex W (W.length - 1), xₙ) ∈ Ft.1 := by
        rwa [walkVertex_length] at hFt_mem
      have hadj_FtF'' : (hClassDigraph D ℱ).Adj Ft F'' :=
        ⟨walkVertex W (W.length - 1), xₙ, z'.1,
          hℱ.1 Ft.1 Ft.2 hlast_mem, hℱ.1 F''.1 F''.2 hxₙ_out, hlast_mem, hxₙ_out⟩
      let C₁ : ArrowWalk (hClassDigraph D ℱ).AdjHom F₀ F'' := C₀.cons ⟨hadj_FtF''⟩
      have hne : F₀ ≠ F'' :=
        ne_of_mem_isPathKernel_arcInduce_of_isUnilateral huni_only hK hy₀K hyₙK
          (fun h ↦ hx₀xₙ (hy₀_eq.symm.trans ((congrArg Subtype.val h).trans hyₙ_eq)))
          hF₀𝒮 (hy₀_eq ▸ hx₀_F₀) (hyₙ_eq ▸ hxₙF'')
      have hkC₁ := h𝒮.1.2 hF₀𝒮 hF''𝒮 hne C₁
      change k ≤ C₀.length + 1 at hkC₁
      omega
  · have h0_mem : (x₀, walkVertex W 1) ∈ F₀.1 := by
      have hm := hF₀_mem; rwa [walkVertex_zero] at hm
    have hadj_F'F₀ : (hClassDigraph D ℱ).Adj F' F₀ :=
      ⟨u, x₀, walkVertex W 1, hℱ.1 F'.1 F'.2 huF', hℱ.1 F₀.1 F₀.2 h0_mem, huF', h0_mem⟩
    let step₀ : ArrowWalk (hClassDigraph D ℱ).AdjHom F' F₀ :=
      (ArrowWalk.nil F').cons ⟨hadj_F'F₀⟩
    by_cases hFt𝒮 : Ft ∈ 𝒮
    · let C₂ : ArrowWalk (hClassDigraph D ℱ).AdjHom F' Ft := step₀.comp C₀
      have hC₂len : C₂.length = 1 + C₀.length := length_comp_eq step₀ C₀
      have hne : F' ≠ Ft :=
        ne_of_mem_isPathKernel_arcInduce_of_isUnilateral huni_only hK hy₀K hyₙK
          (fun h ↦ hx₀xₙ (hy₀_eq.symm.trans ((congrArg Subtype.val h).trans hyₙ_eq)))
          hF'𝒮 (hy₀_eq ▸ hx₀F') (hyₙ_eq ▸ hxₙ_Ft)
      have hkC₂ := h𝒮.1.2 hF'𝒮 hFt𝒮 hne C₂
      omega
    · have hlast_mem : (walkVertex W (W.length - 1), xₙ) ∈ Ft.1 := by
        rwa [walkVertex_length] at hFt_mem
      have hadj_FtF'' : (hClassDigraph D ℱ).Adj Ft F'' :=
        ⟨walkVertex W (W.length - 1), xₙ, z'.1,
          hℱ.1 Ft.1 Ft.2 hlast_mem, hℱ.1 F''.1 F''.2 hxₙ_out, hlast_mem, hxₙ_out⟩
      let C₃ : ArrowWalk (hClassDigraph D ℱ).AdjHom F' F'' :=
        (step₀.comp C₀).cons ⟨hadj_FtF''⟩
      have hC₃len : C₃.length = 1 + C₀.length + 1 := by
        change (step₀.comp C₀).length + 1 = 1 + C₀.length + 1
        rw [length_comp_eq]; rfl
      have hkC₃ := h𝒮.1.2 hF'𝒮 hF''𝒮 hF'F''_ne C₃
      omega

end PropositionFourThree

/-! ### 4. Proposition 4.4 (`\label{propstrong2}`) and Necessity Counterexample -/
section PropositionFourFour
variable {V C : Type*}

private theorem exists_adj_out_of_adj_sc {U : Type*} {G : Digraph U}
    (hsc : G.IsStronglyConnected) {a b : U} (hab : G.Adj a b) (x : U) :
    ∃ y : U, G.Adj x y := by
  by_cases hxa : x = a
  · exact ⟨b, hxa ▸ hab⟩
  · cases (hsc.reflTransGen x a).cases_head with
    | inl heq => exact (hxa heq).elim
    | inr h => obtain ⟨y, hxy, _⟩ := h; exact ⟨y, hxy⟩

private theorem exists_adj_in_of_adj_sc {U : Type*} {G : Digraph U}
    (hsc : G.IsStronglyConnected) {a b : U} (hab : G.Adj a b) (x : U) :
    ∃ y : U, G.Adj y x := by
  by_cases hxb : x = b
  · exact ⟨a, hxb ▸ hab⟩
  · cases (hsc.reflTransGen b x).cases_tail with
    | inl heq => exact (hxb heq).elim
    | inr h => obtain ⟨y, _, hyx⟩ := h; exact ⟨y, hyx⟩

private theorem hLength_cast {D : Digraph V} (H : Digraph C) (ρ : V → V → C)
    {a a' b b' : V} (ha : a = a') (hb : b = b') (W : ArrowWalk D.AdjHom a b) :
    hLength H ρ (ha ▸ hb ▸ W : ArrowWalk D.AdjHom a' b') = hLength H ρ W := by
  subst ha; subst hb; rfl

/-- On an $H$-colored digraph $D$ without isolated vertices, if $\mathscr{F}$ is a
walk-preservative $H$-class partition of $A(D)$ and $\mathcal{S}$ is a $(k, l)$-kernel of
$C_{\mathscr{F}}(D)$ for some $k \geq 2$ and $l \geq 1$ such that for every $F \in \mathcal{S}$,
$D\langle F \rangle$ is strongly connected and contains an obstruction-free vertex in $D$, then $D$
has a $(k + 1, l + 1, H)$-kernel by walks. -/
theorem isKLHKernelByWalks_succ_of_forall_isStronglyConnected_no_isolated {D : Digraph V}
    {H : Digraph C} {ρ : V → V → C} (hD : ∀ v : V, ¬ D.IsIsolatedVertex v)
    {ℱ : Set (Set (V × V))} (hℱ : IsHClassPartition D H ρ ℱ) (hwp : IsWalkPreservative D ℱ)
    {k l : ℕ} {𝒮 : Set ℱ} (h𝒮 : (hClassDigraph D ℱ).IsKLKernel k l 𝒮) (hk : 2 ≤ k)
    (hsc : ∀ F ∈ 𝒮, (D.arcInduce F.1).IsStronglyConnected ∧
      ∃ z ∈ D.arcSpanVerts F.1, IsObstructionFree D H ρ z) :
    ∃ K : Set V, IsKLHKernelByWalks D H ρ (k + 1) (l + 1) K := by
  classical
  let zOf : 𝒮 → V := fun F ↦ Classical.choose (hsc F.1 F.2).2
  have hz_spec : ∀ F : 𝒮,
      zOf F ∈ D.arcSpanVerts F.1.1 ∧ IsObstructionFree D H ρ (zOf F) :=
    fun F ↦ Classical.choose_spec (hsc F.1 F.2).2
  have hz_deg : ∀ Fi : 𝒮, (∃ u : V, D.Adj u (zOf Fi)) ∧ (∃ w : V, D.Adj (zOf Fi) w) := by
    intro Fi
    obtain ⟨⟨a, b⟩, habF⟩ := hℱ.2.1 Fi.1.1 Fi.1.2
    have hadj_ab : D.Adj a b := hℱ.1 Fi.1.1 Fi.1.2 habF
    have haF : a ∈ D.arcSpanVerts Fi.1.1 := Digraph.mem_arcSpanVerts_left hadj_ab habF
    have hbF : b ∈ D.arcSpanVerts Fi.1.1 := Digraph.mem_arcSpanVerts_right hadj_ab habF
    have hab_ind : (D.arcInduce Fi.1.1).Adj ⟨a, haF⟩ ⟨b, hbF⟩ := ⟨hadj_ab, habF⟩
    obtain ⟨u', hu'⟩ := exists_adj_in_of_adj_sc
      (hsc Fi.1 Fi.2).1 hab_ind ⟨zOf Fi, (hz_spec Fi).1⟩
    obtain ⟨w', hw'⟩ := exists_adj_out_of_adj_sc
      (hsc Fi.1 Fi.2).1 hab_ind ⟨zOf Fi, (hz_spec Fi).1⟩
    exact ⟨⟨u'.1, hu'.1⟩, ⟨w'.1, hw'.1⟩⟩
  have hdisj : ∀ {F₁ F₂ : ℱ}, F₁ ∈ 𝒮 → F₂ ∈ 𝒮 → F₁ ≠ F₂ →
      Disjoint (D.arcSpanVerts F₁.1) (D.arcSpanVerts F₂.1) := by
    intro F₁ F₂ hF₁ hF₂ hne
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
    obtain ⟨u', hu'⟩ := exists_adj_in_of_adj_sc (hsc F₁ hF₁).1 hab₁ ⟨x, hxF₁⟩
    obtain ⟨z', hz'⟩ := exists_adj_out_of_adj_sc (hsc F₂ hF₂).1 hab₂ ⟨x, hxF₂⟩
    exact h𝒮.1.isPairwiseIndep hF₁ hF₂ hne ⟨u'.1, x, z'.1, hu'.1, hz'.1, hu'.2, hz'.2⟩
  let D₁ := D.arcInduce (⋃₀ (Subtype.val '' 𝒮))
  let K₀ : Set (D.arcSpanVerts (⋃₀ (Subtype.val '' 𝒮))) :=
    {u | ∃ F : 𝒮, u.1 = zOf F}
  have hK₀ : D₁.IsPathKernel K₀ := by
    refine ⟨?_, ?_⟩
    · rintro u ⟨Fi, hFi⟩ v ⟨Fj, hFj⟩ huv huv_reach
      have hFiFj_ne : Fi ≠ Fj := fun h ↦
        huv (Subtype.ext (hFi.trans ((congrArg zOf h).trans hFj.symm)))
      have hdisj_ij : Disjoint (D.arcSpanVerts Fi.1.1) (D.arcSpanVerts Fj.1.1) :=
        hdisj Fi.2 Fj.2 (Subtype.coe_ne_coe.mpr hFiFj_ne)
      suffices hstay : ∀ {a b : D.arcSpanVerts (⋃₀ (Subtype.val '' 𝒮))},
          ReflTransGen D₁.Adj a b → a.1 ∈ D.arcSpanVerts Fi.1.1 →
          b.1 ∈ D.arcSpanVerts Fi.1.1 from
        Set.disjoint_left.mp hdisj_ij
          (hstay huv_reach (hFi ▸ (hz_spec Fi).1))
          (hFj ▸ (hz_spec Fj).1)
      intro a b hr
      induction hr with
      | refl => exact id
      | @tail x y _ hxy ih =>
        intro ha
        have hx : x.1 ∈ D.arcSpanVerts Fi.1.1 := ih ha
        obtain ⟨dxy, _, ⟨G, hG𝒮, rfl⟩, hxyG⟩ := Digraph.arcInduce_adj.mp hxy
        have hxG : x.1 ∈ D.arcSpanVerts G.1 := Digraph.mem_arcSpanVerts_left dxy hxyG
        have hFiG : Fi.1 = G := by
          by_contra hne
          exact Set.disjoint_left.mp (hdisj Fi.2 hG𝒮 hne) hx hxG
        rw [← hFiG] at hxyG
        exact Digraph.mem_arcSpanVerts_right dxy hxyG
    · intro w _
      obtain ⟨u, ⟨hadj, ⟨_, ⟨F, hF𝒮, rfl⟩, hmem⟩⟩ | ⟨hadj, ⟨_, ⟨F, hF𝒮, rfl⟩, hmem⟩⟩⟩ :=
        Digraph.mem_arcSpanVerts_iff.mp w.2
      · have hwF : w.1 ∈ D.arcSpanVerts F.1 := Digraph.mem_arcSpanVerts_left hadj hmem
        have hzF : zOf ⟨F, hF𝒮⟩ ∈ D.arcSpanVerts F.1 := (hz_spec ⟨F, hF𝒮⟩).1
        have hF_sub : F.1 ⊆ ⋃₀ (Subtype.val '' 𝒮) := Set.subset_sUnion_of_mem ⟨F, hF𝒮, rfl⟩
        have hz_D₁ : zOf ⟨F, hF𝒮⟩ ∈ D.arcSpanVerts (⋃₀ (Subtype.val '' 𝒮)) :=
          Digraph.arcSpanVerts_mono hF_sub hzF
        exact ⟨⟨zOf ⟨F, hF𝒮⟩, hz_D₁⟩, ⟨⟨F, hF𝒮⟩, rfl⟩,
          Digraph.reflTransGen_arcInduce_mono hF_sub
            ((hsc F hF𝒮).1.reflTransGen ⟨w.1, hwF⟩ ⟨zOf ⟨F, hF𝒮⟩, hzF⟩)⟩
      · have hwF : w.1 ∈ D.arcSpanVerts F.1 := Digraph.mem_arcSpanVerts_right hadj hmem
        have hzF : zOf ⟨F, hF𝒮⟩ ∈ D.arcSpanVerts F.1 := (hz_spec ⟨F, hF𝒮⟩).1
        have hF_sub : F.1 ⊆ ⋃₀ (Subtype.val '' 𝒮) := Set.subset_sUnion_of_mem ⟨F, hF𝒮, rfl⟩
        have hz_D₁ : zOf ⟨F, hF𝒮⟩ ∈ D.arcSpanVerts (⋃₀ (Subtype.val '' 𝒮)) :=
          Digraph.arcSpanVerts_mono hF_sub hzF
        exact ⟨⟨zOf ⟨F, hF𝒮⟩, hz_D₁⟩, ⟨⟨F, hF𝒮⟩, rfl⟩,
          Digraph.reflTransGen_arcInduce_mono hF_sub
            ((hsc F hF𝒮).1.reflTransGen ⟨w.1, hwF⟩ ⟨zOf ⟨F, hF𝒮⟩, hzF⟩)⟩
  refine ⟨Subtype.val '' K₀, ⟨by omega, ?_⟩,
    isLAbsorbentByHWalks_succ_of_isPathKernel hD hℱ hwp h𝒮.1.isPairwiseIndep h𝒮.2 hK₀⟩
  intro x₀ hx₀ xₙ hxₙ hx₀xₙ W₀
  obtain ⟨u₀, ⟨Fi, hu₀_eq⟩, hx₀_eq⟩ := hx₀
  obtain ⟨uₙ, ⟨Fj, huₙ_eq⟩, hxₙ_eq⟩ := hxₙ
  have hx₀_z : x₀ = zOf Fi := hx₀_eq.symm.trans hu₀_eq
  have hxₙ_z : xₙ = zOf Fj := hxₙ_eq.symm.trans huₙ_eq
  have hx₀xₙ' : zOf Fi ≠ zOf Fj := by rwa [hx₀_z, hxₙ_z] at hx₀xₙ
  let W : ArrowWalk D.AdjHom (zOf Fi) (zOf Fj) := hx₀_z ▸ hxₙ_z ▸ W₀
  have hW_len_eq : hLength H ρ W = hLength H ρ W₀ := hLength_cast H ρ hx₀_z hxₙ_z W₀
  have hFiFj_ne : Fi ≠ Fj := fun h ↦ hx₀xₙ' (congrArg zOf h)
  have hWlen : 1 ≤ W.length := by
    by_contra h0
    have heq0 : W.length = 0 := by omega
    have hv0 : walkVertex W 0 = walkVertex W W.length := by rw [heq0]
    exact hx₀xₙ' ((walkVertex_zero W).symm.trans (hv0.trans (walkVertex_length W)))
  have hobs : (walkObstructionFinset H ρ W).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    obtain ⟨F, hF_arcs, -⟩ := IsHWalk.existsUnique_subset_of_length_pos hℱ hemp hWlen
    have h0_mem : (zOf Fi, walkVertex W 1) ∈ F.1 := by
      have hm := hF_arcs 0 (by omega); rwa [walkVertex_zero] at hm
    have h0_adj : D.Adj (zOf Fi) (walkVertex W 1) := by
      have ha := walkVertex_adj_succ W (by omega : 0 < W.length); rwa [walkVertex_zero] at ha
    have hlast_idx : W.length - 1 < W.length := Nat.sub_lt hWlen Nat.zero_lt_one
    have hlast_mem : (walkVertex W (W.length - 1), zOf Fj) ∈ F.1 := by
      have hm := hF_arcs (W.length - 1) hlast_idx
      have hv_end : walkVertex W (W.length - 1 + 1) = zOf Fj := by
        rw [Nat.sub_add_cancel hWlen, walkVertex_length]
      rwa [hv_end] at hm
    have hlast_adj : D.Adj (walkVertex W (W.length - 1)) (zOf Fj) := by
      have ha := walkVertex_adj_succ W hlast_idx
      have hv_end : walkVertex W (W.length - 1 + 1) = zOf Fj := by
        rw [Nat.sub_add_cancel hWlen, walkVertex_length]
      rwa [hv_end] at ha
    have hFi_eq_F : Fi.1 = F :=
      ((hz_spec Fi).2.existsUnique_mem_arcSpanVerts hℱ (hz_deg Fi).1 (hz_deg Fi).2).unique
        (hz_spec Fi).1 (Digraph.mem_arcSpanVerts_left h0_adj h0_mem)
    have hFj_eq_F : Fj.1 = F :=
      ((hz_spec Fj).2.existsUnique_mem_arcSpanVerts hℱ (hz_deg Fj).1 (hz_deg Fj).2).unique
        (hz_spec Fj).1 (Digraph.mem_arcSpanVerts_right hlast_adj hlast_mem)
    exact hFiFj_ne (Subtype.ext (hFi_eq_F.trans hFj_eq_F.symm))
  obtain ⟨G₀_set, ⟨hG₀_set, hG₀_mem⟩, -⟩ :=
    hℱ.existsUnique_mem (walkVertex_adj_succ W (by omega : 0 < W.length))
  rw [Nat.zero_add] at hG₀_mem
  let G₀ : ℱ := ⟨G₀_set, hG₀_set⟩
  obtain ⟨Gt, C', hC'len, hGt_mem, _, _⟩ :=
    exists_hClassWalk_of_nonempty_walkObstructionFinset hℱ hx₀xₙ' W hobs (F₀ := G₀) hG₀_mem
  have h0_mem : (zOf Fi, walkVertex W 1) ∈ G₀.1 := by
    have hm := hG₀_mem; rwa [walkVertex_zero] at hm
  have h0_adj : D.Adj (zOf Fi) (walkVertex W 1) := by
    have ha := walkVertex_adj_succ W (by omega : 0 < W.length); rwa [walkVertex_zero] at ha
  have hlast_idx : W.length - 1 < W.length := Nat.sub_lt hWlen Nat.zero_lt_one
  have hlast_mem : (walkVertex W (W.length - 1), zOf Fj) ∈ Gt.1 := by
    rwa [walkVertex_length] at hGt_mem
  have hlast_adj : D.Adj (walkVertex W (W.length - 1)) (zOf Fj) := by
    have ha := walkVertex_adj_succ W hlast_idx
    have hv_end : walkVertex W (W.length - 1 + 1) = zOf Fj := by
      rw [Nat.sub_add_cancel hWlen, walkVertex_length]
    rwa [hv_end] at ha
  have hFi_eq_G₀ : Fi.1 = G₀ :=
    ((hz_spec Fi).2.existsUnique_mem_arcSpanVerts hℱ (hz_deg Fi).1 (hz_deg Fi).2).unique
      (hz_spec Fi).1 (Digraph.mem_arcSpanVerts_left h0_adj h0_mem)
  have hFj_eq_Gt : Fj.1 = Gt :=
    ((hz_spec Fj).2.existsUnique_mem_arcSpanVerts hℱ (hz_deg Fj).1 (hz_deg Fj).2).unique
      (hz_spec Fj).1 (Digraph.mem_arcSpanVerts_right hlast_adj hlast_mem)
  have hG₀𝒮 : G₀ ∈ 𝒮 := hFi_eq_G₀ ▸ Fi.2
  have hGt𝒮 : Gt ∈ 𝒮 := hFj_eq_Gt ▸ Fj.2
  have hG₀Gt_ne : G₀ ≠ Gt := fun heq ↦
    hFiFj_ne (Subtype.ext (hFi_eq_G₀.trans (heq.trans hFj_eq_Gt.symm)))
  have hkC' := h𝒮.1.2 hG₀𝒮 hGt𝒮 hG₀Gt_ne C'
  rw [← hW_len_eq, hLength_of_ne H ρ hx₀xₙ' W, ← hC'len]
  omega

/-- Let $D$ be an $H$-colored digraph, $\mathscr{F}$ a walk-preservative $H$-class partition of
$A(D)$, and $\mathcal{S}$ a $(k, l)$-kernel of $C_{\mathscr{F}}(D)$ for some $k \geq 2$ and
$l \geq 1$. If for every $F \in \mathcal{S}$, $D\langle F \rangle$ is strongly connected and has an
obstruction-free vertex in $D$, then $D$ has a $(k + 1, l + 1, H)$-kernel by walks. -/
theorem exists_isKLHKernelByWalks_succ_of_forall_isStronglyConnected_of_two_le {D : Digraph V}
    {H : Digraph C} {ρ : V → V → C} {ℱ : Set (Set (V × V))} (hℱ : IsHClassPartition D H ρ ℱ)
    (hwp : IsWalkPreservative D ℱ) {k l : ℕ} {𝒮 : Set ℱ}
    (h𝒮 : (hClassDigraph D ℱ).IsKLKernel k l 𝒮) (hk : 2 ≤ k)
    (hsc : ∀ F ∈ 𝒮, (D.arcInduce F.1).IsStronglyConnected ∧
      ∃ z ∈ D.arcSpanVerts F.1, IsObstructionFree D H ρ z) :
    ∃ K : Set V, IsKLHKernelByWalks D H ρ (k + 1) (l + 1) K := by
  let D' := D.induce D.nonIsolatedSet
  let ρ' := restrictColor ρ D.nonIsolatedSet
  let ℱ' := nonIsolatedClassPartition D ℱ
  have hℱ' : IsHClassPartition D' H ρ' ℱ' := isHClassPartition_nonIsolatedClassPartition hℱ
  have hwp' : IsWalkPreservative D' ℱ' := hwp.nonIsolated hℱ
  let iso := hClassDigraphNonIsolatedIso hℱ
  let 𝒮' : Set ℱ' := iso.symm '' 𝒮
  have h𝒮' : (hClassDigraph D' ℱ').IsKLKernel k l 𝒮' :=
    (Digraph.Iso.isKLKernel_image_iff iso.symm).mpr h𝒮
  have hsc' : ∀ F' ∈ 𝒮', (D'.arcInduce F'.1).IsStronglyConnected ∧
      ∃ z ∈ D'.arcSpanVerts F'.1, IsObstructionFree D' H ρ' z := by
    rintro _ ⟨F, hF𝒮, rfl⟩
    obtain ⟨hF_sc, z, hzF, hz_obs⟩ := hsc F hF𝒮
    have hz_noniso : z ∈ D.nonIsolatedSet :=
      Digraph.arcSpanVerts_subset_nonIsolatedSet D F.1 hzF
    have hzF' : (⟨z, hz_noniso⟩ : D.nonIsolatedSet) ∈
        D'.arcSpanVerts (iso.symm F).1 := by
      obtain ⟨u, hzu | huz⟩ := Digraph.mem_arcSpanVerts_iff.mp hzF
      · exact Digraph.mem_arcSpanVerts_iff.mpr
          ⟨⟨u, Digraph.arcSpanVerts_subset_nonIsolatedSet D F.1
            (Digraph.mem_arcSpanVerts_right hzu.1 hzu.2)⟩,
            .inl ⟨Digraph.induce_adj.mpr hzu.1, hzu.2⟩⟩
      · exact Digraph.mem_arcSpanVerts_iff.mpr
          ⟨⟨u, Digraph.arcSpanVerts_subset_nonIsolatedSet D F.1
            (Digraph.mem_arcSpanVerts_left huz.1 huz.2)⟩,
            .inr ⟨Digraph.induce_adj.mpr huz.1, huz.2⟩⟩
    refine ⟨?_, ⟨z, hz_noniso⟩, hzF', fun u w huz hzw ↦
      hz_obs (Digraph.induce_adj.mp huz) (Digraph.induce_adj.mp hzw)⟩
    intro a b
    have haF : a.1.1 ∈ D.arcSpanVerts F.1 := by
      obtain ⟨u, hau | hua⟩ := Digraph.mem_arcSpanVerts_iff.mp a.2
      · exact Digraph.mem_arcSpanVerts_left (Digraph.induce_adj.mp hau.1) hau.2
      · exact Digraph.mem_arcSpanVerts_right (Digraph.induce_adj.mp hua.1) hua.2
    have hbF : b.1.1 ∈ D.arcSpanVerts F.1 := by
      obtain ⟨u, hbu | hub⟩ := Digraph.mem_arcSpanVerts_iff.mp b.2
      · exact Digraph.mem_arcSpanVerts_left (Digraph.induce_adj.mp hbu.1) hbu.2
      · exact Digraph.mem_arcSpanVerts_right (Digraph.induce_adj.mp hub.1) hub.2
    have hr := hF_sc.reflTransGen ⟨a.1.1, haF⟩ ⟨b.1.1, hbF⟩
    suffices hlift : ∀ {p q : D.arcSpanVerts F.1},
        ReflTransGen (D.arcInduce F.1).Adj p q →
        ∀ (hp : p.1 ∈ D.nonIsolatedSet) (hq : q.1 ∈ D.nonIsolatedSet)
          (hp' : (⟨p.1, hp⟩ : D.nonIsolatedSet) ∈ D'.arcSpanVerts (iso.symm F).1)
          (hq' : (⟨q.1, hq⟩ : D.nonIsolatedSet) ∈ D'.arcSpanVerts (iso.symm F).1),
          ReflTransGen (D'.arcInduce (iso.symm F).1).Adj ⟨⟨p.1, hp⟩, hp'⟩ ⟨⟨q.1, hq⟩, hq'⟩ from
      hlift hr a.1.2 b.1.2 a.2 b.2
    intro p q hr₀
    induction hr₀ with
    | refl => intro _ _ _ _; exact .refl
    | @tail x y _ hxy ih =>
      intro hx hy hx' hy'
      have hx_noniso : x.1 ∈ D.nonIsolatedSet :=
        Digraph.arcSpanVerts_subset_nonIsolatedSet D F.1
          (Digraph.mem_arcSpanVerts_left hxy.1 hxy.2)
      have hx_span' : (⟨x.1, hx_noniso⟩ : D.nonIsolatedSet) ∈ D'.arcSpanVerts (iso.symm F).1 :=
        Digraph.mem_arcSpanVerts_iff.mpr
          ⟨⟨y.1, hy⟩, .inl ⟨Digraph.induce_adj.mpr hxy.1, hxy.2⟩⟩
      exact (ih hx hx_noniso hx' hx_span').tail ⟨Digraph.induce_adj.mpr hxy.1, hxy.2⟩
  obtain ⟨K', hK'⟩ := isKLHKernelByWalks_succ_of_forall_isStronglyConnected_no_isolated
    Digraph.not_isIsolatedVertex_induce_nonIsolatedSet hℱ' hwp' h𝒮' hk hsc'
  exact ⟨(Subtype.val '' K') ∪ {x : V | D.IsIsolatedVertex x},
    isKLHKernelByWalks_union_isolated_of_induce (by omega) (by omega) hK'⟩

/-- Let $D$ be an $H$-colored digraph, $\mathscr{F}$ a walk-preservative $H$-class partition of
$A(D)$, and $\mathcal{S}$ a $(k, l)$-kernel of $C_{\mathscr{F}}(D)$ for some $k \geq 3$ and
$l \geq 1$. If for every $F \in \mathcal{S}$, $D\langle F \rangle$ is strongly connected and has an
obstruction-free vertex in $D$, then $D$ has a $(k + 1, l + 1, H)$-kernel by walks. -/
theorem exists_isKLHKernelByWalks_succ_of_forall_isStronglyConnected {D : Digraph V} {H : Digraph C}
    {ρ : V → V → C} {ℱ : Set (Set (V × V))} (hℱ : IsHClassPartition D H ρ ℱ)
    (hwp : IsWalkPreservative D ℱ) {k l : ℕ} {𝒮 : Set ℱ}
    (h𝒮 : (hClassDigraph D ℱ).IsKLKernel k l 𝒮) (hk : 3 ≤ k)
    (hsc : ∀ F ∈ 𝒮, (D.arcInduce F.1).IsStronglyConnected ∧
      ∃ z ∈ D.arcSpanVerts F.1, IsObstructionFree D H ρ z) :
    ∃ K : Set V, IsKLHKernelByWalks D H ρ (k + 1) (l + 1) K :=
  exists_isKLHKernelByWalks_succ_of_forall_isStronglyConnected_of_two_le hℱ hwp h𝒮 (by omega) hsc

end PropositionFourFour

end Papers.arxiv_2105_00044
