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

public import Papers.arxiv_2105_00044.FirstResults

/-!
# Walk-Preservative Absorbency, Tightness Witnesses, and Path-Kernel Selection

This module formalizes the second half of Section 3 (Proposition 3.9, the sharpness and necessity
examples of Figures 1 and 2, Lemma 3.10, and Proposition 3.11) of Hortensia Galeana-Sánchez and
Miguel Tecpa-Galván, *On $(k,l,H)$-kernels by walks and the $H$-class digraph*
(`arXiv:2105.00044v2`):

1. **Proposition 3.9 (`\label{c1.p2}`)**: `isLAbsorbentByHWalks_succ_of_isPathKernel` — if $D$ has
   no isolated vertices, $\mathscr{F}$ is a walk-preservative $H$-class partition of $A(D)$, and
   $\mathcal{S}$ is an independent and $l$-absorbent set in $C_{\mathscr{F}}(D)$ ($l \geq 1$), then
   every path-kernel $K$ of $D\langle \bigcup_{F \in \mathcal{S}} F \rangle$ is an
   $(l + 1, H)$-absorbent set by walks in $D$.
2. **Tightness and necessity witnesses (Figures 1 and 2, lines 302–316)**:
   because the external image files `Imagen1` and `Imagen2` referenced by `\includegraphics` are
   omitted from the arXiv source archive, `proposition3_9_tightness_witness` and
   `proposition3_9_not_walkPreservative_counterexample` construct explicit finite loopless
   $H$-colored digraphs matching every parameter and mathematical claim of the text accompanying
   Figures 1 and 2 ($6$ color classes with $l = 3$ and $K = \{x_4\}$ not $(r, H)$-absorbent for
   $r \in \{1, 2, 3\}$, and $5$ color classes with $(F_2, F_3) \in A(C_{\mathscr{F}}(D))$,
   $x_3 \in V(D\langle F_2 \rangle)$ blocking walk-preservativeness, $l = 4$, and no path-kernel of
   $D\langle F_5 \rangle$ being $(5, H)$-absorbent by walks in $D$).
3. **Lemma 3.10 (`\label{c1.l0}`) & Proposition 3.11 (`\label{c1.p1bis}`)**:
   `exists_inClassSet_inter_nonempty_of_isPathKernel` and
   `exists_isPathKernel_subset_arcSpanVerts_outClassNeighborSet` (selecting a path-kernel of
   $D\langle \bigcup_{F \in \mathcal{S}} F \rangle$ contained in
   $V(D\langle \bigcup_{G \in N^{+}(\mathcal{S})} G \rangle)$ when $C_{\mathscr{F}}(D)$ has no
   sinks).

## Main declarations

- `isLAbsorbentByHWalks_succ_of_isPathKernel`
- `proposition3_9_tightness_witness`, `proposition3_9_not_walkPreservative_counterexample`
- `exists_inClassSet_inter_nonempty_of_isPathKernel`,
  `exists_isPathKernel_subset_arcSpanVerts_outClassNeighborSet`

## Source correspondence

- `main.tex` (`arXiv:2105.00044v2`, Section 3, lines 272–359):
  - `\label{c1.p2}` (Proposition 3.9): `isLAbsorbentByHWalks_succ_of_isPathKernel`
  - Figure 1 tightness witness (lines 302–308): `proposition3_9_tightness_witness`
  - Figure 2 walk-preservative necessity witness (lines 310–316):
    `proposition3_9_not_walkPreservative_counterexample`
  - `\label{c1.l0}` (Lemma 3.10): `exists_inClassSet_inter_nonempty_of_isPathKernel`
  - `\label{c1.p1bis}` (Proposition 3.11):
    `exists_isPathKernel_subset_arcSpanVerts_outClassNeighborSet`

## Formalization notes

None in this module (see `Papers/arxiv-2105.00044/README.md` `## Formalization Notes` for Lemma
3.1(b) and Proposition 4.4).
-/

@[expose] public section

open Finset Function Relation TauCeti

namespace Papers.arxiv_2105_00044

/-! ### 1. Walk-Preservative Absorbency Lifting -/
section AbsorbentLifting
variable {V C : Type*}

private theorem isHWalk_mapArrowWalk_arcInduceHom {D : Digraph V} {H : Digraph C}
    {ρ : V → V → C} {F : Set (V × V)}
    (hF : IsHDigraph (D.arcInduce F) H (restrictColor ρ (D.arcSpanVerts F)))
    {x y : D.arcSpanVerts F} (T₀ : ArrowWalk (D.arcInduce F).AdjHom x y) :
    IsHWalk H ρ ((Digraph.arcInduceHom D F).mapArrowWalk T₀) := by
  let T := (Digraph.arcInduceHom D F).mapArrowWalk T₀
  have hT₀ : IsHWalk H (restrictColor ρ (D.arcSpanVerts F)) T₀ := hF.isHWalk T₀
  have hlen : T.length = T₀.length := (Digraph.arcInduceHom D F).length_mapArrowWalk T₀
  have hverts : ∀ i, walkVertex T i = (walkVertex T₀ i).1 := by
    intro i
    have hv : T.vertices = T₀.vertices.map Subtype.val :=
      (Digraph.arcInduceHom D F).vertices_mapArrowWalk T₀
    rw [walkVertex_def, walkVertex_def, hv, List.getD_eq_getElem?_getD,
      List.getD_eq_getElem?_getD, List.getElem?_map]
    cases T₀.vertices[i]? with
    | none => rfl
    | some z => rfl
  by_cases hxy : x = y
  · have hxy1 : (D.arcInduceHom F) x = (D.arcInduceHom F) y :=
      congrArg (D.arcInduceHom F) hxy
    ext i
    rw [mem_walkObstructionFinset_of_eq hxy1, hlen]
    simp only [Finset.notMem_empty, iff_false, not_and, not_not]
    intro hi
    have hnot := (mem_walkObstructionFinset_of_eq hxy T₀).not.mp
      (by rw [isHWalk_iff.mp hT₀]; exact Finset.notMem_empty i)
    rw [hverts, hverts, hverts]
    by_contra hno
    exact hnot ⟨hi, hno⟩
  · have hxy1 : (D.arcInduceHom F) x ≠ (D.arcInduceHom F) y := by
      rw [Digraph.arcInduceHom_apply, Digraph.arcInduceHom_apply]
      exact fun h ↦ hxy (Subtype.ext h)
    ext i
    rw [mem_walkObstructionFinset_of_ne hxy1, hlen]
    simp only [Finset.notMem_empty, iff_false, not_and, not_not]
    intro hi1 hilt
    have hnot := (mem_walkObstructionFinset_of_ne hxy T₀).not.mp
      (by rw [isHWalk_iff.mp hT₀]; exact Finset.notMem_empty i)
    rw [hverts, hverts, hverts]
    by_contra hno
    exact hnot ⟨hi1, hilt, hno⟩

private theorem isLAbsorbentByHWalks_succ_of_mem_arcSpanVerts {D : Digraph V} {H : Digraph C}
    {ρ : V → V → C} {ℱ : Set (Set (V × V))} (hℱ : IsHClassPartition D H ρ ℱ)
    (hwp : IsWalkPreservative D ℱ) {𝒮 : Set ℱ}
    (hD' : IsHDigraph (D.arcInduce (⋃₀ (Subtype.val '' 𝒮))) H
      (restrictColor ρ (D.arcSpanVerts (⋃₀ (Subtype.val '' 𝒮)))))
    {l : ℕ} (hl : (hClassDigraph D ℱ).IsLAbsorbent l 𝒮)
    {K : Set (D.arcSpanVerts (⋃₀ (Subtype.val '' 𝒮)))}
    (hK : (D.arcInduce (⋃₀ (Subtype.val '' 𝒮))).IsPathKernel K)
    {x₀ : V} (hx₀K : x₀ ∉ Subtype.val '' K)
    (hx₀D' : x₀ ∉ D.arcSpanVerts (⋃₀ (Subtype.val '' 𝒮)))
    {F₀ : Set (V × V)} (hF₀ : F₀ ∈ ℱ) (hx₀F₀ : x₀ ∈ D.arcSpanVerts F₀) :
    ∃ s ∈ Subtype.val '' K, ∃ W : ArrowWalk D.AdjHom x₀ s, hLength H ρ W ≤ l + 1 := by
  have hF₀_not𝒮 : (⟨F₀, hF₀⟩ : ℱ) ∉ 𝒮 := fun hmem𝒮 ↦
    hx₀D' (Digraph.arcSpanVerts_mono
      (Set.subset_sUnion_of_mem (S := Subtype.val '' 𝒮) ⟨⟨F₀, hF₀⟩, hmem𝒮, rfl⟩) hx₀F₀)
  obtain ⟨Fr, hFr𝒮, P, hPlen⟩ := hl.2 hF₀_not𝒮
  have hstep : ∀ (m : ℕ) (hm : m ≤ P.length),
      ∃ (z : V) (hz : z ∈ D.arcSpanVerts (walkVertex P m).1)
        (W : ArrowWalk D.AdjHom x₀ z), hLength H ρ W ≤ m := by
    intro m
    induction m with
    | zero =>
      intro _
      rw [walkVertex_zero]
      exact ⟨x₀, hx₀F₀, .nil x₀, by rw [hLength_nil]⟩
    | succ m ih =>
      intro hm
      obtain ⟨zm, hzm, Wm, hWm⟩ := ih (by omega)
      have hadjP : (hClassDigraph D ℱ).Adj (walkVertex P m) (walkVertex P (m + 1)) :=
        walkVertex_adj_succ P (by omega)
      obtain ⟨zm1, hzm1G, hreach_m⟩ := hwp hadjP ⟨zm, hzm⟩
      obtain ⟨Tm₀⟩ :=
        (D.arcInduce (walkVertex P m).1).nonempty_arrowWalk_iff_reflTransGen.mpr hreach_m
      let Tm := (Digraph.arcInduceHom D (walkVertex P m).1).mapArrowWalk Tm₀
      have hFm : IsHDigraph (D.arcInduce (walkVertex P m).1) H
          (restrictColor ρ (D.arcSpanVerts (walkVertex P m).1)) := by
        intro a b c hab hbc
        obtain ⟨dab, haF⟩ := Digraph.arcInduce_adj.mp hab
        obtain ⟨dbc, hbF⟩ := Digraph.arcInduce_adj.mp hbc
        rw [restrictColor_apply, restrictColor_apply]
        exact (hℱ.2.2.2.2 dab dbc).mpr ⟨(walkVertex P m).1, (walkVertex P m).2, haF, hbF⟩
      have hTm_hwalk : IsHWalk H ρ Tm := isHWalk_mapArrowWalk_arcInduceHom hFm Tm₀
      by_cases h1 : zm = zm1.1
      · have hWm' : hLength H ρ (h1 ▸ Wm) = hLength H ρ Wm := by cases h1; rfl
        refine ⟨zm1.1, hzm1G, h1 ▸ Wm, ?_⟩
        rw [hWm']; exact hWm.trans (Nat.le_succ m)
      · by_cases h2 : x₀ = zm1.1
        · let Wnil : ArrowWalk D.AdjHom x₀ zm1.1 := h2 ▸ (.nil x₀)
          have hWnil : hLength H ρ Wnil = 0 := by
            dsimp [Wnil]; cases h2; exact hLength_nil H ρ _
          exact ⟨zm1.1, hzm1G, Wnil, by omega⟩
        · by_cases h3 : x₀ = zm
          · let Wtm : ArrowWalk D.AdjHom x₀ zm1.1 := h3 ▸ Tm
            have hWtm : hLength H ρ Wtm = 1 := by
              dsimp [Wtm]; cases h3; exact hTm_hwalk.hLength_eq_one_of_ne h1
            exact ⟨zm1.1, hzm1G, Wtm, by omega⟩
          · refine ⟨zm1.1, hzm1G, Wm.comp Tm, ?_⟩
            rcases hLength_comp_eq_or_eq_succ h3 h1 h2 Wm Tm hTm_hwalk with heq | heq <;>
              omega
  obtain ⟨zr, hzr_Fr, Wr, hWr⟩ := hstep P.length le_rfl
  rw [walkVertex_length] at hzr_Fr
  have hzr_D' : zr ∈ D.arcSpanVerts (⋃₀ (Subtype.val '' 𝒮)) :=
    Digraph.arcSpanVerts_mono
      (Set.subset_sUnion_of_mem (S := Subtype.val '' 𝒮) ⟨Fr, hFr𝒮, rfl⟩) hzr_Fr
  by_cases hzrK : (⟨zr, hzr_D'⟩ : D.arcSpanVerts (⋃₀ (Subtype.val '' 𝒮))) ∈ K
  · exact ⟨zr, ⟨⟨zr, hzr_D'⟩, hzrK, rfl⟩, Wr, by omega⟩
  · obtain ⟨y, hyK, ⟨Tr₀⟩⟩ :=
      Digraph.isAbsorbentByPaths_iff_nonempty_arrowWalk.mp hK.isAbsorbentByPaths hzrK
    let Tr := (Digraph.arcInduceHom D (⋃₀ (Subtype.val '' 𝒮))).mapArrowWalk Tr₀
    have hzry : zr ≠ y.1 := fun heq ↦ by
      have hsub : (⟨zr, hzr_D'⟩ : D.arcSpanVerts (⋃₀ (Subtype.val '' 𝒮))) = y := Subtype.ext heq
      exact hzrK (hsub ▸ hyK)
    have hxy : x₀ ≠ y.1 := fun heq ↦ hx₀K ⟨y, hyK, heq.symm⟩
    have hTr_hwalk : IsHWalk H ρ Tr := isHWalk_mapArrowWalk_arcInduceHom hD' Tr₀
    by_cases hxzr : x₀ = zr
    · let Wtr : ArrowWalk D.AdjHom x₀ y.1 := hxzr ▸ Tr
      have hWtr : hLength H ρ Wtr = 1 := by
        dsimp [Wtr]; cases hxzr; exact hTr_hwalk.hLength_eq_one_of_ne hxy
      exact ⟨y.1, ⟨y, hyK, rfl⟩, Wtr, by omega⟩
    · refine ⟨y.1, ⟨y, hyK, rfl⟩, Wr.comp Tr, ?_⟩
      rcases hLength_comp_eq_or_eq_succ hxzr hzry hxy Wr Tr hTr_hwalk with heq | heq <;>
        omega

/-- Let `D` be an `H`-colored digraph without isolated vertices, `ℱ` a walk-preservative `H`-class
partition of `A(D)`, and `𝒮` an independent and `l`-absorbent set in `C_ℱ(D)` (`l ≥ 1`). If `K` is
a kernel by paths in `D⟨⋃_{F ∈ 𝒮} F⟩`, then `Subtype.val '' K` is an `(l + 1, H)`-absorbent set by
walks in `D`. -/
theorem isLAbsorbentByHWalks_succ_of_isPathKernel {D : Digraph V} {H : Digraph C}
    {ρ : V → V → C} (hD : ∀ v : V, ¬ D.IsIsolatedVertex v) {ℱ : Set (Set (V × V))}
    (hℱ : IsHClassPartition D H ρ ℱ) (hwp : IsWalkPreservative D ℱ) {𝒮 : Set ℱ}
    (hindep : (hClassDigraph D ℱ).IsPairwiseIndep 𝒮) {l : ℕ}
    (hl : (hClassDigraph D ℱ).IsLAbsorbent l 𝒮)
    {K : Set (D.arcSpanVerts (⋃₀ (Subtype.val '' 𝒮)))}
    (hK : (D.arcInduce (⋃₀ (Subtype.val '' 𝒮))).IsPathKernel K) :
    IsLAbsorbentByHWalks D H ρ (l + 1) (Subtype.val '' K) := by
  refine ⟨by omega, fun x₀ hx₀K ↦ ?_⟩
  have hD' : IsHDigraph (D.arcInduce (⋃₀ (Subtype.val '' 𝒮))) H
      (restrictColor ρ (D.arcSpanVerts (⋃₀ (Subtype.val '' 𝒮)))) :=
    isHDigraph_arcInduce_sUnion_of_isPairwiseIndep hℱ hindep
  by_cases hx₀D' : x₀ ∈ D.arcSpanVerts (⋃₀ (Subtype.val '' 𝒮))
  · have hx₀_notK : (⟨x₀, hx₀D'⟩ : D.arcSpanVerts (⋃₀ (Subtype.val '' 𝒮))) ∉ K :=
      fun hm ↦ hx₀K ⟨⟨x₀, hx₀D'⟩, hm, rfl⟩
    obtain ⟨y, hyK, ⟨T₀⟩⟩ :=
      Digraph.isAbsorbentByPaths_iff_nonempty_arrowWalk.mp hK.isAbsorbentByPaths hx₀_notK
    let T := (Digraph.arcInduceHom D (⋃₀ (Subtype.val '' 𝒮))).mapArrowWalk T₀
    have hx₀y : x₀ ≠ y.1 := fun heq ↦ hx₀K ⟨y, hyK, heq.symm⟩
    have hT_hwalk : IsHWalk H ρ T := isHWalk_mapArrowWalk_arcInduceHom hD' T₀
    refine ⟨y.1, ⟨y, hyK, rfl⟩, T, ?_⟩
    rw [hT_hwalk.hLength_eq_one_of_ne hx₀y]
    omega
  · have hx₀_sUnion : x₀ ∈ D.arcSpanVerts (⋃₀ ℱ) := by
      rw [hℱ.2.2.2.1]
      by_contra hnot
      apply hD x₀
      rw [Digraph.isIsolatedVertex_iff]
      intro w₀
      exact ⟨fun h ↦ hnot (Digraph.mem_arcSpanVerts_left h h),
        fun h ↦ hnot (Digraph.mem_arcSpanVerts_right h h)⟩
    obtain ⟨w₀, ⟨hadj₀, ⟨F₀, hF₀, hmem₀⟩⟩ | ⟨hadj₀, ⟨F₀, hF₀, hmem₀⟩⟩⟩ :=
      Digraph.mem_arcSpanVerts_iff.mp hx₀_sUnion
    · exact isLAbsorbentByHWalks_succ_of_mem_arcSpanVerts hℱ hwp hD' hl hK hx₀K hx₀D' hF₀
        (Digraph.mem_arcSpanVerts_left hadj₀ hmem₀)
    · exact isLAbsorbentByHWalks_succ_of_mem_arcSpanVerts hℱ hwp hD' hl hK hx₀K hx₀D' hF₀
        (Digraph.mem_arcSpanVerts_right hadj₀ hmem₀)

end AbsorbentLifting

/-! ### 2. Tightness and Walk-Preservative Necessity Witnesses -/
section SharpnessWitnesses

private theorem isWalkPreservative_of_subsingleton_classes {V : Type*} {D : Digraph V}
    {ℱ : Set (Set (V × V))} (hsub : ∀ A ∈ ℱ, A.Subsingleton) :
    IsWalkPreservative D ℱ := by
  intro F G hadj z
  obtain ⟨u, v, w, huv, hvw, huF, hvG⟩ := hadj
  have hvF : v ∈ D.arcSpanVerts F.1 := Digraph.mem_arcSpanVerts_right huv huF
  have hvG' : v ∈ D.arcSpanVerts G.1 := Digraph.mem_arcSpanVerts_left hvw hvG
  obtain ⟨y, ⟨hzy_adj, hzy_mem⟩ | ⟨hyz_adj, hyz_mem⟩⟩ := Digraph.mem_arcSpanVerts_iff.mp z.2
  · have heq := hsub F.1 F.2 hzy_mem huF
    have hzu : z.1 = u := congrArg Prod.fst heq
    have hz_eq : z = ⟨u, Digraph.mem_arcSpanVerts_left huv huF⟩ := Subtype.ext hzu
    exact ⟨⟨v, hvF⟩, hvG', hz_eq ▸ ReflTransGen.single ⟨huv, huF⟩⟩
  · have heq := hsub F.1 F.2 hyz_mem huF
    have hzv : z.1 = v := congrArg Prod.snd heq
    have hz_eq : z = ⟨v, hvF⟩ := Subtype.ext hzv
    exact ⟨⟨v, hvF⟩, hvG', hz_eq ▸ ReflTransGen.refl⟩

/-- Tightness of the `(l + 1)` absorbency bound: on a loopless 5-vertex digraph `D` without
isolated vertices, partitioned into 6 distinct color classes `F c = {e ∈ A(D) | ρ e = c}`
(`c : Fin 6`) forming a walk-preservative `H`-class partition of `A(D)`, `𝒮 = {F 5}` is
independent and `3`-absorbent in `C_ℱ(D)` and `K = {4}` is a path-kernel of `D⟨F 5⟩` that is
`(4, H)`-absorbent by walks in `D`, yet not `(r, H)`-absorbent by walks in `D` for any
`r ∈ {1, 2, 3}`. -/
theorem proposition3_9_tightness_witness :
    ∃ (D : Digraph (Fin 5)) (H : Digraph (Fin 6)) (ρ : Fin 5 → Fin 5 → Fin 6)
      (ℱ : Set (Set (Fin 5 × Fin 5))) (𝒮 : Set ℱ)
      (K : Set (D.arcSpanVerts (⋃₀ (Subtype.val '' 𝒮)))),
      D.IsLoopless ∧
      (∀ v : Fin 5, ¬ D.IsIsolatedVertex v) ∧
      ℱ = Set.range (fun c : Fin 6 ↦ {e ∈ D.arcSet | ρ e.1 e.2 = c}) ∧
      Function.Injective (fun c : Fin 6 ↦ {e ∈ D.arcSet | ρ e.1 e.2 = c}) ∧
      IsHClassPartition D H ρ ℱ ∧
      IsWalkPreservative D ℱ ∧
      (hClassDigraph D ℱ).IsPairwiseIndep 𝒮 ∧
      (hClassDigraph D ℱ).IsLAbsorbent 3 𝒮 ∧
      (D.arcInduce (⋃₀ (Subtype.val '' 𝒮))).IsPathKernel K ∧
      Subtype.val '' K = {4} ∧
      IsLAbsorbentByHWalks D H ρ 4 (Subtype.val '' K) ∧
      (∀ r ∈ ({1, 2, 3} : Set ℕ), ¬ IsLAbsorbentByHWalks D H ρ r (Subtype.val '' K)) := by
  let arcColor? : Fin 5 → Fin 5 → Option (Fin 6) := fun u v ↦
    if u == 0 && v == 1 then some 0
    else if u == 1 && v == 2 then some 1
    else if u == 2 && v == 3 then some 2
    else if u == 4 && v == 2 then some 3
    else if u == 4 && v == 3 then some 4
    else if u == 3 && v == 4 then some 5
    else none
  let D : Digraph (Fin 5) := { Adj u v := (arcColor? u v).isSome = true }
  let H : Digraph (Fin 6) := ⊥
  let ρ : Fin 5 → Fin 5 → Fin 6 := fun u v ↦ (arcColor? u v).getD 0
  let F : Fin 6 → Set (Fin 5 × Fin 5) := fun c ↦ {e ∈ D.arcSet | ρ e.1 e.2 = c}
  let ℱ : Set (Set (Fin 5 × Fin 5)) := Set.range F
  have hF_eq : ∀ (c : Fin 6) (u v : Fin 5), (u, v) ∈ F c ↔ arcColor? u v = some c := by
    intro c u v
    change ((arcColor? u v).isSome = true ∧ (arcColor? u v).getD 0 = c) ↔ arcColor? u v = some c
    revert c u v; decide
  have hinj : Function.Injective F := by
    intro c₁ c₂ heq
    have hmem : ∀ c : Fin 6, ∃ e : Fin 5 × Fin 5, arcColor? e.1 e.2 = some c := by decide
    obtain ⟨⟨u, v⟩, huv⟩ := hmem c₁
    have h1 : (u, v) ∈ F c₁ := (hF_eq c₁ u v).mpr huv
    rw [heq, hF_eq c₂ u v] at h1
    exact Option.some.inj (huv.symm.trans h1)
  have hloopless : D.IsLoopless :=
    Digraph.isLoopless_iff.mpr (by dsimp only [D, arcColor?]; decide)
  have hnoiso : ∀ v : Fin 5, ¬ D.IsIsolatedVertex v := by
    intro v hv
    simp only [Digraph.isIsolatedVertex_iff] at hv
    revert v hv
    dsimp only [D, arcColor?]
    decide
  have hpart : IsHClassPartition D H ρ ℱ := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rintro _ ⟨c, rfl⟩ _ he; exact he.1
    · rintro _ ⟨c, rfl⟩
      have hmem : ∀ c : Fin 6, ∃ e : Fin 5 × Fin 5, arcColor? e.1 e.2 = some c := by decide
      obtain ⟨⟨u, v⟩, huv⟩ := hmem c
      exact ⟨(u, v), (hF_eq c u v).mpr huv⟩
    · rintro _ ⟨c₁, rfl⟩ _ ⟨c₂, rfl⟩ hne
      rw [Set.disjoint_left]
      intro ⟨u, v⟩ h1 h2
      exact hne (congrArg F (h1.2.symm.trans h2.2))
    · ext ⟨u, v⟩
      simp only [ℱ, F, Set.mem_sUnion, Set.mem_range, exists_exists_eq_and, Set.mem_ofPred,
        Digraph.mem_arcSet_iff]
      exact ⟨fun ⟨_, h, _⟩ ↦ h, fun h ↦ ⟨ρ u v, h, rfl⟩⟩
    · intro u v w _ _
      simp only [H, Digraph.bot_adj, false_iff, not_exists, not_and]
      rintro _ ⟨c, rfl⟩ h1 h2
      rw [hF_eq] at h1 h2
      fin_cases c <;> (revert u v w h1 h2; decide)
  have hsub : ∀ A ∈ ℱ, A.Subsingleton := by
    rintro _ ⟨c, rfl⟩ ⟨u₁, v₁⟩ h1 ⟨u₂, v₂⟩ h2
    rw [hF_eq] at h1 h2
    have huniq : ∀ (c : Fin 6) (a₁ b₁ a₂ b₂ : Fin 5),
        arcColor? a₁ b₁ = some c → arcColor? a₂ b₂ = some c → a₁ = a₂ ∧ b₁ = b₂ := by
      intro c'
      fin_cases c' <;> decide
    obtain ⟨hu, hv⟩ := huniq c u₁ v₁ u₂ v₂ h1 h2
    exact Prod.ext hu hv
  have hwp : IsWalkPreservative D ℱ := isWalkPreservative_of_subsingleton_classes hsub
  let F₀ : ℱ := ⟨F 0, ⟨0, rfl⟩⟩
  let F₁ : ℱ := ⟨F 1, ⟨1, rfl⟩⟩
  let F₂ : ℱ := ⟨F 2, ⟨2, rfl⟩⟩
  let F₃ : ℱ := ⟨F 3, ⟨3, rfl⟩⟩
  let F₄ : ℱ := ⟨F 4, ⟨4, rfl⟩⟩
  let F₅ : ℱ := ⟨F 5, ⟨5, rfl⟩⟩
  let 𝒮 : Set ℱ := {F₅}
  have hindep : (hClassDigraph D ℱ).IsPairwiseIndep 𝒮 :=
    fun _ ha _ hb hne ↦ (hne (ha.trans hb.symm)).elim
  have hadj01 : (hClassDigraph D ℱ).Adj F₀ F₁ :=
    ⟨0, 1, 2, by decide, by decide, (hF_eq 0 0 1).mpr rfl, (hF_eq 1 1 2).mpr rfl⟩
  have hadj12 : (hClassDigraph D ℱ).Adj F₁ F₂ :=
    ⟨1, 2, 3, by decide, by decide, (hF_eq 1 1 2).mpr rfl, (hF_eq 2 2 3).mpr rfl⟩
  have hadj25 : (hClassDigraph D ℱ).Adj F₂ F₅ :=
    ⟨2, 3, 4, by decide, by decide, (hF_eq 2 2 3).mpr rfl, (hF_eq 5 3 4).mpr rfl⟩
  have hadj32 : (hClassDigraph D ℱ).Adj F₃ F₂ :=
    ⟨4, 2, 3, by decide, by decide, (hF_eq 3 4 2).mpr rfl, (hF_eq 2 2 3).mpr rfl⟩
  have hadj45 : (hClassDigraph D ℱ).Adj F₄ F₅ :=
    ⟨4, 3, 4, by decide, by decide, (hF_eq 4 4 3).mpr rfl, (hF_eq 5 3 4).mpr rfl⟩
  have habs3 : (hClassDigraph D ℱ).IsLAbsorbent 3 𝒮 := by
    refine ⟨by omega, fun G hG ↦ ?_⟩
    rcases G with ⟨_, ⟨c, rfl⟩⟩
    fin_cases c
    · exact ⟨F₅, rfl,
        (((ArrowWalk.nil F₀).cons ⟨hadj01⟩).cons ⟨hadj12⟩).cons ⟨hadj25⟩, le_rfl⟩
    · exact ⟨F₅, rfl,
        ((ArrowWalk.nil F₁).cons ⟨hadj12⟩).cons ⟨hadj25⟩, by change 2 ≤ 3; omega⟩
    · exact ⟨F₅, rfl, (ArrowWalk.nil F₂).cons ⟨hadj25⟩, by change 1 ≤ 3; omega⟩
    · exact ⟨F₅, rfl,
        ((ArrowWalk.nil F₃).cons ⟨hadj32⟩).cons ⟨hadj25⟩, by change 2 ≤ 3; omega⟩
    · exact ⟨F₅, rfl, (ArrowWalk.nil F₄).cons ⟨hadj45⟩, by change 1 ≤ 3; omega⟩
    · exact (hG rfl).elim
  have h34_mem : ((3 : Fin 5), (4 : Fin 5)) ∈ ⋃₀ (Subtype.val '' 𝒮) :=
    ⟨F 5, ⟨F₅, rfl, rfl⟩, (hF_eq 5 3 4).mpr rfl⟩
  have h4_span : (4 : Fin 5) ∈ D.arcSpanVerts (⋃₀ (Subtype.val '' 𝒮)) :=
    Digraph.mem_arcSpanVerts_right (by decide : D.Adj 3 4) h34_mem
  let K : Set (D.arcSpanVerts (⋃₀ (Subtype.val '' 𝒮))) := {⟨4, h4_span⟩}
  have hK : (D.arcInduce (⋃₀ (Subtype.val '' 𝒮))).IsPathKernel K := by
    refine ⟨fun a ha b hb hne _ ↦ hne (ha.trans hb.symm), fun u hu ↦ ?_⟩
    have hu_34 : u.1 = 3 ∨ u.1 = 4 := by
      obtain ⟨w, ⟨_, hm⟩ | ⟨_, hm⟩⟩ := Digraph.mem_arcSpanVerts_iff.mp u.2
      · simp only [𝒮, Set.image_singleton, Set.sUnion_singleton] at hm
        have hm' := (hF_eq 5 u.1 w).mp hm
        have h3 : ∀ a b : Fin 5, arcColor? a b = some 5 → a = 3 := by decide
        exact .inl (h3 u.1 w hm')
      · simp only [𝒮, Set.image_singleton, Set.sUnion_singleton] at hm
        have hm' := (hF_eq 5 w u.1).mp hm
        have h4 : ∀ a b : Fin 5, arcColor? a b = some 5 → b = 4 := by decide
        exact .inr (h4 w u.1 hm')
    rcases hu_34 with hu3 | hu4
    · refine ⟨⟨4, h4_span⟩, rfl, ReflTransGen.single ⟨?_, ?_⟩⟩
      · rw [hu3]; exact (by decide : D.Adj 3 4)
      · rw [hu3]; exact h34_mem
    · exact (hu (Subtype.ext hu4)).elim
  have hK_img : Subtype.val '' K = ({4} : Set (Fin 5)) := by
    ext x; simp [K]
  have habs4 : IsLAbsorbentByHWalks D H ρ 4 (Subtype.val '' K) :=
    isLAbsorbentByHWalks_succ_of_isPathKernel hnoiso hpart hwp hindep habs3 hK
  have hstep_val : ∀ a b : Fin 5, D.Adj a b → b.val ≤ a.val + 1 := by
    dsimp only [D, arcColor?]; decide
  have hwalk_val : ∀ {a b : Fin 5} (W : ArrowWalk D.AdjHom a b), b.val ≤ a.val + W.length := by
    intro a b W
    induction W with
    | nil => simp
    | @cons x y p e ih =>
      have hxy := hstep_val x y e.down
      change y.val ≤ a.val + (ArrowWalk.length p + 1)
      omega
  have hnot_r : ∀ r ∈ ({1, 2, 3} : Set ℕ), ¬ IsLAbsorbentByHWalks D H ρ r (Subtype.val '' K) := by
    intro r hr hLr
    have hr3 : r ≤ 3 := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hr
      omega
    have h0_notK : (0 : Fin 5) ∉ Subtype.val '' K := by
      rw [hK_img]; decide
    obtain ⟨s, hs, W, hW⟩ := hLr.2 h0_notK
    rw [hK_img, Set.mem_singleton_iff] at hs
    subst hs
    have h4_le : 4 ≤ W.length := by
      have hv := hwalk_val W
      simpa using hv
    have hbot := hLength_bot_eq_length_of_ne ρ (by decide : (0 : Fin 5) ≠ 4) W
    have hH : H = (⊥ : Digraph (Fin 6)) := rfl
    rw [hH, hbot] at hW
    omega
  exact ⟨D, H, ρ, ℱ, 𝒮, K, hloopless, hnoiso, rfl, hinj, hpart, hwp, hindep, habs3, hK, hK_img,
    habs4, hnot_r⟩

/-- Necessity of walk-preservativeness for absorbency lifting: on a loopless 6-vertex digraph `D`
without isolated vertices, partitioned into 5 distinct color classes `F c = {e ∈ A(D) | ρ e = c}`
(`c : Fin 5`) forming an `H`-class partition `ℱ` of `A(D)`, there is an arc `(F 1, F 2)` of
`C_ℱ(D)` and a vertex `3 ∈ V(D⟨F 1⟩)` admitting no walk in `D⟨F 1⟩` to `V(D⟨F 2⟩)` (so `ℱ` is not
walk-preservative), while `𝒮 = {F 4}` is independent and `4`-absorbent in `C_ℱ(D)` yet no
path-kernel of `D⟨F 4⟩` is `(5, H)`-absorbent by walks in `D`. -/
theorem proposition3_9_not_walkPreservative_counterexample :
    ∃ (D : Digraph (Fin 6)) (H : Digraph (Fin 5)) (ρ : Fin 6 → Fin 6 → Fin 5)
      (ℱ : Set (Set (Fin 6 × Fin 6))) (F₂ F₃ : ℱ) (h3 : (3 : Fin 6) ∈ D.arcSpanVerts F₂.1)
      (𝒮 : Set ℱ) (K : Set (D.arcSpanVerts (⋃₀ (Subtype.val '' 𝒮)))),
      D.IsLoopless ∧
      (∀ v : Fin 6, ¬ D.IsIsolatedVertex v) ∧
      ℱ = Set.range (fun c : Fin 5 ↦ {e ∈ D.arcSet | ρ e.1 e.2 = c}) ∧
      Function.Injective (fun c : Fin 5 ↦ {e ∈ D.arcSet | ρ e.1 e.2 = c}) ∧
      IsHClassPartition D H ρ ℱ ∧
      (hClassDigraph D ℱ).Adj F₂ F₃ ∧
      (∀ w : D.arcSpanVerts F₂.1, w.1 ∈ D.arcSpanVerts F₃.1 →
        ¬ ReflTransGen (D.arcInduce F₂.1).Adj ⟨3, h3⟩ w) ∧
      ¬ IsWalkPreservative D ℱ ∧
      (hClassDigraph D ℱ).IsPairwiseIndep 𝒮 ∧
      (hClassDigraph D ℱ).IsLAbsorbent 4 𝒮 ∧
      (D.arcInduce (⋃₀ (Subtype.val '' 𝒮))).IsPathKernel K ∧
      (∀ K', (D.arcInduce (⋃₀ (Subtype.val '' 𝒮))).IsPathKernel K' →
        ¬ IsLAbsorbentByHWalks D H ρ 5 (Subtype.val '' K')) := by
  let arcColor? : Fin 6 → Fin 6 → Option (Fin 5) := fun u v ↦
    if u == 0 && v == 1 then some 0
    else if (u == 1 && v == 2) || (u == 0 && v == 3) then some 1
    else if u == 2 && v == 4 then some 2
    else if u == 4 && v == 5 then some 3
    else if u == 5 && v == 0 then some 4
    else none
  let D : Digraph (Fin 6) := { Adj u v := (arcColor? u v).isSome = true }
  let H : Digraph (Fin 5) := ⊥
  let ρ : Fin 6 → Fin 6 → Fin 5 := fun u v ↦ (arcColor? u v).getD 0
  let F : Fin 5 → Set (Fin 6 × Fin 6) := fun c ↦ {e ∈ D.arcSet | ρ e.1 e.2 = c}
  let ℱ : Set (Set (Fin 6 × Fin 6)) := Set.range F
  have hF_eq : ∀ (c : Fin 5) (u v : Fin 6), (u, v) ∈ F c ↔ arcColor? u v = some c := by
    intro c u v
    change ((arcColor? u v).isSome = true ∧ (arcColor? u v).getD 0 = c) ↔ arcColor? u v = some c
    revert c u v; decide
  have hinj : Function.Injective F := by
    intro c₁ c₂ heq
    have hmem : ∀ c : Fin 5, ∃ e : Fin 6 × Fin 6, arcColor? e.1 e.2 = some c := by decide
    obtain ⟨⟨u, v⟩, huv⟩ := hmem c₁
    have h1 : (u, v) ∈ F c₁ := (hF_eq c₁ u v).mpr huv
    rw [heq, hF_eq c₂ u v] at h1
    exact Option.some.inj (huv.symm.trans h1)
  have hloopless : D.IsLoopless :=
    Digraph.isLoopless_iff.mpr (by dsimp only [D, arcColor?]; decide)
  have hnoiso : ∀ v : Fin 6, ¬ D.IsIsolatedVertex v := by
    intro v hv
    simp only [Digraph.isIsolatedVertex_iff] at hv
    revert v hv
    dsimp only [D, arcColor?]
    decide
  have hpart : IsHClassPartition D H ρ ℱ := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rintro _ ⟨c, rfl⟩ _ he; exact he.1
    · rintro _ ⟨c, rfl⟩
      have hmem : ∀ c : Fin 5, ∃ e : Fin 6 × Fin 6, arcColor? e.1 e.2 = some c := by decide
      obtain ⟨⟨u, v⟩, huv⟩ := hmem c
      exact ⟨(u, v), (hF_eq c u v).mpr huv⟩
    · rintro _ ⟨c₁, rfl⟩ _ ⟨c₂, rfl⟩ hne
      rw [Set.disjoint_left]
      intro ⟨u, v⟩ h1 h2
      exact hne (congrArg F (h1.2.symm.trans h2.2))
    · ext ⟨u, v⟩
      simp only [ℱ, F, Set.mem_sUnion, Set.mem_range, exists_exists_eq_and, Set.mem_ofPred,
        Digraph.mem_arcSet_iff]
      exact ⟨fun ⟨_, h, _⟩ ↦ h, fun h ↦ ⟨ρ u v, h, rfl⟩⟩
    · intro u v w _ _
      simp only [H, Digraph.bot_adj, false_iff, not_exists, not_and]
      rintro _ ⟨c, rfl⟩ h1 h2
      rw [hF_eq] at h1 h2
      fin_cases c <;> (revert u v w h1 h2; decide)
  let c₀ : ℱ := ⟨F 0, ⟨0, rfl⟩⟩
  let c₁ : ℱ := ⟨F 1, ⟨1, rfl⟩⟩
  let c₂ : ℱ := ⟨F 2, ⟨2, rfl⟩⟩
  let c₃ : ℱ := ⟨F 3, ⟨3, rfl⟩⟩
  let c₄ : ℱ := ⟨F 4, ⟨4, rfl⟩⟩
  have hadj01 : (hClassDigraph D ℱ).Adj c₀ c₁ :=
    ⟨0, 1, 2, by decide, by decide, (hF_eq 0 0 1).mpr rfl, (hF_eq 1 1 2).mpr rfl⟩
  have hadj12 : (hClassDigraph D ℱ).Adj c₁ c₂ :=
    ⟨1, 2, 4, by decide, by decide, (hF_eq 1 1 2).mpr rfl, (hF_eq 2 2 4).mpr rfl⟩
  have hadj23 : (hClassDigraph D ℱ).Adj c₂ c₃ :=
    ⟨2, 4, 5, by decide, by decide, (hF_eq 2 2 4).mpr rfl, (hF_eq 3 4 5).mpr rfl⟩
  have hadj34 : (hClassDigraph D ℱ).Adj c₃ c₄ :=
    ⟨4, 5, 0, by decide, by decide, (hF_eq 3 4 5).mpr rfl, (hF_eq 4 5 0).mpr rfl⟩
  have h3_c₁ : (3 : Fin 6) ∈ D.arcSpanVerts c₁.1 :=
    Digraph.mem_arcSpanVerts_right (by decide : D.Adj 0 3) ((hF_eq 1 0 3).mpr rfl)
  have h3_sink : ∀ z : Fin 6, ¬ D.Adj 3 z := by
    dsimp only [D, arcColor?]; decide
  have h3_trap : ∀ {a b : Fin 6}, ReflTransGen D.Adj a b → a = 3 → b = 3 := by
    intro a b hr ha
    induction hr with
    | refl => exact ha
    | @tail x y _ hxy ih => exact (h3_sink y (ih ▸ hxy)).elim
  have hno_walk_c₁c₂ : ∀ w : D.arcSpanVerts c₁.1, w.1 ∈ D.arcSpanVerts c₂.1 →
      ¬ ReflTransGen (D.arcInduce c₁.1).Adj ⟨3, h3_c₁⟩ w := by
    intro w hw₂ hr
    have hw_reach : ReflTransGen D.Adj 3 w.1 := by
      suffices h : ∀ {p q : D.arcSpanVerts c₁.1},
          ReflTransGen (D.arcInduce c₁.1).Adj p q → ReflTransGen D.Adj p.1 q.1 from h hr
      intro p q hpq
      induction hpq with
      | refl => exact .refl
      | @tail x y _ hxy ih => exact ih.tail hxy.1
    have hw3 : w.1 = 3 := h3_trap hw_reach rfl
    have hno2L : ∀ u : Fin 6, arcColor? 3 u ≠ some 2 := by decide
    have hno2R : ∀ u : Fin 6, arcColor? u 3 ≠ some 2 := by decide
    obtain ⟨u, ⟨_, hm⟩ | ⟨_, hm⟩⟩ := Digraph.mem_arcSpanVerts_iff.mp hw₂
    · exact hno2L u (hw3 ▸ (hF_eq 2 w.1 u).mp hm)
    · exact hno2R u (hw3 ▸ (hF_eq 2 u w.1).mp hm)
  have hnot_wp : ¬ IsWalkPreservative D ℱ := by
    intro hwp
    obtain ⟨w, hw₂, hr⟩ := hwp hadj12 ⟨3, h3_c₁⟩
    exact hno_walk_c₁c₂ w hw₂ hr
  let 𝒮 : Set ℱ := {c₄}
  have hindep : (hClassDigraph D ℱ).IsPairwiseIndep 𝒮 :=
    fun _ ha _ hb hne ↦ (hne (ha.trans hb.symm)).elim
  have habs4 : (hClassDigraph D ℱ).IsLAbsorbent 4 𝒮 := by
    refine ⟨by omega, fun G hG ↦ ?_⟩
    rcases G with ⟨_, ⟨c, rfl⟩⟩
    fin_cases c
    · exact ⟨c₄, rfl,
        ((((ArrowWalk.nil c₀).cons ⟨hadj01⟩).cons ⟨hadj12⟩).cons ⟨hadj23⟩).cons ⟨hadj34⟩, le_rfl⟩
    · exact ⟨c₄, rfl,
        (((ArrowWalk.nil c₁).cons ⟨hadj12⟩).cons ⟨hadj23⟩).cons ⟨hadj34⟩, by change 3 ≤ 4; omega⟩
    · exact ⟨c₄, rfl,
        ((ArrowWalk.nil c₂).cons ⟨hadj23⟩).cons ⟨hadj34⟩, by change 2 ≤ 4; omega⟩
    · exact ⟨c₄, rfl, (ArrowWalk.nil c₃).cons ⟨hadj34⟩, by change 1 ≤ 4; omega⟩
    · exact (hG rfl).elim
  have h50_mem : ((5 : Fin 6), (0 : Fin 6)) ∈ ⋃₀ (Subtype.val '' 𝒮) :=
    ⟨F 4, ⟨c₄, rfl, rfl⟩, (hF_eq 4 5 0).mpr rfl⟩
  have h0_span : (0 : Fin 6) ∈ D.arcSpanVerts (⋃₀ (Subtype.val '' 𝒮)) :=
    Digraph.mem_arcSpanVerts_right (by decide : D.Adj 5 0) h50_mem
  let K : Set (D.arcSpanVerts (⋃₀ (Subtype.val '' 𝒮))) := {⟨0, h0_span⟩}
  have hspan_50 : ∀ y : D.arcSpanVerts (⋃₀ (Subtype.val '' 𝒮)), y.1 = 5 ∨ y.1 = 0 := by
    intro y
    obtain ⟨w, ⟨_, hm⟩ | ⟨_, hm⟩⟩ := Digraph.mem_arcSpanVerts_iff.mp y.2
    · simp only [𝒮, Set.image_singleton, Set.sUnion_singleton] at hm
      have hm' := (hF_eq 4 y.1 w).mp hm
      have h5 : ∀ a b : Fin 6, arcColor? a b = some 4 → a = 5 := by decide
      exact .inl (h5 y.1 w hm')
    · simp only [𝒮, Set.image_singleton, Set.sUnion_singleton] at hm
      have hm' := (hF_eq 4 w y.1).mp hm
      have h0 : ∀ a b : Fin 6, arcColor? a b = some 4 → b = 0 := by decide
      exact .inr (h0 w y.1 hm')
  have hK : (D.arcInduce (⋃₀ (Subtype.val '' 𝒮))).IsPathKernel K := by
    refine ⟨fun a ha b hb hne _ ↦ hne (ha.trans hb.symm), fun u hu ↦ ?_⟩
    rcases hspan_50 u with hu5 | hu0
    · refine ⟨⟨0, h0_span⟩, rfl, ReflTransGen.single ⟨?_, ?_⟩⟩
      · rw [hu5]; exact (by decide : D.Adj 5 0)
      · rw [hu5]; exact h50_mem
    · exact (hu (Subtype.ext hu0)).elim
  have hnot5 : ∀ K', (D.arcInduce (⋃₀ (Subtype.val '' 𝒮))).IsPathKernel K' →
      ¬ IsLAbsorbentByHWalks D H ρ 5 (Subtype.val '' K') := by
    intro K' _ h5
    have h3_notK' : (3 : Fin 6) ∉ Subtype.val '' K' := by
      rintro ⟨y, _, hy3⟩
      rcases hspan_50 y with h | h <;> omega
    obtain ⟨s, ⟨y, _, rfl⟩, W, _⟩ := h5.2 h3_notK'
    have hy3 : y.1 = 3 := h3_trap (D.nonempty_arrowWalk_iff_reflTransGen.mp ⟨W⟩) rfl
    rcases hspan_50 y with h | h <;> omega
  exact ⟨D, H, ρ, ℱ, c₁, c₂, h3_c₁, 𝒮, K, hloopless, hnoiso, rfl, hinj, hpart, hadj12,
    hno_walk_c₁c₂, hnot_wp, hindep, habs4, hK, hnot5⟩

end SharpnessWitnesses

/-! ### 3. In-Class Intersection and Path-Kernel Selection in $N^{+}(\mathcal{S})$ -/
section KernelSelection
variable {V : Type*}

/-- Let `D` be a digraph and `ℱ : Set (Set (V × V))` a family of arc sets. If `𝒮 : Set ℱ` and `K`
is a kernel by paths in `D⟨⋃_{F ∈ 𝒮} F⟩`, then for every `x ∈ K`, there exists `F ∈ 𝒮` with
`F.1 ∈ inClassSet ℱ x.1`. -/
theorem exists_inClassSet_inter_nonempty_of_isPathKernel {D : Digraph V}
    {ℱ : Set (Set (V × V))} {𝒮 : Set ℱ}
    {K : Set (D.arcSpanVerts (⋃₀ (Subtype.val '' 𝒮)))}
    (hK : (D.arcInduce (⋃₀ (Subtype.val '' 𝒮))).IsPathKernel K)
    {x : D.arcSpanVerts (⋃₀ (Subtype.val '' 𝒮))} (hx : x ∈ K) :
    ∃ F ∈ 𝒮, F.1 ∈ inClassSet ℱ x.1 := by
  obtain ⟨z, hzx⟩ :=
    isPathKernel_exists_inDegree_ne_zero Digraph.not_isIsolatedVertex_arcInduce hK hx
  obtain ⟨_, _, ⟨F, hF𝒮, rfl⟩, hzxF⟩ := Digraph.arcInduce_adj.mp hzx
  exact ⟨F, hF𝒮, F.2, z.1, hzxF⟩

private theorem exists_pathKernel_swap_of_mem_arcSpanVerts {D : Digraph V} {ℱ : Set (Set (V × V))}
    (hwp : IsWalkPreservative D ℱ) (hsinks : (hClassDigraph D ℱ).IsLoopedSinkFree) {𝒮 : Set ℱ}
    (hindep : (hClassDigraph D ℱ).IsPairwiseIndep 𝒮)
    {N : Set (D.arcSpanVerts (⋃₀ (Subtype.val '' 𝒮)))}
    (hN_pk : (D.arcInduce (⋃₀ (Subtype.val '' 𝒮))).IsPathKernel N)
    {x₀ : D.arcSpanVerts (⋃₀ (Subtype.val '' 𝒮))} (hx₀N : x₀ ∈ N)
    (hx₀_notV₂ : x₀.1 ∉ D.arcSpanVerts (⋃₀ (Subtype.val '' outClassNeighborSet D ℱ 𝒮)))
    {F : ℱ} (hF𝒮 : F ∈ 𝒮) (hx₀F : x₀.1 ∈ D.arcSpanVerts F.1) :
    ∃ N' : Set (D.arcSpanVerts (⋃₀ (Subtype.val '' 𝒮))),
      (D.arcInduce (⋃₀ (Subtype.val '' 𝒮))).IsPathKernel N' ∧
      {u | u ∈ N' ∧ u.1 ∉ D.arcSpanVerts (⋃₀ (Subtype.val '' outClassNeighborSet D ℱ 𝒮))} ⊂
        {u | u ∈ N ∧ u.1 ∉ D.arcSpanVerts (⋃₀ (Subtype.val '' outClassNeighborSet D ℱ 𝒮))} := by
  let D₁ := D.arcInduce (⋃₀ (Subtype.val '' 𝒮))
  let V₂ := D.arcSpanVerts (⋃₀ (Subtype.val '' outClassNeighborSet D ℱ 𝒮))
  obtain ⟨G, hGF, hadjFG⟩ := Digraph.isLoopedSinkFree_iff.mp hsinks F
  have hG_not𝒮 : G ∉ 𝒮 := fun hG𝒮 ↦ hindep hF𝒮 hG𝒮 hGF.symm hadjFG
  have hG_out : G ∈ outClassNeighborSet D ℱ 𝒮 := ⟨hG_not𝒮, F, hF𝒮, hadjFG⟩
  obtain ⟨z, hzG, hreach_xz⟩ := hwp hadjFG ⟨x₀.1, hx₀F⟩
  have hF_sub : F.1 ⊆ ⋃₀ (Subtype.val '' 𝒮) := Set.subset_sUnion_of_mem ⟨F, hF𝒮, rfl⟩
  have hz_D₁ : z.1 ∈ D.arcSpanVerts (⋃₀ (Subtype.val '' 𝒮)) :=
    Digraph.arcSpanVerts_mono hF_sub z.2
  let z' : D.arcSpanVerts (⋃₀ (Subtype.val '' 𝒮)) := ⟨z.1, hz_D₁⟩
  have hz'_V₂ : z'.1 ∈ V₂ :=
    Digraph.arcSpanVerts_mono
      (Set.subset_sUnion_of_mem (S := Subtype.val '' outClassNeighborSet D ℱ 𝒮) ⟨G, hG_out, rfl⟩)
      hzG
  have hxz'_ne : x₀ ≠ z' := fun h ↦ hx₀_notV₂ ((congrArg Subtype.val h) ▸ hz'_V₂)
  have hreach₁ : ReflTransGen D₁.Adj x₀ z' :=
    Digraph.reflTransGen_arcInduce_mono hF_sub hreach_xz
  have hz'_notN : z' ∉ N := fun hz'N ↦ hN_pk.isIndepByPaths hx₀N hz'N hxz'_ne hreach₁
  have hreach_back : ReflTransGen D₁.Adj z' x₀ := by
    obtain ⟨y, hyN, hzy⟩ := hN_pk.isAbsorbentByPaths hz'_notN
    have hyx₀ : y = x₀ := by
      by_contra hyne
      exact hN_pk.isIndepByPaths hx₀N hyN (Ne.symm hyne) (hreach₁.trans hzy)
    exact hyx₀ ▸ hzy
  let N' : Set (D.arcSpanVerts (⋃₀ (Subtype.val '' 𝒮))) := insert z' (N \ {x₀})
  have hN'_pk : D₁.IsPathKernel N' := by
    refine ⟨?_, ?_⟩
    · intro u hu v hv huv huv_reach
      rcases Set.mem_insert_iff.mp hu with rfl | ⟨huN, hux₀⟩ <;>
        rcases Set.mem_insert_iff.mp hv with rfl | ⟨hvN, hvx₀⟩
      · exact huv rfl
      · exact hN_pk.isIndepByPaths hx₀N hvN (fun h ↦ hvx₀ h.symm) (hreach₁.trans huv_reach)
      · exact hN_pk.isIndepByPaths huN hx₀N hux₀ (huv_reach.trans hreach_back)
      · exact hN_pk.isIndepByPaths huN hvN huv huv_reach
    · intro u huN'
      by_cases hux₀ : u = x₀
      · subst hux₀
        exact ⟨z', Set.mem_insert z' _, hreach₁⟩
      · have huN : u ∉ N := fun hm ↦ huN' (.inr ⟨hm, hux₀⟩)
        obtain ⟨v, hvN, huv⟩ := hN_pk.isAbsorbentByPaths huN
        by_cases hvx₀ : v = x₀
        · subst hvx₀
          exact ⟨z', Set.mem_insert z' _, huv.trans hreach₁⟩
        · exact ⟨v, .inr ⟨hvN, hvx₀⟩, huv⟩
  refine ⟨N', hN'_pk, ⟨fun u ⟨huN', huV₂⟩ ↦ ?_, fun hsub ↦ ?_⟩⟩
  · rcases Set.mem_insert_iff.mp huN' with rfl | ⟨huN, _⟩
    · exact absurd hz'_V₂ huV₂
    · exact ⟨huN, huV₂⟩
  · obtain ⟨hx₀N', _⟩ := hsub ⟨hx₀N, hx₀_notV₂⟩
    rcases Set.mem_insert_iff.mp hx₀N' with heq | ⟨_, hne⟩
    · exact hxz'_ne heq
    · exact hne rfl

/-- Let `D` be a finite digraph, `ℱ` a walk-preservative family of arc sets
(`IsWalkPreservative D ℱ`) such that `C_ℱ(D)` has no sinks (`(hClassDigraph D ℱ).IsLoopedSinkFree`),
and `𝒮` an independent set in `C_ℱ(D)`. Then there exists a kernel by paths `N` in
`D⟨⋃_{F ∈ 𝒮} F⟩` such that
`Subtype.val '' N ⊆ D.arcSpanVerts (⋃₀ (Subtype.val '' outClassNeighborSet D ℱ 𝒮))`. -/
theorem exists_isPathKernel_subset_arcSpanVerts_outClassNeighborSet [Finite V]
    {D : Digraph V} {ℱ : Set (Set (V × V))} (hwp : IsWalkPreservative D ℱ)
    (hsinks : (hClassDigraph D ℱ).IsLoopedSinkFree) {𝒮 : Set ℱ}
    (hindep : (hClassDigraph D ℱ).IsPairwiseIndep 𝒮) :
    ∃ N : Set (D.arcSpanVerts (⋃₀ (Subtype.val '' 𝒮))),
      (D.arcInduce (⋃₀ (Subtype.val '' 𝒮))).IsPathKernel N ∧
      Subtype.val '' N ⊆
        D.arcSpanVerts (⋃₀ (Subtype.val '' outClassNeighborSet D ℱ 𝒮)) := by
  classical
  cases nonempty_fintype V
  let D₁ := D.arcInduce (⋃₀ (Subtype.val '' 𝒮))
  let V₂ := D.arcSpanVerts (⋃₀ (Subtype.val '' outClassNeighborSet D ℱ 𝒮))
  let Kernels : Finset (Set (D.arcSpanVerts (⋃₀ (Subtype.val '' 𝒮)))) :=
    Finset.univ.filter fun N ↦ D₁.IsPathKernel N
  have hKernels_ne : Kernels.Nonempty := by
    obtain ⟨N₀, hN₀⟩ := Digraph.exists_isPathKernel D₁
    exact ⟨N₀, Finset.mem_filter.mpr ⟨Finset.mem_univ N₀, hN₀⟩⟩
  let outsideCard : Set (D.arcSpanVerts (⋃₀ (Subtype.val '' 𝒮))) → ℕ :=
    fun N ↦ (Finset.univ.filter fun x ↦ x ∈ N ∧ x.1 ∉ V₂).card
  obtain ⟨N, hN_mem, hN_min⟩ := Finset.exists_min_image Kernels outsideCard hKernels_ne
  have hN_pk : D₁.IsPathKernel N := (Finset.mem_filter.mp hN_mem).2
  refine ⟨N, hN_pk, ?_⟩
  rintro _ ⟨x₀, hx₀N, rfl⟩
  by_contra hx₀_notV₂
  obtain ⟨w₀, ⟨hadj₀, ⟨_, ⟨F, hF𝒮, rfl⟩, hmem₀⟩⟩ | ⟨hadj₀, ⟨_, ⟨F, hF𝒮, rfl⟩, hmem₀⟩⟩⟩ :=
    Digraph.mem_arcSpanVerts_iff.mp x₀.2
  · obtain ⟨N', hN'_pk, hss⟩ := exists_pathKernel_swap_of_mem_arcSpanVerts hwp hsinks hindep hN_pk
      hx₀N hx₀_notV₂ hF𝒮 (Digraph.mem_arcSpanVerts_left hadj₀ hmem₀)
    have hlt_card : outsideCard N' < outsideCard N := by
      refine Finset.card_lt_card ⟨fun u hu ↦ ?_, fun hsub ↦ ?_⟩
      · obtain ⟨_, huN', huV₂⟩ := Finset.mem_filter.mp hu
        obtain ⟨huN, _⟩ := hss.1 ⟨huN', huV₂⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ u, huN, huV₂⟩
      · exact hss.2 fun u ⟨huN, huV₂⟩ ↦
          (Finset.mem_filter.mp (hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ u, huN, huV₂⟩))).2
    have hle_card := hN_min N' (Finset.mem_filter.mpr ⟨Finset.mem_univ N', hN'_pk⟩)
    omega
  · obtain ⟨N', hN'_pk, hss⟩ := exists_pathKernel_swap_of_mem_arcSpanVerts hwp hsinks hindep hN_pk
      hx₀N hx₀_notV₂ hF𝒮 (Digraph.mem_arcSpanVerts_right hadj₀ hmem₀)
    have hlt_card : outsideCard N' < outsideCard N := by
      refine Finset.card_lt_card ⟨fun u hu ↦ ?_, fun hsub ↦ ?_⟩
      · obtain ⟨_, huN', huV₂⟩ := Finset.mem_filter.mp hu
        obtain ⟨huN, _⟩ := hss.1 ⟨huN', huV₂⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ u, huN, huV₂⟩
      · exact hss.2 fun u ⟨huN, huV₂⟩ ↦
          (Finset.mem_filter.mp (hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ u, huN, huV₂⟩))).2
    have hle_card := hN_min N' (Finset.mem_filter.mpr ⟨Finset.mem_univ N', hN'_pk⟩)
    omega

end KernelSelection

end Papers.arxiv_2105_00044
