module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew de Brecht, "Constructing the space
   of valuations of a quasi-Polish space as a space of ideals", arXiv:2106.15780 (v2),
   https://arxiv.org/abs/2106.15780. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_15780.IdealSpace
public import PaperLib.Topology.DomainTopology.Rudin

/-!
# Upper Powerspace of an Ideal Space

This module formalizes the upper-powerspace preorder $\prec_U$ on finite subsets of a type
$\alpha$, the embedding $g_U : \mathbf{I}(\prec_U) \to \mathbf{K}(\mathbf{I}(\prec))$ into
compact saturated subsets of the ideal space, the characterization of open covers of $g_U(J)$,
and finite basic-open elimination lemmas for compact subsets of $\mathbf{I}(\prec)$, all in
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2106_15780.precU`: the binary relation on `Finset α` defined by
  `∀ n ∈ G, ∃ m ∈ F, r m n`, with `precU_def`, `precU_iff`, `isTrans_precU`, `precU_mono_left`,
  `precU_mono_right`, `biUnion_basicSet_subset_of_precU`, and `sup_basicOpen_le_of_precU`.
- `Papers.arxiv_2106_15780.mem_of_subset_of_mem_idealSpace_precU`: upward closure of ideals in
  `IdealSpace (precU r)` under `Finset` inclusion.
- `Papers.arxiv_2106_15780.gU`: the subset `{I : IdealSpace r | ∀ F ∈ J, ∃ m ∈ I, m ∈ F}`,
  with `gU_def`, `mem_gU_iff`, and `gU_subset_biUnion_of_mem`.
- `Papers.arxiv_2106_15780.gU_subset_biUnion_iff`,
  `Papers.arxiv_2106_15780.gU_subset_biUnion_finset_iff`,
  `Papers.arxiv_2106_15780.gU_subset_opens_iff`,
  `Papers.arxiv_2106_15780.isCompactSaturated_gU`: basic-cover characterization and compact
  saturation of `gU J` for countable transitive relations.
- `Papers.arxiv_2106_15780.isCompact_subset_biUnion_basicSet_elim`,
  `Papers.arxiv_2106_15780.isCompact_subset_opens_elim`,
  `Papers.arxiv_2106_15780.isCompact_subset_opens_sup_elim`: finite basic-open elimination
  for arbitrary compact subsets of `IdealSpace r`.

## Source correspondence

- Source preprint: Matthew de Brecht, "Constructing the space of valuations of a quasi-Polish
  space as a space of ideals", `arXiv:2106.15780v2`.
- Unnumbered definition (`Arxiv_Valuations.tex`, lines 160–163): `precU`, `precU_def`,
  `precU_iff`, `isTrans_precU`.
- `` (`Arxiv_Valuations.tex`, lines 167–173): `gU`, `gU_def`,
  `mem_gU_iff`, `gU_subset_biUnion_of_mem`, `gU_subset_biUnion_iff`, `isCompactSaturated_gU`.

## Formalization Notes

None.
-/

public section

open Filter Function Set Topology

namespace Papers.arxiv_2106_15780

/-! ### The upper-powerspace relation on finite subsets -/

section PrecU

/-- The upper-powerspace relation on `Finset α` induced by `r : α → α → Prop`:
`precU r F G` holds iff every `n ∈ G` has an `r`-predecessor `m ∈ F`. -/
def precU {α : Type*} (r : α → α → Prop) (F G : Finset α) : Prop :=
  ∀ n ∈ G, ∃ m ∈ F, r m n

/-- Definitional unfolding of `precU`. -/
theorem precU_def {α : Type*} (r : α → α → Prop) (F G : Finset α) :
    precU r F G = (∀ n ∈ G, ∃ m ∈ F, r m n) := by rfl

/-- Membership characterization of `precU`. -/
@[simp, grind =] theorem precU_iff {α : Type*} {r : α → α → Prop} {F G : Finset α} :
    precU r F G ↔ ∀ n ∈ G, ∃ m ∈ F, r m n := Iff.rfl

/-- When `r` is transitive, `precU r` is a transitive relation on `Finset α`. -/
theorem isTrans_precU {α : Type*} {r : α → α → Prop} (hr : IsTrans α r) :
    IsTrans (Finset α) (precU r) :=
  ⟨fun _ _ _ hFG hGH n hn ↦
    let ⟨k, hk, hkn⟩ := hGH n hn
    let ⟨m, hm, hmk⟩ := hFG k hk
    ⟨m, hm, hr.trans _ _ _ hmk hkn⟩⟩

/-- Monotonicity of `precU r` in the left argument: enlarging `F` preserves `precU r F G`. -/
theorem precU_mono_left {α : Type*} {r : α → α → Prop} {F F' G : Finset α}
    (hsub : F ⊆ F') (h : precU r F G) : precU r F' G :=
  fun n hn ↦ let ⟨m, hm, hmn⟩ := h n hn; ⟨m, hsub hm, hmn⟩

/-- Antitonicity of `precU r` in the right argument: shrinking `G` preserves `precU r F G`. -/
theorem precU_mono_right {α : Type*} {r : α → α → Prop} {F G G' : Finset α}
    (hsub : G' ⊆ G) (h : precU r F G) : precU r F G' :=
  fun n hn ↦ h n (hsub hn)

/-- Every ideal in `IdealSpace (precU r)` is upward-closed under `Finset` inclusion. -/
theorem mem_of_subset_of_mem_idealSpace_precU {α : Type*} {r : α → α → Prop}
    {J : IdealSpace (precU r)} {F G : Finset α} (hsub : G ⊆ F) (hG : G ∈ J) : F ∈ J := by
  obtain ⟨H, hHJ, hGH, _⟩ := J.directed hG hG
  exact J.lower hHJ (precU_mono_left hsub hGH)

/-- If `precU r F G`, then the union of basic sets indexed by `G` is contained in that for `F`. -/
theorem biUnion_basicSet_subset_of_precU {α : Type*} {r : α → α → Prop} {F G : Finset α}
    (h : precU r F G) :
    (⋃ c ∈ G, IdealSpace.basicSet r c) ⊆ ⋃ b ∈ F, IdealSpace.basicSet r b := by
  intro I hI
  obtain ⟨c, hcG, hcI⟩ := Set.mem_iUnion₂.mp hI
  obtain ⟨b, hbF, hbc⟩ := h c hcG
  exact Set.mem_iUnion₂.mpr ⟨b, hbF, IdealSpace.basicSet_mono hbc hcI⟩

/-- If `precU r F G`, then `G.sup (IdealSpace.basicOpen r) ≤ F.sup (IdealSpace.basicOpen r)`. -/
theorem sup_basicOpen_le_of_precU {α : Type*} {r : α → α → Prop} {F G : Finset α}
    (h : precU r F G) :
    G.sup (IdealSpace.basicOpen r) ≤ F.sup (IdealSpace.basicOpen r) :=
  Finset.sup_le fun c hc ↦
    let ⟨_, hb, hbc⟩ := h c hc
    (IdealSpace.basicOpen_mono hbc).trans (Finset.le_sup (f := IdealSpace.basicOpen r) hb)

/-- Coercing a finite supremum of `IdealSpace.basicOpen r` to `Set (IdealSpace r)` yields the
indexed union of the corresponding basic sets. -/
theorem coe_finset_sup_basicOpen {α : Type*} (r : α → α → Prop) (F : Finset α) :
    ((F.sup (IdealSpace.basicOpen r) : TopologicalSpace.Opens (IdealSpace r)) :
      Set (IdealSpace r)) = ⋃ b ∈ F, IdealSpace.basicSet r b := by
  simp [Finset.sup_eq_iSup, IdealSpace.coe_basicOpen]

end PrecU

/-! ### Compact saturated subsets via ideals of finite sets -/

section UpperPowerspace

/-- The subset `gU J` of `IdealSpace r` associated to `J : IdealSpace (precU r)`, consisting of
all `r`-ideals that intersect every finite set `F ∈ J`. -/
def gU {α : Type*} {r : α → α → Prop} (J : IdealSpace (precU r)) : Set (IdealSpace r) :=
  {I | ∀ F ∈ J, ∃ m ∈ I, m ∈ F}

/-- Definitional unfolding of `gU`. -/
theorem gU_def {α : Type*} {r : α → α → Prop} (J : IdealSpace (precU r)) :
    gU J = {I : IdealSpace r | ∀ F ∈ J, ∃ m ∈ I, m ∈ F} := by rfl

/-- Membership characterization of `gU`. -/
@[simp, grind =] theorem mem_gU_iff {α : Type*} {r : α → α → Prop}
    {J : IdealSpace (precU r)} {I : IdealSpace r} :
    I ∈ gU J ↔ ∀ F ∈ J, ∃ m ∈ I, m ∈ F := Iff.rfl

/-- Every `F ∈ J` covers `gU J` by the union `⋃ b ∈ F, IdealSpace.basicSet r b`. -/
theorem gU_subset_biUnion_of_mem {α : Type*} {r : α → α → Prop}
    {J : IdealSpace (precU r)} {F : Finset α} (hFJ : F ∈ J) :
    gU J ⊆ ⋃ b ∈ F, IdealSpace.basicSet r b := fun _ hI ↦
  let ⟨m, hmI, hmF⟩ := (mem_gU_iff.mp hI) F hFJ
  Set.mem_iUnion₂.mpr ⟨m, hmF, IdealSpace.mem_basicSet_iff.mpr hmI⟩

private lemma exists_seq_in_pi {K : ℕ → Type*} (rel : ∀ n, K n → K (n + 1) → Prop)
    [∀ n, TopologicalSpace (K n)] [∀ n, DiscreteTopology (K n)] [∀ n, CompactSpace (K n)]
    (hstep : ∀ N : ℕ, ∀ y : K (N + 1), ∃ z : K N, rel N z y)
    (hne : ∀ n : ℕ, Nonempty (K n)) :
    ∃ f : ∀ n : ℕ, K n, ∀ n : ℕ, rel n (f n) (f (n + 1)) := by
  classical
  let C : ℕ → Set (∀ n : ℕ, K n) := fun N ↦ {f | ∀ n < N, rel n (f n) (f (n + 1))}
  have hC_anti : ∀ N : ℕ, C (N + 1) ⊆ C N :=
    fun _ _ hf n hn ↦ hf n (hn.trans (Nat.lt_succ_self _))
  have hC_closed : ∀ N : ℕ, IsClosed (C N) := fun N ↦ by
    have hEq : C N = ⋂ n ∈ Finset.range N, {f : ∀ k : ℕ, K k | rel n (f n) (f (n + 1))} := by
      ext f
      simp [C, Finset.mem_range]
    rw [hEq]
    refine isClosed_biInter fun n _ ↦ ?_
    exact (isClosed_discrete {p : K n × K (n + 1) | rel n p.1 p.2}).preimage
      ((continuous_apply n).prodMk (continuous_apply (n + 1)))
  have hC_comp : IsCompact (C 0) := by
    have hC0 : C 0 = Set.univ := by ext f; simp [C]
    rw [hC0]
    exact CompactSpace.isCompact_univ
  let f₀ : ∀ n : ℕ, K n := fun n ↦ Classical.choice (hne n)
  have hC_ext : ∀ N : ℕ, ∀ y : K N, ∃ f : ∀ n : ℕ, K n, f N = y ∧ f ∈ C N := by
    intro N
    induction N with
    | zero =>
      intro y
      refine ⟨Function.update f₀ 0 y, Function.update_self 0 y f₀, fun n hn ↦ ?_⟩
      exact False.elim (Nat.not_lt_zero n hn)
    | succ N ih =>
      intro y
      obtain ⟨z, hzy⟩ := hstep N y
      obtain ⟨f, hfN, hfC⟩ := ih z
      refine ⟨Function.update f (N + 1) y, Function.update_self (N + 1) y f, fun n hn ↦ ?_⟩
      by_cases hnN : n < N
      · have hne₁ : n ≠ N + 1 := by omega
        have hne₂ : n + 1 ≠ N + 1 := by omega
        rw [Function.update_of_ne hne₁, Function.update_of_ne hne₂]
        exact hfC n hnN
      · have hEqn : n = N := by omega
        subst hEqn
        have hne_eq : n ≠ n + 1 := Nat.ne_of_lt (Nat.lt_succ_self n)
        rw [Function.update_of_ne hne_eq, Function.update_self, hfN]
        exact hzy
  have hC_ne : ∀ N : ℕ, (C N).Nonempty := fun N ↦
    let ⟨f, _, hfC⟩ := hC_ext N (Classical.choice (hne N))
    ⟨f, hfC⟩
  obtain ⟨f, hf⟩ :=
    IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      C hC_anti hC_ne hC_comp hC_closed
  exact ⟨f, fun n ↦ (Set.mem_iInter.mp hf (n + 1)) n (Nat.lt_succ_self n)⟩

private lemma exists_r_chain_of_not_finset_mem {α : Type*} [Countable α] {r : α → α → Prop}
    (hr : IsTrans α r) (J : IdealSpace (precU r)) (S : Set α)
    (hno : ¬ ∃ F : Finset α, (F : Set α) ⊆ S ∧ F ∈ J) :
    ∃ (e : ℕ → Finset α) (Fseq : ℕ → Finset α) (x : ℕ → α),
      (∀ n : ℕ, r (x n) (x (n + 1))) ∧
        Function.Surjective e ∧
        (∀ n : ℕ, e n ∈ J → precU r (e n) (Fseq (n + 1))) ∧
        (∀ n : ℕ, x n ∈ Fseq n) ∧
        (∀ n : ℕ, ∀ y : α, r y (x n) → y ∉ S) := by
  classical
  let A : Set α := {z : α | ∀ y : α, r y z → y ∉ S}
  have hhit : ∀ F ∈ J, ∃ z ∈ F, z ∈ A := by
    intro F hFJ
    by_contra hnone
    simp only [A, Set.mem_ofPred_eq] at hnone
    push Not at hnone
    let w : {z : α // z ∈ F} → α := fun z ↦ Classical.choose (hnone z.1 z.2)
    let G : Finset α := F.attach.image w
    have hGS : (G : Set α) ⊆ S := by
      intro b hb
      obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hb
      exact (Classical.choose_spec (hnone z.1 z.2)).2
    have hGF : precU r G F := fun z hz ↦
      ⟨w ⟨z, hz⟩, Finset.mem_image_of_mem w (Finset.mem_attach F ⟨z, hz⟩),
        (Classical.choose_spec (hnone z hz)).1⟩
    exact hno ⟨G, hGS, J.lower hFJ hGF⟩
  obtain ⟨e, he⟩ := exists_surjective_nat (Finset α)
  obtain ⟨F₀, hF₀⟩ := J.nonempty
  let step (n : ℕ) (p : {F : Finset α // F ∈ J}) : {F : Finset α // F ∈ J} :=
    if hen : e n ∈ J then
      let h := J.directed p.2 hen
      ⟨Classical.choose h, (Classical.choose_spec h).1⟩
    else
      let h := J.directed p.2 p.2
      ⟨Classical.choose h, (Classical.choose_spec h).1⟩
  let seq : ℕ → {F : Finset α // F ∈ J} := fun n ↦ Nat.rec ⟨F₀, hF₀⟩ step n
  let Fseq : ℕ → Finset α := fun n ↦ (seq n).1
  have hFseq_mem : ∀ n : ℕ, Fseq n ∈ J := fun n ↦ (seq n).2
  have hFseq_prec : ∀ n : ℕ, precU r (Fseq n) (Fseq (n + 1)) := fun n ↦ by
    dsimp [Fseq, seq, step]
    split_ifs with hen
    · exact (Classical.choose_spec (J.directed (seq n).2 hen)).2.1
    · exact (Classical.choose_spec (J.directed (seq n).2 (seq n).2)).2.1
  have hFseq_cof : ∀ n : ℕ, e n ∈ J → precU r (e n) (Fseq (n + 1)) := fun n hen ↦ by
    dsimp [Fseq, seq, step]
    split_ifs
    exact (Classical.choose_spec (J.directed (seq n).2 hen)).2.2
  let K : ℕ → Type _ := fun n ↦ {z : α // z ∈ Fseq n ∧ z ∈ A}
  have hfin : ∀ n : ℕ, Finite (K n) := fun n ↦
    Finite.of_injective (fun z : K n ↦ (⟨z.1, z.2.1⟩ : Fseq n))
      fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by simp only [Subtype.mk.injEq] at h; subst h; rfl
  have hstep : ∀ N : ℕ, ∀ y : K (N + 1), ∃ z : K N, r z.1 y.1 := fun N y ↦ by
    obtain ⟨z, hzF, hzy⟩ := hFseq_prec N y.1 y.2.1
    exact ⟨⟨z, hzF, fun w hwz ↦ y.2.2 w (hr.trans _ _ _ hwz hzy)⟩, hzy⟩
  have hKne : ∀ n : ℕ, Nonempty (K n) := fun n ↦
    let ⟨z, hzF, hzA⟩ := hhit (Fseq n) (hFseq_mem n)
    ⟨⟨z, hzF, hzA⟩⟩
  obtain ⟨f, hx⟩ := @exists_seq_in_pi K (fun n z y ↦ r z.1 y.1)
    (fun _ ↦ ⊥) (fun _ ↦ @DiscreteTopology.mk _ ⊥ rfl)
    (fun n ↦ @Finite.compactSpace _ ⊥ (hfin n)) hstep hKne
  exact ⟨e, Fseq, fun n ↦ (f n).1, hx, he, hFseq_cof, fun n ↦ (f n).2.1, fun n ↦ (f n).2.2⟩

/-- For any countable type `α`, transitive relation `r`, ideal `J : IdealSpace (precU r)`, and
subset `S : Set α`, `gU J ⊆ ⋃ b ∈ S, IdealSpace.basicSet r b` holds if and only if there is a
finite subset `F ⊆ S` with `F ∈ J`. -/
theorem gU_subset_biUnion_iff {α : Type*} [Countable α] {r : α → α → Prop}
    (hr : IsTrans α r) (J : IdealSpace (precU r)) (S : Set α) :
    gU J ⊆ (⋃ b ∈ S, IdealSpace.basicSet r b) ↔
      ∃ F : Finset α, (F : Set α) ⊆ S ∧ F ∈ J := by
  refine ⟨fun hsub ↦ ?_, fun ⟨F, hFS, hFJ⟩ ↦ (gU_subset_biUnion_of_mem hFJ).trans
    (Set.iUnion₂_subset fun b hb ↦ Set.subset_iUnion₂_of_subset b (hFS hb) Subset.rfl)⟩
  by_contra hno
  obtain ⟨e, Fseq, x, hx, he, hcof, hxF, hxA⟩ := exists_r_chain_of_not_finset_mem hr J S hno
  let I : IdealSpace r := IdealSpace.chainIdeal hr x hx
  have hIgU : I ∈ gU J := by
    intro F hFJ
    obtain ⟨n, rfl⟩ := he F
    obtain ⟨m, hmF, hmx⟩ := hcof n hFJ (x (n + 1)) (hxF (n + 1))
    exact ⟨m, (IdealSpace.mem_chainIdeal_iff hr x hx m).mpr ⟨n + 1, hmx⟩, hmF⟩
  obtain ⟨b, hbS, hbI⟩ := Set.mem_iUnion₂.mp (hsub hIgU)
  obtain ⟨i, hbx⟩ := (IdealSpace.mem_chainIdeal_iff hr x hx b).mp
    (IdealSpace.mem_basicSet_iff.mp hbI)
  exact hxA i b hbx hbS

/-- For any countable type `α`, transitive relation `r`, ideal `J : IdealSpace (precU r)`, and
finite set `F : Finset α`, `gU J ⊆ ⋃ b ∈ F, IdealSpace.basicSet r b` holds iff `F ∈ J`. -/
theorem gU_subset_biUnion_finset_iff {α : Type*} [Countable α] {r : α → α → Prop}
    (hr : IsTrans α r) (J : IdealSpace (precU r)) (F : Finset α) :
    gU J ⊆ (⋃ b ∈ F, IdealSpace.basicSet r b) ↔ F ∈ J := by
  refine ⟨fun h ↦ ?_, gU_subset_biUnion_of_mem⟩
  obtain ⟨G, hGF, hGJ⟩ := (gU_subset_biUnion_iff hr J (F : Set α)).mp h
  exact mem_of_subset_of_mem_idealSpace_precU (Finset.coe_subset.mp hGF) hGJ

/-- For any countable type `α` and transitive relation `r`, `gU J` is a compact saturated subset
of `IdealSpace r`. -/
theorem isCompactSaturated_gU {α : Type*} [Countable α] {r : α → α → Prop}
    (hr : IsTrans α r) (J : IdealSpace (precU r)) :
    TopologicalSpace.IsCompactSaturated (gU J) := by
  classical
  refine ⟨isCompact_of_finite_subcover fun U hUo hcov ↦ ?_, fun I₁ I₂ hsp hI₁ F hFJ ↦ ?_⟩
  · choose S hS using fun i ↦ IdealSpace.isOpen_iff_biUnion_basicSet.mp (hUo i)
    have hgS : gU J ⊆ ⋃ b ∈ (⋃ i, S i), IdealSpace.basicSet r b := by
      intro I hI
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcov hI)
      rw [hS i] at hi
      obtain ⟨b, hbSi, hbI⟩ := Set.mem_iUnion₂.mp hi
      exact Set.mem_iUnion₂.mpr ⟨b, Set.mem_iUnion.mpr ⟨i, hbSi⟩, hbI⟩
    obtain ⟨F, hFS, hFJ⟩ := (gU_subset_biUnion_iff hr J (⋃ i, S i)).mp hgS
    have hi_ex : ∀ b : {b : α // b ∈ F}, ∃ i, b.1 ∈ S i :=
      fun b ↦ Set.mem_iUnion.mp (hFS b.2)
    refine ⟨F.attach.image fun b ↦ Classical.choose (hi_ex b), fun I hI ↦ ?_⟩
    obtain ⟨b, hbF, hbI⟩ := Set.mem_iUnion₂.mp (gU_subset_biUnion_of_mem hFJ hI)
    let i := Classical.choose (hi_ex ⟨b, hbF⟩)
    refine Set.mem_iUnion₂.mpr
      ⟨i, Finset.mem_image_of_mem _ (Finset.mem_attach F ⟨b, hbF⟩), ?_⟩
    rw [hS i]
    exact Set.mem_iUnion₂.mpr ⟨b, Classical.choose_spec (hi_ex ⟨b, hbF⟩), hbI⟩
  · have hsub : (I₁ : Set α) ⊆ I₂ := IdealSpace.specializes_iff_subset.mp hsp
    obtain ⟨m, hmI₁, hmF⟩ := (mem_gU_iff.mp hI₁) F hFJ
    exact ⟨m, hsub hmI₁, hmF⟩

end UpperPowerspace

/-! ### Finite basic-open elimination for compact subsets -/

section CompactElimination

/-- Any compact subset `K` of `IdealSpace r` covered by a union `⋃ b ∈ S, IdealSpace.basicSet r b`
is already covered by `⋃ b ∈ F, IdealSpace.basicSet r b` for some finite `F ⊆ S`. -/
theorem isCompact_subset_biUnion_basicSet_elim {α : Type*} {r : α → α → Prop}
    {K : Set (IdealSpace r)} (hK : IsCompact K) {S : Set α}
    (hKS : K ⊆ ⋃ b ∈ S, IdealSpace.basicSet r b) :
    ∃ F : Finset α, (F : Set α) ⊆ S ∧ K ⊆ ⋃ b ∈ F, IdealSpace.basicSet r b := by
  classical
  have hcov : K ⊆ ⋃ b : S, IdealSpace.basicSet r b.1 := by
    intro I hI
    obtain ⟨b, hbS, hbI⟩ := Set.mem_iUnion₂.mp (hKS hI)
    exact Set.mem_iUnion.mpr ⟨⟨b, hbS⟩, hbI⟩
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun b : S ↦ IdealSpace.basicSet r b.1)
    (fun b ↦ IdealSpace.isOpen_basicSet r b.1) hcov
  refine ⟨t.image Subtype.val, fun b hb ↦ ?_, fun I hI ↦ ?_⟩
  · obtain ⟨⟨_, hb'⟩, _, rfl⟩ := Finset.mem_image.mp hb
    exact hb'
  · obtain ⟨⟨b, _⟩, hbt, hbI⟩ := Set.mem_iUnion₂.mp (ht hI)
    exact Set.mem_iUnion₂.mpr ⟨b, Finset.mem_image_of_mem Subtype.val hbt, hbI⟩

/-- Any open subset `U : TopologicalSpace.Opens (IdealSpace r)` equals the union of the basic
sets `IdealSpace.basicSet r b` contained in `U`. -/
theorem opens_eq_biUnion_basicSet {α : Type*} (r : α → α → Prop)
    (U : TopologicalSpace.Opens (IdealSpace r)) :
    (U : Set (IdealSpace r)) =
      ⋃ b ∈ {b : α | IdealSpace.basicOpen r b ≤ U}, IdealSpace.basicSet r b := by
  apply Set.Subset.antisymm
  · intro I hIU
    obtain ⟨b, hbI, hbU⟩ :=
      IdealSpace.mem_nhds_iff_exists_basicSet.mp (U.isOpen.mem_nhds hIU)
    exact Set.mem_iUnion₂.mpr ⟨b, fun _ hJ ↦ hbU (IdealSpace.mem_basicSet_iff.mpr
      (IdealSpace.mem_basicOpen_iff.mp hJ)), IdealSpace.mem_basicSet_iff.mpr hbI⟩
  · refine Set.iUnion₂_subset fun b hb _ hI ↦ ?_
    exact hb (IdealSpace.mem_basicOpen_iff.mpr (IdealSpace.mem_basicSet_iff.mp hI))

/-- Any compact subset `K` of `IdealSpace r` contained in an open set `U` is covered by finitely
many basic opens `IdealSpace.basicOpen r b ≤ U`. -/
theorem isCompact_subset_opens_elim {α : Type*} {r : α → α → Prop}
    {K : Set (IdealSpace r)} (hK : IsCompact K)
    {U : TopologicalSpace.Opens (IdealSpace r)} (hKU : K ⊆ (U : Set (IdealSpace r))) :
    ∃ F : Finset α, (∀ b ∈ F, IdealSpace.basicOpen r b ≤ U) ∧
      K ⊆ ⋃ b ∈ F, IdealSpace.basicSet r b := by
  rw [opens_eq_biUnion_basicSet] at hKU
  exact isCompact_subset_biUnion_basicSet_elim hK hKU

/-- Supremum-form basic-open elimination for compact subsets of `IdealSpace r` inside an open
set `U`. -/
theorem isCompact_subset_opens_sup_elim {α : Type*} {r : α → α → Prop}
    {K : Set (IdealSpace r)} (hK : IsCompact K)
    {U : TopologicalSpace.Opens (IdealSpace r)} (hKU : K ⊆ (U : Set (IdealSpace r))) :
    ∃ F : Finset α, (∀ b ∈ F, IdealSpace.basicOpen r b ≤ U) ∧
      F.sup (IdealSpace.basicOpen r) ≤ U ∧
      K ⊆ ((F.sup (IdealSpace.basicOpen r) :
        TopologicalSpace.Opens (IdealSpace r)) : Set (IdealSpace r)) := by
  obtain ⟨F, hFU, hKF⟩ := isCompact_subset_opens_elim hK hKU
  refine ⟨F, hFU, Finset.sup_le hFU, ?_⟩
  rw [coe_finset_sup_basicOpen]
  exact hKF

/-- For a countable type `α` and transitive `r`, `gU J` is contained in an open set
`U : TopologicalSpace.Opens (IdealSpace r)` iff there exists `F ∈ J` with all basic opens
`IdealSpace.basicOpen r b ≤ U`. -/
theorem gU_subset_opens_iff {α : Type*} [Countable α] {r : α → α → Prop}
    (hr : IsTrans α r) (J : IdealSpace (precU r))
    (U : TopologicalSpace.Opens (IdealSpace r)) :
    gU J ⊆ (U : Set (IdealSpace r)) ↔
      ∃ F : Finset α, (∀ b ∈ F, IdealSpace.basicOpen r b ≤ U) ∧ F ∈ J := by
  rw [opens_eq_biUnion_basicSet]
  exact gU_subset_biUnion_iff hr J {b : α | IdealSpace.basicOpen r b ≤ U}

end CompactElimination

/-! ### Non-degenerate witness on `ℕ` -/

section Witness

private def evenSingleton (n : ℕ) : Finset ℕ := {2 * n}

private lemma evenSingleton_chain (n : ℕ) :
    precU IdealSpace.parityLt (evenSingleton n) (evenSingleton (n + 1)) := by
  intro k hk
  rw [evenSingleton, Finset.mem_singleton] at hk
  refine ⟨2 * n, Finset.mem_singleton.mpr rfl, ?_⟩
  rw [hk, IdealSpace.parityLt_def]
  exact ⟨by omega, by omega⟩

/-- Non-degenerate intended-domain witness: on `IdealSpace.parityLt`, the chain ideal of even
singletons `{2 * n}` generates a nonempty proper compact saturated subset `gU J` of
`IdealSpace IdealSpace.parityLt`. -/
theorem gU_evenSingleton_witness :
    ∃ J : IdealSpace (precU IdealSpace.parityLt),
      TopologicalSpace.IsCompactSaturated (gU J) ∧ (gU J).Nonempty ∧ gU J ≠ Set.univ := by
  let htr : IsTrans (Finset ℕ) (precU IdealSpace.parityLt) :=
    isTrans_precU IdealSpace.parityLt_isTrans
  let J : IdealSpace (precU IdealSpace.parityLt) :=
    IdealSpace.chainIdeal htr evenSingleton evenSingleton_chain
  let evenChain : ℕ → ℕ := fun i ↦ 2 * i
  have heven : ∀ i : ℕ, IdealSpace.parityLt (evenChain i) (evenChain (i + 1)) := fun i ↦ by
    dsimp only [evenChain]; rw [IdealSpace.parityLt_def]; exact ⟨by omega, by omega⟩
  let Ieven : IdealSpace IdealSpace.parityLt :=
    IdealSpace.chainIdeal IdealSpace.parityLt_isTrans evenChain heven
  let oddChain : ℕ → ℕ := fun i ↦ 2 * i + 1
  have hodd : ∀ i : ℕ, IdealSpace.parityLt (oddChain i) (oddChain (i + 1)) := fun i ↦ by
    dsimp only [oddChain]; rw [IdealSpace.parityLt_def]; exact ⟨by omega, by omega⟩
  let Iodd : IdealSpace IdealSpace.parityLt :=
    IdealSpace.chainIdeal IdealSpace.parityLt_isTrans oddChain hodd
  have hIeven : Ieven ∈ gU J := by
    intro F hFJ
    obtain ⟨i, hi⟩ := (IdealSpace.mem_chainIdeal_iff htr evenSingleton evenSingleton_chain F).mp hFJ
    obtain ⟨m, hmF, hmi⟩ := hi (2 * i) (Finset.mem_singleton.mpr rfl)
    refine ⟨m, (IdealSpace.mem_chainIdeal_iff IdealSpace.parityLt_isTrans evenChain heven m).mpr
      ⟨i, hmi⟩, hmF⟩
  have h0J : evenSingleton 0 ∈ J :=
    (IdealSpace.mem_chainIdeal_iff htr evenSingleton evenSingleton_chain _).mpr
      ⟨1, evenSingleton_chain 0⟩
  have hIodd : Iodd ∉ gU J := by
    intro hmem
    obtain ⟨m, hmI, hmF⟩ := hmem (evenSingleton 0) h0J
    rw [evenSingleton, Finset.mem_singleton] at hmF
    rw [hmF] at hmI
    obtain ⟨i, hi⟩ :=
      (IdealSpace.mem_chainIdeal_iff IdealSpace.parityLt_isTrans oddChain hodd 0).mp hmI
    simp [IdealSpace.parityLt_def, oddChain] at hi
  refine ⟨J, isCompactSaturated_gU IdealSpace.parityLt_isTrans J, ⟨Ieven, hIeven⟩, fun h ↦ ?_⟩
  exact hIodd (h ▸ Set.mem_univ Iodd)

end Witness

end Papers.arxiv_2106_15780
