module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alan Dow, Klaas Pieter Hart,
   "$\mathsf{PFA}$ and $\omega_1$-free compact spaces", arXiv:2104.13698,
   https://arxiv.org/abs/2104.13698, DOI: https://doi.org/10.1007/s10474-021-01197-9. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.Cardinal.ConvergentFreeSeq
public import PaperLib.Topology.Cardinal.CompactSneider
public import Papers.arxiv_2104_13698.Defs

/-!
# Separable Reduction, Forcing Compactness, and Subset Coding (`arXiv:2104.13698`, Section 3)

This module formalizes Lemmas 2–5 of Section 3 and the post-Lemma-5
$\mathrm{Fn}(\omega_1, 2, \aleph_1)$ block-coding enumeration from Alan Dow and Klaas Pieter Hart,
*"$\mathsf{PFA}$ and $\omega_1$-free compact spaces"*, `arXiv:2104.13698v3`:

1. **Countable tightness (`main.tex`, Lemma 2, lines 214–222)**:
   - Every compact Hausdorff $\omega_1$-free space has countable tightness
     (`isCountablyTight_of_compact_isOmegaOneFree`), via the Juhász–Szentmiklóssy convergent free
     $\omega_1$-sequence theorem.
2. **Closed separable reduction (`main.tex`, Lemma 3, lines 224–232)**:
   - Under standard Lean axioms, in a compact Hausdorff $\omega_1$-free space of countable
     tightness, every point without a countable local neighborhood base belongs to a closed
     separable subspace at which local character remains uncountable
     (`exists_isClosed_separable_point_not_isCountablyGenerated`).
   - Combining with Lemma 2, every non-first-countable compact Hausdorff $\omega_1$-free space
     contains a closed separable compact $\omega_1$-free subspace that is not first-countable
     (`exists_isClosed_separable_not_firstCountable`).
3. **Sequentiality and continuum cardinality bound (`main.tex`, Lemma 4,
   lines 236–246)**:
   - Under `Forcing.ProperForcingAxiom`, every compact Hausdorff $\omega_1$-free space is sequential
     (`sequentialSpace_of_pfa_isOmegaOneFree`), and if it is also separable then its cardinality is
     at most $\mathfrak{c}$ (`card_le_continuum_of_pfa_separable_isOmegaOneFree`).
4. **Preservation of compactness under $\mathrm{Fn}(\omega_1, 2, \aleph_1)$ (`main.tex`, Lemma 5,
   lines 259–298)**:
   - Under `Forcing.ProperForcingAxiom`, every compact Hausdorff $\omega_1$-free space remains
     compact upon forcing with `FnOmegaOneTwo` (`isForcedCompact_fnOmegaOneTwo_of_pfa`), combining
     $\omega$-closed preservation of countable compactness, Dow's proper two-step
     $\omega_1$-embedding theorem, ground-open separation of closed initial segments $[0, \alpha]$,
     $\mathsf{PFA}$ extraction, and the $\alpha \mapsto \alpha + 1$ successor shift producing a free
     $\omega_1$-sequence contradicting Lemma 2.
5. **Post-Lemma-5 $\mathrm{Fn}(\omega_1, 2, \aleph_1)$ block-coding surjection (`main.tex`, lines
   300–303 and 443–445)**:
   - Under standard Lean axioms, for any nonempty type $Y$ with $\#Y \le \mathfrak{c}$, forcing with
     `FnOmegaOneTwo` codes an $\omega_1$-indexed surjection onto $Y$ whose countable initial
     segments can be decided in one step and in which every element of $Y$ is densely coded on a
     fresh $\mathbb{N}$-block (`exists_fnOmegaOneTwo_surjection_of_card_le_continuum`,
     `exists_fnOmegaOneTwo_bvSurjection_of_card_le_continuum`,
     `isForcedCompact_and_bvSurjection_of_pfa`), and under `ProperForcingAxiom` every nonempty
     compact Hausdorff separable $\omega_1$-free space has topological weight at most
     $\mathfrak{c}$ and admits an $\omega_1$-surjected topological basis in the
     `FnOmegaOneTwo`-extension (`topologicalWeight_le_continuum_of_pfa_separable_isOmegaOneFree`,
     `exists_isTopologicalBasis_bvSurjection_of_pfa`).

## Main declarations

- `Papers.arxiv_2104_13698.isCountablyTight_of_compact_isOmegaOneFree`
- `Papers.arxiv_2104_13698.exists_isClosed_separable_point_not_isCountablyGenerated`
- `Papers.arxiv_2104_13698.exists_isClosed_separable_not_firstCountable`
- `Papers.arxiv_2104_13698.sequentialSpace_of_pfa_isOmegaOneFree`
- `Papers.arxiv_2104_13698.card_le_continuum_of_pfa_separable_isOmegaOneFree`
- `Papers.arxiv_2104_13698.isOmegaClosed_fnOmegaOneTwo`
- `Papers.arxiv_2104_13698.isProper_fnOmegaOneTwo`
- `Papers.arxiv_2104_13698.isForcedCompact_fnOmegaOneTwo_of_pfa`
- `Papers.arxiv_2104_13698.exists_fnOmegaOneTwo_surjection_of_card_le_continuum`
- `Papers.arxiv_2104_13698.exists_fnOmegaOneTwo_bvSurjection_of_card_le_continuum`
- `Papers.arxiv_2104_13698.isForcedCompact_and_bvSurjection_of_pfa`
- `Papers.arxiv_2104_13698.topologicalWeight_le_continuum_of_pfa_separable_isOmegaOneFree`
- `Papers.arxiv_2104_13698.exists_isTopologicalBasis_bvSurjection_of_pfa`

## Source correspondence

In `main.tex` (`arXiv:2104.13698v3`):

- Section 3, Lemma 2 (lines 214–222): `isCountablyTight_of_compact_isOmegaOneFree`
- Section 3, Lemma 3 (lines 224–232):
  `exists_isClosed_separable_point_not_isCountablyGenerated`,
  `exists_isClosed_separable_not_firstCountable`
- Section 3, Lemma 4 (lines 236–246):
  `sequentialSpace_of_pfa_isOmegaOneFree`,
  `card_le_continuum_of_pfa_separable_isOmegaOneFree`
- Section 3, $\mathrm{Fn}(\omega_1, 2, \aleph_1)$ closure and properness (lines 248–258):
  `isOmegaClosed_fnOmegaOneTwo`, `isProper_fnOmegaOneTwo`
- Section 3, Lemma 5 (lines 259–298): `isForcedCompact_fnOmegaOneTwo_of_pfa`
- Section 3, post-Lemma-5 remarks and CH enumeration setup (lines 300–303 and 443–445):
  `exists_fnOmegaOneTwo_surjection_of_card_le_continuum`,
  `exists_fnOmegaOneTwo_bvSurjection_of_card_le_continuum`,
  `isForcedCompact_and_bvSurjection_of_pfa`,
  `topologicalWeight_le_continuum_of_pfa_separable_isOmegaOneFree`,
  `exists_isTopologicalBasis_bvSurjection_of_pfa`

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2104_13698

open Cardinal Filter Forcing Ordinal Set TopologicalSpace Topology

universe u

/-! ### 1. Section 3, Lemma 2: Countable Tightness of $\omega_1$-Free Compacta -/

/-- **Section 3, Lemma 2 (`main.tex`, lines 214–222)**: every compact Hausdorff $\omega_1$-free
space $X$ has countable tightness, since a compact Hausdorff space of uncountable tightness admits a
converging free $\omega_1$-sequence by the theorem of Juhász and Szentmiklóssy. -/
theorem isCountablyTight_of_compact_isOmegaOneFree (X : Type u) [TopologicalSpace X]
    [CompactSpace X] [T2Space X] (hfree : IsOmegaOneFree X) : IsCountablyTight X :=
  TopologicalSpace.isCountablyTight_of_isOmegaOneFree X hfree

/-! ### 2. Section 3, Lemma 3: Closed Separable Non-First-Countable Reduction -/

/-- **Pointwise Closed Separable Reduction (`main.tex`, Lemma 3, lines 224–232; Dow–Hart 2014)**: in
a compact Hausdorff $\omega_1$-free space $X$ of countable tightness, for every point $x \in X$ at
which $\mathcal{N}(x)$ is not countably generated, there exists a closed separable subspace
$S \subseteq X$ containing $x$ at which the subspace neighborhood filter of $x$ is not countably
generated. -/
theorem exists_isClosed_separable_point_not_isCountablyGenerated {X : Type u} [TopologicalSpace X]
    [CompactSpace X] [T2Space X] (hfree : IsOmegaOneFree X) (htight : IsCountablyTight X)
    {x : X} (hx : ¬ (nhds x).IsCountablyGenerated) :
    ∃ S : Set X, IsClosed S ∧ SeparableSpace S ∧ ∃ hxS : x ∈ S,
      ¬ (nhds (⟨x, hxS⟩ : S)).IsCountablyGenerated := by
  let Ω := (Ordinal.omega 1 : Ordinal.{u}).ToType
  by_contra hno
  push Not at hno
  let OpenSeq := {U : ℕ → Set X // ∀ n, IsOpen (U n) ∧ x ∈ U n}
  have hcl_cg : ∀ D : Set X, D.Countable →
      ∃ U : OpenSeq, (⋂ n, closure (U.1 n)) ∩ closure (insert x D) = {x} := fun D hD ↦ by
    let S : Set X := closure (insert x D)
    have hScl : IsClosed S := isClosed_closure
    have hxS : x ∈ S := subset_closure (Set.mem_insert x D)
    have hSsep : SeparableSpace S := by
      refine ⟨⟨(Subtype.val : S → X) ⁻¹' insert x D,
        (hD.insert x).preimage Subtype.val_injective, fun ⟨y, hyS⟩ ↦ ?_⟩⟩
      rw [mem_closure_iff]
      intro V hVo hyV
      obtain ⟨W, hWo, rfl⟩ := isOpen_induced_iff.mp hVo
      obtain ⟨z, hzW, hzD⟩ := mem_closure_iff.mp hyS W hWo hyV
      exact ⟨⟨z, subset_closure hzD⟩, hzW, hzD⟩
    have : CompactSpace S := isCompact_iff_compactSpace.mp hScl.isCompact
    obtain ⟨V, hVo, hVeq⟩ := isCountablyGenerated_nhds_iff_exists_isOpen_iInter_eq_singleton.mp
      (hno S hScl hSsep hxS)
    choose U₀ hU₀o hU₀pre using fun n ↦ isOpen_induced_iff.mp (hVo n)
    have hxU₀ : ∀ n, x ∈ U₀ n := fun n ↦ by
      have hxV : (⟨x, hxS⟩ : S) ∈ V n :=
        Set.mem_iInter.mp (hVeq.symm ▸ Set.mem_singleton _) n
      rw [← hU₀pre n] at hxV
      exact hxV
    have hstep : ∀ n : ℕ, ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ closure V ⊆ U₀ n := fun n ↦ by
      obtain ⟨F, ⟨hF_nhds, hF_cl⟩, hFU⟩ :=
        (closed_nhds_basis x).mem_iff.mp ((hU₀o n).mem_nhds (hxU₀ n))
      obtain ⟨V, hVF, hVo, hxV⟩ := mem_nhds_iff.mp hF_nhds
      exact ⟨V, hVo, hxV, (closure_minimal hVF hF_cl).trans hFU⟩
    choose W hWo hxW hWcl using hstep
    refine ⟨⟨W, fun n ↦ ⟨hWo n, hxW n⟩⟩, ?_⟩
    ext y
    simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_singleton_iff]
    refine ⟨fun ⟨hyW, hyS⟩ ↦ ?_, fun hy ↦ ?_⟩
    · have hyV : (⟨y, hyS⟩ : S) ∈ ⋂ n, V n := Set.mem_iInter.mpr fun n ↦ by
        rw [← hU₀pre n]
        exact hWcl n (hyW n)
      exact congrArg (Subtype.val : S → X) (Set.mem_singleton_iff.mp (hVeq ▸ hyV))
    · subst hy
      exact ⟨fun n ↦ subset_closure (hxW n), hxS⟩
  have hchoose_pt : ∀ (W : ℕ → Set X), (∀ n, IsOpen (W n) ∧ x ∈ W n) →
      ∃ y : X, (∀ n, y ∈ W n) ∧ y ≠ x := fun W hW ↦ by
    by_contra hnone
    push Not at hnone
    have hEq : (⋂ n, W n) = {x} := by
      ext y
      simp only [Set.mem_iInter, Set.mem_singleton_iff]
      exact ⟨hnone y, fun hy n ↦ hy ▸ (hW n).2⟩
    exact hx (isCountablyGenerated_nhds_iff_exists_isOpen_iInter_eq_singleton.mpr
      ⟨W, fun n ↦ (hW n).1, hEq⟩)
  have hex_step : ∀ (α : Ω) (ih : ∀ β : Ω, β < α → X × OpenSeq),
      ∃ p : X × OpenSeq,
        (⋂ n, closure (p.2.1 n)) ∩
            closure (insert x (Set.range fun q : {β : Ω // β < α} ↦ (ih q.1 q.2).1)) = {x} ∧
        (∀ (β : Ω) (hβ : β < α) (n : ℕ), p.1 ∈ (ih β hβ).2.1 n) ∧
        (∀ n, p.1 ∈ p.2.1 n) ∧ p.1 ≠ x := fun α ih ↦ by
    have : Countable {β : Ω // β < α} := (countable_Iio_omegaOneToType α).to_subtype
    obtain ⟨U, hUeq⟩ := hcl_cg (Set.range fun q : {β : Ω // β < α} ↦ (ih q.1 q.2).1)
      (Set.countable_range _)
    let fam : ℕ ⊕ ({β : Ω // β < α} × ℕ) → Set X :=
      Sum.elim U.1 fun q ↦ (ih q.1.1 q.1.2).2.1 q.2
    have hfam : ∀ i, IsOpen (fam i) ∧ x ∈ fam i := fun i ↦ by
      cases i with
      | inl n => exact U.2 n
      | inr q => exact (ih q.1.1 q.1.2).2.2 q.2
    obtain ⟨e, he⟩ := exists_surjective_nat (ℕ ⊕ ({β : Ω // β < α} × ℕ))
    obtain ⟨y, hy, hyx⟩ := hchoose_pt (fun k ↦ fam (e k)) fun k ↦ hfam (e k)
    have hy_all : ∀ i, y ∈ fam i := fun i ↦ let ⟨k, hk⟩ := he i; hk ▸ hy k
    exact ⟨(y, U), hUeq, fun β hβ n ↦ hy_all (Sum.inr (⟨β, hβ⟩, n)),
      fun n ↦ hy_all (Sum.inl n), hyx⟩
  let step : ∀ (α : Ω), (∀ β : Ω, β < α → X × OpenSeq) → X × OpenSeq :=
    fun α ih ↦ (hex_step α ih).choose
  let seq : Ω → X × OpenSeq := WellFounded.fix wellFounded_lt step
  have hseq : ∀ α : Ω,
      (⋂ n, closure ((seq α).2.1 n)) ∩
          closure (insert x (Set.range fun q : {β : Ω // β < α} ↦ (seq q.1).1)) = {x} ∧
      (∀ (β : Ω), β < α → ∀ n : ℕ, (seq α).1 ∈ (seq β).2.1 n) ∧
      (∀ n, (seq α).1 ∈ (seq α).2.1 n) ∧ (seq α).1 ≠ x := fun α ↦ by
    have hfix : seq α = step α (fun β _ ↦ seq β) := WellFounded.fix_eq wellFounded_lt step α
    have hspec := (hex_step α (fun β _ ↦ seq β)).choose_spec
    dsimp only [step] at hfix
    rw [← hfix] at hspec
    exact hspec
  let s : Ω → X := fun α ↦ (seq α).1
  have hs_tendsto : Filter.Tendsto s Filter.atTop (nhds x) := by
    rw [tendsto_omegaOne_nhds_iff]
    intro V hVo hxV
    by_contra hnot
    push Not at hnot
    let T : Ω → Set X := fun α ↦ closure (s '' ({β : Ω | α ≤ β ∧ s β ∉ V}))
    have hF_anti : Antitone T := fun α₁ α₂ hle ↦
      closure_mono (Set.image_mono fun β ⟨hβ, hV⟩ ↦ ⟨hle.trans hβ, hV⟩)
    have hF_ne : ∀ α : Ω, (T α).Nonempty := fun α ↦ by
      obtain ⟨β, hαβ, hβV⟩ := hnot α
      exact ⟨s β, subset_closure ⟨β, ⟨hαβ, hβV⟩, rfl⟩⟩
    obtain ⟨z, hz⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed T
      (fun α₁ α₂ ↦ ⟨max α₁ α₂, hF_anti (le_max_left _ _), hF_anti (le_max_right _ _)⟩) hF_ne
      (fun _ ↦ isClosed_closure.isCompact) (fun _ ↦ isClosed_closure)
    have hz_in_clA : z ∈ closure (s '' {α : Ω | s α ∉ V}) := by
      obtain ⟨α₀⟩ := nonempty_omegaOneToType.{u}
      have hsub : {β : Ω | α₀ ≤ β ∧ s β ∉ V} ⊆ {α : Ω | s α ∉ V} := fun _ h ↦ h.2
      exact closure_mono (Set.image_mono hsub) (Set.mem_iInter.mp hz α₀)
    obtain ⟨B, hBA, hBcnt, hzB⟩ := htight.exists_countable_subset_closure hz_in_clA
    choose idx _ hidxEq using fun b : B ↦ hBA b.2
    have : Countable B := hBcnt.to_subtype
    obtain ⟨γ, hγ⟩ := exists_gt_of_countable_omegaOneToType (Set.countable_range idx)
    have hB_sub : B ⊆ Set.range fun q : {β : Ω // β < γ} ↦ s q.1 := fun b hb ↦
      ⟨⟨idx ⟨b, hb⟩, hγ _ ⟨⟨b, hb⟩, rfl⟩⟩, hidxEq ⟨b, hb⟩⟩
    have hz_left : z ∈ closure (insert x (Set.range fun q : {β : Ω // β < γ} ↦ s q.1)) :=
      closure_mono (hB_sub.trans (Set.subset_insert x _)) hzB
    have hz_right : z ∈ ⋂ n, closure ((seq γ).2.1 n) := Set.mem_iInter.mpr fun n ↦ by
      have hsub : s '' ({β : Ω | γ ≤ β ∧ s β ∉ V}) ⊆ (seq γ).2.1 n := by
        rintro _ ⟨β, ⟨hγβ, -⟩, rfl⟩
        rcases eq_or_lt_of_le hγβ with rfl | hlt
        · exact (hseq γ).2.2.1 n
        · exact (hseq β).2.1 γ hlt n
      exact closure_mono hsub (Set.mem_iInter.mp hz γ)
    have hzx : z = x := Set.mem_singleton_iff.mp ((hseq γ).1 ▸ ⟨hz_right, hz_left⟩)
    have hz_notV : z ∉ V :=
      closure_minimal (by rintro _ ⟨β, ⟨-, hβV⟩, rfl⟩; exact hβV) hVo.isClosed_compl
        (Set.mem_iInter.mp hz γ)
    exact hz_notV (hzx ▸ hxV)
  obtain ⟨α, hα⟩ := (isOmegaOneFree_iff_eventually_eq X).mp hfree s x hs_tendsto
  exact (hseq α).2.2.2 (hα α le_rfl)

/-- **Section 3, Lemma 3 (`main.tex`, lines 224–232)**: every compact Hausdorff $\omega_1$-free
space $X$ that is not first-countable contains a closed separable subspace $S \subseteq X$ that is
compact, $\omega_1$-free, and not first-countable. -/
theorem exists_isClosed_separable_not_firstCountable {X : Type u} [TopologicalSpace X]
    [CompactSpace X] [T2Space X] (hfree : IsOmegaOneFree X) (hnfc : ¬ FirstCountableTopology X) :
    ∃ S : Set X,
      IsClosed S ∧ CompactSpace S ∧ SeparableSpace S ∧ IsOmegaOneFree S ∧
        ¬ FirstCountableTopology S := by
  have hex_x : ∃ x : X, ¬ (nhds x).IsCountablyGenerated := by
    by_contra hall
    push Not at hall
    exact hnfc ⟨hall⟩
  obtain ⟨x, hx⟩ := hex_x
  have htight : IsCountablyTight X := isCountablyTight_of_compact_isOmegaOneFree X hfree
  obtain ⟨S, hScl, hSsep, hxS, hSnfc_pt⟩ :=
    exists_isClosed_separable_point_not_isCountablyGenerated hfree htight hx
  refine ⟨S, hScl, isCompact_iff_compactSpace.mp hScl.isCompact, hSsep,
    isOmegaOneFree_subtype hfree S, fun hfcS ↦ ?_⟩
  exact hSnfc_pt (@FirstCountableTopology.nhds_generated_countable S _ hfcS ⟨x, hxS⟩)

/-! ### 3. Section 3, Lemma 4: Sequentiality and Continuum Cardinality Bound -/

/-- **Section 3, Lemma 4, Step 1 (`main.tex`, lines 241–243)**: under `ProperForcingAxiom`, every
compact Hausdorff $\omega_1$-free space $X$ is sequential, via Lemma 2 and Balogh's theorem. -/
theorem sequentialSpace_of_pfa_isOmegaOneFree (hpfa : Forcing.ProperForcingAxiom.{u})
    (X : Type u) [TopologicalSpace X] [CompactSpace X] [T2Space X] (hfree : IsOmegaOneFree X) :
    SequentialSpace X :=
  TopologicalSpace.sequentialSpace_of_isOmegaOneFree_of_pfa hpfa X hfree

/-- **Section 3, Lemma 4 (`main.tex`, lines 236–246)**: under
`ProperForcingAxiom`, every compact Hausdorff separable $\omega_1$-free space $X$ has cardinality at
most $\mathfrak{c}$. -/
theorem card_le_continuum_of_pfa_separable_isOmegaOneFree (hpfa : Forcing.ProperForcingAxiom.{u})
    (X : Type u) [TopologicalSpace X] [CompactSpace X] [T2Space X] [SeparableSpace X]
    (hfree : IsOmegaOneFree X) : #X ≤ Cardinal.continuum.{u} :=
  TopologicalSpace.card_le_continuum_of_isOmegaOneFree_of_pfa hpfa X hfree

/-! ### 4. Section 3, Lemma 5: Preservation of Compactness under
$\mathrm{Fn}(\omega_1, 2, \aleph_1)$ -/

/-- **$\omega$-Closure of $\mathrm{Fn}(\omega_1, 2, \aleph_1)$ (`main.tex`, lines 248–258)**: across
all universes `u`, the partial-function forcing poset `FnOmegaOneTwo.{u}` is $\omega$-closed. -/
theorem isOmegaClosed_fnOmegaOneTwo : Forcing.IsOmegaClosed FnOmegaOneTwo.{u} := by
  rw [Forcing.isOmegaClosed_iff]
  intro f hf
  let Ω := (Ordinal.omega 1 : Ordinal.{u}).ToType
  let U : Set Ω := ⋃ n : ℕ, (f n).toPFun.Dom
  have hUcnt : U.Countable := Set.countable_iUnion fun n ↦
    Cardinal.le_aleph0_iff_set_countable.mp (Cardinal.lt_aleph_one_iff.mp (f n).card_dom_lt)
  have hUcard : #U < Cardinal.aleph 1 :=
    (Cardinal.le_aleph0_iff_set_countable.mpr hUcnt).trans_lt Cardinal.aleph0_lt_aleph_one
  let q : FnOmegaOneTwo.{u} :=
    { toPFun := fun x ↦ ⟨x ∈ U, fun hx ↦
        (f (Set.mem_iUnion.mp hx).choose).toPFun.fn x (Set.mem_iUnion.mp hx).choose_spec⟩
      card_dom_lt := hUcard }
  refine ⟨q, fun n ↦ Forcing.AddPoset.le_iff_dom_subset_and_fn_eq.mpr ⟨?_, fun x hxn hxq ↦ ?_⟩⟩
  · exact fun x hxn ↦ Set.mem_iUnion.mpr ⟨n, hxn⟩
  · let m := (Set.mem_iUnion.mp hxq).choose
    have hxm : x ∈ (f m).toPFun.Dom := (Set.mem_iUnion.mp hxq).choose_spec
    have hc : Forcing.Compat (f m) (f n) :=
      Forcing.compat_iff.mpr ⟨f (max m n), hf (le_max_left m n), hf (le_max_right m n)⟩
    exact Forcing.fn_eq_of_compat hc x hxm hxn

/-- **Properness of $\mathrm{Fn}(\omega_1, 2, \aleph_1)$ (`main.tex`, line 257)**: across all
universes `u`, `FnOmegaOneTwo.{u}` is a proper forcing poset. -/
theorem isProper_fnOmegaOneTwo : Forcing.IsProper FnOmegaOneTwo.{u} :=
  isOmegaClosed_fnOmegaOneTwo.isProper

/-- **Section 3, Lemma 5 (`main.tex`, lines 259–298)**: under `ProperForcingAxiom`, every compact
Hausdorff $\omega_1$-free space $X$ remains compact upon forcing with
$\mathrm{Fn}(\omega_1, 2, \aleph_1)$ (`Forcing.IsForcedCompact FnOmegaOneTwo.{u} X`). -/
theorem isForcedCompact_fnOmegaOneTwo_of_pfa (hpfa : Forcing.ProperForcingAxiom.{u})
    (X : Type u) [TopologicalSpace X] [CompactSpace X] [T2Space X] (hfree : IsOmegaOneFree X) :
    Forcing.IsForcedCompact FnOmegaOneTwo.{u} X := by
  let Ω := (Ordinal.omega 1 : Ordinal.{u}).ToType
  have : Forcing.IsOmegaClosed FnOmegaOneTwo.{u} := isOmegaClosed_fnOmegaOneTwo
  have hcc : Forcing.IsForcedCountablyCompact FnOmegaOneTwo.{u} X :=
    Forcing.IsForcedCountablyCompact.of_isOmegaClosed FnOmegaOneTwo.{u} X
  by_contra hnc
  obtain ⟨R, iPre, iTop, iProp, e, he⟩ :=
    Forcing.exists_proper_groundEmbedding_omegaOne_of_not_isForcedCompact
      FnOmegaOneTwo.{u} X hcc hnc
  let _ : Preorder R := iPre
  let _ : OrderTop R := iTop
  let _ : Forcing.IsProper R := iProp
  obtain ⟨hsingle, htot, -, -, -⟩ := Forcing.isForcedGroundEmbedding_iff.mp he
  let E : Ω → Set R := fun α ↦ {r : R | ∃ x : X, Forcing.toRegularOpen r ≤ e α x}
  let D : Ω → Set R := fun α ↦
    {r : R | ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧ closure U ⊆ V ∧
      (∀ β ≤ α, Forcing.toRegularOpen r ≤ sSup ((e β) '' U)) ∧
      ∀ γ, α < γ → Forcing.toRegularOpen r ⊓ sSup ((e γ) '' V) = ⊥}
  have hE_dense : ∀ α : Ω, Forcing.IsDense (E α) := fun α r₀ ↦ by
    have hex_x : ∃ x : X, Forcing.toRegularOpen r₀ ⊓ e α x ≠ ⊥ := by
      by_contra! hall
      have hbot : Forcing.toRegularOpen r₀ ⊓ sSup (Set.range (e α)) = ⊥ := by
        rw [sSup_range, inf_iSup_eq, iSup_eq_bot]
        exact hall
      rw [htot α, inf_top_eq] at hbot
      exact Forcing.toRegularOpen_ne_bot r₀ hbot
    obtain ⟨x, hx_ne⟩ := hex_x
    obtain ⟨q, hq⟩ := Forcing.exists_toRegularOpen_le hx_ne
    obtain ⟨r, hrq, hrr₀⟩ :=
      Forcing.compat_iff.mp (Forcing.toRegularOpen_le_iff.mp (hq.trans inf_le_left) q le_rfl)
    exact ⟨r, hrr₀, x, (Forcing.toRegularOpen.monotone hrq).trans (hq.trans inf_le_right)⟩
  have hD_dense : ∀ α : Ω, Forcing.IsDense (D α) := fun α r₀ ↦ by
    obtain ⟨r, U, V, hrr₀, hUo, hVo, hcl, hle, hgt⟩ :=
      Forcing.exists_ground_open_sep_Iic_of_isForcedGroundEmbedding he α r₀
    exact ⟨r, hrr₀, U, V, hUo, hVo, hcl, hle, hgt⟩
  let 𝒟 : Set (Set R) := Set.range E ∪ Set.range D
  have h𝒟_dense : ∀ S ∈ 𝒟, Forcing.IsDense S := by
    rintro S (⟨α, rfl⟩ | ⟨α, rfl⟩)
    · exact hE_dense α
    · exact hD_dense α
  have hcard_E : #(Set.range E) ≤ Cardinal.aleph 1 :=
    Cardinal.mk_range_le.trans_eq Ordinal.mk_omegaOneToType
  have hcard_D : #(Set.range D) ≤ Cardinal.aleph 1 :=
    Cardinal.mk_range_le.trans_eq Ordinal.mk_omegaOneToType
  have h𝒟_card : #𝒟 ≤ Cardinal.aleph 1 :=
    (Cardinal.mk_union_le _ _).trans
      (Cardinal.add_le_of_le (Cardinal.aleph0_le_aleph 1) hcard_E hcard_D)
  obtain ⟨G, hG⟩ := Forcing.properForcingAxiom_iff.mp hpfa R 𝒟 h𝒟_dense h𝒟_card
  have hGE : ∀ α : Ω, ∃ r ∈ G, ∃ x : X, Forcing.toRegularOpen r ≤ e α x := fun α ↦ by
    obtain ⟨r, ⟨x, hx⟩, hrG⟩ := Order.PFilter.isGeneric_iff.mp hG (E α) (Or.inl ⟨α, rfl⟩)
    exact ⟨r, hrG, x, hx⟩
  have hGD : ∀ α : Ω, ∃ r ∈ G, ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧ closure U ⊆ V ∧
      (∀ β ≤ α, Forcing.toRegularOpen r ≤ sSup ((e β) '' U)) ∧
      ∀ γ, α < γ → Forcing.toRegularOpen r ⊓ sSup ((e γ) '' V) = ⊥ := fun α ↦ by
    obtain ⟨r, hDα, hrG⟩ := Order.PFilter.isGeneric_iff.mp hG (D α) (Or.inr ⟨α, rfl⟩)
    exact ⟨r, hrG, hDα⟩
  choose rE hrEG x hx using hGE
  choose rD hrDG U V hUo hVo hUVcl hUle hVgt using hGD
  have hx_mem_U : ∀ {α β : Ω}, β ≤ α → x β ∈ U α := fun {α β} hβα ↦ by
    by_contra hxU
    obtain ⟨t, htrE, htrD⟩ := Forcing.compat_iff.mp (Order.PFilter.compat (hrEG β) (hrDG α))
    have hdisj : e β (x β) ⊓ sSup ((e β) '' U α) = ⊥ := by
      rw [sSup_image, inf_iSup_eq, iSup_eq_bot]
      intro x'
      rw [inf_iSup_eq, iSup_eq_bot]
      intro hx'U
      exact hsingle β fun heq ↦ hxU (heq ▸ hx'U)
    have hbot : Forcing.toRegularOpen t ≤ ⊥ :=
      (le_inf ((Forcing.toRegularOpen.monotone htrE).trans (hx β))
        ((Forcing.toRegularOpen.monotone htrD).trans (hUle α β hβα))).trans_eq hdisj
    exact Forcing.toRegularOpen_ne_bot t (le_bot_iff.mp hbot)
  have hx_notMem_V : ∀ {α γ : Ω}, α < γ → x γ ∉ V α := fun {α γ} hαγ hxV ↦ by
    obtain ⟨t, htrE, htrD⟩ := Forcing.compat_iff.mp (Order.PFilter.compat (hrEG γ) (hrDG α))
    have hle_sup : Forcing.toRegularOpen t ≤ sSup ((e γ) '' V α) :=
      ((Forcing.toRegularOpen.monotone htrE).trans (hx γ)).trans
        (le_sSup (Set.mem_image_of_mem _ hxV))
    have hbot : Forcing.toRegularOpen t ≤ ⊥ :=
      (le_inf (Forcing.toRegularOpen.monotone htrD) hle_sup).trans_eq (hVgt α γ hαγ)
    exact Forcing.toRegularOpen_ne_bot t (le_bot_iff.mp hbot)
  let g : Ω → X := fun α ↦ x (Ordinal.omegaOneSucc α)
  have hg_free : IsFreeSequence g := by
    rw [isFreeSequence_iff]
    intro η
    have hleft : closure (g '' Set.Iio η) ⊆ V η := by
      refine (closure_mono ?_).trans (hUVcl η)
      rintro _ ⟨β, hβ, rfl⟩
      exact hx_mem_U (Ordinal.omegaOneSucc_le_iff.mpr hβ)
    have hright : closure (g '' Set.Ici η) ⊆ (V η)ᶜ := by
      refine closure_minimal ?_ (hVo η).isClosed_compl
      rintro _ ⟨β, hβ, rfl⟩
      exact hx_notMem_V (Set.mem_Ici.mp hβ |>.trans_lt (Ordinal.lt_omegaOneSucc β))
    exact disjoint_compl_right.mono hleft hright
  exact hg_free.not_isCountablyTight (isCountablyTight_of_compact_isOmegaOneFree X hfree)

/-! ### 5. Post-Lemma-3.4 Block-Coding Surjection in $\mathrm{Fn}(\omega_1, 2, \aleph_1)$ -/

private noncomputable def omegaOneNatBlockEquiv :
    (Ordinal.omega 1 : Ordinal.{u}).ToType × ℕ ≃ (Ordinal.omega 1 : Ordinal.{u}).ToType := by
  have hcard : #((Ordinal.omega 1 : Ordinal.{u}).ToType × ULift.{u} ℕ) =
      #(Ordinal.omega 1 : Ordinal.{u}).ToType := by
    simp only [Cardinal.mk_prod, Cardinal.lift_id, Ordinal.mk_omegaOneToType,
      Cardinal.mk_uLift, Cardinal.mk_nat, Cardinal.lift_aleph0]
    exact Cardinal.mul_eq_left (Cardinal.aleph0_le_aleph 1) (Cardinal.aleph0_le_aleph 1)
      Cardinal.aleph0_pos.ne'
  exact (Equiv.prodCongr (Equiv.refl _) Equiv.ulift.symm).trans
    (Classical.choice (Cardinal.eq.mp hcard))

private theorem exists_injective_nat_bool_of_card_le_continuum {Y : Type u}
    (hcard : #Y ≤ Cardinal.continuum.{u}) :
    ∃ ι : Y → (ℕ → Bool), Function.Injective ι := by
  classical
  let eSet : Set (ULift.{u} ℕ) ≃ (ℕ → Bool) :=
    { toFun := fun S n ↦ decide (ULift.up n ∈ S)
      invFun := fun g ↦ {k : ULift.{u} ℕ | g k.down = true}
      left_inv := fun S ↦ by ext ⟨n⟩; simp
      right_inv := fun g ↦ by ext n; cases h : g n <;> simp [h] }
  have hcard_uLift : #(ULift.{u} (ℕ → Bool)) = Cardinal.continuum.{u} := by
    calc
      #(ULift.{u} (ℕ → Bool)) = #(Set (ULift.{u} ℕ)) :=
        Cardinal.mk_congr (Equiv.ulift.trans eSet.symm)
      _ = 2 ^ #(ULift.{u} ℕ) := Cardinal.mk_set
      _ = 2 ^ Cardinal.aleph0.{u} := by
        rw [Cardinal.mk_uLift, Cardinal.mk_nat, Cardinal.lift_aleph0]
      _ = Cardinal.continuum.{u} := Cardinal.two_power_aleph0
  obtain ⟨ι₀⟩ := (Cardinal.le_def Y (ULift.{u} (ℕ → Bool))).mp (hcard.trans_eq hcard_uLift.symm)
  exact ⟨fun y ↦ (ι₀ y).down, fun _ _ h ↦ ι₀.injective (ULift.ext h)⟩

private noncomputable def extendFnBlocks (p : FnOmegaOneTwo.{u})
    (B : Set (Ordinal.omega 1 : Ordinal.{u}).ToType) (hB : B.Countable)
    (val : (Ordinal.omega 1 : Ordinal.{u}).ToType → ℕ → Bool) : FnOmegaOneTwo.{u} where
  toPFun ξ :=
    ⟨ξ ∈ p.toPFun.Dom ∨ (omegaOneNatBlockEquiv.{u}.symm ξ).1 ∈ B, fun hmem ↦ by
      classical
      exact if hp : ξ ∈ p.toPFun.Dom then p.toPFun.fn ξ hp
        else val (omegaOneNatBlockEquiv.{u}.symm ξ).1 (omegaOneNatBlockEquiv.{u}.symm ξ).2⟩
  card_dom_lt := by
    let Ω := (Ordinal.omega 1 : Ordinal.{u}).ToType
    have hsub : (PFun.Dom fun ξ : Ω ↦
        (⟨ξ ∈ p.toPFun.Dom ∨ (omegaOneNatBlockEquiv.{u}.symm ξ).1 ∈ B, fun hmem ↦ by
          classical
          exact if hp : ξ ∈ p.toPFun.Dom then p.toPFun.fn ξ hp
            else val (omegaOneNatBlockEquiv.{u}.symm ξ).1 (omegaOneNatBlockEquiv.{u}.symm ξ).2⟩ :
          Part Bool)) ⊆
        p.toPFun.Dom ∪ omegaOneNatBlockEquiv.{u} '' (B ×ˢ Set.univ) := by
      rintro ξ (hp | hBξ)
      · exact Or.inl hp
      · exact Or.inr ⟨omegaOneNatBlockEquiv.{u}.symm ξ, ⟨hBξ, trivial⟩,
          omegaOneNatBlockEquiv.{u}.apply_symm_apply ξ⟩
    have hcnt : (omegaOneNatBlockEquiv.{u} '' (B ×ˢ (Set.univ : Set ℕ))).Countable :=
      (hB.prod Set.countable_univ).image _
    have hlt_right : #(omegaOneNatBlockEquiv.{u} '' (B ×ˢ (Set.univ : Set ℕ))) <
        Cardinal.aleph 1 :=
      (Cardinal.le_aleph0_iff_set_countable.mpr hcnt).trans_lt Cardinal.aleph0_lt_aleph_one
    exact (Cardinal.mk_le_mk_of_subset hsub).trans_lt
      ((Cardinal.mk_union_le _ _).trans_lt
        (Cardinal.add_lt_of_lt (Cardinal.aleph0_le_aleph 1) p.card_dom_lt hlt_right))

private theorem extendFnBlocks_le (p : FnOmegaOneTwo.{u})
    (B : Set (Ordinal.omega 1 : Ordinal.{u}).ToType) (hB : B.Countable)
    (val : (Ordinal.omega 1 : Ordinal.{u}).ToType → ℕ → Bool) :
    extendFnBlocks p B hB val ≤ p := by
  rw [Forcing.AddPoset.le_iff_exists_dom_subset]
  refine ⟨fun ξ hξ ↦ Or.inl hξ, fun ξ hξ ↦ ?_⟩
  dsimp only [extendFnBlocks, PFun.fn]
  exact dite_eq_left_of_eq_true (eq_true hξ)

private theorem mem_dom_extendFnBlocks (p : FnOmegaOneTwo.{u})
    {B : Set (Ordinal.omega 1 : Ordinal.{u}).ToType} (hB : B.Countable)
    (val : (Ordinal.omega 1 : Ordinal.{u}).ToType → ℕ → Bool)
    {β : (Ordinal.omega 1 : Ordinal.{u}).ToType} (hβ : β ∈ B) (n : ℕ) :
    omegaOneNatBlockEquiv.{u} (β, n) ∈ (extendFnBlocks p B hB val).toPFun.Dom := by
  change _ ∨ (omegaOneNatBlockEquiv.{u}.symm (omegaOneNatBlockEquiv.{u} (β, n))).1 ∈ B
  rw [omegaOneNatBlockEquiv.{u}.symm_apply_apply]
  exact Or.inr hβ

private theorem fn_extendFnBlocks_of_notMem (p : FnOmegaOneTwo.{u})
    {B : Set (Ordinal.omega 1 : Ordinal.{u}).ToType} (hB : B.Countable)
    (val : (Ordinal.omega 1 : Ordinal.{u}).ToType → ℕ → Bool)
    {β : (Ordinal.omega 1 : Ordinal.{u}).ToType} (hβ : β ∈ B) (n : ℕ)
    (hnot : omegaOneNatBlockEquiv.{u} (β, n) ∉ p.toPFun.Dom) :
    val β n ∈ (extendFnBlocks p B hB val).toPFun (omegaOneNatBlockEquiv.{u} (β, n)) := by
  have hdom := mem_dom_extendFnBlocks p hB val hβ n
  refine (Part.get_eq_iff_mem hdom).mp ?_
  dsimp only [extendFnBlocks]
  rw [dite_eq_right_of_eq_false (eq_false hnot), omegaOneNatBlockEquiv.{u}.symm_apply_apply]

/-- **$\mathrm{Fn}(\omega_1, 2, \aleph_1)$ Block-Coding Surjection (`main.tex`, lines 300–303 and
443–445)**: for every nonempty type $Y$ with $\#Y \le \mathfrak{c}$, there exists a coding relation
`CodesAt : FnOmegaOneTwo → ω₁ → Y → Prop` (assigning to countable partial functions their decoded
values on $\mathbb{N}$-blocks of $\omega_1$) that is downward-persistent, single-valued on
compatible conditions, simultaneously decidable on any countable set of blocks, and densely
surjective onto $Y$. -/
theorem exists_fnOmegaOneTwo_surjection_of_card_le_continuum (Y : Type u) [Nonempty Y]
    (hcard : #Y ≤ Cardinal.continuum.{u}) :
    ∃ CodesAt : FnOmegaOneTwo.{u} → (Ordinal.omega 1 : Ordinal.{u}).ToType → Y → Prop,
      (∀ ⦃p q : FnOmegaOneTwo.{u}⦄ ⦃α : (Ordinal.omega 1 : Ordinal.{u}).ToType⦄ ⦃y : Y⦄,
        q ≤ p → CodesAt p α y → CodesAt q α y) ∧
      (∀ ⦃p₁ p₂ : FnOmegaOneTwo.{u}⦄ ⦃α : (Ordinal.omega 1 : Ordinal.{u}).ToType⦄
        ⦃y₁ y₂ : Y⦄, Forcing.Compat p₁ p₂ → CodesAt p₁ α y₁ → CodesAt p₂ α y₂ → y₁ = y₂) ∧
      (∀ (S : Set (Ordinal.omega 1 : Ordinal.{u}).ToType), S.Countable →
        ∀ p : FnOmegaOneTwo.{u}, ∃ q ≤ p, ∃ f : S → Y, ∀ s : S, CodesAt q s.1 (f s)) ∧
      (∀ (y : Y) (p : FnOmegaOneTwo.{u}),
        ∃ q ≤ p, ∃ α : (Ordinal.omega 1 : Ordinal.{u}).ToType, CodesAt q α y) := by
  let Ω := (Ordinal.omega 1 : Ordinal.{u}).ToType
  obtain ⟨ι, hι_inj⟩ := exists_injective_nat_bool_of_card_le_continuum hcard
  let dec : (ℕ → Bool) → Y := Function.invFun ι
  have hdec : ∀ y : Y, dec (ι y) = y := Function.leftInverse_invFun hι_inj
  let CodesAt : FnOmegaOneTwo.{u} → Ω → Y → Prop := fun p α y ↦
    ∃ g : ℕ → Bool,
      (∀ n : ℕ, g n ∈ p.toPFun (omegaOneNatBlockEquiv.{u} (α, n))) ∧ dec g = y
  refine ⟨CodesAt, ?_, ?_, ?_, ?_⟩
  · intro p q α y hqp ⟨g, hg, hy⟩
    exact ⟨g, fun n ↦ Forcing.AddPoset.mem_of_le hqp (hg n), hy⟩
  · intro p₁ p₂ α y₁ y₂ hcompat ⟨g₁, hg₁, hy₁⟩ ⟨g₂, hg₂, hy₂⟩
    obtain ⟨r, hr₁, hr₂⟩ := Forcing.compat_iff.mp hcompat
    have hgeq : g₁ = g₂ := funext fun n ↦
      Part.mem_unique (Forcing.AddPoset.mem_of_le hr₁ (hg₁ n))
        (Forcing.AddPoset.mem_of_le hr₂ (hg₂ n))
    exact hy₁.symm.trans (hgeq ▸ hy₂)
  · intro S hScnt p
    let q := extendFnBlocks p S hScnt (fun _ _ ↦ false)
    refine ⟨q, extendFnBlocks_le p S hScnt _,
      fun s ↦ dec (fun n ↦ q.toPFun.fn _ (mem_dom_extendFnBlocks p hScnt _ s.2 n)), fun s ↦ ?_⟩
    exact ⟨fun n ↦ q.toPFun.fn _ (mem_dom_extendFnBlocks p hScnt _ s.2 n),
      fun n ↦ Part.get_mem (mem_dom_extendFnBlocks p hScnt _ s.2 n), rfl⟩
  · intro y p
    have hdom_cnt : p.toPFun.Dom.Countable :=
      Cardinal.le_aleph0_iff_set_countable.mp (Cardinal.lt_aleph_one_iff.mp p.card_dom_lt)
    let used : Set Ω := Prod.fst '' (omegaOneNatBlockEquiv.{u}.symm '' p.toPFun.Dom)
    obtain ⟨α, hα⟩ :=
      Ordinal.exists_gt_of_countable_omegaOneToType ((hdom_cnt.image _).image _)
    have hdisj : ∀ n : ℕ, omegaOneNatBlockEquiv.{u} (α, n) ∉ p.toPFun.Dom := fun n hmem ↦ by
      have hα_used : α ∈ used :=
        ⟨(α, n), ⟨omegaOneNatBlockEquiv.{u} (α, n), hmem,
          omegaOneNatBlockEquiv.{u}.symm_apply_apply (α, n)⟩, rfl⟩
      exact (hα α hα_used).false
    have hα_cnt : ({α} : Set Ω).Countable := Set.countable_singleton α
    let q := extendFnBlocks p {α} hα_cnt (fun _ n ↦ ι y n)
    refine ⟨q, extendFnBlocks_le p {α} hα_cnt _, α, ι y, fun n ↦ ?_, hdec y⟩
    exact fn_extendFnBlocks_of_notMem p hα_cnt (fun _ k ↦ ι y k) (Set.mem_singleton α) n (hdisj n)

/-- **Boolean-Valued Surjection onto Continuum-Bounded Ground Sets (`main.tex`, lines 300–303 and
443–445)**: for every nonempty type $Y$ with $\#Y \le \mathfrak{c}$, `FnOmegaOneTwo` forces the
existence of a surjective map from $\omega_1$ onto $Y$. -/
theorem exists_fnOmegaOneTwo_bvSurjection_of_card_le_continuum (Y : Type u) [Nonempty Y]
    (hcard : #Y ≤ Cardinal.continuum.{u}) :
    ∃ e : (Ordinal.omega 1 : Ordinal.{u}).ToType → Y →
        Forcing.RegularOpenAlgebra FnOmegaOneTwo.{u},
      (∀ (α : (Ordinal.omega 1 : Ordinal.{u}).ToType) ⦃y₁ y₂ : Y⦄,
        y₁ ≠ y₂ → e α y₁ ⊓ e α y₂ = ⊥) ∧
      (∀ α : (Ordinal.omega 1 : Ordinal.{u}).ToType, ⨆ y : Y, e α y = ⊤) ∧
      (∀ y : Y, ⨆ α : (Ordinal.omega 1 : Ordinal.{u}).ToType, e α y = ⊤) := by
  let Ω := (Ordinal.omega 1 : Ordinal.{u}).ToType
  obtain ⟨CodesAt, -, hcompat, hblock, hsurj⟩ :=
    exists_fnOmegaOneTwo_surjection_of_card_le_continuum Y hcard
  let e : Ω → Y → Forcing.RegularOpenAlgebra FnOmegaOneTwo.{u} :=
    fun α y ↦ ⨆ (p : FnOmegaOneTwo.{u}) (_ : CodesAt p α y), Forcing.toRegularOpen p
  refine ⟨e, fun α y₁ y₂ hne ↦ ?_, fun α ↦ ?_, fun y ↦ ?_⟩
  · dsimp only [e]
    rw [iSup_inf_eq, iSup_eq_bot]
    intro p₁
    rw [iSup_inf_eq, iSup_eq_bot]
    intro hp₁
    rw [inf_iSup_eq, iSup_eq_bot]
    intro p₂
    rw [inf_iSup_eq, iSup_eq_bot]
    intro hp₂
    exact Forcing.toRegularOpen_inf_eq_bot_iff.mpr fun hc ↦ hne (hcompat hc hp₁ hp₂)
  · have hpre : Forcing.IsPredense {q : FnOmegaOneTwo.{u} | ∃ y : Y, CodesAt q α y} := by
      rw [Forcing.isPredense_iff]
      intro p
      obtain ⟨q, hqp, f, hf⟩ := hblock {α} (Set.countable_singleton α) p
      exact ⟨q, ⟨f ⟨α, Set.mem_singleton α⟩, hf ⟨α, Set.mem_singleton α⟩⟩,
        Forcing.compat_of_le_left hqp⟩
    refine top_unique ((Forcing.biSup_toRegularOpen_eq_top_iff_isPredense.mpr hpre).ge.trans ?_)
    refine iSup₂_le fun q ⟨y, hq⟩ ↦ le_iSup_of_le y ?_
    exact le_iSup₂_of_le q hq le_rfl
  · have hpre : Forcing.IsPredense {q : FnOmegaOneTwo.{u} | ∃ α : Ω, CodesAt q α y} := by
      rw [Forcing.isPredense_iff]
      intro p
      obtain ⟨q, hqp, α, hq⟩ := hsurj y p
      exact ⟨q, ⟨α, hq⟩, Forcing.compat_of_le_left hqp⟩
    refine top_unique ((Forcing.biSup_toRegularOpen_eq_top_iff_isPredense.mpr hpre).ge.trans ?_)
    refine iSup₂_le fun q ⟨α, hq⟩ ↦ le_iSup_of_le α ?_
    exact le_iSup₂_of_le q hq le_rfl

/-- **Post-Lemma-5 Recapitulation (`main.tex`, lines 300–303)**: combining Lemma 4 and Lemma 5,
under `ProperForcingAxiom`, every nonempty compact Hausdorff separable $\omega_1$-free space $X$
remains compact after forcing with `FnOmegaOneTwo` and admits a `FnOmegaOneTwo`-forced surjection
from $\omega_1$ onto $X$ (bounding its forced cardinality by $\aleph_1$). -/
theorem isForcedCompact_and_bvSurjection_of_pfa (hpfa : Forcing.ProperForcingAxiom.{u})
    (X : Type u) [TopologicalSpace X] [CompactSpace X] [T2Space X] [SeparableSpace X] [Nonempty X]
    (hfree : IsOmegaOneFree X) :
    Forcing.IsForcedCompact FnOmegaOneTwo.{u} X ∧
      ∃ e : (Ordinal.omega 1 : Ordinal.{u}).ToType → X →
          Forcing.RegularOpenAlgebra FnOmegaOneTwo.{u},
        (∀ (α : (Ordinal.omega 1 : Ordinal.{u}).ToType) ⦃x₁ x₂ : X⦄,
          x₁ ≠ x₂ → e α x₁ ⊓ e α x₂ = ⊥) ∧
        (∀ α : (Ordinal.omega 1 : Ordinal.{u}).ToType, ⨆ x : X, e α x = ⊤) ∧
        (∀ x : X, ⨆ α : (Ordinal.omega 1 : Ordinal.{u}).ToType, e α x = ⊤) :=
  ⟨isForcedCompact_fnOmegaOneTwo_of_pfa hpfa X hfree,
    exists_fnOmegaOneTwo_bvSurjection_of_card_le_continuum X
      (card_le_continuum_of_pfa_separable_isOmegaOneFree hpfa X hfree)⟩

/-- **Weight Bound under $\mathsf{PFA}$ (`main.tex`, lines 300–303)**: under `ProperForcingAxiom`,
every compact Hausdorff separable $\omega_1$-free space $X$ has topological weight at most
$\mathfrak{c}$, combining Šneider's bound $w(X) \le \#X$ with Lemma 4. -/
theorem topologicalWeight_le_continuum_of_pfa_separable_isOmegaOneFree
    (hpfa : Forcing.ProperForcingAxiom.{u}) (X : Type u) [TopologicalSpace X] [CompactSpace X]
    [T2Space X] [SeparableSpace X] (hfree : IsOmegaOneFree X) :
    TopologicalSpace.topologicalWeight X ≤ Cardinal.continuum.{u} :=
  (TopologicalSpace.topologicalWeight_le_mk X).trans
    (card_le_continuum_of_pfa_separable_isOmegaOneFree hpfa X hfree)

/-- **Forced Surjection onto a Topological Basis (`main.tex`, lines 300–303)**: under
`ProperForcingAxiom`, every nonempty compact Hausdorff separable $\omega_1$-free space $X$ admits
a topological basis $\mathcal{B}$ of cardinality at most $\mathfrak{c}$ together with a
`FnOmegaOneTwo`-forced surjection from $\omega_1$ onto $\mathcal{B}$. -/
theorem exists_isTopologicalBasis_bvSurjection_of_pfa (hpfa : Forcing.ProperForcingAxiom.{u})
    (X : Type u) [TopologicalSpace X] [CompactSpace X] [T2Space X] [SeparableSpace X] [Nonempty X]
    (hfree : IsOmegaOneFree X) :
    ∃ (ℬ : Set (Set X)), TopologicalSpace.IsTopologicalBasis ℬ ∧
      #ℬ ≤ Cardinal.continuum.{u} ∧
      ∃ e : (Ordinal.omega 1 : Ordinal.{u}).ToType → ℬ →
          Forcing.RegularOpenAlgebra FnOmegaOneTwo.{u},
        (∀ (α : (Ordinal.omega 1 : Ordinal.{u}).ToType) ⦃U₁ U₂ : ℬ⦄,
          U₁ ≠ U₂ → e α U₁ ⊓ e α U₂ = ⊥) ∧
        (∀ α : (Ordinal.omega 1 : Ordinal.{u}).ToType, ⨆ U : ℬ, e α U = ⊤) ∧
        (∀ U : ℬ, ⨆ α : (Ordinal.omega 1 : Ordinal.{u}).ToType, e α U = ⊤) := by
  obtain ⟨ℬ, hℬbasis, hℬcard⟩ :=
    TopologicalSpace.exists_isTopologicalBasis_card_eq_topologicalWeight X
  have hℬle : #ℬ ≤ Cardinal.continuum.{u} :=
    hℬcard.le.trans (topologicalWeight_le_continuum_of_pfa_separable_isOmegaOneFree hpfa X hfree)
  have : Nonempty ↥ℬ := by
    obtain ⟨x⟩ := ‹Nonempty X›
    obtain ⟨U, hU, -⟩ := Set.eq_univ_iff_forall.mp hℬbasis.sUnion_eq x
    exact ⟨⟨U, hU⟩⟩
  exact ⟨ℬ, hℬbasis, hℬle, exists_fnOmegaOneTwo_bvSurjection_of_card_le_continuum ↥ℬ hℬle⟩

end Papers.arxiv_2104_13698
