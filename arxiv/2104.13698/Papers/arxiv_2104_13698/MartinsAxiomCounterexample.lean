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

public import PaperLib.Topology.Cardinal.ModelDowCompactum
public import PaperLib.Topology.Cardinal.OmegaOneFree

import PaperLib.SetTheory.IteratedProperForcing.PfaForcingExt
import Papers.arxiv_2104_13698.Defs

/-!
# Martin's Axiom Counterexample (`arXiv:2104.13698`, Section 2: "$\mathsf{MA}$ is not enough")

This module formalizes Section 2 (*"$\mathsf{MA}$ is not enough"*, lines 161–198)
of Alan Dow and Klaas Pieter Hart, *"$\mathsf{PFA}$ and $\omega_1$-free compact spaces"*,
`arXiv:2104.13698v3` (*Acta Mathematica Hungarica*, 2022), showing that the conjunction of Martin's
Axiom $\mathsf{MA}$ and $\mathfrak{c} = \aleph_2$ does not imply Juhász's compact first-countable /
converging $\omega_1$-sequence dichotomy:

1. **Topological Dow–Hart argument under standard Lean axioms (`main.tex`, lines 171–196)**:
   - Remainder non-first-countability
     (`not_isCountablyGenerated_nhds_of_dense_isInitiallyOmegaOneCompact`,
     `not_firstCountableTopology_of_dense_isInitiallyOmegaOneCompact`): if $Y \subseteq X$ is dense
     and initially $\omega_1$-compact in a Hausdorff space $X$, then $Y$ is countably compact and
     $X$ is not first-countable at any point $x \in X \setminus Y$.
   - Countable trace on $Y$ (`countable_mem_of_tendsto_omegaOne_of_isInitiallyOmegaOneCompact`): for
     any $\omega_1$-sequence $(x_\alpha)_{\alpha < \omega_1}$ in a Hausdorff space $X$ converging to
     $x \in X \setminus Y$ with $Y$ initially $\omega_1$-compact, all but countably many terms lie
     in $X \setminus Y$.
   - $\omega_1$-freeness of $X$
     (`isOmegaOneFree_of_dense_firstCountable_isInitiallyOmegaOneCompact`,
     `dow_compactum_not_firstCountable_and_isOmegaOneFree`): if $X$ is compact Hausdorff and
     $Y \subseteq X$ is a proper dense subspace that is first-countable and initially
     $\omega_1$-compact with every compact subset of $X \setminus Y$ finite, then $X$ is neither
     first-countable nor admits a non-trivial converging $\omega_1$-sequence.
2. **Relativized internal deduction in transitive $\mathrm{ZFC}$ models (`main.tex`, lines
   170–196)**:
   - Under standard Lean axioms, in every transitive $\mathrm{ZFC}$ model `M : ZFClass.{u}`, any
     internal Dow compactum `M.IsModelDowCompactum X τ Y` fails `M.IsModelFirstCountableAt X τ x` at
     all $x \in X \setminus Y$ (`not_isModelFirstCountableAt_of_isModelDowCompactum`), fails
     `M.IsModelFirstCountable X τ` (`not_isModelFirstCountable_of_isModelDowCompactum`), and
     satisfies `M.IsModelOmegaOneFree X τ` (`isModelOmegaOneFree_of_isModelDowCompactum`).
3. **Relative consistency of a counterexample under $\mathsf{MA} + (\mathfrak{c} = \aleph_2)$
   (`main.tex`, lines 164–177 and 196–198)**:
   - Combining the internal Section 2 deduction with Dow's Corollary 5.5 forcing construction
     (`ZFClass.dow_exists_ma_continuum_aleph_two_dowCompactum`) produces generic extensions over any
     transitive $\mathrm{ZFC} + \mathrm{GCH}$ ground model
     (`exists_genericExtension_ma_continuum_aleph_two_counterexample`) and an unconditional
     countable transitive $\mathrm{ZFC}$ model `N : ZFClass.{u}`
     (`exists_countable_model_ma_continuum_aleph_two_counterexample`,
     `exists_countable_model_ma_continuum_aleph_two_not_juhasz_dichotomy`) satisfying
     $\mathsf{MA} + (\mathfrak{c} = \aleph_2)$ and containing an internal compact Hausdorff
     countably tight $\omega_1$-free non-first-countable space.

## Main declarations

- `Papers.arxiv_2104_13698.not_isCountablyGenerated_nhds_of_dense_isInitiallyOmegaOneCompact`
- `Papers.arxiv_2104_13698.not_firstCountableTopology_of_dense_isInitiallyOmegaOneCompact`
- `Papers.arxiv_2104_13698.countable_mem_of_tendsto_omegaOne_of_isInitiallyOmegaOneCompact`
- `Papers.arxiv_2104_13698.isOmegaOneFree_of_dense_firstCountable_isInitiallyOmegaOneCompact`
- `Papers.arxiv_2104_13698.dow_compactum_not_firstCountable_and_isOmegaOneFree`
- `Papers.arxiv_2104_13698.not_isModelFirstCountableAt_of_isModelDowCompactum`
- `Papers.arxiv_2104_13698.not_isModelFirstCountable_of_isModelDowCompactum`
- `Papers.arxiv_2104_13698.isModelOmegaOneFree_of_isModelDowCompactum`
- `Papers.arxiv_2104_13698.exists_genericExtension_ma_continuum_aleph_two_counterexample`
- `Papers.arxiv_2104_13698.exists_countable_model_ma_continuum_aleph_two_counterexample`
- `Papers.arxiv_2104_13698.exists_countable_model_ma_continuum_aleph_two_not_juhasz_dichotomy`

## Source correspondence

In `main.tex` (`arXiv:2104.13698v3`, Section 2,
lines 161–198):

- Lines 174–175 (*"$X$ is not first-countable at all points that are not in $Y$"*):
  `not_isCountablyGenerated_nhds_of_dense_isInitiallyOmegaOneCompact`,
  `not_firstCountableTopology_of_dense_isInitiallyOmegaOneCompact`,
  `not_isModelFirstCountableAt_of_isModelDowCompactum`,
  `not_isModelFirstCountable_of_isModelDowCompactum`
- Lines 183–185 (*"all but countably many $x_\alpha$ are in $X \setminus Y$"*):
  `countable_mem_of_tendsto_omegaOne_of_isInitiallyOmegaOneCompact`
- Lines 177–196 (*"We shall show that $X$ is $\omega_1$-free"*):
  `isOmegaOneFree_of_dense_firstCountable_isInitiallyOmegaOneCompact`,
  `dow_compactum_not_firstCountable_and_isOmegaOneFree`,
  `isModelOmegaOneFree_of_isModelDowCompactum`
- Lines 164–177 and 196–198 (consistency of a counterexample to Juhász's dichotomy under
  $\mathsf{MA} + (\mathfrak{c} = \aleph_2)$ via Dow's Corollary 5.5):
  `exists_genericExtension_ma_continuum_aleph_two_counterexample`,
  `exists_countable_model_ma_continuum_aleph_two_counterexample`,
  `exists_countable_model_ma_continuum_aleph_two_not_juhasz_dichotomy`

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2104_13698

open scoped Cardinal Ordinal
open Cardinal Filter Order Ordinal Set TopologicalSpace Topology ZFClass

universe u v

/-! ### 1. Topological Section 2 Argument: Non-First-Countability and $\omega_1$-Freeness -/

/-- **Section 2 Remainder Non-First-Countability (`main.tex`, lines 174–175)**: in a Hausdorff space
$X$, if $Y \subseteq X$ is dense and initially $\omega_1$-compact, then $Y$ is *a fortiori*
countably compact and no point $x \in X \setminus Y$ has a countably generated neighborhood filter
in $X$. -/
theorem not_isCountablyGenerated_nhds_of_dense_isInitiallyOmegaOneCompact {X : Type u}
    [TopologicalSpace X] [T2Space X] {Y : Set X} (hYdense : Dense Y)
    (hYic : IsInitiallyOmegaOneCompact Y) {x : X} (hx : x ∉ Y) :
    ¬ (nhds x).IsCountablyGenerated := by
  intro _
  have : CountablyCompactSpace Y := hYic.countablyCompactSpace
  obtain ⟨B, hB⟩ := Filter.exists_antitone_basis (nhds x)
  have hne : ∀ n : ℕ, (B n ∩ Y).Nonempty := fun n ↦ by
    obtain ⟨U, hUB, hUo, hxU⟩ := mem_nhds_iff.mp (hB.mem n)
    obtain ⟨y, hyU, hyY⟩ := hYdense.inter_open_nonempty U hUo ⟨x, hxU⟩
    exact ⟨y, hUB hyU, hyY⟩
  choose y hyB hyY using hne
  let s : ℕ → Y := fun n ↦ ⟨y n, hyY n⟩
  have hstend : Filter.Tendsto (fun n ↦ (s n : X)) Filter.atTop (nhds x) :=
    hB.toHasBasis.tendsto_right_iff.mpr fun n _ ↦
      Filter.eventually_atTop.mpr ⟨n, fun m hnm ↦ hB.antitone hnm (hyB m)⟩
  obtain ⟨z, -, hzcl⟩ := CountablyCompactSpace.isCountablyCompact_univ.seq_clusterPt s
    (Filter.Eventually.of_forall fun _ ↦ Set.mem_univ _)
  have hzX : MapClusterPt (z : X) Filter.atTop (fun n ↦ (s n : X)) :=
    hzcl.map continuous_subtype_val.continuousAt Filter.tendsto_map
  have hzx : (z : X) = x := by
    by_contra hne
    obtain ⟨U, V, hUo, hVo, hzU, hxV, hdisj⟩ := t2_separation hne
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hstend (hVo.mem_nhds hxV))
    obtain ⟨m, hNm, hmU⟩ := Filter.frequently_atTop.mp
      (mapClusterPt_iff_frequently.mp hzX U (hUo.mem_nhds hzU)) N
    exact Set.disjoint_left.mp hdisj hmU (hN m hNm)
  exact hx (hzx ▸ z.2)

/-- **Section 2 Global Non-First-Countability (`main.tex`, lines 172–175)**: a Hausdorff space $X$
admitting a proper dense initially $\omega_1$-compact subspace $Y$ is not first-countable. -/
theorem not_firstCountableTopology_of_dense_isInitiallyOmegaOneCompact {X : Type u}
    [TopologicalSpace X] [T2Space X] {Y : Set X} (hYdense : Dense Y)
    (hYic : IsInitiallyOmegaOneCompact Y) (hrem : (Yᶜ).Nonempty) :
    ¬ FirstCountableTopology X := fun hfc ↦ by
  obtain ⟨x, hx⟩ := hrem
  exact not_isCountablyGenerated_nhds_of_dense_isInitiallyOmegaOneCompact hYdense hYic hx
    (FirstCountableTopology.nhds_generated_countable x)

/-- **Section 2 Countable Trace on $Y$ (`main.tex`, lines 183–185)**: if an $\omega_1$-sequence
$(s_\alpha)_{\alpha < \omega_1}$ in a Hausdorff space $X$ converges to $x \in X \setminus Y$ and
$Y$ is initially $\omega_1$-compact, then $\{\alpha < \omega_1 \mid s_\alpha \in Y\}$ is countable
(all but countably many $s_\alpha$ lie in $X \setminus Y$). -/
theorem countable_mem_of_tendsto_omegaOne_of_isInitiallyOmegaOneCompact {X : Type u}
    [TopologicalSpace X] [T2Space X] {Y : Set X} (hYic : IsInitiallyOmegaOneCompact Y)
    {s : (Ordinal.omega 1 : Ordinal.{v}).ToType → X} {x : X} (hx : x ∉ Y)
    (hs : Filter.Tendsto s Filter.atTop (nhds x)) :
    {α : (Ordinal.omega 1 : Ordinal.{v}).ToType | s α ∈ Y}.Countable := by
  let Ω := (Ordinal.omega 1 : Ordinal.{v}).ToType
  by_contra hunc
  obtain ⟨φ, hφ_mono, hφ_sub⟩ := exists_strictMono_omegaOneToType_of_not_countable hunc
  let y : Ω → Y := fun α ↦ ⟨s (φ α), hφ_sub ⟨α, rfl⟩⟩
  obtain ⟨z, hz⟩ := hYic.exists_uncountable_nhds_omegaOne y
  obtain ⟨U, V, hUo, hVo, hzU, hxV, hdisj⟩ :=
    t2_separation (fun hEq : (z : X) = x ↦ hx (hEq ▸ z.2))
  obtain ⟨γ, hγ⟩ := (tendsto_omegaOne_nhds_iff.mp hs) V hVo hxV
  have hUunc : ¬ {α : Ω | y α ∈ (Subtype.val : Y → X) ⁻¹' U}.Countable :=
    hz _ (hUo.preimage continuous_subtype_val) hzU
  obtain ⟨β, hβU, hγβ⟩ := not_bddAbove_iff.mp
    (mt countable_iff_bddAbove_omegaOneToType.mpr hUunc) γ
  exact Set.disjoint_left.mp hdisj hβU (hγ (φ β) (hγβ.le.trans (hφ_mono.id_le β)))

private lemma strictMono_iterate_omegaOneSucc (α : (Ordinal.omega 1 : Ordinal.{u}).ToType) :
    StrictMono (fun n : ℕ ↦ omegaOneSucc^[n] α) :=
  strictMono_nat_of_lt_succ fun n ↦ by
    rw [Function.iterate_succ_apply']
    exact lt_omegaOneSucc _

private lemma le_iterate_omegaOneSucc (α : (Ordinal.omega 1 : Ordinal.{u}).ToType) (n : ℕ) :
    α ≤ omegaOneSucc^[n] α := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (lt_omegaOneSucc _).le

/-- **Section 2 $\omega_1$-Freeness Theorem (`main.tex`, lines 177–196)**: if $X$ is a compact
Hausdorff space and $Y \subseteq X$ is a dense subspace that is first-countable and initially
$\omega_1$-compact such that every compact subset of $X \setminus Y$ is finite, then $X$ is
$\omega_1$-free (`IsOmegaOneFree X`). -/
theorem isOmegaOneFree_of_dense_firstCountable_isInitiallyOmegaOneCompact {X : Type u}
    [TopologicalSpace X] [CompactSpace X] [T2Space X] {Y : Set X} (hYdense : Dense Y)
    (hYfc : FirstCountableTopology Y) (hYic : IsInitiallyOmegaOneCompact Y)
    (hrem : ∀ K : Set X, IsCompact K → K ⊆ Yᶜ → K.Finite) :
    IsOmegaOneFree X := by
  let Ω := (Ordinal.omega 1 : Ordinal.{u}).ToType
  rw [isOmegaOneFree_iff]
  rintro ⟨s, x, hs_inj, hs_lim⟩
  have hx_notMem : x ∉ Y := fun hxY ↦ by
    have : (nhds x).IsCountablyGenerated :=
      isCountablyGenerated_nhds_of_dense_subtype hYdense
        (FirstCountableTopology.nhds_generated_countable (⟨x, hxY⟩ : Y))
    exact not_injective_of_isCountablyGenerated_nhds_of_tendsto hs_lim hs_inj
  have hY_cnt : {α : Ω | s α ∈ Y}.Countable :=
    countable_mem_of_tendsto_omegaOne_of_isInitiallyOmegaOneCompact hYic hx_notMem hs_lim
  obtain ⟨α₀, _⟩ := exists_gt_of_countable_omegaOneToType hY_cnt
  obtain ⟨ψ, hψ_mono, _⟩ :=
    exists_strictMono_omegaOneToType_of_not_countable (not_countable_Ici_omegaOneToType α₀)
  let t : Ω → X := s ∘ ψ
  have ht_inj : Function.Injective t := hs_inj.comp hψ_mono.injective
  have ht_lim : Filter.Tendsto t Filter.atTop (nhds x) :=
    hs_lim.comp (tendsto_atTop_of_strictMono_omegaOneToType hψ_mono)
  have hex_y : ∀ α : Ω, ∃ y : Y,
      (y : X) ∈ closure (Set.range fun n : ℕ ↦ t (omegaOneSucc^[n] α)) := fun α ↦ by
    let K : Set X := closure (Set.range fun n : ℕ ↦ t (omegaOneSucc^[n] α))
    have hKinf : K.Infinite := (Set.infinite_range_of_injective
      (ht_inj.comp (strictMono_iterate_omegaOneSucc α).injective)).mono subset_closure
    have hnotSub : ¬ K ⊆ Yᶜ := fun hsub ↦ hKinf (hrem K isClosed_closure.isCompact hsub)
    obtain ⟨p, hpK, hpnot⟩ := Set.not_subset.mp hnotSub
    exact ⟨⟨p, by by_contra h; exact hpnot h⟩, hpK⟩
  choose y hy using hex_y
  obtain ⟨z, hz⟩ := hYic.exists_uncountable_nhds_omegaOne y
  obtain ⟨U, V, hUo, hVo, hzU, hxV, hdisj⟩ :=
    t2_separation (fun hEq : (z : X) = x ↦ hx_notMem (hEq ▸ z.2))
  obtain ⟨γ, hγ⟩ := (tendsto_omegaOne_nhds_iff.mp ht_lim) V hVo hxV
  have hUunc : ¬ {α : Ω | y α ∈ (Subtype.val : Y → X) ⁻¹' U}.Countable :=
    hz _ (hUo.preimage continuous_subtype_val) hzU
  obtain ⟨α, hαU, hγα⟩ := not_bddAbove_iff.mp
    (mt countable_iff_bddAbove_omegaOneToType.mpr hUunc) γ
  obtain ⟨w, hwU, ⟨n, rfl⟩⟩ := mem_closure_iff.mp (hy α) U hUo hαU
  exact Set.disjoint_left.mp hdisj hwU
    (hγ (omegaOneSucc^[n] α) (hγα.le.trans (le_iterate_omegaOneSucc α n)))

/-- **Section 2 Topological Summary (`main.tex`, lines 171–196)**: any compact Hausdorff space $X$
admitting a proper dense subspace $Y$ (`(Yᶜ).Nonempty`) that is first-countable and initially
$\omega_1$-compact with every compact subset of $X \setminus Y$ finite is simultaneously
non-first-countable and $\omega_1$-free. -/
theorem dow_compactum_not_firstCountable_and_isOmegaOneFree {X : Type u}
    [TopologicalSpace X] [CompactSpace X] [T2Space X] {Y : Set X} (hYne : (Yᶜ).Nonempty)
    (hYdense : Dense Y) (hYfc : FirstCountableTopology Y) (hYic : IsInitiallyOmegaOneCompact Y)
    (hrem : ∀ K : Set X, IsCompact K → K ⊆ Yᶜ → K.Finite) :
    ¬ FirstCountableTopology X ∧ IsOmegaOneFree X :=
  ⟨not_firstCountableTopology_of_dense_isInitiallyOmegaOneCompact hYdense hYic hYne,
    isOmegaOneFree_of_dense_firstCountable_isInitiallyOmegaOneCompact hYdense hYfc hYic hrem⟩

/-! ### 2. Relativized Internal Deduction in Transitive $\mathrm{ZFC}$ Models -/

private lemma exists_sUnion_sep_family_mem {M : ZFClass.{u}} (hZF : M.IsZFModel)
    {X τ A : ZFSet.{u}} (htop : M.IsModelTopology X τ) (hAM : A ∈ M)
    (P : ZFSet.{u} → ZFSet.{u} → Prop) (hdefP : M.StDef 2 (fun xs ↦ P (xs 0).1 (xs 1).1)) :
    ∃ 𝒰 ∈ M, 𝒰 ⊆ τ ∧
      (∀ O, O ∈ 𝒰 ↔ ∃ a ∈ A, O = (τ.sep (P a)).sUnion) ∧
      M.StDef 2 (fun xs ↦ (xs 1).1 = (τ.sep (P (xs 0).1)).sUnion) := by
  let htr := hZF.isTransitiveClass; let hrud := hZF.isRudimentaryClosed
  have htop' := isModelTopology_iff.mp htop
  let W : ZFSet.{u} → ZFSet.{u} := fun a ↦ (τ.sep (P a)).sUnion
  have hsepM : ∀ a ∈ M, τ.sep (P a) ∈ M := fun a haM ↦
    (StDef.congr (fun xs ↦ by simp only [Matrix.cons_val_zero, Matrix.cons_val_one])
      (hdefP.fix ⟨a, haM⟩)).sep_mem htr hZF.satisfiesComprehension htop'.2.1
  have hWM : ∀ a ∈ M, W a ∈ M := fun a haM ↦ hrud.sUnion_mem (hsepM a haM)
  have hWτ : ∀ a ∈ M, W a ∈ τ := fun a haM ↦ htop'.2.2.2.2.2.2 _ (hsepM a haM) ZFSet.sep_subset
  have hdefRel : M.StDef 2 (fun xs ↦ ∀ z : M, z.1 ∈ (xs 1).1 ↔
      ∃ U : M, U.1 ∈ τ ∧ P (xs 0).1 U.1 ∧ z.1 ∈ U.1) :=
    StDef.congr (fun xs ↦ by
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]) <|
      StDef.all ((StDef.of_mem 0 2).iff
        (StDef.ex ((StDef.of_mem_const 0 ⟨τ, htop'.2.1⟩).and
          ((hdefP.relabel ![2, 0]).and (StDef.of_mem 1 0)))))
  have hrelEq : ∀ a s : M,
      (∀ z : M, z.1 ∈ s.1 ↔ ∃ U : M, U.1 ∈ τ ∧ P a.1 U.1 ∧ z.1 ∈ U.1) ↔ s.1 = W a.1 :=
    fun a s ↦ ⟨fun hs ↦ ZFSet.ext fun z ↦ by
      rw [ZFSet.mem_sUnion]; simp only [ZFSet.mem_sep]
      refine ⟨fun hz ↦ ?_, fun ⟨U, ⟨hUτ, hp⟩, hzU⟩ ↦ ?_⟩
      · obtain ⟨U, hUτ, hp, hzU⟩ := (hs ⟨z, htr.mem_of_mem s.2 hz⟩).mp hz
        exact ⟨U.1, ⟨hUτ, hp⟩, hzU⟩
      · have hUM := htr.mem_of_mem htop'.2.1 hUτ
        exact (hs ⟨z, htr.mem_of_mem hUM hzU⟩).mpr ⟨⟨U, hUM⟩, hUτ, hp, hzU⟩,
     fun hEq z ↦ by
      rw [hEq, ZFSet.mem_sUnion]; simp only [ZFSet.mem_sep]
      exact ⟨fun ⟨U, ⟨hUτ, hp⟩, hzU⟩ ↦
          ⟨⟨U, htr.mem_of_mem htop'.2.1 hUτ⟩, hUτ, hp, hzU⟩,
        fun ⟨U, hUτ, hp, hzU⟩ ↦ ⟨U.1, ⟨hUτ, hp⟩, hzU⟩⟩⟩
  obtain ⟨𝒰, h𝒰M, h𝒰⟩ := hdefRel.replacement hZF.satisfiesReplacement hAM fun a _ ↦
    ⟨⟨_, hWM a.1 a.2⟩, (hrelEq a _).mpr rfl, fun s hs ↦ Subtype.ext ((hrelEq a s).mp hs)⟩
  have h𝒰_iff : ∀ O, O ∈ 𝒰 ↔ ∃ a ∈ A, O = W a := fun O ↦ by
    rw [h𝒰]
    exact ⟨fun ⟨_, a, haA, hs⟩ ↦ ⟨a.1, haA, (hrelEq a _).mp hs⟩,
      fun ⟨a, haA, hEq⟩ ↦
        let haM := htr.mem_of_mem hAM haA
        ⟨hEq ▸ hWM a haM, ⟨a, haM⟩, haA, (hrelEq ⟨a, haM⟩ _).mpr hEq⟩⟩
  refine ⟨𝒰, h𝒰M, fun O hO ↦ ?_, h𝒰_iff,
    StDef.congr (fun xs ↦ (hrelEq (xs 0) (xs 1)).symm) hdefRel⟩
  obtain ⟨a, haA, rfl⟩ := (h𝒰_iff O).mp hO
  exact hWτ a (htr.mem_of_mem hAM haA)

/-- **Relativized Section 2 Remainder Non-First-Countability (`main.tex`, lines 174–175)**: in any
transitive $\mathrm{ZFC}$ model `M : ZFClass.{u}`, if `M.IsModelDowCompactum X τ Y`, then `(X, τ)`
is not internally first-countable at any remainder point `x ∈ X \ Y`. -/
theorem not_isModelFirstCountableAt_of_isModelDowCompactum {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {X τ Y x : ZFSet.{u}} (hdow : M.IsModelDowCompactum X τ Y) (hxX : x ∈ X) (hxY : x ∉ Y) :
    ¬ M.IsModelFirstCountableAt X τ x := by
  let hZF := hM.isZFModel; let htr := hZF.isTransitiveClass; let hrud := hZF.isRudimentaryClosed
  obtain ⟨htop, _, hhaus, _, _, _, hdense, _, hic, _⟩ := isModelDowCompactum_iff.mp hdow
  have hhaus' := isModelHausdorff_iff.mp hhaus
  obtain ⟨hdenseSub, hdenseOpen⟩ := isModelDenseSubspace_iff.mp hdense
  obtain ⟨_, hicCov⟩ := isModelInitiallyOmegaOneCompactSubspace_iff.mp hic
  intro hfcx
  obtain ⟨_, ℬ, hℬM, hℬsub, hℬcnt, hxℬ, hℬbase⟩ := isModelFirstCountableAt_iff.mp hfcx
  let W : ZFSet.{u} → ZFSet.{u} := fun B ↦ (τ.sep fun U ↦ U ∩ B = ∅).sUnion
  have hdefDisjSwap : M.StDef 2 (fun xs ↦ (xs 1).1 ∩ (xs 0).1 = ∅) :=
    StDef.congr (fun xs ↦ by simp only [Function.comp_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one]) ((isDef_disjoint htr).relabel ![1, 0])
  obtain ⟨𝒰, h𝒰M, h𝒰sub, h𝒰_iff, hdefEqW⟩ :=
    exists_sUnion_sep_family_mem hZF htop hℬM (fun B U ↦ U ∩ B = ∅) hdefDisjSwap
  have hYcov : Y ⊆ 𝒰.sUnion := fun y hyY ↦ by
    have hyX : y ∈ X := hdenseSub hyY
    have hyx : y ≠ x := fun hEq ↦ hxY (hEq ▸ hyY)
    obtain ⟨U, hUτ, V, hVτ, hyU, hxV, hdisj⟩ := hhaus' y hyX x hxX hyx
    obtain ⟨B, hBℬ, hBV⟩ := hℬbase V hVτ hxV
    have hUB : U ∩ B = ∅ := by
      ext z; simp only [ZFSet.mem_inter, ZFSet.notMem_empty, iff_false]
      exact fun ⟨hzU, hzB⟩ ↦ ZFSet.notMem_empty z (hdisj ▸ ZFSet.mem_inter.mpr ⟨hzU, hBV hzB⟩)
    exact ZFSet.mem_sUnion.mpr
      ⟨W B, (h𝒰_iff _).mpr ⟨B, hBℬ, rfl⟩,
        ZFSet.mem_sUnion.mpr ⟨U, ZFSet.mem_sep.mpr ⟨hUτ, hUB⟩, hyU⟩⟩
  obtain ⟨_, g, hgM, hg⟩ := hℬcnt
  have hωM : Ordinal.omega0.toZFSet ∈ M := hZF.stOmg0_toZFSet_mem
  let φ : ZFSet.{u} := (𝒰.prod Ordinal.omega0.toZFSet).sep fun p ↦
    ∃ O B n : M, O.1 ∈ 𝒰 ∧ B.1 ∈ ℬ ∧ O.1 = W B.1 ∧ ZFSet.pair B.1 n.1 ∈ g ∧
      (∀ B' n' : M, B'.1 ∈ ℬ → O.1 = W B'.1 → ZFSet.pair B'.1 n'.1 ∈ g → n'.1 ∉ n.1) ∧
      p = ZFSet.pair O.1 n.1
  have hφM : φ ∈ M := by
    have hmin : M.StDef 2 (fun xs ↦ ∀ B' n' : M, B'.1 ∈ ℬ → (xs 0).1 = W B'.1 →
        ZFSet.pair B'.1 n'.1 ∈ g → n'.1 ∉ (xs 1).1) :=
      StDef.all (StDef.all ((StDef.of_mem_const 1 ⟨ℬ, hℬM⟩).imp
        (((hdefEqW.relabel ![1, 2])).imp
          ((stDef_pairMem_const htr ⟨g, hgM⟩ 1 0).imp (StDef.of_mem 0 3).not))))
    exact (StDef.congr (fun xs ↦ by simp [Function.comp_apply, W]) <|
      StDef.ex (StDef.ex (StDef.ex <|
        (StDef.of_mem_const 2 ⟨𝒰, h𝒰M⟩).and <| (StDef.of_mem_const 1 ⟨ℬ, hℬM⟩).and <|
        (hdefEqW.relabel ![1, 2]).and <| (stDef_pairMem_const htr ⟨g, hgM⟩ 1 0).and <|
        (hmin.relabel ![2, 0]).and ((isDef_isPair htr).relabel ![2, 0, 3])))).sep_mem
      htr hZF.satisfiesComprehension (hrud.prod_mem h𝒰M hωM)
  have hφInj : ZFSet.IsZFInjection 𝒰 M.modelOmegaOne.toZFSet φ := by
    have hωsub : Ordinal.omega0.toZFSet ⊆ M.modelOmegaOne.toZFSet := fun u hu ↦ by
      obtain ⟨α, hα, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hu
      exact Ordinal.toZFSet_mem_toZFSet_iff.mpr (hα.trans hZF.modelOmegaOne_spec.1)
    refine ZFSet.IsZFInjection.mono_codomain ?_ hωsub
    refine ⟨⟨ZFSet.sep_subset, fun O hO ↦ ?_⟩, fun O₁ _ O₂ _ n h1 h2 ↦ ?_⟩
    · let S : Set ℕ := {k : ℕ | ∃ B ∈ ℬ, O = W B ∧ ZFSet.pair B (k : Ordinal.{u}).toZFSet ∈ g}
      have hSne : S.Nonempty := by
        obtain ⟨B, hBℬ, hOB⟩ := (h𝒰_iff O).mp hO
        obtain ⟨m, hBm, _⟩ := hg.1.2 B hBℬ
        obtain ⟨α, hα, hmEq⟩ :=
          Ordinal.mem_toZFSet_iff.mp (ZFSet.pair_mem_prod.mp (hg.1.1 hBm)).2
        obtain ⟨k, rfl⟩ := Ordinal.lt_omega0.mp hα
        exact ⟨k, B, hBℬ, hOB, hmEq ▸ hBm⟩
      let k := WellFounded.min (wellFounded_lt (α := ℕ)) S hSne
      obtain ⟨B, hBℬ, hOB, hBk⟩ := WellFounded.min_mem (wellFounded_lt (α := ℕ)) S hSne
      have hkω : (k : Ordinal.{u}).toZFSet ∈ Ordinal.omega0.toZFSet :=
        Ordinal.toZFSet_mem_toZFSet_iff.mpr (Ordinal.natCast_lt_omega0 k)
      have hmink : ∀ B' n' : M, B'.1 ∈ ℬ → O = W B'.1 → ZFSet.pair B'.1 n'.1 ∈ g →
          n'.1 ∉ (k : Ordinal.{u}).toZFSet := fun B' n' hB' hOB' hB'n' hlt ↦ by
        obtain ⟨α, hα, hn'Eq⟩ := Ordinal.mem_toZFSet_iff.mp hlt
        obtain ⟨j, rfl⟩ := Ordinal.lt_omega0.mp (hα.trans (Ordinal.natCast_lt_omega0 k))
        exact WellFounded.not_lt_min (wellFounded_lt (α := ℕ)) S
          ⟨B'.1, hB', hOB', hn'Eq ▸ hB'n'⟩ (Nat.cast_lt.mp hα)
      refine ⟨(k : Ordinal.{u}).toZFSet, ZFSet.mem_sep.mpr
          ⟨ZFSet.pair_mem_prod.mpr ⟨hO, hkω⟩,
            ⟨O, htr.mem_of_mem h𝒰M hO⟩, ⟨B, htr.mem_of_mem hℬM hBℬ⟩,
            ⟨_, hrud.natCast_toZFSet_mem k⟩, hO, hBℬ, hOB, hBk, hmink, rfl⟩,
        fun m hm ↦ ?_⟩
      obtain ⟨_, O', B', n', _, hB', hOB', hB'n', hmin', hpEq⟩ := ZFSet.mem_sep.mp hm
      obtain ⟨hOEq, hmEq⟩ := ZFSet.pair_injective hpEq
      rw [← hOEq] at hOB' hmin'
      obtain ⟨α', hα', hn'Eq⟩ :=
        Ordinal.mem_toZFSet_iff.mp (ZFSet.pair_mem_prod.mp (hg.1.1 hB'n')).2
      obtain ⟨j, rfl⟩ := Ordinal.lt_omega0.mp hα'
      have hjk : j = k := le_antisymm
        (not_lt.mp fun hlt ↦ hmin' ⟨B, htr.mem_of_mem hℬM hBℬ⟩ ⟨_, hrud.natCast_toZFSet_mem k⟩
          hBℬ hOB hBk (hn'Eq ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr (Nat.cast_lt.mpr hlt)))
        (not_lt.mp fun hlt ↦ hmink B' n' hB' hOB' hB'n'
          (hn'Eq ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr (Nat.cast_lt.mpr hlt)))
      rw [hmEq, ← hn'Eq, hjk]
    · obtain ⟨_, O₁', B₁, n₁, _, hB₁, hOB₁, hB₁n₁, _, hp1⟩ := ZFSet.mem_sep.mp h1
      obtain ⟨_, O₂', B₂, n₂, _, hB₂, hOB₂, hB₂n₂, _, hp2⟩ := ZFSet.mem_sep.mp h2
      obtain ⟨eO1, en1⟩ := ZFSet.pair_injective hp1
      obtain ⟨eO2, en2⟩ := ZFSet.pair_injective hp2
      have hBEq : B₁.1 = B₂.1 :=
        hg.2 B₁.1 hB₁ B₂.1 hB₂ n₁.1 hB₁n₁ (en1.symm.trans en2 ▸ hB₂n₂)
      rw [eO1, eO2, hOB₁, hOB₂, hBEq]
  obtain ⟨ℱ, _, hℱsub, hℱfin, hYℱ⟩ := hicCov 𝒰 h𝒰M h𝒰sub hYcov ⟨φ, hφM, hφInj⟩
  let ℬ₀ : ZFSet.{u} := ℬ.sep fun B ↦ ∃ O ∈ ℱ, O = W B ∧
    ∀ B' ∈ ℬ, ∀ n n', ZFSet.pair B n ∈ g → ZFSet.pair B' n' ∈ g → O = W B' → n' ∉ n
  have hℬ₀M : ℬ₀ ∈ M := by
    obtain ⟨hℱM, _⟩ := hℱfin
    have hminB : M.StDef 2 (fun xs ↦ ∀ B' n n' : M, B'.1 ∈ ℬ →
        ZFSet.pair (xs 0).1 n.1 ∈ g → ZFSet.pair B'.1 n'.1 ∈ g →
        (xs 1).1 = W B'.1 → n'.1 ∉ n.1) :=
      StDef.all (StDef.all (StDef.all ((StDef.of_mem_const 2 ⟨ℬ, hℬM⟩).imp
        ((stDef_pairMem_const htr ⟨g, hgM⟩ 3 1).imp
          ((stDef_pairMem_const htr ⟨g, hgM⟩ 2 0).imp
            ((hdefEqW.relabel ![2, 4]).imp (StDef.of_mem 0 1).not))))))
    refine (StDef.congr (fun xs ↦ by
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      refine ⟨fun ⟨O, hOℱ, hOW, hmin⟩ ↦ ⟨⟨O, htr.mem_of_mem hℱM hOℱ⟩, hOℱ, hOW,
          fun B' n n' hB' hBn hB'n' hOB' ↦ hmin B'.1 hB' n.1 n'.1 hBn hB'n' hOB'⟩,
        fun ⟨O, hOℱ, hOW, hmin⟩ ↦ ⟨O.1, hOℱ, hOW, fun B' hB' n n' hBn hB'n' hOB' ↦
          hmin ⟨B', htr.mem_of_mem hℬM hB'⟩ ⟨n, pair_right_mem htr (htr.mem_of_mem hgM hBn)⟩
            ⟨n', pair_right_mem htr (htr.mem_of_mem hgM hB'n')⟩ hB' hBn hB'n' hOB'⟩⟩) <|
      StDef.ex ((StDef.of_mem_const 0 ⟨ℱ, hℱM⟩).and
        ((hdefEqW.relabel ![1, 0]).and (hminB.relabel ![1, 0])))).sep_mem
      htr hZF.satisfiesComprehension hℬM
  have hℬ₀fin : M.IsModelFinite ℬ₀ := by
    obtain ⟨_, hℱlt⟩ := hZF.isModelFinite_iff_card_lt_aleph0.mp hℱfin
    refine hZF.isModelFinite_iff_card_lt_aleph0.mpr ⟨hℬ₀M, ?_⟩
    have hle : ℬ₀.card ≤ ℱ.card := by
      apply Cardinal.lift_le.{u + 1, u}.mp
      rw [← ZFSet.cardinalMk_coe_sort, ← ZFSet.cardinalMk_coe_sort]
      have hWF : ∀ b : ↥ℬ₀, W b.1 ∈ ℱ := fun b ↦ by
        obtain ⟨_, O, hOℱ, hOW, _⟩ := ZFSet.mem_sep.mp b.2
        exact hOW ▸ hOℱ
      refine Cardinal.mk_le_of_injective (f := fun b : ↥ℬ₀ ↦ (⟨W b.1, hWF b⟩ : ↥ℱ))
        fun b₁ b₂ hEq ↦ Subtype.ext ?_
      have hWEq : W b₁.1 = W b₂.1 := congrArg Subtype.val hEq
      obtain ⟨hb₁ℬ, _, _, hOW₁, hmin₁⟩ := ZFSet.mem_sep.mp b₁.2
      obtain ⟨hb₂ℬ, _, _, hOW₂, hmin₂⟩ := ZFSet.mem_sep.mp b₂.2
      obtain ⟨n₁, hbn₁, _⟩ := hg.1.2 b₁.1 hb₁ℬ
      obtain ⟨n₂, hbn₂, _⟩ := hg.1.2 b₂.1 hb₂ℬ
      obtain ⟨α₁, _, hn₁Eq⟩ :=
        Ordinal.mem_toZFSet_iff.mp (ZFSet.pair_mem_prod.mp (hg.1.1 hbn₁)).2
      obtain ⟨α₂, _, hn₂Eq⟩ :=
        Ordinal.mem_toZFSet_iff.mp (ZFSet.pair_mem_prod.mp (hg.1.1 hbn₂)).2
      have hαEq : α₁ = α₂ := le_antisymm
        (not_lt.mp fun hlt ↦ hmin₁ b₂.1 hb₂ℬ n₁ n₂ hbn₁ hbn₂ (hOW₁.trans hWEq)
          (hn₁Eq ▸ hn₂Eq ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr hlt))
        (not_lt.mp fun hlt ↦ hmin₂ b₁.1 hb₁ℬ n₂ n₁ hbn₂ hbn₁ (hOW₂.trans hWEq.symm)
          (hn₁Eq ▸ hn₂Eq ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr hlt))
      have hnEq : n₁ = n₂ := hn₁Eq.symm.trans (hαEq ▸ hn₂Eq)
      exact hg.2 b₁.1 hb₁ℬ b₂.1 hb₂ℬ n₁ hbn₁ (hnEq ▸ hbn₂)
    exact hle.trans_lt hℱlt
  let N : ZFSet.{u} := modelInterIn X ℬ₀
  have hNτ : N ∈ τ := hZF.modelInterIn_mem_of_isModelFinite htop
    (fun B hB ↦ hℬsub (ZFSet.mem_sep.mp hB).1) hℬ₀fin
  have hxN : x ∈ N := mem_modelInterIn_iff.mpr
    ⟨hxX, fun B hB ↦ hxℬ B (ZFSet.mem_sep.mp hB).1⟩
  have hNne : N ≠ ∅ := fun h0 ↦ ZFSet.notMem_empty x (h0 ▸ hxN)
  refine hdenseOpen N hNτ hNne ?_
  ext y
  simp only [ZFSet.mem_inter, ZFSet.notMem_empty, iff_false]
  rintro ⟨hyN, hyY⟩
  obtain ⟨O, hOℱ, hyO⟩ := ZFSet.mem_sUnion.mp (hYℱ hyY)
  let S : Set ℕ := {k : ℕ | ∃ B ∈ ℬ, O = W B ∧ ZFSet.pair B (k : Ordinal.{u}).toZFSet ∈ g}
  have hSne : S.Nonempty := by
    obtain ⟨B, hBℬ, hOB⟩ := (h𝒰_iff O).mp (hℱsub hOℱ)
    obtain ⟨m, hBm, _⟩ := hg.1.2 B hBℬ
    obtain ⟨α, hα, hmEq⟩ :=
      Ordinal.mem_toZFSet_iff.mp (ZFSet.pair_mem_prod.mp (hg.1.1 hBm)).2
    obtain ⟨k, rfl⟩ := Ordinal.lt_omega0.mp hα
    exact ⟨k, B, hBℬ, hOB, hmEq ▸ hBm⟩
  let k₀ : ℕ := WellFounded.min (wellFounded_lt (α := ℕ)) S hSne
  obtain ⟨B, hBℬ, hOB, hBk⟩ := WellFounded.min_mem (wellFounded_lt (α := ℕ)) S hSne
  have hB₀ : B ∈ ℬ₀ := ZFSet.mem_sep.mpr
    ⟨hBℬ, O, hOℱ, hOB, fun B' hB' n n' hBn hB'n' hOB' hlt ↦ by
      have hnEq : n = (k₀ : Ordinal.{u}).toZFSet := (hg.1.2 B hBℬ).unique hBn hBk
      rw [hnEq] at hlt
      obtain ⟨α', hα', hn'Eq⟩ := Ordinal.mem_toZFSet_iff.mp hlt
      obtain ⟨j, rfl⟩ := Ordinal.lt_omega0.mp (hα'.trans (Ordinal.natCast_lt_omega0 k₀))
      exact WellFounded.not_lt_min (wellFounded_lt (α := ℕ)) S
        ⟨B', hB', hOB', hn'Eq ▸ hB'n'⟩ (Nat.cast_lt.mp hα')⟩
  have hyB : y ∈ B := (mem_modelInterIn_iff.mp hyN).2 B hB₀
  rw [hOB] at hyO
  obtain ⟨U, hUsep, hyU⟩ := ZFSet.mem_sUnion.mp hyO
  exact ZFSet.notMem_empty y ((ZFSet.mem_sep.mp hUsep).2 ▸ ZFSet.mem_inter.mpr ⟨hyU, hyB⟩)

/-- **Relativized Section 2 Global Non-First-Countability (`main.tex`, lines 172–175)**: in any
transitive $\mathrm{ZFC}$ model `M : ZFClass.{u}`, no internal Dow compactum
`M.IsModelDowCompactum X τ Y` satisfies `M.IsModelFirstCountable X τ`. -/
theorem not_isModelFirstCountable_of_isModelDowCompactum {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {X τ Y : ZFSet.{u}} (hdow : M.IsModelDowCompactum X τ Y) :
    ¬ M.IsModelFirstCountable X τ := by
  intro hfc
  obtain ⟨_, _, _, _, _, hYssub, _⟩ := isModelDowCompactum_iff.mp hdow
  have ⟨x, hxX, hxY⟩ : ∃ x ∈ X, x ∉ Y := by
    by_contra h
    exact hYssub.2 fun x hxX ↦ by_contra fun hxY ↦ h ⟨x, hxX, hxY⟩
  exact not_isModelFirstCountableAt_of_isModelDowCompactum hM hdow hxX hxY
    (isModelFirstCountable_iff.mp hfc x hxX)

/-- **Relativized Section 2 $\omega_1$-Freeness (`main.tex`, lines 177–196)**: in any transitive
$\mathrm{ZFC}$ model `M : ZFClass.{u}`, every internal Dow compactum `M.IsModelDowCompactum X τ Y`
is internally $\omega_1$-free (`M.IsModelOmegaOneFree X τ`). -/
theorem isModelOmegaOneFree_of_isModelDowCompactum {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {X τ Y : ZFSet.{u}} (hdow : M.IsModelDowCompactum X τ Y) :
    M.IsModelOmegaOneFree X τ := by
  let hZF := hM.isZFModel; let htr := hZF.isTransitiveClass; let hrud := hZF.isRudimentaryClosed
  obtain ⟨htop, hcomp, hhaus, _, _, _, hdense, hfcY, hic, hrem⟩ := isModelDowCompactum_iff.mp hdow
  have htop' := isModelTopology_iff.mp htop
  have hhaus' := isModelHausdorff_iff.mp hhaus
  obtain ⟨hdenseSub, _⟩ := isModelDenseSubspace_iff.mp hdense
  obtain ⟨_, hicCov⟩ := isModelInitiallyOmegaOneCompactSubspace_iff.mp hic
  rw [isModelOmegaOneFree_iff]
  rintro ⟨s, hsM, x, hxX, hsinj, hslim⟩
  have hω1Reg : M.IsInnerModelRegularCardinal M.modelOmegaOne :=
    hM.stInnerModelRegCardinal_modelOmegaOneCard
  have hω1Lim : Order.IsSuccLimit M.modelOmegaOne :=
    hZF.stSuccLimit_of_isInnerModelCardinal hω1Reg.1 hω1Reg.2.1
  have hω1M : M.modelOmegaOne.toZFSet ∈ M := hω1Reg.2.1.1
  -- Step 1 (`main.tex`, lines 179–181): `x ∉ Y` by dense-subspace first-countability transfer.
  have hxY : x ∉ Y := fun hx_in_Y ↦ by
    obtain ⟨_, ℬ, hℬM, hℬsub, hℬcnt, hxℬ, hℬbase⟩ := isModelFirstCountableAt_iff.mp
      (hZF.isModelFirstCountableAt_of_dense_subspace htop hcomp hhaus hdense hfcY hx_in_Y)
    let tailIn : ZFSet.{u} → ZFSet.{u} → Prop := fun α B ↦
      α ∈ M.modelOmegaOne.toZFSet ∧ ∀ β ∈ M.modelOmegaOne.toZFSet, (α = β ∨ α ∈ β) →
        ∀ y, ZFSet.pair β y ∈ s → y ∈ B
    have hdefTail : M.StDef 2 (fun xs ↦ tailIn (xs 0).1 (xs 1).1) :=
      StDef.congr (fun xs ↦ by
        simp only [tailIn, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          Subtype.ext_iff]
        exact and_congr_right fun _ ↦
          ⟨fun h β hβ hle y hβy ↦ h β.1 hβ hle y.1 hβy,
           fun h β hβ hle y hβy ↦ h ⟨β, htr.mem_of_mem hω1M hβ⟩ hβ hle
            ⟨y, pair_right_mem htr (htr.mem_of_mem hsM hβy)⟩ hβy⟩) <|
        (StDef.of_mem_const 0 ⟨_, hω1M⟩).and <|
          StDef.all ((StDef.of_mem_const 0 ⟨_, hω1M⟩).imp
            (((StDef.of_eq 1 0).or (StDef.of_mem 1 0)).imp
              (StDef.all ((stDef_pairMem_const htr ⟨s, hsM⟩ 1 0).imp (StDef.of_mem 0 3)))))
    let F : ZFSet.{u} := (ℬ.prod M.modelOmegaOne.toZFSet).sep fun p ↦
      ∃ B α : M, B.1 ∈ ℬ ∧ tailIn α.1 B.1 ∧
        (∀ α' : M, α'.1 ∈ α.1 → ¬ tailIn α'.1 B.1) ∧ p = ZFSet.pair B.1 α.1
    have hFM : F ∈ M := by
      have hminα : M.StDef 2 (fun xs ↦ ∀ α' : M, α'.1 ∈ (xs 1).1 → ¬ tailIn α'.1 (xs 0).1) :=
        StDef.all ((StDef.of_mem 0 2).imp (hdefTail.relabel ![0, 1]).not)
      exact (StDef.congr (fun xs ↦ by simp [Function.comp_apply]) <|
        StDef.ex (StDef.ex <|
          (StDef.of_mem_const 1 ⟨ℬ, hℬM⟩).and <| (hdefTail.relabel ![0, 1]).and <|
          (hminα.relabel ![1, 0]).and ((isDef_isPair htr).relabel ![1, 0, 2]))).sep_mem
        htr hZF.satisfiesComprehension (hrud.prod_mem hℬM hω1M)
    have hFFunc : ZFSet.IsFunc ℬ M.modelOmegaOne.toZFSet F := by
      refine ⟨ZFSet.sep_subset, fun B hBℬ ↦ ?_⟩
      let S : Set Ordinal.{u} := {ξ : Ordinal.{u} | tailIn ξ.toZFSet B}
      have hSne : S.Nonempty := by
        obtain ⟨α, hα, htail⟩ := hslim B (hℬsub hBℬ) (hxℬ B hBℬ)
        refine ⟨α, Ordinal.toZFSet_mem_toZFSet_iff.mpr hα, fun βz hβz hle y hβy ↦ ?_⟩
        obtain ⟨β, hβ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hβz
        have hαβ : α ≤ β := by
          rcases hle with hEq | hmem
          · exact (Ordinal.toZFSet_injective hEq).le
          · exact (Ordinal.toZFSet_mem_toZFSet_iff.mp hmem).le
        exact htail β hβ hαβ y hβy
      let ξ₀ := WellFounded.min (wellFounded_lt (α := Ordinal.{u})) S hSne
      have hξ₀ : tailIn ξ₀.toZFSet B :=
        WellFounded.min_mem (wellFounded_lt (α := Ordinal.{u})) S hSne
      have hξ₀M : ξ₀.toZFSet ∈ M := htr.mem_of_mem hω1M hξ₀.1
      have hminξ : ∀ α' : M, α'.1 ∈ ξ₀.toZFSet → ¬ tailIn α'.1 B := fun α' hlt htail' ↦ by
        obtain ⟨ζ, hζ, hEq⟩ := Ordinal.mem_toZFSet_iff.mp hlt
        exact WellFounded.not_lt_min (wellFounded_lt (α := Ordinal.{u})) S
          (show tailIn ζ.toZFSet B by rwa [hEq]) hζ
      refine ⟨ξ₀.toZFSet, ZFSet.mem_sep.mpr
          ⟨ZFSet.pair_mem_prod.mpr ⟨hBℬ, hξ₀.1⟩,
            ⟨B, htr.mem_of_mem hℬM hBℬ⟩, ⟨_, hξ₀M⟩, hBℬ, hξ₀, hminξ, rfl⟩,
        fun w hw ↦ ?_⟩
      obtain ⟨_, B', α', _, htail', hmin', hpEq⟩ := ZFSet.mem_sep.mp hw
      obtain ⟨hBEq, hwEq⟩ := ZFSet.pair_injective hpEq
      rw [← hBEq] at htail' hmin'
      obtain ⟨ζ, _, hζEq⟩ := Ordinal.mem_toZFSet_iff.mp htail'.1
      have hζξ : ζ = ξ₀ := le_antisymm
        (not_lt.mp fun hlt ↦ hmin' ⟨ξ₀.toZFSet, hξ₀M⟩
          (hζEq ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr hlt) hξ₀)
        (not_lt.mp fun hlt ↦ hminξ ⟨α'.1, α'.2⟩
          (hζEq ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr hlt) htail')
      rw [hwEq, ← hζEq, hζξ]
    obtain ⟨_, g, hgM, hg⟩ := hℬcnt
    have hωM : Ordinal.omega0.toZFSet ∈ M := hZF.stOmg0_toZFSet_mem
    have h0ω1 : (∅ : ZFSet.{u}) ∈ M.modelOmegaOne.toZFSet :=
      Ordinal.toZFSet_zero ▸
        Ordinal.toZFSet_mem_toZFSet_iff.mpr (Ordinal.omega0_pos.trans hZF.modelOmegaOne_spec.1)
    let G : ZFSet.{u} := (Ordinal.omega0.toZFSet.prod M.modelOmegaOne.toZFSet).sep fun p ↦
      (∃ n B α : M, n.1 ∈ Ordinal.omega0.toZFSet ∧ B.1 ∈ ℬ ∧
        ZFSet.pair B.1 n.1 ∈ g ∧ ZFSet.pair B.1 α.1 ∈ F ∧ p = ZFSet.pair n.1 α.1) ∨
      (∃ n : M, n.1 ∈ Ordinal.omega0.toZFSet ∧
        (¬ ∃ B : M, B.1 ∈ ℬ ∧ ZFSet.pair B.1 n.1 ∈ g) ∧ p = ZFSet.pair n.1 ∅)
    have hGM : G ∈ M := by
      have hexB : M.StDef 1 (fun xs ↦ ∃ B : M, B.1 ∈ ℬ ∧ ZFSet.pair B.1 (xs 0).1 ∈ g) :=
        StDef.ex ((StDef.of_mem_const 0 ⟨ℬ, hℬM⟩).and (stDef_pairMem_const htr ⟨g, hgM⟩ 0 1))
      exact (StDef.congr (fun xs ↦ by simp [Function.comp_apply]) <|
        (StDef.ex (StDef.ex (StDef.ex <|
          (StDef.of_mem_const 2 ⟨_, hωM⟩).and <| (StDef.of_mem_const 1 ⟨ℬ, hℬM⟩).and <|
          (stDef_pairMem_const htr ⟨g, hgM⟩ 1 2).and <|
          (stDef_pairMem_const htr ⟨F, hFM⟩ 1 0).and
            ((isDef_isPair htr).relabel ![2, 0, 3])))).or <|
        StDef.ex ((StDef.of_mem_const 0 ⟨_, hωM⟩).and <|
          (hexB.relabel ![0]).not.and
          ((((isDef_isPair htr).relabel ![1, 0, 2]).fix ⟨∅, hrud.empty_mem⟩).relabel
            ![0, 1]))).sep_mem
        htr hZF.satisfiesComprehension (hrud.prod_mem hωM hω1M)
    have hGFunc : ZFSet.IsFunc Ordinal.omega0.toZFSet M.modelOmegaOne.toZFSet G := by
      refine ⟨ZFSet.sep_subset, fun n hnω ↦ ?_⟩
      by_cases hex : ∃ B ∈ ℬ, ZFSet.pair B n ∈ g
      · obtain ⟨B, hBℬ, hBn⟩ := hex
        obtain ⟨α, hBα, hαu⟩ := hFFunc.2 B hBℬ
        have hαω1 := (ZFSet.pair_mem_prod.mp (hFFunc.1 hBα)).2
        refine ⟨α, ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hnω, hαω1⟩, .inl
            ⟨⟨n, htr.mem_of_mem hωM hnω⟩, ⟨B, htr.mem_of_mem hℬM hBℬ⟩,
             ⟨α, htr.mem_of_mem hω1M hαω1⟩, hnω, hBℬ, hBn, hBα, rfl⟩⟩, fun α' hα' ↦ ?_⟩
        obtain ⟨_, hcase⟩ := ZFSet.mem_sep.mp hα'
        rcases hcase with ⟨n', B', α'', _, hB'ℬ, hB'n', hB'α'', hpEq⟩ | ⟨n', _, hno, hpEq⟩
        · obtain ⟨hnEq, hαEq⟩ := ZFSet.pair_injective hpEq
          have hBEq : B'.1 = B := hg.2 B'.1 hB'ℬ B hBℬ n (hnEq ▸ hB'n') hBn
          exact hαEq.trans (hαu α''.1 (hBEq ▸ hB'α''))
        · obtain ⟨hnEq, _⟩ := ZFSet.pair_injective hpEq
          exact (hno ⟨⟨B, htr.mem_of_mem hℬM hBℬ⟩, hBℬ, hnEq.symm ▸ hBn⟩).elim
      · refine ⟨∅, ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hnω, h0ω1⟩, .inr
            ⟨⟨n, htr.mem_of_mem hωM hnω⟩, hnω, fun ⟨B, hBℬ, hBn⟩ ↦ hex ⟨B.1, hBℬ, hBn⟩, rfl⟩⟩,
          fun α' hα' ↦ ?_⟩
        obtain ⟨_, hcase⟩ := ZFSet.mem_sep.mp hα'
        rcases hcase with ⟨n', B', _, _, hB'ℬ, hB'n', _, hpEq⟩ | ⟨_, _, _, hpEq⟩
        · obtain ⟨hnEq, _⟩ := ZFSet.pair_injective hpEq
          exact (hex ⟨B'.1, hB'ℬ, hnEq ▸ hB'n'⟩).elim
        · exact (ZFSet.pair_injective hpEq).2
    obtain ⟨δ, hδω1, hδbdd⟩ :=
      hZF.bdd_of_isInnerModelRegularCardinal hω1Reg hZF.modelOmegaOne_spec.1 hGM hGFunc
    have hδ1lt : δ + 1 < M.modelOmegaOne := hω1Lim.succ_lt hδω1
    obtain ⟨y₀, hy₀, _⟩ := hsinj.1.2 δ.toZFSet (Ordinal.toZFSet_mem_toZFSet_iff.mpr hδω1)
    obtain ⟨y₁, hy₁, _⟩ := hsinj.1.2 (δ + 1).toZFSet (Ordinal.toZFSet_mem_toZFSet_iff.mpr hδ1lt)
    have hy₀X : y₀ ∈ X := (ZFSet.pair_mem_prod.mp (hsinj.1.1 hy₀)).2
    have hy₁X : y₁ ∈ X := (ZFSet.pair_mem_prod.mp (hsinj.1.1 hy₁)).2
    have hAllB : ∀ z, ((z = y₀ ∧ ZFSet.pair δ.toZFSet z ∈ s) ∨
        (z = y₁ ∧ ZFSet.pair (δ + 1).toZFSet z ∈ s)) → z = x := fun z hz ↦ by
      have hzX : z ∈ X := hz.elim (fun h ↦ h.1 ▸ hy₀X) (fun h ↦ h.1 ▸ hy₁X)
      by_contra hzx
      obtain ⟨Uz, hUz, Ux, hUx, hzUz, hxUx, hdisj⟩ := hhaus' z hzX x hxX hzx
      obtain ⟨B, hBℬ, hBUx⟩ := hℬbase Ux hUx hxUx
      obtain ⟨αz, hBαz, _⟩ := hFFunc.2 B hBℬ
      obtain ⟨_, B', α', _, htailα, _, hpEq⟩ := ZFSet.mem_sep.mp hBαz
      obtain ⟨hBEq, hαEq⟩ := ZFSet.pair_injective hpEq
      rw [← hBEq] at htailα
      obtain ⟨n, hBn, _⟩ := hg.1.2 B hBℬ
      have hnω := (ZFSet.pair_mem_prod.mp (hg.1.1 hBn)).2
      have hnG : ZFSet.pair n αz ∈ G := ZFSet.mem_sep.mpr
        ⟨ZFSet.pair_mem_prod.mpr ⟨hnω, (ZFSet.pair_mem_prod.mp (hFFunc.1 hBαz)).2⟩, .inl
          ⟨⟨n, htr.mem_of_mem hωM hnω⟩, ⟨B, htr.mem_of_mem hℬM hBℬ⟩,
           ⟨αz, htr.mem_of_mem hω1M (ZFSet.pair_mem_prod.mp (hFFunc.1 hBαz)).2⟩,
           hnω, hBℬ, hBn, hBαz, rfl⟩⟩
      have hαδ : αz ∈ δ.toZFSet := hδbdd n hnω αz hnG
      have hαδ1 : αz ∈ (δ + 1).toZFSet :=
        (ZFSet.isOrdinal_toZFSet (δ + 1)).isTransitive.mem_trans hαδ
          (Ordinal.toZFSet_mem_toZFSet_iff.mpr (lt_add_one δ))
      have hzB : z ∈ B := by
        rcases hz with ⟨_, hs0⟩ | ⟨_, hs1⟩
        · exact htailα.2 δ.toZFSet (Ordinal.toZFSet_mem_toZFSet_iff.mpr hδω1)
            (.inr (hαEq ▸ hαδ)) z hs0
        · exact htailα.2 (δ + 1).toZFSet (Ordinal.toZFSet_mem_toZFSet_iff.mpr hδ1lt)
            (.inr (hαEq ▸ hαδ1)) z hs1
      exact ZFSet.notMem_empty z (hdisj ▸ ZFSet.mem_inter.mpr ⟨hzUz, hBUx hzB⟩)
    have hy0x : y₀ = x := hAllB y₀ (.inl ⟨rfl, hy₀⟩)
    have hy1x : y₁ = x := hAllB y₁ (.inr ⟨rfl, hy₁⟩)
    have hEqOrd : δ.toZFSet = (δ + 1).toZFSet := hsinj.2 _
      (Ordinal.toZFSet_mem_toZFSet_iff.mpr hδω1) _
      (Ordinal.toZFSet_mem_toZFSet_iff.mpr hδ1lt) x (hy0x ▸ hy₀) (hy1x ▸ hy₁)
    exact (lt_add_one δ).ne (Ordinal.toZFSet_injective hEqOrd)
  -- Step 2 (`main.tex`, lines 183–187): separate `Y` from a tail `[α*, (ω₁)^M)` via initial
  -- `ω₁`-compactness of `Y` applied to `W'(α) = ⋃ {U ∈ τ | ∀ β ≥ α, s(β) ∉ U}`.
  let missTail : ZFSet.{u} → ZFSet.{u} → Prop := fun α U ↦
    ∀ β ∈ M.modelOmegaOne.toZFSet, (α = β ∨ α ∈ β) → ∀ y, ZFSet.pair β y ∈ s → y ∉ U
  have hdefMiss : M.StDef 2 (fun xs ↦ missTail (xs 0).1 (xs 1).1) :=
    StDef.congr (fun xs ↦ by
      simp only [missTail, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Subtype.ext_iff]
      exact ⟨fun h β hβ hle y hβy ↦ h β.1 hβ hle y.1 hβy,
        fun h β hβ hle y hβy ↦ h ⟨β, htr.mem_of_mem hω1M hβ⟩ hβ hle
          ⟨y, pair_right_mem htr (htr.mem_of_mem hsM hβy)⟩ hβy⟩) <|
      StDef.all ((StDef.of_mem_const 0 ⟨_, hω1M⟩).imp
        (((StDef.of_eq 1 0).or (StDef.of_mem 1 0)).imp
          (StDef.all ((stDef_pairMem_const htr ⟨s, hsM⟩ 1 0).imp (StDef.of_mem 0 3).not))))
  let W' : ZFSet.{u} → ZFSet.{u} := fun α ↦ (τ.sep (missTail α)).sUnion
  have hW'mono : ∀ {α₁ α₂ : Ordinal.{u}}, α₁ ≤ α₂ → W' α₁.toZFSet ⊆ W' α₂.toZFSet :=
    fun {α₁ α₂} hle z hz ↦ by
      obtain ⟨U, hUsep, hzU⟩ := ZFSet.mem_sUnion.mp hz
      obtain ⟨hUτ, hmiss⟩ := ZFSet.mem_sep.mp hUsep
      refine ZFSet.mem_sUnion.mpr ⟨U, ZFSet.mem_sep.mpr ⟨hUτ, fun βz hβz h2 y hβy ↦ ?_⟩, hzU⟩
      obtain ⟨β, _, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hβz
      have hα₂β : α₂ ≤ β := h2.elim (fun e ↦ (Ordinal.toZFSet_injective e).le)
        (fun m ↦ (Ordinal.toZFSet_mem_toZFSet_iff.mp m).le)
      have hα₁β : α₁.toZFSet = β.toZFSet ∨ α₁.toZFSet ∈ β.toZFSet :=
        (hle.trans hα₂β).eq_or_lt.imp (congrArg Ordinal.toZFSet)
          Ordinal.toZFSet_mem_toZFSet_iff.mpr
      exact hmiss β.toZFSet hβz hα₁β y hβy
  obtain ⟨𝒰, h𝒰M, h𝒰sub, h𝒰_mem, hdefEqW'⟩ :=
    exists_sUnion_sep_family_mem hZF htop hω1M missTail hdefMiss
  have h𝒰_iff : ∀ O, O ∈ 𝒰 ↔ ∃ α < M.modelOmegaOne, O = W' α.toZFSet := fun O ↦ by
    rw [h𝒰_mem]
    refine ⟨fun ⟨a, ha, hEq⟩ ↦ ?_, fun ⟨α, hα, hEq⟩ ↦
      ⟨α.toZFSet, Ordinal.toZFSet_mem_toZFSet_iff.mpr hα, hEq⟩⟩
    obtain ⟨α, hα, rfl⟩ := Ordinal.mem_toZFSet_iff.mp ha
    exact ⟨α, hα, hEq⟩
  have hYcov : Y ⊆ 𝒰.sUnion := fun y hyY ↦ by
    have hyX : y ∈ X := hdenseSub hyY
    have hyx : y ≠ x := fun hEq ↦ hxY (hEq ▸ hyY)
    obtain ⟨U, hUτ, V, hVτ, hyU, hxV, hdisj⟩ := hhaus' y hyX x hxX hyx
    obtain ⟨α, hα, htail⟩ := hslim V hVτ hxV
    have hmiss : missTail α.toZFSet U := fun βz hβz hle z hβz_s hzU ↦ by
      obtain ⟨β, hβ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hβz
      have hαβ : α ≤ β := hle.elim (fun e ↦ (Ordinal.toZFSet_injective e).le)
        (fun m ↦ (Ordinal.toZFSet_mem_toZFSet_iff.mp m).le)
      exact ZFSet.notMem_empty z (hdisj ▸ ZFSet.mem_inter.mpr ⟨hzU, htail β hβ hαβ z hβz_s⟩)
    exact ZFSet.mem_sUnion.mpr ⟨W' α.toZFSet, (h𝒰_iff _).mpr ⟨α, hα, rfl⟩,
      ZFSet.mem_sUnion.mpr ⟨U, ZFSet.mem_sep.mpr ⟨hUτ, hmiss⟩, hyU⟩⟩
  let ψ : ZFSet.{u} := (𝒰.prod M.modelOmegaOne.toZFSet).sep fun p ↦
    ∃ O α : M, O.1 ∈ 𝒰 ∧ α.1 ∈ M.modelOmegaOne.toZFSet ∧ O.1 = W' α.1 ∧
      (∀ α' : M, α'.1 ∈ α.1 → O.1 ≠ W' α'.1) ∧ p = ZFSet.pair O.1 α.1
  have hψM : ψ ∈ M := by
    have hminα : M.StDef 2 (fun xs ↦ ∀ α' : M, α'.1 ∈ (xs 1).1 → (xs 0).1 ≠ W' α'.1) :=
      StDef.all ((StDef.of_mem 0 2).imp (hdefEqW'.relabel ![0, 1]).not)
    exact (StDef.congr (fun xs ↦ by simp [Function.comp_apply, W']) <|
      StDef.ex (StDef.ex <|
        (StDef.of_mem_const 1 ⟨𝒰, h𝒰M⟩).and <| (StDef.of_mem_const 0 ⟨_, hω1M⟩).and <|
        (hdefEqW'.relabel ![0, 1]).and <|
        (hminα.relabel ![1, 0]).and ((isDef_isPair htr).relabel ![1, 0, 2]))).sep_mem
      htr hZF.satisfiesComprehension (hrud.prod_mem h𝒰M hω1M)
  have hψInj : ZFSet.IsZFInjection 𝒰 M.modelOmegaOne.toZFSet ψ := by
    refine ⟨⟨ZFSet.sep_subset, fun O hO ↦ ?_⟩, fun O₁ _ O₂ _ αz h1 h2 ↦ ?_⟩
    · let S : Set Ordinal.{u} := {α : Ordinal.{u} | α < M.modelOmegaOne ∧ O = W' α.toZFSet}
      have hSne : S.Nonempty := (h𝒰_iff O).mp hO
      let α₀ := WellFounded.min (wellFounded_lt (α := Ordinal.{u})) S hSne
      obtain ⟨hα₀, hOα₀⟩ := WellFounded.min_mem (wellFounded_lt (α := Ordinal.{u})) S hSne
      have hα₀M : α₀.toZFSet ∈ M := hZF.stToZFSet_mm_ofle hα₀.le hω1M
      have hmin₀ : ∀ α' : M, α'.1 ∈ α₀.toZFSet → O ≠ W' α'.1 := fun α' hlt hEq ↦ by
        obtain ⟨ζ, hζ, hζEq⟩ := Ordinal.mem_toZFSet_iff.mp hlt
        exact WellFounded.not_lt_min (wellFounded_lt (α := Ordinal.{u})) S
          ⟨hζ.trans hα₀, hζEq ▸ hEq⟩ hζ
      refine ⟨α₀.toZFSet, ZFSet.mem_sep.mpr
          ⟨ZFSet.pair_mem_prod.mpr ⟨hO, Ordinal.toZFSet_mem_toZFSet_iff.mpr hα₀⟩,
            ⟨O, htr.mem_of_mem h𝒰M hO⟩, ⟨_, hα₀M⟩, hO,
            Ordinal.toZFSet_mem_toZFSet_iff.mpr hα₀, hOα₀, hmin₀, rfl⟩,
        fun w hw ↦ ?_⟩
      obtain ⟨_, O', α', _, hα'ω1, hOα', hmin', hpEq⟩ := ZFSet.mem_sep.mp hw
      obtain ⟨hOEq, hwEq⟩ := ZFSet.pair_injective hpEq
      rw [← hOEq] at hOα' hmin'
      obtain ⟨ζ, _, hζEq⟩ := Ordinal.mem_toZFSet_iff.mp hα'ω1
      have hζα₀ : ζ = α₀ := le_antisymm
        (not_lt.mp fun hlt ↦ hmin' ⟨α₀.toZFSet, hα₀M⟩
          (hζEq ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr hlt) hOα₀)
        (not_lt.mp fun hlt ↦ hmin₀ α' (hζEq ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr hlt) hOα')
      rw [hwEq, ← hζEq, hζα₀]
    · obtain ⟨_, O₁', α₁, _, _, hO₁, _, hp1⟩ := ZFSet.mem_sep.mp h1
      obtain ⟨_, O₂', α₂, _, _, hO₂, _, hp2⟩ := ZFSet.mem_sep.mp h2
      obtain ⟨eO1, eα1⟩ := ZFSet.pair_injective hp1
      obtain ⟨eO2, eα2⟩ := ZFSet.pair_injective hp2
      rw [eO1, eO2, hO₁, hO₂, ← eα1, ← eα2]
  obtain ⟨ℱ, _, hℱsub, hℱfin, hYℱ⟩ := hicCov 𝒰 h𝒰M h𝒰sub hYcov ⟨ψ, hψM, hψInj⟩
  have ⟨αStar, hαStarlt, hℱle⟩ : ∃ αStar < M.modelOmegaOne, ∀ O ∈ ℱ, O ⊆ W' αStar.toZFSet := by
    obtain ⟨_, hℱlt⟩ := hZF.isModelFinite_iff_card_lt_aleph0.mp hℱfin
    have hexIdx : ∀ o : ↥ℱ, ∃ α < M.modelOmegaOne, o.1 = W' α.toZFSet :=
      fun o ↦ (h𝒰_iff o.1).mp (hℱsub o.2)
    classical
    let idx : ↥ℱ → Ordinal.{u} := fun o ↦ Classical.choose (hexIdx o)
    have hidxLt : ∀ o : ↥ℱ, idx o < M.modelOmegaOne :=
      fun o ↦ (Classical.choose_spec (hexIdx o)).1
    have hidxEq : ∀ o : ↥ℱ, o.1 = W' (idx o).toZFSet :=
      fun o ↦ (Classical.choose_spec (hexIdx o)).2
    have : Finite ↥ℱ := Cardinal.lt_aleph0_iff_finite.mp (by
      rw [ZFSet.cardinalMk_coe_sort, ← Cardinal.lift_aleph0.{u + 1, u}]
      exact Cardinal.lift_lt.mpr hℱlt)
    have hfinU : (Set.univ : Set ↥ℱ).Finite := Set.finite_univ
    refine ⟨hfinU.toFinset.sup idx,
      (Finset.sup_lt_iff (Ordinal.omega0_pos.trans hZF.modelOmegaOne_spec.1)).mpr
        fun o _ ↦ hidxLt o, fun O hOℱ ↦ ?_⟩
    rw [show O = W' (idx ⟨O, hOℱ⟩).toZFSet from hidxEq ⟨O, hOℱ⟩]
    exact hW'mono (Finset.le_sup (hfinU.mem_toFinset.mpr trivial))
  have hYW' : Y ⊆ W' αStar.toZFSet := fun y hyY ↦ by
    obtain ⟨O, hOℱ, hyO⟩ := ZFSet.mem_sUnion.mp (hYℱ hyY)
    exact hℱle O hOℱ hyO
  have hαStarM : αStar.toZFSet ∈ M := hZF.stToZFSet_mm_ofle hαStarlt.le hω1M
  have hW'Starτ : W' αStar.toZFSet ∈ τ := h𝒰sub ((h𝒰_iff _).mpr ⟨αStar, hαStarlt, rfl⟩)
  -- Step 3 (`main.tex`, lines 188–196): form the tail `T = {s(β) | α* ≤ β < (ω₁)^M}` and its
  -- internal `τ`-closure `K = X \ ⋃ {O ∈ τ | O ∩ T = ∅}`, which is compact and disjoint from `Y`,
  -- hence `M`-finite, contradicting injectivity of `n ↦ s(α* + n)`.
  let T : ZFSet.{u} := X.sep fun y ↦ ∃ β ∈ M.modelOmegaOne.toZFSet,
    (αStar.toZFSet = β ∨ αStar.toZFSet ∈ β) ∧ ZFSet.pair β y ∈ s
  have hTM : T ∈ M := by
    refine (StDef.congr (fun xs ↦ by
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Subtype.ext_iff]
      exact ⟨fun ⟨β, hβ, hle, hβy⟩ ↦
          ⟨⟨β, htr.mem_of_mem hω1M hβ⟩, hβ, hle.imp Eq.symm id, hβy⟩,
        fun ⟨β, hβ, hle, hβy⟩ ↦ ⟨β.1, hβ, hle.imp Eq.symm id, hβy⟩⟩) <|
      StDef.ex ((StDef.of_mem_const 0 ⟨_, hω1M⟩).and
        (((StDef.of_const_eq 0 ⟨αStar.toZFSet, hαStarM⟩).or
            (StDef.of_const_mem ⟨αStar.toZFSet, hαStarM⟩ 0)).and
          (stDef_pairMem_const htr ⟨s, hsM⟩ 0 1)))).sep_mem
      htr hZF.satisfiesComprehension htop'.1
  have h𝒟M : (τ.sep fun O ↦ O ∩ T = ∅) ∈ M :=
    (StDef.congr (fun xs ↦ by
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one])
      (((isDef_disjoint htr).relabel ![1, 0]).fix ⟨T, hTM⟩)).sep_mem
      htr hZF.satisfiesComprehension htop'.2.1
  let U_compl : ZFSet.{u} := (τ.sep fun O ↦ O ∩ T = ∅).sUnion
  have hUcomplτ : U_compl ∈ τ := htop'.2.2.2.2.2.2 _ h𝒟M ZFSet.sep_subset
  have hUcomplM : U_compl ∈ M := htr.mem_of_mem htop'.2.1 hUcomplτ
  have hUcomplSub : U_compl ⊆ X := htop'.2.2.1 U_compl hUcomplτ
  let K : ZFSet.{u} := X \ U_compl
  have hKM : K ∈ M := hrud.sdiff_mem htop'.1 hUcomplM
  have hKsub : K ⊆ X := fun z hz ↦ (ZFSet.mem_sdiff.mp hz).1
  have hXdiffK : X \ K = U_compl := by
    ext z
    simp only [K, ZFSet.mem_sdiff]
    exact ⟨fun ⟨hzX, hnot⟩ ↦ by_contra fun hzU ↦ hnot ⟨hzX, hzU⟩,
      fun hzU ↦ ⟨hUcomplSub hzU, fun h ↦ h.2 hzU⟩⟩
  have hKcomp : M.IsModelCompactSub X τ K :=
    hZF.isModelCompactSub_of_compl_open htop hcomp hKsub (hXdiffK.symm ▸ hUcomplτ)
  have hW'disj : W' αStar.toZFSet ∩ T = ∅ := by
    ext z
    simp only [ZFSet.mem_inter, ZFSet.notMem_empty, iff_false]
    rintro ⟨hzW, hzT⟩
    obtain ⟨U, hUsep, hzU⟩ := ZFSet.mem_sUnion.mp hzW
    obtain ⟨_, hmiss⟩ := ZFSet.mem_sep.mp hUsep
    obtain ⟨_, β, hβ, hle, hβz⟩ := ZFSet.mem_sep.mp hzT
    exact hmiss β hβ hle z hβz hzU
  have hW'subU : W' αStar.toZFSet ⊆ U_compl := fun z hz ↦
    ZFSet.mem_sUnion.mpr ⟨W' αStar.toZFSet, ZFSet.mem_sep.mpr ⟨hW'Starτ, hW'disj⟩, hz⟩
  have hKYdisj : K ∩ Y = ∅ := by
    ext z
    simp only [ZFSet.mem_inter, ZFSet.notMem_empty, iff_false]
    rintro ⟨hzK, hyY⟩
    exact (ZFSet.mem_sdiff.mp hzK).2 (hW'subU (hYW' hyY))
  obtain ⟨_, hKlt⟩ := hZF.isModelFinite_iff_card_lt_aleph0.mp (hrem K hKM hKcomp hKYdisj)
  have hTK : T ⊆ K := fun z hzT ↦ ZFSet.mem_sdiff.mpr ⟨(ZFSet.mem_sep.mp hzT).1, fun hzU ↦ by
    obtain ⟨O, hOsep, hzO⟩ := ZFSet.mem_sUnion.mp hzU
    exact ZFSet.notMem_empty z ((ZFSet.mem_sep.mp hOsep).2 ▸ ZFSet.mem_inter.mpr ⟨hzO, hzT⟩)⟩
  let βn : ℕ → Ordinal.{u} := fun n ↦ αStar + (n : Ordinal.{u})
  have hβn_lt : ∀ n : ℕ, βn n < M.modelOmegaOne := by
    intro n
    induction n with
    | zero => simpa [βn] using hαStarlt
    | succ k ih =>
      have hEq : βn (k + 1) = βn k + 1 := by
        simp [βn, Nat.cast_add, add_assoc]
      rw [hEq]
      exact hω1Lim.succ_lt ih
  have hβn_mono : StrictMono βn := strictMono_nat_of_lt_succ fun n ↦ by
    have hEq : βn (n + 1) = βn n + 1 := by
      simp [βn, Nat.cast_add, add_assoc]
    rw [hEq]
    exact lt_add_one _
  have hexSeq : ∀ n : ℕ, ∃ y : ↥K, ZFSet.pair (βn n).toZFSet y.1 ∈ s := fun n ↦ by
    have hmem : (βn n).toZFSet ∈ M.modelOmegaOne.toZFSet :=
      Ordinal.toZFSet_mem_toZFSet_iff.mpr (hβn_lt n)
    obtain ⟨y, hy, _⟩ := hsinj.1.2 (βn n).toZFSet hmem
    have hyX : y ∈ X := (ZFSet.pair_mem_prod.mp (hsinj.1.1 hy)).2
    have hle : αStar.toZFSet = (βn n).toZFSet ∨ αStar.toZFSet ∈ (βn n).toZFSet :=
      (le_self_add : αStar ≤ βn n).eq_or_lt.imp (congrArg Ordinal.toZFSet)
        Ordinal.toZFSet_mem_toZFSet_iff.mpr
    exact ⟨⟨y, hTK (ZFSet.mem_sep.mpr ⟨hyX, (βn n).toZFSet, hmem, hle, hy⟩)⟩, hy⟩
  classical
  let seq : ℕ → ↥K := fun n ↦ Classical.choose (hexSeq n)
  have hseq_inj : Function.Injective seq := fun m n hEq ↦ by
    have hm := Ordinal.toZFSet_mem_toZFSet_iff.mpr (hβn_lt m)
    have hn := Ordinal.toZFSet_mem_toZFSet_iff.mpr (hβn_lt n)
    have hsm := Classical.choose_spec (hexSeq m)
    have hsn := congrArg Subtype.val hEq ▸ Classical.choose_spec (hexSeq n)
    have hOrdEq := Ordinal.toZFSet_injective (hsinj.2 _ hm _ hn (seq m).1 hsm hsn)
    exact hβn_mono.injective hOrdEq
  have hInfK : Infinite ↥K := Infinite.of_injective seq hseq_inj
  have haleph0_le : ℵ₀ ≤ K.card := by
    apply Cardinal.lift_le.{u + 1, u}.mp
    rw [Cardinal.lift_aleph0, ← ZFSet.cardinalMk_coe_sort]
    exact Cardinal.aleph0_le_mk (↥K)
  exact not_lt_of_ge haleph0_le hKlt

/-! ### 3. Consistency of a Counterexample under $\mathsf{MA} + (\mathfrak{c} = \aleph_2)$ -/

/-- **Section 2 Generic-Extension Counterexample (`main.tex`, lines 170–198)**: over any transitive
$\mathrm{ZFC} + \mathrm{GCH}$ ground model `M : ZFClass.{u}`, there exists an $M$-proper forcing
poset `(pSet, leSet, one)` in `M` whose generic extensions `M.genericExtension G` satisfy
$\mathrm{ZFC} + \mathsf{MA} + (\mathfrak{c} = \aleph_2)$ and contain an internal compact Hausdorff
countably tight $\omega_1$-free non-first-countable topological space `(X, τ)`. -/
theorem exists_genericExtension_ma_continuum_aleph_two_counterexample {M : ZFClass.{u}}
    (hM : M.IsZFCModel) (hgch : M.SatisfiesGCH) :
    ∃ pSet leSet one : ZFSet.{u},
      M.IsModelProper pSet leSet one ∧
      ∀ G : Set ZFSet.{u}, M.IsGenericFilter pSet leSet one G →
        (M.genericExtension G).IsZFCModel ∧
        (M.genericExtension G).SatisfiesModelMA ∧
        (M.genericExtension G).HasModelContinuumEq (M.genericExtension G).modelOmegaTwo ∧
        ∃ X τ : ZFSet.{u},
          (M.genericExtension G).IsModelTopology X τ ∧
          (M.genericExtension G).IsModelCompact X τ ∧
          ZFClass.IsModelHausdorff X τ ∧
          (M.genericExtension G).IsModelCountablyTight X τ ∧
          (M.genericExtension G).IsModelOmegaOneFree X τ ∧
          ¬ (M.genericExtension G).IsModelFirstCountable X τ := by
  obtain ⟨pSet, leSet, one, hprop, hgen⟩ :=
    ZFClass.dow_exists_ma_continuum_aleph_two_dowCompactum hM hgch
  refine ⟨pSet, leSet, one, hprop, fun G hG ↦ ?_⟩
  have hNZFC : (M.genericExtension G).IsZFCModel :=
    ZFClass.genericExtension_isZFCModel hM hprop.1 hprop.2.1 hprop.2.2.1 hG
  obtain ⟨hcont, hMA, X, τ, Y, hdow⟩ := hgen G hG
  obtain ⟨htop, hcomp, hhaus, htight, _⟩ := isModelDowCompactum_iff.mp hdow
  exact ⟨hNZFC, hMA, hcont, X, τ, htop, hcomp, hhaus, htight,
    isModelOmegaOneFree_of_isModelDowCompactum hNZFC hdow,
    not_isModelFirstCountable_of_isModelDowCompactum hNZFC hdow⟩

/-- **Section 2 Countable Transitive Model Realization (`main.tex`, lines 164–198)**: there exist a
countable transitive $\mathrm{ZFC}$ model `N : ZFClass.{u}` and sets `X, τ : ZFSet.{u}` such that
`N` satisfies Martin's Axiom $\mathsf{MA}$ and $(2^{\aleph_0})^N = (\omega_2)^N$, and `(X, τ)` is an
internal compact Hausdorff countably tight $\omega_1$-free non-first-countable space in `N`. -/
theorem exists_countable_model_ma_continuum_aleph_two_counterexample :
    ∃ (N : ZFClass.{u}) (X τ : ZFSet.{u}),
      N.Countable ∧
      N.IsTransitiveClass ∧
      N.IsZFCModel ∧
      N.SatisfiesModelMA ∧
      N.HasModelContinuumEq N.modelOmegaTwo ∧
      N.IsModelTopology X τ ∧
      N.IsModelCompact X τ ∧
      ZFClass.IsModelHausdorff X τ ∧
      N.IsModelCountablyTight X τ ∧
      N.IsModelOmegaOneFree X τ ∧
      ¬ N.IsModelFirstCountable X τ := by
  obtain ⟨N, X, τ, Y, hcnt, htr, hNZFC, hcont, hMA, hdow⟩ :=
    ZFClass.exists_countable_ma_continuum_aleph_two_dowCompactum
  obtain ⟨htop, hcomp, hhaus, htight, _⟩ := isModelDowCompactum_iff.mp hdow
  exact ⟨N, X, τ, hcnt, htr, hNZFC, hMA, hcont, htop, hcomp, hhaus, htight,
    isModelOmegaOneFree_of_isModelDowCompactum hNZFC hdow,
    not_isModelFirstCountable_of_isModelDowCompactum hNZFC hdow⟩

/-- **Section 2 Independence of Juhász's Dichotomy from $\mathsf{MA} + (\mathfrak{c} = \aleph_2)$
(`main.tex`, lines 164–166 and 196–198)**: there exists a countable transitive $\mathrm{ZFC}$ model
`N : ZFClass.{u}` of $\mathsf{MA} + (\mathfrak{c} = \aleph_2)$ in which Juhász's compact Hausdorff
dichotomy (every compact Hausdorff space is either first-countable or fails to be $\omega_1$-free)
is false. -/
theorem exists_countable_model_ma_continuum_aleph_two_not_juhasz_dichotomy :
    ∃ N : ZFClass.{u},
      N.Countable ∧
      N.IsTransitiveClass ∧
      N.IsZFCModel ∧
      N.SatisfiesModelMA ∧
      N.HasModelContinuumEq N.modelOmegaTwo ∧
      ¬ ∀ X τ : ZFSet.{u},
          N.IsModelTopology X τ →
          N.IsModelCompact X τ →
          ZFClass.IsModelHausdorff X τ →
          N.IsModelFirstCountable X τ ∨ ¬ N.IsModelOmegaOneFree X τ := by
  obtain ⟨N, X, τ, hcnt, htr, hNZFC, hMA, hcont, htop, hcomp, hhaus, _, hfree, hnfc⟩ :=
    exists_countable_model_ma_continuum_aleph_two_counterexample
  refine ⟨N, hcnt, htr, hNZFC, hMA, hcont, fun hdich ↦ ?_⟩
  rcases hdich X τ htop hcomp hhaus with hfc | hnfree
  · exact hnfc hfc
  · exact hnfree hfree

end Papers.arxiv_2104_13698
