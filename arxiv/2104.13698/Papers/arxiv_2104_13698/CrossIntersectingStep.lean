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

public import PaperLib.SetTheory.Forcing.CrossIntersectingPoset
public import Papers.arxiv_2104_13698.Defs

/-!
# Cross-Intersecting Families and the Final $\omega_1$-Sequence Step (`arXiv:2104.13698`, Section 3)

This module formalizes the cross-intersecting pigeonhole convergence lemma and Lemma 8 of Section 3
(`main.tex`, lines 420–535) from Alan Dow and Klaas Pieter Hart, *"$\mathsf{PFA}$ and
$\omega_1$-free compact spaces"*, `arXiv:2104.13698v3`:

1. **Cross-intersecting pigeonhole convergence (`main.tex`, lines 517–535)**:
   - Under standard Lean axioms, in a regular $T_1$ space $X$, if $D \subseteq X$ is countable and
     $(a_\alpha, b_\alpha)_{\alpha < \omega_1}$ are disjoint subsets of $D$ with $a_\alpha \to z$,
     $b_\alpha \to y_\alpha$, and $(a_\alpha \cap b_\beta) \cup (a_\beta \cap b_\alpha) \neq
     \emptyset$ for all distinct $\alpha, \beta < \omega_1$, then $(y_\alpha)_{\alpha < \omega_1}$
     converges to $z$ (`tendsto_of_nonempty_inter_cross`); if moreover $y_\alpha \neq z$ for all
     $\alpha < \omega_1$, then $X$ is not $\omega_1$-free
     (`not_isOmegaOneFree_of_nonempty_inter_cross`).
2. **Forced ultrafilter convergence on forced-compact spaces (`main.tex`, lines 316–320 and
   478–480)**:
   - Under standard Lean axioms, whenever $Z$ remains compact upon forcing with $P$
     (`Forcing.IsForcedCompact P Z`), every Boolean-valued free ultrafilter on $D \subseteq Z$ below
     a condition $p_0 \in P$ automatically converges in the ground-base extension topology of $Z$
     (`isForcedFreeConvUltrafilter_of_isForcedCompact`).
3. **Section 3, Lemma 8 (`main.tex`, lines 420–535)**:
   - Under `Forcing.ProperForcingAxiom`, if $X$ is a compact Hausdorff separable non-first-countable
     space that remains compact upon forcing with `FnOmegaOneTwo` and is ultra-Fréchet both before
     and after forcing with `FnOmegaOneTwo`, then $X$ contains an injective converging
     $\omega_1$-sequence (`exists_converging_omegaOne_seq_of_ultraFrechet`), combining stagewise
     Boolean-subalgebra ultrafilter pseudointersections, Todorčević's proper two-step
     cross-intersecting forcing theorem, $\mathsf{PFA}$ generic extraction, and pigeonhole
     convergence.

## Main declarations

- `Papers.arxiv_2104_13698.tendsto_of_nonempty_inter_cross`
- `Papers.arxiv_2104_13698.not_isOmegaOneFree_of_nonempty_inter_cross`
- `Papers.arxiv_2104_13698.isForcedFreeConvUltrafilter_of_isForcedCompact`
- `Papers.arxiv_2104_13698.exists_converging_omegaOne_seq_of_ultraFrechet`

## Source correspondence

In `main.tex` (`arXiv:2104.13698v3`):

- Section 3, remarks after Definition 6 and Lemma 8 ultrafilter convergence (lines 316–320 and
  478–480): `isForcedFreeConvUltrafilter_of_isForcedCompact`
- Section 3, Lemma 8, cross-intersecting convergence step (lines 517–535):
  `tendsto_of_nonempty_inter_cross`, `not_isOmegaOneFree_of_nonempty_inter_cross`
- Section 3, Lemma 8 (lines 420–535): `exists_converging_omegaOne_seq_of_ultraFrechet`

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2104_13698

open Cardinal Filter Forcing Ordinal Set TopologicalSpace Topology

universe u v

/-! ### 1. Cross-Intersecting Pigeonhole Convergence (`main.tex`, lines 517–535) -/

/-- **Cross-Intersecting Pigeonhole Convergence (`main.tex`, lines 517–535)**: in a regular space
$X$, if $D \subseteq X$ is countable and $(a_\alpha, b_\alpha)_{\alpha < \omega_1}$ are disjoint
subsets of $D$ with $a_\alpha \to z$, $b_\alpha \to y_\alpha$, and
$(a_\alpha \cap b_\beta) \cup (a_\beta \cap b_\alpha) \neq \emptyset$ for all distinct
$\alpha, \beta < \omega_1$, then $(y_\alpha)_{\alpha < \omega_1}$ converges to $z$. -/
theorem tendsto_of_nonempty_inter_cross {X : Type*} [TopologicalSpace X] [RegularSpace X]
    {D : Set X} (hDcnt : D.Countable) {z : X}
    {a b : (Ordinal.omega 1 : Ordinal.{v}).ToType → Set X}
    {y : (Ordinal.omega 1 : Ordinal.{v}).ToType → X}
    (haD : ∀ α, a α ⊆ D) (hbD : ∀ α, b α ⊆ D) (hdisj : ∀ α, Disjoint (a α) (b α))
    (ha_lim : ∀ α, TendstoCofinite (a α) z)
    (hb_lim : ∀ α, TendstoCofinite (b α) (y α))
    (hcross : ∀ α β, α ≠ β → ((a α ∩ b β) ∪ (a β ∩ b α)).Nonempty) :
    Filter.Tendsto y Filter.atTop (nhds z) := by
  classical
  let Ω := (Ordinal.omega 1 : Ordinal.{v}).ToType
  have : Countable D := hDcnt.to_subtype
  rw [tendsto_omegaOne_nhds_iff_closure]
  intro O hOo hzO
  have hA₀_cnt : {α : Ω | (b α ∩ O).Finite}.Countable := by
    by_contra hA₀_unc
    let fF : Ω → Finset D := fun α ↦
      ((tendstoCofinite_iff.mp (ha_lim α) O hOo hzO).preimage
        Subtype.val_injective.injOn).toFinset
    let fG : Ω → Finset D := fun α ↦
      if h : (b α ∩ O).Finite then (h.preimage Subtype.val_injective.injOn).toFinset else ∅
    let toPair : Ω → Finset D × Finset D := fun α ↦ (fF α, fG α)
    obtain ⟨FG, hFG_unc⟩ := Set.exists_uncountable_fiber_of_countable hA₀_unc toPair
    have hnt : {α ∈ {α : Ω | (b α ∩ O).Finite} | toPair α = FG}.Nontrivial := by
      by_contra hnot
      exact hFG_unc (Set.not_nontrivial_iff.mp hnot).countable
    obtain ⟨α, hα, β, hβ, hαβ⟩ := hnt
    have hF_eq : fF α = fF β := congrArg Prod.fst (hα.2.trans hβ.2.symm)
    have hG_eq : fG α = fG β := congrArg Prod.snd (hα.2.trans hβ.2.symm)
    have hmem_F : ∀ (γ : Ω) (x : X) (hxD : x ∈ D),
        (⟨x, hxD⟩ : D) ∈ fF γ ↔ x ∈ a γ \ O := fun γ x hxD ↦ by
      simp [fF]
    have hmem_G : ∀ (γ : Ω) (hγfin : (b γ ∩ O).Finite) (x : X) (hxD : x ∈ D),
        (⟨x, hxD⟩ : D) ∈ fG γ ↔ x ∈ b γ ∩ O := fun γ hγfin x hxD ↦ by
      have hfG : fG γ = (hγfin.preimage Subtype.val_injective.injOn).toFinset := by
        dsimp only [fG]
        exact dite_eq_left_of_eq_true (eq_true hγfin)
      rw [hfG, Set.Finite.mem_toFinset]
      rfl
    obtain ⟨x, hx⟩ := hcross α β hαβ
    rcases hx with ⟨hxa, hxb⟩ | ⟨hxa, hxb⟩
    · by_cases hxO : x ∈ O
      · have hxGβ : (⟨x, hbD β hxb⟩ : D) ∈ fG β :=
          (hmem_G β hβ.1 x (hbD β hxb)).mpr ⟨hxb, hxO⟩
        have hxG : x ∈ b α ∩ O :=
          (hmem_G α hα.1 x (hbD β hxb)).mp (hG_eq.symm ▸ hxGβ)
        exact Set.disjoint_left.mp (hdisj α) hxa hxG.1
      · have hxFα : (⟨x, haD α hxa⟩ : D) ∈ fF α :=
          (hmem_F α x (haD α hxa)).mpr ⟨hxa, hxO⟩
        have hxF : x ∈ a β \ O :=
          (hmem_F β x (haD α hxa)).mp (hF_eq ▸ hxFα)
        exact Set.disjoint_left.mp (hdisj β) hxF.1 hxb
    · by_cases hxO : x ∈ O
      · have hxGα : (⟨x, hbD α hxb⟩ : D) ∈ fG α :=
          (hmem_G α hα.1 x (hbD α hxb)).mpr ⟨hxb, hxO⟩
        have hxG : x ∈ b β ∩ O :=
          (hmem_G β hβ.1 x (hbD α hxb)).mp (hG_eq ▸ hxGα)
        exact Set.disjoint_left.mp (hdisj β) hxa hxG.1
      · have hxFβ : (⟨x, haD β hxa⟩ : D) ∈ fF β :=
          (hmem_F β x (haD β hxa)).mpr ⟨hxa, hxO⟩
        have hxF : x ∈ a α \ O :=
          (hmem_F α x (haD β hxa)).mp (hF_eq.symm ▸ hxFβ)
        exact Set.disjoint_left.mp (hdisj α) hxF.1 hxb
  obtain ⟨α₀, hα₀⟩ := Ordinal.exists_gt_of_countable_omegaOneToType hA₀_cnt
  refine ⟨α₀, fun β hβ ↦ ?_⟩
  have hinf : (b β ∩ O).Infinite := fun hfin ↦ not_lt_of_ge hβ (hα₀ β hfin)
  exact closure_mono Set.inter_subset_right
    (((hb_lim β).mono_subset Set.inter_subset_left).mem_closure hinf)

/-- **Non-$\omega_1$-Freeness from Cross-Intersecting Pairs (`main.tex`, lines 517–535)**: under the
hypotheses of `tendsto_of_nonempty_inter_cross`, if $y_\alpha \neq z$ for all $\alpha < \omega_1$,
then $X$ is not $\omega_1$-free. -/
theorem not_isOmegaOneFree_of_nonempty_inter_cross {X : Type u} [TopologicalSpace X]
    [RegularSpace X] [T1Space X] {D : Set X} (hDcnt : D.Countable) {z : X}
    {a b : (Ordinal.omega 1 : Ordinal.{u}).ToType → Set X}
    {y : (Ordinal.omega 1 : Ordinal.{u}).ToType → X}
    (haD : ∀ α, a α ⊆ D) (hbD : ∀ α, b α ⊆ D) (hdisj : ∀ α, Disjoint (a α) (b α))
    (ha_lim : ∀ α, TendstoCofinite (a α) z)
    (hb_lim : ∀ α, TendstoCofinite (b α) (y α))
    (hcross : ∀ α β, α ≠ β → ((a α ∩ b β) ∪ (a β ∩ b α)).Nonempty)
    (hy_ne : ∀ α, y α ≠ z) :
    ¬ IsOmegaOneFree X := fun hfree ↦ by
  have hlim := tendsto_of_nonempty_inter_cross hDcnt haD hbD hdisj ha_lim hb_lim hcross
  obtain ⟨α, hα⟩ := (isOmegaOneFree_iff_eventually_eq X).mp hfree y z hlim
  exact hy_ne α (hα α le_rfl)

/-! ### 2. Forced Ultrafilter Convergence and Countable Boolean Closure -/

private lemma le_compl_of_inf_eq_bot {B : Type*} [BooleanAlgebra B] {x y : B} (h : x ⊓ y = ⊥) :
    x ≤ yᶜ := by
  calc
    x = x ⊓ (y ⊔ yᶜ) := by rw [sup_compl_eq_top, inf_top_eq]
    _ = (x ⊓ y) ⊔ (x ⊓ yᶜ) := inf_sup_left x y yᶜ
    _ = x ⊓ yᶜ := by rw [h, bot_sup_eq]
    _ ≤ yᶜ := inf_le_right

private lemma le_of_inf_compl_eq_bot {B : Type*} [BooleanAlgebra B] {x y : B} (h : x ⊓ yᶜ = ⊥) :
    x ≤ y := by
  simpa only [compl_compl] using le_compl_of_inf_eq_bot h

/-- **Forced Ultrafilter Convergence on Forced-Compact Spaces (`main.tex`, lines 316–320 and
478–480)**: if $Z$ remains compact upon forcing with $P$ (`Forcing.IsForcedCompact P Z`), then every
Boolean-valued free ultrafilter `u` on a subset $D \subseteq Z$ below $p_0 \in P$ automatically
converges in the ground-base extension topology of $Z$ (`IsForcedFreeConvUltrafilter p₀ u`). -/
theorem isForcedFreeConvUltrafilter_of_isForcedCompact {P : Type*} [Preorder P]
    {Z : Type*} [TopologicalSpace Z] (hcomp : Forcing.IsForcedCompact P Z)
    {D : Set Z} (p₀ : P) (u : Set D → Forcing.RegularOpenAlgebra P)
    (huniv : Forcing.toRegularOpen p₀ ≤ u Set.univ)
    (hfree : ∀ F : Set D, F.Finite → Forcing.toRegularOpen p₀ ⊓ u F = ⊥)
    (hinter : ∀ A₁ A₂ : Set D,
      Forcing.toRegularOpen p₀ ⊓ u (A₁ ∩ A₂) =
        Forcing.toRegularOpen p₀ ⊓ u A₁ ⊓ u A₂)
    (hultra : ∀ A : Set D, Forcing.toRegularOpen p₀ ≤ u A ⊔ u Aᶜ) :
    IsForcedFreeConvUltrafilter p₀ u := by
  classical
  let B := Forcing.RegularOpenAlgebra P
  let pre : Set Z → Set D := fun U ↦ (Subtype.val : D → Z) ⁻¹' U
  let L : B := sSup (Set.range fun x : Z ↦ sInf ((fun U : Set Z ↦ u (pre U)) ''
    {U | IsOpen U ∧ x ∈ U}))
  refine isForcedFreeConvUltrafilter_iff.mpr ⟨huniv, hfree, hinter, hultra, ?_⟩
  let b : B := Forcing.toRegularOpen p₀ ⊓ Lᶜ
  have hb_le : b ≤ Forcing.toRegularOpen p₀ := inf_le_left
  have hb_compl : ∀ A : Set D, b ⊓ (u A)ᶜ = b ⊓ u Aᶜ := fun A ↦ by
    apply le_antisymm
    · refine le_inf inf_le_left ?_
      calc
        b ⊓ (u A)ᶜ ≤ (u A ⊔ u Aᶜ) ⊓ (u A)ᶜ :=
          inf_le_inf_right _ (hb_le.trans (hultra A))
        _ = (u A ⊓ (u A)ᶜ) ⊔ (u Aᶜ ⊓ (u A)ᶜ) := inf_sup_right _ _ _
        _ = u Aᶜ ⊓ (u A)ᶜ := by rw [inf_compl_eq_bot, bot_sup_eq]
        _ ≤ u Aᶜ := inf_le_left
    · refine le_inf inf_le_left (le_compl_of_inf_eq_bot ?_)
      have hsub : (b ⊓ u Aᶜ) ⊓ u A ≤ Forcing.toRegularOpen p₀ ⊓ u A ⊓ u Aᶜ := by
        refine le_inf (le_inf ?_ inf_le_right) (inf_le_left.trans inf_le_right)
        exact (inf_le_left.trans inf_le_left).trans hb_le
      refine le_bot_iff.mp (hsub.trans ?_)
      rw [← hinter A Aᶜ, Set.inter_compl_self, hfree ∅ Set.finite_empty]
  have hb_inter : ∀ A₁ A₂ : Set D, b ⊓ u (A₁ ∩ A₂) = (b ⊓ u A₁) ⊓ (b ⊓ u A₂) :=
    fun A₁ A₂ ↦ by
      calc
        b ⊓ u (A₁ ∩ A₂) = b ⊓ (Forcing.toRegularOpen p₀ ⊓ u (A₁ ∩ A₂)) := by
          rw [← inf_assoc, inf_of_le_left hb_le]
        _ = b ⊓ (Forcing.toRegularOpen p₀ ⊓ u A₁ ⊓ u A₂) := by rw [hinter A₁ A₂]
        _ = (b ⊓ Forcing.toRegularOpen p₀) ⊓ u A₁ ⊓ u A₂ := by ac_rfl
        _ = b ⊓ u A₁ ⊓ u A₂ := by rw [inf_of_le_left hb_le]
        _ = (b ⊓ b) ⊓ u A₁ ⊓ u A₂ := by rw [inf_idem]
        _ = (b ⊓ u A₁) ⊓ (b ⊓ u A₂) := by ac_rfl
  have hb_finset : ∀ ℱ : Finset (Set Z),
      b ⊓ (⨅ U ∈ ℱ, (u (pre U))ᶜ) = b ⊓ u (⋂ U ∈ ℱ, (pre U)ᶜ) := fun ℱ ↦ by
    induction ℱ using Finset.induction with
    | empty =>
      have hiInf : (⨅ U ∈ (∅ : Finset (Set Z)), (u (pre U))ᶜ) = ⊤ := by simp
      have hiInter : (⋂ U ∈ (∅ : Finset (Set Z)), (pre U)ᶜ) = Set.univ := by simp
      rw [hiInf, hiInter, inf_top_eq]
      exact (inf_of_le_left (hb_le.trans huniv)).symm
    | @insert U₀ ℱ hU₀ ih =>
      have hiInter : (⋂ U ∈ insert U₀ ℱ, (pre U)ᶜ) = (pre U₀)ᶜ ∩ ⋂ U ∈ ℱ, (pre U)ᶜ := by
        ext d; simp
      rw [Finset.iInf_insert, hiInter, hb_inter]
      calc
        b ⊓ ((u (pre U₀))ᶜ ⊓ ⨅ U ∈ ℱ, (u (pre U))ᶜ)
            = (b ⊓ b) ⊓ ((u (pre U₀))ᶜ ⊓ ⨅ U ∈ ℱ, (u (pre U))ᶜ) := by rw [inf_idem]
        _ = (b ⊓ (u (pre U₀))ᶜ) ⊓ (b ⊓ ⨅ U ∈ ℱ, (u (pre U))ᶜ) := by ac_rfl
        _ = (b ⊓ u (pre U₀)ᶜ) ⊓ (b ⊓ u (⋂ U ∈ ℱ, (pre U)ᶜ)) := by rw [hb_compl, ih]
  let v : Set Z → B := fun U ↦ if IsOpen U then b ⊓ (u (pre U))ᶜ else ⊥
  have hb_cov : b ≤ Forcing.bvOpenCover B v := by
    refine Forcing.le_bvOpenCover_iff.mpr ⟨fun U hno ↦ ?_, fun x ↦ ?_⟩
    · dsimp only [v]
      rw [ite_eq_right hno, inf_bot_eq]
    · refine le_of_inf_compl_eq_bot ?_
      let c : B := b ⊓ (sSup (v '' {U : Set Z | IsOpen U ∧ x ∈ U}))ᶜ
      have hc_le_u : ∀ U : Set Z, IsOpen U → x ∈ U → c ≤ u (pre U) := fun U hUo hxU ↦ by
        refine le_of_inf_compl_eq_bot ?_
        have hvU : v U = b ⊓ (u (pre U))ᶜ := by dsimp only [v]; exact ite_eq_left hUo
        have hv_le : v U ≤ sSup (v '' {U' : Set Z | IsOpen U' ∧ x ∈ U'}) :=
          le_sSup (Set.mem_image_of_mem v ⟨hUo, hxU⟩)
        have hc_disj : c ⊓ v U = ⊥ :=
          le_bot_iff.mp ((inf_le_inf (inf_le_right : c ≤ _) hv_le).trans_eq compl_inf_eq_bot)
        calc
          c ⊓ (u (pre U))ᶜ = (c ⊓ b) ⊓ (u (pre U))ᶜ := by
            rw [inf_of_le_left (inf_le_left : c ≤ b)]
          _ = c ⊓ (b ⊓ (u (pre U))ᶜ) := inf_assoc _ _ _
          _ = c ⊓ v U := by rw [hvU]
          _ = ⊥ := hc_disj
      have hc_le_L : c ≤ L := by
        refine le_trans (le_sInf ?_) (le_sSup (Set.mem_range_self x))
        rintro _ ⟨U, ⟨hUo, hxU⟩, rfl⟩
        exact hc_le_u U hUo hxU
      have hc_le_Lc : c ≤ Lᶜ := (inf_le_left : c ≤ b).trans inf_le_right
      exact le_bot_iff.mp ((le_inf hc_le_L hc_le_Lc).trans_eq inf_compl_eq_bot)
  have hb_sub : b ≤ Forcing.bvHasFiniteSubcover B v :=
    hb_cov.trans (Forcing.isForcedCompact_iff_forall.mp hcomp v)
  refine le_of_inf_compl_eq_bot ?_
  change b = ⊥
  refine le_bot_iff.mp ((le_inf le_rfl hb_sub).trans ?_)
  rw [Forcing.bvHasFiniteSubcover_def, sSup_image, inf_iSup_eq]
  refine iSup_le fun ℱ ↦ ?_
  rw [inf_iSup_eq]
  refine iSup_le fun hℱ ↦ ?_
  by_cases hall : ∀ U ∈ ℱ, IsOpen U
  · have hle_iInf : sInf (v '' (ℱ : Set (Set Z))) ≤ ⨅ U ∈ ℱ, (u (pre U))ᶜ := by
      refine le_iInf₂ fun U hU ↦ (sInf_le (Set.mem_image_of_mem v hU)).trans ?_
      dsimp only [v]
      rw [ite_eq_left (hall U hU)]
      exact inf_le_right
    have hempty : (⋂ U ∈ ℱ, (pre U)ᶜ) = ∅ := by
      ext d
      simp only [Set.mem_iInter, Set.mem_compl_iff, Set.mem_empty_iff_false, iff_false,
        not_forall, Classical.not_not]
      have hd_univ : (d : Z) ∈ ⋃ U ∈ ℱ, U := hℱ.symm ▸ Set.mem_univ (d : Z)
      obtain ⟨U, hU, hdU⟩ := Set.mem_iUnion₂.mp hd_univ
      exact ⟨U, ⟨hU, hdU⟩⟩
    calc
      b ⊓ sInf (v '' (ℱ : Set (Set Z))) ≤ b ⊓ ⨅ U ∈ ℱ, (u (pre U))ᶜ :=
        inf_le_inf_left b hle_iInf
      _ = b ⊓ u (⋂ U ∈ ℱ, (pre U)ᶜ) := hb_finset ℱ
      _ = b ⊓ u ∅ := by rw [hempty]
      _ ≤ Forcing.toRegularOpen p₀ ⊓ u ∅ := inf_le_inf_right _ hb_le
      _ = ⊥ := hfree ∅ Set.finite_empty
  · push Not at hall
    obtain ⟨U₀, hU₀, hno⟩ := hall
    have hv₀ : v U₀ = ⊥ := by dsimp only [v]; exact ite_eq_right hno
    have hsInf_bot : sInf (v '' (ℱ : Set (Set Z))) ≤ ⊥ :=
      (sInf_le (Set.mem_image_of_mem v hU₀)).trans_eq hv₀
    exact (inf_le_inf_left b hsInf_bot).trans_eq (inf_bot_eq b)

private theorem exists_countable_booleanClosure {α : Type*} {ℬ₀ : Set (Set α)}
    (hℬ₀ : ℬ₀.Countable) :
    ∃ ℬ : Set (Set α), ℬ.Countable ∧ ℬ₀ ⊆ ℬ ∧ Set.univ ∈ ℬ ∧
      (∀ A ∈ ℬ, Aᶜ ∈ ℬ) ∧ (∀ A ∈ ℬ, ∀ B ∈ ℬ, A ∩ B ∈ ℬ) := by
  let stepSet : Set (Set α) → Set (Set α) := fun S ↦
    S ∪ (compl '' S) ∪ ((fun p : Set α × Set α ↦ p.1 ∩ p.2) '' (S ×ˢ S))
  let stage : ℕ → Set (Set α) := Nat.rec (insert Set.univ ℬ₀) fun _ S ↦ stepSet S
  have hmono_le : Monotone stage :=
    monotone_nat_of_le_succ fun _ _ hA ↦ Or.inl (Or.inl hA)
  have hcnt : ∀ n, (stage n).Countable := fun n ↦ by
    induction n with
    | zero => exact hℬ₀.insert Set.univ
    | succ _ ih => exact (ih.union (ih.image _)).union ((ih.prod ih).image _)
  refine ⟨⋃ n : ℕ, stage n, Set.countable_iUnion hcnt,
    fun A hA ↦ Set.mem_iUnion.mpr ⟨0, Set.mem_insert_of_mem _ hA⟩,
    Set.mem_iUnion.mpr ⟨0, Set.mem_insert _ _⟩, ?_, ?_⟩
  · intro A hA
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hA
    exact Set.mem_iUnion.mpr ⟨n + 1, Or.inl (Or.inr ⟨A, hn, rfl⟩)⟩
  · intro A hA B hB
    obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hA
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hB
    exact Set.mem_iUnion.mpr ⟨max m n + 1, Or.inr
      ⟨(A, B), ⟨hmono_le (le_max_left m n) hm, hmono_le (le_max_right m n) hn⟩, rfl⟩⟩

private theorem isOmegaClosed_fnOmegaOneTwo_step : Forcing.IsOmegaClosed FnOmegaOneTwo.{u} := by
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

private noncomputable def blockCodeEquiv :
    (Ordinal.omega 1 : Ordinal.{u}).ToType × ℕ ≃ (Ordinal.omega 1 : Ordinal.{u}).ToType := by
  have hcard : #((Ordinal.omega 1 : Ordinal.{u}).ToType × ULift.{u} ℕ) =
      #(Ordinal.omega 1 : Ordinal.{u}).ToType := by
    simp only [Cardinal.mk_prod, Cardinal.lift_id, Ordinal.mk_omegaOneToType,
      Cardinal.mk_uLift, Cardinal.mk_nat, Cardinal.lift_aleph0]
    exact Cardinal.mul_eq_left (Cardinal.aleph0_le_aleph 1) (Cardinal.aleph0_le_aleph 1)
      Cardinal.aleph0_pos.ne'
  exact (Equiv.prodCongr (Equiv.refl _) Equiv.ulift.symm).trans
    (Classical.choice (Cardinal.eq.mp hcard))

private noncomputable def extendBlockCond (p : FnOmegaOneTwo.{u})
    (B : Set (Ordinal.omega 1 : Ordinal.{u}).ToType) (hB : B.Countable)
    (val : (Ordinal.omega 1 : Ordinal.{u}).ToType → ℕ → Bool) : FnOmegaOneTwo.{u} where
  toPFun ξ :=
    ⟨ξ ∈ p.toPFun.Dom ∨ (blockCodeEquiv.{u}.symm ξ).1 ∈ B, fun hmem ↦ by
      classical
      exact if hp : ξ ∈ p.toPFun.Dom then p.toPFun.fn ξ hp
        else val (blockCodeEquiv.{u}.symm ξ).1 (blockCodeEquiv.{u}.symm ξ).2⟩
  card_dom_lt := by
    let Ω := (Ordinal.omega 1 : Ordinal.{u}).ToType
    have hsub : (PFun.Dom fun ξ : Ω ↦
        (⟨ξ ∈ p.toPFun.Dom ∨ (blockCodeEquiv.{u}.symm ξ).1 ∈ B, fun hmem ↦ by
          classical
          exact if hp : ξ ∈ p.toPFun.Dom then p.toPFun.fn ξ hp
            else val (blockCodeEquiv.{u}.symm ξ).1 (blockCodeEquiv.{u}.symm ξ).2⟩ :
          Part Bool)) ⊆
        p.toPFun.Dom ∪ blockCodeEquiv.{u} '' (B ×ˢ Set.univ) := by
      rintro ξ (hp | hBξ)
      · exact Or.inl hp
      · exact Or.inr ⟨blockCodeEquiv.{u}.symm ξ, ⟨hBξ, trivial⟩,
          blockCodeEquiv.{u}.apply_symm_apply ξ⟩
    have hcnt : (blockCodeEquiv.{u} '' (B ×ˢ (Set.univ : Set ℕ))).Countable :=
      (hB.prod Set.countable_univ).image _
    have hlt_right : #(blockCodeEquiv.{u} '' (B ×ˢ (Set.univ : Set ℕ))) < Cardinal.aleph 1 :=
      (Cardinal.le_aleph0_iff_set_countable.mpr hcnt).trans_lt Cardinal.aleph0_lt_aleph_one
    exact (Cardinal.mk_le_mk_of_subset hsub).trans_lt
      ((Cardinal.mk_union_le _ _).trans_lt
        (Cardinal.add_lt_of_lt (Cardinal.aleph0_le_aleph 1) p.card_dom_lt hlt_right))

private theorem extendBlockCond_le (p : FnOmegaOneTwo.{u})
    (B : Set (Ordinal.omega 1 : Ordinal.{u}).ToType) (hB : B.Countable)
    (val : (Ordinal.omega 1 : Ordinal.{u}).ToType → ℕ → Bool) :
    extendBlockCond p B hB val ≤ p := by
  rw [Forcing.AddPoset.le_iff_exists_dom_subset]
  refine ⟨fun ξ hξ ↦ Or.inl hξ, fun ξ hξ ↦ ?_⟩
  dsimp only [extendBlockCond, PFun.fn]
  exact dite_eq_left_of_eq_true (eq_true hξ)

private theorem mem_dom_extendBlockCond (p : FnOmegaOneTwo.{u})
    {B : Set (Ordinal.omega 1 : Ordinal.{u}).ToType} (hB : B.Countable)
    (val : (Ordinal.omega 1 : Ordinal.{u}).ToType → ℕ → Bool)
    {β : (Ordinal.omega 1 : Ordinal.{u}).ToType} (hβ : β ∈ B) (n : ℕ) :
    blockCodeEquiv.{u} (β, n) ∈ (extendBlockCond p B hB val).toPFun.Dom := by
  change _ ∨ (blockCodeEquiv.{u}.symm (blockCodeEquiv.{u} (β, n))).1 ∈ B
  rw [blockCodeEquiv.{u}.symm_apply_apply]
  exact Or.inr hβ

private theorem fn_extendBlockCond_of_notMem (p : FnOmegaOneTwo.{u})
    {B : Set (Ordinal.omega 1 : Ordinal.{u}).ToType} (hB : B.Countable)
    (val : (Ordinal.omega 1 : Ordinal.{u}).ToType → ℕ → Bool)
    {β : (Ordinal.omega 1 : Ordinal.{u}).ToType} (hβ : β ∈ B) (n : ℕ)
    (hnot : blockCodeEquiv.{u} (β, n) ∉ p.toPFun.Dom) :
    val β n ∈ (extendBlockCond p B hB val).toPFun (blockCodeEquiv.{u} (β, n)) := by
  have hdom := mem_dom_extendBlockCond p hB val hβ n
  refine (Part.get_eq_iff_mem hdom).mp ?_
  dsimp only [extendBlockCond]
  rw [dite_eq_right_of_eq_false (eq_false hnot), blockCodeEquiv.{u}.symm_apply_apply]

/-! ### 3. Section 3, Lemma 8: Ultra-Fréchet Spaces Admit Converging $\omega_1$-Sequences -/

/-- **Section 3, Lemma 8 (`main.tex`, lines 420–535)**: under `ProperForcingAxiom`, if $X$ is a
compact Hausdorff separable space that is not first-countable, remains compact upon forcing with
`FnOmegaOneTwo`, and is ultra-Fréchet both before and after forcing with `FnOmegaOneTwo`, then $X$
contains an injective converging $\omega_1$-sequence. -/
theorem exists_converging_omegaOne_seq_of_ultraFrechet
    (hpfa : Forcing.ProperForcingAxiom.{u})
    (X : Type u) [TopologicalSpace X] [CompactSpace X] [T2Space X] [SeparableSpace X]
    (hnfc : ¬ FirstCountableTopology X)
    (hcomp_forced : Forcing.IsForcedCompact FnOmegaOneTwo.{u} X)
    (huf : IsUltraFrechet X)
    (huf_forced : IsForcedUltraFrechet FnOmegaOneTwo.{u} X) :
    ∃ (s : (Ordinal.omega 1 : Ordinal.{u}).ToType → X) (z : X),
      Function.Injective s ∧ Filter.Tendsto s Filter.atTop (nhds z) := by
  classical
  let Ω := (Ordinal.omega 1 : Ordinal.{u}).ToType
  have : Forcing.IsOmegaClosed FnOmegaOneTwo.{u} := isOmegaClosed_fnOmegaOneTwo_step
  have hex_z : ∃ z : X, ¬ (nhds z).IsCountablyGenerated := by
    by_contra hall
    push Not at hall
    exact hnfc ⟨hall⟩
  obtain ⟨z, hz⟩ := hex_z
  obtain ⟨D, hDcnt, hDdense⟩ := SeparableSpace.exists_countable_dense (α := X)
  have hDinf : D.Infinite := fun hDfin ↦ by
    have hXfin : (Set.univ : Set X).Finite := by
      rw [← hDdense.closure_eq, hDfin.isClosed.closure_eq]
      exact hDfin
    have hz_open : IsOpen ({z} : Set X) := by
      rw [← compl_compl ({z} : Set X)]
      exact (hXfin.subset (Set.subset_univ _)).isClosed.isOpen_compl
    exact hz (isCountablyGenerated_nhds_iff_exists_isOpen_iInter_eq_singleton.mpr
      ⟨fun _ ↦ {z}, fun _ ↦ hz_open, by ext w; simp⟩)
  have : Countable D := hDcnt.to_subtype
  have : Infinite D := hDinf.to_subtype
  have hD_card : #D = #(ULift.{u} ℕ) := by
    have hle : #D ≤ Cardinal.aleph0.{u} := Cardinal.le_aleph0_iff_set_countable.mpr hDcnt
    have hge : Cardinal.aleph0.{u} ≤ #D := Cardinal.aleph0_le_mk_iff.mpr inferInstance
    rw [Cardinal.mk_uLift, Cardinal.mk_nat, Cardinal.lift_aleph0]
    exact le_antisymm hle hge
  let eD : ℕ ≃ D := Equiv.ulift.symm.trans (Classical.choice (Cardinal.eq.mp hD_card)).symm
  let CodesAt : FnOmegaOneTwo.{u} → Ω → Set D → Prop := fun p α C ↦
    ∀ n : ℕ, decide (eD n ∈ C) ∈ p.toPFun (blockCodeEquiv.{u} (α, n))
  have hcode_mono : ∀ {p q : FnOmegaOneTwo.{u}} {α : Ω} {C : Set D},
      q ≤ p → CodesAt p α C → CodesAt q α C :=
    fun hqp hC n ↦ Forcing.AddPoset.mem_of_le hqp (hC n)
  have hcode_compat : ∀ {p₁ p₂ : FnOmegaOneTwo.{u}} {α : Ω} {C₁ C₂ : Set D},
      Forcing.Compat p₁ p₂ → CodesAt p₁ α C₁ → CodesAt p₂ α C₂ → C₁ = C₂ := by
    intro p₁ p₂ α C₁ C₂ hc h₁ h₂
    obtain ⟨r, hr₁, hr₂⟩ := Forcing.compat_iff.mp hc
    ext d
    obtain ⟨n, rfl⟩ := eD.surjective d
    have hdec : decide (eD n ∈ C₁) = decide (eD n ∈ C₂) :=
      Part.mem_unique (Forcing.AddPoset.mem_of_le hr₁ (h₁ n))
        (Forcing.AddPoset.mem_of_le hr₂ (h₂ n))
    exact decide_eq_decide.mp hdec
  have hcode_init : ∀ (α : Ω) (p : FnOmegaOneTwo.{u}),
      ∃ q ≤ p, ∃ f : {β : Ω // β < α} → Set D, ∀ β : {β : Ω // β < α}, CodesAt q β.1 (f β) := by
    intro α p
    have hIio : (Set.Iio α).Countable := Ordinal.countable_Iio_omegaOneToType α
    let q := extendBlockCond p (Set.Iio α) hIio (fun _ _ ↦ false)
    let f : {β : Ω // β < α} → Set D := fun β ↦
      {d : D | q.toPFun.fn _ (mem_dom_extendBlockCond p hIio _ β.2 (eD.symm d)) = true}
    refine ⟨q, extendBlockCond_le p (Set.Iio α) hIio _, f, fun β n ↦ ?_⟩
    have hdom := mem_dom_extendBlockCond p hIio (fun _ _ ↦ false) β.2 n
    have hmem : eD n ∈ f β ↔ q.toPFun.fn _ hdom = true := by
      change q.toPFun.fn _ (mem_dom_extendBlockCond p hIio _ β.2 (eD.symm (eD n))) = true ↔ _
      simp only [eD.symm_apply_apply]
    have hdec_eq : ∀ (inst : Decidable (eD n ∈ f β)),
        @decide (eD n ∈ f β) inst = q.toPFun.fn _ hdom := fun inst ↦ by
      cases hval : q.toPFun.fn _ hdom
      · exact @decide_eq_false _ inst (mt hmem.mp (by simp [hval]))
      · exact @decide_eq_true _ inst (hmem.mpr hval)
    exact (hdec_eq _).symm ▸ Part.get_mem hdom
  have hcode_surj : ∀ (C : Set D) (p : FnOmegaOneTwo.{u}),
      ∃ q ≤ p, ∃ α : Ω, CodesAt q α C := by
    intro C p
    have hdom_cnt : p.toPFun.Dom.Countable :=
      Cardinal.le_aleph0_iff_set_countable.mp (Cardinal.lt_aleph_one_iff.mp p.card_dom_lt)
    let used : Set Ω := Prod.fst '' (blockCodeEquiv.{u}.symm '' p.toPFun.Dom)
    obtain ⟨α, hα⟩ := Ordinal.exists_gt_of_countable_omegaOneToType
      ((hdom_cnt.image blockCodeEquiv.{u}.symm).image Prod.fst)
    have hdisj : ∀ n : ℕ, blockCodeEquiv.{u} (α, n) ∉ p.toPFun.Dom := fun n hmem ↦
      (hα α ⟨(α, n), ⟨blockCodeEquiv.{u} (α, n), hmem,
        blockCodeEquiv.{u}.symm_apply_apply (α, n)⟩, rfl⟩).false
    have hα_cnt : ({α} : Set Ω).Countable := Set.countable_singleton α
    let q := extendBlockCond p {α} hα_cnt (fun _ n ↦ decide (eD n ∈ C))
    refine ⟨q, extendBlockCond_le p {α} hα_cnt _, α, fun n ↦ ?_⟩
    exact fn_extendBlockCond_of_notMem p hα_cnt (fun _ k ↦ decide (eD k ∈ C))
      (Set.mem_singleton α) n (hdisj n)
  let Zset : Set D := {d : D | (d : X) = z}
  have hstep : ∀ (p₁ : FnOmegaOneTwo.{u}) (ℬ : Set (Set D)),
      ℬ.Countable → Zset ∈ ℬ → Set.univ ∈ ℬ →
      (∀ A ∈ ℬ, Aᶜ ∈ ℬ) → (∀ A ∈ ℬ, ∀ B ∈ ℬ, A ∩ B ∈ ℬ) →
      ∃ (p₂ : FnOmegaOneTwo.{u}), p₂ ≤ p₁ ∧ ∃ (a b : Set D) (y : X),
        a.Infinite ∧ b.Infinite ∧ Disjoint a b ∧ y ≠ z ∧
        TendstoCofinite ((Subtype.val : D → X) '' a) z ∧
        TendstoCofinite ((Subtype.val : D → X) '' b) y ∧
        ∀ C ∈ ℬ, ((a ∪ b) ∩ C).Finite ∨ ((a ∪ b) \ C).Finite := by
    intro p₁ ℬ hℬcnt hZmem hℬuniv hℬcompl hℬinter
    let 𝒪 : Set (Set X) :=
      ((fun A : Set D ↦ (closure ((Subtype.val : D → X) '' A))ᶜ) ''
        {A ∈ ℬ | z ∉ closure ((Subtype.val : D → X) '' A)}) ∪
      ((fun d : D ↦ ({(d : X)} : Set X)ᶜ) '' {d : D | (d : X) ≠ z})
    have h𝒪cnt : 𝒪.Countable :=
      ((hℬcnt.mono (Set.sep_subset _ _)).image _).union ((Set.to_countable _).image _)
    have h𝒪open : ∀ U ∈ 𝒪, IsOpen U := by
      rintro U (⟨A, _, rfl⟩ | ⟨d, _, rfl⟩)
      · exact isClosed_closure.isOpen_compl
      · exact isClosed_singleton.isOpen_compl
    have h𝒪mem : ∀ U ∈ 𝒪, z ∈ U := by
      rintro U (⟨A, hA, rfl⟩ | ⟨d, hd, rfl⟩)
      · exact hA.2
      · exact fun h ↦ hd (Set.mem_singleton_iff.mp h).symm
    have hex_y : ∃ y : X, y ≠ z ∧ ∀ U ∈ 𝒪, y ∈ U := by
      by_contra hnone
      push Not at hnone
      rcases 𝒪.eq_empty_or_nonempty with h𝒪e | h𝒪ne
      · have hXsub : ∀ w : X, w = z := fun w ↦ by
          by_contra hwz
          obtain ⟨U, V, hUo, _, hwU, hzV, hdisj⟩ := t2_separation hwz
          obtain ⟨d, hdU, hdD⟩ := hDdense.inter_open_nonempty U hUo ⟨w, hwU⟩
          have hdz : d ≠ z := fun h ↦ Set.disjoint_left.mp hdisj hdU (h ▸ hzV)
          have hmem : ({d} : Set X)ᶜ ∈ 𝒪 := Or.inr ⟨⟨d, hdD⟩, hdz, rfl⟩
          rw [h𝒪e] at hmem
          exact hmem
        exact hz (isCountablyGenerated_nhds_iff_exists_isOpen_iInter_eq_singleton.mpr
          ⟨fun _ ↦ Set.univ, fun _ ↦ isOpen_univ, by ext w; simp [hXsub w]⟩)
      · obtain ⟨e, he⟩ := h𝒪cnt.exists_eq_range h𝒪ne
        have hEq : (⋂ n : ℕ, e n) = {z} := by
          ext w
          simp only [Set.mem_iInter, Set.mem_singleton_iff]
          refine ⟨fun hw ↦ ?_, fun hw n ↦ hw ▸ h𝒪mem (e n) (he ▸ Set.mem_range_self n)⟩
          by_contra hwz
          obtain ⟨U, hU𝒪, hwU⟩ := hnone w hwz
          rw [he] at hU𝒪
          obtain ⟨n, rfl⟩ := hU𝒪
          exact hwU (hw n)
        exact hz (isCountablyGenerated_nhds_iff_exists_isOpen_iInter_eq_singleton.mpr
          ⟨e, fun n ↦ h𝒪open (e n) (he ▸ Set.mem_range_self n), hEq⟩)
    obtain ⟨y, hyz, hy𝒪⟩ := hex_y
    have hy_notD : y ∉ D := fun hyD ↦
      hy𝒪 ({y}ᶜ) (Or.inr ⟨⟨y, hyD⟩, hyz, rfl⟩) rfl
    have hy_imp_z : ∀ A ∈ ℬ, y ∈ closure ((Subtype.val : D → X) '' A) →
        z ∈ closure ((Subtype.val : D → X) '' A) := fun A hA hycl ↦ by
      by_contra hzcl
      exact hy𝒪 _ (Or.inl ⟨A, ⟨hA, hzcl⟩, rfl⟩) hycl
    have hFy_neBot : (Filter.comap (Subtype.val : D → X) (nhds y)).NeBot := by
      rw [Filter.comap_neBot_iff]
      intro V hV
      obtain ⟨U, hUV, hUo, hyU⟩ := mem_nhds_iff.mp hV
      obtain ⟨d, hdU, hdD⟩ := hDdense.inter_open_nonempty U hUo ⟨y, hyU⟩
      exact ⟨⟨d, hdD⟩, hUV hdU⟩
    let 𝒰₃ : Ultrafilter D := Ultrafilter.of (Filter.comap (Subtype.val : D → X) (nhds y))
    have h𝒰₃_lim : Filter.Tendsto (Subtype.val : D → X) (𝒰₃ : Filter D) (nhds y) :=
      Filter.tendsto_iff_comap.mpr (Ultrafilter.of_le _)
    have h𝒰₃_free : (𝒰₃ : Filter D) ≤ Filter.cofinite := by
      intro S hS
      have hfin : (Sᶜ).Finite := Filter.mem_cofinite.mp hS
      have hopen : IsOpen ((Subtype.val : D → X) '' Sᶜ)ᶜ :=
        (hfin.image (Subtype.val : D → X)).isClosed.isOpen_compl
      have hy_mem : y ∈ ((Subtype.val : D → X) '' Sᶜ)ᶜ := by
        rintro ⟨d, -, hdy⟩
        exact hy_notD (hdy ▸ d.2)
      refine Filter.mem_of_superset (h𝒰₃_lim (hopen.mem_nhds hy_mem)) fun d hd ↦ ?_
      by_contra hdnot
      exact hd ⟨d, hdnot, rfl⟩
    let 𝒰₁ : Set (Set D) := {A ∈ ℬ | A ∈ 𝒰₃}
    have h𝒰₁cnt : 𝒰₁.Countable := hℬcnt.mono (Set.sep_subset _ _)
    have h𝒰₁_zcl : ∀ A ∈ 𝒰₁, z ∈ closure ((Subtype.val : D → X) '' A) := fun A hA ↦ by
      refine hy_imp_z A hA.1 (mem_closure_iff.mpr fun V hVo hyV ↦ ?_)
      obtain ⟨d, hdA, hdV⟩ := Ultrafilter.nonempty_of_mem
        (Filter.inter_mem hA.2 (h𝒰₃_lim (hVo.mem_nhds hyV)))
      exact ⟨(d : X), hdV, d, hdA, rfl⟩
    have hZcompl_mem : Zsetᶜ ∈ 𝒰₁ := by
      refine ⟨hℬcompl Zset hZmem, ?_⟩
      rcases 𝒰₃.mem_or_compl_mem Zset with hZ | hZc
      · exfalso
        have hdisj : (Zset ∩ (Subtype.val : D → X) ⁻¹' ({z}ᶜ : Set X)) = ∅ := by
          ext d; simp [Zset]
        exact 𝒰₃.empty_notMem (hdisj ▸
          Filter.inter_mem hZ (h𝒰₃_lim (isClosed_singleton.isOpen_compl.mem_nhds hyz)))
      · exact hZc
    let 𝒢₂ : Filter D :=
      Filter.generate 𝒰₁ ⊓ Filter.comap (Subtype.val : D → X) (nhds z) ⊓ Filter.cofinite
    have h𝒢₂_neBot : 𝒢₂.NeBot := by
      have hgen_sub : ∀ S ∈ Filter.generate 𝒰₁, ∃ A ∈ 𝒰₁, A ⊆ S := fun S hS ↦ by
        induction hS with
        | @basic s hs => exact ⟨s, hs, subset_rfl⟩
        | univ => exact ⟨Set.univ, ⟨hℬuniv, Filter.univ_mem⟩, subset_rfl⟩
        | @superset s t _ hst ih =>
          obtain ⟨A, hA, hAs⟩ := ih
          exact ⟨A, hA, hAs.trans hst⟩
        | @inter s t _ _ ih₁ ih₂ =>
          obtain ⟨A₁, hA₁, h₁⟩ := ih₁
          obtain ⟨A₂, hA₂, h₂⟩ := ih₂
          exact ⟨A₁ ∩ A₂, ⟨hℬinter A₁ hA₁.1 A₂ hA₂.1, Filter.inter_mem hA₁.2 hA₂.2⟩,
            Set.inter_subset_inter h₁ h₂⟩
      rw [Filter.neBot_iff]
      intro hbot
      have hempty : (∅ : Set D) ∈ 𝒢₂ := hbot ▸ Filter.mem_bot
      obtain ⟨S₁, hS₁, S₃, hS₃, hEq₁⟩ := Filter.mem_inf_iff.mp hempty
      obtain ⟨S₀, hS₀, S₂, hS₂, hEq₀⟩ := Filter.mem_inf_iff.mp hS₁
      obtain ⟨A, hA, hAS₀⟩ := hgen_sub S₀ hS₀
      obtain ⟨V, hVnhds, hVS₂⟩ := Filter.mem_comap.mp hS₂
      obtain ⟨U, hUV, hUo, hzU⟩ := mem_nhds_iff.mp hVnhds
      have hfin : (S₃ᶜ).Finite := Filter.mem_cofinite.mp hS₃
      let A' : Set D := A ∩ Zsetᶜ
      have hA'mem : A' ∈ 𝒰₁ :=
        ⟨hℬinter A hA.1 Zsetᶜ hZcompl_mem.1, Filter.inter_mem hA.2 hZcompl_mem.2⟩
      let F' : Set D := S₃ᶜ \ Zset
      have hF'cl : IsClosed ((Subtype.val : D → X) '' F') :=
        ((hfin.subset Set.sdiff_subset).image (Subtype.val : D → X)).isClosed
      have hz_notF' : z ∉ (Subtype.val : D → X) '' F' := by
        rintro ⟨d, ⟨_, hdnotZ⟩, hdz⟩
        exact hdnotZ hdz
      obtain ⟨w, ⟨hwU, hw_notF'⟩, ⟨d, ⟨hdA, hdnotZ⟩, rfl⟩⟩ :=
        mem_closure_iff.mp (h𝒰₁_zcl A' hA'mem) _ (hUo.sdiff hF'cl) ⟨hzU, hz_notF'⟩
      have hdS₃ : d ∈ S₃ := by
        by_contra hdnotS₃
        exact hw_notF' ⟨d, ⟨hdnotS₃, hdnotZ⟩, rfl⟩
      have hdS₁ : d ∈ S₁ := hEq₀.symm ▸ ⟨hAS₀ hdA, hVS₂ (hUV hwU)⟩
      have hdEmpty : d ∈ (∅ : Set D) := hEq₁.symm ▸ ⟨hdS₁, hdS₃⟩
      exact hdEmpty
    let 𝒰₂ : Ultrafilter D := Ultrafilter.of 𝒢₂
    have h𝒰₂_le : (𝒰₂ : Filter D) ≤ 𝒢₂ := Ultrafilter.of_le 𝒢₂
    have h𝒰₂_gen : ∀ A ∈ 𝒰₁, A ∈ 𝒰₂ := fun A hA ↦
      h𝒰₂_le (Filter.mem_inf_of_left (Filter.mem_inf_of_left (Filter.mem_generate_of_mem hA)))
    have h𝒰₂_lim : Filter.Tendsto (Subtype.val : D → X) (𝒰₂ : Filter D) (nhds z) :=
      Filter.tendsto_iff_comap.mpr (h𝒰₂_le.trans (inf_le_left.trans inf_le_right))
    have h𝒰₂_free : (𝒰₂ : Filter D) ≤ Filter.cofinite := h𝒰₂_le.trans inf_le_right
    obtain ⟨𝒰₂', h𝒰₂'cnt, h𝒰₂'sub, h𝒰₂'conv⟩ :=
      (isUltraFrechet_iff.mp huf).2 D hDcnt 𝒰₂ h𝒰₂_free ⟨z, h𝒰₂_lim⟩
    let ℱ₃ : Filter D := 𝒰₃
    let u₃ : Set D → Forcing.RegularOpenAlgebra FnOmegaOneTwo.{u} :=
      fun A ↦ if A ∈ ℱ₃ then ⊤ else ⊥
    have hu₃ : IsForcedFreeConvUltrafilter p₁ u₃ := by
      refine isForcedFreeConvUltrafilter_of_isForcedCompact hcomp_forced p₁ u₃ ?_ ?_ ?_ ?_
      · dsimp only [u₃]
        rw [ite_eq_left Filter.univ_mem]
        exact le_top
      · intro F hF
        have hnot : F ∉ ℱ₃ := fun hmem ↦
          𝒰₃.empty_notMem (by simpa using Filter.inter_mem hmem (h𝒰₃_free hF.compl_mem_cofinite))
        dsimp only [u₃]
        rw [ite_eq_right hnot, inf_bot_eq]
      · intro A₁ A₂
        dsimp only [u₃]
        by_cases h₁ : A₁ ∈ ℱ₃ <;> by_cases h₂ : A₂ ∈ ℱ₃
        · rw [ite_eq_left (Filter.inter_mem h₁ h₂), ite_eq_left h₁, ite_eq_left h₂]
          simp
        · have hnot : A₁ ∩ A₂ ∉ ℱ₃ := fun h ↦ h₂ (Filter.mem_of_superset h Set.inter_subset_right)
          rw [ite_eq_right hnot, ite_eq_left h₁, ite_eq_right h₂]
          simp
        · have hnot : A₁ ∩ A₂ ∉ ℱ₃ := fun h ↦ h₁ (Filter.mem_of_superset h Set.inter_subset_left)
          rw [ite_eq_right hnot, ite_eq_right h₁, ite_eq_left h₂]
          simp
        · have hnot : A₁ ∩ A₂ ∉ ℱ₃ := fun h ↦ h₁ (Filter.mem_of_superset h Set.inter_subset_left)
          rw [ite_eq_right hnot, ite_eq_right h₁, ite_eq_right h₂]
          simp
      · intro A
        dsimp only [u₃]
        rcases 𝒰₃.mem_or_compl_mem A with hA | hAc
        · have hA' : A ∈ ℱ₃ := hA
          rw [ite_eq_left hA', top_sup_eq]
          exact le_top
        · have hAc' : Aᶜ ∈ ℱ₃ := hAc
          rw [ite_eq_left hAc', sup_top_eq]
          exact le_top
    obtain ⟨p₂, hp₂p₁, 𝒰₃', h𝒰₃'cnt, h𝒰₃'forced, h𝒰₃'conv⟩ :=
      (isForcedUltraFrechet_iff.mp huf_forced).2 D hDcnt p₁ u₃ hu₃
    have h𝒰₃'sub : ∀ A ∈ 𝒰₃', A ∈ 𝒰₃ := fun A hA ↦ by
      change A ∈ ℱ₃
      by_contra hnot
      have hle : Forcing.toRegularOpen p₂ ≤ ⊥ := by
        have h := h𝒰₃'forced A hA
        dsimp only [u₃] at h
        rwa [ite_eq_right hnot] at h
      exact Forcing.toRegularOpen_ne_bot p₂ (le_bot_iff.mp hle)
    obtain ⟨a, ha_inf, ha_pi⟩ :=
      exists_infinite_isPseudointersection_of_countable_ultrafilter 𝒰₂ h𝒰₂_free
        (h𝒰₂'cnt.union h𝒰₁cnt)
        (fun A hA ↦ hA.elim (h𝒰₂'sub A) (h𝒰₂_gen A))
    obtain ⟨b', hb'_inf, hb'_pi⟩ :=
      exists_infinite_isPseudointersection_of_countable_ultrafilter 𝒰₃ h𝒰₃_free
        (h𝒰₃'cnt.union h𝒰₁cnt)
        (fun A hA ↦ hA.elim (h𝒰₃'sub A) fun h ↦ h.2)
    have ha_lim : TendstoCofinite ((Subtype.val : D → X) '' a) z :=
      tendstoCofinite_of_isPseudointersection h𝒰₂_free h𝒰₂_lim h𝒰₂'cnt h𝒰₂'sub h𝒰₂'conv
        ha_inf (ha_pi.mono Set.subset_union_left subset_rfl)
    have hb'_lim : TendstoCofinite ((Subtype.val : D → X) '' b') y :=
      tendstoCofinite_of_isPseudointersection h𝒰₃_free h𝒰₃_lim h𝒰₃'cnt h𝒰₃'sub h𝒰₃'conv
        hb'_inf (hb'_pi.mono Set.subset_union_left subset_rfl)
    have hinter_fin : (a ∩ b').Finite :=
      ((ha_lim.finite_inter_of_ne hb'_lim (Ne.symm hyz)).preimage
        Subtype.val_injective.injOn).subset fun d ⟨hda, hdb⟩ ↦ ⟨⟨d, hda, rfl⟩, ⟨d, hdb, rfl⟩⟩
    let b : Set D := b' \ a
    have hb_inf : b.Infinite := by
      have heq : b = b' \ (a ∩ b') := Set.ext fun d ↦
        ⟨fun ⟨hdb, hda⟩ ↦ ⟨hdb, fun h ↦ hda h.1⟩,
         fun ⟨hdb, h⟩ ↦ ⟨hdb, fun hda ↦ h ⟨hda, hdb⟩⟩⟩
      exact heq ▸ hb'_inf.sdiff hinter_fin
    have hdisj : Disjoint a b := Set.disjoint_left.mpr fun _ hda hdb ↦ hdb.2 hda
    have hb_lim : TendstoCofinite ((Subtype.val : D → X) '' b) y :=
      hb'_lim.mono_subset (Set.image_mono Set.sdiff_subset)
    refine ⟨p₂, hp₂p₁, a, b, y, ha_inf, hb_inf, hdisj, hyz, ha_lim, hb_lim, fun C hCℬ ↦ ?_⟩
    rcases 𝒰₃.mem_or_compl_mem C with hC | hCc
    · refine Or.inr ?_
      rw [Set.union_sdiff_distrib]
      exact (isPseudointersection_iff.mp ha_pi C (Or.inr ⟨hCℬ, hC⟩)).union
        ((isPseudointersection_iff.mp hb'_pi C (Or.inr ⟨hCℬ, hC⟩)).subset
          (Set.sdiff_subset_sdiff_left Set.sdiff_subset))
    · refine Or.inl ?_
      have hCc_mem : Cᶜ ∈ 𝒰₁ := ⟨hℬcompl C hCℬ, hCc⟩
      have heq : (a ∪ b) ∩ C = (a \ Cᶜ) ∪ (b \ Cᶜ) := Set.ext fun d ↦
        ⟨fun ⟨hdab, hdC⟩ ↦ hdab.elim (fun hda ↦ Or.inl ⟨hda, fun hnot ↦ hnot hdC⟩)
          (fun hdb ↦ Or.inr ⟨hdb, fun hnot ↦ hnot hdC⟩),
         fun h ↦ h.elim (fun ⟨hda, hnot⟩ ↦ ⟨Or.inl hda, by_contra fun hdC ↦ hnot hdC⟩)
          (fun ⟨hdb, hnot⟩ ↦ ⟨Or.inr hdb, by_contra fun hdC ↦ hnot hdC⟩)⟩
      exact heq ▸ (isPseudointersection_iff.mp ha_pi Cᶜ (Or.inr hCc_mem)).union
        ((isPseudointersection_iff.mp hb'_pi Cᶜ (Or.inr hCc_mem)).subset
          (Set.sdiff_subset_sdiff_left Set.sdiff_subset))
  let DecidesStage : Ω → FnOmegaOneTwo.{u} → Set D → Set D → X → Prop :=
    fun α r a b y ↦
      a.Infinite ∧ b.Infinite ∧ Disjoint a b ∧ y ≠ z ∧
        TendstoCofinite ((Subtype.val : D → X) '' a) z ∧
        TendstoCofinite ((Subtype.val : D → X) '' b) y ∧
        ∃ f : {β : Ω // β < α} → Set D,
          (∀ β : {β : Ω // β < α}, CodesAt r β.1 (f β)) ∧
          ∀ β : {β : Ω // β < α}, ((a ∪ b) ∩ f β).Finite ∨ ((a ∪ b) \ f β).Finite
  let StageSet : Ω → Set FnOmegaOneTwo.{u} :=
    fun α ↦ {r : FnOmegaOneTwo.{u} | ∃ a b y, DecidesStage α r a b y}
  have hStage_dense : ∀ α : Ω, Forcing.IsDense (StageSet α) := fun α p₀ ↦ by
    obtain ⟨p₁, hp₁p₀, f, hf_code⟩ := hcode_init α p₀
    have : Countable {β : Ω // β < α} := (Ordinal.countable_Iio_omegaOneToType α).to_subtype
    obtain ⟨ℬ, hℬcnt, hℬ₀sub, hℬuniv, hℬcompl, hℬinter⟩ :=
      exists_countable_booleanClosure ((Set.countable_range f).insert Zset)
    obtain ⟨p₂, hp₂p₁, a, b, y, ha_inf, hb_inf, hdisj, hyz, ha_lim, hb_lim, hℬ⟩ :=
      hstep p₁ ℬ hℬcnt (hℬ₀sub (Set.mem_insert _ _)) hℬuniv hℬcompl hℬinter
    refine ⟨p₂, hp₂p₁.trans hp₁p₀, a, b, y, ha_inf, hb_inf, hdisj, hyz, ha_lim, hb_lim, f,
      fun β ↦ hcode_mono hp₂p₁ (hf_code β),
      fun β ↦ hℬ (f β) (hℬ₀sub (Set.mem_insert_of_mem _ ⟨β, rfl⟩))⟩
  choose M hM_sub hM_max using fun α : Ω ↦ (hStage_dense α).exists_maxAntichain_subset
  choose a_r b_r y_r h_r using fun (α : Ω) (r : M α) ↦ hM_sub α r.2
  let bvA : Ω → ℕ → Forcing.RegularOpenAlgebra FnOmegaOneTwo.{u} :=
    fun α n ↦ ⨆ (r : M α) (_ : eD n ∈ a_r α r), Forcing.toRegularOpen r.1
  let bvB : Ω → ℕ → Forcing.RegularOpenAlgebra FnOmegaOneTwo.{u} :=
    fun α n ↦ ⨆ (r : M α) (_ : eD n ∈ b_r α r), Forcing.toRegularOpen r.1
  have hM_anti : ∀ α : Ω, IsAntichain Forcing.Compat (M α) :=
    fun α ↦ (Forcing.isMaxAntichain_compat_iff.mp (hM_max α)).1
  have hM_pre : ∀ α : Ω, Forcing.IsPredense (M α) :=
    fun α ↦ (Forcing.isMaxAntichain_compat_iff.mp (hM_max α)).2
  have hdisjBV : ∀ (α : Ω) (n : ℕ), bvA α n ⊓ bvB α n = ⊥ := fun α n ↦ by
    dsimp only [bvA, bvB]
    rw [iSup_inf_eq, iSup_eq_bot]
    intro r₁
    rw [iSup_inf_eq, iSup_eq_bot]
    intro hr₁
    rw [inf_iSup_eq, iSup_eq_bot]
    intro r₂
    rw [inf_iSup_eq, iSup_eq_bot]
    intro hr₂
    by_cases hrr : r₁ = r₂
    · subst hrr
      exact False.elim (Set.disjoint_left.mp (h_r α r₁).2.2.1 hr₁ hr₂)
    · exact Forcing.toRegularOpen_inf_eq_bot_iff.mpr
        (Forcing.isAntichain_compat_iff.mp (hM_anti α) r₁.2 r₂.2 (Subtype.coe_ne_coe.mpr hrr))
  have hnonsepBV : ∀ c : ℕ → ℕ → Forcing.RegularOpenAlgebra FnOmegaOneTwo.{u},
      Forcing.bvModFiniteSeparates bvA bvB c = ⊥ := fun c ↦ by
    by_contra hne_bot
    obtain ⟨p₀, hp₀⟩ := Forcing.exists_toRegularOpen_le hne_bot
    obtain ⟨ePair, hePair⟩ := exists_surjective_nat (ℕ × ℕ)
    let Rc : ℕ → FnOmegaOneTwo.{u} → Bool → Prop := fun m q b ↦
      if b then Forcing.toRegularOpen q ≤ c (ePair m).1 (ePair m).2
      else Forcing.toRegularOpen q ⊓ c (ePair m).1 (ePair m).2 = ⊥
    have hRc_persist : ∀ m {p q : FnOmegaOneTwo.{u}} {b : Bool}, q ≤ p → Rc m p b → Rc m q b := by
      intro m p q b hqp hR
      cases b
      · dsimp only [Rc] at hR ⊢
        simpa only [Bool.false_eq_true, ↓reduceIte] using
          le_bot_iff.mp ((inf_le_inf_right _ (Forcing.toRegularOpen.monotone hqp)).trans_eq
            (by simpa only [Bool.false_eq_true, ↓reduceIte] using hR))
      · dsimp only [Rc] at hR ⊢
        simpa only [↓reduceIte] using
          (Forcing.toRegularOpen.monotone hqp).trans (by simpa only [↓reduceIte] using hR)
    have hRc_dense : ∀ m (p : FnOmegaOneTwo.{u}), ∃ q ≤ p, ∃ b : Bool, Rc m q b := by
      intro m p
      by_cases hbot : Forcing.toRegularOpen p ⊓ c (ePair m).1 (ePair m).2 = ⊥
      · refine ⟨p, le_rfl, false, ?_⟩
        dsimp only [Rc]
        simpa only [Bool.false_eq_true, ↓reduceIte] using hbot
      · obtain ⟨q₀, hq₀⟩ := Forcing.exists_toRegularOpen_le hbot
        obtain ⟨q, hqq₀, hqp⟩ := Forcing.compat_iff.mp
          (Forcing.toRegularOpen_le_iff.mp (hq₀.trans inf_le_left) q₀ le_rfl)
        refine ⟨q, hqp, true, ?_⟩
        dsimp only [Rc]
        simpa only [↓reduceIte] using
          (Forcing.toRegularOpen.monotone hqq₀).trans (hq₀.trans inf_le_right)
    obtain ⟨p₁, hp₁p₀, bSeq, hbSeq⟩ :=
      Forcing.exists_ground_seq_of_isOmegaClosed Rc hRc_persist hRc_dense p₀
    let C : ℕ → Set D := fun k ↦
      {d : D | bSeq (hePair (k, eD.symm d)).choose = true}
    have hC_mem : ∀ k n : ℕ, eD n ∈ C k → Forcing.toRegularOpen p₁ ≤ c k n := by
      intro k n hmem
      have hm_eq := (hePair (k, n)).choose_spec
      have hb_true : bSeq (hePair (k, n)).choose = true := by
        change bSeq (hePair (k, eD.symm (eD n))).choose = true at hmem
        rwa [eD.symm_apply_apply] at hmem
      have hR := hbSeq (hePair (k, n)).choose
      dsimp only [Rc] at hR
      rw [hb_true] at hR
      simpa only [↓reduceIte, hm_eq] using hR
    have hC_notMem : ∀ k n : ℕ, eD n ∉ C k → Forcing.toRegularOpen p₁ ⊓ c k n = ⊥ := by
      intro k n hnot
      have hm_eq := (hePair (k, n)).choose_spec
      have hb_ne : bSeq (hePair (k, n)).choose ≠ true := by
        change bSeq (hePair (k, eD.symm (eD n))).choose ≠ true at hnot
        rwa [eD.symm_apply_apply] at hnot
      have hb_false : bSeq (hePair (k, n)).choose = false :=
        Bool.eq_false_iff.mpr hb_ne
      have hR := hbSeq (hePair (k, n)).choose
      dsimp only [Rc] at hR
      rw [hb_false] at hR
      simpa only [Bool.false_eq_true, ↓reduceIte, hm_eq] using hR
    obtain ⟨p₂, hp₂p₁, βSeq, hβSeq⟩ := Forcing.exists_ground_seq_of_isOmegaClosed
      (Y := fun _ ↦ Ω) (fun k q α ↦ CodesAt q α (C k))
      (fun _ {_ _} {_} hqp hcode ↦ hcode_mono hqp hcode)
      (fun k p ↦ hcode_surj (C k) p) p₁
    obtain ⟨α, hα_gt⟩ :=
      Ordinal.exists_gt_of_countable_omegaOneToType (Set.countable_range βSeq)
    obtain ⟨r_mem, hrM, hcompat_p₂⟩ := Forcing.isPredense_iff.mp (hM_pre α) p₂
    obtain ⟨p₃, hp₃p₂, hp₃r⟩ := Forcing.compat_iff.mp hcompat_p₂
    let r : M α := ⟨r_mem, hrM⟩
    obtain ⟨f_α, hf_α_code, hf_α_dichot⟩ := (h_r α r).2.2.2.2.2.2
    have hC_dichot : ∀ k : ℕ,
        ((a_r α r ∪ b_r α r) ∩ C k).Finite ∨ ((a_r α r ∪ b_r α r) \ C k).Finite := fun k ↦ by
      let γ : {γ : Ω // γ < α} := ⟨βSeq k, hα_gt _ ⟨k, rfl⟩⟩
      have hf_eq : f_α γ = C k := hcode_compat hcompat_p₂.symm (hf_α_code γ) (hβSeq k)
      exact hf_eq ▸ hf_α_dichot γ
    have hp₃_sep : Forcing.toRegularOpen p₃ ≤
        ⨆ k : ℕ, (⨆ N : ℕ, ⨅ n ≥ N, bvA α n ⇨ c k n) ⊓
          (⨆ N : ℕ, ⨅ n ≥ N, bvB α n ⇨ (c k n)ᶜ) := by
      have hle_p₀ : Forcing.toRegularOpen p₃ ≤ Forcing.toRegularOpen p₀ :=
        Forcing.toRegularOpen.monotone (hp₃p₂.trans (hp₂p₁.trans hp₁p₀))
      refine (hle_p₀.trans hp₀).trans ?_
      rw [Forcing.bvModFiniteSeparates_def]
      exact sInf_le ⟨α, rfl⟩
    have hex_k : ∃ (k N₁ N₂ : ℕ),
        Forcing.toRegularOpen p₃ ⊓ (⨅ n ≥ N₁, bvA α n ⇨ c k n) ⊓
          (⨅ n ≥ N₂, bvB α n ⇨ (c k n)ᶜ) ≠ ⊥ := by
      by_contra! hall
      have hbot : Forcing.toRegularOpen p₃ = ⊥ := by
        refine le_bot_iff.mp ((le_inf le_rfl hp₃_sep).trans ?_)
        rw [inf_iSup_eq]
        refine iSup_le fun k ↦ ?_
        rw [inf_inf_distrib_left]
        calc
          (Forcing.toRegularOpen p₃ ⊓ ⨆ N₁ : ℕ, ⨅ n ≥ N₁, bvA α n ⇨ c k n) ⊓
              (Forcing.toRegularOpen p₃ ⊓ ⨆ N₂ : ℕ, ⨅ n ≥ N₂, bvB α n ⇨ (c k n)ᶜ)
              ≤ (⨆ N₁ : ℕ, Forcing.toRegularOpen p₃ ⊓ ⨅ n ≥ N₁, bvA α n ⇨ c k n) ⊓
                  (⨆ N₂ : ℕ, ⨅ n ≥ N₂, bvB α n ⇨ (c k n)ᶜ) :=
            inf_le_inf (by rw [inf_iSup_eq]) inf_le_right
          _ ≤ ⊥ := by
            rw [iSup_inf_eq]
            refine iSup_le fun N₁ ↦ ?_
            rw [inf_iSup_eq]
            exact iSup_le fun N₂ ↦ (hall k N₁ N₂).le
      exact Forcing.toRegularOpen_ne_bot p₃ hbot
    obtain ⟨k, N₁, N₂, hw_ne⟩ := hex_k
    let w := Forcing.toRegularOpen p₃ ⊓ (⨅ n ≥ N₁, bvA α n ⇨ c k n) ⊓
      (⨅ n ≥ N₂, bvB α n ⇨ (c k n)ᶜ)
    have hw_p₁ : w ≤ Forcing.toRegularOpen p₁ :=
      (inf_le_left.trans inf_le_left).trans
        (Forcing.toRegularOpen.monotone (hp₃p₂.trans hp₂p₁))
    have hw_r : w ≤ Forcing.toRegularOpen r.1 :=
      (inf_le_left.trans inf_le_left).trans (Forcing.toRegularOpen.monotone hp₃r)
    rcases hC_dichot k with hfin_inter | hfin_diff
    · have ha_pre_inf : (eD ⁻¹' a_r α r).Infinite :=
        eD.image_symm_eq_preimage _ ▸ (h_r α r).1.image eD.symm.injective.injOn
      have hbad_fin : ((eD ⁻¹' (a_r α r ∩ C k)) ∪ Set.Iio N₁).Finite :=
        ((hfin_inter.subset (Set.inter_subset_inter_left _ Set.subset_union_left)).preimage
          eD.injective.injOn).union (Set.finite_lt_nat N₁)
      obtain ⟨n, hn_a, hn_not⟩ := (ha_pre_inf.sdiff hbad_fin).nonempty
      have hn_notC : eD n ∉ C k := fun hC ↦ hn_not (Or.inl ⟨hn_a, hC⟩)
      have hn_ge : N₁ ≤ n := le_of_not_gt fun hlt ↦ hn_not (Or.inr hlt)
      have hw_bvA : w ≤ bvA α n :=
        hw_r.trans (le_iSup₂_of_le r hn_a le_rfl)
      have hw_imp : w ≤ bvA α n ⇨ c k n :=
        (inf_le_left.trans inf_le_right).trans (iInf₂_le n hn_ge)
      have hw_ckn : w ≤ c k n := (le_inf hw_bvA hw_imp).trans inf_himp_le
      exact hw_ne (le_bot_iff.mp ((le_inf hw_p₁ hw_ckn).trans_eq (hC_notMem k n hn_notC)))
    · have hb_pre_inf : (eD ⁻¹' b_r α r).Infinite :=
        eD.image_symm_eq_preimage _ ▸ (h_r α r).2.1.image eD.symm.injective.injOn
      have hbad_fin : ((eD ⁻¹' (b_r α r \ C k)) ∪ Set.Iio N₂).Finite :=
        ((hfin_diff.subset (Set.sdiff_subset_sdiff_left Set.subset_union_right)).preimage
          eD.injective.injOn).union (Set.finite_lt_nat N₂)
      obtain ⟨n, hn_b, hn_not⟩ := (hb_pre_inf.sdiff hbad_fin).nonempty
      have hn_memC : eD n ∈ C k := by_contra fun hnC ↦ hn_not (Or.inl ⟨hn_b, hnC⟩)
      have hn_ge : N₂ ≤ n := le_of_not_gt fun hlt ↦ hn_not (Or.inr hlt)
      have hw_bvB : w ≤ bvB α n :=
        hw_r.trans (le_iSup₂_of_le r hn_b le_rfl)
      have hw_imp : w ≤ bvB α n ⇨ (c k n)ᶜ :=
        inf_le_right.trans (iInf₂_le n hn_ge)
      have hw_cknc : w ≤ (c k n)ᶜ := (le_inf hw_bvB hw_imp).trans inf_himp_le
      have hw_ckn : w ≤ c k n := hw_p₁.trans (hC_mem k n hn_memC)
      exact hw_ne (le_bot_iff.mp ((le_inf hw_ckn hw_cknc).trans_eq inf_compl_eq_bot))
  obtain ⟨Q, iPre, iTop, F, J, hprop, hcof, hcross⟩ :=
    Forcing.todorcevic_exists_proper_twoStep_crossIntersecting
      FnOmegaOneTwo.{u} bvA bvB hdisjBV hnonsepBV
  let _ := iPre
  let _ := iTop
  let _ := hprop
  let emb := (Forcing.TwoStep.isCompleteEmbedding_inl F).regularOpenHom
  let D_mem : Ω → Set (Forcing.TwoStep F) := fun α ↦
    {t : Forcing.TwoStep F | ∃ r : M α, t.fst ≤ r.1}
  let D_cof : Ω → Set (Forcing.TwoStep F) := fun γ ↦
    {t : Forcing.TwoStep F | ∃ α ≥ γ, Forcing.toRegularOpen t ≤ J α}
  let D_cross : Ω × Ω → Set (Forcing.TwoStep F) := fun p ↦
    {t : Forcing.TwoStep F | p.1 = p.2 ∨ Forcing.toRegularOpen t ≤ (J p.1 ⊓ J p.2)ᶜ ∨
      ∃ n : ℕ, Forcing.toRegularOpen t ≤
        emb ((bvA p.1 n ⊓ bvB p.2 n) ⊔ (bvA p.2 n ⊓ bvB p.1 n))}
  have hD_mem_dense : ∀ α : Ω, Forcing.IsDense (D_mem α) := fun α t₀ ↦ by
    obtain ⟨r, hrM, hc⟩ := Forcing.isPredense_iff.mp (hM_pre α) t₀.fst
    obtain ⟨p', hp't₀, hp'r⟩ := Forcing.compat_iff.mp hc
    exact ⟨⟨p', F.res hp't₀ t₀.snd⟩, Forcing.TwoStep.le_iff.mpr ⟨hp't₀, le_rfl⟩, ⟨r, hrM⟩, hp'r⟩
  have hD_cof_dense : ∀ γ : Ω, Forcing.IsDense (D_cof γ) := fun γ t₀ ↦ by
    have hex_α : ∃ α ≥ γ, Forcing.toRegularOpen t₀ ⊓ J α ≠ ⊥ := by
      by_contra! hall
      have hbot : Forcing.toRegularOpen t₀ ⊓ (⨆ α ≥ γ, J α) = ⊥ := by
        rw [inf_iSup_eq, iSup_eq_bot]
        intro α
        rw [inf_iSup_eq, iSup_eq_bot]
        exact hall α
      rw [hcof γ, inf_top_eq] at hbot
      exact Forcing.toRegularOpen_ne_bot t₀ hbot
    obtain ⟨α, hαγ, hne⟩ := hex_α
    obtain ⟨q₀, hq₀⟩ := Forcing.exists_toRegularOpen_le hne
    obtain ⟨t, htq₀, htt₀⟩ := Forcing.compat_iff.mp
      (Forcing.toRegularOpen_le_iff.mp (hq₀.trans inf_le_left) q₀ le_rfl)
    exact ⟨t, htt₀, α, hαγ, (Forcing.toRegularOpen.monotone htq₀).trans (hq₀.trans inf_le_right)⟩
  have hD_cross_dense : ∀ p : Ω × Ω, Forcing.IsDense (D_cross p) := fun ⟨α, β⟩ t₀ ↦ by
    by_cases hαβ : α = β
    · exact ⟨t₀, le_rfl, Or.inl hαβ⟩
    · by_cases hbot : Forcing.toRegularOpen t₀ ⊓ (J α ⊓ J β) = ⊥
      · exact ⟨t₀, le_rfl, Or.inr (Or.inl (le_compl_of_inf_eq_bot hbot))⟩
      · have hex_n : ∃ n : ℕ,
            Forcing.toRegularOpen t₀ ⊓
              emb ((bvA α n ⊓ bvB β n) ⊔ (bvA β n ⊓ bvB α n)) ≠ ⊥ := by
          by_contra! hall
          have hle_bot : Forcing.toRegularOpen t₀ ⊓ (J α ⊓ J β) ≤ ⊥ := by
            refine (inf_le_inf_left _ (hcross hαβ)).trans ?_
            rw [inf_iSup_eq]
            exact iSup_le fun n ↦ (hall n).le
          exact hbot (le_bot_iff.mp hle_bot)
        obtain ⟨n, hn_ne⟩ := hex_n
        obtain ⟨q₀, hq₀⟩ := Forcing.exists_toRegularOpen_le hn_ne
        obtain ⟨t, htq₀, htt₀⟩ := Forcing.compat_iff.mp
          (Forcing.toRegularOpen_le_iff.mp (hq₀.trans inf_le_left) q₀ le_rfl)
        exact ⟨t, htt₀, Or.inr (Or.inr
          ⟨n, (Forcing.toRegularOpen.monotone htq₀).trans (hq₀.trans inf_le_right)⟩)⟩
  let 𝒟 : Set (Set (Forcing.TwoStep F)) :=
    Set.range D_mem ∪ Set.range D_cof ∪ Set.range D_cross
  have h𝒟_dense : ∀ S ∈ 𝒟, Forcing.IsDense S := by
    rintro S ((⟨α, rfl⟩ | ⟨γ, rfl⟩) | ⟨p, rfl⟩)
    · exact hD_mem_dense α
    · exact hD_cof_dense γ
    · exact hD_cross_dense p
  have hcard_mem : #(Set.range D_mem) ≤ Cardinal.aleph 1 :=
    Cardinal.mk_range_le.trans_eq Ordinal.mk_omegaOneToType
  have hcard_cof : #(Set.range D_cof) ≤ Cardinal.aleph 1 :=
    Cardinal.mk_range_le.trans_eq Ordinal.mk_omegaOneToType
  have hcard_cross : #(Set.range D_cross) ≤ Cardinal.aleph 1 := by
    refine Cardinal.mk_range_le.trans ?_
    have hprod :
        #((Ordinal.omega 1 : Ordinal.{u}).ToType × (Ordinal.omega 1 : Ordinal.{u}).ToType) =
          Cardinal.aleph 1 := by
      simp only [Cardinal.mk_prod, Cardinal.lift_id, Ordinal.mk_omegaOneToType]
      exact Cardinal.mul_eq_self (Cardinal.aleph0_le_aleph 1)
    exact hprod.le
  have h𝒟_card : #𝒟 ≤ Cardinal.aleph 1 := by
    have h12 :
        #((Set.range D_mem ∪ Set.range D_cof : Set (Set (Forcing.TwoStep F)))) ≤
          Cardinal.aleph 1 :=
      (Cardinal.mk_union_le _ _).trans
        (Cardinal.add_le_of_le (Cardinal.aleph0_le_aleph 1) hcard_mem hcard_cof)
    exact (Cardinal.mk_union_le _ _).trans
      (Cardinal.add_le_of_le (Cardinal.aleph0_le_aleph 1) h12 hcard_cross)
  obtain ⟨G, hG⟩ := Forcing.properForcingAxiom_iff.mp hpfa (Forcing.TwoStep F) 𝒟 h𝒟_dense h𝒟_card
  have hG_mem : ∀ α : Ω, ∃ t ∈ G, ∃ r : M α, t.fst ≤ r.1 := fun α ↦ by
    obtain ⟨t, ⟨r, htr⟩, htG⟩ :=
      Order.PFilter.isGeneric_iff.mp hG (D_mem α) (Or.inl (Or.inl ⟨α, rfl⟩))
    exact ⟨t, htG, r, htr⟩
  choose t_mem ht_memG r_sel hr_sel using hG_mem
  let aG : Ω → Set X := fun α ↦ (Subtype.val : D → X) '' a_r α (r_sel α)
  let bG : Ω → Set X := fun α ↦ (Subtype.val : D → X) '' b_r α (r_sel α)
  let yG : Ω → X := fun α ↦ y_r α (r_sel α)
  let JG : Set Ω := {α : Ω | ∃ t ∈ G, Forcing.toRegularOpen t ≤ J α}
  have hJG_unc : ¬ JG.Countable := fun hcnt ↦ by
    obtain ⟨γ, hγ⟩ := Ordinal.exists_gt_of_countable_omegaOneToType hcnt
    obtain ⟨t, ⟨α, hαγ, htJ⟩, htG⟩ :=
      Order.PFilter.isGeneric_iff.mp hG (D_cof γ) (Or.inl (Or.inr ⟨γ, rfl⟩))
    exact not_lt_of_ge hαγ (hγ α ⟨t, htG, htJ⟩)
  have hJG_cross : ∀ ⦃α β : Ω⦄, α ∈ JG → β ∈ JG → α ≠ β →
      ((aG α ∩ bG β) ∪ (aG β ∩ bG α)).Nonempty := by
    intro α β ⟨tJα, htJαG, htJα⟩ ⟨tJβ, htJβG, htJβ⟩ hαβ
    obtain ⟨tcr, htcr_mem, htcrG⟩ :=
      Order.PFilter.isGeneric_iff.mp hG (D_cross (α, β)) (Or.inr ⟨(α, β), rfl⟩)
    obtain ⟨u₁, hu₁G, hu₁_α, hu₁_β⟩ := G.directed tJα htJαG tJβ htJβG
    obtain ⟨u₂, hu₂G, hu₂_mα, hu₂_mβ⟩ := G.directed (t_mem α) (ht_memG α) (t_mem β) (ht_memG β)
    obtain ⟨u₃, hu₃G, hu₃_1, hu₃_2⟩ := G.directed u₁ hu₁G u₂ hu₂G
    obtain ⟨t, -, ht_3, ht_cr⟩ := G.directed u₃ hu₃G tcr htcrG
    have ht_Jα : Forcing.toRegularOpen t ≤ J α :=
      (Forcing.toRegularOpen.monotone (ht_3.trans (hu₃_1.trans hu₁_α))).trans htJα
    have ht_Jβ : Forcing.toRegularOpen t ≤ J β :=
      (Forcing.toRegularOpen.monotone (ht_3.trans (hu₃_1.trans hu₁_β))).trans htJβ
    have ht_mα : t.fst ≤ (r_sel α).1 :=
      (Forcing.TwoStep.fst_mono (ht_3.trans (hu₃_2.trans hu₂_mα))).trans (hr_sel α)
    have ht_mβ : t.fst ≤ (r_sel β).1 :=
      (Forcing.TwoStep.fst_mono (ht_3.trans (hu₃_2.trans hu₂_mβ))).trans (hr_sel β)
    rcases htcr_mem with heq | hcompl | ⟨n, hn_emb⟩
    · exact False.elim (hαβ heq)
    · exfalso
      have hbot : Forcing.toRegularOpen t ≤ ⊥ :=
        (le_inf (le_inf ht_Jα ht_Jβ)
          ((Forcing.toRegularOpen.monotone ht_cr).trans hcompl)).trans_eq inf_compl_eq_bot
      exact Forcing.toRegularOpen_ne_bot t (le_bot_iff.mp hbot)
    · have ht_emb_α : Forcing.toRegularOpen t ≤ emb (Forcing.toRegularOpen (r_sel α).1) :=
        (Forcing.toRegularOpen.monotone
          ((Forcing.TwoStep.le_inl_fst t).trans ((Forcing.TwoStep.inl F).monotone ht_mα))).trans
          ((Forcing.TwoStep.isCompleteEmbedding_inl F).toRegularOpen_le_regularOpenHom _)
      have ht_emb_β : Forcing.toRegularOpen t ≤ emb (Forcing.toRegularOpen (r_sel β).1) :=
        (Forcing.toRegularOpen.monotone
          ((Forcing.TwoStep.le_inl_fst t).trans ((Forcing.TwoStep.inl F).monotone ht_mβ))).trans
          ((Forcing.TwoStep.isCompleteEmbedding_inl F).toRegularOpen_le_regularOpenHom _)
      have ht_emb_n : Forcing.toRegularOpen t ≤
          emb ((bvA α n ⊓ bvB β n) ⊔ (bvA β n ⊓ bvB α n)) :=
        (Forcing.toRegularOpen.monotone ht_cr).trans hn_emb
      have hmeet_ne : Forcing.toRegularOpen (r_sel α).1 ⊓ Forcing.toRegularOpen (r_sel β).1 ⊓
          ((bvA α n ⊓ bvB β n) ⊔ (bvA β n ⊓ bvB α n)) ≠ ⊥ := fun hbot ↦ by
        have ht_le : Forcing.toRegularOpen t ≤
            emb (Forcing.toRegularOpen (r_sel α).1 ⊓ Forcing.toRegularOpen (r_sel β).1 ⊓
              ((bvA α n ⊓ bvB β n) ⊔ (bvA β n ⊓ bvB α n))) := by
          rw [InfHomClass.map_inf emb, InfHomClass.map_inf emb]
          exact le_inf (le_inf ht_emb_α ht_emb_β) ht_emb_n
        rw [hbot, BotHomClass.map_bot emb] at ht_le
        exact Forcing.toRegularOpen_ne_bot t (le_bot_iff.mp ht_le)
      have hnot_a : ∀ (γ : Ω) (r₀ : M γ), eD n ∉ a_r γ r₀ →
          Forcing.toRegularOpen r₀.1 ⊓ bvA γ n = ⊥ := fun γ r₀ hnot ↦ by
        dsimp only [bvA]
        rw [inf_iSup_eq, iSup_eq_bot]
        intro r'
        rw [inf_iSup_eq, iSup_eq_bot]
        intro hr'
        have hne : r₀ ≠ r' := fun h ↦ hnot (h ▸ hr')
        exact Forcing.toRegularOpen_inf_eq_bot_iff.mpr
          (Forcing.isAntichain_compat_iff.mp (hM_anti γ) r₀.2 r'.2 (Subtype.coe_ne_coe.mpr hne))
      have hnot_b : ∀ (γ : Ω) (r₀ : M γ), eD n ∉ b_r γ r₀ →
          Forcing.toRegularOpen r₀.1 ⊓ bvB γ n = ⊥ := fun γ r₀ hnot ↦ by
        dsimp only [bvB]
        rw [inf_iSup_eq, iSup_eq_bot]
        intro r'
        rw [inf_iSup_eq, iSup_eq_bot]
        intro hr'
        have hne : r₀ ≠ r' := fun h ↦ hnot (h ▸ hr')
        exact Forcing.toRegularOpen_inf_eq_bot_iff.mpr
          (Forcing.isAntichain_compat_iff.mp (hM_anti γ) r₀.2 r'.2 (Subtype.coe_ne_coe.mpr hne))
      have hmem_or : (eD n ∈ a_r α (r_sel α) ∧ eD n ∈ b_r β (r_sel β)) ∨
          (eD n ∈ a_r β (r_sel β) ∧ eD n ∈ b_r α (r_sel α)) := by
        by_contra hnor
        push Not at hnor
        obtain ⟨h₁, h₂⟩ := hnor
        have hbot₁ : Forcing.toRegularOpen (r_sel α).1 ⊓ Forcing.toRegularOpen (r_sel β).1 ⊓
            (bvA α n ⊓ bvB β n) = ⊥ := by
          by_cases ha : eD n ∈ a_r α (r_sel α)
          · exact le_bot_iff.mp
              ((inf_le_inf inf_le_right inf_le_right).trans_eq (hnot_b β (r_sel β) (h₁ ha)))
          · exact le_bot_iff.mp
              ((inf_le_inf inf_le_left inf_le_left).trans_eq (hnot_a α (r_sel α) ha))
        have hbot₂ : Forcing.toRegularOpen (r_sel α).1 ⊓ Forcing.toRegularOpen (r_sel β).1 ⊓
            (bvA β n ⊓ bvB α n) = ⊥ := by
          by_cases hb : eD n ∈ a_r β (r_sel β)
          · exact le_bot_iff.mp
              ((inf_le_inf inf_le_left inf_le_right).trans_eq (hnot_b α (r_sel α) (h₂ hb)))
          · exact le_bot_iff.mp
              ((inf_le_inf inf_le_right inf_le_left).trans_eq (hnot_a β (r_sel β) hb))
        have hbot_all : Forcing.toRegularOpen (r_sel α).1 ⊓ Forcing.toRegularOpen (r_sel β).1 ⊓
            ((bvA α n ⊓ bvB β n) ⊔ (bvA β n ⊓ bvB α n)) = ⊥ := by
          rw [inf_sup_left, hbot₁, hbot₂, bot_sup_eq]
        exact hmeet_ne hbot_all
      rcases hmem_or with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact ⟨(eD n : X), Or.inl ⟨⟨eD n, ha, rfl⟩, ⟨eD n, hb, rfl⟩⟩⟩
      · exact ⟨(eD n : X), Or.inr ⟨⟨eD n, ha, rfl⟩, ⟨eD n, hb, rfl⟩⟩⟩
  obtain ⟨φ, hφ_mono, hφ_range⟩ :=
    Ordinal.exists_strictMono_omegaOneToType_of_not_countable hJG_unc
  have haG_D : ∀ α : Ω, aG (φ α) ⊆ D := fun α ↦ Subtype.coe_image_subset D _
  have hbG_D : ∀ α : Ω, bG (φ α) ⊆ D := fun α ↦ Subtype.coe_image_subset D _
  have hG_disj : ∀ α : Ω, Disjoint (aG (φ α)) (bG (φ α)) := fun α ↦
    Set.disjoint_image_of_injective Subtype.val_injective (h_r (φ α) (r_sel (φ α))).2.2.1
  have haG_lim : ∀ α : Ω, TendstoCofinite (aG (φ α)) z :=
    fun α ↦ (h_r (φ α) (r_sel (φ α))).2.2.2.2.1
  have hbG_lim : ∀ α : Ω, TendstoCofinite (bG (φ α)) (yG (φ α)) :=
    fun α ↦ (h_r (φ α) (r_sel (φ α))).2.2.2.2.2.1
  have hφ_cross : ∀ α β : Ω, α ≠ β →
      ((aG (φ α) ∩ bG (φ β)) ∪ (aG (φ β) ∩ bG (φ α))).Nonempty :=
    fun α β hne ↦ hJG_cross (hφ_range ⟨α, rfl⟩) (hφ_range ⟨β, rfl⟩) (hφ_mono.injective.ne hne)
  have hy_lim : Filter.Tendsto (yG ∘ φ) Filter.atTop (nhds z) :=
    tendsto_of_nonempty_inter_cross hDcnt haG_D hbG_D hG_disj haG_lim hbG_lim hφ_cross
  have hne_ev : ¬ ∃ α : Ω, ∀ β, α ≤ β → (yG ∘ φ) β = z :=
    fun ⟨α, hα⟩ ↦ (h_r (φ α) (r_sel (φ α))).2.2.2.1 (hα α le_rfl)
  obtain ⟨ψ, -, hψ_inj, -, hψ_lim⟩ :=
    exists_strictMono_injective_tendsto_omegaOne hy_lim hne_ev
  exact ⟨(yG ∘ φ) ∘ ψ, z, hψ_inj, hψ_lim⟩

end Papers.arxiv_2104_13698
