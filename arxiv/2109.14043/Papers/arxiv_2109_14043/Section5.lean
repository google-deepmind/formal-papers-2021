module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John A. Beachy, Mauricio Medina-Bárcenas,
   "The nilpotency of the prime radical of a Goldie module", arXiv:2109.14043,
   https://arxiv.org/abs/2109.14043. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.Idempotents.EndomorphismBaer
public import PaperLib.RingTheory.OreLocalization.GoldieRing
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2109_14043.Defs

import Mathlib.RingTheory.Noetherian.Basic
import Papers.arxiv_2109_14043.Lanski
import Papers.arxiv_2109_14043.Section3Basic
import Papers.arxiv_2109_14043.Section3Radical
import Papers.arxiv_2109_14043.Section4Ann

/-!
# Section 5: Nilpotency of the Prime Radical of a Goldie Module

This module formalizes Section 5 of John A. Beachy and Mauricio Medina-Bárcenas,
*"The nilpotency of the prime radical of a Goldie module"* (`arXiv:2109.14043v2`), under standard
Lean axioms:

1. **Lemma 5.1 (`accmoduloann`)**: For a two-sided ideal `I` of `End_R(M)`, `⋂_{f ∈ I} ker f` is
   fully invariant (`isFullyInvariant_biInf_ker_of_isTwoSided`), and if `M` is quasi-projective
   with ACC on annihilators then `M ⧸ (⋂_{f ∈ I} ker f)` satisfies ACC on annihilators
   (`IsQuasiProjective.hasAnnihilatorACC_quotient_ideal_ker`), with the corollary for
   `M ⧸ leftAnnSubmodule K` when `K` is fully invariant
   (`IsQuasiProjective.hasAnnihilatorACC_quotient_leftAnnSubmodule`).
2. **Lemma 5.2 (`fmret`)**: For an `M^(Λ)`-projective retractable module `M` and `N ≤ M`, both
   `M ⧸ rightAnnSubmodule N` and `M ⧸ leftAnnSubmodule N` are retractable
   (`IsCoprodProjective.isRetractable_quotient_rightAnnSubmodule`,
   `IsCoprodProjective.isRetractable_quotient_leftAnnSubmodule`,
   `IsCoprodProjective.isRetractable_quotient_annihilators`).
3. **Lemma 5.3 (`mgolsgol`)**: If `M` is `M^(Λ)`-projective, retractable, and Goldie, then
   `End_R(M)` is a right Goldie ring (`IsCoprodProjective.isRightGoldieRing_end`).
4. **Theorem 5.4 (`main`, unconditional)**: If `M` is `M^(Λ)`-projective, retractable, and Goldie,
   then every nil-submodule of `M` is nilpotent
   (`IsCoprodProjective.isNilpotentSubmodule_of_isNilSubmodule_of_isGoldie`, proved in full
   generality without needing `N < ⊤` or full invariance), together with the repaired Goldie
   corollaries for local nilpotency and the Levitzki radical.
5. **Corollary 5.5 (`primenilgoldie`, unconditional)**: Under the same hypotheses, the prime
   radical of `M` is nilpotent (`IsCoprodProjective.isNilpotentSubmodule_primeRadical_of_isGoldie`),
   and proper whenever `M` is nontrivial (`IsCoprodProjective.primeRadical_lt_top_of_isGoldie`).
6. **Non-vacuity**: `nonvacuity_main_theorem` exhibits `M = ZMod 4` over `R = ZMod 4` with
   `N = (2)` satisfying all hypotheses of Theorem 5.4 and Corollary 5.5 with `N ≠ ⊥` and
   `N = primeRadical (ZMod 4) (ZMod 4)`.
-/

public section

namespace Papers.arxiv_2109_14043

universe u v

/-! ### Lemma 5.1: ACC on Annihilators Modulo `⋂_{f ∈ I} ker f` -/

section Lemma51

variable {R : Type u} {M : Type v} [Ring R] [AddCommGroup M] [Module R M]

/-- For a two-sided ideal `I` of `End_R(M)`, the kernel intersection `⋂_{f ∈ I} ker f` is a fully
invariant submodule of `M`. -/
theorem isFullyInvariant_biInf_ker_of_isTwoSided (I : Ideal (Module.End R M)) [I.IsTwoSided] :
    (⨅ f ∈ I, LinearMap.ker f).IsFullyInvariant := by
  intro g x hx
  rw [Submodule.mem_comap]
  simp only [Submodule.mem_iInf, LinearMap.mem_ker] at hx ⊢
  intro f hf
  have hfg : f * g ∈ I := Ideal.mul_mem_right g I hf
  simpa [mul_apply_eq_comp] using hx (f * g) hfg

/-- For a quasi-projective module `M` and any two-sided ideal `I` of `End_R(M)`, the preimage in
`M` of an annihilator submodule of `M ⧸ (⋂_{f ∈ I} ker f)` is an annihilator submodule of `M`. -/
private theorem IsQuasiProjective.isAnnihilatorSubmodule_comap_biInf_ker
    (hM : IsQuasiProjective R M) (I : Ideal (Module.End R M))
    {Abar : Submodule R (M ⧸ (⨅ f ∈ I, LinearMap.ker f))}
    (hAbar : IsAnnihilatorSubmodule Abar) :
    IsAnnihilatorSubmodule (Abar.comap (⨅ f ∈ I, LinearMap.ker f).mkQ) := by
  let N : Submodule R M := ⨅ f ∈ I, LinearMap.ker f
  obtain ⟨Ybar, hYbar⟩ := (isAnnihilatorSubmodule_iff Abar).mp hAbar
  let Yhat : Set (Module.End R M) :=
    {f : Module.End R M | ∃ fBar ∈ Ybar, N.mkQ.comp f = fBar.comp N.mkQ}
  let Y : Set (Module.End R M) :=
    {h : Module.End R M | ∃ g ∈ I, ∃ f ∈ Yhat, h = g * f}
  rw [isAnnihilatorSubmodule_iff]
  refine ⟨Y, ?_⟩
  ext x
  simp only [Submodule.mem_comap, hYbar, Submodule.mem_iInf, LinearMap.mem_ker]
  constructor
  · intro hx h hh
    rcases hh with ⟨g, hgI, f, ⟨fBar, hfBar, hcomm⟩, rfl⟩
    have hfx : N.mkQ (f x) = 0 := by
      have h1 : N.mkQ (f x) = fBar (N.mkQ x) := LinearMap.congr_fun hcomm x
      rw [h1, hx fBar hfBar]
    have hfxN : f x ∈ N := (Submodule.Quotient.mk_eq_zero N).mp hfx
    simp only [N, Submodule.mem_iInf, LinearMap.mem_ker] at hfxN
    simpa [mul_apply_eq_comp] using hfxN g hgI
  · intro hx fBar hfBar
    have hr : LinearMap.range fBar ≤ (⊤ : Submodule R M).map N.mkQ := by
      rw [Submodule.map_top, LinearMap.range_eq_top.mpr N.mkQ_surjective]
      exact le_top
    obtain ⟨f, _, hfcomm⟩ := hM.exists_lift_quotient_end N ⊤ fBar hr
    have hfYhat : f ∈ Yhat := ⟨fBar, hfBar, hfcomm⟩
    have hfxN : f x ∈ N := by
      simp only [N, Submodule.mem_iInf, LinearMap.mem_ker]
      intro g hgI
      have hgf : g * f ∈ Y := ⟨g, hgI, f, hfYhat, rfl⟩
      simpa [mul_apply_eq_comp] using hx (g * f) hgf
    have h1 : fBar (N.mkQ x) = N.mkQ (f x) := (LinearMap.congr_fun hfcomm x).symm
    rw [h1]
    exact (Submodule.Quotient.mk_eq_zero N).mpr hfxN

/-- **Lemma 5.1 (`accmoduloann`)**: If `M` is quasi-projective and satisfies ACC on annihilators,
then for any ideal `I` of `End_R(M)` (in particular any two-sided ideal), the quotient
`M ⧸ (⋂_{f ∈ I} ker f)` satisfies ACC on annihilators. -/
theorem IsQuasiProjective.hasAnnihilatorACC_quotient_ideal_ker
    (hM : IsQuasiProjective R M) (hacc : HasAnnihilatorACC R M)
    (I : Ideal (Module.End R M)) :
    HasAnnihilatorACC R (M ⧸ (⨅ f ∈ I, LinearMap.ker f)) := by
  let N : Submodule R M := ⨅ f ∈ I, LinearMap.ker f
  rw [hasAnnihilatorACC_iff]
  let φ : {Abar : Submodule R (M ⧸ N) // IsAnnihilatorSubmodule Abar} →
      {A : Submodule R M // IsAnnihilatorSubmodule A} :=
    fun Abar ↦ ⟨Abar.1.comap N.mkQ, hM.isAnnihilatorSubmodule_comap_biInf_ker I Abar.2⟩
  have hmono : StrictMono φ := by
    intro A₁ A₂ hlt
    refine lt_of_le_of_ne (Submodule.comap_mono hlt.le) fun heq ↦ hlt.ne ?_
    apply Subtype.ext
    have hval : A₁.1.comap N.mkQ = A₂.1.comap N.mkQ := congrArg Subtype.val heq
    have hrange : LinearMap.range N.mkQ = ⊤ := LinearMap.range_eq_top.mpr N.mkQ_surjective
    have h1 : (A₁.1.comap N.mkQ).map N.mkQ = A₁.1 :=
      Submodule.map_comap_eq_self (by rw [hrange]; exact le_top)
    have h2 : (A₂.1.comap N.mkQ).map N.mkQ = A₂.1 :=
      Submodule.map_comap_eq_self (by rw [hrange]; exact le_top)
    rw [← h1, ← h2, hval]
  exact Subrelation.wf (fun hgt ↦ hmono hgt) (InvImage.wf φ (hasAnnihilatorACC_iff.mp hacc))

/-- The left ideal `{f ∈ End_R(M) | range f ≤ K}` associated to a fully invariant submodule
`K ≤ M`. -/
private def endRangeLeIdeal {K : Submodule R M} (hK : K.IsFullyInvariant) :
    Ideal (Module.End R M) where
  carrier := {f : Module.End R M | LinearMap.range f ≤ K}
  add_mem' {f g} hf hg := by
    rintro _ ⟨m, rfl⟩
    exact K.add_mem (hf (LinearMap.mem_range_self f m)) (hg (LinearMap.mem_range_self g m))
  zero_mem' := by
    change LinearMap.range (0 : Module.End R M) ≤ K
    rw [LinearMap.range_zero]
    exact bot_le
  smul_mem' r {f} hf := by
    rintro _ ⟨m, rfl⟩
    exact hK r (hf (LinearMap.mem_range_self f m))

private theorem biInf_ker_endRangeLeIdeal_eq_leftAnnSubmodule
    {K : Submodule R M} (hK : K.IsFullyInvariant) :
    (⨅ f ∈ endRangeLeIdeal hK, LinearMap.ker f) = leftAnnSubmodule K := by
  ext m
  simp [Submodule.mem_iInf, endRangeLeIdeal]

/-- **Corollary of Lemma 5.1**: If `M` is quasi-projective with ACC on annihilators and `K ≤ M` is
fully invariant, then `M ⧸ leftAnnSubmodule K` satisfies ACC on annihilators. -/
theorem IsQuasiProjective.hasAnnihilatorACC_quotient_leftAnnSubmodule
    (hM : IsQuasiProjective R M) (hacc : HasAnnihilatorACC R M)
    {K : Submodule R M} (hK : K.IsFullyInvariant) :
    HasAnnihilatorACC R (M ⧸ leftAnnSubmodule K) := by
  rw [← biInf_ker_endRangeLeIdeal_eq_leftAnnSubmodule hK]
  exact hM.hasAnnihilatorACC_quotient_ideal_ker hacc (endRangeLeIdeal hK)

end Lemma51

/-! ### Lemma 5.2: Retractability Modulo Left and Right Annihilator Submodules -/

section Lemma52

variable {R : Type u} {M : Type v} [Ring R] [AddCommGroup M] [Module R M]

/-- If `A ≤ M` is fully invariant and `Q ≤ M ⧸ A` admits no nonzero endomorphism of `M ⧸ A`
mapping into `Q`, then `M_M (Q.comap A.mkQ) ≤ A`. -/
private theorem submoduleProd_top_comap_le_of_no_nonzero_quotient_end
    {A : Submodule R M} (hA : A.IsFullyInvariant) {Q : Submodule R (M ⧸ A)}
    (hzero : ∀ ψ : Module.End R (M ⧸ A), LinearMap.range ψ ≤ Q → ψ = 0) :
    submoduleProd (⊤ : Submodule R M) (Q.comap A.mkQ) ≤ A := by
  rw [submoduleProd_le_iff]
  intro f hf
  obtain ⟨fBar, hfBar⟩ := exists_quotient_end_of_isFullyInvariant hA f
  have hrange : LinearMap.range fBar ≤ Q := by
    rintro _ ⟨y, rfl⟩
    obtain ⟨m, rfl⟩ := A.mkQ_surjective y
    have hm : fBar (A.mkQ m) = A.mkQ (f m) := LinearMap.congr_fun hfBar m
    rw [hm]
    exact hf (LinearMap.mem_range_self f m)
  have hfBar0 : fBar = 0 := hzero fBar hrange
  rintro _ ⟨m, -, rfl⟩
  have hm : A.mkQ (f m) = 0 := by
    have h1 : fBar (A.mkQ m) = A.mkQ (f m) := LinearMap.congr_fun hfBar m
    rw [← h1, hfBar0, LinearMap.zero_apply]
  exact (Submodule.Quotient.mk_eq_zero A).mp hm

/-- In a retractable module `M`, `M_M L = ⊥` implies `L = ⊥`. -/
private theorem eq_bot_of_submoduleProd_top_eq_bot (hret : Module.IsRetractable R M)
    {L : Submodule R M} (hL : submoduleProd (⊤ : Submodule R M) L = ⊥) :
    L = ⊥ := by
  by_contra hne
  rw [Module.isRetractable_iff] at hret
  obtain ⟨ψ, hψ_ne, hψ_range⟩ := hret L hne
  have hle : (⊤ : Submodule R M).map ψ ≤ ⊥ := hL ▸ map_le_submoduleProd hψ_range
  apply hψ_ne
  ext m
  have hm : ψ m ∈ (⊥ : Submodule R M) := hle ⟨m, trivial, rfl⟩
  exact hm

/-- **Lemma 5.2 (`fmret`, Part 1)**: If `M` is `M^(Λ)`-projective and `N ≤ M`, then
`M ⧸ rightAnnSubmodule N` is retractable (without even requiring `M` to be retractable). -/
theorem IsCoprodProjective.isRetractable_quotient_rightAnnSubmodule
    (hM : IsCoprodProjective R M) (N : Submodule R M) :
    Module.IsRetractable R (M ⧸ rightAnnSubmodule N) := by
  let A : Submodule R M := rightAnnSubmodule N
  have hA : A.IsFullyInvariant := hM.isFullyInvariant_rightAnnSubmodule N
  rw [Module.isRetractable_iff]
  intro Q hQ
  by_contra hnone
  push Not at hnone
  have hzero : ∀ ψ : Module.End R (M ⧸ A), LinearMap.range ψ ≤ Q → ψ = 0 := by
    intro ψ hψ
    by_contra hne
    exact hnone ψ hne hψ
  let K : Submodule R M := Q.comap A.mkQ
  have hMK : submoduleProd (⊤ : Submodule R M) K ≤ A :=
    submoduleProd_top_comap_le_of_no_nonzero_quotient_end hA hzero
  have hNK : submoduleProd N K = ⊥ := by
    rw [← submoduleProd_top_left N K, hM.submoduleProd_assoc N ⊤ K, ← le_bot_iff]
    exact (submoduleProd_mono_right N hMK).trans (hM.submoduleProd_rightAnnSubmodule N).le
  have hKA : K ≤ A := hM.le_rightAnnSubmodule_iff.mpr hNK
  apply hQ
  rw [← le_bot_iff]
  intro y hy
  obtain ⟨m, rfl⟩ := A.mkQ_surjective y
  exact (Submodule.Quotient.mk_eq_zero A).mpr (hKA hy)

/-- **Lemma 5.2 (`fmret`, Part 2)**: If `M` is `M^(Λ)`-projective and retractable and `N ≤ M`,
then `M ⧸ leftAnnSubmodule N` is retractable. -/
theorem IsCoprodProjective.isRetractable_quotient_leftAnnSubmodule
    (hM : IsCoprodProjective R M) (hret : Module.IsRetractable R M) (N : Submodule R M) :
    Module.IsRetractable R (M ⧸ leftAnnSubmodule N) := by
  let A : Submodule R M := leftAnnSubmodule N
  have hA : A.IsFullyInvariant := isFullyInvariant_leftAnnSubmodule N
  rw [Module.isRetractable_iff]
  intro Q hQ
  by_contra hnone
  push Not at hnone
  have hzero : ∀ ψ : Module.End R (M ⧸ A), LinearMap.range ψ ≤ Q → ψ = 0 := by
    intro ψ hψ
    by_contra hne
    exact hnone ψ hne hψ
  let K : Submodule R M := Q.comap A.mkQ
  have hMK : submoduleProd (⊤ : Submodule R M) K ≤ A :=
    submoduleProd_top_comap_le_of_no_nonzero_quotient_end hA hzero
  have hMKN : submoduleProd (⊤ : Submodule R M) (submoduleProd K N) = ⊥ := by
    rw [← hM.submoduleProd_assoc ⊤ K N, ← le_bot_iff]
    exact (submoduleProd_mono_left hMK N).trans (submoduleProd_leftAnnSubmodule N).le
  have hKN : submoduleProd K N = ⊥ := eq_bot_of_submoduleProd_top_eq_bot hret hMKN
  have hKA : K ≤ A := le_leftAnnSubmodule_iff.mpr hKN
  apply hQ
  rw [← le_bot_iff]
  intro y hy
  obtain ⟨m, rfl⟩ := A.mkQ_surjective y
  exact (Submodule.Quotient.mk_eq_zero A).mpr (hKA hy)

/-- **Lemma 5.2 (`fmret`)**: If `M` is `M^(Λ)`-projective and retractable and `N ≤ M`, then both
`M ⧸ rightAnnSubmodule N` and `M ⧸ leftAnnSubmodule N` are retractable. -/
theorem IsCoprodProjective.isRetractable_quotient_annihilators
    (hM : IsCoprodProjective R M) (hret : Module.IsRetractable R M) (N : Submodule R M) :
    Module.IsRetractable R (M ⧸ rightAnnSubmodule N) ∧
      Module.IsRetractable R (M ⧸ leftAnnSubmodule N) :=
  ⟨hM.isRetractable_quotient_rightAnnSubmodule N,
   hM.isRetractable_quotient_leftAnnSubmodule hret N⟩

end Lemma52

/-! ### Lemma 5.3: Endomorphism Ring of a Retractable Goldie Module -/

section Lemma53

variable {R : Type u} {M : Type v} [Ring R] [AddCommGroup M] [Module R M]

/-- **Lemma 5.3 (`mgolsgol`)**: If `M` is `M^(Λ)`-projective, retractable, and Goldie, then its
endomorphism ring `End_R(M)` is a right Goldie ring. -/
theorem IsCoprodProjective.isRightGoldieRing_end
    (hM : IsCoprodProjective R M) (hret : Module.IsRetractable R M) (hG : IsGoldieModule R M) :
    IsRightGoldieRing (Module.End R M) := by
  have _ : Module.IsSemiProjective R M := hM.isQuasiProjective.toIsSemiProjective
  have _ : Module.IsRetractable R M := hret
  rw [isRightGoldieRing_iff]
  exact ⟨Module.IsSemiProjective.hasFiniteGoldieDim_end hG.hasFiniteGoldieDim,
    hG.hasAnnihilatorACC.hasRightAnnihilatorACC_end⟩

end Lemma53

/-! ### Theorem 5.4 and Corollary 5.5: Nilpotency of Nil-Submodules and the Prime Radical -/

section MainTheoremAndCorollaries

variable {R : Type u} {M : Type v} [Ring R] [AddCommGroup M] [Module R M]

/-- The right ideal `{f ∈ End_R(M) | range f ≤ R ∙ n}` of `End_R(M)`. -/
private def endRangeLeSpanRightIdeal (n : M) :
    Submodule (Module.End R M)ᵐᵒᵖ (Module.End R M) where
  carrier := {f : Module.End R M | LinearMap.range f ≤ Submodule.span R {n}}
  add_mem' {f g} hf hg := by
    rintro _ ⟨m, rfl⟩
    exact Submodule.add_mem _ (hf (LinearMap.mem_range_self f m))
      (hg (LinearMap.mem_range_self g m))
  zero_mem' := by
    change LinearMap.range (0 : Module.End R M) ≤ Submodule.span R {n}
    rw [LinearMap.range_zero]
    exact bot_le
  smul_mem' r {f} hf := by
    rw [MulOpposite.smul_eq_mul_unop]
    rintro _ ⟨m, rfl⟩
    exact hf (LinearMap.mem_range_self f (r.unop m))

/-- Every submodule `N ≤ M` is the supremum of its cyclic submodules `R ∙ n` (`n ∈ N`). -/
private theorem eq_iSup_span_singleton (N : Submodule R M) :
    N = ⨆ n : N, Submodule.span R {n.1} := by
  apply le_antisymm
  · intro x hx
    exact Submodule.mem_iSup_of_mem ⟨x, hx⟩ (Submodule.subset_span rfl)
  · exact iSup_le fun n ↦ Submodule.span_le.mpr (Set.singleton_subset_iff.mpr n.2)

/-- Inductive bound for `submodulePow N (j + 1)` by images of `N` under `j`-fold products from
`Ring.primeRadical (Module.End R M)`. -/
private theorem IsCoprodProjective.submodulePow_le_iSup_map_listProd_primeRadical
    (hM : IsCoprodProjective R M) {N : Submodule R M}
    (hmem : ∀ n ∈ N, ∀ f : Module.End R M,
      LinearMap.range f ≤ Submodule.span R {n} → f ∈ Ring.primeRadical (Module.End R M)) :
    ∀ j : ℕ,
      submodulePow N (j + 1) ≤
        ⨆ (fs : List (Module.End R M)) (_ : fs.length = j)
          (_ : ∀ f ∈ fs, f ∈ Ring.primeRadical (Module.End R M)), N.map fs.prod
  | 0 => by
      rw [submodulePow_one]
      exact le_iSup_of_le ([] : List (Module.End R M))
        (le_iSup_of_le rfl (le_iSup_of_le (fun _ hf ↦ nomatch hf)
          (fun x hx ↦ ⟨x, hx, rfl⟩)))
  | j + 1 => by
      have ih := hM.submodulePow_le_iSup_map_listProd_primeRadical hmem j
      rw [submodulePow_succ_succ]
      conv_lhs => arg 2; rw [eq_iSup_span_singleton N]
      rw [hM.submoduleProd_iSup_right]
      refine iSup_le fun n ↦ ?_
      rw [submoduleProd_le_iff]
      intro g hg
      have hgP : g ∈ Ring.primeRadical (Module.End R M) := hmem n.1 n.2 g hg
      refine (Submodule.map_mono ih).trans ?_
      rw [Submodule.map_iSup]
      refine iSup_le fun fs ↦ ?_
      rw [Submodule.map_iSup]
      refine iSup_le fun hlen ↦ ?_
      rw [Submodule.map_iSup]
      refine iSup_le fun hfs ↦ ?_
      have hlen' : (g :: fs).length = j + 1 := by simp [hlen]
      have hfs' : ∀ f ∈ g :: fs, f ∈ Ring.primeRadical (Module.End R M) := by
        intro f hf
        rcases List.mem_cons.mp hf with rfl | hmem'
        · exact hgP
        · exact hfs f hmem'
      refine le_iSup_of_le (g :: fs) (le_iSup_of_le hlen' (le_iSup_of_le hfs' ?_))
      rw [List.prod_cons, ← Submodule.map_comp]
      rfl

/-- **Theorem 5.4 (`main`, unconditional)**: Suppose `M` is `M^(Λ)`-projective for every index set
`Λ` and retractable. If `M` is a Goldie module, then every nil-submodule `N ≤ M` is nilpotent (in
particular, every proper fully invariant nil-submodule `N < ⊤` is nilpotent, without needing `N < ⊤`
or full invariance). -/
theorem IsCoprodProjective.isNilpotentSubmodule_of_isNilSubmodule_of_isGoldie
    (hM : IsCoprodProjective R M) (hret : Module.IsRetractable R M) (hG : IsGoldieModule R M)
    {N : Submodule R M} (hN : IsNilSubmodule N) :
    IsNilpotentSubmodule N := by
  have hSG : IsRightGoldieRing (Module.End R M) := hM.isRightGoldieRing_end hret hG
  have hmem : ∀ n ∈ N, ∀ f : Module.End R M,
      LinearMap.range f ≤ Submodule.span R {n} → f ∈ Ring.primeRadical (Module.End R M) := by
    intro n hn f hf
    have hnilJ : ∀ x ∈ endRangeLeSpanRightIdeal n, IsNilpotent x :=
      fun x hx ↦ (isNilSubmodule_iff N).mp hN n hn x hx
    exact IsRightGoldieRing.le_primeRadical_of_nil_rightIdeal hSG (endRangeLeSpanRightIdeal n)
      hnilJ hf
  obtain ⟨k, _, hk⟩ := IsRightGoldieRing.list_prod_eq_zero_of_mem_primeRadical hSG
  rw [isNilpotentSubmodule_iff]
  refine ⟨k + 1, Nat.succ_pos k, le_bot_iff.mp ?_⟩
  refine (hM.submodulePow_le_iSup_map_listProd_primeRadical hmem k).trans ?_
  refine iSup_le fun fs ↦ iSup_le fun hlen ↦ iSup_le fun hfs ↦ ?_
  rw [hk fs hlen hfs, Submodule.map_zero]

/-- **Repaired Proposition 4.4 (Goldie case)**: In an `M^(Λ)`-projective retractable Goldie module,
every nil-submodule is locally nilpotent. -/
theorem IsCoprodProjective.isLocallyNilpotentSubmodule_of_isNilSubmodule_of_isGoldie
    (hM : IsCoprodProjective R M) (hret : Module.IsRetractable R M) (hG : IsGoldieModule R M)
    {N : Submodule R M} (hN : IsNilSubmodule N) :
    IsLocallyNilpotentSubmodule N :=
  (hM.isNilpotentSubmodule_of_isNilSubmodule_of_isGoldie hret hG hN).isLocallyNilpotentSubmodule

/-- In an `M^(Λ)`-projective retractable Goldie module, the Levitzki radical `𝔏(M)` is nilpotent.
-/
theorem IsCoprodProjective.isNilpotentSubmodule_levitzkiRadical_of_isGoldie
    (hM : IsCoprodProjective R M) (hret : Module.IsRetractable R M) (hG : IsGoldieModule R M) :
    IsNilpotentSubmodule (levitzkiRadical R M) :=
  hM.isNilpotentSubmodule_of_isNilSubmodule_of_isGoldie hret hG
    hM.isLocallyNilpotentSubmodule_levitzkiRadical.isNilSubmodule

/-- **Repaired Corollary 3.13 (Goldie case)**: In an `M^(Λ)`-projective retractable Goldie module,
the prime radical equals the Levitzki radical `𝔏(M)`. -/
theorem IsCoprodProjective.primeRadical_eq_levitzkiRadical_of_isGoldie
    (hM : IsCoprodProjective R M) (hret : Module.IsRetractable R M) (hG : IsGoldieModule R M) :
    primeRadical R M = levitzkiRadical R M :=
  hM.primeRadical_eq_levitzkiRadical_of_isNilpotent
    (hM.isNilpotentSubmodule_levitzkiRadical_of_isGoldie hret hG)

/-- **Repaired Proposition 3.10 Part 2 (Goldie case)**: In an `M^(Λ)`-projective retractable Goldie
module, `𝔏(M ⧸ 𝔏(M)) = ⊥`. -/
theorem IsCoprodProjective.levitzkiRadical_quotient_eq_bot_of_isGoldie
    (hM : IsCoprodProjective R M) (hret : Module.IsRetractable R M) (hG : IsGoldieModule R M) :
    levitzkiRadical R (M ⧸ levitzkiRadical R M) = ⊥ :=
  hM.levitzkiRadical_quotient_eq_bot_of_isNilpotent
    (hM.isNilpotentSubmodule_levitzkiRadical_of_isGoldie hret hG)

/-- **Repaired Corollary 3.11 (Goldie case)**: In an `M^(Λ)`-projective retractable Goldie module,
the Levitzki radical `𝔏(M)` is a semiprime submodule. -/
theorem IsCoprodProjective.isSemiprimeSubmodule_levitzkiRadical_of_isGoldie
    (hM : IsCoprodProjective R M) (hret : Module.IsRetractable R M) (hG : IsGoldieModule R M) :
    IsSemiprimeSubmodule (levitzkiRadical R M) :=
  hM.isSemiprimeSubmodule_levitzkiRadical_of_isNilpotent
    (hM.isNilpotentSubmodule_levitzkiRadical_of_isGoldie hret hG)

/-- **Corollary 5.5 (`primenilgoldie`, unconditional)**: Suppose `M` is `M^(Λ)`-projective for
every index set `Λ` and retractable. If `M` is a Goldie module, then the prime radical of `M` is
nilpotent. -/
theorem IsCoprodProjective.isNilpotentSubmodule_primeRadical_of_isGoldie
    (hM : IsCoprodProjective R M) (hret : Module.IsRetractable R M) (hG : IsGoldieModule R M) :
    IsNilpotentSubmodule (primeRadical R M) :=
  hM.isNilpotentSubmodule_of_isNilSubmodule_of_isGoldie hret hG hM.isNilSubmodule_primeRadical

private theorem submodulePow_top_eq_top :
    ∀ {l : ℕ}, 0 < l → submodulePow (⊤ : Submodule R M) l = ⊤
  | 1, _ => submodulePow_one ⊤
  | l + 2, _ => by
      rw [submodulePow_succ_succ, submodulePow_top_eq_top (Nat.succ_pos l), submoduleProd_self_top]

/-- For a nontrivial `M^(Λ)`-projective retractable Goldie module `M`, the prime radical is a
proper submodule of `M`. -/
theorem IsCoprodProjective.primeRadical_lt_top_of_isGoldie
    (hM : IsCoprodProjective R M) (hret : Module.IsRetractable R M) (hG : IsGoldieModule R M)
    [Nontrivial M] :
    primeRadical R M < ⊤ := by
  refine lt_top_iff_ne_top.mpr fun htop ↦ ?_
  obtain ⟨l, hl, hpow⟩ :=
    (isNilpotentSubmodule_iff _).mp (hM.isNilpotentSubmodule_primeRadical_of_isGoldie hret hG)
  rw [htop, submodulePow_top_eq_top hl] at hpow
  exact top_ne_bot hpow

end MainTheoremAndCorollaries

/-! ### Non-Vacuity Witness for Theorem 5.4 and Corollary 5.5 -/

section NonVacuity

/-- Every ring `R` viewed as a left `R`-module is retractable. -/
private theorem isRetractable_self (R : Type u) [Ring R] :
    Module.IsRetractable R R := by
  rw [Module.isRetractable_iff]
  intro K hK
  have hex : ∃ x ∈ K, x ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hK
    rw [eq_bot_iff]
    intro x hx
    exact hall x hx
  obtain ⟨x, hxK, hx0⟩ := hex
  let ψ : Module.End R R := LinearMap.mulRight R x
  refine ⟨ψ, ?_, ?_⟩
  · intro hψ
    have h1 : ψ 1 = 0 := by rw [hψ, LinearMap.zero_apply]
    exact hx0 (by simpa [ψ] using h1)
  · rintro _ ⟨r, rfl⟩
    exact K.smul_mem r hxK

/-- Every Noetherian module satisfies ACC on annihilators. -/
private theorem hasAnnihilatorACC_of_isNoetherian {R : Type u} {M : Type v}
    [Ring R] [AddCommGroup M] [Module R M] [IsNoetherian R M] :
    HasAnnihilatorACC R M := by
  rw [hasAnnihilatorACC_iff]
  have hwf : WellFounded (· > · : Submodule R M → Submodule R M → Prop) :=
    wellFounded_gt
  exact InvImage.wf Subtype.val hwf

/-- **Non-vacuity witness for Theorem 5.4 and Corollary 5.5**: The module `M = ZMod 4` over
`R = ZMod 4` with `N = (2)` jointly satisfies all hypotheses of Theorem 5.4 and Corollary 5.5, with
nonzero proper fully invariant nil-submodule `N = primeRadical (ZMod 4) (ZMod 4)`. -/
theorem nonvacuity_main_theorem :
    let N : Submodule (ZMod 4) (ZMod 4) := Submodule.span (ZMod 4) {(2 : ZMod 4)}
    IsCoprodProjective (ZMod 4) (ZMod 4) ∧
      Module.IsRetractable (ZMod 4) (ZMod 4) ∧
      IsGoldieModule (ZMod 4) (ZMod 4) ∧
      N ≠ ⊥ ∧ N < ⊤ ∧ N.IsFullyInvariant ∧ IsNilSubmodule N ∧
      N = primeRadical (ZMod 4) (ZMod 4) := by
  intro N
  have hcp : IsCoprodProjective (ZMod 4) (ZMod 4) := IsCoprodProjective.of_projective
  have hret : Module.IsRetractable (ZMod 4) (ZMod 4) := isRetractable_self (ZMod 4)
  have _ : IsNoetherian (ZMod 4) (ZMod 4) := isNoetherian_of_finite (ZMod 4) (ZMod 4)
  have hGoldie : IsGoldieModule (ZMod 4) (ZMod 4) :=
    isGoldieModule_iff.mpr
      ⟨hasAnnihilatorACC_of_isNoetherian, Module.hasFiniteGoldieDim_of_isNoetherian⟩
  have h2_mem : (2 : ZMod 4) ∈ N := Submodule.subset_span rfl
  have hN_ne_bot : N ≠ ⊥ := by
    intro hbot
    have h20 : (2 : ZMod 4) ∈ (⊥ : Submodule (ZMod 4) (ZMod 4)) := hbot ▸ h2_mem
    rw [Submodule.mem_bot] at h20
    exact absurd h20 (by decide)
  have h1_notMem : (1 : ZMod 4) ∉ N := by
    intro h1
    rcases Submodule.mem_span_singleton.mp h1 with ⟨r, hr⟩
    have hall : ∀ x : ZMod 4, x * 2 ≠ 1 := by decide
    exact hall r (by simpa [smul_eq_mul] using hr)
  have hN_lt_top : N < ⊤ := lt_top_iff_ne_top.mpr fun htop ↦ h1_notMem (htop ▸ trivial)
  have hN_fi : N.IsFullyInvariant := by
    intro f x hx
    rw [Submodule.mem_comap]
    have hfx : f x = f 1 * x := by
      have h1 : f (x • (1 : ZMod 4)) = x • f 1 := map_smul f x 1
      simpa [smul_eq_mul, mul_comm] using h1
    rw [hfx]
    exact N.smul_mem (f 1) hx
  have hNN : submoduleProd N N = ⊥ := by
    rw [submoduleProd_eq_mul, eq_bot_iff, Submodule.mul_le]
    intro a ha b hb
    rcases Submodule.mem_span_singleton.mp ha with ⟨r, rfl⟩
    rcases Submodule.mem_span_singleton.mp hb with ⟨s, rfl⟩
    have h4 : (2 : ZMod 4) * 2 = 0 := by decide
    rw [Submodule.mem_bot, smul_eq_mul, smul_eq_mul]
    calc
      (r * 2) * (s * 2) = (r * s) * (2 * 2) := by ring
      _ = 0 := by rw [h4, mul_zero]
  have hN_nilpot : IsNilpotentSubmodule N :=
    (isNilpotentSubmodule_iff N).mpr ⟨2, by omega, by simpa [submodulePow_succ_succ] using hNN⟩
  have hN_nil : IsNilSubmodule N := hN_nilpot.isLocallyNilpotentSubmodule.isNilSubmodule
  have hN_prime : IsPrimeSubmodule N := by
    rw [isPrimeSubmodule_iff]
    refine ⟨hN_fi, hN_lt_top.ne, fun A B _ _ hAB ↦ ?_⟩
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨hAN, hBN⟩
    have ha_ex : ∃ a ∈ A, a ∉ N := by
      by_contra hall; push Not at hall; exact hAN hall
    have hb_ex : ∃ b ∈ B, b ∉ N := by
      by_contra hall; push Not at hall; exact hBN hall
    obtain ⟨a, haA, haN⟩ := ha_ex
    obtain ⟨b, hbB, hbN⟩ := hb_ex
    have hprod_mem : a * b ∈ N := by
      rw [submoduleProd_eq_mul] at hAB
      exact hAB (Submodule.mul_mem_mul haA hbB)
    have hchar : ∀ x : ZMod 4, (∃ r : ZMod 4, r * 2 = x) ∨ x = 1 ∨ x = 3 := by decide
    have ha_odd : a = 1 ∨ a = 3 := by
      rcases hchar a with ⟨r, rfl⟩ | h
      · exact absurd (Submodule.mem_span_singleton.mpr ⟨r, rfl⟩) haN
      · exact h
    have hb_odd : b = 1 ∨ b = 3 := by
      rcases hchar b with ⟨r, rfl⟩ | h
      · exact absurd (Submodule.mem_span_singleton.mpr ⟨r, rfl⟩) hbN
      · exact h
    rcases Submodule.mem_span_singleton.mp hprod_mem with ⟨r, hr⟩
    have hr' : r * 2 = a * b := by simpa [smul_eq_mul] using hr
    have hno1 : ∀ x : ZMod 4, x * 2 ≠ 1 := by decide
    have hno3 : ∀ x : ZMod 4, x * 2 ≠ 3 := by decide
    rcases ha_odd with rfl | rfl <;> rcases hb_odd with rfl | rfl
    · exact hno1 r (by simpa using hr')
    · exact hno3 r (by simpa using hr')
    · exact hno3 r (by simpa using hr')
    · exact hno1 r (by simpa [show (3 : ZMod 4) * 3 = 1 by decide] using hr')
  have hN_eq_rad : N = primeRadical (ZMod 4) (ZMod 4) := by
    apply le_antisymm
    · exact hcp.le_of_isSemiprimeSubmodule_of_pow_le isSemiprimeSubmodule_primeRadical hN_fi
        (by omega : 0 < 2) (by simp [submodulePow_succ_succ, hNN])
    · rw [primeRadical_def]
      exact sInf_le hN_prime
  exact ⟨hcp, hret, hGoldie, hN_ne_bot, hN_lt_top, hN_fi, hN_nil, hN_eq_rad⟩

end NonVacuity

end Papers.arxiv_2109_14043
