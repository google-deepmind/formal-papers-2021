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
public import PaperLib.RingTheory.Nilpotent.Levitzki
public import PaperLib.RingTheory.Nilpotent.PrimeRadical
public import PaperLib.RingTheory.OreLocalization.GoldieRing
public import PaperLib.RingTheory.OreLocalization.NonsingularModule.Annihilator
public import PaperLib.RingTheory.OreLocalization.UniformDimension
public import Mathlib.Algebra.Module.Projective
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.RingTheory.SimpleModule.Isotypic

/-!
# Preliminaries and Core Carriers for `arxiv-2109.14043`

This module formalizes Section 2 ("Preliminaries") of John A. Beachy and Mauricio
Medina-Bárcenas, *"The nilpotency of the prime radical of a Goldie module"*
(`arXiv:2109.14043v2`), together with the core definitions used across Sections 3–5:

1. **Relative projectivity**: `IsRelProjective`, `IsQuasiProjective`, `IsCoprodProjective`,
   closure under submodules, quotients, finite direct sums, finitely generated quasi-projective
   modules (Wisbauer 18.1–18.4), and quotients by fully invariant submodules (Vanaja Lemma 9).
2. **Submodule product and powers**: `submoduleProd` ($N_M K$), `submodulePow` ($N^\ell$),
   `IsNilpotentSubmodule`, Lemma 2.1 (`proddirsumm`), Lemma 2.2 (`fprod`), Lemma 2.3
   (`epiproduct`), left/right arbitrary-sum distributivity, and associativity
   (`submoduleProd_assoc`).
3. **Prime/semiprime submodules, Goldie modules, and Section 3–4 radicals/annihilators**:
   `IsPrimeSubmodule`, `IsSemiprimeSubmodule`, `IsPrimeModule`, `IsSemiprimeModule`,
   `IsAnnihilatorSubmodule`, `HasAnnihilatorACC`, `IsGoldieModule`, `IsNilSubmodule`,
   `IsLocallyNilpotentSubmodule`, `levitzkiRadical`, `primeRadical`, `leftAnnSubmodule`,
   `rightAnnSubmodule`, `relLeftAnn`, and `relRightAnn`.
-/

public section

namespace Papers.arxiv_2109_14043

universe u v w z

section RelativeProjectivity

variable (R : Type u) (M : Type v) (N : Type w)
variable [Ring R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- A left `R`-module `M` is *`N`-projective* (Section 2, line 114) if every `R`-linear map from `M`
into a quotient `N ⧸ K` lifts to an `R`-linear map `M →ₗ[R] N`. -/
def IsRelProjective : Prop :=
  ∀ (K : Submodule R N) (f : M →ₗ[R] N ⧸ K), ∃ g : M →ₗ[R] N, K.mkQ.comp g = f

/-- A left `R`-module `M` is *quasi-projective* (Section 2, line 114) if `M` is `M`-projective. -/
def IsQuasiProjective : Prop :=
  IsRelProjective R M M

/-- A left `R`-module `M` is *`M^(Λ)`-projective for every index set `Λ`* (Section 2, line 114;
projective in `σ[M]`, Wisbauer 18.3). -/
def IsCoprodProjective : Prop :=
  ∀ (Λ : Type v), IsRelProjective R M (Λ →₀ M)

variable {R M N}

theorem isRelProjective_def :
    IsRelProjective R M N =
      (∀ (K : Submodule R N) (f : M →ₗ[R] N ⧸ K), ∃ g : M →ₗ[R] N, K.mkQ.comp g = f) := by
  rfl

@[simp]
theorem isRelProjective_iff :
    IsRelProjective R M N ↔
      ∀ (K : Submodule R N) (f : M →ₗ[R] N ⧸ K), ∃ g : M →ₗ[R] N, K.mkQ.comp g = f := by
  rfl

theorem isQuasiProjective_def : IsQuasiProjective R M = IsRelProjective R M M := by
  rfl

@[simp]
theorem isQuasiProjective_iff : IsQuasiProjective R M ↔ IsRelProjective R M M := by
  rfl

theorem isCoprodProjective_def :
    IsCoprodProjective R M = (∀ (Λ : Type v), IsRelProjective R M (Λ →₀ M)) := by
  rfl

@[simp]
theorem isCoprodProjective_iff :
    IsCoprodProjective R M ↔ ∀ (Λ : Type v), IsRelProjective R M (Λ →₀ M) := by
  rfl

/-- An `N`-projective module `M` lifts along any surjective `R`-linear map `p : N →ₗ[R] L` into any
universe. -/
theorem IsRelProjective.exists_lift {L : Type z} [AddCommGroup L] [Module R L]
    (h : IsRelProjective R M N) (p : N →ₗ[R] L) (hp : Function.Surjective p) (f : M →ₗ[R] L) :
    ∃ g : M →ₗ[R] N, p.comp g = f := by
  let K : Submodule R N := LinearMap.ker p
  let e : (N ⧸ K) ≃ₗ[R] L := p.quotKerEquivOfSurjective hp
  obtain ⟨g, hg⟩ := h K (e.symm.toLinearMap.comp f)
  refine ⟨g, ?_⟩
  ext m
  have hm := LinearMap.congr_fun hg m
  simpa [K, e] using congrArg e hm

/-- `M` is `N`-projective if and only if for every module `L : Type w`, every surjective linear map
`p : N →ₗ[R] L`, and every linear map `f : M →ₗ[R] L`, there exists `g : M →ₗ[R] N` with
`p ∘ₗ g = f`. -/
theorem isRelProjective_iff_surjective :
    IsRelProjective R M N ↔
      ∀ (L : Type w) [AddCommGroup L] [Module R L] (p : N →ₗ[R] L),
        Function.Surjective p → ∀ (f : M →ₗ[R] L), ∃ g : M →ₗ[R] N, p.comp g = f := by
  refine ⟨fun h L _ _ p hp f ↦ h.exists_lift p hp f, fun h K f ↦ ?_⟩
  exact h (N ⧸ K) K.mkQ K.mkQ_surjective f

/-- If `M` is `N`-projective and `f : M →ₗ[R] L` has range contained in the range of
`p : N →ₗ[R] L`, then `f` lifts along `p` to `g : M →ₗ[R] N` with `p ∘ₗ g = f`. -/
theorem IsRelProjective.exists_lift_of_range_le {L : Type z} [AddCommGroup L] [Module R L]
    (h : IsRelProjective R M N) (p : N →ₗ[R] L) (f : M →ₗ[R] L)
    (hr : LinearMap.range f ≤ LinearMap.range p) :
    ∃ g : M →ₗ[R] N, p.comp g = f := by
  let p' : N →ₗ[R] LinearMap.range p := p.rangeRestrict
  have hp' : Function.Surjective p' := LinearMap.surjective_rangeRestrict p
  let f' : M →ₗ[R] LinearMap.range p :=
    f.codRestrict (LinearMap.range p) (fun m ↦ hr (LinearMap.mem_range_self f m))
  obtain ⟨g, hg⟩ := h.exists_lift p' hp' f'
  refine ⟨g, ?_⟩
  ext m
  exact congrArg Subtype.val (LinearMap.congr_fun hg m)

/-- **Azumaya's Lemma for submodules (Wisbauer 18.1)**: if `M` is `N`-projective and `N' ≤ N` is a
submodule, then `M` is `N'`-projective. -/
theorem IsRelProjective.of_submodule (h : IsRelProjective R M N) (N' : Submodule R N) :
    IsRelProjective R M N' := by
  intro K f
  let K' : Submodule R N := K.map N'.subtype
  have hKK' : K ≤ K'.comap N'.subtype := Submodule.le_comap_map N'.subtype K
  let j : (N' ⧸ K) →ₗ[R] (N ⧸ K') := Submodule.mapQ K K' N'.subtype hKK'
  obtain ⟨g, hg⟩ := h K' (j.comp f)
  have hg_mem : ∀ m : M, g m ∈ N' := by
    intro m
    obtain ⟨y, hy⟩ := K.mkQ_surjective (f m)
    have hgm : K'.mkQ (g m) = K'.mkQ (y : N) := by
      have h1 := LinearMap.congr_fun hg m
      simp only [LinearMap.comp_apply] at h1
      rw [h1, ← hy]
      rfl
    have hsub : g m - (y : N) ∈ K' := by
      rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sub, hgm, sub_self]
    have hsub' : g m - (y : N) ∈ N' := by
      rcases Submodule.mem_map.mp hsub with ⟨z, _, hz⟩
      rw [← hz]
      exact z.2
    simpa using N'.add_mem hsub' y.2
  let g' : M →ₗ[R] N' := g.codRestrict N' hg_mem
  refine ⟨g', ?_⟩
  ext m
  obtain ⟨y, hy⟩ := K.mkQ_surjective (f m)
  have h1 := LinearMap.congr_fun hg m
  simp only [LinearMap.comp_apply, ← hy] at h1
  have hsub : (g' m : N) - (y : N) ∈ K' := by
    change g m - (y : N) ∈ K'
    rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sub, h1]
    change K'.mkQ (N'.subtype y) - K'.mkQ ↑y = 0
    exact sub_self _
  have hsubK : g' m - y ∈ K := by
    rcases Submodule.mem_map.mp hsub with ⟨z, hzK, hz⟩
    have hzy : z = g' m - y := Subtype.ext hz
    exact hzy ▸ hzK
  rw [LinearMap.comp_apply, ← hy, Submodule.mkQ_apply, Submodule.mkQ_apply,
    Submodule.Quotient.eq]
  exact hsubK

/-- **Azumaya's Lemma for quotients (Wisbauer 18.1)**: if `M` is `N`-projective and
`p : N →ₗ[R] N''` is surjective, then `M` is `N''`-projective. -/
theorem IsRelProjective.of_surjective {N'' : Type z} [AddCommGroup N''] [Module R N'']
    (h : IsRelProjective R M N) (p : N →ₗ[R] N'') (hp : Function.Surjective p) :
    IsRelProjective R M N'' := by
  intro K f
  obtain ⟨g, hg⟩ := h.exists_lift (K.mkQ.comp p) (K.mkQ_surjective.comp hp) f
  exact ⟨p.comp g, by simpa [LinearMap.comp_assoc] using hg⟩

/-- **Wisbauer 18.2**: if `M` is `N₁`-projective and `N₂`-projective, then `M` is
`(N₁ × N₂)`-projective. -/
theorem IsRelProjective.prod {N₁ : Type w} {N₂ : Type z}
    [AddCommGroup N₁] [Module R N₁] [AddCommGroup N₂] [Module R N₂]
    (h₁ : IsRelProjective R M N₁) (h₂ : IsRelProjective R M N₂) :
    IsRelProjective R M (N₁ × N₂) := by
  intro K f
  let i₁ : N₁ →ₗ[R] N₁ × N₂ := LinearMap.inl R N₁ N₂
  let i₂ : N₂ →ₗ[R] N₁ × N₂ := LinearMap.inr R N₁ N₂
  let K₁ : Submodule R (N₁ × N₂) := K ⊔ LinearMap.range i₁
  let q : ((N₁ × N₂) ⧸ K) →ₗ[R] ((N₁ × N₂) ⧸ K₁) :=
    Submodule.factor (le_sup_left : K ≤ K₁)
  have hsurj₂ : Function.Surjective (K₁.mkQ.comp i₂) := by
    intro u
    obtain ⟨⟨x₁, x₂⟩, rfl⟩ := K₁.mkQ_surjective u
    refine ⟨x₂, ?_⟩
    simp only [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
    refine Submodule.mem_sup_right ⟨-x₁, ?_⟩
    ext <;> simp [i₁, i₂]
  obtain ⟨g₂, hg₂⟩ := h₂.exists_lift (K₁.mkQ.comp i₂) hsurj₂ (q.comp f)
  let f₁ : M →ₗ[R] (N₁ × N₂) ⧸ K := f - (K.mkQ.comp i₂).comp g₂
  have hrange₁ : LinearMap.range f₁ ≤ LinearMap.range (K.mkQ.comp i₁) := by
    rintro _ ⟨m, rfl⟩
    have hm : q (f₁ m) = 0 := by
      have hgm := LinearMap.congr_fun hg₂ m
      simp only [f₁, LinearMap.sub_apply, LinearMap.comp_apply, map_sub] at hgm ⊢
      change q (f m) - K₁.mkQ (i₂ (g₂ m)) = 0
      rw [hgm, sub_self]
    obtain ⟨x, hx⟩ := K.mkQ_surjective (f₁ m)
    have hxK₁ : x ∈ K₁ := by
      rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply]
      change q (K.mkQ x) = 0
      rw [hx, hm]
    rcases Submodule.mem_sup.mp hxK₁ with ⟨k, hk, _, ⟨n₁, rfl⟩, rfl⟩
    refine ⟨n₁, ?_⟩
    rw [← hx, LinearMap.comp_apply, map_add]
    have hk0 : K.mkQ k = 0 := (Submodule.Quotient.mk_eq_zero K).mpr hk
    rw [hk0, zero_add]
  obtain ⟨g₁, hg₁⟩ := h₁.exists_lift_of_range_le (K.mkQ.comp i₁) f₁ hrange₁
  refine ⟨i₁.comp g₁ + i₂.comp g₂, ?_⟩
  ext m
  have hm₁ := LinearMap.congr_fun hg₁ m
  simp only [f₁, LinearMap.comp_apply, LinearMap.add_apply, LinearMap.sub_apply, map_add] at hm₁ ⊢
  rw [hm₁, sub_add_cancel]

/-- Every `M^(Λ)`-projective module is quasi-projective. -/
theorem IsCoprodProjective.isQuasiProjective (h : IsCoprodProjective R M) :
    IsQuasiProjective R M := by
  have h1 : IsRelProjective R M (PUnit.{v + 1} →₀ M) := h PUnit.{v + 1}
  let p : (PUnit.{v + 1} →₀ M) →ₗ[R] M := Finsupp.lapply PUnit.unit
  have hp : Function.Surjective p := fun m ↦ ⟨Finsupp.single PUnit.unit m, by simp [p]⟩
  exact h1.of_surjective p hp

/-- Every projective `R`-module is `N`-projective for every `R`-module `N`. -/
theorem IsRelProjective.of_projective [Module.Projective R M] :
    IsRelProjective R M N := by
  intro K f
  exact Module.projective_lifting_property K.mkQ f K.mkQ_surjective

/-- Every projective `R`-module is `M^(Λ)`-projective for every index set `Λ`. -/
theorem IsCoprodProjective.of_projective [Module.Projective R M] :
    IsCoprodProjective R M := by
  exact fun _ ↦ IsRelProjective.of_projective

/-- If `M` is quasi-projective, then `M` is `(s →₀ M)`-projective for every finite set `s` (by
induction on `s`, Wisbauer 18.2). -/
theorem IsQuasiProjective.isRelProjective_finsupp_finset {α : Type z}
    (hM : IsQuasiProjective R M) (s : Finset α) :
    IsRelProjective R M ({x : α // x ∈ s} →₀ M) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro K f
    refine ⟨0, ?_⟩
    ext m
    exact Subsingleton.elim _ _
  | @insert a s ha ih =>
    have hprod : IsRelProjective R M (M × ({x : α // x ∈ s} →₀ M)) := hM.prod ih
    let ιs : ({x : α // x ∈ s} →₀ M) →ₗ[R] ({x : α // x ∈ insert a s} →₀ M) :=
      Finsupp.lsum ℤ (fun x ↦ Finsupp.lsingle ⟨x.1, Finset.mem_insert_of_mem x.2⟩)
    let p : (M × ({x : α // x ∈ s} →₀ M)) →ₗ[R] ({x : α // x ∈ insert a s} →₀ M) :=
      (Finsupp.lsingle ⟨a, Finset.mem_insert_self a s⟩).comp (LinearMap.fst R M _) +
        ιs.comp (LinearMap.snd R M _)
    have hp : Function.Surjective p := by
      intro v
      change v ∈ LinearMap.range p
      induction v using Finsupp.induction_linear with
      | zero => exact Submodule.zero_mem _
      | add u₁ u₂ hu₁ hu₂ => exact Submodule.add_mem _ hu₁ hu₂
      | single x m =>
        rcases x with ⟨x, hx⟩
        rcases Finset.mem_insert.mp hx with rfl | hxs
        · exact ⟨(m, 0), by simp [p]⟩
        · exact ⟨(0, Finsupp.single ⟨x, hxs⟩ m), by simp [p, ιs]⟩
    exact hprod.of_surjective p hp

/-- **Wisbauer 18.2**: Every finitely generated quasi-projective `R`-module is `M^(Λ)`-projective
for every index set `Λ`. -/
theorem IsQuasiProjective.isCoprodProjective_of_finite [Module.Finite R M]
    (hM : IsQuasiProjective R M) :
    IsCoprodProjective R M := by
  classical
  intro Λ K f
  rcases Module.Finite.fg_top (R := R) (M := M) with ⟨S, hS⟩
  choose rep hrep using fun m : S ↦ K.mkQ_surjective (f m.1)
  let s : Finset Λ := S.attach.biUnion (fun m ↦ (rep m).support)
  let ι : ({x : Λ // x ∈ s} →₀ M) →ₗ[R] (Λ →₀ M) :=
    Finsupp.lsum ℤ (fun x ↦ Finsupp.lsingle x.1)
  have hrange : LinearMap.range f ≤ LinearMap.range (K.mkQ.comp ι) := by
    rw [← Submodule.map_top, ← hS, Submodule.map_span_le]
    intro m hmS
    have hm_supp : (rep ⟨m, hmS⟩).support ⊆ s := by
      intro l hl
      exact Finset.mem_biUnion.mpr ⟨⟨m, hmS⟩, Finset.mem_attach _ _, hl⟩
    have hrep_mem : rep ⟨m, hmS⟩ ∈ LinearMap.range ι := by
      rw [← Finsupp.sum_single (rep ⟨m, hmS⟩), Finsupp.sum, ← Finset.sum_attach]
      refine Submodule.sum_mem (LinearMap.range ι) fun l _ ↦ ?_
      exact ⟨Finsupp.single ⟨l.1, hm_supp l.2⟩ (rep ⟨m, hmS⟩ l.1), by simp [ι]⟩
    rcases hrep_mem with ⟨w, hw⟩
    refine ⟨w, ?_⟩
    simp only [LinearMap.comp_apply, hw, hrep]
  have hs : IsRelProjective R M ({x : Λ // x ∈ s} →₀ M) :=
    hM.isRelProjective_finsupp_finset s
  obtain ⟨g, hg⟩ := hs.exists_lift_of_range_le (K.mkQ.comp ι) f hrange
  exact ⟨ι.comp g, by simpa [LinearMap.comp_assoc] using hg⟩

/-- **Wisbauer 18.4**: Every quasi-projective module `M` is semi-projective
(`Module.IsSemiProjective R M`). -/
theorem IsQuasiProjective.toIsSemiProjective (hM : IsQuasiProjective R M) :
    Module.IsSemiProjective R M := by
  classical
  rw [Module.isSemiProjective_iff]
  intro s φ hφ
  let E : ({ψ : Module.End R M // ψ ∈ s} →₀ M) →ₗ[R] M :=
    Finsupp.lsum ℤ (fun ψ ↦ ψ.1)
  have hrange : LinearMap.range φ ≤ LinearMap.range E := by
    refine hφ.trans ?_
    rw [iSup_le_iff]
    intro ψ
    rw [iSup_le_iff]
    intro hψ
    rintro _ ⟨m, rfl⟩
    refine ⟨Finsupp.single ⟨ψ, hψ⟩ m, ?_⟩
    simp [E]
  have hs : IsRelProjective R M ({ψ : Module.End R M // ψ ∈ s} →₀ M) :=
    hM.isRelProjective_finsupp_finset s
  obtain ⟨g, hg⟩ := hs.exists_lift_of_range_le E φ hrange
  have hφ_eq : φ = ∑ ψ ∈ s.attach, ψ.1 * ((Finsupp.lapply ψ).comp g) := by
    ext m
    have hm := LinearMap.congr_fun hg m
    rw [← hm, LinearMap.comp_apply]
    simp only [E, Finsupp.lsum_apply, LinearMap.coe_sum, Finset.sum_apply, mul_apply_eq_comp,
      LinearMap.comp_apply, Finsupp.lapply_apply]
    refine Finset.sum_subset (Finset.subset_univ (g m).support) ?_
    intro ψ _ hψ
    rw [Finsupp.notMem_support_iff.mp hψ]
    exact map_zero ψ.1
  rw [hφ_eq]
  refine Submodule.sum_mem _ ?_
  intro ψ _
  have hmem : ψ.1 ∈ Submodule.span (Module.End R M)ᵐᵒᵖ (s : Set (Module.End R M)) :=
    Submodule.subset_span ψ.2
  simpa [MulOpposite.smul_eq_mul_unop] using
    Submodule.smul_mem (Submodule.span (Module.End R M)ᵐᵒᵖ (s : Set (Module.End R M)))
      (MulOpposite.op ((Finsupp.lapply ψ).comp g)) hmem

/-- **Vanaja Lemma 9** (`\cite[Lemma 9]{vanmodules}`, Section 2, line 114): if `M` is
`M^(Λ)`-projective for every index set `Λ` and `K` is a fully invariant submodule of `M`, then
`M ⧸ K` is `(M ⧸ K)^(Λ)`-projective for every index set `Λ`. -/
theorem IsCoprodProjective.quotient (hM : IsCoprodProjective R M) {K : Submodule R M}
    (hK : K.IsFullyInvariant) :
    IsCoprodProjective R (M ⧸ K) := by
  intro Λ L f
  let π : M →ₗ[R] M ⧸ K := K.mkQ
  let Pmap : (Λ →₀ M) →ₗ[R] (Λ →₀ (M ⧸ K)) := Finsupp.mapRange.linearMap π
  have hPmap : Function.Surjective Pmap :=
    Finsupp.mapRange_surjective _ (map_zero π) K.mkQ_surjective
  obtain ⟨g, hg⟩ := (hM Λ).exists_lift (L.mkQ.comp Pmap) (L.mkQ_surjective.comp hPmap) (f.comp π)
  have hker : K ≤ LinearMap.ker (Pmap.comp g) := by
    intro x hx
    rw [LinearMap.mem_ker, LinearMap.comp_apply]
    ext l
    change π (g x l) = 0
    have hgl : g x l ∈ K := hK ((Finsupp.lapply l).comp g) hx
    exact (Submodule.Quotient.mk_eq_zero K).mpr hgl
  let gBar : (M ⧸ K) →ₗ[R] (Λ →₀ (M ⧸ K)) := K.liftQ (Pmap.comp g) hker
  refine ⟨gBar, ?_⟩
  ext m
  exact LinearMap.congr_fun hg m

/-- If `M` is quasi-projective and `K ≤ M` is fully invariant, then `M ⧸ K` is quasi-projective. -/
theorem IsQuasiProjective.quotient (hM : IsQuasiProjective R M) {K : Submodule R M}
    (hK : K.IsFullyInvariant) :
    IsQuasiProjective R (M ⧸ K) := by
  intro L f
  obtain ⟨g, hg⟩ := hM.exists_lift (L.mkQ.comp K.mkQ) (L.mkQ_surjective.comp K.mkQ_surjective)
    (f.comp K.mkQ)
  have hker : K ≤ LinearMap.ker (K.mkQ.comp g) := by
    intro x hx
    rw [LinearMap.mem_ker, LinearMap.comp_apply]
    exact (Submodule.Quotient.mk_eq_zero K).mpr (hK g hx)
  refine ⟨K.liftQ (K.mkQ.comp g) hker, ?_⟩
  ext m
  exact LinearMap.congr_fun hg m

/-- If `K ≤ M` is fully invariant, every endomorphism `f : M →ₗ[R] M` descends to
`fBar : (M ⧸ K) →ₗ[R] (M ⧸ K)` with `fBar ∘ₗ K.mkQ = K.mkQ ∘ₗ f`. -/
theorem exists_quotient_end_of_isFullyInvariant {K : Submodule R M} (hK : K.IsFullyInvariant)
    (f : M →ₗ[R] M) :
    ∃ fBar : (M ⧸ K) →ₗ[R] (M ⧸ K), fBar.comp K.mkQ = K.mkQ.comp f := by
  refine ⟨K.mapQ K f (hK f), ?_⟩
  ext m
  rfl

/-- If `M` is quasi-projective and `K, N ≤ M`, then every `fBar : (M ⧸ K) →ₗ[R] (M ⧸ K)` with
`range fBar ≤ N.map K.mkQ` lifts to `f : M →ₗ[R] M` with `range f ≤ N` and
`K.mkQ ∘ₗ f = fBar ∘ₗ K.mkQ`. -/
theorem IsQuasiProjective.exists_lift_quotient_end (hM : IsQuasiProjective R M)
    (K N : Submodule R M) (fBar : (M ⧸ K) →ₗ[R] (M ⧸ K))
    (hr : LinearMap.range fBar ≤ N.map K.mkQ) :
    ∃ f : M →ₗ[R] M, LinearMap.range f ≤ N ∧ K.mkQ.comp f = fBar.comp K.mkQ := by
  have hN : IsRelProjective R M N := hM.of_submodule N
  have hr' : LinearMap.range (fBar.comp K.mkQ) ≤ LinearMap.range (K.mkQ.comp N.subtype) := by
    refine (LinearMap.range_comp_le_range K.mkQ fBar).trans ?_
    refine hr.trans ?_
    rintro _ ⟨x, hxN, rfl⟩
    exact ⟨⟨x, hxN⟩, rfl⟩
  obtain ⟨g, hg⟩ := hN.exists_lift_of_range_le (K.mkQ.comp N.subtype) (fBar.comp K.mkQ) hr'
  refine ⟨N.subtype.comp g, ?_, ?_⟩
  · rintro _ ⟨m, rfl⟩
    exact (g m).2
  · simpa [LinearMap.comp_assoc] using hg

end RelativeProjectivity

section SubmoduleProduct

variable {R : Type u} {M : Type v} [Ring R] [AddCommGroup M] [Module R M]

/-- **Submodule product `N_M K`** (Section 2, line 121):
`N_M K = ∑ { f(N) | f ∈ Hom_R(M, K) }`. -/
def submoduleProd (N K : Submodule R M) : Submodule R M :=
  ⨆ (f : M →ₗ[R] M) (_ : LinearMap.range f ≤ K), N.map f

theorem submoduleProd_def (N K : Submodule R M) :
    submoduleProd N K = ⨆ (f : M →ₗ[R] M) (_ : LinearMap.range f ≤ K), N.map f := by
  rfl

/-- If `f : M →ₗ[R] M` satisfies `range f ≤ K`, then `N.map f ≤ submoduleProd N K`. -/
theorem map_le_submoduleProd {N K : Submodule R M} {f : M →ₗ[R] M}
    (hf : LinearMap.range f ≤ K) :
    N.map f ≤ submoduleProd N K := by
  exact le_iSup₂_of_le f hf le_rfl

/-- If `f : M →ₗ[R] M` satisfies `range f ≤ K` and `n ∈ N`, then `f n ∈ submoduleProd N K`. -/
theorem apply_mem_submoduleProd {N K : Submodule R M} {f : M →ₗ[R] M}
    (hf : LinearMap.range f ≤ K) {n : M} (hn : n ∈ N) :
    f n ∈ submoduleProd N K := by
  exact map_le_submoduleProd hf (Submodule.mem_map_of_mem hn)

/-- Universal upper-bound characterization of `submoduleProd N K ≤ L`. -/
@[simp]
theorem submoduleProd_le_iff {N K L : Submodule R M} :
    submoduleProd N K ≤ L ↔ ∀ f : M →ₗ[R] M, LinearMap.range f ≤ K → N.map f ≤ L := by
  exact iSup₂_le_iff

/-- `N_M K ≤ K`. -/
theorem submoduleProd_le_right (N K : Submodule R M) :
    submoduleProd N K ≤ K := by
  rw [submoduleProd_le_iff]
  intro f hf
  rintro _ ⟨x, _, rfl⟩
  exact hf (LinearMap.mem_range_self f x)

/-- If `N` is fully invariant in `M`, then `N_M K ≤ N`. -/
theorem submoduleProd_le_left_of_isFullyInvariant {N K : Submodule R M}
    (hN : N.IsFullyInvariant) :
    submoduleProd N K ≤ N := by
  rw [submoduleProd_le_iff]
  intro f _
  exact Submodule.map_le_iff_le_comap.mpr (hN f)

/-- Monotonicity of `submoduleProd` in the left argument. -/
theorem submoduleProd_mono_left {N₁ N₂ : Submodule R M} (h : N₁ ≤ N₂) (K : Submodule R M) :
    submoduleProd N₁ K ≤ submoduleProd N₂ K := by
  rw [submoduleProd_le_iff]
  intro f hf
  exact (Submodule.map_mono h).trans (map_le_submoduleProd hf)

/-- Monotonicity of `submoduleProd` in the right argument. -/
theorem submoduleProd_mono_right (N : Submodule R M) {K₁ K₂ : Submodule R M} (h : K₁ ≤ K₂) :
    submoduleProd N K₁ ≤ submoduleProd N K₂ := by
  rw [submoduleProd_le_iff]
  intro f hf
  exact map_le_submoduleProd (hf.trans h)

/-- Combined monotonicity of `submoduleProd`. -/
theorem submoduleProd_mono {N₁ N₂ K₁ K₂ : Submodule R M} (hN : N₁ ≤ N₂) (hK : K₁ ≤ K₂) :
    submoduleProd N₁ K₁ ≤ submoduleProd N₂ K₂ := by
  exact (submoduleProd_mono_left hN K₁).trans (submoduleProd_mono_right N₂ hK)

@[simp]
theorem submoduleProd_bot_left (K : Submodule R M) :
    submoduleProd (⊥ : Submodule R M) K = ⊥ := by
  simp [submoduleProd_def]

@[simp]
theorem submoduleProd_bot_right (N : Submodule R M) :
    submoduleProd N (⊥ : Submodule R M) = ⊥ := by
  exact le_bot_iff.mp (submoduleProd_le_right N ⊥)

@[simp]
theorem submoduleProd_self_top :
    submoduleProd (⊤ : Submodule R M) ⊤ = ⊤ := by
  refine top_unique ?_
  have hid : LinearMap.range (LinearMap.id : M →ₗ[R] M) ≤ ⊤ := le_top
  simpa using map_le_submoduleProd (N := ⊤) hid

/-- Left distributivity of `submoduleProd` over binary `⊔`. -/
theorem submoduleProd_sup_left (N₁ N₂ K : Submodule R M) :
    submoduleProd (N₁ ⊔ N₂) K = submoduleProd N₁ K ⊔ submoduleProd N₂ K := by
  apply le_antisymm
  · rw [submoduleProd_le_iff]
    intro f hf
    rw [Submodule.map_sup]
    exact sup_le_sup (map_le_submoduleProd hf) (map_le_submoduleProd hf)
  · exact sup_le (submoduleProd_mono_left le_sup_left K) (submoduleProd_mono_left le_sup_right K)

/-- Left distributivity of `submoduleProd` over arbitrary indexed suprema. -/
theorem submoduleProd_iSup_left {ι : Sort w} (N : ι → Submodule R M) (K : Submodule R M) :
    submoduleProd (⨆ i, N i) K = ⨆ i, submoduleProd (N i) K := by
  apply le_antisymm
  · rw [submoduleProd_le_iff]
    intro f hf
    rw [Submodule.map_iSup]
    exact iSup_mono fun i ↦ map_le_submoduleProd hf
  · exact iSup_le fun i ↦ submoduleProd_mono_left (le_iSup N i) K

/-- For any `N ≤ M`, `N_M M` is a fully invariant submodule of `M` containing `N`. -/
theorem isFullyInvariant_submoduleProd_top (N : Submodule R M) :
    (submoduleProd N ⊤).IsFullyInvariant := by
  intro g
  rw [← Submodule.map_le_iff_le_comap, submoduleProd_def, Submodule.map_iSup]
  refine iSup_le fun f ↦ ?_
  rw [Submodule.map_iSup]
  refine iSup_le fun _ ↦ ?_
  rw [← Submodule.map_comp]
  exact map_le_submoduleProd (f := g.comp f) le_top

/-- `N ≤ N_M M`. -/
theorem le_submoduleProd_top (N : Submodule R M) :
    N ≤ submoduleProd N ⊤ := by
  simpa using map_le_submoduleProd (N := N) (K := ⊤) (f := LinearMap.id) le_top

/-- A submodule `N ≤ M` is fully invariant if and only if `N_M M = N`. -/
theorem isFullyInvariant_iff_submoduleProd_top_eq (N : Submodule R M) :
    N.IsFullyInvariant ↔ submoduleProd N ⊤ = N := by
  refine ⟨fun hN ↦ le_antisymm (submoduleProd_le_left_of_isFullyInvariant hN)
    (le_submoduleProd_top N), fun h ↦ h ▸ isFullyInvariant_submoduleProd_top N⟩

/-- If `K` is fully invariant in `M`, then `N_M K` is fully invariant in `M` (Section 2,
line 122). -/
theorem isFullyInvariant_submoduleProd_right (N : Submodule R M) {K : Submodule R M}
    (hK : K.IsFullyInvariant) :
    (submoduleProd N K).IsFullyInvariant := by
  intro g
  rw [← Submodule.map_le_iff_le_comap, submoduleProd_def, Submodule.map_iSup]
  refine iSup_le fun f ↦ ?_
  rw [Submodule.map_iSup]
  refine iSup_le fun hf ↦ ?_
  rw [← Submodule.map_comp]
  have hgf : LinearMap.range (g.comp f) ≤ K := by
    rintro _ ⟨m, rfl⟩
    exact hK g (hf (LinearMap.mem_range_self f m))
  exact map_le_submoduleProd hgf

/-- **Lemma 2.1 (`proddirsumm`, First Half)**: For any submodule `N ≤ M` and `K, L ≤ N`,
`(K.map N.subtype)_M (L.map N.subtype) ≤ (K_N L).map N.subtype`. -/
theorem submoduleProd_map_subtype_le (N : Submodule R M) (K L : Submodule R N) :
    submoduleProd (K.map N.subtype) (L.map N.subtype) ≤ (submoduleProd K L).map N.subtype := by
  rw [submoduleProd_le_iff]
  intro f hf
  have hfN : ∀ x : N, f x.1 ∈ N := by
    intro x
    rcases Submodule.mem_map.mp (hf (LinearMap.mem_range_self f x.1)) with ⟨y, _, hy⟩
    rw [← hy]
    exact y.2
  let fN : N →ₗ[R] N := (f.comp N.subtype).codRestrict N hfN
  have hfNL : LinearMap.range fN ≤ L := by
    rintro _ ⟨x, rfl⟩
    rcases Submodule.mem_map.mp (hf (LinearMap.mem_range_self f x.1)) with ⟨y, hyL, hy⟩
    have hy' : y = fN x := Subtype.ext hy
    exact hy' ▸ hyL
  rw [← Submodule.map_comp]
  have hcomp : f.comp N.subtype = N.subtype.comp fN := rfl
  rw [hcomp, Submodule.map_comp]
  exact Submodule.map_mono (map_le_submoduleProd hfNL)

/-- **Lemma 2.1 (`proddirsumm`, Second Half)**: If `N` is a direct summand of `M`
(`IsCompl N P`), then `(K.map N.subtype)_M (L.map N.subtype) = (K_N L).map N.subtype` for all
`K, L ≤ N`. -/
theorem submoduleProd_map_subtype_eq_of_isCompl {N P : Submodule R M} (hNP : IsCompl N P)
    (K L : Submodule R N) :
    submoduleProd (K.map N.subtype) (L.map N.subtype) = (submoduleProd K L).map N.subtype := by
  refine le_antisymm (submoduleProd_map_subtype_le N K L) ?_
  rw [Submodule.map_le_iff_le_comap, submoduleProd_le_iff]
  intro g hg
  let πN : M →ₗ[R] N := N.projectionOnto P hNP
  let f : M →ₗ[R] M := N.subtype.comp (g.comp πN)
  have hf : LinearMap.range f ≤ L.map N.subtype := by
    rintro _ ⟨m, rfl⟩
    exact Submodule.mem_map_of_mem (hg (LinearMap.mem_range_self g (πN m)))
  rintro _ ⟨x, hxK, rfl⟩
  rw [Submodule.mem_comap]
  have hπx : πN (N.subtype x) = x := N.projectionOnto_apply_left hNP x
  have hfx : f (N.subtype x) = N.subtype (g x) := congrArg (N.subtype.comp g) hπx
  rw [← hfx]
  exact apply_mem_submoduleProd hf (Submodule.mem_map_of_mem hxK)

/-- **Lemma 2.2 (`fprod`, Part 1)**: If `M` is quasi-projective, `A, B ≤ M`, and
`f : M →ₗ[R] M`, then `(A_M B).map f = A_M (B.map f)`. -/
theorem IsQuasiProjective.map_submoduleProd (hM : IsQuasiProjective R M)
    (A B : Submodule R M) (f : M →ₗ[R] M) :
    (submoduleProd A B).map f = submoduleProd A (B.map f) := by
  apply le_antisymm
  · rw [submoduleProd_def, Submodule.map_iSup]
    refine iSup_le fun g ↦ ?_
    rw [Submodule.map_iSup]
    refine iSup_le fun hg ↦ ?_
    rw [← Submodule.map_comp]
    have hfg : LinearMap.range (f.comp g) ≤ B.map f := by
      rw [LinearMap.range_comp]
      exact Submodule.map_mono hg
    exact map_le_submoduleProd hfg
  · rw [submoduleProd_le_iff]
    intro h hh
    have hB : IsRelProjective R M B := hM.of_submodule B
    have hrange : LinearMap.range h ≤ LinearMap.range (f.comp B.subtype) := by
      simpa [LinearMap.range_comp, Submodule.range_subtype] using hh
    obtain ⟨g, hg⟩ := hB.exists_lift_of_range_le (f.comp B.subtype) h hrange
    have hgB : LinearMap.range (B.subtype.comp g) ≤ B := by
      rintro _ ⟨m, rfl⟩
      exact (g m).2
    have hcomp : h = f.comp (B.subtype.comp g) := by
      simpa [LinearMap.comp_assoc] using hg.symm
    rw [hcomp, Submodule.map_comp]
    exact Submodule.map_mono (map_le_submoduleProd hgB)

/-- **Lemma 2.2 (`fprod`, Part 2)**: For any `A, B ≤ M` and `f : M →ₗ[R] M`,
`(A.map f)_M B ≤ A_M B`. -/
theorem submoduleProd_map_left_le (A B : Submodule R M) (f : M →ₗ[R] M) :
    submoduleProd (A.map f) B ≤ submoduleProd A B := by
  rw [submoduleProd_le_iff]
  intro g hg
  rw [← Submodule.map_comp]
  have hgf : LinearMap.range (g.comp f) ≤ B :=
    (LinearMap.range_comp_le_range f g).trans hg
  exact map_le_submoduleProd hgf

/-- **Lemma 2.3 (`epiproduct`, General Form)**: If `M` is quasi-projective, `K ≤ M` is fully
invariant, and `A, B ≤ M`, then `K.mkQ (A_M B) = (K.mkQ A)_{M ⧸ K} (K.mkQ B)`. -/
theorem IsQuasiProjective.map_mkQ_submoduleProd (hM : IsQuasiProjective R M)
    {K : Submodule R M} (hK : K.IsFullyInvariant) (A B : Submodule R M) :
    (submoduleProd A B).map K.mkQ = submoduleProd (A.map K.mkQ) (B.map K.mkQ) := by
  apply le_antisymm
  · rw [submoduleProd_def, Submodule.map_iSup]
    refine iSup_le fun f ↦ ?_
    rw [Submodule.map_iSup]
    refine iSup_le fun hf ↦ ?_
    obtain ⟨fBar, hfBar⟩ := exists_quotient_end_of_isFullyInvariant hK f
    have hrange : LinearMap.range fBar ≤ B.map K.mkQ := by
      rintro _ ⟨m, rfl⟩
      obtain ⟨m, rfl⟩ := K.mkQ_surjective m
      have hm : fBar (K.mkQ m) = K.mkQ (f m) := LinearMap.congr_fun hfBar m
      rw [hm]
      exact Submodule.mem_map_of_mem (hf (LinearMap.mem_range_self f m))
    rw [← Submodule.map_comp, ← hfBar, Submodule.map_comp]
    exact map_le_submoduleProd hrange
  · rw [submoduleProd_le_iff]
    intro fBar hfBar
    obtain ⟨f, hfB, hf⟩ := hM.exists_lift_quotient_end K B fBar hfBar
    rw [← Submodule.map_comp, ← hf, Submodule.map_comp]
    exact Submodule.map_mono (map_le_submoduleProd hfB)

/-- **Lemma 2.3 (`epiproduct`, Paper Statement)**: If `M` is quasi-projective and `K, N ≤ M` with
`K` fully invariant in `M`, then `K.mkQ (N_M N) = (K.mkQ N)_{M ⧸ K} (K.mkQ N)`. -/
theorem IsQuasiProjective.epiproduct (hM : IsQuasiProjective R M)
    {K : Submodule R M} (hK : K.IsFullyInvariant) (N : Submodule R M) :
    (submoduleProd N N).map K.mkQ = submoduleProd (N.map K.mkQ) (N.map K.mkQ) := by
  exact hM.map_mkQ_submoduleProd hK N N

/-- Right distributivity of `submoduleProd` over arbitrary `sSup` when `M` is
`M^(Λ)`-projective for every index set `Λ`. -/
theorem IsCoprodProjective.submoduleProd_sSup_right (hM : IsCoprodProjective R M)
    (N : Submodule R M) (S : Set (Submodule R M)) :
    submoduleProd N (sSup S) = ⨆ K ∈ S, submoduleProd N K := by
  classical
  apply le_antisymm
  · rw [submoduleProd_le_iff]
    intro f hf
    let D : Submodule R (S →₀ M) :=
      { carrier := {v : S →₀ M | ∀ K : S, v K ∈ K.1}
        add_mem' := fun hv hw K ↦ K.1.add_mem (hv K) (hw K)
        zero_mem' := fun K ↦ K.1.zero_mem
        smul_mem' := fun r _ hv K ↦ K.1.smul_mem r (hv K) }
    let sumMap : D →ₗ[R] M := (Finsupp.lsum ℤ (fun _ : S ↦ LinearMap.id)).comp D.subtype
    have hrange : LinearMap.range f ≤ LinearMap.range sumMap := by
      refine hf.trans ?_
      rw [sSup_le_iff]
      intro K hKS m hmK
      let v : S →₀ M := Finsupp.single ⟨K, hKS⟩ m
      have hvD : v ∈ D := by
        intro L
        by_cases hLK : L = ⟨K, hKS⟩
        · subst hLK
          simpa [v] using hmK
        · simp [v, Finsupp.single_eq_of_ne hLK]
      refine ⟨⟨v, hvD⟩, ?_⟩
      simp [sumMap, v]
    have hD : IsRelProjective R M D := (hM S).of_submodule D
    obtain ⟨g, hg⟩ := hD.exists_lift_of_range_le sumMap f hrange
    rintro _ ⟨n, hnN, rfl⟩
    have hfn : f n = ∑ K ∈ (g n).1.support, (g n).1 K := by
      have hm := LinearMap.congr_fun hg n
      rw [← hm]
      simp [sumMap]
      rfl
    rw [hfn]
    refine Submodule.sum_mem _ ?_
    intro K _
    let gK : M →ₗ[R] M := ((Finsupp.lapply K).comp D.subtype).comp g
    have hgK : LinearMap.range gK ≤ K.1 := by
      rintro _ ⟨m, rfl⟩
      exact (g m).2 K
    have hmem : gK n ∈ submoduleProd N K.1 := apply_mem_submoduleProd hgK hnN
    have hle : submoduleProd N K.1 ≤ ⨆ L ∈ S, submoduleProd N L :=
      le_iSup₂_of_le K.1 K.2 le_rfl
    exact hle hmem
  · exact iSup₂_le fun K hK ↦ submoduleProd_mono_right N (le_sSup hK)

/-- Right distributivity of `submoduleProd` over arbitrary indexed suprema when `M` is
`M^(Λ)`-projective for every index set `Λ`. -/
theorem IsCoprodProjective.submoduleProd_iSup_right {ι : Sort w}
    (hM : IsCoprodProjective R M) (N : Submodule R M) (K : ι → Submodule R M) :
    submoduleProd N (⨆ i, K i) = ⨆ i, submoduleProd N (K i) := by
  rw [← sSup_range, hM.submoduleProd_sSup_right, iSup_range]

/-- Right distributivity of `submoduleProd` over binary `⊔` when `M` is
`M^(Λ)`-projective for every index set `Λ`. -/
theorem IsCoprodProjective.submoduleProd_sup_right (hM : IsCoprodProjective R M)
    (N K₁ K₂ : Submodule R M) :
    submoduleProd N (K₁ ⊔ K₂) = submoduleProd N K₁ ⊔ submoduleProd N K₂ := by
  rw [sup_eq_iSup, hM.submoduleProd_iSup_right, iSup_bool_eq, cond, cond]

/-- **Associativity of the submodule product** (`\cite[Proposition 5.6]{beachy2002m}`, Section 2,
line 122): if `M` is `M^(Λ)`-projective for every index set `Λ`, then
`(A_M B)_M C = A_M (B_M C)` for all `A, B, C ≤ M`. -/
theorem IsCoprodProjective.submoduleProd_assoc (hM : IsCoprodProjective R M)
    (A B C : Submodule R M) :
    submoduleProd (submoduleProd A B) C = submoduleProd A (submoduleProd B C) := by
  have hQP : IsQuasiProjective R M := hM.isQuasiProjective
  apply le_antisymm
  · rw [submoduleProd_le_iff]
    intro f hf
    rw [hQP.map_submoduleProd A B f]
    exact submoduleProd_mono_right A (map_le_submoduleProd hf)
  · rw [submoduleProd_def B C, hM.submoduleProd_iSup_right]
    refine iSup_le fun f ↦ ?_
    rw [hM.submoduleProd_iSup_right]
    refine iSup_le fun hf ↦ ?_
    rw [← hQP.map_submoduleProd A B f]
    exact map_le_submoduleProd hf

/-- `(A_M M)_M B = A_M B` for all `A, B ≤ M`. -/
theorem submoduleProd_top_left (A B : Submodule R M) :
    submoduleProd (submoduleProd A ⊤) B = submoduleProd A B := by
  apply le_antisymm
  · rw [submoduleProd_le_iff]
    intro g hg
    rw [submoduleProd_def A ⊤, Submodule.map_iSup]
    refine iSup_le fun f ↦ ?_
    rw [Submodule.map_iSup]
    refine iSup_le fun _ ↦ ?_
    rw [← Submodule.map_comp]
    exact map_le_submoduleProd ((LinearMap.range_comp_le_range f g).trans hg)
  · exact submoduleProd_mono_left (le_submoduleProd_top A) B

/-- **Powers of a submodule `N^ℓ`** (Section 2, line 122):
`N^0 = ⊤`, `N^1 = N`, and `N^(ℓ+1) = (N^ℓ)_M N` for `ℓ ≥ 1`. -/
def submodulePow (N : Submodule R M) : ℕ → Submodule R M
  | 0 => ⊤
  | 1 => N
  | l + 2 => submoduleProd (submodulePow N (l + 1)) N

@[simp]
theorem submodulePow_zero (N : Submodule R M) :
    submodulePow N 0 = ⊤ := by
  rfl

@[simp]
theorem submodulePow_one (N : Submodule R M) :
    submodulePow N 1 = N := by
  rfl

@[simp]
theorem submodulePow_succ_succ (N : Submodule R M) (l : ℕ) :
    submodulePow N (l + 2) = submoduleProd (submodulePow N (l + 1)) N := by
  rfl

theorem submodulePow_succ {N : Submodule R M} {l : ℕ} (hl : 0 < l) :
    submodulePow N (l + 1) = submoduleProd (submodulePow N l) N := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hl.ne'
  rfl

@[simp]
theorem submodulePow_bot {l : ℕ} (hl : 0 < l) :
    submodulePow (⊥ : Submodule R M) l = ⊥ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hl.ne'
  cases k with
  | zero => rfl
  | succ k => simp [submodulePow]

/-- Monotonicity of `submodulePow N l` in `N`. -/
theorem submodulePow_mono {N K : Submodule R M} (h : N ≤ K) :
    ∀ l : ℕ, submodulePow N l ≤ submodulePow K l
  | 0 => le_rfl
  | 1 => h
  | l + 2 => submoduleProd_mono (submodulePow_mono h (l + 1)) h

/-- For `l ≥ 1`, `N^l ≤ N`. -/
theorem submodulePow_le_self (N : Submodule R M) :
    ∀ {l : ℕ}, 0 < l → submodulePow N l ≤ N
  | 1, _ => le_rfl
  | _ + 2, _ => submoduleProd_le_right _ N

/-- `(⊤ : Submodule R M)` is fully invariant. -/
theorem isFullyInvariant_top : (⊤ : Submodule R M).IsFullyInvariant := by
  intro _
  exact le_top

/-- `(⊥ : Submodule R M)` is fully invariant. -/
theorem isFullyInvariant_bot : (⊥ : Submodule R M).IsFullyInvariant := by
  intro f
  simp

/-- If `N` is fully invariant, then `N^l` is fully invariant for all `l : ℕ`. -/
theorem isFullyInvariant_submodulePow {N : Submodule R M} (hN : N.IsFullyInvariant) :
    ∀ l : ℕ, (submodulePow N l).IsFullyInvariant
  | 0 => isFullyInvariant_top
  | 1 => hN
  | l + 2 => isFullyInvariant_submoduleProd_right (submodulePow N (l + 1)) hN

/-- If `M` is `M^(Λ)`-projective, then `N^(a + b) = (N^a)_M (N^b)` for all `a, b ≥ 1`. -/
theorem IsCoprodProjective.submodulePow_add (hM : IsCoprodProjective R M)
    (N : Submodule R M) {a : ℕ} (ha : 0 < a) :
    ∀ {b : ℕ}, 0 < b → submodulePow N (a + b) = submoduleProd (submodulePow N a) (submodulePow N b)
  | 1, _ => submodulePow_succ ha
  | b + 2, _ => by
      have hb : 0 < b + 1 := Nat.succ_pos b
      have hab : 0 < a + (b + 1) := Nat.add_pos_left ha _
      have hadd : a + (b + 2) = (a + (b + 1)) + 1 := by omega
      rw [hadd, submodulePow_succ hab,
        hM.submodulePow_add N ha hb, hM.submoduleProd_assoc, ← submodulePow_succ hb]

/-- For `a ≥ 1`, `N^(a + 1) ≤ N^a` whenever `M` is `M^(Λ)`-projective. -/
theorem IsCoprodProjective.submodulePow_succ_le (hM : IsCoprodProjective R M)
    (N : Submodule R M) :
    ∀ {a : ℕ}, 0 < a → submodulePow N (a + 1) ≤ submodulePow N a
  | 1, _ => submoduleProd_le_right N N
  | a + 2, _ => by
      have hadd : a + 2 + 1 = 1 + (a + 2) := by omega
      rw [hadd, hM.submodulePow_add N Nat.one_pos (Nat.succ_pos (a + 1)), submodulePow_one]
      exact submoduleProd_le_right N (submodulePow N (a + 2))

/-- Antitonicity of `submodulePow N` for `1 ≤ a ≤ b` when `M` is `M^(Λ)`-projective. -/
theorem IsCoprodProjective.submodulePow_anti (hM : IsCoprodProjective R M)
    (N : Submodule R M) {a b : ℕ} (ha : 0 < a) (hab : a ≤ b) :
    submodulePow N b ≤ submodulePow N a := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction d with
  | zero => simp
  | succ d ih =>
    have had : 0 < a + d := Nat.add_pos_left ha d
    exact (hM.submodulePow_succ_le N had).trans (ih (Nat.le_add_right a d))

/-- **Lemma 2.3 (`epiproduct` for powers)**: If `M` is quasi-projective and `K ≤ M` is fully
invariant, then `K.mkQ (N^l) = (K.mkQ N)^l` for all `l ≥ 1`. -/
theorem IsQuasiProjective.map_mkQ_submodulePow (hM : IsQuasiProjective R M)
    {K : Submodule R M} (hK : K.IsFullyInvariant) (N : Submodule R M) :
    ∀ {l : ℕ}, 0 < l → (submodulePow N l).map K.mkQ = submodulePow (N.map K.mkQ) l
  | 1, _ => rfl
  | l + 2, _ => by
      rw [submodulePow_succ_succ, submodulePow_succ_succ,
        hM.map_mkQ_submoduleProd hK, hM.map_mkQ_submodulePow hK N (Nat.succ_pos l)]

/-- A submodule `N ≤ M` is *nilpotent* (Section 2, line 123) if `N^ℓ = ⊥` for some `ℓ > 0`. -/
def IsNilpotentSubmodule (N : Submodule R M) : Prop :=
  ∃ l > 0, submodulePow N l = ⊥

theorem isNilpotentSubmodule_def (N : Submodule R M) :
    IsNilpotentSubmodule N = (∃ l > 0, submodulePow N l = ⊥) := by
  rfl

@[simp]
theorem isNilpotentSubmodule_iff (N : Submodule R M) :
    IsNilpotentSubmodule N ↔ ∃ l > 0, submodulePow N l = ⊥ := by
  rfl

theorem isNilpotentSubmodule_bot :
    IsNilpotentSubmodule (⊥ : Submodule R M) := by
  exact ⟨1, Nat.one_pos, rfl⟩

theorem IsNilpotentSubmodule.mono {N K : Submodule R M} (hNK : N ≤ K)
    (hK : IsNilpotentSubmodule K) :
    IsNilpotentSubmodule N := by
  rcases hK with ⟨l, hl, hKl⟩
  exact ⟨l, hl, le_bot_iff.mp ((submodulePow_mono hNK l).trans hKl.le)⟩

end SubmoduleProduct

section PrimeAndGoldieModules

variable {R : Type u} {M : Type v} [Ring R] [AddCommGroup M] [Module R M]

/-- A proper fully invariant submodule `P < M` is a *prime submodule* (Section 2, line 165;
Raggi et al. `\cite{raggiprime}`) if `N_M K ≤ P` implies `N ≤ P` or `K ≤ P` for all fully
invariant submodules `N, K ≤ M`. -/
def IsPrimeSubmodule (P : Submodule R M) : Prop :=
  P.IsFullyInvariant ∧ P ≠ ⊤ ∧
    ∀ ⦃N K : Submodule R M⦄, N.IsFullyInvariant → K.IsFullyInvariant →
      submoduleProd N K ≤ P → N ≤ P ∨ K ≤ P

theorem isPrimeSubmodule_def (P : Submodule R M) :
    IsPrimeSubmodule P =
      (P.IsFullyInvariant ∧ P ≠ ⊤ ∧
        ∀ ⦃N K : Submodule R M⦄, N.IsFullyInvariant → K.IsFullyInvariant →
          submoduleProd N K ≤ P → N ≤ P ∨ K ≤ P) := by
  rfl

@[simp]
theorem isPrimeSubmodule_iff (P : Submodule R M) :
    IsPrimeSubmodule P ↔
      P.IsFullyInvariant ∧ P ≠ ⊤ ∧
        ∀ ⦃N K : Submodule R M⦄, N.IsFullyInvariant → K.IsFullyInvariant →
          submoduleProd N K ≤ P → N ≤ P ∨ K ≤ P := by
  rfl

/-- A fully invariant submodule `P ≤ M` is a *semiprime submodule* (Section 2, line 165;
Raggi et al. `\cite{raggisemiprime}`) if `N_M N ≤ P` implies `N ≤ P` for all fully invariant
submodules `N ≤ M`. -/
def IsSemiprimeSubmodule (P : Submodule R M) : Prop :=
  P.IsFullyInvariant ∧
    ∀ ⦃N : Submodule R M⦄, N.IsFullyInvariant → submoduleProd N N ≤ P → N ≤ P

theorem isSemiprimeSubmodule_def (P : Submodule R M) :
    IsSemiprimeSubmodule P =
      (P.IsFullyInvariant ∧
        ∀ ⦃N : Submodule R M⦄, N.IsFullyInvariant → submoduleProd N N ≤ P → N ≤ P) := by
  rfl

@[simp]
theorem isSemiprimeSubmodule_iff (P : Submodule R M) :
    IsSemiprimeSubmodule P ↔
      P.IsFullyInvariant ∧
        ∀ ⦃N : Submodule R M⦄, N.IsFullyInvariant → submoduleProd N N ≤ P → N ≤ P := by
  rfl

/-- Every prime submodule is a semiprime submodule. -/
theorem IsPrimeSubmodule.isSemiprimeSubmodule {P : Submodule R M} (hP : IsPrimeSubmodule P) :
    IsSemiprimeSubmodule P := by
  exact ⟨hP.1, fun _ hN hNN ↦ (hP.2.2 hN hN hNN).elim id id⟩

theorem isSemiprimeSubmodule_top :
    IsSemiprimeSubmodule (⊤ : Submodule R M) := by
  exact ⟨isFullyInvariant_top, fun _ _ _ ↦ le_top⟩

variable (R M) in
/-- A module `M` is a *prime module* (Section 2, line 165) if `⊥` is a prime submodule of `M`. -/
def IsPrimeModule : Prop :=
  IsPrimeSubmodule (⊥ : Submodule R M)

variable (R M) in
/-- A module `M` is a *semiprime module* (Section 2, line 165) if `⊥` is a semiprime submodule of
`M`. -/
def IsSemiprimeModule : Prop :=
  IsSemiprimeSubmodule (⊥ : Submodule R M)

theorem isPrimeModule_def :
    IsPrimeModule R M = IsPrimeSubmodule (⊥ : Submodule R M) := by
  rfl

@[simp]
theorem isPrimeModule_iff :
    IsPrimeModule R M ↔ IsPrimeSubmodule (⊥ : Submodule R M) := by
  rfl

theorem isSemiprimeModule_def :
    IsSemiprimeModule R M = IsSemiprimeSubmodule (⊥ : Submodule R M) := by
  rfl

@[simp]
theorem isSemiprimeModule_iff :
    IsSemiprimeModule R M ↔ IsSemiprimeSubmodule (⊥ : Submodule R M) := by
  rfl

/-- A submodule `A ≤ M` is an *annihilator submodule* (Section 2, line 165; Section 4, line 414)
if `A = ⋂_{f ∈ Y} ker f` (`Module.subRightAnnihilator Y`) for some subset `Y ⊆ End_R(M)`. -/
def IsAnnihilatorSubmodule (A : Submodule R M) : Prop :=
  ∃ Y : Set (Module.End R M), A = ⨅ f ∈ Y, LinearMap.ker f

theorem isAnnihilatorSubmodule_def (A : Submodule R M) :
    IsAnnihilatorSubmodule A = (∃ Y : Set (Module.End R M), A = ⨅ f ∈ Y, LinearMap.ker f) := by
  rfl

@[simp]
theorem isAnnihilatorSubmodule_iff (A : Submodule R M) :
    IsAnnihilatorSubmodule A ↔ ∃ Y : Set (Module.End R M), A = ⨅ f ∈ Y, LinearMap.ker f := by
  rfl

/-- `Module.subRightAnnihilator Y` equals `⨅ f ∈ Y, LinearMap.ker f`. -/
theorem subRightAnnihilator_eq_biInf_ker (Y : Set (Module.End R M)) :
    Module.subRightAnnihilator Y = ⨅ f ∈ Y, LinearMap.ker f := by
  ext m
  simp [Submodule.mem_iInf]

variable (R M) in
/-- An `R`-module `M` satisfies *ACC on annihilators* (Section 2, line 165; Section 4, line 414)
if the poset of annihilator submodules `{ ⋂_{f ∈ Y} ker f | Y ⊆ End_R(M) }` satisfies the ascending
chain condition (`WellFoundedGT`). -/
def HasAnnihilatorACC : Prop :=
  WellFoundedGT {A : Submodule R M // IsAnnihilatorSubmodule A}

theorem hasAnnihilatorACC_def :
    HasAnnihilatorACC R M = WellFoundedGT {A : Submodule R M // IsAnnihilatorSubmodule A} := by
  rfl

@[simp]
theorem hasAnnihilatorACC_iff :
    HasAnnihilatorACC R M ↔ WellFoundedGT {A : Submodule R M // IsAnnihilatorSubmodule A} := by
  rfl

variable (R M) in
/-- A left `R`-module `M` is a *Goldie module* (Section 2, line 165; Medina-Bárcenas
`\cite{maugoldie}`) if `M` satisfies ACC on annihilators and has finite uniform (Goldie)
dimension. -/
def IsGoldieModule : Prop :=
  HasAnnihilatorACC R M ∧ Module.HasFiniteGoldieDim R M

theorem isGoldieModule_def :
    IsGoldieModule R M = (HasAnnihilatorACC R M ∧ Module.HasFiniteGoldieDim R M) := by
  rfl

@[simp]
theorem isGoldieModule_iff :
    IsGoldieModule R M ↔ HasAnnihilatorACC R M ∧ Module.HasFiniteGoldieDim R M := by
  rfl

theorem IsGoldieModule.hasAnnihilatorACC (h : IsGoldieModule R M) :
    HasAnnihilatorACC R M := by
  exact h.1

theorem IsGoldieModule.hasFiniteGoldieDim (h : IsGoldieModule R M) :
    Module.HasFiniteGoldieDim R M := by
  exact h.2

end PrimeAndGoldieModules

section Section3And4Carriers

variable {R : Type u} {M : Type v} [Ring R] [AddCommGroup M] [Module R M]

/-- **Definition 3.1 (`IsNilSubmodule`)**: A submodule `N` of `M` is a *nil-submodule* if for every
`n ∈ N`, every `f ∈ End_R(M)` with `range f ≤ R ∙ n` is nilpotent. -/
def IsNilSubmodule (N : Submodule R M) : Prop :=
  ∀ n ∈ N, ∀ f : Module.End R M, LinearMap.range f ≤ Submodule.span R {n} → IsNilpotent f

theorem isNilSubmodule_def (N : Submodule R M) :
    IsNilSubmodule N =
      (∀ n ∈ N, ∀ f : Module.End R M,
        LinearMap.range f ≤ Submodule.span R {n} → IsNilpotent f) := by
  rfl

@[simp]
theorem isNilSubmodule_iff (N : Submodule R M) :
    IsNilSubmodule N ↔
      ∀ n ∈ N, ∀ f : Module.End R M,
        LinearMap.range f ≤ Submodule.span R {n} → IsNilpotent f := by
  rfl

/-- Left-associated product `(A₁)_M (A₂)_M ⋯ _M (A_k)` of a list of submodules of `M`. -/
def submoduleListProd : List (Submodule R M) → Submodule R M
  | [] => ⊤
  | A :: As => List.foldl submoduleProd A As

@[simp]
theorem submoduleListProd_nil :
    submoduleListProd ([] : List (Submodule R M)) = ⊤ := by
  rfl

theorem submoduleListProd_singleton (A : Submodule R M) :
    submoduleListProd [A] = A := by
  rfl

@[simp]
theorem submoduleListProd_cons (A : Submodule R M) (As : List (Submodule R M)) :
    submoduleListProd (A :: As) = List.foldl submoduleProd A As := by
  rfl

/-- **Definition 3.3 (`IsLocallyNilpotentSubmodule`)**: A submodule `N ≤ M` is *locally nilpotent*
if for every finite subset `F ⊆ N`, there exists an integer `ℓ > 0` such that the product of any
`ℓ` cyclic submodules generated by elements of `F` is `⊥`. -/
def IsLocallyNilpotentSubmodule (N : Submodule R M) : Prop :=
  ∀ F : Finset M, (↑F : Set M) ⊆ (N : Set M) →
    ∃ l > 0, ∀ L : List M, L.length = l → (∀ x ∈ L, x ∈ F) →
      submoduleListProd (L.map (fun x ↦ Submodule.span R {x})) = ⊥

theorem isLocallyNilpotentSubmodule_def (N : Submodule R M) :
    IsLocallyNilpotentSubmodule N =
      (∀ F : Finset M, (↑F : Set M) ⊆ (N : Set M) →
        ∃ l > 0, ∀ L : List M, L.length = l → (∀ x ∈ L, x ∈ F) →
          submoduleListProd (L.map (fun x ↦ Submodule.span R {x})) = ⊥) := by
  rfl

@[simp]
theorem isLocallyNilpotentSubmodule_iff (N : Submodule R M) :
    IsLocallyNilpotentSubmodule N ↔
      ∀ F : Finset M, (↑F : Set M) ⊆ (N : Set M) →
        ∃ l > 0, ∀ L : List M, L.length = l → (∀ x ∈ L, x ∈ F) →
          submoduleListProd (L.map (fun x ↦ Submodule.span R {x})) = ⊥ := by
  rfl

variable (R M) in
/-- **The sum of all locally nilpotent submodules `𝔏(M)`** (Proposition 3.10, line 299). -/
def levitzkiRadical : Submodule R M :=
  sSup {N : Submodule R M | IsLocallyNilpotentSubmodule N}

theorem levitzkiRadical_def :
    levitzkiRadical R M = sSup {N : Submodule R M | IsLocallyNilpotentSubmodule N} := by
  rfl

variable (R M) in
/-- **Definition 3.12 (`primeRadical`)**: The *prime radical* of a module `M` is the intersection
of all prime submodules of `M`. -/
def primeRadical : Submodule R M :=
  sInf {P : Submodule R M | IsPrimeSubmodule P}

theorem primeRadical_def :
    primeRadical R M = sInf {P : Submodule R M | IsPrimeSubmodule P} := by
  rfl

variable (R) in
/-- **Section 4 (`l_S(X)`)**: The left annihilator in `S = End_R(M)` of a subset `X ⊆ M`
(Section 4, line 413): `l_S(X) = { f ∈ S | f(X) = 0 }`. -/
def endSetLeftAnn (X : Set M) : Ideal (Module.End R M) :=
  Module.endLeftAnnihilator (Submodule.span R X)

@[simp]
theorem mem_endSetLeftAnn_iff {X : Set M} {f : Module.End R M} :
    f ∈ endSetLeftAnn R X ↔ ∀ x ∈ X, f x = 0 := by
  simp only [endSetLeftAnn, Module.mem_endLeftAnnihilator]
  refine ⟨fun h x hx ↦ h x (Submodule.subset_span hx), fun h x hx ↦ ?_⟩
  exact Submodule.span_induction (fun y hy ↦ h y hy) (map_zero f)
    (fun y z _ _ hy hz ↦ by simp [hy, hz]) (fun r y _ hy ↦ by simp [hy]) hx

/-- `l_S(X) = l_S(⟨X⟩)` (Section 4, line 413). -/
@[simp]
theorem endSetLeftAnn_span (X : Set M) :
    endSetLeftAnn R (Submodule.span R X : Set M) = endSetLeftAnn R X := by
  ext f
  simp [endSetLeftAnn]

/-- **Definition 4.5 (`Ann_M(N)`)**: The *annihilator of `N` in `M`* (line 475):
`Ann_M(N) = ⋂ { ker f | f ∈ Hom_R(M, N) }`. -/
def leftAnnSubmodule (N : Submodule R M) : Submodule R M :=
  ⨅ (f : M →ₗ[R] M) (_ : LinearMap.range f ≤ N), LinearMap.ker f

theorem leftAnnSubmodule_def (N : Submodule R M) :
    leftAnnSubmodule N = ⨅ (f : M →ₗ[R] M) (_ : LinearMap.range f ≤ N), LinearMap.ker f := by
  rfl

@[simp]
theorem mem_leftAnnSubmodule_iff {N : Submodule R M} {m : M} :
    m ∈ leftAnnSubmodule N ↔ ∀ f : M →ₗ[R] M, LinearMap.range f ≤ N → f m = 0 := by
  simp [leftAnnSubmodule_def, Submodule.mem_iInf]

/-- **Definition 4.5 (`Ann^r_M(N)`)**: The *right annihilator of `N` in `M`* (line 478):
`Ann^r_M(N) = ∑ { K ≤ M | N_M K = 0 }`. -/
def rightAnnSubmodule (N : Submodule R M) : Submodule R M :=
  sSup {K : Submodule R M | submoduleProd N K = ⊥}

theorem rightAnnSubmodule_def (N : Submodule R M) :
    rightAnnSubmodule N = sSup {K : Submodule R M | submoduleProd N K = ⊥} := by
  rfl

/-- **Section 4 (`l_N(K)`)**: Relative left annihilator `l_N(K) = Ann_M(K) ⊓ N` (line 550). -/
def relLeftAnn (N K : Submodule R M) : Submodule R M :=
  leftAnnSubmodule K ⊓ N

theorem relLeftAnn_def (N K : Submodule R M) :
    relLeftAnn N K = leftAnnSubmodule K ⊓ N := by
  rfl

/-- **Section 4 (`r_N(K)`)**: Relative right annihilator `r_N(K) = Ann^r_M(K) ⊓ N` (line 550). -/
def relRightAnn (N K : Submodule R M) : Submodule R M :=
  rightAnnSubmodule K ⊓ N

theorem relRightAnn_def (N K : Submodule R M) :
    relRightAnn N K = rightAnnSubmodule K ⊓ N := by
  rfl

end Section3And4Carriers

end Papers.arxiv_2109_14043
