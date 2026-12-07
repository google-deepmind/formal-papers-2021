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

public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.Data.List.TFAE
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.FreeModule.Basic
public import Mathlib.RingTheory.Noetherian.Basic
public import Papers.arxiv_2109_14043.Defs

import Mathlib.Order.Zorn
import Papers.arxiv_2109_14043.Section3Basic

/-!
# Prime Radical, Noetherian Modules, Direct Sums, and Free/Projective Modules (`Section 3`, Part 2)

This module formalizes the second half of Section 3 ("Locally nilpotent submodules") of
John A. Beachy and Mauricio Medina-Bárcenas, *"The nilpotency of the prime radical of a Goldie
module"* (`arXiv:2109.14043v2`), proved under standard Lean axioms:

1. **Prime radical, Noetherian case, and `ZMod (p ^ n)` (Corollaries 3.13–3.14, Example 3.15)**:
   `isFullyInvariant_primeRadical`, `isSemiprimeSubmodule_primeRadical`,
   `IsCoprodProjective.isSemiprimeSubmodule_eq_sInf_prime`,
   `IsCoprodProjective.primeRadical_le_of_isSemiprimeSubmodule`,
   `IsCoprodProjective.isNilSubmodule_primeRadical`,
   `IsCoprodProjective.levitzkiRadical_le_primeRadical`,
   `IsCoprodProjective.primeRadical_eq_levitzkiRadical_of_isSemiprime`,
   `IsCoprodProjective.primeRadical_eq_levitzkiRadical_of_isNilpotent`,
   `IsQuasiProjective.primeRadical_eq_levitzkiRadical_of_isNoetherian`,
   `IsQuasiProjective.isNilpotentSubmodule_primeRadical_of_isNoetherian`, and the `ZMod (p ^ n)`
   example.
2. **Direct sums, free modules, and projective modules (Lemma 3.16, Proposition 3.17,
   Corollaries 3.18–3.19)**:
   `IsCoprodProjective.levitzkiRadical_directSum`, `IsCoprodProjective.levitzkiRadical_finsupp`,
   `IsCoprodProjective.levitzkiRadical_prod`,
   `IsCoprodProjective.isSemiprimeModule_directSum_iff`, `semiprimeRing_tfae`,
   `semiprimeRing_right_tfae`, `isNilpotent_primeRadical_tfae`, and
   `isNilpotent_primeRadical_right_tfae`.
-/

public section

namespace Papers.arxiv_2109_14043

universe u v w

section PrimeRadicalAndNoetherian

variable {R : Type u} {M : Type v} [Ring R] [AddCommGroup M] [Module R M]

/-- The prime radical of any module is fully invariant. -/
theorem isFullyInvariant_primeRadical :
    (primeRadical R M).IsFullyInvariant := by
  intro f x hx
  rw [Submodule.mem_comap]
  rw [primeRadical_def, Submodule.mem_sInf] at hx ⊢
  intro P hP
  exact ((isPrimeSubmodule_iff P).mp hP).1 f (hx P hP)

/-- The prime radical of any module is a semiprime submodule. -/
theorem isSemiprimeSubmodule_primeRadical :
    IsSemiprimeSubmodule (primeRadical R M) := by
  rw [isSemiprimeSubmodule_iff]
  refine ⟨isFullyInvariant_primeRadical, fun N hN hNN ↦ ?_⟩
  rw [primeRadical_def, le_sInf_iff]
  intro P hP
  have hP_le : primeRadical R M ≤ P := by
    rw [primeRadical_def]
    exact sInf_le hP
  exact ((isSemiprimeSubmodule_iff P).mp hP.isSemiprimeSubmodule).2 hN (hNN.trans hP_le)

private theorem isFullyInvariant_sup {A B : Submodule R M}
    (hA : A.IsFullyInvariant) (hB : B.IsFullyInvariant) :
    (A ⊔ B).IsFullyInvariant := by
  intro f
  rw [← Submodule.map_le_iff_le_comap, Submodule.map_sup]
  exact sup_le_sup (Submodule.map_le_iff_le_comap.mpr (hA f))
    (Submodule.map_le_iff_le_comap.mpr (hB f))

/-- Zorn separation lemma: any fully invariant submodule `P` disjoint from an `M`-`m`-sequence
extends to a prime submodule disjoint from the sequence. -/
theorem IsCoprodProjective.exists_isPrimeSubmodule_disjoint_of_mSeq
    (hM : IsCoprodProjective R M) {P : Submodule R M} (hP : P.IsFullyInvariant)
    (seq : ℕ → M) (hdisj : ∀ k : ℕ, seq k ∉ P)
    (hmul : ∀ i j : ℕ,
      ∃ k : ℕ, seq k ∈ submoduleProd (Submodule.span R {seq i}) (Submodule.span R {seq j})) :
    ∃ Q : Submodule R M, IsPrimeSubmodule Q ∧ P ≤ Q ∧ ∀ k : ℕ, seq k ∉ Q := by
  let S : Set (Submodule R M) :=
    {Q : Submodule R M | Q.IsFullyInvariant ∧ P ≤ Q ∧ ∀ k : ℕ, seq k ∉ Q}
  have hPS : P ∈ S := ⟨hP, le_rfl, hdisj⟩
  have hchain : ∀ c ⊆ S, IsChain (· ≤ ·) c → ∀ y ∈ c, ∃ ub ∈ S, ∀ z ∈ c, z ≤ ub := by
    intro c hcS hch y hyc
    refine ⟨sSup c, ?_, fun z hzc ↦ le_sSup hzc⟩
    have hne : c.Nonempty := ⟨y, hyc⟩
    refine ⟨?_, (hcS hyc).2.1.trans (le_sSup hyc), ?_⟩
    · intro f
      rw [← Submodule.map_le_iff_le_comap]
      conv_lhs => rw [sSup_eq_iSup]
      rw [Submodule.map_iSup]
      refine iSup_le fun Q ↦ ?_
      rw [Submodule.map_iSup]
      refine iSup_le fun hQc ↦ ?_
      exact (Submodule.map_le_iff_le_comap.mpr ((hcS hQc).1 f)).trans (le_sSup hQc)
    · intro k hk
      rcases (Submodule.mem_sSup_of_directed hne hch.directedOn).mp hk with ⟨Q, hQc, hkQ⟩
      exact (hcS hQc).2.2 k hkQ
  obtain ⟨Q, hPQ, hQmax⟩ := zorn_le_nonempty₀ S hchain P hPS
  have hQS : Q ∈ S := hQmax.prop
  refine ⟨Q, (isPrimeSubmodule_iff Q).mpr ⟨hQS.1, ?_, ?_⟩, hPQ, hQS.2.2⟩
  · intro htop
    exact hQS.2.2 0 (htop ▸ trivial)
  · intro U V hU hV hUV
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨hUQ, hVQ⟩
    have hQU_ne : Q ⊔ U ∉ S := fun hmem ↦
      hUQ ((hQmax.le_of_ge hmem le_sup_left).trans' le_sup_right)
    have hQV_ne : Q ⊔ V ∉ S := fun hmem ↦
      hVQ ((hQmax.le_of_ge hmem le_sup_left).trans' le_sup_right)
    have hQU_fi : (Q ⊔ U).IsFullyInvariant := isFullyInvariant_sup hQS.1 hU
    have hQV_fi : (Q ⊔ V).IsFullyInvariant := isFullyInvariant_sup hQS.1 hV
    have hi : ∃ i : ℕ, seq i ∈ Q ⊔ U := by
      by_contra h
      push Not at h
      exact hQU_ne ⟨hQU_fi, hQS.2.1.trans le_sup_left, h⟩
    have hj : ∃ j : ℕ, seq j ∈ Q ⊔ V := by
      by_contra h
      push Not at h
      exact hQV_ne ⟨hQV_fi, hQS.2.1.trans le_sup_left, h⟩
    obtain ⟨i, hi⟩ := hi
    obtain ⟨j, hj⟩ := hj
    obtain ⟨k, hk⟩ := hmul i j
    have hprod_le : submoduleProd (Q ⊔ U) (Q ⊔ V) ≤ Q := by
      rw [submoduleProd_sup_left, hM.submoduleProd_sup_right, hM.submoduleProd_sup_right]
      exact sup_le
        (sup_le (submoduleProd_le_right Q Q) (submoduleProd_le_left_of_isFullyInvariant hQS.1))
        (sup_le (submoduleProd_le_right U Q) hUV)
    have hspan_le : submoduleProd (Submodule.span R {seq i}) (Submodule.span R {seq j}) ≤
        submoduleProd (Q ⊔ U) (Q ⊔ V) :=
      submoduleProd_mono
        (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hi))
        (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hj))
    exact hQS.2.2 k (hprod_le (hspan_le hk))

/-- Every semiprime submodule of an `M^(Λ)`-projective module is the intersection of the prime
submodules containing it. -/
theorem IsCoprodProjective.isSemiprimeSubmodule_eq_sInf_prime (hM : IsCoprodProjective R M)
    {P : Submodule R M} (hP : IsSemiprimeSubmodule P) :
    P = sInf {Q : Submodule R M | IsPrimeSubmodule Q ∧ P ≤ Q} := by
  classical
  have hP' := (isSemiprimeSubmodule_iff P).mp hP
  apply le_antisymm
  · exact le_sInf fun Q hQ ↦ hQ.2
  · intro a ha
    by_contra haP
    have hstep : ∀ x : {y : M // y ∉ P},
        ∃ f : M →ₗ[R] M, LinearMap.range f ≤ Submodule.span R {x.1} ∧ f x.1 ∉ P := by
      intro x
      by_contra hall
      push Not at hall
      have hsq : submoduleProd (Submodule.span R {x.1}) (Submodule.span R {x.1}) ≤ P := by
        rw [submoduleProd_le_iff]
        intro f hf
        rw [Submodule.map_span, Set.image_singleton, Submodule.span_le,
          Set.singleton_subset_iff]
        exact hall f hf
      let A := submoduleProd (Submodule.span R {x.1}) ⊤
      have hAA : submoduleProd A A ≤ P := by
        have h2 : submoduleProd A A = submodulePow A 2 := by
          rw [submodulePow_succ_succ, submodulePow_one]
        rw [h2, hM.submodulePow_submoduleProd_top _ (by omega : 0 < 2),
          submodulePow_succ_succ, submodulePow_one]
        exact (submoduleProd_mono_left hsq ⊤).trans
          ((isFullyInvariant_iff_submoduleProd_top_eq P).mp hP'.1).le
      exact x.2 (hP'.2 (isFullyInvariant_submoduleProd_top _) hAA
        (le_submoduleProd_top _ (Submodule.subset_span rfl)))
    choose nextF hnextF_range hnextF_notMem using hstep
    let seqSub : ℕ → {y : M // y ∉ P} :=
      Nat.rec ⟨a, haP⟩ (fun _ x ↦ ⟨nextF x x.1, hnextF_notMem x⟩)
    let seq : ℕ → M := fun k ↦ (seqSub k).1
    have hspan_anti : ∀ {i j : ℕ}, i ≤ j →
        Submodule.span R {seq j} ≤ Submodule.span R {seq i} := by
      intro i j hij
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
      induction d with
      | zero => exact le_rfl
      | succ d ih =>
          refine (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ?_)).trans
            (ih (Nat.le_add_right i d))
          exact hnextF_range (seqSub (i + d)) (LinearMap.mem_range_self _ _)
    have hmul : ∀ i j : ℕ, ∃ k : ℕ,
        seq k ∈ submoduleProd (Submodule.span R {seq i}) (Submodule.span R {seq j}) := by
      intro i j
      let m := max i j
      refine ⟨m + 1, ?_⟩
      have hm_i : seq m ∈ Submodule.span R {seq i} :=
        hspan_anti (le_max_left i j) (Submodule.subset_span rfl)
      have hf_j : LinearMap.range (nextF (seqSub m)) ≤ Submodule.span R {seq j} :=
        (hnextF_range (seqSub m)).trans (hspan_anti (le_max_right i j))
      exact apply_mem_submoduleProd hf_j hm_i
    obtain ⟨Q, hQprime, hPQ, hQdisj⟩ :=
      hM.exists_isPrimeSubmodule_disjoint_of_mSeq hP'.1 seq (fun k ↦ (seqSub k).2) hmul
    exact hQdisj 0 ((Submodule.mem_sInf.mp ha) Q ⟨hQprime, hPQ⟩)

/-- For an `M^(Λ)`-projective module, the prime radical is contained in every semiprime
submodule. -/
theorem IsCoprodProjective.primeRadical_le_of_isSemiprimeSubmodule (hM : IsCoprodProjective R M)
    {P : Submodule R M} (hP : IsSemiprimeSubmodule P) :
    primeRadical R M ≤ P := by
  rw [hM.isSemiprimeSubmodule_eq_sInf_prime hP, primeRadical_def]
  exact sInf_le_sInf fun Q hQ ↦ hQ.1

/-- For an `M^(Λ)`-projective module `M`, the prime radical of `M` is a nil-submodule. -/
theorem IsCoprodProjective.isNilSubmodule_primeRadical (hM : IsCoprodProjective R M) :
    IsNilSubmodule (primeRadical R M) := by
  rw [isNilSubmodule_iff]
  intro n hn f hf
  by_contra hnot
  have hne0 : ∀ k : ℕ, (f ^ k) n ≠ 0 := by
    intro k hk
    apply hnot
    refine ⟨k + 1, ?_⟩
    ext m
    rcases Submodule.mem_span_singleton.mp (hf (LinearMap.mem_range_self f m)) with ⟨r, hr⟩
    rw [pow_succ, mul_apply_eq_comp, ← hr, map_smul, hk, smul_zero, LinearMap.zero_apply]
  let seq : ℕ → M := fun k ↦ (f ^ k) n
  have hmul : ∀ i j : ℕ, ∃ k : ℕ,
      seq k ∈ submoduleProd (Submodule.span R {seq i}) (Submodule.span R {seq j}) := by
    intro i j
    refine ⟨j + 1 + i, ?_⟩
    have hrange : LinearMap.range (f ^ (j + 1)) ≤ Submodule.span R {seq j} := by
      rintro _ ⟨m, rfl⟩
      rcases Submodule.mem_span_singleton.mp (hf (LinearMap.mem_range_self f m)) with ⟨r, hr⟩
      rw [pow_succ, mul_apply_eq_comp, ← hr, map_smul]
      exact Submodule.smul_mem _ r (Submodule.subset_span rfl)
    have hval : (f ^ (j + 1)) (seq i) = seq (j + 1 + i) := by
      simp only [seq, ← mul_apply_eq_comp, ← pow_add]
    rw [← hval]
    exact apply_mem_submoduleProd hrange (Submodule.subset_span rfl)
  obtain ⟨Q, hQprime, _, hQdisj⟩ :=
    hM.exists_isPrimeSubmodule_disjoint_of_mSeq isFullyInvariant_bot seq
      (fun k hk ↦ hne0 k hk) hmul
  rw [primeRadical_def] at hn
  have hnQ : n ∈ Q := (Submodule.mem_sInf.mp hn) Q hQprime
  exact hQdisj 0 (by simpa [seq] using hnQ)

/-- For an `M^(Λ)`-projective module `M`, `𝔏(M)` is contained in the prime radical of `M`. -/
theorem IsCoprodProjective.levitzkiRadical_le_primeRadical (hM : IsCoprodProjective R M) :
    levitzkiRadical R M ≤ primeRadical R M := by
  intro n hn
  obtain ⟨l, hl, hpow⟩ := (isNilpotentSubmodule_iff _).mp
    (hM.isLocallyNilpotentSubmodule_levitzkiRadical.isNilpotentSubmodule_span_singleton hn)
  let A := submoduleProd (Submodule.span R {n}) ⊤
  have hA_pow : submodulePow A l = ⊥ := by
    rw [hM.submodulePow_submoduleProd_top _ hl, hpow, submoduleProd_bot_left]
  have hA_le : A ≤ primeRadical R M :=
    hM.le_of_isSemiprimeSubmodule_of_pow_le isSemiprimeSubmodule_primeRadical
      (isFullyInvariant_submoduleProd_top _) hl (hA_pow.le.trans bot_le)
  exact hA_le (le_submoduleProd_top _ (Submodule.subset_span rfl))

/-- If `M` is `M^(Λ)`-projective and `𝔏(M)` is semiprime, then the prime radical equals
`𝔏(M)`. -/
theorem IsCoprodProjective.primeRadical_eq_levitzkiRadical_of_isSemiprime
    (hM : IsCoprodProjective R M) (hL : IsSemiprimeSubmodule (levitzkiRadical R M)) :
    primeRadical R M = levitzkiRadical R M := by
  exact le_antisymm (hM.primeRadical_le_of_isSemiprimeSubmodule hL)
    hM.levitzkiRadical_le_primeRadical

/-- If `M` is `M^(Λ)`-projective and `𝔏(M)` is nilpotent, then the prime radical equals
`𝔏(M)`. -/
theorem IsCoprodProjective.primeRadical_eq_levitzkiRadical_of_isNilpotent
    (hM : IsCoprodProjective R M) (hL : IsNilpotentSubmodule (levitzkiRadical R M)) :
    primeRadical R M = levitzkiRadical R M := by
  exact hM.primeRadical_eq_levitzkiRadical_of_isSemiprime
    (hM.isSemiprimeSubmodule_levitzkiRadical_of_isNilpotent hL)

/-- For a Noetherian quasi-projective module `M`, the prime radical equals `𝔏(M)`. -/
theorem IsQuasiProjective.primeRadical_eq_levitzkiRadical_of_isNoetherian [IsNoetherian R M]
    (hM : IsQuasiProjective R M) :
    primeRadical R M = levitzkiRadical R M := by
  have hcp : IsCoprodProjective R M := hM.isCoprodProjective_of_finite
  have hnil : IsNilpotentSubmodule (levitzkiRadical R M) :=
    hcp.isNilpotentSubmodule_of_fg_of_isLocallyNilpotent
      (IsNoetherian.noetherian (levitzkiRadical R M))
      hcp.isLocallyNilpotentSubmodule_levitzkiRadical
  exact hcp.primeRadical_eq_levitzkiRadical_of_isNilpotent hnil

/-- For a Noetherian quasi-projective module `M`, the prime radical of `M` is nilpotent. -/
theorem IsQuasiProjective.isNilpotentSubmodule_primeRadical_of_isNoetherian [IsNoetherian R M]
    (hM : IsQuasiProjective R M) :
    IsNilpotentSubmodule (primeRadical R M) := by
  have hcp : IsCoprodProjective R M := hM.isCoprodProjective_of_finite
  rw [hM.primeRadical_eq_levitzkiRadical_of_isNoetherian]
  exact hcp.isNilpotentSubmodule_of_fg_of_isLocallyNilpotent
    (IsNoetherian.noetherian (levitzkiRadical R M))
    hcp.isLocallyNilpotentSubmodule_levitzkiRadical

end PrimeRadicalAndNoetherian

section ExampleZModPrimePow

/-- For every `m : ℕ`, `ZMod m` is quasi-projective as a `ℤ`-module. -/
theorem isQuasiProjective_int_zmod (m : ℕ) :
    IsQuasiProjective ℤ (ZMod m) := by
  rw [isQuasiProjective_iff, isRelProjective_iff]
  intro K f
  obtain ⟨y, hy⟩ := K.mkQ_surjective (f 1)
  let g : ZMod m →ₗ[ℤ] ZMod m :=
    { toFun := fun x ↦ x * y
      map_add' := fun a b ↦ add_mul a b y
      map_smul' := fun r x ↦ by simp [zsmul_eq_mul, mul_assoc] }
  refine ⟨g, ?_⟩
  ext x
  obtain ⟨k, rfl⟩ := ZMod.intCast_surjective x
  have hk : (k : ZMod m) = k • (1 : ZMod m) := by simp
  rw [LinearMap.comp_apply, hk, map_zsmul, map_zsmul, map_zsmul]
  change k • K.mkQ (1 * y) = k • f 1
  rw [one_mul, hy]

/-- For a prime `p` and `n : ℕ`, `ZMod (p ^ n)` is a Noetherian `ℤ`-module. -/
theorem isNoetherian_int_zmod_prime_pow {p n : ℕ} (hp : Nat.Prime p) :
    IsNoetherian ℤ (ZMod (p ^ n)) := by
  have : NeZero (p ^ n) := ⟨pow_ne_zero n hp.ne_zero⟩
  exact isNoetherian_of_isNoetherianRing_of_finite ℤ (ZMod (p ^ n))

private theorem submodulePow_span_zmod_le (m : ℕ) (a : ZMod m) :
    ∀ {l : ℕ}, 0 < l →
      submodulePow (Submodule.span ℤ {a}) l ≤ Submodule.span ℤ {a ^ l}
  | 1, _ => by simp
  | l + 2, _ => by
      rw [submodulePow_succ_succ, submoduleProd_le_iff]
      intro f hf
      have ih := submodulePow_span_zmod_le m a (Nat.succ_pos l)
      refine (Submodule.map_mono ih).trans ?_
      rw [Submodule.map_span, Set.image_singleton, Submodule.span_le, Set.singleton_subset_iff]
      rcases Submodule.mem_span_singleton.mp (hf (LinearMap.mem_range_self f 1)) with ⟨c, hc⟩
      obtain ⟨k, hk⟩ := ZMod.intCast_surjective (a ^ (l + 1))
      have hfk : f (a ^ (l + 1)) = (k * c) • a := by
        rw [← hk, show (k : ZMod m) = k • (1 : ZMod m) by simp, map_zsmul, ← hc, mul_smul]
      have hval : f (a ^ (l + 1)) = c • (a ^ (l + 2)) := by
        rw [hfk, pow_succ, zsmul_eq_mul, zsmul_eq_mul, ← hk]
        push_cast
        ring
      rw [hval]
      exact Submodule.smul_mem _ c (Submodule.subset_span rfl)

/-- For a prime `p` and `n > 0`, the Levitzki radical of `ZMod (p ^ n)` as a `ℤ`-module is
`ℤ ∙ (p : ZMod (p ^ n))`. -/
theorem levitzkiRadical_int_zmod_prime_pow {p n : ℕ} (hp : Nat.Prime p) (hn : 0 < n) :
    levitzkiRadical ℤ (ZMod (p ^ n)) = Submodule.span ℤ {(p : ZMod (p ^ n))} := by
  have : NeZero (p ^ n) := ⟨pow_ne_zero n hp.ne_zero⟩
  have hQP : IsQuasiProjective ℤ (ZMod (p ^ n)) := isQuasiProjective_int_zmod (p ^ n)
  have : IsNoetherian ℤ (ZMod (p ^ n)) := isNoetherian_int_zmod_prime_pow hp
  have hcp : IsCoprodProjective ℤ (ZMod (p ^ n)) := hQP.isCoprodProjective_of_finite
  apply le_antisymm
  · intro x hx
    have hnil := (isNilSubmodule_iff _).mp
      hcp.isLocallyNilpotentSubmodule_levitzkiRadical.isNilSubmodule x hx
    let f : Module.End ℤ (ZMod (p ^ n)) :=
      { toFun := fun y ↦ y * x
        map_add' := fun a b ↦ add_mul a b x
        map_smul' := fun r y ↦ by simp [zsmul_eq_mul, mul_assoc] }
    have hf : LinearMap.range f ≤ Submodule.span ℤ {x} := by
      rintro _ ⟨y, rfl⟩
      obtain ⟨k, rfl⟩ := ZMod.intCast_surjective y
      exact Submodule.mem_span_singleton.mpr ⟨k, by simp [f, zsmul_eq_mul]⟩
    obtain ⟨k, hk⟩ := hnil f hf
    have hpow : ∀ j : ℕ, (f ^ j) 1 = x ^ j := by
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
          rw [pow_succ', mul_apply_eq_comp, ih, pow_succ]
          rfl
    have hxk : x ^ k = 0 := by
      rw [← hpow k, hk, LinearMap.zero_apply]
    have hdvd : p ^ n ∣ x.val ^ k := by
      rw [← ZMod.natCast_eq_zero_iff]
      simpa [Nat.cast_pow, ZMod.natCast_zmod_val] using hxk
    have hp_dvd : p ∣ x.val :=
      hp.dvd_of_dvd_pow ((dvd_pow_self p hn.ne').trans hdvd)
    rcases hp_dvd with ⟨q, hq⟩
    refine Submodule.mem_span_singleton.mpr ⟨(q : ℤ), ?_⟩
    rw [zsmul_eq_mul, Int.cast_natCast, mul_comm, ← Nat.cast_mul, ← hq, ZMod.natCast_zmod_val]
  · rw [levitzkiRadical_def]
    refine le_sSup (IsNilpotentSubmodule.isLocallyNilpotentSubmodule
      ((isNilpotentSubmodule_iff _).mpr ⟨n, hn, ?_⟩))
    rw [← le_bot_iff]
    refine (submodulePow_span_zmod_le (p ^ n) (p : ZMod (p ^ n)) hn).trans ?_
    have h0 : (p : ZMod (p ^ n)) ^ n = 0 := by
      rw [← Nat.cast_pow, ZMod.natCast_self]
    simp [h0]

/-- For a prime `p` and `n > 0`, `levitzkiRadical ℤ (ZMod (p ^ n))` is nilpotent. -/
theorem isNilpotentSubmodule_levitzkiRadical_int_zmod_prime_pow {p n : ℕ}
    (hp : Nat.Prime p) (hn : 0 < n) :
    IsNilpotentSubmodule (levitzkiRadical ℤ (ZMod (p ^ n))) := by
  rw [levitzkiRadical_int_zmod_prime_pow hp hn, isNilpotentSubmodule_iff]
  refine ⟨n, hn, le_bot_iff.mp ((submodulePow_span_zmod_le (p ^ n) (p : ZMod (p ^ n)) hn).trans ?_)⟩
  have h0 : (p : ZMod (p ^ n)) ^ n = 0 := by
    rw [← Nat.cast_pow, ZMod.natCast_self]
  simp [h0]

/-- For a prime `p` and `n > 0`, `ℤ ∙ (p : ZMod (p ^ n))` is `ℤ`-linearly isomorphic to
`ZMod (p ^ (n - 1))`. -/
noncomputable def spanPrimeZModEquiv {p n : ℕ} (hp : Nat.Prime p) (hn : 0 < n) :
    Submodule.span ℤ {(p : ZMod (p ^ n))} ≃ₗ[ℤ] ZMod (p ^ (n - 1)) := by
  have : NeZero (p ^ (n - 1)) := ⟨pow_ne_zero (n - 1) hp.ne_zero⟩
  let base : ℤ →+ ZMod (p ^ n) :=
    { toFun := fun k ↦ k • (p : ZMod (p ^ n))
      map_zero' := zero_smul ℤ _
      map_add' := fun a b ↦ add_smul a b _ }
  have hvanish : base (p ^ (n - 1) : ℕ) = 0 := by
    change ((p ^ (n - 1) : ℕ) : ℤ) • (p : ZMod (p ^ n)) = 0
    rw [zsmul_eq_mul, Int.cast_natCast, ← Nat.cast_mul, ← pow_succ,
      Nat.sub_add_cancel hn, ZMod.natCast_self]
  let φ : ZMod (p ^ (n - 1)) →ₗ[ℤ] ZMod (p ^ n) :=
    (ZMod.lift (p ^ (n - 1)) ⟨base, hvanish⟩).toIntLinearMap
  have hφ_range : ∀ x : ZMod (p ^ (n - 1)), φ x ∈ Submodule.span ℤ {(p : ZMod (p ^ n))} := by
    intro x
    obtain ⟨k, rfl⟩ := ZMod.intCast_surjective x
    have hk : φ (k : ZMod (p ^ (n - 1))) = k • (p : ZMod (p ^ n)) := by
      change ZMod.lift (p ^ (n - 1)) ⟨base, hvanish⟩ (k : ZMod (p ^ (n - 1))) = _
      simp [ZMod.lift_coe, base]
    rw [hk]
    exact Submodule.smul_mem _ k (Submodule.subset_span rfl)
  let ψ : ZMod (p ^ (n - 1)) →ₗ[ℤ] Submodule.span ℤ {(p : ZMod (p ^ n))} :=
    φ.codRestrict _ hφ_range
  have hbij : Function.Bijective ψ := by
    constructor
    · intro x y hxy
      have h0 : φ (x - y) = 0 := by
        rw [map_sub]
        exact sub_eq_zero.mpr (congrArg Subtype.val hxy)
      set z := x - y
      have hz_val : φ z = (z.val : ZMod (p ^ n)) * (p : ZMod (p ^ n)) := by
        have h1 : ((z.val : ℤ) : ZMod (p ^ (n - 1))) = z := by simp
        rw [← h1]
        change ZMod.lift (p ^ (n - 1)) ⟨base, hvanish⟩ ((z.val : ℤ) : ZMod (p ^ (n - 1))) = _
        rw [ZMod.lift_coe]
        simp [base, zsmul_eq_mul]
      rw [hz_val, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff] at h0
      have hdvd : p ^ (n - 1) ∣ z.val := by
        have hpn : p ^ n = p ^ (n - 1) * p := by rw [← pow_succ, Nat.sub_add_cancel hn]
        rw [hpn] at h0
        exact (Nat.mul_dvd_mul_iff_right hp.pos).mp h0
      have hz0 : z = 0 := by
        rw [← ZMod.natCast_zmod_val z, ZMod.natCast_eq_zero_iff]
        exact hdvd
      exact sub_eq_zero.mp hz0
    · rintro ⟨y, hy⟩
      rcases Submodule.mem_span_singleton.mp hy with ⟨k, rfl⟩
      refine ⟨(k : ZMod (p ^ (n - 1))), Subtype.ext ?_⟩
      change ZMod.lift (p ^ (n - 1)) ⟨base, hvanish⟩ (k : ZMod (p ^ (n - 1))) = _
      simp [ZMod.lift_coe, base]
  exact (LinearEquiv.ofBijective ψ hbij).symm

end ExampleZModPrimePow

section DirectSumsAndFreeProjective

section SplitSummands

variable {R : Type u} {M : Type v} {N : Type w}
variable [Ring R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

private theorem map_eq_bot_iff_of_injective {f : N →ₗ[R] M} (hf : Function.Injective f)
    {A : Submodule R N} :
    A.map f = ⊥ ↔ A = ⊥ := by
  constructor
  · intro h
    rw [← le_bot_iff]
    intro x hx
    have hfx : f x = 0 := by
      have : f x ∈ (⊥ : Submodule R M) := h ▸ Submodule.mem_map_of_mem hx
      exact this
    exact hf (hfx.trans (map_zero f).symm)
  · rintro rfl
    exact Submodule.map_bot f

/-- Split monomorphisms preserve `submoduleProd`. -/
private theorem submoduleProd_map_of_leftInverse {e : N →ₗ[R] M} {p : M →ₗ[R] N}
    (hpe : p.comp e = LinearMap.id) (A B : Submodule R N) :
    submoduleProd (A.map e) (B.map e) = (submoduleProd A B).map e := by
  have hpe' : ∀ x : N, p (e x) = x := fun x ↦ LinearMap.congr_fun hpe x
  apply le_antisymm
  · rw [submoduleProd_le_iff]
    intro f hf
    let g : N →ₗ[R] N := p.comp (f.comp e)
    have hg : LinearMap.range g ≤ B := by
      rintro _ ⟨x, rfl⟩
      rcases Submodule.mem_map.mp (hf (LinearMap.mem_range_self f (e x))) with ⟨b, hbB, hbe⟩
      have hgx : g x = b := by
        change p (f (e x)) = b
        rw [← hbe, hpe' b]
      exact hgx ▸ hbB
    rintro _ ⟨_, ⟨a, haA, rfl⟩, rfl⟩
    rcases Submodule.mem_map.mp (hf (LinearMap.mem_range_self f (e a))) with ⟨b, _, hbe⟩
    have hga : g a = b := by
      change p (f (e a)) = b
      rw [← hbe, hpe' b]
    rw [← hbe, ← hga]
    exact Submodule.mem_map_of_mem (apply_mem_submoduleProd hg haA)
  · rw [Submodule.map_le_iff_le_comap, submoduleProd_le_iff]
    intro g hg
    let f : M →ₗ[R] M := e.comp (g.comp p)
    have hf : LinearMap.range f ≤ B.map e := by
      rintro _ ⟨m, rfl⟩
      exact Submodule.mem_map_of_mem (hg (LinearMap.mem_range_self g (p m)))
    rintro _ ⟨a, haA, rfl⟩
    rw [Submodule.mem_comap]
    have hfa : f (e a) = e (g a) := by
      change e (g (p (e a))) = e (g a)
      rw [hpe' a]
    rw [← hfa]
    exact apply_mem_submoduleProd hf (Submodule.mem_map_of_mem haA)

private theorem submoduleListProd_map_of_leftInverse {e : N →ₗ[R] M} {p : M →ₗ[R] N}
    (hpe : p.comp e = LinearMap.id) :
    ∀ {As : List (Submodule R N)}, As ≠ [] →
      submoduleListProd (As.map (Submodule.map e)) = (submoduleListProd As).map e
  | [], h => absurd rfl h
  | A :: As, _ => by
      simp only [List.map_cons, submoduleListProd_cons]
      induction As generalizing A with
      | nil => rfl
      | cons B Bs ih =>
          simp only [List.map_cons, List.foldl_cons]
          rw [submoduleProd_map_of_leftInverse hpe A B,
            ih (submoduleProd A B) (List.cons_ne_nil _ _)]

private theorem submodulePow_map_of_leftInverse {e : N →ₗ[R] M} {p : M →ₗ[R] N}
    (hpe : p.comp e = LinearMap.id) (A : Submodule R N) :
    ∀ {l : ℕ}, 0 < l → submodulePow (A.map e) l = (submodulePow A l).map e
  | 1, _ => by rw [submodulePow_one, submodulePow_one]
  | l + 2, _ => by
      rw [submodulePow_succ_succ, submodulePow_succ_succ,
        submodulePow_map_of_leftInverse hpe A (Nat.succ_pos l),
        submoduleProd_map_of_leftInverse hpe]

private theorem isLocallyNilpotentSubmodule_map_iff_of_leftInverse {e : N →ₗ[R] M}
    {p : M →ₗ[R] N} (hpe : p.comp e = LinearMap.id) (A : Submodule R N) :
    IsLocallyNilpotentSubmodule (A.map e) ↔ IsLocallyNilpotentSubmodule A := by
  classical
  have hpe' : ∀ x : N, p (e x) = x := fun x ↦ LinearMap.congr_fun hpe x
  have hinj : Function.Injective e := Function.LeftInverse.injective hpe'
  rw [isLocallyNilpotentSubmodule_iff, isLocallyNilpotentSubmodule_iff]
  constructor
  · intro hAe F hF
    let Fe : Finset M := F.image e
    have hFe : (↑Fe : Set M) ⊆ (A.map e : Set M) := by
      rintro _ hx
      rcases Finset.mem_image.mp hx with ⟨a, haF, rfl⟩
      exact Submodule.mem_map_of_mem (hF haF)
    obtain ⟨l, hl, hprod⟩ := hAe Fe hFe
    refine ⟨l, hl, fun L hlen hL ↦ ?_⟩
    have hne : L.map (fun a ↦ Submodule.span R {a}) ≠ [] := by
      intro h0; have := congrArg List.length h0; simp [hlen] at this; omega
    have hmap : (L.map e).map (fun x ↦ Submodule.span R {x}) =
        (L.map (fun a ↦ Submodule.span R {a})).map (Submodule.map e) := by
      rw [List.map_map, List.map_map]
      congr 1; ext a; simp [Submodule.map_span]
    have hbot : (submoduleListProd (L.map (fun a ↦ Submodule.span R {a}))).map e = ⊥ := by
      rw [← submoduleListProd_map_of_leftInverse hpe hne, ← hmap]
      exact hprod (L.map e) (by simp [hlen]) fun x hx ↦ by
        rcases List.mem_map.mp hx with ⟨a, haL, rfl⟩
        exact Finset.mem_image_of_mem e (hL a haL)
    exact (map_eq_bot_iff_of_injective hinj).mp hbot
  · intro hA F hF
    let Fp : Finset N := F.image p
    have hFp : (↑Fp : Set N) ⊆ (A : Set N) := by
      rintro _ hx
      rcases Finset.mem_image.mp hx with ⟨m, hmF, rfl⟩
      rcases Submodule.mem_map.mp (hF hmF) with ⟨a, haA, rfl⟩
      rwa [hpe' a]
    obtain ⟨l, hl, hprod⟩ := hA Fp hFp
    refine ⟨l, hl, fun L hlen hL ↦ ?_⟩
    have hne : (L.map p).map (fun a ↦ Submodule.span R {a}) ≠ [] := by
      intro h0; have := congrArg List.length h0; simp [hlen] at this; omega
    have hmap : L.map (fun x ↦ Submodule.span R {x}) =
        ((L.map p).map (fun a ↦ Submodule.span R {a})).map (Submodule.map e) := by
      rw [List.map_map, List.map_map]
      apply List.ext_getElem (by simp)
      intro i hi₁ hi₂
      have hi : i < L.length := by simpa using hi₁
      simp only [List.getElem_map, Function.comp_apply, Submodule.map_span, Set.image_singleton]
      rcases Submodule.mem_map.mp (hF (hL L[i] (List.getElem_mem hi))) with ⟨a, _, ha⟩
      rw [← ha, hpe' a]
    rw [hmap, submoduleListProd_map_of_leftInverse hpe hne,
      hprod (L.map p) (by simp [hlen]) fun a ha ↦ by
        rcases List.mem_map.mp ha with ⟨m, hmL, rfl⟩
        exact Finset.mem_image_of_mem p (hL m hmL), Submodule.map_bot]

private theorem IsCoprodProjective.map_levitzkiRadical_of_leftInverse
    (hM : IsCoprodProjective R M) {e : N →ₗ[R] M} {p : M →ₗ[R] N}
    (hpe : p.comp e = LinearMap.id) :
    (levitzkiRadical R M).map p = levitzkiRadical R N := by
  apply le_antisymm
  · conv_rhs => rw [levitzkiRadical_def]
    refine le_sSup ?_
    rw [Set.mem_ofPred_eq, ← isLocallyNilpotentSubmodule_map_iff_of_leftInverse hpe,
      ← Submodule.map_comp]
    have hle : (levitzkiRadical R M).map (e.comp p) ≤ levitzkiRadical R M :=
      Submodule.map_le_iff_le_comap.mpr (hM.isFullyInvariant_levitzkiRadical (e.comp p))
    exact hM.isLocallyNilpotentSubmodule_levitzkiRadical.mono hle
  · rw [levitzkiRadical_def, sSup_le_iff]
    intro A hA
    have hAe : A.map e ≤ levitzkiRadical R M := by
      rw [levitzkiRadical_def]
      exact le_sSup ((isLocallyNilpotentSubmodule_map_iff_of_leftInverse hpe A).mpr hA)
    have hmap := Submodule.map_mono (f := p) hAe
    rwa [← Submodule.map_comp, hpe, Submodule.map_id] at hmap

private theorem IsRelProjective.of_leftInverse {Q : Type*} [AddCommGroup Q] [Module R Q]
    (h : IsRelProjective R M Q) {e : N →ₗ[R] M} {p : M →ₗ[R] N}
    (hpe : p.comp e = LinearMap.id) :
    IsRelProjective R N Q := by
  rw [isRelProjective_iff] at h ⊢
  intro K f
  obtain ⟨g, hg⟩ := h K (f.comp p)
  refine ⟨g.comp e, ?_⟩
  rw [← LinearMap.comp_assoc, hg, LinearMap.comp_assoc, hpe, LinearMap.comp_id]

private theorem linearEquiv_isPrimeSubmodule_map (e : M ≃ₗ[R] N) (P : Submodule R M) :
    IsPrimeSubmodule (P.map e.toLinearMap) ↔ IsPrimeSubmodule P := by
  have hpe : e.symm.toLinearMap.comp e.toLinearMap = LinearMap.id := by
    ext x; simp
  have hep : e.toLinearMap.comp e.symm.toLinearMap = LinearMap.id := by
    ext x; simp
  have hfi : ∀ A : Submodule R M, (A.map e.toLinearMap).IsFullyInvariant ↔ A.IsFullyInvariant := by
    intro A
    constructor
    · intro h f x hx
      rw [Submodule.mem_comap]
      have h1 := h (e.toLinearMap.comp (f.comp e.symm.toLinearMap)) (Submodule.mem_map_of_mem hx)
      rcases Submodule.mem_map.mp h1 with ⟨y, hy, hyEq⟩
      have h2 : e (f x) = e y := by simpa using hyEq.symm
      exact e.injective h2 ▸ hy
    · intro h g y hy
      rw [Submodule.mem_comap]
      rcases Submodule.mem_map.mp hy with ⟨x, hx, rfl⟩
      have h1 := h (e.symm.toLinearMap.comp (g.comp e.toLinearMap)) hx
      exact ⟨e.symm (g (e x)), h1, by simp⟩
  rw [isPrimeSubmodule_iff, isPrimeSubmodule_iff]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨(hfi P).mp h1,
      fun htop ↦ h2 (by rw [htop, Submodule.map_top, LinearMap.range_eq_top.mpr e.surjective]),
      fun A B hA hB hAB ↦ ?_⟩
    have hAB' : submoduleProd (A.map e.toLinearMap) (B.map e.toLinearMap) ≤
        P.map e.toLinearMap := by
      rw [submoduleProd_map_of_leftInverse hpe]
      exact Submodule.map_mono hAB
    rcases h3 ((hfi A).mpr hA) ((hfi B).mpr hB) hAB' with hAP | hBP
    · left; exact (Submodule.map_le_map_iff_of_injective e.injective _ _).mp hAP
    · right; exact (Submodule.map_le_map_iff_of_injective e.injective _ _).mp hBP
  · rintro ⟨h1, h2, h3⟩
    refine ⟨(hfi P).mpr h1, fun htop ↦ h2 ?_, fun A B hA hB hAB ↦ ?_⟩
    · apply top_unique
      intro x _
      have hx : e x ∈ P.map e.toLinearMap := htop ▸ trivial
      rcases Submodule.mem_map.mp hx with ⟨y, hyP, hyEq⟩
      exact e.injective hyEq ▸ hyP
    · let A' := A.map e.symm.toLinearMap
      let B' := B.map e.symm.toLinearMap
      have hA_eq : A = A'.map e.toLinearMap := by
        rw [← Submodule.map_comp, hep, Submodule.map_id]
      have hB_eq : B = B'.map e.toLinearMap := by
        rw [← Submodule.map_comp, hep, Submodule.map_id]
      rw [hA_eq, hB_eq, submoduleProd_map_of_leftInverse hpe] at hAB
      have hA' : A'.IsFullyInvariant := (hfi A').mp (hA_eq ▸ hA)
      have hB' : B'.IsFullyInvariant := (hfi B').mp (hB_eq ▸ hB)
      rcases h3 hA' hB' ((Submodule.map_le_map_iff_of_injective e.injective _ _).mp hAB) with
        h | h
      · left; rw [hA_eq]; exact Submodule.map_mono h
      · right; rw [hB_eq]; exact Submodule.map_mono h

private theorem linearEquiv_primeRadical_map (e : M ≃ₗ[R] N) :
    (primeRadical R M).map e.toLinearMap = primeRadical R N := by
  apply le_antisymm
  · rw [Submodule.map_le_iff_le_comap]
    intro x hx
    rw [Submodule.mem_comap, primeRadical_def, Submodule.mem_sInf]
    intro Q hQ
    have hQ' : IsPrimeSubmodule (Q.map e.symm.toLinearMap) :=
      (linearEquiv_isPrimeSubmodule_map e.symm Q).mpr hQ
    rw [primeRadical_def] at hx
    have hx' : x ∈ Q.map e.symm.toLinearMap := (Submodule.mem_sInf.mp hx) _ hQ'
    rcases Submodule.mem_map.mp hx' with ⟨y, hyQ, hyx⟩
    have : e x = y := by rw [← hyx]; simp
    exact this ▸ hyQ
  · rw [primeRadical_def]
    intro y hy
    refine ⟨e.symm y, ?_, by simp⟩
    change e.symm y ∈ primeRadical R M
    rw [primeRadical_def, Submodule.mem_sInf]
    intro P hP
    have hyP : y ∈ P.map e.toLinearMap :=
      (Submodule.mem_sInf.mp hy) _ ((linearEquiv_isPrimeSubmodule_map e P).mpr hP)
    rcases Submodule.mem_map.mp hyP with ⟨x, hxP, hxy⟩
    have : e.symm y = x := by rw [← hxy]; simp
    exact this ▸ hxP

private theorem linearEquiv_isSemiprimeModule_iff (e : M ≃ₗ[R] N) :
    IsSemiprimeModule R M ↔ IsSemiprimeModule R N := by
  have hpe : e.symm.toLinearMap.comp e.toLinearMap = LinearMap.id := by ext x; simp
  have hep : e.toLinearMap.comp e.symm.toLinearMap = LinearMap.id := by ext x; simp
  have hfi : ∀ A : Submodule R M, (A.map e.toLinearMap).IsFullyInvariant ↔ A.IsFullyInvariant := by
    intro A
    constructor
    · intro h f x hx
      rw [Submodule.mem_comap]
      have h1 := h (e.toLinearMap.comp (f.comp e.symm.toLinearMap)) (Submodule.mem_map_of_mem hx)
      rcases Submodule.mem_map.mp h1 with ⟨y, hy, hyEq⟩
      exact e.injective (by simpa using hyEq.symm) ▸ hy
    · intro h g y hy
      rw [Submodule.mem_comap]
      rcases Submodule.mem_map.mp hy with ⟨x, hx, rfl⟩
      exact ⟨e.symm (g (e x)), h (e.symm.toLinearMap.comp (g.comp e.toLinearMap)) hx, by simp⟩
  rw [isSemiprimeModule_iff, isSemiprimeModule_iff, isSemiprimeSubmodule_iff,
    isSemiprimeSubmodule_iff]
  constructor
  · intro hM
    refine ⟨isFullyInvariant_bot, fun A hA hAA ↦ ?_⟩
    let A' := A.map e.symm.toLinearMap
    have hA_eq : A = A'.map e.toLinearMap := by
      rw [← Submodule.map_comp, hep, Submodule.map_id]
    rw [hA_eq, submoduleProd_map_of_leftInverse hpe] at hAA
    have hA'_le : submoduleProd A' A' ≤ ⊥ := by
      rw [le_bot_iff, ← map_eq_bot_iff_of_injective e.injective]
      exact le_bot_iff.mp hAA
    have hA'_bot : A' ≤ ⊥ := hM.2 ((hfi A').mp (hA_eq ▸ hA)) hA'_le
    rw [hA_eq, le_bot_iff.mp hA'_bot, Submodule.map_bot]
  · intro hN
    refine ⟨isFullyInvariant_bot, fun A hA hAA ↦ ?_⟩
    have hAe : submoduleProd (A.map e.toLinearMap) (A.map e.toLinearMap) ≤ ⊥ := by
      rw [submoduleProd_map_of_leftInverse hpe, le_bot_iff.mp hAA, Submodule.map_bot]
    have hle : A.map e.toLinearMap ≤ ⊥ := hN.2 ((hfi A).mpr hA) hAe
    exact (map_eq_bot_iff_of_injective e.injective).mp (le_bot_iff.mp hle) ▸ le_rfl

private theorem linearEquiv_isNilpotentSubmodule_primeRadical_iff (e : M ≃ₗ[R] N) :
    IsNilpotentSubmodule (primeRadical R M) ↔ IsNilpotentSubmodule (primeRadical R N) := by
  have hpe : e.symm.toLinearMap.comp e.toLinearMap = LinearMap.id := by ext x; simp
  rw [← linearEquiv_primeRadical_map e, isNilpotentSubmodule_iff, isNilpotentSubmodule_iff]
  constructor
  · rintro ⟨l, hl, hpow⟩
    refine ⟨l, hl, ?_⟩
    rw [submodulePow_map_of_leftInverse hpe _ hl, hpow, Submodule.map_bot]
  · rintro ⟨l, hl, hpow⟩
    refine ⟨l, hl, ?_⟩
    rw [submodulePow_map_of_leftInverse hpe _ hl] at hpow
    exact (map_eq_bot_iff_of_injective e.injective).mp hpow

end SplitSummands

section DirectSumLemmas

open DirectSum

/-- For an `(⨁ i, M i)^(Λ)`-projective direct sum, the Levitzki radical decomposes as the direct
sum of the Levitzki radicals of the summands. -/
theorem IsCoprodProjective.levitzkiRadical_directSum {R : Type u} [Ring R]
    {ι : Type w} [DecidableEq ι] {M : ι → Type v}
    [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
    (hD : IsCoprodProjective R (⨁ i, M i)) :
    levitzkiRadical R (⨁ i, M i) =
      ⨆ i, (levitzkiRadical R (M i)).map (DirectSum.lof R ι M i) := by
  classical
  apply le_antisymm
  · intro x hx
    rw [← DirectSum.sum_support_of x]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    have hpe : (DirectSum.component R ι M i).comp (DirectSum.lof R ι M i) = LinearMap.id := by
      ext m; simp
    have hi : DirectSum.component R ι M i x ∈ levitzkiRadical R (M i) := by
      rw [← hD.map_levitzkiRadical_of_leftInverse hpe]
      exact Submodule.mem_map_of_mem hx
    exact Submodule.mem_iSup_of_mem i (Submodule.mem_map_of_mem hi)
  · refine iSup_le fun i ↦ ?_
    have hpe : (DirectSum.component R ι M i).comp (DirectSum.lof R ι M i) = LinearMap.id := by
      ext m; simp
    rw [← hD.map_levitzkiRadical_of_leftInverse hpe, ← Submodule.map_comp]
    exact Submodule.map_le_iff_le_comap.mpr
      (hD.isFullyInvariant_levitzkiRadical
        ((DirectSum.lof R ι M i).comp (DirectSum.component R ι M i)))

/-- `Finsupp` version of the Levitzki radical direct-sum decomposition. -/
theorem IsCoprodProjective.levitzkiRadical_finsupp {R : Type u} [Ring R]
    {ι : Type w} {M : Type v} [AddCommGroup M] [Module R M]
    (hF : IsCoprodProjective R (ι →₀ M)) :
    levitzkiRadical R (ι →₀ M) =
      ⨆ i : ι, (levitzkiRadical R M).map (Finsupp.lsingle i) := by
  apply le_antisymm
  · intro x hx
    rw [← Finsupp.sum_single x]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    have hpe : (Finsupp.lapply (R := R) (M := M) i).comp (Finsupp.lsingle i) = LinearMap.id := by
      ext m; simp
    have hi : x i ∈ levitzkiRadical R M := by
      rw [← hF.map_levitzkiRadical_of_leftInverse hpe]
      exact Submodule.mem_map_of_mem hx
    exact Submodule.mem_iSup_of_mem i (Submodule.mem_map_of_mem hi)
  · refine iSup_le fun i ↦ ?_
    have hpe : (Finsupp.lapply (R := R) (M := M) i).comp (Finsupp.lsingle i) = LinearMap.id := by
      ext m; simp
    rw [← hF.map_levitzkiRadical_of_leftInverse hpe, ← Submodule.map_comp]
    exact Submodule.map_le_iff_le_comap.mpr
      (hF.isFullyInvariant_levitzkiRadical
        ((Finsupp.lsingle (R := R) (M := M) i).comp (Finsupp.lapply i)))

/-- Binary product version of the Levitzki radical direct-sum decomposition. -/
theorem IsCoprodProjective.levitzkiRadical_prod {R : Type u} [Ring R]
    {M₁ : Type v} {M₂ : Type w}
    [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
    (hP : IsCoprodProjective R (M₁ × M₂)) :
    levitzkiRadical R (M₁ × M₂) = (levitzkiRadical R M₁).prod (levitzkiRadical R M₂) := by
  have hpe₁ : (LinearMap.fst R M₁ M₂).comp (LinearMap.inl R M₁ M₂) = LinearMap.id := by
    ext x; rfl
  have hpe₂ : (LinearMap.snd R M₁ M₂).comp (LinearMap.inr R M₁ M₂) = LinearMap.id := by
    ext x; rfl
  apply le_antisymm
  · rintro ⟨x₁, x₂⟩ hx
    refine ⟨?_, ?_⟩
    · rw [← hP.map_levitzkiRadical_of_leftInverse hpe₁]
      exact Submodule.mem_map_of_mem hx
    · rw [← hP.map_levitzkiRadical_of_leftInverse hpe₂]
      exact Submodule.mem_map_of_mem hx
  · rintro ⟨x₁, x₂⟩ ⟨hx₁, hx₂⟩
    have h1 : (x₁, (0 : M₂)) ∈ levitzkiRadical R (M₁ × M₂) := by
      rw [← hP.map_levitzkiRadical_of_leftInverse hpe₁] at hx₁
      rcases Submodule.mem_map.mp hx₁ with ⟨y, hy, hy₁⟩
      have hy₁' : y.1 = x₁ := hy₁
      have := hP.isFullyInvariant_levitzkiRadical
        ((LinearMap.inl R M₁ M₂).comp (LinearMap.fst R M₁ M₂)) hy
      simpa [hy₁'] using this
    have h2 : ((0 : M₁), x₂) ∈ levitzkiRadical R (M₁ × M₂) := by
      rw [← hP.map_levitzkiRadical_of_leftInverse hpe₂] at hx₂
      rcases Submodule.mem_map.mp hx₂ with ⟨y, hy, hy₂⟩
      have hy₂' : y.2 = x₂ := hy₂
      have := hP.isFullyInvariant_levitzkiRadical
        ((LinearMap.inr R M₁ M₂).comp (LinearMap.snd R M₁ M₂)) hy
      simpa [hy₂'] using this
    have hadd : (x₁, x₂) = (x₁, (0 : M₂)) + ((0 : M₁), x₂) := by ext <;> simp
    rw [hadd]
    exact Submodule.add_mem _ h1 h2

/-- An `(⨁ i, M i)^(Λ)`-projective direct sum is semiprime if and only if every summand `M i` is
semiprime. -/
theorem IsCoprodProjective.isSemiprimeModule_directSum_iff {R : Type u} [Ring R]
    {ι : Type w} {M : ι → Type v}
    [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
    (hD : IsCoprodProjective R (⨁ i, M i)) :
    IsSemiprimeModule R (⨁ i, M i) ↔ ∀ i, IsSemiprimeModule R (M i) := by
  classical
  have hMi : ∀ i, IsCoprodProjective R (M i) := by
    intro i
    rw [isCoprodProjective_iff]
    intro Λ
    have hpe : (DirectSum.component R ι M i).comp (DirectSum.lof R ι M i) = LinearMap.id := by
      ext m; simp
    have hpe' : ∀ x : M i, DirectSum.component R ι M i (DirectSum.lof R ι M i x) = x :=
      fun x ↦ LinearMap.congr_fun hpe x
    let p₁ : (ULift.{w} Λ →₀ ⨁ j, M j) →ₗ[R] (ULift.{w} Λ →₀ M i) :=
      Finsupp.mapRange.linearMap (DirectSum.component R ι M i)
    have hp₁ : Function.Surjective p₁ :=
      Finsupp.mapRange_surjective _ (map_zero _) (Function.LeftInverse.surjective hpe')
    let p₂ : (ULift.{w} Λ →₀ M i) →ₗ[R] (Λ →₀ M i) :=
      Finsupp.lmapDomain (M i) R ULift.down
    have hp₂ : Function.Surjective p₂ := by
      intro v
      refine ⟨v.mapDomain ULift.up, ?_⟩
      change (v.mapDomain ULift.up).mapDomain ULift.down = v
      rw [← Finsupp.mapDomain_comp]
      simp
    have hrel : IsRelProjective R (⨁ j, M j) (Λ →₀ M i) :=
      ((isCoprodProjective_iff.mp hD) (ULift.{w} Λ)).of_surjective (p₂.comp p₁) (hp₂.comp hp₁)
    exact hrel.of_leftInverse hpe
  rw [hD.isSemiprimeModule_iff_levitzkiRadical_eq_bot, hD.levitzkiRadical_directSum, iSup_eq_bot]
  refine forall_congr' fun i ↦ ?_
  rw [(hMi i).isSemiprimeModule_iff_levitzkiRadical_eq_bot]
  have hinj : Function.Injective (DirectSum.lof R ι M i) := fun x y hxy ↦ by
    simpa using congrArg (DirectSum.component R ι M i) hxy
  exact map_eq_bot_iff_of_injective hinj

end DirectSumLemmas

section SemiprimeRingTFAE

section SemiprimeRingHelpers

variable {R : Type u} [Ring R]

/-- A ring `R` is semiprime if and only if `R` is a semiprime left `R`-module. -/
theorem isSemiprimeRing_iff_isSemiprimeModule_self :
    IsSemiprimeRing R ↔ IsSemiprimeModule R R := by
  rw [isSemiprimeRing_iff_forall_mul_mul_eq_zero, isSemiprimeModule_iff,
    isSemiprimeSubmodule_iff]
  constructor
  · intro hR
    refine ⟨isFullyInvariant_bot, fun I hI hII ↦ ?_⟩
    intro a haI
    apply hR a
    intro r
    have har : a * r ∈ I := by
      have h1 := hI (LinearMap.mulRight R r) haI
      simpa using h1
    have hmem : a * r * a ∈ submoduleProd I I := by
      rw [submoduleProd_eq_mul]
      exact Submodule.mul_mem_mul har haI
    exact hII hmem
  · intro hmod a ha
    let I : Ideal R := submoduleProd (Submodule.span R {a}) ⊤
    have hsq : submoduleProd (Submodule.span R {a}) (Submodule.span R {a}) = ⊥ := by
      rw [submoduleProd_eq_mul, ← le_bot_iff, Submodule.mul_le]
      intro x hx y hy
      rcases Submodule.mem_span_singleton.mp hx with ⟨r₁, rfl⟩
      rcases Submodule.mem_span_singleton.mp hy with ⟨r₂, rfl⟩
      change r₁ * a * (r₂ * a) = 0
      calc
        r₁ * a * (r₂ * a) = r₁ * (a * r₂ * a) := by simp only [mul_assoc]
        _ = 0 := by rw [ha r₂, mul_zero]
    have hcp : IsCoprodProjective R R := IsCoprodProjective.of_projective
    have hII : submoduleProd I I = ⊥ := by
      have h2 : submoduleProd I I = submodulePow I 2 := by
        rw [submodulePow_succ_succ, submodulePow_one]
      rw [h2, hcp.submodulePow_submoduleProd_top _ (by omega : 0 < 2),
        submodulePow_succ_succ, submodulePow_one, hsq, submoduleProd_bot_left]
    have hI_bot : I ≤ ⊥ := hmod.2 (isFullyInvariant_submoduleProd_top _) hII.le
    exact hI_bot (le_submoduleProd_top _ (Submodule.subset_span rfl))

private theorem isSemiprimeRing_mulOpposite_iff :
    IsSemiprimeRing Rᵐᵒᵖ ↔ IsSemiprimeRing R := by
  rw [isSemiprimeRing_iff_forall_mul_mul_eq_zero, isSemiprimeRing_iff_forall_mul_mul_eq_zero]
  constructor
  · intro h a ha
    have h1 := h (MulOpposite.op a) fun r ↦ by
      rw [← MulOpposite.op_unop r, ← MulOpposite.op_mul, ← MulOpposite.op_mul,
        ← mul_assoc a r.unop a, ha r.unop, MulOpposite.op_zero]
    exact MulOpposite.op_injective (by simpa using h1)
  · intro h a ha
    have h1 := h a.unop fun r ↦ by
      have hr := ha (MulOpposite.op r)
      have hr' := congrArg MulOpposite.unop hr
      simpa [mul_assoc] using hr'
    exact MulOpposite.unop_injective (by simpa using h1)

end SemiprimeRingHelpers

/-- Equivalent characterizations of semiprime rings via free and projective left modules. -/
theorem semiprimeRing_tfae (R : Type u) [Ring R] :
    List.TFAE
      [IsSemiprimeRing R,
       ∀ (M : Type (max u v)) [AddCommGroup M] [Module R M] [Module.Free R M],
         IsSemiprimeModule R M,
       ∀ (M : Type (max u v)) [AddCommGroup M] [Module R M] [Module.Projective R M],
         IsSemiprimeModule R M] := by
  tfae_have 1 → 2 := by
    intro hR M _ _ _
    have hRR : IsSemiprimeModule R R := isSemiprimeRing_iff_isSemiprimeModule_self.mp hR
    have hcpR : IsCoprodProjective R R := IsCoprodProjective.of_projective
    have hLR : levitzkiRadical R R = ⊥ :=
      hcpR.isSemiprimeModule_iff_levitzkiRadical_eq_bot.mp hRR
    let b := Module.Free.chooseBasis R M
    let F := Module.Free.ChooseBasisIndex R M →₀ R
    have hF_cp : IsCoprodProjective R F := IsCoprodProjective.of_projective
    have hLF : levitzkiRadical R F = ⊥ := by
      rw [hF_cp.levitzkiRadical_finsupp, hLR]
      simp
    have hF_sp : IsSemiprimeModule R F :=
      hF_cp.isSemiprimeModule_iff_levitzkiRadical_eq_bot.mpr hLF
    exact (linearEquiv_isSemiprimeModule_iff b.repr.symm).mp hF_sp
  tfae_have 2 → 3 := by
    intro hfree M _ _ _
    let p : (M →₀ R) →ₗ[R] M := Finsupp.linearCombination R id
    have hp : Function.Surjective p := fun m ↦ ⟨Finsupp.single m 1, by simp [p]⟩
    obtain ⟨e, hpe⟩ := Module.projective_lifting_property p LinearMap.id hp
    have hF_sp : IsSemiprimeModule R (M →₀ R) := hfree (M →₀ R)
    have hF_cp : IsCoprodProjective R (M →₀ R) := IsCoprodProjective.of_projective
    have hLF : levitzkiRadical R (M →₀ R) = ⊥ :=
      hF_cp.isSemiprimeModule_iff_levitzkiRadical_eq_bot.mp hF_sp
    have hLM : levitzkiRadical R M = ⊥ := by
      rw [← hF_cp.map_levitzkiRadical_of_leftInverse hpe, hLF, Submodule.map_bot]
    have hM_cp : IsCoprodProjective R M := IsCoprodProjective.of_projective
    exact hM_cp.isSemiprimeModule_iff_levitzkiRadical_eq_bot.mpr hLM
  tfae_have 3 → 1 := by
    intro hproj
    have hUR : IsSemiprimeModule R (ULift.{v} R) := hproj (ULift.{v} R)
    have hRR : IsSemiprimeModule R R :=
      (linearEquiv_isSemiprimeModule_iff ULift.moduleEquiv).mp hUR
    exact isSemiprimeRing_iff_isSemiprimeModule_self.mpr hRR
  tfae_finish

/-- Equivalent characterizations of semiprime rings via free and projective right modules
(modeled as left `Rᵐᵒᵖ`-modules). -/
theorem semiprimeRing_right_tfae (R : Type u) [Ring R] :
    List.TFAE
      [IsSemiprimeRing R,
       ∀ (M : Type (max u v)) [AddCommGroup M] [Module Rᵐᵒᵖ M] [Module.Free Rᵐᵒᵖ M],
         IsSemiprimeModule Rᵐᵒᵖ M,
       ∀ (M : Type (max u v)) [AddCommGroup M] [Module Rᵐᵒᵖ M] [Module.Projective Rᵐᵒᵖ M],
         IsSemiprimeModule Rᵐᵒᵖ M] := by
  have h := semiprimeRing_tfae.{u, v} Rᵐᵒᵖ
  tfae_have 1 ↔ 2 := by
    rw [← isSemiprimeRing_mulOpposite_iff]
    exact h.out 1 2
  tfae_have 2 ↔ 3 := h.out 2 3
  tfae_finish

end SemiprimeRingTFAE

section NilpotentPrimeRadicalTFAE

section NilpotentPrimeRadicalHelpers

variable {R : Type u} [Ring R]

private theorem isFullyInvariant_iff_isTwoSided (I : Ideal R) :
    I.IsFullyInvariant ↔ I.IsTwoSided := by
  constructor
  · intro h
    refine ⟨fun {a} b ha ↦ ?_⟩
    have h1 := h (LinearMap.mulRight R b) ha
    simpa using h1
  · intro h f a ha
    have hfa : f a = a * f 1 := by simpa using map_smul f a (1 : R)
    rw [Submodule.mem_comap, hfa]
    exact @Ideal.mul_mem_right R a (f 1) _ I h ha

private theorem isPrimeSubmodule_iff_isTwoSidedPrime (P : Ideal R) :
    IsPrimeSubmodule P ↔ P.IsTwoSidedPrime := by
  rw [isPrimeSubmodule_iff, Ideal.isTwoSidedPrime_iff]
  constructor
  · rintro ⟨hfi, hne, hmul⟩
    refine ⟨(isFullyInvariant_iff_isTwoSided P).mp hfi, hne, fun J₁ J₂ hJ₁ hJ₂ hle ↦ ?_⟩
    have hprod : submoduleProd J₁ J₂ ≤ P := by
      rw [submoduleProd_eq_mul, Submodule.mul_le]
      exact hle
    exact hmul ((isFullyInvariant_iff_isTwoSided J₁).mpr hJ₁)
      ((isFullyInvariant_iff_isTwoSided J₂).mpr hJ₂) hprod
  · rintro ⟨h2, hne, hmul⟩
    refine ⟨(isFullyInvariant_iff_isTwoSided P).mpr h2, hne, fun J₁ J₂ hJ₁ hJ₂ hle ↦ ?_⟩
    have : Ideal.IsTwoSided J₁ := (isFullyInvariant_iff_isTwoSided J₁).mp hJ₁
    have : Ideal.IsTwoSided J₂ := (isFullyInvariant_iff_isTwoSided J₂).mp hJ₂
    rw [submoduleProd_eq_mul, Submodule.mul_le] at hle
    exact hmul hle

/-- The module prime radical of `R` as a left `R`-module coincides with the ring prime radical. -/
theorem primeRadical_self_eq_ringPrimeRadical :
    primeRadical R R = Ring.primeRadical R := by
  ext a
  rw [primeRadical_def, Submodule.mem_sInf, Ring.mem_primeRadical_iff]
  refine ⟨fun h P hP ↦ h P ((isPrimeSubmodule_iff_isTwoSidedPrime P).mpr hP),
    fun h P hP ↦ h P ((isPrimeSubmodule_iff_isTwoSidedPrime P).mp hP)⟩

private theorem submodulePow_ideal_eq_pow (I : Ideal R) :
    ∀ {l : ℕ}, 0 < l → submodulePow I l = I ^ l
  | 1, _ => by rw [submodulePow_one, Submodule.pow_one]
  | l + 2, _ => by
      rw [submodulePow_succ_succ, submodulePow_ideal_eq_pow I (Nat.succ_pos l),
        submoduleProd_eq_mul, ← Submodule.pow_succ]

private theorem isNilpotentSubmodule_ideal_iff (I : Ideal R) :
    IsNilpotentSubmodule I ↔ IsNilpotent I := by
  rw [isNilpotentSubmodule_iff]
  constructor
  · rintro ⟨l, hl, hpow⟩
    exact ⟨l, by rw [Submodule.zero_eq_bot, ← submodulePow_ideal_eq_pow I hl]; exact hpow⟩
  · rintro ⟨l, hpow⟩
    rw [Submodule.zero_eq_bot] at hpow
    by_cases hl : l = 0
    · subst hl
      have htop : (⊤ : Ideal R) = ⊥ := by simpa [Submodule.pow_zero, Ideal.one_eq_top] using hpow
      refine ⟨1, Nat.one_pos, le_bot_iff.mp (htop ▸ le_top)⟩
    · have hl' : 0 < l := Nat.pos_of_ne_zero hl
      exact ⟨l, hl', by rw [submodulePow_ideal_eq_pow I hl']; exact hpow⟩

private theorem finsupp_mem_iSup_map_lsingle_iff {ι : Type w} (I : Ideal R) (x : ι →₀ R) :
    x ∈ (⨆ i : ι, Submodule.map (Finsupp.lsingle i) I) ↔ ∀ i : ι, x i ∈ I := by
  constructor
  · intro hx
    have hle : (⨆ i : ι, Submodule.map (Finsupp.lsingle i) I) ≤
        { carrier := {v : ι →₀ R | ∀ j : ι, v j ∈ I}
          add_mem' := fun ha hb j ↦ I.add_mem (ha j) (hb j)
          zero_mem' := fun _ ↦ I.zero_mem
          smul_mem' := fun r _ hv j ↦ I.mul_mem_left r (hv j) } := by
      refine iSup_le fun i ↦ ?_
      rintro _ ⟨a, haI, rfl⟩ j
      classical
      by_cases hji : i = j
      · subst hji; simpa using haI
      · simp [hji]
    exact hle hx
  · intro hx
    rw [← Finsupp.sum_single x]
    exact Submodule.sum_mem _ fun i _ ↦
      Submodule.mem_iSup_of_mem i (Submodule.mem_map_of_mem (hx i))

private theorem submoduleProd_finsupp_iSup_le {ι : Type w} (I J : Ideal R) :
    submoduleProd (⨆ i : ι, Submodule.map (Finsupp.lsingle i) I)
      (⨆ i : ι, Submodule.map (Finsupp.lsingle i) J) ≤
      ⨆ i : ι, Submodule.map (Finsupp.lsingle i) (I * J) := by
  rw [submoduleProd_le_iff]
  intro f hf
  rintro _ ⟨x, hx, rfl⟩
  rw [SetLike.mem_coe, finsupp_mem_iSup_map_lsingle_iff] at hx
  rw [finsupp_mem_iSup_map_lsingle_iff]
  intro j
  have hx_sum : x = ∑ i ∈ x.support, x i • Finsupp.single i (1 : R) := by
    conv_lhs => rw [← Finsupp.sum_single x]
    rw [Finsupp.sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Finsupp.smul_single]
  rw [hx_sum, map_sum]
  change (Finsupp.lapply (R := R) (M := R) j)
    (∑ i ∈ x.support, f (x i • Finsupp.single i (1 : R))) ∈ I * J
  rw [map_sum]
  refine Submodule.sum_mem _ fun i _ ↦ ?_
  change (f (x i • Finsupp.single i (1 : R))) j ∈ I * J
  rw [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
  have hfj : f (Finsupp.single i (1 : R)) j ∈ J :=
    (finsupp_mem_iSup_map_lsingle_iff J _).mp (hf (LinearMap.mem_range_self f _)) j
  exact Submodule.mul_mem_mul (hx i) hfj

private theorem submodulePow_finsupp_iSup_le {ι : Type w} (I : Ideal R) :
    ∀ {l : ℕ}, 0 < l →
      submodulePow (⨆ i : ι, Submodule.map (Finsupp.lsingle i) I) l ≤
        ⨆ i : ι, Submodule.map (Finsupp.lsingle i) (I ^ l)
  | 1, _ => by simp [Submodule.pow_one]
  | l + 2, _ => by
      rw [submodulePow_succ_succ, Submodule.pow_succ]
      exact (submoduleProd_mono_left (submodulePow_finsupp_iSup_le I (Nat.succ_pos l)) _).trans
        (submoduleProd_finsupp_iSup_le (I ^ (l + 1)) I)

private def opIdeal (I : Ideal R) [I.IsTwoSided] : Ideal Rᵐᵒᵖ where
  carrier := {x : Rᵐᵒᵖ | x.unop ∈ I}
  add_mem' hx hy := I.add_mem hx hy
  zero_mem' := I.zero_mem
  smul_mem' r _ hx := by
    change (r * _).unop ∈ I
    rw [MulOpposite.unop_mul]
    exact I.mul_mem_right r.unop hx

private theorem isTwoSided_opIdeal (I : Ideal R) [I.IsTwoSided] :
    (opIdeal I).IsTwoSided :=
  ⟨fun {_} b hx ↦ by
    change (_ * b).unop ∈ I
    rw [MulOpposite.unop_mul]
    exact I.mul_mem_left b.unop hx⟩

private theorem opIdeal_mul (A B : Ideal R) [A.IsTwoSided] [B.IsTwoSided]
    [(B * A).IsTwoSided] :
    opIdeal A * opIdeal B = opIdeal (B * A) := by
  apply le_antisymm
  · rw [Submodule.mul_le]
    intro a ha b hb
    change (a * b).unop ∈ B * A
    rw [MulOpposite.unop_mul]
    exact Submodule.mul_mem_mul hb ha
  · intro x hx
    change x.unop ∈ B * A at hx
    have hmem : ∀ y ∈ B * A, MulOpposite.op y ∈ opIdeal A * opIdeal B := by
      intro y hy
      refine Submodule.mul_induction_on hy ?_ ?_
      · intro b hb a ha
        rw [MulOpposite.op_mul]
        exact Submodule.mul_mem_mul ha hb
      · intro u v hu hv
        rw [MulOpposite.op_add]
        exact Submodule.add_mem _ hu hv
    simpa using hmem x.unop hx

private theorem isTwoSided_pow (I : Ideal R) [I.IsTwoSided] :
    ∀ n : ℕ, (I ^ n).IsTwoSided
  | 0 => ⟨fun {_} _ _ ↦ by simp [Submodule.pow_zero, Ideal.one_eq_top]⟩
  | n + 1 => by
      have := isTwoSided_pow I n
      rw [Submodule.pow_succ]
      exact ⟨fun {_} b hx ↦ Submodule.mul_induction_on hx
        (fun a ha c hc ↦ by
          rw [mul_assoc]
          exact Submodule.mul_mem_mul ha (I.mul_mem_right b hc))
        (fun u v hu hv ↦ by
          rw [add_mul]
          exact Submodule.add_mem _ hu hv)⟩

private theorem opIdeal_pow (I : Ideal R) [I.IsTwoSided] :
    ∀ n : ℕ, (opIdeal I) ^ n = @opIdeal R _ (I ^ n) (isTwoSided_pow I n)
  | 0 => by
      ext x
      simp [Submodule.pow_zero, Ideal.one_eq_top, opIdeal]
  | n + 1 => by
      have := isTwoSided_pow I n
      have : (I * I ^ n).IsTwoSided := by
        rw [← Ideal.IsTwoSided.pow_succ]
        exact isTwoSided_pow I (n + 1)
      rw [Submodule.pow_succ, opIdeal_pow I n, opIdeal_mul (I ^ n) I]
      congr 1
      exact (Ideal.IsTwoSided.pow_succ n).symm

private theorem isStronglyNilpotent_op_iff (a : R) :
    IsStronglyNilpotent (MulOpposite.op a) ↔ IsStronglyNilpotent a := by
  rw [isStronglyNilpotent_iff, isStronglyNilpotent_iff]
  constructor
  · intro h f hf0 hf
    have h1 : Ring.IsMSequence (fun k ↦ MulOpposite.op (f k)) := fun n ↦ by
      obtain ⟨x, hx⟩ := hf n
      exact ⟨MulOpposite.op x, by
        dsimp only
        rw [← MulOpposite.op_mul, ← MulOpposite.op_mul, ← mul_assoc (f n) x (f n), ← hx]⟩
    obtain ⟨n, hn⟩ := h (fun k ↦ MulOpposite.op (f k)) (by simp [hf0]) h1
    exact ⟨n, MulOpposite.op_injective (by simpa using hn)⟩
  · intro h f hf0 hf
    have h1 : Ring.IsMSequence (fun k ↦ (f k).unop) := fun n ↦ by
      obtain ⟨x, hx⟩ := hf n
      refine ⟨x.unop, ?_⟩
      have hx' := congrArg MulOpposite.unop hx
      simpa [mul_assoc] using hx'
    obtain ⟨n, hn⟩ := h (fun k ↦ (f k).unop) (by simp [hf0]) h1
    exact ⟨n, MulOpposite.unop_injective (by simpa using hn)⟩

private theorem primeRadical_mulOpposite_eq_opIdeal :
    Ring.primeRadical Rᵐᵒᵖ = opIdeal (Ring.primeRadical R) := by
  ext x
  rw [Ring.mem_primeRadical_iff_isStronglyNilpotent]
  change IsStronglyNilpotent x ↔ x.unop ∈ Ring.primeRadical R
  rw [Ring.mem_primeRadical_iff_isStronglyNilpotent]
  conv_lhs => rw [← MulOpposite.op_unop x]
  exact isStronglyNilpotent_op_iff x.unop

private theorem isNilpotent_primeRadical_mulOpposite_iff :
    IsNilpotent (Ring.primeRadical Rᵐᵒᵖ) ↔ IsNilpotent (Ring.primeRadical R) := by
  rw [primeRadical_mulOpposite_eq_opIdeal]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    rw [opIdeal_pow, Submodule.zero_eq_bot] at hn
    rw [Submodule.zero_eq_bot, ← le_bot_iff]
    intro a ha
    have hmem : MulOpposite.op a ∈ (⊥ : Ideal Rᵐᵒᵖ) := hn ▸ ha
    exact MulOpposite.op_injective (by simpa using hmem)
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    rw [Submodule.zero_eq_bot] at hn
    rw [opIdeal_pow, Submodule.zero_eq_bot, ← le_bot_iff]
    intro x hx
    have h0 : x.unop ∈ (⊥ : Ideal R) := hn ▸ hx
    exact MulOpposite.unop_injective (by simpa using h0)

end NilpotentPrimeRadicalHelpers

/-- Equivalent characterizations of rings with nilpotent prime radical via free and projective left
modules. -/
theorem isNilpotent_primeRadical_tfae (R : Type u) [Ring R] :
    List.TFAE
      [IsNilpotent (Ring.primeRadical R),
       ∀ (M : Type (max u v)) [AddCommGroup M] [Module R M] [Module.Free R M],
         IsNilpotentSubmodule (primeRadical R M),
       ∀ (M : Type (max u v)) [AddCommGroup M] [Module R M] [Module.Projective R M],
         IsNilpotentSubmodule (primeRadical R M)] := by
  tfae_have 1 → 2 := by
    intro hR M _ _ _
    have hPR_nil : IsNilpotentSubmodule (primeRadical R R) := by
      rw [primeRadical_self_eq_ringPrimeRadical]
      exact (isNilpotentSubmodule_ideal_iff _).mpr hR
    have hR_cp : IsCoprodProjective R R := IsCoprodProjective.of_projective
    have hLR_nil : IsNilpotentSubmodule (levitzkiRadical R R) :=
      hPR_nil.mono hR_cp.levitzkiRadical_le_primeRadical
    obtain ⟨n, hn, hLn⟩ := (isNilpotentSubmodule_iff _).mp hLR_nil
    have hLn_pow : (levitzkiRadical R R) ^ n = ⊥ := by
      rw [← submodulePow_ideal_eq_pow _ hn, hLn]
    let b := Module.Free.chooseBasis R M
    let F := Module.Free.ChooseBasisIndex R M →₀ R
    have hF_cp : IsCoprodProjective R F := IsCoprodProjective.of_projective
    have hLF_nil : IsNilpotentSubmodule (levitzkiRadical R F) := by
      rw [isNilpotentSubmodule_iff]
      refine ⟨n, hn, ?_⟩
      rw [hF_cp.levitzkiRadical_finsupp, ← le_bot_iff]
      refine (submodulePow_finsupp_iSup_le (levitzkiRadical R R) hn).trans ?_
      rw [hLn_pow]
      simp
    have hPF_nil : IsNilpotentSubmodule (primeRadical R F) := by
      rw [hF_cp.primeRadical_eq_levitzkiRadical_of_isNilpotent hLF_nil]
      exact hLF_nil
    exact (linearEquiv_isNilpotentSubmodule_primeRadical_iff b.repr.symm).mp hPF_nil
  tfae_have 2 → 3 := by
    intro hfree M _ _ _
    let p : (M →₀ R) →ₗ[R] M := Finsupp.linearCombination R id
    have hp : Function.Surjective p := fun m ↦ ⟨Finsupp.single m 1, by simp [p]⟩
    obtain ⟨e, hpe⟩ := Module.projective_lifting_property p LinearMap.id hp
    have hpe' : ∀ x : M, p (e x) = x := fun x ↦ LinearMap.congr_fun hpe x
    have hF_cp : IsCoprodProjective R (M →₀ R) := IsCoprodProjective.of_projective
    have hPF_nil : IsNilpotentSubmodule (primeRadical R (M →₀ R)) := hfree (M →₀ R)
    have hLF_nil : IsNilpotentSubmodule (levitzkiRadical R (M →₀ R)) :=
      hPF_nil.mono hF_cp.levitzkiRadical_le_primeRadical
    have hLM_map_le : (levitzkiRadical R M).map e ≤ levitzkiRadical R (M →₀ R) := by
      rw [← hF_cp.map_levitzkiRadical_of_leftInverse hpe, ← Submodule.map_comp]
      exact Submodule.map_le_iff_le_comap.mpr
        (hF_cp.isFullyInvariant_levitzkiRadical (e.comp p))
    obtain ⟨n, hn, hpow⟩ := (isNilpotentSubmodule_iff _).mp (hLF_nil.mono hLM_map_le)
    have hinj : Function.Injective e := Function.LeftInverse.injective hpe'
    have hLM_nil : IsNilpotentSubmodule (levitzkiRadical R M) := by
      rw [isNilpotentSubmodule_iff]
      refine ⟨n, hn, ?_⟩
      rw [submodulePow_map_of_leftInverse hpe _ hn] at hpow
      exact (map_eq_bot_iff_of_injective hinj).mp hpow
    have hM_cp : IsCoprodProjective R M := IsCoprodProjective.of_projective
    rw [hM_cp.primeRadical_eq_levitzkiRadical_of_isNilpotent hLM_nil]
    exact hLM_nil
  tfae_have 3 → 1 := by
    intro hproj
    have hUR : IsNilpotentSubmodule (primeRadical R (ULift.{v} R)) := hproj (ULift.{v} R)
    have hPR : IsNilpotentSubmodule (primeRadical R R) :=
      (linearEquiv_isNilpotentSubmodule_primeRadical_iff ULift.moduleEquiv).mp hUR
    rw [primeRadical_self_eq_ringPrimeRadical] at hPR
    exact (isNilpotentSubmodule_ideal_iff _).mp hPR
  tfae_finish

/-- Equivalent characterizations of rings with nilpotent prime radical via free and projective right
modules (modeled as left `Rᵐᵒᵖ`-modules). -/
theorem isNilpotent_primeRadical_right_tfae (R : Type u) [Ring R] :
    List.TFAE
      [IsNilpotent (Ring.primeRadical R),
       ∀ (M : Type (max u v)) [AddCommGroup M] [Module Rᵐᵒᵖ M] [Module.Free Rᵐᵒᵖ M],
         IsNilpotentSubmodule (primeRadical Rᵐᵒᵖ M),
       ∀ (M : Type (max u v)) [AddCommGroup M] [Module Rᵐᵒᵖ M] [Module.Projective Rᵐᵒᵖ M],
         IsNilpotentSubmodule (primeRadical Rᵐᵒᵖ M)] := by
  have h := isNilpotent_primeRadical_tfae.{u, v} Rᵐᵒᵖ
  tfae_have 1 ↔ 2 := by
    rw [← isNilpotent_primeRadical_mulOpposite_iff]
    exact h.out 1 2
  tfae_have 2 ↔ 3 := h.out 2 3
  tfae_finish

end NilpotentPrimeRadicalTFAE

end DirectSumsAndFreeProjective

end Papers.arxiv_2109_14043
