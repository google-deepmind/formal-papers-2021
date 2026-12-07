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

public import PaperLib.RingTheory.OreLocalization.NonsingularModule.Annihilator
public import Papers.arxiv_2109_14043.Defs

import Papers.arxiv_2109_14043.Section3Basic
import Papers.arxiv_2109_14043.Section3Radical
import Papers.arxiv_2109_14043.Section4Ann

/-!
# Section 4 Nil-Submodule and Relative Annihilator Results for `arxiv-2109.14043`

This module formalizes the remaining Section 4 results of John A. Beachy and Mauricio
Medina-Bárcenas, *"The nilpotency of the prime radical of a Goldie module"* (`arXiv:2109.14043v2`),
together with Herstein–Small's Lemma 1 (1964), proved under standard Lean axioms:

1. **Herstein–Small (1964) Lemma 1 (`HasRightAnnihilatorACC.exists_sq_zero_of_nil_rightIdeal`)**:
   In a ring `S` satisfying ACC on right annihilators, every nonzero nil right ideal `J` contains
   a nonzero element `g ∈ J` such that `g * s * g = 0` for all `s : S` (hence `(gS)^2 = 0`).
2. **Lemma 4.3 (`nilpsubnil`, unconditional)**:
   - `IsQuasiProjective.exists_nonzero_nilpotent_submodule_quotient` and
     `IsCoprodProjective.exists_nonzero_nilpotent_submodule_quotient`:
     Unamended Lemma 4.3 holds unconditionally as stated (without extra hypotheses on `K`, `N`,
     or `M ⧸ K`), together with its corollary `IsCoprodProjective.isNilSubmodule_le_primeRadical`
     (`N ≤ primeRadical R M` for any nil-submodule `N`), the `K = ⊥` / quotient-ACC /
     locally-nilpotent / Baer-radical forms, and `IsQuasiProjective.lemma_4_3_obstruction`.
3. **Lemma 4.12 (`rannncero`, unconditional for `N ≠ ⊥`)**:
   - `HasRightAnnihilatorACC.le_primeRadical_of_nil_rightIdeal` and
     `HasAnnihilatorACC.top_fg_of_projective`.
   - `IsCoprodProjective.relRightAnn_self_ne_bot`: holds unconditionally for any nonzero fully
     invariant nil-submodule `N` of an `M^(Λ)`-projective module `M` with ACC on annihilators
     (without requiring local nilpotency of `N`, finite generation of `M`, or projectivity of `M`),
     together with the locally nilpotent, finitely generated, and projective corollaries and
     `IsCoprodProjective.lemma_4_12_obstruction` / `lemma_4_12_nil_obstruction`.
4. **Proposition 4.13 (`subm`, unconditional for `N ≠ ⊥`)**:
   - `IsCoprodProjective.exists_subm_seq`: holds unconditionally for any nonzero fully invariant
     nil-submodule `N` with `relLeftAnn N (submodulePow N j) = ⊥` for all `j > 0`, together with
     the locally nilpotent, finitely generated, and projective corollaries and
     `IsCoprodProjective.prop_4_13_obstruction` / `prop_4_13_nil_obstruction`.
-/

public section

namespace Papers.arxiv_2109_14043

universe u v w

/-! ### Herstein–Small (1964) Lemma 1 -/

section HersteinSmall

variable {S : Type u} [Ring S]

private lemma pow_mul_mem_rightIdeal {J : Submodule Sᵐᵒᵖ S} {g : S} (hg : g ∈ J) (s : S) :
    ∀ k : ℕ, (g * s) ^ k * g ∈ J
  | 0 => by simpa using hg
  | k + 1 => by
      have ih : (g * s) ^ k * g ∈ J := pow_mul_mem_rightIdeal hg s k
      have hmul : (g * s) ^ (k + 1) * g = MulOpposite.op (s * g) • ((g * s) ^ k * g) := by
        rw [MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, pow_succ]
        simp only [mul_assoc]
      rw [hmul]
      exact J.smul_mem (MulOpposite.op (s * g)) ih

/-- **Herstein–Small (1964) Lemma 1**: If a ring `S` satisfies ACC on right annihilators and
`J : Submodule Sᵐᵒᵖ S` is a nonzero nil right ideal of `S`, then there exists a nonzero element
`g ∈ J` such that `g * s * g = 0` for all `s : S`. -/
theorem HasRightAnnihilatorACC.exists_sq_zero_of_nil_rightIdeal
    (hacc : HasRightAnnihilatorACC S) {J : Submodule Sᵐᵒᵖ S}
    (hJ_ne : J ≠ ⊥) (hJ_nil : ∀ x ∈ J, IsNilpotent x) :
    ∃ g ∈ J, g ≠ 0 ∧ ∀ s : S, g * s * g = 0 := by
  classical
  have hJ_exists : ∃ x ∈ J, x ≠ 0 := by
    by_contra h
    push Not at h
    apply hJ_ne
    rw [eq_bot_iff]
    intro x hx
    exact (Submodule.mem_bot Sᵐᵒᵖ).mpr (h x hx)
  obtain ⟨x₀, hx₀J, hx₀_ne⟩ := hJ_exists
  let T : Set {I : Submodule Sᵐᵒᵖ S // IsRightAnnihilatorIdeal S I} :=
    {A | ∃ g ∈ J, g ≠ 0 ∧ A.1 = Ring.rightAnnihilator ({g} : Set S)}
  have hT_ne : T.Nonempty :=
    ⟨⟨Ring.rightAnnihilator ({x₀} : Set S),
      isRightAnnihilatorIdeal_iff.mpr ⟨{x₀}, rfl⟩⟩, x₀, hx₀J, hx₀_ne, rfl⟩
  have hwf : WellFounded
      (· > · : {I : Submodule Sᵐᵒᵖ S // IsRightAnnihilatorIdeal S I} → _ → Prop) :=
    (hasRightAnnihilatorACC_iff S).mp hacc
  obtain ⟨A, ⟨g, hgJ, hg0, hA⟩, hmax⟩ := hwf.has_min T hT_ne
  refine ⟨g, hgJ, hg0, fun s ↦ ?_⟩
  by_contra hgsg
  have hgsJ : g * s ∈ J := by
    have hsmul : MulOpposite.op s • g ∈ J := J.smul_mem (MulOpposite.op s) hgJ
    simpa [MulOpposite.smul_eq_mul_unop] using hsmul
  obtain ⟨n, hn⟩ := hJ_nil (g * s) hgsJ
  have hex : ∃ k : ℕ, (g * s) ^ k * g = 0 := ⟨n, by rw [hn, zero_mul]⟩
  let k : ℕ := Nat.find hex
  have hk_zero : (g * s) ^ k * g = 0 := Nat.find_spec hex
  have hk_ne : k ≠ 0 := by
    intro h0
    rw [h0, pow_zero, one_mul] at hk_zero
    exact hg0 hk_zero
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hk_ne
  let h : S := (g * s) ^ m * g
  have hh0 : h ≠ 0 := Nat.find_min hex (by omega : m < k)
  have hhJ : h ∈ J := pow_mul_mem_rightIdeal hgJ s m
  let B : {I : Submodule Sᵐᵒᵖ S // IsRightAnnihilatorIdeal S I} :=
    ⟨Ring.rightAnnihilator ({h} : Set S), isRightAnnihilatorIdeal_iff.mpr ⟨{h}, rfl⟩⟩
  have hBT : B ∈ T := ⟨h, hhJ, hh0, rfl⟩
  have hAB : A ≤ B := by
    change A.1 ≤ Ring.rightAnnihilator ({h} : Set S)
    rw [hA]
    intro y hy
    rw [Ring.mem_rightAnnihilator] at hy ⊢
    intro z hz
    rcases Set.mem_singleton_iff.mp hz with rfl
    have hgy : g * y = 0 := hy g rfl
    change ((g * s) ^ m * g) * y = 0
    rw [mul_assoc, hgy, mul_zero]
  have hA_eq_B : A = B := by
    by_contra hne
    exact hmax B hBT (lt_of_le_of_ne hAB hne)
  have hsg_mem_B : s * g ∈ Ring.rightAnnihilator ({h} : Set S) := by
    rw [Ring.mem_rightAnnihilator]
    intro z hz
    rcases Set.mem_singleton_iff.mp hz with rfl
    change ((g * s) ^ m * g) * (s * g) = 0
    have hrew : ((g * s) ^ m * g) * (s * g) = (g * s) ^ (m + 1) * g := by
      rw [pow_succ]
      simp only [mul_assoc]
    have hmk : m + 1 = k := by omega
    rw [hrew, hmk]
    exact hk_zero
  have hsg_mem_A : s * g ∈ Ring.rightAnnihilator ({g} : Set S) := by
    rw [← hA]
    have hval : A.1 = Ring.rightAnnihilator ({h} : Set S) := congrArg Subtype.val hA_eq_B
    exact hval.symm ▸ hsg_mem_B
  have hzero : g * (s * g) = 0 := (Ring.mem_rightAnnihilator.mp hsg_mem_A) g rfl
  exact hgsg (by simpa [mul_assoc] using hzero)

end HersteinSmall

/-! ### Lemma 4.3 (Repaired): Nonzero Nilpotent Submodules -/

section Lemma43

variable {R : Type u} {M : Type v} [Ring R] [AddCommGroup M] [Module R M]

private lemma map_mkQ_ne_bot_of_lt {K N : Submodule R M} (hKN : K < N) :
    N.map K.mkQ ≠ ⊥ := by
  have hnot : ¬ (N ≤ K) := not_le_of_gt hKN
  rw [IsConcreteLE.not_le_iff_exists] at hnot
  obtain ⟨x, hxN, hxK⟩ := hnot
  intro hbot
  have hmem : K.mkQ x ∈ (⊥ : Submodule R (M ⧸ K)) := hbot ▸ Submodule.mem_map_of_mem hxN
  exact hxK ((Submodule.Quotient.mk_eq_zero K).mp hmem)

/-- **Lemma 4.3 (repaired, `K = ⊥` form)**: If `M` is quasi-projective and satisfies ACC on
annihilators, then every nonzero nil-submodule `N ≤ M` contains a nonzero nilpotent submodule
`L ≤ N` (in fact with `L_M L = ⊥`). -/
theorem IsQuasiProjective.exists_nonzero_nilpotent_submodule_of_isNilSubmodule
    (hM : IsQuasiProjective R M) (hacc : HasAnnihilatorACC R M)
    {N : Submodule R M} (hN_ne : N ≠ ⊥) (hN_nil : IsNilSubmodule N) :
    ∃ L : Submodule R M, L ≤ N ∧ L ≠ ⊥ ∧ IsNilpotentSubmodule L := by
  have hx_ex : ∃ x ∈ N, x ≠ 0 := by
    by_contra h
    push Not at h
    apply hN_ne
    rw [eq_bot_iff]
    intro x hx
    exact (Submodule.mem_bot R).mpr (h x hx)
  obtain ⟨x, hxN, hx0⟩ := hx_ex
  let S := Module.End R M
  let J : Submodule Sᵐᵒᵖ S :=
    { carrier := {f : S | LinearMap.range f ≤ Submodule.span R {x}}
      zero_mem' := by simp
      add_mem' := fun {f g} hf hg ↦ by
        rintro _ ⟨m, rfl⟩
        exact Submodule.add_mem _ (hf (LinearMap.mem_range_self f m))
          (hg (LinearMap.mem_range_self g m))
      smul_mem' := fun c {f} hf ↦ by
        rintro _ ⟨m, rfl⟩
        change (f * c.unop) m ∈ Submodule.span R {x}
        exact hf ⟨c.unop m, rfl⟩ }
  by_cases hJ : J = ⊥
  · refine ⟨Submodule.span R {x},
      Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hxN), ?_, ?_⟩
    · intro hbot
      have hmem : x ∈ (⊥ : Submodule R M) := hbot ▸ Submodule.subset_span rfl
      exact hx0 ((Submodule.mem_bot R).mp hmem)
    · rw [isNilpotentSubmodule_iff]
      refine ⟨2, by omega, ?_⟩
      rw [submodulePow_succ_succ, submodulePow_one, eq_bot_iff, submoduleProd_le_iff]
      intro f hf
      have hfJ : f ∈ J := hf
      rw [hJ] at hfJ
      have hf0 : f = 0 := (Submodule.mem_bot Sᵐᵒᵖ).mp hfJ
      rw [hf0]
      simp
  · have hJ_nil : ∀ f ∈ J, IsNilpotent f := fun f hf ↦
      (isNilSubmodule_iff N).mp hN_nil x hxN f hf
    obtain ⟨g, hgJ, hg0, hgsg⟩ :=
      HasRightAnnihilatorACC.exists_sq_zero_of_nil_rightIdeal
        hacc.hasRightAnnihilatorACC_end hJ hJ_nil
    refine ⟨LinearMap.range g,
      hgJ.trans (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hxN)), ?_, ?_⟩
    · intro hbot
      apply hg0
      ext m
      have hmem : g m ∈ (⊥ : Submodule R M) := hbot ▸ LinearMap.mem_range_self g m
      exact (Submodule.mem_bot R).mp hmem
    · rw [isNilpotentSubmodule_iff]
      refine ⟨2, by omega, ?_⟩
      rw [submodulePow_succ_succ, submodulePow_one, eq_bot_iff, submoduleProd_le_iff]
      intro h hh
      obtain ⟨t, ht⟩ := (isQuasiProjective_iff.mp hM).exists_lift_of_range_le g h hh
      rintro _ ⟨_, ⟨m, rfl⟩, rfl⟩
      rw [Submodule.mem_bot, ← ht, LinearMap.comp_apply]
      have h0 : (g * t * g) m = 0 := by rw [hgsg t]; rfl
      simpa [mul_apply_eq_comp] using h0

/-- **Lemma 4.3 (repaired, `nilpsubnil` — ACC on quotient)**: If `M` is quasi-projective,
`K < N` are submodules of `M` with `K` fully invariant and `N` a nil-submodule, and `M ⧸ K`
satisfies ACC on annihilators, then `N.map K.mkQ` contains a nonzero nilpotent submodule of
`M ⧸ K`. -/
theorem IsQuasiProjective.exists_nonzero_nilpotent_submodule_quotient_of_hasAnnihilatorACC
    (hM : IsQuasiProjective R M) {K N : Submodule R M} (hK_fi : K.IsFullyInvariant)
    (hKN : K < N) (hN_nil : IsNilSubmodule N) (haccQ : HasAnnihilatorACC R (M ⧸ K)) :
    ∃ L : Submodule R (M ⧸ K), L ≤ N.map K.mkQ ∧ L ≠ ⊥ ∧ IsNilpotentSubmodule L :=
  (hM.quotient hK_fi).exists_nonzero_nilpotent_submodule_of_isNilSubmodule haccQ
    (map_mkQ_ne_bot_of_lt hKN) (hM.isNilSubmodule_map_mkQ hN_nil K)

/-- **Lemma 4.3 (repaired, `nilpsubnil` — locally nilpotent form)**: If `M` is quasi-projective
and `K < N` are submodules of `M` with `K` fully invariant and `N` locally nilpotent, then
`N.map K.mkQ` contains a nonzero nilpotent submodule of `M ⧸ K`. -/
theorem IsQuasiProjective.exists_nonzero_nilpotent_submodule_quotient_of_isLocallyNilpotent
    (hM : IsQuasiProjective R M) {K N : Submodule R M} (hK_fi : K.IsFullyInvariant)
    (hKN : K < N) (hN_loc : IsLocallyNilpotentSubmodule N) :
    ∃ L : Submodule R (M ⧸ K), L ≤ N.map K.mkQ ∧ L ≠ ⊥ ∧ IsNilpotentSubmodule L := by
  have hNbar_loc : IsLocallyNilpotentSubmodule (N.map K.mkQ) :=
    hM.isLocallyNilpotentSubmodule_map_mkQ hK_fi hN_loc
  have hnot : ¬ (N ≤ K) := not_le_of_gt hKN
  rw [IsConcreteLE.not_le_iff_exists] at hnot
  obtain ⟨x, hxN, hxK⟩ := hnot
  let xbar : M ⧸ K := K.mkQ x
  have hxbar_mem : xbar ∈ N.map K.mkQ := Submodule.mem_map_of_mem hxN
  have hxbar_ne : xbar ≠ 0 := fun h0 ↦ hxK ((Submodule.Quotient.mk_eq_zero K).mp h0)
  refine ⟨Submodule.span R {xbar},
    Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hxbar_mem), ?_,
    hNbar_loc.isNilpotentSubmodule_span_singleton hxbar_mem⟩
  intro hbot
  have hmem : xbar ∈ (⊥ : Submodule R (M ⧸ K)) := hbot ▸ Submodule.subset_span rfl
  exact hxbar_ne ((Submodule.mem_bot R).mp hmem)

/-- **Lemma 4.3 (repaired, `nilpsubnil` — Baer/prime-radical form)**: If `M` is `M^(Λ)`-projective
and `K < N` are submodules of `M` with `K` fully invariant and `N ≤ primeRadical R M`, then
`N.map K.mkQ` contains a nonzero nilpotent submodule of `M ⧸ K` (in fact a nonzero square-zero
cyclic submodule). -/
theorem IsCoprodProjective.exists_nonzero_nilpotent_submodule_quotient_of_le_primeRadical
    (hM : IsCoprodProjective R M) {K N : Submodule R M} (hK_fi : K.IsFullyInvariant)
    (hKN : K < N) (hN_rad : N ≤ primeRadical R M) :
    ∃ L : Submodule R (M ⧸ K), L ≤ N.map K.mkQ ∧ L ≠ ⊥ ∧ IsNilpotentSubmodule L := by
  classical
  by_contra hno
  push Not at hno
  have hnot : ¬ (N ≤ K) := not_le_of_gt hKN
  rw [IsConcreteLE.not_le_iff_exists] at hnot
  obtain ⟨a, haN, haK⟩ := hnot
  have hstep : ∀ x : {y : M // y ∈ N ∧ y ∉ K},
      ∃ f : M →ₗ[R] M, LinearMap.range f ≤ Submodule.span R {x.1} ∧ f x.1 ∉ K := by
    intro x
    by_contra hall
    push Not at hall
    have hsq : submoduleProd (Submodule.span R {x.1}) (Submodule.span R {x.1}) ≤ K := by
      rw [submoduleProd_le_iff]
      intro f hf
      rw [Submodule.map_span, Set.image_singleton, Submodule.span_le, Set.singleton_subset_iff]
      exact hall f hf
    let L : Submodule R (M ⧸ K) := (Submodule.span R {x.1}).map K.mkQ
    have hLN : L ≤ N.map K.mkQ :=
      Submodule.map_mono (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr x.2.1))
    have hL_ne : L ≠ ⊥ := by
      intro hbot
      have hmem : K.mkQ x.1 ∈ (⊥ : Submodule R (M ⧸ K)) :=
        hbot ▸ Submodule.mem_map_of_mem (Submodule.subset_span rfl)
      exact x.2.2 ((Submodule.Quotient.mk_eq_zero K).mp hmem)
    have hL_nil : IsNilpotentSubmodule L := by
      rw [isNilpotentSubmodule_iff]
      refine ⟨2, by omega, ?_⟩
      rw [submodulePow_succ_succ, submodulePow_one, eq_bot_iff]
      rw [← hM.isQuasiProjective.map_mkQ_submoduleProd hK_fi]
      rintro _ ⟨z, hz, rfl⟩
      exact (Submodule.Quotient.mk_eq_zero K).mpr (hsq hz)
    exact hno L hLN hL_ne hL_nil
  choose nextF hnextF_range hnextF_notMem using hstep
  let seqSub : ℕ → {y : M // y ∈ N ∧ y ∉ K} :=
    Nat.rec ⟨a, haN, haK⟩ fun _ x ↦
      ⟨nextF x x.1,
        (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr x.2.1))
          (hnextF_range x (LinearMap.mem_range_self _ _)),
        hnextF_notMem x⟩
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
  obtain ⟨Q, hQprime, _, hQdisj⟩ :=
    hM.exists_isPrimeSubmodule_disjoint_of_mSeq hK_fi seq (fun k ↦ (seqSub k).2.2) hmul
  have haQ : a ∈ Q := by
    have harad : a ∈ primeRadical R M := hN_rad haN
    rw [primeRadical_def, Submodule.mem_sInf] at harad
    exact harad Q hQprime
  exact hQdisj 0 haQ

/-- **Obstruction for unamended Lemma 4.3 (`nilpsubnil`, `K ≠ ⊥`)**:
Suppose `(M, K, N)` is a counterexample to unamended Lemma 4.3 (with `M` quasi-projective, `K < N`,
`K` fully invariant, `N` nil, and `N.map K.mkQ` containing no nonzero nilpotent submodule). Then for
`S' = Module.End R (M ⧸ K)` and every nonzero `xbar ∈ N.map K.mkQ`, the nil right ideal
`J = {g : S' | range g ≤ R ∙ xbar}` is nonzero, has no nonzero square-zero right ideals
(`∀ g ∈ J, g ≠ 0 → ∃ s : S', g * s * g ≠ 0`), and satisfies `g ∉ Ring.primeRadical S'` for all
nonzero `g ∈ J` (so its image in `S' ⧸ Ring.primeRadical S'` is a nonzero nil right ideal in a
semiprime ring with no nonzero nilpotent right ideals). -/
theorem IsQuasiProjective.lemma_4_3_obstruction
    (hM : IsQuasiProjective R M) {K N : Submodule R M} (hK_fi : K.IsFullyInvariant)
    (hN_nil : IsNilSubmodule N)
    (hno : ¬ ∃ L : Submodule R (M ⧸ K), L ≤ N.map K.mkQ ∧ L ≠ ⊥ ∧ IsNilpotentSubmodule L) :
    ∀ xbar ∈ N.map K.mkQ, xbar ≠ 0 →
      ∃ J : Submodule (Module.End R (M ⧸ K))ᵐᵒᵖ (Module.End R (M ⧸ K)),
        (∀ g, g ∈ J ↔ LinearMap.range g ≤ Submodule.span R {xbar}) ∧
        J ≠ ⊥ ∧
        (∀ g ∈ J, IsNilpotent g) ∧
        (∀ g ∈ J, g ≠ 0 → ∃ s : Module.End R (M ⧸ K), g * s * g ≠ 0) ∧
        (∀ g ∈ J, g ≠ 0 → g ∉ Ring.primeRadical (Module.End R (M ⧸ K))) := by
  classical
  intro xbar hxbar hxbar_ne
  let S' := Module.End R (M ⧸ K)
  let J : Submodule S'ᵐᵒᵖ S' :=
    { carrier := {f : S' | LinearMap.range f ≤ Submodule.span R {xbar}}
      zero_mem' := by simp
      add_mem' := fun {f g} hf hg ↦ by
        rintro _ ⟨m, rfl⟩
        exact Submodule.add_mem _ (hf (LinearMap.mem_range_self f m))
          (hg (LinearMap.mem_range_self g m))
      smul_mem' := fun c {f} hf ↦ by
        rintro _ ⟨m, rfl⟩
        change (f * c.unop) m ∈ Submodule.span R {xbar}
        exact hf ⟨c.unop m, rfl⟩ }
  have hMQ : IsQuasiProjective R (M ⧸ K) := hM.quotient hK_fi
  have hNbar_nil : IsNilSubmodule (N.map K.mkQ) := hM.isNilSubmodule_map_mkQ hN_nil K
  have hJ_ne : J ≠ ⊥ := by
    intro hJ
    refine hno ⟨Submodule.span R {xbar},
      Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hxbar), ?_, ?_⟩
    · intro hbot
      have hmem : xbar ∈ (⊥ : Submodule R (M ⧸ K)) := hbot ▸ Submodule.subset_span rfl
      exact hxbar_ne ((Submodule.mem_bot R).mp hmem)
    · rw [isNilpotentSubmodule_iff]
      refine ⟨2, by omega, ?_⟩
      rw [submodulePow_succ_succ, submodulePow_one, eq_bot_iff, submoduleProd_le_iff]
      intro f hf
      have hfJ : f ∈ J := hf
      rw [hJ] at hfJ
      have hf0 : f = 0 := (Submodule.mem_bot S'ᵐᵒᵖ).mp hfJ
      rw [hf0]
      simp
  have hJ_nil : ∀ g ∈ J, IsNilpotent g := fun g hg ↦
    (isNilSubmodule_iff (N.map K.mkQ)).mp hNbar_nil xbar hxbar g hg
  have hstep : ∀ g ∈ J, g ≠ 0 → ∃ s : S', g * s * g ≠ 0 := by
    intro g hg hg0
    by_contra hgsg
    push Not at hgsg
    refine hno ⟨LinearMap.range g,
      hg.trans (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hxbar)), ?_, ?_⟩
    · intro hbot
      apply hg0
      apply LinearMap.ext
      intro x
      have hmem : g x ∈ (⊥ : Submodule R (M ⧸ K)) := hbot ▸ LinearMap.mem_range_self g x
      exact (Submodule.mem_bot R).mp hmem
    · rw [isNilpotentSubmodule_iff]
      refine ⟨2, by omega, ?_⟩
      rw [submodulePow_succ_succ, submodulePow_one, eq_bot_iff, submoduleProd_le_iff]
      intro h hh
      obtain ⟨t, ht⟩ := (isQuasiProjective_iff.mp hMQ).exists_lift_of_range_le g h hh
      rintro _ ⟨_, ⟨m, rfl⟩, rfl⟩
      rw [Submodule.mem_bot, ← ht, LinearMap.comp_apply]
      have h0 : (g * t * g) m = 0 := by rw [hgsg t]; rfl
      simpa [mul_apply_eq_comp] using h0
  refine ⟨J, fun _ ↦ Iff.rfl, hJ_ne, hJ_nil, hstep, fun g hgJ hg0 hrad ↦ ?_⟩
  have hstr : IsStronglyNilpotent g := Ring.mem_primeRadical_iff_isStronglyNilpotent.mp hrad
  let seq : ℕ → {f : S' // f ∈ J ∧ f ≠ 0} :=
    Nat.rec ⟨g, hgJ, hg0⟩ fun _ cur ↦
      let s := Classical.choose (hstep cur.1 cur.2.1 cur.2.2)
      ⟨cur.1 * s * cur.1,
        by
          have hmul : cur.1 * s * cur.1 = MulOpposite.op (s * cur.1) • cur.1 := by
            rw [MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, mul_assoc]
          rw [hmul]
          exact J.smul_mem _ cur.2.1,
        Classical.choose_spec (hstep cur.1 cur.2.1 cur.2.2)⟩
  have hmseq : Ring.IsMSequence (fun n ↦ (seq n).1) := fun n ↦
    ⟨Classical.choose (hstep (seq n).1 (seq n).2.1 (seq n).2.2), rfl⟩
  obtain ⟨n, hn⟩ := hstr (fun n ↦ (seq n).1) rfl hmseq
  exact (seq n).2.2 hn

private def quotientEndRingHom' {K : Submodule R M} (hK : K.IsFullyInvariant) :
    Module.End R M →+* Module.End R (M ⧸ K) where
  toFun f := K.mapQ K f (hK f)
  map_one' := by ext m; rfl
  map_zero' := by ext m; rfl
  map_add' _ _ := by ext m; rfl
  map_mul' _ _ := by ext m; rfl

private lemma quotientEndRingHom'_surjective (hM : IsQuasiProjective R M)
    {K : Submodule R M} (hK : K.IsFullyInvariant) :
    Function.Surjective (quotientEndRingHom' hK) := by
  intro fBar
  have hr : LinearMap.range fBar ≤ (⊤ : Submodule R M).map K.mkQ := by
    rw [Submodule.map_top, LinearMap.range_eq_top.mpr K.mkQ_surjective]
    exact le_top
  obtain ⟨f, _, hf⟩ := hM.exists_lift_quotient_end K ⊤ fBar hr
  refine ⟨f, ?_⟩
  ext m
  exact LinearMap.congr_fun hf m

private lemma mul_pow_comm_left {S : Type*} [Monoid S] (f s : S) :
    ∀ m : ℕ, f * (s * f) ^ m = (f * s) ^ m * f
  | 0 => by simp
  | m + 1 => by
      rw [pow_succ, ← mul_assoc, mul_pow_comm_left f s m]
      simp only [mul_assoc, pow_succ]

private lemma HasRightAnnihilatorACC.false_of_nil_mSeq {S : Type w} [Ring S]
    (hacc : HasRightAnnihilatorACC S) (seq : ℕ → S) (s : ℕ → S)
    (hmseq : ∀ n, seq (n + 1) = seq n * s n * seq n)
    (hseq_ne : ∀ n, seq n ≠ 0)
    (hfs_nil : ∀ n, IsNilpotent (seq n * s n)) : False := by
  classical
  let A : ℕ → {I : Submodule Sᵐᵒᵖ S // IsRightAnnihilatorIdeal S I} :=
    fun n ↦ ⟨Ring.rightAnnihilator ({seq n} : Set S),
      isRightAnnihilatorIdeal_iff.mpr ⟨{seq n}, rfl⟩⟩
  have hlt : ∀ n : ℕ, A n < A (n + 1) := by
    intro n
    let f : S := seq n
    let sn : S := s n
    have hnext_eq : seq (n + 1) = f * sn * f := hmseq n
    have hle : A n ≤ A (n + 1) := by
      change Ring.rightAnnihilator ({f} : Set S) ≤ Ring.rightAnnihilator ({seq (n + 1)} : Set S)
      intro y hy
      rw [Ring.mem_rightAnnihilator] at hy ⊢
      intro z hz
      rcases Set.mem_singleton_iff.mp hz with rfl
      rw [hnext_eq, mul_assoc, mul_assoc, hy f rfl, mul_zero, mul_zero]
    obtain ⟨r, hr⟩ := hfs_nil n
    have hex : ∃ k : ℕ, (f * sn) ^ k * f = 0 := ⟨r, by rw [hr, zero_mul]⟩
    let k : ℕ := Nat.find hex
    have hk_zero : (f * sn) ^ k * f = 0 := Nat.find_spec hex
    have hk_ne_0 : k ≠ 0 := fun h0 ↦
      hseq_ne n (by rwa [h0, pow_zero, one_mul] at hk_zero)
    have hk_ne_1 : k ≠ 1 := fun h1 ↦
      hseq_ne (n + 1) (by rw [hnext_eq]; simpa [h1] using hk_zero)
    let m : ℕ := k - 1
    let a : S := (sn * f) ^ m
    have ha_not : a ∉ Ring.rightAnnihilator ({f} : Set S) := by
      intro ha
      have hfa : f * a = 0 := (Ring.mem_rightAnnihilator.mp ha) f rfl
      rw [show f * a = (f * sn) ^ m * f from mul_pow_comm_left f sn m] at hfa
      exact Nat.find_min hex (by omega : m < k) hfa
    have ha_in : a ∈ Ring.rightAnnihilator ({seq (n + 1)} : Set S) := by
      rw [Ring.mem_rightAnnihilator]
      intro z hz
      rcases Set.mem_singleton_iff.mp hz with rfl
      rw [hnext_eq, mul_assoc, mul_assoc, mul_pow_comm_left f sn m, ← mul_assoc, ← mul_assoc]
      have hpow : f * sn * (f * sn) ^ m * f = (f * sn) ^ (m + 1) * f := by
        rw [pow_succ', mul_assoc]
      rw [hpow, show m + 1 = k by omega]
      exact hk_zero
    refine lt_of_le_of_ne hle fun heq ↦ ha_not ?_
    have hval :
        Ring.rightAnnihilator ({f} : Set S) = Ring.rightAnnihilator ({seq (n + 1)} : Set S) :=
      congrArg Subtype.val heq
    exact hval ▸ ha_in
  have hwf : WellFounded
      (· > · : {I : Submodule Sᵐᵒᵖ S // IsRightAnnihilatorIdeal S I} → _ → Prop) :=
    (hasRightAnnihilatorACC_iff S).mp hacc
  obtain ⟨_, ⟨n, rfl⟩, hmax⟩ := hwf.has_min (Set.range A) ⟨A 0, 0, rfl⟩
  exact hmax (A (n + 1)) ⟨n + 1, rfl⟩ (hlt n)

private lemma IsQuasiProjective.false_of_lemma_4_3_obstruction
    (hM : IsQuasiProjective R M) (hacc : HasAnnihilatorACC R M)
    {K N : Submodule R M} (hK_fi : K.IsFullyInvariant)
    {x : M} (hxN : x ∈ N) (hxK : x ∉ K) (hN_nil : IsNilSubmodule N)
    (hno : ¬ ∃ L : Submodule R (M ⧸ K), L ≤ N.map K.mkQ ∧ L ≠ ⊥ ∧ IsNilpotentSubmodule L) :
    False := by
  classical
  let xbar : M ⧸ K := K.mkQ x
  have hxbar : xbar ∈ N.map K.mkQ := Submodule.mem_map_of_mem hxN
  have hxbar_ne : xbar ≠ 0 := fun h0 ↦ hxK ((Submodule.Quotient.mk_eq_zero K).mp h0)
  obtain ⟨J, hJ_mem, hJ_ne, _, hstep, _⟩ :=
    hM.lemma_4_3_obstruction hK_fi hN_nil hno xbar hxbar hxbar_ne
  let S := Module.End R M
  let S' := Module.End R (M ⧸ K)
  let ρ : S →+* S' := quotientEndRingHom' hK_fi
  have hg₀_ex : ∃ g : S', g ∈ J ∧ g ≠ 0 := by
    by_contra h
    push Not at h
    apply hJ_ne
    rw [eq_bot_iff]
    intro g hg
    exact (Submodule.mem_bot S'ᵐᵒᵖ).mpr (h g hg)
  obtain ⟨g₀, hg₀J, hg₀0⟩ := hg₀_ex
  let N₀ : Submodule R M := Submodule.span R {x}
  let p : N₀ →ₗ[R] M ⧸ K := K.mkQ.comp N₀.subtype
  have hr₀ : LinearMap.range (g₀.comp K.mkQ) ≤ LinearMap.range p := by
    rintro _ ⟨m, rfl⟩
    have hmem : g₀ (K.mkQ m) ∈ Submodule.span R {xbar} :=
      (hJ_mem g₀).mp hg₀J (LinearMap.mem_range_self g₀ (K.mkQ m))
    rcases Submodule.mem_span_singleton.mp hmem with ⟨r, hr⟩
    refine ⟨⟨r • x, Submodule.smul_mem N₀ r (Submodule.subset_span rfl)⟩, ?_⟩
    change K.mkQ (r • x) = g₀ (K.mkQ m)
    rw [map_smul]
    exact hr
  obtain ⟨f₀', hf₀'⟩ :=
    ((isQuasiProjective_iff.mp hM).of_submodule N₀).exists_lift_of_range_le p (g₀.comp K.mkQ) hr₀
  let f₀ : S := N₀.subtype.comp f₀'
  have hf₀_range : LinearMap.range f₀ ≤ N₀ := fun _ ⟨m, hm⟩ ↦ hm ▸ (f₀' m).2
  have hρ0 : ρ f₀ = g₀ := by ext m; exact LinearMap.congr_fun hf₀' m
  let StepState := {f : S // ρ f ∈ J ∧ ρ f ≠ 0 ∧ LinearMap.range f ≤ N₀}
  have hnext : ∀ cur : StepState,
      ∃ s : S, ρ (cur.1 * s * cur.1) ∈ J ∧ ρ (cur.1 * s * cur.1) ≠ 0 ∧
        LinearMap.range (cur.1 * s * cur.1) ≤ N₀ := by
    intro cur
    obtain ⟨s', hs'⟩ := hstep (ρ cur.1) cur.2.1 cur.2.2.1
    obtain ⟨s, hs⟩ := quotientEndRingHom'_surjective hM hK_fi s'
    refine ⟨s, ?_, by rw [map_mul, map_mul, hs]; exact hs',
      fun _ ⟨m, hm⟩ ↦ hm ▸ cur.2.2.2 ⟨s (cur.1 m), rfl⟩⟩
    have hmul : ρ (cur.1 * s * cur.1) = MulOpposite.op (s' * ρ cur.1) • ρ cur.1 := by
      rw [map_mul, map_mul, hs, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, mul_assoc]
    exact hmul ▸ J.smul_mem _ cur.2.1
  let seq : ℕ → StepState :=
    Nat.rec ⟨f₀, hρ0.symm ▸ hg₀J, hρ0.symm ▸ hg₀0, hf₀_range⟩ fun _ cur ↦
      let s := Classical.choose (hnext cur)
      ⟨cur.1 * s * cur.1, Classical.choose_spec (hnext cur)⟩
  let s : ℕ → S := fun n ↦ Classical.choose (hnext (seq n))
  have hfs_nil : ∀ n, IsNilpotent ((seq n).1 * s n) := fun n ↦
    (isNilSubmodule_iff N).mp hN_nil x hxN _ (fun _ ⟨m, hm⟩ ↦ hm ▸ (seq n).2.2.2 ⟨s n m, rfl⟩)
  exact HasRightAnnihilatorACC.false_of_nil_mSeq hacc.hasRightAnnihilatorACC_end
    (fun n ↦ (seq n).1) s (fun _ ↦ rfl) (fun n h0 ↦ (seq n).2.2.1 (by rw [h0, map_zero]))
    hfs_nil

/-- **Lemma 4.3 (`nilpsubnil`, unamended)**: If `M` is quasi-projective and satisfies ACC on
annihilators, and `K < N` are submodules of `M` with `K` fully invariant and `N` a nil-submodule,
then `N.map K.mkQ` contains a nonzero nilpotent submodule of `M ⧸ K`. -/
theorem IsQuasiProjective.exists_nonzero_nilpotent_submodule_quotient
    (hM : IsQuasiProjective R M) (hacc : HasAnnihilatorACC R M)
    {K N : Submodule R M} (hK_fi : K.IsFullyInvariant) (hKN : K < N)
    (hN_nil : IsNilSubmodule N) :
    ∃ L : Submodule R (M ⧸ K), L ≤ N.map K.mkQ ∧ L ≠ ⊥ ∧ IsNilpotentSubmodule L := by
  classical
  by_contra hno
  have hnot : ¬ (N ≤ K) := not_le_of_gt hKN
  rw [IsConcreteLE.not_le_iff_exists] at hnot
  obtain ⟨x, hxN, hxK⟩ := hnot
  exact hM.false_of_lemma_4_3_obstruction hacc hK_fi hxN hxK hN_nil hno

/-- **Lemma 4.3 (`nilpsubnil`, paper statement)**: If `M` is `M^(Λ)`-projective for every index set
`Λ`, `K < N` are fully invariant submodules of `M` with `N` a nil-submodule, and `M` satisfies ACC
on annihilators, then `N.map K.mkQ` contains a nonzero nilpotent submodule of `M ⧸ K`. -/
theorem IsCoprodProjective.exists_nonzero_nilpotent_submodule_quotient
    (hM : IsCoprodProjective R M) (hacc : HasAnnihilatorACC R M)
    {K N : Submodule R M} (hK_fi : K.IsFullyInvariant) (_hN_fi : N.IsFullyInvariant)
    (hKN : K < N) (hN_nil : IsNilSubmodule N) :
    ∃ L : Submodule R (M ⧸ K), L ≤ N.map K.mkQ ∧ L ≠ ⊥ ∧ IsNilpotentSubmodule L :=
  hM.isQuasiProjective.exists_nonzero_nilpotent_submodule_quotient hacc hK_fi hKN hN_nil

/-- **Corollary of Lemma 4.3**: If `M` is `M^(Λ)`-projective and satisfies ACC on annihilators,
then every nil-submodule `N ≤ M` is contained in `primeRadical R M`. -/
theorem IsCoprodProjective.isNilSubmodule_le_primeRadical
    (hM : IsCoprodProjective R M) (hacc : HasAnnihilatorACC R M)
    {N : Submodule R M} (hN_nil : IsNilSubmodule N) :
    N ≤ primeRadical R M := by
  classical
  by_contra hnot
  rw [IsConcreteLE.not_le_iff_exists] at hnot
  obtain ⟨x, hxN, hxP⟩ := hnot
  let P : Submodule R M := primeRadical R M
  have hno : ¬ ∃ L : Submodule R (M ⧸ P),
      L ≤ N.map P.mkQ ∧ L ≠ ⊥ ∧ IsNilpotentSubmodule L := by
    rintro ⟨L, _, hL_ne, hL_nil⟩
    have hex : ∃ l : ℕ, 0 < l ∧ submodulePow L l = ⊥ := (isNilpotentSubmodule_iff L).mp hL_nil
    let l : ℕ := Nat.find hex
    have hl_spec : 0 < l ∧ submodulePow L l = ⊥ := Nat.find_spec hex
    have hl_ne_one : l ≠ 1 := fun h1 ↦ hL_ne (by simpa [h1] using hl_spec.2)
    have hl_ge_two : 2 ≤ l := by omega
    let m : ℕ := l - 1
    have hm_pos : 0 < m := by omega
    let Bbar : Submodule R (M ⧸ P) := submodulePow L m
    have hBbar_ne : Bbar ≠ ⊥ := fun hbot ↦
      Nat.find_min hex (by omega : m < l) ⟨hm_pos, hbot⟩
    have hBbar_sq : submoduleProd Bbar Bbar = ⊥ := by
      have hMQ : IsCoprodProjective R (M ⧸ P) := hM.quotient isFullyInvariant_primeRadical
      change submoduleProd (submodulePow L m) (submodulePow L m) = ⊥
      rw [← hMQ.submodulePow_add L hm_pos hm_pos]
      exact le_bot_iff.mp ((hMQ.submodulePow_anti L hl_spec.1 (by omega : l ≤ m + m)).trans
        hl_spec.2.le)
    let B : Submodule R M := Bbar.comap P.mkQ
    have hB_map : B.map P.mkQ = Bbar := Submodule.map_comap_eq_self (by
      rw [LinearMap.range_eq_top.mpr P.mkQ_surjective]
      exact le_top)
    have hPB_ne : ¬ B ≤ P := by
      intro hBP
      apply hBbar_ne
      rw [← hB_map, eq_bot_iff]
      rintro _ ⟨b, hbB, rfl⟩
      exact (Submodule.Quotient.mk_eq_zero P).mpr (hBP hbB)
    have hBB_le_P : submoduleProd B B ≤ P := by
      have hmap : (submoduleProd B B).map P.mkQ = ⊥ := by
        rw [hM.isQuasiProjective.epiproduct isFullyInvariant_primeRadical B, hB_map, hBbar_sq]
      intro z hz
      have hmem : P.mkQ z ∈ (⊥ : Submodule R (M ⧸ P)) := hmap ▸ Submodule.mem_map_of_mem hz
      exact (Submodule.Quotient.mk_eq_zero P).mp hmem
    let T : Submodule R M := ⨆ f : Module.End R M, B.map f
    have hT_fi : T.IsFullyInvariant := by
      intro g z hz
      rw [Submodule.mem_comap]
      change g z ∈ T
      have hgz : g z ∈ T.map g := Submodule.mem_map_of_mem hz
      have hmap : T.map g ≤ T := by
        rw [Submodule.map_iSup]
        refine iSup_le fun f ↦ ?_
        rw [← Submodule.map_comp]
        exact le_iSup (fun h : Module.End R M ↦ B.map h) (g.comp f)
      exact hmap hgz
    have hTT_le_P : submoduleProd T T ≤ P := by
      rw [submoduleProd_iSup_left]
      refine iSup_le fun f ↦ ?_
      rw [hM.submoduleProd_iSup_right]
      refine iSup_le fun g ↦ ?_
      have h1 : submoduleProd (B.map f) (B.map g) ≤ (submoduleProd B B).map g :=
        (submoduleProd_map_left_le B (B.map g) f).trans
          (hM.isQuasiProjective.map_submoduleProd B B g).symm.le
      refine h1.trans ((Submodule.map_mono hBB_le_P).trans ?_)
      intro z hz
      rcases Submodule.mem_map.mp hz with ⟨w, hwP, rfl⟩
      exact isFullyInvariant_primeRadical g hwP
    have hT_le_P : T ≤ P :=
      ((isSemiprimeSubmodule_iff P).mp isSemiprimeSubmodule_primeRadical).2 hT_fi hTT_le_P
    have hBT : B ≤ T := by
      calc B = B.map LinearMap.id := (Submodule.map_id B).symm
        _ ≤ T := le_iSup (fun f : Module.End R M ↦ B.map f) LinearMap.id
    exact hPB_ne (hBT.trans hT_le_P)
  exact hM.isQuasiProjective.false_of_lemma_4_3_obstruction hacc isFullyInvariant_primeRadical
    hxN hxP hN_nil hno

end Lemma43

/-! ### Lemma 4.12 (Repaired): Nonvanishing Relative Right Annihilator -/

section Lemma412

variable {R : Type u} {M : Type v} [Ring R] [AddCommGroup M] [Module R M]

private lemma relRightAnn_anti (N : Submodule R M) {K₁ K₂ : Submodule R M} (h : K₁ ≤ K₂) :
    relRightAnn N K₂ ≤ relRightAnn N K₁ := by
  rw [relRightAnn_def, relRightAnn_def]
  exact inf_le_inf_right N (rightAnnSubmodule_anti h)

private lemma iSup_span_singleton_eq_self (N : Submodule R M) :
    (⨆ n : N, Submodule.span R ({n.1} : Set M)) = N := by
  apply le_antisymm
  · exact iSup_le fun n ↦ Submodule.span_le.mpr (Set.singleton_subset_iff.mpr n.2)
  · intro x hx
    exact le_iSup (fun n : N ↦ Submodule.span R ({n.1} : Set M)) ⟨x, hx⟩
      (Submodule.subset_span rfl)

private lemma IsCoprodProjective.exists_fg_ne_bot_relRightAnn_le_self
    (hM : IsCoprodProjective R M) (hacc : HasAnnihilatorACC R M)
    {N : Submodule R M} (hN_ne : N ≠ ⊥) :
    ∃ K : Submodule R M, K ≤ N ∧ K.FG ∧ K ≠ ⊥ ∧ relRightAnn N K ≤ relRightAnn N N := by
  classical
  have hx_ex : ∃ x ∈ N, x ≠ 0 := by
    by_contra h
    push Not at h
    apply hN_ne
    rw [eq_bot_iff]
    intro x hx
    exact (Submodule.mem_bot R).mpr (h x hx)
  obtain ⟨x₀, hx₀N, hx₀_ne⟩ := hx_ex
  let Γ : Set {A : Submodule R M // ∃ K : Submodule R M, K ≤ N ∧ A = relRightAnn N K} :=
    {A | ∃ K : Submodule R M, K ≤ N ∧ K.FG ∧ K ≠ ⊥ ∧ A.1 = relRightAnn N K}
  have hΓ_ne : Γ.Nonempty := by
    let K₀ : Submodule R M := Submodule.span R {x₀}
    have hK₀N : K₀ ≤ N := Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hx₀N)
    have hK₀_fg : K₀.FG := Submodule.fg_span_singleton x₀
    have hK₀_ne : K₀ ≠ ⊥ := fun hbot ↦
      hx₀_ne ((Submodule.mem_bot R).mp (hbot ▸ Submodule.subset_span rfl))
    exact ⟨⟨relRightAnn N K₀, K₀, hK₀N, rfl⟩, K₀, hK₀N, hK₀_fg, hK₀_ne, rfl⟩
  have hwf : WellFounded (· < · :
      {A : Submodule R M // ∃ K : Submodule R M, K ≤ N ∧ A = relRightAnn N K} → _ → Prop) :=
    hM.wellFoundedLT_relRightAnn hacc N
  obtain ⟨A, ⟨K, hKN, hK_fg, hK_ne, hA⟩, hmin⟩ := hwf.has_min Γ hΓ_ne
  refine ⟨K, hKN, hK_fg, hK_ne, ?_⟩
  rw [relRightAnn_def N N]
  refine le_inf ?_ (by rw [relRightAnn_def]; exact inf_le_right)
  conv_rhs => rw [← iSup_span_singleton_eq_self N, ← hM.iInf_rightAnnSubmodule]
  refine le_iInf fun n ↦ ?_
  let K' : Submodule R M := K ⊔ Submodule.span R {n.1}
  have hK'N : K' ≤ N :=
    sup_le hKN (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr n.2))
  have hK'_fg : K'.FG := hK_fg.sup (Submodule.fg_span_singleton n.1)
  have hK'_ne : K' ≠ ⊥ := fun hbot ↦ hK_ne (le_bot_iff.mp (le_sup_left.trans hbot.le))
  let B : {A : Submodule R M // ∃ L : Submodule R M, L ≤ N ∧ A = relRightAnn N L} :=
    ⟨relRightAnn N K', K', hK'N, rfl⟩
  have hBΓ : B ∈ Γ := ⟨K', hK'N, hK'_fg, hK'_ne, rfl⟩
  have hBA : B ≤ A := by
    change relRightAnn N K' ≤ A.1
    rw [hA]
    exact relRightAnn_anti N le_sup_left
  have hB_eq_A : B = A := by
    by_contra hne
    exact hmin B hBΓ (lt_of_le_of_ne hBA hne)
  have hEq : relRightAnn N K = relRightAnn N K' := by
    rw [← hA]
    exact (congrArg Subtype.val hB_eq_A).symm
  rw [hEq]
  exact (relRightAnn_anti N le_sup_right).trans
    (by rw [relRightAnn_def]; exact inf_le_left)

private lemma IsCoprodProjective.exists_pow_ne_bot_le_relRightAnn_of_isNilpotent
    (hM : IsCoprodProjective R M) {K N : Submodule R M} (hKN : K ≤ N) (hK_ne : K ≠ ⊥)
    (hK_nil : IsNilpotentSubmodule K) :
    ∃ B : Submodule R M, B ≠ ⊥ ∧ B ≤ relRightAnn N K := by
  classical
  have hex : ∃ l : ℕ, 0 < l ∧ submodulePow K l = ⊥ :=
    (isNilpotentSubmodule_iff K).mp hK_nil
  let l : ℕ := Nat.find hex
  have hl_spec : 0 < l ∧ submodulePow K l = ⊥ := Nat.find_spec hex
  have hl_ne_one : l ≠ 1 := by
    intro h1
    rw [h1, submodulePow_one] at hl_spec
    exact hK_ne hl_spec.2
  have hl_ge_two : 2 ≤ l := by omega
  obtain ⟨m, hm⟩ : ∃ m : ℕ, l = m + 1 := ⟨l - 1, by omega⟩
  have hm_pos : 0 < m := by omega
  have hKm_ne : submodulePow K m ≠ ⊥ := by
    intro hbot
    exact Nat.find_min hex (by omega : m < l) ⟨hm_pos, hbot⟩
  refine ⟨submodulePow K m, hKm_ne, ?_⟩
  rw [relRightAnn_def]
  refine le_inf ?_ ((submodulePow_le_self K hm_pos).trans hKN)
  rw [hM.le_rightAnnSubmodule_iff]
  have hprod : submoduleProd K (submodulePow K m) = submodulePow K l := by
    have hadd : 1 + m = l := by omega
    rw [← hadd, hM.submodulePow_add K Nat.one_pos hm_pos, submodulePow_one]
  rw [hprod]
  exact hl_spec.2

/-- **Lemma 4.12 (repaired, `rannncero`)**: If `M` is `M^(Λ)`-projective and satisfies ACC on
annihilators, and `N ≤ M` is a nonzero locally nilpotent submodule, then `relRightAnn N N ≠ ⊥`. -/
theorem IsCoprodProjective.relRightAnn_self_ne_bot_of_isLocallyNilpotent
    (hM : IsCoprodProjective R M) (hacc : HasAnnihilatorACC R M)
    {N : Submodule R M} (hN_ne : N ≠ ⊥) (hN_loc : IsLocallyNilpotentSubmodule N) :
    relRightAnn N N ≠ ⊥ := by
  obtain ⟨K, hKN, hK_fg, hK_ne, hK_le_N⟩ :=
    hM.exists_fg_ne_bot_relRightAnn_le_self hacc hN_ne
  have hK_nil : IsNilpotentSubmodule K :=
    hM.isNilpotentSubmodule_of_fg_of_isLocallyNilpotent hK_fg (hN_loc.mono hKN)
  obtain ⟨B, hB_ne, hB_le⟩ :=
    hM.exists_pow_ne_bot_le_relRightAnn_of_isNilpotent hKN hK_ne hK_nil
  intro hbot
  exact hB_ne (le_bot_iff.mp ((hB_le.trans hK_le_N).trans hbot.le))

/-- **Obstruction for unamended Lemma 4.12 (`rannncero`, `N ≠ ⊥`)**:
Suppose `(R, M, N)` is a counterexample to unamended Lemma 4.12 with `N ≠ ⊥` (`M` is
`M^(Λ)`-projective with ACC on annihilators, `N ≤ M` is nonzero, and `relRightAnn N N = ⊥`).
Then `N` cannot be locally nilpotent, and there exists a nonzero finitely generated non-nilpotent
submodule `K ≤ N` with `relRightAnn N K = ⊥`. -/
theorem IsCoprodProjective.lemma_4_12_obstruction
    (hM : IsCoprodProjective R M) (hacc : HasAnnihilatorACC R M)
    {N : Submodule R M} (hN_ne : N ≠ ⊥) (hbot : relRightAnn N N = ⊥) :
    ¬ IsLocallyNilpotentSubmodule N ∧
      ∃ K : Submodule R M, K ≤ N ∧ K.FG ∧ K ≠ ⊥ ∧ ¬ IsNilpotentSubmodule K ∧
        relRightAnn N K = ⊥ := by
  refine ⟨fun hloc ↦ hM.relRightAnn_self_ne_bot_of_isLocallyNilpotent hacc hN_ne hloc hbot, ?_⟩
  obtain ⟨K, hKN, hK_fg, hK_ne, hK_le_N⟩ :=
    hM.exists_fg_ne_bot_relRightAnn_le_self hacc hN_ne
  have hK_ann : relRightAnn N K = ⊥ := le_bot_iff.mp (hK_le_N.trans hbot.le)
  refine ⟨K, hKN, hK_fg, hK_ne, fun hK_nil ↦ ?_, hK_ann⟩
  obtain ⟨B, hB_ne, hB_le⟩ :=
    hM.exists_pow_ne_bot_le_relRightAnn_of_isNilpotent hKN hK_ne hK_nil
  exact hB_ne (le_bot_iff.mp (hB_le.trans hK_ann.le))

/-- In any ring `S` satisfying ACC on right annihilators, every nil right ideal
`J : Submodule Sᵐᵒᵖ S` is contained in `Ring.primeRadical S`. -/
theorem HasRightAnnihilatorACC.le_primeRadical_of_nil_rightIdeal {S : Type w} [Ring S]
    (hacc : HasRightAnnihilatorACC S) {J : Submodule Sᵐᵒᵖ S}
    (hJ_nil : ∀ x ∈ J, IsNilpotent x) :
    ∀ x ∈ J, x ∈ Ring.primeRadical S := by
  classical
  intro x₀ hx₀J
  by_contra hx₀P
  have hnot : ¬ IsStronglyNilpotent x₀ :=
    fun h ↦ hx₀P (Ring.mem_primeRadical_iff_isStronglyNilpotent.mpr h)
  rw [isStronglyNilpotent_iff] at hnot
  push Not at hnot
  obtain ⟨seq, hseq0, hmseq, hseq_ne⟩ := hnot
  let s : ℕ → S := fun n ↦ Classical.choose (hmseq n)
  have hseq_step : ∀ n, seq (n + 1) = seq n * s n * seq n :=
    fun n ↦ Classical.choose_spec (hmseq n)
  have hseqJ : ∀ n : ℕ, seq n ∈ J := fun n ↦ by
    induction n with
    | zero => exact hseq0 ▸ hx₀J
    | succ n ih =>
        have hmul : seq (n + 1) = MulOpposite.op (s n * seq n) • seq n := by
          rw [hseq_step n, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, mul_assoc]
        exact hmul ▸ J.smul_mem _ ih
  have hfs_nil : ∀ n, IsNilpotent (seq n * s n) := fun n ↦ by
    have hmul : seq n * s n = MulOpposite.op (s n) • seq n := by
      rw [MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
    exact hJ_nil _ (hmul ▸ J.smul_mem _ (hseqJ n))
  exact HasRightAnnihilatorACC.false_of_nil_mSeq hacc seq s hseq_step hseq_ne hfs_nil

/-- Any projective `R`-module satisfying ACC on annihilators is finitely generated. -/
theorem HasAnnihilatorACC.top_fg_of_projective
    (hacc : HasAnnihilatorACC R M) [Module.Projective R M] :
    (⊤ : Submodule R M).FG := by
  classical
  obtain ⟨s, hs⟩ := Module.projective_def'.mp ‹Module.Projective R M›
  let f : M → Module.End R M := fun x ↦
    { toFun := fun m ↦ (s m x) • x
      map_add' := fun m₁ m₂ ↦ by simp [map_add, add_smul]
      map_smul' := fun r m ↦ by simp [map_smul, smul_smul] }
  let A : Finset M → Submodule R M :=
    fun F ↦ ⨅ x ∈ ({x : M | x ∉ F} : Set M), LinearMap.ker (f x)
  have hA_ann : ∀ F : Finset M, IsAnnihilatorSubmodule (A F) := by
    intro F
    rw [isAnnihilatorSubmodule_iff]
    refine ⟨f '' {x : M | x ∉ F}, ?_⟩
    simp only [A, iInf_image]
  let T : Set {B : Submodule R M // IsAnnihilatorSubmodule B} :=
    {B | ∃ F : Finset M, B.1 = A F}
  have hwf : WellFounded
      (· > · : {B : Submodule R M // IsAnnihilatorSubmodule B} → _ → Prop) :=
    hasAnnihilatorACC_iff.mp hacc
  obtain ⟨B, ⟨F₀, hB⟩, hmax⟩ := hwf.has_min T ⟨⟨A ∅, hA_ann ∅⟩, ∅, rfl⟩
  refine ⟨F₀, eq_top_iff.mpr fun m _ ↦ ?_⟩
  let F₁ : Finset M := F₀ ∪ (s m).support
  have hBA : B ≤ ⟨A F₁, hA_ann F₁⟩ := by
    change B.1 ≤ A F₁
    rw [hB]
    exact le_iInf fun x ↦ le_iInf fun hx ↦ iInf₂_le x (fun hx0 ↦ hx (Finset.mem_union_left _ hx0))
  have hB_eq : B = ⟨A F₁, hA_ann F₁⟩ := by
    by_contra hne
    exact hmax ⟨A F₁, hA_ann F₁⟩ ⟨F₁, rfl⟩ (lt_of_le_of_ne hBA hne)
  have hm_F₀ : m ∈ A F₀ := by
    rw [← hB, congrArg Subtype.val hB_eq]
    simp only [A, Submodule.mem_iInf, LinearMap.mem_ker]
    intro x hx
    change (s m x) • x = 0
    have hnot : x ∉ (s m).support := fun hmem ↦ hx (Finset.mem_union_right _ hmem)
    rw [Finsupp.notMem_support_iff.mp hnot, zero_smul]
  have hlin : (s m).sum (fun x r ↦ r • x) = m := by
    simpa [Finsupp.linearCombination_apply] using LinearMap.congr_fun hs m
  rw [← hlin, Finsupp.sum]
  refine Submodule.sum_mem _ fun x _ ↦ ?_
  by_cases hx0 : x ∈ F₀
  · exact Submodule.smul_mem _ _ (Submodule.subset_span hx0)
  · have hzero : (s m x) • x = 0 := by
      have hm := hm_F₀
      simp only [A, Submodule.mem_iInf, LinearMap.mem_ker] at hm
      exact hm x hx0
    rw [hzero]
    exact Submodule.zero_mem _

private lemma IsQuasiProjective.mem_primeRadical_of_range_le_fg
    (hM : IsQuasiProjective R M) (hacc : HasAnnihilatorACC R M)
    {N : Submodule R M} (hN_nil : IsNilSubmodule N) :
    ∀ F : Finset M, (↑F : Set M) ⊆ (N : Set M) →
      ∀ f : Module.End R M, LinearMap.range f ≤ Submodule.span R (F : Set M) →
        f ∈ Ring.primeRadical (Module.End R M) := by
  classical
  intro F
  induction F using Finset.induction_on with
  | empty =>
      intro _ f hf
      have hf0 : f = 0 := by
        ext m
        have hmem : f m ∈ (⊥ : Submodule R M) := by
          simpa using hf (LinearMap.mem_range_self f m)
        exact (Submodule.mem_bot R).mp hmem
      rw [hf0]
      exact Ideal.zero_mem _
  | insert x F _ ih =>
      intro hF f hf
      have hxN : x ∈ N := hF (Finset.mem_coe.mpr (Finset.mem_insert_self x F))
      have hFN : (↑F : Set M) ⊆ (N : Set M) := fun y hy ↦
        hF (Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_coe.mp hy)))
      let A : Submodule R M := Submodule.span R {x}
      let B : Submodule R M := Submodule.span R (F : Set M)
      let p : A × B →ₗ[R] M := A.subtype.coprod B.subtype
      have hr : LinearMap.range f ≤ LinearMap.range p := by
        rw [LinearMap.range_coprod, Submodule.range_subtype, Submodule.range_subtype]
        simpa [A, B, Finset.coe_insert, Submodule.span_insert] using hf
      have hAB : IsRelProjective R M (A × B) :=
        ((isQuasiProjective_iff.mp hM).of_submodule A).prod
          ((isQuasiProjective_iff.mp hM).of_submodule B)
      obtain ⟨g, hg⟩ := hAB.exists_lift_of_range_le p f hr
      let f₁ : Module.End R M := A.subtype.comp ((LinearMap.fst R A B).comp g)
      let f₂ : Module.End R M := B.subtype.comp ((LinearMap.snd R A B).comp g)
      have hdecomp : f = f₁ + f₂ := by
        ext m
        simpa [p, f₁, f₂] using (LinearMap.congr_fun hg m).symm
      let S := Module.End R M
      let J : Submodule Sᵐᵒᵖ S :=
        { carrier := {h : S | LinearMap.range h ≤ A}
          zero_mem' := by simp
          add_mem' := fun {a b} ha hb ↦ by
            rintro _ ⟨m, rfl⟩
            exact A.add_mem (ha (LinearMap.mem_range_self a m))
              (hb (LinearMap.mem_range_self b m))
          smul_mem' := fun c {a} ha ↦ by
            rintro _ ⟨m, rfl⟩
            change (a * c.unop) m ∈ A
            exact ha ⟨c.unop m, rfl⟩ }
      have hf₁J : f₁ ∈ J := by
        rintro _ ⟨m, rfl⟩
        exact ((LinearMap.fst R A B).comp g m).2
      have hJ_nil : ∀ h ∈ J, IsNilpotent h := fun h hh ↦
        (isNilSubmodule_iff N).mp hN_nil x hxN h hh
      have hf₁_rad : f₁ ∈ Ring.primeRadical S :=
        HasRightAnnihilatorACC.le_primeRadical_of_nil_rightIdeal
          hacc.hasRightAnnihilatorACC_end hJ_nil f₁ hf₁J
      have hf₂_range : LinearMap.range f₂ ≤ B := by
        rintro _ ⟨m, rfl⟩
        exact ((LinearMap.snd R A B).comp g m).2
      have hf₂_rad : f₂ ∈ Ring.primeRadical S := ih hFN f₂ hf₂_range
      rw [hdecomp]
      exact (Ring.primeRadical S).add_mem hf₁_rad hf₂_rad

private lemma IsCoprodProjective.exists_step_of_fg_relRightAnn_eq_bot
    (hM : IsCoprodProjective R M) (hacc : HasAnnihilatorACC R M)
    {N : Submodule R M} (hN_fi : N.IsFullyInvariant) (hN_nil : IsNilSubmodule N)
    {K : Submodule R M} (hKN : K ≤ N) (hK_fg : K.FG) (hK_ne : K ≠ ⊥)
    (hK_ann : relRightAnn N K = ⊥) :
    ∃ g : Module.End R M, ∃ x ∈ N, K ≤ LinearMap.ker g ∧ g x ≠ 0 := by
  classical
  let S := Module.End R M
  let I : Set S := {h : S | LinearMap.range h ≤ K}
  by_cases hI0 : ∀ h ∈ I, h = 0
  · have hprod : submoduleProd K K = ⊥ := by
      rw [eq_bot_iff, submoduleProd_le_iff]
      intro h hh; rw [hI0 h hh]; simp
    have hle : K ≤ relRightAnn N K := by
      rw [relRightAnn_def]; exact le_inf (hM.le_rightAnnSubmodule_iff.mpr hprod) hKN
    exact (hK_ne (le_bot_iff.mp (hle.trans hK_ann.le))).elim
  · push Not at hI0
    obtain ⟨f₀, hf₀I, hf₀0⟩ := hI0
    obtain ⟨F₀, hF₀⟩ := hK_fg
    have hI_rad : ∀ h ∈ I, h ∈ Ring.primeRadical S := fun h hh ↦
      hM.isQuasiProjective.mem_primeRadical_of_range_le_fg hacc hN_nil F₀
        (fun _ hy ↦ hKN (hF₀ ▸ Submodule.subset_span hy)) h (hF₀.symm ▸ hh)
    let Γ : Set {A : Submodule S S // IsLeftAnnihilatorIdeal S A} :=
      {A | ∃ F : Finset S, F.Nonempty ∧ (↑F : Set S) ⊆ I ∧
        A.1 = Ring.leftAnnihilator (F : Set S)}
    have hΓ_ne : Γ.Nonempty := ⟨⟨Ring.leftAnnihilator ({f₀} : Set S),
      isLeftAnnihilatorIdeal_iff.mpr ⟨{f₀}, rfl⟩⟩,
      {f₀}, Finset.singleton_nonempty f₀, by simpa using hf₀I, by simp⟩
    have hwf : WellFounded
        (· < · : {A : Submodule S S // IsLeftAnnihilatorIdeal S A} → _ → Prop) :=
      hasRightAnnihilatorACC_iff_wellFoundedLT_left.mp hacc.hasRightAnnihilatorACC_end
    obtain ⟨A, ⟨F, _, hFI, hA⟩, hmin⟩ := hwf.has_min Γ hΓ_ne
    have hann_all : ∀ g ∈ Ring.leftAnnihilator (F : Set S), ∀ h ∈ I, g * h = 0 := by
      intro g hg h hh
      let F' : Finset S := insert h F
      let B : {A : Submodule S S // IsLeftAnnihilatorIdeal S A} :=
        ⟨Ring.leftAnnihilator (F' : Set S), isLeftAnnihilatorIdeal_iff.mpr ⟨F', rfl⟩⟩
      have hBΓ : B ∈ Γ := ⟨F', Finset.insert_nonempty h F, fun z hz ↦
        (Finset.mem_insert.mp (Finset.mem_coe.mp hz)).elim (· ▸ hh) (hFI ·), rfl⟩
      have hBA : B ≤ A := by change Ring.leftAnnihilator (F' : Set S) ≤ A.1; rw [hA]; exact
        Ring.leftAnnihilator_anti (by simp [F'])
      have hB_eq : B = A := by_contra fun hne ↦ hmin B hBΓ (lt_of_le_of_ne hBA hne)
      have hgB : g ∈ Ring.leftAnnihilator (F' : Set S) := by
        have hval : Ring.leftAnnihilator (F' : Set S) = Ring.leftAnnihilator (F : Set S) :=
          hA ▸ congrArg Subtype.val hB_eq
        exact hval.symm ▸ hg
      exact (Ring.mem_leftAnnihilator.mp hgB) h (Finset.mem_coe.mpr (Finset.mem_insert_self h F))
    obtain ⟨n₀, hn₀⟩ := (Ideal.isLocallyNilpotent_iff.mp
      (Ring.isLocallyNilpotent_levitzkiRadical S)) F fun x hx ↦
      Ring.primeRadical_le_levitzkiRadical S (hI_rad x (hFI hx))
    let P : ℕ → Prop := fun k ↦ ∀ L : List S, L.length = k → (∀ x ∈ L, x ∈ F) → L.prod = 0
    have hex : ∃ k : ℕ, P k := ⟨n₀, hn₀⟩
    let k : ℕ := Nat.find hex
    have hk_spec : P k := Nat.find_spec hex
    have hk_ne_0 : k ≠ 0 := fun h0 ↦ hf₀0 (by
      have hzero : (1 : S) = 0 := by simpa using hk_spec [] (by simp [h0]) (fun _ h ↦ by cases h)
      rw [← one_mul f₀, hzero, zero_mul])
    have hk_ne_1 : k ≠ 1 := fun h1 ↦ hf₀0 (by
      have h1_mem : (1 : S) ∈ Ring.leftAnnihilator (F : Set S) := Ring.mem_leftAnnihilator.mpr
        fun x hx ↦ by simpa using hk_spec [x] (by simp [h1]) fun y hy ↦
          (List.mem_singleton.mp hy) ▸ hx
      simpa using hann_all 1 h1_mem f₀ hf₀I)
    let m : ℕ := k - 1
    have hnot : ¬ P m := Nat.find_min hex (by omega : m < k)
    dsimp only [P] at hnot; push Not at hnot
    obtain ⟨L, hL_len, hL_mem, hg0⟩ := hnot
    let g : S := L.prod
    have hgI : g ∈ I := by
      rcases L with _ | ⟨x, xs⟩
      · simp [m] at hL_len; omega
      · change LinearMap.range (x * xs.prod) ≤ K
        rintro _ ⟨y, rfl⟩; exact hFI (hL_mem x List.mem_cons_self) ⟨xs.prod y, rfl⟩
    have hgh : ∀ h ∈ I, g * h = 0 := hann_all g <| Ring.mem_leftAnnihilator.mpr fun y hy ↦ by
      change L.prod * y = 0; rw [← List.prod_concat, List.concat_eq_append]
      exact hk_spec (L ++ [y]) (by simp [hL_len]; omega) fun z hz ↦
        (List.mem_append.mp hz).elim (hL_mem z) fun hzy ↦ (List.mem_singleton.mp hzy) ▸ hy
    have hK_ker : K ≤ LinearMap.ker g := by
      have hKKg : submoduleProd K (K.map g) = ⊥ := by
        rw [← hM.isQuasiProjective.map_submoduleProd K K g, eq_bot_iff,
          Submodule.map_le_iff_le_comap, Submodule.comap_bot, submoduleProd_le_iff]
        rintro h hh _ ⟨z, _, rfl⟩
        rw [LinearMap.mem_ker]
        have h0 : (g * h) z = 0 := by rw [hgh h hh]; rfl
        simpa [mul_apply_eq_comp] using h0
      have hKg_bot : K.map g = ⊥ := le_bot_iff.mp (le_trans (by
        rw [relRightAnn_def]; exact le_inf (hM.le_rightAnnSubmodule_iff.mpr hKKg)
          fun _ ⟨z, _, hz⟩ ↦ hz ▸ hKN (hgI ⟨z, rfl⟩)) hK_ann.le)
      exact fun z hz ↦ (Submodule.mem_bot R).mp (hKg_bot ▸ Submodule.mem_map_of_mem hz)
    have hN_map_ne : N.map g ≠ ⊥ := fun hNg ↦ by
      have hrg_ne : LinearMap.range g ≠ ⊥ := fun hbot ↦
        hg0 (LinearMap.ext fun y ↦ (Submodule.mem_bot R).mp (hbot ▸ LinearMap.mem_range_self g y))
      have hrg_ann : LinearMap.range g ≤ relRightAnn N K := by
        rw [relRightAnn_def]; refine le_inf ?_ (hgI.trans hKN)
        rw [hM.le_rightAnnSubmodule_iff, eq_bot_iff, submoduleProd_le_iff]
        intro h hh
        obtain ⟨t, ht⟩ :=
          (isQuasiProjective_iff.mp hM.isQuasiProjective).exists_lift_of_range_le g h hh
        rintro _ ⟨z, hzK, rfl⟩
        rw [← ht, LinearMap.comp_apply]
        exact hNg ▸ Submodule.mem_map_of_mem (hN_fi t (hKN hzK))
      exact hrg_ne (le_bot_iff.mp (hrg_ann.trans hK_ann.le))
    have hexN : ∃ x ∈ N, g x ≠ 0 := by
      by_contra hall; push Not at hall
      exact hN_map_ne (eq_bot_iff.mpr fun _ ⟨x, hxN, hx⟩ ↦ hx ▸ (Submodule.mem_bot R).mpr
        (hall x hxN))
    obtain ⟨x, hxN, hgx⟩ := hexN
    exact ⟨g, x, hxN, hK_ker, hgx⟩

/-- **Lemma 4.12 (`rannncero`, unconditional for `N ≠ ⊥`)**: If `M` is `M^(Λ)`-projective and
satisfies ACC on annihilators, and `N ≤ M` is a nonzero fully invariant nil-submodule, then
`relRightAnn N N ≠ ⊥` (without requiring local nilpotency of `N`, finite generation of `M`, or
projectivity of `M`). -/
theorem IsCoprodProjective.relRightAnn_self_ne_bot
    (hM : IsCoprodProjective R M) (hacc : HasAnnihilatorACC R M)
    {N : Submodule R M} (hN_fi : N.IsFullyInvariant) (hN_ne : N ≠ ⊥)
    (hN_nil : IsNilSubmodule N) :
    relRightAnn N N ≠ ⊥ := by
  classical
  intro hbot
  obtain ⟨K₀, hK₀N, hK₀_fg, hK₀_ne, hK₀_le⟩ :=
    hM.exists_fg_ne_bot_relRightAnn_le_self hacc hN_ne
  have hK₀_ann : relRightAnn N K₀ = ⊥ := le_bot_iff.mp (hK₀_le.trans hbot.le)
  let State := {K : Submodule R M // K ≤ N ∧ K.FG ∧ K ≠ ⊥ ∧ relRightAnn N K = ⊥}
  let step : State → State × Module.End R M × M := fun s ↦
    let hex := hM.exists_step_of_fg_relRightAnn_eq_bot hacc hN_fi hN_nil
      s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2
    let g := Classical.choose hex
    let x := Classical.choose (Classical.choose_spec hex)
    have hx := Classical.choose_spec (Classical.choose_spec hex)
    let K' : Submodule R M := s.1 ⊔ Submodule.span R {x}
    (⟨K', sup_le s.2.1 (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hx.1)),
      s.2.2.1.sup (Submodule.fg_span_singleton x),
      fun h ↦ s.2.2.2.1 (le_bot_iff.mp (le_sup_left.trans h.le)),
      le_bot_iff.mp ((relRightAnn_anti N le_sup_left).trans s.2.2.2.2.le)⟩, g, x)
  let seq : ℕ → State := Nat.rec ⟨K₀, hK₀N, hK₀_fg, hK₀_ne, hK₀_ann⟩ fun _ s ↦ (step s).1
  let g : ℕ → Module.End R M := fun n ↦ (step (seq n)).2.1
  let x : ℕ → M := fun n ↦ (step (seq n)).2.2
  have hker : ∀ n : ℕ, (seq n).1 ≤ LinearMap.ker (g n) := fun n ↦
    (Classical.choose_spec (Classical.choose_spec (hM.exists_step_of_fg_relRightAnn_eq_bot hacc
      hN_fi hN_nil (seq n).2.1 (seq n).2.2.1 (seq n).2.2.2.1 (seq n).2.2.2.2))).2.1
  have hgx : ∀ n : ℕ, g n (x n) ≠ 0 := fun n ↦
    (Classical.choose_spec (Classical.choose_spec (hM.exists_step_of_fg_relRightAnn_eq_bot hacc
      hN_fi hN_nil (seq n).2.1 (seq n).2.2.1 (seq n).2.2.2.1 (seq n).2.2.2.2))).2.2
  have seq_mono : ∀ {a b : ℕ}, a ≤ b → (seq a).1 ≤ (seq b).1 := fun {a b} hab ↦ by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    induction d with
    | zero => simp
    | succ d ih => exact (ih (Nat.le_add_right a d)).trans le_sup_left
  let A0 : ℕ → Submodule R M := fun n ↦ ⨅ k : {k : ℕ // n ≤ k}, LinearMap.ker (g k.1)
  have hA0_ann : ∀ n : ℕ, IsAnnihilatorSubmodule (A0 n) := fun n ↦
    (isAnnihilatorSubmodule_iff _).mpr
      ⟨Set.range (fun k : {k : ℕ // n ≤ k} ↦ g k.1), iInf_range.symm⟩
  let A : ℕ → {B : Submodule R M // IsAnnihilatorSubmodule B} := fun n ↦ ⟨A0 n, hA0_ann n⟩
  have hA0_lt : ∀ n : ℕ, A0 n < A0 (n + 1) := fun n ↦ by
    refine lt_of_le_of_ne (le_iInf fun k ↦
      iInf_le (fun j : {j : ℕ // n ≤ j} ↦ LinearMap.ker (g j.1)) ⟨k.1, Nat.le_of_succ_le k.2⟩)
      fun heq ↦ hgx n ?_
    have hxn_in : x n ∈ A0 (n + 1) := by
      simp only [A0, Submodule.mem_iInf, LinearMap.mem_ker]
      rintro ⟨k, hk⟩
      exact hker k (seq_mono hk (Submodule.mem_sup_right (Submodule.subset_span rfl)))
    have hxn_in_n : x n ∈ A0 n := heq ▸ hxn_in
    simp only [A0, Submodule.mem_iInf, LinearMap.mem_ker] at hxn_in_n
    exact hxn_in_n ⟨n, le_rfl⟩
  obtain ⟨_, ⟨n, rfl⟩, hmax⟩ := (hasAnnihilatorACC_iff.mp hacc).has_min (Set.range A) ⟨A 0, 0, rfl⟩
  exact hmax (A (n + 1)) ⟨n + 1, rfl⟩ (hA0_lt n)

/-- **Lemma 4.12 (`rannncero`, `IsNilSubmodule` form for finitely generated `M`)**:
If `M` is `M^(Λ)`-projective, finitely generated, and satisfies ACC on annihilators, and `N ≤ M`
is a nonzero fully invariant nil-submodule, then `relRightAnn N N ≠ ⊥` (without requiring local
nilpotency of `N`). -/
theorem IsCoprodProjective.relRightAnn_self_ne_bot_of_isNilSubmodule_of_fg
    (hM : IsCoprodProjective R M) (hacc : HasAnnihilatorACC R M)
    (_ : (⊤ : Submodule R M).FG)
    {N : Submodule R M} (hN_fi : N.IsFullyInvariant) (hN_ne : N ≠ ⊥)
    (hN_nil : IsNilSubmodule N) :
    relRightAnn N N ≠ ⊥ :=
  hM.relRightAnn_self_ne_bot hacc hN_fi hN_ne hN_nil

/-- **Lemma 4.12 (`rannncero`, `IsNilSubmodule` form for projective `M`)**:
If `M` is a projective `R`-module with ACC on annihilators, and `N ≤ M` is a nonzero fully
invariant nil-submodule, then `relRightAnn N N ≠ ⊥` (without requiring local nilpotency of
`N`). -/
theorem relRightAnn_self_ne_bot_of_isNilSubmodule_of_projective
    [Module.Projective R M] (hacc : HasAnnihilatorACC R M)
    {N : Submodule R M} (hN_fi : N.IsFullyInvariant) (hN_ne : N ≠ ⊥)
    (hN_nil : IsNilSubmodule N) :
    relRightAnn N N ≠ ⊥ :=
  IsCoprodProjective.of_projective.relRightAnn_self_ne_bot hacc hN_fi hN_ne hN_nil

/-- **Obstruction for unamended Lemma 4.12 (`rannncero`, `N ≠ ⊥`, nil case)**:
By `IsCoprodProjective.relRightAnn_self_ne_bot`, no counterexample `(R, M, N)` with `N ≠ ⊥`,
`N` fully invariant, and `IsNilSubmodule N` exists. -/
theorem IsCoprodProjective.lemma_4_12_nil_obstruction
    (hM : IsCoprodProjective R M) (hacc : HasAnnihilatorACC R M)
    {N : Submodule R M} (hN_fi : N.IsFullyInvariant) (hN_ne : N ≠ ⊥)
    (hN_nil : IsNilSubmodule N) (hbot : relRightAnn N N = ⊥) :
    ¬ IsLocallyNilpotentSubmodule N ∧
      ¬ (⊤ : Submodule R M).FG ∧
      ¬ Module.Projective R M ∧
      ∃ f : Module.End R M, LinearMap.range f ≤ N ∧ f ∉ Ring.primeRadical (Module.End R M) :=
  (hM.relRightAnn_self_ne_bot hacc hN_fi hN_ne hN_nil hbot).elim

end Lemma412

/-! ### Proposition 4.13 (Repaired): Inductive Sequence of Submodules -/

section Proposition413

variable {R : Type u} {M : Type v} [Ring R] [AddCommGroup M] [Module R M]

private def submSeq (N : Submodule R M) : ℕ → Submodule R M × Submodule R M
  | 0 => (relRightAnn N N, relRightAnn N N)
  | k + 1 =>
      let P := (submSeq N k).2
      let A := relRightAnn N (submoduleProd P N)
      (A, submoduleProd P A)

private lemma submSeq_fst_le (N : Submodule R M) : ∀ k : ℕ, (submSeq N k).1 ≤ N
  | 0 => by rw [submSeq, relRightAnn_def]; exact inf_le_right
  | k + 1 => by rw [submSeq, relRightAnn_def]; exact inf_le_right

private lemma submSeq_snd_le (N : Submodule R M) : ∀ k : ℕ, (submSeq N k).2 ≤ N
  | 0 => submSeq_fst_le N 0
  | k + 1 => (submoduleProd_le_right _ _).trans (submSeq_fst_le N (k + 1))

private lemma IsCoprodProjective.isFullyInvariant_submSeq_fst (hM : IsCoprodProjective R M)
    {N : Submodule R M} (hN_fi : N.IsFullyInvariant) :
    ∀ k : ℕ, (submSeq N k).1.IsFullyInvariant
  | 0 => hM.isFullyInvariant_relRightAnn hN_fi N
  | _ + 1 => hM.isFullyInvariant_relRightAnn hN_fi _

private lemma IsCoprodProjective.isFullyInvariant_submSeq_snd (hM : IsCoprodProjective R M)
    {N : Submodule R M} (hN_fi : N.IsFullyInvariant) :
    ∀ k : ℕ, (submSeq N k).2.IsFullyInvariant
  | 0 => hM.isFullyInvariant_submSeq_fst hN_fi 0
  | k + 1 => isFullyInvariant_submoduleProd_right _ (hM.isFullyInvariant_submSeq_fst hN_fi (k + 1))

private lemma IsCoprodProjective.submSeq_snd_anti (hM : IsCoprodProjective R M)
    {N : Submodule R M} (hN_fi : N.IsFullyInvariant) :
    ∀ {a b : ℕ}, a ≤ b → (submSeq N b).2 ≤ (submSeq N a).2 := by
  intro a b hab
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction d with
  | zero => simp
  | succ d ih =>
      have hstep : (submSeq N (a + d + 1)).2 ≤ (submSeq N (a + d)).2 :=
        submoduleProd_le_left_of_isFullyInvariant
          (hM.isFullyInvariant_submSeq_snd hN_fi (a + d))
      exact hstep.trans (ih (Nat.le_add_right a d))

private lemma IsCoprodProjective.submSeq_snd_eq_listProd (hM : IsCoprodProjective R M)
    (N : Submodule R M) :
    ∀ k : ℕ,
      (submSeq N k).2 = submoduleListProd ((List.range (k + 1)).map (fun i ↦ (submSeq N i).1))
  | 0 => by simp [submSeq]
  | k + 1 => by
      rw [List.range_succ, List.map_append, List.map_singleton]
      have hne : ((List.range (k + 1)).map (fun i ↦ (submSeq N i).1)) ≠ [] := by
        intro h0
        have hlen := congrArg List.length h0
        simp at hlen
      rw [hM.submoduleListProd_append hne (List.cons_ne_nil _ _), submoduleListProd_singleton,
        ← hM.submSeq_snd_eq_listProd N k]
      rfl

private lemma IsCoprodProjective.submSeq_snd_ne_bot_of_steps (hM : IsCoprodProjective R M)
    {N : Submodule R M} (hN_r : relRightAnn N N ≠ ⊥)
    (hQ_r : ∀ P ≤ N, P ≠ ⊥ →
      let K := rightAnnSubmodule P
      N.map K.mkQ ≠ ⊥ → relRightAnn (N.map K.mkQ) (N.map K.mkQ) ≠ ⊥)
    (hl1 : relLeftAnn N N = ⊥) :
    ∀ k : ℕ, (submSeq N k).2 ≠ ⊥
  | 0 => hN_r
  | k + 1 => by
      let P : Submodule R M := (submSeq N k).2
      have hP_ne : P ≠ ⊥ := hM.submSeq_snd_ne_bot_of_steps hN_r hQ_r hl1 k
      have hP_le : P ≤ N := submSeq_snd_le N k
      let K : Submodule R M := rightAnnSubmodule P
      have hK_fi : K.IsFullyInvariant := hM.isFullyInvariant_rightAnnSubmodule P
      let Nbar : Submodule R (M ⧸ K) := N.map K.mkQ
      have hNbar_ne : Nbar ≠ ⊥ := fun hbot ↦ by
        have hNK : N ≤ K := fun x hx ↦ by
          have hmem : K.mkQ x ∈ (⊥ : Submodule R (M ⧸ K)) :=
            hbot ▸ Submodule.mem_map_of_mem hx
          exact (Submodule.Quotient.mk_eq_zero K).mp hmem
        have hP_lN : P ≤ relLeftAnn N N := by
          rw [relLeftAnn_def]
          exact le_inf (le_leftAnnSubmodule_iff.mpr (hM.le_rightAnnSubmodule_iff.mp hNK)) hP_le
        exact hP_ne (le_bot_iff.mp (hP_lN.trans hl1.le))
      let Tbar : Submodule R (M ⧸ K) := relRightAnn Nbar Nbar
      have hTbar_ne : Tbar ≠ ⊥ := hQ_r P hP_le hP_ne hNbar_ne
      have hTbar_le_Nbar : Tbar ≤ Nbar := by
        dsimp only [Tbar]; rw [relRightAnn_def]; exact inf_le_right
      have hNbar_Tbar : submoduleProd Nbar Tbar = ⊥ :=
        (hM.quotient hK_fi).le_rightAnnSubmodule_iff.mp
          (by dsimp only [Tbar]; rw [relRightAnn_def]; exact inf_le_left)
      let T : Submodule R M := Tbar.comap K.mkQ
      have hKT : K ≤ T := fun x hx ↦ by
        rw [Submodule.mem_comap, Submodule.mkQ_apply,
          (Submodule.Quotient.mk_eq_zero K).mpr hx]
        exact Tbar.zero_mem
      have hT_map : T.map K.mkQ = Tbar := Submodule.map_comap_eq_self
        (by rw [LinearMap.range_eq_top.mpr K.mkQ_surjective]; exact le_top)
      have hT_mod : T = (T ⊓ N) ⊔ K := le_antisymm (fun t ht ↦ by
        rcases Submodule.mem_map.mp (hTbar_le_Nbar ht) with ⟨n, hnN, hnt⟩
        have hsubK : t - n ∈ K := by
          rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sub, hnt, sub_self]
        have hnT : n ∈ T := by simpa using T.sub_mem ht (hKT hsubK)
        rw [show t = n + (t - n) by abel]
        exact Submodule.add_mem_sup ⟨hnT, hnN⟩ hsubK) (sup_le inf_le_left hKT)
      have hNT_le_K : submoduleProd N T ≤ K := fun z hz ↦ by
        have hmap : (submoduleProd N T).map K.mkQ = ⊥ := by
          rw [hM.isQuasiProjective.map_mkQ_submoduleProd hK_fi N T, hT_map]; exact hNbar_Tbar
        have hmem : K.mkQ z ∈ (⊥ : Submodule R (M ⧸ K)) :=
          hmap ▸ Submodule.mem_map_of_mem hz
        exact (Submodule.Quotient.mk_eq_zero K).mp hmem
      have hTN_le_A : T ⊓ N ≤ relRightAnn N (submoduleProd P N) := by
        rw [relRightAnn_def]; refine le_inf ?_ inf_le_right
        rw [hM.le_rightAnnSubmodule_iff, hM.submoduleProd_assoc, eq_bot_iff]
        exact (submoduleProd_mono_right P ((submoduleProd_mono_right N inf_le_left).trans
          hNT_le_K)).trans (hM.submoduleProd_rightAnnSubmodule P).le
      have hPTN_ne : submoduleProd P (T ⊓ N) ≠ ⊥ := fun hbot ↦ by
        have hT_le_K : T ≤ K := hT_mod ▸ sup_le (hM.le_rightAnnSubmodule_iff.mpr hbot) le_rfl
        apply hTbar_ne; rw [← hT_map, eq_bot_iff]
        rintro _ ⟨t, htT, rfl⟩; exact (Submodule.Quotient.mk_eq_zero K).mpr (hT_le_K htT)
      change submoduleProd P (relRightAnn N (submoduleProd P N)) ≠ ⊥
      exact fun hbot ↦ hPTN_ne (le_bot_iff.mp ((submoduleProd_mono_right P hTN_le_A).trans hbot.le))

private lemma IsCoprodProjective.exists_subm_seq_of_steps
    (hM : IsCoprodProjective R M) {N : Submodule R M} (hN_fi : N.IsFullyInvariant)
    (hN_r : relRightAnn N N ≠ ⊥)
    (hQ_r : ∀ P ≤ N, P ≠ ⊥ →
      let K := rightAnnSubmodule P
      N.map K.mkQ ≠ ⊥ → relRightAnn (N.map K.mkQ) (N.map K.mkQ) ≠ ⊥)
    (hl1 : relLeftAnn N N = ⊥) :
    ∃ A : ℕ → Submodule R M,
      (∀ i, A i ≤ N) ∧
      (∀ k, submoduleListProd ((List.range (k + 1)).map A) ≠ ⊥) ∧
      (∀ k n, n ≤ k →
        submoduleProd (submoduleListProd ((List.range (k + 1)).map A)) (A n) = ⊥) := by
  refine ⟨fun i ↦ (submSeq N i).1, fun i ↦ submSeq_fst_le N i, ?_, ?_⟩
  · intro k; rw [← hM.submSeq_snd_eq_listProd N k]
    exact hM.submSeq_snd_ne_bot_of_steps hN_r hQ_r hl1 k
  · intro k n hnk; rw [← hM.submSeq_snd_eq_listProd N k, eq_bot_iff]
    cases n with
    | zero =>
        have hA0 : (submSeq N 0).1 ≤ rightAnnSubmodule N := by
          rw [submSeq, relRightAnn_def]; exact inf_le_left
        exact (submoduleProd_mono (submSeq_snd_le N k) hA0).trans
          (hM.submoduleProd_rightAnnSubmodule N).le
    | succ m =>
        have hPk_le : (submSeq N k).2 ≤ submoduleProd (submSeq N m).2 N :=
          (hM.submSeq_snd_anti hN_fi hnk).trans
            (submoduleProd_mono_right (submSeq N m).2 (submSeq_fst_le N (m + 1)))
        have hAm : (submSeq N (m + 1)).1 ≤ rightAnnSubmodule (submoduleProd (submSeq N m).2 N) := by
          rw [submSeq, relRightAnn_def]; exact inf_le_left
        exact (submoduleProd_mono hPk_le hAm).trans
          (hM.submoduleProd_rightAnnSubmodule (submoduleProd (submSeq N m).2 N)).le

/-- **Proposition 4.13 (repaired, `subm`)**: Let `M` be `M^(Λ)`-projective with ACC on annihilators,
and let `N ≤ M` be a nonzero fully invariant locally nilpotent submodule such that
`relLeftAnn N (submodulePow N j) = ⊥` for all `j > 0`. Then there exists a sequence
`A : ℕ → Submodule R M` of submodules of `N` such that:
1. `A_0 _M ⋯ _M A_k ≠ ⊥` for all `k : ℕ`, and
2. `(A_0 _M ⋯ _M A_k) _M A_n = ⊥` whenever `n ≤ k`. -/
theorem IsCoprodProjective.exists_subm_seq_of_isLocallyNilpotent
    (hM : IsCoprodProjective R M) (hacc : HasAnnihilatorACC R M)
    {N : Submodule R M} (hN_fi : N.IsFullyInvariant) (hN_ne : N ≠ ⊥)
    (hN_loc : IsLocallyNilpotentSubmodule N)
    (hl : ∀ j > 0, relLeftAnn N (submodulePow N j) = ⊥) :
    ∃ A : ℕ → Submodule R M,
      (∀ i, A i ≤ N) ∧
      (∀ k, submoduleListProd ((List.range (k + 1)).map A) ≠ ⊥) ∧
      (∀ k n, n ≤ k →
        submoduleProd (submoduleListProd ((List.range (k + 1)).map A)) (A n) = ⊥) := by
  have hl1 : relLeftAnn N N = ⊥ := by
    simpa [submodulePow_one] using hl 1 Nat.one_pos
  have hN_r : relRightAnn N N ≠ ⊥ :=
    hM.relRightAnn_self_ne_bot_of_isLocallyNilpotent hacc hN_ne hN_loc
  have hQ_r : ∀ P ≤ N, P ≠ ⊥ →
      let K := rightAnnSubmodule P
      N.map K.mkQ ≠ ⊥ → relRightAnn (N.map K.mkQ) (N.map K.mkQ) ≠ ⊥ := by
    intro P _ _ K hNbar_ne
    have hK_fi : K.IsFullyInvariant := hM.isFullyInvariant_rightAnnSubmodule P
    exact (hM.quotient hK_fi).relRightAnn_self_ne_bot_of_isLocallyNilpotent
      (hM.hasAnnihilatorACC_quotient_rightAnnSubmodule hacc P) hNbar_ne
      (hM.isQuasiProjective.isLocallyNilpotentSubmodule_map_mkQ hK_fi hN_loc)
  exact hM.exists_subm_seq_of_steps hN_fi hN_r hQ_r hl1

/-- **Obstruction for unamended Proposition 4.13 (`subm`, `N ≠ ⊥`)**:
Suppose `(R, M, N)` is a counterexample to unamended Proposition 4.13 with `N ≠ ⊥` (`M` is
`M^(Λ)`-projective with ACC on annihilators, `N ≤ M` is nonzero and fully invariant with
`relLeftAnn N (submodulePow N j) = ⊥` for all `j > 0`, and no sequence `A` satisfies Proposition
4.13). Then `N` cannot be locally nilpotent, and Lemma 4.12 must fail either for `N` itself in `M`
or for the image `N.map (rightAnnSubmodule P).mkQ` in some annihilator quotient
`M ⧸ rightAnnSubmodule P` (`P ≤ N`, `P ≠ ⊥`). -/
theorem IsCoprodProjective.prop_4_13_obstruction
    (hM : IsCoprodProjective R M) (hacc : HasAnnihilatorACC R M)
    {N : Submodule R M} (hN_fi : N.IsFullyInvariant) (hN_ne : N ≠ ⊥)
    (hl : ∀ j > 0, relLeftAnn N (submodulePow N j) = ⊥)
    (hno : ¬ ∃ A : ℕ → Submodule R M,
      (∀ i, A i ≤ N) ∧
      (∀ k, submoduleListProd ((List.range (k + 1)).map A) ≠ ⊥) ∧
      (∀ k n, n ≤ k →
        submoduleProd (submoduleListProd ((List.range (k + 1)).map A)) (A n) = ⊥)) :
    ¬ IsLocallyNilpotentSubmodule N ∧
      (relRightAnn N N = ⊥ ∨
        ∃ P ≤ N, P ≠ ⊥ ∧
          let K := rightAnnSubmodule P
          N.map K.mkQ ≠ ⊥ ∧ relRightAnn (N.map K.mkQ) (N.map K.mkQ) = ⊥) := by
  refine ⟨fun hloc ↦
      hno (hM.exists_subm_seq_of_isLocallyNilpotent hacc hN_fi hN_ne hloc hl), ?_⟩
  have hl1 : relLeftAnn N N = ⊥ := by
    simpa [submodulePow_one] using hl 1 Nat.one_pos
  by_cases hN_r : relRightAnn N N = ⊥
  · exact Or.inl hN_r
  · right
    by_contra hQ
    push Not at hQ
    have hQ_r : ∀ P ≤ N, P ≠ ⊥ →
        let K := rightAnnSubmodule P
        N.map K.mkQ ≠ ⊥ → relRightAnn (N.map K.mkQ) (N.map K.mkQ) ≠ ⊥ :=
      fun P hPN hP_ne hNbar_ne hbot ↦ hQ P hPN hP_ne ⟨hNbar_ne, hbot⟩
    exact hno (hM.exists_subm_seq_of_steps hN_fi hN_r hQ_r hl1)

/-- **Proposition 4.13 (`subm`, unconditional for `N ≠ ⊥`)**:
If `M` is `M^(Λ)`-projective and satisfies ACC on annihilators, and `N ≤ M` is a nonzero fully
invariant nil-submodule such that `relLeftAnn N (submodulePow N j) = ⊥` for all `j > 0`, then
there exists a sequence `A : ℕ → Submodule R M` of submodules of `N` satisfying Proposition 4.13
(without requiring local nilpotency of `N`, finite generation of `M`, or projectivity of `M`). -/
theorem IsCoprodProjective.exists_subm_seq
    (hM : IsCoprodProjective R M) (hacc : HasAnnihilatorACC R M)
    {N : Submodule R M} (hN_fi : N.IsFullyInvariant) (hN_ne : N ≠ ⊥)
    (hN_nil : IsNilSubmodule N)
    (hl : ∀ j > 0, relLeftAnn N (submodulePow N j) = ⊥) :
    ∃ A : ℕ → Submodule R M,
      (∀ i, A i ≤ N) ∧
      (∀ k, submoduleListProd ((List.range (k + 1)).map A) ≠ ⊥) ∧
      (∀ k n, n ≤ k →
        submoduleProd (submoduleListProd ((List.range (k + 1)).map A)) (A n) = ⊥) := by
  have hl1 : relLeftAnn N N = ⊥ := by simpa [submodulePow_one] using hl 1 Nat.one_pos
  have hN_r : relRightAnn N N ≠ ⊥ := hM.relRightAnn_self_ne_bot hacc hN_fi hN_ne hN_nil
  have hQ_r : ∀ P ≤ N, P ≠ ⊥ →
      let K := rightAnnSubmodule P
      N.map K.mkQ ≠ ⊥ → relRightAnn (N.map K.mkQ) (N.map K.mkQ) ≠ ⊥ := by
    intro P _ _ K hNbar_ne
    have hK_fi : K.IsFullyInvariant := hM.isFullyInvariant_rightAnnSubmodule P
    have hNbar_fi : (N.map K.mkQ).IsFullyInvariant := by
      intro fBar z hz
      rw [Submodule.mem_comap]
      rcases Submodule.mem_map.mp hz with ⟨n, hnN, rfl⟩
      obtain ⟨f, _, hf⟩ := hM.isQuasiProjective.exists_lift_quotient_end K ⊤ fBar
        (by rw [Submodule.map_top, LinearMap.range_eq_top.mpr K.mkQ_surjective]; exact le_top)
      rw [show fBar (K.mkQ n) = K.mkQ (f n) from (LinearMap.congr_fun hf n).symm]
      exact Submodule.mem_map_of_mem (hN_fi f hnN)
    exact (hM.quotient hK_fi).relRightAnn_self_ne_bot
      (hM.hasAnnihilatorACC_quotient_rightAnnSubmodule hacc P) hNbar_fi hNbar_ne
      (hM.isQuasiProjective.isNilSubmodule_map_mkQ hN_nil K)
  exact hM.exists_subm_seq_of_steps hN_fi hN_r hQ_r hl1

/-- **Proposition 4.13 (`subm`, `IsNilSubmodule` form for finitely generated `M`)**:
If `M` is `M^(Λ)`-projective, finitely generated, and satisfies ACC on annihilators, and
`N ≤ M` is a nonzero fully invariant nil-submodule such that
`relLeftAnn N (submodulePow N j) = ⊥` for all `j > 0`, then there exists a sequence
`A : ℕ → Submodule R M` of submodules of `N` satisfying Proposition 4.13 (without requiring
local nilpotency of `N`). -/
theorem IsCoprodProjective.exists_subm_seq_of_isNilSubmodule_of_fg
    (hM : IsCoprodProjective R M) (hacc : HasAnnihilatorACC R M)
    (_ : (⊤ : Submodule R M).FG)
    {N : Submodule R M} (hN_fi : N.IsFullyInvariant) (hN_ne : N ≠ ⊥)
    (hN_nil : IsNilSubmodule N)
    (hl : ∀ j > 0, relLeftAnn N (submodulePow N j) = ⊥) :
    ∃ A : ℕ → Submodule R M,
      (∀ i, A i ≤ N) ∧
      (∀ k, submoduleListProd ((List.range (k + 1)).map A) ≠ ⊥) ∧
      (∀ k n, n ≤ k →
        submoduleProd (submoduleListProd ((List.range (k + 1)).map A)) (A n) = ⊥) :=
  hM.exists_subm_seq hacc hN_fi hN_ne hN_nil hl

/-- **Proposition 4.13 (`subm`, `IsNilSubmodule` form for projective `M`)**:
If `M` is a projective `R`-module with ACC on annihilators, and `N ≤ M` is a nonzero fully
invariant nil-submodule such that `relLeftAnn N (submodulePow N j) = ⊥` for all `j > 0`, then
there exists a sequence `A : ℕ → Submodule R M` of submodules of `N` satisfying Proposition 4.13
(without requiring local nilpotency of `N`). -/
theorem exists_subm_seq_of_isNilSubmodule_of_projective
    [Module.Projective R M] (hacc : HasAnnihilatorACC R M)
    {N : Submodule R M} (hN_fi : N.IsFullyInvariant) (hN_ne : N ≠ ⊥)
    (hN_nil : IsNilSubmodule N)
    (hl : ∀ j > 0, relLeftAnn N (submodulePow N j) = ⊥) :
    ∃ A : ℕ → Submodule R M,
      (∀ i, A i ≤ N) ∧
      (∀ k, submoduleListProd ((List.range (k + 1)).map A) ≠ ⊥) ∧
      (∀ k n, n ≤ k →
        submoduleProd (submoduleListProd ((List.range (k + 1)).map A)) (A n) = ⊥) :=
  IsCoprodProjective.of_projective.exists_subm_seq hacc hN_fi hN_ne hN_nil hl

/-- **Obstruction for unamended Proposition 4.13 (`subm`, `N ≠ ⊥`, nil case)**:
By `IsCoprodProjective.exists_subm_seq`, no counterexample `(R, M, N)` with `N ≠ ⊥`, `N` fully
invariant, and `IsNilSubmodule N` exists. -/
theorem IsCoprodProjective.prop_4_13_nil_obstruction
    (hM : IsCoprodProjective R M) (hacc : HasAnnihilatorACC R M)
    {N : Submodule R M} (hN_fi : N.IsFullyInvariant) (hN_ne : N ≠ ⊥)
    (hN_nil : IsNilSubmodule N)
    (hl : ∀ j > 0, relLeftAnn N (submodulePow N j) = ⊥)
    (hno : ¬ ∃ A : ℕ → Submodule R M,
      (∀ i, A i ≤ N) ∧
      (∀ k, submoduleListProd ((List.range (k + 1)).map A) ≠ ⊥) ∧
      (∀ k n, n ≤ k →
        submoduleProd (submoduleListProd ((List.range (k + 1)).map A)) (A n) = ⊥)) :
    ¬ IsLocallyNilpotentSubmodule N ∧
      ¬ (⊤ : Submodule R M).FG ∧
      ¬ Module.Projective R M ∧
      (relRightAnn N N = ⊥ ∨
        ∃ P ≤ N, P ≠ ⊥ ∧
          let K := rightAnnSubmodule P
          N.map K.mkQ ≠ ⊥ ∧ relRightAnn (N.map K.mkQ) (N.map K.mkQ) = ⊥) :=
  (hno (hM.exists_subm_seq hacc hN_fi hN_ne hN_nil hl)).elim

end Proposition413

end Papers.arxiv_2109_14043
