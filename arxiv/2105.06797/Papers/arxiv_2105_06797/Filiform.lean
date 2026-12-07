module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel Ceballos, David A. Towers, "Abelian
   subalgebras and ideals of maximal dimension in Leibniz algebras", arXiv:2105.06797 (v1),
   https://arxiv.org/abs/2105.06797. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_06797.Fitting
import Mathlib.Data.Fintype.Card
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Adapted Bases and Abelian Ideals in Filiform Leibniz Algebras

This module formalizes the core structural theory of Section 4 of Ceballos and Towers
(`arXiv:2105.06797v1`) on $p$-filiform right Leibniz algebras over an arbitrary field `F`, under
standard Lean axioms (companion concrete counterexamples, non-vacuity models, and Section 5 table
checks live in `Papers.arxiv_2105_06797.Tables`):

1. Over an arbitrary field, every nontrivial null-filiform right Leibniz algebra admits an adapted
   basis whose right-multiplication chain spans every lower central power and annihilates `j ≥ 1`.
2. For general $p$-filiform right Leibniz algebras, an adapted basis exists under the sharp field
   size condition `p = 0 ∨ dim L ≤ p + 2 ∨ Infinite F ∨ dim L ≤ |F| + p + 1` (and in
   particular over every infinite field).
3. For null-filiform algebras of dimension `n ≥ 2` over any field, the derived ideal `L^2` is the
   unique abelian subalgebra (and unique abelian ideal) of maximal dimension `n - 1`, and
   `α(L) = β(L) = n - 1`.

## Main declarations

- `Papers.arxiv_2105_06797.exists_nullFiliform_basis`: unconditional adapted basis for
  null-filiform right Leibniz algebras over any field.
- `Papers.arxiv_2105_06797.exists_pFiliform_adapted_basis`,
  `Papers.arxiv_2105_06797.exists_pFiliform_adapted_basis_of_infinite`: sharp $p$-filiform
  adapted basis theorem.
- `Papers.arxiv_2105_06797.nullFiliform_derivedIdeal_isAbelian_and_finrank`,
  `Papers.arxiv_2105_06797.nullFiliform_unique_max_abelian_subalgebra`,
  `Papers.arxiv_2105_06797.nullFiliform_unique_max_abelian_ideal`,
  `Papers.arxiv_2105_06797.nullFiliform_alpha_beta`: maximality and uniqueness of the derived
  ideal `L^2` in null-filiform right Leibniz algebras.

## Source correspondence

- `main.tex` (`arXiv:2105.06797v1`), Section 4
  (``, lines 364--425): `exists_nullFiliform_basis`,
  `exists_pFiliform_adapted_basis`, `nullFiliform_unique_max_abelian_ideal`,
  `nullFiliform_alpha_beta`.

## Formalization Notes

- Section 4, Lemma (``, `arXiv:2105.06797v1`, `main.tex` lines 383--403):
  the proof invokes a basis-redefinition argument to obtain `[e_i, e_1] = e_{i+1}` for all
  `p + 1 ≤ i ≤ n - 1` without a field-cardinality hypothesis; the sharp hypothesis is
  `p = 0 ∨ n ≤ p + 2 ∨ Infinite F ∨ n ≤ |F| + p + 1` (see `FiliformF2Counterexample` in
  `Tables.lean` for an 8-dimensional counterexample over $\mathbb{F}_2$).
- Section 4, Proposition (`arXiv:2105.06797v1`, `main.tex` lines 405--419): the general $p$-filiform
  uniqueness/maximality statement holds for null-filiform (`p = 0`) algebras, while `p = 1`
  counterexamples (`Heisenberg3`, `FiliformMu1Zero`) are formalized in `Tables.lean`.
-/

public section

namespace Papers.arxiv_2105_06797

universe u v

/-! ### 1. Linear-algebraic helpers and adapted bases for $p$-filiform Leibniz algebras -/

section PFiliformBases

private theorem pow_add_one_apply {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    (T : Module.End R M) (m : ℕ) (x : M) : (T ^ (m + 1)) x = T ((T ^ m) x) := by
  rw [pow_succ']
  rfl

private theorem exists_notMem_iUnion_submodules {F : Type u} {V : Type v} [Field F]
    [AddCommGroup V] [Module F V] [Nontrivial V] :
    ∀ {m : ℕ} (W : Fin m → Submodule F V), (∀ r, W r < ⊤) →
      (m ≤ 1 ∨ Infinite F ∨ m ≤ Nat.card F) →
      ∃ v : V, ∀ r, v ∉ W r
  | 0, _, _, _ =>
    let ⟨v, _⟩ := exists_ne (0 : V)
    ⟨v, fun r ↦ Fin.elim0 r⟩
  | 1, W, hW, _ => by
    obtain ⟨v, _, hv⟩ := IsConcreteLE.exists_of_lt (hW 0)
    exact ⟨v, fun r ↦ by rw [Fin.eq_zero r]; exact hv⟩
  | m + 2, W, hW, hcard => by
    have hcard_prev : m + 1 ≤ 1 ∨ Infinite F ∨ m + 1 ≤ Nat.card F := by
      rcases hcard with h1 | hinf | hfin
      · omega
      · exact Or.inr (Or.inl hinf)
      · exact Or.inr (Or.inr (by omega))
    obtain ⟨u, hu⟩ := exists_notMem_iUnion_submodules
      (fun r : Fin (m + 1) ↦ W r.castSucc) (fun r ↦ hW r.castSucc) hcard_prev
    by_cases hulast : u ∈ W (Fin.last (m + 1))
    · obtain ⟨v, _, hv⟩ := IsConcreteLE.exists_of_lt (hW (Fin.last (m + 1)))
      have huniq : ∀ r : Fin (m + 1),
          ∀ c₁ c₂ : F, v + c₁ • u ∈ W r.castSucc → v + c₂ • u ∈ W r.castSucc → c₁ = c₂ := by
        intro r c₁ c₂ h1 h2
        by_contra hne
        have hdiff : (c₁ - c₂) • u ∈ W r.castSucc := by
          have := (W r.castSucc).sub_mem h1 h2
          rwa [add_sub_add_left_eq_sub, ← sub_smul] at this
        have huW : u ∈ W r.castSucc := by
          have := (W r.castSucc).smul_mem (c₁ - c₂)⁻¹ hdiff
          rwa [smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hne), one_smul] at this
        exact hu r huW
      have hex_scalar : ∃ t : F, ∀ r : Fin (m + 1), v + t • u ∉ W r.castSucc := by
        classical
        let bad : Set F := {t : F | ∃ r : Fin (m + 1), v + t • u ∈ W r.castSucc}
        choose f hf using fun t : bad ↦ t.2
        have hfinj : Function.Injective f := by
          intro t₁ t₂ hfeq
          apply Subtype.ext
          exact huniq (f t₁) t₁.1 t₂.1 (hf t₁) (hfeq ▸ hf t₂)
        by_cases hinf : Infinite F
        · have : Finite bad := Finite.of_injective f hfinj
          obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset (Set.Finite.toFinset (Set.toFinite bad))
          refine ⟨t, fun r hr ↦ ht ?_⟩
          rw [Set.Finite.mem_toFinset]
          exact ⟨r, hr⟩
        · rw [not_infinite_iff_finite] at hinf
          have : Fintype F := Fintype.ofFinite F
          have hbad_card : Nat.card bad ≤ m + 1 := by
            simpa [Nat.card_eq_fintype_card, Fintype.card_fin] using
              Finite.card_le_of_embedding ⟨f, hfinj⟩
          have hF_gt : m + 1 < Nat.card F := by
            rcases hcard with h1 | hinf' | hfin
            · omega
            · exact absurd hinf' (not_infinite_iff_finite.mpr inferInstance)
            · omega
          by_contra hno
          push Not at hno
          have hbad_univ : bad = Set.univ := Set.eq_univ_of_forall hno
          have hcard_eq : Nat.card bad = Nat.card F := by
            rw [hbad_univ]; exact Nat.card_coe_set_eq Set.univ |>.trans (by simp)
          omega
      obtain ⟨t, ht⟩ := hex_scalar
      refine ⟨v + t • u, fun r ↦ ?_⟩
      refine Fin.lastCases ?_ ?_ r
      · intro hmem
        have hvmem : v ∈ W (Fin.last (m + 1)) := by
          have := (W (Fin.last (m + 1))).sub_mem hmem
            ((W (Fin.last (m + 1))).smul_mem t hulast)
          simpa using this
        exact hv hvmem
      · exact ht
    · refine ⟨u, fun r ↦ ?_⟩
      refine Fin.lastCases hulast hu r

private theorem span_step_eq_of_mem_diff {F : Type u} {V : Type v} [Field F]
    [AddCommGroup V] [Module F V] {U W : Submodule F V} (hUW : U ≤ W)
    (hdim : Module.finrank F W = Module.finrank F U + 1) [FiniteDimensional F W]
    {x : V} (hxW : x ∈ W) (hxU : x ∉ U) : U ⊔ (F ∙ x) = W := by
  have hle : U ⊔ (F ∙ x) ≤ W := sup_le hUW ((Submodule.span_singleton_le_iff_mem x W).mpr hxW)
  have hlt : U < U ⊔ (F ∙ x) :=
    lt_of_le_of_ne le_sup_left fun h ↦ hxU (h ▸ Submodule.mem_sup_right
      (Submodule.mem_span_singleton_self x))
  have : FiniteDimensional F U := Submodule.finiteDimensional_of_le hUW
  have hfd_sup : FiniteDimensional F ↥(U ⊔ (F ∙ x)) := Submodule.finiteDimensional_of_le hle
  have hlt_dim := Submodule.finrank_lt_finrank_of_lt hlt
  have hle_dim := Submodule.finrank_mono hle
  have heq_dim : Module.finrank F ↥(U ⊔ (F ∙ x)) = Module.finrank F W := by omega
  exact Submodule.eq_of_le_of_finrank_eq hle heq_dim

private theorem linearIndependent_filtration {F : Type u} {V : Type v} [Field F]
    [AddCommGroup V] [Module F V] :
    ∀ {m : ℕ} (S : Fin (m + 1) → Submodule F V), Antitone S →
      ∀ (v : Fin m → V), (∀ i : Fin m, v i ∈ S i.castSucc ∧ v i ∉ S i.succ) →
      LinearIndependent F v
  | 0, _, _, _, _ => linearIndependent_empty_type
  | m + 1, S, hS, v, hv => by
    have htail : LinearIndependent F (fun j : Fin m ↦ v j.succ) := by
      refine linearIndependent_filtration (fun k : Fin (m + 1) ↦ S k.succ)
        (fun a b h ↦ hS (Fin.succ_le_succ_iff.mpr h)) (fun j ↦ v j.succ) (fun j ↦ hv j.succ)
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hc0 : c 0 = 0 := by
      by_contra h0
      have hcomb : c 0 • v 0 = -(∑ j : Fin m, c j.succ • v j.succ) := by
        rw [Fin.sum_univ_succ] at hc
        exact eq_neg_of_add_eq_zero_left hc
      have hmem : (∑ j : Fin m, c j.succ • v j.succ) ∈ S 1 := by
        refine Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ ?_
        have hle : (1 : Fin (m + 2)) ≤ j.succ.castSucc := by
          change 1 ≤ j.val + 1
          omega
        exact hS hle (hv j.succ).1
      have hv0mem : v 0 ∈ S 1 := by
        have hsmul : c 0 • v 0 ∈ S 1 := hcomb ▸ (S 1).neg_mem hmem
        simpa [smul_smul, inv_mul_cancel₀ h0, one_smul] using (S 1).smul_mem (c 0)⁻¹ hsmul
      exact (hv 0).2 hv0mem
    have hc_tail : ∑ j : Fin m, c j.succ • v j.succ = 0 := by
      rw [Fin.sum_univ_succ, hc0, zero_smul, zero_add] at hc
      exact hc
    have hct := Fintype.linearIndependent_iff.mp htail (fun j ↦ c j.succ) hc_tail
    intro i
    refine Fin.cases hc0 hct i

private theorem isPFiliform_finrank_lowerPower {F : Type u} {L : Type v} [Field F]
    [RightLeibnizRing L] [RightLeibnizAlgebra F L] {p : ℕ} (hp : IsPFiliform F L p)
    {i : ℕ} (hi2 : 2 ≤ i) (hiub : i ≤ Module.finrank F L - p + 1) :
    Module.finrank F ↥(lowerPower F L i) = Module.finrank F L - p + 1 - i :=
  hp.2.2.2 i hi2 hiub

private theorem isPFiliform_lowerPower_bot_of_gt {F : Type u} {L : Type v} [Field F]
    [RightLeibnizRing L] [RightLeibnizAlgebra F L] {p : ℕ} (hp : IsPFiliform F L p)
    (hnp : p < Module.finrank F L) :
    lowerPower F L (Module.finrank F L - p + 1) = ⊥ := by
  have : FiniteDimensional F L := hp.1
  have hp_le : p ≤ Module.finrank F L := hp.2.2.1
  have hdim : Module.finrank F ↥(lowerPower F L (Module.finrank F L - p + 1)) = 0 := by
    have h := hp.2.2.2 (Module.finrank F L - p + 1) (by omega) (le_refl _)
    rw [h, Nat.sub_self]
  exact Submodule.finrank_eq_zero.mp hdim

private theorem exists_linearIndependent_extend_fin {F : Type u} {V : Type v} [Field F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] :
    ∀ {k : ℕ} (_hk : k ≤ Module.finrank F V) {m : ℕ} (hm : m ≤ k) (u : Fin m → V),
      LinearIndependent F u →
      ∃ w : Fin k → V, LinearIndependent F w ∧ ∀ i : Fin m, w ⟨i.val, by omega⟩ = u i
  | 0, _, m, hm, u, _ => by
    obtain rfl : m = 0 := by omega
    exact ⟨fun i ↦ Fin.elim0 i, linearIndependent_empty_type, fun i ↦ Fin.elim0 i⟩
  | k + 1, hk, m, hm, u, hu => by
    by_cases hmk : m = k + 1
    · subst hmk
      exact ⟨u, hu, fun _ ↦ rfl⟩
    · have hm' : m ≤ k := by omega
      obtain ⟨w₀, hw₀li, hw₀eq⟩ := exists_linearIndependent_extend_fin (by omega) hm' u hu
      obtain ⟨x, hx⟩ := exists_linearIndependent_snoc_of_lt_finrank hw₀li (by omega)
      refine ⟨Fin.snoc w₀ x, hx, fun i ↦ ?_⟩
      have hi : (⟨i.val, by omega⟩ : Fin (k + 1)) = (⟨i.val, by omega⟩ : Fin k).castSucc := rfl
      rw [hi, Fin.snoc_castSucc, hw₀eq i]

private theorem bracketSubmodule_lowerPower_two_le {F : Type u} {L : Type v} [Field F]
    [RightLeibnizRing L] [RightLeibnizAlgebra F L] {i : ℕ} (hi : 1 ≤ i) :
    RightLeibnizAlgebra.bracketSubmodule F L (lowerPower F L i) (lowerPower F L 2) ≤
      lowerPower F L (i + 2) := by
  have hle := RightLeibnizAlgebra.bracketSubmodule_lowerCentralSeries_le (R := F) (A := L)
    (i - 1) 1
  change RightLeibnizAlgebra.bracketSubmodule F L
      (RightLeibnizAlgebra.lowerCentralSeries F L (i - 1))
      (RightLeibnizAlgebra.lowerCentralSeries F L 1) ≤
    RightLeibnizAlgebra.lowerCentralSeries F L (i + 2 - 1)
  have h2 : i + 2 - 1 = i - 1 + 1 + 1 := by omega
  rw [h2]
  exact hle

/-- Unconditional adapted basis for null-filiform right Leibniz algebras over any field `F`: if
`L` is null-filiform of dimension `n ≥ 1`, there exists a basis `b : Module.Basis (Fin n) F L`
such that `⁅b i, b 0⁆ = b (i + 1)` for `i + 1 < n`, `⁅b i, b j⁆ = 0` for `j ≥ 1`, and
`lowerPower F L k = span{b i | k - 1 ≤ i}` for all `1 ≤ k ≤ n`. -/
theorem exists_nullFiliform_basis {F : Type u} {L : Type v} [Field F] [RightLeibnizRing L]
    [RightLeibnizAlgebra F L] (hnull : IsNullFiliform F L) (hn : 1 ≤ Module.finrank F L) :
    ∃ b : Module.Basis (Fin (Module.finrank F L)) F L,
      (∀ i : Fin (Module.finrank F L), (hi : i.val + 1 < Module.finrank F L) →
        ⁅b i, b ⟨0, by omega⟩⁆ = b ⟨i.val + 1, hi⟩) ∧
      (∀ i j : Fin (Module.finrank F L), 1 ≤ j.val → ⁅b i, b j⁆ = 0) ∧
      (∀ k : ℕ, 1 ≤ k → k ≤ Module.finrank F L →
        lowerPower F L k =
          Submodule.span F {x : L | ∃ i : Fin (Module.finrank F L), k - 1 ≤ i.val ∧ b i = x}) := by
  have : FiniteDimensional F L := hnull.1
  let n := Module.finrank F L
  have hdimL : ∀ i : ℕ, 1 ≤ i → i ≤ n + 1 →
      Module.finrank F ↥(lowerPower F L i) = n + 1 - i := by
    intro i hi1 hiub
    rcases eq_or_lt_of_le hi1 with rfl | hi2
    · rw [lowerPower_one, finrank_top]; omega
    · have hfin := isPFiliform_finrank_lowerPower hnull hi2 (by omega)
      change Module.finrank F ↥(lowerPower F L i) = n - 0 + 1 - i at hfin
      rw [hfin, Nat.sub_zero]
  have hL2_lt : lowerPower F L 2 < ⊤ := by
    rw [lt_top_iff_ne_top]
    intro htop
    have hdim2 := hdimL 2 (by omega) (by omega)
    rw [htop, finrank_top] at hdim2
    omega
  obtain ⟨e₀, _, he₀⟩ := IsConcreteLE.exists_of_lt hL2_lt
  let R₀ : Module.End F L := RightLeibnizAlgebra.rightMul F L e₀
  have hsup_top : lowerPower F L 2 ⊔ (F ∙ e₀) = ⊤ :=
    span_step_eq_of_mem_diff le_top (by rw [finrank_top, hdimL 2 (by omega) (by omega)]; omega)
      Submodule.mem_top he₀
  have hmap_eq : ∀ i : ℕ, 1 ≤ i → i ≤ n →
      (lowerPower F L i).map R₀ = lowerPower F L (i + 1) := by
    intro i hi1 hin
    have hinv : (lowerPower F L i).map R₀ ≤ lowerPower F L (i + 1) := by
      rintro _ ⟨x, hx, rfl⟩
      rw [lowerPower_succ_of_one_le hi1]
      exact RightLeibnizAlgebra.lie_mem_bracketSubmodule hx Submodule.mem_top
    have hstep_le : ∀ j : ℕ, 1 ≤ j → j ≤ n →
        lowerPower F L (j + 1) ≤ (lowerPower F L j).map R₀ ⊔ lowerPower F L (j + 2) := by
      intro j hj1 _
      rw [lowerPower_succ_of_one_le hj1, ← hsup_top, RightLeibnizAlgebra.bracketSubmodule_sup_right]
      refine sup_le ?_ ?_
      · exact le_trans (bracketSubmodule_lowerPower_two_le hj1) le_sup_right
      · rw [RightLeibnizAlgebra.bracketSubmodule_le_iff]
        intro x hx y hy
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy
        rw [RightLeibnizAlgebra.lie_smul]
        exact Submodule.mem_sup_left (Submodule.smul_mem _ c ⟨x, hx, rfl⟩)
    have hdown : ∀ m : ℕ, (hm : m ≤ n) → 1 ≤ n + 1 - m →
        lowerPower F L (n + 1 - m + 1) ≤ (lowerPower F L (n + 1 - m)).map R₀ := by
      intro m
      induction m with
      | zero =>
        intro _ _
        have hbot := isPFiliform_lowerPower_bot_of_gt hnull (by omega)
        have hbot2 : lowerPower F L (n + 1 - 0 + 1) = ⊥ := by
          rw [eq_bot_iff, ← hbot]
          exact lowerPower_antitone (by omega)
        rw [hbot2]
        exact bot_le
      | succ m ih =>
        intro hm1 hge1
        by_cases hm0 : m = 0
        · subst hm0
          have hbot := isPFiliform_lowerPower_bot_of_gt hnull (by omega)
          have hidx : n + 1 - 1 + 1 = n - 0 + 1 := by omega
          rw [hidx, hbot]
          exact bot_le
        · have hprev := ih (by omega) (by omega)
          have hidx1 : n + 1 - (m + 1) + 1 = n + 1 - m := by omega
          have hidx2 : n + 1 - (m + 1) + 2 = n + 1 - m + 1 := by omega
          have hst := hstep_le (n + 1 - (m + 1)) hge1 (by omega)
          rw [hidx1, hidx2] at hst
          refine le_trans hst (sup_le le_rfl (le_trans hprev ?_))
          exact Submodule.map_mono (lowerPower_antitone (by omega))
    refine le_antisymm hinv ?_
    have hres := hdown (n + 1 - i) (by omega) (by omega)
    have hid : n + 1 - (n + 1 - i) = i := by omega
    rw [hid] at hres
    exact hres
  let vec : Fin n → L := fun i ↦ (R₀ ^ i.val) e₀
  have hvec_mem_in : ∀ k : ℕ, (hk : k < n) → vec ⟨k, hk⟩ ∈ lowerPower F L (k + 1) := by
    intro k hk
    induction k with
    | zero =>
      change (R₀ ^ 0) e₀ ∈ lowerPower F L 1
      rw [pow_zero, one_apply_eq_self, lowerPower_one]
      exact Submodule.mem_top
    | succ k ih =>
      have hpow : vec ⟨k + 1, hk⟩ = R₀ (vec ⟨k, by omega⟩) := pow_add_one_apply R₀ k e₀
      rw [hpow, ← hmap_eq (k + 1) (by omega) (by omega)]
      exact Submodule.mem_map_of_mem (ih (by omega))
  have hspan_step : ∀ k : ℕ, (hk : k < n) →
      lowerPower F L (k + 1) = lowerPower F L (k + 2) ⊔ (F ∙ vec ⟨k, hk⟩) := by
    intro k hk
    induction k with
    | zero =>
      change lowerPower F L 1 = lowerPower F L 2 ⊔ (F ∙ (R₀ ^ 0) e₀)
      rw [pow_zero, one_apply_eq_self, lowerPower_one, hsup_top]
    | succ k ih =>
      have hk' : k < n := by omega
      have hprev := ih hk'
      have hmap_prev := congrArg (Submodule.map R₀) hprev
      rw [Submodule.map_sup, Submodule.map_span, Set.image_singleton] at hmap_prev
      rw [hmap_eq (k + 1) (by omega) (by omega)] at hmap_prev
      have hmap2 : (lowerPower F L (k + 2)).map R₀ = lowerPower F L (k + 3) := by
        by_cases hkn : k + 2 ≤ n
        · exact hmap_eq (k + 2) (by omega) hkn
        · have hbot := isPFiliform_lowerPower_bot_of_gt hnull (by omega)
          have hbot' : lowerPower F L (n + 1) = ⊥ := by simpa [n] using hbot
          have hk2eq : k + 2 = n + 1 := by omega
          have hk3eq : k + 3 = n + 1 + 1 := by omega
          have hbot3 : lowerPower F L (n + 1 + 1) = ⊥ := by
            rw [eq_bot_iff, ← hbot']
            exact lowerPower_antitone (by omega)
          rw [hk2eq, hk3eq, hbot', hbot3, Submodule.map_bot]
      rw [hmap2] at hmap_prev
      have hpow : R₀ (vec ⟨k, hk'⟩) = vec ⟨k + 1, hk⟩ := (pow_add_one_apply R₀ k e₀).symm
      rw [hpow] at hmap_prev
      exact hmap_prev
  have hvec_nmem : ∀ k : ℕ, (hk : k < n) → vec ⟨k, hk⟩ ∉ lowerPower F L (k + 2) := by
    intro k hk hmem
    have hsp := hspan_step k hk
    rw [sup_eq_left.mpr ((Submodule.span_singleton_le_iff_mem _ _).mpr hmem)] at hsp
    have hd1 := hdimL (k + 1) (by omega) (by omega)
    have hd2 := hdimL (k + 2) (by omega) (by omega)
    rw [hsp, hd2] at hd1
    omega
  let S : Fin (n + 1) → Submodule F L := fun i ↦ lowerPower F L (i.val + 1)
  have hS_anti : Antitone S := fun _ _ h ↦ lowerPower_antitone (Nat.add_le_add_right h 1)
  have hli : LinearIndependent F vec :=
    linearIndependent_filtration S hS_anti vec fun i ↦
      ⟨hvec_mem_in i.val i.isLt, hvec_nmem i.val i.isLt⟩
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let b : Module.Basis (Fin n) F L :=
    basisOfLinearIndependentOfCardEqFinrank hli (Fintype.card_fin n)
  have hb_coe : ∀ i : Fin n, b i = vec i := fun i ↦ by
    change (basisOfLinearIndependentOfCardEqFinrank hli (Fintype.card_fin n)) i = vec i
    rw [coe_basisOfLinearIndependentOfCardEqFinrank]
  refine ⟨b, ?_, ?_, ?_⟩
  · intro i hi
    rw [hb_coe, hb_coe, hb_coe]
    have h0 : vec ⟨0, by omega⟩ = e₀ := by
      change (R₀ ^ 0) e₀ = e₀
      rw [pow_zero, one_apply_eq_self]
    rw [h0]
    exact (pow_add_one_apply R₀ i.val e₀).symm
  · intro i j hj
    rw [hb_coe, hb_coe]
    have hj1 : vec j ∈ RightLeibnizAlgebra.rightAnnihilator F L := by
      obtain ⟨m, hm⟩ : ∃ m : ℕ, j.val = m + 1 := ⟨j.val - 1, by omega⟩
      have hvec_m : vec j = (R₀ ^ m) ⁅e₀, e₀⁆ := by
        change (R₀ ^ j.val) e₀ = (R₀ ^ m) ⁅e₀, e₀⁆
        rw [hm, pow_succ]
        rfl
      rw [hvec_m]
      clear hm hvec_m
      induction m with
      | zero =>
        rw [pow_zero, one_apply_eq_self]
        exact RightLeibnizAlgebra.lie_self_mem_rightAnnihilator e₀
      | succ m ih =>
        rw [pow_add_one_apply]
        exact RightLeibnizAlgebra.lie_mem_rightAnnihilator_of_mem ih e₀
    exact hj1 (vec i)
  · intro k hk1 hkn
    have hdown : ∀ m : ℕ, (hm : m ≤ n) →
        lowerPower F L (n + 1 - m) =
          Submodule.span F {x : L | ∃ i : Fin n, n - m ≤ i.val ∧ b i = x} := by
      intro m
      induction m with
      | zero =>
        intro _
        have hbot := isPFiliform_lowerPower_bot_of_gt hnull (by omega)
        have heq0 : n + 1 - 0 = n - 0 + 1 := rfl
        rw [heq0, hbot]
        refine Eq.symm (Submodule.span_eq_bot.mpr ?_)
        rintro _ ⟨i, hi, rfl⟩
        omega
      | succ m ih =>
        intro hm1
        have hprev := ih (by omega)
        have hk_lt : n - (m + 1) < n := by omega
        have hsp := hspan_step (n - (m + 1)) hk_lt
        have hidx1 : n - (m + 1) + 1 = n + 1 - (m + 1) := by omega
        have hidx2 : n - (m + 1) + 2 = n + 1 - m := by omega
        rw [hidx1, hidx2, hprev] at hsp
        rw [hsp, ← hb_coe ⟨n - (m + 1), hk_lt⟩]
        refine le_antisymm ?_ ?_
        · refine sup_le (Submodule.span_mono ?_) ?_
          · rintro x ⟨i, hi, rfl⟩
            exact ⟨i, by omega, rfl⟩
          · rw [Submodule.span_singleton_le_iff_mem]
            exact Submodule.subset_span ⟨⟨n - (m + 1), hk_lt⟩, le_rfl, rfl⟩
        · rw [Submodule.span_le]
          rintro x ⟨i, hi, rfl⟩
          rcases eq_or_lt_of_le hi with heq | hgt
          · have hieq : i = ⟨n - (m + 1), hk_lt⟩ := Fin.ext heq.symm
            rw [hieq]
            exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
          · exact Submodule.mem_sup_left (Submodule.subset_span ⟨i, by omega, rfl⟩)
    have hres := hdown (n + 1 - k) (by omega)
    have hid1 : n + 1 - (n + 1 - k) = k := by omega
    have hid2 : n - (n + 1 - k) = k - 1 := by omega
    rw [hid1, hid2] at hres
    exact hres

/-- Sharp adapted basis theorem for $p$-filiform right Leibniz algebras: if `L` is $p$-filiform
of dimension `n` over `F` and `p = 0 ∨ n ≤ p + 2 ∨ Infinite F ∨ n ≤ Nat.card F + p + 1`, then
there exists a basis `b : Module.Basis (Fin n) F L` such that `⁅b i, b 0⁆ = b (i + 1)` whenever
`p ≤ i.val` and `i.val + 1 < n`. -/
theorem exists_pFiliform_adapted_basis {F : Type u} {L : Type v} [Field F] [RightLeibnizRing L]
    [RightLeibnizAlgebra F L] {p : ℕ} (hp : IsPFiliform F L p)
    (hfield : p = 0 ∨ Module.finrank F L ≤ p + 2 ∨ Infinite F ∨
      Module.finrank F L ≤ Nat.card F + p + 1) :
    ∃ b : Module.Basis (Fin (Module.finrank F L)) F L,
      ∀ i : Fin (Module.finrank F L), p ≤ i.val → (hi : i.val + 1 < Module.finrank F L) →
        ⁅b i, b ⟨0, by omega⟩⁆ = b ⟨i.val + 1, hi⟩ := by
  have : FiniteDimensional F L := hp.1
  let n := Module.finrank F L
  rcases eq_or_ne p 0 with rfl | hp0
  · rcases Nat.eq_zero_or_pos n with hn0 | hn1
    · exact ⟨Module.finBasis F L, fun i _ hi ↦ absurd hi (by omega)⟩
    · obtain ⟨b, hchain, _, _⟩ := exists_nullFiliform_basis hp hn1
      exact ⟨b, fun i _ hi ↦ hchain i hi⟩
  · have hple : p ≤ n := hp.2.2.1
    rcases Nat.lt_or_ge (p + 1) n with hgt | hle_p1
    · have hdimL : ∀ i : ℕ, 2 ≤ i → i ≤ n - p + 1 →
          Module.finrank F ↥(lowerPower F L i) = n - p + 1 - i :=
        fun i hi2 hiub ↦ isPFiliform_finrank_lowerPower hp hi2 hiub
      let L2 := lowerPower F L 2
      let V := L ⧸ L2
      let q : L →ₗ[F] V := L2.mkQ
      have hq_dim : Module.finrank F V = p + 1 := by
        have hadd := Submodule.finrank_quotient_add_finrank L2
        have h2 := hdimL 2 (by omega) (by omega)
        change Module.finrank F V + Module.finrank F ↥L2 = Module.finrank F L at hadd
        have hn_eq : Module.finrank F L = n := rfl
        rw [h2, hn_eq] at hadd
        omega
      have : Nontrivial V := Module.nontrivial_of_finrank_pos (by rw [hq_dim]; omega)
      let m := n - p - 1
      have hm_pos : 1 ≤ m := by omega
      have hcard_m : m ≤ 1 ∨ Infinite F ∨ m ≤ Nat.card F := by
        rcases hfield with h | h | h | h
        · exact absurd h hp0
        · exact Or.inl (by omega)
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (by omega))
      let W : Fin m → Submodule F V := fun r ↦
        if hr : r.val = 0 then
          { carrier := {ū : V | ∀ u : L, q u = ū → ∀ x : L, ⁅x, u⁆ ∈ lowerPower F L 3}
            zero_mem' := fun u hu x ↦ by
              have huL2 : u ∈ L2 := (Submodule.Quotient.mk_eq_zero L2).mp hu
              rw [lowerPower_succ_of_one_le (by omega : 1 ≤ 2)]
              have hle := bracketSubmodule_lowerPower_two_le (F := F) (L := L) (i := 1) le_rfl
              rw [lowerPower_one] at hle
              exact hle (RightLeibnizAlgebra.lie_mem_bracketSubmodule Submodule.mem_top huL2)
            add_mem' := by
              intro a b ha hb w hw x
              obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective L2 a
              obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective L2 b
              have hw' : q (w - (u + v)) = 0 := by
                change q w - (q u + q v) = 0
                change q w = q u + q v at hw
                rw [hw, sub_self]
              have hdiff : w - (u + v) ∈ L2 := (Submodule.Quotient.mk_eq_zero L2).mp hw'
              have h0 : ⁅x, w - (u + v)⁆ ∈ lowerPower F L 3 := by
                have hle := bracketSubmodule_lowerPower_two_le (F := F) (L := L) (i := 1) le_rfl
                rw [lowerPower_one] at hle
                exact hle (RightLeibnizAlgebra.lie_mem_bracketSubmodule Submodule.mem_top hdiff)
              have h1 := ha u rfl x
              have h2 := hb v rfl x
              have heq : ⁅x, w⁆ = ⁅x, w - (u + v)⁆ + (⁅x, u⁆ + ⁅x, v⁆) := by
                simp only [RightLeibnizRing.lie_sub, RightLeibnizRing.lie_add]; abel
              rw [heq]
              exact (lowerPower F L 3).add_mem h0 ((lowerPower F L 3).add_mem h1 h2)
            smul_mem' := by
              intro c a ha w hw x
              obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective L2 a
              have hw' : q (w - c • u) = 0 := by
                change q w - c • q u = 0
                change q w = c • q u at hw
                rw [hw, sub_self]
              have hdiff : w - c • u ∈ L2 := (Submodule.Quotient.mk_eq_zero L2).mp hw'
              have h0 : ⁅x, w - c • u⁆ ∈ lowerPower F L 3 := by
                have hle := bracketSubmodule_lowerPower_two_le (F := F) (L := L) (i := 1) le_rfl
                rw [lowerPower_one] at hle
                exact hle (RightLeibnizAlgebra.lie_mem_bracketSubmodule Submodule.mem_top hdiff)
              have h1 := ha u rfl x
              have heq : ⁅x, w⁆ = ⁅x, w - c • u⁆ + c • ⁅x, u⁆ := by
                rw [RightLeibnizRing.lie_sub, RightLeibnizAlgebra.lie_smul, sub_add_cancel]
              rw [heq]
              exact (lowerPower F L 3).add_mem h0 ((lowerPower F L 3).smul_mem c h1) }
        else
          { carrier := {ū : V | ∀ u : L, q u = ū →
              ∀ x ∈ lowerPower F L (r.val + 1), ⁅x, u⁆ ∈ lowerPower F L (r.val + 3)}
            zero_mem' := fun u hu x hx ↦ by
              have huL2 : u ∈ L2 := (Submodule.Quotient.mk_eq_zero L2).mp hu
              exact (bracketSubmodule_lowerPower_two_le (F := F) (L := L) (i := r.val + 1)
                (by omega)) (RightLeibnizAlgebra.lie_mem_bracketSubmodule hx huL2)
            add_mem' := by
              intro a b ha hb w hw x hx
              obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective L2 a
              obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective L2 b
              have hw' : q (w - (u + v)) = 0 := by
                change q w - (q u + q v) = 0
                change q w = q u + q v at hw
                rw [hw, sub_self]
              have hdiff : w - (u + v) ∈ L2 := (Submodule.Quotient.mk_eq_zero L2).mp hw'
              have h0 : ⁅x, w - (u + v)⁆ ∈ lowerPower F L (r.val + 3) :=
                (bracketSubmodule_lowerPower_two_le (F := F) (L := L) (i := r.val + 1)
                  (by omega)) (RightLeibnizAlgebra.lie_mem_bracketSubmodule hx hdiff)
              have h1 := ha u rfl x hx
              have h2 := hb v rfl x hx
              have heq : ⁅x, w⁆ = ⁅x, w - (u + v)⁆ + (⁅x, u⁆ + ⁅x, v⁆) := by
                simp only [RightLeibnizRing.lie_sub, RightLeibnizRing.lie_add]; abel
              rw [heq]
              exact (lowerPower F L (r.val + 3)).add_mem h0
                ((lowerPower F L (r.val + 3)).add_mem h1 h2)
            smul_mem' := by
              intro c a ha w hw x hx
              obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective L2 a
              have hw' : q (w - c • u) = 0 := by
                change q w - c • q u = 0
                change q w = c • q u at hw
                rw [hw, sub_self]
              have hdiff : w - c • u ∈ L2 := (Submodule.Quotient.mk_eq_zero L2).mp hw'
              have h0 : ⁅x, w - c • u⁆ ∈ lowerPower F L (r.val + 3) :=
                (bracketSubmodule_lowerPower_two_le (F := F) (L := L) (i := r.val + 1)
                  (by omega)) (RightLeibnizAlgebra.lie_mem_bracketSubmodule hx hdiff)
              have h1 := ha u rfl x hx
              have heq : ⁅x, w⁆ = ⁅x, w - c • u⁆ + c • ⁅x, u⁆ := by
                rw [RightLeibnizRing.lie_sub, RightLeibnizAlgebra.lie_smul, sub_add_cancel]
              rw [heq]
              exact (lowerPower F L (r.val + 3)).add_mem h0
                ((lowerPower F L (r.val + 3)).smul_mem c h1) }
      have hW_lt : ∀ r : Fin m, W r < ⊤ := by
        intro r
        rw [lt_top_iff_ne_top]
        intro htop
        by_cases hr0 : r.val = 0
        · have hL23 : lowerPower F L 2 ≤ lowerPower F L 3 := by
            rw [lowerPower_succ_of_one_le (by omega : 1 ≤ 1), lowerPower_one,
              RightLeibnizAlgebra.bracketSubmodule_le_iff]
            intro x _ u _
            have huW : q u ∈ W r := htop ▸ Submodule.mem_top
            simp only [W, hr0, ↓reduceDIte] at huW
            exact huW u rfl x
          have hd2 := hdimL 2 (by omega) (by omega)
          have hd3 := hdimL 3 (by omega) (by omega)
          have hm23 := Submodule.finrank_mono hL23
          change Module.finrank F ↥(lowerPower F L 2) ≤ Module.finrank F ↥(lowerPower F L 3) at hm23
          rw [hd2, hd3] at hm23
          omega
        · have hLrr : lowerPower F L (r.val + 2) ≤ lowerPower F L (r.val + 3) := by
            rw [lowerPower_succ_of_one_le (by omega : 1 ≤ r.val + 1),
              RightLeibnizAlgebra.bracketSubmodule_le_iff]
            intro x hx u _
            have huW : q u ∈ W r := htop ▸ Submodule.mem_top
            simp only [W, hr0, ↓reduceDIte] at huW
            exact huW u rfl x hx
          have hdr1 := hdimL (r.val + 2) (by omega) (by omega)
          have hdr2 := hdimL (r.val + 3) (by omega) (by omega)
          have hmr := Submodule.finrank_mono hLrr
          change Module.finrank F ↥(lowerPower F L (r.val + 2)) ≤
            Module.finrank F ↥(lowerPower F L (r.val + 3)) at hmr
          rw [hdr1, hdr2] at hmr
          omega
      obtain ⟨ē₀, hē₀⟩ := exists_notMem_iUnion_submodules W hW_lt hcard_m
      obtain ⟨e₀, rfl⟩ := Submodule.Quotient.mk_surjective L2 ē₀
      have h0mem : q e₀ ∉ W ⟨0, hm_pos⟩ := hē₀ ⟨0, hm_pos⟩
      simp only [W, ↓reduceDIte, Submodule.mem_mk, AddSubmonoid.mem_mk,
        AddSubsemigroup.mem_mk, Set.mem_ofPred_eq, not_forall] at h0mem
      obtain ⟨u₀, hu₀q, w₀, hw₀L3⟩ := h0mem
      have hu₀diff : u₀ - e₀ ∈ L2 := by
        rw [← Submodule.Quotient.mk_eq_zero]
        change q u₀ - q e₀ = 0
        rw [hu₀q, sub_self]
      have hw₀e₀ : ⁅w₀, e₀⁆ ∉ lowerPower F L 3 := by
        intro hmem
        have hdiff_mem : ⁅w₀, u₀ - e₀⁆ ∈ lowerPower F L 3 :=
          (bracketSubmodule_lowerPower_two_le (F := F) (L := L) (i := 1) le_rfl)
            (RightLeibnizAlgebra.lie_mem_bracketSubmodule Submodule.mem_top hu₀diff)
        have hu₀_mem : ⁅w₀, u₀⁆ ∈ lowerPower F L 3 := by
          have hsum := (lowerPower F L 3).add_mem hdiff_mem hmem
          rw [← RightLeibnizRing.lie_add, sub_add_cancel] at hsum
          exact hsum
        exact hw₀L3 hu₀_mem
      have hq_e₀_ne0 : q e₀ ≠ 0 := by
        intro h0
        have he₀L2 : e₀ ∈ L2 := (Submodule.Quotient.mk_eq_zero L2).mp h0
        have h3 : ⁅w₀, e₀⁆ ∈ lowerPower F L 3 :=
          (bracketSubmodule_lowerPower_two_le (F := F) (L := L) (i := 1) le_rfl)
            (RightLeibnizAlgebra.lie_mem_bracketSubmodule Submodule.mem_top he₀L2)
        exact hw₀e₀ h3
      have hep_exists : ∃ e_p : L, LinearIndependent F ![q e₀, q e_p] ∧
          ⁅e_p, e₀⁆ ∉ lowerPower F L 3 := by
        by_cases hli0 : LinearIndependent F ![q e₀, q w₀]
        · exact ⟨w₀, hli0, hw₀e₀⟩
        · have hw₀_span : q w₀ ∈ F ∙ q e₀ := by
            rw [Fintype.linearIndependent_iff] at hli0
            push Not at hli0
            obtain ⟨c, hc0, hne⟩ := hli0
            rw [Fin.sum_univ_two] at hc0
            have hc1 : c 1 ≠ 0 := by
              intro h1
              rw [h1, zero_smul, add_zero] at hc0
              have hc00 : c 0 = 0 := (smul_eq_zero.mp hc0).resolve_right hq_e₀_ne0
              obtain ⟨i, hi⟩ := hne
              fin_cases i <;> exact hi (by simp [hc00, h1])
            have hcol : q w₀ = (-(c 1)⁻¹ * c 0) • q e₀ := by
              have h1 := eq_neg_of_add_eq_zero_right hc0
              have h2 := congrArg (fun z ↦ (c 1)⁻¹ • z) h1
              simp only [smul_smul, inv_mul_cancel₀ hc1, one_smul, smul_neg] at h2
              simpa [neg_mul] using h2
            rw [hcol]
            exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
          obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hw₀_span
          have he₀e₀ : ⁅e₀, e₀⁆ ∉ lowerPower F L 3 := by
            intro hmem
            have hw₀diff : w₀ - c • e₀ ∈ L2 := by
              rw [← Submodule.Quotient.mk_eq_zero]
              change q w₀ - c • q e₀ = 0
              rw [hc, sub_self]
            have h1 : ⁅w₀ - c • e₀, e₀⁆ ∈ lowerPower F L 3 := by
              rw [lowerPower_succ_of_one_le (by omega : 1 ≤ 2)]
              exact RightLeibnizAlgebra.lie_mem_bracketSubmodule hw₀diff Submodule.mem_top
            have h2 : ⁅w₀, e₀⁆ ∈ lowerPower F L 3 := by
              have hsum := (lowerPower F L 3).add_mem h1 ((lowerPower F L 3).smul_mem c hmem)
              rw [← RightLeibnizAlgebra.smul_lie, ← RightLeibnizRing.add_lie,
                sub_add_cancel] at hsum
              exact hsum
            exact hw₀e₀ h2
          obtain ⟨ybar, hybar⟩ := exists_linearIndependent_pair_of_one_lt_finrank
            (by rw [hq_dim]; omega) hq_e₀_ne0
          obtain ⟨y, hyq⟩ := Submodule.Quotient.mk_surjective L2 ybar
          have hybar' : LinearIndependent F ![q e₀, q y] := by
            have hqy : q y = ybar := hyq
            rwa [hqy]
          by_cases hy3 : ⁅y, e₀⁆ ∈ lowerPower F L 3
          · refine ⟨e₀ + y, ?_, ?_⟩
            · rw [map_add, Fintype.linearIndependent_iff]
              intro a ha
              rw [Fin.sum_univ_two] at ha
              simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at ha
              have ha' : (a 0 + a 1) • q e₀ + a 1 • q y = 0 := by
                rw [smul_add, ← add_assoc, ← add_smul] at ha
                exact ha
              have ha0 := Fintype.linearIndependent_iff.mp hybar'
                ![a 0 + a 1, a 1] (by simpa [Fin.sum_univ_two] using ha')
              have ha1 : a 1 = 0 := by simpa using ha0 1
              have ha00 : a 0 = 0 := by
                have := ha0 0
                simp only [Matrix.cons_val_zero, ha1, add_zero] at this
                exact this
              intro i; fin_cases i <;> assumption
            · intro hmem
              have h0 : ⁅e₀, e₀⁆ ∈ lowerPower F L 3 := by
                have hdiff := (lowerPower F L 3).sub_mem hmem hy3
                rwa [RightLeibnizRing.add_lie, add_sub_cancel_right] at hdiff
              exact he₀e₀ h0
          · exact ⟨y, hybar', hy3⟩
      obtain ⟨e_p, hli_pair, he_p3⟩ := hep_exists
      have hq_ext := exists_linearIndependent_extend_fin (by rw [hq_dim]) (by omega : 2 ≤ p + 1)
        ![q e₀, q e_p] hli_pair
      obtain ⟨wbar, hwbar_li, hwbar_eq⟩ := hq_ext
      have hwbar_surj : ∀ i : Fin (p + 1), ∃ x : L, q x = wbar i :=
        fun i ↦ Submodule.Quotient.mk_surjective L2 (wbar i)
      choose w_lift hw_lift using hwbar_surj
      let R₀ : Module.End F L := RightLeibnizAlgebra.rightMul F L e₀
      let v : Fin n → L := fun i ↦
        if hi0 : i.val = 0 then e₀
        else if hip : i.val < p then w_lift ⟨i.val + 1, by omega⟩
        else (R₀ ^ (i.val - p)) e_p
      have hv0 : v ⟨0, by omega⟩ = e₀ := by simp [v]
      have hvp : v ⟨p, by omega⟩ = e_p := by
        simp [v, hp0, pow_zero, one_apply_eq_self]
      have hv_chain_idx : ∀ k : ℕ, (hk : k < n - p) →
          v ⟨p + k, by omega⟩ ∈ lowerPower F L (k + 1) ∧
          v ⟨p + k, by omega⟩ ∉ lowerPower F L (k + 2) := by
        intro k hk
        induction k with
        | zero =>
          have hpk : v ⟨p + 0, by omega⟩ = e_p := by simpa using hvp
          rw [hpk, zero_add, lowerPower_one]
          refine ⟨Submodule.mem_top, fun hmem ↦ ?_⟩
          have hq0 : q e_p = 0 := (Submodule.Quotient.mk_eq_zero L2).mpr hmem
          have hli0 := hli_pair.ne_zero 1
          exact hli0 (by simpa using hq0)
        | succ k ih =>
          obtain ⟨hk1, hk2⟩ := ih (by omega)
          have hpk1 : p + (k + 1) < n := by omega
          have hpk0 : p + k < n := by omega
          have hv_eq : v ⟨p + (k + 1), hpk1⟩ = R₀ (v ⟨p + k, hpk0⟩) := by
            have h1 : p + (k + 1) ≠ 0 := by omega
            have h2 : ¬ (p + (k + 1) < p) := by omega
            have h3 : p + k ≠ 0 := by omega
            have h4 : ¬ (p + k < p) := by omega
            simp only [v, h1, ↓reduceDIte, h2, h3, h4]
            have hsub1 : p + (k + 1) - p = k + 1 := by omega
            have hsub2 : p + k - p = k := by omega
            rw [hsub1, hsub2]
            exact pow_add_one_apply R₀ k e_p
          have hmem : v ⟨p + (k + 1), hpk1⟩ ∈ lowerPower F L (k + 2) := by
            rw [hv_eq, lowerPower_succ_of_one_le (by omega : 1 ≤ k + 1)]
            exact RightLeibnizAlgebra.lie_mem_bracketSubmodule hk1 Submodule.mem_top
          refine ⟨hmem, ?_⟩
          rcases eq_or_lt_of_le (Nat.zero_le k) with hkz | hkpos
          · obtain rfl : k = 0 := hkz.symm
            have hpk : v ⟨p + 0, by omega⟩ = e_p := by simpa using hvp
            rw [hv_eq, hpk]
            exact he_p3
          · have hr_lt : k < m := by omega
            have hr0 : (⟨k, hr_lt⟩ : Fin m).val ≠ 0 := by
              change k ≠ 0; omega
            have hrmem : q e₀ ∉ W ⟨k, hr_lt⟩ := hē₀ ⟨k, hr_lt⟩
            simp only [W, hr0, ↓reduceDIte, Submodule.mem_mk, AddSubmonoid.mem_mk,
              AddSubsemigroup.mem_mk, Set.mem_ofPred_eq, not_forall] at hrmem
            obtain ⟨u, huq, x, hxL, hx3⟩ := hrmem
            have hu_diff : u - e₀ ∈ L2 := by
              rw [← Submodule.Quotient.mk_eq_zero]
              change q u - q e₀ = 0
              rw [huq, sub_self]
            have hxe₀ : ⁅x, e₀⁆ ∉ lowerPower F L (k + 3) := by
              intro hx_mem
              have hdiff_mem : ⁅x, u - e₀⁆ ∈ lowerPower F L (k + 3) :=
                (bracketSubmodule_lowerPower_two_le (F := F) (L := L) (i := k + 1) (by omega))
                  (RightLeibnizAlgebra.lie_mem_bracketSubmodule hxL hu_diff)
              have hu_mem : ⁅x, u⁆ ∈ lowerPower F L (k + 3) := by
                have hsum := (lowerPower F L (k + 3)).add_mem hdiff_mem hx_mem
                rw [← RightLeibnizRing.lie_add, sub_add_cancel] at hsum
                exact hsum
              exact hx3 hu_mem
            have hsp : lowerPower F L (k + 2) ⊔ (F ∙ v ⟨p + k, hpk0⟩) =
                lowerPower F L (k + 1) :=
              span_step_eq_of_mem_diff (lowerPower_antitone (by omega))
                (by rw [hdimL (k + 1) (by omega) (by omega), hdimL (k + 2) (by omega) (by omega)];
                    omega)
                hk1 hk2
            have hx_decomp : x ∈ lowerPower F L (k + 2) ⊔ (F ∙ v ⟨p + k, hpk0⟩) :=
              hsp ▸ hxL
            obtain ⟨y, hy, z, hz, hyzx⟩ := Submodule.mem_sup.mp hx_decomp
            obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hz
            have hy3 : ⁅y, e₀⁆ ∈ lowerPower F L (k + 3) := by
              rw [lowerPower_succ_of_one_le (by omega : 1 ≤ k + 2)]
              exact RightLeibnizAlgebra.lie_mem_bracketSubmodule hy Submodule.mem_top
            intro hv3
            have hcv3 : c • R₀ (v ⟨p + k, hpk0⟩) ∈ lowerPower F L (k + 3) := by
              rw [← hv_eq]
              exact (lowerPower F L (k + 3)).smul_mem c hv3
            have hx3' : ⁅x, e₀⁆ ∈ lowerPower F L (k + 3) := by
              rw [← hyzx, RightLeibnizRing.add_lie, RightLeibnizAlgebra.smul_lie]
              exact (lowerPower F L (k + 3)).add_mem hy3 hcv3
            exact hxe₀ hx3'
      have hv_li : LinearIndependent F v := by
        rw [Fintype.linearIndependent_iff]
        intro c hc
        let idxQ : Fin (p + 1) → Fin n := fun j ↦
          if hj0 : j.val = 0 then ⟨0, by omega⟩
          else if hj1 : j.val = 1 then ⟨p, by omega⟩
          else ⟨j.val - 1, by omega⟩
        have hq_idx : ∀ j : Fin (p + 1), q (v (idxQ j)) = wbar j := by
          intro j
          by_cases hj0 : j.val = 0
          · have hj_eq : j = 0 := Fin.ext hj0
            subst hj_eq
            simp only [idxQ, Fin.val_zero, ↓reduceDIte, hv0]
            simpa using (hwbar_eq 0).symm
          · by_cases hj1 : j.val = 1
            · have hj_eq : j = ⟨1, by omega⟩ := Fin.ext hj1
              rw [hj_eq]
              have hidx1 : idxQ ⟨1, by omega⟩ = ⟨p, by omega⟩ := by
                apply Fin.ext
                change (if h0 : (⟨1, by omega⟩ : Fin (p + 1)).val = 0 then (⟨0, by omega⟩ : Fin n)
                  else if h1 : (⟨1, by omega⟩ : Fin (p + 1)).val = 1 then ⟨p, by omega⟩
                  else ⟨(⟨1, by omega⟩ : Fin (p + 1)).val - 1, by omega⟩).val = p
                simp
              rw [hidx1, hvp]
              simpa using (hwbar_eq 1).symm
            · have hsub0 : j.val - 1 ≠ 0 := by omega
              have hsubp : j.val - 1 < p := by omega
              simp only [idxQ, hj0, ↓reduceDIte, hj1, v, hsub0, hsubp]
              have hadd1 : j.val - 1 + 1 = j.val := by omega
              have hj' : (⟨j.val - 1 + 1, by omega⟩ : Fin (p + 1)) = j := Fin.ext hadd1
              rw [hj', hw_lift j]
        have hq_tail : ∀ i : Fin n, p < i.val → q (v i) = 0 := by
          intro i hi
          have hklt : i.val - p < n - p := by omega
          have hpk_lt : p + (i.val - p) < n := by omega
          have hmem : v ⟨p + (i.val - p), hpk_lt⟩ ∈ lowerPower F L (i.val - p + 1) :=
            (hv_chain_idx (i.val - p) hklt).1
          have hi_eq : (⟨p + (i.val - p), hpk_lt⟩ : Fin n) = i := Fin.ext (by
            change p + (i.val - p) = i.val; omega)
          rw [hi_eq] at hmem
          exact (Submodule.Quotient.mk_eq_zero L2).mpr
            (lowerPower_antitone (by omega : 2 ≤ i.val - p + 1) hmem)
        have hq_zero_all : ∀ j : Fin (p + 1), c (idxQ j) = 0 := by
          have hq_sum : q (∑ i : Fin n, c i • v i) = 0 := by rw [hc, map_zero]
          rw [map_sum] at hq_sum
          simp only [map_smul] at hq_sum
          have hidxQ_val : ∀ a : Fin (p + 1),
              (idxQ a).val = if a.val = 0 then 0 else if a.val = 1 then p else a.val - 1 := by
            intro a
            dsimp only [idxQ]
            split_ifs <;> rfl
          have hidxQ_inj : Function.Injective idxQ := by
            intro a b hab
            have hv := congrArg Fin.val hab
            rw [hidxQ_val a, hidxQ_val b] at hv
            split_ifs at hv <;> apply Fin.ext <;> omega
          have hq_split : (∑ j : Fin (p + 1), c (idxQ j) • wbar j) =
              ∑ i : Fin n, c i • q (v i) := by
            let f_inj : Fin (p + 1) ↪ Fin n := ⟨idxQ, hidxQ_inj⟩
            have hsub_eq : (Finset.univ.map f_inj) =
                Finset.univ.filter (fun i : Fin n ↦ i.val ≤ p) := by
              ext i
              simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_filter, f_inj,
                Function.Embedding.coeFn_mk]
              constructor
              · rintro ⟨j, rfl⟩
                rw [hidxQ_val j]
                split_ifs <;> omega
              · intro hi
                by_cases hi0 : i.val = 0
                · exact ⟨0, Fin.ext (by rw [hidxQ_val]; simp [hi0])⟩
                · by_cases hip : i.val = p
                  · refine ⟨⟨1, by omega⟩, Fin.ext ?_⟩
                    rw [hidxQ_val]; simp [hip]
                  · refine ⟨⟨i.val + 1, by omega⟩, Fin.ext ?_⟩
                    rw [hidxQ_val]
                    have h1 : (⟨i.val + 1, by omega⟩ : Fin (p + 1)).val ≠ 0 := by
                      change i.val + 1 ≠ 0; omega
                    have h2 : (⟨i.val + 1, by omega⟩ : Fin (p + 1)).val ≠ 1 := by
                      change i.val + 1 ≠ 1; omega
                    simp only [h1, ↓reduceIte, h2]
                    change i.val + 1 - 1 = i.val; omega
            have hother : ∀ i ∈ (Finset.univ : Finset (Fin n)),
                i ∉ Finset.univ.map f_inj → c i • q (v i) = 0 := by
              intro i _ hi
              rw [hsub_eq, Finset.mem_filter, not_and] at hi
              have hgtp : p < i.val := by have := hi (Finset.mem_univ i); omega
              rw [hq_tail i hgtp, smul_zero]
            rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map f_inj)) hother,
              Finset.sum_map]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            dsimp only [f_inj, Function.Embedding.coeFn_mk]
            rw [hq_idx j]
          rw [← hq_split] at hq_sum
          exact Fintype.linearIndependent_iff.mp hwbar_li (fun j ↦ c (idxQ j)) hq_sum
        have hc_le_p : ∀ i : Fin n, i.val ≤ p → c i = 0 := by
          intro i hi
          by_cases hi0 : i.val = 0
          · have hieq : i = idxQ 0 := Fin.ext (by simp [idxQ, hi0])
            rw [hieq]; exact hq_zero_all 0
          · by_cases hip : i.val = p
            · have hieq : i = idxQ ⟨1, by omega⟩ := Fin.ext (by simp [idxQ, hip])
              rw [hieq]; exact hq_zero_all ⟨1, by omega⟩
            · have hieq : i = idxQ ⟨i.val + 1, by omega⟩ := by
                apply Fin.ext
                have h1 : (⟨i.val + 1, by omega⟩ : Fin (p + 1)).val ≠ 0 := by
                  change i.val + 1 ≠ 0; omega
                have h2 : (⟨i.val + 1, by omega⟩ : Fin (p + 1)).val ≠ 1 := by
                  change i.val + 1 ≠ 1; omega
                simp only [idxQ, h1, ↓reduceDIte, h2]
                change i.val = i.val + 1 - 1
                omega
              rw [hieq]; exact hq_zero_all ⟨i.val + 1, by omega⟩
        have hc_ge_p : ∀ k : ℕ, (hk : k < n - p) → c ⟨p + k, by omega⟩ = 0 := by
          intro k
          induction k using Nat.strong_induction_on with
          | ind k ih =>
            intro hk
            by_cases hk0 : k = 0
            · subst hk0
              exact hc_le_p ⟨p + 0, by omega⟩ (by change p + 0 ≤ p; omega)
            · have hprefix : ∀ i : Fin n, i.val < p + k → c i = 0 := by
                intro i hi
                rcases le_or_gt i.val p with hip | hgtp
                · exact hc_le_p i hip
                · have hsub_lt : i.val - p < k := by omega
                  have hsub_ub : i.val - p < n - p := by omega
                  have hpi_lt : p + (i.val - p) < n := by omega
                  have hieq : i = ⟨p + (i.val - p), hpi_lt⟩ := Fin.ext (by
                    change i.val = p + (i.val - p); omega)
                  rw [hieq]
                  exact ih (i.val - p) hsub_lt hsub_ub
              have htail_mem :
                  (∑ i : Fin n with p + k < i.val, c i • v i) ∈ lowerPower F L (k + 2) := by
                refine Submodule.sum_mem _ fun i hi ↦ Submodule.smul_mem _ _ ?_
                have hgt_pk : p + k < i.val := (Finset.mem_filter.mp hi).2
                have hklt : i.val - p < n - p := by omega
                have hpi_lt : p + (i.val - p) < n := by omega
                have hmem := (hv_chain_idx (i.val - p) hklt).1
                have hieq : (⟨p + (i.val - p), hpi_lt⟩ : Fin n) = i := Fin.ext (by
                  change p + (i.val - p) = i.val; omega)
                rw [hieq] at hmem
                exact lowerPower_antitone (by omega : k + 2 ≤ i.val - p + 1) hmem
              have hpk_lt : p + k < n := by omega
              have hsplit : c ⟨p + k, hpk_lt⟩ • v ⟨p + k, hpk_lt⟩ +
                  ∑ i : Fin n with p + k < i.val, c i • v i = 0 := by
                have hsum_all : ∑ i : Fin n, c i • v i =
                    c ⟨p + k, hpk_lt⟩ • v ⟨p + k, hpk_lt⟩ +
                      ∑ i : Fin n with p + k < i.val, c i • v i := by
                  have hpart : ∀ i ∈ Finset.univ.erase (⟨p + k, hpk_lt⟩ : Fin n),
                      i ∉ Finset.univ.filter (fun j : Fin n ↦ p + k < j.val) →
                      c i • v i = 0 := by
                    intro i hi hnf
                    have hne : i ≠ ⟨p + k, hpk_lt⟩ := (Finset.mem_erase.mp hi).1
                    rw [Finset.mem_filter, not_and] at hnf
                    have hle_pk : i.val ≤ p + k := by
                      have := hnf (Finset.mem_univ i); omega
                    have hlt_pk : i.val < p + k := by
                      rcases eq_or_lt_of_le hle_pk with heq | hlt
                      · exact absurd (Fin.ext heq) hne
                      · exact hlt
                    rw [hprefix i hlt_pk, zero_smul]
                  rw [← Finset.add_sum_erase Finset.univ (fun i ↦ c i • v i)
                    (Finset.mem_univ ⟨p + k, hpk_lt⟩)]
                  congr 1
                  refine (Finset.sum_subset ?_ hpart).symm
                  intro i hi
                  rw [Finset.mem_filter] at hi
                  refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ i⟩
                  intro heq
                  have hv_eq := congrArg Fin.val heq
                  change i.val = p + k at hv_eq
                  omega
                rw [← hsum_all, hc]
              by_contra hck0
              have heq_neg :
                  v ⟨p + k, hpk_lt⟩ =
                    -(c ⟨p + k, hpk_lt⟩)⁻¹ • ∑ i : Fin n with p + k < i.val, c i • v i := by
                have h1 := eq_neg_of_add_eq_zero_left hsplit
                have h2 := congrArg (fun z ↦ (c ⟨p + k, hpk_lt⟩)⁻¹ • z) h1
                simpa [smul_smul, inv_mul_cancel₀ hck0, one_smul] using h2
              have hv_mem : v ⟨p + k, hpk_lt⟩ ∈ lowerPower F L (k + 2) := by
                rw [heq_neg]
                exact (lowerPower F L (k + 2)).smul_mem _ htail_mem
              exact (hv_chain_idx k hk).2 hv_mem
        intro i
        rcases le_or_gt i.val p with hip | hgtp
        · exact hc_le_p i hip
        · have hklt : i.val - p < n - p := by omega
          have hpi_lt : p + (i.val - p) < n := by omega
          have hieq : i = ⟨p + (i.val - p), hpi_lt⟩ := Fin.ext (by
            change i.val = p + (i.val - p); omega)
          rw [hieq]
          exact hc_ge_p (i.val - p) hklt
      have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
      let b : Module.Basis (Fin n) F L :=
        basisOfLinearIndependentOfCardEqFinrank hv_li (Fintype.card_fin n)
      have hb_coe : ∀ i : Fin n, b i = v i := fun i ↦ by
        change (basisOfLinearIndependentOfCardEqFinrank hv_li (Fintype.card_fin n)) i = v i
        rw [coe_basisOfLinearIndependentOfCardEqFinrank]
      refine ⟨b, fun i hip hi ↦ ?_⟩
      rw [hb_coe, hb_coe, hb_coe, hv0]
      have h1 : ¬ (i.val = 0) := by omega
      have h2 : ¬ (i.val < p) := by omega
      have h3 : ¬ (i.val + 1 = 0) := by omega
      have h4 : ¬ (i.val + 1 < p) := by omega
      simp only [v, h1, ↓reduceDIte, h2, h3, h4]
      have hsub : i.val + 1 - p = (i.val - p) + 1 := by omega
      rw [hsub]
      exact (pow_add_one_apply R₀ (i.val - p) e_p).symm
    · exact ⟨Module.finBasis F L, fun i hi hi1 ↦ absurd hi1 (by omega)⟩

/-- Over any infinite field, every $p$-filiform right Leibniz algebra admits an adapted basis
satisfying `⁅b i, b 0⁆ = b (i + 1)` for `p ≤ i` and `i + 1 < dim L`. -/
theorem exists_pFiliform_adapted_basis_of_infinite {F : Type u} {L : Type v} [Field F]
    [Infinite F] [RightLeibnizRing L] [RightLeibnizAlgebra F L] {p : ℕ}
    (hp : IsPFiliform F L p) :
    ∃ b : Module.Basis (Fin (Module.finrank F L)) F L,
      ∀ i : Fin (Module.finrank F L), p ≤ i.val → (hi : i.val + 1 < Module.finrank F L) →
        ⁅b i, b ⟨0, by omega⟩⁆ = b ⟨i.val + 1, hi⟩ :=
  exists_pFiliform_adapted_basis hp (Or.inr (Or.inr (Or.inl ‹Infinite F›)))

end PFiliformBases

/-! ### 2. Null-filiform algebras: unique maximal abelian subalgebra and ideal -/

section NullFiliformMaximality

private theorem finset_sum_lie {L : Type v} [RightLeibnizRing L]
    {ι : Type*} (s : Finset ι) (f : ι → L) (y : L) :
    ⁅∑ i ∈ s, f i, y⁆ = ∑ i ∈ s, ⁅f i, y⁆ := by
  classical
  induction s using Finset.induction with
  | empty => simp [RightLeibnizRing.zero_lie]
  | @insert a s ha ih => simp [Finset.sum_insert ha, RightLeibnizRing.add_lie, ih]

private theorem finset_lie_sum {L : Type v} [RightLeibnizRing L]
    {ι : Type*} (x : L) (s : Finset ι) (f : ι → L) :
    ⁅x, ∑ i ∈ s, f i⁆ = ∑ i ∈ s, ⁅x, f i⁆ := by
  classical
  induction s using Finset.induction with
  | empty => simp [RightLeibnizRing.lie_zero]
  | @insert a s ha ih => simp [Finset.sum_insert ha, RightLeibnizRing.lie_add, ih]

/-- For a null-filiform right Leibniz algebra `L` of dimension `n ≥ 2` over any field, the
derived ideal `L^2` is abelian of dimension `n - 1`. -/
theorem nullFiliform_derivedIdeal_isAbelian_and_finrank {F : Type u} {L : Type v} [Field F]
    [RightLeibnizRing L] [RightLeibnizAlgebra F L]
    (hnull : IsNullFiliform F L) (hn2 : 2 ≤ Module.finrank F L) :
    (derivedIdeal F L).IsAbelian ∧
      Module.finrank F ↥(derivedIdeal F L).toSubmodule = Module.finrank F L - 1 := by
  have : FiniteDimensional F L := hnull.1
  obtain ⟨b, _, hzero, hspan⟩ := exists_nullFiliform_basis hnull (by omega)
  have hL2 : (derivedIdeal F L).toSubmodule =
      Submodule.span F
        {x : L | ∃ i : Fin (Module.finrank F L), 1 ≤ i.val ∧ b i = x} := by
    rw [derivedIdeal_toSubmodule, ← lowerPower_two]
    exact hspan 2 (by omega) hn2
  refine ⟨?_, ?_⟩
  · rw [Ideal.isAbelian_iff]
    intro x hx y hy
    rw [← Ideal.mem_toSubmodule, hL2] at hy
    refine Submodule.span_induction (p := fun z _ ↦ ⁅x, z⁆ = 0) ?_ ?_ ?_ ?_ hy
    · rintro z ⟨j, hj, rfl⟩
      have hxsum : x = ∑ i : Fin (Module.finrank F L), (b.repr x i) • b i := (b.sum_repr x).symm
      rw [hxsum, finset_sum_lie]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [RightLeibnizAlgebra.smul_lie, hzero i j hj, smul_zero]
    · rw [RightLeibnizRing.lie_zero]
    · intro u v _ _ hu hv; rw [RightLeibnizRing.lie_add, hu, hv, add_zero]
    · intro c u _ hu; rw [RightLeibnizAlgebra.lie_smul, hu, smul_zero]
  · have h2 := hnull.2.2.2 2 (le_refl 2) (by omega)
    rw [lowerPower_two, ← derivedIdeal_toSubmodule] at h2
    rw [h2]; omega

/-- Over any field, `L^2 = derivedIdeal F L` is the unique abelian subalgebra of dimension
`n - 1` in any `n`-dimensional (`n ≥ 2`) null-filiform right Leibniz algebra. -/
theorem nullFiliform_unique_max_abelian_subalgebra {F : Type u} {L : Type v} [Field F]
    [RightLeibnizRing L] [RightLeibnizAlgebra F L]
    (hnull : IsNullFiliform F L) (hn2 : 2 ≤ Module.finrank F L)
    {A : Subalgebra F L} (hAab : A.IsAbelian)
    (hAdim : Module.finrank F ↥A.toSubmodule = Module.finrank F L - 1) :
    A = (derivedIdeal F L).toSubalgebra := by
  have : FiniteDimensional F L := hnull.1
  obtain ⟨b, hchain, hzero, hspan⟩ := exists_nullFiliform_basis hnull (by omega)
  have hL2 : (derivedIdeal F L).toSubmodule =
      Submodule.span F
        {x : L | ∃ i : Fin (Module.finrank F L), 1 ≤ i.val ∧ b i = x} := by
    rw [derivedIdeal_toSubmodule, ← lowerPower_two]
    exact hspan 2 (by omega) hn2
  have hL2_dim : Module.finrank F ↥(derivedIdeal F L).toSubmodule = Module.finrank F L - 1 :=
    (nullFiliform_derivedIdeal_isAbelian_and_finrank hnull hn2).2
  suffices hsub : A.toSubmodule ≤ (derivedIdeal F L).toSubmodule by
    apply Subalgebra.toSubmodule_injective
    have heq := Submodule.eq_of_le_of_finrank_eq hsub (by rw [hAdim, hL2_dim])
    exact heq
  intro a haA
  by_contra haL2
  have hc0 : b.repr a ⟨0, by omega⟩ ≠ 0 := by
    intro h0
    apply haL2
    rw [hL2, ← b.sum_repr a]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    rcases Nat.eq_zero_or_pos i.val with hi0 | hipos
    · have hieq : i = ⟨0, by omega⟩ := Fin.ext hi0
      rw [hieq, h0, zero_smul]
      exact Submodule.zero_mem _
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hipos, rfl⟩)
  have haa : ⁅a, a⁆ = 0 := Subalgebra.isAbelian_iff.mp hAab a haA a haA
  have hL3_sub : ∀ i : Fin (Module.finrank F L), 1 ≤ i.val →
      ⁅b i, b ⟨0, by omega⟩⁆ ∈
        Submodule.span F {x : L | ∃ k : Fin (Module.finrank F L), 2 ≤ k.val ∧ b k = x} := by
    intro i hi
    by_cases hlt : i.val + 1 < Module.finrank F L
    · rw [hchain i hlt]
      exact Submodule.subset_span ⟨⟨i.val + 1, hlt⟩, by simp; omega, rfl⟩
    · have hid : i.val + 1 = Module.finrank F L := by omega
      have htop_span := hspan (Module.finrank F L) (by omega) le_rfl
      have hbi : b i ∈ lowerPower F L (Module.finrank F L) := by
        rw [htop_span]
        exact Submodule.subset_span ⟨i, by omega, rfl⟩
      have hmem_bot : ⁅b i, b ⟨0, by omega⟩⁆ ∈ lowerPower F L (Module.finrank F L + 1) := by
        rw [lowerPower_succ_of_one_le (by omega)]
        exact RightLeibnizAlgebra.lie_mem_bracketSubmodule hbi Submodule.mem_top
      have hbot := isPFiliform_lowerPower_bot_of_gt hnull (by omega)
      have hbot' : lowerPower F L (Module.finrank F L + 1) = ⊥ := by
        simpa using hbot
      rw [hbot', Submodule.mem_bot] at hmem_bot
      rw [hmem_bot]
      exact Submodule.zero_mem _
  have hrepr1_zero : ∀ z ∈
      Submodule.span F {x : L | ∃ k : Fin (Module.finrank F L), 2 ≤ k.val ∧ b k = x},
      b.repr z ⟨1, by omega⟩ = 0 := by
    intro z hz
    refine Submodule.span_induction (p := fun y _ ↦ b.repr y ⟨1, by omega⟩ = 0) ?_ ?_ ?_ ?_ hz
    · rintro y ⟨k, hk, rfl⟩
      rw [b.repr_self]
      have hne : k ≠ ⟨1, by omega⟩ := fun h ↦ by
        have := congrArg Fin.val h
        change k.val = 1 at this
        omega
      simp [hne]
    · simp
    · intro u v _ _ hu hv; simp [hu, hv]
    · intro c u _ hu; simp [hu]
  have hcaa : b.repr ⁅a, a⁆ ⟨1, by omega⟩ =
      b.repr a ⟨0, by omega⟩ * b.repr a ⟨0, by omega⟩ := by
    have hasum : a = ∑ i : Fin (Module.finrank F L), (b.repr a i) • b i := (b.sum_repr a).symm
    let f1 : L →ₗ[F] F := b.coord ⟨1, by omega⟩
    have hbr_eq : ⁅a, a⁆ =
        ∑ i : Fin (Module.finrank F L), ⁅b.repr a i • b i,
          ∑ j : Fin (Module.finrank F L), b.repr a j • b j⁆ := by
      conv_lhs => arg 1; rw [hasum]
      conv_lhs => arg 2; rw [hasum]
      rw [finset_sum_lie]
    change f1 ⁅a, a⁆ = b.repr a ⟨0, by omega⟩ * b.repr a ⟨0, by omega⟩
    rw [hbr_eq, map_sum]
    rw [Finset.sum_eq_single ⟨0, by omega⟩]
    · rw [RightLeibnizAlgebra.smul_lie, map_smul, finset_lie_sum, map_sum,
        Finset.sum_eq_single ⟨0, by omega⟩]
      · rw [RightLeibnizAlgebra.lie_smul, hchain ⟨0, by omega⟩ hn2, map_smul]
        change _ * (_ * f1 (b ⟨1, by omega⟩)) = _
        have h1 : f1 (b ⟨1, by omega⟩) = 1 := by simp [f1]
        rw [h1, mul_one]
      · intro j _ hjne
        have hjpos : 1 ≤ j.val := by
          have : j.val ≠ 0 := fun h ↦ hjne (Fin.ext h)
          omega
        rw [RightLeibnizAlgebra.lie_smul, hzero ⟨0, by omega⟩ j hjpos, smul_zero, map_zero]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · intro i _ hine
      have hipos : 1 ≤ i.val := by
        have : i.val ≠ 0 := fun h ↦ hine (Fin.ext h)
        omega
      rw [RightLeibnizAlgebra.smul_lie, map_smul, finset_lie_sum, map_sum]
      rw [Finset.sum_eq_zero, smul_zero]
      intro j _
      by_cases hj0 : j.val = 0
      · have hj_eq : j = ⟨0, by omega⟩ := Fin.ext hj0
        rw [hj_eq, RightLeibnizAlgebra.lie_smul, map_smul]
        have hf1 : f1 ⁅b i, b ⟨0, by omega⟩⁆ = 0 := hrepr1_zero _ (hL3_sub i hipos)
        rw [hf1, smul_zero]
      · have hjpos : 1 ≤ j.val := by omega
        rw [RightLeibnizAlgebra.lie_smul, hzero i j hjpos, smul_zero, map_zero]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have hsq : b.repr a ⟨0, by omega⟩ * b.repr a ⟨0, by omega⟩ = 0 := by
    rw [← hcaa, haa, map_zero, Finsupp.zero_apply]
  exact hc0 (mul_self_eq_zero.mp hsq)

/-- Over any field, `L^2 = derivedIdeal F L` is the unique abelian ideal of maximal dimension
`n - 1` in any `n`-dimensional (`n ≥ 2`) null-filiform right Leibniz algebra. -/
theorem nullFiliform_unique_max_abelian_ideal {F : Type u} {L : Type v} [Field F]
    [RightLeibnizRing L] [RightLeibnizAlgebra F L]
    (hnull : IsNullFiliform F L) (hn2 : 2 ≤ Module.finrank F L)
    {J : Ideal F L} (hJab : J.IsAbelian)
    (hJdim : Module.finrank F ↥J.toSubmodule = Module.finrank F L - 1) :
    J = derivedIdeal F L := by
  have hsubab : J.toSubalgebra.IsAbelian := by
    rw [Subalgebra.isAbelian_iff]
    intro x hx y hy
    exact (Ideal.isAbelian_iff.mp hJab) x hx y hy
  have heq : J.toSubalgebra = (derivedIdeal F L).toSubalgebra :=
    nullFiliform_unique_max_abelian_subalgebra hnull hn2 hsubab hJdim
  ext x
  exact SetLike.ext_iff.mp heq x

/-- For any null-filiform right Leibniz algebra `L` of dimension `n ≥ 2`, `α(L) = β(L) = n - 1`. -/
theorem nullFiliform_alpha_beta {F : Type u} {L : Type v} [Field F]
    [RightLeibnizRing L] [RightLeibnizAlgebra F L]
    (hnull : IsNullFiliform F L) (hn2 : 2 ≤ Module.finrank F L) :
    alpha F L = Module.finrank F L - 1 ∧ beta F L = Module.finrank F L - 1 := by
  have : FiniteDimensional F L := hnull.1
  obtain ⟨hab, hdim⟩ := nullFiliform_derivedIdeal_isAbelian_and_finrank hnull hn2
  have hle_alpha : alpha F L ≤ Module.finrank F L - 1 := by
    rw [alpha_le_iff]
    intro A hAab
    by_contra hgt
    have htop : Module.finrank F ↥A.toSubmodule = Module.finrank F L := by
      have := Submodule.finrank_le A.toSubmodule
      omega
    have hAtop : A = ⊤ :=
      Subalgebra.toSubmodule_injective (Submodule.eq_top_of_finrank_eq htop)
    have hLab : RightLeibnizAlgebra.IsAbelian F L :=
      Subalgebra.isAbelian_top_iff.mp (hAtop ▸ hAab)
    have hL2bot : (derivedIdeal F L).toSubmodule = ⊥ := by
      rw [derivedIdeal_toSubmodule, eq_bot_iff,
        RightLeibnizAlgebra.lowerCentralSeries_succ, RightLeibnizAlgebra.lowerCentralSeries_zero,
        RightLeibnizAlgebra.bracketSubmodule_le_iff]
      intro x _ y _
      exact RightLeibnizAlgebra.isAbelian_iff.mp hLab x y
    rw [hL2bot, finrank_bot] at hdim
    omega
  have hge_beta : Module.finrank F L - 1 ≤ beta F L :=
    hdim ▸ finrank_le_beta_of_isAbelian hab
  have hba := beta_le_alpha (F := F) (L := L)
  omega

/-- A `1`-dimensional null-filiform right Leibniz algebra is `1`-abelian (`L^1 = L` is abelian). -/
theorem nullFiliform_isKAbelian_of_finrank_eq_one {F : Type u} {L : Type v} [Field F]
    [RightLeibnizRing L] [RightLeibnizAlgebra F L]
    (hnull : IsNullFiliform F L) (hn1 : Module.finrank F L = 1) :
    IsKAbelian F L 1 := by
  have : FiniteDimensional F L := hnull.1
  have hbot : lowerPower F L 2 = ⊥ := by
    have h := isPFiliform_lowerPower_bot_of_gt hnull (by omega)
    simpa [hn1] using h
  refine ⟨le_rfl, ?_, fun j hj1 hjlt ↦ by omega⟩
  rw [Ideal.isAbelian_iff]
  intro x _ y _
  have hmem : ⁅x, y⁆ ∈ lowerPower F L 2 := by
    rw [lowerPower_two, RightLeibnizAlgebra.lowerCentralSeries_succ,
      RightLeibnizAlgebra.lowerCentralSeries_zero]
    exact RightLeibnizAlgebra.lie_mem_bracketSubmodule Submodule.mem_top Submodule.mem_top
  rw [hbot, Submodule.mem_bot] at hmem
  exact hmem

/-- Every null-filiform right Leibniz algebra of dimension `n ≥ 2` is `2`-abelian (`L^2` is
abelian while `L^1 = L` is non-abelian). -/
theorem nullFiliform_isKAbelian_of_two_le {F : Type u} {L : Type v} [Field F]
    [RightLeibnizRing L] [RightLeibnizAlgebra F L]
    (hnull : IsNullFiliform F L) (hn2 : 2 ≤ Module.finrank F L) :
    IsKAbelian F L 2 := by
  have : FiniteDimensional F L := hnull.1
  obtain ⟨hab, hdim⟩ := nullFiliform_derivedIdeal_isAbelian_and_finrank hnull hn2
  refine ⟨by omega, ?_, fun j hj1 hjlt ↦ ?_⟩
  · exact hab
  · obtain rfl : j = 1 := by omega
    intro htop_ab
    have hL2bot : (derivedIdeal F L).toSubmodule = ⊥ := by
      rw [derivedIdeal_toSubmodule, eq_bot_iff,
        RightLeibnizAlgebra.lowerCentralSeries_succ, RightLeibnizAlgebra.lowerCentralSeries_zero,
        RightLeibnizAlgebra.bracketSubmodule_le_iff]
      intro x _ y _
      exact (Ideal.isAbelian_iff.mp htop_ab) x trivial y trivial
    rw [hL2bot, finrank_bot] at hdim
    omega

/-- Any `k`-abelian null-filiform right Leibniz algebra of dimension `n ≥ 1` has `k = 1` when
`n = 1` and `k = 2` when `n ≥ 2`. -/
theorem nullFiliform_k_eq_of_isKAbelian {F : Type u} {L : Type v} [Field F]
    [RightLeibnizRing L] [RightLeibnizAlgebra F L]
    (hnull : IsNullFiliform F L) (hn : 1 ≤ Module.finrank F L)
    {k : ℕ} (hk : IsKAbelian F L k) :
    k = if Module.finrank F L = 1 then 1 else 2 := by
  split_ifs with hn1
  · have h1 := nullFiliform_isKAbelian_of_finrank_eq_one hnull hn1
    have hle : k ≤ 1 := by
      by_contra hgt
      exact hk.2.2 1 le_rfl (by omega) h1.2.1
    have hge := hk.1
    omega
  · have h2 := nullFiliform_isKAbelian_of_two_le hnull (by omega)
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact h2.2.2 k hk.1 hlt hk.2.1
    · exact hk.2.2 2 (by omega) hgt h2.2.1

/-- `IsKAbelian` form of `nullFiliform_unique_max_abelian_ideal`: if `L` is `k`-abelian and
null-filiform of dimension `n ≥ 1`, then `L^k` is the unique abelian ideal of dimension
`n - k + 1`. -/
theorem nullFiliform_unique_max_abelian_ideal_of_isKAbelian {F : Type u} {L : Type v} [Field F]
    [RightLeibnizRing L] [RightLeibnizAlgebra F L]
    (hnull : IsNullFiliform F L) (hn : 1 ≤ Module.finrank F L)
    {k : ℕ} (hk : IsKAbelian F L k)
    {J : Ideal F L} (hJab : J.IsAbelian)
    (hJdim : Module.finrank F ↥J.toSubmodule = Module.finrank F L - k + 1) :
    J = lowerCentralSeriesIdeal F L (k - 1) := by
  have : FiniteDimensional F L := hnull.1
  have hk_eq := nullFiliform_k_eq_of_isKAbelian hnull hn hk
  split_ifs at hk_eq with hn1
  · subst hk_eq
    have htop : J.toSubmodule = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by omega)
    exact Ideal.toSubmodule_inj.mp htop
  · subst hk_eq
    have heq := nullFiliform_unique_max_abelian_ideal hnull (by omega) hJab (by omega)
    exact heq

/-- `IsKAbelian` form of `nullFiliform_alpha_beta`: if `L` is `k`-abelian and null-filiform of
dimension `n ≥ 1`, then `α(L) = β(L) = n - k + 1`. -/
theorem nullFiliform_alpha_beta_of_isKAbelian {F : Type u} {L : Type v} [Field F]
    [RightLeibnizRing L] [RightLeibnizAlgebra F L]
    (hnull : IsNullFiliform F L) (hn : 1 ≤ Module.finrank F L)
    {k : ℕ} (hk : IsKAbelian F L k) :
    alpha F L = Module.finrank F L - k + 1 ∧ beta F L = Module.finrank F L - k + 1 := by
  have : FiniteDimensional F L := hnull.1
  have hk_eq := nullFiliform_k_eq_of_isKAbelian hnull hn hk
  split_ifs at hk_eq with hn1
  · subst hk_eq
    have hnt : Nontrivial L := Module.nontrivial_of_finrank_pos (R := F) (by omega)
    have h1a : 1 ≤ alpha F L := one_le_alpha_of_nontrivial
    have ha1 : alpha F L ≤ 1 := hn1 ▸ alpha_le_finrank
    have h1b : 1 ≤ beta F L := by
      have htop_dim : Module.finrank F ↥(⊤ : Ideal F L).toSubmodule = 1 := by
        rw [Ideal.top_toSubmodule, finrank_top, hn1]
      exact htop_dim ▸ finrank_le_beta_of_isAbelian hk.2.1
    have hba := beta_le_alpha (F := F) (L := L)
    omega
  · subst hk_eq
    have hab := nullFiliform_alpha_beta hnull (by omega)
    omega

end NullFiliformMaximality

end Papers.arxiv_2105_06797
