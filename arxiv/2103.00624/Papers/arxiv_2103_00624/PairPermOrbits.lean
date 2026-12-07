module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Donniell E. Fishkind, Felix Parker,
   Hamilton Sawczuk, Lingyao Meng, Eric Bridgeford, Avanti Athreya, Carey E. Priebe, Vince
   Lyzinski, "The Phantom Alignment Strength Conjecture: Practical use of graph matching
   alignment strength to indicate a meaningful graph match", arXiv:2103.00624v2,
   https://arxiv.org/abs/2103.00624, DOI: https://doi.org/10.1007/s41109-021-00398-z. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Combinatorics.BinomialRandomGraph.Inhomogeneous

/-!
# Vertex-Permutation Orbits on Unordered Pairs and Tilted Binomial Bounds

This module develops the combinatorial, permutation-orbit, and elementary binomial-tail
foundations on `Equiv.Perm V` and `SimpleGraph.nonDiagSym2Finset V` used to prove the
Lyzinski–Fishkind–Priebe (2014) matchability threshold theorem under standard Lean axioms:

1. **Moved vertices and support-size counting**: `Papers.«arxiv-2103.00624».movedVerts φ`, basic
   support characterizations, the minimum support bound `2 ≤ #(movedVerts φ)` for `φ ≠ 1`, and the
   counting bound `Papers.«arxiv-2103.00624».card_perm_movedVerts_eq_le` showing at most `|V| ^ k`
   permutations move exactly `k` vertices.
2. **Moved unordered pairs and lower bounds**: `Papers.«arxiv-2103.00624».movedPairs φ` inside
   `SimpleGraph.nonDiagSym2Finset V`, invariance under `Sym2.map φ`, the sharp quadratic lower
   bound `Papers.«arxiv-2103.00624».mul_le_two_mul_card_movedPairs`, and its linear corollary
   `Papers.«arxiv-2103.00624».card_movedVerts_mul_card_le_four_mul_card_movedPairs` for `4 ≤ |V|`.
3. **Algebraic disagreement difference identity**:
   `Papers.«arxiv-2103.00624».sum_nonDiagSym2Finset_disagreement_sub`, rewriting the difference of
   pair disagreement sums over `SimpleGraph.nonDiagSym2Finset V` as
   `2 * ∑ e ∈ movedPairs φ, a e * (b e - b (φ e))` over any commutative ring.
4. **Canonical 3-coloring of `movedPairs φ`**: `Papers.«arxiv-2103.00624».movedPairsColor φ r`,
   partitioning `movedPairs φ` into three subsets within each of which all unordered edge-orbit
   pairs `{e, Sym2.map φ e}` are pairwise disjoint
   (`Papers.«arxiv-2103.00624».disjoint_pair_of_mem_movedPairsColor`).
5. **Transposition specialization and tilted central binomial bounds**: the swap decomposition
   `Papers.«arxiv-2103.00624».sum_movedPairs_swap_eq` along `(Finset.univ.erase u).erase v`,
   off-diagonal and disjointness lemmas for swap edge pairs, the tilted central binomial lower
   bound `Papers.«arxiv-2103.00624».central_binomial_tilted_ge`, and the exponential upper bound
   `Papers.«arxiv-2103.00624».exp_neg_two_mul_le_one_sub_pow`.

## Main declarations

- `Papers.«arxiv-2103.00624».movedVerts`, `Papers.«arxiv-2103.00624».movedVerts_def`,
  `Papers.«arxiv-2103.00624».mem_movedVerts_iff`, `Papers.«arxiv-2103.00624».movedVerts_one`,
  `Papers.«arxiv-2103.00624».movedVerts_eq_empty_iff`,
  `Papers.«arxiv-2103.00624».two_le_card_movedVerts_of_ne_one`,
  `Papers.«arxiv-2103.00624».card_movedVerts_le`,
  `Papers.«arxiv-2103.00624».card_perm_movedVerts_eq_le`.
- `Papers.«arxiv-2103.00624».movedPairs`, `Papers.«arxiv-2103.00624».movedPairs_def`,
  `Papers.«arxiv-2103.00624».mem_movedPairs_iff`, `Papers.«arxiv-2103.00624».movedPairs_one`,
  `Papers.«arxiv-2103.00624».sym2_map_mem_movedPairs_iff`,
  `Papers.«arxiv-2103.00624».mul_le_two_mul_card_movedPairs`,
  `Papers.«arxiv-2103.00624».card_movedVerts_mul_card_le_four_mul_card_movedPairs`.
- `Papers.«arxiv-2103.00624».sum_nonDiagSym2Finset_disagreement_sub`.
- `Papers.«arxiv-2103.00624».movedPairsColor`, `Papers.«arxiv-2103.00624».movedPairsColor_subset`,
  `Papers.«arxiv-2103.00624».pairwiseDisjoint_movedPairsColor`,
  `Papers.«arxiv-2103.00624».biUnion_movedPairsColor`,
  `Papers.«arxiv-2103.00624».sum_movedPairs_eq_sum_movedPairsColor`,
  `Papers.«arxiv-2103.00624».disjoint_pair_of_mem_movedPairsColor`.
- `Papers.«arxiv-2103.00624».not_isDiag_left_of_mem_erase`,
  `Papers.«arxiv-2103.00624».not_isDiag_right_of_mem_erase`,
  `Papers.«arxiv-2103.00624».sym2_mk_ne_of_ne`,
  `Papers.«arxiv-2103.00624».disjoint_swap_pair_of_mem_erase`,
  `Papers.«arxiv-2103.00624».pairwiseDisjoint_swap_pair`,
  `Papers.«arxiv-2103.00624».movedPairs_swap_eq_biUnion`,
  `Papers.«arxiv-2103.00624».sum_movedPairs_swap_eq`,
  `Papers.«arxiv-2103.00624».central_binomial_tilted_ge`,
  `Papers.«arxiv-2103.00624».exp_neg_two_mul_le_one_sub_pow`.

## Source correspondence

`manuscript.tex` (`\label{sec:comp}`, Section 5.3):
- Combinatorial orbit-decomposition, permutation-counting, transposition-difference, and binomial
  lower-bound infrastructure underlying the theoretical matchability threshold theorem of
  Lyzinski, Fishkind, and Priebe (2014) stated in Section 5.3.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2103_00624

open SimpleGraph
open scoped Finset

/-! ### 1. Moved vertices and permutation counting -/

section MovedVerts

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The finset of vertices moved by a permutation `φ : Equiv.Perm V`. -/
def movedVerts (φ : Equiv.Perm V) : Finset V :=
  Finset.univ.filter (fun v ↦ φ v ≠ v)

/-- Definitional unfolding of `Papers.«arxiv-2103.00624».movedVerts`. -/
theorem movedVerts_def (φ : Equiv.Perm V) :
    movedVerts φ = Finset.univ.filter (fun v ↦ φ v ≠ v) := rfl

@[simp, grind =]
theorem mem_movedVerts_iff {φ : Equiv.Perm V} {v : V} :
    v ∈ movedVerts φ ↔ φ v ≠ v := by
  simp [movedVerts_def]

private lemma movedVerts_eq_support (φ : Equiv.Perm V) :
    movedVerts φ = φ.support := by
  ext v
  simp

@[simp]
theorem movedVerts_one : movedVerts (1 : Equiv.Perm V) = ∅ := by
  ext v
  simp

/-- The moved-vertex finset of `φ` is empty if and only if `φ` is the identity permutation. -/
theorem movedVerts_eq_empty_iff {φ : Equiv.Perm V} :
    movedVerts φ = ∅ ↔ φ = 1 := by
  rw [movedVerts_eq_support, Equiv.Perm.support_eq_empty_iff]

/-- Every non-identity permutation moves at least two vertices. -/
theorem two_le_card_movedVerts_of_ne_one {φ : Equiv.Perm V} (hφ : φ ≠ 1) :
    2 ≤ #(movedVerts φ) := by
  rw [movedVerts_eq_support]
  exact Equiv.Perm.two_le_card_support_of_ne_one hφ

/-- The number of vertices moved by `φ` is at most `Fintype.card V`. -/
theorem card_movedVerts_le (φ : Equiv.Perm V) :
    #(movedVerts φ) ≤ Fintype.card V :=
  Finset.card_le_univ _

/-- At most `(Fintype.card V) ^ k` permutations of `V` move exactly `k` vertices. -/
theorem card_perm_movedVerts_eq_le (k : ℕ) :
    #((Finset.univ : Finset (Equiv.Perm V)).filter (fun φ ↦ #(movedVerts φ) = k)) ≤
      (Fintype.card V) ^ k := by
  let S_perm := (Finset.univ : Finset (Equiv.Perm V)).filter (fun φ ↦ #(movedVerts φ) = k)
  let P := (Finset.univ : Finset V).powersetCard k
  have hinv : ∀ (φ : Equiv.Perm V) (x : V), φ x ∈ movedVerts φ ↔ x ∈ movedVerts φ := by
    intro φ x
    simp only [movedVerts_eq_support, Equiv.Perm.apply_mem_support]
  let f : S_perm → Σ S : P, Equiv.Perm S.1 := fun ⟨φ, hφ⟩ ↦
    ⟨⟨movedVerts φ,
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp hφ).2⟩⟩,
      φ.subtypePerm (hinv φ)⟩
  have h_sub_eq : ∀ (S₁ S₂ : P) (σ₁ : Equiv.Perm S₁.1) (σ₂ : Equiv.Perm S₂.1),
      (⟨S₁, σ₁⟩ : Σ S : P, Equiv.Perm S.1) = ⟨S₂, σ₂⟩ →
      ∀ (v : V) (hv₁ : v ∈ S₁.1) (hv₂ : v ∈ S₂.1),
        (σ₁ ⟨v, hv₁⟩ : V) = (σ₂ ⟨v, hv₂⟩ : V) := by
    rintro S₁ S₂ σ₁ σ₂ heq v hv₁ _
    rcases Sigma.mk.inj_iff.mp heq with ⟨rfl, hσ⟩
    rw [eq_of_heq hσ]
  have hf : Function.Injective f := by
    rintro ⟨φ₁, hφ₁⟩ ⟨φ₂, hφ₂⟩ heq
    apply Subtype.ext
    ext v
    have hS : movedVerts φ₁ = movedVerts φ₂ := congr_arg (fun z ↦ z.1.1) heq
    by_cases hv : v ∈ movedVerts φ₁
    · have hv₂ : v ∈ movedVerts φ₂ := hS ▸ hv
      exact h_sub_eq _ _ _ _ heq v hv hv₂
    · have hv₂ : v ∉ movedVerts φ₂ := hS ▸ hv
      have h1 : φ₁ v = v := not_not.mp (mt mem_movedVerts_iff.mpr hv)
      have h2 : φ₂ v = v := not_not.mp (mt mem_movedVerts_iff.mpr hv₂)
      rw [h1, h2]
  have hcard_le : Fintype.card S_perm ≤ Fintype.card (Σ S : P, Equiv.Perm S.1) :=
    Fintype.card_le_of_injective f hf
  rw [Fintype.card_coe, Fintype.card_sigma] at hcard_le
  have hperm : ∀ S : P, Fintype.card (Equiv.Perm S.1) = k.factorial := fun S ↦ by
    rw [Fintype.card_perm, Fintype.card_coe, (Finset.mem_powersetCard.mp S.2).2]
  dsimp only [S_perm, P] at hcard_le
  simp_rw [hperm, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
    Finset.card_powersetCard, Finset.card_univ, smul_eq_mul] at hcard_le
  calc
    #S_perm ≤ (Fintype.card V).choose k * k.factorial := hcard_le
    _ = k.factorial * (Fintype.card V).choose k := Nat.mul_comm _ _
    _ = (Fintype.card V).descFactorial k :=
        (Nat.descFactorial_eq_factorial_mul_choose _ _).symm
    _ ≤ (Fintype.card V) ^ k := Nat.descFactorial_le_pow _ _

end MovedVerts

/-! ### 2. Moved unordered pairs and lower bounds -/

section Sym2MapHelpers

variable {V : Type*}

private lemma sym2_map_symm_map (φ : Equiv.Perm V) (e : Sym2 V) :
    Sym2.map φ.symm (Sym2.map φ e) = e := by
  induction e using Sym2.ind with | _ u v =>
  simp

private lemma sym2_map_map_symm (φ : Equiv.Perm V) (e : Sym2 V) :
    Sym2.map φ (Sym2.map φ.symm e) = e := by
  induction e using Sym2.ind with | _ u v =>
  simp

private lemma sym2_map_injective (φ : Equiv.Perm V) :
    Function.Injective (Sym2.map φ) :=
  Function.LeftInverse.injective (sym2_map_symm_map φ)

end Sym2MapHelpers

section MovedPairs

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The finset of non-diagonal unordered vertex pairs moved by `Sym2.map φ`. -/
def movedPairs (φ : Equiv.Perm V) : Finset (Sym2 V) :=
  (nonDiagSym2Finset V).filter (fun e ↦ Sym2.map φ e ≠ e)

/-- Definitional unfolding of `Papers.«arxiv-2103.00624».movedPairs`. -/
theorem movedPairs_def (φ : Equiv.Perm V) :
    movedPairs φ = (nonDiagSym2Finset V).filter (fun e ↦ Sym2.map φ e ≠ e) := rfl

@[simp, grind =]
theorem mem_movedPairs_iff {φ : Equiv.Perm V} {e : Sym2 V} :
    e ∈ movedPairs φ ↔ ¬ e.IsDiag ∧ Sym2.map φ e ≠ e := by
  simp [movedPairs_def]

@[simp]
theorem movedPairs_one : movedPairs (1 : Equiv.Perm V) = ∅ := by
  ext e
  simp only [mem_movedPairs_iff, Finset.notMem_empty, iff_false, not_and, not_not]
  intro _
  induction e using Sym2.ind with | _ u v =>
  rfl

/-- `Sym2.map φ` preserves membership in `movedPairs φ`. -/
theorem sym2_map_mem_movedPairs_iff {φ : Equiv.Perm V} {e : Sym2 V} :
    Sym2.map φ e ∈ movedPairs φ ↔ e ∈ movedPairs φ := by
  simp only [mem_movedPairs_iff, Sym2.isDiag_map φ.injective, ne_eq,
    (sym2_map_injective φ).eq_iff]

/-- Exact lower bound on twice the number of unordered vertex pairs moved by `φ` in terms of the
number of moved vertices `#(movedVerts φ)` and `Fintype.card V`. -/
theorem mul_le_two_mul_card_movedPairs (φ : Equiv.Perm V) :
    #(movedVerts φ) * (2 * Fintype.card V - #(movedVerts φ) - 2) ≤
      2 * #(movedPairs φ) := by
  by_cases hφ : φ = 1
  · subst hφ
    simp
  have hk2 : 2 ≤ #(movedVerts φ) := two_le_card_movedVerts_of_ne_one hφ
  have hkn : #(movedVerts φ) ≤ Fintype.card V := card_movedVerts_le φ
  let O : Finset (V × V) :=
    (Finset.univ : Finset V).offDiag.filter (fun p ↦ Sym2.map φ s(p.1, p.2) ≠ s(p.1, p.2))
  let F : Sym2 V → Finset (V × V) := fun e ↦
    (Finset.univ : Finset V).offDiag.filter (fun p ↦ s(p.1, p.2) = e)
  have hdisj : (movedPairs φ : Set (Sym2 V)).PairwiseDisjoint F := by
    intro e₁ _ e₂ _ hne
    simp only [Function.onFun, Finset.disjoint_left]
    intro p hp₁ hp₂
    simp only [F, Finset.mem_filter] at hp₁ hp₂
    exact hne (hp₁.2.symm.trans hp₂.2)
  have hbi : (movedPairs φ).biUnion F = O := by
    ext ⟨x, y⟩
    simp only [O, F, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_offDiag, Finset.mem_univ,
      true_and, mem_movedPairs_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨e, ⟨_, hmov⟩, hxy, rfl⟩
      exact ⟨hxy, hmov⟩
    · rintro ⟨hxy, hmov⟩
      exact ⟨s(x, y), ⟨by simpa [Sym2.mk_isDiag_iff] using hxy, hmov⟩, hxy, rfl⟩
  have hcardF : ∀ e ∈ movedPairs φ, #(F e) = 2 := by
    intro e he
    induction e using Sym2.ind with | _ u v =>
    have huv : u ≠ v := by
      have hnd := (mem_movedPairs_iff.mp he).1
      rwa [Sym2.mk_isDiag_iff] at hnd
    have hFe : F s(u, v) = {(u, v), (v, u)} := by
      ext ⟨x, y⟩
      simp only [F, Finset.mem_filter, Finset.mem_offDiag, Finset.mem_univ, true_and, Sym2.eq_iff,
        Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
      grind
    rw [hFe, Finset.card_pair]
    intro h
    exact huv (Prod.mk.inj h).1
  have hO_card : #O = 2 * #(movedPairs φ) := by
    rw [← hbi, Finset.card_biUnion hdisj, Finset.sum_congr rfl hcardF, Finset.sum_const,
      smul_eq_mul, Nat.mul_comm]
  let A : Finset (V × V) :=
    (movedVerts φ).biUnion (fun x ↦ ((Finset.univ.erase x).erase (φ x)).image (fun y ↦ (x, y)))
  let B : Finset (V × V) := (Finset.univ \ movedVerts φ) ×ˢ movedVerts φ
  have hA_sub : A ⊆ O := by
    intro p hp
    simp only [A, Finset.mem_biUnion, Finset.mem_image, Finset.mem_erase, Finset.mem_univ,
      and_true, mem_movedVerts_iff] at hp
    rcases hp with ⟨x, hx, y, ⟨hyφx, hyx⟩, rfl⟩
    dsimp only [O]
    rw [Finset.mem_filter, Finset.mem_offDiag]
    refine ⟨⟨Finset.mem_univ _, Finset.mem_univ _, hyx.symm⟩, ?_⟩
    rw [Sym2.map_mk, ne_eq, Sym2.eq_iff]
    rintro (⟨h1, _⟩ | ⟨h1, _⟩)
    · exact hx h1
    · exact hyφx h1.symm
  have hB_sub : B ⊆ O := by
    intro ⟨x, y⟩ hp
    simp only [B, Finset.mem_product, Finset.mem_sdiff, Finset.mem_univ, true_and,
      mem_movedVerts_iff, not_not] at hp
    rcases hp with ⟨hx, hy⟩
    dsimp only [O]
    rw [Finset.mem_filter, Finset.mem_offDiag]
    refine ⟨⟨Finset.mem_univ _, Finset.mem_univ _, ?_⟩, ?_⟩
    · intro (hxy : x = y)
      exact hy (hxy ▸ hx)
    · rw [Sym2.map_mk, hx, ne_eq, Sym2.congr_right]
      exact hy
  have hAB_disj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro ⟨x, y⟩ hA hB
    simp only [A, Finset.mem_biUnion, Finset.mem_image] at hA
    rcases hA with ⟨x', hx', y', _, heq⟩
    have hx_eq : x' = x := (Prod.mk.inj heq).1
    simp only [B, Finset.mem_product, Finset.mem_sdiff] at hB
    exact hB.1.2 (hx_eq ▸ hx')
  have hA_card : #A = #(movedVerts φ) * (Fintype.card V - 2) := by
    have hA_disj : (movedVerts φ : Set V).PairwiseDisjoint
        (fun x ↦ ((Finset.univ.erase x).erase (φ x)).image (fun y ↦ (x, y))) := by
      intro x₁ _ x₂ _ hne
      simp only [Function.onFun, Finset.disjoint_left]
      intro p hp₁ hp₂
      simp only [Finset.mem_image] at hp₁ hp₂
      rcases hp₁ with ⟨y₁, _, rfl⟩
      rcases hp₂ with ⟨y₂, _, heq⟩
      exact hne (Prod.mk.inj heq).1.symm
    rw [Finset.card_biUnion hA_disj]
    have hterm : ∀ x ∈ movedVerts φ,
        #(((Finset.univ.erase x).erase (φ x)).image (fun y ↦ (x, y))) = Fintype.card V - 2 := by
      intro x hx
      have hinj : Function.Injective (fun y : V ↦ (x, y)) := fun _ _ h ↦ (Prod.mk.inj h).2
      rw [Finset.card_image_of_injective _ hinj]
      have hφx_mem : φ x ∈ (Finset.univ : Finset V).erase x :=
        Finset.mem_erase.mpr ⟨mem_movedVerts_iff.mp hx, Finset.mem_univ _⟩
      rw [Finset.card_erase_of_mem hφx_mem, Finset.card_erase_of_mem (Finset.mem_univ x),
        Finset.card_univ]
      omega
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]
  have hB_card : #B = (Fintype.card V - #(movedVerts φ)) * #(movedVerts φ) := by
    rw [Finset.card_product, Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _),
      Finset.card_univ]
  have hAB_le : #A + #B ≤ #O := by
    rw [← Finset.card_union_of_disjoint hAB_disj]
    exact Finset.card_le_card (Finset.union_subset hA_sub hB_sub)
  rw [hA_card, hB_card, hO_card] at hAB_le
  have harith :
      #(movedVerts φ) * (2 * Fintype.card V - #(movedVerts φ) - 2) =
        #(movedVerts φ) * (Fintype.card V - 2) +
          (Fintype.card V - #(movedVerts φ)) * #(movedVerts φ) := by
    have hsub :
        2 * Fintype.card V - #(movedVerts φ) - 2 =
          (Fintype.card V - 2) + (Fintype.card V - #(movedVerts φ)) := by
      omega
    rw [hsub, Nat.mul_add, Nat.mul_comm (Fintype.card V - #(movedVerts φ)) #(movedVerts φ)]
  omega

/-- For `4 ≤ Fintype.card V`, the product `#(movedVerts φ) * Fintype.card V` is at most
`4 * #(movedPairs φ)`. -/
theorem card_movedVerts_mul_card_le_four_mul_card_movedPairs
    (hV : 4 ≤ Fintype.card V) (φ : Equiv.Perm V) :
    #(movedVerts φ) * Fintype.card V ≤ 4 * #(movedPairs φ) := by
  have hbase := mul_le_two_mul_card_movedPairs φ
  have hkn : #(movedVerts φ) ≤ Fintype.card V := card_movedVerts_le φ
  have hfactor : Fintype.card V ≤ 2 * (2 * Fintype.card V - #(movedVerts φ) - 2) := by
    omega
  calc
    #(movedVerts φ) * Fintype.card V
      ≤ #(movedVerts φ) * (2 * (2 * Fintype.card V - #(movedVerts φ) - 2)) :=
        Nat.mul_le_mul_left _ hfactor
    _ = 2 * (#(movedVerts φ) * (2 * Fintype.card V - #(movedVerts φ) - 2)) := by ring
    _ ≤ 2 * (2 * #(movedPairs φ)) := Nat.mul_le_mul_left 2 hbase
    _ = 4 * #(movedPairs φ) := by ring

end MovedPairs

/-! ### 3. Algebraic cancellation identity for pair disagreement differences -/

section DisagreementIdentity

variable {V R : Type*} [Fintype V] [DecidableEq V] [CommRing R]

/-- Difference of quadratic pair-disagreement sums over `nonDiagSym2Finset V` under a vertex
permutation `φ`, cancelling fixed unordered pairs and linear self-terms into a sum over
`movedPairs φ`. -/
theorem sum_nonDiagSym2Finset_disagreement_sub (φ : Equiv.Perm V) (a b : Sym2 V → R) :
    (∑ e ∈ nonDiagSym2Finset V, (a e + b (Sym2.map φ e) - 2 * a e * b (Sym2.map φ e))) -
        (∑ e ∈ nonDiagSym2Finset V, (a e + b e - 2 * a e * b e)) =
      2 * ∑ e ∈ movedPairs φ, a e * (b e - b (Sym2.map φ e)) := by
  have hsum_b :
      ∑ e ∈ nonDiagSym2Finset V, b (Sym2.map φ e) = ∑ e ∈ nonDiagSym2Finset V, b e := by
    refine Finset.sum_bij (fun e _ ↦ Sym2.map φ e) ?_ ?_ ?_ ?_
    · intro e he
      rw [mem_nonDiagSym2Finset_iff, Sym2.isDiag_map φ.injective]
      exact mem_nonDiagSym2Finset_iff.mp he
    · intro e₁ _ e₂ _ h
      exact sym2_map_injective φ h
    · intro e he
      refine ⟨Sym2.map φ.symm e, ?_, sym2_map_map_symm φ e⟩
      rw [mem_nonDiagSym2Finset_iff, Sym2.isDiag_map φ.symm.injective]
      exact mem_nonDiagSym2Finset_iff.mp he
    · intros
      rfl
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, hsum_b]
  have hcancel :
      ((∑ x ∈ nonDiagSym2Finset V, a x + ∑ x ∈ nonDiagSym2Finset V, b x) -
          ∑ x ∈ nonDiagSym2Finset V, 2 * a x * b (Sym2.map φ x)) -
        ((∑ x ∈ nonDiagSym2Finset V, a x + ∑ x ∈ nonDiagSym2Finset V, b x) -
          ∑ x ∈ nonDiagSym2Finset V, 2 * a x * b x) =
      ∑ e ∈ nonDiagSym2Finset V, (2 * a e * b e - 2 * a e * b (Sym2.map φ e)) := by
    conv_rhs => rw [Finset.sum_sub_distrib]
    ring
  rw [hcancel]
  have hfactor :
      ∑ e ∈ nonDiagSym2Finset V, (2 * a e * b e - 2 * a e * b (Sym2.map φ e)) =
        2 * ∑ e ∈ nonDiagSym2Finset V, a e * (b e - b (Sym2.map φ e)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    ring
  rw [hfactor]
  congr 1
  refine (Finset.sum_subset (s₁ := movedPairs φ) (s₂ := nonDiagSym2Finset V)
    (Finset.filter_subset _ _) ?_).symm
  intro e he hnot
  rw [movedPairs_def, Finset.mem_filter, not_and, not_not] at hnot
  rw [hnot he, sub_self, mul_zero]

end DisagreementIdentity

/-! ### 4. Proper 3-coloring of `movedPairs φ` into edge-pair-disjoint subsets -/

section ColoringHelpers

private lemma mem_periodicPts_sym2_map {V : Type*} [Finite V] (φ : Equiv.Perm V) (e : Sym2 V) :
    e ∈ Function.periodicPts (Sym2.map φ) :=
  (sym2_map_injective φ).mem_periodicPts e

section OrbitFinset

variable {V : Type*} [Finite V] [DecidableEq V]

private noncomputable def pairOrbitFinset (φ : Equiv.Perm V) (e : Sym2 V) : Finset (Sym2 V) :=
  (Finset.range (Function.minimalPeriod (Sym2.map φ) e)).image (fun k ↦ (Sym2.map φ)^[k] e)

private lemma self_mem_pairOrbitFinset (φ : Equiv.Perm V) (e : Sym2 V) :
    e ∈ pairOrbitFinset φ e := by
  rw [pairOrbitFinset, Finset.mem_image]
  refine ⟨0, Finset.mem_range.mpr ?_, rfl⟩
  exact Function.minimalPeriod_pos_of_mem_periodicPts (mem_periodicPts_sym2_map φ e)

private lemma pairOrbitFinset_map (φ : Equiv.Perm V) (e : Sym2 V) :
    pairOrbitFinset φ (Sym2.map φ e) = pairOrbitFinset φ e := by
  let g := Sym2.map φ
  have hper : e ∈ Function.periodicPts g := mem_periodicPts_sym2_map φ e
  have hLpos : 0 < Function.minimalPeriod g e :=
    Function.minimalPeriod_pos_of_mem_periodicPts hper
  have hL : Function.minimalPeriod g (g e) = Function.minimalPeriod g e :=
    Function.minimalPeriod_apply hper
  ext y
  simp only [pairOrbitFinset, Finset.mem_image, Finset.mem_range]
  rw [hL]
  refine ⟨?_, ?_⟩
  · rintro ⟨k, _, rfl⟩
    refine ⟨(k + 1) % Function.minimalPeriod g e, Nat.mod_lt _ hLpos, ?_⟩
    rw [Function.iterate_mod_minimalPeriod_eq, Function.iterate_succ_apply]
  · rintro ⟨k, hk, rfl⟩
    rcases k with _ | m
    · refine ⟨Function.minimalPeriod g e - 1, Nat.sub_lt hLpos Nat.one_pos, ?_⟩
      have hsucc : (Function.minimalPeriod g e - 1).succ = Function.minimalPeriod g e := by omega
      rw [← Function.iterate_succ_apply, hsucc,
        Function.iterate_minimalPeriod, Function.iterate_zero_apply]
    · exact ⟨m, Nat.lt_of_succ_lt hk, Function.iterate_succ_apply g m e⟩

private lemma pairOrbitFinset_iterate (φ : Equiv.Perm V) (n : ℕ) (e : Sym2 V) :
    pairOrbitFinset φ ((Sym2.map φ)^[n] e) = pairOrbitFinset φ e := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', pairOrbitFinset_map, ih]

private noncomputable def pairOrbitRep (φ : Equiv.Perm V) (e : Sym2 V) : Sym2 V :=
  let _ := Fintype.ofFinite (Sym2 V)
  let enc := Fintype.equivFin (Sym2 V)
  enc.symm (((pairOrbitFinset φ e).image enc).min'
    (Finset.Nonempty.image ⟨e, self_mem_pairOrbitFinset φ e⟩ enc))

private lemma pairOrbitRep_map (φ : Equiv.Perm V) (e : Sym2 V) :
    pairOrbitRep φ (Sym2.map φ e) = pairOrbitRep φ e := by
  simp only [pairOrbitRep, pairOrbitFinset_map]

private lemma pairOrbitRep_mem (φ : Equiv.Perm V) (e : Sym2 V) :
    pairOrbitRep φ e ∈ pairOrbitFinset φ e := by
  let _ := Fintype.ofFinite (Sym2 V)
  let enc := Fintype.equivFin (Sym2 V)
  have hmin := Finset.min'_mem ((pairOrbitFinset φ e).image enc)
    (Finset.Nonempty.image ⟨e, self_mem_pairOrbitFinset φ e⟩ enc)
  rw [Finset.mem_image] at hmin
  rcases hmin with ⟨y, hy, hy_eq⟩
  have hsymm : enc.symm (((pairOrbitFinset φ e).image enc).min'
      (Finset.Nonempty.image ⟨e, self_mem_pairOrbitFinset φ e⟩ enc)) = y := by
    rw [← hy_eq, Equiv.symm_apply_apply]
  simpa [pairOrbitRep, enc, hsymm] using hy

private lemma exists_iterate_pairOrbitRep (φ : Equiv.Perm V) (e : Sym2 V) :
    ∃ k, k < Function.minimalPeriod (Sym2.map φ) (pairOrbitRep φ e) ∧
      (Sym2.map φ)^[k] (pairOrbitRep φ e) = e := by
  have hrep := pairOrbitRep_mem φ e
  rw [pairOrbitFinset, Finset.mem_image] at hrep
  rcases hrep with ⟨k₀, _, hk₀⟩
  have horb : pairOrbitFinset φ (pairOrbitRep φ e) = pairOrbitFinset φ e := by
    rw [← hk₀, pairOrbitFinset_iterate]
  have he : e ∈ pairOrbitFinset φ (pairOrbitRep φ e) := horb.symm ▸ self_mem_pairOrbitFinset φ e
  rw [pairOrbitFinset, Finset.mem_image] at he
  rcases he with ⟨k, hk, hkeq⟩
  exact ⟨k, Finset.mem_range.mp hk, hkeq⟩

private noncomputable def pairOrbitIdx (φ : Equiv.Perm V) (e : Sym2 V) : ℕ :=
  Classical.choose (exists_iterate_pairOrbitRep φ e)

private lemma pairOrbitIdx_lt (φ : Equiv.Perm V) (e : Sym2 V) :
    pairOrbitIdx φ e < Function.minimalPeriod (Sym2.map φ) (pairOrbitRep φ e) :=
  (Classical.choose_spec (exists_iterate_pairOrbitRep φ e)).1

private lemma pairOrbitIdx_spec (φ : Equiv.Perm V) (e : Sym2 V) :
    (Sym2.map φ)^[pairOrbitIdx φ e] (pairOrbitRep φ e) = e :=
  (Classical.choose_spec (exists_iterate_pairOrbitRep φ e)).2

private noncomputable def pairOrbitColorFn (φ : Equiv.Perm V) (e : Sym2 V) : Fin 3 :=
  if pairOrbitIdx φ e = Function.minimalPeriod (Sym2.map φ) (pairOrbitRep φ e) - 1 then 2
  else if pairOrbitIdx φ e % 2 = 0 then 0
  else 1

end OrbitFinset

section ExistsColoring

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma two_le_minimalPeriod_pairOrbitRep {φ : Equiv.Perm V} {e : Sym2 V}
    (he : e ∈ movedPairs φ) :
    2 ≤ Function.minimalPeriod (Sym2.map φ) (pairOrbitRep φ e) := by
  let g := Sym2.map φ
  have hspec := pairOrbitIdx_spec φ e
  have hper_rep : pairOrbitRep φ e ∈ Function.periodicPts g :=
    mem_periodicPts_sym2_map φ (pairOrbitRep φ e)
  have hL_eq : Function.minimalPeriod g (pairOrbitRep φ e) = Function.minimalPeriod g e := by
    rw [← Function.minimalPeriod_apply_iterate hper_rep (pairOrbitIdx φ e), hspec]
  rw [hL_eq]
  have hpos : 0 < Function.minimalPeriod g e :=
    Function.minimalPeriod_pos_of_mem_periodicPts (mem_periodicPts_sym2_map φ e)
  have hne1 : Function.minimalPeriod g e ≠ 1 := by
    rw [ne_eq, Function.minimalPeriod_eq_one_iff_isFixedPt, Function.IsFixedPt]
    exact (mem_movedPairs_iff.mp he).2
  omega

private lemma pairOrbitColorFn_map_ne {φ : Equiv.Perm V} {e : Sym2 V}
    (he : e ∈ movedPairs φ) :
    pairOrbitColorFn φ (Sym2.map φ e) ≠ pairOrbitColorFn φ e := by
  let g := Sym2.map φ
  let x₀ := pairOrbitRep φ e
  let L := Function.minimalPeriod g x₀
  have hL2 : 2 ≤ L := two_le_minimalPeriod_pairOrbitRep he
  have hrep : pairOrbitRep φ (g e) = x₀ := pairOrbitRep_map φ e
  have hi_lt : pairOrbitIdx φ e < L := pairOrbitIdx_lt φ e
  have hj_lt : pairOrbitIdx φ (g e) < L := by
    simpa [L, x₀, g, hrep] using pairOrbitIdx_lt φ (g e)
  have hi_spec : g^[pairOrbitIdx φ e] x₀ = e := pairOrbitIdx_spec φ e
  have hj_spec : g^[pairOrbitIdx φ (g e)] x₀ = g e := by
    simpa [x₀, g, hrep] using pairOrbitIdx_spec φ (g e)
  by_cases hi_last : pairOrbitIdx φ e = L - 1
  · have hj_zero : pairOrbitIdx φ (g e) = 0 := by
      have h0_lt : 0 < L := by omega
      have hiter : g^[pairOrbitIdx φ (g e)] x₀ = g^[0] x₀ := by
        have hstep : g e = g^[pairOrbitIdx φ e + 1] x₀ := by
          rw [Function.iterate_succ_apply', hi_spec]
        rw [hj_spec, hstep, hi_last, Nat.sub_add_cancel (by omega),
          Function.iterate_minimalPeriod, Function.iterate_zero_apply]
      exact (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod hj_lt h0_lt).mp hiter
    have h0_ne : (0 : ℕ) ≠ L - 1 := by omega
    simp only [pairOrbitColorFn, hrep, L, x₀, g, hi_last, hj_zero, h0_ne, ↓reduceIte,
      Nat.zero_mod]
    decide
  · have hi_succ_lt : pairOrbitIdx φ e + 1 < L := by omega
    have hj_succ : pairOrbitIdx φ (g e) = pairOrbitIdx φ e + 1 := by
      have hiter : g^[pairOrbitIdx φ (g e)] x₀ = g^[pairOrbitIdx φ e + 1] x₀ := by
        rw [hj_spec, Function.iterate_succ_apply', hi_spec]
      exact (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod hj_lt hi_succ_lt).mp hiter
    by_cases hj_last : pairOrbitIdx φ e + 1 = L - 1
    · simp only [pairOrbitColorFn, hrep, L, x₀, g, hi_last, hj_succ, hj_last, ↓reduceIte]
      split_ifs <;> decide
    · simp only [pairOrbitColorFn, hrep, L, x₀, g, hi_last, hj_succ, hj_last, ↓reduceIte]
      by_cases hpar : pairOrbitIdx φ e % 2 = 0
      · have hpar' : (pairOrbitIdx φ e + 1) % 2 ≠ 0 := by omega
        simp only [hpar, hpar', ↓reduceIte]
        decide
      · have hpar' : (pairOrbitIdx φ e + 1) % 2 = 0 := by omega
        simp only [hpar, hpar', ↓reduceIte]
        decide

private lemma exists_movedPairs_three_coloring (φ : Equiv.Perm V) :
    ∃ C : Fin 3 → Finset (Sym2 V),
      (∀ r, C r ⊆ movedPairs φ) ∧
      Pairwise (fun r₁ r₂ : Fin 3 ↦ Disjoint (C r₁) (C r₂)) ∧
      (Finset.univ : Finset (Fin 3)).biUnion C = movedPairs φ ∧
      ∀ r, ∀ e₁ ∈ C r, ∀ e₂ ∈ C r, e₁ ≠ e₂ →
        Disjoint ({e₁, Sym2.map φ e₁} : Finset (Sym2 V)) {e₂, Sym2.map φ e₂} := by
  refine ⟨fun r ↦ (movedPairs φ).filter (fun e ↦ pairOrbitColorFn φ e = r), ?_, ?_, ?_, ?_⟩
  · intro r
    exact Finset.filter_subset _ _
  · intro r₁ r₂ hne
    rw [Finset.disjoint_left]
    intro e he₁ he₂
    simp only [Finset.mem_filter] at he₁ he₂
    exact hne (he₁.2.symm.trans he₂.2)
  · ext e
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
    exact ⟨fun ⟨_, he, _⟩ ↦ he, fun he ↦ ⟨pairOrbitColorFn φ e, he, rfl⟩⟩
  · intro r e₁ he₁ e₂ he₂ hne
    simp only [Finset.mem_filter] at he₁ he₂
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx₁ hx₂
    rcases hx₁ with rfl | rfl <;> rcases hx₂ with h | h
    · exact hne h
    · exact pairOrbitColorFn_map_ne he₂.1 (by rw [← h, he₁.2, he₂.2])
    · exact pairOrbitColorFn_map_ne he₁.1 (by rw [h, he₂.2, he₁.2])
    · exact hne (sym2_map_injective φ h)

end ExistsColoring

end ColoringHelpers

section Coloring

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Canonical 3-coloring class `r : Fin 3` of `movedPairs φ`, partitioning `movedPairs φ` into
three subsets within each of which all 2-element orbit segments `{e, Sym2.map φ e}` are pairwise
disjoint. -/
noncomputable def movedPairsColor (φ : Equiv.Perm V) (r : Fin 3) : Finset (Sym2 V) :=
  @dite _
    (∃ C : Fin 3 → Finset (Sym2 V),
      (∀ s, C s ⊆ movedPairs φ) ∧
      Pairwise (fun s₁ s₂ : Fin 3 ↦ Disjoint (C s₁) (C s₂)) ∧
      (Finset.univ : Finset (Fin 3)).biUnion C = movedPairs φ ∧
      ∀ s, ∀ e₁ ∈ C s, ∀ e₂ ∈ C s, e₁ ≠ e₂ →
        Disjoint ({e₁, Sym2.map φ e₁} : Finset (Sym2 V)) {e₂, Sym2.map φ e₂})
    (Classical.propDecidable _)
    (fun h ↦ Classical.choose h r)
    (fun _ ↦ ∅)

private lemma movedPairsColor_eq_choose (φ : Equiv.Perm V) (r : Fin 3) :
    movedPairsColor φ r = Classical.choose (exists_movedPairs_three_coloring φ) r := by
  classical
  have hex := exists_movedPairs_three_coloring φ
  simp only [movedPairsColor, dite_eq_left hex]

/-- Each color class `movedPairsColor φ r` is a subset of `movedPairs φ`. -/
theorem movedPairsColor_subset (φ : Equiv.Perm V) (r : Fin 3) :
    movedPairsColor φ r ⊆ movedPairs φ := by
  rw [movedPairsColor_eq_choose]
  exact (Classical.choose_spec (exists_movedPairs_three_coloring φ)).1 r

/-- Distinct color classes of `movedPairsColor φ` are disjoint. -/
theorem pairwiseDisjoint_movedPairsColor (φ : Equiv.Perm V) :
    Pairwise (fun r₁ r₂ : Fin 3 ↦ Disjoint (movedPairsColor φ r₁) (movedPairsColor φ r₂)) := by
  intro r₁ r₂ hne
  rw [movedPairsColor_eq_choose, movedPairsColor_eq_choose]
  exact (Classical.choose_spec (exists_movedPairs_three_coloring φ)).2.1 hne

/-- The three color classes `movedPairsColor φ r` (`r : Fin 3`) partition `movedPairs φ`. -/
theorem biUnion_movedPairsColor (φ : Equiv.Perm V) :
    (Finset.univ : Finset (Fin 3)).biUnion (movedPairsColor φ) = movedPairs φ := by
  have hfun : movedPairsColor φ = Classical.choose (exists_movedPairs_three_coloring φ) := by
    ext r e
    rw [movedPairsColor_eq_choose]
  rw [hfun]
  exact (Classical.choose_spec (exists_movedPairs_three_coloring φ)).2.2.1

/-- Summing a function over `movedPairs φ` decomposes into the sum over the three color classes
`movedPairsColor φ r`. -/
theorem sum_movedPairs_eq_sum_movedPairsColor {M : Type*} [AddCommMonoid M]
    (φ : Equiv.Perm V) (f : Sym2 V → M) :
    ∑ e ∈ movedPairs φ, f e = ∑ r : Fin 3, ∑ e ∈ movedPairsColor φ r, f e := by
  rw [← biUnion_movedPairsColor φ, Finset.sum_biUnion]
  intro r₁ _ r₂ _ hne
  exact pairwiseDisjoint_movedPairsColor φ hne

/-- Within any single color class `movedPairsColor φ r`, distinct pairs `e₁ ≠ e₂` yield disjoint
2-element orbit segments `{e₁, Sym2.map φ e₁}` and `{e₂, Sym2.map φ e₂}`. -/
theorem disjoint_pair_of_mem_movedPairsColor {φ : Equiv.Perm V} {r : Fin 3} {e₁ e₂ : Sym2 V}
    (he₁ : e₁ ∈ movedPairsColor φ r) (he₂ : e₂ ∈ movedPairsColor φ r) (hne : e₁ ≠ e₂) :
    Disjoint ({e₁, Sym2.map φ e₁} : Finset (Sym2 V)) {e₂, Sym2.map φ e₂} := by
  rw [movedPairsColor_eq_choose] at he₁ he₂
  exact (Classical.choose_spec (exists_movedPairs_three_coloring φ)).2.2.2 r e₁ he₁ e₂ he₂ hne

end Coloring

/-! ### 5. Transposition specialization and central binomial lower bound -/

section Transposition

variable {V : Type*}

/-- For distinct vertices `u ≠ v` and any `w : V`, the unordered pairs `s(u, w)` and `s(v, w)` are
distinct. -/
theorem sym2_mk_ne_of_ne {u v : V} (hu : u ≠ v) (w : V) :
    s(u, w) ≠ s(v, w) := by
  rwa [ne_eq, Sym2.congr_left]

section FiniteTransposition

variable [Fintype V] [DecidableEq V]

/-- For `w ∈ (Finset.univ.erase u).erase v`, the unordered pair `s(u, w)` is non-diagonal. -/
theorem not_isDiag_left_of_mem_erase {u v w : V}
    (hw : w ∈ (Finset.univ.erase u).erase v) :
    ¬ (s(u, w)).IsDiag := by
  rw [Sym2.mk_isDiag_iff]
  exact (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).1.symm

/-- For `w ∈ (Finset.univ.erase u).erase v`, the unordered pair `s(v, w)` is non-diagonal. -/
theorem not_isDiag_right_of_mem_erase {u v w : V}
    (hw : w ∈ (Finset.univ.erase u).erase v) :
    ¬ (s(v, w)).IsDiag := by
  rw [Sym2.mk_isDiag_iff]
  exact (Finset.mem_erase.mp hw).1.symm

/-- For `w₁ ∈ (Finset.univ.erase u).erase v` and any `w₂ ≠ w₁`, the swap pair sets
`{s(u, w₁), s(v, w₁)}` and `{s(u, w₂), s(v, w₂)}` are disjoint. -/
theorem disjoint_swap_pair_of_mem_erase {u v w₁ w₂ : V}
    (hw₁ : w₁ ∈ (Finset.univ.erase u).erase v) (hne : w₁ ≠ w₂) :
    Disjoint ({s(u, w₁), s(v, w₁)} : Finset (Sym2 V)) {s(u, w₂), s(v, w₂)} := by
  have hw₁v : w₁ ≠ v := (Finset.mem_erase.mp hw₁).1
  have hw₁u : w₁ ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp hw₁).2).1
  rw [Finset.disjoint_left]
  intro e he₁ he₂
  simp only [Finset.mem_insert, Finset.mem_singleton] at he₁ he₂
  rcases he₁ with rfl | rfl <;> rcases he₂ with h | h <;>
    simp only [Sym2.eq_iff] at h <;> grind

/-- The 2-element swap pair sets `{s(u, w), s(v, w)}` are pairwise disjoint across
`w ∈ (Finset.univ.erase u).erase v`. -/
theorem pairwiseDisjoint_swap_pair (u v : V) :
    ((Finset.univ.erase u).erase v : Set V).PairwiseDisjoint
      (fun w ↦ ({s(u, w), s(v, w)} : Finset (Sym2 V))) :=
  fun _ hw₁ _ _ hne ↦ disjoint_swap_pair_of_mem_erase hw₁ hne

/-- The unordered pairs moved by a transposition `Equiv.swap u v` (`u ≠ v`) decompose as the
disjoint union of `{s(u, w), s(v, w)}` over `w ∈ (Finset.univ.erase u).erase v`. -/
theorem movedPairs_swap_eq_biUnion {u v : V} (hu : u ≠ v) :
    movedPairs (Equiv.swap u v) =
      ((Finset.univ.erase u).erase v).biUnion (fun w ↦ {s(u, w), s(v, w)}) := by
  ext e
  simp only [Finset.mem_biUnion, Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_insert,
    Finset.mem_singleton, mem_movedPairs_iff]
  refine ⟨?_, ?_⟩
  · induction e using Sym2.ind with | _ x y =>
    rintro ⟨hnd, hmov⟩
    have hxy : x ≠ y := by rwa [Sym2.mk_isDiag_iff] at hnd
    rw [Sym2.map_mk, ne_eq] at hmov
    by_cases hxu : x = u
    · subst hxu
      refine ⟨y, ⟨?_, hxy.symm⟩, Or.inl rfl⟩
      intro hyv
      subst hyv
      exact hmov (by simp [Sym2.eq_swap])
    · by_cases hxv : x = v
      · subst hxv
        refine ⟨y, ⟨hxy.symm, ?_⟩, Or.inr rfl⟩
        intro hyu
        subst hyu
        exact hmov (by simp [Sym2.eq_swap])
      · by_cases hyu : y = u
        · subst hyu
          exact ⟨x, ⟨hxv, hxu⟩, Or.inl Sym2.eq_swap⟩
        · by_cases hyv : y = v
          · subst hyv
            exact ⟨x, ⟨hxv, hxu⟩, Or.inr Sym2.eq_swap⟩
          · exfalso
            apply hmov
            rw [Equiv.swap_apply_of_ne_of_ne hxu hxv, Equiv.swap_apply_of_ne_of_ne hyu hyv]
  · rintro ⟨w, ⟨hwv, hwu⟩, rfl | rfl⟩
    · refine ⟨by simpa [Sym2.mk_isDiag_iff] using hwu.symm, ?_⟩
      rw [Sym2.map_mk, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hwu hwv]
      exact (sym2_mk_ne_of_ne hu w).symm
    · refine ⟨by simpa [Sym2.mk_isDiag_iff] using hwv.symm, ?_⟩
      rw [Sym2.map_mk, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hwu hwv]
      exact sym2_mk_ne_of_ne hu w

/-- For distinct vertices `u ≠ v` and ring-valued pair functions `a b : Sym2 V → R`, the sum of
`a e * (b e - b (Sym2.map (Equiv.swap u v) e))` over `movedPairs (Equiv.swap u v)` collapses to
`∑ w ∈ (Finset.univ.erase u).erase v, (a s(u, w) - a s(v, w)) * (b s(u, w) - b s(v, w))`. -/
theorem sum_movedPairs_swap_eq {R : Type*} [CommRing R] {u v : V} (hu : u ≠ v)
    (a b : Sym2 V → R) :
    ∑ e ∈ movedPairs (Equiv.swap u v), a e * (b e - b (Sym2.map (Equiv.swap u v) e)) =
      ∑ w ∈ (Finset.univ.erase u).erase v,
        (a s(u, w) - a s(v, w)) * (b s(u, w) - b s(v, w)) := by
  rw [movedPairs_swap_eq_biUnion hu, Finset.sum_biUnion (pairwiseDisjoint_swap_pair u v)]
  refine Finset.sum_congr rfl fun w hw ↦ ?_
  have hwv : w ≠ v := (Finset.mem_erase.mp hw).1
  have hwu : w ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).1
  rw [Finset.sum_pair (sym2_mk_ne_of_ne hu w)]
  have hmap_u : Sym2.map (Equiv.swap u v) s(u, w) = s(v, w) := by
    rw [Sym2.map_mk, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hwu hwv]
  have hmap_v : Sym2.map (Equiv.swap u v) s(v, w) = s(u, w) := by
    rw [Sym2.map_mk, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hwu hwv]
  rw [hmap_u, hmap_v]
  ring

end FiniteTransposition

end Transposition

/-! ### 6. Tilted central binomial and exponential bounds -/

section BinomialBounds

/-- Elementary lower bound on the tilted central binomial probability term
`C(t, ⌊t / 2⌋ + 1) * r ^ (⌊t / 2⌋ + 1) * (1 - r) ^ (t - (⌊t / 2⌋ + 1))` with
`r = (1 - 2 * θ) / 2` for `2 ≤ t` and `0 ≤ θ ≤ 1 / 4`. -/
theorem central_binomial_tilted_ge {t : ℕ} {θ : ℝ}
    (ht : 2 ≤ t) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1 / 4) :
    (1 / (8 * (t + 1 : ℝ))) * (1 - 4 * θ ^ 2) ^ (t - (t / 2 + 1)) ≤
      (t.choose (t / 2 + 1) : ℝ) * ((1 - 2 * θ) / 2) ^ (t / 2 + 1) *
        (1 - (1 - 2 * θ) / 2) ^ (t - (t / 2 + 1)) := by
  let r : ℝ := (1 - 2 * θ) / 2
  have hr_ge : 1 / 4 ≤ r := by
    dsimp [r]
    linarith
  have hr_prod : r * (1 - r) = (1 - 4 * θ ^ 2) / 4 := by
    dsimp [r]
    ring
  have h1m4_nonneg : 0 ≤ 1 - 4 * θ ^ 2 := by nlinarith
  rcases Nat.even_or_odd' t with ⟨m, rfl | rfl⟩
  · have hm1 : 1 ≤ m := by omega
    have hdiv : 2 * m / 2 = m := by omega
    have hsub : 2 * m - (m + 1) = m - 1 := by omega
    change (1 / (8 * ((2 * m : ℕ) + 1 : ℝ))) * (1 - 4 * θ ^ 2) ^ (2 * m - (2 * m / 2 + 1)) ≤
      ((2 * m).choose (2 * m / 2 + 1) : ℝ) * r ^ (2 * m / 2 + 1) *
        (1 - r) ^ (2 * m - (2 * m / 2 + 1))
    rw [hdiv, hsub]
    have hexp : m + 1 = (m - 1) + 2 := by omega
    have hrpow :
        r ^ (m + 1) * (1 - r) ^ (m - 1) =
          r ^ 2 * ((1 - 4 * θ ^ 2) ^ (m - 1) / (4 : ℝ) ^ (m - 1)) := by
      rw [hexp, pow_add, mul_comm (r ^ (m - 1)) (r ^ 2), mul_assoc, ← mul_pow, hr_prod,
        div_pow (1 - 4 * θ ^ 2) 4 (m - 1)]
    rw [mul_assoc ((2 * m).choose (m + 1) : ℝ), hrpow]
    have hchoose_nat : 4 ^ m ≤ 2 * (m + 1) * (2 * m).choose (m + 1) := by
      have hc1 : (2 * m).choose (m + 1) * (m + 1) = (2 * m).choose m * m := by
        have h := Nat.choose_succ_right_eq (2 * m) m
        have h2m : 2 * m - m = m := by omega
        rwa [h2m] at h
      calc
        4 ^ m ≤ 2 * m * m.centralBinom := Nat.four_pow_le_two_mul_self_mul_centralBinom m hm1
        _ = 2 * ((2 * m).choose m * m) := by
            rw [Nat.centralBinom_eq_two_mul_choose]
            ring
        _ = 2 * ((2 * m).choose (m + 1) * (m + 1)) := by rw [hc1]
        _ = 2 * (m + 1) * (2 * m).choose (m + 1) := by ring
    have hchoose_real : (4 : ℝ) ^ m / (2 * (m + 1 : ℝ)) ≤ ((2 * m).choose (m + 1) : ℝ) := by
      rw [div_le_iff₀ (by positivity)]
      exact_mod_cast (by simpa [mul_comm] using hchoose_nat)
    have hr2_ge : (1 / 16 : ℝ) ≤ r ^ 2 := by nlinarith
    have hpow4 : (4 : ℝ) ^ m = 4 * (4 : ℝ) ^ (m - 1) := by
      conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
    have hcoeff :
        1 / (8 * ((2 * m : ℕ) + 1 : ℝ)) ≤
          ((2 * m).choose (m + 1) : ℝ) * (r ^ 2 / (4 : ℝ) ^ (m - 1)) := by
      have hm_le : (8 * (m + 1 : ℝ)) ≤ 8 * ((2 * m : ℕ) + 1 : ℝ) := by
        push_cast
        linarith
      calc
        1 / (8 * ((2 * m : ℕ) + 1 : ℝ))
          ≤ 1 / (8 * (m + 1 : ℝ)) :=
            one_div_le_one_div_of_le (by positivity) hm_le
        _ = ((4 : ℝ) ^ m / (2 * (m + 1 : ℝ))) * ((1 / 16 : ℝ) / (4 : ℝ) ^ (m - 1)) := by
            rw [hpow4]
            field_simp
            ring
        _ ≤ ((2 * m).choose (m + 1) : ℝ) * (r ^ 2 / (4 : ℝ) ^ (m - 1)) := by
            gcongr
    calc
      (1 / (8 * ((2 * m : ℕ) + 1 : ℝ))) * (1 - 4 * θ ^ 2) ^ (m - 1)
        ≤ (((2 * m).choose (m + 1) : ℝ) * (r ^ 2 / (4 : ℝ) ^ (m - 1))) *
            (1 - 4 * θ ^ 2) ^ (m - 1) := by
          gcongr
      _ = ((2 * m).choose (m + 1) : ℝ) *
            (r ^ 2 * ((1 - 4 * θ ^ 2) ^ (m - 1) / (4 : ℝ) ^ (m - 1))) := by
          ring
  · have hdiv : (2 * m + 1) / 2 = m := by omega
    have hsub : 2 * m + 1 - (m + 1) = m := by omega
    change (1 / (8 * ((2 * m + 1 : ℕ) + 1 : ℝ))) *
        (1 - 4 * θ ^ 2) ^ (2 * m + 1 - ((2 * m + 1) / 2 + 1)) ≤
      ((2 * m + 1).choose ((2 * m + 1) / 2 + 1) : ℝ) * r ^ ((2 * m + 1) / 2 + 1) *
        (1 - r) ^ (2 * m + 1 - ((2 * m + 1) / 2 + 1))
    rw [hdiv, hsub]
    have hrpow :
        r ^ (m + 1) * (1 - r) ^ m = r * ((1 - 4 * θ ^ 2) ^ m / (4 : ℝ) ^ m) := by
      rw [pow_succ', mul_assoc, ← mul_pow, hr_prod, div_pow]
    rw [mul_assoc ((2 * m + 1).choose (m + 1) : ℝ), hrpow]
    have hchoose_nat : 4 ^ m ≤ (m + 1) * (2 * m + 1).choose (m + 1) := by
      have hsymm : (2 * m + 1).choose (m + 1) = (2 * m + 1).choose m := by
        rw [show 2 * m + 1 = m + (m + 1) by omega, Nat.choose_symm_add]
      rw [hsymm]
      exact Nat.four_pow_le_add_one_mul_choose m
    have hchoose_real : (4 : ℝ) ^ m / (m + 1 : ℝ) ≤ ((2 * m + 1).choose (m + 1) : ℝ) := by
      rw [div_le_iff₀ (by positivity)]
      exact_mod_cast (by simpa [mul_comm] using hchoose_nat)
    have hcoeff :
        1 / (8 * ((2 * m + 1 : ℕ) + 1 : ℝ)) ≤
          ((2 * m + 1).choose (m + 1) : ℝ) * (r / (4 : ℝ) ^ m) := by
      have hm_le : 4 * (m + 1 : ℝ) ≤ 8 * ((2 * m + 1 : ℕ) + 1 : ℝ) := by
        push_cast
        linarith
      calc
        1 / (8 * ((2 * m + 1 : ℕ) + 1 : ℝ))
          ≤ 1 / (4 * (m + 1 : ℝ)) :=
            one_div_le_one_div_of_le (by positivity) hm_le
        _ = ((4 : ℝ) ^ m / (m + 1 : ℝ)) * ((1 / 4 : ℝ) / (4 : ℝ) ^ m) := by
            field_simp
        _ ≤ ((2 * m + 1).choose (m + 1) : ℝ) * (r / (4 : ℝ) ^ m) := by
            gcongr
    calc
      (1 / (8 * ((2 * m + 1 : ℕ) + 1 : ℝ))) * (1 - 4 * θ ^ 2) ^ m
        ≤ (((2 * m + 1).choose (m + 1) : ℝ) * (r / (4 : ℝ) ^ m)) * (1 - 4 * θ ^ 2) ^ m := by
          gcongr
      _ = ((2 * m + 1).choose (m + 1) : ℝ) * (r * ((1 - 4 * θ ^ 2) ^ m / (4 : ℝ) ^ m)) := by
          ring

/-- For `0 ≤ x ≤ 1 / 2` and `m : ℕ`, `Real.exp (-(2 * m * x)) ≤ (1 - x) ^ m`. -/
theorem exp_neg_two_mul_le_one_sub_pow {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) (m : ℕ) :
    Real.exp (-(2 * (m : ℝ) * x)) ≤ (1 - x) ^ m := by
  have h1mx : 0 ≤ 1 - x := by linarith
  have hexp_ge : 2 * x + 1 ≤ Real.exp (2 * x) := Real.add_one_le_exp (2 * x)
  have hprod_ge : 1 ≤ (1 - x) * Real.exp (2 * x) := by
    calc
      1 ≤ (1 - x) * (2 * x + 1) := by nlinarith
      _ ≤ (1 - x) * Real.exp (2 * x) := mul_le_mul_of_nonneg_left hexp_ge h1mx
  have hbase : Real.exp (-(2 * x)) ≤ 1 - x := by
    calc
      Real.exp (-(2 * x))
        = Real.exp (-(2 * x)) * 1 := (mul_one _).symm
      _ ≤ Real.exp (-(2 * x)) * ((1 - x) * Real.exp (2 * x)) :=
          mul_le_mul_of_nonneg_left hprod_ge (Real.exp_nonneg _)
      _ = (1 - x) * (Real.exp (-(2 * x)) * Real.exp (2 * x)) := by ring
      _ = (1 - x) * Real.exp (-(2 * x) + 2 * x) := by rw [← Real.exp_add]
      _ = 1 - x := by simp
  calc
    Real.exp (-(2 * (m : ℝ) * x))
      = Real.exp ((m : ℝ) * (-(2 * x))) := by ring_nf
    _ = (Real.exp (-(2 * x))) ^ m := Real.exp_nat_mul (-(2 * x)) m
    _ ≤ (1 - x) ^ m := pow_le_pow_left₀ (Real.exp_nonneg _) hbase m

end BinomialBounds

end Papers.arxiv_2103_00624
