module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel A. Espinosa-García, Amanda
   Montejano, Edgardo Roldán-Pensado, J. David Suárez, "Sidon-Ramsey and $B_{h}$-Ramsey
   numbers", arXiv:2111.08076, https://arxiv.org/abs/2111.08076. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Additive.HigherSidon
public import PaperLib.Combinatorics.Additive.Sidon
public import PaperLib.Combinatorics.Additive.SidonDiscrepancy.Singer
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Order.Lattice.Nat
public import TauCeti.Data.Sym.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Sidon-Ramsey and $B_h$-Ramsey Numbers: Definitions, Partitions, and Box Embeddings

This module formalizes under standard Lean axioms the foundational definitions, extremal
density parameters, partition predicates, Ramsey parameters, benchmark identities, pigeonhole
inequalities, and mixed-radix interval-to-box reductions for Sidon sets and $B_h$-sets in integer
intervals and $d$-dimensional integer boxes (all in `namespace Papers.arxiv_2111_08076`).

## Main declarations

* `isAddSidonOfOrder_one_iff_sym_ofFn`, `isAddSidonOfOrder_one_iff_multiset_ofFn`,
  `isAddSidonOfOrder_vadd_set_iff`, `isAddSidonOfOrder_of_image`,
  `isAddSidonOfOrder_image_of_sum_imp`, `isAddSidonOfOrder_Icc_one_two`,
  `not_isAddSidonOfOrder_Icc_one_three`: tuple/multiset characterizations, translation invariance,
  sum-reflecting pushforwards/pullbacks, and small-interval benchmarks for $B_h$-sets.
* `maxBhCardIcc`, `intBox`, `maxBhCardBox`, `maxBhCardIcc_pow_le`, `maxBhCardBox_pow_le`:
  interval and box $B_h$ density parameters $F_h(n)$ and $F_h(n_1, \dots, n_d)$, agreement with
  `PaperLib.Int.maxSidonCardIcc` at $h = 2$, dimension-one specialization, and counting upper
  bounds.
* `HasSidonPartition`, `HasBhPartition`, `hasBhPartition_iff_exists_coloring`,
  `hasBhPartition_of_cover`, `hasBhPartition_Icc_of_zmod`, `card_le_mul_of_hasBhPartition`:
  Sidon and $B_h$ $k$-partitions, coloring/cover characterizations, modular lifting, and pigeonhole
  bounds.
* `bhRamseyNumber`, `sidonRamseyNumber`, `bhRamseyNumber_one`, `sidonRamseyNumber_one`,
  `bhRamseyNumber_strictMono`, `boxBhRamsey`, `boxBhRamsey_dim_one_bhRamseyNumber`:
  $\mathrm{BR}_h(k)$, $\mathrm{SR}(k)$, $\mathrm{br}_h(n_1, \dots, n_d)$, exact values at $k = 1$,
  strict monotonicity, and one-dimensional duality $\mathrm{br}_h(\mathrm{BR}_h(k)) = k$.
* `boxPrefixProd`, `mixedRadixCoords`, `intIntervalToBox`, `boxLinearEval`,
  `bijOn_intIntervalToBox`, `maxBhCardIcc_le_maxBhCardBox`,
  `hasBhPartition_intBox_of_hasBhPartition_Icc`, `boxBhRamsey_le_dim_one_prod`:
  prefix products $N_i$, mixed-radix bijection $\varphi : [1, N] \to \prod_{j=1}^d [1, n_j]$, the
  lower bound $F_h(n_1 \cdots n_d) \le F_h(n_1, \dots, n_d)$, and $B_h$-partition transfer.

## Source correspondence

In `elbueno3107.tex` (`arXiv:2111.08076v2`):
* Section 1 and Section 2 (lines 69–153): `maxBhCardIcc`, `HasSidonPartition`,
  `HasBhPartition`, `sidonRamseyNumber`, `bhRamseyNumber`, `le_mul_maxBhCardIcc_of_hasBhPartition`,
  `pred_bhRamseyNumber_le_mul_maxBhCardIcc`, `hasBhPartition_Icc_of_zmod`.
* Section 1 and Section 3 (lines 103, 209–218, 362–365, 378–380): `intBox`,
  `maxBhCardBox`, `boxBhRamsey`, `boxBhRamsey_dim_one_bhRamseyNumber`, `boxPrefixProd`,
  `mixedRadixCoords`, `intIntervalToBox`, `boxLinearEval`, Equation (4)
  (`maxBhCardIcc_le_maxBhCardBox`), `hasBhPartition_intBox_of_hasBhPartition_Icc`,
  `boxBhRamsey_le_dim_one_prod`.

## Formalization notes

None.
-/

public section

open Finset Function
open scoped Pointwise

namespace Papers.arxiv_2111_08076

/-! ### 1. $B_h$-Set Characterizations, Invariances, and Small-Interval Benchmarks -/

section BhBasic

variable {α β : Type*} [AddCommMonoid α] [AddCommMonoid β]

private lemma sym_ofFn_sum {h : ℕ} (u : Fin h → α) :
    ((Sym.ofFn u : Sym α h) : Multiset α).sum = ∑ i, u i := by
  rw [Sym.coe_ofFn, Multiset.sum_coe, List.sum_ofFn]

/-- Ordered-tuple characterization of an additive $B_h$-set (`Set.IsAddSidonOfOrder S h 1`) via
equality in the symmetric power `Sym α h`. -/
theorem isAddSidonOfOrder_one_iff_sym_ofFn {S : Set α} {h : ℕ} :
    Set.IsAddSidonOfOrder S h 1 ↔
      ∀ u v : Fin h → α, (∀ i, u i ∈ S) → (∀ i, v i ∈ S) →
        ∑ i, u i = ∑ i, v i → Sym.ofFn u = Sym.ofFn v := by
  classical
  rw [Set.isAddSidonOfOrder_iff]
  refine ⟨fun hS u v hu hv hsum ↦ ?_, fun hfn p F hF ↦ ?_⟩
  · let m₁ : Sym α h := Sym.ofFn u
    let m₂ : Sym α h := Sym.ofFn v
    have hm₁ : (∀ a ∈ m₁, a ∈ S) ∧ (m₁ : Multiset α).sum = ∑ i, u i :=
      ⟨fun a ha ↦ by obtain ⟨i, rfl⟩ := Sym.mem_ofFn.mp ha; exact hu i, sym_ofFn_sum u⟩
    have hm₂ : (∀ a ∈ m₂, a ∈ S) ∧ (m₂ : Multiset α).sum = ∑ i, u i :=
      ⟨fun a ha ↦ by obtain ⟨i, rfl⟩ := Sym.mem_ofFn.mp ha; exact hv i,
       (sym_ofFn_sum v).trans hsum.symm⟩
    have hcard := hS (∑ i, u i) {m₁, m₂} fun m hm ↦ by
      rcases Finset.mem_insert.mp hm with rfl | hm'
      · exact hm₁
      · exact (Finset.mem_singleton.mp hm') ▸ hm₂
    by_contra hne
    have hpair : #({m₁, m₂} : Finset (Sym α h)) = 2 := Finset.card_pair hne
    omega
  · refine Finset.card_le_one.mpr fun m₁ hm₁ m₂ hm₂ ↦ ?_
    obtain ⟨u, rfl⟩ := Sym.ofFn_surjective m₁
    obtain ⟨v, rfl⟩ := Sym.ofFn_surjective m₂
    have hu : ∀ i, u i ∈ S := fun i ↦ (hF _ hm₁).1 (u i) (Sym.mem_ofFn.mpr ⟨i, rfl⟩)
    have hv : ∀ i, v i ∈ S := fun i ↦ (hF _ hm₂).1 (v i) (Sym.mem_ofFn.mpr ⟨i, rfl⟩)
    have hsum : ∑ i, u i = ∑ i, v i := by
      rw [← sym_ofFn_sum u, (hF _ hm₁).2, ← (hF _ hm₂).2, sym_ofFn_sum v]
    exact hfn u v hu hv hsum

/-- Ordered-tuple characterization of an additive $B_h$-set (`Set.IsAddSidonOfOrder S h 1`) via
equality of underlying multisets `(List.ofFn u : Multiset α) = (List.ofFn v : Multiset α)`. -/
theorem isAddSidonOfOrder_one_iff_multiset_ofFn {S : Set α} {h : ℕ} :
    Set.IsAddSidonOfOrder S h 1 ↔
      ∀ u v : Fin h → α, (∀ i, u i ∈ S) → (∀ i, v i ∈ S) →
        ∑ i, u i = ∑ i, v i → (List.ofFn u : Multiset α) = (List.ofFn v : Multiset α) := by
  rw [isAddSidonOfOrder_one_iff_sym_ofFn]
  refine forall₅_congr fun u v _ _ _ ↦ ?_
  rw [← Sym.coe_injective.eq_iff, Sym.coe_ofFn, Sym.coe_ofFn]

/-- Ordered-tuple characterization of an additive $B_h$-set via permutation equivalence. -/
theorem isAddSidonOfOrder_one_iff_exists_perm {S : Set α} {h : ℕ} :
    Set.IsAddSidonOfOrder S h 1 ↔
      ∀ u v : Fin h → α, (∀ i, u i ∈ S) → (∀ i, v i ∈ S) →
        ∑ i, u i = ∑ i, v i → ∃ σ : Equiv.Perm (Fin h), u ∘ σ = v := by
  simp_rw [isAddSidonOfOrder_one_iff_sym_ofFn, Sym.ofFn_eq_ofFn_iff]

/-- Every additive $B_h$-set of order `2 ≤ h` is an additive Sidon set (`Set.IsAddSidon`). -/
theorem isAddSidon_of_isAddSidonOfOrder {S : Set α} {h : ℕ} (hh : 2 ≤ h)
    (hS : Set.IsAddSidonOfOrder S h 1) : Set.IsAddSidon S := by
  induction h, hh using Nat.le_induction with
  | base => exact Set.isAddSidonOfOrder_two_one_iff_isAddSidon.mp hS
  | succ m hm ih => exact ih (hS.of_succ (by omega))

/-- Pullback of the $B_h$-set property along a map `f` injective on `S` that preserves equality of
$h$-fold sums on `S`. -/
theorem isAddSidonOfOrder_of_image {S : Set α} {f : α → β} {h : ℕ} (hinj : S.InjOn f)
    (hsum_map : ∀ u v : Fin h → α, (∀ i, u i ∈ S) → (∀ i, v i ∈ S) →
      ∑ i, u i = ∑ i, v i → ∑ i, f (u i) = ∑ i, f (v i))
    (hfS : Set.IsAddSidonOfOrder (f '' S) h 1) : Set.IsAddSidonOfOrder S h 1 := by
  rw [isAddSidonOfOrder_one_iff_exists_perm] at hfS ⊢
  intro u v hu hv hsum
  obtain ⟨σ, hσ⟩ := hfS (f ∘ u) (f ∘ v) (fun i ↦ Set.mem_image_of_mem f (hu i))
    (fun i ↦ Set.mem_image_of_mem f (hv i)) (hsum_map u v hu hv hsum)
  exact ⟨σ, funext fun i ↦ hinj (hu (σ i)) (hv i) (congrFun hσ i)⟩

/-- Pullback of the $B_h$-set property along an additive monoid homomorphism injective on `S`. -/
theorem isAddSidonOfOrder_of_addMonoidHom_image {S : Set α} (f : α →+ β) {h : ℕ}
    (hinj : S.InjOn f) (hfS : Set.IsAddSidonOfOrder (f '' S) h 1) :
    Set.IsAddSidonOfOrder S h 1 :=
  isAddSidonOfOrder_of_image hinj (fun _ _ _ _ hsum ↦ by rw [← map_sum, ← map_sum, hsum]) hfS

/-- Pushforward of the $B_h$-set property along a map `f` reflecting equality of $h$-fold sums. -/
theorem isAddSidonOfOrder_image_of_sum_imp {S : Set α} {f : α → β} {h : ℕ}
    (hrefl : ∀ u v : Fin h → α, (∀ i, u i ∈ S) → (∀ i, v i ∈ S) →
      ∑ i, f (u i) = ∑ i, f (v i) → ∑ i, u i = ∑ i, v i)
    (hS : Set.IsAddSidonOfOrder S h 1) : Set.IsAddSidonOfOrder (f '' S) h 1 := by
  rw [isAddSidonOfOrder_one_iff_sym_ofFn] at hS ⊢
  intro u' v' hu' hv' hsum'
  choose u hu hfu using hu'
  choose v hv hfv using hv'
  have hsumf : ∑ i, f (u i) = ∑ i, f (v i) := by simpa [hfu, hfv] using hsum'
  have hmap := congrArg (Sym.map f) (hS u v hu hv (hrefl u v hu hv hsumf))
  rw [Sym.map_ofFn, Sym.map_ofFn, show f ∘ u = u' from funext hfu,
    show f ∘ v = v' from funext hfv] at hmap
  exact hmap

/-- Equivalence of the $B_h$-set property under an injective sum-preserving and sum-reflecting
map. -/
theorem isAddSidonOfOrder_image_iff {S : Set α} {f : α → β} {h : ℕ} (hinj : S.InjOn f)
    (hsum_iff : ∀ u v : Fin h → α, (∀ i, u i ∈ S) → (∀ i, v i ∈ S) →
      (∑ i, f (u i) = ∑ i, f (v i) ↔ ∑ i, u i = ∑ i, v i)) :
    Set.IsAddSidonOfOrder (f '' S) h 1 ↔ Set.IsAddSidonOfOrder S h 1 :=
  ⟨isAddSidonOfOrder_of_image hinj (fun u v hu hv h ↦ (hsum_iff u v hu hv).mpr h),
   isAddSidonOfOrder_image_of_sum_imp (fun u v hu hv h ↦ (hsum_iff u v hu hv).mp h)⟩

@[scoped simp]
theorem isAddSidonOfOrder_addEquiv_image_iff (e : α ≃+ β) {S : Set α} {h : ℕ} :
    Set.IsAddSidonOfOrder (e '' S) h 1 ↔ Set.IsAddSidonOfOrder S h 1 :=
  isAddSidonOfOrder_image_iff e.injective.injOn fun _ _ _ _ ↦ by
    rw [← map_sum, ← map_sum, e.injective.eq_iff]

end BhBasic

section BhGroup

variable {G : Type*} [AddCommGroup G]

/-- Additive $B_h$-sets in an additive commutative group are invariant under translation. -/
theorem isAddSidonOfOrder_vadd_set {S : Set G} {h : ℕ} (hS : Set.IsAddSidonOfOrder S h 1)
    (g : G) : Set.IsAddSidonOfOrder (g +ᵥ S) h 1 := by
  have heq : g +ᵥ S = (g + ·) '' S := Set.ext fun x ↦ by
    simp only [Set.mem_vadd_set, Set.mem_image, vadd_eq_add]
  rw [heq]
  refine isAddSidonOfOrder_image_of_sum_imp (fun _ _ _ _ hsum ↦ ?_) hS
  exact add_left_cancel (a := h • g) (by simpa [Finset.sum_add_distrib] using hsum)

/-- A translate `g +ᵥ S` in an additive commutative group is an additive $B_h$-set if and only if
`S` is an additive $B_h$-set. -/
@[scoped simp]
theorem isAddSidonOfOrder_vadd_set_iff {S : Set G} {g : G} {h : ℕ} :
    Set.IsAddSidonOfOrder (g +ᵥ S) h 1 ↔ Set.IsAddSidonOfOrder S h 1 :=
  ⟨fun h ↦ by simpa using isAddSidonOfOrder_vadd_set h (-g),
   fun h ↦ isAddSidonOfOrder_vadd_set h g⟩

end BhGroup

section BhSmallIntervals

private lemma count_two_eq_of_mem_Icc_one_two {h : ℕ} (w : Fin h → ℤ)
    (hw : ∀ i, w i ∈ (Finset.Icc (1 : ℤ) 2 : Set ℤ)) :
    ∑ i, w i = (h : ℤ) + #(Finset.univ.filter fun i : Fin h ↦ w i = 2) := by
  have hw_eq : ∀ i : Fin h, w i = 1 + if w i = 2 then 1 else 0 := fun i ↦ by
    have hi := Finset.mem_Icc.mp (Finset.mem_coe.mp (hw i))
    split_ifs <;> omega
  calc
    ∑ i, w i = ∑ i : Fin h, (1 + if w i = 2 then (1 : ℤ) else 0) :=
      Finset.sum_congr rfl fun i _ ↦ hw_eq i
    _ = (h : ℤ) + ∑ i : Fin h, if w i = 2 then (1 : ℤ) else 0 := by simp [Finset.sum_add_distrib]
    _ = (h : ℤ) + #(Finset.univ.filter fun i : Fin h ↦ w i = 2) := by simp [Finset.sum_boole]

/-- The two-element integer interval `{1, 2}` is an additive $B_h$-set for every order `h`. -/
theorem isAddSidonOfOrder_Icc_one_two (h : ℕ) :
    Set.IsAddSidonOfOrder (Finset.Icc (1 : ℤ) 2 : Set ℤ) h 1 := by
  rw [isAddSidonOfOrder_one_iff_sym_ofFn]
  intro u v hu hv hsum
  have hu_sum := count_two_eq_of_mem_Icc_one_two u hu
  have hv_sum := count_two_eq_of_mem_Icc_one_two v hv
  have hc2 :
      #(Finset.univ.filter fun i : Fin h ↦ u i = 2) =
        #(Finset.univ.filter fun i : Fin h ↦ v i = 2) := by omega
  refine Sym.coe_injective (Multiset.ext.mpr fun a ↦ ?_)
  rw [Sym.count_coe_ofFn, Sym.count_coe_ofFn]
  by_cases ha2 : a = 2
  · subst ha2; exact hc2
  by_cases ha1 : a = 1
  · subst ha1
    have hpart : ∀ (w : Fin h → ℤ), (∀ i, w i ∈ (Finset.Icc (1 : ℤ) 2 : Set ℤ)) →
        #(Finset.univ.filter fun i : Fin h ↦ w i = 2) +
          #(Finset.univ.filter fun i : Fin h ↦ w i = 1) = h := fun w hw ↦ by
      have hcompl : (Finset.univ.filter fun i : Fin h ↦ w i = 1) =
          (Finset.univ.filter fun i : Fin h ↦ ¬ w i = 2) := by
        ext i; have := Finset.mem_Icc.mp (Finset.mem_coe.mp (hw i))
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
      rw [hcompl, Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]
    have := hpart u hu; have := hpart v hv; omega
  · have h0 : ∀ (w : Fin h → ℤ), (∀ i, w i ∈ (Finset.Icc (1 : ℤ) 2 : Set ℤ)) →
        (Finset.univ.filter fun i : Fin h ↦ w i = a) = ∅ := fun w hw ↦
      Finset.filter_eq_empty_iff.mpr fun i _ ↦ by
        have := Finset.mem_Icc.mp (Finset.mem_coe.mp (hw i)); omega
    rw [h0 u hu, h0 v hv]

/-- For every `2 ≤ h`, the integer interval `{1, 2, 3}` is not an additive $B_h$-set, witnessed
by `(h - 1) · 1 + 3 = (h - 2) · 1 + 2 + 2`. -/
theorem not_isAddSidonOfOrder_Icc_one_three {h : ℕ} (hh : 2 ≤ h) :
    ¬ Set.IsAddSidonOfOrder (Finset.Icc (1 : ℤ) 3 : Set ℤ) h 1 := by
  rw [isAddSidonOfOrder_one_iff_sym_ofFn]
  intro hS
  let i₀ : Fin h := ⟨0, by omega⟩
  let i₁ : Fin h := ⟨1, by omega⟩
  have hi₀₁ : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  let u : Fin h → ℤ := fun i ↦ if i = i₀ then 3 else 1
  let v : Fin h → ℤ := fun i ↦ if i = i₀ ∨ i = i₁ then 2 else 1
  have hu : ∀ i, u i ∈ (Finset.Icc (1 : ℤ) 3 : Set ℤ) := fun i ↦ by
    simp only [u, Finset.mem_coe, Finset.mem_Icc]; split_ifs <;> omega
  have hv : ∀ i, v i ∈ (Finset.Icc (1 : ℤ) 3 : Set ℤ) := fun i ↦ by
    simp only [v, Finset.mem_coe, Finset.mem_Icc]; split_ifs <;> omega
  have hu_sum : ∑ i, u i = (h : ℤ) + 2 := by
    have hu_eq : ∀ i : Fin h, u i = 1 + if i = i₀ then 2 else 0 := fun i ↦ by
      simp only [u]; split_ifs <;> omega
    simp [hu_eq, Finset.sum_add_distrib]
  have hv_sum : ∑ i, v i = (h : ℤ) + 2 := by
    have hv_eq : ∀ i : Fin h,
        v i = 1 + (if i = i₀ then 1 else 0) + (if i = i₁ then 1 else 0) := fun i ↦ by
      rcases eq_or_ne i i₀ with rfl | h0
      · simp [v, hi₀₁]
      · rcases eq_or_ne i i₁ with rfl | h1
        · simp [v, hi₀₁.symm]
        · simp [v, h0, h1]
    calc
      ∑ i, v i = ∑ i : Fin h, (1 + (if i = i₀ then (1 : ℤ) else 0) +
          (if i = i₁ then (1 : ℤ) else 0)) := Finset.sum_congr rfl fun i _ ↦ hv_eq i
      _ = (h : ℤ) + 1 + 1 := by simp [Finset.sum_add_distrib]
      _ = (h : ℤ) + 2 := by ring
  have heq := hS u v hu hv (hu_sum.trans hv_sum.symm)
  have hmem3 : (3 : ℤ) ∈ Sym.ofFn v := by rw [← heq, Sym.mem_ofFn]; exact ⟨i₀, by simp [u]⟩
  obtain ⟨j, hj⟩ := Sym.mem_ofFn.mp hmem3
  simp only [v] at hj; split_ifs at hj <;> omega

end BhSmallIntervals

/-! ### 2. Interval and Box $B_h$ Density Parameters -/

section DensityParameters

/-- The extremal cardinality $F_h(n)$ of an additive $B_h$-subset of `{1, ..., n} ⊆ ℤ`. -/
def maxBhCardIcc (h n : ℕ) : ℕ :=
  ((Finset.Icc 1 (n : ℤ)).powerset.filter fun S : Finset ℤ ↦
    Set.IsAddSidonOfOrder (S : Set ℤ) h 1).sup Finset.card

theorem maxBhCardIcc_def (h n : ℕ) :
    maxBhCardIcc h n = ((Finset.Icc 1 (n : ℤ)).powerset.filter fun S : Finset ℤ ↦
      Set.IsAddSidonOfOrder (S : Set ℤ) h 1).sup Finset.card := by rfl

/-- Every additive $B_h$-subset of `Finset.Icc 1 (n : ℤ)` has size at most `maxBhCardIcc h n`. -/
theorem card_le_maxBhCardIcc {h n : ℕ} {S : Finset ℤ} (hSn : S ⊆ Finset.Icc 1 (n : ℤ))
    (hS : Set.IsAddSidonOfOrder (S : Set ℤ) h 1) : #S ≤ maxBhCardIcc h n :=
  Finset.le_sup (f := Finset.card) (mem_filter.mpr ⟨mem_powerset.mpr hSn, hS⟩)

/-- Existence of an extremal $B_h$-subset of `Finset.Icc 1 (n : ℤ)` of size `maxBhCardIcc h n`. -/
theorem exists_isAddSidonOfOrder_card_eq_maxBhCardIcc (h n : ℕ) :
    ∃ S : Finset ℤ, S ⊆ Finset.Icc 1 (n : ℤ) ∧
      Set.IsAddSidonOfOrder (S : Set ℤ) h 1 ∧ #S = maxBhCardIcc h n := by
  have hne : ((Finset.Icc 1 (n : ℤ)).powerset.filter fun S : Finset ℤ ↦
      Set.IsAddSidonOfOrder (S : Set ℤ) h 1).Nonempty :=
    ⟨∅, mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),
      by simpa using Set.subsingleton_empty.isAddSidonOfOrder (le_refl 1)⟩⟩
  obtain ⟨S, hS_mem, hS_eq⟩ := Finset.exists_mem_eq_sup _ hne Finset.card
  rw [mem_filter, mem_powerset] at hS_mem
  exact ⟨S, hS_mem.1, hS_mem.2, hS_eq.symm⟩

/-- Upper bound `maxBhCardIcc h n ≤ n`. -/
theorem maxBhCardIcc_le (h n : ℕ) : maxBhCardIcc h n ≤ n := by
  obtain ⟨S, hSn, _, hcard⟩ := exists_isAddSidonOfOrder_card_eq_maxBhCardIcc h n
  exact hcard ▸ (card_le_card hSn).trans (by simp)

@[simp]
theorem maxBhCardIcc_zero (h : ℕ) : maxBhCardIcc h 0 = 0 :=
  Nat.eq_zero_of_le_zero (maxBhCardIcc_le h 0)

/-- For `1 ≤ n`, `1 ≤ maxBhCardIcc h n`. -/
theorem one_le_maxBhCardIcc {h n : ℕ} (hn : 1 ≤ n) : 1 ≤ maxBhCardIcc h n := by
  have hsub : ({1} : Finset ℤ) ⊆ Finset.Icc 1 (n : ℤ) := fun x hx ↦ by
    rw [mem_singleton] at hx; subst hx; exact mem_Icc.mpr ⟨le_refl 1, Nat.one_le_cast.mpr hn⟩
  have hS : Set.IsAddSidonOfOrder (({1} : Finset ℤ) : Set ℤ) h 1 := by
    simpa using (Set.subsingleton_singleton (a := (1 : ℤ))).isAddSidonOfOrder (le_refl 1)
  simpa using card_le_maxBhCardIcc hsub hS

@[simp]
theorem maxBhCardIcc_one (h : ℕ) : maxBhCardIcc h 1 = 1 :=
  le_antisymm (maxBhCardIcc_le h 1) (one_le_maxBhCardIcc (le_refl 1))

/-- At order `h = 2`, `maxBhCardIcc 2 n` agrees with `PaperLib.Int.maxSidonCardIcc n`. -/
@[simp]
theorem maxBhCardIcc_two_eq (n : ℕ) : maxBhCardIcc 2 n = PaperLib.Int.maxSidonCardIcc n := by
  rw [maxBhCardIcc_def, PaperLib.Int.maxSidonCardIcc_def]
  exact congrArg (Finset.sup · Finset.card)
    (Finset.filter_congr fun _ _ ↦ Set.isAddSidonOfOrder_two_one_iff_isAddSidon)

/-- Monotonicity of `maxBhCardIcc h n` with respect to the interval length `n`. -/
theorem maxBhCardIcc_mono {h m n : ℕ} (hmn : m ≤ n) : maxBhCardIcc h m ≤ maxBhCardIcc h n := by
  obtain ⟨S, hSm, hS, hcard⟩ := exists_isAddSidonOfOrder_card_eq_maxBhCardIcc h m
  exact hcard ▸ card_le_maxBhCardIcc (hSm.trans fun _ hx ↦ mem_Icc.mpr
    ⟨(mem_Icc.mp hx).1, (mem_Icc.mp hx).2.trans (Nat.cast_le.mpr hmn)⟩) hS

/-- General finite-set counting bound for an additive $B_h$-set: `#A ^ h` is at most `h!` times
the cardinality of the $h$-fold sumset image of `A`. -/
theorem card_pow_le_factorial_mul_card_image_sum_of_isAddSidonOfOrder
    {α : Type*} [AddCommMonoid α] [DecidableEq α] {A : Finset α} {h : ℕ}
    (hA : Set.IsAddSidonOfOrder (A : Set α) h 1) :
    #A ^ h ≤ h.factorial * #((Fintype.piFinset fun _ : Fin h ↦ A).image fun a ↦ ∑ i, a i) := by
  set img := (Fintype.piFinset fun _ : Fin h ↦ A).image fun a ↦ ∑ i, a i
  calc
    #A ^ h = ∑ s ∈ img, Finset.addRepCount h A s := (Finset.sum_addRepCount h A).symm
    _ ≤ ∑ _s ∈ img, 1 * h.factorial :=
      Finset.sum_le_sum fun s _ ↦ Finset.addRepCount_le_mul_factorial_of_isAddSidonOfOrder hA s
    _ = h.factorial * #img := by simp [mul_comm]

/-- Elementary counting upper bound `(maxBhCardIcc h n) ^ h ≤ h! * (h * n)` for `1 ≤ h, n`. -/
theorem maxBhCardIcc_pow_le {h n : ℕ} (hh : 1 ≤ h) (hn : 1 ≤ n) :
    maxBhCardIcc h n ^ h ≤ h.factorial * (h * n) := by
  obtain ⟨A, hAn, hA, hcard⟩ := exists_isAddSidonOfOrder_card_eq_maxBhCardIcc h n
  rw [← hcard]
  have himg_sub : ((Fintype.piFinset fun _ : Fin h ↦ A).image fun a ↦ ∑ i, a i) ⊆
      Finset.Icc (h : ℤ) ((h * n : ℕ) : ℤ) := by
    intro s hs
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hs
    rw [Fintype.mem_piFinset] at ha
    exact Finset.mem_Icc.mpr
      ⟨(by simp : (h : ℤ) = ∑ _i : Fin h, (1 : ℤ)).trans_le
        (Finset.sum_le_sum fun i _ ↦ (Finset.mem_Icc.mp (hAn (ha i))).1),
       (Finset.sum_le_sum fun i _ ↦ (Finset.mem_Icc.mp (hAn (ha i))).2).trans_eq (by simp)⟩
  have hcard_Icc : #(Finset.Icc (h : ℤ) ((h * n : ℕ) : ℤ)) ≤ h * n := by
    simp only [Int.card_Icc]; have := Nat.le_mul_of_pos_right h hn; omega
  exact (card_pow_le_factorial_mul_card_image_sum_of_isAddSidonOfOrder hA).trans
    (Nat.mul_le_mul_left _ ((Finset.card_le_card himg_sub).trans hcard_Icc))

/-- The $d$-dimensional integer box $\prod_{j=1}^d [1, n_j] \subseteq \mathbb{Z}^d$. -/
def intBox {d : ℕ} (n : Fin d → ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun j ↦ Finset.Icc 1 (n j : ℤ)

theorem intBox_def {d : ℕ} (n : Fin d → ℕ) :
    intBox n = Fintype.piFinset fun j ↦ Finset.Icc 1 (n j : ℤ) := by rfl

@[simp, grind =]
theorem mem_intBox {d : ℕ} {n : Fin d → ℕ} {x : Fin d → ℤ} :
    x ∈ intBox n ↔ ∀ j, 1 ≤ x j ∧ x j ≤ n j := by
  simp [intBox_def, Fintype.mem_piFinset]

@[simp]
theorem card_intBox {d : ℕ} (n : Fin d → ℕ) : #(intBox n) = ∏ j, n j := by
  rw [intBox_def, Fintype.card_piFinset]; simp

/-- `intBox n` is nonempty if and only if every side length `n j` is at least `1`. -/
theorem intBox_nonempty_iff {d : ℕ} {n : Fin d → ℕ} :
    (intBox n).Nonempty ↔ ∀ j, 1 ≤ n j := by
  refine ⟨fun ⟨x, hx⟩ j ↦ ?_, fun hn ↦ ⟨fun _ ↦ 1, mem_intBox.mpr fun j ↦ ?_⟩⟩
  · have hxj := (mem_intBox.mp hx) j
    exact Nat.one_le_cast.mp (hxj.1.trans hxj.2)
  · exact ⟨le_refl 1, Nat.one_le_cast.mpr (hn j)⟩

/-- Coordinatewise monotonicity of `intBox`. -/
theorem intBox_mono {d : ℕ} {m n : Fin d → ℕ} (hmn : ∀ j, m j ≤ n j) :
    intBox m ⊆ intBox n := fun _ hx ↦
  mem_intBox.mpr fun j ↦ ⟨((mem_intBox.mp hx) j).1,
    ((mem_intBox.mp hx) j).2.trans (Nat.cast_le.mpr (hmn j))⟩

/-- The extremal cardinality $F_h(n_1, \dots, n_d)$ of an additive $B_h$-subset of `intBox n`. -/
def maxBhCardBox {d : ℕ} (h : ℕ) (n : Fin d → ℕ) : ℕ :=
  ((intBox n).powerset.filter fun S : Finset (Fin d → ℤ) ↦
    Set.IsAddSidonOfOrder (S : Set (Fin d → ℤ)) h 1).sup Finset.card

theorem maxBhCardBox_def {d : ℕ} (h : ℕ) (n : Fin d → ℕ) :
    maxBhCardBox h n = ((intBox n).powerset.filter fun S : Finset (Fin d → ℤ) ↦
      Set.IsAddSidonOfOrder (S : Set (Fin d → ℤ)) h 1).sup Finset.card := by rfl

/-- Every additive $B_h$-subset of `intBox n` has cardinality at most `maxBhCardBox h n`. -/
theorem card_le_maxBhCardBox {d h : ℕ} {n : Fin d → ℕ} {S : Finset (Fin d → ℤ)}
    (hSn : S ⊆ intBox n) (hS : Set.IsAddSidonOfOrder (S : Set (Fin d → ℤ)) h 1) :
    #S ≤ maxBhCardBox h n :=
  Finset.le_sup (f := Finset.card) (mem_filter.mpr ⟨mem_powerset.mpr hSn, hS⟩)

/-- Existence of an extremal $B_h$-subset of `intBox n` attaining size `maxBhCardBox h n`. -/
theorem exists_isAddSidonOfOrder_card_eq_maxBhCardBox {d : ℕ} (h : ℕ) (n : Fin d → ℕ) :
    ∃ S : Finset (Fin d → ℤ), S ⊆ intBox n ∧
      Set.IsAddSidonOfOrder (S : Set (Fin d → ℤ)) h 1 ∧ #S = maxBhCardBox h n := by
  have hne : ((intBox n).powerset.filter fun S : Finset (Fin d → ℤ) ↦
      Set.IsAddSidonOfOrder (S : Set (Fin d → ℤ)) h 1).Nonempty :=
    ⟨∅, mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),
      by simpa using Set.subsingleton_empty.isAddSidonOfOrder (le_refl 1)⟩⟩
  obtain ⟨S, hS_mem, hS_eq⟩ := Finset.exists_mem_eq_sup _ hne Finset.card
  rw [mem_filter, mem_powerset] at hS_mem
  exact ⟨S, hS_mem.1, hS_mem.2, hS_eq.symm⟩

/-- Upper bound `maxBhCardBox h n ≤ ∏ j, n j`. -/
theorem maxBhCardBox_le_prod {d : ℕ} (h : ℕ) (n : Fin d → ℕ) :
    maxBhCardBox h n ≤ ∏ j, n j := by
  obtain ⟨S, hSn, _, hcard⟩ := exists_isAddSidonOfOrder_card_eq_maxBhCardBox h n
  rw [← hcard, ← card_intBox n]; exact card_le_card hSn

/-- Coordinatewise monotonicity of `maxBhCardBox`. -/
theorem maxBhCardBox_mono {d h : ℕ} {m n : Fin d → ℕ} (hmn : ∀ j, m j ≤ n j) :
    maxBhCardBox h m ≤ maxBhCardBox h n := by
  obtain ⟨S, hSm, hS, hcard⟩ := exists_isAddSidonOfOrder_card_eq_maxBhCardBox h m
  rw [← hcard]
  exact card_le_maxBhCardBox (hSm.trans (intBox_mono hmn)) hS

private def finOnePiEquiv : (Fin 1 → ℤ) ≃+ ℤ where
  toFun x := x 0
  invFun z _ := z
  left_inv x := funext fun i ↦ by fin_cases i; rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

private lemma finOnePiEquiv_image_intBox (m : ℕ) :
    (intBox (fun _ : Fin 1 ↦ m)).image finOnePiEquiv = Finset.Icc 1 (m : ℤ) := by
  ext z
  simp only [Finset.mem_image, mem_intBox, Fin.forall_fin_one, Finset.mem_Icc]
  exact ⟨fun ⟨x, hx, hzx⟩ ↦ hzx ▸ hx, fun hz ↦ ⟨finOnePiEquiv.symm z, hz, rfl⟩⟩

/-- In dimension `d = 1`, `maxBhCardBox` coincides with `maxBhCardIcc`. -/
@[simp]
theorem maxBhCardBox_dim_one (h m : ℕ) :
    maxBhCardBox h (fun _ : Fin 1 ↦ m) = maxBhCardIcc h m := by
  refine le_antisymm ?_ ?_
  · obtain ⟨S, hSn, hS, hcard⟩ :=
      exists_isAddSidonOfOrder_card_eq_maxBhCardBox h (fun _ : Fin 1 ↦ m)
    have hsub : S.image finOnePiEquiv ⊆ Finset.Icc 1 (m : ℤ) := by
      rw [← finOnePiEquiv_image_intBox]; exact Finset.image_subset_image hSn
    have hbh : Set.IsAddSidonOfOrder ((S.image finOnePiEquiv : Finset ℤ) : Set ℤ) h 1 := by
      rw [Finset.coe_image]; exact (isAddSidonOfOrder_addEquiv_image_iff finOnePiEquiv).mpr hS
    rw [← hcard, ← Finset.card_image_of_injective S finOnePiEquiv.injective]
    exact card_le_maxBhCardIcc hsub hbh
  · obtain ⟨S, hSn, hS, hcard⟩ := exists_isAddSidonOfOrder_card_eq_maxBhCardIcc h m
    have hsub : S.image finOnePiEquiv.symm ⊆ intBox (fun _ : Fin 1 ↦ m) := fun x hx ↦ by
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hx
      simpa [finOnePiEquiv] using Finset.mem_Icc.mp (hSn hz)
    have hbh : Set.IsAddSidonOfOrder
        ((S.image finOnePiEquiv.symm : Finset (Fin 1 → ℤ)) : Set (Fin 1 → ℤ)) h 1 := by
      rw [Finset.coe_image]
      exact (isAddSidonOfOrder_addEquiv_image_iff finOnePiEquiv.symm).mpr hS
    rw [← hcard, ← Finset.card_image_of_injective S finOnePiEquiv.symm.injective]
    exact card_le_maxBhCardBox hsub hbh

/-- Elementary counting upper bound `(maxBhCardBox h n) ^ h ≤ h! * h ^ d * ∏ j, n j`. -/
theorem maxBhCardBox_pow_le {d h : ℕ} {n : Fin d → ℕ} (hh : 1 ≤ h) (hn : ∀ j, 1 ≤ n j) :
    maxBhCardBox h n ^ h ≤ h.factorial * h ^ d * ∏ j, n j := by
  obtain ⟨A, hAn, hA, hcard⟩ := exists_isAddSidonOfOrder_card_eq_maxBhCardBox h n
  rw [← hcard]
  have himg_sub : ((Fintype.piFinset fun _ : Fin h ↦ A).image fun a ↦ ∑ i, a i) ⊆
      Fintype.piFinset fun j : Fin d ↦ Finset.Icc (h : ℤ) ((h * n j : ℕ) : ℤ) := by
    intro s hs
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hs
    rw [Fintype.mem_piFinset] at ha ⊢
    intro j; rw [Finset.sum_apply, Finset.mem_Icc]
    exact ⟨(by simp : (h : ℤ) = ∑ _i : Fin h, (1 : ℤ)).trans_le
        (Finset.sum_le_sum fun i _ ↦ ((mem_intBox.mp (hAn (ha i))) j).1),
      (Finset.sum_le_sum fun i _ ↦ ((mem_intBox.mp (hAn (ha i))) j).2).trans_eq (by simp)⟩
  have hcard_box :
      #(Fintype.piFinset fun j : Fin d ↦ Finset.Icc (h : ℤ) ((h * n j : ℕ) : ℤ)) ≤
        h ^ d * ∏ j, n j := by
    rw [Fintype.card_piFinset]
    calc
      (∏ j : Fin d, #(Finset.Icc (h : ℤ) ((h * n j : ℕ) : ℤ)))
          ≤ ∏ j : Fin d, (h * n j) := Finset.prod_le_prod fun j _ ↦ by
            simp only [Int.card_Icc]; have := Nat.le_mul_of_pos_right h (hn j); omega
      _ = h ^ d * ∏ j, n j := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  calc
    #A ^ h ≤ h.factorial * #((Fintype.piFinset fun _ : Fin h ↦ A).image fun a ↦ ∑ i, a i) :=
      card_pow_le_factorial_mul_card_image_sum_of_isAddSidonOfOrder hA
    _ ≤ h.factorial * (h ^ d * ∏ j, n j) :=
      Nat.mul_le_mul_left _ ((Finset.card_le_card himg_sub).trans hcard_box)
    _ = h.factorial * h ^ d * ∏ j, n j := (Nat.mul_assoc _ _ _).symm

end DensityParameters

/-! ### 3. Sidon and $B_h$ $k$-Partitions, Pigeonhole Bounds, and Ramsey Parameters -/

section Partitions

variable {G : Type*} [AddCommMonoid G]

/-- A subset `X ⊆ G` admits a *Sidon `k`-partition* if `X` is a pairwise disjoint union of `k`
additive Sidon sets. -/
def HasSidonPartition (k : ℕ) (X : Set G) : Prop :=
  ∃ P : Fin k → Set G, Pairwise (Disjoint on P) ∧ (⋃ i, P i) = X ∧ ∀ i, Set.IsAddSidon (P i)

theorem hasSidonPartition_def (k : ℕ) (X : Set G) :
    HasSidonPartition k X = (∃ P : Fin k → Set G,
      Pairwise (Disjoint on P) ∧ (⋃ i, P i) = X ∧ ∀ i, Set.IsAddSidon (P i)) := by rfl

@[grind =]
theorem hasSidonPartition_iff {k : ℕ} {X : Set G} :
    HasSidonPartition k X ↔ ∃ P : Fin k → Set G,
      Pairwise (Disjoint on P) ∧ (⋃ i, P i) = X ∧ ∀ i, Set.IsAddSidon (P i) := Iff.rfl

/-- A subset `X ⊆ G` admits a *$B_h$ `k`-partition* if `X` is a pairwise disjoint union of `k`
additive $B_h$-sets. -/
def HasBhPartition (h k : ℕ) (X : Set G) : Prop :=
  ∃ P : Fin k → Set G,
    Pairwise (Disjoint on P) ∧ (⋃ i, P i) = X ∧ ∀ i, Set.IsAddSidonOfOrder (P i) h 1

theorem hasBhPartition_def (h k : ℕ) (X : Set G) :
    HasBhPartition h k X = (∃ P : Fin k → Set G,
      Pairwise (Disjoint on P) ∧ (⋃ i, P i) = X ∧ ∀ i, Set.IsAddSidonOfOrder (P i) h 1) := by rfl

@[grind =]
theorem hasBhPartition_iff {h k : ℕ} {X : Set G} :
    HasBhPartition h k X ↔ ∃ P : Fin k → Set G,
      Pairwise (Disjoint on P) ∧ (⋃ i, P i) = X ∧ ∀ i, Set.IsAddSidonOfOrder (P i) h 1 := Iff.rfl

/-- At order `h = 2`, a $B_2$ `k`-partition is equivalently a Sidon `k`-partition. -/
@[simp]
theorem hasBhPartition_two_iff {k : ℕ} {X : Set G} :
    HasBhPartition 2 k X ↔ HasSidonPartition k X := by
  simp_rw [hasBhPartition_iff, hasSidonPartition_iff, Set.isAddSidonOfOrder_two_one_iff_isAddSidon]

@[simp]
theorem hasBhPartition_empty (h k : ℕ) : HasBhPartition h k (∅ : Set G) :=
  ⟨fun _ ↦ ∅, fun _ _ _ ↦ disjoint_bot_left, by simp,
    fun _ ↦ Set.subsingleton_empty.isAddSidonOfOrder (le_refl 1)⟩

@[simp]
theorem hasBhPartition_zero_iff (h : ℕ) {X : Set G} :
    HasBhPartition h 0 X ↔ X = ∅ :=
  ⟨fun ⟨_, _, hU, _⟩ ↦ by simpa using hU.symm, fun hX ↦ hX ▸ hasBhPartition_empty h 0⟩

@[simp]
theorem hasBhPartition_one_iff (h : ℕ) {X : Set G} :
    HasBhPartition h 1 X ↔ Set.IsAddSidonOfOrder X h 1 := by
  refine ⟨fun ⟨P, _, hU, hP⟩ ↦ ?_, fun hX ↦ ⟨fun _ ↦ X, Subsingleton.pairwise, ?_, fun _ ↦ hX⟩⟩
  · have hP0 : P 0 = X := Set.ext fun x ↦ by
      rw [← hU, Set.mem_iUnion]
      exact ⟨fun hx ↦ ⟨0, hx⟩, fun ⟨i, hi⟩ ↦ by fin_cases i; exact hi⟩
    exact hP0 ▸ hP 0
  · ext x; simp

/-- Coloring characterization of `HasBhPartition`: `X` has a $B_h$ `k`-partition if and only if
there exists a `k`-coloring `c : X → Fin k` whose color classes are $B_h$-sets. -/
theorem hasBhPartition_iff_exists_coloring {h k : ℕ} {X : Set G} :
    HasBhPartition h k X ↔
      ∃ c : X → Fin k, ∀ i, Set.IsAddSidonOfOrder (Subtype.val '' (c ⁻¹' {i})) h 1 := by
  classical
  refine ⟨fun ⟨P, _, hU, hP⟩ ↦ ?_, fun ⟨c, hc⟩ ↦ ?_⟩
  · have hmem : ∀ x : X, ∃ i : Fin k, x.1 ∈ P i := fun x ↦ Set.mem_iUnion.mp (hU.symm ▸ x.2)
    let c : X → Fin k := fun x ↦ Classical.choose (hmem x)
    refine ⟨c, fun i ↦ (hP i).mono ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    rw [Set.mem_preimage, Set.mem_singleton_iff] at hx
    exact hx ▸ Classical.choose_spec (hmem x)
  · refine ⟨fun i ↦ Subtype.val '' (c ⁻¹' {i}), fun i j hij ↦ ?_, ?_, hc⟩
    · rw [Function.onFun, Set.disjoint_iff]
      rintro y ⟨⟨x₁, hx₁, rfl⟩, ⟨x₂, hx₂, hx₁₂⟩⟩
      have hxeq : x₁ = x₂ := Subtype.ext hx₁₂.symm
      rw [Set.mem_preimage, Set.mem_singleton_iff] at hx₁ hx₂
      exact hij (hx₁.symm.trans (hxeq ▸ hx₂))
    · ext y
      simp only [Set.mem_iUnion, Set.mem_image, Set.mem_preimage, Set.mem_singleton_iff]
      exact ⟨fun ⟨_, x, _, hy⟩ ↦ hy ▸ x.2, fun hy ↦ ⟨c ⟨y, hy⟩, ⟨y, hy⟩, rfl, rfl⟩⟩

/-- Any cover of `X` by `k` additive $B_h$-sets induces a $B_h$ `k`-partition of `X`. -/
theorem hasBhPartition_of_cover {h k : ℕ} {X : Set G} {S : Fin k → Set G}
    (hcov : X ⊆ ⋃ i, S i) (hS : ∀ i, Set.IsAddSidonOfOrder (S i) h 1) :
    HasBhPartition h k X := by
  classical
  rw [hasBhPartition_iff_exists_coloring]
  have hmem : ∀ x : X, ∃ i : Fin k, x.1 ∈ S i := fun x ↦ Set.mem_iUnion.mp (hcov x.2)
  let c : X → Fin k := fun x ↦ Classical.choose (hmem x)
  refine ⟨c, fun i ↦ (hS i).mono ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  rw [Set.mem_preimage, Set.mem_singleton_iff] at hx
  exact hx ▸ Classical.choose_spec (hmem x)

/-- Monotonicity of `HasBhPartition` in the number of parts `k`. -/
theorem HasBhPartition.mono_parts {h k₁ k₂ : ℕ} {X : Set G} (hk : k₁ ≤ k₂)
    (hX : HasBhPartition h k₁ X) : HasBhPartition h k₂ X := by
  obtain ⟨P, _, hU, hP⟩ := hX
  let S : Fin k₂ → Set G := fun j ↦ if hj : j.val < k₁ then P ⟨j.val, hj⟩ else ∅
  refine hasBhPartition_of_cover (S := S) (fun x hx ↦ ?_) (fun j ↦ ?_)
  · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hU.symm ▸ hx)
    exact Set.mem_iUnion.mpr ⟨⟨i.val, i.isLt.trans_le hk⟩, by simp [S, i.isLt, hi]⟩
  · simp only [S]
    split_ifs with hj
    · exact hP ⟨j.val, hj⟩
    · exact Set.subsingleton_empty.isAddSidonOfOrder (le_refl 1)

/-- Restriction of a $B_h$ `k`-partition to a subset `Y ⊆ X`. -/
theorem HasBhPartition.subset {h k : ℕ} {X Y : Set G} (hYX : Y ⊆ X)
    (hX : HasBhPartition h k X) : HasBhPartition h k Y := by
  obtain ⟨P, _, hU, hP⟩ := hX
  exact hasBhPartition_of_cover (hYX.trans hU.symm.subset) hP

/-- Adjoining one element increases the required number of $B_h$ parts by at most `1`. -/
theorem HasBhPartition.insert {h k : ℕ} {X : Set G} (a : G) (hX : HasBhPartition h k X) :
    HasBhPartition h (k + 1) (insert a X) := by
  obtain ⟨P, _, hU, hP⟩ := hX
  refine hasBhPartition_of_cover (S := Fin.cons {a} P) (fun x hx ↦ ?_) (fun j ↦ ?_)
  · rcases Set.mem_insert_iff.mp hx with rfl | hxX
    · exact Set.mem_iUnion.mpr ⟨0, by simp⟩
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hU.symm ▸ hxX)
      exact Set.mem_iUnion.mpr ⟨i.succ, by simpa using hi⟩
  · exact Fin.cases (Set.subsingleton_singleton.isAddSidonOfOrder (le_refl 1))
      (fun i ↦ by simpa using hP i) j

/-- Every finite set `A : Finset G` admits a $B_h$ `#A`-partition into singletons. -/
theorem hasBhPartition_finset_card (h : ℕ) (A : Finset G) : HasBhPartition h #A (A : Set G) := by
  let e : Fin #A ≃ A := A.equivFin.symm
  exact hasBhPartition_of_cover (S := fun i ↦ {(e i : G)})
    (fun x hx ↦ Set.mem_iUnion.mpr ⟨e.symm ⟨x, hx⟩, by simp⟩)
    (fun _ ↦ Set.subsingleton_singleton.isAddSidonOfOrder (le_refl 1))

/-- Pulling back a $B_h$ `k`-partition along an additive homomorphism injective on `X`. -/
theorem hasBhPartition_of_addMonoidHom {H : Type*} [AddCommMonoid H] {h k : ℕ} {X : Set G}
    {Y : Set H} (f : G →+ H) (hinj : X.InjOn f) (hXY : f '' X ⊆ Y)
    (hY : HasBhPartition h k Y) : HasBhPartition h k X := by
  obtain ⟨P, _, hU, hP⟩ := hY.subset hXY
  refine hasBhPartition_of_cover (S := fun i ↦ X ∩ f ⁻¹' P i) (fun x hx ↦ ?_) (fun i ↦ ?_)
  · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hU.symm ▸ Set.mem_image_of_mem f hx)
    exact Set.mem_iUnion.mpr ⟨i, hx, hi⟩
  · refine isAddSidonOfOrder_of_addMonoidHom_image f (hinj.mono Set.inter_subset_left) ?_
    exact (hP i).mono ((Set.image_inter_subset _ _ _).trans
      (Set.inter_subset_right.trans (Set.image_preimage_subset f (P i))))

/-- Pushing forward a $B_h$ `k`-partition along a map reflecting $h$-fold sum equality on `X`. -/
theorem hasBhPartition_image_of_sum_imp {H : Type*} [AddCommMonoid H] {h k : ℕ} {X : Set G}
    {f : G → H} (hrefl : ∀ u v : Fin h → G, (∀ r, u r ∈ X) → (∀ r, v r ∈ X) →
      ∑ r, f (u r) = ∑ r, f (v r) → ∑ r, u r = ∑ r, v r)
    (hX : HasBhPartition h k X) : HasBhPartition h k (f '' X) := by
  obtain ⟨P, _, hU, hP⟩ := hX
  refine hasBhPartition_of_cover (S := fun i ↦ f '' P i) (fun y hy ↦ ?_) (fun i ↦ ?_)
  · obtain ⟨x, hx, rfl⟩ := hy
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hU.symm ▸ hx)
    exact Set.mem_iUnion.mpr ⟨i, Set.mem_image_of_mem f hi⟩
  · have hPiX : P i ⊆ X := hU ▸ Set.subset_iUnion P i
    exact isAddSidonOfOrder_image_of_sum_imp
      (fun u v hu hv hsum ↦ hrefl u v (fun r ↦ hPiX (hu r)) (fun r ↦ hPiX (hv r)) hsum) (hP i)

@[simp]
theorem hasBhPartition_addEquiv_image_iff {H : Type*} [AddCommMonoid H] (e : G ≃+ H)
    {h k : ℕ} {X : Set G} : HasBhPartition h k (e '' X) ↔ HasBhPartition h k X :=
  ⟨fun hX ↦ hasBhPartition_of_addMonoidHom e.toAddMonoidHom e.injective.injOn Set.Subset.rfl hX,
   fun hX ↦ hasBhPartition_image_of_sum_imp
     (fun _ _ _ _ hsum ↦ e.injective (by simpa [map_sum] using hsum)) hX⟩

/-- Finite pigeonhole principle for $B_h$ `k`-partitions: if `X : Finset G` admits a $B_h$
`k`-partition and every $B_h$-subset of `X` has size at most `M`, then `#X ≤ k * M`. -/
theorem card_le_mul_of_hasBhPartition {h k M : ℕ} {X : Finset G}
    (hpart : HasBhPartition h k (X : Set G))
    (hM : ∀ S : Finset G, S ⊆ X → Set.IsAddSidonOfOrder (S : Set G) h 1 → #S ≤ M) :
    #X ≤ k * M := by
  classical
  obtain ⟨P, _, hU, hP⟩ := hpart
  let S : Fin k → Finset G := fun i ↦ X.filter fun x ↦ x ∈ P i
  have hcov : X ⊆ Finset.univ.biUnion S := fun x hx ↦ by
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hU.symm ▸ Finset.mem_coe.mpr hx)
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_filter.mpr ⟨hx, hi⟩⟩
  calc
    #X ≤ #(Finset.univ.biUnion S) := Finset.card_le_card hcov
    _ ≤ ∑ i : Fin k, #(S i) := Finset.card_biUnion_le
    _ ≤ ∑ _i : Fin k, M := Finset.sum_le_sum fun i _ ↦ hM (S i) (Finset.filter_subset _ _)
      ((hP i).mono fun x hx ↦ (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2)
    _ = k * M := by simp

end Partitions

section ModularAndBoxPigeonhole

private lemma injOn_intCast_zmod_Icc (n : ℕ) :
    ((Finset.Icc 1 (n : ℤ) : Set ℤ)).InjOn (Int.cast : ℤ → ZMod n) := by
  intro x hx y hy hxy
  have hx' := Finset.mem_Icc.mp (Finset.mem_coe.mp hx)
  have hy' := Finset.mem_Icc.mp (Finset.mem_coe.mp hy)
  obtain ⟨q, hq⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub x y n).mp hxy
  have hq0 : q = 0 := by nlinarith
  rw [hq0, mul_zero] at hq
  omega

/-- Any subset `S ⊆ Finset.Icc 1 (n : ℤ)` whose image in `ZMod n` is a $B_h$-set is itself a
$B_h$-set in `ℤ`. -/
theorem isAddSidonOfOrder_Icc_of_zmod {h n : ℕ} {S : Finset ℤ} (hSn : S ⊆ Finset.Icc 1 (n : ℤ))
    (hmod : Set.IsAddSidonOfOrder ((Int.cast : ℤ → ZMod n) '' (S : Set ℤ)) h 1) :
    Set.IsAddSidonOfOrder (S : Set ℤ) h 1 :=
  isAddSidonOfOrder_of_addMonoidHom_image (Int.castAddHom (ZMod n))
    ((injOn_intCast_zmod_Icc n).mono (Finset.coe_subset.mpr hSn)) hmod

/-- Modular lifting of $B_h$ `k`-partitions from `ZMod n` to `{1, ..., n} ⊆ ℤ`. -/
theorem hasBhPartition_Icc_of_zmod {h k n : ℕ}
    (hmod : HasBhPartition h k (Set.univ : Set (ZMod n))) :
    HasBhPartition h k (Finset.Icc 1 (n : ℤ) : Set ℤ) :=
  hasBhPartition_of_addMonoidHom (Int.castAddHom (ZMod n))
    (injOn_intCast_zmod_Icc n) (Set.subset_univ _) hmod

/-- Pigeonhole bound for $B_h$ `k`-partitions of `{1, ..., n}`: `n ≤ k * maxBhCardIcc h n`. -/
theorem le_mul_maxBhCardIcc_of_hasBhPartition {h k n : ℕ}
    (hpart : HasBhPartition h k (Finset.Icc 1 (n : ℤ) : Set ℤ)) :
    n ≤ k * maxBhCardIcc h n := by
  simpa using card_le_mul_of_hasBhPartition hpart fun _ hSn hS ↦ card_le_maxBhCardIcc hSn hS

/-- Pigeonhole bound for $B_h$ `k`-partitions of `intBox n`: `∏ j, n j ≤ k * maxBhCardBox h n`. -/
theorem prod_le_mul_maxBhCardBox_of_hasBhPartition {d h k : ℕ} {n : Fin d → ℕ}
    (hpart : HasBhPartition h k (intBox n : Set (Fin d → ℤ))) :
    ∏ j, n j ≤ k * maxBhCardBox h n := by
  rw [← card_intBox n]
  exact card_le_mul_of_hasBhPartition hpart fun _ hSn hS ↦ card_le_maxBhCardBox hSn hS

@[simp]
theorem hasBhPartition_intBox_dim_one_iff (h k m : ℕ) :
    HasBhPartition h k (intBox (fun _ : Fin 1 ↦ m) : Set (Fin 1 → ℤ)) ↔
      HasBhPartition h k (Finset.Icc 1 (m : ℤ) : Set ℤ) := by
  have himg : (finOnePiEquiv '' (intBox (fun _ : Fin 1 ↦ m) : Set (Fin 1 → ℤ))) =
      (Finset.Icc 1 (m : ℤ) : Set ℤ) := by rw [← Finset.coe_image, finOnePiEquiv_image_intBox]
  rw [← himg, hasBhPartition_addEquiv_image_iff]

end ModularAndBoxPigeonhole

section IntervalRamsey

/-- Existence of the $B_h$-Ramsey number: for every `2 ≤ h` and `k : ℕ`, some `{1, ..., n}`
(`n ≥ 1`) admits no $B_h$ `k`-partition. -/
theorem exists_not_hasBhPartition_Icc {h : ℕ} (hh : 2 ≤ h) (k : ℕ) :
    ∃ n : ℕ, 1 ≤ n ∧ ¬ HasBhPartition h k (Finset.Icc 1 (n : ℤ) : Set ℤ) := by
  rcases eq_or_ne k 0 with rfl | hk0
  · exact ⟨1, le_refl 1, fun h0 ↦
      Set.notMem_empty (1 : ℤ) ((hasBhPartition_zero_iff h).mp h0 ▸ by simp)⟩
  · let M : ℕ := k ^ h * (h.factorial * h)
    let n : ℕ := M + 1
    refine ⟨n, Nat.succ_pos M, fun hpart ↦ ?_⟩
    have hn1 : 1 ≤ n := Nat.succ_pos M
    have hpow : n ^ h ≤ M * n := calc
      n ^ h ≤ (k * maxBhCardIcc h n) ^ h :=
        Nat.pow_le_pow_left (le_mul_maxBhCardIcc_of_hasBhPartition hpart) h
      _ = k ^ h * maxBhCardIcc h n ^ h := Nat.mul_pow k _ h
      _ ≤ k ^ h * (h.factorial * (h * n)) :=
        Nat.mul_le_mul_left _ (maxBhCardIcc_pow_le (by omega) hn1)
      _ = M * n := by dsimp [M]; ring
    have hcontr : (M + 1) * (M + 1) ≤ M * (M + 1) :=
      (by rw [← sq]; exact Nat.pow_le_pow_right hn1 hh : n * n ≤ n ^ h).trans hpow
    nlinarith

/-- The $B_h$-Ramsey number $\mathrm{BR}_h(k)$: the minimum `n ≥ 1` such that `{1, ..., n}`
admits no $B_h$ `k`-partition. -/
noncomputable def bhRamseyNumber (h k : ℕ) : ℕ :=
  sInf {n : ℕ | 1 ≤ n ∧ ¬ HasBhPartition h k (Finset.Icc 1 (n : ℤ) : Set ℤ)}

/-- The Sidon-Ramsey number $\mathrm{SR}(k)$: the minimum `n ≥ 1` such that `{1, ..., n}` admits
no Sidon `k`-partition. -/
noncomputable def sidonRamseyNumber (k : ℕ) : ℕ :=
  sInf {n : ℕ | 1 ≤ n ∧ ¬ HasSidonPartition k (Finset.Icc 1 (n : ℤ) : Set ℤ)}

theorem bhRamseyNumber_def (h k : ℕ) :
    bhRamseyNumber h k =
      sInf {n : ℕ | 1 ≤ n ∧ ¬ HasBhPartition h k (Finset.Icc 1 (n : ℤ) : Set ℤ)} := by rfl

theorem sidonRamseyNumber_def (k : ℕ) :
    sidonRamseyNumber k =
      sInf {n : ℕ | 1 ≤ n ∧ ¬ HasSidonPartition k (Finset.Icc 1 (n : ℤ) : Set ℤ)} := by rfl

/-- At order `h = 2`, `bhRamseyNumber 2 k` equals `sidonRamseyNumber k`. -/
@[simp]
theorem bhRamseyNumber_two_eq (k : ℕ) : bhRamseyNumber 2 k = sidonRamseyNumber k := by
  simp_rw [bhRamseyNumber_def, sidonRamseyNumber_def, hasBhPartition_two_iff]

private lemma bhRamseyNumber_mem {h : ℕ} (hh : 2 ≤ h) (k : ℕ) :
    1 ≤ bhRamseyNumber h k ∧
      ¬ HasBhPartition h k (Finset.Icc 1 (bhRamseyNumber h k : ℤ) : Set ℤ) :=
  Nat.sInf_mem (s := {n : ℕ | 1 ≤ n ∧ ¬ HasBhPartition h k (Finset.Icc 1 (n : ℤ) : Set ℤ)})
    (exists_not_hasBhPartition_Icc hh k)

/-- For `2 ≤ h`, `1 ≤ bhRamseyNumber h k`. -/
theorem one_le_bhRamseyNumber {h : ℕ} (hh : 2 ≤ h) (k : ℕ) : 1 ≤ bhRamseyNumber h k :=
  (bhRamseyNumber_mem hh k).1

/-- For `2 ≤ h`, `{1, ..., bhRamseyNumber h k}` admits no $B_h$ `k`-partition. -/
theorem not_hasBhPartition_bhRamseyNumber {h : ℕ} (hh : 2 ≤ h) (k : ℕ) :
    ¬ HasBhPartition h k (Finset.Icc 1 (bhRamseyNumber h k : ℤ) : Set ℤ) :=
  (bhRamseyNumber_mem hh k).2

/-- If `1 ≤ n` and `{1, ..., n}` has no $B_h$ `k`-partition, then `bhRamseyNumber h k ≤ n`. -/
theorem bhRamseyNumber_le_of_not_hasBhPartition {h k n : ℕ} (hn : 1 ≤ n)
    (hnot : ¬ HasBhPartition h k (Finset.Icc 1 (n : ℤ) : Set ℤ)) : bhRamseyNumber h k ≤ n :=
  Nat.sInf_le ⟨hn, hnot⟩

/-- Pigeonhole upper-bound criterion: if `1 ≤ n` and `k * maxBhCardIcc h n < n`, then
`bhRamseyNumber h k ≤ n`. -/
theorem bhRamseyNumber_le_of_mul_maxBhCardIcc_lt {h k n : ℕ} (hn : 1 ≤ n)
    (hlt : k * maxBhCardIcc h n < n) : bhRamseyNumber h k ≤ n :=
  bhRamseyNumber_le_of_not_hasBhPartition hn fun hpart ↦
    not_le_of_gt hlt (le_mul_maxBhCardIcc_of_hasBhPartition hpart)

/-- Every `{1, ..., m}` with `m < bhRamseyNumber h k` admits a $B_h$ `k`-partition. -/
theorem hasBhPartition_of_lt_bhRamseyNumber {h k m : ℕ} (hm : m < bhRamseyNumber h k) :
    HasBhPartition h k (Finset.Icc 1 (m : ℤ) : Set ℤ) := by
  rcases eq_or_ne m 0 with rfl | hm0
  · simp
  · by_contra hnot
    exact not_le_of_gt hm (bhRamseyNumber_le_of_not_hasBhPartition (Nat.pos_of_ne_zero hm0) hnot)

/-- For `2 ≤ h`, `{1, ..., bhRamseyNumber h k - 1}` admits a $B_h$ `k`-partition. -/
theorem hasBhPartition_pred_bhRamseyNumber {h k : ℕ} (hh : 2 ≤ h) :
    HasBhPartition h k (Finset.Icc 1 ((bhRamseyNumber h k - 1 : ℕ) : ℤ) : Set ℤ) := by
  have := one_le_bhRamseyNumber hh k
  exact hasBhPartition_of_lt_bhRamseyNumber (by omega)

/-- Pigeonhole inequality at `bhRamseyNumber h k - 1` for `2 ≤ h`. -/
theorem pred_bhRamseyNumber_le_mul_maxBhCardIcc {h k : ℕ} (hh : 2 ≤ h) :
    bhRamseyNumber h k - 1 ≤ k * maxBhCardIcc h (bhRamseyNumber h k - 1) :=
  le_mul_maxBhCardIcc_of_hasBhPartition (hasBhPartition_pred_bhRamseyNumber hh)

/-- For `2 ≤ h`, if `{1, ..., n}` admits a $B_h$ `k`-partition, then `n < bhRamseyNumber h k`. -/
theorem lt_bhRamseyNumber_of_hasBhPartition {h k n : ℕ} (hh : 2 ≤ h)
    (hpart : HasBhPartition h k (Finset.Icc 1 (n : ℤ) : Set ℤ)) : n < bhRamseyNumber h k := by
  by_contra hge
  have hle : bhRamseyNumber h k ≤ n := Nat.le_of_not_lt hge
  refine not_hasBhPartition_bhRamseyNumber hh k (hpart.subset fun x hx ↦ ?_)
  rw [Finset.mem_coe, Finset.mem_Icc] at hx ⊢
  exact ⟨hx.1, hx.2.trans (Nat.cast_le.mpr hle)⟩

@[simp]
theorem bhRamseyNumber_zero {h : ℕ} (hh : 2 ≤ h) : bhRamseyNumber h 0 = 1 :=
  le_antisymm (bhRamseyNumber_le_of_not_hasBhPartition (le_refl 1) fun h0 ↦
      Set.notMem_empty (1 : ℤ) ((hasBhPartition_zero_iff h).mp h0 ▸ by simp))
    (one_le_bhRamseyNumber hh 0)

/-- For `2 ≤ h` and `1 ≤ k`, `3 ≤ bhRamseyNumber h k`. -/
theorem three_le_bhRamseyNumber {h k : ℕ} (hh : 2 ≤ h) (hk : 1 ≤ k) :
    3 ≤ bhRamseyNumber h k :=
  lt_bhRamseyNumber_of_hasBhPartition hh
    (((hasBhPartition_one_iff h).mpr (isAddSidonOfOrder_Icc_one_two h)).mono_parts hk)

/-- Exact benchmark value `bhRamseyNumber h 1 = 3` for `2 ≤ h`. -/
@[simp]
theorem bhRamseyNumber_one {h : ℕ} (hh : 2 ≤ h) : bhRamseyNumber h 1 = 3 :=
  le_antisymm (bhRamseyNumber_le_of_not_hasBhPartition (by omega) <| by
      rw [hasBhPartition_one_iff]; exact not_isAddSidonOfOrder_Icc_one_three hh)
    (three_le_bhRamseyNumber hh (le_refl 1))

/-- Exact benchmark value `sidonRamseyNumber 1 = 3`. -/
@[simp]
theorem sidonRamseyNumber_one : sidonRamseyNumber 1 = 3 := by
  rw [← bhRamseyNumber_two_eq, bhRamseyNumber_one (le_refl 2)]

/-- Strict monotonicity of `bhRamseyNumber h` in `k` for `2 ≤ h`. -/
theorem bhRamseyNumber_strictMono {h : ℕ} (hh : 2 ≤ h) : StrictMono (bhRamseyNumber h) := by
  intro k₁ k₂ hk
  let m : ℕ := bhRamseyNumber h k₁
  have hm1 : 1 ≤ m := one_le_bhRamseyNumber hh k₁
  have hins_eq : insert (m : ℤ) (Finset.Icc 1 ((m - 1 : ℕ) : ℤ) : Set ℤ) =
      (Finset.Icc 1 (m : ℤ) : Set ℤ) := by
    ext x; simp only [Set.mem_insert_iff, Finset.mem_coe, Finset.mem_Icc]; omega
  have hsucc : HasBhPartition h (k₁ + 1) (Finset.Icc 1 (m : ℤ) : Set ℤ) :=
    hins_eq ▸ (hasBhPartition_pred_bhRamseyNumber hh).insert (m : ℤ)
  exact lt_bhRamseyNumber_of_hasBhPartition hh (hsucc.mono_parts hk)

/-- Monotonicity of `bhRamseyNumber h` in `k` for `2 ≤ h`. -/
theorem bhRamseyNumber_mono {h k₁ k₂ : ℕ} (hh : 2 ≤ h) (hk : k₁ ≤ k₂) :
    bhRamseyNumber h k₁ ≤ bhRamseyNumber h k₂ :=
  (bhRamseyNumber_strictMono hh).monotone hk

/-- Strict monotonicity of `sidonRamseyNumber`. -/
theorem sidonRamseyNumber_strictMono : StrictMono sidonRamseyNumber := fun _ _ hk ↦ by
  simpa only [bhRamseyNumber_two_eq] using bhRamseyNumber_strictMono (le_refl 2) hk

/-- Monotonicity of `sidonRamseyNumber`. -/
theorem sidonRamseyNumber_mono {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    sidonRamseyNumber k₁ ≤ sidonRamseyNumber k₂ :=
  sidonRamseyNumber_strictMono.monotone hk

/-- If `{1, ..., n}` admits a Sidon `k`-partition, then `n < sidonRamseyNumber k`. -/
theorem lt_sidonRamseyNumber_of_hasSidonPartition {k n : ℕ}
    (hpart : HasSidonPartition k (Finset.Icc 1 (n : ℤ) : Set ℤ)) : n < sidonRamseyNumber k := by
  rw [← bhRamseyNumber_two_eq]
  exact lt_bhRamseyNumber_of_hasBhPartition (le_refl 2) (hasBhPartition_two_iff.mpr hpart)

/-- If `1 ≤ n` and `{1, ..., n}` admits no Sidon `k`-partition, then `sidonRamseyNumber k ≤ n`. -/
theorem sidonRamseyNumber_le_of_not_hasSidonPartition {k n : ℕ} (hn : 1 ≤ n)
    (hnot : ¬ HasSidonPartition k (Finset.Icc 1 (n : ℤ) : Set ℤ)) : sidonRamseyNumber k ≤ n := by
  rw [← bhRamseyNumber_two_eq]
  exact bhRamseyNumber_le_of_not_hasBhPartition hn (mt hasBhPartition_two_iff.mp hnot)

/-- Pigeonhole inequality at `sidonRamseyNumber k - 1`. -/
theorem pred_sidonRamseyNumber_le_mul_maxSidonCardIcc (k : ℕ) :
    sidonRamseyNumber k - 1 ≤ k * PaperLib.Int.maxSidonCardIcc (sidonRamseyNumber k - 1) := by
  simpa only [bhRamseyNumber_two_eq, maxBhCardIcc_two_eq] using
    pred_bhRamseyNumber_le_mul_maxBhCardIcc (h := 2) (k := k) (le_refl 2)

end IntervalRamsey

section BoxRamsey

/-- The box $B_h$-Ramsey parameter $\mathrm{br}_h(n_1, \dots, n_d)$: the largest positive integer
`k` such that `intBox n` admits no $B_h$ `k`-partition (and `0` when every `k ≥ 1` admits one). -/
noncomputable def boxBhRamsey {d : ℕ} (h : ℕ) (n : Fin d → ℕ) : ℕ :=
  sSup {k : ℕ | 0 < k ∧ ¬ HasBhPartition h k (intBox n : Set (Fin d → ℤ))}

theorem boxBhRamsey_def {d : ℕ} (h : ℕ) (n : Fin d → ℕ) :
    boxBhRamsey h n =
      sSup {k : ℕ | 0 < k ∧ ¬ HasBhPartition h k (intBox n : Set (Fin d → ℤ))} := by rfl

/-- The defining set of `boxBhRamsey h n` is bounded above by `∏ j, n j`. -/
theorem bddAbove_boxBhRamsey_set {d : ℕ} (h : ℕ) (n : Fin d → ℕ) :
    BddAbove {k : ℕ | 0 < k ∧ ¬ HasBhPartition h k (intBox n : Set (Fin d → ℤ))} := by
  refine ⟨∏ j, n j, fun k hk ↦ ?_⟩
  by_contra hgt
  have hle : #(intBox n) ≤ k := by rw [card_intBox]; omega
  exact hk.2 ((hasBhPartition_finset_card h (intBox n)).mono_parts hle)

/-- Upper bound `boxBhRamsey h n ≤ ∏ j, n j`. -/
theorem boxBhRamsey_le_prod {d : ℕ} (h : ℕ) (n : Fin d → ℕ) : boxBhRamsey h n ≤ ∏ j, n j := by
  rw [boxBhRamsey_def]
  refine csSup_le' fun k hk ↦ ?_
  by_contra hgt
  have hle : #(intBox n) ≤ k := by rw [card_intBox]; omega
  exact hk.2 ((hasBhPartition_finset_card h (intBox n)).mono_parts hle)

/-- Whenever `0 < k` and `intBox n` has no $B_h$ `k`-partition, `k ≤ boxBhRamsey h n`. -/
theorem le_boxBhRamsey_of_not_hasBhPartition {d h k : ℕ} {n : Fin d → ℕ} (hk : 0 < k)
    (hnot : ¬ HasBhPartition h k (intBox n : Set (Fin d → ℤ))) : k ≤ boxBhRamsey h n :=
  le_csSup (bddAbove_boxBhRamsey_set h n) ⟨hk, hnot⟩

/-- Pigeonhole lower-bound criterion for `boxBhRamsey`. -/
theorem le_boxBhRamsey_of_mul_maxBhCardBox_lt_prod {d h k : ℕ} {n : Fin d → ℕ}
    (hk : 0 < k) (hlt : k * maxBhCardBox h n < ∏ j, n j) : k ≤ boxBhRamsey h n :=
  le_boxBhRamsey_of_not_hasBhPartition hk fun hpart ↦
    not_le_of_gt hlt (prod_le_mul_maxBhCardBox_of_hasBhPartition hpart)

/-- When `0 < boxBhRamsey h n`, `intBox n` admits no $B_h$ `(boxBhRamsey h n)`-partition. -/
theorem not_hasBhPartition_boxBhRamsey {d h : ℕ} {n : Fin d → ℕ}
    (hpos : 0 < boxBhRamsey h n) :
    ¬ HasBhPartition h (boxBhRamsey h n) (intBox n : Set (Fin d → ℤ)) := by
  set S := {k : ℕ | 0 < k ∧ ¬ HasBhPartition h k (intBox n : Set (Fin d → ℤ))}
  have hne : S.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have : boxBhRamsey h n = 0 := by simp [boxBhRamsey_def, S, hemp]
    omega
  exact (Nat.sSup_mem hne (bddAbove_boxBhRamsey_set h n)).2

/-- For every `m > boxBhRamsey h n`, `intBox n` admits a $B_h$ `m`-partition. -/
theorem hasBhPartition_of_boxBhRamsey_lt {d h m : ℕ} {n : Fin d → ℕ}
    (hm : boxBhRamsey h n < m) : HasBhPartition h m (intBox n : Set (Fin d → ℤ)) := by
  by_contra hnot
  exact not_le_of_gt hm (le_boxBhRamsey_of_not_hasBhPartition (by omega) hnot)

/-- The box `intBox n` always admits a $B_h$ `(boxBhRamsey h n + 1)`-partition. -/
theorem hasBhPartition_succ_boxBhRamsey {d : ℕ} (h : ℕ) (n : Fin d → ℕ) :
    HasBhPartition h (boxBhRamsey h n + 1) (intBox n : Set (Fin d → ℤ)) :=
  hasBhPartition_of_boxBhRamsey_lt (Nat.lt_succ_self _)

/-- Pigeonhole inequality `∏ j, n j ≤ (boxBhRamsey h n + 1) * maxBhCardBox h n`. -/
theorem prod_le_succ_boxBhRamsey_mul_maxBhCardBox {d : ℕ} (h : ℕ) (n : Fin d → ℕ) :
    ∏ j, n j ≤ (boxBhRamsey h n + 1) * maxBhCardBox h n :=
  prod_le_mul_maxBhCardBox_of_hasBhPartition (hasBhPartition_succ_boxBhRamsey h n)

/-- Whenever `1 ≤ k` and `intBox n` admits a $B_h$ `k`-partition, `boxBhRamsey h n < k`. -/
theorem boxBhRamsey_lt_of_hasBhPartition {d h k : ℕ} {n : Fin d → ℕ} (hk : 1 ≤ k)
    (hpart : HasBhPartition h k (intBox n : Set (Fin d → ℤ))) : boxBhRamsey h n < k := by
  rcases eq_or_ne (boxBhRamsey h n) 0 with h0 | hne0
  · omega
  · by_contra hle
    exact not_hasBhPartition_boxBhRamsey (Nat.pos_of_ne_zero hne0)
      (hpart.mono_parts (Nat.le_of_not_lt hle))

/-- Any integer box `intBox n` of volume `3 ≤ ∏ j, n j` is not an additive $B_h$-set for `2 ≤ h`. -/
theorem not_isAddSidonOfOrder_intBox {d h : ℕ} {n : Fin d → ℕ} (hh : 2 ≤ h)
    (hprod : 3 ≤ ∏ j, n j) : ¬ Set.IsAddSidonOfOrder (intBox n : Set (Fin d → ℤ)) h 1 := by
  intro hbh
  have hsidon : Set.IsAddSidon (intBox n : Set (Fin d → ℤ)) :=
    isAddSidon_of_isAddSidonOfOrder hh hbh
  have hn1 : ∀ j, 1 ≤ n j := fun j ↦ by
    by_contra hj0
    have : ∏ i, n i = 0 := Finset.prod_eq_zero (Finset.mem_univ j) (by omega)
    omega
  let mkVec : (Fin d → ℕ) → Fin d → ℤ := fun f j ↦ (f j : ℤ)
  have hmem : ∀ f : Fin d → ℕ, (∀ j, 1 ≤ f j ∧ f j ≤ n j) →
      mkVec f ∈ (intBox n : Set (Fin d → ℤ)) := fun f hf ↦
    Finset.mem_coe.mpr (mem_intBox.mpr fun j ↦
      ⟨Nat.one_le_cast.mpr (hf j).1, Nat.cast_le.mpr (hf j).2⟩)
  have hadd : ∀ f₁ f₂ f₃ f₄ : Fin d → ℕ, (∀ j, f₁ j + f₂ j = f₃ j + f₄ j) →
      mkVec f₁ + mkVec f₂ = mkVec f₃ + mkVec f₄ := fun f₁ f₂ f₃ f₄ h ↦
    funext fun j ↦ by simp only [Pi.add_apply, mkVec]; exact_mod_cast h j
  have hne_at : ∀ (f₁ f₂ : Fin d → ℕ) (j : Fin d), f₁ j ≠ f₂ j → mkVec f₁ ≠ mkVec f₂ :=
    fun _ _ j hj h ↦ hj (Nat.cast_injective (congrFun h j))
  by_cases h3 : ∃ j, 3 ≤ n j
  · obtain ⟨j₀, hj₀⟩ := h3
    let a : Fin d → ℕ := fun _ ↦ 1
    let b : Fin d → ℕ := fun j ↦ if j = j₀ then 3 else 1
    let c : Fin d → ℕ := fun j ↦ if j = j₀ then 2 else 1
    have ha := hmem a fun j ↦ ⟨le_refl 1, hn1 j⟩
    have hb := hmem b fun j ↦ by dsimp only [b]; have := hn1 j; split_ifs <;> subst_vars <;> omega
    have hc := hmem c fun j ↦ by dsimp only [c]; have := hn1 j; split_ifs <;> subst_vars <;> omega
    have hsum := hadd a b c c fun j ↦ by dsimp only [a, b, c]; split_ifs <;> omega
    have hnec := hne_at a c j₀ (by simp [a, c])
    rcases hsidon ha hb hc hc hsum with ⟨hac, _⟩ | ⟨hac, _⟩ <;> exact hnec hac
  · push Not at h3
    have hcard_two : 1 < #(Finset.univ.filter fun j : Fin d ↦ n j = 2) := by
      by_contra hle1
      have hprod_eq : ∏ j : Fin d, n j = 2 ^ #(Finset.univ.filter fun j : Fin d ↦ n j = 2) := by
        rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j : Fin d ↦ n j = 2)]
        have hleft := (Finset.prod_congr rfl fun j hj ↦ (Finset.mem_filter.mp hj).2).trans
          (Finset.prod_const (s := Finset.univ.filter fun j : Fin d ↦ n j = 2) 2)
        have hright : (∏ j ∈ Finset.univ.filter (fun j : Fin d ↦ ¬ n j = 2), n j) = 1 :=
          Finset.prod_eq_one fun j hj ↦ by
            have := (Finset.mem_filter.mp hj).2; have := hn1 j; have := h3 j; omega
        rw [hleft, hright, mul_one]
      have : ∏ j, n j ≤ 2 := hprod_eq ▸
        (Nat.pow_le_pow_right (by omega) (by omega : _ ≤ 1)).trans (by norm_num)
      omega
    obtain ⟨j₁, hj₁, j₂, hj₂, hj₁₂⟩ := Finset.one_lt_card.mp hcard_two
    have hn_j₁ : n j₁ = 2 := (Finset.mem_filter.mp hj₁).2
    have hn_j₂ : n j₂ = 2 := (Finset.mem_filter.mp hj₂).2
    let a : Fin d → ℕ := fun _ ↦ 1
    let b : Fin d → ℕ := fun j ↦ if j = j₁ ∨ j = j₂ then 2 else 1
    let c : Fin d → ℕ := fun j ↦ if j = j₁ then 2 else 1
    let w : Fin d → ℕ := fun j ↦ if j = j₂ then 2 else 1
    have ha := hmem a fun j ↦ ⟨le_refl 1, hn1 j⟩
    have hb := hmem b fun j ↦ by
      dsimp only [b]; have := hn1 j
      rcases eq_or_ne j j₁ with rfl | _
      · split_ifs <;> omega
      · rcases eq_or_ne j j₂ with rfl | _ <;> split_ifs <;> omega
    have hc := hmem c fun j ↦ by dsimp only [c]; have := hn1 j; split_ifs <;> subst_vars <;> omega
    have hw := hmem w fun j ↦ by dsimp only [w]; have := hn1 j; split_ifs <;> subst_vars <;> omega
    have hsum := hadd a b c w fun j ↦ by
      dsimp only [a, b, c, w]
      rcases eq_or_ne j j₁ with rfl | h1
      · simp [hj₁₂]
      · rcases eq_or_ne j j₂ with rfl | h2
        · simp [hj₁₂.symm]
        · simp [h1, h2]
    rcases hsidon ha hb hc hw hsum with ⟨hac, _⟩ | ⟨haw, _⟩
    · exact hne_at a c j₁ (by simp [a, c]) hac
    · exact hne_at a w j₂ (by simp [a, w]) haw

/-- For `2 ≤ h` and `3 ≤ ∏ j, n j`, the defining set of `boxBhRamsey h n` is nonempty. -/
theorem nonempty_boxBhRamsey_set {d h : ℕ} {n : Fin d → ℕ} (hh : 2 ≤ h) (hprod : 3 ≤ ∏ j, n j) :
    {k : ℕ | 0 < k ∧ ¬ HasBhPartition h k (intBox n : Set (Fin d → ℤ))}.Nonempty :=
  ⟨1, Nat.zero_lt_one, by rw [hasBhPartition_one_iff]; exact not_isAddSidonOfOrder_intBox hh hprod⟩

/-- For `2 ≤ h` and `3 ≤ ∏ j, n j`, `1 ≤ boxBhRamsey h n`. -/
theorem one_le_boxBhRamsey {d h : ℕ} {n : Fin d → ℕ} (hh : 2 ≤ h) (hprod : 3 ≤ ∏ j, n j) :
    1 ≤ boxBhRamsey h n :=
  le_boxBhRamsey_of_not_hasBhPartition Nat.zero_lt_one <| by
    rw [hasBhPartition_one_iff]; exact not_isAddSidonOfOrder_intBox hh hprod

/-- Exact one-dimensional counterpart identity $\mathrm{br}_h(\mathrm{BR}_h(k)) = k$ for `2 ≤ h`
and `1 ≤ k`. -/
theorem boxBhRamsey_dim_one_bhRamseyNumber {h k : ℕ} (hh : 2 ≤ h) (hk : 1 ≤ k) :
    boxBhRamsey h (fun _ : Fin 1 ↦ bhRamseyNumber h k) = k := by
  refine le_antisymm ?_ ?_
  · refine Nat.le_of_lt_succ (boxBhRamsey_lt_of_hasBhPartition (Nat.succ_pos k) ?_)
    rw [hasBhPartition_intBox_dim_one_iff]
    exact hasBhPartition_of_lt_bhRamseyNumber (bhRamseyNumber_strictMono hh (Nat.lt_succ_self k))
  · refine le_boxBhRamsey_of_not_hasBhPartition hk ?_
    rw [hasBhPartition_intBox_dim_one_iff]
    exact not_hasBhPartition_bhRamseyNumber hh k

end BoxRamsey

/-! ### 4. Prefix Products, Mixed-Radix Bijection, and Interval-to-Box Reductions -/

section MixedRadix

/-- The prefix product $N_i = \prod_{j < i} n_j$ of the box side lengths `n : Fin d → ℕ`. -/
def boxPrefixProd {d : ℕ} (n : Fin d → ℕ) (i : ℕ) : ℕ :=
  ∏ j : Fin d with j.val < i, n j

theorem boxPrefixProd_def {d : ℕ} (n : Fin d → ℕ) (i : ℕ) :
    boxPrefixProd n i = ∏ j : Fin d with j.val < i, n j := by rfl

@[simp]
theorem boxPrefixProd_zero {d : ℕ} (n : Fin d → ℕ) : boxPrefixProd n 0 = 1 := by
  simp [boxPrefixProd_def]

/-- Step recurrence for `boxPrefixProd` at `i < d`. -/
theorem boxPrefixProd_succ_of_lt {d : ℕ} (n : Fin d → ℕ) {i : ℕ} (hi : i < d) :
    boxPrefixProd n (i + 1) = boxPrefixProd n i * n ⟨i, hi⟩ := by
  rw [boxPrefixProd_def, boxPrefixProd_def]
  have hset : (Finset.univ.filter fun k : Fin d ↦ k.val < i + 1) =
      insert ⟨i, hi⟩ (Finset.univ.filter fun k : Fin d ↦ k.val < i) := by
    ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  rw [hset, Finset.prod_insert (by simp), mul_comm]

/-- Step recurrence `boxPrefixProd n (j.val + 1) = boxPrefixProd n j.val * n j` for `j : Fin d`. -/
theorem boxPrefixProd_succ {d : ℕ} (n : Fin d → ℕ) (j : Fin d) :
    boxPrefixProd n (j.val + 1) = boxPrefixProd n j.val * n j :=
  boxPrefixProd_succ_of_lt n j.isLt

/-- For `d ≤ i`, `boxPrefixProd n i` equals the full volume `∏ j, n j`. -/
theorem boxPrefixProd_eq_prod_of_le {d : ℕ} (n : Fin d → ℕ) {i : ℕ} (hi : d ≤ i) :
    boxPrefixProd n i = ∏ j : Fin d, n j := by
  rw [boxPrefixProd_def, Finset.filter_true_of_mem (fun j _ ↦ j.isLt.trans_le hi)]

@[simp]
theorem boxPrefixProd_dim {d : ℕ} (n : Fin d → ℕ) : boxPrefixProd n d = ∏ j : Fin d, n j :=
  boxPrefixProd_eq_prod_of_le n le_rfl

/-- Complementary suffix-product factorization of `∏ j, n j` by `boxPrefixProd n i`. -/
theorem boxPrefixProd_mul_prod_ge {d : ℕ} (n : Fin d → ℕ) (i : ℕ) :
    boxPrefixProd n i * (∏ j : Fin d with i ≤ j.val, n j) = ∏ j : Fin d, n j := by
  rw [boxPrefixProd_def]
  have hcompl : (Finset.univ.filter fun j : Fin d ↦ i ≤ j.val) =
      (Finset.univ.filter fun j : Fin d ↦ ¬ j.val < i) := by ext j; simp
  rw [hcompl, Finset.prod_filter_mul_prod_filter_not]

/-- When all side lengths are positive, every prefix product `boxPrefixProd n i` is positive. -/
theorem boxPrefixProd_pos {d : ℕ} {n : Fin d → ℕ} (hpos : ∀ j, 0 < n j) (i : ℕ) :
    0 < boxPrefixProd n i :=
  Finset.prod_pos fun j _ ↦ hpos j

/-- Mixed-radix digit tuple of `a : ℕ` with respect to the radix sequence `n : Fin d → ℕ`. -/
def mixedRadixCoords {d : ℕ} (n : Fin d → ℕ) (a : ℕ) : Fin d → ℕ :=
  fun j ↦ (a / boxPrefixProd n j.val) % n j

theorem mixedRadixCoords_def {d : ℕ} (n : Fin d → ℕ) (a : ℕ) :
    mixedRadixCoords n a = fun j ↦ (a / boxPrefixProd n j.val) % n j := by rfl

@[simp]
theorem mixedRadixCoords_apply {d : ℕ} (n : Fin d → ℕ) (a : ℕ) (j : Fin d) :
    mixedRadixCoords n a j = (a / boxPrefixProd n j.val) % n j := by rfl

/-- Shifted mixed-radix map sending `{1, ..., ∏ j, n j}` to `intBox n`. -/
def intIntervalToBox {d : ℕ} (n : Fin d → ℕ) (x : ℤ) : Fin d → ℤ :=
  fun j ↦ (mixedRadixCoords n (x - 1).toNat j : ℤ) + 1

theorem intIntervalToBox_def {d : ℕ} (n : Fin d → ℕ) (x : ℤ) :
    intIntervalToBox n x = fun j ↦ (mixedRadixCoords n (x - 1).toNat j : ℤ) + 1 := by rfl

@[simp]
theorem intIntervalToBox_apply {d : ℕ} (n : Fin d → ℕ) (x : ℤ) (j : Fin d) :
    intIntervalToBox n x j = (mixedRadixCoords n (x - 1).toNat j : ℤ) + 1 := by rfl

/-- Additive homomorphism evaluating a $d$-dimensional integer vector against the mixed-radix
weights `boxPrefixProd n j.val`. -/
def boxLinearEval {d : ℕ} (n : Fin d → ℕ) : (Fin d → ℤ) →+ ℤ where
  toFun z := ∑ j : Fin d, z j * (boxPrefixProd n j.val : ℤ)
  map_zero' := by simp
  map_add' _ _ := by simp [add_mul, Finset.sum_add_distrib]

@[simp]
theorem boxLinearEval_apply {d : ℕ} (n : Fin d → ℕ) (z : Fin d → ℤ) :
    boxLinearEval n z = ∑ j : Fin d, z j * (boxPrefixProd n j.val : ℤ) := by rfl

private lemma nat_mod_mul_eq (a P m : ℕ) : a % (P * m) = a % P + ((a / P) % m) * P := by
  rcases eq_or_ne P 0 with rfl | hP
  · simp
  rcases eq_or_ne m 0 with rfl | hm
  · simp [mul_comm _ P, Nat.mod_add_div]
  have hlt : a % P + ((a / P) % m) * P < P * m := by
    have := Nat.mod_lt a (Nat.pos_of_ne_zero hP)
    have := Nat.mod_lt (a / P) (Nat.pos_of_ne_zero hm)
    nlinarith
  have heq : a = (a % P + ((a / P) % m) * P) + (P * m) * ((a / P) / m) := by
    have := (Nat.div_add_mod a P).symm; have := (Nat.div_add_mod (a / P) m).symm; nlinarith
  conv_lhs => rw [heq]
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]

/-- Prefix mixed-radix reconstruction identity: for every `i ≤ d` and `a : ℕ`,
`∑ j with j.val < i, mixedRadixCoords n a j * boxPrefixProd n j.val = a % boxPrefixProd n i`. -/
theorem sum_mixedRadixCoords_mul_boxPrefixProd_lt {d : ℕ} (n : Fin d → ℕ) (a : ℕ)
    {i : ℕ} (hi : i ≤ d) :
    (∑ j : Fin d with j.val < i, mixedRadixCoords n a j * boxPrefixProd n j.val) =
      a % boxPrefixProd n i := by
  induction i with
  | zero => simp [Nat.mod_one]
  | succ i ih =>
    have hid : i < d := Nat.lt_of_succ_le hi
    have hset : (Finset.univ.filter fun k : Fin d ↦ k.val < i + 1) =
        insert ⟨i, hid⟩ (Finset.univ.filter fun k : Fin d ↦ k.val < i) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      omega
    rw [hset, Finset.sum_insert (by simp), ih (Nat.le_of_lt hid), boxPrefixProd_succ_of_lt n hid,
      nat_mod_mul_eq, add_comm]
    rfl

/-- Full mixed-radix reconstruction identity modulo `∏ j, n j`. -/
theorem sum_mixedRadixCoords_mul_boxPrefixProd {d : ℕ} (n : Fin d → ℕ) (a : ℕ) :
    ∑ j : Fin d, mixedRadixCoords n a j * boxPrefixProd n j.val = a % ∏ j : Fin d, n j := by
  have h := sum_mixedRadixCoords_mul_boxPrefixProd_lt n a (le_rfl : d ≤ d)
  rw [boxPrefixProd_dim] at h
  simpa [Finset.filter_true_of_mem (fun j : Fin d ↦ fun _ ↦ j.isLt)] using h

/-- Whenever all side lengths `n j` are positive, `intIntervalToBox n x ∈ intBox n`. -/
theorem intIntervalToBox_mem_intBox {d : ℕ} {n : Fin d → ℕ} (hpos : ∀ j, 0 < n j) (x : ℤ) :
    intIntervalToBox n x ∈ intBox n := by
  rw [mem_intBox]; intro j; simp only [intIntervalToBox_apply, mixedRadixCoords_apply]
  have := Nat.mod_lt ((x - 1).toNat / boxPrefixProd n j.val) (hpos j)
  omega

/-- Affine left-inverse identity for `intIntervalToBox` under `boxLinearEval`. -/
theorem boxLinearEval_intIntervalToBox {d : ℕ} {n : Fin d → ℕ} {x : ℤ}
    (hx : x ∈ Finset.Icc 1 ((∏ j, n j : ℕ) : ℤ)) :
    boxLinearEval n (intIntervalToBox n x) =
      x - 1 + ∑ j : Fin d, (boxPrefixProd n j.val : ℤ) := by
  rw [Finset.mem_Icc] at hx
  let a : ℕ := (x - 1).toNat
  have ha_cast : (a : ℤ) = x - 1 := Int.toNat_of_nonneg (by omega)
  have ha_lt : a < ∏ j : Fin d, n j :=
    Nat.cast_lt (α := ℤ).mp (by omega)
  have hsum_nat : ∑ j : Fin d, mixedRadixCoords n a j * boxPrefixProd n j.val = a := by
    rw [sum_mixedRadixCoords_mul_boxPrefixProd, Nat.mod_eq_of_lt ha_lt]
  calc
    boxLinearEval n (intIntervalToBox n x)
        = ∑ j : Fin d, ((mixedRadixCoords n a j : ℤ) + 1) * (boxPrefixProd n j.val : ℤ) := rfl
    _ = (∑ j : Fin d, ((mixedRadixCoords n a j * boxPrefixProd n j.val : ℕ) : ℤ)) +
          ∑ j : Fin d, (boxPrefixProd n j.val : ℤ) := by simp [add_mul, Finset.sum_add_distrib]
    _ = (a : ℤ) + ∑ j : Fin d, (boxPrefixProd n j.val : ℤ) := by rw [← Nat.cast_sum, hsum_nat]
    _ = x - 1 + ∑ j : Fin d, (boxPrefixProd n j.val : ℤ) := by rw [ha_cast]

/-- `intIntervalToBox n` is injective on `Finset.Icc 1 ((∏ j, n j : ℕ) : ℤ)`. -/
theorem injOn_intIntervalToBox {d : ℕ} (n : Fin d → ℕ) :
    (Finset.Icc 1 ((∏ j, n j : ℕ) : ℤ) : Set ℤ).InjOn (intIntervalToBox n) := by
  intro x hx y hy hxy
  have hx' := boxLinearEval_intIntervalToBox (Finset.mem_coe.mp hx)
  have hy' := boxLinearEval_intIntervalToBox (Finset.mem_coe.mp hy)
  have heval := congrArg (boxLinearEval n) hxy
  linarith

/-- When all side lengths are positive, `intIntervalToBox n` maps
`Finset.Icc 1 ((∏ j, n j : ℕ) : ℤ)` bijectively onto `intBox n`. -/
theorem bijOn_intIntervalToBox {d : ℕ} {n : Fin d → ℕ} (hpos : ∀ j, 0 < n j) :
    Set.BijOn (intIntervalToBox n)
      (Finset.Icc 1 ((∏ j, n j : ℕ) : ℤ) : Set ℤ) (intBox n : Set (Fin d → ℤ)) := by
  have hmaps : Set.MapsTo (intIntervalToBox n)
      (Finset.Icc 1 ((∏ j, n j : ℕ) : ℤ) : Set ℤ) (intBox n : Set (Fin d → ℤ)) :=
    fun x _ ↦ Finset.mem_coe.mpr (intIntervalToBox_mem_intBox hpos x)
  have hinj := injOn_intIntervalToBox n
  refine ⟨hmaps, hinj, Finset.surjOn_of_injOn_of_card_le _ hmaps hinj ?_⟩
  rw [card_intBox, Int.card_Icc]
  omega

/-- Set-image form of `bijOn_intIntervalToBox`. -/
theorem image_intIntervalToBox {d : ℕ} {n : Fin d → ℕ} (hpos : ∀ j, 0 < n j) :
    intIntervalToBox n '' (Finset.Icc 1 ((∏ j, n j : ℕ) : ℤ) : Set ℤ) =
      (intBox n : Set (Fin d → ℤ)) :=
  (bijOn_intIntervalToBox hpos).image_eq

/-- Equality of $h$-fold sums in `intBox n` along `intIntervalToBox n` reflects equality of
$h$-fold sums in `Finset.Icc 1 ((∏ j, n j : ℕ) : ℤ)`. -/
theorem sum_eq_of_sum_intIntervalToBox_eq {d h : ℕ} {n : Fin d → ℕ} {u v : Fin h → ℤ}
    (hu : ∀ r, u r ∈ (Finset.Icc 1 ((∏ j, n j : ℕ) : ℤ) : Set ℤ))
    (hv : ∀ r, v r ∈ (Finset.Icc 1 ((∏ j, n j : ℕ) : ℤ) : Set ℤ))
    (hsum : ∑ r, intIntervalToBox n (u r) = ∑ r, intIntervalToBox n (v r)) :
    ∑ r, u r = ∑ r, v r := by
  let C : ℤ := ∑ j : Fin d, (boxPrefixProd n j.val : ℤ)
  have heval : ∑ r, boxLinearEval n (intIntervalToBox n (u r)) =
      ∑ r, boxLinearEval n (intIntervalToBox n (v r)) := by rw [← map_sum, ← map_sum, hsum]
  have hform : ∀ (w : Fin h → ℤ), (∀ r, w r ∈ (Finset.Icc 1 ((∏ j, n j : ℕ) : ℤ) : Set ℤ)) →
      ∑ r, boxLinearEval n (intIntervalToBox n (w r)) = (∑ r, w r) + (h : ℤ) * (C - 1) := by
    intro w hw
    calc
      ∑ r, boxLinearEval n (intIntervalToBox n (w r)) = ∑ r : Fin h, (w r - 1 + C) :=
        Finset.sum_congr rfl fun r _ ↦ boxLinearEval_intIntervalToBox (Finset.mem_coe.mp (hw r))
      _ = ∑ r : Fin h, (w r + (C - 1)) := Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = (∑ r, w r) + (h : ℤ) * (C - 1) := by simp [Finset.sum_add_distrib]; ring
  have := hform u hu; have := hform v hv; linarith

/-- Lower bound $F_h(n_1 \cdots n_d) \le F_h(n_1, \dots, n_d)$ transporting maximal one-dimensional
$B_h$-sets to $d$-dimensional integer boxes via `intIntervalToBox`. -/
theorem maxBhCardIcc_le_maxBhCardBox {d h : ℕ} {n : Fin d → ℕ} (hpos : ∀ j, 0 < n j) :
    maxBhCardIcc h (∏ j, n j) ≤ maxBhCardBox h n := by
  obtain ⟨S, hSN, hS, hcard⟩ := exists_isAddSidonOfOrder_card_eq_maxBhCardIcc h (∏ j, n j)
  let S' : Finset (Fin d → ℤ) := S.image (intIntervalToBox n)
  have hS'_sub : S' ⊆ intBox n := fun y hy ↦ by
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hy; exact intIntervalToBox_mem_intBox hpos x
  have hS'_bh : Set.IsAddSidonOfOrder (S' : Set (Fin d → ℤ)) h 1 := by
    rw [Finset.coe_image]
    refine isAddSidonOfOrder_image_of_sum_imp (fun u v hu hv hsum ↦ ?_) hS
    exact sum_eq_of_sum_intIntervalToBox_eq
      (fun r ↦ Finset.coe_subset.mpr hSN (hu r)) (fun r ↦ Finset.coe_subset.mpr hSN (hv r)) hsum
  have hS'_card : #S' = #S :=
    Finset.card_image_of_injOn ((injOn_intIntervalToBox n).mono (Finset.coe_subset.mpr hSN))
  rw [← hcard, ← hS'_card]
  exact card_le_maxBhCardBox hS'_sub hS'_bh

/-- Any $B_h$ `k`-partition of `{1, ..., ∏ j, n j}` maps via `intIntervalToBox` to a $B_h$
`k`-partition of `intBox n`. -/
theorem hasBhPartition_intBox_of_hasBhPartition_Icc {d h k : ℕ} {n : Fin d → ℕ}
    (hpos : ∀ j, 0 < n j)
    (hpart : HasBhPartition h k (Finset.Icc 1 ((∏ j, n j : ℕ) : ℤ) : Set ℤ)) :
    HasBhPartition h k (intBox n : Set (Fin d → ℤ)) := by
  rw [← image_intIntervalToBox hpos]
  exact hasBhPartition_image_of_sum_imp
    (fun _ _ hu hv hsum ↦ sum_eq_of_sum_intIntervalToBox_eq hu hv hsum) hpart

/-- Box Ramsey monotonicity under dimension collapse:
$\mathrm{br}_h(n_1, \dots, n_d) \le \mathrm{br}_h(n_1 \cdots n_d)$. -/
theorem boxBhRamsey_le_dim_one_prod {d h : ℕ} {n : Fin d → ℕ} (hpos : ∀ j, 0 < n j) :
    boxBhRamsey h n ≤ boxBhRamsey h (fun _ : Fin 1 ↦ ∏ j, n j) := by
  let k : ℕ := boxBhRamsey h (fun _ : Fin 1 ↦ ∏ j, n j)
  refine Nat.le_of_lt_succ (boxBhRamsey_lt_of_hasBhPartition (Nat.succ_pos k) ?_)
  refine hasBhPartition_intBox_of_hasBhPartition_Icc hpos ?_
  rw [← hasBhPartition_intBox_dim_one_iff]
  exact hasBhPartition_succ_boxBhRamsey h (fun _ : Fin 1 ↦ ∏ j, n j)

/-- Bridge from interval Ramsey lower bounds to box Ramsey upper bounds: if `1 ≤ k` and
`∏ j, n j < bhRamseyNumber h k`, then `boxBhRamsey h n < k`. -/
theorem boxBhRamsey_lt_of_prod_lt_bhRamseyNumber {d h k : ℕ} {n : Fin d → ℕ}
    (hpos : ∀ j, 0 < n j) (hk : 1 ≤ k) (hprod : ∏ j, n j < bhRamseyNumber h k) :
    boxBhRamsey h n < k :=
  boxBhRamsey_lt_of_hasBhPartition hk
    (hasBhPartition_intBox_of_hasBhPartition_Icc hpos (hasBhPartition_of_lt_bhRamseyNumber hprod))

end MixedRadix

end Papers.arxiv_2111_08076
