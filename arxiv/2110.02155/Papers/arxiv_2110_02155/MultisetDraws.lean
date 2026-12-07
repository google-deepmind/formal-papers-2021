module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bart Jacobs, "Urns & Tubes",
   arXiv:2110.02155, https://arxiv.org/abs/2110.02155, DOI:
   https://doi.org/10.32408/compositionality-4-4. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Finsupp.Weight
public import Mathlib.Data.Nat.Choose.Multinomial

import Mathlib.Data.Nat.Choose.Vandermonde

/-!
# Multiset Draws and Combinatorial Identities

Foundational multiset combinatorics for Bart Jacobs, *Urns & Tubes* (`arXiv:2110.02155v2`),
covering Section 3.1.

Finite multisets over an arbitrary type `X` are represented on the canonical finitely supported
function carrier `X →₀ ℕ`, with size `Finsupp.degree` and multinomial coefficient
`Finsupp.multinomial`. All declarations live inside `namespace Papers.arxiv_2110_02155`.

## Main declarations

- **Binary Vandermonde and multichoose convolutions**:
  - `add_choose_eq_sum_filter_antidiagonal`: binary Vandermonde identity over bounded summands.
  - `add_multichoose_eq`: binary multichoose Vandermonde convolution identity.
- **Multiset factorials, fixed-size draws, and accumulation**:
  - `multisetFactorial`: multiset factorial `∏ x, (φ x)!`, together with
    `multisetFactorial_mul_multinomial` and `multinomial_eq_factorial_div_multisetFactorial`.
  - `drawsSupp` and `drawsOfSize`: finsets of multisets of fixed degree `K` supported on
    `s : Finset X` (respectively on `X` when `[Fintype X]`).
  - `acc` and `accFiber`: sequence accumulation map `(Fin K → X) → (X →₀ ℕ)` and its finite
    fibers, with fiber-counting formulas `card_accFiber_self` and `card_accFiber`, and
    multinomial expansions `sum_drawsSupp_multinomial_mul_prod`,
    `sum_drawsSupp_multinomial_mul_finsuppProd`, and `sum_drawsOfSize_multinomial_mul_prod`.
- **Multiset orders, subtraction, binomials, and multichoose**:
  - `DrawsLe`, `drawsLeFinset`, and `degree_tsub_of_le`: bounded-size submultiset relation
    `φ ≤_K ψ` and degree of difference.
  - `FullyBelow` and `unitMultiset`: strict coordinatewise dominance `φ ≺ ψ`, distinguished from
    `<` by `fullyBelow_fin2_benchmark` and characterized via
    `fullyBelow_iff_le_tsub_unitMultiset`.
  - `multisetChoose` and `sum_drawsLeFinset_multisetChoose`: multiset binomial coefficients and
    the multiset Vandermonde identity.
  - `multisetMultichoose` and `sum_drawsSupp_multisetMultichoose`: multiset multichoose
    coefficients and the Pólya counting identity.

## Source correspondence

- **Section 3.1**:
  - Definition `\label{MltNumberDef}`: `Finsupp.degree`, `multisetFactorial`,
    `Finsupp.multinomial`, `multisetFactorial_mul_multinomial`,
    `multinomial_eq_factorial_div_multisetFactorial`.
  - Fact `\label{CoefficientFact}`: `acc`, `accFiber`, `card_accFiber_self`,
    `card_accFiber`, `sum_drawsSupp_multinomial_mul_prod`,
    `sum_drawsOfSize_multinomial_mul_prod`.
  - Definition `\label{MltOrderDef}` & display lines 1117--1125: `DrawsLe`, `drawsLeFinset`,
    `degree_tsub_of_le`, `FullyBelow`, `fullyBelow_fin2_benchmark`, `unitMultiset`,
    `fullyBelow_iff_le_tsub_unitMultiset`.
  - Equation `\label{MltBinomEqn}`: `multisetChoose`, `multisetChoose_mul_multisetFactorial`,
    `multisetChoose_eq_multisetFactorial_div`.
  - Proposition `\label{HypgeomCountProp}` & Equation `\label{VandermondeBinaryEqn}`:
    `sum_drawsLeFinset_multisetChoose`, `add_choose_eq_sum_filter_antidiagonal`.
  - Proposition `\label{PolyaCountProp}` & Equation `\label{VandermondeBibinaryEqn}`:
    `multisetMultichoose`, `add_multichoose_eq`, `sum_drawsSupp_multisetMultichoose`.

## Formalization Notes

None (the Pascal-rule typo in `\label{PascalRuleEqn}` is recorded in `MultinomialDraws.lean`).
-/

public section

namespace Papers.arxiv_2110_02155

open scoped Finset

section BinaryVandermonde

/-- Binary Vandermonde identity over bounded summands `b ≤ B`, `g ≤ G` with `b + g = K`. -/
theorem add_choose_eq_sum_filter_antidiagonal (B G K : ℕ) :
    (B + G).choose K =
      ∑ bg ∈ (Finset.antidiagonal K).filter (fun bg ↦ bg.1 ≤ B ∧ bg.2 ≤ G),
        B.choose bg.1 * G.choose bg.2 := by
  rw [Nat.add_choose_eq]
  symm
  refine Finset.sum_filter_of_ne fun bg _ hne ↦ ?_
  refine ⟨le_of_not_gt fun hb ↦ hne ?_, le_of_not_gt fun hg ↦ hne ?_⟩
  · simp [Nat.choose_eq_zero_of_lt hb]
  · simp [Nat.choose_eq_zero_of_lt hg]

/-- Multichoose Vandermonde convolution identity:
`(B + G).multichoose K = ∑ k ∈ range (K + 1), B.multichoose k * G.multichoose (K - k)`. -/
theorem add_multichoose_eq (B G K : ℕ) :
    (B + G).multichoose K =
      ∑ k ∈ Finset.range (K + 1), B.multichoose k * G.multichoose (K - k) := by
  induction B generalizing K with
  | zero =>
    rw [zero_add, Finset.sum_eq_single 0]
    · simp
    · rintro (_ | k) _ hk
      · exact (hk rfl).elim
      · simp
    · simp
  | succ B ihB =>
    induction K with
    | zero => simp
    | succ K _ =>
      rw [Finset.sum_range_succ']
      simp only [Nat.multichoose_zero_right, one_mul, Nat.sub_zero, Nat.succ_sub_succ_eq_sub,
        Nat.multichoose_succ_succ B, add_mul, Finset.sum_add_distrib]
      have h1 : (∑ k ∈ Finset.range (K + 1), B.multichoose (k + 1) * G.multichoose (K - k)) +
          G.multichoose (K + 1) = (B + G).multichoose (K + 1) := by
        rw [ihB (K + 1),
          Finset.sum_range_succ' (fun k ↦ B.multichoose k * G.multichoose (K + 1 - k))]
        simp only [Nat.multichoose_zero_right, one_mul, Nat.sub_zero, Nat.succ_sub_succ_eq_sub]
      have h2 := Nat.multichoose_succ_succ (B + G) K
      rw [Nat.add_right_comm B G 1] at h2
      omega

end BinaryVandermonde

noncomputable section

section MultisetFactorial

variable {X : Type*}

/-- The multiset factorial `∏ x ∈ φ.support, (φ x)!` of a finitely supported multiset `φ`. -/
def multisetFactorial (φ : X →₀ ℕ) : ℕ := φ.prod fun _ n ↦ n.factorial

theorem multisetFactorial_def (φ : X →₀ ℕ) :
    multisetFactorial φ = φ.prod fun _ n ↦ n.factorial := by rfl

theorem multisetFactorial_apply (φ : X →₀ ℕ) :
    multisetFactorial φ = ∏ x ∈ φ.support, (φ x).factorial := by rfl

@[simp]
theorem multisetFactorial_zero : multisetFactorial (0 : X →₀ ℕ) = 1 := by
  simp [multisetFactorial_def]

@[simp]
theorem multisetFactorial_single (x : X) (n : ℕ) :
    multisetFactorial (Finsupp.single x n) = n.factorial := by
  rw [multisetFactorial_def, Finsupp.prod_single_index]; rfl

/-- The multiset factorial of any multiset is strictly positive. -/
theorem multisetFactorial_pos (φ : X →₀ ℕ) : 0 < multisetFactorial φ :=
  Finset.prod_pos fun x _ ↦ Nat.factorial_pos (φ x)

theorem multisetFactorial_eq_prod_of_support_subset {φ : X →₀ ℕ} {s : Finset X}
    (h : φ.support ⊆ s) : multisetFactorial φ = ∏ x ∈ s, (φ x).factorial := by
  rw [multisetFactorial_apply]
  exact Finset.prod_subset h fun x _ hx ↦ by rw [Finsupp.notMem_support_iff.mp hx]; rfl

/-- The multiset factorial divides the factorial of the multiset degree. -/
theorem multisetFactorial_dvd_factorial_degree (φ : X →₀ ℕ) :
    multisetFactorial φ ∣ φ.degree.factorial :=
  Nat.prod_factorial_dvd_factorial_sum φ.support φ

/-- Product identity relating the multiset factorial, multinomial coefficient, and degree
factorial: `multisetFactorial φ * φ.multinomial = φ.degree.factorial`. -/
theorem multisetFactorial_mul_multinomial (φ : X →₀ ℕ) :
    multisetFactorial φ * φ.multinomial = φ.degree.factorial :=
  Nat.multinomial_spec φ.support φ

/-- The multinomial coefficient equals the degree factorial divided by the multiset factorial. -/
theorem multinomial_eq_factorial_div_multisetFactorial (φ : X →₀ ℕ) :
    φ.multinomial = φ.degree.factorial / multisetFactorial φ := by rfl

end MultisetFactorial

section FixedSizeAndAcc

variable {X : Type*}

/-- The finset of multisets `φ : X →₀ ℕ` of degree `K` whose support is contained in `s`. -/
def drawsSupp (s : Finset X) (K : ℕ) : Finset (X →₀ ℕ) :=
  let _ : DecidableEq X := Classical.decEq X
  (s.piAntidiag K).attach.map
    ⟨fun f ↦ Finsupp.onFinset s f.1 (Finset.mem_piAntidiag.mp f.2).2,
      fun _ _ h ↦ Subtype.ext (DFunLike.coe_fn_eq.mpr h)⟩

theorem drawsSupp_def (s : Finset X) (K : ℕ) :
    drawsSupp s K = (let _ : DecidableEq X := Classical.decEq X
      (s.piAntidiag K).attach.map ⟨fun f ↦ Finsupp.onFinset s f.1 (Finset.mem_piAntidiag.mp f.2).2,
        fun _ _ h ↦ Subtype.ext (DFunLike.coe_fn_eq.mpr h)⟩) := by rfl

@[simp, grind =]
theorem mem_drawsSupp_iff {s : Finset X} {K : ℕ} {φ : X →₀ ℕ} :
    φ ∈ drawsSupp s K ↔ φ.support ⊆ s ∧ φ.degree = K := by
  classical
  rw [drawsSupp_def]
  simp only [Finset.mem_map, Finset.mem_attach, true_and, Subtype.exists]
  refine ⟨?_, fun ⟨hsupp, hdeg⟩ ↦ ?_⟩
  · rintro ⟨f, hf, rfl⟩
    set g := Finsupp.onFinset s f (Finset.mem_piAntidiag.mp hf).2
    have hsub : g.support ⊆ s := Finsupp.support_onFinset_subset
    exact ⟨hsub, (Finset.sum_subset hsub fun _ _ hx ↦ Finsupp.notMem_support_iff.mp hx).trans
      (Finset.mem_piAntidiag.mp hf).1⟩
  · subst hdeg
    have hf : ∀ i, φ i ≠ 0 → i ∈ s := fun i hi ↦ hsupp (Finsupp.mem_support_iff.mpr hi)
    have hsum : ∑ i ∈ s, φ i = φ.degree :=
      (Finset.sum_subset hsupp fun _ _ hx ↦ Finsupp.notMem_support_iff.mp hx).symm
    exact ⟨⇑φ, Finset.mem_piAntidiag.mpr ⟨hsum, hf⟩, DFunLike.ext _ _ fun _ ↦ rfl⟩

@[simp]
theorem drawsSupp_zero (s : Finset X) : drawsSupp s 0 = {0} := by
  ext φ
  simp only [mem_drawsSupp_iff, Finsupp.degree_eq_zero_iff, Finset.mem_singleton,
    and_iff_right_iff_imp]
  rintro rfl; simp

@[simp]
theorem drawsSupp_empty (K : ℕ) :
    drawsSupp (∅ : Finset X) K = if K = 0 then {0} else ∅ := by
  ext φ; split_ifs with hK
  · subst hK; simp
  · simp only [mem_drawsSupp_iff, Finset.subset_empty, Finsupp.support_eq_empty,
      Finset.notMem_empty, iff_false, not_and]
    rintro rfl h0; exact hK h0.symm

theorem drawsSupp_singleton (x : X) (K : ℕ) :
    drawsSupp ({x} : Finset X) K = {Finsupp.single x K} := by
  ext φ
  simp only [mem_drawsSupp_iff, Finset.mem_singleton]
  refine ⟨?_, fun h ↦ h ▸ ⟨Finsupp.support_single_subset, Finsupp.degree_single x K⟩⟩
  rintro ⟨hsupp, rfl⟩
  rcases Finset.subset_singleton_iff.mp hsupp with hsupp | hsupp
  · rw [Finsupp.support_eq_empty.mp hsupp, map_zero, Finsupp.single_zero]
  · ext y; by_cases hy : y = x
    · subst hy; rw [Finsupp.degree_apply, hsupp, Finset.sum_singleton, Finsupp.single_eq_same]
    · have hy' : y ∉ φ.support := by simp [hsupp, hy]
      rw [Finsupp.notMem_support_iff.mp hy', Finsupp.single_eq_of_ne hy]

/-- The finset of all multisets of degree `K` over a finite type `X`. -/
def drawsOfSize (X : Type*) [Fintype X] (K : ℕ) : Finset (X →₀ ℕ) := drawsSupp Finset.univ K

theorem drawsOfSize_def (X : Type*) [Fintype X] (K : ℕ) :
    drawsOfSize X K = drawsSupp Finset.univ K := by rfl

@[simp, grind =]
theorem mem_drawsOfSize_iff [Fintype X] {K : ℕ} {φ : X →₀ ℕ} :
    φ ∈ drawsOfSize X K ↔ φ.degree = K := by simp [drawsOfSize_def]

/-- The accumulator map turning a length-`K` tuple `v : Fin K → X` into the multiset
`∑ i, single (v i) 1` of its entries. -/
def acc {K : ℕ} (v : Fin K → X) : X →₀ ℕ := ∑ i : Fin K, Finsupp.single (v i) 1

theorem acc_def {K : ℕ} (v : Fin K → X) : acc v = ∑ i : Fin K, Finsupp.single (v i) 1 := by rfl

@[simp]
theorem acc_zero (v : Fin 0 → X) : acc v = 0 := by simp [acc_def]

theorem acc_cons {K : ℕ} (x : X) (v : Fin K → X) :
    acc (Fin.cons x v) = Finsupp.single x 1 + acc v := by
  rw [acc_def, Fin.sum_univ_succ, Fin.cons_zero]; simp [acc_def]

theorem acc_snoc {K : ℕ} (v : Fin K → X) (x : X) :
    acc (Fin.snoc v x) = acc v + Finsupp.single x 1 := by
  rw [acc_def, Fin.sum_univ_castSucc, Fin.snoc_last]; simp [acc_def]

theorem acc_apply [DecidableEq X] {K : ℕ} (v : Fin K → X) (x : X) :
    acc v x = #{i : Fin K | v i = x} := by
  rw [acc_def, Finset.sum_apply', Finset.card_filter]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [Finsupp.single_apply, eq_comm]

@[simp]
theorem degree_acc {K : ℕ} (v : Fin K → X) : (acc v).degree = K := by
  rw [acc_def, map_sum]; simp

theorem mem_support_acc_iff {K : ℕ} {v : Fin K → X} {x : X} :
    x ∈ (acc v).support ↔ ∃ i : Fin K, v i = x := by
  classical
  rw [Finsupp.mem_support_iff, acc_apply, ne_eq, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  simp

/-- The finite fiber `{v : Fin K → X | acc v = φ}` of sequences of length `K` accumulating to
`φ`. -/
def accFiber (K : ℕ) (φ : X →₀ ℕ) : Finset (Fin K → X) :=
  let _ : DecidablePred (fun v : Fin K → X ↦ acc v = φ) := Classical.decPred _
  ((Finset.univ : Finset (Fin K → ↥φ.support)).map
    ⟨fun u i ↦ (u i).1, fun _ _ h ↦ funext fun i ↦ Subtype.ext (congr_fun h i)⟩).filter
    (fun v ↦ acc v = φ)

theorem accFiber_def (K : ℕ) (φ : X →₀ ℕ) :
    accFiber K φ =
      (let _ : DecidablePred (fun v : Fin K → X ↦ acc v = φ) := Classical.decPred _
      ((Finset.univ : Finset (Fin K → ↥φ.support)).map
        ⟨fun u i ↦ (u i).1, fun _ _ h ↦ funext fun i ↦ Subtype.ext (congr_fun h i)⟩).filter
        (fun v ↦ acc v = φ)) := by
  rfl

@[simp, grind =]
theorem mem_accFiber_iff {K : ℕ} {φ : X →₀ ℕ} {v : Fin K → X} :
    v ∈ accFiber K φ ↔ acc v = φ := by
  rw [accFiber_def]
  simp only [Finset.mem_filter, Finset.mem_map, Finset.mem_univ, true_and, and_iff_right_iff_imp]
  rintro rfl
  exact ⟨fun i ↦ ⟨v i, mem_support_acc_iff.mpr ⟨i, rfl⟩⟩, rfl⟩

theorem accFiber_eq_empty_of_ne {K : ℕ} {φ : X →₀ ℕ} (h : φ.degree ≠ K) :
    accFiber K φ = ∅ :=
  Finset.eq_empty_iff_forall_notMem.mpr fun v hv ↦ h ((mem_accFiber_iff.mp hv) ▸ degree_acc v)

private lemma multisetFactorial_eq_mul_tsub_single {φ : X →₀ ℕ} {x : X} (hx : x ∈ φ.support) :
    multisetFactorial φ = φ x * multisetFactorial (φ - Finsupp.single x 1) := by
  classical
  set φ' : X →₀ ℕ := φ - Finsupp.single x 1
  have h1 : (φ x).factorial = φ x * (φ' x).factorial := by
    simp only [φ', Finsupp.tsub_apply, Finsupp.single_eq_same]
    exact (Nat.mul_factorial_pred (Finsupp.mem_support_iff.mp hx)).symm
  rw [multisetFactorial_apply, multisetFactorial_eq_prod_of_support_subset Finsupp.support_tsub,
    ← Finset.mul_prod_erase φ.support (fun y ↦ (φ y).factorial) hx,
    ← Finset.mul_prod_erase φ.support (fun y ↦ (φ' y).factorial) hx, h1, mul_assoc]
  congr 2
  refine Finset.prod_congr rfl fun y hy ↦ ?_
  simp only [φ', Finsupp.tsub_apply, Finsupp.single_eq_of_ne (Finset.ne_of_mem_erase hy),
    Nat.sub_zero]

private lemma degree_tsub_single_one {φ : X →₀ ℕ} {x : X} (hx : x ∈ φ.support) :
    (φ - Finsupp.single x 1).degree = φ.degree - 1 := by
  have hle : Finsupp.single x 1 ≤ φ :=
    Finsupp.single_le_iff.mpr (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hx))
  have hdeg := congr_arg Finsupp.degree (_root_.add_tsub_cancel_of_le hle)
  rw [map_add, Finsupp.degree_single] at hdeg; omega

/-- The number of length-`K` sequences accumulating to `φ` equals `φ.multinomial` when
`φ.degree = K`, and `0` otherwise. -/
theorem card_accFiber (K : ℕ) (φ : X →₀ ℕ) :
    (accFiber K φ).card = if φ.degree = K then φ.multinomial else 0 := by
  classical
  induction K generalizing φ with
  | zero =>
    split_ifs with hdeg
    · obtain rfl : φ = 0 := (Finsupp.degree_eq_zero_iff φ).mp hdeg
      have heq : accFiber 0 (0 : X →₀ ℕ) = {Fin.elim0} := by
        ext v; simp [Subsingleton.elim v Fin.elim0]
      rw [heq, Finset.card_singleton]; simp [Finsupp.multinomial]
    · simp [accFiber_eq_empty_of_ne hdeg]
  | succ K ih =>
    split_ifs with hdeg
    · let emb (x : X) : (Fin K → X) ↪ (Fin (K + 1) → X) :=
        ⟨fun u ↦ Fin.cons x u, Fin.cons_right_injective (α := fun _ ↦ X) x⟩
      have hdecomp : accFiber (K + 1) φ =
          φ.support.biUnion fun x ↦ (accFiber K (φ - Finsupp.single x 1)).map (emb x) := by
        ext v
        simp only [mem_accFiber_iff, Finset.mem_biUnion, Finset.mem_map, emb,
          Function.Embedding.coeFn_mk]
        refine ⟨?_, ?_⟩
        · rintro rfl
          refine ⟨v 0, mem_support_acc_iff.mpr ⟨0, rfl⟩, Fin.tail v, ?_, Fin.cons_self_tail v⟩
          have hcons : acc v = Finsupp.single (v 0) 1 + acc (Fin.tail v) := by
            conv_lhs => rw [← Fin.cons_self_tail v, acc_cons]
          ext y; simp [hcons]
        · rintro ⟨x, hx, u, hu, rfl⟩
          rw [acc_cons, hu]
          exact _root_.add_tsub_cancel_of_le
            (Finsupp.single_le_iff.mpr (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hx)))
      have hdisj : (φ.support : Set X).PairwiseDisjoint fun x ↦
          (accFiber K (φ - Finsupp.single x 1)).map (emb x) := by
        intro x₁ _ x₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
        simp only [Finset.mem_map, emb, Function.Embedding.coeFn_mk, forall_exists_index, and_imp]
        rintro _ u₁ _ rfl ⟨u₂, _, heq⟩
        exact hne (by simpa using congr_fun heq.symm 0)
      rw [hdecomp, Finset.card_biUnion hdisj]
      have hsum : ∑ x ∈ φ.support, ((accFiber K (φ - Finsupp.single x 1)).map (emb x)).card =
          ∑ x ∈ φ.support, (φ - Finsupp.single x 1).multinomial :=
        Finset.sum_congr rfl fun x hx ↦ by
          rw [Finset.card_map, ih, degree_tsub_single_one hx, hdeg, Nat.add_sub_cancel]; simp
      rw [hsum]
      refine Nat.eq_of_mul_eq_mul_left (multisetFactorial_pos φ) ?_
      rw [Finset.mul_sum, multisetFactorial_mul_multinomial]
      have hterms : ∑ x ∈ φ.support, multisetFactorial φ * (φ - Finsupp.single x 1).multinomial =
          ∑ x ∈ φ.support, φ x * K.factorial :=
        Finset.sum_congr rfl fun x hx ↦ by
          rw [multisetFactorial_eq_mul_tsub_single hx, mul_assoc,
            multisetFactorial_mul_multinomial, degree_tsub_single_one hx, hdeg, Nat.add_sub_cancel]
      rw [hterms, ← Finset.sum_mul, ← Finsupp.degree_apply, hdeg, Nat.factorial_succ]
    · simp [accFiber_eq_empty_of_ne hdeg]

/-- For any multiset `φ`, the number of sequences of length `φ.degree` accumulating to `φ` equals
the multinomial coefficient `φ.multinomial`. -/
theorem card_accFiber_self (φ : X →₀ ℕ) : (accFiber φ.degree φ).card = φ.multinomial := by
  simp [card_accFiber]

/-- Multinomial theorem indexed by `drawsSupp s K`:
`(∑ x ∈ s, a x) ^ K = ∑ φ ∈ drawsSupp s K, φ.multinomial * ∏ x ∈ s, a x ^ φ x`. -/
theorem sum_drawsSupp_multinomial_mul_prod {R : Type*} [CommSemiring R]
    (s : Finset X) (a : X → R) (K : ℕ) :
    (∑ x ∈ s, a x) ^ K = ∑ φ ∈ drawsSupp s K, (φ.multinomial : R) * ∏ x ∈ s, a x ^ φ x := by
  classical
  rw [Finset.sum_pow_eq_sum_piAntidiag]
  refine Finset.sum_bij (fun f hf ↦ Finsupp.onFinset s f (Finset.mem_piAntidiag.mp hf).2)
    ?_ (fun _ _ _ _ h ↦ DFunLike.coe_fn_eq.mpr h) ?_ ?_
  · intro f hf
    set g := Finsupp.onFinset s f (Finset.mem_piAntidiag.mp hf).2
    have hsub : g.support ⊆ s := Finsupp.support_onFinset_subset
    exact mem_drawsSupp_iff.mpr ⟨hsub,
      (Finset.sum_subset hsub fun _ _ hx ↦ Finsupp.notMem_support_iff.mp hx).trans
        (Finset.mem_piAntidiag.mp hf).1⟩
  · intro φ hφ
    rw [mem_drawsSupp_iff] at hφ
    refine ⟨⇑φ, Finset.mem_piAntidiag.mpr ⟨?_, fun x hx ↦
      hφ.1 (Finsupp.mem_support_iff.mpr hx)⟩, DFunLike.ext _ _ fun _ ↦ rfl⟩
    exact (Finset.sum_subset hφ.1 fun _ _ hx ↦ Finsupp.notMem_support_iff.mp hx).symm.trans hφ.2
  · intro f hf
    rw [Finsupp.multinomial_eq_of_support_subset Finsupp.support_onFinset_subset]; rfl

/-- Multinomial theorem indexed by `drawsSupp s K` using `Finsupp.prod` for monomial powers. -/
theorem sum_drawsSupp_multinomial_mul_finsuppProd {R : Type*} [CommSemiring R]
    (s : Finset X) (a : X → R) (K : ℕ) :
    (∑ x ∈ s, a x) ^ K =
      ∑ φ ∈ drawsSupp s K, (φ.multinomial : R) * φ.prod fun x k ↦ a x ^ k := by
  rw [sum_drawsSupp_multinomial_mul_prod]
  refine Finset.sum_congr rfl fun φ hφ ↦ congr_arg _ (Finset.prod_subset (mem_drawsSupp_iff.mp hφ).1
    fun x _ hx ↦ by rw [Finsupp.notMem_support_iff.mp hx, pow_zero]).symm

/-- Multinomial theorem over a finite type `X`, indexed by `drawsOfSize X K`. -/
theorem sum_drawsOfSize_multinomial_mul_prod [Fintype X] {R : Type*} [CommSemiring R]
    (a : X → R) (K : ℕ) :
    (∑ x : X, a x) ^ K = ∑ φ ∈ drawsOfSize X K, (φ.multinomial : R) * ∏ x : X, a x ^ φ x :=
  sum_drawsSupp_multinomial_mul_prod Finset.univ a K

end FixedSizeAndAcc

section MultisetOrder

variable {X : Type*}

/-- Bounded-size submultiset relation `φ ≤_K ψ`, holding when `φ` has degree `K` and `φ ≤ ψ`. -/
def DrawsLe (K : ℕ) (φ ψ : X →₀ ℕ) : Prop := φ.degree = K ∧ φ ≤ ψ

theorem drawsLe_def (K : ℕ) (φ ψ : X →₀ ℕ) : DrawsLe K φ ψ = (φ.degree = K ∧ φ ≤ ψ) := by rfl

@[simp, grind =]
theorem drawsLe_iff {K : ℕ} {φ ψ : X →₀ ℕ} : DrawsLe K φ ψ ↔ φ.degree = K ∧ φ ≤ ψ := Iff.rfl

/-- The finset of submultisets `φ ≤ ψ` of degree `K`. -/
def drawsLeFinset (K : ℕ) (ψ : X →₀ ℕ) : Finset (X →₀ ℕ) := (drawsSupp ψ.support K).filter (· ≤ ψ)

theorem drawsLeFinset_def (K : ℕ) (ψ : X →₀ ℕ) :
    drawsLeFinset K ψ = (drawsSupp ψ.support K).filter (· ≤ ψ) := by rfl

@[simp, grind =]
theorem mem_drawsLeFinset_iff {K : ℕ} {φ ψ : X →₀ ℕ} :
    φ ∈ drawsLeFinset K ψ ↔ DrawsLe K φ ψ := by
  rw [drawsLeFinset_def, Finset.mem_filter, mem_drawsSupp_iff, drawsLe_iff]
  exact ⟨fun ⟨⟨_, hd⟩, hle⟩ ↦ ⟨hd, hle⟩, fun ⟨hd, hle⟩ ↦ ⟨⟨Finsupp.support_mono hle, hd⟩, hle⟩⟩

/-- The degree of a multiset difference `ψ - φ` equals `ψ.degree - φ.degree` when `φ ≤ ψ`. -/
theorem degree_tsub_of_le {φ ψ : X →₀ ℕ} (h : φ ≤ ψ) :
    (ψ - φ).degree = ψ.degree - φ.degree := by
  have hdeg := congr_arg Finsupp.degree (_root_.add_tsub_cancel_of_le h)
  rw [map_add] at hdeg; omega

theorem drawsLeFinset_eq_empty_of_lt {K : ℕ} {ψ : X →₀ ℕ} (h : ψ.degree < K) :
    drawsLeFinset K ψ = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro φ hφ
  rw [mem_drawsLeFinset_iff, drawsLe_iff] at hφ
  have hdeg := congr_arg Finsupp.degree (_root_.add_tsub_cancel_of_le hφ.2)
  rw [map_add, hφ.1] at hdeg; omega

/-- Strict coordinatewise dominance `φ ≺ ψ` ("fully below"): `φ x < ψ x` for every `x : X`. -/
def FullyBelow (φ ψ : X →₀ ℕ) : Prop := ∀ x, φ x < ψ x

theorem fullyBelow_def (φ ψ : X →₀ ℕ) : FullyBelow φ ψ = ∀ x, φ x < ψ x := by rfl

@[simp, grind =]
theorem fullyBelow_iff {φ ψ : X →₀ ℕ} : FullyBelow φ ψ ↔ ∀ x, φ x < ψ x := Iff.rfl

/-- Concrete two-element benchmark distinguishing strict multiset order `<` from `FullyBelow`:
`2|0⟩ + 3|1⟩ < 3|0⟩ + 3|1⟩` without being `FullyBelow`, whereas
`2|0⟩ + 2|1⟩` is `FullyBelow` `3|0⟩ + 3|1⟩`. -/
theorem fullyBelow_fin2_benchmark :
    Finsupp.single (0 : Fin 2) 2 + Finsupp.single 1 3 <
        Finsupp.single (0 : Fin 2) 3 + Finsupp.single 1 3 ∧
      ¬ FullyBelow (Finsupp.single (0 : Fin 2) 2 + Finsupp.single 1 3)
        (Finsupp.single (0 : Fin 2) 3 + Finsupp.single 1 3) ∧
      FullyBelow (Finsupp.single (0 : Fin 2) 2 + Finsupp.single 1 2)
        (Finsupp.single (0 : Fin 2) 3 + Finsupp.single 1 3) := by
  refine ⟨lt_iff_le_and_ne.mpr ⟨fun i ↦ ?_, fun h ↦ ?_⟩,
    fun h ↦ by simpa using h 1, fun i ↦ ?_⟩
  · rcases i with ⟨_ | _ | _, hi⟩ <;> [simp; simp; omega]
  · simpa using DFunLike.congr_fun h 0
  · rcases i with ⟨_ | _ | _, hi⟩ <;> [simp; simp; omega]

/-- The unit multiset `∑ x : X, 1|x⟩` assigning multiplicity `1` to each element of a finite type
`X`. -/
def unitMultiset (X : Type*) [Fintype X] : X →₀ ℕ := ∑ x : X, Finsupp.single x 1

theorem unitMultiset_def (X : Type*) [Fintype X] :
    unitMultiset X = ∑ x : X, Finsupp.single x 1 := by rfl

@[simp, grind =]
theorem unitMultiset_apply [Fintype X] (x : X) : unitMultiset X x = 1 := by
  classical simp [unitMultiset_def, Finset.sum_apply', Finsupp.single_apply]

@[simp]
theorem degree_unitMultiset [Fintype X] : (unitMultiset X).degree = Fintype.card X := by
  rw [Finsupp.degree_eq_sum]; simp

@[simp]
theorem support_unitMultiset [Fintype X] : (unitMultiset X).support = Finset.univ := by
  ext x; simp

/-- When every coordinate of `τ` is at least `1` (`unitMultiset X ≤ τ`), `φ` is `FullyBelow` `τ`
if and only if `φ ≤ τ - unitMultiset X`. -/
theorem fullyBelow_iff_le_tsub_unitMultiset [Fintype X] {φ τ : X →₀ ℕ}
    (hτ : unitMultiset X ≤ τ) : FullyBelow φ τ ↔ φ ≤ τ - unitMultiset X := by
  rw [fullyBelow_iff, Finsupp.le_def]
  refine forall_congr' fun x ↦ ?_
  have hx : 1 ≤ τ x := by simpa using hτ x
  rw [Finsupp.tsub_apply, unitMultiset_apply]; omega

end MultisetOrder

section MultisetBinomialAndMultichoose

variable {X : Type*}

/-- The multiset binomial coefficient `∏ x, (ψ x).choose (φ x)`. -/
def multisetChoose (ψ φ : X →₀ ℕ) : ℕ :=
  let _ : DecidableEq X := Classical.decEq X
  ∏ x ∈ ψ.support ∪ φ.support, (ψ x).choose (φ x)

theorem multisetChoose_def (ψ φ : X →₀ ℕ) :
    multisetChoose ψ φ = (let _ : DecidableEq X := Classical.decEq X
      ∏ x ∈ ψ.support ∪ φ.support, (ψ x).choose (φ x)) := by rfl

theorem multisetChoose_eq_prod_of_support_subset {ψ φ : X →₀ ℕ} {s : Finset X}
    (hψ : ψ.support ⊆ s) (hφ : φ.support ⊆ s) :
    multisetChoose ψ φ = ∏ x ∈ s, (ψ x).choose (φ x) := by
  classical
  rw [multisetChoose_def]
  refine Finset.prod_subset (Finset.union_subset hψ hφ) fun x _ hx ↦ ?_
  rw [Finset.mem_union, not_or, Finsupp.notMem_support_iff, Finsupp.notMem_support_iff] at hx
  rw [hx.1, hx.2, Nat.choose_zero_right]

/-- When `φ ≤ ψ`, the multiset binomial coefficient equals `∏ x ∈ ψ.support, (ψ x).choose (φ x)`. -/
theorem multisetChoose_eq_prod_support {ψ φ : X →₀ ℕ} (h : φ ≤ ψ) :
    multisetChoose ψ φ = ∏ x ∈ ψ.support, (ψ x).choose (φ x) :=
  multisetChoose_eq_prod_of_support_subset Finset.Subset.rfl (Finsupp.support_mono h)

/-- Over a finite type `X`, the multiset binomial coefficient equals the product over all
`x : X`. -/
theorem multisetChoose_eq_prod_univ [Fintype X] (ψ φ : X →₀ ℕ) :
    multisetChoose ψ φ = ∏ x : X, (ψ x).choose (φ x) :=
  multisetChoose_eq_prod_of_support_subset (Finset.subset_univ _) (Finset.subset_univ _)

theorem multisetChoose_eq_zero_of_not_le {ψ φ : X →₀ ℕ} (h : ¬ φ ≤ ψ) :
    multisetChoose ψ φ = 0 := by
  classical
  obtain ⟨x, hx⟩ := not_forall.mp (mt Finsupp.le_def.mpr h)
  have hmem : x ∈ ψ.support ∪ φ.support :=
    Finset.mem_union_right _ (Finsupp.mem_support_iff.mpr (by omega))
  rw [multisetChoose_def]
  exact Finset.prod_eq_zero hmem (Nat.choose_eq_zero_of_lt (not_le.mp hx))

@[simp]
theorem multisetChoose_zero_right (ψ : X →₀ ℕ) : multisetChoose ψ 0 = 1 := by
  rw [multisetChoose_eq_prod_support (zero_le : 0 ≤ ψ)]; simp

@[simp]
theorem multisetChoose_self (ψ : X →₀ ℕ) : multisetChoose ψ ψ = 1 := by
  rw [multisetChoose_eq_prod_support le_rfl]; simp

/-- Factorial identity for multiset binomial coefficients when `φ ≤ ψ`:
`multisetChoose ψ φ * (multisetFactorial φ * multisetFactorial (ψ - φ)) = multisetFactorial ψ`. -/
theorem multisetChoose_mul_multisetFactorial {ψ φ : X →₀ ℕ} (h : φ ≤ ψ) :
    multisetChoose ψ φ * (multisetFactorial φ * multisetFactorial (ψ - φ)) =
      multisetFactorial ψ := by
  rw [multisetChoose_eq_prod_support h,
    multisetFactorial_eq_prod_of_support_subset (Finsupp.support_mono h),
    multisetFactorial_eq_prod_of_support_subset Finsupp.support_tsub,
    multisetFactorial_apply, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun x _ ↦ ?_
  rw [Finsupp.tsub_apply, ← mul_assoc]; exact Nat.choose_mul_factorial_mul_factorial (h x)

/-- Quotient formula for the multiset binomial coefficient when `φ ≤ ψ`. -/
theorem multisetChoose_eq_multisetFactorial_div {ψ φ : X →₀ ℕ} (h : φ ≤ ψ) :
    multisetChoose ψ φ =
      multisetFactorial ψ / (multisetFactorial φ * multisetFactorial (ψ - φ)) := by
  have hpos := Nat.mul_pos (multisetFactorial_pos φ) (multisetFactorial_pos (ψ - φ))
  rw [← multisetChoose_mul_multisetFactorial h, Nat.mul_div_cancel _ hpos]

private lemma sum_drawsSupp_insert [DecidableEq X] {M : Type*} [AddCommMonoid M]
    {a : X} {s : Finset X} (ha : a ∉ s) (K : ℕ) (g : (X →₀ ℕ) → M) :
    ∑ φ ∈ drawsSupp (insert a s) K, g φ =
      ∑ k ∈ Finset.range (K + 1), ∑ φ' ∈ drawsSupp s (K - k), g (Finsupp.single a k + φ') := by
  rw [← Finset.sum_sigma (Finset.range (K + 1)) (fun k ↦ drawsSupp s (K - k))
    (fun p ↦ g (Finsupp.single a p.1 + p.2))]
  symm
  refine Finset.sum_bij (fun p _ ↦ Finsupp.single a p.1 + p.2) ?_ ?_ ?_ fun _ _ ↦ rfl
  · rintro ⟨k, φ'⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_range, mem_drawsSupp_iff] at hp ⊢
    refine ⟨Finsupp.support_add.trans (Finset.union_subset
      (Finsupp.support_single_subset.trans (Finset.singleton_subset_iff.mpr
        (Finset.mem_insert_self a s))) (hp.2.1.trans (Finset.subset_insert a s))), ?_⟩
    rw [map_add, Finsupp.degree_single, hp.2.2]; omega
  · rintro ⟨k₁, φ₁⟩ hp₁ ⟨k₂, φ₂⟩ hp₂ heq
    simp only [Finset.mem_sigma, mem_drawsSupp_iff] at hp₁ hp₂
    have hφ₁a : φ₁ a = 0 := Finsupp.notMem_support_iff.mp (fun h ↦ ha (hp₁.2.1 h))
    have hφ₂a : φ₂ a = 0 := Finsupp.notMem_support_iff.mp (fun h ↦ ha (hp₂.2.1 h))
    have hk : k₁ = k₂ := by simpa [hφ₁a, hφ₂a] using DFunLike.congr_fun heq a
    subst hk; exact Sigma.ext rfl (heq_of_eq (add_left_cancel heq))
  · intro φ hφ
    rw [mem_drawsSupp_iff] at hφ
    refine ⟨⟨φ a, φ - Finsupp.single a (φ a)⟩, ?_, _root_.add_tsub_cancel_of_le (by simp)⟩
    simp only [Finset.mem_sigma, Finset.mem_range, mem_drawsSupp_iff]
    have hka : φ a ≤ K := hφ.2 ▸ Finsupp.le_degree a φ
    refine ⟨by omega, fun z hz ↦ ?_,
      by rw [degree_tsub_of_le (by simp), hφ.2, Finsupp.degree_single]⟩
    rw [Finsupp.mem_support_iff, Finsupp.tsub_apply] at hz
    have hza : z ≠ a := by rintro rfl; simp at hz
    exact Finset.mem_of_mem_insert_of_ne (hφ.1 (Finsupp.mem_support_iff.mpr (by omega))) hza

private lemma sum_drawsLeFinset_eq_sum_drawsSupp (ψ : X →₀ ℕ) (K : ℕ) :
    ∑ φ ∈ drawsLeFinset K ψ, multisetChoose ψ φ =
      ∑ φ ∈ drawsSupp ψ.support K, multisetChoose ψ φ := by
  rw [drawsLeFinset_def]
  exact Finset.sum_filter_of_ne fun φ _ hne ↦ not_not.mp (mt multisetChoose_eq_zero_of_not_le hne)

/-- Multiset Vandermonde identity: summing `multisetChoose ψ φ` over all submultisets `φ ≤_K ψ`
yields `(ψ.degree).choose K`. -/
theorem sum_drawsLeFinset_multisetChoose (ψ : X →₀ ℕ) (K : ℕ) :
    ∑ φ ∈ drawsLeFinset K ψ, multisetChoose ψ φ = ψ.degree.choose K := by
  classical
  induction ψ using Finsupp.induction generalizing K with
  | zero =>
    rw [sum_drawsLeFinset_eq_sum_drawsSupp, Finsupp.support_zero, drawsSupp_empty]
    rcases K with _ | K <;> simp
  | single_add a b ψ' ha hb ih =>
    have hsupp : (Finsupp.single a b + ψ').support = insert a ψ'.support := by
      rw [Finsupp.support_add_eq, Finsupp.support_single a hb, Finset.singleton_union]
      rwa [Finsupp.support_single a hb, Finset.disjoint_singleton_left]
    rw [sum_drawsLeFinset_eq_sum_drawsSupp, hsupp, sum_drawsSupp_insert ha]
    have hfactor : ∀ k ∈ Finset.range (K + 1),
        ∑ φ' ∈ drawsSupp ψ'.support (K - k),
          multisetChoose (Finsupp.single a b + ψ') (Finsupp.single a k + φ') =
        b.choose k * ψ'.degree.choose (K - k) := by
      intro k _
      have hterm : ∀ φ' ∈ drawsSupp ψ'.support (K - k),
          multisetChoose (Finsupp.single a b + ψ') (Finsupp.single a k + φ') =
          b.choose k * multisetChoose ψ' φ' := by
        intro φ' hφ'
        have hφ's := (mem_drawsSupp_iff.mp hφ').1
        have hsub : (Finsupp.single a k + φ').support ⊆ insert a ψ'.support :=
          Finsupp.support_add.trans (Finset.union_subset
            (Finsupp.support_single_subset.trans
              (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self a _)))
            (hφ's.trans (Finset.subset_insert a _)))
        rw [multisetChoose_eq_prod_of_support_subset hsupp.le hsub, Finset.prod_insert ha,
          multisetChoose_eq_prod_of_support_subset Finset.Subset.rfl hφ's]
        have hφ'a : φ' a = 0 := Finsupp.notMem_support_iff.mp (fun h ↦ ha (hφ's h))
        congr 1
        · simp [hφ'a, Finsupp.notMem_support_iff.mp ha]
        · refine Finset.prod_congr rfl fun x hx ↦ ?_
          have hxa : x ≠ a := fun h ↦ ha (h ▸ hx)
          rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hxa, zero_add,
            Finsupp.add_apply, Finsupp.single_eq_of_ne hxa, zero_add]
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← sum_drawsLeFinset_eq_sum_drawsSupp, ih]
    rw [Finset.sum_congr rfl hfactor, map_add, Finsupp.degree_single, Nat.add_choose_eq,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]

/-- The multiset multichoose coefficient `∏ x ∈ ψ.support, (ψ x).multichoose (φ x)`. -/
def multisetMultichoose (ψ φ : X →₀ ℕ) : ℕ := ∏ x ∈ ψ.support, (ψ x).multichoose (φ x)

theorem multisetMultichoose_def (ψ φ : X →₀ ℕ) :
    multisetMultichoose ψ φ = ∏ x ∈ ψ.support, (ψ x).multichoose (φ x) := by rfl

@[simp]
theorem multisetMultichoose_zero_right (ψ : X →₀ ℕ) : multisetMultichoose ψ 0 = 1 := by
  simp [multisetMultichoose_def]

theorem multisetMultichoose_single_left (x : X) {n : ℕ} (hn : n ≠ 0) (φ : X →₀ ℕ) :
    multisetMultichoose (Finsupp.single x n) φ = n.multichoose (φ x) := by
  rw [multisetMultichoose_def, Finsupp.support_single x hn, Finset.prod_singleton,
    Finsupp.single_eq_same]

/-- Every multiset multichoose coefficient is strictly positive, since `ψ x ≥ 1` on `ψ.support`. -/
theorem multisetMultichoose_pos (ψ φ : X →₀ ℕ) : 0 < multisetMultichoose ψ φ := by
  rw [multisetMultichoose_def]
  refine Finset.prod_pos fun x hx ↦ ?_
  have hpos : 0 < ψ x := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hx)
  rw [Nat.multichoose_eq]; exact Nat.choose_pos (by omega)

/-- Pólya multichoose counting identity: for any nonempty multiset `ψ ≠ 0` and draw size `K`,
summing `multisetMultichoose ψ φ` over `φ ∈ drawsSupp ψ.support K` yields
`(ψ.degree).multichoose K`. -/
theorem sum_drawsSupp_multisetMultichoose {ψ : X →₀ ℕ} (hψ : ψ ≠ 0) (K : ℕ) :
    ∑ φ ∈ drawsSupp ψ.support K, multisetMultichoose ψ φ = ψ.degree.multichoose K := by
  classical
  suffices ∀ (s : Finset X), s.Nonempty → ∀ (ψ : X →₀ ℕ), ψ.support = s → ∀ K : ℕ,
      ∑ φ ∈ drawsSupp s K, multisetMultichoose ψ φ = ψ.degree.multichoose K from
    this ψ.support (Finsupp.support_nonempty_iff.mpr hψ) ψ rfl K
  intro s hs_ne
  induction hs_ne using Finset.Nonempty.cons_induction with
  | singleton x =>
    intro ψ hsupp K
    have hψ_eq : ψ = Finsupp.single x (ψ x) := by
      ext y; by_cases hy : y = x
      · subst hy; simp
      · rw [Finsupp.notMem_support_iff.mp (by simp [hsupp, hy]), Finsupp.single_eq_of_ne hy]
    have hx_ne : ψ x ≠ 0 := Finsupp.mem_support_iff.mp (hsupp ▸ Finset.mem_singleton_self x)
    rw [drawsSupp_singleton, Finset.sum_singleton, hψ_eq,
      multisetMultichoose_single_left x hx_ne, Finsupp.single_eq_same, Finsupp.degree_single]
  | cons y S hy _ ih =>
    intro ψ hsupp K
    rw [Finset.cons_eq_insert] at hsupp ⊢
    set ℓ := ψ y
    set ψ' := ψ - Finsupp.single y ℓ
    have hψ_split : ψ = Finsupp.single y ℓ + ψ' :=
      (_root_.add_tsub_cancel_of_le (by simp [ℓ])).symm
    have hψ'_supp : ψ'.support = S := by
      ext z; rw [Finsupp.mem_support_iff]; by_cases hzy : z = y
      · subst hzy; simp [ψ', ℓ, hy]
      · have hmem : z ∈ ψ.support ↔ z ∈ insert y S := by rw [hsupp]
        rw [Finsupp.mem_support_iff, Finset.mem_insert] at hmem
        simpa [ψ', Finsupp.tsub_apply, hzy] using hmem
    rw [sum_drawsSupp_insert hy]
    have hfactor : ∀ k ∈ Finset.range (K + 1),
        ∑ φ' ∈ drawsSupp S (K - k), multisetMultichoose ψ (Finsupp.single y k + φ') =
        ℓ.multichoose k * ψ'.degree.multichoose (K - k) := by
      intro k _
      have hterm : ∀ φ' ∈ drawsSupp S (K - k),
          multisetMultichoose ψ (Finsupp.single y k + φ') =
          ℓ.multichoose k * multisetMultichoose ψ' φ' := by
        intro φ' hφ'
        have hφ'y : φ' y = 0 :=
          Finsupp.notMem_support_iff.mp (fun h ↦ hy ((mem_drawsSupp_iff.mp hφ').1 h))
        rw [multisetMultichoose_def, hsupp, Finset.prod_insert hy,
          multisetMultichoose_def, hψ'_supp]
        congr 1
        · simp [ℓ, hφ'y]
        · refine Finset.prod_congr rfl fun x hx ↦ ?_
          have hxy : x ≠ y := fun h ↦ hy (h ▸ hx)
          have hψx : ψ x = ψ' x := by
            rw [hψ_split, Finsupp.add_apply, Finsupp.single_eq_of_ne hxy, zero_add]
          rw [hψx, Finsupp.add_apply, Finsupp.single_eq_of_ne hxy, zero_add]
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ih ψ' hψ'_supp (K - k)]
    rw [Finset.sum_congr rfl hfactor, ← add_multichoose_eq, hψ_split, map_add,
      Finsupp.degree_single]

end MultisetBinomialAndMultichoose

end

end Papers.arxiv_2110_02155
