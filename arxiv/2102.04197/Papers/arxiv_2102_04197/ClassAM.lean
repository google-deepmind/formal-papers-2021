module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michele Caprio, Andrea Aveni, Sayan
   Mukherjee, "Concerning three classes of non-Diophantine arithmetics", arXiv:2102.04197 (v3),
   https://arxiv.org/abs/2102.04197, DOI: https://doi.org/10.2140/involve.2022.15.763. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.Topology.Order.ProjIcc
public import Papers.arxiv_2102_04197.Defs

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.NumberTheory.Real.Irrational

/-!
# Class $\{\mathbf{A}_M\}_{M \ge 1}$ of Non-Diophantine Prearithmetics

Formalization of Section 2 and column 1 of Table 1 of Caprio, Aveni, and Mukherjee,
*Concerning three classes of Non-Diophantine arithmetics* (`arXiv:2102.04197v3`,
`Template.tex`).

## Main declarations

- `Papers.arxiv_2102_04197.IsClassAMCarrier`: axiomatic characterization of the carrier
  `A ⊆ [0, ∞)` of $\mathbf{A}_M$, with `Papers.arxiv_2102_04197.Icc_isClassAMCarrier` and
  `Papers.arxiv_2102_04197.amAdd_assoc_of_isClassAMCarrier`.
- `Papers.arxiv_2102_04197.rationalUnitIcc`,
  `Papers.arxiv_2102_04197.rationalUnitIcc_isClassAMCarrier`,
  `Papers.arxiv_2102_04197.rationalUnitIcc_ne_Icc`,
  `Papers.arxiv_2102_04197.exists_isClassAMCarrier_ne_Icc`: counterexample showing that
  axioms (i)–(iii) alone do not force $A_M = [0, M]$.
- `Papers.arxiv_2102_04197.eq_Icc_of_isClassAMCarrier_of_seriesClosed`: repaired carrier
  characterization assuming closure under limits of $\oplus$-series.
- `Papers.arxiv_2102_04197.zeroAM`, `Papers.arxiv_2102_04197.oneAM`,
  `Papers.arxiv_2102_04197.topAM`, `Papers.arxiv_2102_04197.amAdd`,
  `Papers.arxiv_2102_04197.amMul`, `Papers.arxiv_2102_04197.projAM`,
  `Papers.arxiv_2102_04197.prearithmeticAM`: concrete operations, coprojector
  `projAM : ℝ≥0 → Set.Icc 0 M`, and prearithmetic $\mathbf{A}_M$.
- `Papers.arxiv_2102_04197.amAdd_assoc`, `Papers.arxiv_2102_04197.amNsmul`,
  `Papers.arxiv_2102_04197.amAddCommMonoid`, `Papers.arxiv_2102_04197.amMulZeroOneClass`,
  `Papers.arxiv_2102_04197.amMul_assoc_iff`, `Papers.arxiv_2102_04197.not_amMul_assoc`,
  `Papers.arxiv_2102_04197.amCommMonoidWithZeroOne`,
  `Papers.arxiv_2102_04197.not_exists_commMonoidWithZero_am`,
  `Papers.arxiv_2102_04197.complete_linear_order_am`: algebraic and order-topological structure
  of $\mathbf{A}_M$.
- `Papers.arxiv_2102_04197.not_leftDistrib_am`,
  `Papers.arxiv_2102_04197.not_exists_semiring_am`,
  `Papers.arxiv_2102_04197.amMul_amAdd_le`,
  `Papers.arxiv_2102_04197.amMul_amAdd_of_add_le`: refutation of the semiring claim and positive
  subdistributivity / bounded distributivity.
- `Papers.arxiv_2102_04197.not_exists_amAdd_eq_zero`,
  `Papers.arxiv_2102_04197.not_exists_addCommGroup_am`,
  `Papers.arxiv_2102_04197.amAdd_top_top`, `Papers.arxiv_2102_04197.amIterateAdd_top`,
  `Papers.arxiv_2102_04197.amAdd_top_right`, `Papers.arxiv_2102_04197.amAdd_top_one`,
  `Papers.arxiv_2102_04197.weaklyProjective_am`,
  `Papers.arxiv_2102_04197.weakProjAdd_am`, `Papers.arxiv_2102_04197.weakProjMul_am`:
  group absence, heap paradox resolution, and weak projectivity with respect to
  `Papers.arxiv_2102_04197.nonnegRealPrearithmetic`.
- `Papers.arxiv_2102_04197.amPartialSum`,
  `Papers.arxiv_2102_04197.exists_tendsto_amPartialSum`,
  `Papers.arxiv_2102_04197.projAMENNReal`,
  `Papers.arxiv_2102_04197.continuous_projAMENNReal`,
  `Papers.arxiv_2102_04197.tendsto_projAM_partialSum`,
  `Papers.arxiv_2102_04197.lem1_am`, `Papers.arxiv_2102_04197.lem1_am_Icc`: series
  convergence in $\mathbf{A}_M$, weak projection of $\mathbb{R}_+$ series, splitting lemma, and
  intended-domain witnesses.

## Source correspondence

`Template.tex` (`arXiv:2102.04197v3`):
- Section 2 (ll. 194–211): `Papers.arxiv_2102_04197.IsClassAMCarrier`,
  `Papers.arxiv_2102_04197.amAdd`, `Papers.arxiv_2102_04197.amMul`,
  `Papers.arxiv_2102_04197.prearithmeticAM`.
- Prop. (``, ll. 213–226):
  `Papers.arxiv_2102_04197.amAdd_assoc_of_isClassAMCarrier`,
  `Papers.arxiv_2102_04197.amAdd_assoc`.
- Prop. (``, ll. 233–248):
  `Papers.arxiv_2102_04197.rationalUnitIcc_isClassAMCarrier`,
  `Papers.arxiv_2102_04197.rationalUnitIcc_ne_Icc`,
  `Papers.arxiv_2102_04197.eq_Icc_of_isClassAMCarrier_of_seriesClosed`.
- Semiring/order claims (ll. 126, 166, 181, 250): `Papers.arxiv_2102_04197.amAddCommMonoid`,
  `Papers.arxiv_2102_04197.complete_linear_order_am`,
  `Papers.arxiv_2102_04197.not_leftDistrib_am`,
  `Papers.arxiv_2102_04197.not_exists_semiring_am`,
  `Papers.arxiv_2102_04197.amMul_amAdd_le`.
- Remark (l. 334): `Papers.arxiv_2102_04197.not_exists_amAdd_eq_zero`,
  `Papers.arxiv_2102_04197.not_exists_addCommGroup_am`,
  `Papers.arxiv_2102_04197.amAdd_top_top`, `Papers.arxiv_2102_04197.amIterateAdd_top`.
- Subsection 2.1 (ll. 463–478): `Papers.arxiv_2102_04197.amAdd_top_one`,
  `Papers.arxiv_2102_04197.amAdd_top_one_million`, `Papers.arxiv_2102_04197.amAdd_one_one`,
  `Papers.arxiv_2102_04197.amAdd_top_one_int32Max`.
- Subsection 2.2 (ll. 479–486): `Papers.arxiv_2102_04197.projAM`,
  `Papers.arxiv_2102_04197.weaklyProjective_am`, `Papers.arxiv_2102_04197.weakProjAdd_am`,
  `Papers.arxiv_2102_04197.weakProjMul_am`.
- Subsections 2.3–2.4 & Lemma (``, ll. 228–231, 487–508):
  `Papers.arxiv_2102_04197.amPartialSum`,
  `Papers.arxiv_2102_04197.exists_tendsto_amPartialSum`,
  `Papers.arxiv_2102_04197.projAMENNReal`,
  `Papers.arxiv_2102_04197.tendsto_projAM_partialSum`, `Papers.arxiv_2102_04197.lem1_am`,
  `Papers.arxiv_2102_04197.lem1_am_Icc`.

## Formalization notes

1. **Carrier characterization (``, ll. 233–248 of `arXiv:2102.04197v3`)**: Axioms
   (i)–(iii) alone do not force $A_M = [0, M]$; `Papers.arxiv_2102_04197.rationalUnitIcc`
   satisfies `IsClassAMCarrier 1` while excluding $\sqrt{2}/2$. The proof implicitly uses closure
   under limits of infinite $\oplus$-series, which restores $A_M = [0, M]$ in
   `Papers.arxiv_2102_04197.eq_Icc_of_isClassAMCarrier_of_seriesClosed` (l. 243 also prints
   $mx^j$ in place of $mx^{j+1}$ in the recursive bound).
2. **Semiring and multiplicative associativity statements (ll. 126, 166, 181, 250 of
   `arXiv:2102.04197v3`)**:
   - Left distributivity of `amMul` over `amAdd` does not hold for any $M \ge 1$ ($a = 1/2$,
     $b = c = M$ gives $M/2 \neq M$), so no `Semiring` structure on `Set.Icc 0 M` realizes
     `amAdd` and `amMul` (`not_leftDistrib_am`, `not_exists_semiring_am`); subdistributivity
     (`amMul_amAdd_le`) and equality when $b + c \le M$ (`amMul_amAdd_of_add_le`) hold instead.
   - Truncated multiplication `amMul` is associative if and only if $M = 1$ (`amMul_assoc_iff`).
     For $M > 1$, taking $a = b = M$ and $c = 1/M$ yields
     $(M \otimes M) \otimes (1/M) = 1 \neq M = M \otimes (M \otimes (1/M))$, ruling out a
     `CommMonoidWithZero` structure for $M > 1$ (`not_amMul_assoc`,
     `not_exists_commMonoidWithZero_am`). `MulZeroOneClass` holds for all $M \ge 1$
     (`amMulZeroOneClass`), and `CommMonoidWithZero` holds at $M = 1$ (`amCommMonoidWithZeroOne`).
3. **Minor notation notes**: l. 229 prints $\sum_{n=1}^n x_n$ for $\sum_{n=1}^k x_n$, and l. 230
   writes "imposing on $M$" where the carrier $A_M$ is intended.
-/

public section

namespace Papers.arxiv_2102_04197

open scoped NNReal ENNReal Topology

/-! ### Axiomatic Carrier Characterization and Series-Closure Refinement -/

/-- Axiomatic characterization of a Class $\mathbf{A}_M$ carrier `A : Set ℝ` from conditions
(i)–(iii): `A ⊆ [0, ∞)` has maximal element `M` and minimal element `0`, contains `1` and an
element of `(0, 1)`, and is closed under `min M (a + b)` and `min M (a * b)`. -/
@[expose] def IsClassAMCarrier (M : ℝ) (A : Set ℝ) : Prop :=
  A ⊆ Set.Ici 0 ∧ M ∈ A ∧ (∀ a ∈ A, a ≤ M) ∧ 0 ∈ A ∧ 1 ∈ A ∧
    (∃ x ∈ A, x ∈ Set.Ioo (0 : ℝ) 1) ∧
    (∀ a ∈ A, ∀ b ∈ A, min M (a + b) ∈ A) ∧
    (∀ a ∈ A, ∀ b ∈ A, min M (a * b) ∈ A)

/-- Definitional unfolding of `IsClassAMCarrier`. -/
theorem isClassAMCarrier_def (M : ℝ) (A : Set ℝ) :
    IsClassAMCarrier M A = (A ⊆ Set.Ici 0 ∧ M ∈ A ∧ (∀ a ∈ A, a ≤ M) ∧ 0 ∈ A ∧ 1 ∈ A ∧
      (∃ x ∈ A, x ∈ Set.Ioo (0 : ℝ) 1) ∧ (∀ a ∈ A, ∀ b ∈ A, min M (a + b) ∈ A) ∧
      (∀ a ∈ A, ∀ b ∈ A, min M (a * b) ∈ A)) := rfl

@[simp, grind =]
theorem isClassAMCarrier_iff (M : ℝ) (A : Set ℝ) :
    IsClassAMCarrier M A ↔ A ⊆ Set.Ici 0 ∧ M ∈ A ∧ (∀ a ∈ A, a ≤ M) ∧ 0 ∈ A ∧ 1 ∈ A ∧
      (∃ x ∈ A, x ∈ Set.Ioo (0 : ℝ) 1) ∧ (∀ a ∈ A, ∀ b ∈ A, min M (a + b) ∈ A) ∧
      (∀ a ∈ A, ∀ b ∈ A, min M (a * b) ∈ A) := Iff.rfl

/-- Every element of a Class $\mathbf{A}_M$ carrier lies in `Set.Icc (0 : ℝ) M`. -/
theorem IsClassAMCarrier.mem_Icc {M : ℝ} {A : Set ℝ} (hA : IsClassAMCarrier M A)
    {a : ℝ} (ha : a ∈ A) : a ∈ Set.Icc (0 : ℝ) M := ⟨hA.1 ha, hA.2.2.1 a ha⟩

/-- Any Class $\mathbf{A}_M$ carrier satisfies `1 ≤ M`. -/
theorem IsClassAMCarrier.one_le {M : ℝ} {A : Set ℝ} (hA : IsClassAMCarrier M A) : 1 ≤ M :=
  hA.2.2.1 1 hA.2.2.2.2.1

/-- For `1 ≤ M`, the closed interval `Set.Icc (0 : ℝ) M` satisfies `IsClassAMCarrier M`. -/
theorem Icc_isClassAMCarrier {M : ℝ} (hM : 1 ≤ M) :
    IsClassAMCarrier M (Set.Icc (0 : ℝ) M) := by
  refine ⟨Set.Icc_subset_Ici_self, ⟨by linarith, le_rfl⟩, fun _ ha ↦ ha.2,
    ⟨le_rfl, by linarith⟩, ⟨zero_le_one, hM⟩,
    ⟨1 / 2, ⟨by norm_num, by linarith⟩, by norm_num, by norm_num⟩, ?_, ?_⟩
  · exact fun a ha b hb ↦ ⟨le_min (by linarith) (add_nonneg ha.1 hb.1), min_le_left _ _⟩
  · exact fun a ha b hb ↦ ⟨le_min (by linarith) (mul_nonneg ha.1 hb.1), min_le_left _ _⟩

private lemma min_min_add_eq {M x y : ℝ} (hy : 0 ≤ y) :
    min M (min M x + y) = min M (x + y) := by
  rcases le_total M x with hMx | hxM
  · rw [min_eq_left hMx, min_eq_left (by linarith), min_eq_left (by linarith)]
  · rw [min_eq_right hxM]

/-- Associativity of truncated addition `min M (· + ·)` on any axiomatic Class $\mathbf{A}_M$
carrier `A` satisfying `IsClassAMCarrier M A`. -/
theorem amAdd_assoc_of_isClassAMCarrier {M : ℝ} {A : Set ℝ} (hA : IsClassAMCarrier M A)
    (a b c : A) :
    min M (min M ((a : ℝ) + (b : ℝ)) + (c : ℝ)) =
      min M ((a : ℝ) + min M ((b : ℝ) + (c : ℝ))) := by
  have ha0 : 0 ≤ (a : ℝ) := hA.1 a.2
  have hc0 : 0 ≤ (c : ℝ) := hA.1 c.2
  rw [min_min_add_eq hc0, add_comm (a : ℝ) (min M _), min_min_add_eq ha0]
  ring_nf

/-- The rational unit interval `[0, 1] ∩ ℚ`, a proper subset of `[0, 1]` satisfying
`IsClassAMCarrier 1`. -/
@[expose] def rationalUnitIcc : Set ℝ :=
  Set.Icc (0 : ℝ) 1 ∩ Set.range ((↑) : ℚ → ℝ)

/-- Definitional unfolding of `rationalUnitIcc`. -/
theorem rationalUnitIcc_def :
    rationalUnitIcc = Set.Icc (0 : ℝ) 1 ∩ Set.range ((↑) : ℚ → ℝ) :=
  rfl

/-- `rationalUnitIcc` satisfies all axiomatic conditions `IsClassAMCarrier 1`. -/
theorem rationalUnitIcc_isClassAMCarrier : IsClassAMCarrier 1 rationalUnitIcc := by
  refine ⟨Set.inter_subset_left.trans Set.Icc_subset_Ici_self,
    ⟨⟨zero_le_one, le_rfl⟩, 1, Rat.cast_one⟩, fun _ ha ↦ ha.1.2,
    ⟨⟨le_rfl, zero_le_one⟩, 0, Rat.cast_zero⟩,
    ⟨⟨zero_le_one, le_rfl⟩, 1, Rat.cast_one⟩,
    ⟨1 / 2, ⟨⟨by norm_num, by norm_num⟩, 1 / 2, by push_cast; rfl⟩,
      by norm_num, by norm_num⟩, ?_, ?_⟩
  · rintro _ ⟨ha, qa, rfl⟩ _ ⟨hb, qb, rfl⟩
    exact ⟨⟨le_min zero_le_one (add_nonneg ha.1 hb.1), min_le_left _ _⟩,
      min (1 : ℚ) (qa + qb), by push_cast; rfl⟩
  · rintro _ ⟨ha, qa, rfl⟩ _ ⟨hb, qb, rfl⟩
    exact ⟨⟨le_min zero_le_one (mul_nonneg ha.1 hb.1), min_le_left _ _⟩,
      min (1 : ℚ) (qa * qb), by push_cast; rfl⟩

/-- `rationalUnitIcc` is strictly smaller than `Set.Icc (0 : ℝ) 1` since `√2 / 2 ∉ ℚ`. -/
theorem rationalUnitIcc_ne_Icc : rationalUnitIcc ≠ Set.Icc (0 : ℝ) 1 := by
  intro h
  have hmem : Real.sqrt 2 / 2 ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨by positivity, ?_⟩
    have hsq : Real.sqrt 2 ≤ 2 := by
      rw [Real.sqrt_le_left (by norm_num)]
      norm_num
    linarith
  rw [← h] at hmem
  exact (irrational_sqrt_two.div_natCast (by norm_num : (2 : ℕ) ≠ 0)) hmem.2

/-- Counterexample to the bare axiomatic characterization: there exists a `Set ℝ` satisfying
`IsClassAMCarrier 1` that is not equal to `Set.Icc (0 : ℝ) 1`. -/
theorem exists_isClassAMCarrier_ne_Icc :
    ∃ A : Set ℝ, IsClassAMCarrier 1 A ∧ A ≠ Set.Icc (0 : ℝ) 1 :=
  ⟨rationalUnitIcc, rationalUnitIcc_isClassAMCarrier, rationalUnitIcc_ne_Icc⟩

/-- Negation of the bare axiomatic claim `∀ M ≥ 1, IsClassAMCarrier M A → A = Set.Icc 0 M`. -/
theorem not_forall_isClassAMCarrier_eq_Icc :
    ¬ ∀ M : ℝ, 1 ≤ M → ∀ A : Set ℝ, IsClassAMCarrier M A → A = Set.Icc (0 : ℝ) M := by
  intro hall
  exact rationalUnitIcc_ne_Icc (hall 1 le_rfl rationalUnitIcc rationalUnitIcc_isClassAMCarrier)

private lemma pow_mem_of_isClassAMCarrier {M : ℝ} {A : Set ℝ} (hA : IsClassAMCarrier M A)
    {x : ℝ} (hxA : x ∈ A) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : ∀ n : ℕ, x ^ n ∈ A
  | 0 => by simpa using hA.2.2.2.2.1
  | n + 1 => by
      have hpow_le : x ^ n * x ≤ M := by
        have h1 : x ^ n * x ≤ 1 := by
          simpa [pow_succ] using pow_le_one₀ hx0 hx1 (n := n + 1)
        exact h1.trans hA.one_le
      have hmin : min M (x ^ n * x) ∈ A :=
        hA.2.2.2.2.2.2.2 _ (pow_mem_of_isClassAMCarrier hA hxA hx0 hx1 n) _ hxA
      simpa [pow_succ, min_eq_right hpow_le] using hmin

private lemma nat_mul_mem_of_isClassAMCarrier {M : ℝ} {A : Set ℝ} (hA : IsClassAMCarrier M A)
    {y : ℝ} (hyA : y ∈ A) : ∀ m : ℕ, (m : ℝ) * y ≤ M → (m : ℝ) * y ∈ A
  | 0, _ => by simpa using hA.2.2.2.1
  | m + 1, hm => by
      have hy0 : 0 ≤ y := hA.1 hyA
      have hcast : ((m + 1 : ℕ) : ℝ) * y = (m : ℝ) * y + y := by push_cast; ring
      have hm0 : (m : ℝ) * y ≤ M := by linarith
      have hIH := nat_mul_mem_of_isClassAMCarrier hA hyA m hm0
      have hmin : min M ((m : ℝ) * y + y) ∈ A := hA.2.2.2.2.2.2.1 _ hIH _ hyA
      rw [min_eq_right (hcast ▸ hm), ← hcast] at hmin
      exact hmin

private noncomputable def amGreedyRem (x z : ℝ) : ℕ → ℝ
  | 0 => z
  | n + 1 =>
      let r := amGreedyRem x z n
      let k := Nat.ceil (r / x ^ (n + 1)) - 1
      r - (k : ℝ) * x ^ (n + 1)

private lemma amGreedyRem_bounds {x z : ℝ} (hx0 : 0 < x) (hz0 : 0 < z) :
    ∀ n : ℕ, 0 < amGreedyRem x z n ∧ amGreedyRem x z n ≤ z ∧
      (n ≠ 0 → amGreedyRem x z n ≤ x ^ n)
  | 0 => ⟨hz0, le_rfl, fun h ↦ absurd rfl h⟩
  | n + 1 => by
      obtain ⟨hr_pos, hr_le_z, _⟩ := amGreedyRem_bounds hx0 hz0 n
      set r := amGreedyRem x z n
      have hxpow : 0 < x ^ (n + 1) := pow_pos hx0 (n + 1)
      set y := r / x ^ (n + 1)
      have hceil_pos : 1 ≤ Nat.ceil y := Nat.ceil_pos.mpr (div_pos hr_pos hxpow)
      set k := Nat.ceil y - 1
      have hk_add : k + 1 = Nat.ceil y := Nat.sub_add_cancel hceil_pos
      have hk_lt : (k : ℝ) < y := Nat.lt_ceil.mp (by omega)
      have hy_le : y ≤ ((k + 1 : ℕ) : ℝ) := Nat.ceil_le.mp hk_add.symm.le
      have h1 : (k : ℝ) * x ^ (n + 1) < r := (lt_div_iff₀ hxpow).mp hk_lt
      have h2 : r ≤ ((k : ℝ) + 1) * x ^ (n + 1) :=
        (div_le_iff₀ hxpow).mp (by simpa [Nat.cast_add, Nat.cast_one] using hy_le)
      have hrem_eq : amGreedyRem x z (n + 1) = r - (k : ℝ) * x ^ (n + 1) := rfl
      have hrem_pos : 0 < amGreedyRem x z (n + 1) := by linarith
      have hrem_le_z : amGreedyRem x z (n + 1) ≤ z := by
        have hk_nonneg : 0 ≤ (k : ℝ) * x ^ (n + 1) := by positivity
        linarith
      exact ⟨hrem_pos, hrem_le_z, fun _ ↦ by linarith⟩

private lemma amGreedy_partialSum_eq (x z : ℝ) :
    ∀ k : ℕ, (∑ n ∈ Finset.range k,
        ((Nat.ceil (amGreedyRem x z n / x ^ (n + 1)) - 1 : ℕ) : ℝ) * x ^ (n + 1)) =
      z - amGreedyRem x z k
  | 0 => by simp [amGreedyRem]
  | k + 1 => by
      rw [Finset.sum_range_succ, amGreedy_partialSum_eq x z k]
      change (z - amGreedyRem x z k) +
        ((Nat.ceil (amGreedyRem x z k / x ^ (k + 1)) - 1 : ℕ) : ℝ) * x ^ (k + 1) =
        z - (amGreedyRem x z k -
          ((Nat.ceil (amGreedyRem x z k / x ^ (k + 1)) - 1 : ℕ) : ℝ) * x ^ (k + 1))
      ring

/-- Repaired carrier characterization: a Class $\mathbf{A}_M$ carrier that is also closed under
limits of finite $\oplus$-sums equals `Set.Icc (0 : ℝ) M`. -/
theorem eq_Icc_of_isClassAMCarrier_of_seriesClosed {M : ℝ} {A : Set ℝ}
    (hA : IsClassAMCarrier M A)
    (hclosed : ∀ (s : ℕ → ℝ) (l : ℝ), (∀ n, s n ∈ A) →
      Filter.Tendsto (fun k ↦ min M (∑ n ∈ Finset.range k, s n)) Filter.atTop (𝓝 l) → l ∈ A) :
    A = Set.Icc (0 : ℝ) M := by
  apply Set.Subset.antisymm (fun _ ha ↦ hA.mem_Icc ha)
  intro z hz
  rcases eq_or_lt_of_le hz.1 with rfl | hz0
  · exact hA.2.2.2.1
  obtain ⟨x, hxA, hx0, hx1⟩ := hA.2.2.2.2.2.1
  let s : ℕ → ℝ := fun n ↦
    ((Nat.ceil (amGreedyRem x z n / x ^ (n + 1)) - 1 : ℕ) : ℝ) * x ^ (n + 1)
  have hs_mem : ∀ n, s n ∈ A := by
    intro n
    have hb_succ := amGreedyRem_bounds hx0 hz0 (n + 1)
    have hb_n := amGreedyRem_bounds hx0 hz0 n
    have hs_lt : s n < amGreedyRem x z n := by
      have hpos : 0 < amGreedyRem x z (n + 1) := hb_succ.1
      have hrem : amGreedyRem x z (n + 1) = amGreedyRem x z n - s n := rfl
      linarith
    exact nat_mul_mem_of_isClassAMCarrier hA
      (pow_mem_of_isClassAMCarrier hA hxA hx0.le hx1.le (n + 1)) _
      ((hs_lt.le.trans hb_n.2.1).trans hz.2)
  have hmin_eq : ∀ k : ℕ, min M (∑ n ∈ Finset.range k, s n) = z - amGreedyRem x z k := by
    intro k
    rw [amGreedy_partialSum_eq x z k]
    have hrem_pos := (amGreedyRem_bounds hx0 hz0 k).1
    exact min_eq_right (by linarith [hz.2])
  have hrem_tendsto : Filter.Tendsto (amGreedyRem x z) Filter.atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_pow_atTop_nhds_zero_of_lt_one hx0.le hx1) ?_ ?_
    · exact Filter.Eventually.of_forall fun k ↦ (amGreedyRem_bounds hx0 hz0 k).1.le
    · filter_upwards [Filter.eventually_ge_atTop 1] with k hk
      exact (amGreedyRem_bounds hx0 hz0 k).2.2 (by omega)
  have htendsto :
      Filter.Tendsto (fun k ↦ min M (∑ n ∈ Finset.range k, s n)) Filter.atTop (𝓝 z) := by
    simp_rw [hmin_eq]; simpa using tendsto_const_nhds.sub hrem_tendsto
  exact hclosed s z hs_mem htendsto

/-! ### Concrete Operations, Coprojector, and Prearithmetic $\mathbf{A}_M$ -/

/-- Additive identity `0` in `Set.Icc (0 : ℝ) M`. -/
@[expose] def zeroAM (M : ℝ) (hM : 1 ≤ M) : Set.Icc (0 : ℝ) M := ⟨0, le_rfl, by linarith⟩

/-- Definitional unfolding of `zeroAM`. -/
theorem zeroAM_def (M : ℝ) (hM : 1 ≤ M) : zeroAM M hM = ⟨0, le_rfl, by linarith⟩ := rfl

@[simp, grind =]
theorem coe_zeroAM (M : ℝ) (hM : 1 ≤ M) : ((zeroAM M hM : Set.Icc (0 : ℝ) M) : ℝ) = 0 := rfl

/-- Multiplicative identity `1` in `Set.Icc (0 : ℝ) M`. -/
@[expose] def oneAM (M : ℝ) (hM : 1 ≤ M) : Set.Icc (0 : ℝ) M := ⟨1, zero_le_one, hM⟩

/-- Definitional unfolding of `oneAM`. -/
theorem oneAM_def (M : ℝ) (hM : 1 ≤ M) : oneAM M hM = ⟨1, zero_le_one, hM⟩ := rfl

@[simp, grind =]
theorem coe_oneAM (M : ℝ) (hM : 1 ≤ M) : ((oneAM M hM : Set.Icc (0 : ℝ) M) : ℝ) = 1 := rfl

/-- Maximal element `M` in `Set.Icc (0 : ℝ) M`. -/
@[expose] def topAM (M : ℝ) (hM : 1 ≤ M) : Set.Icc (0 : ℝ) M := ⟨M, by linarith, le_rfl⟩

/-- Definitional unfolding of `topAM`. -/
theorem topAM_def (M : ℝ) (hM : 1 ≤ M) : topAM M hM = ⟨M, by linarith, le_rfl⟩ := rfl

@[simp, grind =]
theorem coe_topAM (M : ℝ) (hM : 1 ≤ M) : ((topAM M hM : Set.Icc (0 : ℝ) M) : ℝ) = M := rfl

/-- `zeroAM M hM` is distinct from `oneAM M hM`. -/
theorem zeroAM_ne_oneAM (M : ℝ) (hM : 1 ≤ M) : zeroAM M hM ≠ oneAM M hM := by
  intro h; have hcoe := congrArg Subtype.val h; simp only [coe_zeroAM, coe_oneAM] at hcoe; linarith

/-- `oneAM M hM` is at most `topAM M hM`. -/
theorem oneAM_le_topAM (M : ℝ) (hM : 1 ≤ M) : oneAM M hM ≤ topAM M hM := hM

@[simp] theorem le_topAM (M : ℝ) (hM : 1 ≤ M) (a : Set.Icc (0 : ℝ) M) : a ≤ topAM M hM := a.2.2

@[simp] theorem zeroAM_le (M : ℝ) (hM : 1 ≤ M) (a : Set.Icc (0 : ℝ) M) : zeroAM M hM ≤ a := a.2.1

/-- Truncated addition `a ⊕ b := min M (a + b)` on `Set.Icc (0 : ℝ) M`. -/
@[expose]
noncomputable def amAdd (M : ℝ) (hM : 1 ≤ M) (a b : Set.Icc (0 : ℝ) M) : Set.Icc (0 : ℝ) M :=
  ⟨min M (a.1 + b.1), le_min (by linarith) (add_nonneg a.2.1 b.2.1), min_le_left _ _⟩

/-- Definitional unfolding of `amAdd`. -/
theorem amAdd_def (M : ℝ) (hM : 1 ≤ M) (a b : Set.Icc (0 : ℝ) M) :
    amAdd M hM a b =
      ⟨min M (a.1 + b.1), le_min (by linarith) (add_nonneg a.2.1 b.2.1), min_le_left _ _⟩ := rfl

@[simp, grind =]
theorem coe_amAdd (M : ℝ) (hM : 1 ≤ M) (a b : Set.Icc (0 : ℝ) M) :
    ((amAdd M hM a b : Set.Icc (0 : ℝ) M) : ℝ) = min M ((a : ℝ) + (b : ℝ)) := rfl

/-- Truncated multiplication `a ⊗ b := min M (a * b)` on `Set.Icc (0 : ℝ) M`. -/
@[expose]
noncomputable def amMul (M : ℝ) (hM : 1 ≤ M) (a b : Set.Icc (0 : ℝ) M) : Set.Icc (0 : ℝ) M :=
  ⟨min M (a.1 * b.1), le_min (by linarith) (mul_nonneg a.2.1 b.2.1), min_le_left _ _⟩

/-- Definitional unfolding of `amMul`. -/
theorem amMul_def (M : ℝ) (hM : 1 ≤ M) (a b : Set.Icc (0 : ℝ) M) :
    amMul M hM a b =
      ⟨min M (a.1 * b.1), le_min (by linarith) (mul_nonneg a.2.1 b.2.1), min_le_left _ _⟩ := rfl

@[simp, grind =]
theorem coe_amMul (M : ℝ) (hM : 1 ≤ M) (a b : Set.Icc (0 : ℝ) M) :
    ((amMul M hM a b : Set.Icc (0 : ℝ) M) : ℝ) = min M ((a : ℝ) * (b : ℝ)) := rfl

/-- Coprojector `h : ℝ≥0 → Set.Icc (0 : ℝ) M` sending `r` to `min M r`. -/
@[expose]
noncomputable def projAM (M : ℝ) (hM : 1 ≤ M) (r : ℝ≥0) : Set.Icc (0 : ℝ) M :=
  Set.projIcc 0 M (by linarith) (r : ℝ)

/-- Definitional unfolding of `projAM`. -/
theorem projAM_def (M : ℝ) (hM : 1 ≤ M) :
    projAM M hM = fun r : ℝ≥0 ↦ Set.projIcc 0 M (by linarith) (r : ℝ) := rfl

@[simp, grind =]
theorem coe_projAM (M : ℝ) (hM : 1 ≤ M) (r : ℝ≥0) :
    ((projAM M hM r : Set.Icc (0 : ℝ) M) : ℝ) = min M (r : ℝ) := by
  change (Set.projIcc 0 M (by linarith) (r : ℝ) : ℝ) = min M (r : ℝ)
  rw [Set.coe_projIcc]
  exact max_eq_right (le_min (by linarith) r.2)

/-- For `(r : ℝ) ≤ M`, `projAM M hM r` equals `r` embedded in `Set.Icc (0 : ℝ) M`. -/
theorem projAM_of_le (M : ℝ) (hM : 1 ≤ M) {r : ℝ≥0} (hr : (r : ℝ) ≤ M) :
    projAM M hM r = ⟨(r : ℝ), r.2, hr⟩ := Subtype.ext (by simp [min_eq_right hr])

/-- For `M ≤ (r : ℝ)`, `projAM M hM r` saturates at `topAM M hM`. -/
theorem projAM_of_ge (M : ℝ) (hM : 1 ≤ M) {r : ℝ≥0} (hr : M ≤ (r : ℝ)) :
    projAM M hM r = topAM M hM := Subtype.ext (by simp [min_eq_left hr])

@[simp]
theorem projAM_zero (M : ℝ) (hM : 1 ≤ M) : projAM M hM 0 = zeroAM M hM :=
  Subtype.ext (by simp [show (0 : ℝ) ≤ M by linarith])

@[simp]
theorem projAM_one (M : ℝ) (hM : 1 ≤ M) : projAM M hM 1 = oneAM M hM :=
  Subtype.ext (by simp [hM])

/-- The coprojector `projAM M hM : ℝ≥0 → Set.Icc (0 : ℝ) M` is continuous. -/
@[continuity, fun_prop]
theorem continuous_projAM (M : ℝ) (hM : 1 ≤ M) : Continuous (projAM M hM) := by
  rw [projAM_def]; exact continuous_projIcc.comp NNReal.continuous_coe

/-- The concrete non-Diophantine prearithmetic $\mathbf{A}_M = ([0, M], \oplus, \otimes, \le)$. -/
@[expose]
noncomputable def prearithmeticAM (M : ℝ) (hM : 1 ≤ M) : Prearithmetic (Set.Icc (0 : ℝ) M) where
  add := amAdd M hM
  mul := amMul M hM
  order := inferInstance

/-- Definitional unfolding of `prearithmeticAM`. -/
theorem prearithmeticAM_def (M : ℝ) (hM : 1 ≤ M) :
    prearithmeticAM M hM = ⟨amAdd M hM, amMul M hM, inferInstance⟩ := rfl

@[simp, grind =]
theorem prearithmeticAM_add (M : ℝ) (hM : 1 ≤ M) :
    (prearithmeticAM M hM).add = amAdd M hM := rfl

@[simp, grind =]
theorem prearithmeticAM_mul (M : ℝ) (hM : 1 ≤ M) :
    (prearithmeticAM M hM).mul = amMul M hM := rfl

@[simp, grind =]
theorem prearithmeticAM_order (M : ℝ) (hM : 1 ≤ M) :
    (prearithmeticAM M hM).order = (inferInstance : PartialOrder (Set.Icc (0 : ℝ) M)) := rfl

/-! ### Algebraic and Order Structure -/

private lemma min_add_min_eq {M x y : ℝ} (hM : 0 ≤ M) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    min M (min M x + min M y) = min M (x + y) := by
  rw [min_min_add_eq (le_min hM hy), add_comm, min_min_add_eq hx, add_comm]

/-- Associativity of `amAdd` on `Set.Icc (0 : ℝ) M`. -/
theorem amAdd_assoc {M : ℝ} (hM : 1 ≤ M) (a b c : Set.Icc (0 : ℝ) M) :
    amAdd M hM (amAdd M hM a b) c = amAdd M hM a (amAdd M hM b c) :=
  Subtype.ext (amAdd_assoc_of_isClassAMCarrier (Icc_isClassAMCarrier hM) a b c)

/-- Commutativity of `amAdd` on `Set.Icc (0 : ℝ) M`. -/
theorem amAdd_comm {M : ℝ} (hM : 1 ≤ M) (a b : Set.Icc (0 : ℝ) M) :
    amAdd M hM a b = amAdd M hM b a := Subtype.ext (by simp [add_comm])

@[simp]
theorem amAdd_zero {M : ℝ} (hM : 1 ≤ M) (a : Set.Icc (0 : ℝ) M) :
    amAdd M hM a (zeroAM M hM) = a := Subtype.ext (by simp [min_eq_right a.2.2])

@[simp]
theorem zero_amAdd {M : ℝ} (hM : 1 ≤ M) (a : Set.Icc (0 : ℝ) M) :
    amAdd M hM (zeroAM M hM) a = a := by rw [amAdd_comm, amAdd_zero]

/-- Monotonicity of `amAdd` in both arguments. -/
theorem amAdd_le_amAdd {M : ℝ} (hM : 1 ≤ M) {a₁ a₂ b₁ b₂ : Set.Icc (0 : ℝ) M}
    (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) : amAdd M hM a₁ b₁ ≤ amAdd M hM a₂ b₂ := by
  change min M ((a₁ : ℝ) + b₁) ≤ min M ((a₂ : ℝ) + b₂)
  exact min_le_min le_rfl (add_le_add ha hb)

/-- Commutativity of `amMul` on `Set.Icc (0 : ℝ) M`. -/
theorem amMul_comm {M : ℝ} (hM : 1 ≤ M) (a b : Set.Icc (0 : ℝ) M) :
    amMul M hM a b = amMul M hM b a := Subtype.ext (by simp [mul_comm])

@[simp]
theorem amMul_one {M : ℝ} (hM : 1 ≤ M) (a : Set.Icc (0 : ℝ) M) :
    amMul M hM a (oneAM M hM) = a := Subtype.ext (by simp [min_eq_right a.2.2])

@[simp]
theorem one_amMul {M : ℝ} (hM : 1 ≤ M) (a : Set.Icc (0 : ℝ) M) :
    amMul M hM (oneAM M hM) a = a := by rw [amMul_comm, amMul_one]

@[simp]
theorem amMul_zero {M : ℝ} (hM : 1 ≤ M) (a : Set.Icc (0 : ℝ) M) :
    amMul M hM a (zeroAM M hM) = zeroAM M hM :=
  Subtype.ext (by simp [show (0 : ℝ) ≤ M by linarith])

@[simp]
theorem zero_amMul {M : ℝ} (hM : 1 ≤ M) (a : Set.Icc (0 : ℝ) M) :
    amMul M hM (zeroAM M hM) a = zeroAM M hM := by rw [amMul_comm, amMul_zero]

/-- Monotonicity of `amMul` in both arguments. -/
theorem amMul_le_amMul {M : ℝ} (hM : 1 ≤ M) {a₁ a₂ b₁ b₂ : Set.Icc (0 : ℝ) M}
    (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) : amMul M hM a₁ b₁ ≤ amMul M hM a₂ b₂ := by
  change min M ((a₁ : ℝ) * b₁) ≤ min M ((a₂ : ℝ) * b₂)
  exact min_le_min le_rfl (mul_le_mul ha hb b₁.2.1 a₂.2.1)

/-- `n`-fold `⊕`-sum `n ⊙ a := min M (n * a)` on `Set.Icc (0 : ℝ) M`. -/
@[expose]
noncomputable def amNsmul (M : ℝ) (hM : 1 ≤ M) (n : ℕ)
    (a : Set.Icc (0 : ℝ) M) : Set.Icc (0 : ℝ) M :=
  ⟨min M (n * (a : ℝ)), le_min (by linarith) (mul_nonneg (Nat.cast_nonneg n) a.2.1),
    min_le_left _ _⟩

/-- Definitional unfolding of `amNsmul`. -/
theorem amNsmul_def (M : ℝ) (hM : 1 ≤ M) (n : ℕ) (a : Set.Icc (0 : ℝ) M) :
    amNsmul M hM n a =
      ⟨min M (n * (a : ℝ)), le_min (by linarith) (mul_nonneg (Nat.cast_nonneg n) a.2.1),
        min_le_left _ _⟩ := rfl

@[simp, grind =]
theorem coe_amNsmul (M : ℝ) (hM : 1 ≤ M) (n : ℕ) (a : Set.Icc (0 : ℝ) M) :
    ((amNsmul M hM n a : Set.Icc (0 : ℝ) M) : ℝ) = min M (n * (a : ℝ)) := rfl

@[simp]
theorem amNsmul_zero (M : ℝ) (hM : 1 ≤ M) (a : Set.Icc (0 : ℝ) M) :
    amNsmul M hM 0 a = zeroAM M hM :=
  Subtype.ext (by simp [show (0 : ℝ) ≤ M by linarith])

/-- Successor recurrence for `amNsmul`. -/
theorem amNsmul_succ (M : ℝ) (hM : 1 ≤ M) (n : ℕ) (a : Set.Icc (0 : ℝ) M) :
    amNsmul M hM (n + 1) a = amAdd M hM (amNsmul M hM n a) a := by
  apply Subtype.ext
  simp only [coe_amNsmul, coe_amAdd, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
  rw [min_min_add_eq a.2.1]

/-- Explicit `AddCommMonoid` structure on `Set.Icc (0 : ℝ) M` under `amAdd` and `zeroAM`. -/
@[expose, instance_reducible]
noncomputable def amAddCommMonoid (M : ℝ) (hM : 1 ≤ M) : AddCommMonoid (Set.Icc (0 : ℝ) M) where
  add := amAdd M hM
  add_assoc := amAdd_assoc hM
  zero := zeroAM M hM
  zero_add := zero_amAdd hM
  add_zero := amAdd_zero hM
  add_comm := amAdd_comm hM
  nsmul := amNsmul M hM
  nsmul_zero := amNsmul_zero M hM
  nsmul_succ := amNsmul_succ M hM

@[simp]
theorem amAddCommMonoid_add (M : ℝ) (hM : 1 ≤ M) : (amAddCommMonoid M hM).add = amAdd M hM := rfl

@[simp]
theorem amAddCommMonoid_zero (M : ℝ) (hM : 1 ≤ M) :
    (amAddCommMonoid M hM).zero = zeroAM M hM := rfl

/-- Explicit `MulZeroOneClass` structure on `Set.Icc (0 : ℝ) M` under `amMul`, `oneAM`, and
`zeroAM` (the exact multiplicative structure valid for all `M ≥ 1`). -/
@[expose, instance_reducible]
noncomputable def amMulZeroOneClass (M : ℝ) (hM : 1 ≤ M) :
    MulZeroOneClass (Set.Icc (0 : ℝ) M) where
  mul := amMul M hM
  one := oneAM M hM
  zero := zeroAM M hM
  one_mul := one_amMul hM
  mul_one := amMul_one hM
  zero_mul := zero_amMul hM
  mul_zero := amMul_zero hM

@[simp]
theorem amMulZeroOneClass_mul (M : ℝ) (hM : 1 ≤ M) :
    (amMulZeroOneClass M hM).mul = amMul M hM := rfl

/-- Associativity of `amMul` holds when `M = 1`. -/
theorem amMul_assoc_of_eq_one (a b c : Set.Icc (0 : ℝ) 1) :
    amMul 1 le_rfl (amMul 1 le_rfl a b) c = amMul 1 le_rfl a (amMul 1 le_rfl b c) := by
  apply Subtype.ext
  have hab : (a : ℝ) * b ≤ 1 := (mul_le_of_le_one_left b.2.1 a.2.2).trans b.2.2
  have hbc : (b : ℝ) * c ≤ 1 := (mul_le_of_le_one_left c.2.1 b.2.2).trans c.2.2
  simp [min_eq_right hab, min_eq_right hbc, mul_assoc]

/-- Associativity of `amMul` holds whenever `1 ≤ a` and `1 ≤ c`. -/
theorem amMul_assoc_of_one_le {M : ℝ} (hM : 1 ≤ M) {a b c : Set.Icc (0 : ℝ) M}
    (ha : 1 ≤ (a : ℝ)) (hc : 1 ≤ (c : ℝ)) :
    amMul M hM (amMul M hM a b) c = amMul M hM a (amMul M hM b c) := by
  apply Subtype.ext
  simp only [coe_amMul]
  rw [min_mul_of_nonneg _ _ c.2.1, mul_min_of_nonneg _ _ a.2.1]
  rw [← min_assoc, min_eq_left (le_mul_of_one_le_right (by linarith) hc)]
  rw [← min_assoc, min_eq_left (le_mul_of_one_le_left (by linarith) ha), mul_assoc]

/-- Associativity of `amMul` holds whenever neither intermediate product saturates `M`. -/
theorem amMul_assoc_of_mul_le {M : ℝ} (hM : 1 ≤ M) {a b c : Set.Icc (0 : ℝ) M}
    (hab : (a : ℝ) * b ≤ M) (hbc : (b : ℝ) * c ≤ M) :
    amMul M hM (amMul M hM a b) c = amMul M hM a (amMul M hM b c) := by
  apply Subtype.ext
  simp [min_eq_right hab, min_eq_right hbc, mul_assoc]

/-- For every `M > 1`, `amMul M hM` is NOT associative: `(M ⊗ M) ⊗ (1 / M) = 1 ≠ M`. -/
theorem not_amMul_assoc {M : ℝ} (hM : 1 ≤ M) (hgt : 1 < M) :
    ¬ ∀ a b c : Set.Icc (0 : ℝ) M,
      amMul M hM (amMul M hM a b) c = amMul M hM a (amMul M hM b c) := by
  intro hassoc
  have hM0 : 0 < M := by linarith
  have hc_le : 1 / M ≤ M := ((div_le_one hM0).mpr hM).trans hM
  let a : Set.Icc (0 : ℝ) M := topAM M hM
  let c : Set.Icc (0 : ℝ) M := ⟨1 / M, by positivity, hc_le⟩
  have hEq := congrArg Subtype.val (hassoc a a c)
  have haa : M ≤ M * M := le_mul_of_one_le_right hM0.le hM
  have hac : M * (1 / M) = 1 := mul_one_div_cancel hM0.ne'
  simp only [a, c, coe_amMul, coe_topAM, min_eq_left haa, hac, min_eq_right hM, mul_one,
    min_self] at hEq
  linarith

/-- `amMul M hM` is associative on `Set.Icc (0 : ℝ) M` if and only if `M = 1`. -/
theorem amMul_assoc_iff {M : ℝ} (hM : 1 ≤ M) :
    (∀ a b c : Set.Icc (0 : ℝ) M,
      amMul M hM (amMul M hM a b) c = amMul M hM a (amMul M hM b c)) ↔ M = 1 := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · by_contra hne
    exact not_amMul_assoc hM (lt_of_le_of_ne hM (Ne.symm hne)) h
  · rintro rfl a b c
    exact amMul_assoc_of_eq_one a b c

/-- At `M = 1`, `Set.Icc (0 : ℝ) 1` forms a `CommMonoidWithZero` under `amMul`. -/
@[expose, instance_reducible]
noncomputable def amCommMonoidWithZeroOne : CommMonoidWithZero (Set.Icc (0 : ℝ) 1) where
  mul := amMul 1 le_rfl; one := oneAM 1 le_rfl; zero := zeroAM 1 le_rfl
  mul_assoc := amMul_assoc_of_eq_one; one_mul := one_amMul le_rfl; mul_one := amMul_one le_rfl
  zero_mul := zero_amMul le_rfl; mul_zero := amMul_zero le_rfl; mul_comm := amMul_comm le_rfl

@[simp]
theorem amCommMonoidWithZeroOne_mul : amCommMonoidWithZeroOne.mul = amMul 1 le_rfl := rfl

/-- For `1 < M`, no `CommMonoidWithZero` on `Set.Icc (0 : ℝ) M` can have multiplication
`amMul M hM`. -/
theorem not_exists_commMonoidWithZero_am {M : ℝ} (hM : 1 ≤ M) (hgt : 1 < M) :
    ¬ ∃ C : CommMonoidWithZero (Set.Icc (0 : ℝ) M), C.mul = amMul M hM := by
  rintro ⟨C, hmul⟩; apply not_amMul_assoc hM hgt; intro a b c; rw [← hmul]; exact C.mul_assoc a b c

/-- Witness that `iccCompleteLinearOrder` provides a `CompleteLinearOrder` on `Set.Icc (0 : ℝ) M`
whose partial order coincides with `(prearithmeticAM M hM).order` and carries `OrderTopology`. -/
theorem complete_linear_order_am (M : ℝ) (hM : 1 ≤ M) :
    (iccCompleteLinearOrder (by linarith : (0 : ℝ) ≤ M)).toPartialOrder =
        (prearithmeticAM M hM).order ∧
      @OrderTopology (Set.Icc (0 : ℝ) M) inferInstance
        (iccCompleteLinearOrder (by linarith : (0 : ℝ) ≤ M)).toPreorder := by
  have hlin : (iccCompleteLinearOrder (by linarith : (0 : ℝ) ≤ M)).toLinearOrder =
      Subtype.instLinearOrder _ := iccCompleteLinearOrder_toLinearOrder (by linarith : (0 : ℝ) ≤ M)
  refine ⟨?_, ?_⟩
  · rw [prearithmeticAM_order]; exact congrArg (fun L : LinearOrder _ ↦ L.toPartialOrder) hlin
  · have hpre : (iccCompleteLinearOrder (by linarith : (0 : ℝ) ≤ M)).toPreorder =
        (Subtype.instLinearOrder _).toPreorder :=
      congrArg (fun L : LinearOrder _ ↦ L.toPreorder) hlin
    rw [hpre]; exact inferInstance

/-! ### Failure of Distributivity and Semiring Structure -/

/-- Left distributivity of `amMul` over `amAdd` fails for every `M ≥ 1` at `a = 1 / 2` and
`b = c = M`. -/
theorem not_leftDistrib_am {M : ℝ} (hM : 1 ≤ M) :
    ¬ ∀ a b c : Set.Icc (0 : ℝ) M,
      amMul M hM a (amAdd M hM b c) = amAdd M hM (amMul M hM a b) (amMul M hM a c) := by
  intro hdist
  let a : Set.Icc (0 : ℝ) M := ⟨1 / 2, by norm_num, by linarith⟩
  let b : Set.Icc (0 : ℝ) M := topAM M hM
  have hEq := congrArg Subtype.val (hdist a b b)
  have hhalf : (1 / 2 : ℝ) * M ≤ M := by linarith
  have hM2 : M ≤ M + M := by linarith
  simp only [a, b, coe_amMul, coe_amAdd, coe_topAM, min_eq_left hM2, min_eq_right hhalf] at hEq
  have hsum : (1 / 2 : ℝ) * M + (1 / 2 : ℝ) * M = M := by ring
  rw [hsum, min_self] at hEq
  linarith

/-- For every `M ≥ 1`, no `Semiring` structure on `Set.Icc (0 : ℝ) M` realizes `amAdd M hM` and
`amMul M hM`. -/
theorem not_exists_semiring_am {M : ℝ} (hM : 1 ≤ M) :
    ¬ ∃ S : Semiring (Set.Icc (0 : ℝ) M), S.add = amAdd M hM ∧ S.mul = amMul M hM := by
  rintro ⟨S, hadd, hmul⟩
  apply not_leftDistrib_am hM
  intro a b c
  rw [← hadd, ← hmul]
  exact S.left_distrib a b c

/-- Real value of `(a ⊗ b) ⊕ (a ⊗ c)` equals `min M (a * (b + c))`. -/
theorem coe_amAdd_amMul {M : ℝ} (hM : 1 ≤ M) (a b c : Set.Icc (0 : ℝ) M) :
    ((amAdd M hM (amMul M hM a b) (amMul M hM a c) : Set.Icc (0 : ℝ) M) : ℝ) =
      min M ((a : ℝ) * ((b : ℝ) + (c : ℝ))) := by
  simp only [coe_amAdd, coe_amMul]
  rw [min_add_min_eq (by linarith) (mul_nonneg a.2.1 b.2.1) (mul_nonneg a.2.1 c.2.1), mul_add]

/-- Positive repaired distributivity: `amMul` unconditionally subdistributes over `amAdd`. -/
theorem amMul_amAdd_le {M : ℝ} (hM : 1 ≤ M) (a b c : Set.Icc (0 : ℝ) M) :
    amMul M hM a (amAdd M hM b c) ≤ amAdd M hM (amMul M hM a b) (amMul M hM a c) := by
  change ((amMul M hM a (amAdd M hM b c) : Set.Icc (0 : ℝ) M) : ℝ) ≤
    ((amAdd M hM (amMul M hM a b) (amMul M hM a c) : Set.Icc (0 : ℝ) M) : ℝ)
  rw [coe_amAdd_amMul, coe_amMul, coe_amAdd]
  exact min_le_min le_rfl (mul_le_mul_of_nonneg_left (min_le_right _ _) a.2.1)

/-- Positive repaired distributivity: equality holds whenever `(b : ℝ) + (c : ℝ) ≤ M`. -/
theorem amMul_amAdd_of_add_le {M : ℝ} (hM : 1 ≤ M) {a b c : Set.Icc (0 : ℝ) M}
    (hbc : (b : ℝ) + (c : ℝ) ≤ M) :
    amMul M hM a (amAdd M hM b c) = amAdd M hM (amMul M hM a b) (amMul M hM a c) :=
  Subtype.ext (by rw [coe_amAdd_amMul, coe_amMul, coe_amAdd, min_eq_right hbc])

/-! ### Absence of Additive Inverses, Heap Paradox, and Weak Projectivity -/

/-- No nonzero element of `Set.Icc (0 : ℝ) M` has an additive inverse under `amAdd M hM`. -/
theorem not_exists_amAdd_eq_zero {M : ℝ} (hM : 1 ≤ M) {a : Set.Icc (0 : ℝ) M}
    (ha : a ≠ zeroAM M hM) : ¬ ∃ b : Set.Icc (0 : ℝ) M, amAdd M hM a b = zeroAM M hM := by
  rintro ⟨b, hab⟩
  have ha_pos : 0 < (a : ℝ) := lt_of_le_of_ne a.2.1 (fun h ↦ ha (Subtype.ext h.symm))
  have hval := congrArg Subtype.val hab
  simp only [coe_amAdd, coe_zeroAM] at hval
  linarith [lt_min (by linarith : 0 < M) (by linarith [b.2.1] : 0 < (a : ℝ) + (b : ℝ))]

/-- No `AddCommGroup` structure on `Set.Icc (0 : ℝ) M` realizes `amAdd M hM`. -/
theorem not_exists_addCommGroup_am {M : ℝ} (hM : 1 ≤ M) :
    ¬ ∃ G : AddCommGroup (Set.Icc (0 : ℝ) M), G.add = amAdd M hM := by
  rintro ⟨G, hadd⟩
  have hzero : G.zero = zeroAM M hM := by
    calc G.zero = amAdd M hM G.zero (zeroAM M hM) := (amAdd_zero hM G.zero).symm
      _ = G.add G.zero (zeroAM M hM) := by rw [hadd]
      _ = zeroAM M hM := G.zero_add (zeroAM M hM)
  refine not_exists_amAdd_eq_zero hM (zeroAM_ne_oneAM M hM).symm ⟨G.neg (oneAM M hM), ?_⟩
  have h0 : G.add (oneAM M hM) (G.neg (oneAM M hM)) = G.zero :=
    (G.add_comm (oneAM M hM) (G.neg (oneAM M hM))).trans (G.neg_add_cancel (oneAM M hM))
  rwa [← hadd, ← hzero]

/-- Idempotence of the maximal element `topAM M hM` under `amAdd M hM`. -/
theorem amAdd_top_top (M : ℝ) (hM : 1 ≤ M) :
    amAdd M hM (topAM M hM) (topAM M hM) = topAM M hM :=
  Subtype.ext (by simp [show M ≤ M + M by linarith])

@[simp]
theorem amAdd_top_right {M : ℝ} (hM : 1 ≤ M) (a : Set.Icc (0 : ℝ) M) :
    amAdd M hM (topAM M hM) a = topAM M hM :=
  Subtype.ext (by simp [le_add_of_nonneg_right a.2.1])

@[simp]
theorem amAdd_top_left {M : ℝ} (hM : 1 ≤ M) (a : Set.Icc (0 : ℝ) M) :
    amAdd M hM a (topAM M hM) = topAM M hM := by rw [amAdd_comm, amAdd_top_right]

/-- Heap paradox: adding `oneAM M hM` to `topAM M hM` yields `topAM M hM`. -/
theorem amAdd_top_one {M : ℝ} (hM : 1 ≤ M) :
    amAdd M hM (topAM M hM) (oneAM M hM) = topAM M hM :=
  amAdd_top_right hM (oneAM M hM)

/-- For every `n ≥ 1`, the `n`-fold `amAdd`-multiple of `topAM M hM` equals `topAM M hM`. -/
theorem amIterateAdd_top (M : ℝ) (hM : 1 ≤ M) {n : ℕ} (hn : 1 ≤ n) :
    (amAddCommMonoid M hM).nsmul n (topAM M hM) = topAM M hM := by
  apply Subtype.ext
  have hcoe : (((amAddCommMonoid M hM).nsmul n (topAM M hM) : Set.Icc (0 : ℝ) M) : ℝ) =
      min M ((n : ℝ) * M) := coe_amNsmul M hM n (topAM M hM)
  rw [hcoe, coe_topAM]
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  exact min_eq_left (le_mul_of_one_le_left (by linarith) hn1)

/-- Concrete heap paradox witness: for `M = 10^6`, `10^6 ⊕ 1 = 10^6`. -/
theorem amAdd_top_one_million :
    amAdd (1000000 : ℝ) (by norm_num) (topAM 1000000 (by norm_num))
      (oneAM 1000000 (by norm_num)) = topAM 1000000 (by norm_num) :=
  amAdd_top_one (by norm_num)

/-- Concrete raindrop / lion-and-rabbit witness: for `M = 1`, `1 ⊕ 1 = 1`. -/
theorem amAdd_one_one :
    amAdd (1 : ℝ) le_rfl (oneAM 1 le_rfl) (oneAM 1 le_rfl) = oneAM 1 le_rfl := by
  have htop : topAM 1 le_rfl = oneAM 1 le_rfl := Subtype.ext rfl
  rw [← htop]; exact amAdd_top_one le_rfl

/-- Concrete machine-infinity witness: for `M = 2^31 - 1`, `M ⊕ 1 = M`. -/
theorem amAdd_top_one_int32Max :
    amAdd ((2 ^ 31 - 1 : ℕ) : ℝ) (by norm_num) (topAM _ (by norm_num)) (oneAM _ (by norm_num)) =
      topAM ((2 ^ 31 - 1 : ℕ) : ℝ) (by norm_num) :=
  amAdd_top_one (by norm_num)

/-- `prearithmeticAM M hM` is weakly projective with respect to `nonnegRealPrearithmetic` along the
subtype inclusion and `projAM M hM`. -/
theorem weaklyProjective_am (M : ℝ) (hM : 1 ≤ M) :
    WeaklyProjective (prearithmeticAM M hM) nonnegRealPrearithmetic
      (fun a ↦ NNReal.mk a.1 (Set.mem_Icc.mp a.2).1) (projAM M hM) := by
  rw [weaklyProjective_iff]
  intro a b
  simp only [prearithmeticAM_add, prearithmeticAM_mul, nonnegRealPrearithmetic_add,
    nonnegRealPrearithmetic_mul]
  constructor <;> apply Subtype.ext <;> simp [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_mk]

/-- Weak projection of nonnegative addition along `projAM M hM`. -/
theorem weakProjAdd_am (M : ℝ) (hM : 1 ≤ M) (a b : ℝ≥0) :
    weakProjAdd nonnegRealPrearithmetic (projAM M hM) a b = projAM M hM (a + b) := by
  rw [weakProjAdd_apply, nonnegRealPrearithmetic_add]

/-- Weak projection of nonnegative multiplication along `projAM M hM`. -/
theorem weakProjMul_am (M : ℝ) (hM : 1 ≤ M) (a b : ℝ≥0) :
    weakProjMul nonnegRealPrearithmetic (projAM M hM) a b = projAM M hM (a * b) := by
  rw [weakProjMul_apply, nonnegRealPrearithmetic_mul]

/-! ### Series in $\mathbf{A}_M$, Weak Projection of $\mathbb{R}_+$ Series, and Splitting -/

/-- `k`-th partial $\oplus$-sum of a sequence `a : ℕ → Set.Icc (0 : ℝ) M`. -/
@[expose]
noncomputable def amPartialSum (M : ℝ) (hM : 1 ≤ M) (a : ℕ → Set.Icc (0 : ℝ) M) :
    ℕ → Set.Icc (0 : ℝ) M
  | 0 => zeroAM M hM
  | k + 1 => amAdd M hM (amPartialSum M hM a k) (a k)

@[simp]
theorem amPartialSum_zero (M : ℝ) (hM : 1 ≤ M) (a : ℕ → Set.Icc (0 : ℝ) M) :
    amPartialSum M hM a 0 = zeroAM M hM := rfl

@[simp]
theorem amPartialSum_succ (M : ℝ) (hM : 1 ≤ M) (a : ℕ → Set.Icc (0 : ℝ) M) (k : ℕ) :
    amPartialSum M hM a (k + 1) = amAdd M hM (amPartialSum M hM a k) (a k) := rfl

/-- Real value of `amPartialSum M hM a k` equals `min M (∑ n ∈ Finset.range k, (a n : ℝ))`. -/
theorem coe_amPartialSum (M : ℝ) (hM : 1 ≤ M) (a : ℕ → Set.Icc (0 : ℝ) M) (k : ℕ) :
    ((amPartialSum M hM a k : Set.Icc (0 : ℝ) M) : ℝ) =
      min M (∑ n ∈ Finset.range k, (a n : ℝ)) := by
  induction k with
  | zero => simp [show (0 : ℝ) ≤ M by linarith]
  | succ k ih =>
      rw [amPartialSum_succ, coe_amAdd, ih, min_min_add_eq (a k).2.1, Finset.sum_range_succ]

/-- `amPartialSum M hM a k` coincides with the `projAM`-projection of the `ℝ≥0` partial sum. -/
theorem amPartialSum_eq_projAM (M : ℝ) (hM : 1 ≤ M) (a : ℕ → Set.Icc (0 : ℝ) M) (k : ℕ) :
    amPartialSum M hM a k =
      projAM M hM (∑ n ∈ Finset.range k, NNReal.mk (a n).1 (Set.mem_Icc.mp (a n).2).1) := by
  apply Subtype.ext; rw [coe_amPartialSum, coe_projAM, NNReal.coe_sum]; rfl

/-- The partial sums `amPartialSum M hM a` form a monotone sequence. -/
theorem monotone_amPartialSum (M : ℝ) (hM : 1 ≤ M) (a : ℕ → Set.Icc (0 : ℝ) M) :
    Monotone (amPartialSum M hM a) := by
  refine monotone_nat_of_le_succ fun k ↦ ?_
  change ((amPartialSum M hM a k : Set.Icc (0 : ℝ) M) : ℝ) ≤
    ((amPartialSum M hM a (k + 1) : Set.Icc (0 : ℝ) M) : ℝ)
  simp only [coe_amPartialSum, Finset.sum_range_succ]
  exact min_le_min le_rfl (le_add_of_nonneg_right (a k).2.1)

/-- For `k ≥ 1`, the `k`-th partial $\oplus$-sum of constant `topAM M hM` equals `topAM M hM`. -/
theorem amPartialSum_const_top (M : ℝ) (hM : 1 ≤ M) {k : ℕ} (hk : 1 ≤ k) :
    amPartialSum M hM (fun _ ↦ topAM M hM) k = topAM M hM := by
  cases k with
  | zero => omega
  | succ m => rw [amPartialSum_succ, amAdd_top_left]

/-- Extension of `projAM M hM : ℝ≥0 → Set.Icc (0 : ℝ) M` to `ℝ≥0∞`, sending `⊤` to `topAM M hM`. -/
@[expose]
noncomputable def projAMENNReal (M : ℝ) (hM : 1 ≤ M) (x : ℝ≥0∞) : Set.Icc (0 : ℝ) M :=
  ENNReal.recTopCoe (topAM M hM) (projAM M hM) x

/-- Definitional unfolding of `projAMENNReal`. -/
theorem projAMENNReal_def (M : ℝ) (hM : 1 ≤ M) :
    projAMENNReal M hM = ENNReal.recTopCoe (topAM M hM) (projAM M hM) := rfl

@[simp, grind =]
theorem projAMENNReal_top (M : ℝ) (hM : 1 ≤ M) : projAMENNReal M hM ⊤ = topAM M hM := rfl

@[simp, grind =]
theorem projAMENNReal_coe (M : ℝ) (hM : 1 ≤ M) (r : ℝ≥0) :
    projAMENNReal M hM (r : ℝ≥0∞) = projAM M hM r := rfl

/-- Real value of `projAMENNReal M hM (r : ℝ≥0∞)` equals `min M (r : ℝ)`. -/
theorem coe_projAMENNReal_coe (M : ℝ) (hM : 1 ≤ M) (r : ℝ≥0) :
    ((projAMENNReal M hM (r : ℝ≥0∞) : Set.Icc (0 : ℝ) M) : ℝ) = min M (r : ℝ) := by simp

/-- `projAMENNReal M hM : ℝ≥0∞ → Set.Icc (0 : ℝ) M` is continuous on all of `ℝ≥0∞`. -/
@[continuity, fun_prop]
theorem continuous_projAMENNReal (M : ℝ) (hM : 1 ≤ M) : Continuous (projAMENNReal M hM) := by
  rw [continuous_iff_continuousAt]
  intro x
  cases x using ENNReal.recTopCoe with
  | top =>
      change Filter.Tendsto (projAMENNReal M hM) (𝓝 ⊤) (𝓝 (projAMENNReal M hM ⊤))
      rw [projAMENNReal_top]
      let Mnn : ℝ≥0 := NNReal.mk M (by linarith)
      have hevent : projAMENNReal M hM =ᶠ[𝓝 (⊤ : ℝ≥0∞)] fun _ ↦ topAM M hM := by
        have hmem : Set.Ioi (Mnn : ℝ≥0∞) ∈ 𝓝 (⊤ : ℝ≥0∞) :=
          isOpen_Ioi.mem_nhds ENNReal.coe_lt_top
        filter_upwards [hmem] with y hy
        cases y using ENNReal.recTopCoe with
        | top => rfl
        | coe r =>
            rw [projAMENNReal_coe]
            exact projAM_of_ge M hM (le_of_lt (NNReal.coe_lt_coe.mpr (ENNReal.coe_lt_coe.mp hy)))
      exact tendsto_const_nhds.congr' hevent.symm
  | coe r =>
      rw [ContinuousAt, ENNReal.tendsto_nhds_coe_iff]
      exact (continuous_projAM M hM).continuousAt

/-- `projAMENNReal M hM` is additive from `(ℝ≥0∞, +)` to `(Set.Icc (0 : ℝ) M, amAdd M hM)`. -/
theorem projAMENNReal_add (M : ℝ) (hM : 1 ≤ M) (x y : ℝ≥0∞) :
    projAMENNReal M hM (x + y) = amAdd M hM (projAMENNReal M hM x) (projAMENNReal M hM y) := by
  cases x using ENNReal.recTopCoe with
  | top => simp
  | coe r =>
      cases y using ENNReal.recTopCoe with
      | top => simp
      | coe s =>
          rw [← ENNReal.coe_add, projAMENNReal_coe, projAMENNReal_coe, projAMENNReal_coe]
          apply Subtype.ext
          simp only [coe_projAM, coe_amAdd, NNReal.coe_add]
          exact (min_add_min_eq (by linarith) r.2 s.2).symm

/-- The weak projection of the partial sums of any `a : ℕ → ℝ≥0` converges in `Set.Icc (0 : ℝ) M`
to `projAMENNReal M hM (∑' n, (a n : ℝ≥0∞))`. -/
theorem tendsto_projAM_partialSum (M : ℝ) (hM : 1 ≤ M) (a : ℕ → ℝ≥0) :
    Filter.Tendsto (fun k ↦ projAM M hM (∑ n ∈ Finset.range k, a n)) Filter.atTop
      (𝓝 (projAMENNReal M hM (∑' n, (a n : ℝ≥0∞)))) := by
  have ht := ENNReal.tendsto_nat_tsum (fun n ↦ (a n : ℝ≥0∞))
  refine ((continuous_projAMENNReal M hM).continuousAt.tendsto.comp ht).congr fun k ↦ ?_
  dsimp [Function.comp_def]
  rw [← ENNReal.ofNNReal_finsetSum, projAMENNReal_coe]

/-- If `Summable a` and `(∑' n, (a n : ℝ)) < M`, the projected partial sums converge to
`∑' n, (a n : ℝ)` inside `Set.Icc (0 : ℝ) M`. -/
theorem tendsto_projAM_partialSum_of_summable_lt (M : ℝ) (hM : 1 ≤ M) {a : ℕ → ℝ≥0}
    (hs : Summable a) (hlt : (∑' n, (a n : ℝ)) < M) :
    Filter.Tendsto (fun k ↦ projAM M hM (∑ n ∈ Finset.range k, a n)) Filter.atTop
      (𝓝 ⟨∑' n, (a n : ℝ), tsum_nonneg fun n ↦ (a n).2, hlt.le⟩) := by
  have hlim : projAMENNReal M hM (∑' n, (a n : ℝ≥0∞)) =
      ⟨∑' n, (a n : ℝ), tsum_nonneg fun n ↦ (a n).2, hlt.le⟩ := by
    rw [← ENNReal.coe_tsum hs, projAMENNReal_coe, projAM_of_le M hM]
    · exact Subtype.ext (by simp [NNReal.coe_tsum])
    · simpa [NNReal.coe_tsum] using hlt.le
  simpa [hlim] using tendsto_projAM_partialSum M hM a

/-- If `Summable a` and `M ≤ ∑' n, (a n : ℝ)`, the projected partial sums converge to
`topAM M hM`. -/
theorem tendsto_projAM_partialSum_of_summable_ge (M : ℝ) (hM : 1 ≤ M) {a : ℕ → ℝ≥0}
    (hs : Summable a) (hge : M ≤ ∑' n, (a n : ℝ)) :
    Filter.Tendsto (fun k ↦ projAM M hM (∑ n ∈ Finset.range k, a n)) Filter.atTop
      (𝓝 (topAM M hM)) := by
  have hlim : projAMENNReal M hM (∑' n, (a n : ℝ≥0∞)) = topAM M hM := by
    rw [← ENNReal.coe_tsum hs, projAMENNReal_coe, projAM_of_ge M hM]
    simpa [NNReal.coe_tsum] using hge
  simpa [hlim] using tendsto_projAM_partialSum M hM a

/-- If `¬ Summable a`, the projected partial sums converge to `topAM M hM`. -/
theorem tendsto_projAM_partialSum_of_not_summable (M : ℝ) (hM : 1 ≤ M) {a : ℕ → ℝ≥0}
    (hns : ¬ Summable a) :
    Filter.Tendsto (fun k ↦ projAM M hM (∑ n ∈ Finset.range k, a n)) Filter.atTop
      (𝓝 (topAM M hM)) := by
  have htop : (∑' n, (a n : ℝ≥0∞)) = ⊤ := by
    by_contra hne; exact hns (ENNReal.tsum_coe_ne_top_iff_summable.mp hne)
  simpa [htop] using tendsto_projAM_partialSum M hM a

/-- Every sequence `amPartialSum M hM a` of partial sums in `Set.Icc (0 : ℝ) M` converges to
`projAMENNReal M hM (∑' n, ENNReal.ofNNReal (NNReal.mk (a n).1 ...))`. -/
theorem tendsto_amPartialSum (M : ℝ) (hM : 1 ≤ M) (a : ℕ → Set.Icc (0 : ℝ) M) :
    Filter.Tendsto (amPartialSum M hM a) Filter.atTop
      (𝓝 (projAMENNReal M hM
        (∑' n, ENNReal.ofNNReal (NNReal.mk (a n).1 (Set.mem_Icc.mp (a n).2).1)))) := by
  have hfun : amPartialSum M hM a = fun k ↦
      projAM M hM (∑ n ∈ Finset.range k, NNReal.mk (a n).1 (Set.mem_Icc.mp (a n).2).1) :=
    funext (amPartialSum_eq_projAM M hM a)
  rw [hfun]
  exact tendsto_projAM_partialSum M hM (fun n ↦ NNReal.mk (a n).1 (Set.mem_Icc.mp (a n).2).1)

/-- Every series in `Set.Icc (0 : ℝ) M` under `amAdd M hM` converges. -/
theorem exists_tendsto_amPartialSum (M : ℝ) (hM : 1 ≤ M) (a : ℕ → Set.Icc (0 : ℝ) M) :
    ∃ l : Set.Icc (0 : ℝ) M, Filter.Tendsto (amPartialSum M hM a) Filter.atTop (𝓝 l) :=
  ⟨_, tendsto_amPartialSum M hM a⟩

/-- Weak projection of a nonnegative real series splits at any index `k : ℕ` via `amAdd M hM`. -/
theorem lem1_am (M : ℝ) (hM : 1 ≤ M) (a : ℕ → ℝ≥0) (k : ℕ) :
    projAMENNReal M hM (∑' n, (a n : ℝ≥0∞)) =
      amAdd M hM (projAM M hM (∑ n ∈ Finset.range k, a n))
        (projAMENNReal M hM (∑' n, (a (n + k) : ℝ≥0∞))) := by
  have hsplit :
      (∑ n ∈ Finset.range k, (a n : ℝ≥0∞)) + ∑' n, (a (n + k) : ℝ≥0∞) =
        ∑' n, (a n : ℝ≥0∞) :=
    CompleteLattice.summable.sum_add_tsum_nat_add'
  rw [← hsplit, projAMENNReal_add, ← ENNReal.ofNNReal_finsetSum, projAMENNReal_coe]

/-- Splitting identity for weak projections of nonnegative real series over `Finset.Icc 1 k`. -/
theorem lem1_am_Icc (M : ℝ) (hM : 1 ≤ M) (a : ℕ → ℝ≥0) (k : ℕ) :
    projAMENNReal M hM (∑' n, (a (n + 1) : ℝ≥0∞)) =
      amAdd M hM (projAM M hM (∑ n ∈ Finset.Icc 1 k, a n))
        (projAMENNReal M hM (∑' n, (a (n + k + 1) : ℝ≥0∞))) := by
  have hsum : (∑ n ∈ Finset.Icc 1 k, a n) = ∑ n ∈ Finset.range k, a (n + 1) := by
    induction k with
    | zero => simp
    | succ m ih =>
        rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1), Finset.sum_range_succ, ih]
  have htail : (fun n ↦ (a (n + k + 1) : ℝ≥0∞)) = fun n ↦ (a ((n + k) + 1) : ℝ≥0∞) := by
    funext n; ring_nf
  rw [hsum, htail]; exact lem1_am M hM (fun n ↦ a (n + 1)) k

private lemma summable_geom_half_nnreal : Summable (fun n : ℕ ↦ (1 / 2 : ℝ≥0) ^ n) := by
  rw [← NNReal.summable_coe]
  simpa using summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)

private lemma tsum_geom_half_real : (∑' n : ℕ, (((1 / 2 : ℝ≥0) ^ n : ℝ≥0) : ℝ)) = 2 := by
  have h := tsum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  norm_num at h; simpa using h

/-- Intended-domain witness: for `M = 2`, the geometric series `a n = (1/2)^n` converges to
`topAM 2 _ = 2 = min 2 2`. -/
theorem tendsto_projAM_geom_two :
    Filter.Tendsto (fun k ↦ projAM 2 (by norm_num) (∑ n ∈ Finset.range k, (1 / 2 : ℝ≥0) ^ n))
      Filter.atTop (𝓝 (topAM 2 (by norm_num))) :=
  tendsto_projAM_partialSum_of_summable_ge 2 (by norm_num) summable_geom_half_nnreal
    (by rw [tsum_geom_half_real])

/-- Intended-domain witness: for `M = 10`, the geometric series `a n = (1/2)^n` converges to
`2 < 10`. -/
theorem tendsto_projAM_geom_ten :
    Filter.Tendsto (fun k ↦ projAM 10 (by norm_num) (∑ n ∈ Finset.range k, (1 / 2 : ℝ≥0) ^ n))
      Filter.atTop (𝓝 ⟨2, by norm_num, by norm_num⟩) := by
  have h := tendsto_projAM_partialSum_of_summable_lt 10 (by norm_num) summable_geom_half_nnreal
    (by rw [tsum_geom_half_real]; norm_num)
  have heq : (⟨∑' n, (((1 / 2 : ℝ≥0) ^ n : ℝ≥0) : ℝ),
      tsum_nonneg fun n ↦ ((1 / 2 : ℝ≥0) ^ n).2,
      (by rw [tsum_geom_half_real]; norm_num :
        (∑' n, (((1 / 2 : ℝ≥0) ^ n : ℝ≥0) : ℝ)) ≤ 10)⟩ :
      Set.Icc (0 : ℝ) 10) = ⟨2, by norm_num, by norm_num⟩ := Subtype.ext tsum_geom_half_real
  rwa [heq] at h

/-- Intended-domain witness: for `M = 10`, the divergent series `a n = 1` projects to a
convergent sequence with limit `topAM 10 _ = 10`. -/
theorem tendsto_projAM_const_one_ten :
    Filter.Tendsto (fun k ↦ projAM 10 (by norm_num) (∑ _ ∈ Finset.range k, (1 : ℝ≥0)))
      Filter.atTop (𝓝 (topAM 10 (by norm_num))) := by
  refine tendsto_projAM_partialSum_of_not_summable 10 (by norm_num) fun hs ↦ ?_
  have ht := NNReal.tendsto_atTop_zero_of_summable hs
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds ht)

end Papers.arxiv_2102_04197

end
