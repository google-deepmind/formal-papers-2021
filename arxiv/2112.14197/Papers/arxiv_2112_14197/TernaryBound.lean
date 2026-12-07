module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrzej Dudek, Jarosław Grytczuk, Andrzej
   Ruciński, "Long twins in random words", arXiv:2112.14197, https://arxiv.org/abs/2112.14197.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_14197.Defs
public import PaperLib.Probability.Concentration.MultiplicativeChernoff
public import Mathlib.Analysis.Asymptotics.Defs

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Fintype.BigOperators
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Probability.Distributions.Binomial

/-!
# Block-Slicing Ternary Lower Bound (Theorem 1.1)

Formalization of the Section 2 block-slicing proof of Theorem 1.1 in
Dudek–Grytczuk–Ruciński, *Long twins in random words* (`arXiv:2112.14197v3`), parameterized over
any block length `s > 0`:

1. **Deterministic block slicing**: consecutive length-`s` block embeddings `ternaryBlockEmb`,
   extracted subwords `ternaryBlock`, and block concatenation superadditivity
   `sum_maxTwinLen_ternaryBlock_le`.
2. **Block-type binomial law**: exact twin-length counts `exactTwinCount` on length-`s` ternary
   words, empirical block-type counts `blockTwinClassCount`, fiber cardinality
   `card_filter_blockTwinClassCount_eq`, and the exact binomial law `hasLaw_blockTwinClassCount`
   under `uniformWordMeasure n 3`.
3. **Chernoff + union bound**: concentration of `blockTwinClassCount` across active twin lengths
   via `ProbabilityTheory.measureReal_le_one_sub_mul_le_exp_of_hasLaw_binomial`, yielding the
   exponential bound `uniformWordMeasure_ternary_block_exp`, the paper's `exp(-c * n / log n)`
   form `uniformWordMeasure_ternary_block_exp_div_log`, and the `o(n^(-k/2))` decay form
   `uniformWordMeasure_ternary_block_isLittleO` used in `Boosting` / `MainResults`.

## Main declarations

- `ternaryBlockEmb`, `ternaryBlock`, `sum_maxTwinLen_ternaryBlock_le`: block slicing and
  concatenation superadditivity.
- `exactTwinCount`, `blockTwinClassCount`, `card_filter_blockTwinClassCount_eq`,
  `hasLaw_blockTwinClassCount`: block-type counts and exact binomial distribution.
- `sum_mul_blockTwinClassCount_le`: weighted block-type lower bound on `maxTwinLen 2 w`.
- `uniformWordMeasure_ternary_block_exp`, `uniformWordMeasure_ternary_block_exp_div_log`,
  `uniformWordMeasure_ternary_block_isLittleO`: generic exponential, `exp(-c * n / log n)`, and
  `o(n^(-k/2))` probability bounds for `t(W_3(n)) ≥ c₀ * n`.

## Source correspondence

- `main.tex` (`arXiv:2112.14197v3`), Section 2
  (`Computer assisted bound`, proof of Theorem 1.1 `\label{thm:0.4}`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2112_14197

open Finset MeasureTheory ProbabilityTheory Filter Asymptotics
open scoped ENNReal NNReal

/-! ### 1. Block Slicing and Concatenation Superadditivity -/

section BlockSlicing

/-- Order embedding of the `j`-th consecutive length-`s` block into `Fin n` when `m * s ≤ n`. -/
def ternaryBlockEmb (s m n : ℕ) (hmn : m * s ≤ n) (j : Fin m) : Fin s ↪o Fin n :=
  OrderEmbedding.ofStrictMono
    (fun i ↦ ⟨j.val * s + i.val, by
      have hj : j.val + 1 ≤ m := j.isLt
      have hi : i.val < s := i.isLt
      have hlt : j.val * s + i.val < m * s := by nlinarith
      exact lt_of_lt_of_le hlt hmn⟩)
    (fun _ _ hij ↦ Nat.add_lt_add_left hij _)

@[simp]
lemma ternaryBlockEmb_val (s m n : ℕ) (hmn : m * s ≤ n) (j : Fin m) (i : Fin s) :
    (ternaryBlockEmb s m n hmn j i).val = j.val * s + i.val := by
  rfl

/-- The `j`-th consecutive length-`s` block of a ternary word `w : Fin n → Fin 3`. -/
def ternaryBlock (s m n : ℕ) (hmn : m * s ≤ n) (w : Fin n → Fin 3) (j : Fin m) :
    Fin s → Fin 3 :=
  w ∘ ternaryBlockEmb s m n hmn j

lemma ternaryBlock_def (s m n : ℕ) (hmn : m * s ≤ n) (w : Fin n → Fin 3) (j : Fin m) :
    ternaryBlock s m n hmn w j = w ∘ ternaryBlockEmb s m n hmn j := by
  rfl

@[simp]
lemma ternaryBlock_apply (s m n : ℕ) (hmn : m * s ≤ n) (w : Fin n → Fin 3) (j : Fin m)
    (i : Fin s) :
    ternaryBlock s m n hmn w j i = w (ternaryBlockEmb s m n hmn j i) := by
  rfl

/-- Concatenation superadditivity across `m` consecutive length-`s` blocks:
`∑ j : Fin m, maxTwinLen 2 (ternaryBlock s m n hmn w j) ≤ maxTwinLen 2 w`. -/
theorem sum_maxTwinLen_ternaryBlock_le (s m n : ℕ) (hmn : m * s ≤ n) (w : Fin n → Fin 3) :
    ∑ j : Fin m, maxTwinLen 2 (ternaryBlock s m n hmn w j) ≤ maxTwinLen 2 w := by
  induction m generalizing n with
  | zero => simp
  | succ m ih =>
    have hms : m * s ≤ n := le_trans (Nat.mul_le_mul_right s (Nat.le_succ m)) hmn
    have hms_add : m * s + s ≤ n := by linarith [Nat.succ_mul m s]
    let u : Fin (m * s) → Fin 3 := w ∘ Fin.castLEOrderEmb hms
    let v : Fin s → Fin 3 := ternaryBlock s (m + 1) n hmn w (Fin.last m)
    let e : Fin (m * s + s) ↪o Fin n := Fin.castLEOrderEmb hms_add
    have huv : Fin.append u v = w ∘ e := by
      funext k
      cases k using Fin.addCases with
      | left i₁ =>
        simp only [Fin.append_left, Function.comp_apply, u, e, Fin.castLEOrderEmb_apply]
        exact congrArg w (Fin.ext rfl)
      | right i₂ =>
        simp only [Fin.append_right, Function.comp_apply, v, e, ternaryBlock_apply,
          Fin.castLEOrderEmb_apply]
        exact congrArg w (Fin.ext (by simp [ternaryBlockEmb_val]))
    have hblock : ∀ j : Fin m,
        ternaryBlock s m (m * s) le_rfl u j =
          ternaryBlock s (m + 1) n hmn w j.castSucc := fun j ↦ by
      funext i
      simp only [ternaryBlock_apply, u, Function.comp_apply, Fin.castLEOrderEmb_apply]
      exact congrArg w (Fin.ext (by simp [ternaryBlockEmb_val]))
    have hih := ih (m * s) le_rfl u
    have hsum_eq :
        (∑ j : Fin (m + 1), maxTwinLen 2 (ternaryBlock s (m + 1) n hmn w j)) =
          (∑ j : Fin m, maxTwinLen 2 (ternaryBlock s m (m * s) le_rfl u j)) +
            maxTwinLen 2 v := by
      rw [Fin.sum_univ_castSucc]
      simp_rw [hblock]
      rfl
    calc
      ∑ j : Fin (m + 1), maxTwinLen 2 (ternaryBlock s (m + 1) n hmn w j)
        = (∑ j : Fin m, maxTwinLen 2 (ternaryBlock s m (m * s) le_rfl u j)) +
            maxTwinLen 2 v := hsum_eq
      _ ≤ maxTwinLen 2 u + maxTwinLen 2 v := Nat.add_le_add_right hih _
      _ ≤ maxTwinLen 2 (Fin.append u v) := maxTwinLen_append_ge (by decide : 1 ≤ 2) u v
      _ = maxTwinLen 2 (w ∘ e) := by rw [huv]
      _ ≤ maxTwinLen 2 w := maxTwinLen_le_maxTwinLen_of_comp (by decide : 1 ≤ 2) e

end BlockSlicing

/-! ### 2. Block-Type Counts and Exact Binomial Law -/

section BlockTwinLaw

/-- Number of ternary words of length `s` whose maximum twin length `t(u)` equals `t`. -/
noncomputable def exactTwinCount (s t : ℕ) : ℕ :=
  (Finset.univ.filter fun u : Fin s → Fin 3 ↦ maxTwinLen 2 u = t).card

lemma exactTwinCount_def (s t : ℕ) :
    exactTwinCount s t =
      (Finset.univ.filter fun u : Fin s → Fin 3 ↦ maxTwinLen 2 u = t).card := by
  rfl

lemma exactTwinCount_le (s t : ℕ) : exactTwinCount s t ≤ 3 ^ s := by
  have hle : exactTwinCount s t ≤ (Finset.univ : Finset (Fin s → Fin 3)).card :=
    Finset.card_filter_le _ _
  simpa [Fintype.card_fun, Fintype.card_fin] using hle

/-- Number of consecutive length-`s` blocks in `w : Fin n → Fin 3` whose maximum twin length
equals `t`. -/
noncomputable def blockTwinClassCount (s t m n : ℕ) (hmn : m * s ≤ n) (w : Fin n → Fin 3) : ℕ :=
  (Finset.univ.filter fun j : Fin m ↦ maxTwinLen 2 (ternaryBlock s m n hmn w j) = t).card

lemma blockTwinClassCount_def (s t m n : ℕ) (hmn : m * s ≤ n) (w : Fin n → Fin 3) :
    blockTwinClassCount s t m n hmn w =
      (Finset.univ.filter fun j : Fin m ↦ maxTwinLen 2 (ternaryBlock s m n hmn w j) = t).card := by
  rfl

/-- Weighted block-type count lower bound:
`∑ t ∈ Finset.Icc 1 (s / 2), t * blockTwinClassCount s t m n hmn w ≤ maxTwinLen 2 w`. -/
theorem sum_mul_blockTwinClassCount_le (s m n : ℕ) (hmn : m * s ≤ n) (w : Fin n → Fin 3) :
    ∑ t ∈ Finset.Icc 1 (s / 2), t * blockTwinClassCount s t m n hmn w ≤ maxTwinLen 2 w := by
  let g : Fin m → ℕ := fun j ↦ maxTwinLen 2 (ternaryBlock s m n hmn w j)
  have hmaps : ∀ j ∈ (Finset.univ : Finset (Fin m)), g j ∈ Finset.Icc 0 (s / 2) := fun j _ ↦ by
    have h2 : 2 * g j ≤ s := mul_maxTwinLen_le 2 (ternaryBlock s m n hmn w j)
    exact Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩
  have hterm : ∀ t : ℕ,
      t * blockTwinClassCount s t m n hmn w =
        ∑ j ∈ (Finset.univ : Finset (Fin m)) with g j = t, g j := fun t ↦ by
    have hconst : ∑ j ∈ (Finset.univ : Finset (Fin m)) with g j = t, g j =
        ∑ _j ∈ (Finset.univ : Finset (Fin m)) with g _j = t, t :=
      Finset.sum_congr rfl fun j hj ↦ (Finset.mem_filter.mp hj).2
    rw [hconst, Finset.sum_const, smul_eq_mul, mul_comm, blockTwinClassCount_def]
  have hsub : Finset.Icc 1 (s / 2) ⊆ Finset.Icc 0 (s / 2) :=
    Finset.Icc_subset_Icc_left (Nat.zero_le 1)
  have hsum_le :
      ∑ t ∈ Finset.Icc 1 (s / 2), t * blockTwinClassCount s t m n hmn w ≤
        ∑ j : Fin m, g j := by
    simp_rw [hterm]
    exact (Finset.sum_le_sum_of_subset hsub).trans_eq
      (Finset.sum_fiberwise_of_maps_to hmaps g)
  exact hsum_le.trans (sum_maxTwinLen_ternaryBlock_le s m n hmn w)

/-- Exact fiber count for `blockTwinClassCount s t m n hmn w = r` over `Fin n → Fin 3`:
`m.choose r * exactTwinCount s t ^ r * (3 ^ s - exactTwinCount s t) ^ (m - r) * 3 ^ (n - m * s)`.
-/
theorem card_filter_blockTwinClassCount_eq (s t m n r : ℕ) (hmn : m * s ≤ n) :
    (Finset.univ.filter fun w : Fin n → Fin 3 ↦
        blockTwinClassCount s t m n hmn w = r).card =
      m.choose r * exactTwinCount s t ^ r *
        (3 ^ s - exactTwinCount s t) ^ (m - r) * 3 ^ (n - m * s) := by
  classical
  let A : Finset (Fin s → Fin 3) := Finset.univ.filter fun u ↦ maxTwinLen 2 u = t
  let goodBlocks (w : Fin n → Fin 3) : Finset (Fin m) :=
    Finset.univ.filter fun j ↦ maxTwinLen 2 (ternaryBlock s m n hmn w j) = t
  let F (J : Finset (Fin m)) : Finset (Fin n → Fin 3) :=
    Finset.univ.filter fun w ↦ goodBlocks w = J
  let S : Finset (Finset (Fin m)) := Finset.univ.powersetCard r
  have hpart :
      (Finset.univ.filter fun w : Fin n → Fin 3 ↦
          blockTwinClassCount s t m n hmn w = r) = S.biUnion F := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_powersetCard, Finset.subset_univ, S, F, blockTwinClassCount_def]
    exact ⟨fun hw ↦ ⟨goodBlocks w, hw, rfl⟩,
      fun ⟨J, hJ, hw⟩ ↦ by change (goodBlocks w).card = r; rw [hw]; exact hJ⟩
  have hdisj : (S : Set (Finset (Fin m))).PairwiseDisjoint F := by
    intro J₁ _ J₂ _ hne
    change Disjoint (F J₁) (F J₂)
    rw [Finset.disjoint_left]
    intro w hw₁ hw₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, F] at hw₁ hw₂
    exact hne (hw₁.symm.trans hw₂)
  have hcard_F : ∀ J ∈ S,
      (F J).card = exactTwinCount s t ^ r *
        (3 ^ s - exactTwinCount s t) ^ (m - r) * 3 ^ (n - m * s) := by
    intro J hJ
    have hJcard : J.card = r := (Finset.mem_powersetCard.mp hJ).2
    let equiv : {w : Fin n → Fin 3 // w ∈ F J} ≃
        ({j : Fin m // j ∈ J} → {u : Fin s → Fin 3 // u ∈ A}) ×
        ({j : Fin m // j ∉ J} → {u : Fin s → Fin 3 // u ∉ A}) ×
        ({x : Fin n // ¬ x.val < m * s} → Fin 3) :=
      { toFun := fun ⟨w, hw⟩ ↦
          have hwJ : goodBlocks w = J := (Finset.mem_filter.mp hw).2
          (fun ⟨j, hj⟩ ↦ ⟨ternaryBlock s m n hmn w j, by
             have hmem : j ∈ goodBlocks w := hwJ.symm ▸ hj
             exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hmem).2⟩⟩,
           fun ⟨j, hj⟩ ↦ ⟨ternaryBlock s m n hmn w j, by
             intro hmem
             have hjg : j ∈ goodBlocks w :=
               Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hmem).2⟩
             exact hj (hwJ ▸ hjg)⟩,
           fun ⟨x, _⟩ ↦ w x)
        invFun := fun ⟨f₁, f₂, f₃⟩ ↦
          let w : Fin n → Fin 3 := fun x ↦
            if hx : x.val < m * s then
              have hs : 0 < s := Nat.pos_of_ne_zero fun hs0 ↦ by simp [hs0] at hx
              let j : Fin m := ⟨x.val / s, Nat.div_lt_of_lt_mul (by rwa [mul_comm])⟩
              let i : Fin s := ⟨x.val % s, Nat.mod_lt x.val hs⟩
              if hj : j ∈ J then (f₁ ⟨j, hj⟩).1 i else (f₂ ⟨j, hj⟩).1 i
            else f₃ ⟨x, hx⟩
          have hblock_w : ∀ (j : Fin m) (i : Fin s),
              ternaryBlock s m n hmn w j i =
                if hj : j ∈ J then (f₁ ⟨j, hj⟩).1 i else (f₂ ⟨j, hj⟩).1 i := by
            intro j i
            have hs : 0 < s := lt_of_le_of_lt (Nat.zero_le _) i.isLt
            have hj_lt : j.val + 1 ≤ m := j.isLt
            have hi_lt : i.val < s := i.isLt
            have hval : (ternaryBlockEmb s m n hmn j i).val = s * j.val + i.val := by
              rw [ternaryBlockEmb_val, mul_comm]
            have hx : (ternaryBlockEmb s m n hmn j i).val < m * s := by
              rw [ternaryBlockEmb_val]; nlinarith
            have hj_eq : (⟨(ternaryBlockEmb s m n hmn j i).val / s,
                Nat.div_lt_of_lt_mul (by rwa [mul_comm])⟩ : Fin m) = j := by
              ext; dsimp only
              rw [hval, Nat.mul_add_div hs, Nat.div_eq_of_lt i.isLt, add_zero]
            have hi_eq : (⟨(ternaryBlockEmb s m n hmn j i).val % s,
                Nat.mod_lt _ hs⟩ : Fin s) = i := by
              ext; dsimp only
              rw [hval, Nat.mul_add_mod, Nat.mod_eq_of_lt i.isLt]
            simp only [ternaryBlock_apply, w, dite_eq_left hx, hj_eq, hi_eq]
          ⟨w, by
            rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩; ext j
            simp only [goodBlocks, Finset.mem_filter, Finset.mem_univ, true_and]
            by_cases hj : j ∈ J
            · have hbw : ternaryBlock s m n hmn w j = (f₁ ⟨j, hj⟩).1 := by
                ext i; rw [hblock_w j i, dite_eq_left hj]
              rw [hbw]
              exact iff_of_true (Finset.mem_filter.mp (f₁ ⟨j, hj⟩).2).2 hj
            · have hbw : ternaryBlock s m n hmn w j = (f₂ ⟨j, hj⟩).1 := by
                ext i; rw [hblock_w j i, dite_eq_right hj]
              rw [hbw]
              exact iff_of_false
                (fun h ↦ (f₂ ⟨j, hj⟩).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)) hj⟩
        left_inv := fun ⟨w, hw⟩ ↦ by
          apply Subtype.ext; funext x; dsimp only
          split_ifs with hx hj
          · have hs : 0 < s := Nat.pos_of_ne_zero fun hs0 ↦ by simp [hs0] at hx
            have hpos : ternaryBlockEmb s m n hmn
                ⟨x.val / s, Nat.div_lt_of_lt_mul (by rwa [mul_comm])⟩
                ⟨x.val % s, Nat.mod_lt x.val hs⟩ = x := by
              ext; rw [ternaryBlockEmb_val, mul_comm (x.val / s) s, Nat.div_add_mod]
            rw [ternaryBlock_apply, hpos]
          · have hs : 0 < s := Nat.pos_of_ne_zero fun hs0 ↦ by simp [hs0] at hx
            have hpos : ternaryBlockEmb s m n hmn
                ⟨x.val / s, Nat.div_lt_of_lt_mul (by rwa [mul_comm])⟩
                ⟨x.val % s, Nat.mod_lt x.val hs⟩ = x := by
              ext; rw [ternaryBlockEmb_val, mul_comm (x.val / s) s, Nat.div_add_mod]
            rw [ternaryBlock_apply, hpos]
          · rfl
        right_inv := fun ⟨f₁, f₂, f₃⟩ ↦ by
          have hblock : ∀ (j : Fin m) (i : Fin s),
              ternaryBlock s m n hmn (fun x ↦
                if hx : x.val < m * s then
                  have hs : 0 < s := Nat.pos_of_ne_zero fun hs0 ↦ by simp [hs0] at hx
                  let j' : Fin m := ⟨x.val / s, Nat.div_lt_of_lt_mul (by rwa [mul_comm])⟩
                  let i' : Fin s := ⟨x.val % s, Nat.mod_lt x.val hs⟩
                  if hj : j' ∈ J then (f₁ ⟨j', hj⟩).1 i' else (f₂ ⟨j', hj⟩).1 i'
                else f₃ ⟨x, hx⟩) j i =
                if hj : j ∈ J then (f₁ ⟨j, hj⟩).1 i else (f₂ ⟨j, hj⟩).1 i := by
            intro j i
            have hs : 0 < s := lt_of_le_of_lt (Nat.zero_le _) i.isLt
            have hj_lt : j.val + 1 ≤ m := j.isLt
            have hi_lt : i.val < s := i.isLt
            have hval : (ternaryBlockEmb s m n hmn j i).val = s * j.val + i.val := by
              rw [ternaryBlockEmb_val, mul_comm]
            have hx : (ternaryBlockEmb s m n hmn j i).val < m * s := by
              rw [ternaryBlockEmb_val]; nlinarith
            have hj_eq : (⟨(ternaryBlockEmb s m n hmn j i).val / s,
                Nat.div_lt_of_lt_mul (by rwa [mul_comm])⟩ : Fin m) = j := by
              ext; dsimp only
              rw [hval, Nat.mul_add_div hs, Nat.div_eq_of_lt i.isLt, add_zero]
            have hi_eq : (⟨(ternaryBlockEmb s m n hmn j i).val % s,
                Nat.mod_lt _ hs⟩ : Fin s) = i := by
              ext; dsimp only
              rw [hval, Nat.mul_add_mod, Nat.mod_eq_of_lt i.isLt]
            simp only [ternaryBlock_apply, dite_eq_left hx, hj_eq, hi_eq]
          refine Prod.ext (funext fun x ↦ Subtype.ext (funext fun i ↦ ?_))
            (Prod.ext (funext fun x ↦ Subtype.ext (funext fun i ↦ ?_)) (funext fun x ↦ ?_))
          · dsimp only; rw [hblock x.1 i, dite_eq_left x.2]
          · dsimp only; rw [hblock x.1 i, dite_eq_right x.2]
          · simp only [dite_eq_right x.2] }
    rw [← Fintype.card_coe (F J), Fintype.card_congr equiv, Fintype.card_prod,
      Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin]
    have hc1 : Fintype.card {j : Fin m // j ∈ J} = r := by
      rw [Fintype.card_coe, hJcard]
    have hc2 : Fintype.card {u : Fin s → Fin 3 // u ∈ A} = exactTwinCount s t := by
      rw [Fintype.card_coe]; rfl
    have hc3 : Fintype.card {j : Fin m // j ∉ J} = m - r := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, hJcard]
    have hc4 : Fintype.card {u : Fin s → Fin 3 // u ∉ A} = 3 ^ s - exactTwinCount s t := by
      rw [Fintype.card_subtype_compl, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
        Fintype.card_coe]
      rfl
    have hc5 : Fintype.card {x : Fin n // ¬ x.val < m * s} = n - m * s := by
      let eqPre : {x : Fin n // x.val < m * s} ≃ Fin (m * s) :=
        { toFun := fun x ↦ ⟨x.1.val, x.2⟩
          invFun := fun y ↦ ⟨⟨y.val, lt_of_lt_of_le y.isLt hmn⟩, y.isLt⟩
          left_inv := fun _ ↦ by ext; rfl
          right_inv := fun _ ↦ by ext; rfl }
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_congr eqPre, Fintype.card_fin]
    rw [hc1, hc2, hc3, hc4, hc5, mul_assoc]
  rw [hpart, Finset.card_biUnion hdisj, Finset.sum_congr rfl hcard_F, Finset.sum_const,
    show S.card = m.choose r by simp [S, Finset.card_powersetCard], smul_eq_mul]
  ring

/-- Under `uniformWordMeasure n 3 (by decide)`, `blockTwinClassCount s t m n hmn` has exact
binomial law `Bin(m, exactTwinCount s t / 3^s)`. -/
theorem hasLaw_blockTwinClassCount (s t m n : ℕ) (hmn : m * s ≤ n) :
    HasLaw (blockTwinClassCount s t m n hmn)
      Bin(m, ⟨(exactTwinCount s t : ℝ) / (3 : ℝ) ^ s,
        div_nonneg (Nat.cast_nonneg _) (by positivity),
        div_le_one_of_le₀ (by exact_mod_cast exactTwinCount_le s t) (by positivity)⟩)
      (uniformWordMeasure n 3 (by decide)) := by
  refine ⟨Measurable.of_discrete.aemeasurable, Measure.ext_of_singleton fun r ↦ ?_⟩
  rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton r), binomial_singleton]
  let S : Finset (Fin n → Fin 3) :=
    Finset.univ.filter fun w : Fin n → Fin 3 ↦ blockTwinClassCount s t m n hmn w = r
  have hpre : (blockTwinClassCount s t m n hmn ⁻¹' {r}) = (S : Set _) := by ext w; simp [S]
  have hunion : (S : Set (Fin n → Fin 3)) = ⋃ w ∈ S, ({w} : Set _) := by ext w; simp
  rw [hpre, hunion, measure_biUnion_finset (fun _ _ _ _ h ↦ Set.disjoint_singleton.mpr h)
    (fun w _ ↦ measurableSet_singleton w)]
  rw [Finset.sum_congr rfl (fun w _ ↦ uniformWordMeasure_singleton (by decide) w),
    Finset.sum_const, nsmul_eq_mul, card_filter_blockTwinClassCount_eq s t m n r hmn]
  rcases lt_or_ge m r with hmr | hrm
  · simp [Nat.choose_eq_zero_of_lt hmr]
  · have h3s : (3 : ℝ) ^ s ≠ 0 := by positivity
    have h3n : (3 : ℝ) ^ n ≠ 0 := by positivity
    have hsub : ((3 ^ s - exactTwinCount s t : ℕ) : ℝ) =
        (3 : ℝ) ^ s - (exactTwinCount s t : ℝ) := by
      simp [Nat.cast_sub (exactTwinCount_le s t)]
    have h1p : 1 - (exactTwinCount s t : ℝ) / (3 : ℝ) ^ s =
        ((3 : ℝ) ^ s - (exactTwinCount s t : ℝ)) / (3 : ℝ) ^ s := by
      field_simp [h3s]
    have hpow : ((3 : ℝ) ^ s) ^ r * ((3 : ℝ) ^ s) ^ (m - r) * (3 : ℝ) ^ (n - m * s) =
        (3 : ℝ) ^ n := by
      calc ((3 : ℝ) ^ s) ^ r * ((3 : ℝ) ^ s) ^ (m - r) * (3 : ℝ) ^ (n - m * s)
        _ = (3 : ℝ) ^ (s * r) * (3 : ℝ) ^ (s * (m - r)) * (3 : ℝ) ^ (n - m * s) := by
            rw [← pow_mul, ← pow_mul]
        _ = (3 : ℝ) ^ (s * r + s * (m - r) + (n - m * s)) := by rw [← pow_add, ← pow_add]
        _ = (3 : ℝ) ^ n := by
            congr 1
            rw [← mul_add, Nat.add_sub_of_le hrm, mul_comm s m, Nat.add_sub_of_le hmn]
    have hreal :
        (((m.choose r * exactTwinCount s t ^ r * (3 ^ s - exactTwinCount s t) ^ (m - r) *
            3 ^ (n - m * s) : ℕ) : ℝ) / ((3 ^ n : ℕ) : ℝ)) =
          (m.choose r : ℝ) * ((exactTwinCount s t : ℝ) / (3 : ℝ) ^ s) ^ r *
            (1 - (exactTwinCount s t : ℝ) / (3 : ℝ) ^ s) ^ (m - r) := by
      push_cast
      rw [hsub, h1p, div_pow, div_pow, ← hpow]
      field_simp [h3s]
    rw [← hreal, div_eq_mul_inv, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
      ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_natCast]

end BlockTwinLaw

/-! ### 3. Exponential, `exp(-c * n / log n)`, and `o(n^(-k/2))` Ternary Lower Bounds -/

section TernaryBounds

/-- **Generic exponential ternary lower bound (Theorem 1.1 `\label{thm:0.4}` schema)**:
for any block length `s > 0` and any `c₀` strictly below the block-type twin density
`(∑ t ∈ Icc 1 (s / 2), t * exactTwinCount s t) / (s * 3^s)`, there exists `c > 0` such that
eventually `1 - exp(-c * n) ≤ P(t(W_3(n)) ≥ c₀ * n)`. -/
theorem uniformWordMeasure_ternary_block_exp (s : ℕ) (hs : 0 < s) (c₀ : ℝ)
    (hc₀ : c₀ < (∑ t ∈ Finset.Icc 1 (s / 2), (t : ℝ) * (exactTwinCount s t : ℝ)) /
      ((s : ℝ) * (3 : ℝ) ^ s)) :
    ∃ c > (0 : ℝ), ∀ᶠ n : ℕ in Filter.atTop,
      1 - Real.exp (-c * (n : ℝ)) ≤
        (uniformWordMeasure n 3 (by decide)).real
          {w : Fin n → Fin 3 | c₀ * (n : ℝ) ≤ (maxTwinLen 2 w : ℝ)} := by
  by_cases hc₀_pos : 0 < c₀
  · set rho : ℝ :=
      (∑ t ∈ Finset.Icc 1 (s / 2), (t : ℝ) * (exactTwinCount s t : ℝ)) /
        ((s : ℝ) * (3 : ℝ) ^ s)
    have hrho_pos : 0 < rho := lt_trans hc₀_pos hc₀
    set δ : ℝ := (rho - c₀) / (2 * rho)
    have hδ_pos : 0 < δ := div_pos (sub_pos.mpr hc₀) (by positivity)
    set T : Finset ℕ := (Finset.Icc 1 (s / 2)).filter fun t ↦ 0 < exactTwinCount s t
    set κ : ℝ := δ ^ 2 / (2 * (3 : ℝ) ^ s)
    have hκ_pos : 0 < κ := by positivity
    have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs
    refine ⟨κ / (2 * (s : ℝ)), by positivity, ?_⟩
    set c : ℝ := κ / (2 * (s : ℝ))
    have hc_pos : 0 < c := by positivity
    have hgap : (1 - δ) * rho - c₀ = (rho - c₀) / 2 := by
      dsimp only [δ]; field_simp [hrho_pos.ne']; ring
    have hgap_pos : 0 < (1 - δ) * rho - c₀ := by rw [hgap]; linarith
    have hn_lin : ∀ᶠ n : ℕ in Filter.atTop,
        (1 - δ) * rho * (s : ℝ) ≤ ((1 - δ) * rho - c₀) * (n : ℝ) :=
      (tendsto_natCast_atTop_atTop.const_mul_atTop hgap_pos).eventually_ge_atTop _
    have hn_exp : ∀ᶠ n : ℕ in Filter.atTop,
        (T.card : ℝ) * Real.exp κ ≤ Real.exp (c * (n : ℝ)) :=
      (Real.tendsto_exp_atTop.comp
        (tendsto_natCast_atTop_atTop.const_mul_atTop hc_pos)).eventually_ge_atTop _
    filter_upwards [hn_lin, hn_exp] with n hn_lin' hn_exp'
    have : IsProbabilityMeasure (uniformWordMeasure n 3 (by decide)) :=
      isProbabilityMeasure_uniformWordMeasure (by decide)
    set m : ℕ := n / s
    have hmn : m * s ≤ n := Nat.div_mul_le_self n s
    let Good : Set (Fin n → Fin 3) := {w | c₀ * (n : ℝ) ≤ (maxTwinLen 2 w : ℝ)}
    let Bad (t : ℕ) : Set (Fin n → Fin 3) :=
      {w | (blockTwinClassCount s t m n hmn w : ℝ) ≤
        (1 - δ) * (((exactTwinCount s t : ℝ) / (3 : ℝ) ^ s) * (m : ℝ))}
    have hsub : Goodᶜ ⊆ ⋃ t ∈ T, Bad t := by
      intro w hw_not
      by_contra hw_not_bad
      have hbad_false : ∀ t ∈ T,
          (1 - δ) * (((exactTwinCount s t : ℝ) / (3 : ℝ) ^ s) * (m : ℝ)) <
            (blockTwinClassCount s t m n hmn w : ℝ) := by
        intro t ht
        refine lt_of_not_ge fun hle ↦ hw_not_bad ?_
        exact Set.mem_iUnion₂.mpr ⟨t, ht, hle⟩
      have hall : ∀ t ∈ Finset.Icc 1 (s / 2),
          (1 - δ) * (((exactTwinCount s t : ℝ) / (3 : ℝ) ^ s) * (m : ℝ)) ≤
            (blockTwinClassCount s t m n hmn w : ℝ) := by
        intro t ht
        by_cases hct : 0 < exactTwinCount s t
        · exact (hbad_false t (Finset.mem_filter.mpr ⟨ht, hct⟩)).le
        · have h0 : exactTwinCount s t = 0 := Nat.eq_zero_of_not_pos hct
          simp only [h0, Nat.cast_zero, zero_div, zero_mul, mul_zero]
          exact Nat.cast_nonneg _
      have hsum_w :
          ∑ t ∈ Finset.Icc 1 (s / 2),
              (t : ℝ) * ((1 - δ) * (((exactTwinCount s t : ℝ) / (3 : ℝ) ^ s) * (m : ℝ))) ≤
            ∑ t ∈ Finset.Icc 1 (s / 2),
              (t : ℝ) * (blockTwinClassCount s t m n hmn w : ℝ) :=
        Finset.sum_le_sum fun t ht ↦ mul_le_mul_of_nonneg_left (hall t ht) (Nat.cast_nonneg t)
      have hsum_lhs :
          ∑ t ∈ Finset.Icc 1 (s / 2),
              (t : ℝ) * ((1 - δ) * (((exactTwinCount s t : ℝ) / (3 : ℝ) ^ s) * (m : ℝ))) =
            (1 - δ) * rho * ((s : ℝ) * (m : ℝ)) := by
        have hpull : ∀ t : ℕ,
            (t : ℝ) * ((1 - δ) * (((exactTwinCount s t : ℝ) / (3 : ℝ) ^ s) * (m : ℝ))) =
              ((1 - δ) * (m : ℝ) / (3 : ℝ) ^ s) * ((t : ℝ) * (exactTwinCount s t : ℝ)) := by
          intro t; ring
        simp_rw [hpull, ← Finset.mul_sum]
        have h3s : (3 : ℝ) ^ s ≠ 0 := by positivity
        dsimp only [rho]
        field_simp [hs_pos.ne', h3s]
      have hsum_rhs :
          ∑ t ∈ Finset.Icc 1 (s / 2),
              (t : ℝ) * (blockTwinClassCount s t m n hmn w : ℝ) ≤
            (maxTwinLen 2 w : ℝ) := by
        exact_mod_cast sum_mul_blockTwinClassCount_le s m n hmn w
      have hlt_ms : (n : ℝ) < ((m : ℝ) + 1) * (s : ℝ) := by
        exact_mod_cast (Nat.lt_mul_div_succ n hs).trans_eq (mul_comm _ _)
      have hms_ge : (n : ℝ) - (s : ℝ) ≤ (s : ℝ) * (m : ℝ) := by linarith
      have h1d_nn : 0 ≤ (1 - δ) * rho := by
        have : (1 - δ) * rho = (rho + c₀) / 2 := by
          dsimp only [δ]; field_simp [hrho_pos.ne']; ring
        linarith
      have hc0_le : c₀ * (n : ℝ) ≤ (1 - δ) * rho * ((s : ℝ) * (m : ℝ)) := by
        have hmul := mul_le_mul_of_nonneg_left hms_ge h1d_nn
        linarith
      exact hw_not (hc0_le.trans ((hsum_lhs ▸ hsum_w).trans hsum_rhs))
    have hsingle : ∀ t ∈ T,
        (uniformWordMeasure n 3 (by decide)).real (Bad t) ≤
          Real.exp (-κ * (m : ℝ)) := fun t ht ↦ by
      have hch := measureReal_le_one_sub_mul_le_exp_of_hasLaw_binomial
        (hasLaw_blockTwinClassCount s t m n hmn) hδ_pos.le
      refine hch.trans (Real.exp_le_exp.mpr ?_)
      have hct : (1 : ℝ) ≤ (exactTwinCount s t : ℝ) := by
        exact_mod_cast (Finset.mem_filter.mp ht).2
      have hrate : ((3 : ℝ) ^ s)⁻¹ ≤ (exactTwinCount s t : ℝ) / (3 : ℝ) ^ s := by
        rw [inv_eq_one_div]
        exact div_le_div_of_nonneg_right hct (by positivity)
      have hm_nn : 0 ≤ (m : ℝ) * δ ^ 2 / 2 := by positivity
      have hexp_le : κ * (m : ℝ) ≤
          ((exactTwinCount s t : ℝ) / (3 : ℝ) ^ s * (m : ℝ)) * δ ^ 2 / 2 := by
        calc κ * (m : ℝ)
          _ = ((3 : ℝ) ^ s)⁻¹ * ((m : ℝ) * δ ^ 2 / 2) := by
              dsimp only [κ]; rw [inv_eq_one_div]; ring
          _ ≤ ((exactTwinCount s t : ℝ) / (3 : ℝ) ^ s) * ((m : ℝ) * δ ^ 2 / 2) :=
              mul_le_mul_of_nonneg_right hrate hm_nn
          _ = ((exactTwinCount s t : ℝ) / (3 : ℝ) ^ s * (m : ℝ)) * δ ^ 2 / 2 := by ring
      linarith
    have hunion : (uniformWordMeasure n 3 (by decide)).real (⋃ t ∈ T, Bad t) ≤
        Real.exp (-c * (n : ℝ)) := by
      calc (uniformWordMeasure n 3 (by decide)).real (⋃ t ∈ T, Bad t)
        _ ≤ ∑ t ∈ T, (uniformWordMeasure n 3 (by decide)).real (Bad t) :=
            measureReal_biUnion_finset_le T Bad
        _ ≤ ∑ _t ∈ T, Real.exp (-κ * (m : ℝ)) := Finset.sum_le_sum hsingle
        _ = (T.card : ℝ) * Real.exp (-κ * (m : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ Real.exp (-c * (n : ℝ)) := by
            have hlt_ms : (n : ℝ) < ((m : ℝ) + 1) * (s : ℝ) := by
              exact_mod_cast (Nat.lt_mul_div_succ n hs).trans_eq (mul_comm _ _)
            have hm_ge : (n : ℝ) / (s : ℝ) - 1 ≤ (m : ℝ) := by
              have hdiv : (n : ℝ) / (s : ℝ) < (m : ℝ) + 1 := (div_lt_iff₀ hs_pos).mpr hlt_ms
              linarith
            have hneg_m : -κ * (m : ℝ) ≤ κ - (κ / (s : ℝ)) * (n : ℝ) := by
              have hmul := mul_le_mul_of_nonneg_left hm_ge hκ_pos.le
              linarith [show κ * ((n : ℝ) / (s : ℝ) - 1) = (κ / (s : ℝ)) * (n : ℝ) - κ by ring]
            have hexp_m : Real.exp (-κ * (m : ℝ)) ≤
                Real.exp κ * Real.exp (-(κ / (s : ℝ)) * (n : ℝ)) := by
              rw [← Real.exp_add]
              exact Real.exp_le_exp.mpr (by linarith)
            have h2c : -(κ / (s : ℝ)) * (n : ℝ) = -2 * c * (n : ℝ) := by
              dsimp only [c]; field_simp [hs_pos.ne']
            calc (T.card : ℝ) * Real.exp (-κ * (m : ℝ))
              _ ≤ (T.card : ℝ) * (Real.exp κ * Real.exp (-(κ / (s : ℝ)) * (n : ℝ))) :=
                  mul_le_mul_of_nonneg_left hexp_m (Nat.cast_nonneg _)
              _ = ((T.card : ℝ) * Real.exp κ) * Real.exp (-2 * c * (n : ℝ)) := by
                  rw [h2c]; ring
              _ ≤ Real.exp (c * (n : ℝ)) * Real.exp (-2 * c * (n : ℝ)) :=
                  mul_le_mul_of_nonneg_right hn_exp' (Real.exp_pos _).le
              _ = Real.exp (-c * (n : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
    have hcompl := measureReal_compl (μ := uniformWordMeasure n 3 (by decide))
      (MeasurableSet.of_discrete (s := Good))
    have huniv : (uniformWordMeasure n 3 (by decide)).real Set.univ = 1 := by
      simp [measureReal_def]
    have hmono : (uniformWordMeasure n 3 (by decide)).real Goodᶜ ≤
        (uniformWordMeasure n 3 (by decide)).real (⋃ t ∈ T, Bad t) :=
      measureReal_mono hsub (measure_ne_top _ _)
    linarith
  · refine ⟨1, one_pos, Filter.Eventually.of_forall fun n ↦ ?_⟩
    have : IsProbabilityMeasure (uniformWordMeasure n 3 (by decide)) :=
      isProbabilityMeasure_uniformWordMeasure (by decide)
    have hc0_le : c₀ ≤ 0 := le_of_not_gt hc₀_pos
    have huniv : {w : Fin n → Fin 3 | c₀ * (n : ℝ) ≤ (maxTwinLen 2 w : ℝ)} = Set.univ := by
      ext w
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      exact (mul_nonpos_of_nonpos_of_nonneg hc0_le (Nat.cast_nonneg n)).trans (Nat.cast_nonneg _)
    have hprob : (uniformWordMeasure n 3 (by decide)).real Set.univ = 1 := by
      simp [measureReal_def]
    rw [huniv, hprob]
    linarith [Real.exp_pos (-1 * (n : ℝ))]

/-- **Paper form of Theorem 1.1**:
under the same density hypothesis `hc₀`, there exists `c > 0` such that eventually
`1 - exp(-c * n / log n) ≤ P(t(W_3(n)) ≥ c₀ * n)`. -/
theorem uniformWordMeasure_ternary_block_exp_div_log (s : ℕ) (hs : 0 < s) (c₀ : ℝ)
    (hc₀ : c₀ < (∑ t ∈ Finset.Icc 1 (s / 2), (t : ℝ) * (exactTwinCount s t : ℝ)) /
      ((s : ℝ) * (3 : ℝ) ^ s)) :
    ∃ c > (0 : ℝ), ∀ᶠ n : ℕ in Filter.atTop,
      1 - Real.exp (-c * (n : ℝ) / Real.log (n : ℝ)) ≤
        (uniformWordMeasure n 3 (by decide)).real
          {w : Fin n → Fin 3 | c₀ * (n : ℝ) ≤ (maxTwinLen 2 w : ℝ)} := by
  obtain ⟨c, hc, hev⟩ := uniformWordMeasure_ternary_block_exp s hs c₀ hc₀
  have hlog : ∀ᶠ n : ℕ in Filter.atTop, 1 ≤ Real.log (n : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1
  refine ⟨c, hc, ?_⟩
  filter_upwards [hev, hlog] with n hn hlog1
  have hdiv : c * (n : ℝ) / Real.log (n : ℝ) ≤ c * (n : ℝ) :=
    div_le_self (by positivity) hlog1
  have hexp : Real.exp (-c * (n : ℝ)) ≤ Real.exp (-c * (n : ℝ) / Real.log (n : ℝ)) := by
    refine Real.exp_le_exp.mpr ?_
    have heq : -c * (n : ℝ) / Real.log (n : ℝ) = -(c * (n : ℝ) / Real.log (n : ℝ)) := by ring
    linarith
  linarith

/-- **`o(n^(-k/2))` decay form of Theorem 1.1**:
under `hc₀`, for every `k : ℕ`, `1 - P(t(W_3(n)) ≥ c₀ * n) = o(n^(-k/2))`. -/
theorem uniformWordMeasure_ternary_block_isLittleO (s : ℕ) (hs : 0 < s) (c₀ : ℝ)
    (hc₀ : c₀ < (∑ t ∈ Finset.Icc 1 (s / 2), (t : ℝ) * (exactTwinCount s t : ℝ)) /
      ((s : ℝ) * (3 : ℝ) ^ s)) (k : ℕ) :
    (fun n : ℕ ↦ 1 - (uniformWordMeasure n 3 (by decide)).real
      {w : Fin n → Fin 3 | c₀ * (n : ℝ) ≤ (maxTwinLen 2 w : ℝ)}) =o[Filter.atTop]
      fun n : ℕ ↦ (n : ℝ) ^ (-(k : ℝ) / 2) := by
  obtain ⟨c, hc, hev⟩ := uniformWordMeasure_ternary_block_exp s hs c₀ hc₀
  have hbig :
      (fun n : ℕ ↦ 1 - (uniformWordMeasure n 3 (by decide)).real
        {w : Fin n → Fin 3 | c₀ * (n : ℝ) ≤ (maxTwinLen 2 w : ℝ)}) =O[Filter.atTop]
        fun n : ℕ ↦ Real.exp (-c * (n : ℝ)) := by
    refine Asymptotics.IsBigO.of_bound 1 ?_
    filter_upwards [hev] with n hn
    have : IsProbabilityMeasure (uniformWordMeasure n 3 (by decide)) :=
      isProbabilityMeasure_uniformWordMeasure (by decide)
    rw [Real.norm_of_nonneg (sub_nonneg.mpr measureReal_le_one),
      Real.norm_of_nonneg (Real.exp_pos _).le, one_mul]
    linarith
  have hlo : (fun n : ℕ ↦ Real.exp (-c * (n : ℝ))) =o[Filter.atTop]
      fun n : ℕ ↦ (n : ℝ) ^ (-(k : ℝ) / 2) :=
    (isLittleO_exp_neg_mul_rpow_atTop hc (-(k : ℝ) / 2)).comp_tendsto tendsto_natCast_atTop_atTop
  exact hbig.trans_isLittleO hlo

end TernaryBounds

end Papers.arxiv_2112_14197
