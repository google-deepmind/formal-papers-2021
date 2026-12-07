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
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Fintype.BigOperators
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Probability.Distributions.Binomial

/-!
# Interlacing Construction and High-Probability Bound for $r \ge k$

Formalization of Section 3.1 of Dudek–Grytczuk–Ruciński, *Long twins in
random words* (`arXiv:2112.14197v3`): deterministic interlacing Eq. `(3.1)`,
the binomial law of segment letter counts under `uniformWordMeasure`, and Lemma 3.1 with its
`o(n^(-k/2))` corollaries.

## Main declarations

- `segmentEmb`, `segmentWord`, `segmentWord_apply`: segment embeddings and subwords.
- `interlacingLen_mul_ge`, `hasRTwins_of_segment_letterCount_ge`, `interlacing_bound`,
  `interlacing_bound_le`: interlacing construction and Eq. `(3.1)`.
- `card_filter_letterCount_comp_eq`, `hasLaw_letterCount_subword_uniformWordMeasure`:
  exact fiber count and binomial distribution for subword letter counts.
- `measureReal_letterCount_subword_le`, `measureReal_exists_segment_letterCount_lt`:
  Chernoff and union-bound tail estimates across segments.
- `interwining_event_prob`, `interwining_asymptotic`, `interwining_isLittleO`,
  `interwining_linear_isLittleO`: Lemma 3.1 and corollaries.

## Source correspondence

- `main.tex` (`arXiv:2112.14197v3`), Section 3.1: Eq. `(3.1)` and Lemma 3.1.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2112_14197

open Finset MeasureTheory ProbabilityTheory Filter Asymptotics
open scoped ENNReal NNReal

/-! ### 1. Deterministic Interlacing Construction and Eq. `(3.1)` -/

section DeterministicInterlacing

/-- Order embedding of the `s`-th consecutive block of length `N` into `Fin (m * N)`. -/
def segmentEmb (m N : ℕ) (s : Fin m) : Fin N ↪o Fin (m * N) :=
  OrderEmbedding.ofStrictMono
    (fun i ↦ ⟨s.val * N + i.val, by
      have hs : s.val + 1 ≤ m := s.isLt
      have hi : i.val < N := i.isLt
      nlinarith⟩)
    (fun _ _ hij ↦ Nat.add_lt_add_left hij _)

@[simp]
lemma segmentEmb_val (m N : ℕ) (s : Fin m) (i : Fin N) :
    (segmentEmb m N s i).val = s.val * N + i.val := by
  rfl

/-- The `s`-th consecutive segment of length `N` in a word `w : Fin (m * N) → α`. -/
def segmentWord {m N : ℕ} {α : Type*} (w : Fin (m * N) → α) (s : Fin m) : Fin N → α :=
  w ∘ segmentEmb m N s

lemma segmentWord_def {m N : ℕ} {α : Type*} (w : Fin (m * N) → α) (s : Fin m) :
    segmentWord w s = w ∘ segmentEmb m N s := by
  rfl

@[simp]
lemma segmentWord_apply {m N : ℕ} {α : Type*} (w : Fin (m * N) → α) (s : Fin m) (i : Fin N) :
    segmentWord w s i = w (segmentEmb m N s i) := by
  rfl

lemma segmentWord_apply_mk {m N : ℕ} {α : Type*} (w : Fin (m * N) → α) (s : Fin m) (i : Fin N)
    (h : s.val * N + i.val < m * N) :
    segmentWord w s i = w ⟨s.val * N + i.val, h⟩ := by
  rfl

/-- Arithmetic core of Eq. `(3.1)`: for `k ≤ r` and `r ≤ m`, the `r` interlaced twins of length
`(m - r + 1) / r * k + min k ((m - r + 1) % r)` cover at least `(m - r + 1) * k` blocks. -/
theorem interlacingLen_mul_ge {m r k : ℕ} (hkr : k ≤ r) (_hrm : r ≤ m) :
    (m - r + 1) * k ≤ r * ((m - r + 1) / r * k + min k ((m - r + 1) % r)) := by
  set d := m - r + 1
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · have : k = 0 := by omega
    subst this; simp
  have hdiv : d = r * (d / r) + d % r := (Nat.div_add_mod d r).symm
  have hmod : d % r < r := Nat.mod_lt d hr
  have hmin : (d % r) * k ≤ r * min k (d % r) := by
    rcases le_or_gt k (d % r) with hkd | hdk
    · rw [min_eq_left hkd]; exact Nat.mul_le_mul_right k hmod.le
    · rw [min_eq_right hdk.le, mul_comm r (d % r)]; exact Nat.mul_le_mul_left (d % r) hkr
  calc
    d * k = (r * (d / r) + d % r) * k := by rw [← hdiv]
    _ = r * (d / r * k) + (d % r) * k := by ring
    _ ≤ r * (d / r * k) + r * min k (d % r) := Nat.add_le_add_left hmin _
    _ = r * (d / r * k + min k (d % r)) := by ring

private lemma mod_mul_eq_inj {a b q₁ q₂ r : ℕ} (ha : a < r) (hb : b < r)
    (h : a + q₁ * r = b + q₂ * r) : a = b ∧ q₁ = q₂ := by
  have hq : q₁ = q₂ := by
    rcases lt_trichotomy q₁ q₂ with hlt | heq | hgt
    · have : (q₁ + 1) * r ≤ q₂ * r := Nat.mul_le_mul_right r hlt
      nlinarith
    · exact heq
    · have : (q₂ + 1) * r ≤ q₁ * r := Nat.mul_le_mul_right r hgt
      nlinarith
  exact ⟨by rw [hq] at h; omega, hq⟩

private lemma segment_index_inj {m N : ℕ} {s₁ s₂ : Fin m} {i₁ i₂ : Fin N}
    (h : segmentEmb m N s₁ i₁ = segmentEmb m N s₂ i₂) : s₁ = s₂ ∧ i₁ = i₂ := by
  have hval : i₁.val + s₁.val * N = i₂.val + s₂.val * N := by
    have hv := congrArg Fin.val h; simp only [segmentEmb_val] at hv; omega
  have ⟨hi, hs⟩ := mod_mul_eq_inj i₁.isLt i₂.isLt hval
  exact ⟨Fin.ext hs, Fin.ext hi⟩

private lemma segmentEmb_lt_of_lt {m N : ℕ} {s₁ s₂ : Fin m} (hs : s₁ < s₂)
    (i₁ i₂ : Fin N) : segmentEmb m N s₁ i₁ < segmentEmb m N s₂ i₂ := by
  change s₁.val * N + i₁.val < s₂.val * N + i₂.val
  have hi₁ : i₁.val < N := i₁.isLt
  have hs1 : s₁.val + 1 ≤ s₂.val := hs
  nlinarith

/-- **Deterministic interlacing construction**: if `1 ≤ k ≤ r ≤ m`, `1 ≤ N`, and every segment
`segmentWord w s` contains each letter `c : Fin k` at least `μ` times, then `w` contains
`r`-twins of length `((m - r + 1) / r * k + min k ((m - r + 1) % r)) * μ`. -/
theorem hasRTwins_of_segment_letterCount_ge {m N k r μ : ℕ} {w : Fin (m * N) → Fin k}
    (hk : 1 ≤ k) (hkr : k ≤ r) (hrm : r ≤ m) (_hN : 1 ≤ N)
    (hcount : ∀ (s : Fin m) (c : Fin k), μ ≤ letterCount (segmentWord w s) c) :
    HasRTwins r (((m - r + 1) / r * k + min k ((m - r + 1) % r)) * μ) w := by
  rcases Nat.eq_zero_or_pos μ with rfl | hμ
  · simp
  set d := m - r + 1
  set L₀ := d / r * k + min k (d % r)
  let segIdx (b : Fin r) (u : Fin L₀) : Fin m :=
    ⟨b.val + (u.val / k) * r + u.val % k, by
      have hk0 : 0 < k := hk
      have hb : b.val < r := b.isLt
      have hc : u.val % k < k := Nat.mod_lt u.val hk0
      have hdiv : u.val = (u.val / k) * k + u.val % k := by
        rw [mul_comm]; exact (Nat.div_add_mod u.val k).symm
      have hu : u.val < L₀ := u.isLt
      have hmin_le : min k (d % r) ≤ k := min_le_left _ _
      have hL₀ : L₀ ≤ (d / r + 1) * k := by dsimp [L₀]; nlinarith
      have hq_le : u.val / k ≤ d / r := by
        have hlt : (u.val / k) * k < (d / r + 1) * k := by
          have := lt_of_lt_of_le hu hL₀; omega
        exact Nat.lt_succ_iff.mp ((Nat.mul_lt_mul_right hk0).mp hlt)
      have hd_def : d = m - r + 1 := rfl
      have hr0 : 0 < r := lt_of_lt_of_le hk0 hkr
      have hd_eq : d = (d / r) * r + d % r := by
        rw [mul_comm]; exact (Nat.div_add_mod d r).symm
      rcases lt_or_eq_of_le hq_le with hq_lt | hq_eq
      · have hqr : (u.val / k) * r + r ≤ (d / r) * r := by
          linarith [Nat.mul_le_mul_right r hq_lt,
            show (u.val / k + 1) * r = (u.val / k) * r + r by ring]
        have : u.val % k < r := lt_of_lt_of_le hc hkr
        omega
      · have hmod_lt : u.val % k < min k (d % r) := by
          have hu' : u.val < d / r * k + min k (d % r) := hu
          rw [hdiv, hq_eq] at hu'; omega
        have hc_lt : u.val % k < d % r := lt_of_lt_of_le hmod_lt (min_le_right _ _)
        rw [hq_eq]; omega⟩
  let letIdx (u : Fin L₀) : Fin k := ⟨u.val % k, Nat.mod_lt u.val hk⟩
  let occ (s : Fin m) (c : Fin k) : Finset (Fin N) :=
    Finset.univ.filter fun i ↦ segmentWord w s i = c
  have hocc : ∀ s c, μ ≤ (occ s c).card := fun s c ↦ by
    have h := hcount s c; rwa [letterCount_def] at h
  let posUJ (b : Fin r) (u : Fin L₀) (j : Fin μ) : Fin (m * N) :=
    segmentEmb m N (segIdx b u) ((occ (segIdx b u) (letIdx u)).orderEmbOfCardLe (hocc _ _) j)
  let embFun (b : Fin r) (idx : Fin (L₀ * μ)) : Fin (m * N) :=
    posUJ b ⟨idx.val / μ, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq idx.isLt (mul_comm L₀ μ))⟩
      ⟨idx.val % μ, Nat.mod_lt idx.val hμ⟩
  have hmono_same : ∀ (b : Fin r) {u₁ u₂ : Fin L₀} (_hu : u₁ = u₂) {j₁ j₂ : Fin μ}
      (hj : j₁ < j₂), posUJ b u₁ j₁ < posUJ b u₂ j₂ := by
    rintro b u₁ _ rfl j₁ j₂ hj
    exact (segmentEmb m N (segIdx b u₁)).strictMono
      (((occ (segIdx b u₁) (letIdx u₁)).orderEmbOfCardLe (hocc _ _)).strictMono hj)
  have hmono : ∀ b : Fin r, StrictMono (embFun b) := by
    intro b idx₁ idx₂ hlt
    dsimp only [embFun]
    set u₁ : Fin L₀ :=
      ⟨idx₁.val / μ, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq idx₁.isLt (mul_comm L₀ μ))⟩
    set u₂ : Fin L₀ :=
      ⟨idx₂.val / μ, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq idx₂.isLt (mul_comm L₀ μ))⟩
    have hu_le : u₁ ≤ u₂ := Nat.div_le_div_right hlt.le
    rcases lt_or_eq_of_le hu_le with hu_lt | hu_eq
    · refine segmentEmb_lt_of_lt ?_ _ _
      change b.val + (u₁.val / k) * r + u₁.val % k < b.val + (u₂.val / k) * r + u₂.val % k
      have hq_le : u₁.val / k ≤ u₂.val / k := Nat.div_le_div_right hu_lt.le
      rcases lt_or_eq_of_le hq_le with hq_lt | hq_eq
      · have hc₁ : u₁.val % k < r := lt_of_lt_of_le (Nat.mod_lt u₁.val hk) hkr
        have hqr : (u₁.val / k) * r + r ≤ (u₂.val / k) * r := by
          linarith [Nat.mul_le_mul_right r hq_lt,
            show (u₁.val / k + 1) * r = (u₁.val / k) * r + r by ring]
        omega
      · have h1 := (Nat.div_add_mod u₁.val k).symm
        have h2 := (Nat.div_add_mod u₂.val k).symm
        have huv : u₁.val < u₂.val := hu_lt
        rw [hq_eq] at h1 ⊢; omega
    · have hj_lt : (⟨idx₁.val % μ, Nat.mod_lt idx₁.val hμ⟩ : Fin μ) <
          ⟨idx₂.val % μ, Nat.mod_lt idx₂.val hμ⟩ := by
        change idx₁.val % μ < idx₂.val % μ
        have hu_val : idx₁.val / μ = idx₂.val / μ := congrArg Fin.val hu_eq
        have h1 := (Nat.div_add_mod idx₁.val μ).symm
        have h2 := (Nat.div_add_mod idx₂.val μ).symm
        have hidx : idx₁.val < idx₂.val := hlt
        rw [hu_val] at h1; omega
      exact hmono_same b hu_eq hj_lt
  have hlet : ∀ b idx,
      w (embFun b idx) =
        letIdx ⟨idx.val / μ, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq idx.isLt (mul_comm L₀ μ))⟩ := by
    intro b idx
    dsimp only [embFun, posUJ]
    exact (Finset.mem_filter.mp (Finset.orderEmbOfCardLe_mem _ (hocc _ _) _)).2
  rw [hasRTwins_def]
  refine ⟨{
    emb := fun b ↦ OrderEmbedding.ofStrictMono (embFun b) (hmono b)
    disjoint := fun b₁ b₂ hab ↦ ?_
    agree := fun b₁ b₂ idx ↦ by
      simp only [OrderEmbedding.coe_ofStrictMono]; rw [hlet b₁ idx, hlet b₂ idx]
  }⟩
  change Disjoint (Set.range (OrderEmbedding.ofStrictMono (embFun b₁) (hmono b₁)))
    (Set.range (OrderEmbedding.ofStrictMono (embFun b₂) (hmono b₂)))
  rw [Set.disjoint_left]
  rintro x ⟨idx₁, rfl⟩ ⟨idx₂, hidx⟩
  simp only [OrderEmbedding.coe_ofStrictMono] at hidx
  have hlet_eq :
      letIdx ⟨idx₁.val / μ, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq idx₁.isLt (mul_comm L₀ μ))⟩ =
      letIdx ⟨idx₂.val / μ, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq idx₂.isLt (mul_comm L₀ μ))⟩ := by
    rw [← hlet b₁ idx₁, ← hlet b₂ idx₂, hidx]
  have hc_eq : (idx₁.val / μ) % k = (idx₂.val / μ) % k := congrArg Fin.val hlet_eq
  have hs_val := congrArg Fin.val (segment_index_inj hidx.symm).1
  have hmod_eq : b₁.val + ((idx₁.val / μ) / k) * r = b₂.val + ((idx₂.val / μ) / k) * r := by
    dsimp [segIdx] at hs_val; omega
  exact hab (Fin.ext (mod_mul_eq_inj b₁.isLt b₂.isLt hmod_eq).1)

/-- **Equation `(3.1)`**: under the segment letter-count assumption `hcount`,
`(m - r + 1) * k * μ ≤ r * maxTwinLen r w`. -/
theorem interlacing_bound {m N k r μ : ℕ} {w : Fin (m * N) → Fin k}
    (hk : 1 ≤ k) (hkr : k ≤ r) (hrm : r ≤ m) (hN : 1 ≤ N)
    (hcount : ∀ (s : Fin m) (c : Fin k), μ ≤ letterCount (segmentWord w s) c) :
    (m - r + 1) * k * μ ≤ r * maxTwinLen r w := by
  have hr : 1 ≤ r := le_trans hk hkr
  have hlen : ((m - r + 1) / r * k + min k ((m - r + 1) % r)) * μ ≤ maxTwinLen r w :=
    le_maxTwinLen hr (hasRTwins_of_segment_letterCount_ge hk hkr hrm hN hcount)
  calc
    (m - r + 1) * k * μ
      ≤ (r * ((m - r + 1) / r * k + min k ((m - r + 1) % r))) * μ :=
        Nat.mul_le_mul_right μ (interlacingLen_mul_ge hkr hrm)
    _ = r * (((m - r + 1) / r * k + min k ((m - r + 1) % r)) * μ) := by ring
    _ ≤ r * maxTwinLen r w := Nat.mul_le_mul_left r hlen

/-- **Equation `(3.1)` on a prefix `m * N ≤ n`**: applies `interlacing_bound` to the prefix
`w ∘ Fin.castLE hmn` and lifts `HasRTwins` along `Fin.castLEOrderEmb hmn`. -/
theorem interlacing_bound_le {m N n k r μ : ℕ} {w : Fin n → Fin k}
    (hk : 1 ≤ k) (hkr : k ≤ r) (hrm : r ≤ m) (hN : 1 ≤ N) (hmn : m * N ≤ n)
    (hcount : ∀ (s : Fin m) (c : Fin k), μ ≤ letterCount (segmentWord (w ∘ Fin.castLE hmn) s) c) :
    (m - r + 1) * k * μ ≤ r * maxTwinLen r w :=
  le_trans (interlacing_bound hk hkr hrm hN hcount)
    (Nat.mul_le_mul_left r
      (maxTwinLen_le_maxTwinLen_of_comp (le_trans hk hkr) (Fin.castLEOrderEmb hmn)))

end DeterministicInterlacing

/-! ### 2. Segment Letter-Count Law and Lemma 3.1 -/

section SegmentLetterCountLaw

/-- Exact fiber count for subword letter counts over `Fin n → Fin k`:
for any injective `e : Fin N ↪ Fin n`, `c : Fin k`, and `j : ℕ`, the number of words
`w : Fin n → Fin k` with `letterCount (w ∘ e) c = j` is
`N.choose j * (k - 1) ^ (N - j) * k ^ (n - N)`. -/
theorem card_filter_letterCount_comp_eq {n N k : ℕ} (e : Fin N ↪ Fin n) (c : Fin k) (j : ℕ) :
    (Finset.univ.filter fun w : Fin n → Fin k ↦ letterCount (w ∘ e) c = j).card =
      N.choose j * (k - 1) ^ (N - j) * k ^ (n - N) := by
  classical
  let posSet (w : Fin n → Fin k) : Finset (Fin N) := Finset.univ.filter fun i ↦ w (e i) = c
  let F (J : Finset (Fin N)) : Finset (Fin n → Fin k) :=
    Finset.univ.filter fun w ↦ posSet w = J
  let S : Finset (Finset (Fin N)) := Finset.univ.powersetCard j
  have hpart :
      (Finset.univ.filter fun w : Fin n → Fin k ↦ letterCount (w ∘ e) c = j) =
        S.biUnion F := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_powersetCard, Finset.subset_univ, S, F, letterCount_def]
    exact ⟨fun hw ↦ ⟨posSet w, hw, rfl⟩,
      fun ⟨J, hJ, hw⟩ ↦ by change (posSet w).card = j; rw [hw]; exact hJ⟩
  have hdisj : (S : Set (Finset (Fin N))).PairwiseDisjoint F := by
    intro J₁ _ J₂ _ hne
    change Disjoint (F J₁) (F J₂)
    rw [Finset.disjoint_left]
    intro w hw₁ hw₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, F] at hw₁ hw₂
    exact hne (hw₁.symm.trans hw₂)
  have hcard_F : ∀ J ∈ S, (F J).card = (k - 1) ^ (N - j) * k ^ (n - N) := by
    intro J hJ
    have hJcard : J.card = j := (Finset.mem_powersetCard.mp hJ).2
    let equiv : {w : Fin n → Fin k // w ∈ F J} ≃
        ({i : Fin N // i ∉ J} → {x : Fin k // x ≠ c}) ×
        ({x : Fin n // x ∉ Set.range e} → Fin k) :=
      { toFun := fun ⟨w, hw⟩ ↦
          have hwJ : posSet w = J := (Finset.mem_filter.mp hw).2
          (fun ⟨i, hi⟩ ↦ ⟨w (e i), by simpa [posSet, ← hwJ] using hi⟩,
           fun ⟨x, _⟩ ↦ w x)
        invFun := fun ⟨f₁, f₂⟩ ↦
          let w : Fin n → Fin k := fun x ↦
            if hx : x ∈ Set.range e then
              let i := Classical.choose hx
              if hi : i ∈ J then c else (f₁ ⟨i, hi⟩).1
            else f₂ ⟨x, hx⟩
          ⟨w, by
            rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩; ext i
            have hxi : e i ∈ Set.range e := ⟨i, rfl⟩
            have hch : Classical.choose hxi = i := e.injective (Classical.choose_spec hxi)
            simp only [posSet, Finset.mem_filter, Finset.mem_univ, true_and, w,
              dite_eq_left hxi, hch]
            split_ifs with hi
            · simp [hi]
            · exact iff_of_false (f₁ ⟨i, hi⟩).2 hi⟩
        left_inv := fun ⟨w, hw⟩ ↦ by
          have hwJ : posSet w = J := (Finset.mem_filter.mp hw).2
          apply Subtype.ext; funext x; dsimp only
          split_ifs with hx hi
          · have hmem : Classical.choose hx ∈ posSet w := by simpa [hwJ] using hi
            rw [← Classical.choose_spec hx]
            exact ((Finset.mem_filter.mp hmem).2).symm
          · rw [Classical.choose_spec hx]
          · rfl
        right_inv := fun ⟨f₁, f₂⟩ ↦ by
          ext x
          · have hxi : e x.1 ∈ Set.range e := ⟨x.1, rfl⟩
            simp only [dite_eq_left hxi, e.injective (Classical.choose_spec hxi),
              dite_eq_right x.2]
          · simp only [dite_eq_right x.2] }
    rw [← Fintype.card_coe (F J), Fintype.card_congr equiv, Fintype.card_prod,
      Fintype.card_fun, Fintype.card_fun, Fintype.card_fin]
    have hc1 : Fintype.card {i : Fin N // i ∉ J} = N - j := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin]; simp [hJcard]
    have hc2 : Fintype.card {x : Fin k // x ≠ c} = k - 1 := by
      rw [Fintype.card_subtype_compl (fun x : Fin k ↦ x = c), Fintype.card_fin,
        show Fintype.card {x : Fin k // x = c} = 1 from Fintype.card_unique]
    have hc3 : Fintype.card {x : Fin n // x ∉ Set.range e} = n - N := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Set.card_range_of_injective e.injective,
        Fintype.card_fin]
    rw [hc1, hc2, hc3]
  rw [hpart, Finset.card_biUnion hdisj, Finset.sum_congr rfl hcard_F, Finset.sum_const,
    show S.card = N.choose j by simp [S, Finset.card_powersetCard], smul_eq_mul, mul_assoc]

/-- Under `uniformWordMeasure n k hk`, the count of letter `c` along any injective embedding
`e : Fin N ↪ Fin n` has binomial law `Bin(N, 1/k)`. -/
theorem hasLaw_letterCount_subword_uniformWordMeasure {n N k : ℕ} (hk : 1 ≤ k)
    (e : Fin N ↪ Fin n) (c : Fin k) :
    HasLaw (fun w : Fin n → Fin k ↦ letterCount (w ∘ e) c)
      Bin(N, ⟨(k : ℝ)⁻¹, inv_nonneg.mpr (Nat.cast_nonneg k),
        inv_le_one_of_one_le₀ (by exact_mod_cast hk)⟩)
      (uniformWordMeasure n k hk) := by
  refine ⟨Measurable.of_discrete.aemeasurable, Measure.ext_of_singleton fun j ↦ ?_⟩
  rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton j), binomial_singleton]
  let S : Finset (Fin n → Fin k) :=
    Finset.univ.filter fun w : Fin n → Fin k ↦ letterCount (w ∘ e) c = j
  have hpre : ((fun w : Fin n → Fin k ↦ letterCount (w ∘ e) c) ⁻¹' {j}) = (S : Set _) := by
    ext w; simp [S]
  have hunion : (S : Set (Fin n → Fin k)) = ⋃ w ∈ S, ({w} : Set _) := by ext w; simp
  rw [hpre, hunion, measure_biUnion_finset (fun _ _ _ _ h ↦ Set.disjoint_singleton.mpr h)
    (fun w _ ↦ measurableSet_singleton w)]
  rw [Finset.sum_congr rfl (fun w _ ↦ uniformWordMeasure_singleton hk w), Finset.sum_const,
    nsmul_eq_mul, card_filter_letterCount_comp_eq e c j]
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hkpos : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  have hNn : N ≤ n := by simpa [Fintype.card_fin] using Fintype.card_le_of_embedding e
  rcases lt_or_ge N j with hNj | hjN
  · simp [Nat.choose_eq_zero_of_lt hNj]
  · have hreal :
        (((N.choose j * (k - 1) ^ (N - j) * k ^ (n - N) : ℕ) : ℝ) / ((k ^ n : ℕ) : ℝ)) =
          (N.choose j : ℝ) * (k : ℝ)⁻¹ ^ j * (1 - (k : ℝ)⁻¹) ^ (N - j) := by
      have hksub : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by simp [Nat.cast_sub hk]
      have h1k : (1 - (k : ℝ)⁻¹) = ((k : ℝ) - 1) / (k : ℝ) := by field_simp [hk0]
      push_cast; rw [hksub, h1k, div_pow, inv_pow]
      calc
        (N.choose j : ℝ) * ((k : ℝ) - 1) ^ (N - j) * (k : ℝ) ^ (n - N) / (k : ℝ) ^ n
          = (N.choose j : ℝ) * ((k : ℝ) - 1) ^ (N - j) * (k : ℝ) ^ (n - N) /
              ((k : ℝ) ^ j * (k : ℝ) ^ (N - j) * (k : ℝ) ^ (n - N)) := by
            rw [← pow_add, ← pow_add, Nat.add_sub_of_le hjN, Nat.add_sub_of_le hNn]
        _ = (N.choose j : ℝ) * ((k : ℝ) ^ j)⁻¹ *
              (((k : ℝ) - 1) ^ (N - j) / (k : ℝ) ^ (N - j)) := by
            field_simp [hk0]
    rw [← hreal, div_eq_mul_inv, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
      ENNReal.ofReal_inv_of_pos (by exact_mod_cast pow_pos hkpos n), ENNReal.ofReal_natCast]

/-- Single-segment lower-tail Chernoff bound for subword letter counts in `W_k(n)`. -/
lemma measureReal_letterCount_subword_le {n N k : ℕ} (hk : 1 ≤ k) (e : Fin N ↪ Fin n)
    (c : Fin k) {δ : ℝ} (hδ : 0 ≤ δ) :
    (uniformWordMeasure n k hk).real
        {w : Fin n → Fin k | (letterCount (w ∘ e) c : ℝ) ≤ (1 - δ) * ((k : ℝ)⁻¹ * N)} ≤
      Real.exp (-((k : ℝ)⁻¹ * N) * δ ^ 2 / 2) :=
  measureReal_le_one_sub_mul_le_exp_of_hasLaw_binomial
    (hasLaw_letterCount_subword_uniformWordMeasure hk e c) hδ

/-- Union bound over `m = ⌊n / ⌈n^(2/3)⌉⌋` segments and `k` letters: for every `n ≥ 1` and
`k ≥ 1`, the probability that some segment fails the lower-tail count threshold
`(1 - ε) * (N / k)` is at most `k * n^(-k + 1/3)`. -/
theorem measureReal_exists_segment_letterCount_lt {n k : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    let N := Nat.ceil ((n : ℝ) ^ (2 / 3 : ℝ))
    let m := n / N
    let ε := (k : ℝ) * (n : ℝ) ^ (-1 / 3 : ℝ) * Real.sqrt (2 * Real.log n)
    let hmn : m * N ≤ n := Nat.div_mul_le_self n N
    (uniformWordMeasure n k hk).real
        {w : Fin n → Fin k | ∃ (s : Fin m) (c : Fin k),
          (letterCount (segmentWord (w ∘ Fin.castLE hmn) s) c : ℝ) ≤
            (1 - ε) * ((k : ℝ)⁻¹ * N)} ≤
      (k : ℝ) * (n : ℝ) ^ (-(k : ℝ) + 1 / 3) := by
  intro N m ε hmn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hlog_nn : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
  have hε_nn : 0 ≤ ε := by dsimp [ε]; positivity
  have hN_ge : (n : ℝ) ^ (2 / 3 : ℝ) ≤ (N : ℝ) := Nat.le_ceil _
  have hN_pos : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le (Real.rpow_pos_of_pos hn_pos _) hN_ge
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN_prod : 1 ≤ (N : ℝ) * (n : ℝ) ^ (-2 / 3 : ℝ) := by
    have hrp : (n : ℝ) ^ (2 / 3 : ℝ) * (n : ℝ) ^ (-2 / 3 : ℝ) = 1 := by
      rw [← Real.rpow_add hn_pos]; norm_num
    exact hrp.symm.trans_le (mul_le_mul_of_nonneg_right hN_ge (Real.rpow_nonneg hn_pos.le _))
  have hexp_bound : (k : ℝ) * Real.log n ≤ ((k : ℝ)⁻¹ * (N : ℝ)) * ε ^ 2 / 2 := by
    have hpow_sq : ((n : ℝ) ^ (-1 / 3 : ℝ)) ^ 2 = (n : ℝ) ^ (-2 / 3 : ℝ) := by
      rw [← Real.rpow_natCast ((n : ℝ) ^ (-1 / 3 : ℝ)) 2, ← Real.rpow_mul hn_pos.le]; norm_num
    have halg : ((k : ℝ)⁻¹ * (N : ℝ)) * ε ^ 2 / 2 =
        (k : ℝ) * ((N : ℝ) * (n : ℝ) ^ (-2 / 3 : ℝ)) * Real.log n := by
      dsimp only [ε]
      rw [mul_pow, mul_pow, hpow_sq, Real.sq_sqrt (by positivity)]
      field_simp [hk0]
    rw [halg]
    nlinarith [mul_nonneg (Nat.cast_nonneg k) hlog_nn]
  have hsingle : ∀ (s : Fin m) (c : Fin k),
      (uniformWordMeasure n k hk).real
          {w : Fin n → Fin k | (letterCount (segmentWord (w ∘ Fin.castLE hmn) s) c : ℝ) ≤
            (1 - ε) * ((k : ℝ)⁻¹ * N)} ≤ (n : ℝ) ^ (-(k : ℝ)) := fun s c ↦ by
    have hch := measureReal_letterCount_subword_le hk
      ((segmentEmb m N s).trans (Fin.castLEOrderEmb hmn)).toEmbedding c hε_nn
    refine hch.trans ?_
    rw [Real.rpow_def_of_pos hn_pos, mul_comm (Real.log n) (-(k : ℝ))]
    exact Real.exp_le_exp.mpr (by linarith)
  have hunion :
      {w : Fin n → Fin k | ∃ (s : Fin m) (c : Fin k),
        (letterCount (segmentWord (w ∘ Fin.castLE hmn) s) c : ℝ) ≤
          (1 - ε) * ((k : ℝ)⁻¹ * N)} =
        ⋃ p ∈ (Finset.univ : Finset (Fin m × Fin k)),
          {w : Fin n → Fin k |
            (letterCount (segmentWord (w ∘ Fin.castLE hmn) p.1) p.2 : ℝ) ≤
              (1 - ε) * ((k : ℝ)⁻¹ * N)} := by
    ext w; simp
  rw [hunion]
  calc
    (uniformWordMeasure n k hk).real (⋃ p ∈ (Finset.univ : Finset (Fin m × Fin k)), _)
      ≤ ∑ p ∈ (Finset.univ : Finset (Fin m × Fin k)),
          (uniformWordMeasure n k hk).real
            {w : Fin n → Fin k |
              (letterCount (segmentWord (w ∘ Fin.castLE hmn) p.1) p.2 : ℝ) ≤
                (1 - ε) * ((k : ℝ)⁻¹ * N)} :=
        measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _p ∈ (Finset.univ : Finset (Fin m × Fin k)), (n : ℝ) ^ (-(k : ℝ)) :=
        Finset.sum_le_sum fun p _ ↦ hsingle p.1 p.2
    _ = ((m * k : ℕ) : ℝ) * (n : ℝ) ^ (-(k : ℝ)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
          Fintype.card_fin, nsmul_eq_mul]
    _ ≤ (k : ℝ) * (n : ℝ) ^ (-(k : ℝ) + 1 / 3) := by
        have hm_le : (m : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) := by
          have hdiv := div_le_div_of_nonneg_left hn_pos.le (Real.rpow_pos_of_pos hn_pos _) hN_ge
          have hrp : (n : ℝ) / (n : ℝ) ^ (2 / 3 : ℝ) = (n : ℝ) ^ (1 / 3 : ℝ) := by
            calc (n : ℝ) / (n : ℝ) ^ (2 / 3 : ℝ)
              _ = (n : ℝ) ^ (1 : ℝ) / (n : ℝ) ^ (2 / 3 : ℝ) := by rw [Real.rpow_one]
              _ = (n : ℝ) ^ ((1 : ℝ) - 2 / 3) := (Real.rpow_sub hn_pos _ _).symm
              _ = (n : ℝ) ^ (1 / 3 : ℝ) := by norm_num
          exact ((le_div_iff₀ hN_pos).mpr (by exact_mod_cast hmn)).trans (hdiv.trans_eq hrp)
        have hkrp : 0 ≤ (k : ℝ) * (n : ℝ) ^ (-(k : ℝ)) :=
          mul_nonneg (Nat.cast_nonneg k) (Real.rpow_nonneg hn_pos.le (-(k : ℝ)))
        have hrp_add :
            (n : ℝ) ^ (1 / 3 : ℝ) * (n : ℝ) ^ (-(k : ℝ)) = (n : ℝ) ^ (-(k : ℝ) + 1 / 3) := by
          rw [← Real.rpow_add hn_pos, add_comm]
        rw [Nat.cast_mul]
        calc
          (m : ℝ) * (k : ℝ) * (n : ℝ) ^ (-(k : ℝ))
            = (m : ℝ) * ((k : ℝ) * (n : ℝ) ^ (-(k : ℝ))) := by ring
          _ ≤ (n : ℝ) ^ (1 / 3 : ℝ) * ((k : ℝ) * (n : ℝ) ^ (-(k : ℝ))) :=
              mul_le_mul_of_nonneg_right hm_le hkrp
          _ = (k : ℝ) * ((n : ℝ) ^ (1 / 3 : ℝ) * (n : ℝ) ^ (-(k : ℝ))) := by ring
          _ = (k : ℝ) * (n : ℝ) ^ (-(k : ℝ) + 1 / 3) := by rw [hrp_add]

private lemma eventually_interwining_event_prob {r k : ℕ} (hk : 1 ≤ k) (hkr : k ≤ r) :
    ∀ᶠ n : ℕ in Filter.atTop,
      1 - (k : ℝ) * (n : ℝ) ^ (-(k : ℝ) + 1 / 3) ≤
        (uniformWordMeasure n k hk).real
          {w : Fin n → Fin k |
            (n : ℝ) / r - 4 * (n : ℝ) ^ (2 / 3 : ℝ) * Real.sqrt (Real.log n) ≤
              (maxTwinLen r w : ℝ) ∧ (maxTwinLen r w : ℝ) ≤ (n : ℝ) / r} := by
  have h1 : ∀ᶠ n : ℕ in Filter.atTop, 1 ≤ n := eventually_ge_atTop 1
  have hlog : ∀ᶠ n : ℕ in Filter.atTop, 1 ≤ Real.log (n : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1
  have hr_div : ∀ᶠ n : ℕ in Filter.atTop, r ≤ n / Nat.ceil ((n : ℝ) ^ (2 / 3 : ℝ)) := by
    have htend : Filter.Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ) - 1)
        Filter.atTop Filter.atTop :=
      (((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp
        tendsto_natCast_atTop_atTop).const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2)).atTop_add
        (tendsto_const_nhds (x := (-1 : ℝ)))
    filter_upwards [h1, htend.eventually_gt_atTop (r : ℝ)] with n hn hbig
    set N := Nat.ceil ((n : ℝ) ^ (2 / 3 : ℝ))
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hpow_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ (2 / 3 : ℝ) :=
      Real.one_le_rpow (by exact_mod_cast hn) (by norm_num)
    have hN_le2 : (N : ℝ) ≤ 2 * (n : ℝ) ^ (2 / 3 : ℝ) := by
      linarith [Nat.ceil_lt_add_one (Real.rpow_nonneg hn_pos.le (2 / 3 : ℝ))]
    have hN_pos : 0 < N := Nat.ceil_pos.mpr (Real.rpow_pos_of_pos hn_pos _)
    have hdiv_lt : (n : ℝ) < ((n / N : ℕ) + 1) * (N : ℝ) := by
      exact_mod_cast (Nat.lt_mul_div_succ n hN_pos).trans_eq (mul_comm _ _)
    have hdiv_ge : (n : ℝ) / (N : ℝ) - 1 < ((n / N : ℕ) : ℝ) := by
      linarith [(div_lt_iff₀ (Nat.cast_pos.mpr hN_pos)).mpr hdiv_lt]
    have hfrac : (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ) ≤ (n : ℝ) / (N : ℝ) := by
      have hrp : (n : ℝ) / (2 * (n : ℝ) ^ (2 / 3 : ℝ)) = (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ) := by
        calc (n : ℝ) / (2 * (n : ℝ) ^ (2 / 3 : ℝ))
          _ = (1 / 2 : ℝ) * ((n : ℝ) ^ (1 : ℝ) / (n : ℝ) ^ (2 / 3 : ℝ)) := by
              rw [Real.rpow_one]; ring
          _ = (1 / 2 : ℝ) * (n : ℝ) ^ ((1 : ℝ) - 2 / 3) := by rw [← Real.rpow_sub hn_pos]
          _ = (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ) := by norm_num
      exact hrp.symm.trans_le (div_le_div_of_nonneg_left hn_pos.le (by positivity) hN_le2)
    exact_mod_cast (by linarith : (r : ℝ) < ((n / N : ℕ) : ℝ)).le
  filter_upwards [h1, hlog, hr_div] with n hn hlog1 hm_ge
  have : IsProbabilityMeasure (uniformWordMeasure n k hk) :=
    isProbabilityMeasure_uniformWordMeasure hk
  set N := Nat.ceil ((n : ℝ) ^ (2 / 3 : ℝ))
  set m := n / N
  set ε := (k : ℝ) * (n : ℝ) ^ (-1 / 3 : ℝ) * Real.sqrt (2 * Real.log n)
  have hmn : m * N ≤ n := Nat.div_mul_le_self n N
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hr : 1 ≤ r := le_trans hk hkr
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  have hN_posNat : 1 ≤ N := Nat.ceil_pos.mpr (Real.rpow_pos_of_pos hn_pos _)
  have hpow_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ (2 / 3 : ℝ) :=
    Real.one_le_rpow (by exact_mod_cast hn) (by norm_num)
  have hN_le2 : (N : ℝ) ≤ 2 * (n : ℝ) ^ (2 / 3 : ℝ) := by
    linarith [Nat.ceil_lt_add_one (Real.rpow_nonneg hn_pos.le (2 / 3 : ℝ))]
  let Good : Set (Fin n → Fin k) :=
    {w | (n : ℝ) / r - 4 * (n : ℝ) ^ (2 / 3 : ℝ) * Real.sqrt (Real.log n) ≤ (maxTwinLen r w : ℝ) ∧
      (maxTwinLen r w : ℝ) ≤ (n : ℝ) / r}
  let Bad : Set (Fin n → Fin k) :=
    {w | ∃ (s : Fin m) (c : Fin k),
      (letterCount (segmentWord (w ∘ Fin.castLE hmn) s) c : ℝ) ≤ (1 - ε) * ((k : ℝ)⁻¹ * N)}
  have hsub : Goodᶜ ⊆ Bad := by
    intro w hw_not
    by_contra hw_not_bad
    have hcountR : ∀ (s : Fin m) (c : Fin k),
        (1 - ε) * ((k : ℝ)⁻¹ * N) < (letterCount (segmentWord (w ∘ Fin.castLE hmn) s) c : ℝ) :=
      fun s c ↦ lt_of_not_ge fun hle ↦ hw_not_bad ⟨s, c, hle⟩
    set μ := Nat.ceil ((1 - ε) * ((k : ℝ)⁻¹ * N))
    have hboundNat := interlacing_bound_le hk hkr hm_ge hN_posNat hmn
      fun s c ↦ Nat.ceil_le.mpr (hcountR s c).le
    have hboundR : (((m : ℝ) - r + 1) * k) * (μ : ℝ) ≤ (r : ℝ) * (maxTwinLen r w : ℝ) := by
      have hcast : (((m - r + 1) * k * μ : ℕ) : ℝ) ≤ ((r * maxTwinLen r w : ℕ) : ℝ) := by
        exact_mod_cast hboundNat
      push_cast [Nat.cast_sub hm_ge] at hcast; linarith
    have hmk_nn : 0 ≤ ((m : ℝ) - r + 1) * (k : ℝ) := by
      have : (r : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge
      nlinarith [show (0 : ℝ) ≤ (k : ℝ) from Nat.cast_nonneg k]
    have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h1' : ((m : ℝ) - r + 1) * (N : ℝ) * (1 - ε) ≤ (r : ℝ) * (maxTwinLen r w : ℝ) := by
      have heq : (((m : ℝ) - r + 1) * (k : ℝ)) * ((1 - ε) * ((k : ℝ)⁻¹ * (N : ℝ))) =
          ((m : ℝ) - r + 1) * (N : ℝ) * (1 - ε) := by field_simp [hk0]
      exact heq ▸ (mul_le_mul_of_nonneg_left (Nat.le_ceil _) hmk_nn).trans hboundR
    have hε_nn : 0 ≤ ε := by dsimp [ε]; positivity
    have hrm_nn : 0 ≤ ((r : ℝ) - 1) * (N : ℝ) * ε := by
      have : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
      positivity
    have hdiv_lt : (n : ℝ) < ((m : ℝ) + 1) * (N : ℝ) := by
      exact_mod_cast (Nat.lt_mul_div_succ n hN_posNat).trans_eq (mul_comm _ _)
    have hmN_ge : (n : ℝ) - (N : ℝ) ≤ (m : ℝ) * (N : ℝ) := by linarith
    have hmN_ε : (m : ℝ) * (N : ℝ) * ε ≤ (n : ℝ) * ε :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hmn) hε_nn
    have hnε_eq : (n : ℝ) * ε = (k : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ) * Real.sqrt (2 * Real.log n) := by
      have hnp : (n : ℝ) * (n : ℝ) ^ (-1 / 3 : ℝ) = (n : ℝ) ^ (2 / 3 : ℝ) := by
        calc (n : ℝ) * (n : ℝ) ^ (-1 / 3 : ℝ)
          _ = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-1 / 3 : ℝ) := by rw [Real.rpow_one]
          _ = (n : ℝ) ^ ((1 : ℝ) + -1 / 3) := (Real.rpow_add hn_pos _ _).symm
          _ = (n : ℝ) ^ (2 / 3 : ℝ) := by norm_num
      calc (n : ℝ) * ε
        _ = (k : ℝ) * ((n : ℝ) * (n : ℝ) ^ (-1 / 3 : ℝ)) * Real.sqrt (2 * Real.log n) := by
            dsimp only [ε]; ring
        _ = (k : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ) * Real.sqrt (2 * Real.log n) := by rw [hnp]
    have hsqrt2 : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    have hsqrt_ge1 : 1 ≤ Real.sqrt (Real.log n) := Real.one_le_sqrt.mpr hlog1
    have hN_err :
        (r : ℝ) * (N : ℝ) ≤ 2 * (r : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ) * Real.sqrt (Real.log n) := by
      have h2r : (r : ℝ) * (N : ℝ) ≤ 2 * (r : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ) := by nlinarith
      linarith [mul_le_mul_of_nonneg_left hsqrt_ge1
        (show 0 ≤ 2 * (r : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ) by positivity)]
    have hε_err : (n : ℝ) * ε ≤ 2 * (r : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ) * Real.sqrt (Real.log n) := by
      rw [hnε_eq, Real.sqrt_mul (by norm_num)]
      have hkrR : (k : ℝ) ≤ (r : ℝ) := by exact_mod_cast hkr
      have hkr2 : (k : ℝ) * Real.sqrt 2 ≤ 2 * (r : ℝ) := by nlinarith [Real.sqrt_nonneg 2]
      calc (k : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ) * (Real.sqrt 2 * Real.sqrt (Real.log n))
        _ = ((k : ℝ) * Real.sqrt 2) * ((n : ℝ) ^ (2 / 3 : ℝ) * Real.sqrt (Real.log n)) := by ring
        _ ≤ (2 * (r : ℝ)) * ((n : ℝ) ^ (2 / 3 : ℝ) * Real.sqrt (Real.log n)) :=
            mul_le_mul_of_nonneg_right hkr2 (by positivity)
        _ = 2 * (r : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ) * Real.sqrt (Real.log n) := by ring
    have hlow_r :
        (n : ℝ) - 4 * (r : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ) * Real.sqrt (Real.log n) ≤
          (r : ℝ) * (maxTwinLen r w : ℝ) := by
      calc (n : ℝ) - 4 * (r : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ) * Real.sqrt (Real.log n)
        _ ≤ ((n : ℝ) - (N : ℝ)) - (n : ℝ) * ε - ((r : ℝ) - 1) * (N : ℝ) := by linarith
        _ ≤ (m : ℝ) * (N : ℝ) - (m : ℝ) * (N : ℝ) * ε - ((r : ℝ) - 1) * (N : ℝ) := by linarith
        _ ≤ _ + ((r : ℝ) - 1) * (N : ℝ) * ε := le_add_of_nonneg_right hrm_nn
        _ = ((m : ℝ) - r + 1) * (N : ℝ) * (1 - ε) := by ring
        _ ≤ (r : ℝ) * (maxTwinLen r w : ℝ) := h1'
    have hlow : (n : ℝ) / r - 4 * (n : ℝ) ^ (2 / 3 : ℝ) * Real.sqrt (Real.log n) ≤
        (maxTwinLen r w : ℝ) := by
      refine le_of_mul_le_mul_left ?_ hr_pos
      have halg : (r : ℝ) * ((n : ℝ) / r - 4 * (n : ℝ) ^ (2 / 3 : ℝ) * Real.sqrt (Real.log n)) =
          (n : ℝ) - 4 * (r : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ) * Real.sqrt (Real.log n) := by
        field_simp [hr_pos.ne']
      exact halg ▸ hlow_r
    have hupp : (maxTwinLen r w : ℝ) ≤ (n : ℝ) / r := by
      rw [le_div_iff₀ hr_pos, mul_comm]; exact_mod_cast mul_maxTwinLen_le r w
    exact hw_not ⟨hlow, hupp⟩
  have h1 := measureReal_compl (μ := uniformWordMeasure n k hk)
    (MeasurableSet.of_discrete (s := Good))
  have huniv : (uniformWordMeasure n k hk).real Set.univ = 1 := by simp [measureReal_def]
  have hmono : (uniformWordMeasure n k hk).real Goodᶜ ≤ (uniformWordMeasure n k hk).real Bad :=
    measureReal_mono hsub
  have hbad : (uniformWordMeasure n k hk).real Bad ≤ (k : ℝ) * (n : ℝ) ^ (-(k : ℝ) + 1 / 3) :=
    measureReal_exists_segment_letterCount_lt hk hn
  linarith

/-- **Lemma 3.1 (`\label{interwining}`, explicit probability form)**: for `r ≥ k ≥ 2`, there exist
constants `C > 0` and `c > 0` such that eventually for large `n`,
`1 - c * n^(-k + 1/3) ≤ P(n/r - C * n^(2/3) * √(log n) ≤ t^{(r)}(W_k(n)) ≤ n/r)`. -/
theorem interwining_event_prob {r k : ℕ} (hk : 1 ≤ k) (_hk2 : 2 ≤ k) (hkr : k ≤ r) :
    ∃ C > 0, ∃ c > 0, ∀ᶠ n : ℕ in Filter.atTop,
      1 - c * (n : ℝ) ^ (-(k : ℝ) + 1 / 3) ≤
        (uniformWordMeasure n k hk).real
          {w : Fin n → Fin k |
            (n : ℝ) / r - C * (n : ℝ) ^ (2 / 3 : ℝ) * Real.sqrt (Real.log n) ≤
              (maxTwinLen r w : ℝ) ∧ (maxTwinLen r w : ℝ) ≤ (n : ℝ) / r} :=
  ⟨4, by norm_num, (k : ℝ), Nat.cast_pos.mpr hk, eventually_interwining_event_prob hk hkr⟩

/-- **Lemma 3.1 (`\label{interwining}`, asymptotic `BigO` form)**: for `r ≥ k ≥ 2`, there exists
`C > 0` such that
`1 - P(n/r - C * n^(2/3) * √(log n) ≤ t^{(r)}(W_k(n)) ≤ n/r) = O(n^(-k + 1/3))`. -/
theorem interwining_asymptotic {r k : ℕ} (hk : 1 ≤ k) (hk2 : 2 ≤ k) (hkr : k ≤ r) :
    ∃ C > 0,
      (fun n : ℕ ↦ 1 - (uniformWordMeasure n k hk).real
        {w : Fin n → Fin k |
          (n : ℝ) / r - C * (n : ℝ) ^ (2 / 3 : ℝ) * Real.sqrt (Real.log n) ≤
            (maxTwinLen r w : ℝ) ∧ (maxTwinLen r w : ℝ) ≤ (n : ℝ) / r}) =O[Filter.atTop]
        fun n : ℕ ↦ (n : ℝ) ^ (-(k : ℝ) + 1 / 3) := by
  obtain ⟨C, hC, c, _, hev⟩ := interwining_event_prob hk hk2 hkr
  refine ⟨C, hC, Asymptotics.isBigO_iff.mpr ⟨c, ?_⟩⟩
  filter_upwards [hev] with n hn
  have : IsProbabilityMeasure (uniformWordMeasure n k hk) :=
    isProbabilityMeasure_uniformWordMeasure hk
  rw [Real.norm_of_nonneg (sub_nonneg.mpr measureReal_le_one),
    Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)]
  linarith

/-- **Corollary of Lemma 3.1 for Proposition 3.3 / Theorem 1.3**: for `r ≥ k ≥ 2`, the failure
probability in `interwining_asymptotic` is `o(n^(-k/2))`. -/
theorem interwining_isLittleO {r k : ℕ} (hk : 1 ≤ k) (hk2 : 2 ≤ k) (hkr : k ≤ r) :
    ∃ C > 0,
      (fun n : ℕ ↦ 1 - (uniformWordMeasure n k hk).real
        {w : Fin n → Fin k |
          (n : ℝ) / r - C * (n : ℝ) ^ (2 / 3 : ℝ) * Real.sqrt (Real.log n) ≤
            (maxTwinLen r w : ℝ) ∧ (maxTwinLen r w : ℝ) ≤ (n : ℝ) / r}) =o[Filter.atTop]
        fun n : ℕ ↦ (n : ℝ) ^ (-(k : ℝ) / 2) := by
  obtain ⟨C, hC, hbigO⟩ := interwining_asymptotic hk hk2 hkr
  refine ⟨C, hC, hbigO.trans_isLittleO ?_⟩
  have hk2R : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
  have htend : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-((k : ℝ) / 2 - 1 / 3)))
      Filter.atTop (nhds 0) :=
    (tendsto_rpow_neg_atTop (by linarith)).comp tendsto_natCast_atTop_atTop
  refine Asymptotics.isLittleO_of_tendsto (fun n hn0 ↦ ?_) ?_
  · have hn_zero : n = 0 := by
      by_contra hnpos
      exact (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hnpos)) _).ne' hn0
    subst hn_zero
    have hpow0 : (0 : ℝ) ^ (-(k : ℝ) + 1 / 3) = 0 := Real.zero_rpow (by linarith)
    simpa using hpow0
  · refine htend.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    rw [← Real.rpow_sub hn_pos]
    congr 1; ring

/-- **Linear-slack `o(n^(-k/2))` corollary of Lemma 3.1**: for every `r ≥ k ≥ 2` and `ε > 0`,
`1 - P(t^{(r)}(W_k(n)) ≥ (1 - ε) * (n / r)) = o(n^(-k/2))`. -/
theorem interwining_linear_isLittleO {r k : ℕ} (hk : 1 ≤ k) (hk2 : 2 ≤ k) (hkr : k ≤ r)
    {ε : ℝ} (hε : 0 < ε) :
    (fun n : ℕ ↦ 1 - (uniformWordMeasure n k hk).real
      {w : Fin n → Fin k | (1 - ε) * ((n : ℝ) / r) ≤ (maxTwinLen r w : ℝ)}) =o[Filter.atTop]
      fun n : ℕ ↦ (n : ℝ) ^ (-(k : ℝ) / 2) := by
  obtain ⟨C, hC, hlo⟩ := interwining_isLittleO hk hk2 hkr
  have hr : 0 < (r : ℝ) := Nat.cast_pos.mpr (le_trans hk hkr)
  have hlog_bd : ∀ᶠ n : ℕ in Filter.atTop, Real.log (n : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) := by
    have hlog := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).bound
      (by norm_num : (0 : ℝ) < 1)
    filter_upwards [hlog.natCast_atTop, eventually_ge_atTop 1] with n hn_bd hn1
    have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn1)
    have hrp_nn : 0 ≤ (n : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg n) _
    rw [Real.norm_of_nonneg hlog_nn, Real.norm_of_nonneg hrp_nn, one_mul] at hn_bd
    exact hn_bd
  have htend_neg :
      Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-1 / 6 : ℝ)) Filter.atTop (nhds 0) := by
    simpa [neg_div, Function.comp_def] using
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 6)).comp tendsto_natCast_atTop_atTop
  have hslack : ∀ᶠ n : ℕ in Filter.atTop,
      C * (n : ℝ) ^ (2 / 3 : ℝ) * Real.sqrt (Real.log n) ≤ ε * ((n : ℝ) / r) := by
    have hsmall := htend_neg.eventually_le_const (div_pos (div_pos hε hr) hC)
    filter_upwards [eventually_ge_atTop 1, hlog_bd, hsmall] with n hn1 hlogn hsm
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    have hsqrt_le : Real.sqrt (Real.log (n : ℝ)) ≤ (n : ℝ) ^ (1 / 6 : ℝ) := by
      refine (Real.sqrt_le_sqrt hlogn).trans_eq ?_
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hn_pos.le]; norm_num
    have h56 : (n : ℝ) ^ (2 / 3 : ℝ) * (n : ℝ) ^ (1 / 6 : ℝ) = (n : ℝ) ^ (5 / 6 : ℝ) := by
      rw [← Real.rpow_add hn_pos]; norm_num
    have h56' : (n : ℝ) ^ (-1 / 6 : ℝ) * (n : ℝ) = (n : ℝ) ^ (5 / 6 : ℝ) := by
      calc (n : ℝ) ^ (-1 / 6 : ℝ) * (n : ℝ)
        _ = (n : ℝ) ^ (-1 / 6 : ℝ) * (n : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = (n : ℝ) ^ ((-1 / 6 : ℝ) + 1) := (Real.rpow_add hn_pos _ _).symm
        _ = (n : ℝ) ^ (5 / 6 : ℝ) := by norm_num
    calc C * (n : ℝ) ^ (2 / 3 : ℝ) * Real.sqrt (Real.log n)
      _ ≤ C * ((n : ℝ) ^ (2 / 3 : ℝ) * (n : ℝ) ^ (1 / 6 : ℝ)) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hsqrt_le (Real.rpow_nonneg hn_pos.le _)) hC.le
      _ = C * ((n : ℝ) ^ (-1 / 6 : ℝ) * (n : ℝ)) := by rw [h56, h56']
      _ ≤ C * (((ε / r) / C) * (n : ℝ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsm hn_pos.le) hC.le
      _ = ε * ((n : ℝ) / r) := by field_simp [hC.ne', hr.ne']
  refine Asymptotics.IsLittleO.of_bound fun c hc ↦ ?_
  filter_upwards [hslack, hlo.bound hc] with n hns hnb
  have : IsProbabilityMeasure (uniformWordMeasure n k hk) :=
    isProbabilityMeasure_uniformWordMeasure hk
  let S₁ : Set (Fin n → Fin k) :=
    {w | (n : ℝ) / r - C * (n : ℝ) ^ (2 / 3 : ℝ) * Real.sqrt (Real.log n) ≤
      (maxTwinLen r w : ℝ) ∧ (maxTwinLen r w : ℝ) ≤ (n : ℝ) / r}
  let S₂ : Set (Fin n → Fin k) :=
    {w | (1 - ε) * ((n : ℝ) / r) ≤ (maxTwinLen r w : ℝ)}
  have hS : S₁ ⊆ S₂ := fun w hw ↦ by
    change (1 - ε) * ((n : ℝ) / r) ≤ (maxTwinLen r w : ℝ)
    linarith [hw.1, show (1 - ε) * ((n : ℝ) / r) = (n : ℝ) / r - ε * ((n : ℝ) / r) by ring]
  have hm1 : (uniformWordMeasure n k hk).real S₁ ≤ (uniformWordMeasure n k hk).real S₂ :=
    measureReal_mono hS
  have hm2 : (uniformWordMeasure n k hk).real S₂ ≤ 1 := measureReal_le_one
  have hm1' : (uniformWordMeasure n k hk).real S₁ ≤ 1 := measureReal_le_one
  rw [Real.norm_of_nonneg (sub_nonneg.mpr hm2)]
  rw [Real.norm_of_nonneg (sub_nonneg.mpr hm1')] at hnb
  linarith

end SegmentLetterCountLaw

end Papers.arxiv_2112_14197
