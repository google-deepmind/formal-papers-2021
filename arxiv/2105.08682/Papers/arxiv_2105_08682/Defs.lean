module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jake Witter, Conor Houghton, "A note on the
   unbiased estimation of mutual information", arXiv:2105.08682 (v1),
   https://arxiv.org/abs/2105.08682. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Finset.Sort
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import TauCeti.Probability.Distributions.Hypergeometric.Basic
import Mathlib.Data.Nat.Choose.Vandermonde

/-!
# Kozachenko–Leonenko Discrete-Metric Mutual Information Estimator

Core definitions and structural properties for the discrete-metric nearest-neighbor mutual
information estimator and its exact finite-sample independence bias from Jake Witter and
Conor Houghton, *A note on the unbiased estimation of mutual information* (`arXiv:2105.08682v1`).

## Main declarations

- `Papers.arxiv_2105_08682.kthRadius`: the $h$-th nearest-neighbor distance $R_i(h)$ from a
  seed point $y_i$ in a metric space.
- `Papers.arxiv_2105_08682.ballWeight`: the nearest-neighbor ball membership weight $w_h(y, i, j)$
  incorporating fractional boundary-tie weights $(h - c) / b$.
- `Papers.arxiv_2105_08682.sameLabelBallCount`: the same-label neighbor count $h_y(i)$.
- `Papers.arxiv_2105_08682.rawMIEstimate`: the raw Kozachenko–Leonenko estimator $I_0$.
- `Papers.arxiv_2105_08682.condNullProb` and `Papers.arxiv_2105_08682.marginalNullProb`:
  the conditional hypergeometric and marginal null probabilities $\mathbb{P}(h_y = r \mid x = x_c)$
  and $\mathbb{P}(h_y = r)$ under independence of $X$ and $Y$.
- `Papers.arxiv_2105_08682.biasEstimate` and `Papers.arxiv_2105_08682.unbiasedMIEstimate`:
  the exact bias $I_b$ and bias-corrected estimator $I_e = I_0 - I_b$.

## Source correspondence

- Dataset $\{(x_1, y_1), \ldots, (x_n, y_n)\}$ (`WitterHoughtonNote2021.tex`, Eq. (1)): modeled as
  `x : Fin n → 𝒳` and `y : Fin n → 𝒴` with `[Fintype 𝒳] [DecidableEq 𝒳]` and
  `[PseudoMetricSpace 𝒴]`.
- Same-label $h$-nearest-neighbor count $h_y(i)$ (`WitterHoughtonNote2021.tex`, Eq. (2)) and
  fractional boundary-tie weight $(h - c) / b$ (`WitterHoughtonNote2021.tex`, lines 161–174):
  `ballWeight` and `sameLabelBallCount`.
- Raw estimator $I_0$ (`WitterHoughtonNote2021.tex`, Eq. (3)): `rawMIEstimate`.
- Null distribution and exact bias $I_b$ (`WitterHoughtonNote2021.tex`, Eqs. (4)–(9)):
  `labelCount`, `condNullProb`, `marginalNullProb`, and `biasEstimate`.
- Bias-corrected estimator $I_e = I_0 - I_b$ (`WitterHoughtonNote2021.tex`, Eq. (10)):
  `unbiasedMIEstimate`.

## Formalization Notes

In `WitterHoughtonNote2021.tex` (Eq. (9), line 154), the expanded formula for $I_b$ prints
$\log_2(n_c r / h)$ instead of $\log_2(n_x r / h)$ from Eq. (4) (and omits the evaluation index
$r - 1$ of the hypergeometric probability mass function). `biasEstimate` uses the consistent
factor $\log_2(n_x r / h)$ from Eqs. (4) and (7); `printedEq9BiasEstimate` records the literal
printed expression for counterexample verification in `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2105_08682

section MetricBall

variable {n : ℕ} {𝒴 : Type*} [PseudoMetricSpace 𝒴]

/-- The $h$-th smallest distance $R_i(h)$ from seed point $y_i$ among $\{y_0, \ldots, y_{n-1}\}$,
for $1 \le h \le n$ (and `0` outside that range). -/
noncomputable def kthRadius (y : Fin n → 𝒴) (h : ℕ) (i : Fin n) : ℝ :=
  if hh : 1 ≤ h ∧ h ≤ n then
    (ofLex (((Finset.univ.image fun j : Fin n ↦ toLex (dist (y i) (y j), j)).orderIsoOfFin
      (by
        rw [Finset.card_image_of_injective _ (fun j₁ j₂ h12 ↦
          (Prod.mk.inj (Equiv.injective toLex h12)).2)]
        simp)
      (⟨h - 1, by omega⟩ : Fin n)).1)).1
  else 0

theorem kthRadius_def (y : Fin n → 𝒴) {h : ℕ} (hh1 : 1 ≤ h) (hhn : h ≤ n) (i : Fin n) :
    kthRadius y h i =
      (ofLex (((Finset.univ.image fun j : Fin n ↦ toLex (dist (y i) (y j), j)).orderIsoOfFin
        (by
          rw [Finset.card_image_of_injective _ (fun j₁ j₂ h12 ↦
            (Prod.mk.inj (Equiv.injective toLex h12)).2)]
          simp)
        (⟨h - 1, by omega⟩ : Fin n)).1)).1 := by
  simp [kthRadius, hh1, hhn]

/-- Number $c$ of sample indices strictly closer to $y_i$ than `kthRadius y h i`. -/
noncomputable def strictInnerCount (y : Fin n → 𝒴) (h : ℕ) (i : Fin n) : ℕ := by
  classical
  exact (Finset.univ.filter fun j : Fin n ↦ dist (y i) (y j) < kthRadius y h i).card

theorem strictInnerCount_def (y : Fin n → 𝒴) (h : ℕ) (i : Fin n)
    [DecidablePred fun j : Fin n ↦ dist (y i) (y j) < kthRadius y h i] :
    strictInnerCount y h i =
      (Finset.univ.filter fun j : Fin n ↦ dist (y i) (y j) < kthRadius y h i).card := by
  classical
  unfold strictInnerCount
  congr!

/-- Number $b$ of sample indices at distance exactly `kthRadius y h i` from $y_i$. -/
noncomputable def boundaryCount (y : Fin n → 𝒴) (h : ℕ) (i : Fin n) : ℕ := by
  classical
  exact (Finset.univ.filter fun j : Fin n ↦ dist (y i) (y j) = kthRadius y h i).card

theorem boundaryCount_def (y : Fin n → 𝒴) (h : ℕ) (i : Fin n)
    [DecidablePred fun j : Fin n ↦ dist (y i) (y j) = kthRadius y h i] :
    boundaryCount y h i =
      (Finset.univ.filter fun j : Fin n ↦ dist (y i) (y j) = kthRadius y h i).card := by
  classical
  unfold boundaryCount
  congr!

/-- Predicate stating that for every seed point $y_i$, the $h$-nearest-neighbor ball has no
boundary-straddling ties ($c + b = h$, equivalently `|(nnBall y h i)| = h`), so all boundary
points receive weight `1` and no fractional tie-breaking occurs (`WitterHoughtonNote2021.tex`,
lines 161–174). -/
def IsTieFreeAt (y : Fin n → 𝒴) (h : ℕ) : Prop :=
  ∀ i : Fin n, strictInnerCount y h i + boundaryCount y h i = h

theorem isTieFreeAt_iff (y : Fin n → 𝒴) (h : ℕ) :
    IsTieFreeAt y h ↔ ∀ i : Fin n, strictInnerCount y h i + boundaryCount y h i = h :=
  Iff.rfl

/-- Closed $h$-nearest-neighbor ball `{j | dist (y i) (y j) ≤ kthRadius y h i}` around seed $i$. -/
noncomputable def nnBall (y : Fin n → 𝒴) (h : ℕ) (i : Fin n) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun j : Fin n ↦ dist (y i) (y j) ≤ kthRadius y h i

@[simp]
theorem mem_nnBall (y : Fin n → 𝒴) (h : ℕ) (i j : Fin n) :
    j ∈ nnBall y h i ↔ dist (y i) (y j) ≤ kthRadius y h i := by
  classical
  simp [nnBall]

private lemma lex_fst_le_of_le {p q : ℝ ×ₗ Fin n} (h : p ≤ q) : (ofLex p).1 ≤ (ofLex q).1 := by
  rcases le_iff_lt_or_eq.mp h with hlt | heq
  · rcases Prod.Lex.lt_iff.mp hlt with h1 | ⟨h1, _⟩
    · exact le_of_lt h1
    · exact le_of_eq h1
  · rw [heq]

private lemma strictInner_add_boundary_eq_card_nnBall (y : Fin n → 𝒴) (h : ℕ) (i : Fin n) :
    strictInnerCount y h i + boundaryCount y h i = (nnBall y h i).card := by
  classical
  unfold strictInnerCount boundaryCount nnBall
  have h1 :
      (Finset.univ.filter fun j : Fin n ↦ dist (y i) (y j) < kthRadius y h i) =
        (Finset.univ.filter fun j : Fin n ↦ dist (y i) (y j) ≤ kthRadius y h i).filter
          (fun j : Fin n ↦ dist (y i) (y j) < kthRadius y h i) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hlt ↦ ⟨le_of_lt hlt, hlt⟩, fun hboth ↦ hboth.2⟩
  have h2 :
      (Finset.univ.filter fun j : Fin n ↦ dist (y i) (y j) = kthRadius y h i) =
        (Finset.univ.filter fun j : Fin n ↦ dist (y i) (y j) ≤ kthRadius y h i).filter
          (fun j : Fin n ↦ ¬ dist (y i) (y j) < kthRadius y h i) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun heq ↦ ⟨le_of_eq heq, not_lt_of_ge (le_of_eq heq.symm)⟩,
      fun hboth ↦ le_antisymm hboth.1 (not_lt.mp hboth.2)⟩
  rw [h1, h2]
  exact Finset.card_filter_add_card_filter_not _

theorem kthRadius_nonneg (y : Fin n → 𝒴) {h : ℕ} (hh1 : 1 ≤ h) (hhn : h ≤ n) (i : Fin n) :
    0 ≤ kthRadius y h i := by
  rw [kthRadius_def y hh1 hhn]
  set e := (Finset.univ.image fun j : Fin n ↦ toLex (dist (y i) (y j), j)).orderIsoOfFin _
  have hmem : (e ⟨h - 1, by omega⟩).1 ∈
      (Finset.univ.image fun j : Fin n ↦ toLex (dist (y i) (y j), j)) :=
    (e ⟨h - 1, by omega⟩).2
  rcases Finset.mem_image.mp hmem with ⟨j, _, hj⟩
  have hfst : (ofLex (e ⟨h - 1, by omega⟩).1).1 = dist (y i) (y j) := by
    rw [← hj]
    rfl
  rw [hfst]
  exact dist_nonneg

theorem strictInnerCount_lt_and_le_add_boundaryCount
    (y : Fin n → 𝒴) {h : ℕ} (hh1 : 1 ≤ h) (hhn : h ≤ n) (i : Fin n) :
    strictInnerCount y h i < h ∧ h ≤ strictInnerCount y h i + boundaryCount y h i := by
  classical
  let S := Finset.univ.image fun j : Fin n ↦ toLex (dist (y i) (y j), j)
  set e : Fin n ≃o S := S.orderIsoOfFin (by
    rw [Finset.card_image_of_injective _ (fun j₁ j₂ h12 ↦
      (Prod.mk.inj (Equiv.injective toLex h12)).2)]
    simp)
  set idx : Fin n := ⟨h - 1, by omega⟩
  have hrad : kthRadius y h i = (ofLex (e idx).1).1 := kthRadius_def y hh1 hhn i
  have hlt : strictInnerCount y h i < h := by
    let S_lt := Finset.univ.filter fun j : Fin n ↦ dist (y i) (y j) < kthRadius y h i
    change S_lt.card < h
    have hinj : ∀ j ∈ S_lt, ∃ a : Fin n, a < idx ∧ (ofLex (e a).1).2 = j := by
      intro j hj
      have hdist : dist (y i) (y j) < (ofLex (e idx).1).1 := by
        rw [← hrad]
        exact (Finset.mem_filter.mp hj).2
      have hmem : toLex (dist (y i) (y j), j) ∈ S :=
        Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩
      rcases e.surjective ⟨toLex (dist (y i) (y j), j), hmem⟩ with ⟨a, ha⟩
      have ha' : ofLex (e a).1 = (dist (y i) (y j), j) :=
        congrArg (fun z : S ↦ ofLex z.1) ha
      refine ⟨a, ?_, by rw [ha']⟩
      by_contra hnot
      have hle : idx ≤ a := Nat.not_lt.mp hnot
      have hfst : (ofLex (e idx).1).1 ≤ (ofLex (e a).1).1 :=
        lex_fst_le_of_le (Subtype.coe_le_coe.mpr (e.monotone hle))
      rw [ha'] at hfst
      linarith
    have hsub : S_lt ⊆ (Finset.Iio idx).image fun a : Fin n ↦ (ofLex (e a).1).2 := by
      intro j hj
      rcases hinj j hj with ⟨a, ha, rfl⟩
      exact Finset.mem_image.mpr ⟨a, Finset.mem_Iio.mpr ha, rfl⟩
    calc
      S_lt.card ≤ ((Finset.Iio idx).image fun a : Fin n ↦ (ofLex (e a).1).2).card :=
        Finset.card_le_card hsub
      _ ≤ (Finset.Iio idx).card := Finset.card_image_le
      _ = h - 1 := by simp [idx]
      _ < h := by omega
  have hle : h ≤ strictInnerCount y h i + boundaryCount y h i := by
    rw [strictInner_add_boundary_eq_card_nnBall]
    have himg : (Finset.Iic idx).image (fun a : Fin n ↦ (ofLex (e a).1).2) ⊆ nnBall y h i := by
      intro j hj
      rcases Finset.mem_image.mp hj with ⟨a, ha, rfl⟩
      have ha_le : a ≤ idx := Finset.mem_Iic.mp ha
      rcases Finset.mem_image.mp (e a).2 with ⟨j', _, hj'⟩
      have hfst : dist (y i) (y (ofLex (e a).1).2) = (ofLex (e a).1).1 := by
        rw [← hj']
        rfl
      rw [mem_nnBall, hrad, hfst]
      exact lex_fst_le_of_le (Subtype.coe_le_coe.mpr (e.monotone ha_le))
    have hinj_on : Set.InjOn (fun a : Fin n ↦ (ofLex (e a).1).2) (Finset.Iic idx) := by
      intro a₁ _ a₂ _ h2
      rcases Finset.mem_image.mp (e a₁).2 with ⟨j₁, _, hj₁⟩
      rcases Finset.mem_image.mp (e a₂).2 with ⟨j₂, _, hj₂⟩
      have h1 : (ofLex (e a₁).1).2 = j₁ := by rw [← hj₁]; rfl
      have h2' : (ofLex (e a₂).1).2 = j₂ := by rw [← hj₂]; rfl
      have hj12 : j₁ = j₂ := h1.symm.trans (h2.trans h2')
      subst hj12
      exact e.injective (Subtype.ext (hj₁.symm.trans hj₂))
    calc
      h = (h - 1) + 1 := by omega
      _ = (Finset.Iic idx).card := by simp [idx]
      _ = ((Finset.Iic idx).image (fun a : Fin n ↦ (ofLex (e a).1).2)).card :=
        (Finset.card_image_of_injOn hinj_on).symm
      _ ≤ (nnBall y h i).card := Finset.card_le_card himg
  exact ⟨hlt, hle⟩

theorem boundaryCount_pos (y : Fin n → 𝒴) {h : ℕ} (hh1 : 1 ≤ h) (hhn : h ≤ n) (i : Fin n) :
    1 ≤ boundaryCount y h i := by
  have ⟨hlt, hle⟩ := strictInnerCount_lt_and_le_add_boundaryCount y hh1 hhn i
  omega

theorem self_mem_nnBall (y : Fin n → 𝒴) {h : ℕ} (hh1 : 1 ≤ h) (hhn : h ≤ n) (i : Fin n) :
    i ∈ nnBall y h i := by
  rw [mem_nnBall, dist_self]
  exact kthRadius_nonneg y hh1 hhn i

theorem isTieFreeAt_of_boundaryCount_eq_one (y : Fin n → 𝒴) {h : ℕ}
    (hh1 : 1 ≤ h) (hhn : h ≤ n) (hb : ∀ i : Fin n, boundaryCount y h i = 1) :
    IsTieFreeAt y h := by
  intro i
  have ⟨hlt, hle⟩ := strictInnerCount_lt_and_le_add_boundaryCount y hh1 hhn i
  have hbi := hb i
  omega

theorem isTieFreeAt_iff_card_nnBall (y : Fin n → 𝒴) (h : ℕ) :
    IsTieFreeAt y h ↔ ∀ i : Fin n, (nnBall y h i).card = h := by
  simp only [isTieFreeAt_iff, strictInner_add_boundary_eq_card_nnBall]

theorem card_nnBall_of_isTieFreeAt (y : Fin n → 𝒴) {h : ℕ}
    (_hh1 : 1 ≤ h) (_hhn : h ≤ n) (htie : IsTieFreeAt y h) (i : Fin n) :
    (nnBall y h i).card = h := by
  rw [← strictInner_add_boundary_eq_card_nnBall y h i]
  exact htie i

/-- The fractional $h$-nearest-neighbor ball weight $w_h(y, i, j)$ of point $j$ around seed $i$:
`1` if strictly closer than `kthRadius y h i`, `(h - c) / b` on the boundary shell, and `0`
outside (`WitterHoughtonNote2021.tex`, lines 161–174). -/
noncomputable def ballWeight (y : Fin n → 𝒴) (h : ℕ) (i j : Fin n) : ℝ :=
  if dist (y i) (y j) < kthRadius y h i then 1
  else if dist (y i) (y j) = kthRadius y h i then
    ((h : ℝ) - (strictInnerCount y h i : ℝ)) / (boundaryCount y h i : ℝ)
  else 0

theorem ballWeight_def (y : Fin n → 𝒴) (h : ℕ) (i j : Fin n) :
    ballWeight y h i j =
      if dist (y i) (y j) < kthRadius y h i then 1
      else if dist (y i) (y j) = kthRadius y h i then
        ((h : ℝ) - (strictInnerCount y h i : ℝ)) / (boundaryCount y h i : ℝ)
      else 0 := by
  unfold ballWeight
  rfl

theorem ballWeight_nonneg (y : Fin n → 𝒴) {h : ℕ}
    (hh1 : 1 ≤ h) (hhn : h ≤ n) (i j : Fin n) :
    0 ≤ ballWeight y h i j := by
  have ⟨hlt, _⟩ := strictInnerCount_lt_and_le_add_boundaryCount y hh1 hhn i
  rw [ballWeight_def]
  split_ifs
  · norm_num
  · apply div_nonneg
    · have : (strictInnerCount y h i : ℝ) ≤ (h : ℝ) := Nat.cast_le.mpr (le_of_lt hlt)
      linarith
    · exact Nat.cast_nonneg _
  · norm_num

theorem ballWeight_le_one (y : Fin n → 𝒴) {h : ℕ}
    (hh1 : 1 ≤ h) (hhn : h ≤ n) (i j : Fin n) :
    ballWeight y h i j ≤ 1 := by
  have ⟨_, hle⟩ := strictInnerCount_lt_and_le_add_boundaryCount y hh1 hhn i
  have hb_pos : (0 : ℝ) < (boundaryCount y h i : ℝ) :=
    Nat.cast_pos.mpr (boundaryCount_pos y hh1 hhn i)
  rw [ballWeight_def]
  split_ifs
  · norm_num
  · rw [div_le_one hb_pos]
    have hcast : (h : ℝ) ≤ (strictInnerCount y h i : ℝ) + (boundaryCount y h i : ℝ) := by
      exact_mod_cast hle
    linarith
  · norm_num

theorem ballWeight_self_pos (y : Fin n → 𝒴) {h : ℕ}
    (hh1 : 1 ≤ h) (hhn : h ≤ n) (i : Fin n) :
    0 < ballWeight y h i i := by
  have ⟨hlt, _⟩ := strictInnerCount_lt_and_le_add_boundaryCount y hh1 hhn i
  have hb_pos : (0 : ℝ) < (boundaryCount y h i : ℝ) :=
    Nat.cast_pos.mpr (boundaryCount_pos y hh1 hhn i)
  have hr : 0 ≤ kthRadius y h i := kthRadius_nonneg y hh1 hhn i
  rw [ballWeight_def, dist_self]
  rcases lt_or_eq_of_le hr with hpos | heq
  · simp [hpos]
  · simp only [← heq, lt_self_iff_false, ↓reduceIte]
    apply div_pos
    · have : (strictInnerCount y h i : ℝ) < (h : ℝ) := Nat.cast_lt.mpr hlt
      linarith
    · exact hb_pos

theorem sum_ballWeight (y : Fin n → 𝒴) {h : ℕ}
    (hh1 : 1 ≤ h) (hhn : h ≤ n) (i : Fin n) :
    ∑ j : Fin n, ballWeight y h i j = (h : ℝ) := by
  classical
  have hb_ne : (boundaryCount y h i : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (boundaryCount_pos y hh1 hhn i))
  have hsplit :
      ∑ j : Fin n, ballWeight y h i j =
        (∑ j ∈ Finset.univ.filter fun j : Fin n ↦ dist (y i) (y j) < kthRadius y h i, (1 : ℝ)) +
          ∑ j ∈ Finset.univ.filter fun j : Fin n ↦ ¬ dist (y i) (y j) < kthRadius y h i,
            if dist (y i) (y j) = kthRadius y h i then
              ((h : ℝ) - (strictInnerCount y h i : ℝ)) / (boundaryCount y h i : ℝ)
            else 0 := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun j : Fin n ↦ dist (y i) (y j) < kthRadius y h i)]
    congr 1
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hlt_j : dist (y i) (y j) < kthRadius y h i := (Finset.mem_filter.mp hj).2
      simp [ballWeight_def, hlt_j]
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hnot_j : ¬ dist (y i) (y j) < kthRadius y h i := (Finset.mem_filter.mp hj).2
      simp [ballWeight_def, hnot_j]
  rw [hsplit]
  have h1 :
      (∑ j ∈ Finset.univ.filter fun j : Fin n ↦ dist (y i) (y j) < kthRadius y h i, (1 : ℝ)) =
        (strictInnerCount y h i : ℝ) := by
    simp [strictInnerCount]
  have h2 :
      (∑ j ∈ Finset.univ.filter fun j : Fin n ↦ ¬ dist (y i) (y j) < kthRadius y h i,
        if dist (y i) (y j) = kthRadius y h i then
          ((h : ℝ) - (strictInnerCount y h i : ℝ)) / (boundaryCount y h i : ℝ)
        else 0) =
      (boundaryCount y h i : ℝ) *
        (((h : ℝ) - (strictInnerCount y h i : ℝ)) / (boundaryCount y h i : ℝ)) := by
    rw [← Finset.sum_filter]
    have hfilt :
        (Finset.univ.filter fun j : Fin n ↦ ¬ dist (y i) (y j) < kthRadius y h i).filter
          (fun j : Fin n ↦ dist (y i) (y j) = kthRadius y h i) =
        Finset.univ.filter (fun j : Fin n ↦ dist (y i) (y j) = kthRadius y h i) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨not_lt_of_ge (le_of_eq h.symm), h⟩⟩
    rw [hfilt, Finset.sum_const, nsmul_eq_mul]
    rfl
  rw [h1, h2, mul_div_cancel₀ _ hb_ne]
  ring

theorem ballWeight_eq_indicator_of_isTieFreeAt (y : Fin n → 𝒴) {h : ℕ}
    (hh1 : 1 ≤ h) (hhn : h ≤ n) (htie : IsTieFreeAt y h) (i j : Fin n) :
    ballWeight y h i j = if j ∈ nnBall y h i then 1 else 0 := by
  have hsum : strictInnerCount y h i + boundaryCount y h i = h := htie i
  have hb_pos : (0 : ℝ) < (boundaryCount y h i : ℝ) :=
    Nat.cast_pos.mpr (boundaryCount_pos y hh1 hhn i)
  have hweight : ((h : ℝ) - (strictInnerCount y h i : ℝ)) / (boundaryCount y h i : ℝ) = 1 := by
    have hsub : (h : ℝ) - (strictInnerCount y h i : ℝ) = (boundaryCount y h i : ℝ) := by
      have hcast : (strictInnerCount y h i : ℝ) + (boundaryCount y h i : ℝ) = (h : ℝ) := by
        exact_mod_cast hsum
      linarith
    rw [hsub, div_self hb_pos.ne']
  rw [ballWeight_def, hweight]
  simp only [mem_nnBall]
  by_cases hlt_d : dist (y i) (y j) < kthRadius y h i
  · simp [hlt_d, le_of_lt hlt_d]
  · by_cases heq_d : dist (y i) (y j) = kthRadius y h i
    · simp [heq_d]
    · have hgt : ¬ dist (y i) (y j) ≤ kthRadius y h i := by
        intro hle_d
        rcases lt_or_eq_of_le hle_d with h1 | h2
        · exact hlt_d h1
        · exact heq_d h2
      simp [hlt_d, heq_d, hgt]

end MetricBall

section LabelBall

variable {n : ℕ} {𝒳 : Type*} [DecidableEq 𝒳] {𝒴 : Type*} [PseudoMetricSpace 𝒴]

/-- The same-label nearest-neighbor count $h_y(i)$ around seed $i$ (`WitterHoughtonNote2021.tex`,
Eq. (2) and lines 161–174): the sum of `ballWeight y h i j` over points $j$ with $x_j = x_i$. -/
noncomputable def sameLabelBallCount (x : Fin n → 𝒳) (y : Fin n → 𝒴) (h : ℕ) (i : Fin n) : ℝ :=
  ∑ j ∈ Finset.univ.filter fun j : Fin n ↦ x j = x i, ballWeight y h i j

theorem sameLabelBallCount_def (x : Fin n → 𝒳) (y : Fin n → 𝒴) (h : ℕ) (i : Fin n) :
    sameLabelBallCount x y h i =
      ∑ j ∈ Finset.univ.filter fun j : Fin n ↦ x j = x i, ballWeight y h i j := by
  unfold sameLabelBallCount
  rfl

theorem sameLabelBallCount_pos (x : Fin n → 𝒳) (y : Fin n → 𝒴) {h : ℕ}
    (hh1 : 1 ≤ h) (hhn : h ≤ n) (i : Fin n) :
    0 < sameLabelBallCount x y h i := by
  rw [sameLabelBallCount_def]
  have hi : i ∈ Finset.univ.filter fun j : Fin n ↦ x j = x i := by simp
  calc
    0 < ballWeight y h i i := ballWeight_self_pos y hh1 hhn i
    _ ≤ ∑ j ∈ Finset.univ.filter fun j : Fin n ↦ x j = x i, ballWeight y h i j :=
      Finset.single_le_sum (fun j _ ↦ ballWeight_nonneg y hh1 hhn i j) hi

theorem sameLabelBallCount_le (x : Fin n → 𝒳) (y : Fin n → 𝒴) {h : ℕ}
    (hh1 : 1 ≤ h) (hhn : h ≤ n) (i : Fin n) :
    sameLabelBallCount x y h i ≤ (h : ℝ) := by
  rw [sameLabelBallCount_def, ← sum_ballWeight y hh1 hhn i]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    fun j _ _ ↦ ballWeight_nonneg y hh1 hhn i j

theorem sameLabelBallCount_eq_card_of_isTieFreeAt (x : Fin n → 𝒳) (y : Fin n → 𝒴) {h : ℕ}
    (hh1 : 1 ≤ h) (hhn : h ≤ n) (htie : IsTieFreeAt y h) (i : Fin n) :
    sameLabelBallCount x y h i =
      (((nnBall y h i).filter fun j : Fin n ↦ x j = x i).card : ℝ) := by
  rw [sameLabelBallCount_def]
  simp_rw [ballWeight_eq_indicator_of_isTieFreeAt y hh1 hhn htie i]
  rw [← Finset.sum_filter]
  have hfilt :
      (Finset.univ.filter fun j : Fin n ↦ x j = x i).filter (fun j : Fin n ↦ j ∈ nnBall y h i) =
      (nnBall y h i).filter (fun j : Fin n ↦ x j = x i) := by
    ext j
    simp [and_comm]
  rw [hfilt, Finset.sum_const, nsmul_eq_mul, mul_one]

/-- Number $n_c$ of sample indices carrying label $c \in \mathcal{X}$ (`WitterHoughtonNote2021.tex`,
Eq. (6)). -/
@[expose] def labelCount (x : Fin n → 𝒳) (c : 𝒳) : ℕ :=
  (Finset.univ.filter fun i : Fin n ↦ x i = c).card

theorem labelCount_def (x : Fin n → 𝒳) (c : 𝒳) :
    labelCount x c = (Finset.univ.filter fun i : Fin n ↦ x i = c).card := rfl

theorem labelCount_comp_perm (x : Fin n → 𝒳) (σ : Equiv.Perm (Fin n)) (c : 𝒳) :
    labelCount (x ∘ σ) c = labelCount x c := by
  unfold labelCount
  refine Finset.card_bij (fun i _ ↦ σ i) ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, Function.comp_apply, true_and] at hi ⊢
    exact hi
  · intro i₁ _ i₂ _ h
    exact σ.injective h
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    refine ⟨σ.symm j, ?_, σ.apply_symm_apply j⟩
    simp [hj]

end LabelBall

section Estimator

variable {n : ℕ} {𝒳 : Type*} [Fintype 𝒳] [DecidableEq 𝒳] {𝒴 : Type*} [PseudoMetricSpace 𝒴]

/-- The raw Kozachenko–Leonenko discrete-metric mutual information estimator $I_0$
(`WitterHoughtonNote2021.tex`, Eq. (3)):
`I₀(x, y, h) = (1 / n) ∑ i, log₂ (n_x * h_y(i) / h)`. -/
noncomputable def rawMIEstimate (x : Fin n → 𝒳) (y : Fin n → 𝒴) (h : ℕ) : ℝ :=
  (1 / (n : ℝ)) *
    ∑ i : Fin n, Real.logb 2 ((Fintype.card 𝒳 : ℝ) * sameLabelBallCount x y h i / (h : ℝ))

theorem rawMIEstimate_def (x : Fin n → 𝒳) (y : Fin n → 𝒴) (h : ℕ) :
    rawMIEstimate x y h =
      (1 / (n : ℝ)) *
        ∑ i : Fin n, Real.logb 2 ((Fintype.card 𝒳 : ℝ) * sameLabelBallCount x y h i / (h : ℝ)) := by
  unfold rawMIEstimate
  rfl

theorem sum_labelCount (x : Fin n → 𝒳) : ∑ c : 𝒳, labelCount x c = n := by
  unfold labelCount
  rw [← Finset.card_biUnion]
  · have hunion : (Finset.univ.biUnion fun c : 𝒳 ↦ Finset.univ.filter fun i : Fin n ↦ x i = c) =
        Finset.univ := by
      ext i
      simp
    rw [hunion, Finset.card_univ, Fintype.card_fin]
  · intro c₁ _ c₂ _ hne
    refine Finset.disjoint_left.mpr fun i hi₁ hi₂ ↦ ?_
    exact hne ((Finset.mem_filter.mp hi₁).2.symm.trans (Finset.mem_filter.mp hi₂).2)

/-- Conditional null probability $\mathbb{P}(h_y = r \mid x = x_c)$ under independence of $X$ and
$Y$ (`WitterHoughtonNote2021.tex`, Eq. (8)):
`((n_c - 1).choose (r - 1) * (n - n_c).choose (h - r)) / (n - 1).choose (h - 1)` for `1 ≤ r ≤ h`,
and `0` otherwise. -/
noncomputable def condNullProb (n n_c h r : ℕ) : ℝ :=
  if 1 ≤ r ∧ r ≤ h then
    (((n_c - 1).choose (r - 1) : ℝ) * ((n - n_c).choose (h - r) : ℝ)) /
      (((n - 1).choose (h - 1) : ℝ))
  else 0

theorem condNullProb_def {n n_c h r : ℕ} (hr1 : 1 ≤ r) (hrh : r ≤ h) :
    condNullProb n n_c h r =
      (((n_c - 1).choose (r - 1) : ℝ) * ((n - n_c).choose (h - r) : ℝ)) /
        (((n - 1).choose (h - 1) : ℝ)) := by
  simp [condNullProb, hr1, hrh]

theorem condNullProb_eq_hypergeometricWeight_toReal
    {n n_c h r : ℕ} (hnc1 : 1 ≤ n_c) (hr1 : 1 ≤ r) (hrh : r ≤ h) :
    condNullProb n n_c h r =
      (TauCeti.Probability.hypergeometricWeight (n - 1) (n_c - 1) (h - 1) (r - 1)).toReal := by
  have hle : r - 1 ≤ h - 1 := Nat.sub_le_sub_right hrh 1
  have hsub1 : (n - 1) - (n_c - 1) = n - n_c := by omega
  have hsub2 : (h - 1) - (r - 1) = h - r := by omega
  rw [condNullProb_def hr1 hrh, TauCeti.Probability.hypergeometricWeight_of_le hle, hsub1, hsub2]
  rw [ENNReal.toReal_div, ENNReal.toReal_mul,
    ENNReal.toReal_natCast, ENNReal.toReal_natCast, ENNReal.toReal_natCast]

theorem sum_condNullProb
    {n n_c h : ℕ} (hnc1 : 1 ≤ n_c) (hncn : n_c ≤ n) (hh1 : 1 ≤ h) (hhn : h ≤ n) :
    ∑ r ∈ Finset.Icc 1 h, condNullProb n n_c h r = 1 := by
  have hK : n_c - 1 ≤ n - 1 := by omega
  have hm : h - 1 ≤ n - 1 := by omega
  have hsum := congrArg ENNReal.toReal (TauCeti.Probability.sum_hypergeometricWeight hK hm)
  rw [ENNReal.toReal_one, ENNReal.toReal_sum] at hsum
  · rw [← hsum]
    refine Finset.sum_bij (fun r _ ↦ r - 1) ?_ ?_ ?_ ?_
    · intro r hr
      rcases Finset.mem_Icc.mp hr with ⟨hr1, hrh⟩
      exact Finset.mem_range.mpr (by omega)
    · intro r₁ hr₁ r₂ hr₂ h_eq
      rcases Finset.mem_Icc.mp hr₁ with ⟨hr1, _⟩
      rcases Finset.mem_Icc.mp hr₂ with ⟨hr2, _⟩
      omega
    · intro k hk
      have hk' : k < (h - 1) + 1 := Finset.mem_range.mp hk
      exact ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro r hr
      rcases Finset.mem_Icc.mp hr with ⟨hr1, hrh⟩
      exact condNullProb_eq_hypergeometricWeight_toReal hnc1 hr1 hrh
  · intro k _
    exact TauCeti.Probability.hypergeometricWeight_ne_top (n - 1) (n_c - 1) (h - 1) k hm

/-- Marginal null probability $\mathbb{P}(h_y = r) = \sum_{c \in \mathcal{X}} \frac{n_c}{n}
\mathbb{P}(h_y = r \mid x = x_c)$ (`WitterHoughtonNote2021.tex`, Eq. (7)). -/
noncomputable def marginalNullProb (x : Fin n → 𝒳) (h r : ℕ) : ℝ :=
  ∑ c : 𝒳, ((labelCount x c : ℝ) / (n : ℝ)) * condNullProb n (labelCount x c) h r

theorem marginalNullProb_def (x : Fin n → 𝒳) (h r : ℕ) :
    marginalNullProb x h r =
      ∑ c : 𝒳, ((labelCount x c : ℝ) / (n : ℝ)) * condNullProb n (labelCount x c) h r := by
  unfold marginalNullProb
  rfl

theorem sum_marginalNullProb
    {x : Fin n → 𝒳} {h : ℕ} (hn1 : 1 ≤ n) (hh1 : 1 ≤ h) (hhn : h ≤ n) :
    ∑ r ∈ Finset.Icc 1 h, marginalNullProb x h r = 1 := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp_rw [marginalNullProb_def]
  rw [Finset.sum_comm]
  have hterm :
      ∀ c : 𝒳,
        ∑ r ∈ Finset.Icc 1 h,
          ((labelCount x c : ℝ) / (n : ℝ)) * condNullProb n (labelCount x c) h r =
          (labelCount x c : ℝ) / (n : ℝ) := by
    intro c
    rw [← Finset.mul_sum]
    by_cases hc : labelCount x c = 0
    · simp [hc]
    · have hc1 : 1 ≤ labelCount x c := Nat.one_le_iff_ne_zero.mpr hc
      have hcn : labelCount x c ≤ n := by
        unfold labelCount
        calc
          (Finset.univ.filter fun i : Fin n ↦ x i = c).card ≤
              (Finset.univ : Finset (Fin n)).card :=
            Finset.card_le_card (Finset.filter_subset _ _)
          _ = n := Fintype.card_fin n
      rw [sum_condNullProb hc1 hcn hh1 hhn, mul_one]
  simp_rw [hterm, ← Finset.sum_div]
  have hsum_nc : (∑ c : 𝒳, (labelCount x c : ℝ)) = (n : ℝ) := by
    exact_mod_cast sum_labelCount x
  rw [hsum_nc, div_self hn_ne]

/-- The exact independence bias $I_b$ of the Kozachenko–Leonenko discrete-metric estimator
(`WitterHoughtonNote2021.tex`, Eqs. (4) and (7)):
`I_b = ∑ r ∈ Icc 1 h, P(h_y = r) * log₂ (n_x * r / h)`. -/
noncomputable def biasEstimate (x : Fin n → 𝒳) (h : ℕ) : ℝ :=
  ∑ r ∈ Finset.Icc 1 h,
    marginalNullProb x h r * Real.logb 2 ((Fintype.card 𝒳 : ℝ) * (r : ℝ) / (h : ℝ))

theorem biasEstimate_def (x : Fin n → 𝒳) (h : ℕ) :
    biasEstimate x h =
      ∑ r ∈ Finset.Icc 1 h,
        marginalNullProb x h r * Real.logb 2 ((Fintype.card 𝒳 : ℝ) * (r : ℝ) / (h : ℝ)) := by
  unfold biasEstimate
  rfl

theorem biasEstimate_comp_perm (x : Fin n → 𝒳) (σ : Equiv.Perm (Fin n)) (h : ℕ) :
    biasEstimate (x ∘ σ) h = biasEstimate x h := by
  simp only [biasEstimate_def, marginalNullProb_def, labelCount_comp_perm]

/-- The bias-corrected Kozachenko–Leonenko discrete-metric mutual information estimator
$I_e = I_0 - I_b$ (`WitterHoughtonNote2021.tex`, Eq. (10)). -/
noncomputable def unbiasedMIEstimate (x : Fin n → 𝒳) (y : Fin n → 𝒴) (h : ℕ) : ℝ :=
  rawMIEstimate x y h - biasEstimate x h

theorem unbiasedMIEstimate_def (x : Fin n → 𝒳) (y : Fin n → 𝒴) (h : ℕ) :
    unbiasedMIEstimate x y h = rawMIEstimate x y h - biasEstimate x h := by
  unfold unbiasedMIEstimate
  rfl

/-- The literal expanded expression printed in `WitterHoughtonNote2021.tex`, Eq. (9) (line 154),
which replaces $n_x$ by $n_c$ inside the base-2 logarithm. Recorded for counterexample
verification in `README.md#formalization-notes`. -/
noncomputable def printedEq9BiasEstimate (x : Fin n → 𝒳) (h : ℕ) : ℝ :=
  ∑ r ∈ Finset.Icc 1 h, ∑ c : 𝒳,
    ((labelCount x c : ℝ) / (n : ℝ)) * condNullProb n (labelCount x c) h r *
      Real.logb 2 ((labelCount x c : ℝ) * (r : ℝ) / (h : ℝ))

theorem printedEq9BiasEstimate_def (x : Fin n → 𝒳) (h : ℕ) :
    printedEq9BiasEstimate x h =
      ∑ r ∈ Finset.Icc 1 h, ∑ c : 𝒳,
        ((labelCount x c : ℝ) / (n : ℝ)) * condNullProb n (labelCount x c) h r *
          Real.logb 2 ((labelCount x c : ℝ) * (r : ℝ) / (h : ℝ)) := by
  unfold printedEq9BiasEstimate
  rfl

end Estimator

end Papers.arxiv_2105_08682
