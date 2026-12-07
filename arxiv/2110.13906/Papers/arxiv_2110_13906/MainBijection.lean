module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Irving, Amarpreet Rattan,
   "$k$-Factorizations of the full cycle and generalized Mahonian statistics on $k$-forests",
   arXiv:2110.13906 (v2), https://arxiv.org/abs/2110.13906, DOI:
   https://doi.org/10.1016/j.aam.2023.102566. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.LabeledTree.ForestMahonian
public import Papers.arxiv_2110_13906.BaseBijection
public import Papers.arxiv_2110_13906.WeightedCollapse

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Main Bijection `\mathsc{jcdal} : \mathcal{F}_n^k \simeq \mathcal{R}_n^k` (Theorem 1.2,
Corollary 1.3, Propositions 3.1 & 3.4)

This module constructs the lower and upper transposition decompositions `lowerDecomp` and
`upperDecomp` on minimal `k`-factorizations, establishes the composite bijection
`jcdalEquiv : {f // f ∈ minKFactorizations k n} ≃ RootedKForest k n` (`\phi = \mathsc{jcdal}`),
proves Proposition 3.1, proves compatibility of the upper-decomposition
pipeline `\mathsc{join} \circ \mathsc{cda} \circ \widehat{\mathsc{lower}} = \mathsc{jcdal}`, and
deduces Proposition 3.4, Theorem 1.2, and
Corollary 1.3.

All results are proved under standard Lean axioms.

## Main declarations

* `lowerDecomp`, `lowerDecompFact`, `lowerDecomp_injective`, `cycleEntry_strictMono`,
  `cda_lowerDecomp_isRStar`, `lowerToRStarEquiv`:
  lower decomposition `\brkmap : \mathcal{F}_n^k \to \mathcal{F}_{kn}`, increasing cycle entries,
  and bijection onto `RStar k n`.
* `jcdalEquiv`, `jcdal`, `card_minKFactorizations`:
  composite bijection `\phi = \mathsc{jcdal} : \mathcal{F}_n^k \simeq \mathcal{R}_n^k` and
  Fuss–Catalan / Raney enumeration `|\mathcal{F}_n^k| = (kn + 1)^(n - 1)`.
* `areaK_eq_area_lowerDecomp_sub`, `cosemiareaK_eq_coarea_lowerDecomp`, `prop_mainA`:
  identities `\eqref{eq:compareareas}` and Proposition 3.1.
* `upperDecomp`, `upperDecompFact`, `cda_upperDecomp_isRHat`,
  `joinRHat_cda_upperDecomp_eq_jcdal`, `prop_mainB`:
  upper decomposition `\hatbrkmap`, exact equality with `\mathsc{jcdal}`, and Proposition 3.4.
* `thm_maintheorem`, `phiHatEquiv`, `cor_maincor`:
  Theorem 1.2 and Corollary 1.3.

## Source correspondence

* `kparking.tex` (`arXiv:2110.13906v2`):
  Theorem 1.2, Corollary 1.3, Section 3.1,
  Proposition 3.1 (`\label{prop:mainA}`, `\eqref{eq:compareareas}`), and Proposition 3.4
  (`\label{prop:mainB}`, `\eqref{eq:areaanal}`, `\eqref{eq:hatforestanal}`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2110_13906

/-! ### 1. Lower Decomposition `lowerDecomp` and Bijection `\mathsc{jcdal}` -/

/-- Lower transposition decomposition `\brkmap : \mathcal{F}_n^k \to \mathcal{F}_{kn}` replacing
each `(k + 1)`-cycle `(a_j^0, a_j^1, ..., a_j^k)` by `(a_j^0 a_j^1)(a_j^0 a_j^2)...(a_j^0 a_j^k)`
indexed via `blockVertex k n`. -/
def lowerDecomp (k : ℕ) {n : ℕ} (f : Fin n → Equiv.Perm (Fin (k * n + 1))) :
    Fin (k * n) → Equiv.Perm (Fin (k * n + 1)) := fun idx ↦
  let p := ofLex ((blockVertex k n).symm idx)
  Equiv.swap (cycleEntry k (f p.1) 0) (cycleEntry k (f p.1) p.2.succ)

/-- Definitional unfolding of `lowerDecomp`. -/
theorem lowerDecomp_def (k : ℕ) {n : ℕ} (f : Fin n → Equiv.Perm (Fin (k * n + 1))) :
    lowerDecomp k f = fun idx ↦
      let p := ofLex ((blockVertex k n).symm idx)
      Equiv.swap (cycleEntry k (f p.1) 0) (cycleEntry k (f p.1) p.2.succ) := by rfl

/-- Evaluating `lowerDecomp k f` at `blockVertex k n (toLex (j, r))` yields
`(a_j^0, a_j^{r+1})`. -/
@[simp, grind =]
theorem lowerDecomp_blockVertex {k n : ℕ} (f : Fin n → Equiv.Perm (Fin (k * n + 1)))
    (j : Fin n) (r : Fin k) :
    lowerDecomp k f (blockVertex k n (toLex (j, r))) =
      Equiv.swap (cycleEntry k (f j) 0) (cycleEntry k (f j) r.succ) := by
  rw [lowerDecomp_def]; dsimp only; rw [(blockVertex k n).symm_apply_apply]; rfl

/-- For every `f ∈ minKFactorizations k n`, `lowerDecomp k f` is a minimal transposition
factorization of `fullCycle (k * n)`. -/
theorem isMinFactorization_lowerDecomp {k n : ℕ}
    (f : {f // f ∈ minKFactorizations k n}) :
    IsMinFactorization (k * n) (lowerDecomp k f.1) := by
  obtain ⟨hcyc, hprod⟩ := isMinKFactorization_iff.mp (mem_minKFactorizations.mp f.2)
  rw [isMinFactorization_iff]
  refine ⟨fun idx ↦ ?_, ?_⟩
  · let p := ofLex ((blockVertex k n).symm idx)
    exact isKPlusOneCycle_one_swap ((hcyc p.1).cycleEntry_zero_lt (Fin.succ_ne_zero p.2))
  · rw [permProdLR_blocks (k := k) (n := n) (lowerDecomp k f.1)]
    have hblk : (fun j : Fin n ↦ permProdLR (fun r : Fin k ↦
          lowerDecomp k f.1 ⟨j.1 * k + r.1,
            Nat.lt_of_lt_of_le (Nat.add_lt_add_left r.2 (j.1 * k))
              (Nat.mul_comm n k ▸ Nat.succ_mul j.1 k ▸ Nat.mul_le_mul_right k j.2)⟩)) =
        f.1 := by
      funext j
      have hinner : (fun r : Fin k ↦ lowerDecomp k f.1 ⟨j.1 * k + r.1,
            Nat.lt_of_lt_of_le (Nat.add_lt_add_left r.2 (j.1 * k))
              (Nat.mul_comm n k ▸ Nat.succ_mul j.1 k ▸ Nat.mul_le_mul_right k j.2)⟩) =
          fun r : Fin k ↦ Equiv.swap (cycleEntry k (f.1 j) 0) (cycleEntry k (f.1 j) r.succ) :=
        funext fun r ↦ (congrArg (lowerDecomp k f.1)
          (Fin.ext (blockVertex_apply k n j r).symm)).trans (lowerDecomp_blockVertex f.1 j r)
      rw [hinner, (hcyc j).permProdLR_lower_swaps]
    rw [hblk, hprod]

/-- Bundled lower decomposition `lowerDecompFact f : {g // g ∈ minFactorizations (k * n)}`. -/
noncomputable def lowerDecompFact {k n : ℕ} (f : {f // f ∈ minKFactorizations k n}) :
    {g // g ∈ minFactorizations (k * n)} :=
  ⟨lowerDecomp k f.1, mem_minFactorizations.mpr (isMinFactorization_lowerDecomp f)⟩

/-- Coercion of `lowerDecompFact f` is `lowerDecomp k f.1`. -/
@[simp, grind =]
theorem lowerDecompFact_coe {k n : ℕ} (f : {f // f ∈ minKFactorizations k n}) :
    (lowerDecompFact f).1 = lowerDecomp k f.1 := by rfl

/-- `lowerDecomp k` is injective on `minKFactorizations k n`. -/
theorem lowerDecomp_injective (k n : ℕ) :
    Function.Injective (fun f : {f // f ∈ minKFactorizations k n} ↦ lowerDecomp k f.1) := by
  intro f₁ f₂ heq
  obtain ⟨hcyc₁, _⟩ := isMinKFactorization_iff.mp (mem_minKFactorizations.mp f₁.2)
  obtain ⟨hcyc₂, _⟩ := isMinKFactorization_iff.mp (mem_minKFactorizations.mp f₂.2)
  refine Subtype.ext (funext fun j ↦ ?_)
  rw [← (hcyc₁ j).permProdLR_lower_swaps, ← (hcyc₂ j).permProdLR_lower_swaps]
  refine congrArg permProdLR (funext fun r ↦ ?_)
  have h1 := lowerDecomp_blockVertex f₁.1 j r
  have h2 := lowerDecomp_blockVertex f₂.1 j r
  dsimp only at heq
  rw [heq] at h1
  exact h1.symm.trans h2

/-- Left endpoint of `lowerDecomp k f.1` at `(j, r)` is `cycleEntry k (f.1 j) 0`. -/
@[grind =]
theorem leftEnd_lowerDecomp_blockVertex {k n : ℕ} (f : {f // f ∈ minKFactorizations k n})
    (j : Fin n) (r : Fin k) :
    leftEnd (lowerDecomp k f.1 (blockVertex k n (toLex (j, r)))) = cycleEntry k (f.1 j) 0 := by
  obtain ⟨hcyc, _⟩ := isMinKFactorization_iff.mp (mem_minKFactorizations.mp f.2)
  rw [lowerDecomp_blockVertex,
    leftEnd_swap_of_lt ((hcyc j).cycleEntry_zero_lt (Fin.succ_ne_zero r))]

/-- Right endpoint of `lowerDecomp k f.1` at `(j, r)` is `cycleEntry k (f.1 j) r.succ`. -/
@[grind =]
theorem rightEnd_lowerDecomp_blockVertex {k n : ℕ} (f : {f // f ∈ minKFactorizations k n})
    (j : Fin n) (r : Fin k) :
    rightEnd (lowerDecomp k f.1 (blockVertex k n (toLex (j, r)))) =
      cycleEntry k (f.1 j) r.succ := by
  obtain ⟨hcyc, _⟩ := isMinKFactorization_iff.mp (mem_minKFactorizations.mp f.2)
  rw [lowerDecomp_blockVertex,
    rightEnd_swap_of_lt ((hcyc j).cycleEntry_zero_lt (Fin.succ_ne_zero r))]

/-- In any minimal `k`-factorization `f ∈ minKFactorizations k n`, the least-element-first entries
`a_j^0 < a_j^1 < ... < a_j^k` of every factor `f j` are strictly increasing. -/
theorem cycleEntry_strictMono {k n : ℕ} (f : {f // f ∈ minKFactorizations k n}) (j : Fin n) :
    StrictMono (cycleEntry k (f.1 j)) := by
  obtain ⟨hcyc, _⟩ := isMinKFactorization_iff.mp (mem_minKFactorizations.mp f.2)
  intro i₁ i₂ hii
  induction i₁ using Fin.cases with
  | zero =>
    exact (hcyc j).cycleEntry_zero_lt (ne_of_gt hii)
  | succ r₁ =>
    induction i₂ using Fin.cases with
    | zero => exact absurd hii (not_lt_of_gt (Fin.succ_pos r₁))
    | succ r₂ =>
      have hrr : r₁ < r₂ := Fin.succ_lt_succ_iff.mp hii
      let A := archOfFact (lowerDecompFact f)
      let e₁ := blockVertex k n (toLex (j, r₁))
      let e₂ := blockVertex k n (toLex (j, r₂))
      have hee : e₁ < e₂ := (blockVertex_lt_iff k n j j r₁ r₂).mpr (Or.inr ⟨rfl, hrr⟩)
      have hl₁ : A.leftEnd e₁ = cycleEntry k (f.1 j) 0 :=
        (archOfFact_leftEnd _ e₁).trans (leftEnd_lowerDecomp_blockVertex f j r₁)
      have hl₂ : A.leftEnd e₂ = cycleEntry k (f.1 j) 0 :=
        (archOfFact_leftEnd _ e₂).trans (leftEnd_lowerDecomp_blockVertex f j r₂)
      have hr₁ : A.rightEnd e₁ = cycleEntry k (f.1 j) r₁.succ :=
        (archOfFact_rightEnd _ e₁).trans (rightEnd_lowerDecomp_blockVertex f j r₁)
      have hr₂ : A.rightEnd e₂ = cycleEntry k (f.1 j) r₂.succ :=
        (archOfFact_rightEnd _ e₂).trans (rightEnd_lowerDecomp_blockVertex f j r₂)
      have hccw := A.ccwInc_otherEnd (v := cycleEntry k (f.1 j) 0)
        (Or.inl hl₁.symm) (Or.inl hl₂.symm) hee
      have ho₁ : A.otherEnd e₁ (cycleEntry k (f.1 j) 0) = cycleEntry k (f.1 j) r₁.succ := by
        rw [← hl₁, A.otherEnd_leftEnd, hr₁]
      have ho₂ : A.otherEnd e₂ (cycleEntry k (f.1 j) 0) = cycleEntry k (f.1 j) r₂.succ := by
        rw [← hl₂, A.otherEnd_leftEnd, hr₂]
      have hgt₁ := (hcyc j).cycleEntry_zero_lt (Fin.succ_ne_zero r₁)
      have hgt₂ := (hcyc j).cycleEntry_zero_lt (Fin.succ_ne_zero r₂)
      rw [ho₁, ho₂, ccwLt_iff_of_ne hgt₁.ne' hgt₂.ne'] at hccw
      rcases hccw with ⟨_, hbad⟩ | ⟨_, hok⟩
      · exact absurd hbad (not_lt_of_gt hgt₂)
      · exact hok

/-- Applying `cda` to `lowerDecompFact f` lands in `RStar k n` (`\eqref{eq:defbarroot}`). -/
theorem cda_lowerDecomp_isRStar {k n : ℕ} (f : {f // f ∈ minKFactorizations k n}) :
    IsRStar k n (cda (lowerDecompFact f)) := by
  rw [isRStar_iff]
  intro j i hi
  rw [cda_def, cdaEquiv_apply, hasseForest_isChild_iff]
  let A := archOfFact (lowerDecompFact f)
  let e₀ := blockVertex k n (toLex (j, ⟨i, Nat.lt_of_succ_lt hi⟩))
  let e₁ := blockVertex k n (toLex (j, ⟨i + 1, hi⟩))
  have he₁_val : e₁.1 = e₀.1 + 1 := blockVertex_succ_val k n j i hi
  have he₁_eq : (⟨e₀.1 + 1, he₁_val ▸ e₁.2⟩ : Fin (k * n)) = e₁ := Fin.ext he₁_val.symm
  change A.Covers e₁ e₀
  rw [← he₁_eq, ← A.leftEnd_eq_iff_covers_succ e₀ (he₁_val ▸ e₁.2), he₁_eq]
  change (archOfFact (lowerDecompFact f)).leftEnd e₀ =
    (archOfFact (lowerDecompFact f)).leftEnd e₁
  rw [archOfFact_leftEnd, archOfFact_leftEnd, lowerDecompFact_coe,
    leftEnd_lowerDecomp_blockVertex, leftEnd_lowerDecomp_blockVertex]

private noncomputable def rStarToMinKFact {k n : ℕ} (hk : 1 ≤ k) (F : RStar k n) :
    {f // f ∈ minKFactorizations k n} := by
  let g := (cdaEquiv (k * n)).symm F.1
  have hg_cda : cda g = F.1 := (cda_def g).trans ((cdaEquiv (k * n)).apply_symm_apply F.1)
  have hg_rstar : IsRStar k n (cda g) := hg_cda.symm ▸ F.2
  have hg_min := isMinFactorization_iff.mp (mem_minFactorizations.mp g.2)
  let A := archOfFact g
  have hl_const : ∀ (j : Fin n) (r : Fin k),
      leftEnd (g.1 (blockVertex k n (toLex (j, r)))) =
        leftEnd (g.1 (blockVertex k n (toLex (j, ⟨0, hk⟩)))) := by
    intro j r
    obtain ⟨m, hm⟩ := r
    induction m with
    | zero => rfl
    | succ m ihm =>
      have hc := (isRStar_iff.mp hg_rstar) j m hm
      rw [cda_def, cdaEquiv_apply, hasseForest_isChild_iff] at hc
      let e₀ := blockVertex k n (toLex (j, ⟨m, Nat.lt_of_succ_lt hm⟩))
      let e₁ := blockVertex k n (toLex (j, ⟨m + 1, hm⟩))
      have he₁_val : e₁.1 = e₀.1 + 1 := blockVertex_succ_val k n j m hm
      have he₁_eq : (⟨e₀.1 + 1, he₁_val ▸ e₁.2⟩ : Fin (k * n)) = e₁ := Fin.ext he₁_val.symm
      change A.Covers e₁ e₀ at hc
      rw [← he₁_eq] at hc
      have hle_eq := (A.leftEnd_eq_iff_covers_succ e₀ (he₁_val ▸ e₁.2)).mpr hc
      rw [he₁_eq, archOfFact_leftEnd, archOfFact_leftEnd] at hle_eq
      exact hle_eq.symm.trans (ihm (Nat.lt_of_succ_lt hm))
  have hr_mono : ∀ (j : Fin n) {r₁ r₂ : Fin k}, r₁ < r₂ →
      rightEnd (g.1 (blockVertex k n (toLex (j, r₁)))) <
        rightEnd (g.1 (blockVertex k n (toLex (j, r₂)))) := by
    intro j r₁ r₂ hrr
    let e₁ := blockVertex k n (toLex (j, r₁))
    let e₂ := blockVertex k n (toLex (j, r₂))
    let a₀ := leftEnd (g.1 (blockVertex k n (toLex (j, ⟨0, hk⟩))))
    have hee : e₁ < e₂ := (blockVertex_lt_iff k n j j r₁ r₂).mpr (Or.inr ⟨rfl, hrr⟩)
    have hl₁ : A.leftEnd e₁ = a₀ := (archOfFact_leftEnd g e₁).trans (hl_const j r₁)
    have hl₂ : A.leftEnd e₂ = a₀ := (archOfFact_leftEnd g e₂).trans (hl_const j r₂)
    have hccw := A.ccwInc_otherEnd (v := a₀) (Or.inl hl₁.symm) (Or.inl hl₂.symm) hee
    have ho₁ : A.otherEnd e₁ a₀ = rightEnd (g.1 e₁) := by
      rw [← hl₁, A.otherEnd_leftEnd, archOfFact_rightEnd]
    have ho₂ : A.otherEnd e₂ a₀ = rightEnd (g.1 e₂) := by
      rw [← hl₂, A.otherEnd_leftEnd, archOfFact_rightEnd]
    have hlt₁ : a₀ < rightEnd (g.1 e₁) := by
      dsimp only [a₀]; rw [← hl_const j r₁]; exact (hg_min.1 e₁).leftEnd_lt_rightEnd
    have hlt₂ : a₀ < rightEnd (g.1 e₂) := by
      dsimp only [a₀]; rw [← hl_const j r₂]; exact (hg_min.1 e₂).leftEnd_lt_rightEnd
    rw [ho₁, ho₂, ccwLt_iff_of_ne hlt₁.ne' hlt₂.ne'] at hccw
    rcases hccw with ⟨_, hbad⟩ | ⟨_, hok⟩
    · exact absurd hbad (not_lt_of_gt hlt₂)
    · exact hok
  let a : Fin n → Fin (k + 1) → Fin (k * n + 1) := fun j ↦
    Fin.cases (leftEnd (g.1 (blockVertex k n (toLex (j, ⟨0, hk⟩)))))
      (fun r : Fin k ↦ rightEnd (g.1 (blockVertex k n (toLex (j, r)))))
  have ha_mono : ∀ j : Fin n, StrictMono (a j) := by
    intro j i₁ i₂ hii
    induction i₁ using Fin.cases with
    | zero =>
      induction i₂ using Fin.cases with
      | zero => exact absurd hii (lt_irrefl 0)
      | succ r₂ =>
        dsimp only [a, Fin.cases_zero, Fin.cases_succ]
        rw [← hl_const j r₂]
        exact (hg_min.1 _).leftEnd_lt_rightEnd
    | succ r₁ =>
      induction i₂ using Fin.cases with
      | zero => exact absurd hii (not_lt_of_gt (Fin.succ_pos r₁))
      | succ r₂ =>
        dsimp only [a, Fin.cases_succ]
        exact hr_mono j (Fin.succ_lt_succ_iff.mp hii)
  let f : Fin n → Equiv.Perm (Fin (k * n + 1)) := fun j ↦ cycleOfTuple (a j)
  have hf_cyc : ∀ j : Fin n, IsKPlusOneCycle k (f j) ∧ cycleEntry k (f j) = a j := fun j ↦
    isKPlusOneCycle_cycleOfTuple hk (ha_mono j).injective
      (fun i ↦ (ha_mono j).monotone (Fin.zero_le i))
  refine ⟨f, mem_minKFactorizations.mpr (isMinKFactorization_iff.mpr ⟨fun j ↦ (hf_cyc j).1, ?_⟩)⟩
  have hlow_eq : permProdLR f = permProdLR g.1 := by
    rw [permProdLR_blocks (k := k) (n := n) g.1]
    refine congrArg permProdLR (funext fun j ↦ ?_)
    have hinner : (fun r : Fin k ↦ g.1 ⟨j.1 * k + r.1,
          Nat.lt_of_lt_of_le (Nat.add_lt_add_left r.2 (j.1 * k))
            (Nat.mul_comm n k ▸ Nat.succ_mul j.1 k ▸ Nat.mul_le_mul_right k j.2)⟩) =
        fun r : Fin k ↦ Equiv.swap (a j 0) (a j r.succ) := by
      funext r
      let e := blockVertex k n (toLex (j, r))
      refine (congrArg g.1 (Fin.ext (blockVertex_apply k n j r).symm)).trans ?_
      dsimp only [a, Fin.cases_zero, Fin.cases_succ]
      rw [← hl_const j r]
      exact ((hg_min.1 e).swap_leftEnd_rightEnd).symm
    rw [hinner, permProdLR_lower_swaps_eq_cycleOfTuple (ha_mono j).injective]
  exact hlow_eq.trans hg_min.2

/-- Bijection `lowerToRStarEquiv hk : {f // f ∈ minKFactorizations k n} ≃ RStar k n` induced by
`\mathsc{cda} \circ \brkmap` (`1 ≤ k`). -/
noncomputable def lowerToRStarEquiv {k n : ℕ} (hk : 1 ≤ k) :
    {f // f ∈ minKFactorizations k n} ≃ RStar k n where
  toFun f := ⟨cda (lowerDecompFact f), cda_lowerDecomp_isRStar f⟩
  invFun := rStarToMinKFact hk
  left_inv f := by
    apply lowerDecomp_injective k n
    let F : RStar k n := ⟨cda (lowerDecompFact f), cda_lowerDecomp_isRStar f⟩
    change lowerDecomp k (rStarToMinKFact hk F).1 = lowerDecomp k f.1
    funext idx
    let p := ofLex ((blockVertex k n).symm idx)
    have hidx : blockVertex k n (toLex (p.1, p.2)) = idx := by
      change blockVertex k n (toLex (ofLex ((blockVertex k n).symm idx))) = idx; simp
    rw [← hidx, lowerDecomp_blockVertex, lowerDecomp_blockVertex]
    have hg_eq : (cdaEquiv (k * n)).symm F.1 = lowerDecompFact f := by
      change (cdaEquiv (k * n)).symm (cda (lowerDecompFact f)) = lowerDecompFact f
      rw [cda_def, Equiv.symm_apply_apply]
    dsimp only [rStarToMinKFact]
    have h1 : leftEnd (((cdaEquiv (k * n)).symm F.1).1
        (blockVertex k n (toLex (p.1, ⟨0, hk⟩)))) = cycleEntry k (f.1 p.1) 0 := by
      rw [hg_eq, lowerDecompFact_coe, leftEnd_lowerDecomp_blockVertex]
    have h2 : ∀ r : Fin k, rightEnd (((cdaEquiv (k * n)).symm F.1).1
        (blockVertex k n (toLex (p.1, r)))) = cycleEntry k (f.1 p.1) r.succ := fun r ↦ by
      rw [hg_eq, lowerDecompFact_coe, rightEnd_lowerDecomp_blockVertex]
    let aF : Fin (k + 1) → Fin (k * n + 1) :=
      Fin.cases (leftEnd (((cdaEquiv (k * n)).symm F.1).1
          (blockVertex k n (toLex (p.1, ⟨0, hk⟩)))))
        (fun r : Fin k ↦ rightEnd (((cdaEquiv (k * n)).symm F.1).1
          (blockVertex k n (toLex (p.1, r)))))
    have haF : aF = cycleEntry k (f.1 p.1) := by
      funext i
      cases i using Fin.cases with
      | zero => exact h1
      | succ r => exact h2 r
    have hce : cycleEntry k (cycleOfTuple aF) = aF :=
      (isKPlusOneCycle_cycleOfTuple hk
        (haF.symm ▸ (cycleEntry_strictMono f p.1).injective)
        (fun i ↦ haF.symm ▸ (cycleEntry_strictMono f p.1).monotone (Fin.zero_le i))).2
    change Equiv.swap (cycleEntry k (cycleOfTuple aF) 0)
      (cycleEntry k (cycleOfTuple aF) p.2.succ) = _
    rw [hce, haF]
  right_inv F := by
    apply Subtype.ext
    dsimp only
    rw [cda_def]
    apply (cdaEquiv (k * n)).symm.injective
    rw [Equiv.symm_apply_apply]
    apply Subtype.ext
    funext idx
    let p := ofLex ((blockVertex k n).symm idx)
    have hidx : blockVertex k n (toLex (p.1, p.2)) = idx := by
      change blockVertex k n (toLex (ofLex ((blockVertex k n).symm idx))) = idx; simp
    rw [← hidx, lowerDecompFact_coe, lowerDecomp_blockVertex]
    let g := (cdaEquiv (k * n)).symm F.1
    have hg_min := isMinFactorization_iff.mp (mem_minFactorizations.mp g.2)
    have hg_cda : cda g = F.1 := (cda_def g).trans ((cdaEquiv (k * n)).apply_symm_apply F.1)
    have hg_rstar : IsRStar k n (cda g) := hg_cda.symm ▸ F.2
    let A := archOfFact g
    have hl_const : ∀ r : Fin k,
        leftEnd (g.1 (blockVertex k n (toLex (p.1, r)))) =
          leftEnd (g.1 (blockVertex k n (toLex (p.1, ⟨0, hk⟩)))) := by
      intro ⟨m, hm⟩
      induction m with
      | zero => rfl
      | succ m ihm =>
        have hc := (isRStar_iff.mp hg_rstar) p.1 m hm
        rw [cda_def, cdaEquiv_apply, hasseForest_isChild_iff] at hc
        let e₀ := blockVertex k n (toLex (p.1, ⟨m, Nat.lt_of_succ_lt hm⟩))
        let e₁ := blockVertex k n (toLex (p.1, ⟨m + 1, hm⟩))
        have he₁_val : e₁.1 = e₀.1 + 1 := blockVertex_succ_val k n p.1 m hm
        have he₁_eq : (⟨e₀.1 + 1, he₁_val ▸ e₁.2⟩ : Fin (k * n)) = e₁ := Fin.ext he₁_val.symm
        change A.Covers e₁ e₀ at hc
        rw [← he₁_eq] at hc
        have hle_eq := (A.leftEnd_eq_iff_covers_succ e₀ (he₁_val ▸ e₁.2)).mpr hc
        rw [he₁_eq, archOfFact_leftEnd, archOfFact_leftEnd] at hle_eq
        exact hle_eq.symm.trans (ihm (Nat.lt_of_succ_lt hm))
    let aF : Fin (k + 1) → Fin (k * n + 1) :=
      Fin.cases (leftEnd (g.1 (blockVertex k n (toLex (p.1, ⟨0, hk⟩)))))
        (fun r : Fin k ↦ rightEnd (g.1 (blockVertex k n (toLex (p.1, r)))))
    have haF_inj : Function.Injective aF := by
      have hsm : StrictMono aF := by
        intro i₁ i₂ hii
        induction i₁ using Fin.cases with
        | zero =>
          induction i₂ using Fin.cases with
          | zero => exact absurd hii (lt_irrefl 0)
          | succ r₂ =>
            dsimp only [aF, Fin.cases_zero, Fin.cases_succ]
            rw [← hl_const r₂]; exact (hg_min.1 _).leftEnd_lt_rightEnd
        | succ r₁ =>
          induction i₂ using Fin.cases with
          | zero => exact absurd hii (not_lt_of_gt (Fin.succ_pos r₁))
          | succ r₂ =>
            dsimp only [aF, Fin.cases_succ]
            have hrr : r₁ < r₂ := Fin.succ_lt_succ_iff.mp hii
            let e₁ := blockVertex k n (toLex (p.1, r₁))
            let e₂ := blockVertex k n (toLex (p.1, r₂))
            let a₀ := leftEnd (g.1 (blockVertex k n (toLex (p.1, ⟨0, hk⟩))))
            have hee : e₁ < e₂ := (blockVertex_lt_iff k n p.1 p.1 r₁ r₂).mpr (Or.inr ⟨rfl, hrr⟩)
            have hl₁ : A.leftEnd e₁ = a₀ := (archOfFact_leftEnd g e₁).trans (hl_const r₁)
            have hl₂ : A.leftEnd e₂ = a₀ := (archOfFact_leftEnd g e₂).trans (hl_const r₂)
            have hccw := A.ccwInc_otherEnd (v := a₀) (Or.inl hl₁.symm) (Or.inl hl₂.symm) hee
            have ho₁ : A.otherEnd e₁ a₀ = rightEnd (g.1 e₁) := by
              rw [← hl₁, A.otherEnd_leftEnd, archOfFact_rightEnd]
            have ho₂ : A.otherEnd e₂ a₀ = rightEnd (g.1 e₂) := by
              rw [← hl₂, A.otherEnd_leftEnd, archOfFact_rightEnd]
            have hlt₁ : a₀ < rightEnd (g.1 e₁) := by
              dsimp only [a₀]; rw [← hl_const r₁]; exact (hg_min.1 e₁).leftEnd_lt_rightEnd
            have hlt₂ : a₀ < rightEnd (g.1 e₂) := by
              dsimp only [a₀]; rw [← hl_const r₂]; exact (hg_min.1 e₂).leftEnd_lt_rightEnd
            rw [ho₁, ho₂, ccwLt_iff_of_ne hlt₁.ne' hlt₂.ne'] at hccw
            rcases hccw with ⟨_, hbad⟩ | ⟨_, hok⟩
            exacts [absurd hbad (not_lt_of_gt hlt₂), hok]
      exact hsm.injective
    have haF_min : ∀ i : Fin (k + 1), aF 0 ≤ aF i := fun i ↦ by
      cases i using Fin.cases with
      | zero => exact le_rfl
      | succ r =>
        dsimp only [aF, Fin.cases_zero, Fin.cases_succ]
        rw [← hl_const r]; exact (hg_min.1 _).leftEnd_lt_rightEnd.le
    have hce := (isKPlusOneCycle_cycleOfTuple hk haF_inj haF_min).2
    change Equiv.swap (cycleEntry k (cycleOfTuple aF) 0)
        (cycleEntry k (cycleOfTuple aF) p.2.succ) =
      g.1 (blockVertex k n (toLex (p.1, p.2)))
    rw [hce]
    dsimp only [aF, Fin.cases_zero, Fin.cases_succ]
    rw [← hl_const p.2]
    exact (hg_min.1 _).swap_leftEnd_rightEnd

/-- Explicit composite bijection `\phi = \mathsc{jcdal} : \mathcal{F}_n^k \simeq \mathcal{R}_n^k`
(`joinRStar ∘ cda ∘ lowerDecomp`) for `1 ≤ k`. -/
noncomputable def jcdalEquiv {k n : ℕ} (hk : 1 ≤ k) :
    {f // f ∈ minKFactorizations k n} ≃ RootedKForest k n :=
  (lowerToRStarEquiv hk).trans (joinRStarEquiv hk)

/-- Function wrapper `\mathsc{jcdal}(f)` for `jcdalEquiv hk f`. -/
noncomputable def jcdal {k n : ℕ} (hk : 1 ≤ k) (f : {f // f ∈ minKFactorizations k n}) :
    RootedKForest k n :=
  jcdalEquiv hk f

/-- Definitional unfolding of `jcdal`. -/
theorem jcdal_def {k n : ℕ} (hk : 1 ≤ k) (f : {f // f ∈ minKFactorizations k n}) :
    jcdal hk f = jcdalEquiv hk f := by rfl

/-- Forward evaluation of `jcdalEquiv hk`. -/
@[simp, grind =]
theorem jcdalEquiv_apply {k n : ℕ} (hk : 1 ≤ k) (f : {f // f ∈ minKFactorizations k n}) :
    jcdalEquiv hk f = joinRStar hk ⟨cda (lowerDecompFact f), cda_lowerDecomp_isRStar f⟩ := by
  rw [jcdalEquiv, Equiv.trans_apply, joinRStarEquiv_apply]; rfl

/-- Enumeration `|\mathcal{F}_n^k| = (kn + 1)^(n - 1)` for `1 ≤ k` and `1 ≤ n`. -/
theorem card_minKFactorizations (k n : ℕ) (hk : 1 ≤ k) (hn : 1 ≤ n) :
    (minKFactorizations k n).card = (k * n + 1) ^ (n - 1) := by
  rw [← Fintype.card_coe, Fintype.card_congr (jcdalEquiv hk), card_rootedKForest k n hn]

/-! ### 2. Area/Cosemiarea Identities (`\eqref{eq:compareareas}`) and Proposition 3.1 -/

/-- Identity `\eqref{eq:compareareas}` (first half):
`area_k(f) = area(\brk{f}) - n · k.choose 2`. -/
theorem areaK_eq_area_lowerDecomp_sub {k n : ℕ} (f : {f // f ∈ minKFactorizations k n}) :
    areaK k f.1 = area (lowerDecomp k f.1) - (n : ℤ) * (Nat.choose k 2 : ℤ) := by
  let e : Fin n × Fin k ≃ Fin (k * n) := toLex.trans (blockVertex k n).toEquiv
  rw [areaK_def, area_def, ← Equiv.sum_comp e, Fintype.sum_prod_type]
  have hinner : ∀ j : Fin n,
      ∑ r : Fin k, ((leftEnd (lowerDecomp k f.1 (e (j, r)))).1 : ℤ) =
        (k : ℤ) * ((cycleEntry k (f.1 j) 0).1 : ℤ) := fun j ↦ by
    have ht : ∀ r : Fin k, leftEnd (lowerDecomp k f.1 (e (j, r))) = cycleEntry k (f.1 j) 0 :=
      fun r ↦ leftEnd_lowerDecomp_blockVertex f j r
    simp_rw [ht]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  simp_rw [hinner]
  rw [← Finset.mul_sum]
  ring

/-- Identity `\eqref{eq:compareareas}` (second half):
`cosemiarea_k(f) = coarea(\brk{f})`. -/
theorem cosemiareaK_eq_coarea_lowerDecomp {k n : ℕ} (f : {f // f ∈ minKFactorizations k n}) :
    cosemiareaK k f.1 = coarea (lowerDecomp k f.1) := by
  let e : Fin n × Fin k ≃ Fin (k * n) := toLex.trans (blockVertex k n).toEquiv
  rw [cosemiareaK_def, coarea_def, ← Equiv.sum_comp e, Fintype.sum_prod_type, Finset.sum_comm]
  refine congrArg (· - (Nat.choose (k * n) 2 : ℤ))
    (Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_)
  change _ = (((rightEnd (lowerDecomp k f.1 (blockVertex k n (toLex (j, r))))).1 : ℤ) - 1)
  rw [rightEnd_lowerDecomp_blockVertex]

/-- **Proposition 3.1**: For `1 ≤ k`, `f ∈ minKFactorizations k n`, and
`F = jcdalEquiv hk f`, we have `area_k(f) = k · maj_k(F)`, `cosemiarea_k(f) = k · comaj(F)`, and
`a_j^k - a_j^0 = k · h(j)` for every `j : Fin n`. -/
theorem prop_mainA {k n : ℕ} (hk : 1 ≤ k) (f : {f // f ∈ minKFactorizations k n}) :
    let F := jcdalEquiv hk f
    areaK k f.1 = (k : ℤ) * (majK F : ℤ) ∧
      cosemiareaK k f.1 = (k : ℤ) * (F.isRootedForest.comaj : ℤ) ∧
      (∀ j : Fin n,
        (cycleEntry k (f.1 j) (Fin.last k)).1 - (cycleEntry k (f.1 j) 0).1 =
          k * F.isRootedForest.hookLength j) ∧
      (∀ j : Fin n,
        ((cycleEntry k (f.1 j) (Fin.last k)).1 : ℤ) - ((cycleEntry k (f.1 j) 0).1 : ℤ) =
          (k : ℤ) * (F.isRootedForest.hookLength j : ℤ)) := by
  intro F
  let FStar : RStar k n := ⟨cda (lowerDecompFact f), cda_lowerDecomp_isRStar f⟩
  obtain ⟨ha1, hc1, hh1, _⟩ := thm_kone (lowerDecompFact f)
  rw [← cda_def] at ha1 hc1 hh1
  obtain ⟨hmaj_join, hcomaj_join⟩ := lemma_majrel hk FStar
  have hF_eq : F = joinRStar hk FStar := jcdalEquiv_apply hk f
  have harea : areaK k f.1 = (k : ℤ) * (majK F : ℤ) := by
    rw [areaK_eq_area_lowerDecomp_sub f, ← lowerDecompFact_coe, ha1]
    change (FStar.1.2.maj : ℤ) - (n : ℤ) * (Nat.choose k 2 : ℤ) = (k : ℤ) * (majK F : ℤ)
    rw [hmaj_join, ← hF_eq]
    push_cast
    ring
  have hcosemi : cosemiareaK k f.1 = (k : ℤ) * (F.isRootedForest.comaj : ℤ) := by
    rw [cosemiareaK_eq_coarea_lowerDecomp f, ← lowerDecompFact_coe, hc1]
    change (FStar.1.2.comaj : ℤ) = (k : ℤ) * (F.isRootedForest.comaj : ℤ)
    rw [hcomaj_join, ← hF_eq]
    push_cast
    rfl
  have hhook_nat : ∀ j : Fin n,
      (cycleEntry k (f.1 j) (Fin.last k)).1 - (cycleEntry k (f.1 j) 0).1 =
        k * F.isRootedForest.hookLength j := by
    intro j
    let rTop : Fin k := ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩
    have hrTop_succ : rTop.succ = Fin.last k := Fin.ext (by dsimp [rTop]; omega)
    have hh := hh1 (blockVertex k n (toLex (j, rTop)))
    rw [lowerDecompFact_coe, leftEnd_lowerDecomp_blockVertex,
      rightEnd_lowerDecomp_blockVertex, hrTop_succ] at hh
    dsimp only [rTop] at hh
    have hscale := hookLength_joinRStar hk FStar j
    rw [← hF_eq] at hscale
    exact hh.symm.trans hscale
  have hhook_int : ∀ j : Fin n,
      ((cycleEntry k (f.1 j) (Fin.last k)).1 : ℤ) - ((cycleEntry k (f.1 j) 0).1 : ℤ) =
        (k : ℤ) * (F.isRootedForest.hookLength j : ℤ) := by
    intro j
    have hle : (cycleEntry k (f.1 j) 0).1 ≤ (cycleEntry k (f.1 j) (Fin.last k)).1 :=
      Fin.le_def.mp ((cycleEntry_strictMono f j).monotone (Fin.zero_le _))
    have hnat := hhook_nat j
    have hcast : (((cycleEntry k (f.1 j) (Fin.last k)).1 - (cycleEntry k (f.1 j) 0).1 : ℕ) : ℤ) =
        ((k * F.isRootedForest.hookLength j : ℕ) : ℤ) := congrArg Nat.cast hnat
    rw [Nat.cast_sub hle, Nat.cast_mul] at hcast
    exact hcast
  exact ⟨harea, hcosemi, hhook_nat, hhook_int⟩

/-! ### 3. Upper Decomposition `upperDecomp`, Compatibility `\mathsc{join} \circ \mathsc{cda}
\circ \hatbrkmap = \mathsc{jcdal}`, and Proposition 3.4 -/

/-- Upper transposition decomposition `\hatbrkmap : \mathcal{F}_n^k \to \mathcal{F}_{kn}` replacing
each `(k + 1)`-cycle `(a_j^0, a_j^1, ..., a_j^k)` by
`(a_j^0 a_j^k)(a_j^1 a_j^k)...(a_j^{k-1} a_j^k)` indexed via `blockVertex k n`. -/
def upperDecomp (k : ℕ) {n : ℕ} (f : Fin n → Equiv.Perm (Fin (k * n + 1))) :
    Fin (k * n) → Equiv.Perm (Fin (k * n + 1)) := fun idx ↦
  let p := ofLex ((blockVertex k n).symm idx)
  Equiv.swap (cycleEntry k (f p.1) p.2.castSucc) (cycleEntry k (f p.1) (Fin.last k))

/-- Definitional unfolding of `upperDecomp`. -/
theorem upperDecomp_def (k : ℕ) {n : ℕ} (f : Fin n → Equiv.Perm (Fin (k * n + 1))) :
    upperDecomp k f = fun idx ↦
      let p := ofLex ((blockVertex k n).symm idx)
      Equiv.swap (cycleEntry k (f p.1) p.2.castSucc) (cycleEntry k (f p.1) (Fin.last k)) := by
  rfl

/-- Evaluating `upperDecomp k f` at `blockVertex k n (toLex (j, r))` yields `(a_j^r, a_j^k)`. -/
@[simp, grind =]
theorem upperDecomp_blockVertex {k n : ℕ} (f : Fin n → Equiv.Perm (Fin (k * n + 1)))
    (j : Fin n) (r : Fin k) :
    upperDecomp k f (blockVertex k n (toLex (j, r))) =
      Equiv.swap (cycleEntry k (f j) r.castSucc) (cycleEntry k (f j) (Fin.last k)) := by
  rw [upperDecomp_def]; dsimp only; rw [(blockVertex k n).symm_apply_apply]; rfl

/-- For every `f ∈ minKFactorizations k n`, `upperDecomp k f` is a minimal transposition
factorization of `fullCycle (k * n)`. -/
theorem isMinFactorization_upperDecomp {k n : ℕ}
    (f : {f // f ∈ minKFactorizations k n}) :
    IsMinFactorization (k * n) (upperDecomp k f.1) := by
  obtain ⟨hcyc, hprod⟩ := isMinKFactorization_iff.mp (mem_minKFactorizations.mp f.2)
  rw [isMinFactorization_iff]
  refine ⟨fun idx ↦ ?_, ?_⟩
  · let p := ofLex ((blockVertex k n).symm idx)
    exact isKPlusOneCycle_one_swap
      (cycleEntry_strictMono f p.1 (Fin.castSucc_lt_last p.2))
  · rw [permProdLR_blocks (k := k) (n := n) (upperDecomp k f.1)]
    have hblk : (fun j : Fin n ↦ permProdLR (fun r : Fin k ↦
          upperDecomp k f.1 ⟨j.1 * k + r.1,
            Nat.lt_of_lt_of_le (Nat.add_lt_add_left r.2 (j.1 * k))
              (Nat.mul_comm n k ▸ Nat.succ_mul j.1 k ▸ Nat.mul_le_mul_right k j.2)⟩)) =
        f.1 := by
      funext j
      have hinner : (fun r : Fin k ↦ upperDecomp k f.1 ⟨j.1 * k + r.1,
            Nat.lt_of_lt_of_le (Nat.add_lt_add_left r.2 (j.1 * k))
              (Nat.mul_comm n k ▸ Nat.succ_mul j.1 k ▸ Nat.mul_le_mul_right k j.2)⟩) =
          fun r : Fin k ↦
            Equiv.swap (cycleEntry k (f.1 j) r.castSucc) (cycleEntry k (f.1 j) (Fin.last k)) :=
        funext fun r ↦ (congrArg (upperDecomp k f.1)
          (Fin.ext (blockVertex_apply k n j r).symm)).trans (upperDecomp_blockVertex f.1 j r)
      rw [hinner, (hcyc j).permProdLR_upper_swaps]
    rw [hblk, hprod]

/-- Bundled upper decomposition `upperDecompFact f : {g // g ∈ minFactorizations (k * n)}`. -/
noncomputable def upperDecompFact {k n : ℕ} (f : {f // f ∈ minKFactorizations k n}) :
    {g // g ∈ minFactorizations (k * n)} :=
  ⟨upperDecomp k f.1, mem_minFactorizations.mpr (isMinFactorization_upperDecomp f)⟩

/-- Coercion of `upperDecompFact f` is `upperDecomp k f.1`. -/
@[simp, grind =]
theorem upperDecompFact_coe {k n : ℕ} (f : {f // f ∈ minKFactorizations k n}) :
    (upperDecompFact f).1 = upperDecomp k f.1 := by rfl

/-- Left endpoint of `upperDecomp k f.1` at `(j, r)` is `cycleEntry k (f.1 j) r.castSucc`. -/
@[grind =]
theorem leftEnd_upperDecomp_blockVertex {k n : ℕ} (f : {f // f ∈ minKFactorizations k n})
    (j : Fin n) (r : Fin k) :
    leftEnd (upperDecomp k f.1 (blockVertex k n (toLex (j, r)))) =
      cycleEntry k (f.1 j) r.castSucc := by
  rw [upperDecomp_blockVertex,
    leftEnd_swap_of_lt (cycleEntry_strictMono f j (Fin.castSucc_lt_last r))]

/-- Right endpoint of `upperDecomp k f.1` at `(j, r)` is `cycleEntry k (f.1 j) (Fin.last k)`. -/
@[grind =]
theorem rightEnd_upperDecomp_blockVertex {k n : ℕ} (f : {f // f ∈ minKFactorizations k n})
    (j : Fin n) (r : Fin k) :
    rightEnd (upperDecomp k f.1 (blockVertex k n (toLex (j, r)))) =
      cycleEntry k (f.1 j) (Fin.last k) := by
  rw [upperDecomp_blockVertex,
    rightEnd_swap_of_lt (cycleEntry_strictMono f j (Fin.castSucc_lt_last r))]

/-- Applying `cda` to `upperDecompFact f` lands in `RHat k n` (`\eqref{eq:defhatroot}`). -/
theorem cda_upperDecomp_isRHat {k n : ℕ} (f : {f // f ∈ minKFactorizations k n}) :
    IsRHat k n (cda (upperDecompFact f)) := by
  rw [isRHat_iff]
  intro j i hi
  rw [cda_def, cdaEquiv_apply, hasseForest_isChild_iff]
  let A := archOfFact (upperDecompFact f)
  let e₀ := blockVertex k n (toLex (j, ⟨i, Nat.lt_of_succ_lt hi⟩))
  let e₁ := blockVertex k n (toLex (j, ⟨i + 1, hi⟩))
  have he₁_val : e₁.1 = e₀.1 + 1 := blockVertex_succ_val k n j i hi
  have he₁_eq : (⟨e₀.1 + 1, he₁_val ▸ e₁.2⟩ : Fin (k * n)) = e₁ := Fin.ext he₁_val.symm
  change A.Covers e₀ e₁
  rw [← he₁_eq, ← A.rightEnd_eq_iff_covers_succ e₀ (he₁_val ▸ e₁.2), he₁_eq]
  change (archOfFact (upperDecompFact f)).rightEnd e₀ =
    (archOfFact (upperDecompFact f)).rightEnd e₁
  rw [archOfFact_rightEnd, archOfFact_rightEnd, upperDecompFact_coe,
    rightEnd_upperDecomp_blockVertex, rightEnd_upperDecomp_blockVertex]

/-- Identity `\eqref{eq:areaanal}` (first half):
`coarea_k(f) = coarea(\hatbrk{f}) - n · k.choose 2`. -/
theorem coareaK_eq_coarea_upperDecomp_sub {k n : ℕ} (f : {f // f ∈ minKFactorizations k n}) :
    coareaK k f.1 = coarea (upperDecomp k f.1) - (n : ℤ) * (Nat.choose k 2 : ℤ) := by
  let e : Fin n × Fin k ≃ Fin (k * n) := toLex.trans (blockVertex k n).toEquiv
  rw [coareaK_def, coarea_def, ← Equiv.sum_comp e, Fintype.sum_prod_type]
  have hinner : ∀ j : Fin n,
      ∑ r : Fin k, (((rightEnd (upperDecomp k f.1 (e (j, r)))).1 : ℤ) - 1) =
        (k : ℤ) * (((cycleEntry k (f.1 j) (Fin.last k)).1 : ℤ) - 1) := fun j ↦ by
    have ht : ∀ r : Fin k,
        rightEnd (upperDecomp k f.1 (e (j, r))) = cycleEntry k (f.1 j) (Fin.last k) :=
      fun r ↦ rightEnd_upperDecomp_blockVertex f j r
    simp_rw [ht]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  simp_rw [hinner]
  rw [← Finset.mul_sum]

/-- Identity `\eqref{eq:areaanal}` (second half):
`semiarea_k(f) = area(\hatbrk{f})`. -/
theorem semiareaK_eq_area_upperDecomp {k n : ℕ} (f : {f // f ∈ minKFactorizations k n}) :
    semiareaK k f.1 = area (upperDecomp k f.1) := by
  let e : Fin n × Fin k ≃ Fin (k * n) := toLex.trans (blockVertex k n).toEquiv
  rw [semiareaK_def, area_def, ← Equiv.sum_comp e, Fintype.sum_prod_type, Finset.sum_comm]
  refine congrArg ((Nat.choose (k * n) 2 : ℤ) - ·)
    (Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_)
  change _ = ((leftEnd (upperDecomp k f.1 (blockVertex k n (toLex (j, r))))).1 : ℤ)
  rw [leftEnd_upperDecomp_blockVertex]

private def blockSpan {k n : ℕ} (f : {f // f ∈ minKFactorizations k n}) (p : Fin n) :
    Set (Fin (k * n + 1)) :=
  {x | cycleEntry k (f.1 p) 0 ≤ x ∧ x < cycleEntry k (f.1 p) (Fin.last k)}

private def blockSubSpan {k n : ℕ} (f : {f // f ∈ minKFactorizations k n}) (p : Fin n)
    (i : Fin k) : Set (Fin (k * n + 1)) :=
  {x | cycleEntry k (f.1 p) i.castSucc ≤ x ∧ x < cycleEntry k (f.1 p) i.succ}

private lemma arch_lower_span {k n : ℕ} (f : {f // f ∈ minKFactorizations k n}) (p : Fin n)
    (s : Fin k) :
    (archOfFact (lowerDecompFact f)).span (blockVertex k n (toLex (p, s))) =
      {x | cycleEntry k (f.1 p) 0 ≤ x ∧ x < cycleEntry k (f.1 p) s.succ} := by
  ext x
  rw [ArchDiagram.mem_span, archOfFact_leftEnd, archOfFact_rightEnd, lowerDecompFact_coe,
    leftEnd_lowerDecomp_blockVertex, rightEnd_lowerDecomp_blockVertex]
  rfl

private lemma arch_upper_span {k n : ℕ} (f : {f // f ∈ minKFactorizations k n}) (p : Fin n)
    (s : Fin k) :
    (archOfFact (upperDecompFact f)).span (blockVertex k n (toLex (p, s))) =
      {x | cycleEntry k (f.1 p) s.castSucc ≤ x ∧ x < cycleEntry k (f.1 p) (Fin.last k)} := by
  ext x
  rw [ArchDiagram.mem_span, archOfFact_leftEnd, archOfFact_rightEnd, upperDecompFact_coe,
    leftEnd_upperDecomp_blockVertex, rightEnd_upperDecomp_blockVertex]
  rfl

private lemma arch_lower_span_top {k n : ℕ} (hk : 1 ≤ k) (f : {f // f ∈ minKFactorizations k n})
    (p : Fin n) :
    (archOfFact (lowerDecompFact f)).span
        (blockVertex k n (toLex (p, ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩))) =
      blockSpan f p := by
  rw [arch_lower_span]
  have htop : (⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ : Fin k).succ = Fin.last k :=
    Fin.ext (by dsimp; omega)
  rw [htop]; rfl

private lemma arch_upper_span_bot {k n : ℕ} (hk : 1 ≤ k) (f : {f // f ∈ minKFactorizations k n})
    (p : Fin n) :
    (archOfFact (upperDecompFact f)).span (blockVertex k n (toLex (p, ⟨0, hk⟩))) =
      blockSpan f p := by
  rw [arch_upper_span]
  have hbot : (⟨0, hk⟩ : Fin k).castSucc = 0 := Fin.ext rfl
  rw [hbot]; rfl

private lemma blockSpan_injective {k n : ℕ} (hk : 1 ≤ k)
    (f : {f // f ∈ minKFactorizations k n}) :
    Function.Injective (blockSpan f) := by
  intro p₁ p₂ h
  rw [← arch_lower_span_top hk f p₁, ← arch_lower_span_top hk f p₂, ArchDiagram.span_eq_iff] at h
  exact congrArg Prod.fst (congrArg ofLex ((blockVertex k n).injective h))

/-- Polygon noncrossing property: if `r ≠ j` and `blockSpan f j ⊆ blockSpan f r`, then
`blockSpan f j ⊆ blockSubSpan f r i` for a unique `i : Fin k`. -/
private lemma blockSpan_subset_subSpan_of_subset {k n : ℕ} (hk : 1 ≤ k)
    (f : {f // f ∈ minKFactorizations k n}) {r j : Fin n} (hrj : r ≠ j)
    (hsub : blockSpan f j ⊆ blockSpan f r) :
    ∃ i : Fin k, blockSpan f j ⊆ blockSubSpan f r i := by
  let A_L := archOfFact (lowerDecompFact f)
  let topK : Fin k := ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩
  have hsm_r := cycleEntry_strictMono f r
  have hsm_j := cycleEntry_strictMono f j
  have haj_lt : cycleEntry k (f.1 j) 0 < cycleEntry k (f.1 j) (Fin.last k) :=
    hsm_j (Fin.lt_def.mpr (by simp; omega))
  have hj0_in_r : cycleEntry k (f.1 j) 0 ∈ blockSpan f r := hsub ⟨le_rfl, haj_lt⟩
  have hjk_le_rk : cycleEntry k (f.1 j) (Fin.last k) ≤ cycleEntry k (f.1 r) (Fin.last k) := by
    have hss := hsub
    rw [← arch_lower_span_top hk f j, ← arch_lower_span_top hk f r,
      A_L.span_subset_iff] at hss
    rw [archOfFact_rightEnd, archOfFact_rightEnd, lowerDecompFact_coe,
      rightEnd_lowerDecomp_blockVertex, rightEnd_lowerDecomp_blockVertex] at hss
    have htop : topK.succ = Fin.last k := Fin.ext (by dsimp [topK]; omega)
    rw [htop] at hss
    exact hss.2
  -- Partition `[a_r^0, a_r^k)` into `⨆_{i : Fin k} [a_r^i, a_r^{i+1})` to locate `a_j^0`.
  have hex_i : ∃ i : Fin k,
      cycleEntry k (f.1 r) i.castSucc ≤ cycleEntry k (f.1 j) 0 ∧
        cycleEntry k (f.1 j) 0 < cycleEntry k (f.1 r) i.succ := by
    by_contra hall
    push Not at hall
    have hge : ∀ m : Fin (k + 1), cycleEntry k (f.1 r) m ≤ cycleEntry k (f.1 j) 0 := by
      intro m
      induction m using Fin.induction with
      | zero => exact hj0_in_r.1
      | succ s ihs => exact hall s ihs
    exact not_le_of_gt hj0_in_r.2 (hge (Fin.last k))
  obtain ⟨i, hri_le, hj0_lt⟩ := hex_i
  refine ⟨i, fun x hx ↦ ⟨le_trans hri_le hx.1, ?_⟩⟩
  suffices hjk_le : cycleEntry k (f.1 j) (Fin.last k) ≤ cycleEntry k (f.1 r) i.succ from
    lt_of_lt_of_le hx.2 hjk_le
  by_contra hgt
  push Not at hgt
  rcases eq_or_lt_of_le hj0_in_r.1 with hr0_eq | hr0_lt
  · -- Case `a_r^0 = a_j^0`: forces `i = 0`, and `ccwInc` at `a_r^0` in `A_L` contradicts `r ≠ j`!
    have hi0 : i = ⟨0, hk⟩ := by
      by_contra hne0
      have hpos : (0 : Fin (k + 1)) < i.castSucc :=
        Fin.lt_def.mpr (Nat.pos_of_ne_zero fun h ↦ hne0 (Fin.ext h))
      exact not_le_of_gt (hr0_eq ▸ hsm_r hpos) hri_le
    subst hi0
    let v := cycleEntry k (f.1 r) 0
    let e_r0 := blockVertex k n (toLex (r, ⟨0, hk⟩))
    let e_rk := blockVertex k n (toLex (r, topK))
    let e_jk := blockVertex k n (toLex (j, topK))
    have htop_succ : topK.succ = Fin.last k := Fin.ext (by dsimp [topK]; omega)
    have hjk_ne_rk : cycleEntry k (f.1 j) (Fin.last k) ≠ cycleEntry k (f.1 r) (Fin.last k) :=
      fun heq_r ↦ hrj (blockSpan_injective hk f (by simp only [blockSpan, hr0_eq, heq_r]))
    have hjk_lt_rk : cycleEntry k (f.1 j) (Fin.last k) < cycleEntry k (f.1 r) (Fin.last k) :=
      lt_of_le_of_ne hjk_le_rk hjk_ne_rk
    have hr_lt_j : r < j := by
      by_contra hjr_le
      have hj_lt_r : j < r := lt_of_le_of_ne (not_lt.mp hjr_le) hrj.symm
      have he_lt : e_jk < e_r0 := (blockVertex_lt_iff k n j r topK ⟨0, hk⟩).mpr (Or.inl hj_lt_r)
      have hl1 : A_L.leftEnd e_jk = v :=
        (archOfFact_leftEnd _ _).trans
          ((leftEnd_lowerDecomp_blockVertex f j topK).trans hr0_eq.symm)
      have hl2 : A_L.leftEnd e_r0 = v :=
        (archOfFact_leftEnd _ _).trans (leftEnd_lowerDecomp_blockVertex f r ⟨0, hk⟩)
      have hr1 : A_L.rightEnd e_jk = cycleEntry k (f.1 j) (Fin.last k) := by
        rw [archOfFact_rightEnd, lowerDecompFact_coe, rightEnd_lowerDecomp_blockVertex, htop_succ]
      have hr2 : A_L.rightEnd e_r0 = cycleEntry k (f.1 r) (⟨0, hk⟩ : Fin k).succ := by
        rw [archOfFact_rightEnd, lowerDecompFact_coe, rightEnd_lowerDecomp_blockVertex]
      have hccw := A_L.ccwInc_otherEnd (v := v) (Or.inl hl1.symm) (Or.inl hl2.symm) he_lt
      rw [← hl1, A_L.otherEnd_leftEnd, hl1, ← hl2, A_L.otherEnd_leftEnd, hl2, hr1, hr2] at hccw
      have hv1 : v < cycleEntry k (f.1 j) (Fin.last k) := by dsimp only [v]; rwa [hr0_eq]
      have hv2 : v < cycleEntry k (f.1 r) (⟨0, hk⟩ : Fin k).succ :=
        hsm_r (Fin.succ_pos _)
      rw [ccwLt_iff_of_ne hv1.ne' hv2.ne'] at hccw
      rcases hccw with ⟨_, hbad⟩ | ⟨_, hbad⟩
      exacts [not_lt_of_gt hv2 hbad, not_lt_of_gt hgt hbad]
    have hj_lt_r : j < r := by
      by_contra hrj_le
      have he_lt : e_rk < e_jk :=
        (blockVertex_lt_iff k n r j topK topK).mpr
          (Or.inl (lt_of_le_of_ne (not_lt.mp hrj_le) hrj))
      have hl1 : A_L.leftEnd e_rk = v :=
        (archOfFact_leftEnd _ _).trans (leftEnd_lowerDecomp_blockVertex f r topK)
      have hl2 : A_L.leftEnd e_jk = v :=
        (archOfFact_leftEnd _ _).trans
          ((leftEnd_lowerDecomp_blockVertex f j topK).trans hr0_eq.symm)
      have hr1 : A_L.rightEnd e_rk = cycleEntry k (f.1 r) (Fin.last k) := by
        rw [archOfFact_rightEnd, lowerDecompFact_coe, rightEnd_lowerDecomp_blockVertex, htop_succ]
      have hr2 : A_L.rightEnd e_jk = cycleEntry k (f.1 j) (Fin.last k) := by
        rw [archOfFact_rightEnd, lowerDecompFact_coe, rightEnd_lowerDecomp_blockVertex, htop_succ]
      have hccw := A_L.ccwInc_otherEnd (v := v) (Or.inl hl1.symm) (Or.inl hl2.symm) he_lt
      rw [← hl1, A_L.otherEnd_leftEnd, hl1, ← hl2, A_L.otherEnd_leftEnd, hl2, hr1, hr2] at hccw
      have hv2 : v < cycleEntry k (f.1 j) (Fin.last k) := by dsimp only [v]; rwa [hr0_eq]
      have hv1 : v < cycleEntry k (f.1 r) (Fin.last k) := lt_trans hv2 hjk_lt_rk
      rw [ccwLt_iff_of_ne hv1.ne' hv2.ne'] at hccw
      rcases hccw with ⟨_, hbad⟩ | ⟨_, hbad⟩
      exacts [not_lt_of_gt hv2 hbad, not_lt_of_gt hjk_lt_rk hbad]
    exact lt_asymm hr_lt_j hj_lt_r
  · -- Case `a_r^0 < a_j^0`: arches `(r, i)` and `(j, topK)` in `A_L` cross!
    let e_ri := blockVertex k n (toLex (r, i))
    let e_jk := blockVertex k n (toLex (j, topK))
    have htop_succ : topK.succ = Fin.last k := Fin.ext (by dsimp [topK]; omega)
    refine A_L.noncrossing e_ri e_jk ?_
    rw [archOfFact_leftEnd, archOfFact_rightEnd, archOfFact_leftEnd, archOfFact_rightEnd,
      lowerDecompFact_coe, leftEnd_lowerDecomp_blockVertex, rightEnd_lowerDecomp_blockVertex,
      leftEnd_lowerDecomp_blockVertex, rightEnd_lowerDecomp_blockVertex, htop_succ]
    exact ⟨hr0_lt, hj0_lt, hgt⟩

/-- **Compatibility of upper and lower pipelines**:
`joinRHat ∘ cda ∘ upperDecomp = jcdalEquiv` (`kparking.tex:1291–1295`). -/
theorem joinRHat_cda_upperDecomp_eq_jcdal {k n : ℕ} (hk : 1 ≤ k)
    (f : {f // f ∈ minKFactorizations k n}) :
    joinRHat hk ⟨cda (upperDecompFact f), cda_upperDecomp_isRHat f⟩ = jcdalEquiv hk f := by
  let F_U : RHat k n := ⟨cda (upperDecompFact f), cda_upperDecomp_isRHat f⟩
  let F_L : RStar k n := ⟨cda (lowerDecompFact f), cda_lowerDecomp_isRStar f⟩
  let A_U := archOfFact (upperDecompFact f)
  let A_L := archOfFact (lowerDecompFact f)
  let topK : Fin k := ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩
  let botK : Fin k := ⟨0, hk⟩
  have hF_U : F_U.1 = hasseForest A_U := (cda_def _).trans (cdaEquiv_apply (upperDecompFact f))
  have hF_L : F_L.1 = hasseForest A_L := (cda_def _).trans (cdaEquiv_apply (lowerDecompFact f))
  have hsub_L : ∀ (p : Fin n) (s : Fin k),
      A_L.span (blockVertex k n (toLex (p, s))) ⊆ blockSpan f p := fun p s x hx ↦ by
    rw [arch_lower_span] at hx
    exact ⟨hx.1, lt_of_lt_of_le hx.2
      ((cycleEntry_strictMono f p).monotone (Fin.le_last s.succ))⟩
  have hsub_U : ∀ (p : Fin n) (s : Fin k),
      A_U.span (blockVertex k n (toLex (p, s))) ⊆ blockSpan f p := fun p s x hx ↦ by
    rw [arch_upper_span] at hx
    exact ⟨le_trans ((cycleEntry_strictMono f p).monotone (Fin.zero_le _)) hx.1, hx.2⟩
  -- Key equivalence: `A_U.Covers (r, i) (j, 0) ↔ A_L.Covers (r, i) (j, k - 1)`, both equivalent
  -- to `r ≠ j ∧ blockSpan f j ⊆ blockSubSpan f r i ∧ ¬ ∃ p, blockSpan f j ⊂ blockSpan f p ∧
  -- blockSpan f p ⊂ blockSpan f r`!
  have hcov_L : ∀ (r j : Fin n) (i : Fin k),
      A_L.Covers (blockVertex k n (toLex (r, i))) (blockVertex k n (toLex (j, topK))) ↔
        r ≠ j ∧ blockSpan f j ⊆ blockSubSpan f r i ∧
          ¬ ∃ p : Fin n, blockSpan f j ⊂ blockSpan f p ∧ blockSpan f p ⊂ blockSpan f r := by
    intro r j i
    rw [ArchDiagram.covers_iff, arch_lower_span_top hk f j]
    constructor
    · rintro ⟨hss, hno⟩
      have hrj : r ≠ j := fun h ↦ by
        subst h; exact hss.not_subset (hsub_L r i)
      have hsub_rj : blockSpan f j ⊆ blockSpan f r := hss.subset.trans (hsub_L r i)
      obtain ⟨i₀, hi₀⟩ := blockSpan_subset_subSpan_of_subset hk f hrj hsub_rj
      have hj_ne : (blockSpan f j).Nonempty := by
        rw [← arch_lower_span_top hk f j]; exact A_L.span_nonempty _
      obtain ⟨x₀, hx₀⟩ := hj_ne
      have hx₀_i₀ := hi₀ hx₀
      have hx₀_ri := hss.subset hx₀
      rw [arch_lower_span] at hx₀_ri
      have hi₀_le : i₀ ≤ i := by
        by_contra hlt; push Not at hlt
        have hle_c : cycleEntry k (f.1 r) i.succ ≤ cycleEntry k (f.1 r) i₀.castSucc :=
          (cycleEntry_strictMono f r).monotone (Fin.succ_le_castSucc_iff.mpr hlt)
        exact not_lt_of_ge (le_trans hle_c hx₀_i₀.1) hx₀_ri.2
      have hii₀ : i₀ = i := by
        apply le_antisymm hi₀_le
        by_contra hlt; push Not at hlt
        have hsub_i₀ : blockSpan f j ⊆ A_L.span (blockVertex k n (toLex (r, i₀))) :=
          fun x hx ↦ (arch_lower_span f r i₀).symm ▸
            ⟨le_trans ((cycleEntry_strictMono f r).monotone (Fin.zero_le _)) (hi₀ hx).1,
              (hi₀ hx).2⟩
        have hss₁ : blockSpan f j ⊂ A_L.span (blockVertex k n (toLex (r, i₀))) := by
          refine ssubset_iff_subset_ne.mpr ⟨hsub_i₀, ?_⟩
          rw [← arch_lower_span_top hk f j, ne_eq, A_L.span_eq_iff]
          exact fun h ↦
            hrj (congrArg Prod.fst (congrArg ofLex ((blockVertex k n).injective h))).symm
        have hss₂ : A_L.span (blockVertex k n (toLex (r, i₀))) ⊂
            A_L.span (blockVertex k n (toLex (r, i))) := by
          refine (A_L.span_ssubset_iff _ _).mpr ?_
          rw [archOfFact_leftEnd, archOfFact_leftEnd, archOfFact_rightEnd, archOfFact_rightEnd,
            lowerDecompFact_coe, leftEnd_lowerDecomp_blockVertex,
            leftEnd_lowerDecomp_blockVertex, rightEnd_lowerDecomp_blockVertex,
            rightEnd_lowerDecomp_blockVertex]
          exact ⟨le_rfl,
            (cycleEntry_strictMono f r).monotone (Fin.succ_le_succ_iff.mpr hlt.le),
            fun h ↦ hlt.ne (congrArg Prod.snd (congrArg ofLex ((blockVertex k n).injective h)))⟩
        exact hno ⟨blockVertex k n (toLex (r, i₀)), hss₁, hss₂⟩
      subst hii₀
      refine ⟨hrj, hi₀, ?_⟩
      rintro ⟨p, hjp, hpr⟩
      have hrp : r ≠ p := fun h ↦ by subst h; exact hpr.ne rfl
      obtain ⟨i_p, hip⟩ := blockSpan_subset_subSpan_of_subset hk f hrp hpr.subset
      have hx₀_ip := hip (hjp.subset hx₀)
      have hip_eq : i_p = i₀ := by
        rcases lt_trichotomy i_p i₀ with hlt | rfl | hgt
        · have hle := (cycleEntry_strictMono f r).monotone (Fin.succ_le_castSucc_iff.mpr hlt)
          exact absurd (lt_of_lt_of_le hx₀_ip.2 hle) (not_lt_of_ge hx₀_i₀.1)
        · rfl
        · have hle := (cycleEntry_strictMono f r).monotone (Fin.succ_le_castSucc_iff.mpr hgt)
          exact absurd (lt_of_lt_of_le hx₀_i₀.2 hle) (not_lt_of_ge hx₀_ip.1)
      subst hip_eq
      have hp_sub : blockSpan f p ⊆ A_L.span (blockVertex k n (toLex (r, i_p))) :=
        fun x hx ↦ (arch_lower_span f r i_p).symm ▸
          ⟨le_trans ((cycleEntry_strictMono f r).monotone (Fin.zero_le _)) (hip hx).1,
            (hip hx).2⟩
      have hp_ss : blockSpan f p ⊂ A_L.span (blockVertex k n (toLex (r, i_p))) := by
        refine ssubset_iff_subset_ne.mpr ⟨hp_sub, ?_⟩
        rw [← arch_lower_span_top hk f p, ne_eq, A_L.span_eq_iff]
        exact fun h ↦ hrp (congrArg Prod.fst (congrArg ofLex ((blockVertex k n).injective h))).symm
      rw [← arch_lower_span_top hk f p] at hjp hp_ss
      exact hno ⟨blockVertex k n (toLex (p, topK)), hjp, hp_ss⟩
    · rintro ⟨hrj, hji, hno_p⟩
      have hj_ne : (blockSpan f j).Nonempty := by
        rw [← arch_lower_span_top hk f j]; exact A_L.span_nonempty _
      obtain ⟨x₀, hx₀⟩ := hj_ne
      have hj_sub : blockSpan f j ⊆ A_L.span (blockVertex k n (toLex (r, i))) :=
        fun x hx ↦ (arch_lower_span f r i).symm ▸
          ⟨le_trans ((cycleEntry_strictMono f r).monotone (Fin.zero_le _)) (hji hx).1,
            (hji hx).2⟩
      have hj_ss : blockSpan f j ⊂ A_L.span (blockVertex k n (toLex (r, i))) := by
        refine ssubset_iff_subset_ne.mpr ⟨hj_sub, ?_⟩
        rw [← arch_lower_span_top hk f j, ne_eq, A_L.span_eq_iff]
        exact fun h ↦ hrj (congrArg Prod.fst (congrArg ofLex ((blockVertex k n).injective h))).symm
      refine ⟨hj_ss, ?_⟩
      rintro ⟨l, hjl, hlr⟩
      let p := (ofLex ((blockVertex k n).symm l)).1
      let s := (ofLex ((blockVertex k n).symm l)).2
      have hl_eta : blockVertex k n (toLex (p, s)) = l := by
        change blockVertex k n (toLex (ofLex ((blockVertex k n).symm l))) = l; simp
      rw [← hl_eta] at hjl hlr
      by_cases hpj : p = j
      · subst hpj
        exact hjl.not_subset (hsub_L p s)
      · by_cases hpr : p = r
        · subst hpr
          have hs_lt : s < i := by
            by_contra hge
            have hi_le_s : i ≤ s := not_lt.mp hge
            refine hlr.not_subset fun x hx ↦ ?_
            rw [arch_lower_span] at hx ⊢
            exact ⟨hx.1, lt_of_lt_of_le hx.2
              ((cycleEntry_strictMono f p).monotone (Fin.succ_le_succ_iff.mpr hi_le_s))⟩
          have hx₀_s := hjl.subset hx₀
          rw [arch_lower_span] at hx₀_s
          have hx₀_i := hji hx₀
          have hle := (cycleEntry_strictMono f p).monotone (Fin.succ_le_castSucc_iff.mpr hs_lt)
          exact not_lt_of_ge (le_trans hle hx₀_i.1) hx₀_s.2
        · have hjp_ss : blockSpan f j ⊂ blockSpan f p :=
            lt_of_lt_of_le hjl (hsub_L p s)
          have hnd : ¬ Disjoint (blockSpan f p) (blockSpan f r) :=
            Set.not_disjoint_iff.mpr ⟨x₀, hjp_ss.subset hx₀,
              (hj_ss.subset.trans (hsub_L r i)) hx₀⟩
          have hdisp := A_L.span_subset_or_disjoint
            (blockVertex k n (toLex (p, topK))) (blockVertex k n (toLex (r, topK)))
          rw [arch_lower_span_top hk f p, arch_lower_span_top hk f r] at hdisp
          rcases hdisp with hsub_pr | hsub_rp | hdj
          · exact hno_p ⟨p, hjp_ss, ssubset_iff_subset_ne.mpr
              ⟨hsub_pr, (blockSpan_injective hk f).ne hpr⟩⟩
          · obtain ⟨i_rp, hirp⟩ := blockSpan_subset_subSpan_of_subset hk f hpr hsub_rp
            have hps_in_r := hlr.subset.trans (hsub_L r i)
            have hp0_mem : cycleEntry k (f.1 p) 0 ∈ A_L.span (blockVertex k n (toLex (p, s))) := by
              rw [arch_lower_span]
              exact ⟨le_rfl, cycleEntry_strictMono f p (Fin.succ_pos s)⟩
            have hr0_mem : cycleEntry k (f.1 r) 0 ∈ blockSpan f r :=
              ⟨le_rfl, cycleEntry_strictMono f r (Fin.lt_def.mpr (by simp; omega))⟩
            have hp0_le_r0 : cycleEntry k (f.1 p) 0 ≤ cycleEntry k (f.1 r) 0 :=
              (hsub_rp hr0_mem).1
            have hr0_le_p0 : cycleEntry k (f.1 r) 0 ≤ cycleEntry k (f.1 p) 0 :=
              (hps_in_r hp0_mem).1
            have hp0_eq : cycleEntry k (f.1 p) 0 = cycleEntry k (f.1 r) 0 :=
              le_antisymm hp0_le_r0 hr0_le_p0
            have hi_rp0 : i_rp = botK := by
              by_contra hne0
              have hpos : (0 : Fin (k + 1)) < i_rp.castSucc :=
                Fin.lt_def.mpr (Nat.pos_of_ne_zero fun h ↦ hne0 (Fin.ext h))
              exact not_le_of_gt (hp0_eq ▸ cycleEntry_strictMono f p hpos) (hirp hr0_mem).1
            subst hi_rp0
            have hrk_le_p1 : cycleEntry k (f.1 r) (Fin.last k) ≤
                cycleEntry k (f.1 p) botK.succ := by
              have hss_r : blockSpan f r ⊆ A_L.span (blockVertex k n (toLex (p, botK))) :=
                fun x hx ↦ (arch_lower_span f p botK).symm ▸ ⟨(hirp hx).1, (hirp hx).2⟩
              rw [← arch_lower_span_top hk f r, A_L.span_subset_iff,
                archOfFact_rightEnd, archOfFact_rightEnd, lowerDecompFact_coe,
                rightEnd_lowerDecomp_blockVertex, rightEnd_lowerDecomp_blockVertex] at hss_r
              have htop_succ : topK.succ = Fin.last k := Fin.ext (by dsimp [topK]; omega)
              rw [htop_succ] at hss_r
              exact hss_r.2
            have hp1_le_ps : cycleEntry k (f.1 p) botK.succ ≤ cycleEntry k (f.1 p) s.succ :=
              (cycleEntry_strictMono f p).monotone
                (Fin.succ_le_succ_iff.mpr (Fin.le_def.mpr (Nat.zero_le s.1)))
            refine hlr.not_subset fun x hx ↦ ?_
            rw [arch_lower_span] at hx ⊢
            exact ⟨hp0_eq ▸ hx.1, lt_of_lt_of_le hx.2
              (le_trans ((cycleEntry_strictMono f r).monotone (Fin.le_last i.succ))
                (le_trans hrk_le_p1 hp1_le_ps))⟩
          · exact hnd hdj
  have hcov_U : ∀ (r j : Fin n) (i : Fin k),
      A_U.Covers (blockVertex k n (toLex (r, i))) (blockVertex k n (toLex (j, botK))) ↔
        r ≠ j ∧ blockSpan f j ⊆ blockSubSpan f r i ∧
          ¬ ∃ p : Fin n, blockSpan f j ⊂ blockSpan f p ∧ blockSpan f p ⊂ blockSpan f r := by
    intro r j i
    rw [ArchDiagram.covers_iff, arch_upper_span_bot hk f j]
    constructor
    · rintro ⟨hss, hno⟩
      have hrj : r ≠ j := fun h ↦ by
        subst h; exact hss.not_subset (hsub_U r i)
      have hsub_rj : blockSpan f j ⊆ blockSpan f r := hss.subset.trans (hsub_U r i)
      obtain ⟨i₀, hi₀⟩ := blockSpan_subset_subSpan_of_subset hk f hrj hsub_rj
      have hj_ne : (blockSpan f j).Nonempty := by
        rw [← arch_upper_span_bot hk f j]; exact A_U.span_nonempty _
      obtain ⟨x₀, hx₀⟩ := hj_ne
      have hx₀_i₀ := hi₀ hx₀
      have hx₀_ri := hss.subset hx₀
      rw [arch_upper_span] at hx₀_ri
      have hi_le : i ≤ i₀ := by
        by_contra hlt; push Not at hlt
        have hle_c : cycleEntry k (f.1 r) i₀.succ ≤ cycleEntry k (f.1 r) i.castSucc :=
          (cycleEntry_strictMono f r).monotone (Fin.succ_le_castSucc_iff.mpr hlt)
        exact not_lt_of_ge (le_trans hle_c hx₀_ri.1) hx₀_i₀.2
      have hii₀ : i₀ = i := by
        apply le_antisymm _ hi_le
        by_contra hlt; push Not at hlt
        have hsub_i₀ : blockSpan f j ⊆ A_U.span (blockVertex k n (toLex (r, i₀))) :=
          fun x hx ↦ (arch_upper_span f r i₀).symm ▸
            ⟨(hi₀ hx).1, lt_of_lt_of_le (hi₀ hx).2
              ((cycleEntry_strictMono f r).monotone (Fin.le_last _))⟩
        have hss₁ : blockSpan f j ⊂ A_U.span (blockVertex k n (toLex (r, i₀))) := by
          refine ssubset_iff_subset_ne.mpr ⟨hsub_i₀, ?_⟩
          rw [← arch_upper_span_bot hk f j, ne_eq, A_U.span_eq_iff]
          exact fun h ↦
            hrj (congrArg Prod.fst (congrArg ofLex ((blockVertex k n).injective h))).symm
        have hss₂ : A_U.span (blockVertex k n (toLex (r, i₀))) ⊂
            A_U.span (blockVertex k n (toLex (r, i))) := by
          refine (A_U.span_ssubset_iff _ _).mpr ?_
          rw [archOfFact_leftEnd, archOfFact_leftEnd, archOfFact_rightEnd, archOfFact_rightEnd,
            upperDecompFact_coe, leftEnd_upperDecomp_blockVertex,
            leftEnd_upperDecomp_blockVertex, rightEnd_upperDecomp_blockVertex,
            rightEnd_upperDecomp_blockVertex]
          exact ⟨(cycleEntry_strictMono f r).monotone (Fin.castSucc_le_castSucc_iff.mpr hlt.le),
            le_rfl,
            fun h ↦ hlt.ne' (congrArg Prod.snd (congrArg ofLex ((blockVertex k n).injective h)))⟩
        exact hno ⟨blockVertex k n (toLex (r, i₀)), hss₁, hss₂⟩
      subst hii₀
      refine ⟨hrj, hi₀, ?_⟩
      rintro ⟨p, hjp, hpr⟩
      have hrp : r ≠ p := fun h ↦ by subst h; exact hpr.ne rfl
      obtain ⟨i_p, hip⟩ := blockSpan_subset_subSpan_of_subset hk f hrp hpr.subset
      have hx₀_ip := hip (hjp.subset hx₀)
      have hip_eq : i_p = i₀ := by
        rcases lt_trichotomy i_p i₀ with hlt | rfl | hgt
        · have hle := (cycleEntry_strictMono f r).monotone (Fin.succ_le_castSucc_iff.mpr hlt)
          exact absurd (lt_of_lt_of_le hx₀_ip.2 hle) (not_lt_of_ge hx₀_i₀.1)
        · rfl
        · have hle := (cycleEntry_strictMono f r).monotone (Fin.succ_le_castSucc_iff.mpr hgt)
          exact absurd (lt_of_lt_of_le hx₀_i₀.2 hle) (not_lt_of_ge hx₀_ip.1)
      subst hip_eq
      have hp_sub : blockSpan f p ⊆ A_U.span (blockVertex k n (toLex (r, i_p))) :=
        fun x hx ↦ (arch_upper_span f r i_p).symm ▸
          ⟨(hip hx).1, lt_of_lt_of_le (hip hx).2
            ((cycleEntry_strictMono f r).monotone (Fin.le_last _))⟩
      have hp_ss : blockSpan f p ⊂ A_U.span (blockVertex k n (toLex (r, i_p))) := by
        refine ssubset_iff_subset_ne.mpr ⟨hp_sub, ?_⟩
        rw [← arch_upper_span_bot hk f p, ne_eq, A_U.span_eq_iff]
        exact fun h ↦ hrp (congrArg Prod.fst (congrArg ofLex ((blockVertex k n).injective h))).symm
      rw [← arch_upper_span_bot hk f p] at hjp hp_ss
      exact hno ⟨blockVertex k n (toLex (p, botK)), hjp, hp_ss⟩
    · rintro ⟨hrj, hji, hno_p⟩
      have hj_ne : (blockSpan f j).Nonempty := by
        rw [← arch_upper_span_bot hk f j]; exact A_U.span_nonempty _
      obtain ⟨x₀, hx₀⟩ := hj_ne
      have hj_sub : blockSpan f j ⊆ A_U.span (blockVertex k n (toLex (r, i))) :=
        fun x hx ↦ (arch_upper_span f r i).symm ▸
          ⟨(hji hx).1, lt_of_lt_of_le (hji hx).2
            ((cycleEntry_strictMono f r).monotone (Fin.le_last _))⟩
      have hj_ss : blockSpan f j ⊂ A_U.span (blockVertex k n (toLex (r, i))) := by
        refine ssubset_iff_subset_ne.mpr ⟨hj_sub, ?_⟩
        rw [← arch_upper_span_bot hk f j, ne_eq, A_U.span_eq_iff]
        exact fun h ↦ hrj (congrArg Prod.fst (congrArg ofLex ((blockVertex k n).injective h))).symm
      refine ⟨hj_ss, ?_⟩
      rintro ⟨l, hjl, hlr⟩
      let p := (ofLex ((blockVertex k n).symm l)).1
      let s := (ofLex ((blockVertex k n).symm l)).2
      have hl_eta : blockVertex k n (toLex (p, s)) = l := by
        change blockVertex k n (toLex (ofLex ((blockVertex k n).symm l))) = l; simp
      rw [← hl_eta] at hjl hlr
      by_cases hpj : p = j
      · subst hpj
        exact hjl.not_subset (hsub_U p s)
      · by_cases hpr : p = r
        · subst hpr
          have hi_lt : i < s := by
            by_contra hge
            have hs_le_i : s ≤ i := not_lt.mp hge
            refine hlr.not_subset fun x hx ↦ ?_
            rw [arch_upper_span] at hx ⊢
            exact ⟨le_trans ((cycleEntry_strictMono f p).monotone
              (Fin.castSucc_le_castSucc_iff.mpr hs_le_i)) hx.1, hx.2⟩
          have hx₀_s := hjl.subset hx₀
          rw [arch_upper_span] at hx₀_s
          have hx₀_i := hji hx₀
          have hle := (cycleEntry_strictMono f p).monotone (Fin.succ_le_castSucc_iff.mpr hi_lt)
          exact not_lt_of_ge (le_trans hle hx₀_s.1) hx₀_i.2
        · have hjp_ss : blockSpan f j ⊂ blockSpan f p :=
            lt_of_lt_of_le hjl (hsub_U p s)
          have hnd : ¬ Disjoint (blockSpan f p) (blockSpan f r) :=
            Set.not_disjoint_iff.mpr ⟨x₀, hjp_ss.subset hx₀,
              (hj_ss.subset.trans (hsub_U r i)) hx₀⟩
          have hdisp := A_L.span_subset_or_disjoint
            (blockVertex k n (toLex (p, topK))) (blockVertex k n (toLex (r, topK)))
          rw [arch_lower_span_top hk f p, arch_lower_span_top hk f r] at hdisp
          rcases hdisp with hsub_pr | hsub_rp | hdj
          · exact hno_p ⟨p, hjp_ss, ssubset_iff_subset_ne.mpr
              ⟨hsub_pr, (blockSpan_injective hk f).ne hpr⟩⟩
          · obtain ⟨i_rp, hirp⟩ := blockSpan_subset_subSpan_of_subset hk f hpr hsub_rp
            have hps_le_rk : cycleEntry k (f.1 p) (Fin.last k) ≤
                cycleEntry k (f.1 r) (Fin.last k) := by
              have hss := hlr.subset
              rw [A_U.span_subset_iff, archOfFact_rightEnd, archOfFact_rightEnd,
                upperDecompFact_coe, rightEnd_upperDecomp_blockVertex,
                rightEnd_upperDecomp_blockVertex] at hss
              exact hss.2
            have hrk_le_pk : cycleEntry k (f.1 r) (Fin.last k) ≤
                cycleEntry k (f.1 p) (Fin.last k) := by
              have hss := hsub_rp
              rw [← arch_upper_span_bot hk f r, ← arch_upper_span_bot hk f p,
                A_U.span_subset_iff, archOfFact_rightEnd, archOfFact_rightEnd,
                upperDecompFact_coe, rightEnd_upperDecomp_blockVertex,
                rightEnd_upperDecomp_blockVertex] at hss
              exact hss.2
            have hpk_eq : cycleEntry k (f.1 p) (Fin.last k) =
                cycleEntry k (f.1 r) (Fin.last k) := le_antisymm hps_le_rk hrk_le_pk
            have hi_rp_top : i_rp = topK := by
              by_contra hne_top
              have hirp_lt : i_rp.1 + 1 < k := by
                have := i_rp.2
                have hne' : i_rp.1 ≠ k - 1 := fun h ↦ hne_top (Fin.ext h)
                omega
              have hsucc_lt : i_rp.succ < Fin.last k := Fin.lt_def.mpr (by
                simp only [Fin.val_succ, Fin.val_last]; omega)
              have hss_r : blockSpan f r ⊆ A_L.span (blockVertex k n (toLex (p, i_rp))) :=
                fun x hx ↦ (arch_lower_span f p i_rp).symm ▸
                  ⟨le_trans ((cycleEntry_strictMono f p).monotone (Fin.zero_le _)) (hirp hx).1,
                    (hirp hx).2⟩
              rw [← arch_lower_span_top hk f r, A_L.span_subset_iff,
                archOfFact_rightEnd, archOfFact_rightEnd, lowerDecompFact_coe,
                rightEnd_lowerDecomp_blockVertex, rightEnd_lowerDecomp_blockVertex] at hss_r
              have htop_succ : topK.succ = Fin.last k := Fin.ext (by dsimp [topK]; omega)
              rw [htop_succ, ← hpk_eq] at hss_r
              exact not_le_of_gt (cycleEntry_strictMono f p hsucc_lt) hss_r.2
            subst hi_rp_top
            have hr0_ge : cycleEntry k (f.1 p) topK.castSucc ≤ cycleEntry k (f.1 r) 0 := by
              have hr0_mem : cycleEntry k (f.1 r) 0 ∈ blockSpan f r :=
                ⟨le_rfl, cycleEntry_strictMono f r (Fin.lt_def.mpr (by simp; omega))⟩
              exact (hirp hr0_mem).1
            have hs_le_top : cycleEntry k (f.1 p) s.castSucc ≤
                cycleEntry k (f.1 p) topK.castSucc :=
              (cycleEntry_strictMono f p).monotone
                (Fin.castSucc_le_castSucc_iff.mpr
                  (Fin.le_def.mpr (by have := s.2; dsimp [topK]; omega)))
            refine hlr.not_subset fun x hx ↦ ?_
            rw [arch_upper_span] at hx ⊢
            exact ⟨le_trans hs_le_top (le_trans hr0_ge
              (le_trans ((cycleEntry_strictMono f r).monotone (Fin.zero_le _)) hx.1)),
              hpk_eq ▸ hx.2⟩
          · exact hnd hdj
  have hcov_iff : ∀ (r j : Fin n) (i : Fin k),
      A_U.Covers (blockVertex k n (toLex (r, i))) (blockVertex k n (toLex (j, botK))) ↔
        A_L.Covers (blockVertex k n (toLex (r, i))) (blockVertex k n (toLex (j, topK))) :=
    fun r j i ↦ (hcov_U r j i).trans (hcov_L r j i).symm
  refine rootedKForest_ext_isChild (fun j ↦ ?_) (fun r j ↦ ?_) (fun j hjU hjL ↦ ?_)
  · -- Roots agree: `j ∈ roots ↔ ¬ ∃ p, blockSpan f j ⊂ blockSpan f p`!
    rw [joinRHat_roots, jcdalEquiv_apply, joinRStar_roots]
    change blockVertex k n (toLex (j, botK)) ∈ F_U.1.1.2 ↔
      blockVertex k n (toLex (j, topK)) ∈ F_L.1.1.2
    rw [hF_U, hF_L, hasseForest_mem_roots_iff, hasseForest_mem_roots_iff,
      arch_upper_span_bot hk f j, arch_lower_span_top hk f j]
    refine not_congr ⟨?_, ?_⟩
    · rintro ⟨q, hq⟩
      let p := (ofLex ((blockVertex k n).symm q)).1
      let s := (ofLex ((blockVertex k n).symm q)).2
      have hq_eta : blockVertex k n (toLex (p, s)) = q := by
        change blockVertex k n (toLex (ofLex ((blockVertex k n).symm q))) = q; simp
      rw [← hq_eta] at hq
      exact ⟨blockVertex k n (toLex (p, topK)),
        arch_lower_span_top hk f p ▸ lt_of_lt_of_le hq (hsub_U p s)⟩
    · rintro ⟨q, hq⟩
      let p := (ofLex ((blockVertex k n).symm q)).1
      let s := (ofLex ((blockVertex k n).symm q)).2
      have hq_eta : blockVertex k n (toLex (p, s)) = q := by
        change blockVertex k n (toLex (ofLex ((blockVertex k n).symm q))) = q; simp
      rw [← hq_eta] at hq
      exact ⟨blockVertex k n (toLex (p, botK)),
        arch_upper_span_bot hk f p ▸ lt_of_lt_of_le hq (hsub_L p s)⟩
  · -- Directed children agree!
    rw [isChild_joinRHat_iff, jcdalEquiv_apply, isChild_joinRStar_iff]
    refine exists_congr fun i ↦ ?_
    change F_U.1.2.IsChild _ _ ↔ F_L.1.2.IsChild _ _
    rw [hF_U, hF_L, hasseForest_isChild_iff, hasseForest_isChild_iff]
    exact hcov_iff r j i
  · -- Edge colors agree!
    let r := (joinRHat hk F_U).isRootedForest.forestParent j
    have hcrj : (joinRHat hk F_U).isRootedForest.IsChild r j :=
      ((joinRHat hk F_U).isRootedForest.isChild_iff r j).mpr ⟨hjU, rfl⟩
    obtain ⟨i, hcU⟩ := (isChild_joinRHat_iff hk F_U r j).mp hcrj
    have hcL : F_L.1.2.IsChild (blockVertex k n (toLex (r, i)))
        (blockVertex k n (toLex (j, topK))) := by
      have h1 : (hasseForest A_U).2.IsChild (blockVertex k n (toLex (r, i)))
          (blockVertex k n (toLex (j, botK))) := hF_U ▸ hcU
      have h2 := (hasseForest_isChild_iff A_L _ _).mpr
        ((hcov_iff r j i).mp ((hasseForest_isChild_iff A_U _ _).mp h1))
      exact hF_L.symm ▸ h2
    have hD : jcdalEquiv hk f = joinRStar hk F_L := jcdalEquiv_apply hk f
    have hec : ∀ (D : RootedKForest k n) (_ : D = joinRStar hk F_L) (hj : j ∉ D.roots),
        edgeColor D j hj = ⟨k - 1 - i.1, by omega⟩ := by
      rintro _ rfl hj
      exact edgeColor_joinRStar_eq hk F_L hj hcL
    rw [edgeColor_joinRHat_eq hk F_U hjU hcU, hec (jcdalEquiv hk f) hD hjL]

/-- **Proposition 3.4**: For `1 ≤ k`, `f ∈ minKFactorizations k n`, and
`F = jcdalEquiv hk f`, we have `semiarea_k(f) = k · maj(F)` and `coarea_k(f) = k · comaj_k(F)`. -/
theorem prop_mainB {k n : ℕ} (hk : 1 ≤ k) (f : {f // f ∈ minKFactorizations k n}) :
    let F := jcdalEquiv hk f
    semiareaK k f.1 = (k : ℤ) * (F.isRootedForest.maj : ℤ) ∧
      coareaK k f.1 = (k : ℤ) * (comajK F : ℤ) := by
  intro F
  let FHat : RHat k n := ⟨cda (upperDecompFact f), cda_upperDecomp_isRHat f⟩
  obtain ⟨ha1, hc1, _, _⟩ := thm_kone (upperDecompFact f)
  rw [← cda_def] at ha1 hc1
  obtain ⟨hcomaj_join, hmaj_join⟩ := lemma_majrel_hat hk FHat
  have hF_eq : joinRHat hk FHat = F := joinRHat_cda_upperDecomp_eq_jcdal hk f
  have hsemi : semiareaK k f.1 = (k : ℤ) * (F.isRootedForest.maj : ℤ) := by
    rw [semiareaK_eq_area_upperDecomp f, ← upperDecompFact_coe, ha1]
    change (FHat.1.2.maj : ℤ) = (k : ℤ) * (F.isRootedForest.maj : ℤ)
    rw [hmaj_join, hF_eq]
    push_cast
    rfl
  have hcoarea : coareaK k f.1 = (k : ℤ) * (comajK F : ℤ) := by
    rw [coareaK_eq_coarea_upperDecomp_sub f, ← upperDecompFact_coe, hc1]
    change (FHat.1.2.comaj : ℤ) - (n : ℤ) * (Nat.choose k 2 : ℤ) = (k : ℤ) * (comajK F : ℤ)
    rw [hcomaj_join, hF_eq]
    push_cast
    ring
  exact ⟨hsemi, hcoarea⟩

/-! ### 4. Theorem 1.2 and Corollary 1.3 -/

/-- **Theorem 1.2**: For `1 ≤ k` and any `n : ℕ`, the explicit
bijection `\phi = jcdalEquiv hk : \mathcal{F}_n^k \simeq \mathcal{R}_n^k` satisfies
`area_k(f) = k · maj_k(\phi(f))`, `coarea_k(f) = k · comaj_k(\phi(f))`,
`semiarea_k(f) = k · maj(\phi(f))`, `cosemiarea_k(f) = k · comaj(\phi(f))`, and
`a_i^k - a_i^0 = k · h(i)` for every `i : Fin n`. -/
theorem thm_maintheorem {k n : ℕ} (hk : 1 ≤ k) (f : {f // f ∈ minKFactorizations k n}) :
    let F := jcdalEquiv hk f
    areaK k f.1 = (k : ℤ) * (majK F : ℤ) ∧
      coareaK k f.1 = (k : ℤ) * (comajK F : ℤ) ∧
      semiareaK k f.1 = (k : ℤ) * (F.isRootedForest.maj : ℤ) ∧
      cosemiareaK k f.1 = (k : ℤ) * (F.isRootedForest.comaj : ℤ) ∧
      ∀ i : Fin n,
        ((cycleEntry k (f.1 i) (Fin.last k)).1 : ℤ) - ((cycleEntry k (f.1 i) 0).1 : ℤ) =
          (k : ℤ) * (F.isRootedForest.hookLength i : ℤ) := by
  obtain ⟨ha, hcosemi, _, hh⟩ := prop_mainA hk f
  obtain ⟨hsemi, hco⟩ := prop_mainB hk f
  exact ⟨ha, hco, hsemi, hcosemi, hh⟩

/-- Composite bijection `\hat{\phi} = \mathsc{gp} \circ \mathsc{jcdal} :
\mathcal{F}_n^k \simeq \mathcal{R}_n^k` for Corollary 1.3. -/
noncomputable def phiHatEquiv {k n : ℕ} (hk : 1 ≤ k) :
    {f // f ∈ minKFactorizations k n} ≃ RootedKForest k n :=
  (jcdalEquiv hk).trans (SimpleGraph.decoratedRootedForestMajInvEquiv (Fin n) (Fin k) Unit)

/-- Forward evaluation of `phiHatEquiv hk`. -/
@[simp, grind =]
theorem phiHatEquiv_apply {k n : ℕ} (hk : 1 ≤ k) (f : {f // f ∈ minKFactorizations k n}) :
    phiHatEquiv hk f =
      SimpleGraph.decoratedRootedForestMajInvEquiv (Fin n) (Fin k) Unit (jcdalEquiv hk f) := by
  rfl

private lemma isKForestIso_decoratedRootedForestMajInvIso {k n : ℕ} (F : RootedKForest k n) :
    IsKForestIso F
      (SimpleGraph.decoratedRootedForestMajInvEquiv (Fin n) (Fin k) Unit F)
      (SimpleGraph.decoratedRootedForestMajInvIso F) := by
  rw [isKForestIso_iff]
  refine ⟨SimpleGraph.decoratedRootedForestMajInvIso_mem_roots_iff F, fun u v hadj ↦ ?_⟩
  simpa using SimpleGraph.edgeLabel_decoratedRootedForestMajInvEquiv F
    ⟨s(u, v), F.graph.mem_edgeSet.mpr hadj⟩

/-- **Corollary 1.3**: For `1 ≤ k` and any `n : ℕ`,
the explicit bijection `\hat{\phi} = phiHatEquiv hk : \mathcal{F}_n^k \simeq \mathcal{R}_n^k`
satisfies `(area_k(f), coarea_k(f)) = k · (inv_k(\hat{\phi}(f)), coinv_k(\hat{\phi}(f)))` and
`(semiarea_k(f), cosemiarea_k(f)) = k · (inv(\hat{\phi}(f)), coinv(\hat{\phi}(f)))`, while
preserving `a_i^k - a_i^0` as `k · h(i)` along the underlying `k`-forest isomorphism. -/
theorem cor_maincor {k n : ℕ} (hk : 1 ≤ k) (f : {f // f ∈ minKFactorizations k n}) :
    let F' := phiHatEquiv hk f
    (areaK k f.1, coareaK k f.1) =
        ((k : ℤ) * (invK F' : ℤ), (k : ℤ) * (coinvK F' : ℤ)) ∧
      (semiareaK k f.1, cosemiareaK k f.1) =
        ((k : ℤ) * (F'.isRootedForest.inv : ℤ), (k : ℤ) * (F'.isRootedForest.coinv : ℤ)) := by
  intro F'
  let F := jcdalEquiv hk f
  obtain ⟨ha, hco, hsemi, hcosemi, _⟩ := thm_maintheorem hk f
  have hiso := isKForestIso_decoratedRootedForestMajInvIso F
  have hinv : F'.isRootedForest.inv = F.isRootedForest.maj :=
    SimpleGraph.inv_decoratedRootedForestMajInvEquiv F
  have hcoinv : F'.isRootedForest.coinv = F.isRootedForest.comaj :=
    SimpleGraph.coinv_decoratedRootedForestMajInvEquiv F
  obtain ⟨hmajK, hcomajK⟩ := hiso.majK_eq_invK_and_comajK_eq_coinvK hinv.symm
  exact ⟨Prod.ext (ha.trans (by rw [hmajK]; rfl)) (hco.trans (by rw [hcomajK]; rfl)),
    Prod.ext (hsemi.trans (by rw [← hinv])) (hcosemi.trans (by rw [← hcoinv]))⟩

end Papers.arxiv_2110_13906
