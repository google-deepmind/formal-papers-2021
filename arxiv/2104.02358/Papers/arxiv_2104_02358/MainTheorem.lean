module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Enhui Shi and Hui Xu,
"A dynamical argument for a Ramsey property", arXiv:2104.02358 (v3),
https://arxiv.org/abs/2104.02358. Original paper copyright (c) 2021 Enhui Shi and Hui Xu,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Topological.ShiXuConjecture
public import Papers.arxiv_2104_02358.BoxDimension
public import Papers.arxiv_2104_02358.RamseyBounds

import Papers.arxiv_2104_02358.RamseyComparison

/-!
# Dynamical Opposite-Ramsey Theorem and Classical Ramsey Comparison

This module formalizes Section 2 and the dynamical-combinatorial synthesis of Section 3 of Enhui
Shi and Hui Xu, *A dynamical argument for a Ramsey property* (`arXiv:2104.02358v3`):

1. **Box-coloring opposite-Ramsey bound (`oppositeRamsey_intBox_card_le_maxSeparatedCard`)**:
   coloring the edges of a finite vertex set $V \subseteq X$ by separating translates in the
   centered integer cube `Dynamics.intBox k n` bounds `oppositeRamsey ((2 * n + 1) ^ k) V.card` by
   `maxSeparatedCard c X`.
2. **General dynamical Ramsey theorem for expansive `ℤ^k`-actions
   (`exists_superPolynomial_oppositeRamsey_limsup_lt_top`)**: every continuous expansive
   `(Fin k → ℤ)`-action on a compact metric space $X$ of infinite covering dimension yields a
   monotone positive sequence `q : ℕ → ℕ` such that `n ↦ (q (⌊Real.log n⌋₊ + 1) : ℝ)` is
   super-polynomial and `oppositeRamsey ((2 * n + 1) ^ k) (q n)` is uniformly bounded (hence has
   finite `limsup`).
3. **Unconditional main theorem on `UnitAddTorus ℕ`
   (`exists_pos_superPolynomial_log_floor_limsup_oppositeRamsey_lt_top`,
   `exists_real_superPolynomial_log_floor_limsup_oppositeRamsey_lt_top`)**: instantiating the
   dynamical argument with Shi–Zhou's expansive `ℤ^2`-action on the infinite-dimensional compact
   torus $\mathbb{T}^{\mathbb{N}}$ establishes the main existence theorem unconditionally in Lean
   with standard Lean axioms, in both `ℕ → ℕ` and positive-integer-valued `ℕ → ℝ` forms.
4. **Subsequence Ramsey sandwich and classical comparison
   (`exists_strictMono_ramsey_sandwich_of_isExpansiveAddAction`,
   `exists_superPolynomial_log_floor_and_strictMono_ramsey_sandwich`)**: extracting a strictly
   increasing positive-integer subsequence along which `r((2n_i + 1)^2, q(n_i)) = r` is constant,
   sandwiching classical symmetric multicolor Ramsey numbers alongside super-exponential growth
   and the Greenwood–Gleason and Abbott / Lefmann–Rödl bounds.
5. **Quadratic box separation and Question 3.1 consequence
   (`exists_ramsey_domination_of_hasQuadraticBoxSeparation`,
   `exists_ramsey_gt_two_rpow_of_shiXuQuadraticExpansiveQuestion`)**: under
   `Dynamics.HasQuadraticBoxSeparation 2 α X` (and conditionally on
   `Dynamics.ShiXuQuadraticExpansiveQuestion`), `q (⌊√(log n)⌋₊ + 1)` is super-polynomial and
   `R_{(2n_i + 1)^2}(r + 1)` dominates `2 ^ (C * (2n_i + 1)^2 * (r + 1))` for every `C : ℝ`.

## Main declarations

- `Papers.arxiv_2104_02358.oppositeRamsey_intBox_card_le_maxSeparatedCard`
- `Papers.arxiv_2104_02358.exists_superPolynomial_oppositeRamsey_limsup_lt_top`
- `Papers.arxiv_2104_02358.exists_pos_superPolynomial_log_floor_limsup_oppositeRamsey_lt_top`
- `Papers.arxiv_2104_02358.exists_real_superPolynomial_log_floor_limsup_oppositeRamsey_lt_top`
- `Papers.arxiv_2104_02358.exists_strictMono_ramsey_sandwich_of_isExpansiveAddAction`
- `Papers.arxiv_2104_02358.exists_superPolynomial_log_floor_and_strictMono_ramsey_sandwich`
- `Papers.arxiv_2104_02358.exists_ramsey_domination_of_hasQuadraticBoxSeparation`
- `Papers.arxiv_2104_02358.exists_ramsey_gt_two_rpow_of_shiXuQuadraticExpansiveQuestion`

## Source correspondence

Source file: `main.tex` (`arXiv:2104.02358v3`):
- Abstract (lines 110–113) and Section 2 (lines 192–210, Theorem 2.1):
  `oppositeRamsey_intBox_card_le_maxSeparatedCard`,
  `exists_superPolynomial_oppositeRamsey_limsup_lt_top`,
  `exists_pos_superPolynomial_log_floor_limsup_oppositeRamsey_lt_top`,
  `exists_real_superPolynomial_log_floor_limsup_oppositeRamsey_lt_top`.
- Section 3 (lines 231–243, Eq. (3.2) and Eq. (3.4)):
  `exists_strictMono_ramsey_sandwich_of_isExpansiveAddAction`,
  `exists_superPolynomial_log_floor_and_strictMono_ramsey_sandwich`.
- Section 3 (lines 245–250, Question 3.1):
  `exists_ramsey_domination_of_hasQuadraticBoxSeparation`,
  `exists_ramsey_gt_two_rpow_of_shiXuQuadraticExpansiveQuestion`.
-/

public section

namespace Papers.arxiv_2104_02358

open SimpleGraph Topology
open scoped ENNReal

private lemma nonempty_of_coveringDim_eq_top {X : Type*} [TopologicalSpace X]
    (hdim : coveringDim X = ⊤) : Nonempty X := by
  by_contra! hemp
  have hbot : coveringDim X = ⊥ := coveringDim_of_isEmpty X
  rw [hdim] at hbot
  exact absurd hbot (by simp)

/-! ### 1. Box-Coloring Opposite-Ramsey Bound -/

section BoxColoring

/-- **Box-coloring opposite-Ramsey bound.** Let `(Fin k → ℤ)` act on a compact metric space `X`. If
every pair of distinct points in `V : Finset X` is separated by at least `c > 0` after translation
by some vector `v ∈ Dynamics.intBox k n`, then
`oppositeRamsey ((2 * n + 1) ^ k) V.card ≤ maxSeparatedCard c X`. -/
theorem oppositeRamsey_intBox_card_le_maxSeparatedCard {X : Type*} [MetricSpace X]
    [CompactSpace X] (k n : ℕ) [AddAction (Fin k → ℤ) X] {c : ℝ} (hc : 0 < c) (V : Finset X)
    (hsep : ∀ ⦃x y : X⦄, x ∈ V → y ∈ V → x ≠ y →
      ∃ v ∈ Dynamics.intBox k n, c ≤ Dist.dist (v +ᵥ x) (v +ᵥ y)) :
    oppositeRamsey ((2 * n + 1) ^ k) V.card ≤ maxSeparatedCard c X := by
  classical
  have hex_sym2 : ∀ e : Sym2 V, ∃ v : ↥(Dynamics.intBox k n),
      ∀ a b : V, s(a, b) = e → a ≠ b → c ≤ Dist.dist (v.1 +ᵥ a.1) (v.1 +ᵥ b.1) := by
    refine Sym2.ind fun x y ↦ ?_
    by_cases hxy : x = y
    · subst hxy
      refine ⟨⟨0, Dynamics.zero_mem_intBox k n⟩, fun a b hab hne ↦ ?_⟩
      rcases Sym2.eq_iff.mp hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact (hne rfl).elim
    · obtain ⟨v, hv, hdist⟩ := hsep x.2 y.2 (Subtype.val_injective.ne hxy)
      refine ⟨⟨v, hv⟩, fun a b hab _ ↦ ?_⟩
      rcases Sym2.eq_iff.mp hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hdist
      · dsimp only; rwa [_root_.dist_comm]
  let labelSym2 : Sym2 V → ↥(Dynamics.intBox k n) := fun e ↦ Classical.choose (hex_sym2 e)
  have hlabelSym2 : ∀ (e : Sym2 V) (a b : V), s(a, b) = e → a ≠ b →
      c ≤ Dist.dist ((labelSym2 e).1 +ᵥ a.1) ((labelSym2 e).1 +ᵥ b.1) :=
    fun e ↦ Classical.choose_spec (hex_sym2 e)
  let colorFn : ∀ u v : V, (⊤ : SimpleGraph V).Adj u v → ↥(Dynamics.intBox k n) :=
    fun u v _ ↦ labelSym2 s(u, v)
  have hsymm : ∀ (u v : V) (huv : (⊤ : SimpleGraph V).Adj u v),
      colorFn v u huv.symm = colorFn u v huv :=
    fun u v _ ↦ congrArg labelSym2 Sym2.eq_swap
  let C : TopEdgeLabeling V ↥(Dynamics.intBox k n) := EdgeLabeling.mk colorFn hsymm
  have : Nonempty ↥(Dynamics.intBox k n) := (Dynamics.nonempty_intBox k n).to_subtype
  obtain ⟨v, H, hH_card, hH_mono⟩ := exists_monochromatic_finset_card_eq_oppositeRamsey C
  rw [Fintype.card_coe, Dynamics.card_intBox k n, Fintype.card_coe] at hH_card
  let emb : V ↪ X := ⟨fun x ↦ v.1 +ᵥ x.1, fun x y h ↦ Subtype.ext (AddAction.injective v.1 h)⟩
  let W : Finset X := H.map emb
  have hW_sep : Metric.IsSeparatedBy c (W : Set X) := by
    rw [Metric.isSeparatedBy_iff]
    intro p hp q hq hpq
    rcases Finset.mem_map.mp (Finset.mem_coe.mp hp) with ⟨a, ha, rfl⟩
    rcases Finset.mem_map.mp (Finset.mem_coe.mp hq) with ⟨b, hb, rfl⟩
    have hab : a ≠ b := fun h ↦ hpq (congrArg emb h)
    have hget : C.get a b hab = v := hH_mono ha hb hab
    rw [EdgeLabeling.get_mk] at hget
    change labelSym2 s(a, b) = v at hget
    change c ≤ Dist.dist (v.1 +ᵥ a.1) (v.1 +ᵥ b.1)
    rw [← hget]
    exact hlabelSym2 s(a, b) a b rfl hab
  calc oppositeRamsey ((2 * n + 1) ^ k) V.card
      = W.card := by rw [← hH_card, Finset.card_map]
    _ ≤ maxSeparatedCard c X := isSeparatedBy_card_le_maxSeparatedCard hW_sep hc

end BoxColoring

/-! ### 2. General Dynamical Ramsey Theorems for Expansive `ℤ^k`-Actions -/

section GeneralDynamicalRamsey

private lemma exists_superPolynomial_oppositeRamsey_of_adapted_metric
    {X : Type*} [MetricSpace X] [CompactSpace X] {k : ℕ} [AddAction (Fin k → ℤ) X]
    (hdim : coveringDim X = ⊤) {α : ℝ} (hα : 1 < α)
    (hMT : ∀ (n : ℕ) ⦃x y : X⦄,
      α ^ (-(n : ℤ)) ≤ dist x y →
      ∃ v ∈ Dynamics.intBox k n, 1 / (4 * α) ≤ dist (v +ᵥ x) (v +ᵥ y)) :
    ∃ (q : ℕ → ℕ) (B : ℕ),
      (∀ n : ℕ, 1 ≤ q n) ∧
      Monotone q ∧
      IsSuperPolynomial (fun n : ℕ ↦ (q (⌊Real.log (n : ℝ)⌋₊ + 1) : ℝ)) ∧
      (∀ n : ℕ, oppositeRamsey ((2 * n + 1) ^ k) (q n) ≤ B) ∧
      Filter.limsup
        (fun n : ℕ ↦ (oppositeRamsey ((2 * n + 1) ^ k) (q n) : ℝ≥0∞))
        Filter.atTop < ⊤ := by
  have : Nonempty X := nonempty_of_coveringDim_eq_top hdim
  have hα0 : 0 < α := zero_lt_one.trans hα
  have hc : 0 < 1 / (4 * α) := by positivity
  have hzpow_pos : ∀ n : ℕ, 0 < α ^ (-(n : ℤ)) := fun n ↦ zpow_pos hα0 _
  let q : ℕ → ℕ := fun n ↦ maxSeparatedCard (α ^ (-(n : ℤ))) X
  let B : ℕ := maxSeparatedCard (1 / (4 * α)) X
  have hq1 : ∀ n : ℕ, 1 ≤ q n := fun n ↦ one_le_maxSeparatedCard (hzpow_pos n)
  have hq_mono : Monotone q := fun m n hmn ↦
    maxSeparatedCard_anti (hzpow_pos n)
      (zpow_le_zpow_right₀ hα.le (neg_le_neg (Nat.cast_le.mpr hmn)))
  have hq_sup : IsSuperPolynomial (fun n : ℕ ↦ (q (⌊Real.log (n : ℝ)⌋₊ + 1) : ℝ)) :=
    isSuperPolynomial_maxSeparatedCard_zpow_neg_log_floor hdim hα
  have hub : ∀ n : ℕ, oppositeRamsey ((2 * n + 1) ^ k) (q n) ≤ B := fun n ↦ by
    obtain ⟨V, hVmax, hVcard⟩ :=
      exists_maximal_finset_card_eq_maxSeparatedCard (X := X) (hzpow_pos n)
    dsimp only [q]
    rw [← hVcard]
    exact oppositeRamsey_intBox_card_le_maxSeparatedCard k n hc V fun x y hx hy hxy ↦
      hMT n (Metric.isSeparatedBy_iff.mp hVmax.prop x hx y hy hxy)
  have hlim : Filter.limsup
      (fun n : ℕ ↦ (oppositeRamsey ((2 * n + 1) ^ k) (q n) : ℝ≥0∞))
      Filter.atTop < ⊤ := by
    refine (Filter.limsup_le_of_le (by isBoundedDefault)
      (Filter.Eventually.of_forall fun n ↦ Nat.cast_le.mpr (hub n))).trans_lt ?_
    exact ENNReal.natCast_lt_top B
  exact ⟨q, B, hq1, hq_mono, hq_sup, hub, hlim⟩

/-- **General dynamical opposite-Ramsey theorem for expansive `ℤ^k`-actions.** For every continuous
expansive `(Fin k → ℤ)`-action on a compact metric space `X` with `coveringDim X = ⊤`, there exist
a monotone positive integer sequence `q : ℕ → ℕ` and an upper bound `B : ℕ` such that
`n ↦ (q (⌊Real.log (n : ℝ)⌋₊ + 1) : ℝ)` is super-polynomial,
`oppositeRamsey ((2 * n + 1) ^ k) (q n) ≤ B` for every `n : ℕ`, and the corresponding `limsup` in
`ℝ≥0∞` is strictly less than `⊤`. -/
theorem exists_superPolynomial_oppositeRamsey_limsup_lt_top
    {X : Type*} [mX : MetricSpace X] [hcompX : CompactSpace X] {k : ℕ}
    [AddAction (Fin k → ℤ) X] [ContinuousVAdd (Fin k → ℤ) X]
    (hdim : coveringDim X = ⊤) (hexp : Dynamics.IsExpansiveAddAction (Fin k → ℤ) X) :
    ∃ (q : ℕ → ℕ) (B : ℕ),
      (∀ n : ℕ, 1 ≤ q n) ∧
      Monotone q ∧
      IsSuperPolynomial (fun n : ℕ ↦ (q (⌊Real.log (n : ℝ)⌋₊ + 1) : ℝ)) ∧
      (∀ n : ℕ, oppositeRamsey ((2 * n + 1) ^ k) (q n) ≤ B) ∧
      Filter.limsup
        (fun n : ℕ ↦ (oppositeRamsey ((2 * n + 1) ^ k) (q n) : ℝ≥0∞))
        Filter.atTop < ⊤ := by
  obtain ⟨α, mD, hα, hunif, hMT⟩ := hexp.exists_compatible_metric_max_ge
  have htop : mD.toUniformSpace.toTopologicalSpace = mX.toUniformSpace.toTopologicalSpace :=
    congrArg (@UniformSpace.toTopologicalSpace X) hunif
  have hcompD : @CompactSpace X mD.toUniformSpace.toTopologicalSpace :=
    htop.symm ▸ hcompX
  have hdimD : @coveringDim X mD.toUniformSpace.toTopologicalSpace = ⊤ :=
    htop.symm ▸ hdim
  exact @exists_superPolynomial_oppositeRamsey_of_adapted_metric X mD hcompD k _ hdimD α hα
    fun n _ _ hdist ↦ (hMT n hdist).1

/-- **Dynamical subsequence Ramsey sandwich for expansive `ℤ^2`-actions.** Every continuous
expansive `(Fin 2 → ℤ)`-action on a compact metric space `X` with `coveringDim X = ⊤` yields a
positive integer sequence `q : ℕ → ℕ` with `m ↦ (q (⌊Real.log (m : ℝ)⌋₊ + 1) : ℝ)`
super-polynomial (hence growing faster than every exponential `A ^ m` for `A > 0`), an integer
`r ≥ 2`, and a strictly increasing sequence `n : ℕ → ℕ` of positive integers along which
`oppositeRamsey ((2 * n i + 1) ^ 2) (q (n i)) = r` and `q (n i)` sandwiches the classical
symmetric multicolor Ramsey numbers alongside the exponential lower and upper bounds. -/
theorem exists_strictMono_ramsey_sandwich_of_isExpansiveAddAction
    {X : Type*} [MetricSpace X] [CompactSpace X]
    [AddAction (Fin 2 → ℤ) X] [ContinuousVAdd (Fin 2 → ℤ) X]
    (hdim : coveringDim X = ⊤) (hexp : Dynamics.IsExpansiveAddAction (Fin 2 → ℤ) X) :
    ∃ (q : ℕ → ℕ) (r : ℕ) (n : ℕ → ℕ),
      (∀ m : ℕ, 1 ≤ q m) ∧
      IsSuperPolynomial (fun m : ℕ ↦ (q (⌊Real.log (m : ℝ)⌋₊ + 1) : ℝ)) ∧
      (∀ A : ℝ, 0 < A →
        Filter.liminf (fun m : ℕ ↦ ENNReal.ofReal ((q m : ℝ) / A ^ m)) Filter.atTop = ⊤) ∧
      Filter.limsup
        (fun m : ℕ ↦ (oppositeRamsey ((2 * m + 1) ^ 2) (q m) : ℝ≥0∞))
        Filter.atTop < ⊤ ∧
      2 ≤ r ∧ StrictMono n ∧ (∀ i : ℕ, 1 ≤ n i) ∧
      ∀ i : ℕ,
        oppositeRamsey ((2 * n i + 1) ^ 2) (q (n i)) = r ∧
        symmetricMulticolorRamsey ((2 * n i + 1) ^ 2) r ≤ q (n i) ∧
        q (n i) < symmetricMulticolorRamsey ((2 * n i + 1) ^ 2) (r + 1) ∧
        q (n i) ≤ symmetricMulticolorRamsey ((2 * n i + 1) ^ 2) (r + 1) ∧
        (2 : ℝ) ^ ((((2 * n i + 1) ^ 2 : ℕ) : ℝ) * ((r + 1 : ℕ) : ℝ) / 9) <
          (symmetricMulticolorRamsey ((2 * n i + 1) ^ 2) (r + 1) : ℝ) ∧
        (symmetricMulticolorRamsey ((2 * n i + 1) ^ 2) r : ℝ) ≤
          ((((2 * n i + 1) ^ 2) ^ ((2 * n i + 1) ^ 2 * r) : ℕ) : ℝ) := by
  obtain ⟨q, _, hq1, _, hq_sup, _, hlim⟩ :=
    exists_superPolynomial_oppositeRamsey_limsup_lt_top hdim hexp
  obtain ⟨hexp_div, r, n, hr2, hn_mono, hn_pos, hsand⟩ :=
    exists_strictMono_oppositeRamsey_sq_odd_eq_and_sandwich hq_sup hlim
  exact ⟨q, r, n, hq1, hq_sup, hexp_div, hlim, hr2, hn_mono, hn_pos, hsand⟩

end GeneralDynamicalRamsey

/-! ### 3. Unconditional Main Theorem and Classical Ramsey Sandwich on `UnitAddTorus ℕ` -/

section UnconditionalMainTheorem

private lemma coveringDim_unitAddTorus_nat : coveringDim (UnitAddTorus ℕ) = ⊤ := by
  by_contra hne
  exact PaperLib.Topology.not_hasFiniteCoveringDim_unitAddTorus_nat
    (by simpa [HasFiniteCoveringDim] using lt_top_iff_ne_top.mpr hne)

/-- **Unconditional opposite-Ramsey boundedness under logarithmic super-polynomial growth.** There
exists a positive integer sequence `q : ℕ → ℕ` (`∀ n, 1 ≤ q n`) such that
`n ↦ (q (⌊Real.log (n : ℝ)⌋₊ + 1) : ℝ)` is super-polynomial and
`Filter.limsup (fun n : ℕ ↦ (oppositeRamsey ((2 * n + 1) ^ 2) (q n) : ℝ≥0∞)) Filter.atTop < ⊤`. -/
theorem exists_pos_superPolynomial_log_floor_limsup_oppositeRamsey_lt_top :
    ∃ q : ℕ → ℕ,
      (∀ n : ℕ, 1 ≤ q n) ∧
      IsSuperPolynomial (fun n : ℕ ↦ (q (⌊Real.log (n : ℝ)⌋₊ + 1) : ℝ)) ∧
      Filter.limsup
        (fun n : ℕ ↦ (oppositeRamsey ((2 * n + 1) ^ 2) (q n) : ℝ≥0∞))
        Filter.atTop < ⊤ := by
  obtain ⟨mT, act, hunif, hcont, hexp⟩ := UnitAddTorus.exists_expansive_z2_addAction_nat
  have htop : mT.toUniformSpace.toTopologicalSpace =
      (inferInstance : TopologicalSpace (UnitAddTorus ℕ)) :=
    congrArg (@UniformSpace.toTopologicalSpace (UnitAddTorus ℕ)) hunif
  have hcomp : @CompactSpace (UnitAddTorus ℕ) mT.toUniformSpace.toTopologicalSpace :=
    htop.symm ▸ (inferInstance : CompactSpace (UnitAddTorus ℕ))
  have hcont' : @ContinuousVAdd (Fin 2 → ℤ) (UnitAddTorus ℕ) act.toVAdd _
      mT.toUniformSpace.toTopologicalSpace :=
    htop.symm ▸ hcont
  have hdim : @coveringDim (UnitAddTorus ℕ) mT.toUniformSpace.toTopologicalSpace = ⊤ :=
    htop.symm ▸ coveringDim_unitAddTorus_nat
  obtain ⟨q, _, hq1, _, hq_sup, _, hlim⟩ :=
    @exists_superPolynomial_oppositeRamsey_limsup_lt_top
      (UnitAddTorus ℕ) mT hcomp 2 act hcont' hdim hexp
  exact ⟨q, hq1, hq_sup, hlim⟩

/-- **Real-valued formulation of unconditional opposite-Ramsey boundedness.** There exists a
positive-integer-valued function `q : ℕ → ℝ` (`∀ n, ∃ m : ℕ, 1 ≤ m ∧ q n = (m : ℝ)`) such that
`n ↦ q (⌊Real.log (n : ℝ)⌋₊ + 1)` is super-polynomial and
`Filter.limsup (fun n : ℕ ↦ (oppositeRamsey ((2 * n + 1) ^ 2) ⌊q n⌋₊ : ℝ≥0∞)) Filter.atTop < ⊤`. -/
theorem exists_real_superPolynomial_log_floor_limsup_oppositeRamsey_lt_top :
    ∃ q : ℕ → ℝ,
      (∀ n : ℕ, ∃ m : ℕ, 1 ≤ m ∧ q n = (m : ℝ)) ∧
      IsSuperPolynomial (fun n : ℕ ↦ q (⌊Real.log (n : ℝ)⌋₊ + 1)) ∧
      Filter.limsup
        (fun n : ℕ ↦ (oppositeRamsey ((2 * n + 1) ^ 2) ⌊q n⌋₊ : ℝ≥0∞))
        Filter.atTop < ⊤ := by
  obtain ⟨q, hq1, hq_sup, hlim⟩ :=
    exists_pos_superPolynomial_log_floor_limsup_oppositeRamsey_lt_top
  refine ⟨fun n ↦ (q n : ℝ), fun n ↦ ⟨q n, hq1 n, rfl⟩, hq_sup, ?_⟩
  simpa only [Nat.floor_natCast] using hlim

/-- **Unconditional super-exponential sequence and subsequence Ramsey sandwich.** There exist a
positive integer sequence `q : ℕ → ℕ`, an integer `r ≥ 2`, and a strictly increasing sequence
`n : ℕ → ℕ` of positive integers such that `m ↦ (q (⌊Real.log (m : ℝ)⌋₊ + 1) : ℝ)` is
super-polynomial, `q` dominates `A ^ m` for every `A > 0`, `oppositeRamsey ((2 * m + 1) ^ 2) (q m)`
has finite `limsup`, and for every `i : ℕ`, `oppositeRamsey ((2 * n i + 1) ^ 2) (q (n i)) = r`
and `q (n i)` sandwiches the symmetric multicolor Ramsey numbers between `(2 * n i + 1) ^ 2`-color
exponential bounds. -/
theorem exists_superPolynomial_log_floor_and_strictMono_ramsey_sandwich :
    ∃ (q : ℕ → ℕ) (r : ℕ) (n : ℕ → ℕ),
      (∀ m : ℕ, 1 ≤ q m) ∧
      IsSuperPolynomial (fun m : ℕ ↦ (q (⌊Real.log (m : ℝ)⌋₊ + 1) : ℝ)) ∧
      (∀ A : ℝ, 0 < A →
        Filter.liminf (fun m : ℕ ↦ ENNReal.ofReal ((q m : ℝ) / A ^ m)) Filter.atTop = ⊤) ∧
      Filter.limsup
        (fun m : ℕ ↦ (oppositeRamsey ((2 * m + 1) ^ 2) (q m) : ℝ≥0∞))
        Filter.atTop < ⊤ ∧
      2 ≤ r ∧ StrictMono n ∧ (∀ i : ℕ, 1 ≤ n i) ∧
      ∀ i : ℕ,
        oppositeRamsey ((2 * n i + 1) ^ 2) (q (n i)) = r ∧
        symmetricMulticolorRamsey ((2 * n i + 1) ^ 2) r ≤ q (n i) ∧
        q (n i) < symmetricMulticolorRamsey ((2 * n i + 1) ^ 2) (r + 1) ∧
        q (n i) ≤ symmetricMulticolorRamsey ((2 * n i + 1) ^ 2) (r + 1) ∧
        (2 : ℝ) ^ ((((2 * n i + 1) ^ 2 : ℕ) : ℝ) * ((r + 1 : ℕ) : ℝ) / 9) <
          (symmetricMulticolorRamsey ((2 * n i + 1) ^ 2) (r + 1) : ℝ) ∧
        (symmetricMulticolorRamsey ((2 * n i + 1) ^ 2) r : ℝ) ≤
          ((((2 * n i + 1) ^ 2) ^ ((2 * n i + 1) ^ 2 * r) : ℕ) : ℝ) := by
  obtain ⟨mT, act, hunif, hcont, hexp⟩ := UnitAddTorus.exists_expansive_z2_addAction_nat
  have htop : mT.toUniformSpace.toTopologicalSpace =
      (inferInstance : TopologicalSpace (UnitAddTorus ℕ)) :=
    congrArg (@UniformSpace.toTopologicalSpace (UnitAddTorus ℕ)) hunif
  have hcomp : @CompactSpace (UnitAddTorus ℕ) mT.toUniformSpace.toTopologicalSpace :=
    htop.symm ▸ (inferInstance : CompactSpace (UnitAddTorus ℕ))
  have hcont' : @ContinuousVAdd (Fin 2 → ℤ) (UnitAddTorus ℕ) act.toVAdd _
      mT.toUniformSpace.toTopologicalSpace :=
    htop.symm ▸ hcont
  have hdim : @coveringDim (UnitAddTorus ℕ) mT.toUniformSpace.toTopologicalSpace = ⊤ :=
    htop.symm ▸ coveringDim_unitAddTorus_nat
  exact @exists_strictMono_ramsey_sandwich_of_isExpansiveAddAction
    (UnitAddTorus ℕ) mT hcomp act hcont' hdim hexp

end UnconditionalMainTheorem

/-! ### 4. Quadratic Box Separation and Conditional Ramsey Domination -/

section ConditionalQuadraticRamsey

/-- **Quadratic box-separation Ramsey domination theorem.** If `(Fin 2 → ℤ)` acts on a compact
metric space `X` with `coveringDim X = ⊤` and satisfies `Dynamics.HasQuadraticBoxSeparation 2 α X`,
then there exist a positive integer sequence `q : ℕ → ℕ`, an integer `r ≥ 2`, and a strictly
increasing sequence `n : ℕ → ℕ` of positive integers such that
`m ↦ (q (⌊Real.sqrt (Real.log (m : ℝ))⌋₊ + 1) : ℝ)` is super-polynomial, `q m` dominates
`A ^ (m ^ 2)` for every `A > 0`, `oppositeRamsey ((2 * m + 1) ^ 2) (q m)` has finite `limsup`,
`q (n i)` sandwiches `symmetricMulticolorRamsey ((2 * n i + 1) ^ 2)` between orders `r` and
`r + 1`, and `symmetricMulticolorRamsey ((2 * n i + 1) ^ 2) (r + 1)` grows faster than
`(2 : ℝ) ^ (C * (2 * n i + 1) ^ 2 * (r + 1))` for every `C : ℝ`. -/
theorem exists_ramsey_domination_of_hasQuadraticBoxSeparation
    {X : Type*} [MetricSpace X] [CompactSpace X] [AddAction (Fin 2 → ℤ) X] {α : ℝ}
    (hdim : coveringDim X = ⊤) (hqsep : Dynamics.HasQuadraticBoxSeparation 2 α X) :
    ∃ (q : ℕ → ℕ) (r : ℕ) (n : ℕ → ℕ),
      (∀ m : ℕ, 1 ≤ q m) ∧
      IsSuperPolynomial (fun m : ℕ ↦ (q (⌊Real.sqrt (Real.log (m : ℝ))⌋₊ + 1) : ℝ)) ∧
      (∀ A : ℝ, 0 < A →
        Filter.liminf (fun m : ℕ ↦ ENNReal.ofReal ((q m : ℝ) / A ^ (m ^ 2))) Filter.atTop = ⊤) ∧
      Filter.limsup
        (fun m : ℕ ↦ (oppositeRamsey ((2 * m + 1) ^ 2) (q m) : ℝ≥0∞))
        Filter.atTop < ⊤ ∧
      2 ≤ r ∧ StrictMono n ∧ (∀ i : ℕ, 1 ≤ n i) ∧
      (∀ i : ℕ,
        oppositeRamsey ((2 * n i + 1) ^ 2) (q (n i)) = r ∧
        symmetricMulticolorRamsey ((2 * n i + 1) ^ 2) r ≤ q (n i) ∧
        q (n i) < symmetricMulticolorRamsey ((2 * n i + 1) ^ 2) (r + 1) ∧
        q (n i) ≤ symmetricMulticolorRamsey ((2 * n i + 1) ^ 2) (r + 1)) ∧
      ∀ C : ℝ,
        Filter.liminf
          (fun i : ℕ ↦
            ENNReal.ofReal
              ((symmetricMulticolorRamsey ((2 * n i + 1) ^ 2) (r + 1) : ℝ) /
                (2 : ℝ) ^ (C * (((2 * n i + 1) ^ 2 : ℕ) : ℝ) * ((r + 1 : ℕ) : ℝ))))
          Filter.atTop = ⊤ := by
  have : Nonempty X := nonempty_of_coveringDim_eq_top hdim
  have hα : 1 < α := hqsep.one_lt
  have hα0 : 0 < α := zero_lt_one.trans hα
  have hc : 0 < 1 / (4 * α) := by positivity
  have hzpow_pos : ∀ m : ℕ, 0 < α ^ (-((m ^ 2 : ℕ) : ℤ)) := fun m ↦ zpow_pos hα0 _
  let q : ℕ → ℕ := fun m ↦ maxSeparatedCard (α ^ (-((m ^ 2 : ℕ) : ℤ))) X
  let B : ℕ := maxSeparatedCard (1 / (4 * α)) X
  have hq1 : ∀ m : ℕ, 1 ≤ q m := fun m ↦ one_le_maxSeparatedCard (hzpow_pos m)
  have hq_sup :
      IsSuperPolynomial (fun m : ℕ ↦ (q (⌊Real.sqrt (Real.log (m : ℝ))⌋₊ + 1) : ℝ)) :=
    isSuperPolynomial_maxSeparatedCard_zpow_neg_sq_sqrt_log_floor hdim hα
  have hq_div : ∀ A : ℝ, 0 < A →
      Filter.liminf (fun m : ℕ ↦ ENNReal.ofReal ((q m : ℝ) / A ^ (m ^ 2))) Filter.atTop = ⊤ :=
    fun A hA ↦ liminf_div_pow_sq_eq_top_of_isSuperPolynomial_sqrt_log_floor
      (fun m ↦ Nat.cast_nonneg (q m)) hq_sup hA
  have hub_ev : ∀ᶠ m : ℕ in Filter.atTop,
      (oppositeRamsey ((2 * m + 1) ^ 2) (q m) : ℝ≥0∞) ≤ (B : ℝ≥0∞) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with m hm
    obtain ⟨V, hVmax, hVcard⟩ :=
      exists_maximal_finset_card_eq_maxSeparatedCard (X := X) (hzpow_pos m)
    refine Nat.cast_le.mpr ?_
    dsimp only [q]
    rw [← hVcard]
    exact oppositeRamsey_intBox_card_le_maxSeparatedCard 2 m hc V fun x y hx hy hxy ↦
      hqsep.exists_mem_intBox hm hxy (Metric.isSeparatedBy_iff.mp hVmax.prop x hx y hy hxy)
  have hlim : Filter.limsup
      (fun m : ℕ ↦ (oppositeRamsey ((2 * m + 1) ^ 2) (q m) : ℝ≥0∞))
      Filter.atTop < ⊤ :=
    (Filter.limsup_le_of_le (by isBoundedDefault) hub_ev).trans_lt (ENNReal.natCast_lt_top B)
  obtain ⟨r, n, hr2, hn_mono, hn_pos, hsand, hdom⟩ :=
    exists_strictMono_ramsey_gt_two_rpow_of_sqrt_log_floor hq_sup hlim
  exact ⟨q, r, n, hq1, hq_sup, hq_div, hlim, hr2, hn_mono, hn_pos, hsand, hdom⟩

/-- **Conditional super-exponential multicolor Ramsey lower bound under the Shi–Xu question.**
Assuming a positive answer to `Dynamics.ShiXuQuadraticExpansiveQuestion`, there exist a positive
integer sequence `q : ℕ → ℕ`, an integer `r ≥ 2`, and a strictly increasing sequence `n : ℕ → ℕ` of
positive integers such that `m ↦ (q (⌊Real.sqrt (Real.log (m : ℝ))⌋₊ + 1) : ℝ)` is
super-polynomial, `q m` dominates `A ^ (m ^ 2)` for every `A > 0`,
`oppositeRamsey ((2 * m + 1) ^ 2) (q m)` has finite `limsup`, `q (n i)` sandwiches
`symmetricMulticolorRamsey ((2 * n i + 1) ^ 2)` between orders `r` and `r + 1`, and
`symmetricMulticolorRamsey ((2 * n i + 1) ^ 2) (r + 1)` grows faster than
`(2 : ℝ) ^ (C * (2 * n i + 1) ^ 2 * (r + 1))` for every `C : ℝ`. -/
theorem exists_ramsey_gt_two_rpow_of_shiXuQuadraticExpansiveQuestion
    (hQ : Dynamics.ShiXuQuadraticExpansiveQuestion) :
    ∃ (q : ℕ → ℕ) (r : ℕ) (n : ℕ → ℕ),
      (∀ m : ℕ, 1 ≤ q m) ∧
      IsSuperPolynomial (fun m : ℕ ↦ (q (⌊Real.sqrt (Real.log (m : ℝ))⌋₊ + 1) : ℝ)) ∧
      (∀ A : ℝ, 0 < A →
        Filter.liminf (fun m : ℕ ↦ ENNReal.ofReal ((q m : ℝ) / A ^ (m ^ 2))) Filter.atTop = ⊤) ∧
      Filter.limsup
        (fun m : ℕ ↦ (oppositeRamsey ((2 * m + 1) ^ 2) (q m) : ℝ≥0∞))
        Filter.atTop < ⊤ ∧
      2 ≤ r ∧ StrictMono n ∧ (∀ i : ℕ, 1 ≤ n i) ∧
      (∀ i : ℕ,
        oppositeRamsey ((2 * n i + 1) ^ 2) (q (n i)) = r ∧
        symmetricMulticolorRamsey ((2 * n i + 1) ^ 2) r ≤ q (n i) ∧
        q (n i) < symmetricMulticolorRamsey ((2 * n i + 1) ^ 2) (r + 1) ∧
        q (n i) ≤ symmetricMulticolorRamsey ((2 * n i + 1) ^ 2) (r + 1)) ∧
      ∀ C : ℝ,
        Filter.liminf
          (fun i : ℕ ↦
            ENNReal.ofReal
              ((symmetricMulticolorRamsey ((2 * n i + 1) ^ 2) (r + 1) : ℝ) /
                (2 : ℝ) ^ (C * (((2 * n i + 1) ^ 2 : ℕ) : ℝ) * ((r + 1 : ℕ) : ℝ))))
          Filter.atTop = ⊤ := by
  obtain ⟨X, mX, hcomp, hact, _, hdim, _, _, hqsep⟩ :=
    Dynamics.shiXuQuadraticExpansiveQuestion_iff.mp hQ
  let _ : MetricSpace X := mX
  let _ : CompactSpace X := hcomp
  let _ : AddAction (Fin 2 → ℤ) X := hact
  exact exists_ramsey_domination_of_hasQuadraticBoxSeparation hdim hqsep

end ConditionalQuadraticRamsey

end Papers.arxiv_2104_02358

end
