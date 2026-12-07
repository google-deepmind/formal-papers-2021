module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Debarun Ghosh, Ervin Győri, Addisu Paulos,
   Chuanqi Xiao, "Planar Tur\'an Number of Double Stars", arXiv:2110.10515,
   https://arxiv.org/abs/2110.10515. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ElectricalNetwork.Platonic
public import Papers.arxiv_2110_10515.Defs

import PaperLib.Topology.JordanCurve.PlanarGraph.Basic
import PaperLib.Topology.Path.Arc
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Complex.Norm
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Cast.Order.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Conclusions, Open Conjectures, and Lower-Bound Constructions (`arXiv:2110.10515`, Section 8)

Formalizes Section 8 (`\section{Conclusions}`) of Ghosh–Győri–Paulos–Xiao (`arXiv:2110.10515v3`)
under standard Lean axioms on canonical `SimpleGraph`, `SimpleGraph.doubleStar`,
`SimpleGraph.IsTopologicallyPlanar`, `SimpleGraph.planarExtremalNumber`, and
`SimpleGraph.icosahedronGraph` carriers.

## Main declarations

* `Papers.«arxiv-2110.10515».conjecture1S24`, `Papers.«arxiv-2110.10515».conjecture2S33`,
  `Papers.«arxiv-2110.10515».conjecture3S34`, `Papers.«arxiv-2110.10515».conjecture4S35`:
  Section 8 Conjectures 1–4 for $\mathrm{ex}_{\mathcal{P}}(n, S_{2,4})$,
  $\mathrm{ex}_{\mathcal{P}}(n, S_{3,3})$, $\mathrm{ex}_{\mathcal{P}}(n, S_{3,4})$, and
  $\mathrm{ex}_{\mathcal{P}}(n, S_{3,5})$.
* `Papers.«arxiv-2110.10515».t7Graph`, `Papers.«arxiv-2110.10515».disjointT7Graph`,
  `Papers.«arxiv-2110.10515».conjecture1_lower_bound`: 7-vertex planar triangulation (`15` edges)
  and its `k`-fold disjoint union proving `15 / 7 * n ≤ ex_P(n, S_{2,4})` for `7 ∣ n`.
* `Papers.«arxiv-2110.10515».isTopologicallyPlanar_icosahedronGraph`,
  `Papers.«arxiv-2110.10515».free_doubleStar_three_four_icosahedronGraph`,
  `Papers.«arxiv-2110.10515».card_edgeFinset_icosahedronGraph`,
  `Papers.«arxiv-2110.10515».disjointIcosahedronGraph`,
  `Papers.«arxiv-2110.10515».conjecture3_lower_bound`: topological planarity, `S_{3,4}`-freeness,
  and `30`-edge count of the icosahedron graph and its `k`-fold disjoint union proving
  `5 / 2 * n ≤ ex_P(n, S_{3,4})` for `12 ∣ n`.
* `Papers.«arxiv-2110.10515».qnGraph`, `Papers.«arxiv-2110.10515».gnRAdj`,
  `Papers.«arxiv-2110.10515».gnGraph`, `Papers.«arxiv-2110.10515».isTopologicallyPlanar_gnGraph`,
  `Papers.«arxiv-2110.10515».free_doubleStar_three_five_gnGraph`,
  `Papers.«arxiv-2110.10515».card_edgeFinset_gnGraph`,
  `Papers.«arxiv-2110.10515».claim_cm1_repaired`: concentric-triangle constructions `Q_n` and `G_n`
  on `3 * m` vertices, topological planarity, `S_{3,5}`-freeness, exact edge count
  `6 * m - 3 + 6 * (m / 3)`, and repaired Claim `\ref{cm1}` (`2 * n - 3 + 6 * (n / 9)` edges).

## Source correspondence

Corresponds to `main.tex` lines 2124–2440 (`\section{Conclusions}`):
* Conjectures 1–4 (`main.tex:2126–2222`): `conjecture1S24`–`conjecture4S35`.
* Disjoint 7-vertex triangulations (`main.tex:2125`): `t7Graph`, `disjointT7Graph`,
  `conjecture1_lower_bound`.
* Disjoint 12-vertex 5-regular maximal planar graphs (`main.tex:2146`, Figure `\ref{c3}`):
  `isTopologicallyPlanar_icosahedronGraph`, `disjointIcosahedronGraph`, `conjecture3_lower_bound`.
* Constructions `Q_n` and `G_n` and repaired Claim `\ref{cm1}` (`main.tex:2225–2439`):
  `qnGraph`, `gnGraph`, `claim_cm1_repaired`.

## Formalization notes

In `Claim \ref{cm1}` (`main.tex:2421–2422`), `G_n` is stated to have `8 / 3 * n` edges for `3 ∣ n`,
whereas the actual edge count of `G_n` is `2 * n - 3 + 6 * (n / 9)` (`card_edgeFinset_gnGraph`,
equal to `21 ≠ 24` at `n = 9`).
-/

@[expose] public section

namespace Papers.arxiv_2110_10515

open SimpleGraph Finset

section Conjectures

/-- **Conjecture 1** (`arXiv:2110.10515`, Section 8): for every `n` divisible by `7`,
`(planarExtremalNumber n (doubleStar 2 4) : ℝ) = 15 / 7 * (n : ℝ)`. -/
def conjecture1S24 : Prop :=
  ∀ n : ℕ, 7 ∣ n → (planarExtremalNumber n (doubleStar 2 4) : ℝ) = 15 / 7 * (n : ℝ)

/-- Definitional expansion of `conjecture1S24`. -/
theorem conjecture1S24_def :
    conjecture1S24 =
      (∀ n : ℕ, 7 ∣ n → (planarExtremalNumber n (doubleStar 2 4) : ℝ) = 15 / 7 * (n : ℝ)) :=
  rfl

/-- **Conjecture 2** (`arXiv:2110.10515`, Section 8): exact piecewise formula for
`planarExtremalNumber n (doubleStar 3 3)` for all `3 ≤ n`. -/
def conjecture2S33 : Prop :=
  ∀ n : ℕ, 3 ≤ n →
    planarExtremalNumber n (doubleStar 3 3) =
      if n ≤ 7 then 3 * n - 6
      else if n = 8 then 16
      else if n = 9 then 18
      else 5 * n / 2 - 5

/-- Definitional expansion of `conjecture2S33`. -/
theorem conjecture2S33_def :
    conjecture2S33 =
      (∀ n : ℕ, 3 ≤ n →
        planarExtremalNumber n (doubleStar 3 3) =
          if n ≤ 7 then 3 * n - 6
          else if n = 8 then 16
          else if n = 9 then 18
          else 5 * n / 2 - 5) :=
  rfl

/-- **Conjecture 3** (`arXiv:2110.10515`, Section 8): for every `n` divisible by `12`,
`(planarExtremalNumber n (doubleStar 3 4) : ℝ) = 5 / 2 * (n : ℝ)`. -/
def conjecture3S34 : Prop :=
  ∀ n : ℕ, 12 ∣ n → (planarExtremalNumber n (doubleStar 3 4) : ℝ) = 5 / 2 * (n : ℝ)

/-- Definitional expansion of `conjecture3S34`. -/
theorem conjecture3S34_def :
    conjecture3S34 =
      (∀ n : ℕ, 12 ∣ n → (planarExtremalNumber n (doubleStar 3 4) : ℝ) = 5 / 2 * (n : ℝ)) :=
  rfl

/-- **Conjecture 4** (`arXiv:2110.10515`, Section 8): there exists `C : ℝ` such that
`|(planarExtremalNumber n (doubleStar 3 5) : ℝ) - 8 / 3 * (n : ℝ)| ≤ C` for all `1 ≤ n`. -/
def conjecture4S35 : Prop :=
  ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
    |(planarExtremalNumber n (doubleStar 3 5) : ℝ) - 8 / 3 * (n : ℝ)| ≤ C

/-- Definitional expansion of `conjecture4S35`. -/
theorem conjecture4S35_def :
    conjecture4S35 =
      (∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
        |(planarExtremalNumber n (doubleStar 3 5) : ℝ) - 8 / 3 * (n : ℝ)| ≤ C) :=
  rfl

end Conjectures

section PlanarCoordinateHelpers

private noncomputable def intPoint (p : ℤ × ℤ) : ℂ :=
  (p.1 : ℝ) + (p.2 : ℝ) * Complex.I

private lemma intPoint_re_im (p : ℤ × ℤ) :
    (intPoint p).re = (p.1 : ℝ) ∧ (intPoint p).im = (p.2 : ℝ) := by
  simp [intPoint]

private lemma injective_intPoint {V : Type*} (p : V → ℤ × ℤ)
    (hp : Function.Injective p) : Function.Injective (fun v ↦ intPoint (p v)) := by
  intro u v huv
  apply hp
  have hre : ((p u).1 : ℝ) = ((p v).1 : ℝ) := by
    simpa [intPoint] using congrArg Complex.re huv
  have him : ((p u).2 : ℝ) = ((p v).2 : ℝ) := by
    simpa [intPoint] using congrArg Complex.im huv
  exact Prod.ext (by exact_mod_cast hre) (by exact_mod_cast him)

private def vertAvoidInt (a b w : ℤ × ℤ) : Bool :=
  let ux := b.1 - a.1
  let uy := b.2 - a.2
  let qx := w.1 - a.1
  let qy := w.2 - a.2
  let cross := ux * qy - uy * qx
  let du := ux * ux + uy * uy
  let dot := ux * qx + uy * qy
  decide (cross ≠ 0 ∨ dot ≤ 0 ∨ du ≤ dot)

private lemma vertAvoidInt_sound {a b w : ℤ × ℤ} (hab : a ≠ b)
    (havoid : vertAvoidInt a b w = true) {t : unitInterval}
    (ht0 : (0 : ℝ) < (t : ℝ)) (ht1 : (t : ℝ) < 1) :
    _root_.Path.segment (intPoint a) (intPoint b) t ≠ intPoint w := by
  intro htw
  rw [_root_.Path.segment_apply, AffineMap.lineMap_apply_module] at htw
  have hre : (1 - (t : ℝ)) * (a.1 : ℝ) + (t : ℝ) * (b.1 : ℝ) = (w.1 : ℝ) := by
    simpa [intPoint] using congrArg Complex.re htw
  have him : (1 - (t : ℝ)) * (a.2 : ℝ) + (t : ℝ) * (b.2 : ℝ) = (w.2 : ℝ) := by
    simpa [intPoint] using congrArg Complex.im htw
  let ux : ℤ := b.1 - a.1
  let uy : ℤ := b.2 - a.2
  let qx : ℤ := w.1 - a.1
  let qy : ℤ := w.2 - a.2
  have hqx : (qx : ℝ) = (t : ℝ) * (ux : ℝ) := by dsimp [qx, ux]; push_cast; linarith
  have hqy : (qy : ℝ) = (t : ℝ) * (uy : ℝ) := by dsimp [qy, uy]; push_cast; linarith
  have hcrossR : ((ux * qy - uy * qx : ℤ) : ℝ) = 0 := by
    push_cast; rw [hqx, hqy]; ring
  have hcross : ux * qy - uy * qx = 0 := by exact_mod_cast hcrossR
  have hdu_pos : 0 < ux * ux + uy * uy := by
    by_contra hle
    have h0 : ux * ux + uy * uy ≤ 0 := by omega
    have hux : ux = 0 := by nlinarith
    have huy : uy = 0 := by nlinarith
    apply hab
    ext <;> dsimp [ux, uy] at hux huy <;> omega
  have hduR : (0 : ℝ) < ((ux * ux + uy * uy : ℤ) : ℝ) := by exact_mod_cast hdu_pos
  have hdotR : ((ux * qx + uy * qy : ℤ) : ℝ) = (t : ℝ) * ((ux * ux + uy * uy : ℤ) : ℝ) := by
    push_cast; rw [hqx, hqy]; ring
  have hdot0 : 0 < ux * qx + uy * qy := by
    have : (0 : ℝ) < ((ux * qx + uy * qy : ℤ) : ℝ) := by rw [hdotR]; nlinarith
    exact_mod_cast this
  have hdot_lt : ux * qx + uy * qy < ux * ux + uy * uy := by
    have : ((ux * qx + uy * qy : ℤ) : ℝ) < ((ux * ux + uy * uy : ℤ) : ℝ) := by
      rw [hdotR]; nlinarith
    exact_mod_cast this
  simp only [vertAvoidInt, decide_eq_true_eq] at havoid
  rcases havoid with h | h | h
  · exact h hcross
  · exact absurd h (not_le_of_gt hdot0)
  · exact absurd h (not_le_of_gt hdot_lt)

private def segDisjInt (a b c d : ℤ × ℤ) : Bool :=
  let ux := b.1 - a.1
  let uy := b.2 - a.2
  let vx := d.1 - c.1
  let vy := d.2 - c.2
  let wx := c.1 - a.1
  let wy := c.2 - a.2
  let det := ux * vy - uy * vx
  let n1 := wx * vy - wy * vx
  let n2 := wx * uy - wy * ux
  let du := ux * ux + uy * uy
  let p1 := ux * wx + uy * wy
  let p2 := ux * (d.1 - a.1) + uy * (d.2 - a.2)
  if det ≠ 0 then
    decide (¬ (0 < det * n1 ∧ det * n1 < det * det ∧ 0 < det * n2 ∧ det * n2 < det * det))
  else
    decide (n2 ≠ 0 ∨ (p1 ≤ 0 ∧ p2 ≤ 0) ∨ (du ≤ p1 ∧ du ≤ p2))

private lemma segDisjInt_sound {a b c d : ℤ × ℤ} (hab : a ≠ b)
    (hdisj : segDisjInt a b c d = true) {s t : unitInterval}
    (hs0 : (0 : ℝ) < (s : ℝ)) (hs1 : (s : ℝ) < 1)
    (ht0 : (0 : ℝ) < (t : ℝ)) (ht1 : (t : ℝ) < 1) :
    _root_.Path.segment (intPoint a) (intPoint b) s ≠
      _root_.Path.segment (intPoint c) (intPoint d) t := by
  intro hst
  rw [_root_.Path.segment_apply, _root_.Path.segment_apply,
    AffineMap.lineMap_apply_module, AffineMap.lineMap_apply_module] at hst
  have hre : (1 - (s : ℝ)) * (a.1 : ℝ) + (s : ℝ) * (b.1 : ℝ) =
      (1 - (t : ℝ)) * (c.1 : ℝ) + (t : ℝ) * (d.1 : ℝ) := by
    simpa [intPoint] using congrArg Complex.re hst
  have him : (1 - (s : ℝ)) * (a.2 : ℝ) + (s : ℝ) * (b.2 : ℝ) =
      (1 - (t : ℝ)) * (c.2 : ℝ) + (t : ℝ) * (d.2 : ℝ) := by
    simpa [intPoint] using congrArg Complex.im hst
  let ux : ℤ := b.1 - a.1
  let uy : ℤ := b.2 - a.2
  let vx : ℤ := d.1 - c.1
  let vy : ℤ := d.2 - c.2
  let wx : ℤ := c.1 - a.1
  let wy : ℤ := c.2 - a.2
  have hx : (s : ℝ) * (ux : ℝ) - (t : ℝ) * (vx : ℝ) = (wx : ℝ) := by
    dsimp [ux, vx, wx]; push_cast; linarith
  have hy : (s : ℝ) * (uy : ℝ) - (t : ℝ) * (vy : ℝ) = (wy : ℝ) := by
    dsimp [uy, vy, wy]; push_cast; linarith
  let det : ℤ := ux * vy - uy * vx
  let n1 : ℤ := wx * vy - wy * vx
  let n2 : ℤ := wx * uy - wy * ux
  have hdet1 : (det : ℝ) * (s : ℝ) = (n1 : ℝ) := by
    dsimp [det, n1]; push_cast; linear_combination (vy : ℝ) * hx - (vx : ℝ) * hy
  have hdet2 : (det : ℝ) * (t : ℝ) = (n2 : ℝ) := by
    dsimp [det, n2]; push_cast; linear_combination (uy : ℝ) * hx - (ux : ℝ) * hy
  have hdu_pos : 0 < ux * ux + uy * uy := by
    by_contra hle
    have h0 : ux * ux + uy * uy ≤ 0 := by omega
    have hux : ux = 0 := by nlinarith
    have huy : uy = 0 := by nlinarith
    apply hab
    ext <;> dsimp [ux, uy] at hux huy <;> omega
  dsimp [segDisjInt] at hdisj
  by_cases hdet : det ≠ 0
  · simp only [det, ux, uy, vx, vy] at hdet
    rw [ite_eq_left_iff.mpr (fun h ↦ (h hdet).elim), decide_eq_true_eq] at hdisj
    have hdetR : (det : ℝ) ≠ 0 := by exact_mod_cast hdet
    have hdet2_pos : (0 : ℝ) < (det : ℝ) * (det : ℝ) := mul_self_pos.mpr hdetR
    have h1 : 0 < det * n1 := by
      have : (0 : ℝ) < ((det * n1 : ℤ) : ℝ) := by push_cast; rw [← hdet1]; nlinarith
      exact_mod_cast this
    have h2 : det * n1 < det * det := by
      have : ((det * n1 : ℤ) : ℝ) < ((det * det : ℤ) : ℝ) := by push_cast; rw [← hdet1]; nlinarith
      exact_mod_cast this
    have h3 : 0 < det * n2 := by
      have : (0 : ℝ) < ((det * n2 : ℤ) : ℝ) := by push_cast; rw [← hdet2]; nlinarith
      exact_mod_cast this
    have h4 : det * n2 < det * det := by
      have : ((det * n2 : ℤ) : ℝ) < ((det * det : ℤ) : ℝ) := by push_cast; rw [← hdet2]; nlinarith
      exact_mod_cast this
    exact hdisj ⟨h1, h2, h3, h4⟩
  · have hdet0 : det = 0 := not_not.mp hdet
    have hdet0' : ux * vy - uy * vx = 0 := hdet0
    rw [ite_eq_right_iff.mpr (fun h ↦ (h hdet0').elim), decide_eq_true_eq] at hdisj
    have hn2R : (n2 : ℝ) = 0 := by
      have : (det : ℝ) = 0 := by exact_mod_cast hdet0
      rw [← hdet2, this, zero_mul]
    have hn2 : n2 = 0 := by exact_mod_cast hn2R
    have hdotR : (s : ℝ) * ((ux * ux + uy * uy : ℤ) : ℝ) =
        (1 - (t : ℝ)) * ((ux * wx + uy * wy : ℤ) : ℝ) +
          (t : ℝ) * ((ux * (d.1 - a.1) + uy * (d.2 - a.2) : ℤ) : ℝ) := by
      have hx' : (s : ℝ) * (ux : ℝ) =
          (1 - (t : ℝ)) * (wx : ℝ) + (t : ℝ) * ((d.1 : ℝ) - (a.1 : ℝ)) := by
        dsimp [ux, wx]; push_cast; linarith
      have hy' : (s : ℝ) * (uy : ℝ) =
          (1 - (t : ℝ)) * (wy : ℝ) + (t : ℝ) * ((d.2 : ℝ) - (a.2 : ℝ)) := by
        dsimp [uy, wy]; push_cast; linarith
      push_cast; linear_combination (ux : ℝ) * hx' + (uy : ℝ) * hy'
    have hduR : (0 : ℝ) < ((ux * ux + uy * uy : ℤ) : ℝ) := by exact_mod_cast hdu_pos
    rcases hdisj with h | ⟨hp1, hp2⟩ | ⟨hp1, hp2⟩
    · exact h hn2
    · have hp1R : ((ux * wx + uy * wy : ℤ) : ℝ) ≤ 0 := by exact_mod_cast hp1
      have hp2R : ((ux * (d.1 - a.1) + uy * (d.2 - a.2) : ℤ) : ℝ) ≤ 0 := by
        exact_mod_cast hp2
      nlinarith
    · have hp1R : ((ux * ux + uy * uy : ℤ) : ℝ) ≤ ((ux * wx + uy * wy : ℤ) : ℝ) := by
        exact_mod_cast hp1
      have hp2R : ((ux * ux + uy * uy : ℤ) : ℝ) ≤
          ((ux * (d.1 - a.1) + uy * (d.2 - a.2) : ℤ) : ℝ) := by
        exact_mod_cast hp2
      nlinarith

private lemma segment_symm_mem_Ioo {x y z : ℂ}
    (hz : z ∈ _root_.Path.segment x y '' Set.Ioo (0 : unitInterval) 1) :
    z ∈ _root_.Path.segment y x '' Set.Ioo (0 : unitInterval) 1 := by
  rcases hz with ⟨t, ht, rfl⟩
  have ht0 : (0 : ℝ) < (t : ℝ) := ht.1
  have ht1 : (t : ℝ) < 1 := ht.2
  let s : unitInterval := ⟨1 - (t : ℝ), ⟨by linarith, by linarith⟩⟩
  refine ⟨s, ⟨Subtype.coe_lt_coe.mp (by dsimp [s]; linarith),
    Subtype.coe_lt_coe.mp (by dsimp [s]; linarith)⟩, ?_⟩
  rw [_root_.Path.segment_apply, _root_.Path.segment_apply,
    AffineMap.lineMap_apply_module, AffineMap.lineMap_apply_module]
  simp only [s]
  module

private lemma isPlanarDrawing_of_intCoords {n : ℕ} (G : SimpleGraph (Fin n))
    (p : Fin n → ℤ × ℤ)
    (hinj : ∀ u v : Fin n, u ≠ v → p u ≠ p v)
    (havoid : ∀ u v w : Fin n, G.Adj u v → u.1 < v.1 →
      vertAvoidInt (p u) (p v) (p w) = true)
    (hdisj : ∀ u₁ v₁ u₂ v₂ : Fin n,
      u₁.1 < v₁.1 → u₂.1 < v₂.1 → G.Adj u₁ v₁ → G.Adj u₂ v₂ →
        (u₁ ≠ u₂ ∨ v₁ ≠ v₂) → segDisjInt (p u₁) (p v₁) (p u₂) (p v₂) = true) :
    G.IsPlanarDrawing (fun v ↦ intPoint (p v))
      (fun u v _ ↦ _root_.Path.segment (intPoint (p u)) (intPoint (p v))) := by
  have hp_inj : Function.Injective p := fun u v h ↦ by
    by_contra hne
    exact hinj u v hne h
  have hν_inj : Function.Injective (fun v ↦ intPoint (p v)) := injective_intPoint p hp_inj
  refine isPlanarDrawing_iff.mpr ⟨hν_inj,
    fun u v h ↦ _root_.Path.segment_injective_of_ne (hν_inj.ne h.ne), ?_, ?_, ?_⟩
  · intro u v _; rw [← _root_.Path.segment_symm, _root_.Path.symm_range]
  · intro u v huv w hz
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne huv.ne) with huv_lt | hvu_lt
    · rcases hz with ⟨t, ht, htw⟩
      exact vertAvoidInt_sound (hinj u v huv.ne) (havoid u v w huv huv_lt) ht.1 ht.2 htw
    · rcases segment_symm_mem_Ioo hz with ⟨t, ht, htw⟩
      exact vertAvoidInt_sound (hinj v u huv.ne.symm)
        (havoid v u w huv.symm hvu_lt) ht.1 ht.2 htw
  · intro u₁ v₁ u₂ v₂ h₁ h₂ hne
    refine Set.disjoint_left.mpr fun z hz₁ hz₂ ↦ ?_
    have norm_edge : ∀ {a b : Fin n} (hab : G.Adj a b),
        z ∈ _root_.Path.segment (intPoint (p a)) (intPoint (p b)) '' Set.Ioo (0 : unitInterval) 1 →
        ∃ a' b' : Fin n, a'.1 < b'.1 ∧ G.Adj a' b' ∧ s(a, b) = s(a', b') ∧
          z ∈ _root_.Path.segment (intPoint (p a')) (intPoint (p b')) ''
            Set.Ioo (0 : unitInterval) 1 := by
      intro a b hab hz
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab.ne) with hlt | hgt
      · exact ⟨a, b, hlt, hab, rfl, hz⟩
      · exact ⟨b, a, hgt, hab.symm, Sym2.eq_swap, segment_symm_mem_Ioo hz⟩
    obtain ⟨a₁, b₁, hlt₁, hadj₁, he₁, ⟨s, hs, rfl⟩⟩ := norm_edge h₁ hz₁
    obtain ⟨a₂, b₂, hlt₂, hadj₂, he₂, ⟨t, ht, hst⟩⟩ := norm_edge h₂ hz₂
    have hpair : a₁ ≠ a₂ ∨ b₁ ≠ b₂ := by
      by_contra hnot
      push Not at hnot
      exact hne (by rw [he₁, he₂, hnot.1, hnot.2])
    exact segDisjInt_sound (hinj a₁ b₁ (Fin.ne_of_val_ne hlt₁.ne))
      (hdisj a₁ b₁ a₂ b₂ hlt₁ hlt₂ hadj₁ hadj₂ hpair) hs.1 hs.2 ht.1 ht.2 hst.symm

private lemma isTopologicallyPlanar_disjointCopies {V : Type*} (G : SimpleGraph V) (k : ℕ)
    (H : SimpleGraph (Fin k × V)) (hH : ∀ x y, H.Adj x y ↔ x.1 = y.1 ∧ G.Adj x.2 y.2)
    {ν : V → ℂ} (hD : G.IsPlanarDrawing ν (fun u v _ ↦ _root_.Path.segment (ν u) (ν v)))
    {a b S : ℝ} (hS : b - a < S) (hbounds : ∀ v : V, a ≤ (ν v).re ∧ (ν v).re ≤ b) :
    H.IsTopologicallyPlanar := by
  let ν' : Fin k × V → ℂ := fun x ↦ ((S * (x.1.1 : ℝ) : ℝ) : ℂ) + ν x.2
  have hre' : ∀ x : Fin k × V, (ν' x).re = S * (x.1.1 : ℝ) + (ν x.2).re := fun x ↦ by
    simp [ν']
  have hstrip : ∀ {i₁ i₂ : Fin k} {r₁ r₂ : ℝ},
      a ≤ r₁ → r₁ ≤ b → a ≤ r₂ → r₂ ≤ b →
      S * (i₁.1 : ℝ) + r₁ = S * (i₂.1 : ℝ) + r₂ → i₁ = i₂ := by
    intro i₁ i₂ r₁ r₂ ha₁ hb₁ ha₂ hb₂ heq
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · have hstep : (i₁.1 : ℝ) + 1 ≤ (i₂.1 : ℝ) := by exact_mod_cast hlt
      have hSpos : 0 < S := by linarith
      nlinarith
    · have hstep : (i₂.1 : ℝ) + 1 ≤ (i₁.1 : ℝ) := by exact_mod_cast hgt
      have hSpos : 0 < S := by linarith
      nlinarith
  have hν'_inj : Function.Injective ν' := by
    rintro ⟨i₁, u₁⟩ ⟨i₂, u₂⟩ h
    have hi : i₁ = i₂ := by
      have hre := congrArg Complex.re h
      rw [hre', hre'] at hre
      exact hstrip (hbounds u₁).1 (hbounds u₁).2 (hbounds u₂).1 (hbounds u₂).2 hre
    subst hi
    exact Prod.ext rfl (hD.injective_vertex (by simpa [ν'] using h))
  have hseg_shift : ∀ (i : Fin k) (u v : V) (t : unitInterval),
      _root_.Path.segment (ν' (i, u)) (ν' (i, v)) t =
        ((S * (i.1 : ℝ) : ℝ) : ℂ) + _root_.Path.segment (ν u) (ν v) t := by
    intro i u v t
    rw [_root_.Path.segment_apply, _root_.Path.segment_apply,
      AffineMap.lineMap_apply_module, AffineMap.lineMap_apply_module]
    simp only [ν', Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_mul]
    ring
  have hseg_re : ∀ {u v : V} {r : unitInterval},
      a ≤ (_root_.Path.segment (ν u) (ν v) r).re ∧
        (_root_.Path.segment (ν u) (ν v) r).re ≤ b := by
    intro u v r
    rw [_root_.Path.segment_apply, AffineMap.lineMap_apply_module]
    simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im]
    have hr0 : (0 : ℝ) ≤ (r : ℝ) := r.2.1
    have hr1 : (r : ℝ) ≤ 1 := r.2.2
    constructor <;> nlinarith [hbounds u, hbounds v]
  refine isTopologicallyPlanar_iff.mpr ⟨ν', fun u v _ ↦ _root_.Path.segment (ν' u) (ν' v),
    isPlanarDrawing_iff.mpr ⟨hν'_inj,
      fun _ _ h ↦ _root_.Path.segment_injective_of_ne (hν'_inj.ne h.ne), ?_, ?_, ?_⟩⟩
  · intro u v _; rw [← _root_.Path.segment_symm, _root_.Path.symm_range]
  · rintro ⟨i, u⟩ ⟨i', v⟩ huv ⟨j, w⟩ ⟨t, ht, htw⟩
    obtain ⟨hii', huvG⟩ := (hH _ _).mp huv
    dsimp only at hii' huvG
    subst hii'
    rw [hseg_shift i u v t] at htw
    have hj : i = j := by
      have hre := congrArg Complex.re htw
      simp only [Complex.add_re, Complex.ofReal_re, ν'] at hre
      exact hstrip (hseg_re (u := u) (v := v) (r := t)).1
        (hseg_re (u := u) (v := v) (r := t)).2 (hbounds w).1 (hbounds w).2 hre
    subst hj
    exact hD.vertex_notMem_image_Ioo huvG w ⟨t, ht, by simpa [ν'] using htw⟩
  · rintro ⟨i₁, u₁⟩ ⟨i₁', v₁⟩ ⟨i₂, u₂⟩ ⟨i₂', v₂⟩ huv₁ huv₂ hne
    obtain ⟨hii₁, huv₁G⟩ := (hH _ _).mp huv₁
    obtain ⟨hii₂, huv₂G⟩ := (hH _ _).mp huv₂
    dsimp only at hii₁ hii₂ huv₁G huv₂G
    subst hii₁ hii₂
    refine Set.disjoint_left.mpr ?_
    rintro z ⟨s, hs, hzs⟩ ⟨t, ht, hzt⟩
    rw [hseg_shift i₁ u₁ v₁ s] at hzs
    rw [hseg_shift i₂ u₂ v₂ t] at hzt
    have hi : i₁ = i₂ := by
      have hre := congrArg Complex.re (hzs.trans hzt.symm)
      simp only [Complex.add_re, Complex.ofReal_re] at hre
      exact hstrip (hseg_re (u := u₁) (v := v₁) (r := s)).1
        (hseg_re (u := u₁) (v := v₁) (r := s)).2
        (hseg_re (u := u₂) (v := v₂) (r := t)).1
        (hseg_re (u := u₂) (v := v₂) (r := t)).2 hre
    subst hi
    have hne' : s(u₁, v₁) ≠ s(u₂, v₂) := fun h ↦ hne (by
      rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact Sym2.eq_swap)
    exact Set.disjoint_left.mp (hD.disjoint_image_Ioo huv₁G huv₂G hne')
      ⟨s, hs, rfl⟩ ⟨t, ht, (by simpa using hzt.trans hzs.symm :
        _root_.Path.segment (ν u₂) (ν v₂) t = _root_.Path.segment (ν u₁) (ν v₁) s)⟩

private lemma card_edgeFinset_disjointCopies {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ)
    (H : SimpleGraph (Fin k × V)) [DecidableRel H.Adj]
    (hH : ∀ x y, H.Adj x y ↔ x.1 = y.1 ∧ G.Adj x.2 y.2) :
    H.edgeFinset.card = G.edgeFinset.card * k := by
  classical
  have hdeg : ∀ (i : Fin k) (u : V), H.degree (i, u) = G.degree u := by
    intro i u
    rw [← H.card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree]
    have hset : H.neighborFinset (i, u) = (G.neighborFinset u).image (fun w ↦ (i, w)) := by
      ext ⟨j, w⟩
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_image, Prod.mk.injEq, hH]
      constructor
      · rintro ⟨hij, huw⟩
        exact ⟨w, huw, hij, rfl⟩
      · rintro ⟨w', huw', rfl, rfl⟩
        exact ⟨rfl, huw'⟩
    rw [hset, Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2)]
  have hsum := H.sum_degrees_eq_twice_card_edges
  have hsumG := G.sum_degrees_eq_twice_card_edges
  rw [Fintype.sum_prod_type] at hsum
  have hinner : ∀ i : Fin k, (∑ u : V, H.degree (i, u)) = 2 * G.edgeFinset.card := fun i ↦ by
    rw [Finset.sum_congr rfl fun u _ ↦ hdeg i u, hsumG]
  simp only [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum
  have h2 : 2 * H.edgeFinset.card = 2 * (G.edgeFinset.card * k) := by rw [← hsum]; ring
  omega

end PlanarCoordinateHelpers

section T7AndConjecture1

/-- Explicit 7-vertex, 15-edge maximal planar triangulation `T_7` supporting Conjecture 1:
vertices `0, 1` form an edge joined to all of `2..6`, and `2–3–4–5–6` forms a path. -/
def t7Graph : SimpleGraph (Fin 7) where
  Adj u v := u ≠ v ∧ (u.1 ≤ 1 ∨ v.1 ≤ 1 ∨ u.1 + 1 = v.1 ∨ v.1 + 1 = u.1)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by omega⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Decidable adjacency for `t7Graph`. -/
instance instDecidableRelT7GraphAdj : DecidableRel t7Graph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u ≠ v ∧ (u.1 ≤ 1 ∨ v.1 ≤ 1 ∨ u.1 + 1 = v.1 ∨
    v.1 + 1 = u.1)))

/-- Adjacency characterization of `t7Graph`. -/
@[simp, grind =]
theorem t7Graph_adj (u v : Fin 7) :
    t7Graph.Adj u v ↔ u ≠ v ∧ (u.1 ≤ 1 ∨ v.1 ≤ 1 ∨ u.1 + 1 = v.1 ∨ v.1 + 1 = u.1) :=
  Iff.rfl

private def t7IntCoords : Fin 7 → ℤ × ℤ
  | 0 => (-4, 0)
  | 1 => (4, 0)
  | 2 => (0, 1)
  | 3 => (0, 2)
  | 4 => (0, 3)
  | 5 => (0, 4)
  | 6 => (0, 5)

private lemma isPlanarDrawing_t7Graph :
    t7Graph.IsPlanarDrawing (fun v ↦ intPoint (t7IntCoords v))
      (fun u v _ ↦ _root_.Path.segment (intPoint (t7IntCoords u))
        (intPoint (t7IntCoords v))) :=
  isPlanarDrawing_of_intCoords t7Graph t7IntCoords (by decide) (by decide) (by decide)

/-- `t7Graph` is topologically planar. -/
theorem isTopologicallyPlanar_t7Graph : t7Graph.IsTopologicallyPlanar :=
  isPlanarDrawing_t7Graph.isTopologicallyPlanar

/-- `t7Graph` has `15` edges. -/
theorem card_edgeFinset_t7Graph : t7Graph.edgeFinset.card = 15 := by decide

/-- Disjoint union of `k` copies of the 7-vertex triangulation `t7Graph` on `Fin k × Fin 7`. -/
def disjointT7Graph (k : ℕ) : SimpleGraph (Fin k × Fin 7) where
  Adj x y := x.1 = y.1 ∧ t7Graph.Adj x.2 y.2
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ t7Graph.loopless.irrefl _ h.2⟩

/-- Decidable adjacency for `disjointT7Graph k`. -/
instance instDecidableRelDisjointT7GraphAdj (k : ℕ) :
    DecidableRel (disjointT7Graph k).Adj :=
  fun x y ↦ inferInstanceAs (Decidable (x.1 = y.1 ∧ t7Graph.Adj x.2 y.2))

/-- Adjacency characterization of `disjointT7Graph k`. -/
@[simp, grind =]
theorem disjointT7Graph_adj (k : ℕ) (x y : Fin k × Fin 7) :
    (disjointT7Graph k).Adj x y ↔ x.1 = y.1 ∧ t7Graph.Adj x.2 y.2 := Iff.rfl

/-- `disjointT7Graph k` is topologically planar for every `k`. -/
theorem isTopologicallyPlanar_disjointT7Graph (k : ℕ) :
    (disjointT7Graph k).IsTopologicallyPlanar := by
  refine isTopologicallyPlanar_disjointCopies t7Graph k (disjointT7Graph k)
    (fun _ _ ↦ Iff.rfl) isPlanarDrawing_t7Graph (a := -4) (b := 4) (S := 10)
    (by norm_num) fun v ↦ ?_
  rw [(intPoint_re_im (t7IntCoords v)).1]
  fin_cases v <;> norm_num [t7IntCoords]

/-- `disjointT7Graph k` is `(doubleStar 2 4)`-free for every `k` (each component has only
`7` vertices while `doubleStar 2 4` has `8`). -/
theorem free_doubleStar_two_four_disjointT7Graph (k : ℕ) :
    (doubleStar 2 4).Free (disjointT7Graph k) := by
  intro hcopy
  obtain ⟨⟨i, u⟩, ⟨j, v⟩, huv, _, _, hunion⟩ :=
    doubleStar_isContained_iff_exists_adj_degree_card_union.mp hcopy
  rw [disjointT7Graph_adj] at huv
  rcases huv with ⟨hij, _⟩
  dsimp only at hij
  subst hij
  have hsub : (disjointT7Graph k).neighborFinset (i, u) ∪
      (disjointT7Graph k).neighborFinset (i, v) ⊆ Finset.univ.image (fun w : Fin 7 ↦ (i, w)) := by
    intro ⟨a, w⟩ hw
    rcases Finset.mem_union.mp hw with h | h
    · obtain ⟨hia, _⟩ := (disjointT7Graph_adj k (i, u) (a, w)).mp
        ((SimpleGraph.mem_neighborFinset _ _ _).mp h)
      exact Finset.mem_image.mpr ⟨w, Finset.mem_univ w, Prod.ext hia rfl⟩
    · obtain ⟨hia, _⟩ := (disjointT7Graph_adj k (i, v) (a, w)).mp
        ((SimpleGraph.mem_neighborFinset _ _ _).mp h)
      exact Finset.mem_image.mpr ⟨w, Finset.mem_univ w, Prod.ext hia rfl⟩
  have hle := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2), Finset.card_fin] at hle
  omega

/-- `disjointT7Graph k` has `15 * k` edges. -/
theorem card_edgeFinset_disjointT7Graph (k : ℕ) :
    (disjointT7Graph k).edgeFinset.card = 15 * k := by
  rw [card_edgeFinset_disjointCopies t7Graph k (disjointT7Graph k) (fun _ _ ↦ Iff.rfl),
    card_edgeFinset_t7Graph]

/-- Lower bound supporting Conjecture 1 (`arXiv:2110.10515`, Section 8): for every `n` divisible
by `7`, `15 / 7 * n ≤ planarExtremalNumber n (doubleStar 2 4)`. -/
theorem conjecture1_lower_bound {n : ℕ} (h7 : 7 ∣ n) :
    15 / 7 * (n : ℝ) ≤ (planarExtremalNumber n (doubleStar 2 4) : ℝ) := by
  rcases h7 with ⟨k, rfl⟩
  have hcard : Fintype.card (Fin k × Fin 7) = 7 * k := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm]
  refine real_le_planarExtremalNumber_of_exists hcard
    (isTopologicallyPlanar_disjointT7Graph k) (free_doubleStar_two_four_disjointT7Graph k) ?_
  rw [card_edgeFinset_disjointT7Graph]
  push_cast
  linarith

end T7AndConjecture1

section IcosahedronAndConjecture3

private def icoIntCoords : Fin 12 → ℤ × ℤ
  | 0 => (-18, -10)
  | 1 => (-9, 5)
  | 2 => (9, 5)
  | 3 => (18, -10)
  | 4 => (0, -20)
  | 5 => (-50, -30)
  | 6 => (-18, 10)
  | 7 => (0, 20)
  | 8 => (18, 10)
  | 9 => (50, -30)
  | 10 => (0, -10)
  | 11 => (0, 50)

private lemma isPlanarDrawing_icosahedronGraph :
    icosahedronGraph.IsPlanarDrawing (fun v ↦ intPoint (icoIntCoords v))
      (fun u v _ ↦ _root_.Path.segment (intPoint (icoIntCoords u))
        (intPoint (icoIntCoords v))) :=
  isPlanarDrawing_of_intCoords icosahedronGraph icoIntCoords
    (by decide) (by decide) (by decide)

/-- The 12-vertex icosahedron graph `SimpleGraph.icosahedronGraph` is topologically planar. -/
theorem isTopologicallyPlanar_icosahedronGraph : icosahedronGraph.IsTopologicallyPlanar :=
  isPlanarDrawing_icosahedronGraph.isTopologicallyPlanar

private lemma card_union_neighborFinset_icosahedronGraph_le_eight :
    ∀ u v : Fin 12, icosahedronGraph.Adj u v →
      (icosahedronGraph.neighborFinset u ∪ icosahedronGraph.neighborFinset v).card ≤ 8 := by
  decide

/-- The icosahedron graph `SimpleGraph.icosahedronGraph` is `(doubleStar 3 4)`-free (every edge
joins two degree-5 vertices lying in two triangles, so `|N(u) ∪ N(v)| = 8 < 9`). -/
theorem free_doubleStar_three_four_icosahedronGraph :
    (doubleStar 3 4).Free icosahedronGraph := by
  intro hcopy
  obtain ⟨u, v, huv, _, _, hunion⟩ :=
    doubleStar_isContained_iff_exists_adj_degree_card_union.mp hcopy
  have hle := card_union_neighborFinset_icosahedronGraph_le_eight u v huv
  omega

/-- The icosahedron graph `SimpleGraph.icosahedronGraph` has `30` edges. -/
theorem card_edgeFinset_icosahedronGraph : icosahedronGraph.edgeFinset.card = 30 := by
  have hsum := icosahedronGraph.sum_degrees_eq_twice_card_edges
  have hreg : ∀ v : Fin 12, icosahedronGraph.degree v = 5 :=
    isRegularOfDegree_icosahedronGraph
  simp only [hreg, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum
  omega

/-- Disjoint union of `k` copies of `SimpleGraph.icosahedronGraph` on `Fin k × Fin 12`. -/
def disjointIcosahedronGraph (k : ℕ) : SimpleGraph (Fin k × Fin 12) where
  Adj x y := x.1 = y.1 ∧ icosahedronGraph.Adj x.2 y.2
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ icosahedronGraph.loopless.irrefl _ h.2⟩

/-- Decidable adjacency for `disjointIcosahedronGraph k`. -/
instance instDecidableRelDisjointIcosahedronGraphAdj (k : ℕ) :
    DecidableRel (disjointIcosahedronGraph k).Adj :=
  fun x y ↦ inferInstanceAs (Decidable (x.1 = y.1 ∧ icosahedronGraph.Adj x.2 y.2))

/-- Adjacency characterization of `disjointIcosahedronGraph k`. -/
@[simp, grind =]
theorem disjointIcosahedronGraph_adj (k : ℕ) (x y : Fin k × Fin 12) :
    (disjointIcosahedronGraph k).Adj x y ↔ x.1 = y.1 ∧ icosahedronGraph.Adj x.2 y.2 :=
  Iff.rfl

/-- `disjointIcosahedronGraph k` is topologically planar for every `k`. -/
theorem isTopologicallyPlanar_disjointIcosahedronGraph (k : ℕ) :
    (disjointIcosahedronGraph k).IsTopologicallyPlanar := by
  refine isTopologicallyPlanar_disjointCopies icosahedronGraph k (disjointIcosahedronGraph k)
    (fun _ _ ↦ Iff.rfl) isPlanarDrawing_icosahedronGraph (a := -50) (b := 50) (S := 200)
    (by norm_num) fun v ↦ ?_
  rw [(intPoint_re_im (icoIntCoords v)).1]
  fin_cases v <;> norm_num [icoIntCoords]

/-- `disjointIcosahedronGraph k` is `(doubleStar 3 4)`-free for every `k`. -/
theorem free_doubleStar_three_four_disjointIcosahedronGraph (k : ℕ) :
    (doubleStar 3 4).Free (disjointIcosahedronGraph k) := by
  intro hcopy
  obtain ⟨⟨i, u⟩, ⟨j, v⟩, huv, _, _, hunion⟩ :=
    doubleStar_isContained_iff_exists_adj_degree_card_union.mp hcopy
  rw [disjointIcosahedronGraph_adj] at huv
  rcases huv with ⟨hij, huvI⟩
  dsimp only at hij
  subst hij
  have hsub : (disjointIcosahedronGraph k).neighborFinset (i, u) ∪
      (disjointIcosahedronGraph k).neighborFinset (i, v) ⊆
        (icosahedronGraph.neighborFinset u ∪ icosahedronGraph.neighborFinset v).image
          (fun w : Fin 12 ↦ (i, w)) := by
    rintro ⟨a, w⟩ hw
    rcases Finset.mem_union.mp hw with h | h
    · obtain ⟨hia, huw⟩ := (disjointIcosahedronGraph_adj k (i, u) (a, w)).mp
        ((SimpleGraph.mem_neighborFinset _ _ _).mp h)
      exact Finset.mem_image.mpr ⟨w, Finset.mem_union_left _
        ((icosahedronGraph.mem_neighborFinset u w).mpr huw), Prod.ext hia rfl⟩
    · obtain ⟨hia, hvw⟩ := (disjointIcosahedronGraph_adj k (i, v) (a, w)).mp
        ((SimpleGraph.mem_neighborFinset _ _ _).mp h)
      exact Finset.mem_image.mpr ⟨w, Finset.mem_union_right _
        ((icosahedronGraph.mem_neighborFinset v w).mpr hvw), Prod.ext hia rfl⟩
  have hle1 := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2)] at hle1
  have hle2 := card_union_neighborFinset_icosahedronGraph_le_eight u v huvI
  omega

/-- `disjointIcosahedronGraph k` has `30 * k` edges. -/
theorem card_edgeFinset_disjointIcosahedronGraph (k : ℕ) :
    (disjointIcosahedronGraph k).edgeFinset.card = 30 * k := by
  rw [card_edgeFinset_disjointCopies icosahedronGraph k (disjointIcosahedronGraph k)
    (fun _ _ ↦ Iff.rfl), card_edgeFinset_icosahedronGraph]

/-- Lower bound supporting Conjecture 3 (`arXiv:2110.10515`, Section 8): for every `n` divisible
by `12`, `5 / 2 * n ≤ planarExtremalNumber n (doubleStar 3 4)`. -/
theorem conjecture3_lower_bound {n : ℕ} (h12 : 12 ∣ n) :
    5 / 2 * (n : ℝ) ≤ (planarExtremalNumber n (doubleStar 3 4) : ℝ) := by
  rcases h12 with ⟨k, rfl⟩
  have hcard : Fintype.card (Fin k × Fin 12) = 12 * k := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm]
  refine real_le_planarExtremalNumber_of_exists hcard
    (isTopologicallyPlanar_disjointIcosahedronGraph k)
    (free_doubleStar_three_four_disjointIcosahedronGraph k) ?_
  rw [card_edgeFinset_disjointIcosahedronGraph]
  push_cast
  linarith

end IcosahedronAndConjecture3

section GnConstructionAndClaimCm1

/-- Section 8 base graph `Q_n` (`n = 3 * m`) on `Fin m × Fin 3`: `m` concentric 3-cycles
`(i, 0)–(i, 1)–(i, 2)–(i, 0)` together with paths along each of the three rays `0, 1, 2`. -/
def qnGraph (m : ℕ) : SimpleGraph (Fin m × Fin 3) where
  Adj u v :=
    (u.1 = v.1 ∧ u.2 ≠ v.2) ∨ (u.2 = v.2 ∧ (u.1.1 + 1 = v.1.1 ∨ v.1.1 + 1 = u.1.1))
  symm := ⟨fun _ _ h ↦ by
    rcases h with ⟨h1, h2⟩ | ⟨h2, h1⟩
    · exact Or.inl ⟨h1.symm, h2.symm⟩
    · exact Or.inr ⟨h2.symm, h1.symm⟩⟩
  loopless := ⟨fun _ h ↦ by
    rcases h with ⟨_, hne⟩ | ⟨_, h1 | h1⟩
    · exact hne rfl
    · omega
    · omega⟩

/-- Decidable adjacency for `qnGraph m`. -/
instance instDecidableRelQnGraphAdj (m : ℕ) : DecidableRel (qnGraph m).Adj :=
  fun u v ↦ inferInstanceAs (Decidable
    ((u.1 = v.1 ∧ u.2 ≠ v.2) ∨ (u.2 = v.2 ∧ (u.1.1 + 1 = v.1.1 ∨ v.1.1 + 1 = u.1.1))))

/-- Adjacency characterization of `qnGraph m`. -/
@[simp, grind =]
theorem qnGraph_adj (m : ℕ) (u v : Fin m × Fin 3) :
    (qnGraph m).Adj u v ↔
      (u.1 = v.1 ∧ u.2 ≠ v.2) ∨ (u.2 = v.2 ∧ (u.1.1 + 1 = v.1.1 ∨ v.1.1 + 1 = u.1.1)) :=
  Iff.rfl

/-- Diagonal edge family `R` added to `Q_n` in Section 8: on each complete 3-layer block
`{3k, 3k+1, 3k+2}` with `3k + 2 < m`, connects `(3k+2, t)` to `(3k+1, t+1)` and `(3k+1, t)` to
`(3k, t+1)` for `t : Fin 3`. -/
def gnRAdj (m : ℕ) (u v : Fin m × Fin 3) : Prop :=
  (u.1.1 / 3) * 3 + 2 < m ∧ u.1.1 / 3 = v.1.1 / 3 ∧
    ((u.1.1 = v.1.1 + 1 ∧ v.2 = u.2 + 1) ∨ (v.1.1 = u.1.1 + 1 ∧ u.2 = v.2 + 1))

/-- Definitional expansion of `gnRAdj`. -/
theorem gnRAdj_def (m : ℕ) (u v : Fin m × Fin 3) :
    gnRAdj m u v =
      ((u.1.1 / 3) * 3 + 2 < m ∧ u.1.1 / 3 = v.1.1 / 3 ∧
        ((u.1.1 = v.1.1 + 1 ∧ v.2 = u.2 + 1) ∨ (v.1.1 = u.1.1 + 1 ∧ u.2 = v.2 + 1))) :=
  rfl

/-- Decidable instance for `gnRAdj m`. -/
instance instDecidableGnRAdj (m : ℕ) (u v : Fin m × Fin 3) :
    Decidable (gnRAdj m u v) :=
  inferInstanceAs (Decidable
    ((u.1.1 / 3) * 3 + 2 < m ∧ u.1.1 / 3 = v.1.1 / 3 ∧
      ((u.1.1 = v.1.1 + 1 ∧ v.2 = u.2 + 1) ∨ (v.1.1 = u.1.1 + 1 ∧ u.2 = v.2 + 1))))

/-- Section 8 graph `G_n` (`n = 3 * m`) on `Fin m × Fin 3` obtained from `qnGraph m` by adding
the diagonal blocks `gnRAdj m`. -/
def gnGraph (m : ℕ) : SimpleGraph (Fin m × Fin 3) where
  Adj u v := (qnGraph m).Adj u v ∨ gnRAdj m u v
  symm := ⟨fun _ _ h ↦ h.elim (fun hq ↦ Or.inl hq.symm)
    (fun ⟨hm, hdiv, hor⟩ ↦ Or.inr ⟨by rwa [← hdiv], hdiv.symm, hor.symm⟩)⟩
  loopless := ⟨fun _ h ↦ h.elim (fun hq ↦ (qnGraph m).loopless.irrefl _ hq)
    (fun hr ↦ by rcases hr with ⟨_, _, ⟨h1, _⟩ | ⟨h1, _⟩⟩ <;> omega)⟩

/-- Decidable adjacency for `gnGraph m`. -/
instance instDecidableRelGnGraphAdj (m : ℕ) : DecidableRel (gnGraph m).Adj :=
  fun u v ↦ inferInstanceAs (Decidable ((qnGraph m).Adj u v ∨ gnRAdj m u v))

/-- Adjacency characterization of `gnGraph m`. -/
@[simp, grind =]
theorem gnGraph_adj (m : ℕ) (u v : Fin m × Fin 3) :
    (gnGraph m).Adj u v ↔ (qnGraph m).Adj u v ∨ gnRAdj m u v := Iff.rfl

/-- `qnGraph m` is a spanning subgraph of `gnGraph m`. -/
theorem qnGraph_le_gnGraph (m : ℕ) : qnGraph m ≤ gnGraph m :=
  fun _ _ h ↦ Or.inl h

private lemma gnAdj_layer {m : ℕ} (i : Fin m) {t s : Fin 3} (hts : t ≠ s) :
    (gnGraph m).Adj (i, t) (i, s) :=
  (gnGraph_adj m _ _).mpr (Or.inl ((qnGraph_adj m _ _).mpr (Or.inl ⟨rfl, hts⟩)))

private lemma gnAdj_succ {m : ℕ} {i j : Fin m} (hij : i.1 + 1 = j.1) (t : Fin 3) :
    (gnGraph m).Adj (i, t) (j, t) :=
  (gnGraph_adj m _ _).mpr (Or.inl ((qnGraph_adj m _ _).mpr (Or.inr ⟨rfl, Or.inl hij⟩)))

private lemma gnAdj_R {m : ℕ} {i j : Fin m} (hm : (i.1 / 3) * 3 + 2 < m)
    (hdiv : i.1 / 3 = j.1 / 3) (h1 : i.1 = j.1 + 1) (t : Fin 3) :
    (gnGraph m).Adj (i, t) (j, t + 1) :=
  (gnGraph_adj m _ _).mpr (Or.inr ⟨hm, hdiv, Or.inl ⟨h1, rfl⟩⟩)

private noncomputable def gnVertex {m : ℕ} : Fin m × Fin 3 → ℂ
  | (i, 0) => (((i.1 : ℝ) + 1 : ℝ) : ℂ) * Complex.I
  | (i, 1) => -(((i.1 : ℝ) + 1 : ℝ) : ℂ) - (((i.1 : ℝ) + 1 : ℝ) : ℂ) * Complex.I
  | (i, 2) => (((i.1 : ℝ) + 1 : ℝ) : ℂ) - (((i.1 : ℝ) + 1 : ℝ) : ℂ) * Complex.I

private lemma gnVertex_re_im_cases {m : ℕ} (x : Fin m × Fin 3) :
    (x.2 = 0 ∧ (gnVertex x).re = 0 ∧ (gnVertex x).im = (x.1.1 : ℝ) + 1) ∨
    (x.2 = 1 ∧ (gnVertex x).re = -((x.1.1 : ℝ) + 1) ∧
      (gnVertex x).im = -((x.1.1 : ℝ) + 1)) ∨
    (x.2 = 2 ∧ (gnVertex x).re = (x.1.1 : ℝ) + 1 ∧
      (gnVertex x).im = -((x.1.1 : ℝ) + 1)) := by
  rcases x with ⟨i, t⟩
  fin_cases t <;> simp [gnVertex]

private lemma gnVertex_re_im_0 {m : ℕ} (i : Fin m) :
    (gnVertex (i, 0)).re = 0 ∧ (gnVertex (i, 0)).im = (i.1 : ℝ) + 1 := by
  simp [gnVertex]

private lemma gnVertex_re_im_1 {m : ℕ} (i : Fin m) :
    (gnVertex (i, 1)).re = -((i.1 : ℝ) + 1) ∧ (gnVertex (i, 1)).im = -((i.1 : ℝ) + 1) := by
  simp [gnVertex]

private lemma gnVertex_re_im_2 {m : ℕ} (i : Fin m) :
    (gnVertex (i, 2)).re = (i.1 : ℝ) + 1 ∧ (gnVertex (i, 2)).im = -((i.1 : ℝ) + 1) := by
  simp [gnVertex]

private lemma injective_gnVertex (m : ℕ) : Function.Injective (gnVertex (m := m)) := by
  rintro ⟨i, t⟩ ⟨j, s⟩ h
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  rcases gnVertex_re_im_cases (m := m) (i, t) with
    ⟨ht, hre1, him1⟩ | ⟨ht, hre1, him1⟩ | ⟨ht, hre1, him1⟩ <;>
  rcases gnVertex_re_im_cases (m := m) (j, s) with
    ⟨hs, hre2, him2⟩ | ⟨hs, hre2, him2⟩ | ⟨hs, hre2, him2⟩ <;>
  first
    | (exfalso; linarith)
    | exact Prod.ext
        (Fin.ext (by exact_mod_cast (by linarith : (i.1 : ℝ) = (j.1 : ℝ))))
        (ht.trans hs.symm)

private inductive GnEdgeKind (m : ℕ) (u v : Fin m × Fin 3) : Prop
  | rayA (a b : Fin m) (hab : b.1 = a.1 + 1) (heq : s(u, v) = s((a, 0), (b, 0)))
  | rayB (a b : Fin m) (hab : b.1 = a.1 + 1) (heq : s(u, v) = s((a, 1), (b, 1)))
  | rayC (a b : Fin m) (hab : b.1 = a.1 + 1) (heq : s(u, v) = s((a, 2), (b, 2)))
  | wedgeAB (i k : Fin m) (hik : i.1 = k.1 ∨ i.1 = k.1 + 1)
      (heq : s(u, v) = s((i, 0), (k, 1)))
  | wedgeBC (i k : Fin m) (hik : i.1 = k.1 ∨ i.1 = k.1 + 1)
      (heq : s(u, v) = s((i, 1), (k, 2)))
  | wedgeCA (i k : Fin m) (hik : i.1 = k.1 ∨ i.1 = k.1 + 1)
      (heq : s(u, v) = s((i, 2), (k, 0)))

private lemma gnEdgeKind_of_adj {m : ℕ} {u v : Fin m × Fin 3}
    (huv : (gnGraph m).Adj u v) : GnEdgeKind m u v := by
  rcases u with ⟨i, t⟩; rcases v with ⟨j, s⟩
  rw [gnGraph_adj, qnGraph_adj, gnRAdj_def] at huv
  rcases huv with (⟨hij, hts⟩ | ⟨hts, hij⟩) | ⟨_, _, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
  · subst hij
    fin_cases t <;> fin_cases s
    · exact (hts rfl).elim
    · exact .wedgeAB i i (Or.inl rfl) rfl
    · exact .wedgeCA i i (Or.inl rfl) Sym2.eq_swap
    · exact .wedgeAB i i (Or.inl rfl) Sym2.eq_swap
    · exact (hts rfl).elim
    · exact .wedgeBC i i (Or.inl rfl) rfl
    · exact .wedgeCA i i (Or.inl rfl) rfl
    · exact .wedgeBC i i (Or.inl rfl) Sym2.eq_swap
    · exact (hts rfl).elim
  · subst hts
    fin_cases t <;> rcases hij with hij | hij
    · exact .rayA i j hij.symm rfl
    · exact .rayA j i hij.symm Sym2.eq_swap
    · exact .rayB i j hij.symm rfl
    · exact .rayB j i hij.symm Sym2.eq_swap
    · exact .rayC i j hij.symm rfl
    · exact .rayC j i hij.symm Sym2.eq_swap
  · fin_cases t <;> simp only [Fin.isValue] at h2 <;> rw [h2]
    · exact .wedgeAB i j (Or.inr h1) rfl
    · exact .wedgeBC i j (Or.inr h1) rfl
    · exact .wedgeCA i j (Or.inr h1) rfl
  · fin_cases s <;> simp only [Fin.isValue] at h2 <;> rw [h2]
    · exact .wedgeAB j i (Or.inr h1) Sym2.eq_swap
    · exact .wedgeBC j i (Or.inr h1) Sym2.eq_swap
    · exact .wedgeCA j i (Or.inr h1) Sym2.eq_swap

private lemma mem_segment_Ioo_re_im {m : ℕ} {u v p q : Fin m × Fin 3} {z : ℂ}
    (heq : s(u, v) = s(p, q))
    (hz : z ∈ _root_.Path.segment (gnVertex (m := m) u) (gnVertex v) ''
      Set.Ioo (0 : unitInterval) 1) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧
      z.re = (1 - r) * (gnVertex p).re + r * (gnVertex q).re ∧
      z.im = (1 - r) * (gnVertex p).im + r * (gnVertex q).im := by
  have hz' : z ∈ _root_.Path.segment (gnVertex (m := m) p) (gnVertex q) ''
      Set.Ioo (0 : unitInterval) 1 := by
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hz
    · exact segment_symm_mem_Ioo hz
  rcases hz' with ⟨t, ht, htz⟩
  have hseg : z = (1 - (t : ℝ)) • gnVertex (m := m) p + (t : ℝ) • gnVertex (m := m) q := by
    rw [← htz, _root_.Path.segment_apply, AffineMap.lineMap_apply_module]
  refine ⟨(t : ℝ), ht.1, ht.2, ?_, ?_⟩ <;> simp [hseg]

private inductive GnPointClass (m : ℕ) (u v : Fin m × Fin 3) (z : ℂ) : Prop
  | rayA (a b : Fin m) (hab : b.1 = a.1 + 1) (heq : s(u, v) = s((a, 0), (b, 0)))
      (hre : z.re = 0) (h1 : (a.1 : ℝ) + 1 < z.im) (h2 : z.im < (a.1 : ℝ) + 2)
  | rayB (a b : Fin m) (hab : b.1 = a.1 + 1) (heq : s(u, v) = s((a, 1), (b, 1)))
      (him : z.im = z.re) (h1 : -((a.1 : ℝ) + 2) < z.re) (h2 : z.re < -((a.1 : ℝ) + 1))
  | rayC (a b : Fin m) (hab : b.1 = a.1 + 1) (heq : s(u, v) = s((a, 2), (b, 2)))
      (him : z.im = -z.re) (h1 : (a.1 : ℝ) + 1 < z.re) (h2 : z.re < (a.1 : ℝ) + 2)
  | wedgeAB (i k : Fin m) (hik : i.1 = k.1 ∨ i.1 = k.1 + 1)
      (heq : s(u, v) = s((i, 0), (k, 1))) (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1)
      (hre : z.re < 0) (him : z.re < z.im)
      (hfst : z.im - z.re = (1 - r) * ((i.1 : ℝ) + 1))
      (hsnd : -z.re = r * ((k.1 : ℝ) + 1))
  | wedgeBC (i k : Fin m) (hik : i.1 = k.1 ∨ i.1 = k.1 + 1)
      (heq : s(u, v) = s((i, 1), (k, 2))) (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1)
      (h1 : z.im < z.re) (h2 : z.im < -z.re)
      (hfst : -z.im - z.re = 2 * (1 - r) * ((i.1 : ℝ) + 1))
      (hsnd : z.re - z.im = 2 * r * ((k.1 : ℝ) + 1))
  | wedgeCA (i k : Fin m) (hik : i.1 = k.1 ∨ i.1 = k.1 + 1)
      (heq : s(u, v) = s((i, 2), (k, 0))) (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1)
      (hre : 0 < z.re) (him : -z.re < z.im)
      (hfst : z.re = (1 - r) * ((i.1 : ℝ) + 1))
      (hsnd : z.re + z.im = r * ((k.1 : ℝ) + 1))

private lemma gnPointClass_of_mem {m : ℕ} {u v : Fin m × Fin 3} (huv : (gnGraph m).Adj u v)
    {z : ℂ} (hz : z ∈ _root_.Path.segment (gnVertex (m := m) u) (gnVertex v) ''
      Set.Ioo (0 : unitInterval) 1) : GnPointClass m u v z := by
  rcases gnEdgeKind_of_adj huv with
    ⟨a, b, hab, heq⟩ | ⟨a, b, hab, heq⟩ | ⟨a, b, hab, heq⟩ |
    ⟨i, k, hik, heq⟩ | ⟨i, k, hik, heq⟩ | ⟨i, k, hik, heq⟩ <;>
  obtain ⟨r, hr0, hr1, hre, him⟩ := mem_segment_Ioo_re_im heq hz
  · rw [(gnVertex_re_im_0 a).1, (gnVertex_re_im_0 b).1] at hre
    rw [(gnVertex_re_im_0 a).2, (gnVertex_re_im_0 b).2] at him
    have hba : (b.1 : ℝ) = (a.1 : ℝ) + 1 := by exact_mod_cast hab
    exact .rayA a b hab heq (by linarith) (by nlinarith) (by nlinarith)
  · rw [(gnVertex_re_im_1 a).1, (gnVertex_re_im_1 b).1] at hre
    rw [(gnVertex_re_im_1 a).2, (gnVertex_re_im_1 b).2] at him
    have hba : (b.1 : ℝ) = (a.1 : ℝ) + 1 := by exact_mod_cast hab
    exact .rayB a b hab heq (by linarith) (by nlinarith) (by nlinarith)
  · rw [(gnVertex_re_im_2 a).1, (gnVertex_re_im_2 b).1] at hre
    rw [(gnVertex_re_im_2 a).2, (gnVertex_re_im_2 b).2] at him
    have hba : (b.1 : ℝ) = (a.1 : ℝ) + 1 := by exact_mod_cast hab
    exact .rayC a b hab heq (by linarith) (by nlinarith) (by nlinarith)
  · rw [(gnVertex_re_im_0 i).1, (gnVertex_re_im_1 k).1] at hre
    rw [(gnVertex_re_im_0 i).2, (gnVertex_re_im_1 k).2] at him
    exact .wedgeAB i k hik heq r hr0 hr1 (by nlinarith) (by nlinarith) (by linarith) (by linarith)
  · rw [(gnVertex_re_im_1 i).1, (gnVertex_re_im_2 k).1] at hre
    rw [(gnVertex_re_im_1 i).2, (gnVertex_re_im_2 k).2] at him
    exact .wedgeBC i k hik heq r hr0 hr1 (by nlinarith) (by nlinarith) (by linarith) (by linarith)
  · rw [(gnVertex_re_im_2 i).1, (gnVertex_re_im_0 k).1] at hre
    rw [(gnVertex_re_im_2 i).2, (gnVertex_re_im_0 k).2] at him
    exact .wedgeCA i k hik heq r hr0 hr1 (by nlinarith) (by nlinarith) (by linarith) (by linarith)

private lemma wedge_pair_eq {i₁ k₁ i₂ k₂ : ℕ} {r₁ r₂ : ℝ}
    (hr₁0 : 0 < r₁) (hr₁1 : r₁ < 1)
    (hi : (1 - r₁) * ((i₁ : ℝ) + 1) = (1 - r₂) * ((i₂ : ℝ) + 1))
    (hk : r₁ * ((k₁ : ℝ) + 1) = r₂ * ((k₂ : ℝ) + 1))
    (hd₁ : i₁ = k₁ ∨ i₁ = k₁ + 1) (hd₂ : i₂ = k₂ ∨ i₂ = k₂ + 1) :
    i₁ = i₂ ∧ k₁ = k₂ := by
  by_contra hne
  have hord : (i₁ ≤ i₂ ∧ k₁ ≤ k₂ ∧ (i₁ < i₂ ∨ k₁ < k₂)) ∨
      (i₂ ≤ i₁ ∧ k₂ ≤ k₁ ∧ (i₂ < i₁ ∨ k₂ < k₁)) := by omega
  rcases hord with ⟨hi', hk', hi_lt | hk_lt⟩ | ⟨hi', hk', hi_lt | hk_lt⟩
  · have hkR : (k₁ : ℝ) ≤ (k₂ : ℝ) := by exact_mod_cast hk'
    have hiR : (i₁ : ℝ) < (i₂ : ℝ) := by exact_mod_cast hi_lt
    have h1 : r₂ ≤ r₁ := by by_contra h; have := lt_of_not_ge h; nlinarith
    have h2 : 1 - r₂ < 1 - r₁ := by by_contra h; have := le_of_not_gt h; nlinarith
    linarith
  · have hiR : (i₁ : ℝ) ≤ (i₂ : ℝ) := by exact_mod_cast hi'
    have hkR : (k₁ : ℝ) < (k₂ : ℝ) := by exact_mod_cast hk_lt
    have h1 : r₂ < r₁ := by by_contra h; have := le_of_not_gt h; nlinarith
    have h2 : 1 - r₂ ≤ 1 - r₁ := by by_contra h; have := lt_of_not_ge h; nlinarith
    linarith
  · have hkR : (k₂ : ℝ) ≤ (k₁ : ℝ) := by exact_mod_cast hk'
    have hiR : (i₂ : ℝ) < (i₁ : ℝ) := by exact_mod_cast hi_lt
    have h1 : r₁ ≤ r₂ := by by_contra h; have := lt_of_not_ge h; nlinarith
    have h2 : 1 - r₁ < 1 - r₂ := by by_contra h; have := le_of_not_gt h; nlinarith
    linarith
  · have hiR : (i₂ : ℝ) ≤ (i₁ : ℝ) := by exact_mod_cast hi'
    have hkR : (k₂ : ℝ) < (k₁ : ℝ) := by exact_mod_cast hk_lt
    have h1 : r₁ < r₂ := by by_contra h; have := le_of_not_gt h; nlinarith
    have h2 : 1 - r₁ ≤ 1 - r₂ := by by_contra h; have := lt_of_not_ge h; nlinarith
    linarith

/-- The Section 8 graph `gnGraph m` is topologically planar for every `m`. -/
theorem isTopologicallyPlanar_gnGraph (m : ℕ) : (gnGraph m).IsTopologicallyPlanar := by
  refine isTopologicallyPlanar_iff.mpr ⟨gnVertex,
    fun u v _ ↦ _root_.Path.segment (gnVertex u) (gnVertex v),
    isPlanarDrawing_iff.mpr ⟨injective_gnVertex m,
      fun _ _ h ↦ _root_.Path.segment_injective_of_ne ((injective_gnVertex m).ne h.ne),
      ?_, ?_, ?_⟩⟩
  · intro u v _; rw [← _root_.Path.segment_symm, _root_.Path.symm_range]
  · rintro u v huv ⟨j, t⟩ hz
    rcases gnVertex_re_im_cases (m := m) (j, t) with
      ⟨_, hre, him⟩ | ⟨_, hre, him⟩ | ⟨_, hre, him⟩ <;>
    rcases gnPointClass_of_mem huv hz with
      ⟨a, _, _, _, hre0, ha1, ha2⟩ | ⟨a, _, _, _, him0, ha1, ha2⟩ |
      ⟨a, _, _, _, him0, ha1, ha2⟩ | ⟨_, _, _, _, _, _, _, hre0, him0, _, _⟩ |
      ⟨_, _, _, _, _, _, _, h1, h2, _, _⟩ | ⟨_, _, _, _, _, _, _, hre0, him0, _, _⟩ <;>
    dsimp only at hre him <;>
    first
      | linarith
      | { have hlt1 : a.1 < j.1 := by exact_mod_cast (by linarith : (a.1 : ℝ) < (j.1 : ℝ))
          have hlt2 : j.1 < a.1 + 1 := by exact_mod_cast (by linarith : (j.1 : ℝ) < (a.1 : ℝ) + 1)
          omega }
  · intro u v u' v' huv huv' hne
    refine Set.disjoint_left.mpr fun z hz₁ hz₂ ↦ ?_
    rcases gnPointClass_of_mem huv hz₁ with
      ⟨a₁, b₁, hab₁, he₁, hre₁, h₁1, h₁2⟩ | ⟨a₁, b₁, hab₁, he₁, him₁, h₁1, h₁2⟩ |
      ⟨a₁, b₁, hab₁, he₁, him₁, h₁1, h₁2⟩ |
      ⟨i₁, k₁, hd₁, he₁, r₁, hr₁0, hr₁1, hre₁, him₁, hf₁, hs₁⟩ |
      ⟨i₁, k₁, hd₁, he₁, r₁, hr₁0, hr₁1, h1₁, h2₁, hf₁, hs₁⟩ |
      ⟨i₁, k₁, hd₁, he₁, r₁, hr₁0, hr₁1, hre₁, him₁, hf₁, hs₁⟩ <;>
    rcases gnPointClass_of_mem huv' hz₂ with
      ⟨a₂, b₂, hab₂, he₂, hre₂, h₂1, h₂2⟩ | ⟨a₂, b₂, hab₂, he₂, him₂, h₂1, h₂2⟩ |
      ⟨a₂, b₂, hab₂, he₂, him₂, h₂1, h₂2⟩ |
      ⟨i₂, k₂, hd₂, he₂, r₂, _, _, hre₂, him₂, hf₂, hs₂⟩ |
      ⟨i₂, k₂, hd₂, he₂, r₂, _, _, h1₂, h2₂, hf₂, hs₂⟩ |
      ⟨i₂, k₂, hd₂, he₂, r₂, _, _, hre₂, him₂, hf₂, hs₂⟩ <;>
    first
      | linarith
      | { have h1 : a₁.1 < a₂.1 + 1 := by exact_mod_cast (by linarith : (a₁.1 : ℝ) < (a₂.1 : ℝ) + 1)
          have h2 : a₂.1 < a₁.1 + 1 := by exact_mod_cast (by linarith : (a₂.1 : ℝ) < (a₁.1 : ℝ) + 1)
          have ha : a₁ = a₂ := Fin.ext (by omega)
          have hb : b₁ = b₂ := Fin.ext (by omega)
          exact hne (by rw [he₁, he₂, ha, hb]) }
      | { have ⟨hi, hk⟩ := wedge_pair_eq hr₁0 hr₁1 (by linarith) (by linarith) hd₁ hd₂
          exact hne (by rw [he₁, he₂, Fin.ext hi, Fin.ext hk]) }

/-- The Section 8 base graph `qnGraph m` is topologically planar for every `m`. -/
theorem isTopologicallyPlanar_qnGraph (m : ℕ) : (qnGraph m).IsTopologicallyPlanar :=
  (isTopologicallyPlanar_gnGraph m).mono (qnGraph_le_gnGraph m)

private lemma gnGraph_adj_layer_cases {m : ℕ} {i j : Fin m} {t s : Fin 3}
    (hadj : (gnGraph m).Adj (i, t) (j, s)) :
    (j = i ∧ s ≠ t) ∨
      (j.1 + 1 = i.1 ∧ (s = t ∨
        ((i.1 / 3) * 3 + 2 < m ∧ i.1 / 3 = j.1 / 3 ∧ s = t + 1))) ∨
      (i.1 + 1 = j.1 ∧ (s = t ∨
        ((i.1 / 3) * 3 + 2 < m ∧ i.1 / 3 = j.1 / 3 ∧ t = s + 1))) := by
  rw [gnGraph_adj, qnGraph_adj, gnRAdj_def] at hadj
  rcases hadj with (⟨hij, hts⟩ | ⟨hts, hij | hij⟩) | ⟨hm, hdiv, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
  · exact Or.inl ⟨hij.symm, hts.symm⟩
  · exact Or.inr (Or.inr ⟨hij, Or.inl hts.symm⟩)
  · exact Or.inr (Or.inl ⟨hij, Or.inl hts.symm⟩)
  · exact Or.inr (Or.inl ⟨h1.symm, Or.inr ⟨hm, hdiv, h2⟩⟩)
  · exact Or.inr (Or.inr ⟨h1.symm, Or.inr ⟨hm, hdiv, h2⟩⟩)

private lemma fin3_ne_cases {t s : Fin 3} (h : s ≠ t) : s = t + 1 ∨ s = t + 2 := by
  revert t s h; decide

private lemma fin3_add_one_eq_add_two {t s : Fin 3} (h : t = s + 1) : s = t + 2 := by
  revert t s h; decide

private lemma mem_dite_singleton_iff {α : Type*} {P : Prop} [Decidable P]
    {x : α} {y : P → α} :
    x ∈ (if h : P then ({y h} : Finset α) else ∅) ↔ ∃ h : P, x = y h := by
  by_cases hP : P <;> simp [hP]

private lemma degree_gnGraph_formula (m : ℕ) (v : Fin m × Fin 3) :
    (gnGraph m).degree v =
      2 + (if 0 < v.1.1 then 1 else 0) +
        (if (v.1.1 / 3) * 3 + 2 < m ∧ v.1.1 % 3 ≠ 0 then 1 else 0) +
        (if v.1.1 + 1 < m then 1 else 0) +
        (if (v.1.1 / 3) * 3 + 2 < m ∧ v.1.1 % 3 ≠ 2 then 1 else 0) := by
  classical
  rcases v with ⟨i, t⟩
  rw [← (gnGraph m).card_neighborFinset_eq_degree]
  let S0 : Finset (Fin m × Fin 3) := {(i, t + 1), (i, t + 2)}
  let Sprev1 : Finset (Fin m × Fin 3) :=
    if h : 0 < i.1 then {(⟨i.1 - 1, by omega⟩, t)} else ∅
  let Sprev2 : Finset (Fin m × Fin 3) :=
    if h : (i.1 / 3) * 3 + 2 < m ∧ i.1 % 3 ≠ 0 then
      {(⟨i.1 - 1, by omega⟩, t + 1)}
    else ∅
  let Snext1 : Finset (Fin m × Fin 3) :=
    if h : i.1 + 1 < m then {(⟨i.1 + 1, h⟩, t)} else ∅
  let Snext2 : Finset (Fin m × Fin 3) :=
    if h : (i.1 / 3) * 3 + 2 < m ∧ i.1 % 3 ≠ 2 then
      {(⟨i.1 + 1, by omega⟩, t + 2)}
    else ∅
  have hS0_card : S0.card = 2 := Finset.card_pair fun h ↦ by
    have h2 : t + 1 = t + 2 := (Prod.mk.inj h).2
    fin_cases t <;> simp at h2
  have hSprev1_card : Sprev1.card = if 0 < i.1 then 1 else 0 := by
    dsimp [Sprev1]; split_ifs <;> simp
  have hSprev2_card : Sprev2.card =
      if (i.1 / 3) * 3 + 2 < m ∧ i.1 % 3 ≠ 0 then 1 else 0 := by
    dsimp [Sprev2]; split_ifs <;> simp
  have hSnext1_card : Snext1.card = if i.1 + 1 < m then 1 else 0 := by
    dsimp [Snext1]; split_ifs <;> simp
  have hSnext2_card : Snext2.card =
      if (i.1 / 3) * 3 + 2 < m ∧ i.1 % 3 ≠ 2 then 1 else 0 := by
    dsimp [Snext2]; split_ifs <;> simp
  have hne_t1 : ∀ x : Fin 3, x ≠ x + 1 := fun x h ↦ by fin_cases x <;> simp at h
  have hne_t2 : ∀ x : Fin 3, x ≠ x + 2 := fun x h ↦ by fin_cases x <;> simp at h
  have hS_prev : Disjoint Sprev1 Sprev2 := Finset.disjoint_left.mpr fun _ ha hb ↦ by
    dsimp [Sprev1] at ha; dsimp [Sprev2] at hb
    obtain ⟨_, hax⟩ := mem_dite_singleton_iff.mp ha
    obtain ⟨_, hbx⟩ := mem_dite_singleton_iff.mp hb
    exact hne_t1 t ((congrArg Prod.snd hax).symm.trans (congrArg Prod.snd hbx))
  have hS_next : Disjoint Snext1 Snext2 := Finset.disjoint_left.mpr fun _ ha hb ↦ by
    dsimp [Snext1] at ha; dsimp [Snext2] at hb
    obtain ⟨_, hax⟩ := mem_dite_singleton_iff.mp ha
    obtain ⟨_, hbx⟩ := mem_dite_singleton_iff.mp hb
    exact hne_t2 t ((congrArg Prod.snd hax).symm.trans (congrArg Prod.snd hbx))
  have hlayer_prev : ∀ x ∈ Sprev1 ∪ Sprev2, x.1.1 + 1 = i.1 := fun x hx ↦ by
    rcases Finset.mem_union.mp hx with ha | hb
    · dsimp [Sprev1] at ha; obtain ⟨_, hax⟩ := mem_dite_singleton_iff.mp ha
      rw [hax]; dsimp; omega
    · dsimp [Sprev2] at hb; obtain ⟨_, hbx⟩ := mem_dite_singleton_iff.mp hb
      rw [hbx]; dsimp; omega
  have hlayer_next : ∀ x ∈ Snext1 ∪ Snext2, x.1.1 = i.1 + 1 := fun x hx ↦ by
    rcases Finset.mem_union.mp hx with ha | hb
    · dsimp [Snext1] at ha; obtain ⟨_, hax⟩ := mem_dite_singleton_iff.mp ha; rw [hax]
    · dsimp [Snext2] at hb; obtain ⟨_, hbx⟩ := mem_dite_singleton_iff.mp hb; rw [hbx]
  have hlayer_S0 : ∀ x ∈ S0, x.1.1 = i.1 := by
    intro ⟨a, _⟩ hx
    simp only [S0, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with h | h <;> rw [h]
  have hdisj_0_prev : Disjoint S0 (Sprev1 ∪ Sprev2) :=
    Finset.disjoint_left.mpr fun x hx0 hxP ↦ by
      have := hlayer_S0 x hx0; have := hlayer_prev x hxP; omega
  have hdisj_0_next : Disjoint S0 (Snext1 ∪ Snext2) :=
    Finset.disjoint_left.mpr fun x hx0 hxN ↦ by
      have := hlayer_S0 x hx0; have := hlayer_next x hxN; omega
  have hdisj_prev_next : Disjoint (Sprev1 ∪ Sprev2) (Snext1 ∪ Snext2) :=
    Finset.disjoint_left.mpr fun x hxP hxN ↦ by
      have := hlayer_prev x hxP; have := hlayer_next x hxN; omega
  have hset : (gnGraph m).neighborFinset (i, t) = S0 ∪ (Sprev1 ∪ Sprev2) ∪ (Snext1 ∪ Snext2) := by
    ext ⟨j, s⟩
    rw [SimpleGraph.mem_neighborFinset]
    constructor
    · intro hadj
      rcases gnGraph_adj_layer_cases hadj with
        ⟨hj_eq, hst⟩ | ⟨hj1, hst | ⟨hm, hdiv, hs_eq⟩⟩ | ⟨hi1, hst | ⟨hm, hdiv, ht_eq⟩⟩
      · refine Finset.mem_union_left _ (Finset.mem_union_left _ ?_)
        simp only [S0, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, hj_eq, true_and]
        exact fin3_ne_cases hst
      · refine Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_left _ ?_))
        have hpos : 0 < i.1 := by omega
        have hj_eq : j = ⟨i.1 - 1, by omega⟩ := Fin.ext (by dsimp; omega)
        simp [Sprev1, hpos, hj_eq, hst]
      · refine Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_right _ ?_))
        have hmod : i.1 % 3 ≠ 0 := by omega
        have hj_eq : j = ⟨i.1 - 1, by omega⟩ := Fin.ext (by dsimp; omega)
        simp [Sprev2, hm, hmod, hj_eq, hs_eq]
      · refine Finset.mem_union_right _ (Finset.mem_union_left _ ?_)
        have him : i.1 + 1 < m := by omega
        have hj_eq : j = ⟨i.1 + 1, him⟩ := Fin.ext (by dsimp; omega)
        simp [Snext1, him, hj_eq, hst]
      · refine Finset.mem_union_right _ (Finset.mem_union_right _ ?_)
        have hmod : i.1 % 3 ≠ 2 := by omega
        have hj_eq : j = ⟨i.1 + 1, by omega⟩ := Fin.ext (by dsimp; omega)
        have hs_eq : s = t + 2 := fin3_add_one_eq_add_two ht_eq
        simp [Snext2, hm, hmod, hj_eq, hs_eq]
    · intro hmem
      rcases Finset.mem_union.mp hmem with h0P | hN
      · rcases Finset.mem_union.mp h0P with h0 | hP
        · simp only [S0, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h0
          rcases h0 with ⟨hj, hs⟩ | ⟨hj, hs⟩ <;> rw [hj, hs]
          · exact gnAdj_layer i (hne_t1 t)
          · exact gnAdj_layer i (hne_t2 t)
        · rcases Finset.mem_union.mp hP with h1 | h2
          · dsimp [Sprev1] at h1; obtain ⟨_, hxy⟩ := mem_dite_singleton_iff.mp h1
            rw [hxy]; exact (gnAdj_succ (by dsimp; omega) t).symm
          · dsimp [Sprev2] at h2; obtain ⟨hcond, hxy⟩ := mem_dite_singleton_iff.mp h2
            rw [hxy]; exact gnAdj_R hcond.1 (by dsimp; omega) (by dsimp; omega) t
      · rcases Finset.mem_union.mp hN with h1 | h2
        · dsimp [Snext1] at h1; obtain ⟨_, hxy⟩ := mem_dite_singleton_iff.mp h1
          rw [hxy]; exact gnAdj_succ (by dsimp) t
        · dsimp [Snext2] at h2; obtain ⟨_, hxy⟩ := mem_dite_singleton_iff.mp h2
          rw [hxy]
          have ht3 : t = (t + 2) + 1 := by fin_cases t <;> rfl
          simpa only [← ht3] using
            (gnAdj_R (by dsimp; omega) (by dsimp; omega) (by dsimp) (t + 2)).symm
  rw [hset, Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr
    ⟨hdisj_0_next, hdisj_prev_next⟩), Finset.card_union_of_disjoint hdisj_0_prev,
    Finset.card_union_of_disjoint hS_prev, Finset.card_union_of_disjoint hS_next,
    hS0_card, hSprev1_card, hSprev2_card, hSnext1_card, hSnext2_card]
  dsimp only
  omega

private lemma degree_gnGraph_le_six (m : ℕ) (v : Fin m × Fin 3) :
    (gnGraph m).degree v ≤ 6 := by
  rw [degree_gnGraph_formula]; split_ifs <;> omega

private lemma degree_gnGraph_eq_six_iff (m : ℕ) (v : Fin m × Fin 3) :
    (gnGraph m).degree v = 6 ↔ (v.1.1 / 3) * 3 + 2 < m ∧ v.1.1 % 3 = 1 := by
  rw [degree_gnGraph_formula]; split_ifs <;> omega

private lemma prod_fst_ne {m : ℕ} {a b : Fin m} {t s : Fin 3} (h : a.1 ≠ b.1) :
    (a, t) ≠ (b, s) :=
  fun heq ↦ h (congrArg (fun x : Fin m × Fin 3 ↦ x.1.1) heq)

private lemma gn_comm2 {m : ℕ} {u v w₁ w₂ : Fin m × Fin 3} (hne : w₁ ≠ w₂)
    (hu1 : (gnGraph m).Adj u w₁) (hv1 : (gnGraph m).Adj v w₁)
    (hu2 : (gnGraph m).Adj u w₂) (hv2 : (gnGraph m).Adj v w₂) :
    2 ≤ ((gnGraph m).neighborFinset u ∩ (gnGraph m).neighborFinset v).card := by
  have hsub : ({w₁, w₂} : Finset (Fin m × Fin 3)) ⊆
      (gnGraph m).neighborFinset u ∩ (gnGraph m).neighborFinset v := by
    intro x hx
    rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact ⟨hu1, hv1⟩
    · exact ⟨hu2, hv2⟩
  have hle := Finset.card_le_card hsub
  rwa [Finset.card_pair hne] at hle

private lemma gn_comm3 {m : ℕ} {u v w₁ w₂ w₃ : Fin m × Fin 3}
    (h12 : w₁ ≠ w₂) (h13 : w₁ ≠ w₃) (h23 : w₂ ≠ w₃)
    (hu1 : (gnGraph m).Adj u w₁) (hv1 : (gnGraph m).Adj v w₁)
    (hu2 : (gnGraph m).Adj u w₂) (hv2 : (gnGraph m).Adj v w₂)
    (hu3 : (gnGraph m).Adj u w₃) (hv3 : (gnGraph m).Adj v w₃) :
    3 ≤ ((gnGraph m).neighborFinset u ∩ (gnGraph m).neighborFinset v).card := by
  have hsub : ({w₁, w₂, w₃} : Finset (Fin m × Fin 3)) ⊆
      (gnGraph m).neighborFinset u ∩ (gnGraph m).neighborFinset v := by
    intro x hx
    rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨hu1, hv1⟩
    · exact ⟨hu2, hv2⟩
    · exact ⟨hu3, hv3⟩
  have hle := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem (by simp [h12, h13]), Finset.card_pair h23] at hle
  exact hle

/-- `gnGraph m` is `(doubleStar 3 5)`-free for every `m`. -/
theorem free_doubleStar_three_five_gnGraph (m : ℕ) :
    (doubleStar 3 5).Free (gnGraph m) := by
  intro hcopy
  obtain ⟨u, v, huv, hdu, hdv, hunion⟩ :=
    doubleStar_isContained_iff_exists_adj_degree_card_union.mp hcopy
  have hv_le := degree_gnGraph_le_six m v
  have hv6 : (gnGraph m).degree v = 6 := by omega
  obtain ⟨hm, hmod⟩ := (degree_gnGraph_eq_six_iff m v).mp hv6
  rcases v with ⟨j, t⟩
  dsimp only at hm hmod
  have hj_pos : 0 < j.1 := by omega
  have hj_next : j.1 + 1 < m := by omega
  let jp : Fin m := ⟨j.1 - 1, by omega⟩
  let jn : Fin m := ⟨j.1 + 1, hj_next⟩
  have hdiv_jp : j.1 / 3 = jp.1 / 3 := by dsimp [jp]; omega
  have hdiv_jn : jn.1 / 3 = j.1 / 3 := by dsimp [jn]; omega
  have hne_t1 : t ≠ t + 1 := by fin_cases t <;> simp
  have hne_t2 : t ≠ t + 2 := by fin_cases t <;> simp
  have hne_12 : t + 1 ≠ t + 2 := by fin_cases t <;> simp
  have ht3 : t = (t + 2) + 1 := by fin_cases t <;> rfl
  have hvt1 : (gnGraph m).Adj (j, t) (j, t + 1) := gnAdj_layer j hne_t1
  have hvt2 : (gnGraph m).Adj (j, t) (j, t + 2) := gnAdj_layer j hne_t2
  have hvp0 : (gnGraph m).Adj (j, t) (jp, t) := (gnAdj_succ (by dsimp [jp]; omega) t).symm
  have hvp1 : (gnGraph m).Adj (j, t) (jp, t + 1) :=
    gnAdj_R hm hdiv_jp (by dsimp [jp]; omega) t
  have hvn0 : (gnGraph m).Adj (j, t) (jn, t) := gnAdj_succ (by dsimp [jn]) t
  have hvn2 : (gnGraph m).Adj (j, t) (jn, t + 2) := by
    simpa only [← ht3] using
      (gnAdj_R (by dsimp [jn]; omega) hdiv_jn (by dsimp [jn]) (t + 2)).symm
  have hcard_eq := card_union_neighborFinset_eq (gnGraph m) u (j, t)
  rcases u with ⟨i, s⟩
  have huv_sym := gnGraph_adj_layer_cases huv.symm
  rcases huv_sym with ⟨hij, hst⟩ | ⟨hi1, hst⟩ | ⟨hj1, hst⟩
  · rw [hij] at hdu hunion hcard_eq
    have hu_le := degree_gnGraph_le_six m (j, s)
    rcases fin3_ne_cases hst with hs_eq | hs_eq <;> rw [hs_eq] at hdu hunion hcard_eq hu_le
    · have hc := gn_comm3
        (prod_fst_ne (by dsimp [jp]; omega)) (prod_fst_ne (by dsimp [jn]; omega))
        (prod_fst_ne (by dsimp [jp, jn]; omega))
        (gnAdj_layer j hne_12) hvt2
        (gnAdj_succ (by dsimp [jp]; omega) (t + 1)).symm hvp1
        (gnAdj_R (by dsimp [jn]; omega) hdiv_jn (by dsimp [jn]) t).symm hvn0
      omega
    · have hc := gn_comm3
        (prod_fst_ne (by dsimp [jp]; omega)) (prod_fst_ne (by dsimp [jn]; omega))
        (prod_fst_ne (by dsimp [jp, jn]; omega))
        (gnAdj_layer j hne_12.symm) hvt1
        (by simpa only [← ht3] using gnAdj_R hm hdiv_jp (by dsimp [jp]; omega) (t + 2)) hvp0
        (gnAdj_succ (by dsimp [jn]) (t + 2)) hvn2
      omega
  · have hi_eq : i = jp := Fin.ext (by dsimp [jp]; omega)
    rw [hi_eq] at hdu hunion hcard_eq
    have hu_le5 : (gnGraph m).degree (jp, s) ≤ 5 := by
      by_contra hgt
      have h6 : (gnGraph m).degree (jp, s) = 6 := by
        have := degree_gnGraph_le_six m (jp, s); omega
      have hmod' := ((degree_gnGraph_eq_six_iff m (jp, s)).mp h6).2
      dsimp [jp] at hmod'; omega
    rcases hst with hs_eq | ⟨_, _, hs_eq⟩ <;> rw [hs_eq] at hdu hunion hcard_eq hu_le5
    · have hc := gn_comm2 (prod_fst_ne (by dsimp [jp]; omega))
        (by simpa only [← ht3] using
          (gnAdj_R hm hdiv_jp (by dsimp [jp]; omega) (t + 2)).symm) hvt2
        (gnAdj_layer jp hne_t1) hvp1
      omega
    · have hc := gn_comm2 (prod_fst_ne (by dsimp [jp]; omega))
        (gnAdj_layer jp hne_t1.symm) hvp0
        (gnAdj_succ (by dsimp [jp]; omega) (t + 1)) hvt1
      omega
  · have hi_eq : i = jn := Fin.ext hj1.symm
    rw [hi_eq] at hdu hunion hcard_eq
    have hu_le5 : (gnGraph m).degree (jn, s) ≤ 5 := by
      by_contra hgt
      have h6 : (gnGraph m).degree (jn, s) = 6 := by
        have := degree_gnGraph_le_six m (jn, s); omega
      have hmod' := ((degree_gnGraph_eq_six_iff m (jn, s)).mp h6).2
      dsimp [jn] at hmod'; omega
    rcases hst with hs_eq | ⟨_, _, hts⟩
    · rw [hs_eq] at hdu hunion hcard_eq hu_le5
      have hc := gn_comm2 (prod_fst_ne (by dsimp [jn]; omega))
        (gnAdj_R (by dsimp [jn]; omega) hdiv_jn (by dsimp [jn]) t) hvt1
        (gnAdj_layer jn hne_t2) hvn2
      omega
    · have hs_eq : s = t + 2 := fin3_add_one_eq_add_two hts
      rw [hs_eq] at hdu hunion hcard_eq hu_le5
      have hc := gn_comm2 (prod_fst_ne (by dsimp [jn]; omega))
        (gnAdj_layer jn hne_t2.symm) hvn0
        (gnAdj_succ (by dsimp [jn]) (t + 2)).symm hvt2
      omega

private lemma sum_fin_mod_three (k : ℕ) :
    (∑ i : Fin (3 * k), if i.1 % 3 ≠ 0 then 1 else 0) = 2 * k ∧
    (∑ i : Fin (3 * k), if i.1 % 3 ≠ 2 then 1 else 0) = 2 * k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hsplit : ∀ f : ℕ → ℕ,
        (∑ i : Fin (3 * (k + 1)), f i.1) =
          (∑ i : Fin (3 * k), f i.1) + f (3 * k) + f (3 * k + 1) + f (3 * k + 2) := by
      intro f
      have h1 : (∑ i : Fin (3 * k + 3), f i.1) =
          (∑ i : Fin (3 * k + 2), f i.1) + f (3 * k + 2) := Fin.sum_univ_castSucc _
      have h2 : (∑ i : Fin (3 * k + 2), f i.1) =
          (∑ i : Fin (3 * k + 1), f i.1) + f (3 * k + 1) := Fin.sum_univ_castSucc _
      have h3 : (∑ i : Fin (3 * k + 1), f i.1) =
          (∑ i : Fin (3 * k), f i.1) + f (3 * k) := Fin.sum_univ_castSucc _
      rw [show 3 * (k + 1) = 3 * k + 3 by omega, h1, h2, h3]
    have hm0 : (3 * k) % 3 = 0 := by omega
    have hm1 : (3 * k + 1) % 3 = 1 := by omega
    have hm2 : (3 * k + 2) % 3 = 2 := by omega
    constructor
    · rw [hsplit (fun x ↦ if x % 3 ≠ 0 then 1 else 0), ih.1, hm0, hm1, hm2]
      norm_num; omega
    · rw [hsplit (fun x ↦ if x % 3 ≠ 2 then 1 else 0), ih.2, hm0, hm1, hm2]
      norm_num; omega

private lemma sum_gn_block_indicators (m : ℕ) :
    (∑ i : Fin m, if (i.1 / 3) * 3 + 2 < m ∧ i.1 % 3 ≠ 0 then 1 else 0) = 2 * (m / 3) ∧
    (∑ i : Fin m, if (i.1 / 3) * 3 + 2 < m ∧ i.1 % 3 ≠ 2 then 1 else 0) = 2 * (m / 3) := by
  have hle : 3 * (m / 3) ≤ m := Nat.mul_div_le m 3
  have hiff : ∀ x : ℕ, (x / 3) * 3 + 2 < m ↔ x < 3 * (m / 3) := fun x ↦ by omega
  let e : Fin (3 * (m / 3)) ↪ Fin m := Fin.castLEEmb hle
  have hcast : ∀ f : ℕ → ℕ,
      (∑ i : Fin m, if i.1 < 3 * (m / 3) then f i.1 else 0) =
        ∑ j : Fin (3 * (m / 3)), f j.1 := by
    intro f
    have hsum_eq : (∑ j : Fin (3 * (m / 3)), f j.1) =
        ∑ i ∈ Finset.univ.map e, if i.1 < 3 * (m / 3) then f i.1 else 0 := by
      rw [Finset.sum_map]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hj_lt : (e j).1 < 3 * (m / 3) := j.2
      rw [ite_eq_left_iff.mpr fun h ↦ (h hj_lt).elim]; rfl
    rw [hsum_eq]
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
    have hge : 3 * (m / 3) ≤ i.1 := by
      by_contra hlt
      push Not at hlt
      exact hi (Finset.mem_map.mpr ⟨⟨i.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    simp [not_lt_of_ge hge]
  constructor
  · have hcongr : (∑ i : Fin m, if (i.1 / 3) * 3 + 2 < m ∧ i.1 % 3 ≠ 0 then 1 else 0) =
        ∑ i : Fin m, if i.1 < 3 * (m / 3) then (if i.1 % 3 ≠ 0 then 1 else 0) else 0 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [hiff]
      by_cases h1 : i.1 < 3 * (m / 3) <;> by_cases h2 : i.1 % 3 ≠ 0 <;> simp [h1, h2]
    rw [hcongr, hcast (fun x ↦ if x % 3 ≠ 0 then 1 else 0)]
    exact (sum_fin_mod_three (m / 3)).1
  · have hcongr : (∑ i : Fin m, if (i.1 / 3) * 3 + 2 < m ∧ i.1 % 3 ≠ 2 then 1 else 0) =
        ∑ i : Fin m, if i.1 < 3 * (m / 3) then (if i.1 % 3 ≠ 2 then 1 else 0) else 0 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [hiff]
      by_cases h1 : i.1 < 3 * (m / 3) <;> by_cases h2 : i.1 % 3 ≠ 2 <;> simp [h1, h2]
    rw [hcongr, hcast (fun x ↦ if x % 3 ≠ 2 then 1 else 0)]
    exact (sum_fin_mod_three (m / 3)).2

/-- `gnGraph 0` has `0` edges. -/
theorem card_edgeFinset_gnGraph_zero : (gnGraph 0).edgeFinset.card = 0 :=
  Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun e _ ↦
    Sym2.ind (fun ⟨i, _⟩ _ ↦ Fin.elim0 i) e)

/-- Exact edge count of `gnGraph m`: `(gnGraph m).edgeFinset.card = 6 * m - 3 + 6 * (m / 3)`. -/
theorem card_edgeFinset_gnGraph (m : ℕ) :
    (gnGraph m).edgeFinset.card = 6 * m - 3 + 6 * (m / 3) := by
  rcases m with _ | m
  · simp [card_edgeFinset_gnGraph_zero]
  · have hpos_sum : (∑ i : Fin (m + 1), if 0 < i.1 then 1 else 0) = m := by
      rw [← Finset.card_filter,
        show (Finset.univ.filter fun i : Fin (m + 1) ↦ 0 < i.1) = Finset.univ.erase 0 by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_true,
            Finset.mem_erase, ne_eq, Fin.ext_iff, Fin.val_zero]; omega,
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
      omega
    have hnext_sum : (∑ i : Fin (m + 1), if i.1 + 1 < m + 1 then 1 else 0) = m := by
      rw [← Finset.card_filter,
        show (Finset.univ.filter fun i : Fin (m + 1) ↦ i.1 + 1 < m + 1) =
            Finset.univ.erase (Fin.last m) by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_true,
            Finset.mem_erase, ne_eq, Fin.ext_iff, Fin.val_last]; omega,
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
      omega
    have hblock := sum_gn_block_indicators (m + 1)
    have hsum := (gnGraph (m + 1)).sum_degrees_eq_twice_card_edges
    rw [Fintype.sum_prod_type] at hsum
    have hinner : ∀ i : Fin (m + 1),
        (∑ t : Fin 3, (gnGraph (m + 1)).degree (i, t)) =
          3 * (2 + (if 0 < i.1 then 1 else 0) +
            (if (i.1 / 3) * 3 + 2 < m + 1 ∧ i.1 % 3 ≠ 0 then 1 else 0) +
            (if i.1 + 1 < m + 1 then 1 else 0) +
            (if (i.1 / 3) * 3 + 2 < m + 1 ∧ i.1 % 3 ≠ 2 then 1 else 0)) := fun i ↦ by
      rw [Finset.sum_congr rfl fun t _ ↦ degree_gnGraph_formula (m + 1) (i, t)]
      simp [Finset.sum_const, smul_eq_mul]
    rw [Finset.sum_congr rfl fun i _ ↦ hinner i, ← Finset.mul_sum] at hsum
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, hpos_sum, hnext_sum, hblock.1, hblock.2] at hsum
    omega

/-- **Claim `\ref{cm1}` (repaired)** (`arXiv:2110.10515`, Section 8): for every `n ≥ 3` divisible
by `3`, `gnGraph (n / 3)` is an `n`-vertex, topologically planar, `(doubleStar 3 5)`-free graph
with `2 * n - 3 + 6 * (n / 9)` edges, certifying
`2 * n - 3 + 6 * (n / 9) ≤ planarExtremalNumber n (doubleStar 3 5)`. -/
theorem claim_cm1_repaired {n : ℕ} (hn : 3 ≤ n) (h3 : 3 ∣ n) :
    Fintype.card (Fin (n / 3) × Fin 3) = n ∧
      (gnGraph (n / 3)).IsTopologicallyPlanar ∧
      (doubleStar 3 5).Free (gnGraph (n / 3)) ∧
      (gnGraph (n / 3)).edgeFinset.card = 2 * n - 3 + 6 * (n / 9) ∧
      2 * (n : ℝ) - 3 + 6 * ((n / 9 : ℕ) : ℝ) ≤
        (planarExtremalNumber n (doubleStar 3 5) : ℝ) := by
  rcases h3 with ⟨m, rfl⟩
  have hm1 : 1 ≤ m := by omega
  have hdiv3 : 3 * m / 3 = m := by omega
  have hdiv9 : 3 * m / 9 = m / 3 := by omega
  rw [hdiv3, hdiv9]
  have hcard : Fintype.card (Fin m × Fin 3) = 3 * m := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm]
  have hpl := isTopologicallyPlanar_gnGraph m
  have hfree := free_doubleStar_three_five_gnGraph m
  have hedge : (gnGraph m).edgeFinset.card = 2 * (3 * m) - 3 + 6 * (m / 3) := by
    rw [card_edgeFinset_gnGraph m]; omega
  have hx : 2 * ((3 * m : ℕ) : ℝ) - 3 + 6 * ((m / 3 : ℕ) : ℝ) ≤
      ((gnGraph m).edgeFinset.card : ℝ) := by
    rw [hedge, Nat.cast_add, Nat.cast_sub (by omega : 3 ≤ 2 * (3 * m))]; push_cast; linarith
  exact ⟨hcard, hpl, hfree, hedge,
    real_le_planarExtremalNumber_of_exists hcard hpl hfree hx⟩

end GnConstructionAndClaimCm1

end Papers.arxiv_2110_10515
