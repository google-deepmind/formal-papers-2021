module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Shai Haran,
"Meditations on the Farey Fractal", arXiv:2105.14537 (v2),
https://arxiv.org/abs/2105.14537. Original paper copyright (c) 2021 Shai Haran,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2105_14537.LinearNormFins

import Mathlib.Tactic

/-!
# Explicit DNA Layer Vector and Cardinality Recursion for Linear-Norm Coronas

Formalization of the second half of Section 9 (Theorem 2 and Corollary,
`fib.tex:3405--3500`) of Shai Haran, *Meditations on the Farey Fractal* (`arXiv:2105.14537v2`),
proved under standard Lean axioms.

## Main declarations

- Boundary-neighbor index API on `IdealSet`: `IdealSet.lastEdgeIdx`, `IdealSet.leftEdgeIdx`,
  `IdealSet.rightEdgeIdx`, `IdealSet.prevVertex`, `IdealSet.nextVertex`.
- Theorem 2: `linearLambdaPos`, `linearLambdaNeg`, `linearLambdaZeroPos`,
  `linearLambdaInftyNeg`, `linearLambdaVec`, `dnaLayer_eq_linearLambdaVec`,
  `linearCoronaIter_eq_compVecCorona_linearLambdaVec`, plus the single-floor extreme-fin
  extension `linearLambdaAllVec`, `dnaLayer_eq_linearLambdaAllVec`,
  `linearCoronaIter_eq_compVecCorona_linearLambdaAllVec`, and boundary witness
  `thm111_topLayer_counterexample`.
- Corollary: `floorPos`, `cor112PrintedRHS`, `vecL1Norm_linearDnaEntry`,
  `card_linearCoronaIter_pred`, and genuine-carrier counterexample `cor112_counterexample`.

## Source correspondence

- Theorem 2: `Papers.arxiv_2105_14537.linearLambdaPos`,
  `Papers.arxiv_2105_14537.linearLambdaNeg`, `Papers.arxiv_2105_14537.linearLambdaZeroPos`,
  `Papers.arxiv_2105_14537.linearLambdaInftyNeg`, `Papers.arxiv_2105_14537.linearLambdaVec`,
  `Papers.arxiv_2105_14537.dnaLayer_eq_linearLambdaVec`,
  `Papers.arxiv_2105_14537.linearCoronaIter_eq_compVecCorona_linearLambdaVec`,
  `Papers.arxiv_2105_14537.linearLambdaAllVec`,
  `Papers.arxiv_2105_14537.dnaLayer_eq_linearLambdaAllVec`,
  `Papers.arxiv_2105_14537.thm111_topLayer_counterexample`.
- Corollary: `Papers.arxiv_2105_14537.floorPos`,
  `Papers.arxiv_2105_14537.cor112PrintedRHS`,
  `Papers.arxiv_2105_14537.card_linearCoronaIter_pred`,
  `Papers.arxiv_2105_14537.cor112_counterexample`.

## Formalization Notes

1. **Corollary (unnumbered, `fib.tex:3476--3498`, `arXiv:2105.14537v2`)**:
   Substituting $m(c) = \#c + 1$ into the degree relation $m(b \circ \nu) = 2 m(b) + |\nu|$
   ((6.2)) yields $\#(b \circ \nu) = 2 \cdot \#b + 1 + |\nu|$. In this Corollary,
   the $+ 1$ term from the root mediant is omitted: for every $\alpha, \beta > 0$, $n \ge 1$, and
   $R \in \mathbb{R}$ with $\Phi^{n-1} c_R^{(\alpha, \beta)} \ne \emptyset$, the cardinality
   $\#\Phi^{n-1} c_R^{(\alpha, \beta)}$ equals $1$ plus the printed right-hand side
   (`card_linearCoronaIter_pred`). At $\alpha = 1$, $\beta = 1$, $n = 1$, $R = 5$, all three
   iterates $\Phi^0 c_5^{(1,1)}$, $\Phi^1 c_5^{(1,1)}$, and $\Phi^2 c_5^{(1,1)}$ are nonempty,
   $\#\Phi^0 c_5^{(1,1)} = 9$, and the printed right-hand side evaluates to $8$
   (`cor112_counterexample`).
2. **Boundary case $\Phi^n c_R^{(\alpha, \beta)} = \emptyset$ ($m = 1$) in Theorem 2
   (`fib.tex:3406--3470`, `arXiv:2105.14537v2`)**:
   First, since $b \circ \nu$ is always nonempty, the identity
   $\Phi^{n-1} c_R^{(\alpha, \beta)} = \Phi^n c_R^{(\alpha, \beta)} \circ \lambda_R^n$ requires
   $\Phi^{n-1} c_R^{(\alpha, \beta)} \ne \emptyset$ ($n \le \mathrm{ht}(c_R^{(\alpha, \beta)})$,
   as in (7.10)). Second, the difference-of-two-floors expressions in (9.6)
   and (9.7) assume $k_0 > 0$, which holds automatically on every active edge whenever
   $\Phi^n c_R^{(\alpha, \beta)} \ne \emptyset$ ($m \ge 2$, `dnaLayer_eq_linearLambdaVec`). At the
   top layer $n = \mathrm{ht}(c_R^{(\alpha, \beta)})$ where $\Phi^n c_R^{(\alpha, \beta)} =
   \emptyset$ ($m = 1$) and $\Phi^{n-1} c_R^{(\alpha, \beta)} \ne \emptyset$, the unique boundary
   edge $[\underline{0}, \underline{\infty}]$ has $k_0 = 0$; at $\alpha = 1$, $\beta = 4$, $n = 1$,
   $R = 6$, the DNA entry is $\lambda_6^1 = (-1)$ while the printed two-floor expression for
   $|\lambda_{\underline{0}}^+|$ gives $2$ (`thm111_topLayer_counterexample`). Using the
   single-floor formula from (9.6)--(9.7) for the two extreme fins
   (`linearLambdaAllVec`) agrees with `linearLambdaVec` whenever $\Phi^n c_R^{(\alpha, \beta)} \ne
   \emptyset$ and extends Theorem 2 to all $n \ge 1$ with $\Phi^{n-1} c_R^{(\alpha, \beta)}
   \ne \emptyset$ (`dnaLayer_eq_linearLambdaAllVec`).
-/

public section

namespace Papers.arxiv_2105_14537

/-! ### Part 1: Boundary-Neighbor Index API on `IdealSet` -/

namespace IdealSet

/-- Index $m - 1 \in \mathrm{Fin}\, m$ of the rightmost boundary edge
$[c_{m-1}, \underline{\infty}]$ of an ideal set $c$. -/
def lastEdgeIdx (c : IdealSet) : Fin c.m :=
  ⟨c.m - 1, Nat.sub_lt c.one_le_m Nat.one_pos⟩

/-- Underlying natural value of `IdealSet.lastEdgeIdx`. -/
@[simp] theorem val_lastEdgeIdx (c : IdealSet) : (c.lastEdgeIdx : ℕ) = c.m - 1 := by rfl

/-- Right endpoint of `c.lastEdgeIdx` is $\underline{\infty}$. -/
@[simp] theorem vertex_lastEdgeIdx_succ (c : IdealSet) :
    c.vertex c.lastEdgeIdx.succ = FareyVertex.infty := by
  have h : c.lastEdgeIdx.succ = Fin.last c.m :=
    Fin.ext (by simp [Fin.val_succ, val_lastEdgeIdx, Nat.sub_add_cancel c.one_le_m])
  rw [h, c.vertex_last]

/-- Index $i - 1 \in \mathrm{Fin}\, m$ of the left incident boundary edge $[c_{i-1}, c_i]$ of an
interior vertex $v = c_i$ in $c$. -/
def leftEdgeIdx (c : IdealSet) (v : PosRatPair) : Fin c.m :=
  ⟨(c.carrier.filter (· < v)).card, by
    rw [c.m_def]; exact Nat.lt_succ_of_le (Finset.card_filter_le _ _)⟩

/-- Index $i \in \mathrm{Fin}\, m$ of the right incident boundary edge $[c_i, c_{i+1}]$ of an
interior vertex $v = c_i$ in $c$ (clamped to `c.m - 1` outside `c`). -/
def rightEdgeIdx (c : IdealSet) (v : PosRatPair) : Fin c.m :=
  ⟨min ((c.carrier.filter (· < v)).card + 1) (c.m - 1),
    Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (Nat.sub_lt c.one_le_m Nat.one_pos)⟩

/-- Left boundary neighbor $c_{i-1} \in \mathcal{G}_0$ of $v = c_i$ in $\partial c$. -/
def prevVertex (c : IdealSet) (v : PosRatPair) : FareyVertex :=
  c.vertex (c.leftEdgeIdx v).castSucc

/-- Right boundary neighbor $c_{i+1} \in \mathcal{G}_0$ of $v = c_i$ in $\partial c$. -/
def nextVertex (c : IdealSet) (v : PosRatPair) : FareyVertex :=
  c.vertex (c.rightEdgeIdx v).succ

private lemma interior_index_bounds {c : IdealSet} {i : Fin (c.m + 1)} {v : PosRatPair}
    (hi : c.vertex i = (v : FareyVertex)) : 0 < i.1 ∧ i.1 < c.m := by
  refine ⟨Nat.pos_of_ne_zero fun h0 ↦ ?_, Nat.lt_of_le_of_ne (Nat.le_of_lt_succ i.2) fun hm ↦ ?_⟩
  · rw [show i = 0 from Fin.ext h0, c.vertex_zero] at hi
    exact PosRatPair.toVertex_ne_zero v hi.symm
  · rw [show i = Fin.last c.m from Fin.ext hm, c.vertex_last] at hi
    exact PosRatPair.toVertex_ne_infty v hi.symm

private lemma card_filter_lt_of_vertex_eq {c : IdealSet} {i : Fin (c.m + 1)} {v : PosRatPair}
    (hi : c.vertex i = (v : FareyVertex)) :
    (c.carrier.filter (· < v)).card = i.1 - 1 := by
  obtain ⟨hi0, him⟩ := interior_index_bounds hi
  let g : Fin (i.1 - 1) → FareyVertex := fun k ↦ c.vertex ⟨k.1 + 1, by omega⟩
  have hg_inj : Function.Injective g := fun a b hab ↦
    Fin.ext (by have := congrArg Fin.val (c.vertex_injective hab); dsimp at this; omega)
  have himg : (c.carrier.filter (· < v)).image PosRatPair.toVertex = Finset.univ.image g := by
    ext u
    simp only [Finset.mem_image, Finset.mem_filter, mem_carrier, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨w, ⟨hwc, hwv⟩, rfl⟩
      obtain ⟨j, hj⟩ := c.mem_range_vertex_iff.mpr (.inr (.inr ⟨w, hwc, rfl⟩))
      obtain ⟨hj0, _⟩ := interior_index_bounds hj
      have hjlt : j < i := c.strictMono_vertex.lt_iff_lt.mp
        (by rw [hj, hi]; exact PosRatPair.toVertex_lt_toVertex.mpr hwv)
      exact ⟨⟨j.1 - 1, by omega⟩, by
        simp only [g]; rw [← hj]; congr 1; exact Fin.ext (by dsimp; omega)⟩
    · rintro ⟨k, rfl⟩
      have hk_lt : k.1 + 1 < i.1 := by have := k.2; omega
      obtain ⟨w, hwc, hw_eq⟩ := c.vertex_posRat_of_interior (i := ⟨k.1 + 1, by omega⟩)
        (Nat.succ_pos k.1) (by dsimp; omega)
      have hlt_fv : c.vertex ⟨k.1 + 1, by omega⟩ < c.vertex i :=
        c.strictMono_vertex (Fin.mk_lt_mk.mpr hk_lt)
      rw [← hw_eq, hi, PosRatPair.toVertex_lt_toVertex] at hlt_fv
      exact ⟨w, ⟨hwc, hlt_fv⟩, hw_eq⟩
  have h1 := Finset.card_image_of_injective (c.carrier.filter (· < v)) PosRatPair.toVertex_injective
  have h2 := Finset.card_image_of_injective (s := (Finset.univ : Finset (Fin (i.1 - 1)))) hg_inj
  have h12 : ((c.carrier.filter (· < v)).image PosRatPair.toVertex).card =
      (Finset.univ.image g).card := congrArg Finset.card himg
  rw [h1, h2, Finset.card_fin] at h12
  exact h12

/-- Coordinate identification of `leftEdgeIdx`, `rightEdgeIdx`, `prevVertex`, and `nextVertex` for
$c_i = v \in c$. -/
theorem edgeIdx_and_neighbors_of_vertex_eq {c : IdealSet} {i : Fin (c.m + 1)} {v : PosRatPair}
    (hi : c.vertex i = (v : FareyVertex)) :
    (c.leftEdgeIdx v).1 = i.1 - 1 ∧
      (c.rightEdgeIdx v).1 = i.1 ∧
      (c.leftEdgeIdx v).succ = i ∧
      (c.rightEdgeIdx v).castSucc = i ∧
      c.prevVertex v = c.vertex (c.leftEdgeIdx v).castSucc ∧
      c.nextVertex v = c.vertex (c.rightEdgeIdx v).succ := by
  obtain ⟨hi0, him⟩ := interior_index_bounds hi
  have hcard := card_filter_lt_of_vertex_eq hi
  have hl : (c.leftEdgeIdx v).1 = i.1 - 1 := hcard
  have hr : (c.rightEdgeIdx v).1 = i.1 := by
    change min ((c.carrier.filter (· < v)).card + 1) (c.m - 1) = i.1
    rw [hcard]; omega
  exact ⟨hl, hr, Fin.ext (by simp [Fin.val_succ, hl]; omega), Fin.ext hr, rfl, rfl⟩

/-- Right endpoint of `c.leftEdgeIdx v` is $v$ for every $v \in c$. -/
@[simp] theorem vertex_leftEdgeIdx_succ {c : IdealSet} {v : PosRatPair} (hv : v ∈ c) :
    c.vertex (c.leftEdgeIdx v).succ = (v : FareyVertex) := by
  obtain ⟨i, hi⟩ := c.mem_range_vertex_iff.mpr (.inr (.inr ⟨v, hv, rfl⟩))
  rw [(edgeIdx_and_neighbors_of_vertex_eq hi).2.2.1, hi]

/-- Left endpoint of `c.rightEdgeIdx v` is $v$ for every $v \in c$. -/
@[simp] theorem vertex_rightEdgeIdx_castSucc {c : IdealSet} {v : PosRatPair} (hv : v ∈ c) :
    c.vertex (c.rightEdgeIdx v).castSucc = (v : FareyVertex) := by
  obtain ⟨i, hi⟩ := c.mem_range_vertex_iff.mpr (.inr (.inr ⟨v, hv, rfl⟩))
  rw [(edgeIdx_and_neighbors_of_vertex_eq hi).2.2.2.1, hi]

/-- Injectivity of `leftEdgeIdx` on `c.carrier`. -/
theorem leftEdgeIdx_injOn (c : IdealSet) {v₁ v₂ : PosRatPair} (hv₁ : v₁ ∈ c) (hv₂ : v₂ ∈ c)
    (h : c.leftEdgeIdx v₁ = c.leftEdgeIdx v₂) : v₁ = v₂ := by
  apply PosRatPair.toVertex_injective
  rw [← vertex_leftEdgeIdx_succ hv₁, ← vertex_leftEdgeIdx_succ hv₂, h]

/-- Injectivity of `rightEdgeIdx` on `c.carrier`. -/
theorem rightEdgeIdx_injOn (c : IdealSet) {v₁ v₂ : PosRatPair} (hv₁ : v₁ ∈ c) (hv₂ : v₂ ∈ c)
    (h : c.rightEdgeIdx v₁ = c.rightEdgeIdx v₂) : v₁ = v₂ := by
  apply PosRatPair.toVertex_injective
  rw [← vertex_rightEdgeIdx_castSucc hv₁, ← vertex_rightEdgeIdx_castSucc hv₂, h]

/-- For $v \in c$, `c.rightEdgeIdx v` is strictly positive (never the leftmost edge $0$). -/
theorem rightEdgeIdx_ne_zero {c : IdealSet} {v : PosRatPair} (hv : v ∈ c) :
    c.rightEdgeIdx v ≠ ⟨0, c.one_le_m⟩ := by
  intro h
  have hvtx := vertex_rightEdgeIdx_castSucc hv
  rw [h, show (⟨0, c.one_le_m⟩ : Fin c.m).castSucc = 0 from rfl, c.vertex_zero] at hvtx
  exact PosRatPair.toVertex_ne_zero v hvtx.symm

/-- For $v \in c$, `c.leftEdgeIdx v` is never `c.lastEdgeIdx`. -/
theorem leftEdgeIdx_ne_lastEdgeIdx {c : IdealSet} {v : PosRatPair} (hv : v ∈ c) :
    c.leftEdgeIdx v ≠ c.lastEdgeIdx := by
  intro h
  have hvtx := vertex_leftEdgeIdx_succ hv
  rw [h, vertex_lastEdgeIdx_succ] at hvtx
  exact PosRatPair.toVertex_ne_infty v hvtx.symm

end IdealSet

/-! ### Part 2: Explicit Boundary-Fin Vector and Layer Factorization (Theorem 2) -/

private lemma carrier_linearCoronaIter_succ_subset {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (R : ℝ)
    (k : ℕ) :
    (linearCoronaIter hα hβ R (k + 1)).1.carrier ⊆ (linearCoronaIter hα hβ R k).1.carrier := by
  intro v hv
  rw [IdealSet.mem_carrier] at hv ⊢
  rw [linearCoronaIter_succ] at hv
  have hphi : v ∈ (linearCoronaIter hα hβ R k).1.Phi :=
    (IdealSet.mem_phiIdeal
      (IdealSet.isCorona_isStarSet (linearCoronaIter hα hβ R k).2)).mp hv
  exact (IdealSet.mem_Phi.mp hphi).1

private lemma nonempty_pred_of_nonempty_linearCoronaIter {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {R : ℝ} {n : ℕ} (hn : 1 ≤ n) (hb : (linearCoronaIter hα hβ R n).1.carrier.Nonempty) :
    (linearCoronaIter hα hβ R (n - 1)).1.carrier.Nonempty := by
  obtain ⟨v, hv⟩ := hb
  refine ⟨v, carrier_linearCoronaIter_succ_subset hα hβ R (n - 1) ?_⟩
  rwa [show n - 1 + 1 = n by omega]

/-- Positive-fin coefficient $\lambda_{c_i}^+ \le 0$ on $[c_i, c_{i+1}]$ around an interior local
minimum $v = c_i \in \Phi^{n+1} c_R^{(\alpha, \beta)}$ (Theorem 2,
`fib.tex:3427--3436`). -/
noncomputable def linearLambdaPos (α β R : ℝ) (n : ℕ) (b : IdealSet) (v : PosRatPair) : ℤ :=
  if (Nat.fib (n + 2) : ℝ) * linearNorm α β v +
      (Nat.fib (n + 1) : ℝ) * vertexLinearNorm α β (b.nextVertex v) ≤ R then
    -(⌊R / ((Nat.fib (n + 1) : ℝ) * linearNorm α β v) -
          vertexLinearNorm α β v.upperVertex / linearNorm α β v -
          (Nat.fib n : ℝ) / (Nat.fib (n + 1) : ℝ)⌋ -
        ⌊R / ((Nat.fib (n + 2) : ℝ) * linearNorm α β v) -
          vertexLinearNorm α β v.upperVertex / linearNorm α β v -
          (Nat.fib (n + 1) : ℝ) / (Nat.fib (n + 2) : ℝ)⌋ - 1)
  else 0

/-- Negative-fin coefficient $\lambda_{c_i}^- \ge 0$ on $[c_{i-1}, c_i]$ around an interior local
minimum $v = c_i \in \Phi^{n+1} c_R^{(\alpha, \beta)}$ (Theorem 2,
`fib.tex:3437--3444`). -/
noncomputable def linearLambdaNeg (α β R : ℝ) (n : ℕ) (b : IdealSet) (v : PosRatPair) : ℤ :=
  if (Nat.fib (n + 2) : ℝ) * linearNorm α β v +
      (Nat.fib (n + 1) : ℝ) * vertexLinearNorm α β (b.prevVertex v) ≤ R then
    ⌊R / ((Nat.fib (n + 1) : ℝ) * linearNorm α β v) -
        vertexLinearNorm α β v.lowerVertex / linearNorm α β v -
        (Nat.fib n : ℝ) / (Nat.fib (n + 1) : ℝ)⌋ -
      ⌊R / ((Nat.fib (n + 2) : ℝ) * linearNorm α β v) -
        vertexLinearNorm α β v.lowerVertex / linearNorm α β v -
        (Nat.fib (n + 1) : ℝ) / (Nat.fib (n + 2) : ℝ)⌋ - 1
  else 0

/-- Left-extreme positive-fin coefficient $\lambda_{\underline{0}}^+ \le 0$ on
$[\underline{0}, c_1]$ given by the printed two-floor difference in Theorem 2
(`fib.tex:3446--3455`). -/
noncomputable def linearLambdaZeroPos (α β R : ℝ) (n : ℕ) (b : IdealSet) : ℤ :=
  let c₁ := b.vertex (⟨0, b.one_le_m⟩ : Fin b.m).succ
  if (Nat.fib (n + 2) : ℝ) * α + (Nat.fib (n + 1) : ℝ) * vertexLinearNorm α β c₁ ≤ R then
    -(⌊R / ((Nat.fib (n + 1) : ℝ) * α) - β / α - (Nat.fib n : ℝ) / (Nat.fib (n + 1) : ℝ)⌋ -
        ⌊R / ((Nat.fib (n + 2) : ℝ) * α) - β / α -
          (Nat.fib (n + 1) : ℝ) / (Nat.fib (n + 2) : ℝ)⌋ - 1)
  else 0

/-- Right-extreme negative-fin coefficient $\lambda_{\underline{\infty}}^- \ge 0$ on
$[c_{m-1}, \underline{\infty}]$ given by the printed two-floor difference in Theorem 2
(`fib.tex:3457--3466`). -/
noncomputable def linearLambdaInftyNeg (α β R : ℝ) (n : ℕ) (b : IdealSet) : ℤ :=
  let cm₁ := b.vertex b.lastEdgeIdx.castSucc
  if (Nat.fib (n + 2) : ℝ) * β + (Nat.fib (n + 1) : ℝ) * vertexLinearNorm α β cm₁ ≤ R then
    ⌊R / ((Nat.fib (n + 1) : ℝ) * β) - α / β - (Nat.fib n : ℝ) / (Nat.fib (n + 1) : ℝ)⌋ -
      ⌊R / ((Nat.fib (n + 2) : ℝ) * β) - α / β -
        (Nat.fib (n + 1) : ℝ) / (Nat.fib (n + 2) : ℝ)⌋ - 1
  else 0

/-- Complete boundary-fin vector $\lambda_R^n \in \mathbb{Z}\partial\Phi^n c_R^{(\alpha, \beta)}$
assembled from Theorem 2 (`fib.tex:3422--3426`). -/
noncomputable def linearLambdaVec {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (R : ℝ) (n : ℕ) :
    Fin (linearCoronaIter hα hβ R n).1.m → ℤ :=
  let b := (linearCoronaIter hα hβ R n).1
  Pi.single b.lastEdgeIdx (linearLambdaInftyNeg α β R n b) +
    (∑ v ∈ (linearCoronaIter hα hβ R (n + 1)).1.carrier,
      (Pi.single (b.rightEdgeIdx v) (linearLambdaPos α β R n b v) +
        Pi.single (b.leftEdgeIdx v) (linearLambdaNeg α β R n b v))) +
    Pi.single ⟨0, b.one_le_m⟩ (linearLambdaZeroPos α β R n b)

/-- Definitional unfolding of `linearLambdaVec`. -/
theorem linearLambdaVec_def {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (R : ℝ) (n : ℕ) :
    linearLambdaVec hα hβ R n =
      let b := (linearCoronaIter hα hβ R n).1
      Pi.single b.lastEdgeIdx (linearLambdaInftyNeg α β R n b) +
        (∑ v ∈ (linearCoronaIter hα hβ R (n + 1)).1.carrier,
          (Pi.single (b.rightEdgeIdx v) (linearLambdaPos α β R n b v) +
            Pi.single (b.leftEdgeIdx v) (linearLambdaNeg α β R n b v))) +
        Pi.single ⟨0, b.one_le_m⟩ (linearLambdaZeroPos α β R n b) := by rfl

private lemma linearLambdaPos_eq_ite_dnaEntry {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) {R : ℝ} {n : ℕ}
    (hn : 1 ≤ n) (hne : (linearCoronaIter hα hβ R (n - 1)).1.carrier.Nonempty) {v : PosRatPair}
    (hv : v ∈ (linearCoronaIter hα hβ R n).1) :
    let b := (linearCoronaIter hα hβ R n).1
    let r := b.rightEdgeIdx v
    linearLambdaPos α β R n b v =
      if linearDnaEntry hα hβ R hn r < 0 then linearDnaEntry hα hβ R hn r else 0 := by
  let b := (linearCoronaIter hα hβ R n).1
  let r := b.rightEdgeIdx v
  have ha : b.vertex r.castSucc = (v : FareyVertex) := b.vertex_rightEdgeIdx_castSucc hv
  have hd : b.vertex r.succ = b.nextVertex v := rfl
  have hneg_iff := (dnaLayer_neg_iff hα hβ hn hne r).2
  rw [ha, vertexLinearNorm_coe_eq, hd] at hneg_iff
  dsimp only [linearLambdaPos]
  by_cases hlt : linearDnaEntry hα hβ R hn r < 0
  · rw [ite_eq_left (hneg_iff.mp hlt), ite_eq_left hlt]
    have hr0 : 0 < r.1 := Nat.pos_of_ne_zero fun h0 ↦
      b.rightEdgeIdx_ne_zero hv (Fin.ext h0)
    have hk₀ : 0 < (b.isFareyEdge_vertex r).posFinOffset :=
      Nat.lt_of_lt_of_le Nat.zero_lt_one
        ((posFin_nonzero_properties hα hβ hn hne r hlt).1 (.inl hr0)).1
    have hf3 := (abs_dnaLayer_eq_floor_posFin hα hβ hn hne r hlt.le).2.2 hk₀
    rw [ha, FareyVertex.extUpper_coe, vertexLinearNorm_coe_eq] at hf3
    rw [← hf3, abs_of_neg hlt, neg_neg]
  · rw [ite_eq_right (mt hneg_iff.mpr hlt), ite_eq_right hlt]

private lemma linearLambdaNeg_eq_ite_dnaEntry {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) {R : ℝ} {n : ℕ}
    (hn : 1 ≤ n) (hne : (linearCoronaIter hα hβ R (n - 1)).1.carrier.Nonempty) {v : PosRatPair}
    (hv : v ∈ (linearCoronaIter hα hβ R n).1) :
    let b := (linearCoronaIter hα hβ R n).1
    let r := b.leftEdgeIdx v
    linearLambdaNeg α β R n b v =
      if 0 < linearDnaEntry hα hβ R hn r then linearDnaEntry hα hβ R hn r else 0 := by
  let b := (linearCoronaIter hα hβ R n).1
  let r := b.leftEdgeIdx v
  have hd : b.vertex r.succ = (v : FareyVertex) := b.vertex_leftEdgeIdx_succ hv
  have ha : b.vertex r.castSucc = b.prevVertex v := rfl
  have hpos_iff := (dnaLayer_pos_iff hα hβ hn hne r).2
  rw [hd, vertexLinearNorm_coe_eq, ha] at hpos_iff
  dsimp only [linearLambdaNeg]
  by_cases hgt : 0 < linearDnaEntry hα hβ R hn r
  · rw [ite_eq_left (hpos_iff.mp hgt), ite_eq_left hgt]
    have hrm : r.1 + 1 < b.m := by
      have hne_last := b.leftEdgeIdx_ne_lastEdgeIdx hv
      have hr2 := r.2
      have : r.1 ≠ b.m - 1 := fun h ↦ hne_last (Fin.ext h)
      omega
    have hk₀ : 0 < (b.isFareyEdge_vertex r).negFinOffset :=
      Nat.lt_of_lt_of_le Nat.zero_lt_one
        ((negFin_nonzero_properties hα hβ hn hne r hgt).1 (.inl hrm)).1
    have hf3 := (dnaLayer_eq_floor_negFin hα hβ hn hne r hgt.le).2.2 hk₀
    rw [hd, FareyVertex.extLower_coe, vertexLinearNorm_coe_eq] at hf3
    exact hf3.symm
  · rw [ite_eq_right (mt hpos_iff.mpr hgt), ite_eq_right hgt]

private lemma linearLambdaZeroPos_eq_ite_dnaEntry {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) {R : ℝ}
    {n : ℕ} (hn : 1 ≤ n) (hb_ne : (linearCoronaIter hα hβ R n).1.carrier.Nonempty) :
    let b := (linearCoronaIter hα hβ R n).1
    let r0 : Fin b.m := ⟨0, b.one_le_m⟩
    linearLambdaZeroPos α β R n b =
      if linearDnaEntry hα hβ R hn r0 < 0 then linearDnaEntry hα hβ R hn r0 else 0 := by
  have hne := nonempty_pred_of_nonempty_linearCoronaIter hα hβ hn hb_ne
  let b := (linearCoronaIter hα hβ R n).1
  let r0 : Fin b.m := ⟨0, b.one_le_m⟩
  have ha0 : b.vertex r0.castSucc = FareyVertex.zero := b.vertex_zero
  have hneg_iff := (dnaLayer_neg_iff hα hβ hn hne r0).2
  rw [ha0, vertexLinearNorm_zero_eq] at hneg_iff
  dsimp only [linearLambdaZeroPos]
  by_cases hlt : linearDnaEntry hα hβ R hn r0 < 0
  · rw [ite_eq_left (hneg_iff.mp hlt), ite_eq_left hlt]
    have hk₀ : 0 < (b.isFareyEdge_vertex r0).posFinOffset :=
      Nat.lt_of_lt_of_le Nat.zero_lt_one
        ((posFin_nonzero_properties hα hβ hn hne r0 hlt).1 (.inr hb_ne)).1
    have hf3 := (abs_dnaLayer_eq_floor_posFin hα hβ hn hne r0 hlt.le).2.2 hk₀
    rw [ha0, FareyVertex.extUpper_zero, vertexLinearNorm_zero_eq, vertexLinearNorm_infty_eq] at hf3
    rw [← hf3, abs_of_neg hlt, neg_neg]
  · rw [ite_eq_right (mt hneg_iff.mpr hlt), ite_eq_right hlt]

private lemma linearLambdaInftyNeg_eq_ite_dnaEntry {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) {R : ℝ}
    {n : ℕ} (hn : 1 ≤ n) (hb_ne : (linearCoronaIter hα hβ R n).1.carrier.Nonempty) :
    let b := (linearCoronaIter hα hβ R n).1
    linearLambdaInftyNeg α β R n b =
      if 0 < linearDnaEntry hα hβ R hn b.lastEdgeIdx then
        linearDnaEntry hα hβ R hn b.lastEdgeIdx
      else 0 := by
  have hne := nonempty_pred_of_nonempty_linearCoronaIter hα hβ hn hb_ne
  let b := (linearCoronaIter hα hβ R n).1
  let rl := b.lastEdgeIdx
  have hdl : b.vertex rl.succ = FareyVertex.infty := b.vertex_lastEdgeIdx_succ
  have hpos_iff := (dnaLayer_pos_iff hα hβ hn hne rl).2
  rw [hdl, vertexLinearNorm_infty_eq] at hpos_iff
  dsimp only [linearLambdaInftyNeg]
  by_cases hgt : 0 < linearDnaEntry hα hβ R hn rl
  · rw [ite_eq_left (hpos_iff.mp hgt), ite_eq_left hgt]
    have hk₀ : 0 < (b.isFareyEdge_vertex rl).negFinOffset :=
      Nat.lt_of_lt_of_le Nat.zero_lt_one
        ((negFin_nonzero_properties hα hβ hn hne rl hgt).1 (.inr hb_ne)).1
    have hf3 := (dnaLayer_eq_floor_negFin hα hβ hn hne rl hgt.le).2.2 hk₀
    rw [hdl, FareyVertex.extLower_infty, vertexLinearNorm_infty_eq, vertexLinearNorm_zero_eq] at hf3
    exact hf3.symm
  · rw [ite_eq_right (mt hpos_iff.mpr hgt), ite_eq_right hgt]

/-- Sign and magnitude formulas for $\lambda_{c_i}^+$ and $\lambda_{c_i}^-$ around
$v \in \Phi^{n+1} c_R^{(\alpha, \beta)}$ (Theorem 2, `fib.tex:3427--3444`). -/
theorem linearLambdaPos_and_Neg_sign_abs {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) {R : ℝ} {n : ℕ}
    (hn : 1 ≤ n) {v : PosRatPair} (hv : v ∈ (linearCoronaIter hα hβ R (n + 1)).1) :
    let b := (linearCoronaIter hα hβ R n).1
    linearLambdaPos α β R n b v ≤ 0 ∧
      |linearLambdaPos α β R n b v| =
        (if (Nat.fib (n + 2) : ℝ) * linearNorm α β v +
            (Nat.fib (n + 1) : ℝ) * vertexLinearNorm α β (b.nextVertex v) ≤ R then
          ⌊R / ((Nat.fib (n + 1) : ℝ) * linearNorm α β v) -
              vertexLinearNorm α β v.upperVertex / linearNorm α β v -
              (Nat.fib n : ℝ) / (Nat.fib (n + 1) : ℝ)⌋ -
            ⌊R / ((Nat.fib (n + 2) : ℝ) * linearNorm α β v) -
              vertexLinearNorm α β v.upperVertex / linearNorm α β v -
              (Nat.fib (n + 1) : ℝ) / (Nat.fib (n + 2) : ℝ)⌋ - 1
        else 0) ∧
      0 ≤ linearLambdaNeg α β R n b v := by
  have hvb : v ∈ (linearCoronaIter hα hβ R n).1 := by
    rw [← IdealSet.mem_carrier] at hv ⊢
    exact carrier_linearCoronaIter_succ_subset hα hβ R n hv
  have hne := nonempty_pred_of_nonempty_linearCoronaIter hα hβ hn
    ⟨v, IdealSet.mem_carrier.mpr hvb⟩
  have hp := linearLambdaPos_eq_ite_dnaEntry hα hβ hn hne hvb
  have hq := linearLambdaNeg_eq_ite_dnaEntry hα hβ hn hne hvb
  dsimp only at hp hq ⊢
  have hnonpos : linearLambdaPos α β R n (linearCoronaIter hα hβ R n).1 v ≤ 0 := by
    rw [hp]; split_ifs <;> omega
  refine ⟨hnonpos, ?_, by rw [hq]; split_ifs <;> omega⟩
  rw [abs_of_nonpos hnonpos]; dsimp only [linearLambdaPos]; split_ifs <;> ring

/-- Sign and magnitude formulas for $\lambda_{\underline{0}}^+$ and
$\lambda_{\underline{\infty}}^-$ when $\Phi^n c_R^{(\alpha, \beta)} \ne \emptyset$
(Theorem 2, `fib.tex:3446--3466`). -/
theorem linearLambdaExtreme_sign_abs {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) {R : ℝ} {n : ℕ}
    (hn : 1 ≤ n) (hb_ne : (linearCoronaIter hα hβ R n).1.carrier.Nonempty) :
    let b := (linearCoronaIter hα hβ R n).1
    let c₁ := b.vertex (⟨0, b.one_le_m⟩ : Fin b.m).succ
    linearLambdaZeroPos α β R n b ≤ 0 ∧
      |linearLambdaZeroPos α β R n b| =
        (if (Nat.fib (n + 2) : ℝ) * α + (Nat.fib (n + 1) : ℝ) * vertexLinearNorm α β c₁ ≤ R then
          ⌊R / ((Nat.fib (n + 1) : ℝ) * α) - β / α -
              (Nat.fib n : ℝ) / (Nat.fib (n + 1) : ℝ)⌋ -
            ⌊R / ((Nat.fib (n + 2) : ℝ) * α) - β / α -
              (Nat.fib (n + 1) : ℝ) / (Nat.fib (n + 2) : ℝ)⌋ - 1
        else 0) ∧
      0 ≤ linearLambdaInftyNeg α β R n b := by
  have hz := linearLambdaZeroPos_eq_ite_dnaEntry hα hβ hn hb_ne
  have hi := linearLambdaInftyNeg_eq_ite_dnaEntry hα hβ hn hb_ne
  dsimp only at hz hi ⊢
  have hnonpos : linearLambdaZeroPos α β R n (linearCoronaIter hα hβ R n).1 ≤ 0 := by
    rw [hz]; split_ifs <;> omega
  refine ⟨hnonpos, ?_, by rw [hi]; split_ifs <;> omega⟩
  rw [abs_of_nonpos hnonpos]; dsimp only [linearLambdaZeroPos]; split_ifs <;> ring

/-- Identification of the $n$-th DNA layer vector $\lambda_R^n$ of $c_R^{(\alpha, \beta)}$ with the
explicit boundary-fin formula `linearLambdaVec` whenever $\Phi^n c_R^{(\alpha, \beta)} \ne
\emptyset$ (Theorem 2, `fib.tex:3406--3470`). -/
theorem dnaLayer_eq_linearLambdaVec {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) {R : ℝ} {n : ℕ}
    (hn : 1 ≤ n) (hb_ne : (linearCoronaIter hα hβ R n).1.carrier.Nonempty) :
    linearDnaEntry hα hβ R hn = linearLambdaVec hα hβ R n := by
  have hne := nonempty_pred_of_nonempty_linearCoronaIter hα hβ hn hb_ne
  let b := (linearCoronaIter hα hβ R n).1
  let S := (linearCoronaIter hα hβ R (n + 1)).1.carrier
  have hS_sub : S ⊆ b.carrier := carrier_linearCoronaIter_succ_subset hα hβ R n
  funext r
  rw [linearLambdaVec_def]
  simp only [Pi.add_apply, Finset.sum_apply, Finset.sum_add_distrib]
  have hpos_part :
      (Pi.single (M := fun _ ↦ ℤ) ⟨0, b.one_le_m⟩ (linearLambdaZeroPos α β R n b)) r +
          ∑ v ∈ S, (Pi.single (M := fun _ ↦ ℤ) (b.rightEdgeIdx v)
            (linearLambdaPos α β R n b v)) r =
        if linearDnaEntry hα hβ R hn r < 0 then linearDnaEntry hα hβ R hn r else 0 := by
    by_cases hr0 : r.1 = 0
    · have hr_eq : r = ⟨0, b.one_le_m⟩ := Fin.ext hr0
      have hsum0 : ∑ v ∈ S,
          (Pi.single (M := fun _ ↦ ℤ) (b.rightEdgeIdx v) (linearLambdaPos α β R n b v)) r = 0 :=
        Finset.sum_eq_zero fun v hv ↦ Pi.single_eq_of_ne
          (hr_eq ▸ (b.rightEdgeIdx_ne_zero (IdealSet.mem_carrier.mp (hS_sub hv))).symm) _
      rw [hsum0, add_zero, hr_eq, Pi.single_eq_same]
      exact linearLambdaZeroPos_eq_ite_dnaEntry hα hβ hn hb_ne
    · have hr_ne : r ≠ ⟨0, b.one_le_m⟩ := fun h ↦ hr0 (congrArg Fin.val h)
      rw [Pi.single_eq_of_ne hr_ne, zero_add]
      obtain ⟨u, hub, hu_eq⟩ := b.vertex_posRat_of_interior (i := r.castSucc)
        (Nat.pos_of_ne_zero hr0) r.2
      have hur : b.rightEdgeIdx u = r :=
        Fin.ext (b.edgeIdx_and_neighbors_of_vertex_eq hu_eq.symm).2.1
      by_cases huS : u ∈ S
      · rw [Finset.sum_eq_single u
          (fun v hv hvu ↦ Pi.single_eq_of_ne
            (fun hrv ↦ hvu (b.rightEdgeIdx_injOn (IdealSet.mem_carrier.mp (hS_sub hv)) hub
              (hrv.symm.trans hur.symm))) _)
          (fun hnot ↦ absurd huS hnot), hur, Pi.single_eq_same]
        have hp := linearLambdaPos_eq_ite_dnaEntry hα hβ hn hne hub
        dsimp only at hp; rwa [hur] at hp
      · have hsum0 : ∑ v ∈ S,
            (Pi.single (M := fun _ ↦ ℤ) (b.rightEdgeIdx v) (linearLambdaPos α β R n b v)) r = 0 :=
          Finset.sum_eq_zero fun v hv ↦ Pi.single_eq_of_ne
            (fun hrv ↦ huS (b.rightEdgeIdx_injOn (IdealSet.mem_carrier.mp (hS_sub hv)) hub
              (hrv.symm.trans hur.symm) ▸ hv)) _
        have hnot_lt : ¬ linearDnaEntry hα hβ R hn r < 0 := fun hlt ↦
          huS (IdealSet.mem_carrier.mpr
            ((posFin_nonzero_properties hα hβ hn hne r hlt).2 u hu_eq.symm).1)
        rw [hsum0, ite_eq_right hnot_lt]
  have hneg_part :
      (Pi.single (M := fun _ ↦ ℤ) b.lastEdgeIdx (linearLambdaInftyNeg α β R n b)) r +
          ∑ v ∈ S, (Pi.single (M := fun _ ↦ ℤ) (b.leftEdgeIdx v)
            (linearLambdaNeg α β R n b v)) r =
        if 0 < linearDnaEntry hα hβ R hn r then linearDnaEntry hα hβ R hn r else 0 := by
    by_cases hrl : r = b.lastEdgeIdx
    · have hsum0 : ∑ v ∈ S,
          (Pi.single (M := fun _ ↦ ℤ) (b.leftEdgeIdx v) (linearLambdaNeg α β R n b v)) r = 0 :=
        Finset.sum_eq_zero fun v hv ↦ Pi.single_eq_of_ne
          (hrl ▸ (b.leftEdgeIdx_ne_lastEdgeIdx (IdealSet.mem_carrier.mp (hS_sub hv))).symm) _
      rw [hsum0, add_zero, hrl, Pi.single_eq_same]
      exact linearLambdaInftyNeg_eq_ite_dnaEntry hα hβ hn hb_ne
    · rw [Pi.single_eq_of_ne hrl, zero_add]
      have hrm : r.1 + 1 < b.m := by
        have hr2 : r.1 < b.m := r.2
        have hne_m : r.1 ≠ b.m - 1 := fun h ↦ hrl (Fin.ext h)
        omega
      obtain ⟨w, hwb, hw_eq⟩ := b.vertex_posRat_of_interior (i := r.succ) (Nat.succ_pos r.1) hrm
      have hwr : b.leftEdgeIdx w = r :=
        Fin.ext (by have := (b.edgeIdx_and_neighbors_of_vertex_eq hw_eq.symm).1; simpa using this)
      by_cases hwS : w ∈ S
      · rw [Finset.sum_eq_single w
          (fun v hv hvw ↦ Pi.single_eq_of_ne
            (fun hrv ↦ hvw (b.leftEdgeIdx_injOn (IdealSet.mem_carrier.mp (hS_sub hv)) hwb
              (hrv.symm.trans hwr.symm))) _)
          (fun hnot ↦ absurd hwS hnot), hwr, Pi.single_eq_same]
        have hq := linearLambdaNeg_eq_ite_dnaEntry hα hβ hn hne hwb
        dsimp only at hq; rwa [hwr] at hq
      · have hsum0 : ∑ v ∈ S,
            (Pi.single (M := fun _ ↦ ℤ) (b.leftEdgeIdx v) (linearLambdaNeg α β R n b v)) r = 0 :=
          Finset.sum_eq_zero fun v hv ↦ Pi.single_eq_of_ne
            (fun hrv ↦ hwS (b.leftEdgeIdx_injOn (IdealSet.mem_carrier.mp (hS_sub hv)) hwb
              (hrv.symm.trans hwr.symm) ▸ hv)) _
        have hnot_gt : ¬ 0 < linearDnaEntry hα hβ R hn r := fun hgt ↦
          hwS (IdealSet.mem_carrier.mpr
            ((negFin_nonzero_properties hα hβ hn hne r hgt).2 w hw_eq.symm).1)
        rw [hsum0, ite_eq_right hnot_gt]
  have hrearr :
      (Pi.single (M := fun _ ↦ ℤ) b.lastEdgeIdx (linearLambdaInftyNeg α β R n b)) r +
          ((∑ v ∈ S, (Pi.single (M := fun _ ↦ ℤ) (b.rightEdgeIdx v)
              (linearLambdaPos α β R n b v)) r) +
            ∑ v ∈ S, (Pi.single (M := fun _ ↦ ℤ) (b.leftEdgeIdx v)
              (linearLambdaNeg α β R n b v)) r) +
          (Pi.single (M := fun _ ↦ ℤ) ⟨0, b.one_le_m⟩ (linearLambdaZeroPos α β R n b)) r =
        ((Pi.single (M := fun _ ↦ ℤ) ⟨0, b.one_le_m⟩ (linearLambdaZeroPos α β R n b)) r +
            ∑ v ∈ S, (Pi.single (M := fun _ ↦ ℤ) (b.rightEdgeIdx v)
              (linearLambdaPos α β R n b v)) r) +
          ((Pi.single (M := fun _ ↦ ℤ) b.lastEdgeIdx (linearLambdaInftyNeg α β R n b)) r +
            ∑ v ∈ S, (Pi.single (M := fun _ ↦ ℤ) (b.leftEdgeIdx v)
              (linearLambdaNeg α β R n b v)) r) := by ring
  rw [hrearr, hpos_part, hneg_part]
  split_ifs <;> omega

/-- Layerwise corona factorization $\Phi^{n-1} c_R^{(\alpha, \beta)} = \Phi^n c_R^{(\alpha, \beta)}
\circ \lambda_R^n$ for $\alpha, \beta > 0$, $n \ge 1$, and nonempty
$\Phi^n c_R^{(\alpha, \beta)}$ (Theorem 2, `fib.tex:3411--3412`). -/
theorem linearCoronaIter_eq_compVecCorona_linearLambdaVec {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {R : ℝ} {n : ℕ} (hn : 1 ≤ n) (hb_ne : (linearCoronaIter hα hβ R n).1.carrier.Nonempty) :
    linearCoronaIter hα hβ R (n - 1) =
      IdealSet.compVecCorona (linearCoronaIter hα hβ R n) (linearLambdaVec hα hβ R n) := by
  rw [← dnaLayer_eq_linearLambdaVec hα hβ hn hb_ne]
  exact linearCoronaIter_pred_eq_compVecCorona hα hβ hn
    (nonempty_pred_of_nonempty_linearCoronaIter hα hβ hn hb_ne)

/-! ### Part 3: Truncated Floor, Top-Layer Extension, and Repaired Corollary -/

/-- Nonnegative floor $\lfloor x \rfloor_+ := \max\{0, \lfloor x \rfloor\} \in \mathbb{N}$
(Corollary, `fib.tex:3477`). -/
noncomputable def floorPos (x : ℝ) : ℕ :=
  Int.toNat ⌊x⌋

/-- Definitional unfolding of `floorPos`. -/
theorem floorPos_def (x : ℝ) : floorPos x = Int.toNat ⌊x⌋ := by rfl

/-- Integer coercion of `floorPos` equals $\max(0, \lfloor x \rfloor)$. -/
@[simp] theorem coe_floorPos (x : ℝ) : (floorPos x : ℤ) = max 0 ⌊x⌋ := by
  rw [floorPos_def, Int.toNat_eq_max, max_comm]

/-- `floorPos x = 0` holds if and only if $x < 1$. -/
@[simp] theorem floorPos_eq_zero_iff (x : ℝ) : floorPos x = 0 ↔ x < 1 := by
  rw [floorPos_def, Int.toNat_eq_zero]
  exact ⟨fun h ↦ by
    by_contra hge; push Not at hge
    have : (1 : ℤ) ≤ ⌊x⌋ := Int.le_floor.mpr (by exact_mod_cast hge)
    omega, fun h ↦ by
    have : ⌊x⌋ < (1 : ℤ) := Int.floor_lt.mpr (by exact_mod_cast h)
    omega⟩

/-- For $x \ge 1$, `(floorPos x : ℤ)` equals $\lfloor x \rfloor$. -/
theorem coe_floorPos_of_one_le {x : ℝ} (hx : 1 ≤ x) : (floorPos x : ℤ) = ⌊x⌋ := by
  rw [coe_floorPos, max_eq_right]
  exact le_trans (by omega : (0 : ℤ) ≤ 1) (Int.le_floor.mpr (by exact_mod_cast hx))

/-- Boundary-fin vector using the single-floor formulas from (9.6)--(9.7) on
the two extreme edges, valid for all $n \ge 1$ with $\Phi^{n-1} c_R^{(\alpha, \beta)} \ne
\emptyset$ (including the top layer $\Phi^n c_R^{(\alpha, \beta)} = \emptyset$). -/
noncomputable def linearLambdaAllVec {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (R : ℝ) (n : ℕ) :
    Fin (linearCoronaIter hα hβ R n).1.m → ℤ :=
  let b := (linearCoronaIter hα hβ R n).1
  let c₁ := b.vertex (⟨0, b.one_le_m⟩ : Fin b.m).succ
  let cm₁ := b.vertex b.lastEdgeIdx.castSucc
  Pi.single b.lastEdgeIdx
      (floorPos (R / ((Nat.fib (n + 1) : ℝ) * β) -
        vertexLinearNorm α β cm₁ / β - (Nat.fib n : ℝ) / (Nat.fib (n + 1) : ℝ)) : ℤ) +
    (∑ v ∈ (linearCoronaIter hα hβ R (n + 1)).1.carrier,
      (Pi.single (b.rightEdgeIdx v) (linearLambdaPos α β R n b v) +
        Pi.single (b.leftEdgeIdx v) (linearLambdaNeg α β R n b v))) +
    Pi.single ⟨0, b.one_le_m⟩
      (-(floorPos (R / ((Nat.fib (n + 1) : ℝ) * α) -
        vertexLinearNorm α β c₁ / α - (Nat.fib n : ℝ) / (Nat.fib (n + 1) : ℝ)) : ℤ))

private lemma floorPos_posFin_edge {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) {R : ℝ} {n : ℕ}
    (hn : 1 ≤ n) (hne : (linearCoronaIter hα hβ R (n - 1)).1.carrier.Nonempty)
    (r : Fin (linearCoronaIter hα hβ R n).1.m) :
    let b := (linearCoronaIter hα hβ R n).1
    let a := b.vertex r.castSucc
    let d := b.vertex r.succ
    floorPos (R / ((Nat.fib (n + 1) : ℝ) * vertexLinearNorm α β a) -
        vertexLinearNorm α β d / vertexLinearNorm α β a -
        (Nat.fib n : ℝ) / (Nat.fib (n + 1) : ℝ)) =
      if linearDnaEntry hα hβ R hn r < 0 then (linearDnaEntry hα hβ R hn r).natAbs else 0 := by
  dsimp only
  set a := (linearCoronaIter hα hβ R n).1.vertex r.castSucc
  set d := (linearCoronaIter hα hβ R n).1.vertex r.succ
  have ha_pos := vertexLinearNorm_pos hα hβ a
  have hf1_pos : (0 : ℝ) < (Nat.fib (n + 1) : ℝ) := by
    exact_mod_cast Nat.fib_pos.mpr (Nat.succ_pos n)
  have hsplit : R / ((Nat.fib (n + 1) : ℝ) * vertexLinearNorm α β a) -
        vertexLinearNorm α β d / vertexLinearNorm α β a -
        (Nat.fib n : ℝ) / (Nat.fib (n + 1) : ℝ) =
      (R - (Nat.fib (n + 1) : ℝ) * vertexLinearNorm α β d -
        (Nat.fib n : ℝ) * vertexLinearNorm α β a) /
        ((Nat.fib (n + 1) : ℝ) * vertexLinearNorm α β a) := by
    field_simp [ha_pos.ne', hf1_pos.ne']
  rw [hsplit]
  by_cases hlt : linearDnaEntry hα hβ R hn r < 0
  · rw [ite_eq_left hlt]
    have hge1 := (dnaLayer_neg_iff hα hβ hn hne r).1.mp hlt
    have hf1 := (abs_dnaLayer_eq_floor_posFin hα hβ hn hne r hlt.le).1
    apply Int.ofNat_inj.mp
    rw [coe_floorPos_of_one_le hge1, ← hf1, Int.abs_eq_natAbs]
  · rw [ite_eq_right hlt, floorPos_eq_zero_iff]
    exact lt_of_not_ge (mt (dnaLayer_neg_iff hα hβ hn hne r).1.mpr hlt)

private lemma floorPos_negFin_edge {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) {R : ℝ} {n : ℕ}
    (hn : 1 ≤ n) (hne : (linearCoronaIter hα hβ R (n - 1)).1.carrier.Nonempty)
    (r : Fin (linearCoronaIter hα hβ R n).1.m) :
    let b := (linearCoronaIter hα hβ R n).1
    let a := b.vertex r.castSucc
    let d := b.vertex r.succ
    floorPos (R / ((Nat.fib (n + 1) : ℝ) * vertexLinearNorm α β d) -
        vertexLinearNorm α β a / vertexLinearNorm α β d -
        (Nat.fib n : ℝ) / (Nat.fib (n + 1) : ℝ)) =
      if 0 < linearDnaEntry hα hβ R hn r then (linearDnaEntry hα hβ R hn r).natAbs else 0 := by
  dsimp only
  set a := (linearCoronaIter hα hβ R n).1.vertex r.castSucc
  set d := (linearCoronaIter hα hβ R n).1.vertex r.succ
  have hd_pos := vertexLinearNorm_pos hα hβ d
  have hf1_pos : (0 : ℝ) < (Nat.fib (n + 1) : ℝ) := by
    exact_mod_cast Nat.fib_pos.mpr (Nat.succ_pos n)
  have hsplit : R / ((Nat.fib (n + 1) : ℝ) * vertexLinearNorm α β d) -
        vertexLinearNorm α β a / vertexLinearNorm α β d -
        (Nat.fib n : ℝ) / (Nat.fib (n + 1) : ℝ) =
      (R - (Nat.fib (n + 1) : ℝ) * vertexLinearNorm α β a -
        (Nat.fib n : ℝ) * vertexLinearNorm α β d) /
        ((Nat.fib (n + 1) : ℝ) * vertexLinearNorm α β d) := by
    field_simp [hd_pos.ne', hf1_pos.ne']
  rw [hsplit]
  by_cases hgt : 0 < linearDnaEntry hα hβ R hn r
  · rw [ite_eq_left hgt]
    have hge1 := (dnaLayer_pos_iff hα hβ hn hne r).1.mp hgt
    have hf1 := (dnaLayer_eq_floor_negFin hα hβ hn hne r hgt.le).1
    apply Int.ofNat_inj.mp
    rw [coe_floorPos_of_one_le hge1, ← hf1, Int.natAbs_of_nonneg hgt.le]
  · rw [ite_eq_right hgt, floorPos_eq_zero_iff]
    exact lt_of_not_ge (mt (dnaLayer_pos_iff hα hβ hn hne r).1.mpr hgt)

/-- For all $n \ge 1$ with $\Phi^{n-1} c_R^{(\alpha, \beta)} \ne \emptyset$ (including $\Phi^n
c_R^{(\alpha, \beta)} = \emptyset$), `linearDnaEntry` equals `linearLambdaAllVec`. -/
theorem dnaLayer_eq_linearLambdaAllVec {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) {R : ℝ} {n : ℕ}
    (hn : 1 ≤ n) (hne : (linearCoronaIter hα hβ R (n - 1)).1.carrier.Nonempty) :
    linearDnaEntry hα hβ R hn = linearLambdaAllVec hα hβ R n := by
  let b := (linearCoronaIter hα hβ R n).1
  let S := (linearCoronaIter hα hβ R (n + 1)).1.carrier
  have hS_sub : S ⊆ b.carrier := carrier_linearCoronaIter_succ_subset hα hβ R n
  funext r
  dsimp only [linearLambdaAllVec]
  simp only [Pi.add_apply, Finset.sum_apply, Finset.sum_add_distrib]
  have hpos_part :
      (Pi.single (M := fun _ ↦ ℤ) ⟨0, b.one_le_m⟩
          (-(floorPos (R / ((Nat.fib (n + 1) : ℝ) * α) -
            vertexLinearNorm α β (b.vertex (⟨0, b.one_le_m⟩ : Fin b.m).succ) / α -
            (Nat.fib n : ℝ) / (Nat.fib (n + 1) : ℝ)) : ℤ))) r +
          ∑ v ∈ S, (Pi.single (M := fun _ ↦ ℤ) (b.rightEdgeIdx v)
            (linearLambdaPos α β R n b v)) r =
        if linearDnaEntry hα hβ R hn r < 0 then linearDnaEntry hα hβ R hn r else 0 := by
    by_cases hr0 : r.1 = 0
    · have hr_eq : r = ⟨0, b.one_le_m⟩ := Fin.ext hr0
      have hsum0 : ∑ v ∈ S,
          (Pi.single (M := fun _ ↦ ℤ) (b.rightEdgeIdx v) (linearLambdaPos α β R n b v)) r = 0 :=
        Finset.sum_eq_zero fun v hv ↦ Pi.single_eq_of_ne
          (hr_eq ▸ (b.rightEdgeIdx_ne_zero (IdealSet.mem_carrier.mp (hS_sub hv))).symm) _
      rw [hsum0, add_zero, hr_eq, Pi.single_eq_same]
      have hf := floorPos_posFin_edge hα hβ hn hne ⟨0, b.one_le_m⟩
      dsimp only at hf
      rw [show (⟨0, b.one_le_m⟩ : Fin b.m).castSucc = 0 from rfl, b.vertex_zero,
        vertexLinearNorm_zero_eq] at hf
      rw [hf]; split_ifs with hlt <;> omega
    · have hr_ne : r ≠ ⟨0, b.one_le_m⟩ := fun h ↦ hr0 (congrArg Fin.val h)
      rw [Pi.single_eq_of_ne hr_ne, zero_add]
      obtain ⟨u, hub, hu_eq⟩ := b.vertex_posRat_of_interior (i := r.castSucc)
        (Nat.pos_of_ne_zero hr0) r.2
      have hur : b.rightEdgeIdx u = r :=
        Fin.ext (b.edgeIdx_and_neighbors_of_vertex_eq hu_eq.symm).2.1
      by_cases huS : u ∈ S
      · rw [Finset.sum_eq_single u
          (fun v hv hvu ↦ Pi.single_eq_of_ne
            (fun hrv ↦ hvu (b.rightEdgeIdx_injOn (IdealSet.mem_carrier.mp (hS_sub hv)) hub
              (hrv.symm.trans hur.symm))) _)
          (fun hnot ↦ absurd huS hnot), hur, Pi.single_eq_same]
        have hp := linearLambdaPos_eq_ite_dnaEntry hα hβ hn hne hub
        dsimp only at hp; rwa [hur] at hp
      · have hsum0 : ∑ v ∈ S,
            (Pi.single (M := fun _ ↦ ℤ) (b.rightEdgeIdx v) (linearLambdaPos α β R n b v)) r = 0 :=
          Finset.sum_eq_zero fun v hv ↦ Pi.single_eq_of_ne
            (fun hrv ↦ huS (b.rightEdgeIdx_injOn (IdealSet.mem_carrier.mp (hS_sub hv)) hub
              (hrv.symm.trans hur.symm) ▸ hv)) _
        have hnot_lt : ¬ linearDnaEntry hα hβ R hn r < 0 := fun hlt ↦
          huS (IdealSet.mem_carrier.mpr
            ((posFin_nonzero_properties hα hβ hn hne r hlt).2 u hu_eq.symm).1)
        rw [hsum0, ite_eq_right hnot_lt]
  have hneg_part :
      (Pi.single (M := fun _ ↦ ℤ) b.lastEdgeIdx
          (floorPos (R / ((Nat.fib (n + 1) : ℝ) * β) -
            vertexLinearNorm α β (b.vertex b.lastEdgeIdx.castSucc) / β -
            (Nat.fib n : ℝ) / (Nat.fib (n + 1) : ℝ)) : ℤ)) r +
          ∑ v ∈ S, (Pi.single (M := fun _ ↦ ℤ) (b.leftEdgeIdx v)
            (linearLambdaNeg α β R n b v)) r =
        if 0 < linearDnaEntry hα hβ R hn r then linearDnaEntry hα hβ R hn r else 0 := by
    by_cases hrl : r = b.lastEdgeIdx
    · have hsum0 : ∑ v ∈ S,
          (Pi.single (M := fun _ ↦ ℤ) (b.leftEdgeIdx v) (linearLambdaNeg α β R n b v)) r = 0 :=
        Finset.sum_eq_zero fun v hv ↦ Pi.single_eq_of_ne
          (hrl ▸ (b.leftEdgeIdx_ne_lastEdgeIdx (IdealSet.mem_carrier.mp (hS_sub hv))).symm) _
      rw [hsum0, add_zero, hrl, Pi.single_eq_same]
      have hf := floorPos_negFin_edge hα hβ hn hne b.lastEdgeIdx
      dsimp only at hf
      rw [b.vertex_lastEdgeIdx_succ, vertexLinearNorm_infty_eq] at hf
      rw [hf]; split_ifs with hgt <;> omega
    · rw [Pi.single_eq_of_ne hrl, zero_add]
      have hrm : r.1 + 1 < b.m := by
        have hr2 : r.1 < b.m := r.2
        have hne_m : r.1 ≠ b.m - 1 := fun h ↦ hrl (Fin.ext h)
        omega
      obtain ⟨w, hwb, hw_eq⟩ := b.vertex_posRat_of_interior (i := r.succ) (Nat.succ_pos r.1) hrm
      have hwr : b.leftEdgeIdx w = r :=
        Fin.ext (by have := (b.edgeIdx_and_neighbors_of_vertex_eq hw_eq.symm).1; simpa using this)
      by_cases hwS : w ∈ S
      · rw [Finset.sum_eq_single w
          (fun v hv hvw ↦ Pi.single_eq_of_ne
            (fun hrv ↦ hvw (b.leftEdgeIdx_injOn (IdealSet.mem_carrier.mp (hS_sub hv)) hwb
              (hrv.symm.trans hwr.symm))) _)
          (fun hnot ↦ absurd hwS hnot), hwr, Pi.single_eq_same]
        have hq := linearLambdaNeg_eq_ite_dnaEntry hα hβ hn hne hwb
        dsimp only at hq; rwa [hwr] at hq
      · have hsum0 : ∑ v ∈ S,
            (Pi.single (M := fun _ ↦ ℤ) (b.leftEdgeIdx v) (linearLambdaNeg α β R n b v)) r = 0 :=
          Finset.sum_eq_zero fun v hv ↦ Pi.single_eq_of_ne
            (fun hrv ↦ hwS (b.leftEdgeIdx_injOn (IdealSet.mem_carrier.mp (hS_sub hv)) hwb
              (hrv.symm.trans hwr.symm) ▸ hv)) _
        have hnot_gt : ¬ 0 < linearDnaEntry hα hβ R hn r := fun hgt ↦
          hwS (IdealSet.mem_carrier.mpr
            ((negFin_nonzero_properties hα hβ hn hne r hgt).2 w hw_eq.symm).1)
        rw [hsum0, ite_eq_right hnot_gt]
  have hrearr :
      (Pi.single (M := fun _ ↦ ℤ) b.lastEdgeIdx
          (floorPos (R / ((Nat.fib (n + 1) : ℝ) * β) -
            vertexLinearNorm α β (b.vertex b.lastEdgeIdx.castSucc) / β -
            (Nat.fib n : ℝ) / (Nat.fib (n + 1) : ℝ)) : ℤ)) r +
          ((∑ v ∈ S, (Pi.single (M := fun _ ↦ ℤ) (b.rightEdgeIdx v)
              (linearLambdaPos α β R n b v)) r) +
            ∑ v ∈ S, (Pi.single (M := fun _ ↦ ℤ) (b.leftEdgeIdx v)
              (linearLambdaNeg α β R n b v)) r) +
          (Pi.single (M := fun _ ↦ ℤ) ⟨0, b.one_le_m⟩
            (-(floorPos (R / ((Nat.fib (n + 1) : ℝ) * α) -
              vertexLinearNorm α β (b.vertex (⟨0, b.one_le_m⟩ : Fin b.m).succ) / α -
              (Nat.fib n : ℝ) / (Nat.fib (n + 1) : ℝ)) : ℤ))) r =
        ((Pi.single (M := fun _ ↦ ℤ) ⟨0, b.one_le_m⟩
            (-(floorPos (R / ((Nat.fib (n + 1) : ℝ) * α) -
              vertexLinearNorm α β (b.vertex (⟨0, b.one_le_m⟩ : Fin b.m).succ) / α -
              (Nat.fib n : ℝ) / (Nat.fib (n + 1) : ℝ)) : ℤ))) r +
            ∑ v ∈ S, (Pi.single (M := fun _ ↦ ℤ) (b.rightEdgeIdx v)
              (linearLambdaPos α β R n b v)) r) +
          ((Pi.single (M := fun _ ↦ ℤ) b.lastEdgeIdx
              (floorPos (R / ((Nat.fib (n + 1) : ℝ) * β) -
                vertexLinearNorm α β (b.vertex b.lastEdgeIdx.castSucc) / β -
                (Nat.fib n : ℝ) / (Nat.fib (n + 1) : ℝ)) : ℤ)) r +
            ∑ v ∈ S, (Pi.single (M := fun _ ↦ ℤ) (b.leftEdgeIdx v)
              (linearLambdaNeg α β R n b v)) r) := by ring
  rw [hrearr, hpos_part, hneg_part]
  split_ifs <;> omega

/-- Layerwise corona factorization $\Phi^{n-1} c_R^{(\alpha, \beta)} = \Phi^n c_R^{(\alpha, \beta)}
\circ \tilde{\lambda}_R^n$ valid for all $n \ge 1$ with $\Phi^{n-1} c_R^{(\alpha, \beta)} \ne
\emptyset$ (including $n = \mathrm{ht}(c_R^{(\alpha, \beta)})$). -/
theorem linearCoronaIter_eq_compVecCorona_linearLambdaAllVec {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {R : ℝ} {n : ℕ} (hn : 1 ≤ n) (hne : (linearCoronaIter hα hβ R (n - 1)).1.carrier.Nonempty) :
    linearCoronaIter hα hβ R (n - 1) =
      IdealSet.compVecCorona (linearCoronaIter hα hβ R n) (linearLambdaAllVec hα hβ R n) := by
  rw [← dnaLayer_eq_linearLambdaAllVec hα hβ hn hne]
  exact linearCoronaIter_pred_eq_compVecCorona hα hβ hn hne

/-- Printed right-hand side of the Corollary (`fib.tex:3479--3495`). -/
noncomputable def cor112PrintedRHS {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (R : ℝ) (n : ℕ) : ℕ :=
  let b := (linearCoronaIter hα hβ R n).1
  let c₁ := b.vertex (⟨0, b.one_le_m⟩ : Fin b.m).succ
  let cm₁ := b.vertex b.lastEdgeIdx.castSucc
  2 * b.card +
    (∑ v ∈ (linearCoronaIter hα hβ R (n + 1)).1.carrier,
      (floorPos (R / ((Nat.fib (n + 1) : ℝ) * linearNorm α β v) -
          vertexLinearNorm α β (b.nextVertex v) / linearNorm α β v -
          (Nat.fib n : ℝ) / (Nat.fib (n + 1) : ℝ)) +
        floorPos (R / ((Nat.fib (n + 1) : ℝ) * linearNorm α β v) -
          vertexLinearNorm α β (b.prevVertex v) / linearNorm α β v -
          (Nat.fib n : ℝ) / (Nat.fib (n + 1) : ℝ)))) +
    floorPos (R / ((Nat.fib (n + 1) : ℝ) * α) -
      vertexLinearNorm α β c₁ / α - (Nat.fib n : ℝ) / (Nat.fib (n + 1) : ℝ)) +
    floorPos (R / ((Nat.fib (n + 1) : ℝ) * β) -
      vertexLinearNorm α β cm₁ / β - (Nat.fib n : ℝ) / (Nat.fib (n + 1) : ℝ))

/-- Exact $\ell^1$ norm $|\lambda_R^n|$ of the $n$-th DNA layer vector in terms of `floorPos`
(Corollary, `fib.tex:3482--3495`). -/
theorem vecL1Norm_linearDnaEntry {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) {R : ℝ} {n : ℕ}
    (hn : 1 ≤ n) (hne : (linearCoronaIter hα hβ R (n - 1)).1.carrier.Nonempty) :
    let b := (linearCoronaIter hα hβ R n).1
    let c₁ := b.vertex (⟨0, b.one_le_m⟩ : Fin b.m).succ
    let cm₁ := b.vertex b.lastEdgeIdx.castSucc
    IdealSet.vecL1Norm (linearDnaEntry hα hβ R hn) =
      (∑ v ∈ (linearCoronaIter hα hβ R (n + 1)).1.carrier,
        (floorPos (R / ((Nat.fib (n + 1) : ℝ) * linearNorm α β v) -
            vertexLinearNorm α β (b.nextVertex v) / linearNorm α β v -
            (Nat.fib n : ℝ) / (Nat.fib (n + 1) : ℝ)) +
          floorPos (R / ((Nat.fib (n + 1) : ℝ) * linearNorm α β v) -
            vertexLinearNorm α β (b.prevVertex v) / linearNorm α β v -
            (Nat.fib n : ℝ) / (Nat.fib (n + 1) : ℝ)))) +
      floorPos (R / ((Nat.fib (n + 1) : ℝ) * α) -
        vertexLinearNorm α β c₁ / α - (Nat.fib n : ℝ) / (Nat.fib (n + 1) : ℝ)) +
      floorPos (R / ((Nat.fib (n + 1) : ℝ) * β) -
        vertexLinearNorm α β cm₁ / β - (Nat.fib n : ℝ) / (Nat.fib (n + 1) : ℝ)) := by
  let b := (linearCoronaIter hα hβ R n).1
  let S := (linearCoronaIter hα hβ R (n + 1)).1.carrier
  have hS_sub : S ⊆ b.carrier := carrier_linearCoronaIter_succ_subset hα hβ R n
  let fpPos : Fin b.m → ℕ := fun r ↦
    floorPos (R / ((Nat.fib (n + 1) : ℝ) * vertexLinearNorm α β (b.vertex r.castSucc)) -
      vertexLinearNorm α β (b.vertex r.succ) / vertexLinearNorm α β (b.vertex r.castSucc) -
      (Nat.fib n : ℝ) / (Nat.fib (n + 1) : ℝ))
  let fpNeg : Fin b.m → ℕ := fun r ↦
    floorPos (R / ((Nat.fib (n + 1) : ℝ) * vertexLinearNorm α β (b.vertex r.succ)) -
      vertexLinearNorm α β (b.vertex r.castSucc) / vertexLinearNorm α β (b.vertex r.succ) -
      (Nat.fib n : ℝ) / (Nat.fib (n + 1) : ℝ))
  have hpoint : ∀ r : Fin b.m, (linearDnaEntry hα hβ R hn r).natAbs = fpPos r + fpNeg r := by
    intro r
    have h1 := floorPos_posFin_edge hα hβ hn hne r
    have h2 := floorPos_negFin_edge hα hβ hn hne r
    dsimp only [fpPos, fpNeg] at h1 h2 ⊢
    rw [h1, h2]; split_ifs <;> omega
  have hsum_pos : ∑ r : Fin b.m, fpPos r =
      floorPos (R / ((Nat.fib (n + 1) : ℝ) * α) -
        vertexLinearNorm α β (b.vertex (⟨0, b.one_le_m⟩ : Fin b.m).succ) / α -
        (Nat.fib n : ℝ) / (Nat.fib (n + 1) : ℝ)) +
      ∑ v ∈ S, floorPos (R / ((Nat.fib (n + 1) : ℝ) * linearNorm α β v) -
        vertexLinearNorm α β (b.nextVertex v) / linearNorm α β v -
        (Nat.fib n : ℝ) / (Nat.fib (n + 1) : ℝ)) := by
    let r0 : Fin b.m := ⟨0, b.one_le_m⟩
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r0)]
    have hr0_eq : fpPos r0 = floorPos (R / ((Nat.fib (n + 1) : ℝ) * α) -
        vertexLinearNorm α β (b.vertex r0.succ) / α -
        (Nat.fib n : ℝ) / (Nat.fib (n + 1) : ℝ)) := by
      dsimp only [fpPos]
      rw [show r0.castSucc = 0 from rfl, b.vertex_zero, vertexLinearNorm_zero_eq]
    rw [hr0_eq, add_right_inj]
    symm
    refine Finset.sum_bij_ne_zero (fun v _ _ ↦ b.rightEdgeIdx v) ?_ ?_ ?_ ?_
    · intro v hv _
      exact Finset.mem_erase.mpr
        ⟨b.rightEdgeIdx_ne_zero (IdealSet.mem_carrier.mp (hS_sub hv)), Finset.mem_univ _⟩
    · intro v₁ hv₁ _ v₂ hv₂ _ heq
      exact b.rightEdgeIdx_injOn (IdealSet.mem_carrier.mp (hS_sub hv₁))
        (IdealSet.mem_carrier.mp (hS_sub hv₂)) heq
    · intro r hr hfp_ne
      have hr_ne0 : r ≠ r0 := (Finset.mem_erase.mp hr).1
      have hr0_pos : 0 < r.1 := Nat.pos_of_ne_zero fun h0 ↦ hr_ne0 (Fin.ext h0)
      obtain ⟨u, hub, hu_eq⟩ := b.vertex_posRat_of_interior (i := r.castSucc) hr0_pos r.2
      have hur : b.rightEdgeIdx u = r :=
        Fin.ext (b.edgeIdx_and_neighbors_of_vertex_eq hu_eq.symm).2.1
      have hlt : linearDnaEntry hα hβ R hn r < 0 := by
        have h1 := floorPos_posFin_edge hα hβ hn hne r
        dsimp only at h1; rw [show fpPos r = _ from h1] at hfp_ne
        by_contra hnl; rw [ite_eq_right hnl] at hfp_ne; exact hfp_ne rfl
      have huS : u ∈ S := IdealSet.mem_carrier.mpr
        ((posFin_nonzero_properties hα hβ hn hne r hlt).2 u hu_eq.symm).1
      have hval : fpPos (b.rightEdgeIdx u) =
          floorPos (R / ((Nat.fib (n + 1) : ℝ) * linearNorm α β u) -
            vertexLinearNorm α β (b.nextVertex u) / linearNorm α β u -
            (Nat.fib n : ℝ) / (Nat.fib (n + 1) : ℝ)) := by
        dsimp only [fpPos]
        rw [b.vertex_rightEdgeIdx_castSucc hub, vertexLinearNorm_coe_eq]; rfl
      have hne_u : floorPos (R / ((Nat.fib (n + 1) : ℝ) * linearNorm α β u) -
          vertexLinearNorm α β (b.nextVertex u) / linearNorm α β u -
          (Nat.fib n : ℝ) / (Nat.fib (n + 1) : ℝ)) ≠ 0 := by rwa [← hval, hur]
      exact ⟨u, huS, hne_u, hur⟩
    · intro v hv _
      dsimp only [fpPos]
      rw [b.vertex_rightEdgeIdx_castSucc (IdealSet.mem_carrier.mp (hS_sub hv)),
        vertexLinearNorm_coe_eq]
      rfl
  have hsum_neg : ∑ r : Fin b.m, fpNeg r =
      floorPos (R / ((Nat.fib (n + 1) : ℝ) * β) -
        vertexLinearNorm α β (b.vertex b.lastEdgeIdx.castSucc) / β -
        (Nat.fib n : ℝ) / (Nat.fib (n + 1) : ℝ)) +
      ∑ v ∈ S, floorPos (R / ((Nat.fib (n + 1) : ℝ) * linearNorm α β v) -
        vertexLinearNorm α β (b.prevVertex v) / linearNorm α β v -
        (Nat.fib n : ℝ) / (Nat.fib (n + 1) : ℝ)) := by
    let rl := b.lastEdgeIdx
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ rl)]
    have hrl_eq : fpNeg rl = floorPos (R / ((Nat.fib (n + 1) : ℝ) * β) -
        vertexLinearNorm α β (b.vertex rl.castSucc) / β -
        (Nat.fib n : ℝ) / (Nat.fib (n + 1) : ℝ)) := by
      dsimp only [fpNeg]; rw [b.vertex_lastEdgeIdx_succ, vertexLinearNorm_infty_eq]
    rw [hrl_eq, add_right_inj]
    symm
    refine Finset.sum_bij_ne_zero (fun v _ _ ↦ b.leftEdgeIdx v) ?_ ?_ ?_ ?_
    · intro v hv _
      exact Finset.mem_erase.mpr
        ⟨b.leftEdgeIdx_ne_lastEdgeIdx (IdealSet.mem_carrier.mp (hS_sub hv)), Finset.mem_univ _⟩
    · intro v₁ hv₁ _ v₂ hv₂ _ heq
      exact b.leftEdgeIdx_injOn (IdealSet.mem_carrier.mp (hS_sub hv₁))
        (IdealSet.mem_carrier.mp (hS_sub hv₂)) heq
    · intro r hr hfp_ne
      have hr_nel : r ≠ rl := (Finset.mem_erase.mp hr).1
      have hrm : r.1 + 1 < b.m := by
        have hr2 := r.2
        have : r.1 ≠ b.m - 1 := fun h ↦ hr_nel (Fin.ext h)
        omega
      obtain ⟨w, hwb, hw_eq⟩ := b.vertex_posRat_of_interior (i := r.succ) (Nat.succ_pos r.1) hrm
      have hwr : b.leftEdgeIdx w = r :=
        Fin.ext (by have := (b.edgeIdx_and_neighbors_of_vertex_eq hw_eq.symm).1; simpa using this)
      have hgt : 0 < linearDnaEntry hα hβ R hn r := by
        have h2 := floorPos_negFin_edge hα hβ hn hne r
        dsimp only at h2; rw [show fpNeg r = _ from h2] at hfp_ne
        by_contra hng; rw [ite_eq_right hng] at hfp_ne; exact hfp_ne rfl
      have hwS : w ∈ S := IdealSet.mem_carrier.mpr
        ((negFin_nonzero_properties hα hβ hn hne r hgt).2 w hw_eq.symm).1
      have hval : fpNeg (b.leftEdgeIdx w) =
          floorPos (R / ((Nat.fib (n + 1) : ℝ) * linearNorm α β w) -
            vertexLinearNorm α β (b.prevVertex w) / linearNorm α β w -
            (Nat.fib n : ℝ) / (Nat.fib (n + 1) : ℝ)) := by
        dsimp only [fpNeg]
        rw [b.vertex_leftEdgeIdx_succ hwb, vertexLinearNorm_coe_eq]; rfl
      have hne_w : floorPos (R / ((Nat.fib (n + 1) : ℝ) * linearNorm α β w) -
          vertexLinearNorm α β (b.prevVertex w) / linearNorm α β w -
          (Nat.fib n : ℝ) / (Nat.fib (n + 1) : ℝ)) ≠ 0 := by rwa [← hval, hwr]
      exact ⟨w, hwS, hne_w, hwr⟩
    · intro v hv _
      dsimp only [fpNeg]
      rw [b.vertex_leftEdgeIdx_succ (IdealSet.mem_carrier.mp (hS_sub hv)),
        vertexLinearNorm_coe_eq]
      rfl
  dsimp only [b, S] at hsum_pos hsum_neg ⊢
  rw [IdealSet.vecL1Norm_def, Finset.sum_congr rfl fun r _ ↦ hpoint r, Finset.sum_add_distrib,
    hsum_pos, hsum_neg, Finset.sum_add_distrib]
  omega

/-- Repaired cardinality recursion for linear-norm corona iterates (Corollary,
`fib.tex:3476--3498`): whenever $\Phi^{n-1} c_R^{(\alpha, \beta)}$ is nonempty,
$\#\Phi^{n-1} c_R^{(\alpha, \beta)}$ equals $1$ plus `cor112PrintedRHS`. -/
theorem card_linearCoronaIter_pred {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) {R : ℝ} {n : ℕ}
    (hn : 1 ≤ n) (hne : (linearCoronaIter hα hβ R (n - 1)).1.carrier.Nonempty) :
    (linearCoronaIter hα hβ R (n - 1)).1.card = cor112PrintedRHS hα hβ R n + 1 := by
  have hcomp := congrArg (fun x : IdealSet.Corona ↦ x.1.m)
    (linearCoronaIter_pred_eq_compVecCorona hα hβ hn hne)
  change (linearCoronaIter hα hβ R (n - 1)).1.m =
    ((linearCoronaIter hα hβ R n).1.compVec (linearDnaEntry hα hβ R hn)).m at hcomp
  rw [IdealSet.m_compVec, vecL1Norm_linearDnaEntry hα hβ hn hne] at hcomp
  have hm_p : (linearCoronaIter hα hβ R (n - 1)).1.m =
      (linearCoronaIter hα hβ R (n - 1)).1.card + 1 := by
    rw [IdealSet.m_def, ← IdealSet.card_def]
  have hm_n : (linearCoronaIter hα hβ R n).1.m =
      (linearCoronaIter hα hβ R n).1.card + 1 := by
    rw [IdealSet.m_def, ← IdealSet.card_def]
  dsimp only [cor112PrintedRHS] at hcomp ⊢
  omega

/-! ### Part 4: Genuine-Carrier Counterexamples to Unrepaired Edge Cases -/

/-- At $\alpha = 1$, $\beta = 4$, $n = 1$, $R = 6$, the corona $c^0 = c_6^{(1, 4)}$ is nonempty
while $c^1 = \Phi c_6^{(1, 4)} = \emptyset$ ($m = 1$, $k_0 = 0$), and the printed two-floor
expression `linearLambdaVec` evaluates to $-2$ whereas the actual DNA entry is $-1$. -/
theorem thm111_topLayer_counterexample :
    (linearCoronaIter zero_lt_one (by norm_num : (0 : ℝ) < 4) 6 0).1.carrier.Nonempty ∧
      (linearCoronaIter zero_lt_one (by norm_num : (0 : ℝ) < 4) 6 1).1 = IdealSet.empty ∧
      linearDnaEntry zero_lt_one (by norm_num : (0 : ℝ) < 4) 6 le_rfl
          ⟨0, (linearCoronaIter zero_lt_one (by norm_num : (0 : ℝ) < 4) 6 1).1.one_le_m⟩ = -1 ∧
      linearLambdaVec zero_lt_one (by norm_num : (0 : ℝ) < 4) 6 1
          ⟨0, (linearCoronaIter zero_lt_one (by norm_num : (0 : ℝ) < 4) 6 1).1.one_le_m⟩ = -2 := by
  have h4 : (0 : ℝ) < 4 := by norm_num
  have hne0 : (linearCoronaIter zero_lt_one h4 6 0).1.carrier.Nonempty := by
    rw [nonempty_linearCoronaIter_iff]; norm_num [Nat.fib]
  have hemp1 : (linearCoronaIter zero_lt_one h4 6 1).1 = IdealSet.empty := by
    have hnot : ¬ (linearCoronaIter zero_lt_one h4 6 1).1.carrier.Nonempty := by
      rw [nonempty_linearCoronaIter_iff]; norm_num [Nat.fib]
    exact IdealSet.ext (Finset.not_nonempty_iff_eq_empty.mp hnot)
  have hemp2 : (linearCoronaIter zero_lt_one h4 6 2).1.carrier = ∅ := by
    apply Finset.subset_empty.mp
    have hsub := carrier_linearCoronaIter_succ_subset zero_lt_one h4 6 1
    rwa [hemp1] at hsub
  let p11 : PosRatPair := ⟨1, 1, by omega, by omega, by decide⟩
  let p21 : PosRatPair := ⟨2, 1, by omega, by omega, by decide⟩
  have hc0_eq : (linearCoronaIter zero_lt_one h4 6 0).1.carrier = {p11, p21} := by
    ext v
    rw [IdealSet.mem_carrier, linearCoronaIter_zero, mem_linearCorona]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hv
      have hx_pos := v.x_pos; have hy_pos := v.y_pos
      have hnat : 1 * v.x + 4 * v.y ≤ 6 := by exact_mod_cast hv
      have hy1 : v.y = 1 := by omega
      have hx12 : v.x = 1 ∨ v.x = 2 := by omega
      rcases hx12 with hx1 | hx2
      · left; ext <;> omega
      · right; ext <;> omega
    · rintro (rfl | rfl) <;> norm_num [p11, p21]
  have hp_ne : p11 ≠ p21 := fun h ↦ by have := congrArg PosRatPair.x h; simp [p11, p21] at this
  have hcard0 : (linearCoronaIter zero_lt_one h4 6 0).1.carrier.card = 2 := by
    rw [hc0_eq, Finset.card_pair hp_ne]
  let r0 : Fin (linearCoronaIter zero_lt_one h4 6 1).1.m :=
    ⟨0, (linearCoronaIter zero_lt_one h4 6 1).1.one_le_m⟩
  have hm1 : (linearCoronaIter zero_lt_one h4 6 1).1.m = 1 := by
    rw [hemp1, IdealSet.m_def]; rfl
  have hdna : linearDnaEntry zero_lt_one h4 6 le_rfl r0 = -1 := by
    have hcomp := congrArg (fun x : IdealSet.Corona ↦ x.1.m)
      (linearCoronaIter_pred_eq_compVecCorona zero_lt_one h4 (R := 6) (n := 1) le_rfl hne0)
    change (linearCoronaIter zero_lt_one h4 6 0).1.m =
      ((linearCoronaIter zero_lt_one h4 6 1).1.compVec (linearDnaEntry zero_lt_one h4 6 le_rfl)).m
      at hcomp
    rw [IdealSet.m_compVec, IdealSet.m_def, hcard0, IdealSet.vecL1Norm_def] at hcomp
    have huniv : (Finset.univ : Finset (Fin (linearCoronaIter zero_lt_one h4 6 1).1.m)) = {r0} := by
      ext i; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact Fin.ext (by have := i.2; omega)
    rw [huniv, Finset.sum_singleton] at hcomp
    have hnot_pos : ¬ 0 < linearDnaEntry zero_lt_one h4 6 le_rfl r0 := by
      rw [(dnaLayer_pos_iff zero_lt_one h4 le_rfl hne0 r0).2]
      have hv1 : (linearCoronaIter zero_lt_one h4 6 1).1.vertex r0.succ = FareyVertex.infty := by
        have : r0.succ = Fin.last _ := Fin.ext (by simp [r0, hm1])
        rw [this, IdealSet.vertex_last]
      rw [hv1, show r0.castSucc = 0 from rfl, (linearCoronaIter zero_lt_one h4 6 1).1.vertex_zero,
        vertexLinearNorm_infty_eq, vertexLinearNorm_zero_eq]
      norm_num [Nat.fib]
    omega
  have hvec : linearLambdaVec zero_lt_one h4 6 1 r0 = -2 := by
    rw [linearLambdaVec_def]
    simp only [Pi.add_apply, hemp2, Finset.sum_empty, add_zero]
    have hrl : (linearCoronaIter zero_lt_one h4 6 1).1.lastEdgeIdx = r0 :=
      Fin.ext (by simp [IdealSet.val_lastEdgeIdx, hm1, r0])
    rw [hrl, Pi.single_eq_same, Pi.single_eq_same]
    have hc1_inf : (linearCoronaIter zero_lt_one h4 6 1).1.vertex r0.succ = FareyVertex.infty := by
      have : r0.succ = Fin.last _ := Fin.ext (by simp [r0, hm1])
      rw [this, IdealSet.vertex_last]
    have hcm1_zero : (linearCoronaIter zero_lt_one h4 6 1).1.vertex
        (linearCoronaIter zero_lt_one h4 6 1).1.lastEdgeIdx.castSucc = FareyVertex.zero := by
      rw [hrl, show r0.castSucc = 0 from rfl]
      exact (linearCoronaIter zero_lt_one h4 6 1).1.vertex_zero
    have hinf0 : linearLambdaInftyNeg 1 4 6 1 (linearCoronaIter zero_lt_one h4 6 1).1 = 0 := by
      dsimp only [linearLambdaInftyNeg]
      rw [hcm1_zero, vertexLinearNorm_zero_eq, ite_eq_right (by norm_num [Nat.fib])]
    have hzero2 : linearLambdaZeroPos 1 4 6 1 (linearCoronaIter zero_lt_one h4 6 1).1 = -2 := by
      dsimp only [linearLambdaZeroPos]
      change (if (Nat.fib 3 : ℝ) * 1 +
          (Nat.fib 2 : ℝ) * vertexLinearNorm 1 4
            ((linearCoronaIter zero_lt_one h4 6 1).1.vertex r0.succ) ≤ 6 then _ else 0) = -2
      rw [hc1_inf, vertexLinearNorm_infty_eq, ite_eq_left (by norm_num [Nat.fib])]
      have hf1 : ⌊(6 : ℝ) / ((Nat.fib 2 : ℝ) * 1) - 4 / 1 -
          (Nat.fib 1 : ℝ) / (Nat.fib 2 : ℝ)⌋ = 1 := by
        rw [Int.floor_eq_iff]; norm_num [Nat.fib]
      have hf2 : ⌊(6 : ℝ) / ((Nat.fib 3 : ℝ) * 1) - 4 / 1 -
          (Nat.fib 2 : ℝ) / (Nat.fib 3 : ℝ)⌋ = -2 := by
        rw [Int.floor_eq_iff]; norm_num [Nat.fib]
      rw [hf1, hf2]; norm_num
    rw [hinf0, hzero2]; norm_num
  exact ⟨hne0, hemp1, hdna, hvec⟩

/-- Genuine-carrier counterexample to the unrepaired right-hand side of the Corollary
(`fib.tex:3479--3495`) at $\alpha = 1$, $\beta = 1$, $n = 1$, $R = 5$: all three iterates
$\Phi^0 c_5^{(1,1)}$, $\Phi^1 c_5^{(1,1)}$, and $\Phi^2 c_5^{(1,1)}$ are nonempty,
$\#\Phi^0 c_5^{(1,1)} = 9$, and `cor112PrintedRHS` evaluates to $8 \ne 9$. -/
theorem cor112_counterexample :
    (linearCoronaIter zero_lt_one zero_lt_one 5 0).1.carrier.Nonempty ∧
      (linearCoronaIter zero_lt_one zero_lt_one 5 1).1.carrier.Nonempty ∧
      (linearCoronaIter zero_lt_one zero_lt_one 5 2).1.carrier.Nonempty ∧
      (linearCoronaIter zero_lt_one zero_lt_one 5 0).1.card = 9 ∧
      cor112PrintedRHS zero_lt_one zero_lt_one 5 1 = 8 ∧
      (linearCoronaIter zero_lt_one zero_lt_one 5 0).1.card ≠
        cor112PrintedRHS zero_lt_one zero_lt_one 5 1 := by
  have hne0 : (linearCoronaIter zero_lt_one zero_lt_one 5 0).1.carrier.Nonempty := by
    rw [nonempty_linearCoronaIter_iff]; norm_num [Nat.fib]
  have hne1 : (linearCoronaIter zero_lt_one zero_lt_one 5 1).1.carrier.Nonempty := by
    rw [nonempty_linearCoronaIter_iff]; norm_num [Nat.fib]
  have hne2 : (linearCoronaIter zero_lt_one zero_lt_one 5 2).1.carrier.Nonempty := by
    rw [nonempty_linearCoronaIter_iff]; norm_num [Nat.fib]
  let q11 : PosRatPair := ⟨1, 1, by omega, by omega, by decide⟩
  let q12 : PosRatPair := ⟨1, 2, by omega, by omega, by decide⟩
  let q21 : PosRatPair := ⟨2, 1, by omega, by omega, by decide⟩
  let q13 : PosRatPair := ⟨1, 3, by omega, by omega, by decide⟩
  let q31 : PosRatPair := ⟨3, 1, by omega, by omega, by decide⟩
  let q14 : PosRatPair := ⟨1, 4, by omega, by omega, by decide⟩
  let q23 : PosRatPair := ⟨2, 3, by omega, by omega, by decide⟩
  let q32 : PosRatPair := ⟨3, 2, by omega, by omega, by decide⟩
  let q41 : PosRatPair := ⟨4, 1, by omega, by omega, by decide⟩
  let S9 : Finset PosRatPair := {q11, q12, q21, q13, q31, q14, q23, q32, q41}
  have hc0 : (linearCoronaIter zero_lt_one zero_lt_one 5 0).1.carrier = S9 := by
    ext v
    rw [IdealSet.mem_carrier, linearCoronaIter_zero, mem_linearCorona]
    simp only [S9, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hv
      have hx := v.x_pos; have hy := v.y_pos; have hcop := v.coprime
      have hsum : 1 * v.x + 1 * v.y ≤ 5 := by exact_mod_cast hv
      have hnot22 : ¬ (v.x = 2 ∧ v.y = 2) := by
        rintro ⟨hx2, hy2⟩; rw [hx2, hy2] at hcop; exact absurd hcop (by decide)
      have hcases : (v.x = 1 ∧ v.y = 1) ∨ (v.x = 1 ∧ v.y = 2) ∨ (v.x = 2 ∧ v.y = 1) ∨
          (v.x = 1 ∧ v.y = 3) ∨ (v.x = 3 ∧ v.y = 1) ∨ (v.x = 1 ∧ v.y = 4) ∨
          (v.x = 2 ∧ v.y = 3) ∨ (v.x = 3 ∧ v.y = 2) ∨ (v.x = 4 ∧ v.y = 1) := by omega
      rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
        ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact .inl (by ext <;> omega)
      · exact .inr (.inl (by ext <;> omega))
      · exact .inr (.inr (.inl (by ext <;> omega)))
      · exact .inr (.inr (.inr (.inl (by ext <;> omega))))
      · exact .inr (.inr (.inr (.inr (.inl (by ext <;> omega)))))
      · exact .inr (.inr (.inr (.inr (.inr (.inl (by ext <;> omega))))))
      · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl (by ext <;> omega)))))))
      · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (by ext <;> omega))))))))
      · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (by ext <;> omega))))))))
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
        norm_num [q11, q12, q21, q13, q31, q14, q23, q32, q41]
  have hS9_card : S9.card = 9 := by decide
  have hcard9 : (linearCoronaIter zero_lt_one zero_lt_one 5 0).1.card = 9 := by
    rw [IdealSet.card_def, hc0, hS9_card]
  have hrec := card_linearCoronaIter_pred zero_lt_one zero_lt_one (R := 5) (n := 1) le_rfl hne0
  rw [show 1 - 1 = 0 from rfl, hcard9] at hrec
  have hrhs8 : cor112PrintedRHS zero_lt_one zero_lt_one 5 1 = 8 := by omega
  exact ⟨hne0, hne1, hne2, hcard9, hrhs8, by rw [hcard9, hrhs8]; decide⟩

end Papers.arxiv_2105_14537

end
