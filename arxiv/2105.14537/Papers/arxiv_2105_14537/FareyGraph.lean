module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Shai Haran,
"Meditations on the Farey Fractal", arXiv:2105.14537 (v2),
https://arxiv.org/abs/2105.14537. Original paper copyright (c) 2021 Shai Haran,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied.
See Papers/arxiv_2105_14537/README.md for full attribution. -/

public import Mathlib.Algebra.Order.Positive.Field
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic

/-!
# The Farey Graph, Reduced Rationals, Mediants, and Edge Areas

Formalization of Section 1 ((1.5)) and Section 2 ((2.1)--
(2.7)) of Shai Haran, *Meditations on the Farey Fractal* (`arXiv:2105.14537v2`).

## Main declarations

- `Papers.arxiv_2105_14537.FareyVertex`, `Papers.arxiv_2105_14537.PosRatPair`,
  `Papers.arxiv_2105_14537.posRatSet_eq_sdiff_multiples`,
  `Papers.arxiv_2105_14537.PosRatPair.orderIsoPosRat`,
  `Papers.arxiv_2105_14537.posRatToPosRealHom`,
  `Papers.arxiv_2105_14537.dense_posRatPair_in_Ioi`: vertices $\mathcal{G}_0$, reduced positive
  rational pairs $\underline{\mathbb{Q}}^+$, multiplicative embedding $\mathbb{Q}^+ \hookrightarrow
  \mathbb{R}^+$, and topological density in $(0, \infty)$.
- `Papers.arxiv_2105_14537.FareyVertex.det`, `Papers.arxiv_2105_14537.IsFareyEdge`,
  `Papers.arxiv_2105_14537.FareyEdge`, `Papers.arxiv_2105_14537.fareySimpleGraph`,
  `Papers.arxiv_2105_14537.IsFareyEdge.mediant`,
  `Papers.arxiv_2105_14537.IsFareyEdge.exists_pos_linear_combination_of_between`,
  `Papers.arxiv_2105_14537.fareyParallelogram`, `Papers.arxiv_2105_14537.fareyEdgeTriangle`,
  `Papers.arxiv_2105_14537.baseTriangle`: Farey edges $\mathcal{G}_1$, mediants, Cauchy--Haros
  positive coordinates, and Lebesgue area and lattice-point theorems for $P_v$, $\Delta_v$, and
  $\Delta_0$.

## Source correspondence

- Equation (1.5): `Papers.arxiv_2105_14537.PosRatPair`,
  `Papers.arxiv_2105_14537.posRatSet_eq_sdiff_multiples`.
- Equation (2.1): `Papers.arxiv_2105_14537.PosRatPair.orderIsoPosRat`,
  `Papers.arxiv_2105_14537.posRatToPosRealHom`,
  `Papers.arxiv_2105_14537.posRatToPosRealHom_injective`,
  `Papers.arxiv_2105_14537.dense_posRatPair_in_Ioi`,
  `Papers.arxiv_2105_14537.Ioi_subset_closure_posRatPair`.
- Equation (2.2): `Papers.arxiv_2105_14537.FareyVertex`,
  `Papers.arxiv_2105_14537.FareyVertex.zero`, `Papers.arxiv_2105_14537.FareyVertex.infty`,
  `Papers.arxiv_2105_14537.FareyVertex.eq_zero_or_eq_infty_or_exists_posRatPair`.
- Equation (2.3): `Papers.arxiv_2105_14537.FareyVertex.det`,
  `Papers.arxiv_2105_14537.IsFareyEdge`, `Papers.arxiv_2105_14537.FareyEdge`,
  `Papers.arxiv_2105_14537.fareySimpleGraph`.
- Equation (2.4): `Papers.arxiv_2105_14537.fareyParallelogram`,
  `Papers.arxiv_2105_14537.IsFareyEdge.volume_real_fareyParallelogram`,
  `Papers.arxiv_2105_14537.IsFareyEdge.nat_mem_fareyParallelogram_eq`.
- Equation (2.5): `Papers.arxiv_2105_14537.fareyEdgeTriangle`,
  `Papers.arxiv_2105_14537.IsFareyEdge.volume_real_fareyEdgeTriangle`,
  `Papers.arxiv_2105_14537.IsFareyEdge.nat_mem_fareyEdgeTriangle_eq`.
- Equation (2.6): `Papers.arxiv_2105_14537.IsFareyEdge.mediant`,
  `Papers.arxiv_2105_14537.IsFareyEdge.left_mediant`,
  `Papers.arxiv_2105_14537.IsFareyEdge.mediant_right`,
  `Papers.arxiv_2105_14537.IsFareyEdge.exists_pos_linear_combination_of_between`.
- Equation (2.7): `Papers.arxiv_2105_14537.baseTriangle`,
  `Papers.arxiv_2105_14537.volume_real_baseTriangle`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2105_14537

/-! ### Part 1: Farey Vertices $\mathcal{G}_0$ and Reduced Positive Rationals -/

/-- A vertex $\underline{v} = (x, y) \in \mathcal{G}_0$ of the Farey graph, consisting of a
coprime pair of natural numbers representing the projective ratio $y / x \in [0, \infty]$. -/
@[ext]
structure FareyVertex where
  /-- First coordinate $x \in \mathbb{N}$ (denominator in $v = y / x$). -/
  x : ℕ
  /-- Second coordinate $y \in \mathbb{N}$ (numerator in $v = y / x$). -/
  y : ℕ
  /-- Coprimality $\gcd(x, y) = 1$. -/
  coprime : Nat.Coprime x y

namespace FareyVertex

/-- Decidable equality on `FareyVertex` via coordinates `(x, y)`. -/
instance instDecidableEq : DecidableEq FareyVertex := fun a b ↦
  decidable_of_iff (a.x = b.x ∧ a.y = b.y)
    ⟨fun ⟨hx, hy⟩ ↦ FareyVertex.ext hx hy, fun h ↦ by subst h; exact ⟨rfl, rfl⟩⟩

/-- Underlying coordinate pair `(v.x, v.y) : ℕ × ℕ` of a Farey vertex. -/
@[expose] def toProd (v : FareyVertex) : ℕ × ℕ := (v.x, v.y)
lemma toProd_def (v : FareyVertex) : v.toProd = (v.x, v.y) := rfl
@[simp, grind =] lemma toProd_fst (v : FareyVertex) : v.toProd.1 = v.x := rfl
@[simp, grind =] lemma toProd_snd (v : FareyVertex) : v.toProd.2 = v.y := rfl
lemma toProd_injective : Function.Injective toProd := fun _ _ h ↦
  FareyVertex.ext (congrArg Prod.fst h) (congrArg Prod.snd h)

/-- Countability of `FareyVertex`. -/
instance instCountable : Countable FareyVertex := toProd_injective.countable
/-- Infinitude of `FareyVertex`. -/
instance instInfinite : Infinite FareyVertex :=
  Infinite.of_injective (fun n : ℕ ↦ (⟨1, n, Nat.coprime_one_left n⟩ : FareyVertex))
    (fun _ _ h ↦ congrArg y h)

/-- Real planar embedding `(v.x, v.y) : ℝ × ℝ` of a Farey vertex. -/
@[expose] def toRealProd (v : FareyVertex) : ℝ × ℝ := (v.x, v.y)
lemma toRealProd_def (v : FareyVertex) : v.toRealProd = ((v.x : ℝ), (v.y : ℝ)) := rfl
@[simp, grind =] lemma toRealProd_fst (v : FareyVertex) : v.toRealProd.1 = v.x := rfl
@[simp, grind =] lemma toRealProd_snd (v : FareyVertex) : v.toRealProd.2 = v.y := rfl

/-- The boundary vertex $\underline{0} = (1, 0) \in \mathcal{G}_0$. -/
@[expose] def zero : FareyVertex := ⟨1, 0, Nat.coprime_one_left 0⟩
/-- The boundary vertex $\underline{\infty} = (0, 1) \in \mathcal{G}_0$. -/
@[expose] def infty : FareyVertex := ⟨0, 1, (Nat.coprime_zero_left 1).mpr rfl⟩
/-- The central vertex $\underline{1} = (1, 1) \in \mathcal{G}_0$. -/
@[expose] def one : FareyVertex := ⟨1, 1, Nat.coprime_one_left 1⟩

lemma zero_def : zero = ⟨1, 0, Nat.coprime_one_left 0⟩ := rfl
lemma infty_def : infty = ⟨0, 1, (Nat.coprime_zero_left 1).mpr rfl⟩ := rfl
lemma one_def : one = ⟨1, 1, Nat.coprime_one_left 1⟩ := rfl
@[simp, grind =] lemma zero_x : zero.x = 1 := rfl
@[simp, grind =] lemma zero_y : zero.y = 0 := rfl
@[simp, grind =] lemma infty_x : infty.x = 0 := rfl
@[simp, grind =] lemma infty_y : infty.y = 1 := rfl
@[simp, grind =] lemma one_x : one.x = 1 := rfl
@[simp, grind =] lemma one_y : one.y = 1 := rfl

/-- Inhabited instance on `FareyVertex` defaulted to `FareyVertex.one`. -/
instance instInhabited : Inhabited FareyVertex := ⟨one⟩

/-- The $\ell^1$ norm $|v|_1 = x + y$ of a Farey vertex $v = (x, y)$. -/
@[expose] def l1Norm (v : FareyVertex) : ℕ := v.x + v.y
lemma l1Norm_def (v : FareyVertex) : v.l1Norm = v.x + v.y := rfl
@[simp, grind =] lemma l1Norm_zero : zero.l1Norm = 1 := rfl
@[simp, grind =] lemma l1Norm_infty : infty.l1Norm = 1 := rfl
@[simp, grind =] lemma l1Norm_one : one.l1Norm = 2 := rfl

/-- Every Farey vertex has $\ell^1$ norm at least $1$, since $(0, 0)$ is not coprime. -/
lemma one_le_l1Norm (v : FareyVertex) : 1 ≤ v.l1Norm := by
  rw [l1Norm_def]; by_contra h; have hcop := v.coprime
  rw [show v.x = 0 by omega, show v.y = 0 by omega] at hcop
  exact Nat.not_coprime_zero_zero hcop

/-- A Farey vertex has $x = 0$ if and only if it equals $\underline{\infty} = (0, 1)$. -/
@[simp, grind =] lemma x_eq_zero_iff {v : FareyVertex} : v.x = 0 ↔ v = infty :=
  ⟨fun hx ↦ have hcop := v.coprime; FareyVertex.ext hx (by simpa [hx] using hcop),
    fun h ↦ by subst h; rfl⟩

/-- A Farey vertex has $y = 0$ if and only if it equals $\underline{0} = (1, 0)$. -/
@[simp, grind =] lemma y_eq_zero_iff {v : FareyVertex} : v.y = 0 ↔ v = zero :=
  ⟨fun hy ↦ have hcop := v.coprime; FareyVertex.ext (by simpa [hy] using hcop) hy,
    fun h ↦ by subst h; rfl⟩

/-- Total order on `FareyVertex` induced by the projective slope $y / x \in [0, \infty]$. -/
instance instLinearOrder : LinearOrder FareyVertex where
  le u w := u.y * w.x ≤ u.x * w.y
  lt u w := u.y * w.x < u.x * w.y
  le_refl u := by simp [mul_comm]
  le_trans u v w huv hvw := by
    rcases Nat.eq_zero_or_pos v.x with hvx | hvx
    · rw [x_eq_zero_iff.mp hvx, infty_x, infty_y, one_mul, zero_mul, Nat.le_zero] at hvw
      simp [hvw]
    · apply Nat.le_of_mul_le_mul_right _ hvx
      nlinarith
  le_antisymm u w huv hwu := FareyVertex.ext
    (Nat.dvd_antisymm (u.coprime.dvd_of_dvd_mul_right ⟨w.y, by linarith⟩)
      (w.coprime.dvd_of_dvd_mul_right ⟨u.y, by linarith⟩))
    (Nat.dvd_antisymm (u.coprime.symm.dvd_of_dvd_mul_right ⟨w.x, by linarith⟩)
      (w.coprime.symm.dvd_of_dvd_mul_right ⟨u.x, by linarith⟩))
  le_total u w := by
    rcases Nat.le_total (u.y * w.x) (u.x * w.y) with h | h
    · exact Or.inl h
    · exact Or.inr (by linarith)
  lt_iff_le_not_ge u w := by
    show u.y * w.x < u.x * w.y ↔ u.y * w.x ≤ u.x * w.y ∧ ¬ w.y * u.x ≤ w.x * u.y
    rw [mul_comm w.y u.x, mul_comm w.x u.y]; omega
  toDecidableLE u w := inferInstanceAs (Decidable (u.y * w.x ≤ u.x * w.y))
  toDecidableLT u w := inferInstanceAs (Decidable (u.y * w.x < u.x * w.y))
  toDecidableEq := inferInstance

lemma le_iff {u w : FareyVertex} : u ≤ w ↔ u.y * w.x ≤ u.x * w.y := Iff.rfl
lemma lt_iff {u w : FareyVertex} : u < w ↔ u.y * w.x < u.x * w.y := Iff.rfl

/-- `FareyVertex.zero` is the least element $\bot$ of `FareyVertex`. -/
instance instOrderBot : OrderBot FareyVertex where bot := zero; bot_le w := by simp [le_iff]
/-- `FareyVertex.infty` is the greatest element $\top$ of `FareyVertex`. -/
instance instOrderTop : OrderTop FareyVertex where top := infty; le_top u := by simp [le_iff]
@[simp, grind =] lemma bot_eq_zero : (⊥ : FareyVertex) = zero := rfl
@[simp, grind =] lemma top_eq_infty : (⊤ : FareyVertex) = infty := rfl
lemma zero_le (u : FareyVertex) : zero ≤ u := bot_le
lemma le_infty (u : FareyVertex) : u ≤ infty := le_top
lemma zero_lt_infty : zero < infty := by decide

end FareyVertex

/-- A reduced positive rational pair $\underline{v} = (x, y) \in \underline{\mathbb{Q}}^+$,
representing $v = y / x \in \mathbb{Q}^+$ with strictly positive coprime coordinates. -/
@[ext]
structure PosRatPair where
  /-- Strictly positive denominator coordinate $x \in \mathbb{N}^+$. -/
  x : ℕ
  /-- Strictly positive numerator coordinate $y \in \mathbb{N}^+$. -/
  y : ℕ
  /-- Positivity $0 < x$. -/
  x_pos : 0 < x
  /-- Positivity $0 < y$. -/
  y_pos : 0 < y
  /-- Coprimality $\gcd(x, y) = 1$. -/
  coprime : Nat.Coprime x y

/-- Decidable equality on `PosRatPair` via coordinates `(x, y)`. -/
instance PosRatPair.instDecidableEq : DecidableEq PosRatPair := fun a b ↦
  decidable_of_iff (a.x = b.x ∧ a.y = b.y)
    ⟨fun ⟨hx, hy⟩ ↦ PosRatPair.ext hx hy, fun h ↦ by subst h; exact ⟨rfl, rfl⟩⟩

/-- Set characterization of reduced positive rational pairs as $(\mathbb{N}^+ \times \mathbb{N}^+)
\setminus \mathbb{N}^{++} \bullet (\mathbb{N}^+ \times \mathbb{N}^+)$. -/
theorem posRatSet_eq_sdiff_multiples :
    {(x, y) : ℕ × ℕ | 0 < x ∧ 0 < y ∧ Nat.Coprime x y} =
      {p : ℕ × ℕ | 0 < p.1 ∧ 0 < p.2} \
        {q : ℕ × ℕ | ∃ n > 1, ∃ p : ℕ × ℕ, 0 < p.1 ∧ 0 < p.2 ∧ q = (n * p.1, n * p.2)} := by
  ext ⟨x, y⟩
  simp only [Set.mem_ofPred_eq, Set.mem_sdiff, Prod.mk.injEq]
  constructor
  · rintro ⟨hx, hy, hcop⟩
    refine ⟨⟨hx, hy⟩, ?_⟩
    rintro ⟨n, hn, ⟨px, py⟩, -, -, rfl, rfl⟩
    have hdvd : n ∣ Nat.gcd (n * px) (n * py) :=
      Nat.dvd_gcd (Nat.dvd_mul_right n px) (Nat.dvd_mul_right n py)
    rw [hcop.gcd_eq_one, Nat.dvd_one] at hdvd; omega
  · rintro ⟨⟨hx, hy⟩, hno⟩
    refine ⟨hx, hy, ?_⟩
    rw [Nat.coprime_iff_gcd_eq_one]
    set d := Nat.gcd x y
    have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left y hx
    by_contra hd1
    have hdx : d * (x / d) = x := Nat.mul_div_cancel' (Nat.gcd_dvd_left x y)
    have hdy : d * (y / d) = y := Nat.mul_div_cancel' (Nat.gcd_dvd_right x y)
    have hqx : 0 < x / d := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hdx; omega
    have hqy : 0 < y / d := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hdy; omega
    exact hno ⟨d, by omega, (x / d, y / d), hqx, hqy, hdx.symm, hdy.symm⟩

namespace PosRatPair

/-- The unit pair $\underline{1} = (1, 1) \in \underline{\mathbb{Q}}^+$. -/
@[expose] def one : PosRatPair := ⟨1, 1, Nat.one_pos, Nat.one_pos, Nat.coprime_one_left 1⟩
lemma one_def : one = ⟨1, 1, Nat.one_pos, Nat.one_pos, Nat.coprime_one_left 1⟩ := rfl
@[simp, grind =] lemma one_x : one.x = 1 := rfl
@[simp, grind =] lemma one_y : one.y = 1 := rfl

/-- Inhabited instance on `PosRatPair` defaulted to `PosRatPair.one`. -/
instance instInhabited : Inhabited PosRatPair := ⟨one⟩

/-- The $\ell^1$ norm $|v|_1 = x + y$ of $v = (x, y) \in \underline{\mathbb{Q}}^+$. -/
@[expose] def l1Norm (v : PosRatPair) : ℕ := v.x + v.y
lemma l1Norm_def (v : PosRatPair) : v.l1Norm = v.x + v.y := rfl
@[simp, grind =] lemma l1Norm_one : one.l1Norm = 2 := rfl
lemma two_le_l1Norm (v : PosRatPair) : 2 ≤ v.l1Norm := by
  have := v.x_pos; have := v.y_pos; rw [l1Norm_def]; omega

/-- Embedding $\underline{\mathbb{Q}}^+ \hookrightarrow \mathcal{G}_0$. -/
@[expose] def toVertex (v : PosRatPair) : FareyVertex := ⟨v.x, v.y, v.coprime⟩
/-- Coercion from `PosRatPair` to `FareyVertex`. -/
instance instCoeFareyVertex : Coe PosRatPair FareyVertex := ⟨toVertex⟩
lemma toVertex_def (v : PosRatPair) : v.toVertex = ⟨v.x, v.y, v.coprime⟩ := rfl
@[simp, grind =] lemma toVertex_x (v : PosRatPair) : (v : FareyVertex).x = v.x := rfl
@[simp, grind =] lemma toVertex_y (v : PosRatPair) : (v : FareyVertex).y = v.y := rfl
@[simp, grind =] lemma toVertex_one : (one : FareyVertex) = FareyVertex.one := rfl
@[simp, grind =] lemma l1Norm_toVertex (v : PosRatPair) : (v : FareyVertex).l1Norm = v.l1Norm := rfl
lemma toVertex_injective : Function.Injective toVertex := fun _ _ h ↦
  PosRatPair.ext (congrArg FareyVertex.x h) (congrArg FareyVertex.y h)
@[simp, grind =] lemma toVertex_inj {u w : PosRatPair} :
    (u : FareyVertex) = (w : FareyVertex) ↔ u = w := toVertex_injective.eq_iff

/-- Countability of `PosRatPair`. -/
instance instCountable : Countable PosRatPair := toVertex_injective.countable
/-- Infinitude of `PosRatPair`. -/
instance instInfinite : Infinite PosRatPair :=
  Infinite.of_injective
    (fun n : ℕ ↦ (⟨1, n + 1, Nat.one_pos, Nat.succ_pos n, Nat.coprime_one_left _⟩ : PosRatPair))
    (fun _ _ h ↦ Nat.succ.inj (congrArg y h))

lemma zero_lt_toVertex (v : PosRatPair) : FareyVertex.zero < (v : FareyVertex) := by
  simpa [FareyVertex.lt_iff] using v.y_pos
lemma toVertex_lt_infty (v : PosRatPair) : (v : FareyVertex) < FareyVertex.infty := by
  simpa [FareyVertex.lt_iff] using v.x_pos
@[simp] lemma toVertex_ne_zero (v : PosRatPair) : (v : FareyVertex) ≠ FareyVertex.zero :=
  (zero_lt_toVertex v).ne'
@[simp] lemma toVertex_ne_infty (v : PosRatPair) : (v : FareyVertex) ≠ FareyVertex.infty :=
  (toVertex_lt_infty v).ne

/-- Total order on `PosRatPair` induced by `PosRatPair.toVertex`. -/
instance instLinearOrder : LinearOrder PosRatPair where
  le u w := (u : FareyVertex) ≤ (w : FareyVertex)
  lt u w := (u : FareyVertex) < (w : FareyVertex)
  le_refl u := le_refl (u : FareyVertex)
  le_trans _ _ _ := le_trans
  le_antisymm _ _ h₁ h₂ := toVertex_injective (le_antisymm h₁ h₂)
  le_total u w := le_total (u : FareyVertex) (w : FareyVertex)
  lt_iff_le_not_ge u w := lt_iff_le_not_ge (a := (u : FareyVertex)) (b := (w : FareyVertex))
  toDecidableLE u w := inferInstanceAs (Decidable ((u : FareyVertex) ≤ (w : FareyVertex)))
  toDecidableLT u w := inferInstanceAs (Decidable ((u : FareyVertex) < (w : FareyVertex)))
  toDecidableEq := inferInstance

lemma le_iff {u w : PosRatPair} : u ≤ w ↔ u.y * w.x ≤ u.x * w.y := Iff.rfl
lemma lt_iff {u w : PosRatPair} : u < w ↔ u.y * w.x < u.x * w.y := Iff.rfl
@[simp, grind =] lemma toVertex_le_toVertex {u w : PosRatPair} :
    (u : FareyVertex) ≤ (w : FareyVertex) ↔ u ≤ w := Iff.rfl
@[simp, grind =] lemma toVertex_lt_toVertex {u w : PosRatPair} :
    (u : FareyVertex) < (w : FareyVertex) ↔ u < w := Iff.rfl
lemma strictMono_toVertex : StrictMono toVertex := fun _ _ h ↦ h

/-- The positive rational number $y / x \in \mathbb{Q}$ represented by $v = (x, y)$. -/
@[expose] def toRat (v : PosRatPair) : ℚ := (v.y : ℚ) / (v.x : ℚ)
lemma toRat_def (v : PosRatPair) : v.toRat = (v.y : ℚ) / (v.x : ℚ) := rfl
@[simp, grind =] lemma toRat_one : one.toRat = 1 := by simp [toRat_def]
lemma toRat_pos (v : PosRatPair) : 0 < v.toRat :=
  div_pos (Nat.cast_pos.mpr v.y_pos) (Nat.cast_pos.mpr v.x_pos)

@[simp, grind =] lemma num_toRat (v : PosRatPair) : v.toRat.num = (v.y : ℤ) := by
  rw [toRat_def, ← Int.cast_natCast v.y, ← Int.cast_natCast v.x]
  exact Rat.num_div_eq_of_coprime (Int.natCast_pos.mpr v.x_pos) (by simpa using v.coprime.symm)

@[simp, grind =] lemma den_toRat (v : PosRatPair) : v.toRat.den = v.x := by
  apply Int.ofNat_inj.mp; rw [toRat_def, ← Int.cast_natCast v.y, ← Int.cast_natCast v.x]
  exact Rat.den_div_eq_of_coprime (Int.natCast_pos.mpr v.x_pos) (by simpa using v.coprime.symm)

/-- Order isomorphism $\underline{\mathbb{Q}}^+ \simeq_o \{q : \mathbb{Q} // 0 < q\}$. -/
@[expose] def orderIsoPosRat : PosRatPair ≃o {q : ℚ // 0 < q} where
  toFun v := ⟨v.toRat, v.toRat_pos⟩
  invFun q :=
    ⟨q.1.den, q.1.num.natAbs, q.1.den_pos,
      Int.natAbs_pos.mpr (Rat.num_pos.mpr q.2).ne', q.1.reduced.symm⟩
  left_inv v := by ext <;> simp
  right_inv q := by
    ext
    have hnum : 0 ≤ q.1.num := (Rat.num_pos.mpr q.2).le
    have hnat : ((q.1.num.natAbs : ℕ) : ℚ) = (q.1.num : ℚ) := by
      rw [← Int.cast_natCast, Int.natAbs_of_nonneg hnum]
    simpa [toRat_def, hnat] using q.1.num_div_den
  map_rel_iff' {u w} := by
    change u.toRat ≤ w.toRat ↔ u ≤ w
    rw [toRat_def, toRat_def,
      div_le_div_iff₀ (Nat.cast_pos.mpr u.x_pos) (Nat.cast_pos.mpr w.x_pos)]
    have hle : (u.y : ℚ) * (w.x : ℚ) ≤ (w.y : ℚ) * (u.x : ℚ) ↔ u.y * w.x ≤ u.x * w.y := by
      rw [mul_comm (w.y : ℚ) (u.x : ℚ)]; exact_mod_cast Iff.rfl
    exact hle.trans le_iff.symm

@[simp, grind =] lemma coe_orderIsoPosRat_apply (v : PosRatPair) :
    (orderIsoPosRat v : ℚ) = v.toRat := rfl
@[simp, grind =] lemma orderIsoPosRat_symm_apply_x (q : {q : ℚ // 0 < q}) :
    (orderIsoPosRat.symm q).x = q.1.den := rfl
@[simp, grind =] lemma orderIsoPosRat_symm_apply_y (q : {q : ℚ // 0 < q}) :
    (orderIsoPosRat.symm q).y = q.1.num.natAbs := rfl

end PosRatPair

/-- Decomposition $\mathcal{G}_0 = \{\underline{0}\} \amalg \{\underline{\infty}\} \amalg
\underline{\mathbb{Q}}^+$. -/
theorem FareyVertex.eq_zero_or_eq_infty_or_exists_posRatPair (u : FareyVertex) :
    u = FareyVertex.zero ∨ u = FareyVertex.infty ∨ ∃ v : PosRatPair, u = v := by
  rcases Nat.eq_zero_or_pos u.x with hx | hx
  · exact Or.inr (Or.inl (FareyVertex.x_eq_zero_iff.mp hx))
  · rcases Nat.eq_zero_or_pos u.y with hy | hy
    · exact Or.inl (FareyVertex.y_eq_zero_iff.mp hy)
    · exact Or.inr (Or.inr ⟨⟨u.x, u.y, hx, hy, u.coprime⟩, rfl⟩)

/-- Canonical multiplicative group homomorphism $\mathbb{Q}^+ \hookrightarrow \mathbb{R}^+$. -/
@[expose] def posRatToPosRealHom : {q : ℚ // 0 < q} →* {r : ℝ // 0 < r} where
  toFun q := ⟨(q.1 : ℝ), Rat.cast_pos.mpr q.2⟩
  map_one' := by ext; simp
  map_mul' a b := by ext; simp

@[simp, grind =] lemma coe_posRatToPosRealHom_apply (q : {q : ℚ // 0 < q}) :
    (posRatToPosRealHom q : ℝ) = (q.1 : ℝ) := rfl
lemma posRatToPosRealHom_injective : Function.Injective posRatToPosRealHom := fun _ _ h ↦
  Subtype.ext (Rat.cast_injective (congrArg Subtype.val h))

/-- Every positive real lies in the closure of the image of `PosRatPair` in `ℝ`. -/
theorem Ioi_subset_closure_posRatPair :
    Set.Ioi (0 : ℝ) ⊆ closure {r : ℝ | ∃ v : PosRatPair, r = (v.toRat : ℝ)} := by
  intro x hx; rw [Set.mem_Ioi] at hx; rw [Metric.mem_closure_iff]; intro ε hε
  obtain ⟨q, hq_lo, hq_hi⟩ := exists_rat_btwn
    (lt_min (max_lt (by linarith) (by linarith)) (max_lt (by linarith) (by linarith)) :
      max 0 (x - ε / 2) < min (x + ε / 2) (x + 1))
  rw [lt_min_iff] at hq_hi
  have hq_pos : 0 < q := by
    exact_mod_cast (le_max_left 0 (x - ε / 2)).trans_lt hq_lo
  let v : PosRatPair := PosRatPair.orderIsoPosRat.symm ⟨q, hq_pos⟩
  have hv_eq : v.toRat = q :=
    congrArg (fun p : {q : ℚ // 0 < q} ↦ (p : ℚ))
      (PosRatPair.orderIsoPosRat.apply_symm_apply ⟨q, hq_pos⟩)
  refine ⟨(q : ℝ), ⟨v, by rw [hv_eq]⟩, ?_⟩
  rw [Real.dist_eq, abs_lt]
  have hleft : x - ε / 2 ≤ max 0 (x - ε / 2) := le_max_right 0 (x - ε / 2)
  exact ⟨by linarith, by linarith⟩

/-- Topological density of the reduced positive rationals in $\mathbb{R}^+ = (0, \infty)$. -/
theorem dense_posRatPair_in_Ioi :
    Dense {p : Set.Ioi (0 : ℝ) | ∃ v : PosRatPair, (p : ℝ) = (v.toRat : ℝ)} := by
  rw [Subtype.dense_iff]
  refine Ioi_subset_closure_posRatPair.trans (closure_mono ?_)
  rintro r ⟨v, rfl⟩
  exact ⟨⟨(v.toRat : ℝ), Rat.cast_pos.mpr v.toRat_pos⟩, ⟨v, rfl⟩, rfl⟩

/-! ### Part 2: Farey Graph Edges $\mathcal{G}_1$, Mediants, Parallelograms, and Triangles -/

/-- Oriented planar determinant $x_- y_+ - y_- x_+ \in \mathbb{Z}$ of two Farey vertices. -/
@[expose]
def FareyVertex.det (u w : FareyVertex) : ℤ := (u.x : ℤ) * (w.y : ℤ) - (u.y : ℤ) * (w.x : ℤ)
lemma FareyVertex.det_def (u w : FareyVertex) :
    u.det w = (u.x : ℤ) * (w.y : ℤ) - (u.y : ℤ) * (w.x : ℤ) := rfl
@[simp, grind =] lemma FareyVertex.det_self (u : FareyVertex) : u.det u = 0 := by
  simp [det_def, mul_comm]
lemma FareyVertex.det_swap (u w : FareyVertex) : w.det u = -u.det w := by simp only [det_def]; ring
lemma FareyVertex.lt_iff_det_pos {u w : FareyVertex} : u < w ↔ 0 < u.det w := by
  rw [FareyVertex.lt_iff, FareyVertex.det_def]; omega
lemma FareyVertex.le_iff_det_nonneg {u w : FareyVertex} : u ≤ w ↔ 0 ≤ u.det w := by
  rw [FareyVertex.le_iff, FareyVertex.det_def]; omega

/-- Two Farey vertices $(u, w)$ form an oriented Farey edge in $\mathcal{G}_1$ when
$u.x \cdot w.y - u.y \cdot w.x = 1$. -/
@[expose] def IsFareyEdge (u w : FareyVertex) : Prop := u.det w = 1
lemma isFareyEdge_def (u w : FareyVertex) : IsFareyEdge u w ↔ u.det w = 1 := Iff.rfl
@[simp, grind =] lemma isFareyEdge_iff {u w : FareyVertex} :
    IsFareyEdge u w ↔ (u.x : ℤ) * (w.y : ℤ) - (u.y : ℤ) * (w.x : ℤ) = 1 := Iff.rfl

/-- Decidability of `IsFareyEdge`. -/
instance instDecidableIsFareyEdge (u w : FareyVertex) : Decidable (IsFareyEdge u w) :=
  inferInstanceAs (Decidable (u.det w = 1))

/-- Bundled type $\mathcal{G}_1$ of oriented edges of the Farey graph. -/
abbrev FareyEdge : Type := {e : FareyVertex × FareyVertex // IsFareyEdge e.1 e.2}

/-- Undirected simple graph structure on `FareyVertex` generated by `IsFareyEdge`. -/
@[expose] def fareySimpleGraph : SimpleGraph FareyVertex where
  Adj u w := IsFareyEdge u w ∨ IsFareyEdge w u
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun u h ↦ by rcases h with h | h <;> simp [isFareyEdge_iff, mul_comm] at h⟩

@[simp, grind =] lemma fareySimpleGraph_adj {u w : FareyVertex} :
    fareySimpleGraph.Adj u w ↔ IsFareyEdge u w ∨ IsFareyEdge w u := Iff.rfl
lemma isFareyEdge_zero_infty : IsFareyEdge FareyVertex.zero FareyVertex.infty := by decide

namespace IsFareyEdge

/-- Every oriented Farey edge $(u, w) \in \mathcal{G}_1$ satisfies $u < w$. -/
lemma lt {u w : FareyVertex} (h : IsFareyEdge u w) : u < w := by
  rw [FareyVertex.lt_iff_det_pos, (isFareyEdge_def u w).mp h]; exact Int.one_pos

lemma x_pos_left {u w : FareyVertex} (h : IsFareyEdge u w) : 0 < u.x := by
  have hdet := isFareyEdge_iff.mp h; by_contra hx
  have hx0 : u.x = 0 := by omega
  rw [hx0] at hdet; have : (0 : ℤ) ≤ (u.y : ℤ) * (w.x : ℤ) := by positivity
  simp only [Nat.cast_zero, zero_mul, zero_sub] at hdet; linarith

lemma y_pos_right {u w : FareyVertex} (h : IsFareyEdge u w) : 0 < w.y := by
  have hdet := isFareyEdge_iff.mp h; by_contra hy
  have hy0 : w.y = 0 := by omega
  rw [hy0] at hdet; have : (0 : ℤ) ≤ (u.y : ℤ) * (w.x : ℤ) := by positivity
  simp only [Nat.cast_zero, mul_zero, zero_sub] at hdet; linarith

lemma ne_infty_left {u w : FareyVertex} (h : IsFareyEdge u w) : u ≠ FareyVertex.infty :=
  (h.lt.trans_le (FareyVertex.le_infty w)).ne
lemma ne_zero_right {u w : FareyVertex} (h : IsFareyEdge u w) : w ≠ FareyVertex.zero :=
  ((FareyVertex.zero_le u).trans_lt h.lt).ne'

/-- The mediant $v = u + w = (u.x + w.x, u.y + w.y) \in \underline{\mathbb{Q}}^+$. -/
@[expose] def mediant {u w : FareyVertex} (h : IsFareyEdge u w) : PosRatPair where
  x := u.x + w.x
  y := u.y + w.y
  x_pos := Nat.add_pos_left h.x_pos_left w.x
  y_pos := Nat.add_pos_right u.y h.y_pos_right
  coprime := by
    rw [← Nat.isCoprime_iff_coprime]; refine ⟨w.y, -w.x, ?_⟩
    have hdet := isFareyEdge_iff.mp h; push_cast; linear_combination hdet

lemma mediant_def {u w : FareyVertex} (h : IsFareyEdge u w) :
    h.mediant = ⟨u.x + w.x, u.y + w.y, Nat.add_pos_left h.x_pos_left w.x,
      Nat.add_pos_right u.y h.y_pos_right, h.mediant.coprime⟩ := rfl
@[simp, grind =] lemma mediant_x {u w : FareyVertex} (h : IsFareyEdge u w) :
    h.mediant.x = u.x + w.x := rfl
@[simp, grind =] lemma mediant_y {u w : FareyVertex} (h : IsFareyEdge u w) :
    h.mediant.y = u.y + w.y := rfl

/-- Left subdivided Farey edge $(u, u + w) \in \mathcal{G}_1$. -/
lemma left_mediant {u w : FareyVertex} (h : IsFareyEdge u w) : IsFareyEdge u h.mediant := by
  rw [isFareyEdge_iff] at h ⊢; simp; linear_combination h

/-- Right subdivided Farey edge $(u + w, w) \in \mathcal{G}_1$. -/
lemma mediant_right {u w : FareyVertex} (h : IsFareyEdge u w) : IsFareyEdge h.mediant w := by
  rw [isFareyEdge_iff] at h ⊢; simp; linear_combination h

lemma lt_mediant {u w : FareyVertex} (h : IsFareyEdge u w) : u < (h.mediant : FareyVertex) :=
  h.left_mediant.lt
lemma mediant_lt {u w : FareyVertex} (h : IsFareyEdge u w) : (h.mediant : FareyVertex) < w :=
  h.mediant_right.lt

/-- Cauchy--Haros positive linear combination property: for any Farey edge $(u, w) \in
\mathcal{G}_1$ and any vertex $z \in \mathcal{G}_0$ strictly between $u$ and $w$, there exist
strictly positive natural numbers $a, b > 0$ with $z = a u + b w$. -/
theorem exists_pos_linear_combination_of_between {u w z : FareyVertex} (h : IsFareyEdge u w)
    (huz : u < z) (hzw : z < w) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ z.x = a * u.x + b * w.x ∧ z.y = a * u.y + b * w.y := by
  have haZ : 0 < z.det w := FareyVertex.lt_iff_det_pos.mp hzw
  have hbZ : 0 < u.det z := FareyVertex.lt_iff_det_pos.mp huz
  have hdet := isFareyEdge_iff.mp h
  refine ⟨(z.det w).toNat, (u.det z).toNat, Int.pos_iff_toNat_pos.mp haZ,
    Int.pos_iff_toNat_pos.mp hbZ, ?_, ?_⟩ <;>
  · apply Int.ofNat_inj.mp; push_cast
    rw [Int.toNat_of_nonneg haZ.le, Int.toNat_of_nonneg hbZ.le,
      FareyVertex.det_def, FareyVertex.det_def]
    first | linear_combination -(z.x : ℤ) * hdet | linear_combination -(z.y : ℤ) * hdet

end IsFareyEdge

/-- The parallelogram $P_v = \{t_1 u + t_2 w \mid t_1, t_2 \in [0, 1]\} \subseteq \mathbb{R}^2$. -/
@[expose] def fareyParallelogram (u w : FareyVertex) : Set (ℝ × ℝ) :=
  {p | ∃ t₁ ∈ Set.Icc (0 : ℝ) 1, ∃ t₂ ∈ Set.Icc (0 : ℝ) 1,
    p = (t₁ * u.x + t₂ * w.x, t₁ * u.y + t₂ * w.y)}
lemma fareyParallelogram_def (u w : FareyVertex) :
    fareyParallelogram u w = {p | ∃ t₁ ∈ Set.Icc (0 : ℝ) 1, ∃ t₂ ∈ Set.Icc (0 : ℝ) 1,
      p = (t₁ * u.x + t₂ * w.x, t₁ * u.y + t₂ * w.y)} := rfl

/-- The upper half-parallelogram triangle $\Delta_v = \{t_1 u + t_2 w \mid t_1, t_2 \in [0, 1],
1 \le t_1 + t_2\} \subseteq \mathbb{R}^2$. -/
@[expose] def fareyEdgeTriangle (u w : FareyVertex) : Set (ℝ × ℝ) :=
  {p | ∃ t₁ ∈ Set.Icc (0 : ℝ) 1, ∃ t₂ ∈ Set.Icc (0 : ℝ) 1,
    1 ≤ t₁ + t₂ ∧ p = (t₁ * u.x + t₂ * w.x, t₁ * u.y + t₂ * w.y)}
lemma fareyEdgeTriangle_def (u w : FareyVertex) :
    fareyEdgeTriangle u w = {p | ∃ t₁ ∈ Set.Icc (0 : ℝ) 1, ∃ t₂ ∈ Set.Icc (0 : ℝ) 1,
      1 ≤ t₁ + t₂ ∧ p = (t₁ * u.x + t₂ * w.x, t₁ * u.y + t₂ * w.y)} := rfl

/-- The base triangle $\Delta_0 = \{(t_1, t_2) \in [0, 1]^2 \mid t_1 + t_2 \le 1\} \subseteq
\mathbb{R}^2$. -/
@[expose] def baseTriangle : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Set.Icc (0 : ℝ) 1 ∧ p.2 ∈ Set.Icc (0 : ℝ) 1 ∧ p.1 + p.2 ≤ 1}
lemma baseTriangle_def :
    baseTriangle = {p | p.1 ∈ Set.Icc (0 : ℝ) 1 ∧ p.2 ∈ Set.Icc (0 : ℝ) 1 ∧ p.1 + p.2 ≤ 1} := rfl

private def edgeLinearMap (u w : FareyVertex) : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) :=
  LinearMap.prod
    ((u.x : ℝ) • LinearMap.fst ℝ ℝ ℝ + (w.x : ℝ) • LinearMap.snd ℝ ℝ ℝ)
    ((u.y : ℝ) • LinearMap.fst ℝ ℝ ℝ + (w.y : ℝ) • LinearMap.snd ℝ ℝ ℝ)

private lemma edgeLinearMap_apply (u w : FareyVertex) (t : ℝ × ℝ) :
    edgeLinearMap u w t = (t.1 * u.x + t.2 * w.x, t.1 * u.y + t.2 * w.y) := by
  simp [edgeLinearMap, mul_comm]

private lemma det_edgeLinearMap (u w : FareyVertex) :
    LinearMap.det (edgeLinearMap u w) = (u.det w : ℝ) := by
  rw [← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ), Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, edgeLinearMap_apply, FareyVertex.det_def]; ring

private def unitUpperTriangle : Set (ℝ × ℝ) :=
  {t ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 | 1 ≤ t.1 + t.2}

private lemma fareyParallelogram_eq_image (u w : FareyVertex) :
    fareyParallelogram u w = edgeLinearMap u w '' (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) := by
  ext p; simp only [fareyParallelogram_def, Set.mem_ofPred_eq, Set.mem_image, Prod.exists,
    Set.mem_prod, edgeLinearMap_apply]; tauto

private lemma fareyEdgeTriangle_eq_image (u w : FareyVertex) :
    fareyEdgeTriangle u w = edgeLinearMap u w '' unitUpperTriangle := by
  ext p; simp only [fareyEdgeTriangle_def, unitUpperTriangle, Set.mem_ofPred_eq, Set.mem_image,
    Prod.exists, Set.mem_prod, edgeLinearMap_apply]; tauto

private lemma volume_unitSquare :
    MeasureTheory.volume (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) = 1 := by
  rw [MeasureTheory.Measure.volume_eq_prod, MeasureTheory.Measure.prod_prod, Real.volume_Icc]
  norm_num

private lemma volume_isAddHaarMeasure_prod :
    MeasureTheory.Measure.IsAddHaarMeasure
      (MeasureTheory.volume : MeasureTheory.Measure (ℝ × ℝ)) := by
  rw [MeasureTheory.Measure.volume_eq_prod]
  exact MeasureTheory.Measure.prod.instIsAddHaarMeasure _ _

private lemma volume_baseTriangle_and_unitUpperTriangle :
    MeasureTheory.volume baseTriangle = ENNReal.ofReal (1 / 2) ∧
      MeasureTheory.volume unitUpperTriangle = ENNReal.ofReal (1 / 2) := by
  have := volume_isAddHaarMeasure_prod
  let flipMap : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) := -LinearMap.id
  have hflipMap_det : LinearMap.det flipMap = 1 := by
    rw [← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ), Matrix.det_fin_two]
    simp [LinearMap.toMatrix_apply, flipMap]
  have hflip_pre : flipMap ⁻¹' ((fun p : ℝ × ℝ ↦ p + ((1 : ℝ), (1 : ℝ))) ⁻¹' baseTriangle) =
      unitUpperTriangle := by
    ext ⟨x, y⟩
    simp only [Set.mem_preimage, baseTriangle_def, Set.mem_ofPred_eq, Set.mem_Icc,
      unitUpperTriangle, Set.mem_prod, flipMap, LinearMap.neg_apply, LinearMap.id_apply,
      Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg]
    exact ⟨fun ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5⟩ ↦ ⟨⟨⟨by linarith, by linarith⟩,
      ⟨by linarith, by linarith⟩⟩, by linarith⟩, fun ⟨⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, h5⟩ ↦
      ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, by linarith⟩⟩
  have heq_vol : MeasureTheory.volume unitUpperTriangle = MeasureTheory.volume baseTriangle := by
    rw [← hflip_pre, MeasureTheory.Measure.addHaar_preimage_linearMap _ (by simp [hflipMap_det]),
      hflipMap_det, inv_one, abs_one, ENNReal.ofReal_one, one_mul,
      MeasureTheory.measure_preimage_add_right]
  have hunion : baseTriangle ∪ unitUpperTriangle = Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 := by
    ext ⟨x, y⟩; simp only [Set.mem_union, baseTriangle_def, unitUpperTriangle, Set.mem_ofPred_eq,
      Set.mem_prod, Set.mem_Icc]; rcases le_total (x + y) 1 with h | h <;> tauto
  have hinter_zero : MeasureTheory.volume (baseTriangle ∩ unitUpperTriangle) = 0 := by
    let diag : Set (ℝ × ℝ) := {p | p.2 = 1 - p.1}
    have hdiag_meas : MeasurableSet diag :=
      (isClosed_eq continuous_snd (continuous_const.sub continuous_fst)).measurableSet
    have hsub_diag : baseTriangle ∩ unitUpperTriangle ⊆ diag := by
      rintro ⟨x, y⟩ ⟨⟨-, -, hle⟩, ⟨-, hge⟩⟩; change y = 1 - x; linarith
    have hdiag_vol : MeasureTheory.volume diag = 0 := by
      rw [MeasureTheory.Measure.volume_eq_prod, MeasureTheory.Measure.prod_apply hdiag_meas]
      simp [show ∀ x : ℝ, Prod.mk x ⁻¹' diag = {1 - x} from fun x ↦ by ext y; simp [diag]]
    exact MeasureTheory.measure_mono_null hsub_diag hdiag_vol
  have hmeas_b : MeasurableSet baseTriangle := by
    rw [show baseTriangle = (Prod.fst ⁻¹' Set.Icc (0 : ℝ) 1) ∩
      ((Prod.snd ⁻¹' Set.Icc (0 : ℝ) 1) ∩ {p : ℝ × ℝ | p.1 + p.2 ≤ 1}) from
        by ext p; simp [baseTriangle_def]]
    exact ((isClosed_Icc.preimage continuous_fst).inter
      ((isClosed_Icc.preimage continuous_snd).inter
        (isClosed_le (continuous_fst.add continuous_snd) continuous_const))).measurableSet
  have hsum := MeasureTheory.measure_union_add_inter' (μ := MeasureTheory.volume)
    hmeas_b unitUpperTriangle
  rw [hunion, volume_unitSquare, hinter_zero, add_zero, heq_vol] at hsum
  have hfin : MeasureTheory.volume baseTriangle ≠ ⊤ := ne_of_lt <| lt_of_le_of_lt
    (MeasureTheory.measure_mono (hunion ▸ Set.subset_union_left))
    (by rw [volume_unitSquare]; exact ENNReal.one_lt_top)
  have hreal : (MeasureTheory.volume baseTriangle).toReal = 1 / 2 := by
    have h2 := congrArg ENNReal.toReal hsum.symm
    rw [ENNReal.toReal_add hfin hfin, ENNReal.toReal_one] at h2; linarith
  have hbt : MeasureTheory.volume baseTriangle = ENNReal.ofReal (1 / 2) := by
    rw [← hreal, ENNReal.ofReal_toReal hfin]
  exact ⟨hbt, heq_vol.trans hbt⟩

namespace IsFareyEdge

/-- For a Farey edge $(u, w) \in \mathcal{G}_1$, the parallelogram $P_v$ has Lebesgue area $1$. -/
theorem volume_real_fareyParallelogram {u w : FareyVertex} (h : IsFareyEdge u w) :
    MeasureTheory.volume.real (fareyParallelogram u w) = 1 := by
  have := volume_isAddHaarMeasure_prod
  rw [MeasureTheory.measureReal_def, fareyParallelogram_eq_image,
    MeasureTheory.Measure.addHaar_image_linearMap, det_edgeLinearMap, (isFareyEdge_def u w).mp h,
    volume_unitSquare]; norm_num

/-- For a Farey edge $(u, w) \in \mathcal{G}_1$, the lattice points of $\mathbb{N}^2$ inside
$P_v$ are precisely $(0, 0)$, $u$, $u + w$, and $w$. -/
theorem nat_mem_fareyParallelogram_eq {u w : FareyVertex} (h : IsFareyEdge u w) :
    {q : ℕ × ℕ | ((q.1 : ℝ), (q.2 : ℝ)) ∈ fareyParallelogram u w} =
      {(0, 0), (u.x, u.y), (h.mediant.x, h.mediant.y), (w.x, w.y)} := by
  have hdetR : (u.x : ℝ) * (w.y : ℝ) - (u.y : ℝ) * (w.x : ℝ) = 1 := by
    exact_mod_cast isFareyEdge_iff.mp h
  ext ⟨qx, qy⟩
  simp only [Set.mem_ofPred_eq, fareyParallelogram_def, Set.mem_Icc, Prod.mk.injEq,
    Set.mem_insert_iff, Set.mem_singleton_iff, mediant_x, mediant_y]
  constructor
  · rintro ⟨t₁, ⟨ht₁0, ht₁1⟩, t₂, ⟨ht₂0, ht₂1⟩, hqx, hqy⟩
    let a : ℤ := (qx : ℤ) * (w.y : ℤ) - (qy : ℤ) * (w.x : ℤ)
    let b : ℤ := (u.x : ℤ) * (qy : ℤ) - (u.y : ℤ) * (qx : ℤ)
    have ht₁_eq : t₁ = (a : ℝ) := by
      have : (a : ℝ) = (qx : ℝ) * w.y - (qy : ℝ) * w.x := by simp [a]
      rw [this, hqx, hqy]; linear_combination -t₁ * hdetR
    have ht₂_eq : t₂ = (b : ℝ) := by
      have : (b : ℝ) = (u.x : ℝ) * qy - (u.y : ℝ) * qx := by simp [b]
      rw [this, hqx, hqy]; linear_combination -t₂ * hdetR
    have ha01 : a = 0 ∨ a = 1 := by
      have : (0 : ℤ) ≤ a := by exact_mod_cast (ht₁_eq ▸ ht₁0 : (0 : ℝ) ≤ a)
      have : a ≤ 1 := by exact_mod_cast (ht₁_eq ▸ ht₁1 : (a : ℝ) ≤ 1)
      omega
    have hb01 : b = 0 ∨ b = 1 := by
      have : (0 : ℤ) ≤ b := by exact_mod_cast (ht₂_eq ▸ ht₂0 : (0 : ℝ) ≤ b)
      have : b ≤ 1 := by exact_mod_cast (ht₂_eq ▸ ht₂1 : (b : ℝ) ≤ 1)
      omega
    rcases ha01 with ha | ha <;> rcases hb01 with hb | hb
    · left; simp only [ht₁_eq, ht₂_eq, ha, hb, Int.cast_zero, zero_mul, add_zero,
        Nat.cast_eq_zero] at hqx hqy; exact ⟨hqx, hqy⟩
    · right; right; right; simp only [ht₁_eq, ht₂_eq, ha, hb, Int.cast_zero, Int.cast_one,
        zero_mul, one_mul, zero_add, Nat.cast_inj] at hqx hqy; exact ⟨hqx, hqy⟩
    · right; left; simp only [ht₁_eq, ht₂_eq, ha, hb, Int.cast_zero, Int.cast_one, zero_mul,
        one_mul, add_zero, Nat.cast_inj] at hqx hqy; exact ⟨hqx, hqy⟩
    · right; right; left
      have hx' : (qx : ℝ) = ((u.x + w.x : ℕ) : ℝ) := by simp [hqx, ht₁_eq, ht₂_eq, ha, hb]
      have hy' : (qy : ℝ) = ((u.y + w.y : ℕ) : ℝ) := by simp [hqy, ht₁_eq, ht₂_eq, ha, hb]
      exact ⟨Nat.cast_inj.mp hx', Nat.cast_inj.mp hy'⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨0, ⟨le_rfl, zero_le_one⟩, 0, ⟨le_rfl, zero_le_one⟩, by simp, by simp⟩
    · exact ⟨1, ⟨zero_le_one, le_rfl⟩, 0, ⟨le_rfl, zero_le_one⟩, by simp, by simp⟩
    · exact ⟨1, ⟨zero_le_one, le_rfl⟩, 1, ⟨zero_le_one, le_rfl⟩, by push_cast; ring,
        by push_cast; ring⟩
    · exact ⟨0, ⟨le_rfl, zero_le_one⟩, 1, ⟨zero_le_one, le_rfl⟩, by simp, by simp⟩

/-- For a Farey edge $(u, w) \in \mathcal{G}_1$, the triangle $\Delta_v$ has Lebesgue area
$1 / 2$. -/
theorem volume_real_fareyEdgeTriangle {u w : FareyVertex} (h : IsFareyEdge u w) :
    MeasureTheory.volume.real (fareyEdgeTriangle u w) = 1 / 2 := by
  have := volume_isAddHaarMeasure_prod
  rw [MeasureTheory.measureReal_def, fareyEdgeTriangle_eq_image,
    MeasureTheory.Measure.addHaar_image_linearMap, det_edgeLinearMap, (isFareyEdge_def u w).mp h,
    volume_baseTriangle_and_unitUpperTriangle.2]; norm_num

/-- For a Farey edge $(u, w) \in \mathcal{G}_1$, the lattice points of $\mathbb{N}^2$ inside
$\Delta_v$ are precisely $u$, $u + w$, and $w$. -/
theorem nat_mem_fareyEdgeTriangle_eq {u w : FareyVertex} (h : IsFareyEdge u w) :
    {q : ℕ × ℕ | ((q.1 : ℝ), (q.2 : ℝ)) ∈ fareyEdgeTriangle u w} =
      {(u.x, u.y), (h.mediant.x, h.mediant.y), (w.x, w.y)} := by
  ext ⟨qx, qy⟩
  have hsub : ((qx : ℝ), (qy : ℝ)) ∈ fareyEdgeTriangle u w →
      ((qx : ℝ), (qy : ℝ)) ∈ fareyParallelogram u w := by
    rintro ⟨t₁, ht₁, t₂, ht₂, -, hp⟩; exact ⟨t₁, ht₁, t₂, ht₂, hp⟩
  constructor
  · intro hmem
    have hp : (qx, qy) ∈ ({(0, 0), (u.x, u.y), (h.mediant.x, h.mediant.y), (w.x, w.y)} :
        Set (ℕ × ℕ)) := by rw [← h.nat_mem_fareyParallelogram_eq]; exact hsub hmem
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hp ⊢
    rcases hp with ⟨hqx0, hqy0⟩ | hrest
    · exfalso; rcases hmem with ⟨t₁, -, t₂, -, hsum, hxy⟩; obtain ⟨h0x, h0y⟩ := Prod.mk.inj hxy
      have hdetR : (u.x : ℝ) * (w.y : ℝ) - (u.y : ℝ) * (w.x : ℝ) = 1 := by
        exact_mod_cast isFareyEdge_iff.mp h
      have h0x' : t₁ * (u.x : ℝ) + t₂ * (w.x : ℝ) = 0 := by simpa [hqx0] using h0x.symm
      have h0y' : t₁ * (u.y : ℝ) + t₂ * (w.y : ℝ) = 0 := by simpa [hqy0] using h0y.symm
      have ht₁z : t₁ = 0 := by linear_combination (w.y : ℝ) * h0x' - (w.x : ℝ) * h0y' - t₁ * hdetR
      have ht₂z : t₂ = 0 := by linear_combination -(u.y : ℝ) * h0x' + (u.x : ℝ) * h0y' - t₂ * hdetR
      linarith
    · exact hrest
  · simp only [Set.mem_ofPred_eq, fareyEdgeTriangle_def, Set.mem_Icc, Prod.mk.injEq,
      Set.mem_insert_iff, Set.mem_singleton_iff, mediant_x, mediant_y]
    rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨1, ⟨zero_le_one, le_rfl⟩, 0, ⟨le_rfl, zero_le_one⟩, by norm_num, by simp, by simp⟩
    · exact ⟨1, ⟨zero_le_one, le_rfl⟩, 1, ⟨zero_le_one, le_rfl⟩, by norm_num,
        by push_cast; ring, by push_cast; ring⟩
    · exact ⟨0, ⟨le_rfl, zero_le_one⟩, 1, ⟨zero_le_one, le_rfl⟩, by norm_num, by simp, by simp⟩

end IsFareyEdge

/-- The Lebesgue area of the base triangle $\Delta_0$ is $1 / 2$. -/
theorem volume_real_baseTriangle : MeasureTheory.volume.real baseTriangle = 1 / 2 := by
  rw [MeasureTheory.measureReal_def, volume_baseTriangle_and_unitUpperTriangle.1,
    ENNReal.toReal_ofReal (by positivity)]



end Papers.arxiv_2105_14537
