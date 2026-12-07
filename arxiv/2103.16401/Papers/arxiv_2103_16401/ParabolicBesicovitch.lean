module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pertti Mattila, "Parabolic rectifiability,
   tangent planes and tangent measures", arXiv:2103.16401 (v4), https://arxiv.org/abs/2103.16401.
   Original paper copyright (c) 2021 Pertti Mattila, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Covering.Differentiation
public import Mathlib.Topology.EMetricSpace.Weak

import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-!
# Parabolic Besicovitch Covering and Radon Differentiation

This module establishes Itoh's (2018) Besicovitch covering property and Lebesgue / Radon–Nikodym
differentiation on $\mathbb{R}^n \times \mathbb{R}$ (`ParabolicProd n`) along concentric parabolic
boxes $B_\infty((x, t), r) = \overline{B}(x, r) \times [t - r^2, t + r^2]$ for the maximum gauge
$\max\{\|x - y\|, \sqrt{|t - s|}\}$, proved in Lean with standard axioms. When two parabolic boxes
intersect, $|t_1 - t_2| \le r_1^2 + r_2^2$ holds without cross terms; combining this with a
small/large scale split gives a dimension-only satellite bound (`exists_parabolicSatellite_bound`),
transfinite Besicovitch coverings, a `VitaliFamily` (`parabolicBoxVitaliFamily`), and Radon
differentiation (`ae_tendsto_rnDeriv_parabolicBox`, `ae_tendsto_measure_inter_parabolicBox_div`,
`ae_tendsto_average_parabolicBox`, `ae_tendsto_lintegral_edist_rnDeriv_parabolicBox`).

## Main declarations

* `ParabolicProd`, `parabolicBox`, `parabolicMaxDist`,
  `mem_parabolicBox_iff`: space-time carrier `ℝ^n × ℝ`, closed parabolic boxes, and
  characterization via the parabolic maximum gauge.
* `exists_parabolicSatellite_bound`: dimension-only bound `N` ruling out parabolic
  satellite configurations of `N + 1` boxes for `τ = 101 / 100`.
* `exists_disjoint_parabolicBox_covering_families`,
  `exists_disjoint_parabolicBox_covering_ae`: topological and measurable parabolic
  Besicovitch covering theorems.
* `parabolicBoxVitaliFamily`,
  `ae_tendsto_measure_inter_parabolicBox_div`,
  `ae_tendsto_rnDeriv_parabolicBox`, `ae_tendsto_average_parabolicBox`,
  `ae_tendsto_lintegral_edist_rnDeriv_parabolicBox`: the parabolic box `VitaliFamily`
  and almost-everywhere Lebesgue / Radon–Nikodym differentiation theorems.

## Source correspondence

* Section 4, Lemma 4.5(2) (`\label{tanlemma}`, lines 480–486 of `arXiv:2103.16401v4`), citing
  T. Itoh, *The Besicovitch covering theorem for parabolic balls in Euclidean space*, Hiroshima
  Math. J. 48 (2018), 279–289 (`[Ito18]`): density and Radon–Nikodym differentiation for Radon
  measures on $\mathbb{R}^n \times \mathbb{R}$ under $\|(x, t)\| = \max\{|x|, \sqrt{|t|}\}$.

-/

@[expose] public section

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2103_16401

noncomputable section

/-! ### Parabolic boxes and maximum gauge -/

/-- The underlying space-time product `ℝ^n × ℝ` equipped with standard product topology and Borel
measurable structure. -/
abbrev ParabolicProd (n : ℕ) : Type := EuclideanSpace ℝ (Fin n) × ℝ

section ParabolicBox

variable {n : ℕ}

/-- The closed parabolic box centered at `c` of parabolic radius `r`, defined as the product of the
spatial Euclidean closed ball `closedBall c.1 r` and the time interval `[c.2 - r^2, c.2 + r^2]`. -/
def parabolicBox (c : EuclideanSpace ℝ (Fin n) × ℝ) (r : ℝ) : Set (EuclideanSpace ℝ (Fin n) × ℝ) :=
  Metric.closedBall c.1 r ×ˢ Set.Icc (c.2 - r ^ 2) (c.2 + r ^ 2)

/-- The parabolic maximum gauge `max (dist p.1 q.1) (√|p.2 - q.2|)` on `ℝ^n × ℝ`. -/
def parabolicMaxDist (p q : EuclideanSpace ℝ (Fin n) × ℝ) : ℝ := max (dist p.1 q.1) (√|p.2 - q.2|)

theorem parabolicBox_def (c : EuclideanSpace ℝ (Fin n) × ℝ) (r : ℝ) :
    parabolicBox c r = Metric.closedBall c.1 r ×ˢ Set.Icc (c.2 - r ^ 2) (c.2 + r ^ 2) := rfl

theorem parabolicMaxDist_def (p q : EuclideanSpace ℝ (Fin n) × ℝ) :
    parabolicMaxDist p q = max (dist p.1 q.1) (√|p.2 - q.2|) := rfl

@[simp, grind =]
theorem parabolicMaxDist_self (p : EuclideanSpace ℝ (Fin n) × ℝ) : parabolicMaxDist p p = 0 := by
  simp [parabolicMaxDist]

/-- Symmetry of the parabolic maximum gauge `parabolicMaxDist`. -/
theorem parabolicMaxDist_comm (p q : EuclideanSpace ℝ (Fin n) × ℝ) :
    parabolicMaxDist p q = parabolicMaxDist q p := by
  simp only [parabolicMaxDist, dist_comm, abs_sub_comm]

/-- Nonnegativity of the parabolic maximum gauge `parabolicMaxDist`. -/
theorem parabolicMaxDist_nonneg (p q : EuclideanSpace ℝ (Fin n) × ℝ) : 0 ≤ parabolicMaxDist p q :=
  le_max_of_le_left dist_nonneg

theorem mem_parabolicBox_iff_dist_and_abs {p c : EuclideanSpace ℝ (Fin n) × ℝ} {r : ℝ} :
    p ∈ parabolicBox c r ↔ dist p.1 c.1 ≤ r ∧ |p.2 - c.2| ≤ r ^ 2 := by
  rw [parabolicBox, mem_prod, mem_closedBall, mem_Icc, abs_sub_le_iff]
  constructor <;> rintro ⟨h1, h2, h3⟩ <;> refine ⟨h1, ?_, ?_⟩ <;> linarith

/-- Membership in a closed parabolic box of nonnegative radius `r` is equivalent to having
`parabolicMaxDist` at most `r` from the center. -/
theorem mem_parabolicBox_iff {c p : EuclideanSpace ℝ (Fin n) × ℝ} {r : ℝ} (hr : 0 ≤ r) :
    c ∈ parabolicBox p r ↔ parabolicMaxDist c p ≤ r := by
  rw [mem_parabolicBox_iff_dist_and_abs, parabolicMaxDist, max_le_iff, Real.sqrt_le_left hr]

/-- The center `c` belongs to `parabolicBox c r` whenever `0 ≤ r`. -/
theorem mem_parabolicBox_self {c : EuclideanSpace ℝ (Fin n) × ℝ} {r : ℝ} (hr : 0 ≤ r) :
    c ∈ parabolicBox c r := (mem_parabolicBox_iff hr).2 (by simp [hr])

/-- Every closed parabolic box is compact. -/
theorem isCompact_parabolicBox (c : EuclideanSpace ℝ (Fin n) × ℝ) (r : ℝ) :
    IsCompact (parabolicBox c r) := (isCompact_closedBall c.1 r).prod isCompact_Icc

/-- Every closed parabolic box is closed. -/
theorem isClosed_parabolicBox (c : EuclideanSpace ℝ (Fin n) × ℝ) (r : ℝ) :
    IsClosed (parabolicBox c r) := isClosed_closedBall.prod isClosed_Icc

/-- Every closed parabolic box is Borel measurable. -/
@[measurability]
theorem measurableSet_parabolicBox (c : EuclideanSpace ℝ (Fin n) × ℝ) (r : ℝ) :
    MeasurableSet (parabolicBox c r) := (isClosed_parabolicBox c r).measurableSet

/-- A closed parabolic box of nonnegative radius is nonempty. -/
theorem nonempty_parabolicBox {c : EuclideanSpace ℝ (Fin n) × ℝ} {r : ℝ} (hr : 0 ≤ r) :
    (parabolicBox c r).Nonempty := ⟨c, mem_parabolicBox_self hr⟩

/-- A closed parabolic box of positive radius has nonempty interior in the product topology. -/
theorem nonempty_interior_parabolicBox {c : EuclideanSpace ℝ (Fin n) × ℝ} {r : ℝ} (hr : 0 < r) :
    (interior (parabolicBox c r)).Nonempty := by
  have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
  exact ⟨c, mem_interior.2 ⟨Metric.ball c.1 r ×ˢ Set.Ioo (c.2 - r ^ 2) (c.2 + r ^ 2),
    prod_mono ball_subset_closedBall Ioo_subset_Icc_self, isOpen_ball.prod isOpen_Ioo,
    ⟨mem_ball_self hr, by linarith, by linarith⟩⟩⟩

/-- Concentric closed parabolic boxes are monotone in the radius for nonnegative radii. -/
theorem parabolicBox_subset_parabolicBox {c : EuclideanSpace ℝ (Fin n) × ℝ} {r₁ r₂ : ℝ}
    (hr₁ : 0 ≤ r₁) (h : r₁ ≤ r₂) : parabolicBox c r₁ ⊆ parabolicBox c r₂ := fun _ hp ↦
  (mem_parabolicBox_iff (hr₁.trans h)).2 (((mem_parabolicBox_iff hr₁).1 hp).trans h)

/-- For `r ≤ 1` and `r ≤ ε`, `parabolicBox c r` lies inside the product `closedBall c ε`. -/
theorem parabolicBox_subset_closedBall {c : EuclideanSpace ℝ (Fin n) × ℝ} {r ε : ℝ}
    (hr1 : r ≤ 1) (hrε : r ≤ ε) : parabolicBox c r ⊆ Metric.closedBall c ε := fun _ hp ↦ by
  obtain ⟨h1, h2⟩ := mem_parabolicBox_iff_dist_and_abs.1 hp
  have hr0 : 0 ≤ r := dist_nonneg.trans h1
  rw [mem_closedBall, Prod.dist_eq, max_le_iff, Real.dist_eq]
  exact ⟨h1.trans hrε, (h2.trans (by nlinarith : r ^ 2 ≤ r)).trans hrε⟩

private lemma dist_and_abs_le_of_parabolicBox_inter_nonempty {a b : ParabolicProd n} {ra rb : ℝ}
    (h : (parabolicBox a ra ∩ parabolicBox b rb).Nonempty) :
    ‖a.1 - b.1‖ ≤ ra + rb ∧ |a.2 - b.2| ≤ ra ^ 2 + rb ^ 2 := by
  rcases h with ⟨z, hza, hzb⟩
  obtain ⟨hza1, hza2⟩ := mem_parabolicBox_iff_dist_and_abs.1 hza
  obtain ⟨hzb1, hzb2⟩ := mem_parabolicBox_iff_dist_and_abs.1 hzb
  rw [dist_eq_norm, norm_sub_rev] at hza1; rw [dist_eq_norm] at hzb1
  refine ⟨(by abel_nf : a.1 - b.1 = (a.1 - z.1) + (z.1 - b.1)) ▸
    (norm_add_le _ _).trans (add_le_add hza1 hzb1), ?_⟩
  rw [show a.2 - b.2 = (a.2 - z.2) + (z.2 - b.2) by ring]
  exact (abs_add_le _ _).trans (by rw [abs_sub_comm a.2 z.2]; exact add_le_add hza2 hzb2)

end ParabolicBox

/-! ### Parabolic satellite bound -/

section SatelliteBound

private lemma exists_card_bound_of_compact_separated {n : ℕ}
    {K : Set (ParabolicProd n)} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℕ, ∀ (m : ℕ) (S : Finset (Fin m)) (u : Fin m → ParabolicProd n),
      (∀ i ∈ S, u i ∈ K) → (∀ i ∈ S, ∀ j ∈ S, i ≠ j → ε ≤ dist (u i) (u j)) → S.card ≤ M := by
  obtain ⟨F, hF⟩ := hK.elim_finite_subcover
    (fun y : ParabolicProd n ↦ Metric.ball y (ε / 2)) (fun _ ↦ isOpen_ball)
    (fun x _ ↦ mem_iUnion.2 ⟨x, mem_ball_self (half_pos hε)⟩)
  refine ⟨F.card, fun m S u huK hsep ↦ ?_⟩
  have hchoose : ∀ i, i ∈ S → ∃ y ∈ F, u i ∈ Metric.ball y (ε / 2) := fun i hi ↦ by
    simpa only [mem_iUnion, exists_prop] using hF (huK i hi)
  choose! f hfF hfu using hchoose
  refine Finset.card_le_card_of_injOn f (fun i hi ↦ hfF i hi) fun i hi j hj hij ↦ ?_
  by_contra hne
  have hlt : dist (u i) (u j) < ε := calc
    dist (u i) (u j) ≤ dist (u i) (f i) + dist (f i) (u j) := dist_triangle _ _ _
    _ = dist (u i) (f i) + dist (u j) (f j) := by rw [hij, dist_comm (f j) (u j)]
    _ < ε / 2 + ε / 2 := add_lt_add (mem_ball.1 (hfu i hi)) (mem_ball.1 (hfu j hj))
    _ = ε := add_halves ε
  exact (hlt.not_ge (hsep i hi j hj hne)).elim
private lemma scale_mismatch_lt_sq {a b : ℝ} (ha : 10 < a) (hb : 10 < b)
    (hτ : a ≤ (10201 / 10000 : ℝ) * b) : |b - a| * (b + 1) + b * a * (1 / 400) < b ^ 2 := by
  rcases le_or_gt a b with hle | hgt
  · rw [abs_of_nonneg (sub_nonneg.2 hle)]; nlinarith
  · rw [abs_of_neg (sub_neg.2 hgt)]; nlinarith

private lemma large_radius_rescaled_separated {n : ℕ}
    {x₁ x₂ : EuclideanSpace ℝ (Fin n)} {t₁ t₂ ρ₁ ρ₂ : ℝ}
    (hρ₁ : 10 < ρ₁) (hρ₂ : 10 < ρ₂) (hx₂ : ‖x₂‖ ≤ ρ₂ + 1) (ht₂ : |t₂| ≤ ρ₂ ^ 2 + 1)
    (hτ : ρ₁ ≤ (101 / 100 : ℝ) * ρ₂) (hnot : (x₁, t₁) ∉ parabolicBox (x₂, t₂) ρ₂) :
    (1 / 400 : ℝ) ≤ dist (ρ₁⁻¹ • x₁, (ρ₁ ^ 2)⁻¹ * t₁) (ρ₂⁻¹ • x₂, (ρ₂ ^ 2)⁻¹ * t₂) := by
  by_contra hlt; push Not at hlt
  have hρ₁_pos : 0 < ρ₁ := by linarith
  have hρ₂_pos : 0 < ρ₂ := by linarith
  let u₁ : EuclideanSpace ℝ (Fin n) := ρ₁⁻¹ • x₁
  let u₂ : EuclideanSpace ℝ (Fin n) := ρ₂⁻¹ • x₂
  let s₁ : ℝ := (ρ₁ ^ 2)⁻¹ * t₁
  let s₂ : ℝ := (ρ₂ ^ 2)⁻¹ * t₂
  rw [Prod.dist_eq, max_lt_iff, dist_eq_norm, Real.dist_eq] at hlt; dsimp only at hlt
  have hu_lt : ‖u₂ - u₁‖ < 1 / 400 := by rw [norm_sub_rev]; exact hlt.1
  have hs_lt : |s₂ - s₁| < 1 / 400 := by rw [abs_sub_comm]; exact hlt.2
  refine hnot (mem_parabolicBox_iff_dist_and_abs.2 ⟨?_, ?_⟩)
  · rw [dist_eq_norm, norm_sub_rev]
    have hx₁_eq : x₁ = ρ₁ • u₁ := by simp [u₁, hρ₁_pos.ne']
    have hx₂_eq : x₂ = ρ₂ • u₂ := by simp [u₂, hρ₂_pos.ne']
    have hnorm_u₂ : ρ₂ * ‖u₂‖ ≤ ρ₂ + 1 := by
      have h1 : ‖x₂‖ = ρ₂ * ‖u₂‖ := by rw [hx₂_eq, norm_smul, Real.norm_of_nonneg hρ₂_pos.le]
      linarith
    have htri : ‖x₂ - x₁‖ ≤ |ρ₂ - ρ₁| * ‖u₂‖ + ρ₁ * ‖u₂ - u₁‖ := by
      rw [show x₂ - x₁ = (ρ₂ - ρ₁) • u₂ + ρ₁ • (u₂ - u₁) by
        rw [sub_smul, smul_sub, ← hx₁_eq, ← hx₂_eq]; abel_nf]
      refine (norm_add_le _ _).trans_eq ?_
      rw [norm_smul (ρ₂ - ρ₁) u₂, Real.norm_eq_abs,
        norm_smul ρ₁ (u₂ - u₁), Real.norm_of_nonneg hρ₁_pos.le]
    have h2 := mul_le_mul_of_nonneg_left hnorm_u₂ (abs_nonneg (ρ₂ - ρ₁))
    have h3 : ρ₂ * (ρ₁ * ‖u₂ - u₁‖) ≤ ρ₂ * ρ₁ * (1 / 400) := by
      nlinarith [mul_pos hρ₂_pos hρ₁_pos, hu_lt]
    nlinarith [scale_mismatch_lt_sq hρ₁ hρ₂ (by linarith)]
  · dsimp only; rw [abs_sub_comm]
    have ht₁_eq : t₁ = ρ₁ ^ 2 * s₁ := by dsimp [s₁]; field_simp [hρ₁_pos.ne']
    have ht₂_eq : t₂ = ρ₂ ^ 2 * s₂ := by dsimp [s₂]; field_simp [hρ₂_pos.ne']
    have habs_s₂ : ρ₂ ^ 2 * |s₂| ≤ ρ₂ ^ 2 + 1 := by
      have h1 : |t₂| = ρ₂ ^ 2 * |s₂| := by
        rw [ht₂_eq, abs_mul, abs_of_pos (sq_pos_of_pos hρ₂_pos)]
      linarith
    have htri : |t₂ - t₁| ≤ |ρ₂ ^ 2 - ρ₁ ^ 2| * |s₂| + ρ₁ ^ 2 * |s₂ - s₁| := by
      rw [show t₂ - t₁ = (ρ₂ ^ 2 - ρ₁ ^ 2) * s₂ + ρ₁ ^ 2 * (s₂ - s₁) by rw [ht₁_eq, ht₂_eq]; ring]
      refine (abs_add_le _ _).trans_eq ?_
      rw [abs_mul (ρ₂ ^ 2 - ρ₁ ^ 2) s₂, abs_mul (ρ₁ ^ 2) (s₂ - s₁),
        abs_of_pos (sq_pos_of_pos hρ₁_pos)]
    set A : ℝ := ρ₁ ^ 2; set B : ℝ := ρ₂ ^ 2
    have h2 := mul_le_mul_of_nonneg_left habs_s₂ (abs_nonneg (B - A))
    have h3 : B * (A * |s₂ - s₁|) ≤ B * A * (1 / 400) := by
      nlinarith [mul_pos (sq_pos_of_pos hρ₂_pos) (sq_pos_of_pos hρ₁_pos), hs_lt]
    have hB : 0 < B := sq_pos_of_pos hρ₂_pos
    have hsq := scale_mismatch_lt_sq (a := A) (b := B)
      (by dsimp [A]; nlinarith) (by dsimp [B]; nlinarith) (by dsimp [A, B]; nlinarith)
    change |t₂ - t₁| ≤ B; nlinarith
private lemma exists_normalized_satellite_config {n N : ℕ}
    (c : Fin (N + 1) → ParabolicProd n) (r : Fin (N + 1) → ℝ) (hr : ∀ i, 0 < r i)
    (hpair : Pairwise fun i j ↦
      (c j ∉ parabolicBox (c i) (r i) ∧ r j ≤ (101 / 100 : ℝ) * r i) ∨
      (c i ∉ parabolicBox (c j) (r j) ∧ r i ≤ (101 / 100 : ℝ) * r j))
    (hlast : ∀ i < Fin.last N,
      c (Fin.last N) ∉ parabolicBox (c i) (r i) ∧ r (Fin.last N) ≤ (101 / 100 : ℝ) * r i ∧
      (parabolicBox (c i) (r i) ∩ parabolicBox (c (Fin.last N)) (r (Fin.last N))).Nonempty) :
    ∃ (x : Fin N → EuclideanSpace ℝ (Fin n)) (t ρ : Fin N → ℝ),
      (∀ i, 0 < ρ i) ∧ (∀ i, (100 / 101 : ℝ) ≤ ρ i) ∧
      (∀ i, ‖x i‖ ≤ ρ i + 1 ∧ |t i| ≤ ρ i ^ 2 + 1) ∧
      (∀ i j, i ≠ j →
        ((x j, t j) ∉ parabolicBox (x i, t i) (ρ i) ∧ ρ j ≤ (101 / 100 : ℝ) * ρ i) ∨
        ((x i, t i) ∉ parabolicBox (x j, t j) (ρ j) ∧ ρ i ≤ (101 / 100 : ℝ) * ρ j)) := by
  set c₀ := c (Fin.last N); set r₀ := r (Fin.last N)
  have hr₀ : 0 < r₀ := hr (Fin.last N)
  let x : Fin N → EuclideanSpace ℝ (Fin n) := fun i ↦ r₀⁻¹ • ((c i.castSucc).1 - c₀.1)
  let t : Fin N → ℝ := fun i ↦ (r₀ ^ 2)⁻¹ * ((c i.castSucc).2 - c₀.2)
  let ρ : Fin N → ℝ := fun i ↦ r₀⁻¹ * r i.castSucc
  refine ⟨x, t, ρ, fun i ↦ mul_pos (inv_pos.2 hr₀) (hr i.castSucc), fun i ↦ ?_, fun i ↦ ?_,
    fun i j hij ↦ ?_⟩
  · have h1 := mul_le_mul_of_nonneg_left
      (hlast i.castSucc (Fin.castSucc_lt_last i)).2.1 (inv_nonneg.2 hr₀.le)
    rw [inv_mul_cancel₀ hr₀.ne', ← mul_assoc, mul_comm r₀⁻¹, mul_assoc] at h1
    dsimp [ρ]; linarith
  · obtain ⟨hb1, hb2⟩ := dist_and_abs_le_of_parabolicBox_inter_nonempty
      (hlast i.castSucc (Fin.castSucc_lt_last i)).2.2
    refine ⟨?_, ?_⟩
    · dsimp [x, ρ]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr₀.le)]
      have h1 := mul_le_mul_of_nonneg_left hb1 (inv_nonneg.2 hr₀.le)
      rwa [mul_add, inv_mul_cancel₀ hr₀.ne'] at h1
    · dsimp [t, ρ]; rw [abs_mul, abs_of_pos (inv_pos.2 (sq_pos_of_pos hr₀))]
      have h1 := mul_le_mul_of_nonneg_left hb2 (inv_nonneg.2 (sq_pos_of_pos hr₀).le)
      rw [mul_add, inv_mul_cancel₀ (sq_pos_of_pos hr₀).ne'] at h1
      convert h1 using 2; ring
  · have hrescale (a b : Fin N)
        (hnot : c b.castSucc ∉ parabolicBox (c a.castSucc) (r a.castSucc))
        (hrad : r b.castSucc ≤ (101 / 100 : ℝ) * r a.castSucc) :
        (x b, t b) ∉ parabolicBox (x a, t a) (ρ a) ∧ ρ b ≤ (101 / 100 : ℝ) * ρ a := by
      refine ⟨fun hmem ↦ hnot (mem_parabolicBox_iff_dist_and_abs.2 ?_), ?_⟩
      · obtain ⟨hd1, hd2⟩ := mem_parabolicBox_iff_dist_and_abs.1 hmem
        rw [dist_eq_norm] at hd1 ⊢
        have hxsub : x b - x a = r₀⁻¹ • ((c b.castSucc).1 - (c a.castSucc).1) := by
          dsimp [x]; rw [← smul_sub]; congr 1; abel
        have htsub : t b - t a = (r₀ ^ 2)⁻¹ * ((c b.castSucc).2 - (c a.castSucc).2) := by
          dsimp [t]; ring
        rw [hxsub, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr₀.le)] at hd1
        rw [htsub, abs_mul, abs_of_pos (inv_pos.2 (sq_pos_of_pos hr₀))] at hd2
        have h1 := mul_le_mul_of_nonneg_left hd1 hr₀.le
        rw [← mul_assoc, mul_inv_cancel₀ hr₀.ne', one_mul] at h1
        have h2 := mul_le_mul_of_nonneg_left hd2 (sq_pos_of_pos hr₀).le
        rw [← mul_assoc, mul_inv_cancel₀ (sq_pos_of_pos hr₀).ne', one_mul] at h2
        exact ⟨by dsimp [ρ] at h1; rwa [← mul_assoc, mul_inv_cancel₀ hr₀.ne', one_mul] at h1,
          h2.trans_eq (by dsimp [ρ]; field_simp [hr₀.ne'])⟩
      · dsimp [ρ]; linarith [mul_le_mul_of_nonneg_left hrad (inv_nonneg.2 hr₀.le)]
    rcases hpair ((Fin.castSucc_injective N).ne hij) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    exacts [Or.inl (hrescale i j h1 h2), Or.inr (hrescale j i h1 h2)]

/-- Parabolic satellite bound for `τ = 101 / 100`: in `ℝ^n × ℝ`, there exists `N` depending only on
`n` such that no family of `N + 1` positive-radius closed parabolic boxes can have its first `N`
boxes all intersect the last box while obeying the greedy Besicovitch non-containment and radius
comparison conditions. -/
theorem exists_parabolicSatellite_bound (n : ℕ) :
    ∃ N : ℕ, ∀ (c : Fin (N + 1) → EuclideanSpace ℝ (Fin n) × ℝ) (r : Fin (N + 1) → ℝ),
      ¬ ((∀ i, 0 < r i) ∧
        (Pairwise fun i j ↦
          (c j ∉ parabolicBox (c i) (r i) ∧ r j ≤ (101 / 100 : ℝ) * r i) ∨
          (c i ∉ parabolicBox (c j) (r j) ∧ r i ≤ (101 / 100 : ℝ) * r j)) ∧
        (∀ i < Fin.last N,
          c (Fin.last N) ∉ parabolicBox (c i) (r i) ∧
          r (Fin.last N) ≤ (101 / 100 : ℝ) * r i ∧
          (parabolicBox (c i) (r i) ∩
            parabolicBox (c (Fin.last N)) (r (Fin.last N))).Nonempty)) := by
  classical
  obtain ⟨N₁, hN₁⟩ := exists_card_bound_of_compact_separated
    (isCompact_parabolicBox (0 : ParabolicProd n) 11) (ε := 1 / 2) (by norm_num)
  obtain ⟨N₂, hN₂⟩ := exists_card_bound_of_compact_separated
    (isCompact_parabolicBox (0 : ParabolicProd n) 2) (ε := 1 / 400) (by norm_num)
  let N := N₁ + N₂ + 1
  refine ⟨N, fun c r ⟨hr, hpair, hlast⟩ ↦ ?_⟩
  obtain ⟨x, t, ρ, hρ_pos, hρ_low, hxt_bound, hq_pair⟩ :=
    exists_normalized_satellite_config c r hr hpair hlast
  let S_small : Finset (Fin N) := Finset.univ.filter (fun i ↦ ρ i ≤ 10)
  let S_large : Finset (Fin N) := Finset.univ.filter (fun i ↦ ¬ ρ i ≤ 10)
  have hcard_small : S_small.card ≤ N₁ :=
    hN₁ N S_small (fun i ↦ (x i, t i)) (fun i hi ↦ by
      have hle : ρ i ≤ 10 := (Finset.mem_filter.1 hi).2
      have hpos : 0 < ρ i := hρ_pos i
      obtain ⟨hx_b, ht_b⟩ := hxt_bound i
      rw [mem_parabolicBox_iff_dist_and_abs]
      exact ⟨by simp [dist_eq_norm]; linarith, by simp; nlinarith⟩)
      (fun i _ j _ hij ↦ by
        rcases hq_pair i j hij with ⟨hnot, _⟩ | ⟨hnot, _⟩
        · rw [mem_parabolicBox_iff_dist_and_abs] at hnot; dsimp only at hnot
          rw [Prod.dist_eq, le_max_iff, dist_comm (x i), Real.dist_eq, abs_sub_comm (t i)]
          exact (not_and_or.1 hnot).imp (fun h1 ↦ by dsimp only; linarith [not_le.1 h1, hρ_low i])
            (fun h2 ↦ by dsimp only; nlinarith [not_le.1 h2, hρ_low i])
        · rw [mem_parabolicBox_iff_dist_and_abs] at hnot; dsimp only at hnot
          rw [Prod.dist_eq, le_max_iff, Real.dist_eq]
          exact (not_and_or.1 hnot).imp (fun h1 ↦ by dsimp only; linarith [not_le.1 h1, hρ_low j])
            (fun h2 ↦ by dsimp only; nlinarith [not_le.1 h2, hρ_low j]))
  have hcard_large : S_large.card ≤ N₂ :=
    hN₂ N S_large (fun i ↦ ((ρ i)⁻¹ • x i, ((ρ i) ^ 2)⁻¹ * t i)) (fun i hi ↦ by
      have hgt : 10 < ρ i := not_le.1 (Finset.mem_filter.1 hi).2
      have hpos : 0 < ρ i := by linarith
      obtain ⟨hx_b, ht_b⟩ := hxt_bound i
      have hu1 : ‖(ρ i)⁻¹ • x i‖ ≤ 2 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hpos.le)]
        have h1 := mul_le_mul_of_nonneg_left hx_b (inv_nonneg.2 hpos.le)
        rw [mul_add, inv_mul_cancel₀ hpos.ne'] at h1
        linarith [inv_le_one_of_one_le₀ (by linarith : (1 : ℝ) ≤ ρ i)]
      have hu2 : |((ρ i) ^ 2)⁻¹ * t i| ≤ 2 := by
        rw [abs_mul, abs_of_pos (inv_pos.2 (sq_pos_of_pos hpos))]
        have h1 := mul_le_mul_of_nonneg_left ht_b (inv_nonneg.2 (sq_pos_of_pos hpos).le)
        rw [mul_add, inv_mul_cancel₀ (sq_pos_of_pos hpos).ne'] at h1
        linarith [inv_le_one_of_one_le₀ (by nlinarith : (1 : ℝ) ≤ (ρ i) ^ 2)]
      rw [mem_parabolicBox_iff_dist_and_abs]
      exact ⟨by simpa [dist_eq_norm] using hu1, by simpa using hu2.trans (by norm_num)⟩)
      (fun i hi j hj hij ↦ by
        have hgt_i : 10 < ρ i := not_le.1 (Finset.mem_filter.1 hi).2
        have hgt_j : 10 < ρ j := not_le.1 (Finset.mem_filter.1 hj).2
        rcases hq_pair i j hij with ⟨hnot, hτ⟩ | ⟨hnot, hτ⟩
        · rw [dist_comm]
          exact large_radius_rescaled_separated hgt_j hgt_i (hxt_bound i).1 (hxt_bound i).2 hτ hnot
        · exact large_radius_rescaled_separated hgt_i hgt_j (hxt_bound j).1 (hxt_bound j).2 hτ hnot)
  have hsum : S_small.card + S_large.card = N := by
    simpa [S_small, S_large] using Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin N))) (p := fun i : Fin N ↦ ρ i ≤ 10)
  omega

end SatelliteBound

/-! ### Topological and measurable parabolic Besicovitch covering -/

section Covering

universe u

private def NoParabolicSatellite (n N : ℕ) : Prop :=
  ∀ (c : Fin (N + 1) → ParabolicProd n) (r : Fin (N + 1) → ℝ),
    ¬ ((∀ k, 0 < r k) ∧
      (Pairwise fun a b ↦
        (c b ∉ parabolicBox (c a) (r a) ∧ r b ≤ (101 / 100 : ℝ) * r a) ∨
        (c a ∉ parabolicBox (c b) (r b) ∧ r a ≤ (101 / 100 : ℝ) * r b)) ∧
      (∀ a < Fin.last N,
        c (Fin.last N) ∉ parabolicBox (c a) (r a) ∧ r (Fin.last N) ≤ (101 / 100 : ℝ) * r a ∧
        (parabolicBox (c a) (r a) ∩ parabolicBox (c (Fin.last N)) (r (Fin.last N))).Nonempty))
private def parabolicGreedyIndex {n : ℕ} {β : Type u} [Nonempty β]
    (c : β → ParabolicProd n) (r : β → ℝ) (τ : ℝ) : Ordinal.{u} → β
  | i =>
    let Z := ⋃ j : { j // j < i },
      parabolicBox (c (parabolicGreedyIndex c r τ j)) (r (parabolicGreedyIndex c r τ j))
    Classical.epsilon fun b : β ↦ c b ∉ Z ∧ (iSup fun a : { a : β // c a ∉ Z } ↦ r a) ≤ τ * r b
  termination_by i => i
  decreasing_by exact j.2
private def parabolicUnionUpTo {n : ℕ} {β : Type u} [Nonempty β]
    (c : β → ParabolicProd n) (r : β → ℝ) (τ : ℝ) (i : Ordinal.{u}) : Set (ParabolicProd n) :=
  ⋃ j : { j // j < i },
    parabolicBox (c (parabolicGreedyIndex c r τ j)) (r (parabolicGreedyIndex c r τ j))
private lemma monotone_parabolicUnionUpTo {n : ℕ} {β : Type u} [Nonempty β]
    (c : β → ParabolicProd n) (r : β → ℝ) (τ : ℝ) : Monotone (parabolicUnionUpTo c r τ) :=
  fun _ _ hij ↦ iUnion_mono' fun k ↦ ⟨⟨k, k.2.trans_le hij⟩, Subset.rfl⟩
private def parabolicRadiusSup {n : ℕ} {β : Type u} [Nonempty β]
    (c : β → ParabolicProd n) (r : β → ℝ) (τ : ℝ) (i : Ordinal.{u}) : ℝ :=
  iSup fun b : { b : β // c b ∉ parabolicUnionUpTo c r τ i } ↦ r b
private def parabolicColor {n : ℕ} {β : Type u} [Nonempty β]
    (c : β → ParabolicProd n) (r : β → ℝ) (τ : ℝ) : Ordinal.{u} → ℕ
  | i => sInf (univ \ ⋃ (j : { j // j < i })
      (_ : (parabolicBox (c (parabolicGreedyIndex c r τ j)) (r (parabolicGreedyIndex c r τ j)) ∩
        parabolicBox (c (parabolicGreedyIndex c r τ i))
          (r (parabolicGreedyIndex c r τ i))).Nonempty), {parabolicColor c r τ j})
  termination_by i => i
  decreasing_by exact j.2
private def parabolicLastStep {n : ℕ} {β : Type u} [Nonempty β]
    (c : β → ParabolicProd n) (r : β → ℝ) (τ : ℝ) : Ordinal.{u} :=
  sInf {i | ¬∃ b : β, c b ∉ parabolicUnionUpTo c r τ i ∧ parabolicRadiusSup c r τ i ≤ τ * r b}

private lemma parabolicLastStep_nonempty {n : ℕ} {β : Type u} [Nonempty β]
    (c : β → ParabolicProd n) {r : β → ℝ} (hr_pos : ∀ b, 0 < r b) (τ : ℝ) :
    {i | ¬∃ b : β, c b ∉ parabolicUnionUpTo c r τ i ∧
      parabolicRadiusSup c r τ i ≤ τ * r b}.Nonempty := by
  by_contra h
  suffices H : Function.Injective (parabolicGreedyIndex c r τ) from
    not_injective_of_ordinal (parabolicGreedyIndex c r τ) H
  intro x y hxy
  wlog x_le_y : x ≤ y generalizing x y
  · exact (this hxy.symm (le_of_not_ge x_le_y)).symm
  rcases eq_or_lt_of_le x_le_y with rfl | H
  · rfl
  simp only [nonempty_def, not_exists, mem_ofPred_eq, not_forall, Classical.not_not] at h
  have A : c (parabolicGreedyIndex c r τ y) ∉ parabolicUnionUpTo c r τ y := by
    have heq : parabolicGreedyIndex c r τ y = Classical.epsilon fun b : β ↦
        c b ∉ parabolicUnionUpTo c r τ y ∧ parabolicRadiusSup c r τ y ≤ τ * r b := by
      rw [parabolicGreedyIndex]; rfl
    rw [heq]; exact (Classical.epsilon_spec (h y)).1
  simp only [parabolicUnionUpTo, mem_iUnion, Subtype.exists, not_exists] at A
  exact (A x H (hxy ▸ mem_parabolicBox_self (hr_pos _).le)).elim

private lemma mem_parabolicUnionUpTo_lastStep {n : ℕ} {β : Type u} [Nonempty β]
    (c : β → ParabolicProd n) {r : β → ℝ} (hr_pos : ∀ b, 0 < r b)
    {τ : ℝ} (hτ : 1 < τ) (x : β) :
    c x ∈ parabolicUnionUpTo c r τ (parabolicLastStep c r τ) := by
  set last := parabolicLastStep c r τ
  have A : ∀ z : β, c z ∈ parabolicUnionUpTo c r τ last ∨
      τ * r z < parabolicRadiusSup c r τ last := by
    have hmem : last ∈ {i | ¬∃ b : β, c b ∉ parabolicUnionUpTo c r τ i ∧
        parabolicRadiusSup c r τ i ≤ τ * r b} := csInf_mem (parabolicLastStep_nonempty c hr_pos τ)
    simpa only [not_exists, mem_ofPred_eq, not_and_or, not_le, not_notMem] using hmem
  by_contra h
  have H := (A x).resolve_left h
  have Rpos : 0 < parabolicRadiusSup c r τ last :=
    lt_trans (mul_pos (zero_lt_one.trans hτ) (hr_pos _)) H
  have B : τ⁻¹ * parabolicRadiusSup c r τ last < parabolicRadiusSup c r τ last := by
    conv_rhs => rw [← one_mul (parabolicRadiusSup c r τ last)]
    exact mul_lt_mul (inv_lt_one_of_one_lt₀ hτ) le_rfl Rpos zero_le_one
  have hne : (Set.range fun b : { b : β // c b ∉ parabolicUnionUpTo c r τ last } ↦ r b).Nonempty :=
    ⟨r x, ⟨x, h⟩, rfl⟩
  obtain ⟨y, hy1, hy2⟩ : ∃ y, c y ∉ parabolicUnionUpTo c r τ last ∧
      τ⁻¹ * parabolicRadiusSup c r τ last < r y := by
    simpa only [exists_prop, mem_range, exists_exists_and_eq_and, Subtype.exists] using
      exists_lt_of_lt_csSup hne B
  have Hy := (A y).resolve_left hy1
  rw [← div_eq_inv_mul] at hy2
  exact lt_irrefl _ (Hy.trans_le ((div_le_iff₀' (zero_lt_one.trans hτ)).1 hy2.le))
private lemma parabolicColor_lt {n : ℕ} {β : Type u} [Nonempty β]
    (c : β → ParabolicProd n) {r : β → ℝ} (hr_pos : ∀ b, 0 < r b)
    {R_bound : ℝ} (hr_le : ∀ b, r b ≤ R_bound) {N : ℕ} (hN : NoParabolicSatellite n N)
    {i : Ordinal.{u}} (hi : i < parabolicLastStep c r (101 / 100 : ℝ)) :
    parabolicColor c r (101 / 100 : ℝ) i < N := by
  set τ : ℝ := 101 / 100
  induction i using WellFoundedLT.induction with | ind i IH
  let idx := parabolicGreedyIndex c r τ; let col := parabolicColor c r τ
  let A : Set ℕ := ⋃ (j : { j // j < i })
    (_ : (parabolicBox (c (idx j)) (r (idx j)) ∩ parabolicBox (c (idx i)) (r (idx i))).Nonempty),
    {col j}
  have color_i : col i = sInf (univ \ A) := by dsimp [col, idx]; rw [parabolicColor]
  change col i < N; rw [color_i]
  have N_mem : N ∈ univ \ A := by
    simp only [A, not_exists, true_and, exists_prop, mem_iUnion, mem_singleton_iff,
      not_and, mem_univ, Set.mem_sdiff, Subtype.exists]
    exact fun j ji _ ↦ (IH j ji (ji.trans hi)).ne'
  suffices sInf (univ \ A) ≠ N from
    ((csInf_le (OrderBot.bddBelow (univ \ A)) N_mem).lt_or_eq).resolve_right this
  intro Inf_eq_N
  have hex : ∀ k < N, ∃ j < i,
      (parabolicBox (c (idx j)) (r (idx j)) ∩ parabolicBox (c (idx i)) (r (idx i))).Nonempty ∧
      k = col j := fun k hk ↦ by
    rw [← Inf_eq_N] at hk
    have hkA : k ∈ A := by
      simpa only [true_and, mem_univ, Classical.not_not, Set.mem_sdiff] using
        Nat.notMem_of_lt_sInf hk
    simpa only [A, exists_prop, mem_iUnion, mem_singleton_iff, Subtype.exists] using hkA
  choose! g hg using hex
  let G : ℕ → Ordinal.{u} := fun m ↦ if m = N then i else g m
  have color_G : ∀ m ≤ N, col (G m) = m := fun m hm ↦ by
    rcases hm.eq_or_lt with rfl | H
    · simp [G, color_i, Inf_eq_N]
    · simp [G, H.ne, (hg m H).2.2.symm]
  have G_lt_last : ∀ m ≤ N, G m < parabolicLastStep c r τ := fun m hm ↦ by
    rcases hm.eq_or_lt with rfl | H
    · simp [G, hi]
    · simp [G, H.ne, (hg m H).1.trans hi]
  have fGm : ∀ m ≤ N, c (idx (G m)) ∉ parabolicUnionUpTo c r τ (G m) ∧
      parabolicRadiusSup c r τ (G m) ≤ τ * r (idx (G m)) := fun m hm ↦ by
    have heq : idx (G m) = Classical.epsilon fun t ↦
        c t ∉ parabolicUnionUpTo c r τ (G m) ∧ parabolicRadiusSup c r τ (G m) ≤ τ * r t := by
      dsimp [idx]; rw [parabolicGreedyIndex]; rfl
    rw [heq]
    exact Classical.epsilon_spec
      (Classical.not_not.1 (notMem_of_lt_csInf (G_lt_last m hm) (OrderBot.bddBelow _)))
  have Gab : ∀ a b : Fin (N + 1), G a < G b →
      c (idx (G b)) ∉ parabolicBox (c (idx (G a))) (r (idx (G a))) ∧
        r (idx (G b)) ≤ τ * r (idx (G a)) := by
    intro a b G_lt
    have ha : (a : ℕ) ≤ N := Nat.lt_succ_iff.1 a.2
    have hb : (b : ℕ) ≤ N := Nat.lt_succ_iff.1 b.2
    refine ⟨?_, ?_⟩
    · have hnot := (fGm b hb).1
      simp only [parabolicUnionUpTo, mem_iUnion, Subtype.exists, not_exists] at hnot
      exact hnot (G a) G_lt
    · refine le_trans ?_ (fGm a ha).2
      have hnot_a : c (idx (G b)) ∉ parabolicUnionUpTo c r τ (G a) := fun H ↦
        (fGm b hb).1 (monotone_parabolicUnionUpTo c r τ G_lt.le H)
      let b' : { t // c t ∉ parabolicUnionUpTo c r τ (G a) } := ⟨idx (G b), hnot_a⟩
      exact le_ciSup (f := fun t : { t // c t ∉ parabolicUnionUpTo c r τ (G a) } ↦ r t)
        ⟨R_bound, fun _ ⟨_, h⟩ ↦ h ▸ hr_le _⟩ b'
  refine (hN (fun k ↦ c (idx (G k))) (fun k ↦ r (idx (G k))) ⟨fun _ ↦ hr_pos _, ?_, ?_⟩).elim
  · intro a b a_ne_b
    wlog G_le : G a ≤ G b generalizing a b
    · exact (this a_ne_b.symm (le_of_not_ge G_le)).symm
    rcases G_le.lt_or_eq with G_lt | H
    · exact Or.inl (Gab a b G_lt)
    · have hval : (a : ℕ) ≠ b := Fin.val_injective.ne a_ne_b
      rw [← color_G a (Nat.lt_succ_iff.1 a.2), ← color_G b (Nat.lt_succ_iff.1 b.2), H] at hval
      exact (hval rfl).elim
  · intro a ha
    have haN : (a : ℕ) < N := ha
    have hG_lt : G a < G (Fin.last N) := by simp [G, haN.ne, (hg a haN).1]
    obtain ⟨h1, h2⟩ := Gab a (Fin.last N) hG_lt
    refine ⟨h1, h2, ?_⟩
    have hGa : G a = g a := by simp [G, haN.ne]
    have hGlast : G (Fin.last N) = i := by simp [G]
    rw [hGa, hGlast]; exact (hg a haN).2.1
private lemma exists_disjoint_parabolicBox_families_of_no_satellite {n : ℕ} {β : Type u}
    (c : β → ParabolicProd n) (r : β → ℝ) (hr_pos : ∀ b, 0 < r b)
    {R_bound : ℝ} (hr_le : ∀ b, r b ≤ R_bound) {N : ℕ} (hN : NoParabolicSatellite n N) :
    ∃ s : Fin N → Set β, (∀ i : Fin N, (s i).PairwiseDisjoint fun j ↦ parabolicBox (c j) (r j)) ∧
      Set.range c ⊆ ⋃ i : Fin N, ⋃ j ∈ s i, parabolicBox (c j) (r j) := by
  cases isEmpty_or_nonempty β
  · exact ⟨fun _ ↦ ∅, fun _ ↦ pairwiseDisjoint_empty,
      by rw [← image_univ, eq_empty_of_isEmpty (univ : Set β)]; simp⟩
  set τ : ℝ := 101 / 100
  let last := parabolicLastStep c r τ; let idx := parabolicGreedyIndex c r τ
  let col := parabolicColor c r τ
  let s : Fin N → Set β := fun i ↦
    ⋃ (k : Ordinal.{u}) (_ : k < last) (_ : col k = i), ({idx k} : Set β)
  refine ⟨s, fun i x hx y hy x_ne_y ↦ ?_, range_subset_iff.2 fun b ↦ ?_⟩
  · obtain ⟨jx, jx_lt, jxi, rfl⟩ : ∃ jx < last, col jx = i ∧ x = idx jx := by
      simpa only [s, exists_prop, mem_iUnion, mem_singleton_iff] using hx
    obtain ⟨jy, jy_lt, jyi, rfl⟩ : ∃ jy < last, col jy = i ∧ y = idx jy := by
      simpa only [s, exists_prop, mem_iUnion, mem_singleton_iff] using hy
    wlog jxy : jx ≤ jy generalizing jx jy
    · exact (this jy jy_lt jyi hy jx jx_lt jxi hx x_ne_y.symm (le_of_not_ge jxy)).symm
    have jx_lt_jy : jx < jy := by
      rcases lt_or_eq_of_le jxy with H | rfl
      · exact H
      · exact (x_ne_y rfl).elim
    let A : Set ℕ := ⋃ (j : { j // j < jy })
      (_ : (parabolicBox (c (idx j)) (r (idx j)) ∩
        parabolicBox (c (idx jy)) (r (idx jy))).Nonempty), {col j}
    have color_jy : col jy = sInf (univ \ A) := by dsimp [col, idx]; rw [parabolicColor]
    have hmem : col jy ∈ univ \ A := by
      rw [color_jy]; refine csInf_mem ⟨N, ?_⟩
      simp only [A, not_exists, true_and, exists_prop, mem_iUnion, mem_singleton_iff, not_and,
        mem_univ, Set.mem_sdiff, Subtype.exists]
      exact fun k hk _ ↦ (parabolicColor_lt c hr_pos hr_le hN (hk.trans jy_lt)).ne'
    simp only [A, not_exists, true_and, exists_prop, mem_iUnion, mem_singleton_iff, not_and,
      mem_univ, Set.mem_sdiff, Subtype.exists] at hmem
    have hdisj := hmem jx jx_lt_jy; contrapose! hdisj
    simpa only [jxi, jyi, and_true, ← not_disjoint_iff_nonempty_inter] using hdisj
  · obtain ⟨a, ha_lt, hcb⟩ : ∃ a < last, c b ∈ parabolicBox (c (idx a)) (r (idx a)) := by
      simpa only [parabolicUnionUpTo, mem_iUnion, Subtype.exists, exists_prop] using
        mem_parabolicUnionUpTo_lastStep c hr_pos (τ := τ) (by norm_num) b
    simp only [s, exists_prop, mem_iUnion, mem_singleton_iff, biUnion_and', exists_eq_left,
      iUnion_exists, exists_and_left]
    exact ⟨⟨col a, parabolicColor_lt c hr_pos hr_le hN ha_lt⟩, a, rfl, ha_lt, hcb⟩

/-- **Topological parabolic Besicovitch covering theorem**: from any family of closed parabolic
boxes in `ℝ^n × ℝ` with positive uniformly bounded radii, one can extract `N` pairwise disjoint
subfamilies (with `N` depending only on `n`) whose union covers all centers of the family. -/
theorem exists_disjoint_parabolicBox_covering_families {n : ℕ} {β : Type u}
    (c : β → ParabolicProd n) (r : β → ℝ) (hr_pos : ∀ b, 0 < r b) {R : ℝ} (hr_le : ∀ b, r b ≤ R) :
    ∃ (N : ℕ) (s : Fin N → Set β),
      (∀ i : Fin N, (s i).PairwiseDisjoint fun j ↦ parabolicBox (c j) (r j)) ∧
        Set.range c ⊆ ⋃ i : Fin N, ⋃ j ∈ s i, parabolicBox (c j) (r j) :=
  let ⟨N, hN⟩ := exists_parabolicSatellite_bound n
  let ⟨s, hs1, hs2⟩ := exists_disjoint_parabolicBox_families_of_no_satellite c r hr_pos hr_le hN
  ⟨N, s, hs1, hs2⟩

private lemma exists_finset_disjoint_parabolicBoxes_large_measure {n : ℕ}
    (μ : Measure (ParabolicProd n)) [IsFiniteMeasure μ] {N : ℕ} (hN : NoParabolicSatellite n N)
    (s : Set (ParabolicProd n)) (r : ParabolicProd n → ℝ)
    (rpos : ∀ x ∈ s, 0 < r x) (rle : ∀ x ∈ s, r x ≤ 1) :
    ∃ t : Finset (ParabolicProd n), ↑t ⊆ s ∧
      μ (s \ ⋃ x ∈ t, parabolicBox x (r x)) ≤ N / (N + 1) * μ s ∧
      (t : Set (ParabolicProd n)).PairwiseDisjoint fun x ↦ parabolicBox x (r x) := by
  classical
  rcases le_or_gt (μ s) 0 with hμs | hμs
  · refine ⟨∅, by simp, ?_, by simp⟩; simp [le_bot_iff.1 hμs]
  have Npos : N ≠ 0 := by
    rintro rfl; exact hN (fun _ ↦ 0) (fun _ ↦ 1)
      ⟨fun _ ↦ zero_lt_one, fun _ _ h ↦ (h (by omega)).elim, fun _ h ↦ by omega⟩
  obtain ⟨o, so, omeas, μo⟩ := exists_measurable_superset μ s
  obtain ⟨u, hu, hu'⟩ := exists_disjoint_parabolicBox_families_of_no_satellite
    (fun x : s ↦ (x : ParabolicProd n)) (fun x : s ↦ r x) (fun x ↦ rpos x x.2)
    (R_bound := 1) (fun x ↦ rle x x.2) hN
  have u_count : ∀ i, (u i).Countable := fun i ↦
    (hu i).countable_of_nonempty_interior fun j _ ↦ nonempty_interior_parabolicBox (rpos j j.2)
  let v : Fin N → Set (ParabolicProd n) := fun i ↦ ⋃ (x : s) (_ : x ∈ u i), parabolicBox x (r x)
  have A : s = ⋃ i : Fin N, s ∩ v i := Subset.antisymm (fun x hx ↦ by
    obtain ⟨i, y, hyu, hxy⟩ : ∃ (i : Fin N) (y : s), y ∈ u i ∧ x ∈ parabolicBox y (r y) := by
      simpa only [mem_iUnion, bex_def] using hu' ⟨⟨x, hx⟩, rfl⟩
    exact mem_iUnion.2 ⟨i, hx, mem_iUnion₂.2 ⟨y, hyu, hxy⟩⟩)
    (iUnion_subset fun _ ↦ inter_subset_left)
  have S : ∑ _i : Fin N, μ s / N ≤ ∑ i, μ (s ∩ v i) := by
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
      ENNReal.mul_div_cancel (by simp [Npos]) (by finiteness)]
    conv_lhs => rw [A]
    exact measure_iUnion_fintype_le μ _
  obtain ⟨i, -, hi⟩ :=
    ENNReal.exists_le_of_sum_le ⟨⟨0, Nat.pos_of_ne_zero Npos⟩, Finset.mem_univ _⟩ S
  have hi' : μ s / (N + 1) < μ (s ∩ v i) := by
    grw [← hi, ← _root_.zero_lt_one, add_zero] <;> finiteness
  have B : μ (o ∩ v i) = ∑' x : u i, μ (o ∩ parabolicBox x (r x)) := by
    rw [show o ∩ v i = ⋃ (x : s) (_ : x ∈ u i), o ∩ parabolicBox x (r x) by simp [v, inter_iUnion],
      measure_biUnion (u_count i) ((hu i).mono fun _ ↦ inter_subset_right)
        (fun _ _ ↦ omeas.inter (measurableSet_parabolicBox _ _))]
  have C : HasSum (fun x : u i ↦ μ (o ∩ parabolicBox x (r x))) (μ (o ∩ v i)) :=
    B ▸ CompleteLattice.summable.hasSum
  obtain ⟨w, hw⟩ := ((tendsto_order.1 C).1 _
    (hi'.trans_le (measure_mono (inter_subset_inter_left _ so)))).exists
  refine ⟨Finset.image (fun x : u i ↦ (x : ParabolicProd n)) w, ?_, ?_, fun k hk l hl hkl ↦ ?_⟩
  · simp only [Finset.coe_image, image_subset_iff]; exact fun y _ ↦ y.1.2
  · suffices H : μ (o \ ⋃ x ∈ w, parabolicBox (↑x) (r ↑x)) ≤ N / (N + 1) * μ s by
      rw [Finset.set_biUnion_finset_image]
      exact (measure_mono (sdiff_subset_sdiff so Subset.rfl)).trans H
    have hnm : NullMeasurableSet ((⋃ x ∈ w, parabolicBox (↑x) (r ↑x)) ∩ o) μ :=
      (w.nullMeasurableSet_biUnion fun _ _ ↦
        (measurableSet_parabolicBox _ _).nullMeasurableSet).inter omeas.nullMeasurableSet
    rw [← sdiff_inter_self_eq_sdiff,
      measure_sdiff_le_iff_le_add hnm inter_subset_right (by finiteness)]
    calc
      μ o = 1 / (N + 1) * μ s + N / (N + 1) * μ s := by
        rw [μo, ← add_mul, ENNReal.div_add_div_same, add_comm, ENNReal.div_self, one_mul] <;> simp
      _ ≤ μ ((⋃ x ∈ w, parabolicBox (↑x) (r ↑x)) ∩ o) + N / (N + 1) * μ s := by
        gcongr; rw [one_div, mul_comm, ← div_eq_mul_inv]; refine hw.le.trans_eq ?_
        rw [← Finset.set_biUnion_coe, inter_comm _ o, inter_iUnion₂, Finset.set_biUnion_coe,
          measure_biUnion_finset]
        · exact ((show (w : Set (u i)).PairwiseDisjoint
              fun b : u i ↦ parabolicBox (b : ParabolicProd n) (r b) from
            fun k _ l _ hkl ↦ hu i k.2 l.2 (Subtype.val_injective.ne hkl)).mono
            fun _ ↦ inter_subset_right)
        · exact fun _ _ ↦ omeas.inter (measurableSet_parabolicBox _ _)
  · obtain ⟨k', -, rfl⟩ : ∃ k' : u i, k' ∈ w ∧ (k' : ParabolicProd n) = k := by
      simpa only [mem_image, Finset.mem_coe, Finset.coe_image] using hk
    obtain ⟨l', -, rfl⟩ : ∃ l' : u i, l' ∈ w ∧ (l' : ParabolicProd n) = l := by
      simpa only [mem_image, Finset.mem_coe, Finset.coe_image] using hl
    exact hu i k'.2 l'.2 fun h ↦ hkl (congrArg Subtype.val h)

/-- **Measurable parabolic Besicovitch covering theorem**: given an s-finite measure `μ` on
`ℝ^n × ℝ`, a set `s`, and for every `x ∈ s` a set `f x` of admissible positive radii accumulating at
`0`, together with a positive upper bound `R x`, there exists a countable pairwise disjoint family
of admissible closed parabolic boxes centered in `s` covering `μ`-almost all of `s`. -/
theorem exists_disjoint_parabolicBox_covering_ae {n : ℕ}
    (μ : Measure (ParabolicProd n)) [SFinite μ] (f : ParabolicProd n → Set ℝ)
    (s : Set (ParabolicProd n)) (hf : ∀ x ∈ s, ∀ δ > 0, (f x ∩ Set.Ioo 0 δ).Nonempty)
    (R : ParabolicProd n → ℝ) (hR : ∀ x ∈ s, 0 < R x) :
    ∃ (t : Set (ParabolicProd n)) (r : ParabolicProd n → ℝ), t.Countable ∧ t ⊆ s ∧
      (∀ x ∈ t, r x ∈ f x ∩ Set.Ioo 0 (R x)) ∧ μ (s \ ⋃ x ∈ t, parabolicBox x (r x)) = 0 ∧
      t.PairwiseDisjoint fun x ↦ parabolicBox x (r x) := by
  classical
  let g : ParabolicProd n → Set ℝ := fun x ↦ f x ∩ Set.Ioo 0 (R x)
  have hg : ∀ x ∈ s, ∀ δ > 0, (g x ∩ Set.Ioo 0 δ).Nonempty := fun x hx δ δpos ↦
    let ⟨r, hr⟩ := hf x hx (min δ (R x)) (lt_min δpos (hR x hx))
    ⟨r, ⟨⟨hr.1, hr.2.1, hr.2.2.trans_le (min_le_right _ _)⟩,
      ⟨hr.2.1, hr.2.2.trans_le (min_le_left _ _)⟩⟩⟩
  obtain ⟨ν, _, hμν, -⟩ := exists_isFiniteMeasure_absolutelyContinuous μ
  obtain ⟨N, hN⟩ := exists_parabolicSatellite_bound n
  let P : Finset (ParabolicProd n × ℝ) → Prop := fun t ↦
    ((t : Set (ParabolicProd n × ℝ)).PairwiseDisjoint fun p ↦ parabolicBox p.1 p.2) ∧
      (∀ p ∈ t, p.1 ∈ s) ∧ ∀ p ∈ t, p.2 ∈ g p.1
  have hstep : ∀ t : Finset (ParabolicProd n × ℝ), P t → ∃ u : Finset (ParabolicProd n × ℝ),
      t ⊆ u ∧ P u ∧ ν (s \ ⋃ p ∈ u, parabolicBox p.1 p.2) ≤
        N / (N + 1) * ν (s \ ⋃ p ∈ t, parabolicBox p.1 p.2) := fun t ht ↦ by
    set B := ⋃ p ∈ t, parabolicBox p.1 p.2 with hB
    have B_closed : IsClosed B := isClosed_biUnion_finset fun _ _ ↦ isClosed_parabolicBox _ _
    have hrad : ∀ x ∈ s \ B, ∃ r ∈ g x ∩ Set.Ioo 0 1, Disjoint B (parabolicBox x r) := fun x hx ↦ by
      obtain ⟨ε, hε_pos, hε_sub⟩ :=
        nhds_basis_closedBall.mem_iff.1 (B_closed.isOpen_compl.mem_nhds hx.2)
      obtain ⟨r, hr_g, hr_pos, hr_lt⟩ := hg x hx.1 (min ε 1) (lt_min hε_pos zero_lt_one)
      exact ⟨r, ⟨hr_g, hr_pos, hr_lt.trans_le (min_le_right _ _)⟩,
        disjoint_compl_right.mono_right ((parabolicBox_subset_closedBall
          (hr_lt.le.trans (min_le_right _ _)) (hr_lt.le.trans (min_le_left _ _))).trans hε_sub)⟩
    choose! r hr using hrad
    obtain ⟨v, vs', hνv, hv⟩ := exists_finset_disjoint_parabolicBoxes_large_measure ν hN (s \ B) r
      (fun x hx ↦ (hr x hx).1.2.1) (fun x hx ↦ (hr x hx).1.2.2.le)
    refine ⟨t ∪ Finset.image (fun x ↦ (x, r x)) v, Finset.subset_union_left, ⟨?_, ?_, ?_⟩, ?_⟩
    · simp only [Finset.coe_union, pairwiseDisjoint_union, ht.1, true_and, Finset.coe_image]
      refine ⟨fun p hp q hq hpq ↦ ?_, fun p hp q hq _ ↦ ?_⟩
      · rcases (mem_image _ _ _).1 hp with ⟨p', p'v, rfl⟩
        rcases (mem_image _ _ _).1 hq with ⟨q', q'v, rfl⟩
        exact hv p'v q'v fun hp'q' ↦ hpq (congrArg (fun z ↦ (z, r z)) hp'q')
      · rcases (mem_image _ _ _).1 hq with ⟨q', q'v, rfl⟩
        refine disjoint_of_subset_left ?_ (hr q' (vs' q'v)).2
        rw [hB, ← Finset.set_biUnion_coe]
        exact subset_biUnion_of_mem (u := fun z : ParabolicProd n × ℝ ↦ parabolicBox z.1 z.2) hp
    · rintro p hp; rcases Finset.mem_union.1 hp with h'p | h'p
      · exact ht.2.1 p h'p
      · rcases Finset.mem_image.1 h'p with ⟨p', p'v, rfl⟩; exact (vs' (Finset.mem_coe.2 p'v)).1
    · rintro p hp; rcases Finset.mem_union.1 hp with h'p | h'p
      · exact ht.2.2 p h'p
      · rcases Finset.mem_image.1 h'p with ⟨p', p'v, rfl⟩; exact (hr p' (vs' p'v)).1.1
    · convert hνv using 2
      rw [Finset.set_biUnion_union, ← Set.sdiff_sdiff, Finset.set_biUnion_finset_image]
  choose! F hF using hstep
  let u : ℕ → Finset (ParabolicProd n × ℝ) := fun k ↦ F^[k] ∅
  have u_succ : ∀ k : ℕ, u k.succ = F (u k) := fun k ↦ by
    simp only [u, Function.comp_apply, Function.iterate_succ']
  have Pu : ∀ k, P (u k) := fun k ↦ by
    induction k with | zero => simp [P, u] | succ k IH => rw [u_succ]; exact (hF (u k) IH).2.1
  let v : Set (ParabolicProd n × ℝ) := ⋃ k, (u k : Set (ParabolicProd n × ℝ))
  have v_count : v.Countable := countable_iUnion fun k ↦ (u k).countable_toSet
  have vs : ∀ p ∈ v, p.1 ∈ s := fun p hp ↦
    let ⟨k, hk⟩ := mem_iUnion.1 hp; (Pu k).2.1 p (Finset.mem_coe.1 hk)
  have vg : ∀ p ∈ v, p.2 ∈ g p.1 := fun p hp ↦
    let ⟨k, hk⟩ := mem_iUnion.1 hp; (Pu k).2.2 p (Finset.mem_coe.1 hk)
  have v_disj : v.PairwiseDisjoint fun p ↦ parabolicBox p.1 p.2 := by
    refine (pairwiseDisjoint_iUnion ?_).2 fun k ↦ (Pu k).1
    exact (monotone_nat_of_le_succ fun k ↦ by
      rw [← Nat.succ_eq_add_one, u_succ]; exact (hF (u k) (Pu k)).1).directed_le
  have μv : μ (s \ ⋃ p ∈ v, parabolicBox p.1 p.2) = 0 := by
    refine hμν (le_bot_iff.1 ?_)
    have B : ∀ k, ν (s \ ⋃ p ∈ u k, parabolicBox p.1 p.2) ≤
        ((N : ℝ≥0∞) / (N + 1)) ^ k * ν s := fun k ↦ by
      induction k with
      | zero => simp [u]
      | succ k IH =>
        rw [u_succ, pow_succ', mul_assoc]; exact (hF (u k) (Pu k)).2.2.trans (by gcongr)
    have C : Tendsto (fun k : ℕ ↦ ((N : ℝ≥0∞) / (N + 1)) ^ k * ν s) atTop (𝓝 (0 * ν s)) := by
      refine ENNReal.Tendsto.mul_const (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one ?_)
        (Or.inr (measure_lt_top ν s).ne)
      rw [ENNReal.div_lt_iff (by simp) (Or.inl (by finiteness)), one_mul]
      conv_lhs => rw [← add_zero (N : ℝ≥0∞)]
      exact ENNReal.add_lt_add_left (ENNReal.natCast_ne_top N) zero_lt_one
    rw [zero_mul] at C
    exact le_of_tendsto_of_tendsto' tendsto_const_nhds C fun k ↦ (measure_mono (sdiff_subset_sdiff
      Subset.rfl (biUnion_subset_biUnion_left
        (subset_iUnion (fun m ↦ (u m : Set (ParabolicProd n × ℝ))) k)))).trans (B k)
  obtain ⟨r, t, hvt⟩ :
      ∃ (r : ParabolicProd n → ℝ) (t : Set (ParabolicProd n)), v = graphOn r t := by
    rw [exists_eq_graphOn]; exact fun x hx y hy heq ↦ v_disj.eq hx hy <| not_disjoint_iff.2
      ⟨x.1, mem_parabolicBox_self (vg x hx).2.1.le, heq ▸ mem_parabolicBox_self (vg y hy).2.1.le⟩
  have hinj : InjOn (fun x ↦ (x, r x)) t := LeftInvOn.injOn (f₁' := Prod.fst) fun _ _ ↦ rfl
  rw [hvt] at v_count vs vg μv v_disj
  simp only [graphOn, forall_mem_image, biUnion_image, hinj.pairwiseDisjoint_image] at *
  exact ⟨t, r, countable_of_injective_of_countable_image hinj v_count, vs, vg, μv, v_disj⟩

end Covering

/-! ### Parabolic box Vitali family and differentiation of Radon measures -/

section Differentiation

variable {n : ℕ}

/-- The Vitali family of positive-radius closed parabolic boxes `parabolicBox x r` (`r > 0`) on
`ℝ^n × ℝ` for an s-finite Borel measure `μ` (in particular, any locally finite measure). -/
def parabolicBoxVitaliFamily (μ : Measure (ParabolicProd n)) [SFinite μ] : VitaliFamily μ where
  setsAt x := parabolicBox x '' Set.Ioi (0 : ℝ)
  measurableSet _ := forall_mem_image.2 fun _ _ ↦ measurableSet_parabolicBox _ _
  nonempty_interior _ := forall_mem_image.2 fun _ hr ↦ nonempty_interior_parabolicBox hr
  nontrivial x ε εpos := ⟨parabolicBox x (min ε 1), mem_image_of_mem _ (lt_min εpos zero_lt_one),
    parabolicBox_subset_closedBall (min_le_right _ _) (min_le_left _ _)⟩
  covering s f fsubset ffine := by
    let g : ParabolicProd n → Set ℝ := fun x ↦ {r | 0 < r ∧ parabolicBox x r ∈ f x}
    have hg : ∀ x ∈ s, ∀ δ > 0, (g x ∩ Set.Ioo 0 δ).Nonempty := fun x hx δ hδ ↦ by
      obtain ⟨t, tf, ht⟩ := ffine x hx ((δ / 2) ^ 2) (sq_pos_of_pos (half_pos hδ))
      obtain ⟨r, rpos, rfl⟩ : ∃ r : ℝ, 0 < r ∧ parabolicBox x r = t := by
        simpa using fsubset x hx tf
      have hpt : (x.1, x.2 + r ^ 2) ∈ parabolicBox x r := mem_parabolicBox_iff_dist_and_abs.2
        ⟨by simp [rpos.le], by simp [abs_of_pos (sq_pos_of_pos rpos)]⟩
      have hmem := mem_closedBall.1 (ht hpt)
      rw [Prod.dist_eq, max_le_iff, Real.dist_eq] at hmem
      have habs : |(x.2 + r ^ 2) - x.2| = r ^ 2 := by
        ring_nf; exact abs_of_pos (sq_pos_of_pos rpos)
      exact ⟨r, ⟨rpos, tf⟩, rpos,
        (by nlinarith [hmem.2, habs, half_pos hδ] : r ≤ δ / 2).trans_lt (half_lt_self hδ)⟩
    obtain ⟨t, r, -, ts, tg, μt, tdisj⟩ :=
      exists_disjoint_parabolicBox_covering_ae μ g s hg (fun _ ↦ 1) (fun _ _ ↦ zero_lt_one)
    let F : ParabolicProd n → ParabolicProd n × Set (ParabolicProd n) :=
      fun x ↦ (x, parabolicBox x (r x))
    refine ⟨F '' t, ?_, ?_, ?_, by rwa [biUnion_image]⟩
    · rintro _ ⟨x, hx, rfl⟩; exact ts hx
    · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxy; exact tdisj hx hy (ne_of_apply_ne F hxy)
    · rintro _ ⟨x, hx, rfl⟩; exact (tg x hx).1.2

@[simp, grind =]
theorem setsAt_parabolicBoxVitaliFamily (μ : Measure (ParabolicProd n)) [SFinite μ]
    (x : ParabolicProd n) :
    (parabolicBoxVitaliFamily μ).setsAt x = parabolicBox x '' Set.Ioi (0 : ℝ) := rfl

/-- As `r → 0⁺`, `parabolicBox x r` converges along `(parabolicBoxVitaliFamily μ).filterAt x`. -/
theorem tendsto_parabolicBoxVitaliFamily_filterAt
    (μ : Measure (ParabolicProd n)) [SFinite μ] (x : ParabolicProd n) :
    Tendsto (parabolicBox x) (𝓝[>] 0) ((parabolicBoxVitaliFamily μ).filterAt x) := by
  intro s hs; rw [mem_map]
  obtain ⟨ε, εpos, hε⟩ := (VitaliFamily.mem_filterAt_iff _).1 hs
  filter_upwards [Ioc_mem_nhdsGT (lt_min εpos zero_lt_one)] with r hr
  exact hε (parabolicBox x r) (mem_image_of_mem _ hr.1)
    (parabolicBox_subset_closedBall (hr.2.trans (min_le_right _ _)) (hr.2.trans (min_le_left _ _)))

/-- For `μ`-almost every `x`, sufficiently small positive-radius parabolic boxes at `x` have
positive `μ`-measure. -/
theorem ae_eventually_measure_parabolicBox_pos (μ : Measure (ParabolicProd n)) [SFinite μ] :
    ∀ᵐ x ∂μ, ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < μ (parabolicBox x r) := by
  filter_upwards [(parabolicBoxVitaliFamily μ).ae_eventually_measure_pos] with x hx
  exact (tendsto_parabolicBoxVitaliFamily_filterAt μ x).eventually hx

/-- **Parabolic Radon–Nikodym differentiation theorem**: for locally finite Borel measures `ν` and
`μ` on `ℝ^n × ℝ`, `ν (parabolicBox x r) / μ (parabolicBox x r)` converges to `ν.rnDeriv μ x` as
`r → 0⁺` for `μ`-almost every `x`. -/
theorem ae_tendsto_rnDeriv_parabolicBox (ν μ : Measure (ParabolicProd n))
    [IsLocallyFiniteMeasure μ] [IsLocallyFiniteMeasure ν] :
    ∀ᵐ x ∂μ, Tendsto (fun r ↦ ν (parabolicBox x r) / μ (parabolicBox x r)) (𝓝[>] 0)
      (𝓝 (ν.rnDeriv μ x)) := by
  filter_upwards [(parabolicBoxVitaliFamily μ).ae_tendsto_rnDeriv ν] with x hx using
    hx.comp (tendsto_parabolicBoxVitaliFamily_filterAt μ x)

/-- **Parabolic Lebesgue density theorem** for a measurable set `s`: for `μ`-almost every `x`,
`μ (s ∩ parabolicBox x r) / μ (parabolicBox x r)` converges to `s.indicator 1 x` as `r → 0⁺`. -/
theorem ae_tendsto_measure_inter_parabolicBox_div_of_measurableSet
    (μ : Measure (ParabolicProd n)) [IsLocallyFiniteMeasure μ]
    {s : Set (ParabolicProd n)} (hs : MeasurableSet s) :
    ∀ᵐ x ∂μ, Tendsto (fun r ↦ μ (s ∩ parabolicBox x r) / μ (parabolicBox x r)) (𝓝[>] 0)
      (𝓝 (s.indicator 1 x)) := by
  filter_upwards [(parabolicBoxVitaliFamily μ).ae_tendsto_measure_inter_div_of_measurableSet hs]
    with x hx using hx.comp (tendsto_parabolicBoxVitaliFamily_filterAt μ x)

/-- **Parabolic Lebesgue density theorem** for a `μ`-null-measurable set `s`: for `μ`-almost every
`x`, `μ (s ∩ parabolicBox x r) / μ (parabolicBox x r)` converges to `s.indicator 1 x` as
`r → 0⁺`. -/
theorem ae_tendsto_measure_inter_parabolicBox_div
    (μ : Measure (ParabolicProd n)) [IsLocallyFiniteMeasure μ]
    {s : Set (ParabolicProd n)} (hs : NullMeasurableSet s μ) :
    ∀ᵐ x ∂μ, Tendsto (fun r ↦ μ (s ∩ parabolicBox x r) / μ (parabolicBox x r)) (𝓝[>] 0)
      (𝓝 (s.indicator 1 x)) := by
  have hmeas : ∀ x r, μ (s ∩ parabolicBox x r) = μ (toMeasurable μ s ∩ parabolicBox x r) :=
    fun x r ↦ measure_congr (hs.toMeasurable_ae_eq.symm.inter EventuallyEqSet.rfl)
  filter_upwards [ae_tendsto_measure_inter_parabolicBox_div_of_measurableSet μ
      (measurableSet_toMeasurable μ s),
    indicator_ae_eq_of_ae_eq_set (f := (1 : ParabolicProd n → ℝ≥0∞)) hs.toMeasurable_ae_eq]
    with x hx hxs using by simpa only [hmeas, hxs] using hx

/-- For any subset `s` of `ℝ^n × ℝ` and locally finite measure `μ`, almost every point of `s` has
parabolic density `1`. -/
theorem ae_restrict_tendsto_measure_inter_parabolicBox_div
    (μ : Measure (ParabolicProd n)) [IsLocallyFiniteMeasure μ] (s : Set (ParabolicProd n)) :
    ∀ᵐ x ∂μ.restrict s,
      Tendsto (fun r ↦ μ (s ∩ parabolicBox x r) / μ (parabolicBox x r)) (𝓝[>] 0) (𝓝 1) := by
  filter_upwards [(parabolicBoxVitaliFamily μ).ae_tendsto_measure_inter_div s] with x hx using
    hx.comp (tendsto_parabolicBoxVitaliFamily_filterAt μ x)

/-- **Parabolic Lebesgue differentiation theorem** (mean norm oscillation form): for a locally
integrable Banach-valued function `f`, `⨍ y in parabolicBox x r, ‖f y - f x‖ ∂μ` tends to `0` as
`r → 0⁺` for `μ`-almost every `x`. -/
theorem ae_tendsto_average_norm_sub_parabolicBox {E : Type*} [NormedAddCommGroup E]
    (μ : Measure (ParabolicProd n)) [IsLocallyFiniteMeasure μ]
    {f : ParabolicProd n → E} (hf : LocallyIntegrable f μ) :
    ∀ᵐ x ∂μ, Tendsto (fun r ↦ ⨍ y in parabolicBox x r, ‖f y - f x‖ ∂μ) (𝓝[>] 0) (𝓝 0) := by
  filter_upwards [(parabolicBoxVitaliFamily μ).ae_tendsto_average_norm_sub hf] with x hx using
    hx.comp (tendsto_parabolicBoxVitaliFamily_filterAt μ x)

/-- **Parabolic Lebesgue differentiation theorem** for locally integrable real-valued functions:
`(μ (parabolicBox x r)).toReal⁻¹ * ∫ y in parabolicBox x r, |f y - f x| ∂μ` tends to `0` as
`r → 0⁺` for `μ`-almost every `x`. -/
theorem ae_tendsto_average_parabolicBox (μ : Measure (ParabolicProd n)) [IsLocallyFiniteMeasure μ]
    {f : ParabolicProd n → ℝ} (hf : LocallyIntegrable f μ) :
    ∀ᵐ x ∂μ, Tendsto
      (fun r ↦ (μ (parabolicBox x r)).toReal⁻¹ * ∫ y in parabolicBox x r, |f y - f x| ∂μ)
      (𝓝[>] 0) (𝓝 0) := by
  filter_upwards [ae_tendsto_average_norm_sub_parabolicBox μ hf] with x hx using
    by simpa only [Real.norm_eq_abs, setAverage_eq, measureReal_def, smul_eq_mul] using hx

/-- **Parabolic Lebesgue differentiation theorem** (Bochner average form): for a locally integrable
Banach-space-valued function `f`, `⨍ y in parabolicBox x r, f y ∂μ` converges to `f x` as `r → 0⁺`
for `μ`-almost every `x`. -/
theorem ae_tendsto_setAverage_parabolicBox {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (μ : Measure (ParabolicProd n)) [IsLocallyFiniteMeasure μ]
    {f : ParabolicProd n → E} (hf : LocallyIntegrable f μ) :
    ∀ᵐ x ∂μ, Tendsto (fun r ↦ ⨍ y in parabolicBox x r, f y ∂μ) (𝓝[>] 0) (𝓝 (f x)) := by
  filter_upwards [(parabolicBoxVitaliFamily μ).ae_tendsto_average hf] with x hx using
    hx.comp (tendsto_parabolicBoxVitaliFamily_filterAt μ x)
private lemma ennreal_edist_eq_enorm_sub_toReal {a b : ℝ≥0∞} (ha : a ≠ ∞) (hb : b ≠ ∞) :
    edist a b = ‖a.toReal - b.toReal‖ₑ := by
  lift a to ℝ≥0 using ha; lift b to ℝ≥0 using hb
  exact (ENNReal.edist_coe a b).trans ((Isometry.edist_eq NNReal.isometry_coe a b).symm.trans
    (eDist_eq_eNorm_sub _ _))

/-- For locally finite Borel measures `ν` and `μ` on `ℝ^n × ℝ`, the normalized Lebesgue integral
oscillation `(∫⁻ y in parabolicBox x r, edist (ν.rnDeriv μ y) (ν.rnDeriv μ x) ∂μ) /
μ (parabolicBox x r)` tends to `0` as `r → 0⁺` for `μ`-almost every `x`. -/
theorem ae_tendsto_lintegral_edist_rnDeriv_parabolicBox (ν μ : Measure (ParabolicProd n))
    [IsLocallyFiniteMeasure μ] [IsLocallyFiniteMeasure ν] :
    ∀ᵐ x ∂μ, Tendsto
      (fun r ↦ (∫⁻ y in parabolicBox x r, edist (ν.rnDeriv μ y) (ν.rnDeriv μ x) ∂μ) /
        μ (parabolicBox x r)) (𝓝[>] 0) (𝓝 0) := by
  let g : ParabolicProd n → ℝ := fun z ↦ (ν.rnDeriv μ z).toReal
  have hg : LocallyIntegrable g μ := fun x ↦
    let ⟨U, hU, hνU⟩ := ν.finiteAt_nhds x; ⟨U, hU, Measure.integrableOn_toReal_rnDeriv hνU.ne⟩
  have hfin : ∀ᵐ z ∂μ, ν.rnDeriv μ z < ∞ := Measure.rnDeriv_lt_top ν μ
  filter_upwards [(parabolicBoxVitaliFamily μ).ae_tendsto_lintegral_eNorm_sub_div hg, hfin]
    with x hx hx_lt
  refine (hx.comp (tendsto_parabolicBoxVitaliFamily_filterAt μ x)).congr fun r ↦ ?_
  dsimp only [Function.comp_apply, g]; congr 1; refine lintegral_congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [hfin] with y hy
  exact (ennreal_edist_eq_enorm_sub_toReal hy.ne hx_lt.ne).symm

end Differentiation
end
end Papers.arxiv_2103_16401
