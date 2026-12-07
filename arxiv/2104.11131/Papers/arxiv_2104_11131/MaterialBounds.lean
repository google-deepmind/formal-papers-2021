module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Artur Alho, Simone Calogero, Astrid
   Liljenberg, "Self-gravitating static balls of power-law elastic matter", arXiv:2104.11131
   (v1), https://arxiv.org/abs/2104.11131. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2104_11131.MaterialModels
public import Papers.arxiv_2104_11131.JohnHadamardModels
public import Mathlib.Topology.MetricSpace.Lipschitz

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Constitutive ODE Structural Bounds for SVK, John, and Hadamard Materials

Closed-form removable-singularity formulas, hyperbolicity and sign bounds, boundary radial
pressure crossing inequalities, and local Lipschitz regularity on compact boxes in $(0, \infty)^2$
for the Saint Venant–Kirchhoff (SVK), quasi-linear John ($\varepsilon = 0$), and Hadamard material
models of `arXiv:2104.11131v2`.

## Main declarations

- **General power-law regularity**: `exists_lipschitzOnWith_rpow`, `continuousOn_powerPrad`,
  `continuousOn_powerPtan`, `continuousOn_powerAHat`, `exists_lipschitzOnWith_powerPrad`,
  `exists_lipschitzOnWith_powerPtan`, `exists_lipschitzOnWith_powerAHat`.
- **Saint Venant–Kirchhoff (``)**: `svkAHat_eq`, `svkBHat_eq`, `svkAHat_diag_pos`,
  `svkAHat_diag_le`, `svkAHat_pos`, `svkBHat_nonpos`, `svkBHat_mul_sub_nonpos`,
  `svkPrad_nonpos_of_le_one`, `svkPrad_one_nonpos`, `svkPrad_one_neg`, `continuousOn_svkAHat`,
  `continuousOn_svkBHat`, `exists_lipschitzOnWith_svkAHat`, `exists_lipschitzOnWith_svkBHat`.
- **Quasi-linear John (``)**: `johnAHat_eq`, `johnBHat_eq`, `johnAHat_pos`,
  `johnAHat_diag_le`, `johnBHat_nonpos`, `johnBHat_mul_sub_nonpos`, `johnPrad_one_nonpos`,
  `johnPrad_one_neg`, `johnPrad_nonpos_of_le_one_le`, `continuousOn_johnAHat`,
  `continuousOn_johnBHat`, `exists_lipschitzOnWith_johnAHat`, `exists_lipschitzOnWith_johnBHat`.
- **Hadamard (``)**: `hadDeltaSharp_lt_hadDeltaFlat`,
  `hadDeltaSharp_gt_one_imp_lt_half`, `hadAHat_eq`, `hadBHat_eq`, `hadAHat_diag_pos`,
  `hadAHat_pos`, `hadAHat_diag_le`, `hadBHat_nonpos`, `hadBHat_mul_sub_nonpos`,
  `hadPrad_one_nonpos`, `hadPrad_one_neg`, `hadPrad_nonpos_of_le_one`, `continuousOn_hadAHat`,
  `continuousOn_hadBHat`, `exists_lipschitzOnWith_hadAHat`, `exists_lipschitzOnWith_hadBHat`.

## Source correspondence

- `Power_law_revision.tex` (`arXiv:2104.11131v2`):
  Section 3.1 (``, ``), Section 3.2 (``,
  ``), Section 3.3 (``, ``).
-/

public section

namespace Papers.arxiv_2104_11131

open Real Finset

/-! ### 1. Removable-Singularity Identities and Compact-Box Regularity -/

private lemma rpow_neg_one_div (δ η : ℝ) : (δ / η) ^ (-1 : ℝ) = η / δ := by
  rw [Real.rpow_neg_one, inv_div]

private lemma rpow_neg_two_div {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) :
    (δ / η) ^ (-2 : ℝ) = (η / δ) ^ 2 := by
  rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (div_pos hδ hη).le,
    Real.rpow_natCast, ← inv_pow, inv_div]

private lemma rpow_neg_three_div {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) :
    (δ / η) ^ (-3 : ℝ) = (η / δ) ^ 3 := by
  rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg (div_pos hδ hη).le,
    Real.rpow_natCast, ← inv_pow, inv_div]

private lemma rpow_neg_four_div {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) :
    (δ / η) ^ (-4 : ℝ) = (η / δ) ^ 4 := by
  rw [show (-4 : ℝ) = -((4 : ℕ) : ℝ) by norm_num, Real.rpow_neg (div_pos hδ hη).le,
    Real.rpow_natCast, ← inv_pow, inv_div]

private lemma one_sub_div_ne_zero {δ η : ℝ} (hη : 0 < η) (hne : δ ≠ η) : 1 - δ / η ≠ 0 :=
  sub_ne_zero.mpr fun h ↦ hne <| by
    calc δ = δ / η * η := by field_simp [hη.ne']
      _ = η := by rw [← h, one_mul]

private lemma bBracket_neg_two {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) (hne : δ ≠ η) :
    ((δ / η) ^ ((1 : ℝ) + -2) - δ / η) / (1 - δ / η) + -2 * (δ / η) ^ ((1 : ℝ) + -2) =
      (δ - η) / δ := by
  have h1y := one_sub_div_ne_zero hη hne
  rw [show (1 : ℝ) + -2 = -1 by norm_num, rpow_neg_one_div]
  field_simp [hδ.ne', hη.ne', h1y]; ring

private lemma bBracket_neg_four {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) (hne : δ ≠ η) :
    ((δ / η) ^ ((1 : ℝ) + -4) - δ / η) / (1 - δ / η) + -4 * (δ / η) ^ ((1 : ℝ) + -4) =
      (δ - η) / δ * (1 + 2 * (η / δ) + 3 * (η / δ) ^ 2) := by
  have h1y := one_sub_div_ne_zero hη hne
  rw [show (1 : ℝ) + -4 = -3 by norm_num, rpow_neg_three_div hδ hη]
  field_simp [hδ.ne', hη.ne', h1y]; ring

private lemma rpow_two_thirds_le {x c : ℝ} (hx : 0 < x) (hc : 0 < c)
    (h : x ≤ c ^ (3 / 2 : ℝ)) : x ^ (2 / 3 : ℝ) ≤ c := by
  have h' := Real.rpow_le_rpow hx.le h (by norm_num : (0 : ℝ) ≤ 2 / 3)
  rw [← Real.rpow_mul hc.le] at h'; norm_num at h'; exact h'

private lemma rpow_two_thirds_lt {x c : ℝ} (hx : 0 < x) (hc : 0 < c)
    (h : x < c ^ (3 / 2 : ℝ)) : x ^ (2 / 3 : ℝ) < c := by
  have h' := Real.rpow_lt_rpow hx.le h (by norm_num : (0 : ℝ) < 2 / 3)
  rw [← Real.rpow_mul hc.le] at h'; norm_num at h'; exact h'

private lemma rpow_neg_le_mul_div_sq {δ η δc p : ℝ} (hδ : 0 < δ) (hδη : δ ≤ η) (hηc : η ≤ δc)
    (hp : p ≤ 0) : δc ^ p ≤ η ^ p * (η / δ) ^ 2 := by
  have hη : 0 < η := hδ.trans_le hδη
  have hq : 1 ≤ (η / δ) ^ 2 := by have := (one_le_div hδ).mpr hδη; nlinarith
  calc δc ^ p ≤ η ^ p := Real.rpow_le_rpow_of_nonpos hη hηc hp
    _ = η ^ p * 1 := (mul_one _).symm
    _ ≤ η ^ p * (η / δ) ^ 2 := mul_le_mul_of_nonneg_left hq (Real.rpow_pos_of_pos hη _).le

/-- For every real exponent $p$ and compact interval $[a, b] \subset (0, \infty)$, the power
map $x \mapsto x^p$ is Lipschitz on $[a, b]$. -/
theorem exists_lipschitzOnWith_rpow (p : ℝ) {a b : ℝ} (ha : 0 < a) :
    ∃ L : NNReal, LipschitzOnWith L (fun x : ℝ ↦ x ^ p) (Set.Icc a b) := by
  by_cases hab : a ≤ b
  · let C : NNReal := ⟨|p| * max (a ^ (p - 1)) (b ^ (p - 1)), by positivity⟩
    refine ⟨C, (convex_Icc a b).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
      (fun x hx ↦ (Real.hasDerivAt_rpow_const (Or.inl (ha.trans_le hx.1).ne')).hasDerivWithinAt)
      fun x hx ↦ ?_⟩
    have hxpos : 0 < x := ha.trans_le hx.1
    change ‖p * x ^ (p - 1)‖ ≤ |p| * max (a ^ (p - 1)) (b ^ (p - 1))
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hxpos _)]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg p)
    rcases le_total 0 (p - 1) with hp | hp
    · exact (Real.rpow_le_rpow hxpos.le hx.2 hp).trans (le_max_right _ _)
    · exact (Real.rpow_le_rpow_of_nonpos ha hx.1 hp).trans (le_max_left _ _)
  · exact ⟨0, lipschitzOnWith_iff_dist_le_mul.mpr fun _ hx ↦
      absurd (Set.Icc_eq_empty hab ▸ hx) (Set.notMem_empty _)⟩

private lemma exists_lip_congr {S : Set (ℝ × ℝ)} {f g : ℝ × ℝ → ℝ}
    (hfg : ∀ q ∈ S, f q = g q) (hg : ∃ L : NNReal, LipschitzOnWith L g S) :
    ∃ L : NNReal, LipschitzOnWith L f S := by
  obtain ⟨L, hL⟩ := hg
  refine ⟨L, lipschitzOnWith_iff_dist_le_mul.mpr fun x hx y hy ↦ ?_⟩
  rw [hfg x hx, hfg y hy]; exact lipschitzOnWith_iff_dist_le_mul.mp hL x hx y hy

private lemma exists_lip_const (c : ℝ) (S : Set (ℝ × ℝ)) :
    ∃ L : NNReal, LipschitzOnWith L (fun _ ↦ c) S :=
  ⟨0, lipschitzOnWith_iff_dist_le_mul.mpr fun _ _ _ _ ↦ by simp⟩

private lemma exists_lip_rpow_fst (p : ℝ) {a b : ℝ} (ha : 0 < a) :
    ∃ L : NNReal, LipschitzOnWith L (fun q : ℝ × ℝ ↦ q.1 ^ p) (Set.Icc a b ×ˢ Set.Icc a b) := by
  obtain ⟨L, hL⟩ := exists_lipschitzOnWith_rpow p ha
  exact ⟨L, lipschitzOnWith_iff_dist_le_mul.mpr fun x hx y hy ↦
    (lipschitzOnWith_iff_dist_le_mul.mp hL x.1 hx.1 y.1 hy.1).trans
      (mul_le_mul_of_nonneg_left (le_max_left _ _) L.coe_nonneg)⟩

private lemma exists_lip_rpow_snd (p : ℝ) {a b : ℝ} (ha : 0 < a) :
    ∃ L : NNReal, LipschitzOnWith L (fun q : ℝ × ℝ ↦ q.2 ^ p) (Set.Icc a b ×ˢ Set.Icc a b) := by
  obtain ⟨L, hL⟩ := exists_lipschitzOnWith_rpow p ha
  exact ⟨L, lipschitzOnWith_iff_dist_le_mul.mpr fun x hx y hy ↦
    (lipschitzOnWith_iff_dist_le_mul.mp hL x.2 hx.2 y.2 hy.2).trans
      (mul_le_mul_of_nonneg_left (le_max_right _ _) L.coe_nonneg)⟩

private lemma exists_lip_add {S : Set (ℝ × ℝ)} {f g : ℝ × ℝ → ℝ}
    (hf : ∃ L : NNReal, LipschitzOnWith L f S) (hg : ∃ L : NNReal, LipschitzOnWith L g S) :
    ∃ L : NNReal, LipschitzOnWith L (fun q ↦ f q + g q) S := by
  obtain ⟨L₁, hL₁⟩ := hf; obtain ⟨L₂, hL₂⟩ := hg
  refine ⟨L₁ + L₂, lipschitzOnWith_iff_dist_le_mul.mpr fun x hx y hy ↦ ?_⟩
  have h1 := lipschitzOnWith_iff_dist_le_mul.mp hL₁ x hx y hy
  have h2 := lipschitzOnWith_iff_dist_le_mul.mp hL₂ x hx y hy
  simp only [Real.dist_eq, NNReal.coe_add] at h1 h2 ⊢
  calc |f x + g x - (f y + g y)| = |(f x - f y) + (g x - g y)| := by ring_nf
    _ ≤ |f x - f y| + |g x - g y| := abs_add_le _ _
    _ ≤ (L₁ + L₂) * dist x y := by linarith

private lemma exists_lip_const_mul {S : Set (ℝ × ℝ)} (c : ℝ) {f : ℝ × ℝ → ℝ}
    (hf : ∃ L : NNReal, LipschitzOnWith L f S) :
    ∃ L : NNReal, LipschitzOnWith L (fun q ↦ c * f q) S := by
  obtain ⟨L, hL⟩ := hf
  let kc : NNReal := ⟨|c|, abs_nonneg c⟩
  refine ⟨kc * L, lipschitzOnWith_iff_dist_le_mul.mpr fun x hx y hy ↦ ?_⟩
  have h1 := lipschitzOnWith_iff_dist_le_mul.mp hL x hx y hy
  simp only [Real.dist_eq, NNReal.coe_mul] at h1 ⊢
  rw [← mul_sub, abs_mul]
  calc |c| * |f x - f y| ≤ |c| * (L * dist x y) := mul_le_mul_of_nonneg_left h1 (abs_nonneg c)
    _ = (kc : ℝ) * L * dist x y := by change |c| * (L * dist x y) = |c| * L * dist x y; ring

private lemma exists_lip_sub {S : Set (ℝ × ℝ)} {f g : ℝ × ℝ → ℝ}
    (hf : ∃ L : NNReal, LipschitzOnWith L f S) (hg : ∃ L : NNReal, LipschitzOnWith L g S) :
    ∃ L : NNReal, LipschitzOnWith L (fun q ↦ f q - g q) S :=
  exists_lip_congr (fun _ _ ↦ by ring) (exists_lip_add hf (exists_lip_const_mul (-1) hg))

private lemma exists_lip_mul {S : Set (ℝ × ℝ)} (hS : IsCompact S) {f g : ℝ × ℝ → ℝ}
    (hf : ∃ L : NNReal, LipschitzOnWith L f S) (hg : ∃ L : NNReal, LipschitzOnWith L g S) :
    ∃ L : NNReal, LipschitzOnWith L (fun q ↦ f q * g q) S := by
  obtain ⟨L₁, hL₁⟩ := hf; obtain ⟨L₂, hL₂⟩ := hg
  obtain ⟨M₁, hM₁⟩ := hS.exists_bound_of_continuousOn hL₁.continuousOn
  obtain ⟨M₂, hM₂⟩ := hS.exists_bound_of_continuousOn hL₂.continuousOn
  let N₁ : NNReal := ⟨max M₁ 0, le_max_right _ _⟩
  let N₂ : NNReal := ⟨max M₂ 0, le_max_right _ _⟩
  refine ⟨L₁ * N₂ + N₁ * L₂, lipschitzOnWith_iff_dist_le_mul.mpr fun x hx y hy ↦ ?_⟩
  have h1 := lipschitzOnWith_iff_dist_le_mul.mp hL₁ x hx y hy
  have h2 := lipschitzOnWith_iff_dist_le_mul.mp hL₂ x hx y hy
  have hb₁ : |f y| ≤ N₁ := (Real.norm_eq_abs _ ▸ hM₁ y hy).trans (le_max_left _ _)
  have hb₂ : |g x| ≤ N₂ := (Real.norm_eq_abs _ ▸ hM₂ x hx).trans (le_max_left _ _)
  simp only [Real.dist_eq, NNReal.coe_add, NNReal.coe_mul] at h1 h2 ⊢
  calc |f x * g x - f y * g y| = |(f x - f y) * g x + f y * (g x - g y)| := by ring_nf
    _ ≤ |f x - f y| * |g x| + |f y| * |g x - g y| := by
        simpa [abs_mul] using abs_add_le ((f x - f y) * g x) (f y * (g x - g y))
    _ ≤ (L₁ * dist x y) * N₂ + N₁ * (L₂ * dist x y) :=
        add_le_add (mul_le_mul h1 hb₂ (abs_nonneg _) (by positivity))
          (mul_le_mul hb₁ h2 (abs_nonneg _) N₁.coe_nonneg)
    _ = (L₁ * N₂ + N₁ * L₂) * dist x y := by ring

private lemma exists_lip_finset_sum {ι : Type*} {S : Set (ℝ × ℝ)} (s : Finset ι)
    (F : ι → ℝ × ℝ → ℝ) (hF : ∀ i ∈ s, ∃ L : NNReal, LipschitzOnWith L (F i) S) :
    ∃ L : NNReal, LipschitzOnWith L (fun q ↦ ∑ i ∈ s, F i q) S := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using exists_lip_const 0 S
  | @insert a t ha ih =>
    exact exists_lip_congr (fun _ _ ↦ Finset.sum_insert ha)
      (exists_lip_add (hF a (Finset.mem_insert_self a t))
        (ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)))

private lemma exists_lip_ratio {a b : ℝ} (ha : 0 < a) :
    ∃ L : NNReal, LipschitzOnWith L (fun q : ℝ × ℝ ↦ q.2 * q.1 ^ (-1 : ℝ))
      (Set.Icc a b ×ˢ Set.Icc a b) :=
  exists_lip_mul (isCompact_Icc.prod isCompact_Icc)
    (exists_lip_congr (fun q _ ↦ (Real.rpow_one q.2).symm) (exists_lip_rpow_snd 1 ha))
    (exists_lip_rpow_fst (-1) ha)

private lemma continuousOn_posQuad_of_box {f : ℝ × ℝ → ℝ}
    (hf : ∀ a b : ℝ, 0 < a → ∃ L : NNReal, LipschitzOnWith L f (Set.Icc a b ×ˢ Set.Icc a b)) :
    ContinuousOn f {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2} := by
  intro p hp
  let a : ℝ := min p.1 p.2 / 2
  let b : ℝ := max p.1 p.2 + 1
  obtain ⟨L, hL⟩ := hf a b (div_pos (lt_min hp.1 hp.2) two_pos)
  have hmem : Set.Icc a b ×ˢ Set.Icc a b ∈ nhds p := by
    refine Filter.mem_of_superset
      ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩)
      (Set.prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self)
    · dsimp only [a]; linarith [min_le_left p.1 p.2, lt_min hp.1 hp.2]
    · dsimp only [b]; linarith [le_max_left p.1 p.2]
    · dsimp only [a]; linarith [min_le_right p.1 p.2, lt_min hp.1 hp.2]
    · dsimp only [b]; linarith [le_max_right p.1 p.2]
  exact (hL.continuousOn.continuousAt hmem).continuousWithinAt

private lemma exists_lip_powerBlock {m : ℕ} {n : Fin m → ℕ} {a b : ℝ} (ha : 0 < a) (c : ℝ)
    (J : Finset (Fin m)) (I : (j : Fin m) → Finset (Fin (n j)))
    (t : Fin m → ℝ) (w r : (j : Fin m) → Fin (n j) → ℝ) :
    ∃ L : NNReal, LipschitzOnWith L
      (fun q : ℝ × ℝ ↦ c * ∑ j ∈ J, q.2 ^ t j * ∑ i ∈ I j, w j i * (q.1 / q.2) ^ r j i)
      (Set.Icc a b ×ˢ Set.Icc a b) := by
  have hK : IsCompact (Set.Icc a b ×ˢ Set.Icc a b) := isCompact_Icc.prod isCompact_Icc
  refine exists_lip_congr (g := fun q : ℝ × ℝ ↦
      c * ∑ j ∈ J, ∑ i ∈ I j, w j i * (q.1 ^ r j i * q.2 ^ (t j - r j i))) ?_ ?_
  · rintro ⟨δ, η⟩ ⟨hδ, hη⟩
    have hδp : 0 < δ := ha.trans_le hδ.1; have hηp : 0 < η := ha.trans_le hη.1
    congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h : η ^ t j * (δ / η) ^ r j i = δ ^ r j i * η ^ (t j - r j i) := by
      rw [Real.div_rpow hδp.le hηp.le, div_eq_mul_inv, ← Real.rpow_neg hηp.le]
      calc η ^ t j * (δ ^ r j i * η ^ (-r j i)) = δ ^ r j i * (η ^ t j * η ^ (-r j i)) := by ring
        _ = δ ^ r j i * η ^ (t j - r j i) := by rw [← Real.rpow_add hηp, sub_eq_add_neg]
    linear_combination w j i * h
  · exact exists_lip_const_mul c <| exists_lip_finset_sum J _ fun j _ ↦
      exists_lip_finset_sum (I j) _ fun i _ ↦ exists_lip_const_mul (w j i) <|
        exists_lip_mul hK (exists_lip_rpow_fst (r j i) ha) (exists_lip_rpow_snd _ ha)

/-- `powerPrad e κ α` is Lipschitz on every compact box $[a, b]^2 \subset (0, \infty)^2$. -/
theorem exists_lipschitzOnWith_powerPrad (e : PowerLawExponents) (κ : ℝ)
    (α : (j : Fin e.m) → Fin (e.n j) → ℝ) {a b : ℝ} (ha : 0 < a) :
    ∃ L : NNReal, LipschitzOnWith L (Function.uncurry (powerPrad e κ α))
      (Set.Icc a b ×ˢ Set.Icc a b) := by
  refine exists_lip_congr ?_ (exists_lip_powerBlock ha κ Finset.univ (fun _ ↦ Finset.univ)
    (fun j ↦ 1 + e.θ j) (fun j i ↦ α j i * e.β j i) (fun j i ↦ 1 + e.β j i))
  rintro ⟨δ, η⟩ _; exact powerPrad_def e κ α δ η

/-- `powerPtan e κ α` is Lipschitz on every compact box $[a, b]^2 \subset (0, \infty)^2$. -/
theorem exists_lipschitzOnWith_powerPtan (e : PowerLawExponents) (κ : ℝ)
    (α : (j : Fin e.m) → Fin (e.n j) → ℝ) {a b : ℝ} (ha : 0 < a) :
    ∃ L : NNReal, LipschitzOnWith L (Function.uncurry (powerPtan e κ α))
      (Set.Icc a b ×ˢ Set.Icc a b) := by
  refine exists_lip_congr ?_ (exists_lip_powerBlock ha (κ / 2) Finset.univ (fun _ ↦ Finset.univ)
    (fun j ↦ 1 + e.θ j) (fun j i ↦ α j i * (3 * e.θ j - e.β j i)) (fun j i ↦ 1 + e.β j i))
  rintro ⟨δ, η⟩ _; exact powerPtan_def e κ α δ η

/-- `powerAHat e κ α` is Lipschitz on every compact box $[a, b]^2 \subset (0, \infty)^2$. -/
theorem exists_lipschitzOnWith_powerAHat (e : PowerLawExponents) (κ : ℝ)
    (α : (j : Fin e.m) → Fin (e.n j) → ℝ) {a b : ℝ} (ha : 0 < a) :
    ∃ L : NNReal, LipschitzOnWith L (Function.uncurry (powerAHat e κ α))
      (Set.Icc a b ×ˢ Set.Icc a b) := by
  refine exists_lip_congr ?_ (exists_lip_powerBlock ha κ (activeOuter e) (activeInner e)
    e.θ (fun j i ↦ α j i * e.β j i * (1 + e.β j i)) e.β)
  rintro ⟨δ, η⟩ _; exact powerAHat_def e κ α δ η

/-- `powerPrad e κ α` is continuous on $(0, \infty)^2$. -/
theorem continuousOn_powerPrad (e : PowerLawExponents) (κ : ℝ)
    (α : (j : Fin e.m) → Fin (e.n j) → ℝ) :
    ContinuousOn (Function.uncurry (powerPrad e κ α)) {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2} :=
  continuousOn_posQuad_of_box fun _ _ ha ↦ exists_lipschitzOnWith_powerPrad e κ α ha

/-- `powerPtan e κ α` is continuous on $(0, \infty)^2$. -/
theorem continuousOn_powerPtan (e : PowerLawExponents) (κ : ℝ)
    (α : (j : Fin e.m) → Fin (e.n j) → ℝ) :
    ContinuousOn (Function.uncurry (powerPtan e κ α)) {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2} :=
  continuousOn_posQuad_of_box fun _ _ ha ↦ exists_lipschitzOnWith_powerPtan e κ α ha

/-- `powerAHat e κ α` is continuous on $(0, \infty)^2$. -/
theorem continuousOn_powerAHat (e : PowerLawExponents) (κ : ℝ)
    (α : (j : Fin e.m) → Fin (e.n j) → ℝ) :
    ContinuousOn (Function.uncurry (powerAHat e κ α)) {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2} :=
  continuousOn_posQuad_of_box fun _ _ ha ↦ exists_lipschitzOnWith_powerAHat e κ α ha

/-! ### 2. Saint Venant–Kirchhoff (SVK) Bounds and Regularity -/

private lemma svk_θ0' : svkExponents.θ ⟨0, by decide⟩ = -4 / 3 := rfl
private lemma svk_θ1' : svkExponents.θ ⟨1, by decide⟩ = -2 / 3 := rfl
private lemma svk_β00' : svkExponents.β ⟨0, by decide⟩ ⟨0, by decide⟩ = -4 := rfl
private lemma svk_β01' : svkExponents.β ⟨0, by decide⟩ ⟨1, by decide⟩ = -2 := rfl
private lemma svk_β10' : svkExponents.β ⟨1, by decide⟩ ⟨0, by decide⟩ = -2 := rfl
private lemma svkAlpha_00 (ν : ℝ) :
    svkAlpha ν ⟨0, by decide⟩ ⟨0, by decide⟩ = 3 * (1 - ν) / (8 * (1 + ν)) := rfl
private lemma svkAlpha_01 (ν : ℝ) :
    svkAlpha ν ⟨0, by decide⟩ ⟨1, by decide⟩ = 3 * ν / (2 * (1 + ν)) := rfl
private lemma svkAlpha_10 (ν : ℝ) :
    svkAlpha ν ⟨1, by decide⟩ ⟨0, by decide⟩ = -3 / 4 := rfl

/-- Closed-form expression for SVK $\widehat{a}(\delta, \eta)$ on $(0, \infty)^2$. -/
theorem svkAHat_eq (κ ν : ℝ) {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) :
    powerAHat svkExponents κ (svkAlpha ν) δ η =
      κ * (η ^ (-4 / 3 : ℝ) * (η / δ) ^ 2 *
        (9 * (1 - ν) / (2 * (1 + ν)) * (η / δ) ^ 2 + 3 * ν / (1 + ν) -
          3 / 2 * η ^ (2 / 3 : ℝ))) := by
  rw [powerAHat_def, svk_activeOuter, Finset.sum_pair (by decide),
    svk_activeInner_zero, svk_activeInner_one, Finset.sum_pair (by decide), Finset.sum_singleton]
  simp only [svk_θ0', svk_θ1', svk_β00', svk_β01', svk_β10', svkAlpha_00, svkAlpha_01, svkAlpha_10]
  rw [rpow_neg_four_div hδ hη, rpow_neg_two_div hδ hη,
    show η ^ (-2 / 3 : ℝ) = η ^ (-4 / 3 : ℝ) * η ^ (2 / 3 : ℝ) by rw [← Real.rpow_add hη]; norm_num]
  by_cases hν : 1 + ν = 0
  · have hν' : ν = -1 := by linarith
    subst hν'; simp only [add_neg_cancel, mul_zero, div_zero, zero_mul, add_zero, zero_add]; ring
  · field_simp [hν]; ring

/-- Closed-form removable-singularity expression for SVK $\widehat{b}(\delta, \eta)$ on all of
$(0, \infty)^2$ (including the diagonal $\delta = \eta$). -/
theorem svkBHat_eq (κ ν : ℝ) {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) :
    powerBHat svkExponents κ (svkAlpha ν) δ η =
      κ * ((δ - η) / δ * η ^ (-4 / 3 : ℝ) *
        (3 * (1 - ν) / (1 + ν) * (1 + 2 * (η / δ) + 3 * (η / δ) ^ 2) +
          3 * ν / (1 + ν) - 3 * η ^ (2 / 3 : ℝ))) := by
  by_cases hne : δ = η
  · subst hne; simp [powerBHat_diag]
  · rw [powerBHat_def, ite_eq_right hne, svk_activeOuter, Finset.sum_pair (by decide),
      svk_activeInner_zero, svk_activeInner_one, Finset.sum_pair (by decide), Finset.sum_singleton]
    simp only [svk_θ0', svk_θ1', svk_β00', svk_β01', svk_β10', svkAlpha_00, svkAlpha_01,
      svkAlpha_10]
    rw [bBracket_neg_four hδ hη hne, bBracket_neg_two hδ hη hne,
      show η ^ (-2 / 3 : ℝ) = η ^ (-4 / 3 : ℝ) * η ^ (2 / 3 : ℝ) by
        rw [← Real.rpow_add hη]; norm_num]
    by_cases hν : 1 + ν = 0
    · have hν' : ν = -1 := by linarith
      subst hν'; simp only [add_neg_cancel, mul_zero, div_zero, zero_mul, add_zero, zero_add]; ring
    · field_simp [hν]; ring

/-- SVK center hyperbolicity $\widehat{a}(\delta_c, \delta_c) > 0$ for
$0 < \delta_c < \Delta_\flat(\nu)$. -/
theorem svkAHat_diag_pos {κ ν δc : ℝ} (hκ : 0 < κ) (hν1 : -1 < ν) (hν2 : ν ≤ 1 / 2)
    (hδ : 0 < δc) (hflat : δc < svkDeltaFlat ν) :
    0 < powerAHat svkExponents κ (svkAlpha ν) δc δc := by
  rw [svkAHat_diag κ ν (by linarith) hδ]
  rw [svkDeltaFlat_def] at hflat
  have hpow := rpow_two_thirds_lt hδ (div_pos (by linarith) (by linarith)) hflat
  have hmul := (lt_div_iff₀ (by linarith : (0 : ℝ) < 1 + ν)).mp hpow
  exact mul_pos hκ (div_pos (by linarith) (mul_pos (by linarith) (Real.rpow_pos_of_pos hδ _)))

/-- Uniform lower bound for SVK $\widehat{a}(\delta, \eta)$ on
$0 < \delta \le \eta \le \delta_c \le \Delta_\flat(\nu)$:
$\widehat{a}(\delta_c, \delta_c) \le \widehat{a}(\delta, \eta)$. -/
theorem svkAHat_diag_le {κ ν δ η δc : ℝ} (hκ : 0 < κ) (hν1 : -1 < ν) (hν2 : ν ≤ 1 / 2)
    (hδ : 0 < δ) (hδη : δ ≤ η) (hηc : η ≤ δc) (hflat : δc ≤ svkDeltaFlat ν) :
    powerAHat svkExponents κ (svkAlpha ν) δc δc ≤
      powerAHat svkExponents κ (svkAlpha ν) δ η := by
  have hη : 0 < η := hδ.trans_le hδη
  have hδc : 0 < δc := hη.trans_le hηc
  rw [svkAHat_eq κ ν hδc hδc, svkAHat_eq κ ν hδ hη, div_self hδc.ne', one_pow, mul_one, mul_one]
  refine mul_le_mul_of_nonneg_left ?_ hκ.le
  have h1ν : 0 < 1 + ν := by linarith
  have hq2 : 1 ≤ (η / δ) ^ 2 := by have := (one_le_div hδ).mpr hδη; nlinarith
  have hη_pow : η ^ (2 / 3 : ℝ) ≤ δc ^ (2 / 3 : ℝ) := Real.rpow_le_rpow hη.le hηc (by norm_num)
  have hbr_nn :
      0 ≤ 9 * (1 - ν) / (2 * (1 + ν)) + 3 * ν / (1 + ν) - 3 / 2 * δc ^ (2 / 3 : ℝ) := by
    rw [svkDeltaFlat_def] at hflat
    have hmul := (le_div_iff₀ h1ν).mp (rpow_two_thirds_le hδc (div_pos (by linarith) h1ν) hflat)
    rw [show 9 * (1 - ν) / (2 * (1 + ν)) + 3 * ν / (1 + ν) - 3 / 2 * δc ^ (2 / 3 : ℝ) =
        3 * (3 - ν - (1 + ν) * δc ^ (2 / 3 : ℝ)) / (2 * (1 + ν)) by field_simp [h1ν.ne']; ring]
    exact div_nonneg (by linarith) (by linarith)
  have hbr_le :
      9 * (1 - ν) / (2 * (1 + ν)) + 3 * ν / (1 + ν) - 3 / 2 * δc ^ (2 / 3 : ℝ) ≤
      9 * (1 - ν) / (2 * (1 + ν)) * (η / δ) ^ 2 + 3 * ν / (1 + ν) - 3 / 2 * η ^ (2 / 3 : ℝ) := by
    have hc : 0 < 9 * (1 - ν) / (2 * (1 + ν)) := div_pos (by linarith) (by linarith)
    nlinarith
  exact mul_le_mul (rpow_neg_le_mul_div_sq hδ hδη hηc (by norm_num)) hbr_le hbr_nn (by positivity)

/-- Strict hyperbolicity $\widehat{a}(\delta, \eta) > 0$ for SVK on
$0 < \delta \le \eta < \Delta_\flat(\nu)$. -/
theorem svkAHat_pos {κ ν δ η : ℝ} (hκ : 0 < κ) (hν1 : -1 < ν) (hν2 : ν ≤ 1 / 2)
    (hδ : 0 < δ) (hδη : δ ≤ η) (hflat : η < svkDeltaFlat ν) :
    0 < powerAHat svkExponents κ (svkAlpha ν) δ η :=
  lt_of_lt_of_le (svkAHat_diag_pos hκ hν1 hν2 (hδ.trans_le hδη) hflat)
    (svkAHat_diag_le hκ hν1 hν2 hδ hδη le_rfl hflat.le)

/-- Non-positivity $\widehat{b}(\delta, \eta) \le 0$ for SVK on
$0 < \delta \le \eta \le \Delta_\flat(\nu)$. -/
theorem svkBHat_nonpos {κ ν δ η : ℝ} (hκ : 0 < κ) (hν1 : -1 < ν) (hν2 : ν ≤ 1 / 2)
    (hδ : 0 < δ) (hδη : δ ≤ η) (hflat : η ≤ svkDeltaFlat ν) :
    powerBHat svkExponents κ (svkAlpha ν) δ η ≤ 0 := by
  have hη : 0 < η := hδ.trans_le hδη
  rw [svkBHat_eq κ ν hδ hη]
  have h1ν : 0 < 1 + ν := by linarith
  have hpoly : 6 ≤ 1 + 2 * (η / δ) + 3 * (η / δ) ^ 2 := by
    have := (one_le_div hδ).mpr hδη; nlinarith
  rw [svkDeltaFlat_def] at hflat
  have hle := rpow_two_thirds_le hη (div_pos (by linarith) h1ν) hflat
  have hbr : 0 ≤ 3 * (1 - ν) / (1 + ν) * (1 + 2 * (η / δ) + 3 * (η / δ) ^ 2) +
      3 * ν / (1 + ν) - 3 * η ^ (2 / 3 : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left hpoly (div_nonneg (by linarith : (0 : ℝ) ≤ 3 * (1 - ν))
      h1ν.le)
    have h3 : 3 * (1 - ν) / (1 + ν) * 6 + 3 * ν / (1 + ν) - 3 * ((3 - ν) / (1 + ν)) =
        (9 - 12 * ν) / (1 + ν) := by field_simp [h1ν.ne']; ring
    have h4 : 0 ≤ (9 - 12 * ν) / (1 + ν) := div_nonneg (by linarith) h1ν.le
    linarith
  have hpref : (δ - η) / δ * η ^ (-4 / 3 : ℝ) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le)
      (Real.rpow_pos_of_pos hη _).le
  exact mul_nonpos_of_nonneg_of_nonpos hκ.le (mul_nonpos_of_nonpos_of_nonneg hpref hbr)

/-- Non-positivity $\widehat{b}(\delta, \eta)(\eta - \delta) \le 0$ for SVK on
$0 < \delta \le \eta \le \Delta_\flat(\nu)$. -/
theorem svkBHat_mul_sub_nonpos {κ ν δ η : ℝ} (hκ : 0 < κ) (hν1 : -1 < ν) (hν2 : ν ≤ 1 / 2)
    (hδ : 0 < δ) (hδη : δ ≤ η) (hflat : η ≤ svkDeltaFlat ν) :
    powerBHat svkExponents κ (svkAlpha ν) δ η * (η - δ) ≤ 0 :=
  mul_nonpos_of_nonpos_of_nonneg (svkBHat_nonpos hκ hν1 hν2 hδ hδη hflat) (by linarith)

private lemma svkPrad_factored (κ ν : ℝ) (hν : 1 + ν ≠ 0) {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) :
    let z := (η / δ) ^ (2 / 3 : ℝ)
    powerPrad svkExponents κ (svkAlpha ν) δ η =
      κ * (η ^ (1 / 3 : ℝ) * (η / δ) *
        (3 / 2 - δ ^ (-2 / 3 : ℝ) *
          (3 / 2 + 3 * (z - 1) * ((1 - ν) * (z ^ 2 + z) - 2 * ν) / (2 * (1 + ν) * z)))) := by
  intro z
  have hu : 0 < η / δ := div_pos hη hδ
  have hz : 0 < z := Real.rpow_pos_of_pos hu _
  rw [svkPrad_eq κ ν δ η, rpow_neg_three_div hδ hη, rpow_neg_one_div]
  have hη1 : η ^ (-1 / 3 : ℝ) = η ^ (1 / 3 : ℝ) * δ ^ (-2 / 3 : ℝ) * z⁻¹ := by
    have h1 : η ^ (-2 / 3 : ℝ) = δ ^ (-2 / 3 : ℝ) * z⁻¹ := by
      conv_lhs => rw [show η = δ * (η / δ) by field_simp [hδ.ne']]
      rw [Real.mul_rpow hδ.le hu.le, show (-2 / 3 : ℝ) = -(2 / 3 : ℝ) by norm_num,
        Real.rpow_neg hu.le]
    calc η ^ (-1 / 3 : ℝ) = η ^ (1 / 3 : ℝ) * η ^ (-2 / 3 : ℝ) := by
          rw [← Real.rpow_add hη]; norm_num
      _ = η ^ (1 / 3 : ℝ) * δ ^ (-2 / 3 : ℝ) * z⁻¹ := by rw [h1]; ring
  have hz3 : z ^ 3 = (η / δ) ^ 2 := by
    dsimp only [z]; rw [← Real.rpow_natCast, ← Real.rpow_mul hu.le]; norm_num
  rw [show (η / δ) ^ 3 = (η / δ) * z ^ 3 by rw [hz3]; ring, hη1]; field_simp [hν, hz.ne']; ring

/-- For SVK with $-1 < \nu \le 1/2$, $\widehat{p}_{\mathrm{rad}}(\delta, \eta) \le 0$ whenever
$0 < \delta \le 1$ and $\delta \le \eta$. -/
theorem svkPrad_nonpos_of_le_one {κ ν δ η : ℝ} (hκ : 0 < κ) (hν1 : -1 < ν) (hν2 : ν ≤ 1 / 2)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hδη : δ ≤ η) :
    powerPrad svkExponents κ (svkAlpha ν) δ η ≤ 0 := by
  have hη : 0 < η := hδ.trans_le hδη
  have h1ν : 0 < 1 + ν := by linarith
  rw [svkPrad_factored κ ν h1ν.ne' hδ hη]
  set z := (η / δ) ^ (2 / 3 : ℝ)
  have hz1 : 1 ≤ z := Real.one_le_rpow ((one_le_div hδ).mpr hδη) (by norm_num)
  have hz : 0 < z := one_pos.trans_le hz1
  have hδp : 1 ≤ δ ^ (-2 / 3 : ℝ) := by
    have := Real.rpow_le_rpow_of_nonpos hδ hδ1 (by norm_num : (-2 / 3 : ℝ) ≤ 0)
    rwa [Real.one_rpow] at this
  have hpoly : 0 ≤ (1 - ν) * (z ^ 2 + z) - 2 * ν := by
    rw [show (1 - ν) * (z ^ 2 + z) - 2 * ν =
      (1 - ν) * (z - 1) * (z + 2) + 2 * (1 - 2 * ν) by ring]
    exact add_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith))
      (by linarith)
  have hfrac : 0 ≤ 3 * (z - 1) * ((1 - ν) * (z ^ 2 + z) - 2 * ν) / (2 * (1 + ν) * z) :=
    div_nonneg (mul_nonneg (by linarith) hpoly) (by positivity)
  exact mul_nonpos_of_nonneg_of_nonpos hκ.le
    (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by nlinarith))

/-- For SVK with $-1 < \nu \le 1/2$, $\widehat{p}_{\mathrm{rad}}(1, \eta) \le 0$ for
$\eta \ge 1$. -/
theorem svkPrad_one_nonpos {κ ν η : ℝ} (hκ : 0 < κ) (hν1 : -1 < ν) (hν2 : ν ≤ 1 / 2)
    (hη : 1 ≤ η) : powerPrad svkExponents κ (svkAlpha ν) 1 η ≤ 0 :=
  svkPrad_nonpos_of_le_one hκ hν1 hν2 one_pos le_rfl hη

/-- For SVK with $-1 < \nu \le 1/2$, $\widehat{p}_{\mathrm{rad}}(1, \eta) < 0$ strictly for
$\eta > 1$. -/
theorem svkPrad_one_neg {κ ν η : ℝ} (hκ : 0 < κ) (hν1 : -1 < ν) (hν2 : ν ≤ 1 / 2)
    (hη : 1 < η) : powerPrad svkExponents κ (svkAlpha ν) 1 η < 0 := by
  have hηpos : 0 < η := one_pos.trans hη
  have h1ν : 0 < 1 + ν := by linarith
  rw [svkPrad_factored κ ν h1ν.ne' one_pos hηpos]; simp only [div_one, Real.one_rpow, one_mul]
  set z := η ^ (2 / 3 : ℝ)
  have hz1 : 1 < z := Real.one_lt_rpow hη (by norm_num)
  have hz : 0 < z := one_pos.trans hz1
  have hpoly : 0 < (1 - ν) * (z ^ 2 + z) - 2 * ν := by
    rw [show (1 - ν) * (z ^ 2 + z) - 2 * ν =
      (1 - ν) * (z - 1) * (z + 2) + 2 * (1 - 2 * ν) by ring]
    exact add_pos_of_pos_of_nonneg (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith))
      (by linarith)
  have hfrac : 0 < 3 * (z - 1) * ((1 - ν) * (z ^ 2 + z) - 2 * ν) / (2 * (1 + ν) * z) :=
    div_pos (mul_pos (by linarith) hpoly) (by positivity)
  exact mul_neg_of_pos_of_neg hκ (mul_neg_of_pos_of_neg (by positivity) (by linarith))

/-- SVK $\widehat{a}$ is Lipschitz on every compact box $[a, b]^2 \subset (0, \infty)^2$. -/
theorem exists_lipschitzOnWith_svkAHat (κ ν : ℝ) {a b : ℝ} (ha : 0 < a) :
    ∃ L : NNReal, LipschitzOnWith L (Function.uncurry (powerAHat svkExponents κ (svkAlpha ν)))
      (Set.Icc a b ×ˢ Set.Icc a b) :=
  exists_lipschitzOnWith_powerAHat svkExponents κ (svkAlpha ν) ha

/-- SVK $\widehat{b}$ is Lipschitz on every compact box $[a, b]^2 \subset (0, \infty)^2$. -/
theorem exists_lipschitzOnWith_svkBHat (κ ν : ℝ) {a b : ℝ} (ha : 0 < a) :
    ∃ L : NNReal, LipschitzOnWith L (Function.uncurry (powerBHat svkExponents κ (svkAlpha ν)))
      (Set.Icc a b ×ˢ Set.Icc a b) := by
  have hK : IsCompact (Set.Icc a b ×ˢ Set.Icc a b) := isCompact_Icc.prod isCompact_Icc
  let r : ℝ × ℝ → ℝ := fun q ↦ q.2 * q.1 ^ (-1 : ℝ)
  have hr := exists_lip_ratio (b := b) ha
  refine exists_lip_congr (g := fun q : ℝ × ℝ ↦
      κ * ((1 - r q) * q.2 ^ (-4 / 3 : ℝ) *
        (3 * (1 - ν) / (1 + ν) * (1 + 2 * r q + 3 * (r q * r q)) +
          3 * ν / (1 + ν) - 3 * q.2 ^ (2 / 3 : ℝ)))) ?_ ?_
  · rintro ⟨δ, η⟩ ⟨hδ, hη⟩
    have hδp : 0 < δ := ha.trans_le hδ.1
    change powerBHat svkExponents κ (svkAlpha ν) δ η = _
    rw [svkBHat_eq κ ν hδp (ha.trans_le hη.1)]; dsimp only [r]
    rw [Real.rpow_neg_one]; field_simp [hδp.ne']
  · exact exists_lip_const_mul κ <| exists_lip_mul hK
      (exists_lip_mul hK (exists_lip_sub (exists_lip_const 1 _) hr)
        (exists_lip_rpow_snd (-4 / 3) ha))
      (exists_lip_sub (exists_lip_add (exists_lip_const_mul _ (exists_lip_add
        (exists_lip_add (exists_lip_const 1 _) (exists_lip_const_mul 2 hr))
        (exists_lip_const_mul 3 (exists_lip_mul hK hr hr)))) (exists_lip_const _ _))
        (exists_lip_const_mul 3 (exists_lip_rpow_snd (2 / 3) ha)))

/-- SVK $\widehat{a}$ is continuous on $(0, \infty)^2$. -/
theorem continuousOn_svkAHat (κ ν : ℝ) :
    ContinuousOn (Function.uncurry (powerAHat svkExponents κ (svkAlpha ν)))
      {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2} :=
  continuousOn_powerAHat svkExponents κ (svkAlpha ν)

/-- SVK $\widehat{b}$ is continuous on all of $(0, \infty)^2$ (including the diagonal). -/
theorem continuousOn_svkBHat (κ ν : ℝ) :
    ContinuousOn (Function.uncurry (powerBHat svkExponents κ (svkAlpha ν)))
      {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2} :=
  continuousOn_posQuad_of_box fun _ _ ha ↦ exists_lipschitzOnWith_svkBHat κ ν ha

/-! ### 3. Quasi-Linear John ($\varepsilon = 0$) Bounds and Regularity -/

private lemma john_θ1' : johnExponents.θ ⟨1, by decide⟩ = -2 / 3 := rfl
private lemma john_β10' : johnExponents.β ⟨1, by decide⟩ ⟨0, by decide⟩ = -2 := rfl
private lemma johnAlpha_10 (ν ε : ℝ) :
    johnAlpha ν ε ⟨1, by decide⟩ ⟨0, by decide⟩ = 3 * (1 - ν) / (2 * (1 + ν)) := rfl

/-- Closed-form expression for quasi-linear John $\widehat{a}(\delta, \eta)$ on $(0, \infty)^2$. -/
theorem johnAHat_eq (κ ν : ℝ) {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) :
    powerAHat johnExponents κ (johnAlpha ν 0) δ η =
      κ * (3 * (1 - ν) / (1 + ν) * η ^ (-2 / 3 : ℝ) * (η / δ) ^ 2) := by
  rw [powerAHat_def, john_activeOuter, Finset.sum_singleton, john_activeInner_one,
    Finset.sum_singleton]
  simp only [john_θ1', john_β10', johnAlpha_10]
  rw [rpow_neg_two_div hδ hη]
  by_cases hν : 1 + ν = 0
  · have hν' : ν = -1 := by linarith
    subst hν'; simp only [add_neg_cancel, mul_zero, div_zero, zero_mul]
  · field_simp [hν]; ring

/-- Closed-form removable-singularity expression for quasi-linear John $\widehat{b}(\delta, \eta)$
on all of $(0, \infty)^2$ (including the diagonal $\delta = \eta$). -/
theorem johnBHat_eq (κ ν : ℝ) {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) :
    powerBHat johnExponents κ (johnAlpha ν 0) δ η =
      κ * (6 * (1 - ν) / (1 + ν) * η ^ (-2 / 3 : ℝ) * ((δ - η) / δ)) := by
  by_cases hne : δ = η
  · subst hne; simp [powerBHat_diag]
  · rw [powerBHat_def, ite_eq_right hne, john_activeOuter, Finset.sum_singleton,
      john_activeInner_one, Finset.sum_singleton]
    simp only [john_θ1', john_β10', johnAlpha_10]
    rw [bBracket_neg_two hδ hη hne]
    by_cases hν : 1 + ν = 0
    · have hν' : ν = -1 := by linarith
      subst hν'; simp only [add_neg_cancel, mul_zero, div_zero, zero_mul]
    · field_simp [hν]; ring

/-- Strict hyperbolicity $\widehat{a}(\delta, \eta) > 0$ for quasi-linear John on $(0, \infty)^2$
when $-1 < \nu \le 1/2$. -/
theorem johnAHat_pos {κ ν δ η : ℝ} (hκ : 0 < κ) (hν1 : -1 < ν) (hν2 : ν ≤ 1 / 2)
    (hδ : 0 < δ) (hη : 0 < η) : 0 < powerAHat johnExponents κ (johnAlpha ν 0) δ η := by
  rw [johnAHat_eq κ ν hδ hη]
  have h1 : 0 < 3 * (1 - ν) / (1 + ν) := div_pos (by linarith) (by linarith)
  have h2 : 0 < η ^ (-2 / 3 : ℝ) := Real.rpow_pos_of_pos hη _
  have h3 : 0 < (η / δ) ^ 2 := sq_pos_of_pos (div_pos hη hδ)
  positivity

/-- Uniform lower bound for quasi-linear John $\widehat{a}$ on $0 < \delta \le \eta \le \delta_c$:
$\widehat{a}(\delta_c, \delta_c) \le \widehat{a}(\delta, \eta)$. -/
theorem johnAHat_diag_le {κ ν δ η δc : ℝ} (hκ : 0 < κ) (hν1 : -1 < ν) (hν2 : ν ≤ 1 / 2)
    (hδ : 0 < δ) (hδη : δ ≤ η) (hηc : η ≤ δc) :
    powerAHat johnExponents κ (johnAlpha ν 0) δc δc ≤
      powerAHat johnExponents κ (johnAlpha ν 0) δ η := by
  have hδc : 0 < δc := (hδ.trans_le hδη).trans_le hηc
  rw [johnAHat_eq κ ν hδc hδc, johnAHat_eq κ ν hδ (hδ.trans_le hδη), div_self hδc.ne', one_pow,
    mul_one, mul_assoc (3 * (1 - ν) / (1 + ν))]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (rpow_neg_le_mul_div_sq hδ hδη hηc (by norm_num))
      (div_nonneg (by linarith) (by linarith))) hκ.le

/-- Non-positivity $\widehat{b}(\delta, \eta) \le 0$ for quasi-linear John on
$0 < \delta \le \eta$. -/
theorem johnBHat_nonpos {κ ν δ η : ℝ} (hκ : 0 < κ) (hν1 : -1 < ν) (hν2 : ν ≤ 1 / 2)
    (hδ : 0 < δ) (hδη : δ ≤ η) : powerBHat johnExponents κ (johnAlpha ν 0) δ η ≤ 0 := by
  have hη : 0 < η := hδ.trans_le hδη
  rw [johnBHat_eq κ ν hδ hη]
  have hc : 0 < 6 * (1 - ν) / (1 + ν) := div_pos (by linarith) (by linarith)
  exact mul_nonpos_of_nonneg_of_nonpos hκ.le (mul_nonpos_of_nonneg_of_nonpos
    (mul_nonneg hc.le (Real.rpow_pos_of_pos hη _).le)
    (div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le))

/-- Non-positivity $\widehat{b}(\delta, \eta)(\eta - \delta) \le 0$ for quasi-linear John on
$0 < \delta \le \eta$. -/
theorem johnBHat_mul_sub_nonpos {κ ν δ η : ℝ} (hκ : 0 < κ) (hν1 : -1 < ν) (hν2 : ν ≤ 1 / 2)
    (hδ : 0 < δ) (hδη : δ ≤ η) :
    powerBHat johnExponents κ (johnAlpha ν 0) δ η * (η - δ) ≤ 0 :=
  mul_nonpos_of_nonpos_of_nonneg (johnBHat_nonpos hκ hν1 hν2 hδ hδη) (by linarith)

private lemma johnPrad_one_factored (κ ν : ℝ) (hν : 1 + ν ≠ 0) {η : ℝ} (hη : 0 < η) :
    let t := η ^ (1 / 3 : ℝ)
    powerPrad johnExponents κ (johnAlpha ν 0) 1 η =
      κ * (-(3 / (1 + ν)) * (t - 1) *
        ((1 - ν) * t * (t - 1) * (t + 2) + (1 - 2 * ν) * (t + 1))) := by
  intro t
  rw [johnPrad_eq κ ν 1 η, rpow_neg_one_div, div_one]
  have ht2 : η ^ (2 / 3 : ℝ) = t ^ 2 := by rw [sq, ← Real.rpow_add hη]; norm_num
  have ht3 : t ^ 3 = η := by
    dsimp only [t]; rw [← Real.rpow_natCast, ← Real.rpow_mul hη.le]; norm_num
  have ht1 : η ^ (1 / 3 : ℝ) = t := rfl
  rw [ht2, ht1, ← ht3]; field_simp [hν]; ring

/-- For quasi-linear John with $-1 < \nu \le 1/2$, $\widehat{p}_{\mathrm{rad}}(1, \eta) \le 0$
for $\eta \ge 1$. -/
theorem johnPrad_one_nonpos {κ ν η : ℝ} (hκ : 0 < κ) (hν1 : -1 < ν) (hν2 : ν ≤ 1 / 2)
    (hη : 1 ≤ η) : powerPrad johnExponents κ (johnAlpha ν 0) 1 η ≤ 0 := by
  rw [johnPrad_one_factored κ ν (by linarith) (one_pos.trans_le hη)]
  set t := η ^ (1 / 3 : ℝ)
  have ht1 : 1 ≤ t := Real.one_le_rpow hη (by norm_num)
  have hpoly : 0 ≤ (1 - ν) * t * (t - 1) * (t + 2) + (1 - 2 * ν) * (t + 1) :=
    add_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith))
      (by linarith)) (mul_nonneg (by linarith) (by linarith))
  have hprod := mul_nonneg (mul_nonneg (div_nonneg (by norm_num : (0 : ℝ) ≤ 3)
    (by linarith : (0 : ℝ) ≤ 1 + ν)) (by linarith : 0 ≤ t - 1)) hpoly
  exact mul_nonpos_of_nonneg_of_nonpos hκ.le (by linarith)

/-- For quasi-linear John with $-1 < \nu \le 1/2$, $\widehat{p}_{\mathrm{rad}}(1, \eta) < 0$
strictly for $\eta > 1$. -/
theorem johnPrad_one_neg {κ ν η : ℝ} (hκ : 0 < κ) (hν1 : -1 < ν) (hν2 : ν ≤ 1 / 2)
    (hη : 1 < η) : powerPrad johnExponents κ (johnAlpha ν 0) 1 η < 0 := by
  rw [johnPrad_one_factored κ ν (by linarith) (one_pos.trans hη)]
  set t := η ^ (1 / 3 : ℝ)
  have ht1 : 1 < t := Real.one_lt_rpow hη (by norm_num)
  have hpoly : 0 < (1 - ν) * t * (t - 1) * (t + 2) + (1 - 2 * ν) * (t + 1) :=
    add_pos_of_pos_of_nonneg (mul_pos (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith))
      (by linarith)) (mul_nonneg (by linarith) (by linarith))
  have hprod := mul_pos (mul_pos (div_pos (by norm_num : (0 : ℝ) < 3)
    (by linarith : (0 : ℝ) < 1 + ν)) (by linarith : 0 < t - 1)) hpoly
  exact mul_neg_of_pos_of_neg hκ (by linarith)

/-- For quasi-linear John with $-1 < \nu \le 1/2$, $\widehat{p}_{\mathrm{rad}}(\delta, \eta) \le 0$
whenever $0 < \delta \le 1$ and $1 \le \eta$. -/
theorem johnPrad_nonpos_of_le_one_le {κ ν δ η : ℝ} (hκ : 0 < κ) (hν1 : -1 < ν) (hν2 : ν ≤ 1 / 2)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hη : 1 ≤ η) :
    powerPrad johnExponents κ (johnAlpha ν 0) δ η ≤ 0 := by
  have hηpos : 0 < η := one_pos.trans_le hη
  refine le_trans ?_ (johnPrad_one_nonpos hκ hν1 hν2 hη)
  rw [johnPrad_eq κ ν δ η, johnPrad_eq κ ν 1 η, rpow_neg_one_div, rpow_neg_one_div, div_one]
  refine mul_le_mul_of_nonneg_left ?_ hκ.le
  have hc : 0 < 3 * (1 - ν) / (1 + ν) * η ^ (1 / 3 : ℝ) :=
    mul_pos (div_pos (by linarith) (by linarith)) (Real.rpow_pos_of_pos hηpos _)
  have hdiv : η ≤ η / δ := (le_div_iff₀ hδ).mpr (by nlinarith)
  nlinarith

/-- Quasi-linear John $\widehat{a}$ is Lipschitz on every compact box
$[a, b]^2 \subset (0, \infty)^2$. -/
theorem exists_lipschitzOnWith_johnAHat (κ ν : ℝ) {a b : ℝ} (ha : 0 < a) :
    ∃ L : NNReal, LipschitzOnWith L
      (Function.uncurry (powerAHat johnExponents κ (johnAlpha ν 0)))
      (Set.Icc a b ×ˢ Set.Icc a b) :=
  exists_lipschitzOnWith_powerAHat johnExponents κ (johnAlpha ν 0) ha

/-- Quasi-linear John $\widehat{b}$ is Lipschitz on every compact box
$[a, b]^2 \subset (0, \infty)^2$. -/
theorem exists_lipschitzOnWith_johnBHat (κ ν : ℝ) {a b : ℝ} (ha : 0 < a) :
    ∃ L : NNReal, LipschitzOnWith L
      (Function.uncurry (powerBHat johnExponents κ (johnAlpha ν 0)))
      (Set.Icc a b ×ˢ Set.Icc a b) := by
  have hK : IsCompact (Set.Icc a b ×ˢ Set.Icc a b) := isCompact_Icc.prod isCompact_Icc
  refine exists_lip_congr (g := fun q : ℝ × ℝ ↦
      κ * (6 * (1 - ν) / (1 + ν) * q.2 ^ (-2 / 3 : ℝ) * (1 - q.2 * q.1 ^ (-1 : ℝ)))) ?_ ?_
  · rintro ⟨δ, η⟩ ⟨hδ, hη⟩
    have hδp : 0 < δ := ha.trans_le hδ.1
    change powerBHat johnExponents κ (johnAlpha ν 0) δ η = _
    rw [johnBHat_eq κ ν hδp (ha.trans_le hη.1), Real.rpow_neg_one]; field_simp [hδp.ne']
  · exact exists_lip_const_mul κ <| exists_lip_mul hK
      (exists_lip_const_mul _ (exists_lip_rpow_snd (-2 / 3) ha))
      (exists_lip_sub (exists_lip_const 1 _) (exists_lip_ratio ha))

/-- Quasi-linear John $\widehat{a}$ is continuous on $(0, \infty)^2$. -/
theorem continuousOn_johnAHat (κ ν : ℝ) :
    ContinuousOn (Function.uncurry (powerAHat johnExponents κ (johnAlpha ν 0)))
      {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2} :=
  continuousOn_powerAHat johnExponents κ (johnAlpha ν 0)

/-- Quasi-linear John $\widehat{b}$ is continuous on all of $(0, \infty)^2$. -/
theorem continuousOn_johnBHat (κ ν : ℝ) :
    ContinuousOn (Function.uncurry (powerBHat johnExponents κ (johnAlpha ν 0)))
      {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2} :=
  continuousOn_posQuad_of_box fun _ _ ha ↦ exists_lipschitzOnWith_johnBHat κ ν ha

/-! ### 4. Hadamard Bounds and Regularity -/

private lemma had_θ0' : hadExponents.θ ⟨0, by decide⟩ = -4 / 3 := rfl
private lemma had_θ2' : hadExponents.θ ⟨2, by decide⟩ = -2 / 3 := rfl
private lemma had_β00' : hadExponents.β ⟨0, by decide⟩ ⟨0, by decide⟩ = -2 := rfl
private lemma had_β20' : hadExponents.β ⟨2, by decide⟩ ⟨0, by decide⟩ = -2 := rfl
private lemma hadAlpha_00 (ν : ℝ) :
    hadAlpha ν ⟨0, by decide⟩ ⟨0, by decide⟩ = 3 / (2 * (1 + ν)) := rfl
private lemma hadAlpha_20 (ν : ℝ) :
    hadAlpha ν ⟨2, by decide⟩ ⟨0, by decide⟩ = -(3 * ν / (2 * (1 + ν))) := rfl

/-- For every $\nu > 0$, $\Delta_\sharp(\nu) < \Delta_\flat(\nu)$. -/
theorem hadDeltaSharp_lt_hadDeltaFlat {ν : ℝ} (hν : 0 < ν) :
    hadDeltaSharp ν < hadDeltaFlat ν := by
  rw [hadDeltaSharp_def, hadDeltaFlat_def]
  have hbase : 1 / (2 * ν) < 1 / ν := by rw [div_lt_div_iff₀ (by linarith) hν]; linarith
  exact Real.rpow_lt_rpow (by positivity) hbase (by norm_num)

/-- If $\nu > 0$ and $1 < \Delta_\sharp(\nu)$, then necessarily $\nu < 1 / 2$. -/
theorem hadDeltaSharp_gt_one_imp_lt_half {ν : ℝ} (hν : 0 < ν) (h : 1 < hadDeltaSharp ν) :
    ν < 1 / 2 := by
  by_contra hge; push Not at hge
  have hle : 1 / (2 * ν) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  have hr := Real.rpow_le_rpow (by positivity) hle (by norm_num : (0 : ℝ) ≤ 3 / 2)
  rw [Real.one_rpow, ← hadDeltaSharp_def] at hr; linarith

/-- Closed-form expression for Hadamard $\widehat{a}(\delta, \eta)$ on $(0, \infty)^2$. -/
theorem hadAHat_eq (κ ν : ℝ) {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) :
    powerAHat hadExponents κ (hadAlpha ν) δ η =
      κ * (3 / (1 + ν) * η ^ (-4 / 3 : ℝ) * (η / δ) ^ 2 * (1 - ν * η ^ (2 / 3 : ℝ))) := by
  rw [powerAHat_def, had_activeOuter, Finset.sum_pair (by decide),
    had_activeInner_zero, had_activeInner_two, Finset.sum_singleton, Finset.sum_singleton]
  simp only [had_θ0', had_θ2', had_β00', had_β20', hadAlpha_00, hadAlpha_20]
  rw [rpow_neg_two_div hδ hη,
    show η ^ (-2 / 3 : ℝ) = η ^ (-4 / 3 : ℝ) * η ^ (2 / 3 : ℝ) by rw [← Real.rpow_add hη]; norm_num]
  by_cases hν : 1 + ν = 0
  · have hν' : ν = -1 := by linarith
    subst hν'; simp only [add_neg_cancel, mul_zero, div_zero, zero_mul, add_zero, neg_zero]
  · field_simp [hν]; ring

/-- Closed-form removable-singularity expression for Hadamard $\widehat{b}(\delta, \eta)$ on all
of $(0, \infty)^2$ (including the diagonal $\delta = \eta$). -/
theorem hadBHat_eq (κ ν : ℝ) {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) :
    powerBHat hadExponents κ (hadAlpha ν) δ η =
      κ * (3 / (1 + ν) * η ^ (-4 / 3 : ℝ) * ((δ - η) / δ) * (1 - 2 * ν * η ^ (2 / 3 : ℝ))) := by
  by_cases hne : δ = η
  · subst hne; simp [powerBHat_diag]
  · rw [powerBHat_def, ite_eq_right hne, had_activeOuter, Finset.sum_pair (by decide),
      had_activeInner_zero, had_activeInner_two, Finset.sum_singleton, Finset.sum_singleton]
    simp only [had_θ0', had_θ2', had_β00', had_β20', hadAlpha_00, hadAlpha_20]
    rw [bBracket_neg_two hδ hη hne,
      show η ^ (-2 / 3 : ℝ) = η ^ (-4 / 3 : ℝ) * η ^ (2 / 3 : ℝ) by
        rw [← Real.rpow_add hη]; norm_num]
    by_cases hν : 1 + ν = 0
    · have hν' : ν = -1 := by linarith
      subst hν'; simp only [add_neg_cancel, mul_zero, div_zero, zero_mul, add_zero, neg_zero]
    · field_simp [hν]; ring

private lemma had_nu_rpow_lt {ν η : ℝ} (hν : 0 < ν) (hη : 0 < η) (h : η < hadDeltaFlat ν) :
    ν * η ^ (2 / 3 : ℝ) < 1 := by
  rw [hadDeltaFlat_def] at h
  have h' := rpow_two_thirds_lt hη (one_div_pos.mpr hν) h
  calc ν * η ^ (2 / 3 : ℝ) < ν * (1 / ν) := mul_lt_mul_of_pos_left h' hν
    _ = 1 := mul_one_div_cancel hν.ne'

private lemma had_two_nu_rpow_le {ν η : ℝ} (hν : 0 < ν) (hη : 0 < η) (h : η ≤ hadDeltaSharp ν) :
    2 * ν * η ^ (2 / 3 : ℝ) ≤ 1 := by
  rw [hadDeltaSharp_def] at h
  have h' := rpow_two_thirds_le hη (div_pos one_pos (by linarith : (0 : ℝ) < 2 * ν)) h
  calc 2 * ν * η ^ (2 / 3 : ℝ) ≤ 2 * ν * (1 / (2 * ν)) :=
        mul_le_mul_of_nonneg_left h' (by linarith)
    _ = 1 := mul_one_div_cancel (by linarith)

/-- Hadamard center hyperbolicity $\widehat{a}(\delta_c, \delta_c) > 0$ for
$0 < \delta_c < \Delta_\flat(\nu)$. -/
theorem hadAHat_diag_pos {κ ν δc : ℝ} (hκ : 0 < κ) (hν : 0 < ν) (hδ : 0 < δc)
    (hflat : δc < hadDeltaFlat ν) : 0 < powerAHat hadExponents κ (hadAlpha ν) δc δc := by
  rw [hadAHat_diag κ ν (by linarith) hδ]
  have hlt := had_nu_rpow_lt hν hδ hflat
  exact mul_pos hκ (div_pos (by linarith) (mul_pos (by linarith) (Real.rpow_pos_of_pos hδ _)))

/-- Strict hyperbolicity $\widehat{a}(\delta, \eta) > 0$ for Hadamard whenever $\delta > 0$ and
$0 < \eta < \Delta_\flat(\nu)$. -/
theorem hadAHat_pos {κ ν δ η : ℝ} (hκ : 0 < κ) (hν : 0 < ν) (hδ : 0 < δ) (hη : 0 < η)
    (hflat : η < hadDeltaFlat ν) : 0 < powerAHat hadExponents κ (hadAlpha ν) δ η := by
  rw [hadAHat_eq κ ν hδ hη]
  have h1 : 0 < 3 / (1 + ν) := div_pos (by norm_num) (by linarith)
  have h2 : 0 < η ^ (-4 / 3 : ℝ) := Real.rpow_pos_of_pos hη _
  have h3 : 0 < (η / δ) ^ 2 := sq_pos_of_pos (div_pos hη hδ)
  have h4 : 0 < 1 - ν * η ^ (2 / 3 : ℝ) := by linarith [had_nu_rpow_lt hν hη hflat]
  positivity

/-- Uniform lower bound for Hadamard $\widehat{a}$ on
$0 < \delta \le \eta \le \delta_c \le \Delta_\flat(\nu)$:
$\widehat{a}(\delta_c, \delta_c) \le \widehat{a}(\delta, \eta)$. -/
theorem hadAHat_diag_le {κ ν δ η δc : ℝ} (hκ : 0 < κ) (hν : 0 < ν) (hδ : 0 < δ)
    (hδη : δ ≤ η) (hηc : η ≤ δc) (hflat : δc ≤ hadDeltaFlat ν) :
    powerAHat hadExponents κ (hadAlpha ν) δc δc ≤
      powerAHat hadExponents κ (hadAlpha ν) δ η := by
  have hη : 0 < η := hδ.trans_le hδη
  have hδc : 0 < δc := hη.trans_le hηc
  rw [hadAHat_eq κ ν hδc hδc, hadAHat_eq κ ν hδ hη, div_self hδc.ne', one_pow, mul_one]
  refine mul_le_mul_of_nonneg_left ?_ hκ.le
  have hc : 0 < 3 / (1 + ν) := div_pos (by norm_num) (by linarith)
  have hη_pow : η ^ (2 / 3 : ℝ) ≤ δc ^ (2 / 3 : ℝ) := Real.rpow_le_rpow hη.le hηc (by norm_num)
  have hbr_nn : 0 ≤ 1 - ν * δc ^ (2 / 3 : ℝ) := by
    rw [hadDeltaFlat_def] at hflat
    have h' := rpow_two_thirds_le hδc (one_div_pos.mpr hν) hflat
    have : ν * δc ^ (2 / 3 : ℝ) ≤ 1 := by
      calc ν * δc ^ (2 / 3 : ℝ) ≤ ν * (1 / ν) := mul_le_mul_of_nonneg_left h' hν.le
        _ = 1 := mul_one_div_cancel hν.ne'
    linarith
  have hbr_le : 1 - ν * δc ^ (2 / 3 : ℝ) ≤ 1 - ν * η ^ (2 / 3 : ℝ) := by nlinarith
  have hpref : 3 / (1 + ν) * δc ^ (-4 / 3 : ℝ) ≤
      3 / (1 + ν) * η ^ (-4 / 3 : ℝ) * (η / δ) ^ 2 := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (rpow_neg_le_mul_div_sq hδ hδη hηc (by norm_num)) hc.le
  exact mul_le_mul hpref hbr_le hbr_nn (by positivity)

/-- Non-positivity $\widehat{b}(\delta, \eta) \le 0$ for Hadamard on
$0 < \delta \le \eta \le \Delta_\sharp(\nu)$, giving the origin of the Theorem 3 threshold
$\Delta_\sharp = (1 / (2\nu))^{3/2}$. -/
theorem hadBHat_nonpos {κ ν δ η : ℝ} (hκ : 0 < κ) (hν : 0 < ν) (hδ : 0 < δ)
    (hδη : δ ≤ η) (hsharp : η ≤ hadDeltaSharp ν) :
    powerBHat hadExponents κ (hadAlpha ν) δ η ≤ 0 := by
  have hη : 0 < η := hδ.trans_le hδη
  rw [hadBHat_eq κ ν hδ hη]
  have hc : 0 < 3 / (1 + ν) := div_pos (by norm_num) (by linarith)
  have hbr : 0 ≤ 1 - 2 * ν * η ^ (2 / 3 : ℝ) := by linarith [had_two_nu_rpow_le hν hη hsharp]
  have hpref : 3 / (1 + ν) * η ^ (-4 / 3 : ℝ) * ((δ - η) / δ) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hc.le (Real.rpow_pos_of_pos hη _).le)
      (div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le)
  exact mul_nonpos_of_nonneg_of_nonpos hκ.le (mul_nonpos_of_nonpos_of_nonneg hpref hbr)

/-- Non-positivity $\widehat{b}(\delta, \eta)(\eta - \delta) \le 0$ for Hadamard on
$0 < \delta \le \eta \le \Delta_\sharp(\nu)$. -/
theorem hadBHat_mul_sub_nonpos {κ ν δ η : ℝ} (hκ : 0 < κ) (hν : 0 < ν) (hδ : 0 < δ)
    (hδη : δ ≤ η) (hsharp : η ≤ hadDeltaSharp ν) :
    powerBHat hadExponents κ (hadAlpha ν) δ η * (η - δ) ≤ 0 :=
  mul_nonpos_of_nonpos_of_nonneg (hadBHat_nonpos hκ hν hδ hδη hsharp) (by linarith)

private lemma hadPrad_simplified (κ ν : ℝ) (hν : 1 + ν ≠ 0) {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) :
    powerPrad hadExponents κ (hadAlpha ν) δ η =
      κ * (3 / (1 + ν) * ((1 - ν) - (η ^ (2 / 3 : ℝ) / δ) * (1 - ν * η ^ (2 / 3 : ℝ)))) := by
  rw [hadPrad_eq κ ν δ η, rpow_neg_one_div]
  have h1 : η ^ (-1 / 3 : ℝ) * (η / δ) = η ^ (2 / 3 : ℝ) / δ := by
    rw [← mul_div_assoc]; congr 1
    conv_lhs => arg 2; rw [← Real.rpow_one η]
    rw [← Real.rpow_add hη]; norm_num
  have h2 : η ^ (1 / 3 : ℝ) * (η / δ) = η ^ (2 / 3 : ℝ) * η ^ (2 / 3 : ℝ) / δ := by
    rw [← mul_div_assoc]; congr 1
    conv_lhs => arg 2; rw [← Real.rpow_one η]
    rw [← Real.rpow_add hη, ← Real.rpow_add hη]; norm_num
  rw [mul_assoc (-(3 / (1 + ν))), h1, mul_assoc (3 * ν / (1 + ν)), h2]
  field_simp [hν, hδ.ne']; ring

/-- For Hadamard with $0 < \nu \le 1/2$, $\widehat{p}_{\mathrm{rad}}(1, \eta) \le 0$ for
$1 \le \eta \le \Delta_\sharp(\nu)$. -/
theorem hadPrad_one_nonpos {κ ν η : ℝ} (hκ : 0 < κ) (hν1 : 0 < ν) (hν2 : ν ≤ 1 / 2)
    (hη : 1 ≤ η) (hsharp : η ≤ hadDeltaSharp ν) :
    powerPrad hadExponents κ (hadAlpha ν) 1 η ≤ 0 := by
  have hηpos : 0 < η := one_pos.trans_le hη
  rw [hadPrad_simplified κ ν (by linarith) one_pos hηpos, div_one]
  set s := η ^ (2 / 3 : ℝ)
  have hs1 : 1 ≤ s := Real.one_le_rpow hη (by norm_num)
  have h2νs : 2 * ν * s ≤ 1 := had_two_nu_rpow_le hν1 hηpos hsharp
  rw [show 1 - ν - s * (1 - ν * s) = (s - 1) * (ν * s + ν - 1) by ring]
  exact mul_nonpos_of_nonneg_of_nonpos hκ.le (mul_nonpos_of_nonneg_of_nonpos
    (div_nonneg (by norm_num) (by linarith))
    (mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)))

/-- For Hadamard with $0 < \nu \le 1/2$, $\widehat{p}_{\mathrm{rad}}(1, \eta) < 0$ strictly for
$1 < \eta < \Delta_\sharp(\nu)$. -/
theorem hadPrad_one_neg {κ ν η : ℝ} (hκ : 0 < κ) (hν1 : 0 < ν) (hν2 : ν ≤ 1 / 2)
    (hη : 1 < η) (hsharp : η < hadDeltaSharp ν) :
    powerPrad hadExponents κ (hadAlpha ν) 1 η < 0 := by
  have hηpos : 0 < η := one_pos.trans hη
  rw [hadPrad_simplified κ ν (by linarith) one_pos hηpos, div_one]
  set s := η ^ (2 / 3 : ℝ)
  have hs1 : 1 < s := Real.one_lt_rpow hη (by norm_num)
  have h2νs : 2 * ν * s < 1 := by
    rw [hadDeltaSharp_def] at hsharp
    have h' := rpow_two_thirds_lt hηpos (div_pos one_pos (by linarith : (0 : ℝ) < 2 * ν)) hsharp
    calc 2 * ν * s < 2 * ν * (1 / (2 * ν)) := mul_lt_mul_of_pos_left h' (by linarith)
      _ = 1 := mul_one_div_cancel (by linarith)
  rw [show 1 - ν - s * (1 - ν * s) = (s - 1) * (ν * s + ν - 1) by ring]
  exact mul_neg_of_pos_of_neg hκ (mul_neg_of_pos_of_neg (div_pos (by norm_num) (by linarith))
    (mul_neg_of_pos_of_neg (by linarith) (by linarith)))

/-- For Hadamard with $0 < \nu \le 1/2$, $\widehat{p}_{\mathrm{rad}}(\delta, \eta) \le 0$
whenever $0 < \delta \le 1$ and $\delta \le \eta \le \Delta_\sharp(\nu)$. -/
theorem hadPrad_nonpos_of_le_one {κ ν δ η : ℝ} (hκ : 0 < κ) (hν1 : 0 < ν) (hν2 : ν ≤ 1 / 2)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hδη : δ ≤ η) (hsharp : η ≤ hadDeltaSharp ν) :
    powerPrad hadExponents κ (hadAlpha ν) δ η ≤ 0 := by
  have hηpos : 0 < η := hδ.trans_le hδη
  rcases le_total 1 η with hη1 | hη1
  · refine le_trans ?_ (hadPrad_one_nonpos hκ hν1 hν2 hη1 hsharp)
    rw [hadPrad_simplified κ ν (by linarith) hδ hηpos,
      hadPrad_simplified κ ν (by linarith) one_pos hηpos, div_one]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_
      (div_nonneg (by norm_num) (by linarith))) hκ.le
    have hbr : 0 ≤ 1 - ν * η ^ (2 / 3 : ℝ) := by
      linarith [had_two_nu_rpow_le hν1 hηpos hsharp]
    have hdiv : η ^ (2 / 3 : ℝ) ≤ η ^ (2 / 3 : ℝ) / δ :=
      (le_div_iff₀ hδ).mpr (by nlinarith [Real.rpow_pos_of_pos hηpos (2 / 3 : ℝ)])
    nlinarith
  · rw [hadPrad_simplified κ ν (by linarith) hδ hηpos]
    have hdiv : 1 ≤ η ^ (2 / 3 : ℝ) / δ := by
      rw [one_le_div hδ]
      exact hδη.trans (calc η = η ^ (1 : ℝ) := (Real.rpow_one η).symm
        _ ≤ η ^ (2 / 3 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hηpos hη1 (by norm_num))
    have hs1 : η ^ (2 / 3 : ℝ) ≤ 1 := by
      have := Real.rpow_le_rpow hηpos.le hη1 (by norm_num : (0 : ℝ) ≤ 2 / 3)
      rwa [Real.one_rpow] at this
    have hbr : 1 - ν ≤ 1 - ν * η ^ (2 / 3 : ℝ) := by nlinarith
    have hneg : 1 - ν - η ^ (2 / 3 : ℝ) / δ * (1 - ν * η ^ (2 / 3 : ℝ)) ≤ 0 := by nlinarith
    exact mul_nonpos_of_nonneg_of_nonpos hκ.le
      (mul_nonpos_of_nonneg_of_nonpos (div_nonneg (by norm_num) (by linarith)) hneg)

/-- Hadamard $\widehat{a}$ is Lipschitz on every compact box $[a, b]^2 \subset (0, \infty)^2$. -/
theorem exists_lipschitzOnWith_hadAHat (κ ν : ℝ) {a b : ℝ} (ha : 0 < a) :
    ∃ L : NNReal, LipschitzOnWith L (Function.uncurry (powerAHat hadExponents κ (hadAlpha ν)))
      (Set.Icc a b ×ˢ Set.Icc a b) :=
  exists_lipschitzOnWith_powerAHat hadExponents κ (hadAlpha ν) ha

/-- Hadamard $\widehat{b}$ is Lipschitz on every compact box $[a, b]^2 \subset (0, \infty)^2$. -/
theorem exists_lipschitzOnWith_hadBHat (κ ν : ℝ) {a b : ℝ} (ha : 0 < a) :
    ∃ L : NNReal, LipschitzOnWith L (Function.uncurry (powerBHat hadExponents κ (hadAlpha ν)))
      (Set.Icc a b ×ˢ Set.Icc a b) := by
  have hK : IsCompact (Set.Icc a b ×ˢ Set.Icc a b) := isCompact_Icc.prod isCompact_Icc
  refine exists_lip_congr (g := fun q : ℝ × ℝ ↦
      κ * (3 / (1 + ν) * q.2 ^ (-4 / 3 : ℝ) * (1 - q.2 * q.1 ^ (-1 : ℝ)) *
        (1 - 2 * ν * q.2 ^ (2 / 3 : ℝ)))) ?_ ?_
  · rintro ⟨δ, η⟩ ⟨hδ, hη⟩
    have hδp : 0 < δ := ha.trans_le hδ.1
    change powerBHat hadExponents κ (hadAlpha ν) δ η = _
    rw [hadBHat_eq κ ν hδp (ha.trans_le hη.1), Real.rpow_neg_one]; field_simp [hδp.ne']
  · exact exists_lip_const_mul κ <| exists_lip_mul hK
      (exists_lip_mul hK (exists_lip_const_mul _ (exists_lip_rpow_snd (-4 / 3) ha))
        (exists_lip_sub (exists_lip_const 1 _) (exists_lip_ratio ha)))
      (exists_lip_sub (exists_lip_const 1 _)
        (exists_lip_const_mul (2 * ν) (exists_lip_rpow_snd (2 / 3) ha)))

/-- Hadamard $\widehat{a}$ is continuous on $(0, \infty)^2$. -/
theorem continuousOn_hadAHat (κ ν : ℝ) :
    ContinuousOn (Function.uncurry (powerAHat hadExponents κ (hadAlpha ν)))
      {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2} :=
  continuousOn_powerAHat hadExponents κ (hadAlpha ν)

/-- Hadamard $\widehat{b}$ is continuous on all of $(0, \infty)^2$. -/
theorem continuousOn_hadBHat (κ ν : ℝ) :
    ContinuousOn (Function.uncurry (powerBHat hadExponents κ (hadAlpha ν)))
      {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2} :=
  continuousOn_posQuad_of_box fun _ _ ha ↦ exists_lipschitzOnWith_hadBHat κ ν ha

end Papers.arxiv_2104_11131
