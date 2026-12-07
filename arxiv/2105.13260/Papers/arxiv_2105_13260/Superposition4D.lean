module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcus Khuri, Gilbert Weinstein, Sumio
   Yamada, "Balancing Static Vacuum Black Holes with Signed Masses in 4 and 5 Dimensions",
   arXiv:2105.13260 (v2), https://arxiv.org/abs/2105.13260, DOI:
   https://doi.org/10.1103/PhysRevD.104.044063. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2105_13260.ConicalPropagation4D

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# General 4D Signed-Mass Superposition and Unconditional Interior Rod Defects

Construction of asymptotically flat, axisymmetric 4D Weyl–Papapetrou static vacuum spacetimes for
arbitrary finite ordered collections of positive-mass horizons and negative-mass singularities,
unconditional evaluation of logarithmic angle defects on all axis rods, and verification that
consecutive rod defects obey the horizon and NMS propagation formulas with zero extra hypotheses.

## Main declarations

- **Multi-rod configuration & potentials**: `SignedMassRod4D`, `HasAxisOrder4D`, `wp4RodWeight`,
  `wp4RodPole`, `wp4SuperpositionUBar`, `wp4SuperpositionU`, `wp4SuperpositionAlpha`,
  `isWp4VacuumOn_wp4Superposition`, `wp4RicciTensor_wp4Superposition_eq_zero`,
  `hasWp4LogAngleDefectAt_wp4Superposition_north`,
  `hasWp4LogAngleDefectAt_wp4Superposition_south`.
- **Unconditional interior rod defects & propagation**: `hasWp4LogAngleDefectAt_wp4RayCombo`,
  `wp4RodPairLog`, `wp4SuperpositionDefectAt`, `hasWp4LogAngleDefectAt_wp4Superposition`,
  `wp4SuperpositionUHatN`, `wp4SuperpositionUHatS`, `wp4SuperpositionUTildeN`,
  `wp4SuperpositionUTildeS`, `wp4Superposition_conical_propagation_horizon`,
  `wp4Superposition_conical_propagation_nms`.

## Source correspondence

`Khuri_Weinstein_Yamada_NegativeMass.tex` (`arXiv:2105.13260v2`):
- Section 1 (``), Section 4 (``), lines 503–505: multi-rod existence
  and semi-infinite axis regularity (`isWp4VacuumOn_wp4Superposition`,
  `hasWp4LogAngleDefectAt_wp4Superposition_north`, `hasWp4LogAngleDefectAt_wp4Superposition_south`).
- Section 3 (``), ``, ``:
  `wp4Superposition_conical_propagation_horizon`, `wp4Superposition_conical_propagation_nms`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators ContDiff Topology
open Filter MeasureTheory Set TauCeti.PDE

namespace Papers.arxiv_2105_13260

/-! ### 1. Signed-Mass Rod Superpositions and Vacuum Regularity -/

section SuperpositionConstruction

/-- A single 4D signed-mass rod interval $[s, n]$ along the $z$-axis with nonzero Komar mass
parameter $m \neq 0$ and Euclidean rod length $n - s = 2 |m|$. -/
structure SignedMassRod4D where
  /-- Southern pole $z$-coordinate of the rod. -/
  south : ℝ
  /-- Northern pole $z$-coordinate of the rod. -/
  north : ℝ
  /-- Signed mass parameter ($m > 0$ for a horizon rod, $m < 0$ for an NMS rod). -/
  mass : ℝ
  /-- Nonvanishing of the mass parameter. -/
  mass_ne_zero : mass ≠ 0
  /-- Euclidean rod length relation $n - s = 2 |m|$. -/
  length_eq : north - south = 2 * |mass|

theorem SignedMassRod4D.south_lt_north (r : SignedMassRod4D) : r.south < r.north := by
  linarith [r.length_eq, abs_pos.mpr r.mass_ne_zero]

/-- Strict north-to-south axis ordering $s_{n-1} < n_{n-1} < \dots < s_0 < n_0$ for a finite
family of 4D signed-mass rods indexed by `Fin n`. -/
def HasAxisOrder4D {n : ℕ} (rods : Fin n → SignedMassRod4D) : Prop :=
  ∀ i j : Fin n, i < j → (rods j).north < (rods i).south

theorem hasAxisOrder4D_def {n : ℕ} (rods : Fin n → SignedMassRod4D) :
    HasAxisOrder4D rods ↔ ∀ i j : Fin n, i < j → (rods j).north < (rods i).south := by rfl

/-- Ray weight associated to pole index `(k, 0)` (south pole, weight $\mathrm{sign}(m_k)$) or
`(k, 1)` (north pole, weight $-\mathrm{sign}(m_k)$) of a 4D signed-mass rod family. -/
noncomputable def wp4RodWeight {n : ℕ} (rods : Fin n → SignedMassRod4D) : Fin n × Fin 2 → ℝ
  | (k, j) => if j = 0 then realSign (rods k).mass else -realSign (rods k).mass

theorem wp4RodWeight_def {n : ℕ} (rods : Fin n → SignedMassRod4D) (idx : Fin n × Fin 2) :
    wp4RodWeight rods idx =
      if idx.2 = 0 then realSign (rods idx.1).mass else -realSign (rods idx.1).mass := by rfl

/-- Pole $z$-coordinate associated to index `(k, 0)` (south pole) or `(k, 1)` (north pole). -/
def wp4RodPole {n : ℕ} (rods : Fin n → SignedMassRod4D) : Fin n × Fin 2 → ℝ
  | (k, j) => if j = 0 then (rods k).south else (rods k).north

theorem wp4RodPole_def {n : ℕ} (rods : Fin n → SignedMassRod4D) (idx : Fin n × Fin 2) :
    wp4RodPole rods idx = if idx.2 = 0 then (rods idx.1).south else (rods idx.1).north := by rfl

theorem sum_wp4RodWeight_eq_zero {n : ℕ} (rods : Fin n → SignedMassRod4D) :
    ∑ idx : Fin n × Fin 2, wp4RodWeight rods idx = 0 := by
  rw [Fintype.sum_prod_type]; simp [Fin.sum_univ_two, wp4RodWeight_def]

/-- Renormalized harmonic potential $\bar{u} = -\sum_k \mathrm{sign}(m_k) G_{\{s_k < z < n_k\}}$
of a finite 4D signed-mass rod superposition. -/
noncomputable def wp4SuperpositionUBar {n : ℕ} (rods : Fin n → SignedMassRod4D) (p : ℝ × ℝ) : ℝ :=
  lowerRayCombo Finset.univ (wp4RodWeight rods) (wp4RodPole rods) p

theorem wp4SuperpositionUBar_def {n : ℕ} (rods : Fin n → SignedMassRod4D) (p : ℝ × ℝ) :
    wp4SuperpositionUBar rods p =
      lowerRayCombo Finset.univ (wp4RodWeight rods) (wp4RodPole rods) p := by rfl

/-- Explicit interval-Green's-function expansion
$\bar{u}(\rho, z) = -\sum_{k=0}^{n-1} \mathrm{sign}(m_k) G_{\{s_k < z < n_k\}}(\rho, z)$. -/
theorem wp4SuperpositionUBar_eq_neg_sum_intervalGreen {n : ℕ} (rods : Fin n → SignedMassRod4D)
    (p : ℝ × ℝ) :
    wp4SuperpositionUBar rods p =
      -∑ k : Fin n, realSign (rods k).mass * intervalGreen (rods k).south (rods k).north p := by
  rw [wp4SuperpositionUBar_def, lowerRayCombo_def, Fintype.sum_prod_type, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Fin.sum_univ_two, wp4RodWeight_def, wp4RodWeight_def, wp4RodPole_def, wp4RodPole_def,
    intervalGreen_def]
  simp only [Fin.isValue, ↓reduceIte, one_ne_zero]; ring

/-- Weyl–Papapetrou metric potential $u = 2 \log \rho + \bar{u}$ of a finite 4D signed-mass rod
superposition. -/
noncomputable def wp4SuperpositionU {n : ℕ} (rods : Fin n → SignedMassRod4D) (p : ℝ × ℝ) : ℝ :=
  wp4RayComboU Finset.univ (wp4RodWeight rods) (wp4RodPole rods) p

theorem wp4SuperpositionU_def {n : ℕ} (rods : Fin n → SignedMassRod4D) (p : ℝ × ℝ) :
    wp4SuperpositionU rods p =
      wp4RayComboU Finset.univ (wp4RodWeight rods) (wp4RodPole rods) p := by rfl

theorem wp4SuperpositionU_eq_zAxisGreen_add_uBar {n : ℕ} (rods : Fin n → SignedMassRod4D)
    (p : ℝ × ℝ) : wp4SuperpositionU rods p = zAxisGreen p + wp4SuperpositionUBar rods p := by
  rw [wp4SuperpositionU_def, wp4RayComboU_def, wp4SuperpositionUBar_def]

/-- Exact Weyl–Papapetrou conformal factor $\alpha$ solving the 4D quadrature equations for a
finite signed-mass rod superposition. -/
noncomputable def wp4SuperpositionAlpha {n : ℕ} (rods : Fin n → SignedMassRod4D)
    (p : ℝ × ℝ) : ℝ :=
  wp4RayComboAlpha Finset.univ (wp4RodWeight rods) (wp4RodPole rods) p

theorem wp4SuperpositionAlpha_def {n : ℕ} (rods : Fin n → SignedMassRod4D) (p : ℝ × ℝ) :
    wp4SuperpositionAlpha rods p =
      wp4RayComboAlpha Finset.univ (wp4RodWeight rods) (wp4RodPole rods) p := by rfl

/-- Every finite 4D signed-mass Schwarzschild superposition satisfies the static axisymmetric vacuum
Einstein system `IsWp4VacuumOn meridionalHalfPlane`. -/
theorem isWp4VacuumOn_wp4Superposition {n : ℕ} (rods : Fin n → SignedMassRod4D) :
    IsWp4VacuumOn meridionalHalfPlane (wp4SuperpositionU rods) (wp4SuperpositionAlpha rods) :=
  isWp4VacuumOn_of_uBar isOpen_meridionalHalfPlane Subset.rfl
    (uBar := wp4SuperpositionUBar rods) (contDiffOn_wp4RayComboU _ _ _)
    (contDiffOn_lowerRayCombo _ _ _) (contDiffOn_wp4RayComboAlpha _ _ _)
    (isAxisymmetricHarmonicOn_wp4RayComboU _ _ _)
    (fun p _ ↦ by
      rw [wp4SuperpositionU_eq_zAxisGreen_add_uBar, zAxisGreen_def, wp4SuperpositionUBar_def])
    (fun _ hp ↦ partialRho_wp4RayComboAlpha_sub_half _ _ _ (sum_wp4RodWeight_eq_zero rods) hp)
    (fun _ hp ↦ partialZ_wp4RayComboAlpha_sub_half _ _ _ (sum_wp4RodWeight_eq_zero rods) hp)

/-- Vanishing of the full 4D coordinate Ricci tensor `wp4RicciTensor` on `wp4Domain` for any
finite 4D signed-mass rod superposition. -/
theorem wp4RicciTensor_wp4Superposition_eq_zero {n : ℕ} (rods : Fin n → SignedMassRod4D)
    {x : Fin 4 → ℝ} (hx : x ∈ wp4Domain) (j k : Fin 4) :
    wp4RicciTensor (wp4SuperpositionU rods) (wp4SuperpositionAlpha rods) x j k = 0 :=
  (wp4RicciTensor_eq_zero_iff_isWp4VacuumOn isOpen_meridionalHalfPlane Subset.rfl
    (contDiffOn_wp4RayComboU _ _ _) (contDiffOn_wp4RayComboAlpha _ _ _)).mpr
    (isWp4VacuumOn_wp4Superposition rods) x (pair_mem_meridionalHalfPlane_iff.mpr hx) j k

/-- Automatic vanishing of the logarithmic angle defect ($b = 0$) on the semi-infinite north axis
rod above all poles of a 4D signed-mass superposition. -/
theorem hasWp4LogAngleDefectAt_wp4Superposition_north {n : ℕ} (rods : Fin n → SignedMassRod4D)
    {z : ℝ} (hz : ∀ k : Fin n, (rods k).north < z) :
    HasWp4LogAngleDefectAt (wp4SuperpositionU rods) (wp4SuperpositionAlpha rods) z 0 := by
  rw [hasWp4LogAngleDefectAt_iff]
  have ht := tendsto_wp4RayCombo_defect_north Finset.univ (wp4RodWeight rods) (wp4RodPole rods)
    (sum_wp4RodWeight_eq_zero rods) fun ⟨k, j⟩ _ ↦ by
      rw [wp4RodPole_def]; split_ifs
      · exact (rods k).south_lt_north.trans (hz k)
      · exact hz k
  exact ht.congr fun ρ ↦ by
    rw [wp4AngleDefectExpr_apply, wp4SuperpositionU_def, wp4SuperpositionAlpha_def]

/-- Automatic vanishing of the logarithmic angle defect ($b = 0$) on the semi-infinite south axis
rod below all poles of a 4D signed-mass superposition. -/
theorem hasWp4LogAngleDefectAt_wp4Superposition_south {n : ℕ} (rods : Fin n → SignedMassRod4D)
    {z : ℝ} (hz : ∀ k : Fin n, z < (rods k).south) :
    HasWp4LogAngleDefectAt (wp4SuperpositionU rods) (wp4SuperpositionAlpha rods) z 0 := by
  rw [hasWp4LogAngleDefectAt_iff]
  have ht := tendsto_wp4RayCombo_defect_south Finset.univ (wp4RodWeight rods) (wp4RodPole rods)
    (sum_wp4RodWeight_eq_zero rods) fun ⟨k, j⟩ _ ↦ by
      rw [wp4RodPole_def]; split_ifs
      · exact hz k
      · exact (hz k).trans (rods k).south_lt_north
  exact ht.congr fun ρ ↦ by
    rw [wp4AngleDefectExpr_apply, wp4SuperpositionU_def, wp4SuperpositionAlpha_def]

end SuperpositionConstruction

/-! ### 2. General Multi-Rod Interior Defects and Conical Propagation -/

section MultiRodDefects4D

private noncomputable def polePairLim4D (a b z : ℝ) : ℝ :=
  if a < z ∧ b < z then (1 / 2) * (Real.log (z - a) + Real.log (z - b))
  else if z < a ∧ z < b then (1 / 2) * (Real.log (a - z) + Real.log (b - z))
  else if a < z ∧ z < b then (1 / 2) * Real.log ((b - a) ^ 2 / (4 * (z - a) * (b - z)))
  else (1 / 2) * Real.log ((a - b) ^ 2 / (4 * (z - b) * (a - z)))

private theorem polePairLim4D_eq_split {a b z : ℝ} (ha : a ≠ z) (hb : b ≠ z) :
    polePairLim4D a b z =
      (1 / 2) * (if a < z then 1 else -1) * (if b < z then 1 else -1) *
          (Real.log |z - a| + Real.log |z - b|) +
        (if (a < z) ≠ (b < z) then Real.log |b - a| - Real.log 2 else 0) := by
  have split_opp (u v : ℝ) (hu : u < z) (hv : z < v) :
      (1 / 2) * Real.log ((v - u) ^ 2 / (4 * (z - u) * (v - z))) =
        Real.log (v - u) - Real.log 2 - (1 / 2) * (Real.log (z - u) + Real.log (v - z)) := by
    rw [Real.log_div (sq_pos_of_pos (by linarith)).ne' (by positivity), Real.log_pow,
      Nat.cast_ofNat, Real.log_mul (by positivity : 4 * (z - u) ≠ 0) (by linarith : v - z ≠ 0),
      Real.log_mul (by norm_num) (by linarith : z - u ≠ 0),
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow, Nat.cast_ofNat]; ring
  rcases ha.lt_or_gt with haz | hza <;> rcases hb.lt_or_gt with hbz | hzb
  · simp only [polePairLim4D, haz, hbz, and_self, ↓reduceIte, ne_eq, not_true_eq_false,
      abs_of_pos (sub_pos.mpr haz), abs_of_pos (sub_pos.mpr hbz)]; ring
  · have h := split_opp a b haz hzb
    have hnot : (a < z) ≠ (b < z) := fun heq ↦ absurd (heq ▸ haz) (not_lt.mpr hzb.le)
    rw [ite_eq_left_iff.mpr (fun h0 ↦ absurd hnot h0)]
    simp only [polePairLim4D, haz, hzb, not_lt.mpr hzb.le, not_lt.mpr haz.le, and_false,
      false_and, and_self, ↓reduceIte, abs_of_pos (sub_pos.mpr haz),
      abs_of_neg (sub_neg.mpr hzb), neg_sub, abs_of_pos (by linarith : 0 < b - a)]
    rw [h]; ring
  · have h := split_opp b a hbz hza
    have hnot : (a < z) ≠ (b < z) := fun heq ↦ absurd (heq.symm ▸ hbz) (not_lt.mpr hza.le)
    rw [ite_eq_left_iff.mpr (fun h0 ↦ absurd hnot h0)]
    simp only [polePairLim4D, hbz, hza, not_lt.mpr hza.le, not_lt.mpr hbz.le, and_false,
      false_and, and_self, ↓reduceIte, abs_of_neg (sub_neg.mpr hza),
      abs_of_pos (sub_pos.mpr hbz), neg_sub, abs_of_neg (by linarith : b - a < 0)]
    rw [h]; ring
  · simp only [polePairLim4D, hza, hzb, not_lt.mpr hza.le, not_lt.mpr hzb.le, and_self, ↓reduceIte,
      ne_eq, not_true_eq_false, abs_of_neg (sub_neg.mpr hza), abs_of_neg (sub_neg.mpr hzb),
      neg_sub]; ring

private theorem tendsto_rayPairQuad_sub_log_4d {a b z : ℝ} (ha : a ≠ z) (hb : b ≠ z) :
    Tendsto (fun ρ ↦ rayPairQuad a b (ρ, z) - (if (a < z) = (b < z) then 0 else Real.log ρ))
      (𝓝[>] 0) (𝓝 (polePairLim4D a b z)) := by
  rcases ha.lt_or_gt with haz | hza <;> rcases hb.lt_or_gt with hbz | hzb
  · simp only [haz, hbz, ↓reduceIte, sub_zero, polePairLim4D, and_self]
    simpa [Real.log_mul (sub_pos.mpr haz).ne' (sub_pos.mpr hbz).ne'] using
      tendsto_rayPairQuad_nhdsWithin_zero_of_gt_of_gt haz hbz
  · simp only [haz, not_lt.mpr hzb.le, not_lt.mpr haz.le, hzb, eq_iff_iff, iff_false,
      not_true_eq_false, ↓reduceIte, polePairLim4D, and_false, false_and, and_self]
    exact tendsto_rayPairQuad_nhdsWithin_zero_of_lt_of_gt haz hzb
  · simp only [hza, hbz, not_lt.mpr hza.le, not_lt.mpr hbz.le, eq_iff_iff, false_iff,
      not_true_eq_false, ↓reduceIte, polePairLim4D, and_false, false_and, and_self]
    exact tendsto_rayPairQuad_nhdsWithin_zero_of_gt_of_lt hbz hza
  · simp only [not_lt.mpr hza.le, not_lt.mpr hzb.le, hza, hzb, ↓reduceIte, sub_zero,
      polePairLim4D, and_self]
    simpa [Real.log_mul (sub_pos.mpr hza).ne' (sub_pos.mpr hzb).ne'] using
      tendsto_rayPairQuad_nhdsWithin_zero_of_lt_of_lt hza hzb

private theorem sum_cross_4d {ι : Type*} (I : Finset ι) (c a : ι → ℝ) (z : ℝ)
    (ha_ne : ∀ i ∈ I, a i ≠ z) (hc_gt : ∑ i ∈ I, (if z < a i then c i else 0) = 0)
    (v : ℝ) :
    ∑ i ∈ I, ∑ j ∈ I, (if (a i < z) ≠ (a j < z) then c i * c j * v else 0) = 0 := by
  have h1 : ∑ i ∈ I, ∑ j ∈ I, (if (a i < z) ≠ (a j < z) then c i * c j * v else 0) =
      ((∑ i ∈ I, (if a i < z then c i else 0)) * (∑ j ∈ I, (if z < a j then c j else 0)) +
        (∑ i ∈ I, (if z < a i then c i else 0)) * (∑ j ∈ I, (if a j < z then c j else 0))) * v := by
    rw [add_mul, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rcases (ha_ne i hi).lt_or_gt with hai | hia <;> rcases (ha_ne j hj).lt_or_gt with hbj | hjb
    · simp [hai, hbj, not_lt.mpr hai.le, not_lt.mpr hbj.le]
    · simp [hai, hjb, not_lt.mpr hai.le, not_lt.mpr hjb.le]
    · simp [hia, hbj, not_lt.mpr hia.le, not_lt.mpr hbj.le]
    · simp [hia, hjb, not_lt.mpr hia.le, not_lt.mpr hjb.le]
  rw [h1, hc_gt]; ring

/-- Closed-form logarithmic angle defect at any non-pole axis point $z$ where $\sum_{z < a_i} c_i =
0$ for an asymptotically flat 4D multi-rod superposition `(wp4RayComboU I c a,
wp4RayComboAlpha I c a)` with $\sum_{i \in I} c_i = 0$. -/
theorem hasWp4LogAngleDefectAt_wp4RayCombo {ι : Type*} (I : Finset ι) (c a : ι → ℝ)
    (hc_tot : ∑ i ∈ I, c i = 0) {z : ℝ} (ha_ne : ∀ i ∈ I, a i ≠ z)
    (hc_gt : ∑ i ∈ I, (if z < a i then c i else 0) = 0) :
    HasWp4LogAngleDefectAt (wp4RayComboU I c a) (wp4RayComboAlpha I c a) z
      (-(1 / 2) * ∑ i ∈ I, ∑ j ∈ I,
        if (a i < z) ≠ (a j < z) then c i * c j * Real.log |a j - a i| else 0) := by
  rw [hasWp4LogAngleDefectAt_iff]
  have hsum_tend : ∀ (J : Finset ι) (f : ι → ℝ → ℝ) (g : ι → ℝ),
      (∀ i ∈ J, Tendsto (f i) (𝓝[>] 0) (𝓝 (g i))) →
      Tendsto (fun x ↦ ∑ i ∈ J, f i x) (𝓝[>] 0) (𝓝 (∑ i ∈ J, g i)) := by
    classical
    intro J f g hf
    induction J using Finset.induction_on with
    | empty => simp
    | @insert i J hi ih =>
      simpa [Finset.sum_insert hi] using
        (hf i (Finset.mem_insert_self i J)).add (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))
  have hQ : Tendsto (fun ρ ↦ ∑ i ∈ I, ∑ j ∈ I, c i * c j *
      (rayPairQuad (a i) (a j) (ρ, z) - (if (a i < z) = (a j < z) then 0 else Real.log ρ)))
      (𝓝[>] 0) (𝓝 (∑ i ∈ I, ∑ j ∈ I, c i * c j * polePairLim4D (a i) (a j) z)) :=
    hsum_tend I _ _ fun i hi ↦ hsum_tend I _ _ fun j hj ↦
      tendsto_const_nhds.mul (tendsto_rayPairQuad_sub_log_4d (ha_ne i hi) (ha_ne j hj))
  let s : ι → ℝ := fun i ↦ c i * (if a i < z then 1 else -1)
  have hs_tot : ∑ i ∈ I, s i = 0 := by
    have heq : ∑ i ∈ I, s i = (∑ i ∈ I, c i) - 2 * ∑ i ∈ I, (if z < a i then c i else 0) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rcases (ha_ne i hi).lt_or_gt with hai | hia
      · simp [s, hai, not_lt.mpr hai.le]
      · simp [s, hia, not_lt.mpr hia.le]; ring
    rw [heq, hc_tot, hc_gt]; ring
  have h_ray_sum : ∑ i ∈ I, ∑ j ∈ I,
      s i * s j * ((1 / 2) * (Real.log |z - a i| + Real.log |z - a j|)) = 0 := by
    have h1 : ∀ i ∈ I, ∑ j ∈ I,
        s i * s j * ((1 / 2) * (Real.log |z - a i| + Real.log |z - a j|)) =
        (1 / 2) * (s i * Real.log |z - a i|) * (∑ j ∈ I, s j) +
          (1 / 2) * s i * (∑ j ∈ I, s j * Real.log |z - a j|) := fun i _ ↦ by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
      ← Finset.mul_sum, ← Finset.mul_sum, hs_tot]
    ring
  have h_lim_eq : ∑ i ∈ I, ∑ j ∈ I, c i * c j * polePairLim4D (a i) (a j) z =
      ∑ i ∈ I, ∑ j ∈ I,
        (if (a i < z) ≠ (a j < z) then c i * c j * Real.log |a j - a i| else 0) := by
    have hsplit : ∑ i ∈ I, ∑ j ∈ I, c i * c j * polePairLim4D (a i) (a j) z =
        (∑ i ∈ I, ∑ j ∈ I, s i * s j * ((1 / 2) * (Real.log |z - a i| + Real.log |z - a j|))) +
        (∑ i ∈ I, ∑ j ∈ I,
          (if (a i < z) ≠ (a j < z) then c i * c j * Real.log |a j - a i| else 0)) -
        (∑ i ∈ I, ∑ j ∈ I,
          (if (a i < z) ≠ (a j < z) then c i * c j * Real.log 2 else 0)) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [polePairLim4D_eq_split (ha_ne i hi) (ha_ne j hj)]
      dsimp only [s]; split_ifs <;> ring
    rw [hsplit, h_ray_sum, sum_cross_4d I c a z ha_ne hc_gt (Real.log 2)]; ring
  rw [h_lim_eq] at hQ
  refine (hQ.const_mul (-(1 / 2 : ℝ))).congr' (Eventually.of_forall fun ρ ↦ ?_)
  dsimp only
  have hlog : ∑ i ∈ I, ∑ j ∈ I,
      c i * c j * (if (a i < z) = (a j < z) then 0 else Real.log ρ) = 0 := by
    have heq : ∑ i ∈ I, ∑ j ∈ I,
        c i * c j * (if (a i < z) = (a j < z) then 0 else Real.log ρ) =
        ∑ i ∈ I, ∑ j ∈ I, if (a i < z) ≠ (a j < z) then c i * c j * Real.log ρ else 0 :=
      Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
        by_cases hij : (a i < z) = (a j < z) <;> simp [hij]
    rw [heq, sum_cross_4d I c a z ha_ne hc_gt (Real.log ρ)]
  have hsub : ∑ i ∈ I, ∑ j ∈ I, c i * c j *
      (rayPairQuad (a i) (a j) (ρ, z) - (if (a i < z) = (a j < z) then 0 else Real.log ρ)) =
      (∑ i ∈ I, ∑ j ∈ I, c i * c j * rayPairQuad (a i) (a j) (ρ, z)) -
        ∑ i ∈ I, ∑ j ∈ I, c i * c j * (if (a i < z) = (a j < z) then 0 else Real.log ρ) := by
    simp only [mul_sub, Finset.sum_sub_distrib]
  rw [hsub, hlog, sub_zero, wp4AngleDefectExpr_apply, wp4RayComboU_def, wp4RayComboAlpha_def,
    zAxisGreen_apply]
  ring

/-- Pairwise rod interaction logarithm contributing to the 4D axis logarithmic angle defect between
a southern rod `r_south` and a northern rod `r_north`. -/
noncomputable def wp4RodPairLog (r_south r_north : SignedMassRod4D) : ℝ :=
  realSign r_south.mass * realSign r_north.mass *
    Real.log (((r_north.south - r_south.south) * (r_north.north - r_south.north)) /
      ((r_north.north - r_south.south) * (r_north.south - r_south.north)))

theorem wp4RodPairLog_def (r_south r_north : SignedMassRod4D) :
    wp4RodPairLog r_south r_north =
      realSign r_south.mass * realSign r_north.mass *
        Real.log (((r_north.south - r_south.south) * (r_north.north - r_south.north)) /
          ((r_north.north - r_south.south) * (r_north.south - r_south.north))) := by rfl

/-- Closed-form logarithmic angle defect at any non-rod axis coordinate $z$ of a 4D signed-mass
superposition. -/
noncomputable def wp4SuperpositionDefectAt {n : ℕ} (rods : Fin n → SignedMassRod4D) (z : ℝ) : ℝ :=
  -∑ i : Fin n, ∑ j : Fin n,
    if (rods i).north < z ∧ z < (rods j).south then wp4RodPairLog (rods i) (rods j) else 0

theorem wp4SuperpositionDefectAt_def {n : ℕ} (rods : Fin n → SignedMassRod4D) (z : ℝ) :
    wp4SuperpositionDefectAt rods z =
      -∑ i : Fin n, ∑ j : Fin n,
        if (rods i).north < z ∧ z < (rods j).south then wp4RodPairLog (rods i) (rods j) else 0 := by
  rfl

private theorem wp4RodPairLog_eq_pole_sum {r₁ r₂ : SignedMassRod4D} (h1 : r₁.north < r₂.south) :
    wp4RodPairLog r₁ r₂ =
      realSign r₁.mass * realSign r₂.mass * Real.log (r₂.south - r₁.south) -
        realSign r₁.mass * realSign r₂.mass * Real.log (r₂.north - r₁.south) -
        realSign r₁.mass * realSign r₂.mass * Real.log (r₂.south - r₁.north) +
        realSign r₁.mass * realSign r₂.mass * Real.log (r₂.north - r₁.north) := by
  have a1 : 0 < r₂.south - r₁.south := by linarith [r₁.south_lt_north, r₂.south_lt_north]
  have a2 : 0 < r₂.north - r₁.north := by linarith [r₁.south_lt_north, r₂.south_lt_north]
  have b1 : 0 < r₂.north - r₁.south := by linarith [r₁.south_lt_north, r₂.south_lt_north]
  have b2 : 0 < r₂.south - r₁.north := by linarith
  rw [wp4RodPairLog_def, Real.log_div (mul_pos a1 a2).ne' (mul_pos b1 b2).ne',
    Real.log_mul a1.ne' a2.ne', Real.log_mul b1.ne' b2.ne']; ring

/-- Unconditional evaluation of `HasWp4LogAngleDefectAt` on every axis rod (any point $z$
strictly outside all rod intervals $[s_k, n_k]$) of a 4D signed-mass Schwarzschild superposition. -/
theorem hasWp4LogAngleDefectAt_wp4Superposition {n : ℕ} (rods : Fin n → SignedMassRod4D) {z : ℝ}
    (hz : ∀ k : Fin n, z < (rods k).south ∨ (rods k).north < z) :
    HasWp4LogAngleDefectAt (wp4SuperpositionU rods) (wp4SuperpositionAlpha rods) z
      (wp4SuperpositionDefectAt rods z) := by
  have hne : ∀ idx ∈ (Finset.univ : Finset (Fin n × Fin 2)), wp4RodPole rods idx ≠ z := by
    rintro ⟨k, j⟩ _; rw [wp4RodPole_def]
    rcases hz k with hk | hk <;> (split_ifs <;> linarith [(rods k).south_lt_north])
  have hgt : ∑ idx : Fin n × Fin 2,
      (if z < wp4RodPole rods idx then wp4RodWeight rods idx else 0) = 0 := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [Fin.sum_univ_two, wp4RodWeight_def, wp4RodWeight_def, wp4RodPole_def, wp4RodPole_def]
    rcases hz k with hk | hk
    · simp [hk, hk.trans (rods k).south_lt_north]
    · simp [not_lt.mpr (hk.le.trans' (rods k).south_lt_north.le), not_lt.mpr hk.le]
  have hmain := hasWp4LogAngleDefectAt_wp4RayCombo Finset.univ (wp4RodWeight rods)
    (wp4RodPole rods) (sum_wp4RodWeight_eq_zero rods) hne hgt
  have hsum_eq : -(1 / 2) * ∑ p : Fin n × Fin 2, ∑ q : Fin n × Fin 2,
      (if (wp4RodPole rods p < z) ≠ (wp4RodPole rods q < z) then
        wp4RodWeight rods p * wp4RodWeight rods q * Real.log |wp4RodPole rods q - wp4RodPole rods p|
      else 0) = wp4SuperpositionDefectAt rods z := by
    have hsym : ∀ p q : Fin n × Fin 2,
        (if (wp4RodPole rods p < z) ≠ (wp4RodPole rods q < z) then
          wp4RodWeight rods p * wp4RodWeight rods q *
            Real.log |wp4RodPole rods q - wp4RodPole rods p| else 0) =
        (if wp4RodPole rods p < z ∧ z < wp4RodPole rods q then
          wp4RodWeight rods p * wp4RodWeight rods q *
            Real.log |wp4RodPole rods q - wp4RodPole rods p| else 0) +
        (if wp4RodPole rods q < z ∧ z < wp4RodPole rods p then
          wp4RodWeight rods p * wp4RodWeight rods q *
            Real.log |wp4RodPole rods q - wp4RodPole rods p| else 0) := fun p q ↦ by
      rcases (hne p (Finset.mem_univ p)).lt_or_gt with hp | hp <;>
        rcases (hne q (Finset.mem_univ q)).lt_or_gt with hq | hq <;>
        simp [hp, hq, not_lt.mpr hp.le, not_lt.mpr hq.le]
    have hsplit : ∑ p : Fin n × Fin 2, ∑ q : Fin n × Fin 2,
        (if (wp4RodPole rods p < z) ≠ (wp4RodPole rods q < z) then
          wp4RodWeight rods p * wp4RodWeight rods q *
            Real.log |wp4RodPole rods q - wp4RodPole rods p| else 0) =
        2 * ∑ p : Fin n × Fin 2, ∑ q : Fin n × Fin 2,
          if wp4RodPole rods p < z ∧ z < wp4RodPole rods q then
            wp4RodWeight rods p * wp4RodWeight rods q *
              Real.log (wp4RodPole rods q - wp4RodPole rods p) else 0 := by
      simp_rw [hsym, Finset.sum_add_distrib]
      have hcomm : ∑ p : Fin n × Fin 2, ∑ q : Fin n × Fin 2,
          (if wp4RodPole rods q < z ∧ z < wp4RodPole rods p then
            wp4RodWeight rods p * wp4RodWeight rods q *
              Real.log |wp4RodPole rods q - wp4RodPole rods p| else 0) =
          ∑ p : Fin n × Fin 2, ∑ q : Fin n × Fin 2,
            (if wp4RodPole rods p < z ∧ z < wp4RodPole rods q then
              wp4RodWeight rods p * wp4RodWeight rods q *
                Real.log |wp4RodPole rods q - wp4RodPole rods p| else 0) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
        split_ifs <;> simp only [mul_comm, abs_sub_comm]
      rw [hcomm, ← two_mul]; congr 1
      refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
      split_ifs with h
      · rw [abs_of_pos (by linarith [h.1, h.2])]
      · rfl
    rw [hsplit, show -(1 / 2 : ℝ) * (2 * _) = -_ by ring, wp4SuperpositionDefectAt_def]
    congr 1; rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    rcases hz i with hi | hi <;> rcases hz j with hj | hj
    · simp [wp4RodPole_def, not_lt.mpr hi.le, not_lt.mpr (hi.trans (rods i).south_lt_north).le]
    · simp only [wp4RodPole_def, Fin.isValue, ↓reduceIte, one_ne_zero]
      have hi2 : z < (rods i).north := hi.trans (rods i).south_lt_north
      have hj1 : ¬z < (rods j).south := not_lt.mpr ((rods j).south_lt_north.trans hj).le
      simp [not_lt.mpr hi.le, not_lt.mpr hi2.le, hj1]
    · simp only [wp4RodPole_def, wp4RodWeight_def, Fin.isValue, ↓reduceIte, one_ne_zero]
      have h1 : (rods i).south < z := (rods i).south_lt_north.trans hi
      have h2 : z < (rods j).north := hj.trans (rods j).south_lt_north
      simp only [hi, hj, h1, h2, and_self, ↓reduceIte]
      rw [wp4RodPairLog_eq_pole_sum (hi.trans hj)]; ring
    · simp [wp4RodPole_def, not_lt.mpr ((rods j).south_lt_north.trans hj).le, not_lt.mpr hj.le]
  rwa [hsum_eq] at hmain

/-- Horizon pole renormalization $\hat{u}_n$ of `wp4SuperpositionU rods` near the north pole
$(0, n_k)$ of a positive-mass rod ($m_k > 0$), expressed with upper-ray differences for rods above
$n_k$ and lower-ray differences for rods below $n_k$ so it extends continuously across the pole. -/
noncomputable def wp4SuperpositionUHatN {n : ℕ} (rods : Fin n → SignedMassRod4D) (k : Fin n)
    (p : ℝ × ℝ) : ℝ :=
  lowerRayGreen (rods k).south p - ∑ i ∈ Finset.univ.erase k, realSign (rods i).mass *
    (if (rods k).north < (rods i).south then
      upperRayGreen (rods i).south p - upperRayGreen (rods i).north p
    else lowerRayGreen (rods i).north p - lowerRayGreen (rods i).south p)

/-- Horizon pole renormalization $\hat{u}_s$ of `wp4SuperpositionU rods` near the south pole
$(0, s_k)$ of a positive-mass rod ($m_k > 0$), expressed with upper-ray differences for rods above
$s_k$ and lower-ray differences for rods below $s_k$ so it extends continuously across the pole. -/
noncomputable def wp4SuperpositionUHatS {n : ℕ} (rods : Fin n → SignedMassRod4D) (k : Fin n)
    (p : ℝ × ℝ) : ℝ :=
  upperRayGreen (rods k).north p - ∑ i ∈ Finset.univ.erase k, realSign (rods i).mass *
    (if (rods k).south < (rods i).south then
      upperRayGreen (rods i).south p - upperRayGreen (rods i).north p
    else lowerRayGreen (rods i).north p - lowerRayGreen (rods i).south p)

/-- NMS pole renormalization $\tilde{u}_n$ of `wp4SuperpositionU rods` near the north pole
$(0, n_k)$ of a negative-mass rod ($m_k < 0$). -/
noncomputable def wp4SuperpositionUTildeN {n : ℕ} (rods : Fin n → SignedMassRod4D) (k : Fin n)
    (p : ℝ × ℝ) : ℝ :=
  -lowerRayGreen (rods k).south p - ∑ i ∈ Finset.univ.erase k, realSign (rods i).mass *
    (if (rods k).north < (rods i).south then
      upperRayGreen (rods i).south p - upperRayGreen (rods i).north p
    else lowerRayGreen (rods i).north p - lowerRayGreen (rods i).south p)

/-- NMS pole renormalization $\tilde{u}_s$ of `wp4SuperpositionU rods` near the south pole
$(0, s_k)$ of a negative-mass rod ($m_k < 0$). -/
noncomputable def wp4SuperpositionUTildeS {n : ℕ} (rods : Fin n → SignedMassRod4D) (k : Fin n)
    (p : ℝ × ℝ) : ℝ :=
  -upperRayGreen (rods k).north p - ∑ i ∈ Finset.univ.erase k, realSign (rods i).mass *
    (if (rods k).south < (rods i).south then
      upperRayGreen (rods i).south p - upperRayGreen (rods i).north p
    else lowerRayGreen (rods i).north p - lowerRayGreen (rods i).south p)

private theorem rodRayDiff_zero_fst {r : SignedMassRod4D} {z₀ : ℝ}
    (hz : r.north < z₀ ∨ z₀ < r.south) :
    (if z₀ < r.south then upperRayGreen r.south (0, z₀) - upperRayGreen r.north (0, z₀)
      else lowerRayGreen r.north (0, z₀) - lowerRayGreen r.south (0, z₀)) =
      if z₀ < r.south then Real.log ((r.south - z₀) / (r.north - z₀))
      else Real.log ((z₀ - r.north) / (z₀ - r.south)) := by
  have hlt := r.south_lt_north
  rcases hz with hn | hs
  · simp only [not_lt.mpr (hlt.trans hn).le, ↓reduceIte, lowerRayGreen_zero_fst_of_lt hn,
      lowerRayGreen_zero_fst_of_lt (hlt.trans hn)]
    rw [← Real.log_div (by linarith) (by linarith), mul_div_mul_left _ _ two_ne_zero]
  · simp only [hs, ↓reduceIte, upperRayGreen_zero_fst_of_lt hs,
      upperRayGreen_zero_fst_of_lt (hs.trans hlt)]
    rw [← Real.log_div (by linarith) (by linarith), mul_div_mul_left _ _ two_ne_zero]

private theorem sum_erase_rodRayDiff_eq {n : ℕ} (rods : Fin n → SignedMassRod4D) (k : Fin n)
    (z₀ : ℝ) {p : ℝ × ℝ} (hp : 0 < p.1) :
    ∑ i ∈ Finset.univ.erase k, realSign (rods i).mass *
        (if z₀ < (rods i).south then
          upperRayGreen (rods i).south p - upperRayGreen (rods i).north p
        else lowerRayGreen (rods i).north p - lowerRayGreen (rods i).south p) =
      ∑ i ∈ Finset.univ.erase k,
        realSign (rods i).mass * intervalGreen (rods i).south (rods i).north p :=
  Finset.sum_congr rfl fun _ _ ↦ by
    split_ifs
    · rw [intervalGreen_eq_upperRayGreen_sub hp]
    · rw [intervalGreen_def]

/-- Horizon pole expansion of `wp4SuperpositionU rods` near the north and south poles of a
positive-mass rod ($m_k > 0$) on `meridionalHalfPlane`. -/
theorem wp4SuperpositionU_eq_horizon_pole {n : ℕ} (rods : Fin n → SignedMassRod4D) (k : Fin n)
    (hk : 0 < (rods k).mass) {p : ℝ × ℝ} (hp : 0 < p.1) :
    wp4SuperpositionU rods p = upperRayGreen (rods k).north p + wp4SuperpositionUHatN rods k p ∧
      wp4SuperpositionU rods p =
        lowerRayGreen (rods k).south p + wp4SuperpositionUHatS rods k p := by
  rw [wp4SuperpositionU_eq_zAxisGreen_add_uBar, wp4SuperpositionUBar_eq_neg_sum_intervalGreen,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k), realSign_of_pos hk, one_mul,
    wp4SuperpositionUHatN, wp4SuperpositionUHatS, sum_erase_rodRayDiff_eq rods k (rods k).north hp,
    sum_erase_rodRayDiff_eq rods k (rods k).south hp]
  have hN := lowerRayGreen_add_upperRayGreen (a := (rods k).north) hp
  have hS := lowerRayGreen_add_upperRayGreen (a := (rods k).south) hp
  rw [intervalGreen_def]; constructor <;> linarith

/-- NMS pole expansion of `wp4SuperpositionU rods` near the north and south poles of a
negative-mass rod ($m_k < 0$) on `meridionalHalfPlane`. -/
theorem wp4SuperpositionU_eq_nms_pole {n : ℕ} (rods : Fin n → SignedMassRod4D) (k : Fin n)
    (hk : (rods k).mass < 0) {p : ℝ × ℝ} (hp : 0 < p.1) :
    wp4SuperpositionU rods p =
        zAxisGreen p + lowerRayGreen (rods k).north p + wp4SuperpositionUTildeN rods k p ∧
      wp4SuperpositionU rods p =
        zAxisGreen p + upperRayGreen (rods k).south p + wp4SuperpositionUTildeS rods k p := by
  rw [wp4SuperpositionU_eq_zAxisGreen_add_uBar, wp4SuperpositionUBar_eq_neg_sum_intervalGreen,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k), realSign_of_neg hk, neg_one_mul,
    wp4SuperpositionUTildeN, wp4SuperpositionUTildeS,
    sum_erase_rodRayDiff_eq rods k (rods k).north hp,
    sum_erase_rodRayDiff_eq rods k (rods k).south hp]
  have hI := intervalGreen_eq_upperRayGreen_sub (a := (rods k).south) (b := (rods k).north) hp
  rw [intervalGreen_def] at hI ⊢; constructor <;> linarith

private theorem wp4SuperpositionDefect_diff_across {n : ℕ} (rods : Fin n → SignedMassRod4D)
    (k : Fin n) {z_s z_n : ℝ} (hz_s : z_s < (rods k).south) (hz_n : (rods k).north < z_n)
    (hdisj : ∀ i ∈ Finset.univ.erase k, (rods i).north < z_s ∨ z_n < (rods i).south) :
    wp4SuperpositionDefectAt rods z_n - wp4SuperpositionDefectAt rods z_s =
      (∑ i ∈ Finset.univ.erase k,
        if (rods i).north < (rods k).south then wp4RodPairLog (rods i) (rods k) else 0) -
      ∑ j ∈ Finset.univ.erase k,
        if (rods k).north < (rods j).south then wp4RodPairLog (rods k) (rods j) else 0 := by
  have hk_lt := (rods k).south_lt_north
  have hn_lt (i : Fin n) (hi : i ≠ k) :
      ((rods i).north < z_n ↔ (rods i).north < z_s) ∧
      (z_n < (rods i).south ↔ z_s < (rods i).south) := by
    rcases hdisj i (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩) with his | hin
    · simp [his, his.trans (hz_s.trans (hk_lt.trans hz_n)),
        show ¬z_n < (rods i).south by linarith [(rods i).south_lt_north],
        show ¬z_s < (rods i).south by linarith [(rods i).south_lt_north]]
    · simp [hin, (hz_s.trans hk_lt).trans (hz_n.trans hin),
        show ¬(rods i).north < z_n by linarith [(rods i).south_lt_north],
        show ¬(rods i).north < z_s by linarith [(rods i).south_lt_north]]
  have hp_eq (i j : Fin n) :
      (if (rods i).north < z_s ∧ z_s < (rods j).south then wp4RodPairLog (rods i) (rods j) else 0) -
        (if (rods i).north < z_n ∧ z_n < (rods j).south then
          wp4RodPairLog (rods i) (rods j) else 0) =
      (if j = k ∧ i ≠ k ∧ (rods i).north < (rods k).south then
          wp4RodPairLog (rods i) (rods k) else 0) -
        (if i = k ∧ j ≠ k ∧ (rods k).north < (rods j).south then
          wp4RodPairLog (rods k) (rods j) else 0) := by
    by_cases hik : i = k <;> by_cases hjk : j = k
    · subst hik hjk; simp [not_lt.mpr (hz_s.trans hk_lt).le, not_lt.mpr (hk_lt.trans hz_n).le]
    · subst hik
      have hjn : z_n < (rods j).south ↔ (rods i).north < (rods j).south := by
        rcases hdisj j (Finset.mem_erase.mpr ⟨hjk, Finset.mem_univ j⟩) with hjs | hjn
        · simp [show ¬(rods i).north < (rods j).south by linarith [(rods j).south_lt_north],
            show ¬z_n < (rods j).south by linarith [(rods j).south_lt_north]]
        · simp [hjn, hz_n.trans hjn]
      simp [hjk, not_lt.mpr (hz_s.le.trans hk_lt.le), hz_n, hjn]
    · subst hjk
      have his : (rods i).north < z_s ↔ (rods i).north < (rods j).south := by
        rcases hdisj i (Finset.mem_erase.mpr ⟨hik, Finset.mem_univ i⟩) with his | hin
        · simp [his, his.trans hz_s]
        · simp [show ¬(rods i).north < (rods j).south by linarith [(rods i).south_lt_north],
            show ¬(rods i).north < z_s by linarith [(rods i).south_lt_north]]
      simp [hik, hz_s, not_lt.mpr (hk_lt.le.trans hz_n.le), his]
    · simp [hik, hjk, (hn_lt i hik).1, (hn_lt j hjk).2]
  rw [wp4SuperpositionDefectAt_def, wp4SuperpositionDefectAt_def, sub_neg_eq_add, add_comm,
    ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
  have hsum : ∑ i : Fin n, ((∑ j : Fin n,
      if (rods i).north < z_s ∧ z_s < (rods j).south then wp4RodPairLog (rods i) (rods j) else 0) -
      ∑ j : Fin n, if (rods i).north < z_n ∧ z_n < (rods j).south then
        wp4RodPairLog (rods i) (rods j) else 0) =
      (∑ i : Fin n, ∑ j : Fin n, if j = k ∧ i ≠ k ∧ (rods i).north < (rods k).south then
        wp4RodPairLog (rods i) (rods k) else 0) -
      ∑ i : Fin n, ∑ j : Fin n, if i = k ∧ j ≠ k ∧ (rods k).north < (rods j).south then
        wp4RodPairLog (rods k) (rods j) else 0 := by
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ hp_eq i j
  have h1 : ∑ i : Fin n, ∑ j : Fin n, (if j = k ∧ i ≠ k ∧ (rods i).north < (rods k).south then
      wp4RodPairLog (rods i) (rods k) else 0) =
      ∑ i ∈ Finset.univ.erase k,
        if (rods i).north < (rods k).south then wp4RodPairLog (rods i) (rods k) else 0 := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k),
      show (∑ j : Fin n, if j = k ∧ k ≠ k ∧ (rods k).north < (rods k).south then
        wp4RodPairLog (rods k) (rods k) else 0) = 0 by simp, zero_add]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.sum_eq_single k (fun j _ hj ↦ ite_eq_right_iff.mpr fun h ↦ absurd h.1 hj)
      (fun h ↦ absurd (Finset.mem_univ k) h)]
    simp [Finset.ne_of_mem_erase hi]
  have h2 : ∑ i : Fin n, ∑ j : Fin n, (if i = k ∧ j ≠ k ∧ (rods k).north < (rods j).south then
      wp4RodPairLog (rods k) (rods j) else 0) =
      ∑ j ∈ Finset.univ.erase k,
        if (rods k).north < (rods j).south then wp4RodPairLog (rods k) (rods j) else 0 := by
    rw [Finset.sum_comm, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k),
      show (∑ i : Fin n, if i = k ∧ k ≠ k ∧ (rods k).north < (rods k).south then
        wp4RodPairLog (rods k) (rods k) else 0) = 0 by simp, zero_add]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.sum_eq_single k (fun i _ hi ↦ ite_eq_right_iff.mpr fun h ↦ absurd h.1 hi)
      (fun h ↦ absurd (Finset.mem_univ k) h)]
    simp [Finset.ne_of_mem_erase hj]
  rw [hsum, h1, h2]

private theorem pole_renorm_sum_diff {n : ℕ} (rods : Fin n → SignedMassRod4D) (k : Fin n)
    (hdisj : ∀ i ∈ Finset.univ.erase k,
      (rods i).north < (rods k).south ∨ (rods k).north < (rods i).south) :
    (∑ i ∈ Finset.univ.erase k, realSign (rods i).mass *
        (if (rods k).north < (rods i).south then
          upperRayGreen (rods i).south (0, (rods k).north) -
            upperRayGreen (rods i).north (0, (rods k).north)
        else
          lowerRayGreen (rods i).north (0, (rods k).north) -
            lowerRayGreen (rods i).south (0, (rods k).north))) -
      (∑ i ∈ Finset.univ.erase k, realSign (rods i).mass *
        (if (rods k).south < (rods i).south then
          upperRayGreen (rods i).south (0, (rods k).south) -
            upperRayGreen (rods i).north (0, (rods k).south)
        else
          lowerRayGreen (rods i).north (0, (rods k).south) -
            lowerRayGreen (rods i).south (0, (rods k).south))) =
      realSign (rods k).mass *
        ((∑ i ∈ Finset.univ.erase k,
          if (rods i).north < (rods k).south then wp4RodPairLog (rods i) (rods k) else 0) -
        ∑ j ∈ Finset.univ.erase k,
          if (rods k).north < (rods j).south then wp4RodPairLog (rods k) (rods j) else 0) := by
  have hk_lt := (rods k).south_lt_north
  have hs2_sq : realSign (rods k).mass ^ 2 = 1 := realSign_sq_of_ne_zero (rods k).mass_ne_zero
  rw [← Finset.sum_sub_distrib, mul_sub, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi_lt := (rods i).south_lt_north
  rcases hdisj i hi with his | hin
  · have hin' : (rods i).north < (rods k).north := his.trans hk_lt
    rw [rodRayDiff_zero_fst (Or.inl hin'), rodRayDiff_zero_fst (Or.inl his)]
    simp only [not_lt.mpr (hi_lt.trans hin').le, not_lt.mpr (hi_lt.trans his).le, his, ↓reduceIte]
    rw [wp4RodPairLog_eq_pole_sum his,
      Real.log_div (by linarith : (rods k).north - (rods i).north ≠ 0) (by linarith),
      Real.log_div (by linarith : (rods k).south - (rods i).north ≠ 0) (by linarith)]
    calc realSign (rods i).mass * (Real.log ((rods k).north - (rods i).north) -
            Real.log ((rods k).north - (rods i).south)) -
          realSign (rods i).mass * (Real.log ((rods k).south - (rods i).north) -
            Real.log ((rods k).south - (rods i).south))
        = realSign (rods k).mass ^ 2 * (realSign (rods i).mass * (Real.log ((rods k).south -
            (rods i).south) - Real.log ((rods k).north - (rods i).south) -
            Real.log ((rods k).south - (rods i).north) +
            Real.log ((rods k).north - (rods i).north))) := by rw [hs2_sq]; ring
      _ = _ := by ring
  · have hns' : (rods k).south < (rods i).south := hk_lt.trans hin
    rw [rodRayDiff_zero_fst (Or.inr hin), rodRayDiff_zero_fst (Or.inr hns')]
    simp only [hin, hns', show ¬(rods i).north < (rods k).south by linarith, ↓reduceIte]
    rw [wp4RodPairLog_eq_pole_sum hin,
      Real.log_div (by linarith : (rods i).south - (rods k).north ≠ 0) (by linarith),
      Real.log_div (by linarith : (rods i).south - (rods k).south ≠ 0) (by linarith)]
    calc realSign (rods i).mass * (Real.log ((rods i).south - (rods k).north) -
            Real.log ((rods i).north - (rods k).north)) -
          realSign (rods i).mass * (Real.log ((rods i).south - (rods k).south) -
            Real.log ((rods i).north - (rods k).south))
        = -(realSign (rods k).mass ^ 2 * (realSign (rods i).mass * (Real.log ((rods i).south -
            (rods k).south) - Real.log ((rods i).north - (rods k).south) -
            Real.log ((rods i).south - (rods k).north) +
            Real.log ((rods i).north - (rods k).north)))) := by rw [hs2_sq]; ring
      _ = _ := by ring

/-- Verification that consecutive axis-rod logarithmic angle defects of any general $N$-body
4D signed-mass superposition obey the horizon propagation formula
$b_{\mathrm{north}} - b_{\mathrm{south}} = \hat{u}_s(0, s_k) - \hat{u}_n(0, n_k)$ across a
positive-mass rod ($m_k > 0$) with zero extra analytic assumptions. -/
theorem wp4Superposition_conical_propagation_horizon {n : ℕ} (rods : Fin n → SignedMassRod4D)
    (k : Fin n) (hk : 0 < (rods k).mass) {z_s z_n : ℝ}
    (hz_s : z_s < (rods k).south) (hz_n : (rods k).north < z_n)
    (hdisj : ∀ i ∈ Finset.univ.erase k, (rods i).north < z_s ∨ z_n < (rods i).south) :
    wp4SuperpositionDefectAt rods z_n - wp4SuperpositionDefectAt rods z_s =
      wp4SuperpositionUHatS rods k (0, (rods k).south) -
        wp4SuperpositionUHatN rods k (0, (rods k).north) := by
  have hsum := pole_renorm_sum_diff rods k fun i hi ↦ (hdisj i hi).imp (·.trans hz_s) (hz_n.trans ·)
  rw [realSign_of_pos hk, one_mul] at hsum
  rw [wp4SuperpositionDefect_diff_across rods k hz_s hz_n hdisj, wp4SuperpositionUHatS,
    wp4SuperpositionUHatN, upperRayGreen_zero_fst_of_lt (rods k).south_lt_north,
    lowerRayGreen_zero_fst_of_lt (rods k).south_lt_north]
  linarith

/-- Verification that consecutive axis-rod logarithmic angle defects of any general $N$-body
4D signed-mass superposition obey the NMS propagation formula
$b_{\mathrm{north}} - b_{\mathrm{south}} = \tilde{u}_n(0, n_k) - \tilde{u}_s(0, s_k)$ across a
negative-mass rod ($m_k < 0$) with zero extra analytic assumptions. -/
theorem wp4Superposition_conical_propagation_nms {n : ℕ} (rods : Fin n → SignedMassRod4D)
    (k : Fin n) (hk : (rods k).mass < 0) {z_s z_n : ℝ}
    (hz_s : z_s < (rods k).south) (hz_n : (rods k).north < z_n)
    (hdisj : ∀ i ∈ Finset.univ.erase k, (rods i).north < z_s ∨ z_n < (rods i).south) :
    wp4SuperpositionDefectAt rods z_n - wp4SuperpositionDefectAt rods z_s =
      wp4SuperpositionUTildeN rods k (0, (rods k).north) -
        wp4SuperpositionUTildeS rods k (0, (rods k).south) := by
  have hsum := pole_renorm_sum_diff rods k fun i hi ↦ (hdisj i hi).imp (·.trans hz_s) (hz_n.trans ·)
  rw [realSign_of_neg hk] at hsum
  rw [wp4SuperpositionDefect_diff_across rods k hz_s hz_n hdisj, wp4SuperpositionUTildeN,
    wp4SuperpositionUTildeS, lowerRayGreen_zero_fst_of_lt (rods k).south_lt_north,
    upperRayGreen_zero_fst_of_lt (rods k).south_lt_north]
  linarith

/-- Consecutive axis-rod disjointness for strictly north-to-south ordered rods: for any $k$
and axis coordinates $z_s < s_k$ (above all rods $i > k$) and $z_n > n_k$ (below all rods $i < k$),
every rod $i \ne k$ lies strictly below $z_s$ or strictly above $z_n$. -/
theorem wp4Superposition_ordered_disjoint {n : ℕ} (rods : Fin n → SignedMassRod4D)
    (k : Fin n) {z_s z_n : ℝ}
    (hbelow : ∀ i : Fin n, k < i → (rods i).north < z_s)
    (habove : ∀ i : Fin n, i < k → z_n < (rods i).south) :
    ∀ i ∈ Finset.univ.erase k, (rods i).north < z_s ∨ z_n < (rods i).south := fun i hi ↦
  (lt_or_gt_of_ne (Finset.ne_of_mem_erase hi)).elim (fun h ↦ Or.inr (habove i h))
    (fun h ↦ Or.inl (hbelow i h))

end MultiRodDefects4D

end Papers.arxiv_2105_13260
