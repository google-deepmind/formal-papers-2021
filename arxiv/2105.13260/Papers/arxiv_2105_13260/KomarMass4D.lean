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

public import Papers.arxiv_2105_13260.Superposition4D

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# 4D Komar/ADM Mass of Superpositioned Signed Masses (Section 4.3)

Asymptotic evaluation of both the Hodge-star unweighted and $e^{2\alpha - \bar{u}}$-weighted 4D
Komar sphere integrals at spatial infinity for arbitrary finite superpositions of signed-mass
Schwarzschild black holes and negative-mass singularities, proving that the ADM/Komar mass equals
$\frac{1}{2}(\sum_{m_i > 0}(n_i - s_i) - \sum_{m_j < 0}(n_j - s_j)) = \sum_k m_k$.

## Main declarations

- **Mass formula**: `wp4SuperpositionMass`, `wp4SuperpositionMass_def`,
  `wp4SuperpositionMass_eq_half_rod_diff`.
- **Komar sphere integral limits**: `tendsto_wp4KomarMassHodgeAtRadius_superposition`,
  `tendsto_wp4KomarMassAtRadius_superposition`.

## Source correspondence

`Khuri_Weinstein_Yamada_NegativeMass.tex` (`arXiv:2105.13260v2`):
- Section 4.3 (``), ``, ``, ``,
  Lemma at lines 765–771: `wp4SuperpositionMass_eq_half_rod_diff`,
  `tendsto_wp4KomarMassHodgeAtRadius_superposition`, `tendsto_wp4KomarMassAtRadius_superposition`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators ContDiff Topology
open Filter MeasureTheory Set TauCeti.PDE

namespace Papers.arxiv_2105_13260

private theorem tendsto_finset_sum_komar4d {ι α : Type*} (I : Finset ι) {f : ι → α → ℝ}
    {g : ι → ℝ} {l : Filter α} (hf : ∀ i ∈ I, Tendsto (f i) l (𝓝 (g i))) :
    Tendsto (fun x ↦ ∑ i ∈ I, f i x) l (𝓝 (∑ i ∈ I, g i)) := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert i I hi ih =>
    simpa [Finset.sum_insert hi] using
      (hf i (Finset.mem_insert_self i I)).add (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Total ADM/Komar mass $\sum_{k=0}^{n-1} m_k$ of a finite family of 4D signed-mass rods. -/
def wp4SuperpositionMass {n : ℕ} (rods : Fin n → SignedMassRod4D) : ℝ :=
  ∑ k : Fin n, (rods k).mass

theorem wp4SuperpositionMass_def {n : ℕ} (rods : Fin n → SignedMassRod4D) :
    wp4SuperpositionMass rods = ∑ k : Fin n, (rods k).mass := by rfl

/-- Rod-length identity for the 4D ADM mass:
$\sum_{k=0}^{n-1} m_k = \frac{1}{2}\left(\sum_{m_i > 0} (n_i - s_i) - \sum_{m_j < 0}
(n_j - s_j)\right)$. -/
theorem wp4SuperpositionMass_eq_half_rod_diff {n : ℕ} (rods : Fin n → SignedMassRod4D) :
    wp4SuperpositionMass rods =
      (1 / 2) *
        ((∑ i : Fin n, if 0 < (rods i).mass then (rods i).north - (rods i).south else 0) -
          ∑ j : Fin n, if (rods j).mass < 0 then (rods j).north - (rods j).south else 0) := by
  rw [wp4SuperpositionMass_def, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hlen := (rods k).length_eq
  rcases lt_trichotomy (rods k).mass 0 with hm | hm | hm
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd hm (not_lt.mpr h.le),
      ite_eq_left_iff.mpr fun h ↦ absurd hm h, hlen, abs_of_neg hm]; ring
  · exact absurd hm (rods k).mass_ne_zero
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hm h,
      ite_eq_right_iff.mpr fun h ↦ absurd hm (not_lt.mpr h.le), hlen, abs_of_pos hm]; ring

private theorem wp4PolarRadialDeriv_uBar_eq {n : ℕ} (rods : Fin n → SignedMassRod4D)
    {r θ : ℝ} (hr : 0 < r) (hθ : 0 < Real.sin θ) :
    r * wp4PolarRadialDeriv (wp4SuperpositionUBar rods) r θ =
      -∑ k : Fin n, realSign (rods k).mass *
        ((rods k).north / poleDist (rods k).north (wp4Polar r θ) -
          (rods k).south / poleDist (rods k).south (wp4Polar r θ)) := by
  have hp : 0 < (wp4Polar r θ).1 := by rw [wp4Polar_fst]; exact mul_pos hr hθ
  have hd : DifferentiableAt ℝ (wp4SuperpositionUBar rods) (wp4Polar r θ) := by
    rw [show wp4SuperpositionUBar rods =
        lowerRayCombo Finset.univ (wp4RodWeight rods) (wp4RodPole rods) from
      funext (wp4SuperpositionUBar_def rods)]
    exact ((contDiffOn_lowerRayCombo Finset.univ (wp4RodWeight rods)
        (wp4RodPole rods) (n := 2)).contDiffAt
      (isOpen_meridionalHalfPlane.mem_nhds hp)).differentiableAt (by norm_num)
  rw [mul_wp4PolarRadialDeriv_eq_euler hd]
  have heq : wp4SuperpositionUBar rods = fun q ↦
      -∑ k : Fin n, realSign (rods k).mass * intervalGreen (rods k).south (rods k).north q :=
    funext (wp4SuperpositionUBar_eq_neg_sum_intervalGreen rods)
  have hrho : partialRho (wp4SuperpositionUBar rods) (wp4Polar r θ) =
      -∑ k : Fin n, realSign (rods k).mass *
        partialRho (intervalGreen (rods k).south (rods k).north) (wp4Polar r θ) := by
    rw [heq, partialRho_def]
    have hsum : HasDerivAt (fun s ↦ -∑ k : Fin n, realSign (rods k).mass *
        intervalGreen (rods k).south (rods k).north (s, (wp4Polar r θ).2))
        (-∑ k : Fin n, realSign (rods k).mass *
          partialRho (intervalGreen (rods k).south (rods k).north) (wp4Polar r θ))
        (wp4Polar r θ).1 := by
      refine HasDerivAt.neg (HasDerivAt.fun_sum fun k _ ↦ ?_)
      have hi : DifferentiableAt ℝ (intervalGreen (rods k).south (rods k).north)
          (wp4Polar r θ) :=
        ((contDiffOn_intervalGreen (rods k).south (rods k).north (n := 2)).contDiffAt
          (isOpen_meridionalHalfPlane.mem_nhds hp)).differentiableAt (by norm_num)
      exact (hasDerivAt_partialRho_slice hi).const_mul (realSign (rods k).mass)
    simpa [wp4Polar_fst, wp4Polar_snd] using hsum.deriv
  have hz : partialZ (wp4SuperpositionUBar rods) (wp4Polar r θ) =
      -∑ k : Fin n, realSign (rods k).mass *
        partialZ (intervalGreen (rods k).south (rods k).north) (wp4Polar r θ) := by
    rw [heq, partialZ_def]
    have hsum : HasDerivAt (fun s ↦ -∑ k : Fin n, realSign (rods k).mass *
        intervalGreen (rods k).south (rods k).north ((wp4Polar r θ).1, s))
        (-∑ k : Fin n, realSign (rods k).mass *
          partialZ (intervalGreen (rods k).south (rods k).north) (wp4Polar r θ))
        (wp4Polar r θ).2 := by
      refine HasDerivAt.neg (HasDerivAt.fun_sum fun k _ ↦ ?_)
      have hi : DifferentiableAt ℝ (intervalGreen (rods k).south (rods k).north)
          (wp4Polar r θ) :=
        ((contDiffOn_intervalGreen (rods k).south (rods k).north (n := 2)).contDiffAt
          (isOpen_meridionalHalfPlane.mem_nhds hp)).differentiableAt (by norm_num)
      exact (hasDerivAt_partialZ_slice hi).const_mul (realSign (rods k).mass)
    simpa [wp4Polar_fst, wp4Polar_snd] using hsum.deriv
  rw [hrho, hz, mul_neg, mul_neg, ← neg_add, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
  have heul := euler_intervalGreen (a := (rods k).south) (b := (rods k).north) hp
  calc (wp4Polar r θ).1 * (realSign (rods k).mass *
          partialRho (intervalGreen (rods k).south (rods k).north) (wp4Polar r θ)) +
        (wp4Polar r θ).2 * (realSign (rods k).mass *
          partialZ (intervalGreen (rods k).south (rods k).north) (wp4Polar r θ))
      = realSign (rods k).mass * ((wp4Polar r θ).1 *
          partialRho (intervalGreen (rods k).south (rods k).north) (wp4Polar r θ) +
          (wp4Polar r θ).2 *
          partialZ (intervalGreen (rods k).south (rods k).north) (wp4Polar r θ)) := by ring
    _ = realSign (rods k).mass *
          ((rods k).north / poleDist (rods k).north (wp4Polar r θ) -
            (rods k).south / poleDist (rods k).south (wp4Polar r θ)) := by rw [heul]

private theorem continuous_finset_sum_komar4d {ι : Type*} (I : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ I, Continuous (f i)) : Continuous fun x ↦ ∑ i ∈ I, f i x := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [continuous_const]
  | @insert i I hi ih =>
    have hc : Continuous fun x ↦ f i x + ∑ j ∈ I, f j x :=
      (hf i (Finset.mem_insert_self i I)).add (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))
    exact hc.congr fun x ↦ (Finset.sum_insert (f := fun j ↦ f j x) hi).symm

private theorem wp4SuperpositionPolar_integrable {n : ℕ} (rods : Fin n → SignedMassRod4D)
    (scale : ℝ → ℝ → ℝ) (hscale : ∀ᶠ r in atTop, Continuous (scale r)) :
    ∀ᶠ r in atTop,
      IntervalIntegrable
        (wp4KomarPolarIntegrand (wp4PolarRadialDeriv (wp4SuperpositionUBar rods)) scale r)
        volume 0 Real.pi := by
  let M := ∑ k : Fin n, (|(rods k).south| + |(rods k).north|)
  filter_upwards [hscale, eventually_gt_atTop (M + 1)] with r hr_sc hr
  have hM_nonneg : 0 ≤ M := Finset.sum_nonneg fun k _ ↦ add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hr_pos : 0 < r := by linarith
  have hk_lt : ∀ k : Fin n, |(rods k).south| + |(rods k).north| < r := fun k ↦
    lt_of_le_of_lt (Finset.single_le_sum (f := fun i ↦ |(rods i).south| + |(rods i).north|)
      (fun i _ ↦ add_nonneg (abs_nonneg _) (abs_nonneg _)) (Finset.mem_univ k)) (by linarith)
  have hpos_pole : ∀ k : Fin n, ∀ c : ℝ, c = (rods k).south ∨ c = (rods k).north →
      ∀ θ : ℝ, poleDist c (wp4Polar r θ) ≠ 0 := fun k c hc θ ↦ by
    have htri := (abs_le.mp (abs_poleDist_sub_poleDist_zero_le c (wp4Polar r θ))).1
    rw [wp4Polar_def] at htri ⊢
    rw [poleDist_zero_polar4D hr_pos.le θ] at htri
    have hcr : |c| < r := by
      rcases hc with rfl | rfl
      · exact lt_of_le_of_lt (le_add_of_nonneg_right (abs_nonneg _)) (hk_lt k)
      · exact lt_of_le_of_lt (le_add_of_nonneg_left (abs_nonneg _)) (hk_lt k)
    exact (by linarith : 0 < poleDist c (r * Real.sin θ, r * Real.cos θ)).ne'
  let g : ℝ → ℝ := fun θ ↦
    -(∑ k : Fin n, realSign (rods k).mass *
      ((rods k).north / poleDist (rods k).north (wp4Polar r θ) -
        (rods k).south / poleDist (rods k).south (wp4Polar r θ))) * scale r θ * r * Real.sin θ
  have hg_cont : Continuous g := by
    have hwp : Continuous (wp4Polar r) := by
      rw [show wp4Polar r = fun θ ↦ (r * Real.sin θ, r * Real.cos θ) from funext (wp4Polar_def r)]
      exact (continuous_const.mul Real.continuous_sin).prodMk
        (continuous_const.mul Real.continuous_cos)
    have hsum : Continuous fun θ ↦ ∑ k : Fin n, realSign (rods k).mass *
        ((rods k).north / poleDist (rods k).north (wp4Polar r θ) -
          (rods k).south / poleDist (rods k).south (wp4Polar r θ)) :=
      continuous_finset_sum_komar4d Finset.univ fun k _ ↦ continuous_const.mul
        ((continuous_const.div ((continuous_poleDist (rods k).north).comp hwp)
            (hpos_pole k _ (Or.inr rfl))).sub
          (continuous_const.div ((continuous_poleDist (rods k).south).comp hwp)
            (hpos_pole k _ (Or.inl rfl))))
    exact (((hsum.neg.mul hr_sc).mul continuous_const).mul Real.continuous_sin)
  refine (hg_cont.intervalIntegrable 0 Real.pi).congr_uIoo fun θ hθ ↦ ?_
  rw [uIoo_of_le Real.pi_pos.le] at hθ
  have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  have hdrv := wp4PolarRadialDeriv_uBar_eq rods hr_pos hsin
  dsimp only [g]
  rw [wp4KomarPolarIntegrand_def]
  have hr_ne : r ≠ 0 := hr_pos.ne'
  have hdrv' : wp4PolarRadialDeriv (wp4SuperpositionUBar rods) r θ =
      -(∑ k : Fin n, realSign (rods k).mass *
        ((rods k).north / poleDist (rods k).north (wp4Polar r θ) -
          (rods k).south / poleDist (rods k).south (wp4Polar r θ))) / r := by
    rw [eq_div_iff hr_ne, mul_comm]; exact hdrv
  rw [hdrv']; field_simp [hr_ne]

private theorem wp4Superposition_euler_bound {n : ℕ} (rods : Fin n → SignedMassRod4D)
    {r θ : ℝ} (hM : ∑ k : Fin n, (|(rods k).south| + |(rods k).north|) < r)
    (hθ : 0 < Real.sin θ) :
    |(r * wp4PolarRadialDeriv (wp4SuperpositionUBar rods) r θ) * r +
        2 * wp4SuperpositionMass rods| ≤
      ∑ k : Fin n, (|(rods k).south| + |(rods k).north|) ^ 2 /
        (r - (|(rods k).south| + |(rods k).north|)) := by
  have hM_nonneg : 0 ≤ ∑ k : Fin n, (|(rods k).south| + |(rods k).north|) :=
    Finset.sum_nonneg fun _ _ ↦ add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hr_pos : 0 < r := lt_of_le_of_lt hM_nonneg hM
  have hp : 0 < (wp4Polar r θ).1 := by rw [wp4Polar_fst]; exact mul_pos hr_pos hθ
  have hr0 : poleDist 0 (wp4Polar r θ) = r := by
    rw [wp4Polar_def, poleDist_zero_polar4D hr_pos.le θ]
  have hk_lt : ∀ k : Fin n, |(rods k).south| + |(rods k).north| < r := fun k ↦
    lt_of_le_of_lt (Finset.single_le_sum (f := fun i ↦ |(rods i).south| + |(rods i).north|)
      (fun i _ ↦ add_nonneg (abs_nonneg _) (abs_nonneg _)) (Finset.mem_univ k)) hM
  have hm_eq : 2 * wp4SuperpositionMass rods =
      ∑ k : Fin n, realSign (rods k).mass * ((rods k).north - (rods k).south) := by
    rw [wp4SuperpositionMass_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [(rods k).length_eq, ← mul_assoc, mul_comm (realSign (rods k).mass) 2, mul_assoc,
      realSign_mul_abs]
  rw [wp4PolarRadialDeriv_uBar_eq rods hr_pos hθ, hm_eq, neg_mul, neg_add_eq_sub,
    Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
  have hk := hk_lt k
  have heul := abs_euler_intervalGreen_sub_le (a := (rods k).south) (b := (rods k).north) hp
    (by rwa [hr0])
  rw [euler_intervalGreen hp, hr0] at heul
  have h_alg : realSign (rods k).mass * ((rods k).north - (rods k).south) -
      realSign (rods k).mass * ((rods k).north / poleDist (rods k).north (wp4Polar r θ) -
        (rods k).south / poleDist (rods k).south (wp4Polar r θ)) * r =
      -(realSign (rods k).mass * r *
        (((rods k).north / poleDist (rods k).north (wp4Polar r θ) -
          (rods k).south / poleDist (rods k).south (wp4Polar r θ)) -
          ((rods k).north - (rods k).south) / r)) := by
    field_simp [hr_pos.ne']; ring
  have hs_le : |realSign (rods k).mass| ≤ 1 := by
    rcases lt_trichotomy (rods k).mass 0 with hm | hm | hm
    · rw [realSign_of_neg hm]; norm_num
    · exact absurd hm (rods k).mass_ne_zero
    · rw [realSign_of_pos hm]; norm_num
  rw [h_alg, abs_neg, abs_mul, abs_mul, abs_of_pos hr_pos]
  calc |realSign (rods k).mass| * r * _
      ≤ 1 * r * ((|(rods k).south| + |(rods k).north|) ^ 2 /
          (r * (r - (|(rods k).south| + |(rods k).north|)))) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hs_le hr_pos.le) heul (abs_nonneg _) (by positivity)
    _ = (|(rods k).south| + |(rods k).north|) ^ 2 /
          (r - (|(rods k).south| + |(rods k).north|)) := by
        field_simp [hr_pos.ne', (sub_pos.mpr hk).ne']

private theorem rodPole_abs_le {n : ℕ} (rods : Fin n → SignedMassRod4D) (idx : Fin n × Fin 2) :
    |wp4RodPole rods idx| ≤ ∑ k : Fin n, (|(rods k).south| + |(rods k).north|) := by
  rcases idx with ⟨k, s⟩
  have hk : |(rods k).south| + |(rods k).north| ≤
      ∑ q : Fin n, (|(rods q).south| + |(rods q).north|) :=
    Finset.single_le_sum (f := fun q ↦ |(rods q).south| + |(rods q).north|)
      (fun q _ ↦ add_nonneg (abs_nonneg _) (abs_nonneg _)) (Finset.mem_univ k)
  rw [wp4RodPole_def]; split_ifs <;>
    linarith [abs_nonneg (rods k).south, abs_nonneg (rods k).north]

private theorem wp4Superposition_scale_bound {n : ℕ} (rods : Fin n → SignedMassRod4D)
    {r θ : ℝ} (hrM : 2 * (∑ k : Fin n, (|(rods k).south| + |(rods k).north|)) < r)
    (hr_pos : 0 < r) :
    |2 * wp4SuperpositionAlpha rods (wp4Polar r θ) - wp4SuperpositionUBar rods (wp4Polar r θ)| ≤
      ∑ i : Fin n × Fin 2, ∑ j : Fin n × Fin 2,
        (|wp4RodPole rods i| + |wp4RodPole rods j|) /
          (r - (|wp4RodPole rods i| + |wp4RodPole rods j|)) := by
  let w := wp4RodWeight rods
  let a := wp4RodPole rods
  have h0 : ∑ i : Fin n × Fin 2, ∑ j : Fin n × Fin 2,
      w i * w j * rayPairQuad 0 0 (wp4Polar r θ) = 0 := by
    have h1 : ∑ i : Fin n × Fin 2, ∑ j : Fin n × Fin 2,
        w i * w j * rayPairQuad 0 0 (wp4Polar r θ) =
        ((∑ i : Fin n × Fin 2, w i) * ∑ j : Fin n × Fin 2, w j) *
          rayPairQuad 0 0 (wp4Polar r θ) := by
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum, Finset.sum_mul]
    rw [h1, sum_wp4RodWeight_eq_zero]; ring
  have hdiff : 2 * wp4SuperpositionAlpha rods (wp4Polar r θ) -
      wp4SuperpositionUBar rods (wp4Polar r θ) =
      -∑ i : Fin n × Fin 2, ∑ j : Fin n × Fin 2,
        w i * w j * (rayPairQuad (a i) (a j) (wp4Polar r θ) - rayPairQuad 0 0 (wp4Polar r θ)) := by
    rw [wp4SuperpositionAlpha_def, wp4RayComboAlpha_def, wp4SuperpositionUBar_def]
    simp only [mul_sub, Finset.sum_sub_distrib, h0, sub_zero]
    ring
  rw [hdiff, abs_neg]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  have hpd : poleDist 0 (wp4Polar r θ) = r := by
    rw [wp4Polar_def, poleDist_zero_polar4D hr_pos.le θ]
  have hr_pole : |a i| + |a j| < poleDist 0 (wp4Polar r θ) := by
    rw [hpd]; linarith [rodPole_abs_le rods i, rodPole_abs_le rods j]
  have hq := abs_rayPairQuad_sub_rayPairQuad_zero_le (a := a i) (b := a j) hr_pole
  rw [hpd] at hq
  have hw_le : ∀ idx : Fin n × Fin 2, |w idx| ≤ 1 := fun ⟨k, s⟩ ↦ by
    dsimp only [w]; rw [wp4RodWeight_def]
    rcases lt_trichotomy (rods k).mass 0 with hm | hm | hm
    · split_ifs <;> simp [realSign_of_neg hm]
    · exact absurd hm (rods k).mass_ne_zero
    · split_ifs <;> simp [realSign_of_pos hm]
  rw [abs_mul, abs_mul]
  calc |w i| * |w j| * |rayPairQuad (a i) (a j) (wp4Polar r θ) - rayPairQuad 0 0 (wp4Polar r θ)|
      ≤ 1 * 1 * ((|a i| + |a j|) / (r - (|a i| + |a j|))) :=
        mul_le_mul (mul_le_mul (hw_le i) (hw_le j) (abs_nonneg _) (by positivity)) hq
          (abs_nonneg _) (by positivity)
    _ = (|a i| + |a j|) / (r - (|a i| + |a j|)) := by ring

/-- Spatial infinity convergence of the Hodge-star 4D Komar sphere integral
`wp4KomarMassHodgeAtRadius (wp4SuperpositionUBar rods)` to the total mass
`wp4SuperpositionMass rods` (and hence to $\frac{1}{2}(\sum_{m_i > 0}(n_i - s_i) -
\sum_{m_j < 0}(n_j - s_j))$). -/
theorem tendsto_wp4KomarMassHodgeAtRadius_superposition {n : ℕ} (rods : Fin n → SignedMassRod4D) :
    Tendsto (wp4KomarMassHodgeAtRadius (wp4SuperpositionUBar rods)) atTop
      (𝓝 (wp4SuperpositionMass rods)) := by
  let M := ∑ k : Fin n, (|(rods k).south| + |(rods k).north|)
  let E : ℝ → ℝ := fun r ↦ ∑ k : Fin n, (|(rods k).south| + |(rods k).north|) ^ 2 /
    (r - (|(rods k).south| + |(rods k).north|))
  have hE_lim : Tendsto E atTop (𝓝 0) := by
    have hs : ∑ _k : Fin n, (0 : ℝ) = 0 := by simp
    rw [← hs]
    refine tendsto_finset_sum_komar4d _ fun k _ ↦ ?_
    have hsub : Tendsto (fun r : ℝ ↦ r - (|(rods k).south| + |(rods k).north|)) atTop atTop :=
      tendsto_atTop_add_const_right atTop _ tendsto_id
    simpa [div_eq_mul_inv] using
      (tendsto_const_nhds (x := (|(rods k).south| + |(rods k).north|) ^ 2)).mul
        (tendsto_inv_atTop_zero.comp hsub)
  rw [show wp4KomarMassHodgeAtRadius (wp4SuperpositionUBar rods) =
      wp4KomarSphereIntegral (wp4PolarRadialDeriv (wp4SuperpositionUBar rods)) (fun _ _ ↦ 1) from
    funext (wp4KomarMassHodgeAtRadius_def _)]
  refine tendsto_wp4KomarSphereIntegral (wp4SuperpositionMass rods)
    (wp4SuperpositionPolar_integrable rods (fun _ _ ↦ 1)
      (Eventually.of_forall fun _ ↦ continuous_const))
    ?_ hE_lim
  filter_upwards [eventually_gt_atTop (M + 1)] with r hr θ hθ
  have hM_nonneg : 0 ≤ M := Finset.sum_nonneg fun _ _ ↦ add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hM_lt : M < r := by linarith
  have hsin_nn : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2
  rw [mul_one, show wp4PolarRadialDeriv (wp4SuperpositionUBar rods) r θ * r ^ 2 +
      2 * wp4SuperpositionMass rods =
      (r * wp4PolarRadialDeriv (wp4SuperpositionUBar rods) r θ) * r +
      2 * wp4SuperpositionMass rods by ring]
  rcases eq_or_lt_of_le hsin_nn with h0 | hpos
  · rw [← h0, mul_zero, abs_zero]
    refine Finset.sum_nonneg fun k _ ↦ div_nonneg (sq_nonneg _) ?_
    have hk : |(rods k).south| + |(rods k).north| ≤ M :=
      Finset.single_le_sum (f := fun i ↦ |(rods i).south| + |(rods i).north|)
        (fun i _ ↦ add_nonneg (abs_nonneg _) (abs_nonneg _)) (Finset.mem_univ k)
    linarith
  · rw [abs_mul, abs_of_pos hpos]
    exact (mul_le_of_le_one_right (abs_nonneg _) (Real.sin_le_one θ)).trans
      (wp4Superposition_euler_bound rods hM_lt hpos)

/-- Spatial infinity convergence of the $e^{2\alpha - \bar{u}}$-weighted 4D Komar sphere integral
`wp4KomarMassAtRadius (wp4SuperpositionUBar rods) (wp4SuperpositionAlpha rods)` to the total
mass `wp4SuperpositionMass rods`. -/
theorem tendsto_wp4KomarMassAtRadius_superposition {n : ℕ} (rods : Fin n → SignedMassRod4D) :
    Tendsto (wp4KomarMassAtRadius (wp4SuperpositionUBar rods) (wp4SuperpositionAlpha rods)) atTop
      (𝓝 (wp4SuperpositionMass rods)) := by
  let M := ∑ k : Fin n, (|(rods k).south| + |(rods k).north|)
  let E1 : ℝ → ℝ := fun r ↦ ∑ k : Fin n, (|(rods k).south| + |(rods k).north|) ^ 2 /
    (r - (|(rods k).south| + |(rods k).north|))
  let E2 : ℝ → ℝ := fun r ↦ ∑ i : Fin n × Fin 2, ∑ j : Fin n × Fin 2,
    (|wp4RodPole rods i| + |wp4RodPole rods j|) / (r - (|wp4RodPole rods i| + |wp4RodPole rods j|))
  let C_u : ℝ := ∑ k : Fin n, |(rods k).north - (rods k).south|
  let E : ℝ → ℝ := fun r ↦ 3 * E1 r + (2 * C_u + 4 * |wp4SuperpositionMass rods|) * E2 r
  have hM_nonneg : 0 ≤ M := Finset.sum_nonneg fun _ _ ↦ add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hE1_lim : Tendsto E1 atTop (𝓝 0) := by
    have hs : ∑ _k : Fin n, (0 : ℝ) = 0 := by simp
    rw [← hs]
    refine tendsto_finset_sum_komar4d _ fun k _ ↦ ?_
    have hsub : Tendsto (fun r : ℝ ↦ r - (|(rods k).south| + |(rods k).north|)) atTop atTop :=
      tendsto_atTop_add_const_right atTop _ tendsto_id
    simpa [div_eq_mul_inv] using
      (tendsto_const_nhds (x := (|(rods k).south| + |(rods k).north|) ^ 2)).mul
        (tendsto_inv_atTop_zero.comp hsub)
  have hE2_lim : Tendsto E2 atTop (𝓝 0) := by
    have hs : ∑ _i : Fin n × Fin 2, ∑ _j : Fin n × Fin 2, (0 : ℝ) = 0 := by simp
    rw [← hs]
    refine tendsto_finset_sum_komar4d _ fun i _ ↦ tendsto_finset_sum_komar4d _ fun j _ ↦ ?_
    have hsub : Tendsto (fun r : ℝ ↦ r - (|wp4RodPole rods i| + |wp4RodPole rods j|))
        atTop atTop := tendsto_atTop_add_const_right atTop _ tendsto_id
    simpa [div_eq_mul_inv] using
      (tendsto_const_nhds (x := |wp4RodPole rods i| + |wp4RodPole rods j|)).mul
        (tendsto_inv_atTop_zero.comp hsub)
  have hE_lim : Tendsto E atTop (𝓝 0) := by
    simpa [E] using (hE1_lim.const_mul (3 : ℝ)).add
      (hE2_lim.const_mul (2 * C_u + 4 * |wp4SuperpositionMass rods|))
  have hscale_cont : ∀ᶠ r in atTop,
      Continuous (fun θ ↦ Real.exp (2 * wp4SuperpositionAlpha rods (wp4Polar r θ) -
        wp4SuperpositionUBar rods (wp4Polar r θ))) := by
    filter_upwards [eventually_gt_atTop (2 * M + 1)] with r hr
    have hr_pos : 0 < r := by linarith
    have hwp : Continuous (wp4Polar r) := by
      rw [show wp4Polar r = fun θ ↦ (r * Real.sin θ, r * Real.cos θ) from funext (wp4Polar_def r)]
      exact (continuous_const.mul Real.continuous_sin).prodMk
        (continuous_const.mul Real.continuous_cos)
    have harg_ne : ∀ i j : Fin n × Fin 2, ∀ θ : ℝ,
        (poleDist (wp4RodPole rods i) (wp4Polar r θ) *
          poleDist (wp4RodPole rods j) (wp4Polar r θ) +
          ((wp4Polar r θ).1 ^ 2 + ((wp4Polar r θ).2 - wp4RodPole rods i) *
            ((wp4Polar r θ).2 - wp4RodPole rods j))) / 2 ≠ 0 := fun i j θ ↦ by
      have hi := (abs_le.mp (abs_poleDist_sub_poleDist_zero_le (wp4RodPole rods i)
        (wp4Polar r θ))).1
      have hj := (abs_le.mp (abs_poleDist_sub_poleDist_zero_le (wp4RodPole rods j)
        (wp4Polar r θ))).1
      rw [wp4Polar_def, poleDist_zero_polar4D hr_pos.le θ] at hi hj
      have hab : |wp4RodPole rods i - wp4RodPole rods j| ≤ 2 * M :=
        (abs_sub _ _).trans (by linarith [rodPole_abs_le rods i, rodPole_abs_le rods j])
      have hsq : (wp4RodPole rods i - wp4RodPole rods j) ^ 2 ≤ (2 * M) ^ 2 := by
        rw [← sq_abs]
        exact sq_le_sq' (by linarith [abs_nonneg (wp4RodPole rods i - wp4RodPole rods j)]) hab
      have hsum_ge : 2 * M < poleDist (wp4RodPole rods i) (wp4Polar r θ) +
          poleDist (wp4RodPole rods j) (wp4Polar r θ) := by
        rw [wp4Polar_def]; linarith [rodPole_abs_le rods i, rodPole_abs_le rods j]
      have hid := poleDist_sq (wp4RodPole rods i) (wp4Polar r θ)
      have hjd := poleDist_sq (wp4RodPole rods j) (wp4Polar r θ)
      have hpos_mul : 0 < (poleDist (wp4RodPole rods i) (wp4Polar r θ) +
          poleDist (wp4RodPole rods j) (wp4Polar r θ)) ^ 2 -
          (wp4RodPole rods i - wp4RodPole rods j) ^ 2 := by nlinarith
      linarith
    have harg_cont : Continuous (fun θ ↦
        -∑ i : Fin n × Fin 2, ∑ j : Fin n × Fin 2,
          wp4RodWeight rods i * wp4RodWeight rods j *
            rayPairQuad (wp4RodPole rods i) (wp4RodPole rods j) (wp4Polar r θ)) := by
      refine (continuous_finset_sum_komar4d Finset.univ fun i _ ↦
        continuous_finset_sum_komar4d Finset.univ fun j _ ↦ continuous_const.mul ?_).neg
      have hq : Continuous fun θ ↦ rayPairQuad (wp4RodPole rods i) (wp4RodPole rods j)
          (wp4Polar r θ) := by
        rw [show (fun θ ↦ rayPairQuad (wp4RodPole rods i) (wp4RodPole rods j) (wp4Polar r θ)) =
            fun θ ↦ (1 / 2) * Real.log ((poleDist (wp4RodPole rods i) (wp4Polar r θ) *
              poleDist (wp4RodPole rods j) (wp4Polar r θ) +
              ((wp4Polar r θ).1 ^ 2 + ((wp4Polar r θ).2 - wp4RodPole rods i) *
                ((wp4Polar r θ).2 - wp4RodPole rods j))) / 2) from
          funext fun θ ↦ rayPairQuad_def _ _ _]
        refine continuous_const.mul (Continuous.log ?_ (harg_ne i j))
        exact (((((continuous_poleDist _).comp hwp).mul ((continuous_poleDist _).comp hwp)).add
          ((((continuous_fst.comp hwp).pow 2).add
            (((continuous_snd.comp hwp).sub continuous_const).mul
              ((continuous_snd.comp hwp).sub continuous_const))))).div_const 2)
      exact hq
    have heq_fn : (fun θ ↦ Real.exp (2 * wp4SuperpositionAlpha rods (wp4Polar r θ) -
        wp4SuperpositionUBar rods (wp4Polar r θ))) =
        fun θ ↦ Real.exp (-∑ i : Fin n × Fin 2, ∑ j : Fin n × Fin 2,
          wp4RodWeight rods i * wp4RodWeight rods j *
            rayPairQuad (wp4RodPole rods i) (wp4RodPole rods j) (wp4Polar r θ)) := by
      ext θ; rw [wp4SuperpositionAlpha_def, wp4RayComboAlpha_def, wp4SuperpositionUBar_def]; ring_nf
    rw [heq_fn]; exact Real.continuous_exp.comp harg_cont
  have hint := wp4SuperpositionPolar_integrable rods
    (fun s θ ↦ Real.exp (2 * wp4SuperpositionAlpha rods (wp4Polar s θ) -
      wp4SuperpositionUBar rods (wp4Polar s θ))) hscale_cont
  rw [show wp4KomarMassAtRadius (wp4SuperpositionUBar rods) (wp4SuperpositionAlpha rods) =
      wp4KomarSphereIntegral (wp4PolarRadialDeriv (wp4SuperpositionUBar rods))
        (fun s θ ↦ Real.exp (2 * wp4SuperpositionAlpha rods (wp4Polar s θ) -
          wp4SuperpositionUBar rods (wp4Polar s θ))) from
    funext (wp4KomarMassAtRadius_def _ _)]
  refine tendsto_wp4KomarSphereIntegral (wp4SuperpositionMass rods) hint ?_ hE_lim
  let R0 : ℝ := 4 * (Finset.univ : Finset (Fin n × Fin 2)).card ^ 2 * M + 2 * M + 1
  filter_upwards [eventually_gt_atTop R0] with r hr θ hθ
  have hM_lt2 : 2 * M < r := by
    have : 0 ≤ 4 * (Finset.univ : Finset (Fin n × Fin 2)).card ^ 2 * M := by positivity
    dsimp only [R0] at hr; linarith
  have hM_lt : M < r := by linarith
  have hr_pos : 0 < r := by linarith
  have hE2_le1 : E2 r ≤ 1 := by
    by_cases hn : n = 0
    · subst hn; simp [E2]
    · have hne : (Finset.univ : Finset (Fin n × Fin 2)).Nonempty :=
        ⟨(⟨0, Nat.pos_of_ne_zero hn⟩, 0), Finset.mem_univ _⟩
      have hc : (0 : ℝ) < (Finset.univ : Finset (Fin n × Fin 2)).card :=
        Nat.cast_pos.mpr (Finset.card_pos.mpr hne)
      dsimp only [E2]
      have hterm : ∀ i j : Fin n × Fin 2,
          (|wp4RodPole rods i| + |wp4RodPole rods j|) /
              (r - (|wp4RodPole rods i| + |wp4RodPole rods j|)) ≤
            1 / ((Finset.univ : Finset (Fin n × Fin 2)).card : ℝ) ^ 2 := fun i j ↦ by
        have hi := rodPole_abs_le rods i
        have hj := rodPole_abs_le rods j
        have hden : 0 < r - (|wp4RodPole rods i| + |wp4RodPole rods j|) := by linarith
        rw [div_le_div_iff₀ hden (sq_pos_of_pos hc)]
        have hcard2 : (2 * M) * ((Finset.univ : Finset (Fin n × Fin 2)).card : ℝ) ^ 2 +
            2 * M ≤ r := by
          dsimp only [R0] at hr; linarith
        nlinarith [abs_nonneg (wp4RodPole rods i), abs_nonneg (wp4RodPole rods j)]
      calc ∑ i : Fin n × Fin 2, ∑ j : Fin n × Fin 2,
            (|wp4RodPole rods i| + |wp4RodPole rods j|) /
              (r - (|wp4RodPole rods i| + |wp4RodPole rods j|))
          ≤ ∑ _i : Fin n × Fin 2, ∑ _j : Fin n × Fin 2,
              (1 / ((Finset.univ : Finset (Fin n × Fin 2)).card : ℝ) ^ 2) :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hterm i j
        _ = 1 := by
            simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            field_simp [hc.ne']
  have hsin_nn : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2
  have hE1_nn : 0 ≤ E1 r := Finset.sum_nonneg fun k _ ↦ div_nonneg (sq_nonneg _) (by
    have hk : |(rods k).south| + |(rods k).north| ≤ M :=
      Finset.single_le_sum (f := fun i ↦ |(rods i).south| + |(rods i).north|)
        (fun i _ ↦ add_nonneg (abs_nonneg _) (abs_nonneg _)) (Finset.mem_univ k)
    linarith)
  have hE2_nn : 0 ≤ E2 r := Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
    div_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _))
      (by linarith [rodPole_abs_le rods i, rodPole_abs_le rods j])
  rcases eq_or_lt_of_le hsin_nn with h0 | hpos
  · rw [← h0, mul_zero, abs_zero]; dsimp only [E]; positivity
  · rw [abs_mul, abs_of_pos hpos]
    refine (mul_le_of_le_one_right (abs_nonneg _) (Real.sin_le_one θ)).trans ?_
    set A := wp4PolarRadialDeriv (wp4SuperpositionUBar rods) r θ * r ^ 2
    set S := Real.exp (2 * wp4SuperpositionAlpha rods (wp4Polar r θ) -
      wp4SuperpositionUBar rods (wp4Polar r θ))
    set m0 := wp4SuperpositionMass rods
    have hS : |S - 1| ≤ 2 * E2 r := by
      have hsc := wp4Superposition_scale_bound rods (θ := θ) hM_lt2 hr_pos
      have h1 : |2 * wp4SuperpositionAlpha rods (wp4Polar r θ) -
          wp4SuperpositionUBar rods (wp4Polar r θ)| ≤ 1 := hsc.trans hE2_le1
      exact (Real.abs_exp_sub_one_le h1).trans (mul_le_mul_of_nonneg_left hsc zero_le_two)
    have hS_le : |S| ≤ 3 := by
      have h1 := abs_sub_abs_le_abs_sub S 1
      rw [abs_one] at h1; linarith
    have hA_diff : |A + 2 * m0| ≤ E1 r := by
      rw [show A + 2 * m0 = (r * wp4PolarRadialDeriv (wp4SuperpositionUBar rods) r θ) * r +
          2 * wp4SuperpositionMass rods by dsimp [A, m0]; ring]
      exact wp4Superposition_euler_bound rods hM_lt hpos
    have h_decomp : A * S + 2 * m0 = (A + 2 * m0) * S + (-2 * m0) * (S - 1) := by ring
    rw [show wp4PolarRadialDeriv (wp4SuperpositionUBar rods) r θ * S * r ^ 2 + 2 * m0 =
        A * S + 2 * m0 by dsimp [A]; ring, h_decomp]
    calc |(A + 2 * m0) * S + (-2 * m0) * (S - 1)|
        ≤ |(A + 2 * m0) * S| + |(-2 * m0) * (S - 1)| := abs_add_le _ _
      _ = |A + 2 * m0| * |S| + 2 * |m0| * |S - 1| := by
          rw [abs_mul, abs_mul, abs_mul, show |(-2 : ℝ)| = 2 by norm_num]
      _ ≤ E1 r * 3 + 2 * |m0| * (2 * E2 r) :=
          add_le_add (mul_le_mul hA_diff hS_le (abs_nonneg _) hE1_nn)
            (mul_le_mul_of_nonneg_left hS (by positivity))
      _ ≤ 3 * E1 r + (2 * C_u + 4 * |m0|) * E2 r := by
          have : 0 ≤ 2 * C_u * E2 r := mul_nonneg (by positivity [C_u]) hE2_nn
          linarith

end Papers.arxiv_2105_13260
