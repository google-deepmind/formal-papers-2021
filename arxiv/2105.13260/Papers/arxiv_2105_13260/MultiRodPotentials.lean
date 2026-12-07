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

public import Papers.arxiv_2105_13260.QuadraturePrimitives

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Exact Multi-Rod Weyl–Papapetrou Potentials and Conformal Factors in 4D and 5D

General finite ray-combination potentials and closed-form conformal factors $\alpha$ solving the
nonlinear 4D and 5D Weyl–Papapetrou quadrature equations on `TauCeti.PDE.meridionalHalfPlane` for
arbitrary finite superpositions of signed-mass black hole and negative-mass singularity rods, with
automatic vanishing of logarithmic angle defects on both semi-infinite axis rods.

## Main declarations

- **Finite ray combinations**: `lowerRayCombo`, `contDiffOn_lowerRayCombo`,
  `isAxisymmetricHarmonicOn_lowerRayCombo`, `partialRho_lowerRayCombo`, `partialZ_lowerRayCombo`,
  `quadFieldFst_lowerRayCombo`, `quadFieldSnd_lowerRayCombo`.
- **Exact 4D multi-rod potentials**: `wp4RayComboU`, `wp4RayComboAlpha`,
  `partialRho_wp4RayComboAlpha_sub_half`, `partialZ_wp4RayComboAlpha_sub_half`,
  `tendsto_wp4RayCombo_defect_north`, `tendsto_wp4RayCombo_defect_south`.
- **Exact 5D multi-rod potentials**: `wp5RayComboU`, `wp5RayComboV`, `wp5RayComboAlpha`,
  `partialRho_wp5RayComboAlpha_eq`, `partialZ_wp5RayComboAlpha_eq`,
  `tendsto_wp5RayCombo_defect_north`, `tendsto_wp5RayCombo_defect_south`.

## Source correspondence

`Khuri_Weinstein_Yamada_NegativeMass.tex` (`arXiv:2105.13260v2`):
- Section 1 (``, ``), Section 4 (``), and Section 7
  (``): multi-rod superposition existence and vanishing angle defects on semi-infinite
  axis rods.

## Formalization Notes

None.
-/

public section

open scoped BigOperators ContDiff Topology
open Filter Set TauCeti.PDE

namespace Papers.arxiv_2105_13260

private theorem hasDerivAt_finset_sum {ι : Type*} (I : Finset ι) {f : ι → ℝ → ℝ}
    {f' : ι → ℝ} {x : ℝ} (hf : ∀ i ∈ I, HasDerivAt (f i) (f' i) x) :
    HasDerivAt (fun s ↦ ∑ i ∈ I, f i s) (∑ i ∈ I, f' i) x := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using hasDerivAt_const x (0 : ℝ)
  | @insert i I hi ih =>
    have h1 := hf i (Finset.mem_insert_self i I)
    have h2 := ih (fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))
    simpa [Finset.sum_insert hi] using h1.fun_add h2

private theorem tendsto_finset_sum {ι α : Type*} (I : Finset ι) {f : ι → α → ℝ}
    {g : ι → ℝ} {l : Filter α} (hf : ∀ i ∈ I, Tendsto (f i) l (𝓝 (g i))) :
    Tendsto (fun x ↦ ∑ i ∈ I, f i x) l (𝓝 (∑ i ∈ I, g i)) := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert i I hi ih =>
    simpa [Finset.sum_insert hi] using
      (hf i (Finset.mem_insert_self i I)).add (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private theorem sum_half_mul_const {ι : Type*} (S : Finset ι) (u : ι → ℝ) (C : ℝ) :
    ∑ x ∈ S, (1 / 2) * u x * C = (1 / 2) * (∑ x ∈ S, u x) * C := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert x S hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, ih]; ring

private theorem sum_sum_add_sub {ι₁ ι₂ : Type*} (I : Finset ι₁) (J : Finset ι₂)
    (f g h : ι₁ → ι₂ → ℝ) :
    ∑ i ∈ I, ∑ j ∈ J, (f i j + g i j - h i j) =
      (∑ i ∈ I, ∑ j ∈ J, f i j) + (∑ i ∈ I, ∑ j ∈ J, g i j) - ∑ i ∈ I, ∑ j ∈ J, h i j := by
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]

private theorem sum_sum_half_fst {ι₁ ι₂ : Type*} (I : Finset ι₁) (J : Finset ι₂)
    (u : ι₁ → ℝ) (v : ι₂ → ℝ) :
    ∑ i ∈ I, ∑ j ∈ J, (1 / 2) * v j * u i = (1 / 2) * (∑ j ∈ J, v j) * ∑ i ∈ I, u i := by
  have h1 : ∀ i ∈ I, ∑ j ∈ J, (1 / 2) * v j * u i =
      (1 / 2) * u i * ∑ j ∈ J, v j := fun i _ ↦ by
    have := sum_half_mul_const J v (u i); linarith
  rw [Finset.sum_congr rfl h1, sum_half_mul_const I u (∑ j ∈ J, v j)]; ring

private theorem sum_sum_half_snd {ι₁ ι₂ : Type*} (I : Finset ι₁) (J : Finset ι₂)
    (u : ι₁ → ℝ) (v : ι₂ → ℝ) :
    ∑ i ∈ I, ∑ j ∈ J, (1 / 2) * u i * v j = (1 / 2) * (∑ i ∈ I, u i) * ∑ j ∈ J, v j := by
  have h1 : ∀ i ∈ I, ∑ j ∈ J, (1 / 2) * u i * v j =
      (1 / 2) * u i * ∑ j ∈ J, v j := fun i _ ↦ by
    rw [← Finset.mul_sum]
  rw [Finset.sum_congr rfl h1, sum_half_mul_const I u (∑ j ∈ J, v j)]

/-- Weighted finite linear combination $\sum_{i \in I} c_i G_{\{z < a_i\}}(p)$ of lower ray Green's
functions. -/
noncomputable def lowerRayCombo {ι : Type*} (I : Finset ι) (c a : ι → ℝ) (p : ℝ × ℝ) : ℝ :=
  ∑ i ∈ I, c i * lowerRayGreen (a i) p

theorem lowerRayCombo_def {ι : Type*} (I : Finset ι) (c a : ι → ℝ) (p : ℝ × ℝ) :
    lowerRayCombo I c a p = ∑ i ∈ I, c i * lowerRayGreen (a i) p := by rfl

theorem contDiffOn_lowerRayCombo {ι : Type*} (I : Finset ι) (c a : ι → ℝ) {n : ℕ∞ω} :
    ContDiffOn ℝ n (lowerRayCombo I c a) meridionalHalfPlane :=
  ContDiffOn.sum fun i _ ↦ contDiffOn_const.mul (contDiffOn_lowerRayGreen (a i))

theorem isAxisymmetricHarmonicOn_lowerRayCombo {ι : Type*} (I : Finset ι) (c a : ι → ℝ) :
    IsAxisymmetricHarmonicOn (lowerRayCombo I c a) meridionalHalfPlane :=
  IsAxisymmetricHarmonicOn.sum
    (fun i _ _ hp ↦ (contDiffOn_const.mul (contDiffOn_lowerRayGreen (a i))).contDiffAt
      (isOpen_meridionalHalfPlane.mem_nhds hp))
    (fun i _ ↦ (isAxisymmetricHarmonicOn_lowerRayGreen (a i)).smul (c i))

theorem hasDerivAt_lowerRayCombo_fst {ι : Type*} (I : Finset ι) (c a : ι → ℝ)
    {ρ z : ℝ} (hρ : 0 < ρ) :
    HasDerivAt (fun s ↦ lowerRayCombo I c a (s, z))
      (∑ i ∈ I, c i * partialRho (lowerRayGreen (a i)) (ρ, z)) ρ := by
  refine (hasDerivAt_finset_sum I fun i _ ↦ ?_).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun s ↦ (lowerRayCombo_def I c a (s, z)).symm)
  rw [partialRho_def, (hasDerivAt_lowerRayGreen_fst (a := a i) (z := z) hρ).deriv]
  exact (hasDerivAt_lowerRayGreen_fst (a := a i) (z := z) hρ).const_mul (c i)

theorem hasDerivAt_lowerRayCombo_snd {ι : Type*} (I : Finset ι) (c a : ι → ℝ)
    {ρ z : ℝ} (hρ : 0 < ρ) :
    HasDerivAt (fun s ↦ lowerRayCombo I c a (ρ, s))
      (∑ i ∈ I, c i * partialZ (lowerRayGreen (a i)) (ρ, z)) z := by
  refine (hasDerivAt_finset_sum I fun i _ ↦ ?_).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun s ↦ (lowerRayCombo_def I c a (ρ, s)).symm)
  rw [partialZ_def, (hasDerivAt_lowerRayGreen_snd (a := a i) (z := z) hρ).deriv]
  exact (hasDerivAt_lowerRayGreen_snd (a := a i) (z := z) hρ).const_mul (c i)

theorem partialRho_lowerRayCombo {ι : Type*} (I : Finset ι) (c a : ι → ℝ)
    {p : ℝ × ℝ} (hp : 0 < p.1) :
    partialRho (lowerRayCombo I c a) p =
      ∑ i ∈ I, c i * partialRho (lowerRayGreen (a i)) p := by
  rcases p with ⟨ρ, z⟩; rw [partialRho_def, (hasDerivAt_lowerRayCombo_fst I c a hp).deriv]

theorem partialZ_lowerRayCombo {ι : Type*} (I : Finset ι) (c a : ι → ℝ)
    {p : ℝ × ℝ} (hp : 0 < p.1) :
    partialZ (lowerRayCombo I c a) p =
      ∑ i ∈ I, c i * partialZ (lowerRayGreen (a i)) p := by
  rcases p with ⟨ρ, z⟩; rw [partialZ_def, (hasDerivAt_lowerRayCombo_snd I c a hp).deriv]

/-- Bilinear expansion of `quadFieldFst` on two `lowerRayCombo` potentials. -/
theorem quadFieldFst_lowerRayCombo {ι₁ ι₂ : Type*} (I : Finset ι₁) (J : Finset ι₂)
    (c a : ι₁ → ℝ) (d b : ι₂ → ℝ) {p : ℝ × ℝ} (hp : 0 < p.1) :
    quadFieldFst (lowerRayCombo I c a) (lowerRayCombo J d b) p =
      (1 / 2) * (∑ j ∈ J, d j) * partialRho (lowerRayCombo I c a) p +
        (1 / 2) * (∑ i ∈ I, c i) * partialRho (lowerRayCombo J d b) p -
        ∑ i ∈ I, ∑ j ∈ J, c i * d j * partialRho (rayPairQuad (a i) (b j)) p := by
  rw [quadFieldFst_def, partialRho_lowerRayCombo I c a hp, partialRho_lowerRayCombo J d b hp,
    partialZ_lowerRayCombo I c a hp, partialZ_lowerRayCombo J d b hp]
  have h1 : (p.1 / 2) * ((∑ i ∈ I, c i * partialRho (lowerRayGreen (a i)) p) *
      (∑ j ∈ J, d j * partialRho (lowerRayGreen (b j)) p) -
      (∑ i ∈ I, c i * partialZ (lowerRayGreen (a i)) p) *
      (∑ j ∈ J, d j * partialZ (lowerRayGreen (b j)) p)) =
      ∑ i ∈ I, ∑ j ∈ J, c i * d j * quadFieldFst (lowerRayGreen (a i)) (lowerRayGreen (b j)) p := by
    rw [Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [quadFieldFst_def]; ring
  rw [h1]
  have h2 : ∀ i ∈ I, ∀ j ∈ J,
      c i * d j * quadFieldFst (lowerRayGreen (a i)) (lowerRayGreen (b j)) p =
        (1 / 2) * d j * (c i * partialRho (lowerRayGreen (a i)) p) +
          (1 / 2) * c i * (d j * partialRho (lowerRayGreen (b j)) p) -
          c i * d j * partialRho (rayPairQuad (a i) (b j)) p := fun i _ j _ ↦ by
    rw [quadFieldFst_lowerRayGreen_eq hp]; ring
  have h3 : ∑ i ∈ I, ∑ j ∈ J,
      c i * d j * quadFieldFst (lowerRayGreen (a i)) (lowerRayGreen (b j)) p =
      ∑ i ∈ I, ∑ j ∈ J, ((1 / 2) * d j * (c i * partialRho (lowerRayGreen (a i)) p) +
        (1 / 2) * c i * (d j * partialRho (lowerRayGreen (b j)) p) -
        c i * d j * partialRho (rayPairQuad (a i) (b j)) p) :=
    Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j hj ↦ h2 i hi j hj
  rw [h3, sum_sum_add_sub, sum_sum_half_fst, sum_sum_half_snd]

/-- Bilinear expansion of `quadFieldSnd` on two `lowerRayCombo` potentials. -/
theorem quadFieldSnd_lowerRayCombo {ι₁ ι₂ : Type*} (I : Finset ι₁) (J : Finset ι₂)
    (c a : ι₁ → ℝ) (d b : ι₂ → ℝ) {p : ℝ × ℝ} (hp : 0 < p.1) :
    quadFieldSnd (lowerRayCombo I c a) (lowerRayCombo J d b) p =
      (1 / 2) * (∑ j ∈ J, d j) * partialZ (lowerRayCombo I c a) p +
        (1 / 2) * (∑ i ∈ I, c i) * partialZ (lowerRayCombo J d b) p -
        ∑ i ∈ I, ∑ j ∈ J, c i * d j * partialZ (rayPairQuad (a i) (b j)) p := by
  rw [quadFieldSnd_def, partialRho_lowerRayCombo I c a hp, partialRho_lowerRayCombo J d b hp,
    partialZ_lowerRayCombo I c a hp, partialZ_lowerRayCombo J d b hp]
  have h1 : (p.1 / 2) * ((∑ i ∈ I, c i * partialRho (lowerRayGreen (a i)) p) *
      (∑ j ∈ J, d j * partialZ (lowerRayGreen (b j)) p) +
      (∑ i ∈ I, c i * partialZ (lowerRayGreen (a i)) p) *
      (∑ j ∈ J, d j * partialRho (lowerRayGreen (b j)) p)) =
      ∑ i ∈ I, ∑ j ∈ J, c i * d j * quadFieldSnd (lowerRayGreen (a i)) (lowerRayGreen (b j)) p := by
    rw [Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [quadFieldSnd_def]; ring
  rw [h1]
  have h2 : ∀ i ∈ I, ∀ j ∈ J,
      c i * d j * quadFieldSnd (lowerRayGreen (a i)) (lowerRayGreen (b j)) p =
        (1 / 2) * d j * (c i * partialZ (lowerRayGreen (a i)) p) +
          (1 / 2) * c i * (d j * partialZ (lowerRayGreen (b j)) p) -
          c i * d j * partialZ (rayPairQuad (a i) (b j)) p := fun i _ j _ ↦ by
    rw [quadFieldSnd_lowerRayGreen_eq hp]; ring
  have h3 : ∑ i ∈ I, ∑ j ∈ J,
      c i * d j * quadFieldSnd (lowerRayGreen (a i)) (lowerRayGreen (b j)) p =
      ∑ i ∈ I, ∑ j ∈ J, ((1 / 2) * d j * (c i * partialZ (lowerRayGreen (a i)) p) +
        (1 / 2) * c i * (d j * partialZ (lowerRayGreen (b j)) p) -
        c i * d j * partialZ (rayPairQuad (a i) (b j)) p) :=
    Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j hj ↦ h2 i hi j hj
  rw [h3, sum_sum_add_sub, sum_sum_half_fst, sum_sum_half_snd]

private theorem symmetric_log_sum_eq_zero {ι : Type*} (I : Finset ι) (c : ι → ℝ) (f : ι → ℝ)
    (hc : ∑ i ∈ I, c i = 0) :
    ∑ i ∈ I, ∑ j ∈ I, c i * c j * ((1 / 2) * (f i + f j)) = 0 := by
  have h1 : ∀ i ∈ I, ∑ j ∈ I, c i * c j * ((1 / 2) * (f i + f j)) =
      (1 / 2) * c i * f i * (∑ j ∈ I, c j) + (1 / 2) * c i * (∑ j ∈ I, c j * f j) := by
    intro i _
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib]
  have h2 : ∑ i ∈ I, (1 / 2) * c i * f i * (∑ j ∈ I, c j) = 0 := by simp [hc]
  rw [h2, sum_half_mul_const I c (∑ j ∈ I, c j * f j), hc]; ring

/-- Potential $u(\rho, z) = 2 \log \rho + \sum_{i \in I} c_i G_{\{z < a_i\}}(\rho, z)$ of a
4D multi-rod superposition. -/
noncomputable def wp4RayComboU {ι : Type*} (I : Finset ι) (c a : ι → ℝ) (p : ℝ × ℝ) : ℝ :=
  zAxisGreen p + lowerRayCombo I c a p

theorem wp4RayComboU_def {ι : Type*} (I : Finset ι) (c a : ι → ℝ) (p : ℝ × ℝ) :
    wp4RayComboU I c a p = zAxisGreen p + lowerRayCombo I c a p := by rfl

/-- Exact conformal factor $\alpha(\rho, z) = \frac{1}{2} \bar{u}(\rho, z) - \frac{1}{2}
\sum_{i, j \in I} c_i c_j \Phi(a_i, a_j)(\rho, z)$ of a 4D multi-rod superposition with balanced
total ray weight $\sum_{i \in I} c_i = 0$. -/
noncomputable def wp4RayComboAlpha {ι : Type*} (I : Finset ι) (c a : ι → ℝ) (p : ℝ × ℝ) : ℝ :=
  (1 / 2) * lowerRayCombo I c a p -
    (1 / 2) * ∑ i ∈ I, ∑ j ∈ I, c i * c j * rayPairQuad (a i) (a j) p

theorem wp4RayComboAlpha_def {ι : Type*} (I : Finset ι) (c a : ι → ℝ) (p : ℝ × ℝ) :
    wp4RayComboAlpha I c a p =
      (1 / 2) * lowerRayCombo I c a p -
        (1 / 2) * ∑ i ∈ I, ∑ j ∈ I, c i * c j * rayPairQuad (a i) (a j) p := by rfl

theorem contDiffOn_wp4RayComboU {ι : Type*} (I : Finset ι) (c a : ι → ℝ) {n : ℕ∞ω} :
    ContDiffOn ℝ n (wp4RayComboU I c a) meridionalHalfPlane :=
  contDiffOn_zAxisGreen.add (contDiffOn_lowerRayCombo I c a)

theorem contDiffOn_wp4RayComboAlpha {ι : Type*} (I : Finset ι) (c a : ι → ℝ) {n : ℕ∞ω} :
    ContDiffOn ℝ n (wp4RayComboAlpha I c a) meridionalHalfPlane :=
  (contDiffOn_const.mul (contDiffOn_lowerRayCombo I c a)).sub
    (contDiffOn_const.mul (ContDiffOn.sum fun i _ ↦
      ContDiffOn.sum fun j _ ↦ contDiffOn_const.mul (contDiffOn_rayPairQuad (a i) (a j))))

theorem isAxisymmetricHarmonicOn_wp4RayComboU {ι : Type*} (I : Finset ι) (c a : ι → ℝ) :
    IsAxisymmetricHarmonicOn (wp4RayComboU I c a) meridionalHalfPlane :=
  isAxisymmetricHarmonicOn_zAxisGreen.add
    (fun _ hp ↦ contDiffOn_zAxisGreen.contDiffAt (isOpen_meridionalHalfPlane.mem_nhds hp))
    (fun _ hp ↦ (contDiffOn_lowerRayCombo I c a).contDiffAt
      (isOpen_meridionalHalfPlane.mem_nhds hp))
    (isAxisymmetricHarmonicOn_lowerRayCombo I c a)

/-- Exact radial 4D quadrature identity for `wp4RayComboAlpha` when $\sum_{i \in I} c_i = 0$. -/
theorem partialRho_wp4RayComboAlpha_sub_half {ι : Type*} (I : Finset ι) (c a : ι → ℝ)
    (hc : ∑ i ∈ I, c i = 0) {p : ℝ × ℝ} (hp : 0 < p.1) :
    partialRho (fun q ↦ wp4RayComboAlpha I c a q - (1 / 2) * lowerRayCombo I c a q) p =
      (1 / 2) * quadFieldFst (lowerRayCombo I c a) (lowerRayCombo I c a) p := by
  rcases p with ⟨ρ, z⟩; simp only at hp
  have hd : HasDerivAt
      (fun s ↦ wp4RayComboAlpha I c a (s, z) - (1 / 2) * lowerRayCombo I c a (s, z))
      (-(1 / 2) * ∑ i ∈ I, ∑ j ∈ I,
        c i * c j * partialRho (rayPairQuad (a i) (a j)) (ρ, z)) ρ := by
    have h_inner : HasDerivAt
        (fun s ↦ -(1 / 2) * ∑ i ∈ I, ∑ j ∈ I, c i * c j * rayPairQuad (a i) (a j) (s, z))
        (-(1 / 2) * ∑ i ∈ I, ∑ j ∈ I,
          c i * c j * partialRho (rayPairQuad (a i) (a j)) (ρ, z)) ρ := by
      refine (hasDerivAt_finset_sum I fun i _ ↦ hasDerivAt_finset_sum I fun j _ ↦ ?_).const_mul
        (-(1 / 2 : ℝ))
      rw [partialRho_def, (hasDerivAt_rayPairQuad_fst (a := a i) (b := a j) (z := z) hp).deriv]
      exact (hasDerivAt_rayPairQuad_fst (a := a i) (b := a j) (z := z) hp).const_mul (c i * c j)
    exact h_inner.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ by
      dsimp only; rw [wp4RayComboAlpha_def]; ring)
  rw [partialRho_def, hd.deriv, quadFieldFst_lowerRayCombo I I c a c a hp, hc]; ring

/-- Exact axial 4D quadrature identity for `wp4RayComboAlpha` when $\sum_{i \in I} c_i = 0$. -/
theorem partialZ_wp4RayComboAlpha_sub_half {ι : Type*} (I : Finset ι) (c a : ι → ℝ)
    (hc : ∑ i ∈ I, c i = 0) {p : ℝ × ℝ} (hp : 0 < p.1) :
    partialZ (fun q ↦ wp4RayComboAlpha I c a q - (1 / 2) * lowerRayCombo I c a q) p =
      (1 / 2) * quadFieldSnd (lowerRayCombo I c a) (lowerRayCombo I c a) p := by
  rcases p with ⟨ρ, z⟩; simp only at hp
  have hd : HasDerivAt
      (fun s ↦ wp4RayComboAlpha I c a (ρ, s) - (1 / 2) * lowerRayCombo I c a (ρ, s))
      (-(1 / 2) * ∑ i ∈ I, ∑ j ∈ I,
        c i * c j * partialZ (rayPairQuad (a i) (a j)) (ρ, z)) z := by
    have h_inner : HasDerivAt
        (fun s ↦ -(1 / 2) * ∑ i ∈ I, ∑ j ∈ I, c i * c j * rayPairQuad (a i) (a j) (ρ, s))
        (-(1 / 2) * ∑ i ∈ I, ∑ j ∈ I,
          c i * c j * partialZ (rayPairQuad (a i) (a j)) (ρ, z)) z := by
      refine (hasDerivAt_finset_sum I fun i _ ↦ hasDerivAt_finset_sum I fun j _ ↦ ?_).const_mul
        (-(1 / 2 : ℝ))
      rw [partialZ_def, (hasDerivAt_rayPairQuad_snd (a := a i) (b := a j) (z := z) hp).deriv]
      exact (hasDerivAt_rayPairQuad_snd (a := a i) (b := a j) (z := z) hp).const_mul (c i * c j)
    exact h_inner.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ by
      dsimp only; rw [wp4RayComboAlpha_def]; ring)
  rw [partialZ_def, hd.deriv, quadFieldSnd_lowerRayCombo I I c a c a hp, hc]; ring

/-- Vanishing of the 4D logarithmic angle defect on the semi-infinite north axis rod
($z > a_i$ for all $i \in I$) when $\sum_{i \in I} c_i = 0$. -/
theorem tendsto_wp4RayCombo_defect_north {ι : Type*} (I : Finset ι) (c a : ι → ℝ)
    (hc : ∑ i ∈ I, c i = 0) {z : ℝ} (hz : ∀ i ∈ I, a i < z) :
    Tendsto (fun ρ ↦ Real.log ρ + wp4RayComboAlpha I c a (ρ, z) -
      (1 / 2) * wp4RayComboU I c a (ρ, z)) (𝓝[>] 0) (𝓝 0) := by
  have h_sum : Tendsto
      (fun ρ ↦ -(1 / 2) * ∑ i ∈ I, ∑ j ∈ I, c i * c j * rayPairQuad (a i) (a j) (ρ, z))
      (𝓝[>] 0)
      (𝓝 (-(1 / 2) * ∑ i ∈ I, ∑ j ∈ I,
        c i * c j * ((1 / 2) * (Real.log (z - a i) + Real.log (z - a j))))) := by
    refine tendsto_const_nhds.mul (tendsto_finset_sum I fun i hi ↦
      tendsto_finset_sum I fun j hj ↦ tendsto_const_nhds.mul ?_)
    have ht := tendsto_rayPairQuad_nhdsWithin_zero_of_gt_of_gt (hz i hi) (hz j hj)
    rwa [Real.log_mul (sub_pos.mpr (hz i hi)).ne' (sub_pos.mpr (hz j hj)).ne'] at ht
  rw [symmetric_log_sum_eq_zero I c (fun i ↦ Real.log (z - a i)) hc, mul_zero] at h_sum
  refine h_sum.congr' (Filter.Eventually.of_forall fun ρ ↦ ?_)
  dsimp only; rw [wp4RayComboAlpha_def, wp4RayComboU_def, zAxisGreen_apply]; ring

/-- Vanishing of the 4D logarithmic angle defect on the semi-infinite south axis rod
($z < a_i$ for all $i \in I$) when $\sum_{i \in I} c_i = 0$. -/
theorem tendsto_wp4RayCombo_defect_south {ι : Type*} (I : Finset ι) (c a : ι → ℝ)
    (hc : ∑ i ∈ I, c i = 0) {z : ℝ} (hz : ∀ i ∈ I, z < a i) :
    Tendsto (fun ρ ↦ Real.log ρ + wp4RayComboAlpha I c a (ρ, z) -
      (1 / 2) * wp4RayComboU I c a (ρ, z)) (𝓝[>] 0) (𝓝 0) := by
  have h_sum : Tendsto
      (fun ρ ↦ -(1 / 2) * ∑ i ∈ I, ∑ j ∈ I, c i * c j * rayPairQuad (a i) (a j) (ρ, z))
      (𝓝[>] 0)
      (𝓝 (-(1 / 2) * ∑ i ∈ I, ∑ j ∈ I,
        c i * c j * ((1 / 2) * (Real.log (a i - z) + Real.log (a j - z))))) := by
    refine tendsto_const_nhds.mul (tendsto_finset_sum I fun i hi ↦
      tendsto_finset_sum I fun j hj ↦ tendsto_const_nhds.mul ?_)
    have ht := tendsto_rayPairQuad_nhdsWithin_zero_of_lt_of_lt (hz i hi) (hz j hj)
    rwa [Real.log_mul (sub_pos.mpr (hz i hi)).ne' (sub_pos.mpr (hz j hj)).ne'] at ht
  rw [symmetric_log_sum_eq_zero I c (fun i ↦ Real.log (a i - z)) hc, mul_zero] at h_sum
  refine h_sum.congr' (Filter.Eventually.of_forall fun ρ ↦ ?_)
  dsimp only; rw [wp4RayComboAlpha_def, wp4RayComboU_def, zAxisGreen_apply]; ring

/-- Potential $u(\rho, z) = 2 \log \rho + \sum_{i \in I} p_i G_{\{z < a_i\}}(\rho, z)$ of an
asymptotically flat 5D bi-axisymmetric multi-rod superposition (with $\sum_{i \in I} p_i = -1$). -/
noncomputable def wp5RayComboU {ι₁ : Type*} (I : Finset ι₁) (pw a : ι₁ → ℝ) (p : ℝ × ℝ) : ℝ :=
  zAxisGreen p + lowerRayCombo I pw a p

theorem wp5RayComboU_def {ι₁ : Type*} (I : Finset ι₁) (pw a : ι₁ → ℝ) (p : ℝ × ℝ) :
    wp5RayComboU I pw a p = zAxisGreen p + lowerRayCombo I pw a p := by rfl

/-- Potential $v(\rho, z) = \sum_{j \in J} q_j G_{\{z < c_j\}}(\rho, z)$ of an asymptotically flat
5D bi-axisymmetric multi-rod superposition (with $\sum_{j \in J} q_j = 1$). -/
noncomputable def wp5RayComboV {ι₂ : Type*} (J : Finset ι₂) (qw c : ι₂ → ℝ) (p : ℝ × ℝ) : ℝ :=
  lowerRayCombo J qw c p

theorem wp5RayComboV_def {ι₂ : Type*} (J : Finset ι₂) (qw c : ι₂ → ℝ) (p : ℝ × ℝ) :
    wp5RayComboV J qw c p = lowerRayCombo J qw c p := by rfl

/-- Exact conformal factor $\alpha(\rho, z)$ of an asymptotically flat 5D bi-axisymmetric multi-rod
superposition with $\sum_{i \in I} p_i = -1$ and $\sum_{j \in J} q_j = 1$, normalized so both
semi-infinite axis rods have zero logarithmic angle defect. -/
noncomputable def wp5RayComboAlpha {ι₁ ι₂ : Type*} (I : Finset ι₁) (J : Finset ι₂)
    (pw a : ι₁ → ℝ) (qw c : ι₂ → ℝ) (p : ℝ × ℝ) : ℝ :=
  (1 / 4) * (lowerRayCombo I pw a p + lowerRayCombo J qw c p) -
    (1 / 2) * ((∑ i ∈ I, ∑ i' ∈ I, pw i * pw i' * rayPairQuad (a i) (a i') p) +
      (∑ j ∈ J, ∑ j' ∈ J, qw j * qw j' * rayPairQuad (c j) (c j') p) +
      (∑ i ∈ I, ∑ j ∈ J, pw i * qw j * rayPairQuad (a i) (c j) p)) -
    (1 / 2) * Real.log 2

theorem wp5RayComboAlpha_def {ι₁ ι₂ : Type*} (I : Finset ι₁) (J : Finset ι₂)
    (pw a : ι₁ → ℝ) (qw c : ι₂ → ℝ) (p : ℝ × ℝ) :
    wp5RayComboAlpha I J pw a qw c p =
      (1 / 4) * (lowerRayCombo I pw a p + lowerRayCombo J qw c p) -
        (1 / 2) * ((∑ i ∈ I, ∑ i' ∈ I, pw i * pw i' * rayPairQuad (a i) (a i') p) +
          (∑ j ∈ J, ∑ j' ∈ J, qw j * qw j' * rayPairQuad (c j) (c j') p) +
          (∑ i ∈ I, ∑ j ∈ J, pw i * qw j * rayPairQuad (a i) (c j) p)) -
        (1 / 2) * Real.log 2 := by rfl

theorem contDiffOn_wp5RayComboU {ι₁ : Type*} (I : Finset ι₁) (pw a : ι₁ → ℝ) {n : ℕ∞ω} :
    ContDiffOn ℝ n (wp5RayComboU I pw a) meridionalHalfPlane :=
  contDiffOn_zAxisGreen.add (contDiffOn_lowerRayCombo I pw a)

theorem contDiffOn_wp5RayComboV {ι₂ : Type*} (J : Finset ι₂) (qw c : ι₂ → ℝ) {n : ℕ∞ω} :
    ContDiffOn ℝ n (wp5RayComboV J qw c) meridionalHalfPlane :=
  contDiffOn_lowerRayCombo J qw c

theorem contDiffOn_wp5RayComboAlpha {ι₁ ι₂ : Type*} (I : Finset ι₁) (J : Finset ι₂)
    (pw a : ι₁ → ℝ) (qw c : ι₂ → ℝ) {n : ℕ∞ω} :
    ContDiffOn ℝ n (wp5RayComboAlpha I J pw a qw c) meridionalHalfPlane :=
  ((contDiffOn_const.mul ((contDiffOn_lowerRayCombo I pw a).add
      (contDiffOn_lowerRayCombo J qw c))).sub
    (contDiffOn_const.mul
      (((ContDiffOn.sum fun i _ ↦ ContDiffOn.sum fun i' _ ↦
          contDiffOn_const.mul (contDiffOn_rayPairQuad (a i) (a i'))).add
        (ContDiffOn.sum fun j _ ↦ ContDiffOn.sum fun j' _ ↦
          contDiffOn_const.mul (contDiffOn_rayPairQuad (c j) (c j')))).add
        (ContDiffOn.sum fun i _ ↦ ContDiffOn.sum fun j _ ↦
          contDiffOn_const.mul (contDiffOn_rayPairQuad (a i) (c j)))))).sub contDiffOn_const

theorem isAxisymmetricHarmonicOn_wp5RayComboU {ι₁ : Type*} (I : Finset ι₁) (pw a : ι₁ → ℝ) :
    IsAxisymmetricHarmonicOn (wp5RayComboU I pw a) meridionalHalfPlane :=
  isAxisymmetricHarmonicOn_wp4RayComboU I pw a

theorem isAxisymmetricHarmonicOn_wp5RayComboV {ι₂ : Type*} (J : Finset ι₂) (qw c : ι₂ → ℝ) :
    IsAxisymmetricHarmonicOn (wp5RayComboV J qw c) meridionalHalfPlane :=
  isAxisymmetricHarmonicOn_lowerRayCombo J qw c

/-- Exact radial 5D quadrature identity for `wp5RayComboAlpha` when $\sum p_i = -1$ and
$\sum q_j = 1$. -/
theorem partialRho_wp5RayComboAlpha_eq {ι₁ ι₂ : Type*} (I : Finset ι₁) (J : Finset ι₂)
    (pw a : ι₁ → ℝ) (qw c : ι₂ → ℝ) (hpw : ∑ i ∈ I, pw i = -1) (hqw : ∑ j ∈ J, qw j = 1)
    {p : ℝ × ℝ} (hp : 0 < p.1) :
    partialRho (wp5RayComboAlpha I J pw a qw c) p =
      (p.1 / 4) *
        (partialRho (wp5RayComboU I pw a) p ^ 2 - partialZ (wp5RayComboU I pw a) p ^ 2 +
          partialRho (wp5RayComboV J qw c) p ^ 2 - partialZ (wp5RayComboV J qw c) p ^ 2 +
          partialRho (wp5RayComboU I pw a) p * partialRho (wp5RayComboV J qw c) p -
          partialZ (wp5RayComboU I pw a) p * partialZ (wp5RayComboV J qw c) p -
          (2 / p.1) *
            (partialRho (wp5RayComboU I pw a) p + partialRho (wp5RayComboV J qw c) p)) := by
  rcases p with ⟨ρ, z⟩; simp only at hp
  set A := lowerRayCombo I pw a
  set B := lowerRayCombo J qw c
  have hd_u_r : partialRho (wp5RayComboU I pw a) (ρ, z) = 2 / ρ + partialRho A (ρ, z) := by
    have hz_r : HasDerivAt (fun s ↦ zAxisGreen (s, z)) (2 / ρ) ρ := by
      simpa [zAxisGreen_apply, div_eq_mul_inv] using (Real.hasDerivAt_log hp.ne').const_mul 2
    have hA_r := hasDerivAt_lowerRayCombo_fst I pw a (z := z) hp
    rw [← partialRho_lowerRayCombo I pw a (p := (ρ, z)) hp] at hA_r
    rw [partialRho_def]
    exact ((hz_r.fun_add hA_r).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ (wp5RayComboU_def I pw a (s, z)).symm)).deriv
  have hd_u_z : partialZ (wp5RayComboU I pw a) (ρ, z) = partialZ A (ρ, z) := by
    have hA_z := hasDerivAt_lowerRayCombo_snd I pw a (z := z) hp
    rw [← partialZ_lowerRayCombo I pw a (p := (ρ, z)) hp] at hA_z
    rw [partialZ_def]
    have hc_z : HasDerivAt (fun s ↦ zAxisGreen (ρ, s)) 0 z := by
      simpa [zAxisGreen_apply] using hasDerivAt_const z (2 * Real.log ρ)
    have h0 := (hc_z.fun_add hA_z).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ (wp5RayComboU_def I pw a (ρ, s)).symm)
    rw [zero_add] at h0; exact h0.deriv
  have hd_α : HasDerivAt (fun s ↦ wp5RayComboAlpha I J pw a qw c (s, z))
      ((1 / 4) * (partialRho A (ρ, z) + partialRho B (ρ, z)) -
        (1 / 2) *
          ((∑ i ∈ I, ∑ i' ∈ I, pw i * pw i' * partialRho (rayPairQuad (a i) (a i')) (ρ, z)) +
            (∑ j ∈ J, ∑ j' ∈ J, qw j * qw j' * partialRho (rayPairQuad (c j) (c j')) (ρ, z)) +
            (∑ i ∈ I, ∑ j ∈ J, pw i * qw j * partialRho (rayPairQuad (a i) (c j)) (ρ, z)))) ρ := by
    have hA_r := hasDerivAt_lowerRayCombo_fst I pw a (z := z) hp
    rw [← partialRho_lowerRayCombo I pw a (p := (ρ, z)) hp] at hA_r
    have hB_r := hasDerivAt_lowerRayCombo_fst J qw c (z := z) hp
    rw [← partialRho_lowerRayCombo J qw c (p := (ρ, z)) hp] at hB_r
    have hQ1 : HasDerivAt
        (fun s ↦ ∑ i ∈ I, ∑ i' ∈ I, pw i * pw i' * rayPairQuad (a i) (a i') (s, z))
        (∑ i ∈ I, ∑ i' ∈ I, pw i * pw i' * partialRho (rayPairQuad (a i) (a i')) (ρ, z)) ρ :=
      hasDerivAt_finset_sum I fun i _ ↦ hasDerivAt_finset_sum I fun i' _ ↦ by
        rw [partialRho_def, (hasDerivAt_rayPairQuad_fst (a := a i) (b := a i') (z := z) hp).deriv]
        exact (hasDerivAt_rayPairQuad_fst (a := a i) (b := a i') (z := z) hp).const_mul
          (pw i * pw i')
    have hQ2 : HasDerivAt
        (fun s ↦ ∑ j ∈ J, ∑ j' ∈ J, qw j * qw j' * rayPairQuad (c j) (c j') (s, z))
        (∑ j ∈ J, ∑ j' ∈ J, qw j * qw j' * partialRho (rayPairQuad (c j) (c j')) (ρ, z)) ρ :=
      hasDerivAt_finset_sum J fun j _ ↦ hasDerivAt_finset_sum J fun j' _ ↦ by
        rw [partialRho_def, (hasDerivAt_rayPairQuad_fst (a := c j) (b := c j') (z := z) hp).deriv]
        exact (hasDerivAt_rayPairQuad_fst (a := c j) (b := c j') (z := z) hp).const_mul
          (qw j * qw j')
    have hQ3 : HasDerivAt
        (fun s ↦ ∑ i ∈ I, ∑ j ∈ J, pw i * qw j * rayPairQuad (a i) (c j) (s, z))
        (∑ i ∈ I, ∑ j ∈ J, pw i * qw j * partialRho (rayPairQuad (a i) (c j)) (ρ, z)) ρ :=
      hasDerivAt_finset_sum I fun i _ ↦ hasDerivAt_finset_sum J fun j _ ↦ by
        rw [partialRho_def, (hasDerivAt_rayPairQuad_fst (a := a i) (b := c j) (z := z) hp).deriv]
        exact (hasDerivAt_rayPairQuad_fst (a := a i) (b := c j) (z := z) hp).const_mul (pw i * qw j)
    have h_raw := ((((hA_r.fun_add hB_r).const_mul (1 / 4 : ℝ)).fun_sub
      (((hQ1.fun_add hQ2).fun_add hQ3).const_mul (1 / 2 : ℝ))).sub_const ((1 / 2 : ℝ) * Real.log 2))
    exact h_raw.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ (wp5RayComboAlpha_def I J pw a qw c (s, z)).symm)
  have hAA := quadFieldFst_lowerRayCombo I I pw a pw a (p := (ρ, z)) hp
  have hBB := quadFieldFst_lowerRayCombo J J qw c qw c (p := (ρ, z)) hp
  have hAB := quadFieldFst_lowerRayCombo I J pw a qw c (p := (ρ, z)) hp
  rw [hpw] at hAA hAB; rw [hqw] at hBB hAB
  have hv_r : partialRho (wp5RayComboV J qw c) (ρ, z) = partialRho B (ρ, z) :=
    congrArg (fun f ↦ partialRho f (ρ, z)) (funext (wp5RayComboV_def J qw c))
  have hv_z : partialZ (wp5RayComboV J qw c) (ρ, z) = partialZ B (ρ, z) :=
    congrArg (fun f ↦ partialZ f (ρ, z)) (funext (wp5RayComboV_def J qw c))
  rw [partialRho_def (wp5RayComboAlpha I J pw a qw c), hd_α.deriv, hd_u_r, hd_u_z, hv_r, hv_z]
  have hrhs : ((ρ, z).1 / 4) * ((2 / ρ + partialRho A (ρ, z)) ^ 2 - partialZ A (ρ, z) ^ 2 +
      partialRho B (ρ, z) ^ 2 - partialZ B (ρ, z) ^ 2 +
      (2 / ρ + partialRho A (ρ, z)) * partialRho B (ρ, z) -
      partialZ A (ρ, z) * partialZ B (ρ, z) -
      (2 / (ρ, z).1) * ((2 / ρ + partialRho A (ρ, z)) + partialRho B (ρ, z))) =
    (1 / 2) * partialRho A (ρ, z) + (1 / 2) * quadFieldFst A A (ρ, z) +
      (1 / 2) * quadFieldFst B B (ρ, z) + (1 / 2) * quadFieldFst A B (ρ, z) := by
    rw [quadFieldFst_def, quadFieldFst_def, quadFieldFst_def]
    dsimp only; field_simp [hp.ne']; ring
  rw [hrhs]; linarith

/-- Exact axial 5D quadrature identity for `wp5RayComboAlpha` when $\sum p_i = -1$ and
$\sum q_j = 1$. -/
theorem partialZ_wp5RayComboAlpha_eq {ι₁ ι₂ : Type*} (I : Finset ι₁) (J : Finset ι₂)
    (pw a : ι₁ → ℝ) (qw c : ι₂ → ℝ) (hpw : ∑ i ∈ I, pw i = -1) (hqw : ∑ j ∈ J, qw j = 1)
    {p : ℝ × ℝ} (hp : 0 < p.1) :
    partialZ (wp5RayComboAlpha I J pw a qw c) p =
      (p.1 / 4) *
        (2 * partialRho (wp5RayComboU I pw a) p * partialZ (wp5RayComboU I pw a) p +
          2 * partialRho (wp5RayComboV J qw c) p * partialZ (wp5RayComboV J qw c) p +
          partialRho (wp5RayComboU I pw a) p * partialZ (wp5RayComboV J qw c) p +
          partialZ (wp5RayComboU I pw a) p * partialRho (wp5RayComboV J qw c) p -
          (2 / p.1) *
            (partialZ (wp5RayComboU I pw a) p + partialZ (wp5RayComboV J qw c) p)) := by
  rcases p with ⟨ρ, z⟩; simp only at hp
  set A := lowerRayCombo I pw a
  set B := lowerRayCombo J qw c
  have hd_u_r : partialRho (wp5RayComboU I pw a) (ρ, z) = 2 / ρ + partialRho A (ρ, z) := by
    have hz_r : HasDerivAt (fun s ↦ zAxisGreen (s, z)) (2 / ρ) ρ := by
      simpa [zAxisGreen_apply, div_eq_mul_inv] using (Real.hasDerivAt_log hp.ne').const_mul 2
    have hA_r := hasDerivAt_lowerRayCombo_fst I pw a (z := z) hp
    rw [← partialRho_lowerRayCombo I pw a (p := (ρ, z)) hp] at hA_r
    rw [partialRho_def]
    exact ((hz_r.fun_add hA_r).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ (wp5RayComboU_def I pw a (s, z)).symm)).deriv
  have hd_u_z : partialZ (wp5RayComboU I pw a) (ρ, z) = partialZ A (ρ, z) := by
    have hA_z := hasDerivAt_lowerRayCombo_snd I pw a (z := z) hp
    rw [← partialZ_lowerRayCombo I pw a (p := (ρ, z)) hp] at hA_z
    rw [partialZ_def]
    have hc_z : HasDerivAt (fun s ↦ zAxisGreen (ρ, s)) 0 z := by
      simpa [zAxisGreen_apply] using hasDerivAt_const z (2 * Real.log ρ)
    have h0 := (hc_z.fun_add hA_z).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ (wp5RayComboU_def I pw a (ρ, s)).symm)
    rw [zero_add] at h0; exact h0.deriv
  have hd_α : HasDerivAt (fun s ↦ wp5RayComboAlpha I J pw a qw c (ρ, s))
      ((1 / 4) * (partialZ A (ρ, z) + partialZ B (ρ, z)) -
        (1 / 2) *
          ((∑ i ∈ I, ∑ i' ∈ I, pw i * pw i' * partialZ (rayPairQuad (a i) (a i')) (ρ, z)) +
            (∑ j ∈ J, ∑ j' ∈ J, qw j * qw j' * partialZ (rayPairQuad (c j) (c j')) (ρ, z)) +
            (∑ i ∈ I, ∑ j ∈ J, pw i * qw j * partialZ (rayPairQuad (a i) (c j)) (ρ, z)))) z := by
    have hA_z := hasDerivAt_lowerRayCombo_snd I pw a (z := z) hp
    rw [← partialZ_lowerRayCombo I pw a (p := (ρ, z)) hp] at hA_z
    have hB_z := hasDerivAt_lowerRayCombo_snd J qw c (z := z) hp
    rw [← partialZ_lowerRayCombo J qw c (p := (ρ, z)) hp] at hB_z
    have hQ1 : HasDerivAt
        (fun s ↦ ∑ i ∈ I, ∑ i' ∈ I, pw i * pw i' * rayPairQuad (a i) (a i') (ρ, s))
        (∑ i ∈ I, ∑ i' ∈ I, pw i * pw i' * partialZ (rayPairQuad (a i) (a i')) (ρ, z)) z :=
      hasDerivAt_finset_sum I fun i _ ↦ hasDerivAt_finset_sum I fun i' _ ↦ by
        rw [partialZ_def, (hasDerivAt_rayPairQuad_snd (a := a i) (b := a i') (z := z) hp).deriv]
        exact (hasDerivAt_rayPairQuad_snd (a := a i) (b := a i') (z := z) hp).const_mul
          (pw i * pw i')
    have hQ2 : HasDerivAt
        (fun s ↦ ∑ j ∈ J, ∑ j' ∈ J, qw j * qw j' * rayPairQuad (c j) (c j') (ρ, s))
        (∑ j ∈ J, ∑ j' ∈ J, qw j * qw j' * partialZ (rayPairQuad (c j) (c j')) (ρ, z)) z :=
      hasDerivAt_finset_sum J fun j _ ↦ hasDerivAt_finset_sum J fun j' _ ↦ by
        rw [partialZ_def, (hasDerivAt_rayPairQuad_snd (a := c j) (b := c j') (z := z) hp).deriv]
        exact (hasDerivAt_rayPairQuad_snd (a := c j) (b := c j') (z := z) hp).const_mul
          (qw j * qw j')
    have hQ3 : HasDerivAt
        (fun s ↦ ∑ i ∈ I, ∑ j ∈ J, pw i * qw j * rayPairQuad (a i) (c j) (ρ, s))
        (∑ i ∈ I, ∑ j ∈ J, pw i * qw j * partialZ (rayPairQuad (a i) (c j)) (ρ, z)) z :=
      hasDerivAt_finset_sum I fun i _ ↦ hasDerivAt_finset_sum J fun j _ ↦ by
        rw [partialZ_def, (hasDerivAt_rayPairQuad_snd (a := a i) (b := c j) (z := z) hp).deriv]
        exact (hasDerivAt_rayPairQuad_snd (a := a i) (b := c j) (z := z) hp).const_mul (pw i * qw j)
    have h_raw := ((((hA_z.fun_add hB_z).const_mul (1 / 4 : ℝ)).fun_sub
      (((hQ1.fun_add hQ2).fun_add hQ3).const_mul (1 / 2 : ℝ))).sub_const ((1 / 2 : ℝ) * Real.log 2))
    exact h_raw.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ (wp5RayComboAlpha_def I J pw a qw c (ρ, s)).symm)
  have hAA := quadFieldSnd_lowerRayCombo I I pw a pw a (p := (ρ, z)) hp
  have hBB := quadFieldSnd_lowerRayCombo J J qw c qw c (p := (ρ, z)) hp
  have hAB := quadFieldSnd_lowerRayCombo I J pw a qw c (p := (ρ, z)) hp
  rw [hpw] at hAA hAB; rw [hqw] at hBB hAB
  have hv_r : partialRho (wp5RayComboV J qw c) (ρ, z) = partialRho B (ρ, z) :=
    congrArg (fun f ↦ partialRho f (ρ, z)) (funext (wp5RayComboV_def J qw c))
  have hv_z : partialZ (wp5RayComboV J qw c) (ρ, z) = partialZ B (ρ, z) :=
    congrArg (fun f ↦ partialZ f (ρ, z)) (funext (wp5RayComboV_def J qw c))
  rw [partialZ_def (wp5RayComboAlpha I J pw a qw c), hd_α.deriv, hd_u_r, hd_u_z, hv_r, hv_z]
  have hrhs : ((ρ, z).1 / 4) *
      (2 * (2 / ρ + partialRho A (ρ, z)) * partialZ A (ρ, z) +
        2 * partialRho B (ρ, z) * partialZ B (ρ, z) +
        (2 / ρ + partialRho A (ρ, z)) * partialZ B (ρ, z) +
        partialZ A (ρ, z) * partialRho B (ρ, z) -
        (2 / (ρ, z).1) * (partialZ A (ρ, z) + partialZ B (ρ, z))) =
    (1 / 2) * partialZ A (ρ, z) + (1 / 2) * quadFieldSnd A A (ρ, z) +
      (1 / 2) * quadFieldSnd B B (ρ, z) + (1 / 2) * quadFieldSnd A B (ρ, z) := by
    rw [quadFieldSnd_def, quadFieldSnd_def, quadFieldSnd_def]
    dsimp only; field_simp [hp.ne']; ring
  rw [hrhs]; linarith

private theorem wp5_defect_cancel {ι₁ ι₂ : Type*} (I : Finset ι₁) (J : Finset ι₂)
    (pw f : ι₁ → ℝ) (qw g : ι₂ → ℝ) (hpw : ∑ i ∈ I, pw i = -1) (hqw : ∑ j ∈ J, qw j = 1) :
    -(1 / 4) * (∑ i ∈ I, pw i * (Real.log 2 + f i)) +
      (1 / 4) * (∑ j ∈ J, qw j * (Real.log 2 + g j)) -
      (1 / 2) * ((∑ i ∈ I, ∑ i' ∈ I, pw i * pw i' * ((1 / 2) * (f i + f i'))) +
        (∑ j ∈ J, ∑ j' ∈ J, qw j * qw j' * ((1 / 2) * (g j + g j'))) +
        (∑ i ∈ I, ∑ j ∈ J, pw i * qw j * ((1 / 2) * (f i + g j)))) -
      (1 / 2) * Real.log 2 = 0 := by
  have hA : ∑ i ∈ I, pw i * (Real.log 2 + f i) =
      (∑ i ∈ I, pw i) * Real.log 2 + ∑ i ∈ I, pw i * f i := by
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hB : ∑ j ∈ J, qw j * (Real.log 2 + g j) =
      (∑ j ∈ J, qw j) * Real.log 2 + ∑ j ∈ J, qw j * g j := by
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hQ1 : ∑ i ∈ I, ∑ i' ∈ I, pw i * pw i' * ((1 / 2) * (f i + f i')) =
      (∑ i' ∈ I, pw i') * (∑ i ∈ I, pw i * f i) := by
    have h := fun i (_ : i ∈ I) ↦ (show ∑ i' ∈ I, pw i * pw i' * ((1 / 2) * (f i + f i')) =
        (1 / 2) * (pw i * f i) * (∑ i' ∈ I, pw i') + (1 / 2) * pw i * (∑ i' ∈ I, pw i' * f i') by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring)
    rw [Finset.sum_congr rfl h, Finset.sum_add_distrib,
      sum_half_mul_const I (fun i ↦ pw i * f i) (∑ i' ∈ I, pw i'),
      sum_half_mul_const I pw (∑ i' ∈ I, pw i' * f i')]; ring
  have hQ2 : ∑ j ∈ J, ∑ j' ∈ J, qw j * qw j' * ((1 / 2) * (g j + g j')) =
      (∑ j' ∈ J, qw j') * (∑ j ∈ J, qw j * g j) := by
    have h := fun j (_ : j ∈ J) ↦ (show ∑ j' ∈ J, qw j * qw j' * ((1 / 2) * (g j + g j')) =
        (1 / 2) * (qw j * g j) * (∑ j' ∈ J, qw j') + (1 / 2) * qw j * (∑ j' ∈ J, qw j' * g j') by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring)
    rw [Finset.sum_congr rfl h, Finset.sum_add_distrib,
      sum_half_mul_const J (fun j ↦ qw j * g j) (∑ j' ∈ J, qw j'),
      sum_half_mul_const J qw (∑ j' ∈ J, qw j' * g j')]; ring
  have hQ3 : ∑ i ∈ I, ∑ j ∈ J, pw i * qw j * ((1 / 2) * (f i + g j)) =
      (1 / 2) * (∑ j ∈ J, qw j) * (∑ i ∈ I, pw i * f i) +
        (1 / 2) * (∑ i ∈ I, pw i) * (∑ j ∈ J, qw j * g j) := by
    have h := fun i (_ : i ∈ I) ↦ (show ∑ j ∈ J, pw i * qw j * ((1 / 2) * (f i + g j)) =
        (1 / 2) * (pw i * f i) * (∑ j ∈ J, qw j) + (1 / 2) * pw i * (∑ j ∈ J, qw j * g j) by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring)
    rw [Finset.sum_congr rfl h, Finset.sum_add_distrib,
      sum_half_mul_const I (fun i ↦ pw i * f i) (∑ j ∈ J, qw j),
      sum_half_mul_const I pw (∑ j ∈ J, qw j * g j)]; ring
  rw [hA, hB, hQ1, hQ2, hQ3, hpw, hqw]; ring

/-- Vanishing of the 5D `(1, 0)` logarithmic angle defect on the semi-infinite north axis rod
($z > a_i, c_j$) when $\sum p_i = -1$ and $\sum q_j = 1$. -/
theorem tendsto_wp5RayCombo_defect_north {ι₁ ι₂ : Type*} (I : Finset ι₁) (J : Finset ι₂)
    (pw a : ι₁ → ℝ) (qw c : ι₂ → ℝ) (hpw : ∑ i ∈ I, pw i = -1) (hqw : ∑ j ∈ J, qw j = 1)
    {z : ℝ} (ha : ∀ i ∈ I, a i < z) (hc : ∀ j ∈ J, c j < z) :
    Tendsto (fun ρ ↦ Real.log ρ + wp5RayComboAlpha I J pw a qw c (ρ, z) -
      (1 / 2) * wp5RayComboU I pw a (ρ, z)) (𝓝[>] 0) (𝓝 0) := by
  set f := fun i ↦ Real.log (z - a i)
  set g := fun j ↦ Real.log (z - c j)
  have hA : Tendsto (fun ρ ↦ lowerRayCombo I pw a (ρ, z)) (𝓝[>] 0)
      (𝓝 (∑ i ∈ I, pw i * (Real.log 2 + f i))) :=
    (tendsto_finset_sum I fun i hi ↦ tendsto_const_nhds.mul <| by
      simpa [f, Real.log_mul two_ne_zero (sub_pos.mpr (ha i hi)).ne'] using
        tendsto_lowerRayGreen_nhdsWithin_zero_of_gt (ha i hi)).congr'
      (Filter.Eventually.of_forall fun ρ ↦ (lowerRayCombo_def I pw a (ρ, z)).symm)
  have hB : Tendsto (fun ρ ↦ lowerRayCombo J qw c (ρ, z)) (𝓝[>] 0)
      (𝓝 (∑ j ∈ J, qw j * (Real.log 2 + g j))) :=
    (tendsto_finset_sum J fun j hj ↦ tendsto_const_nhds.mul <| by
      simpa [g, Real.log_mul two_ne_zero (sub_pos.mpr (hc j hj)).ne'] using
        tendsto_lowerRayGreen_nhdsWithin_zero_of_gt (hc j hj)).congr'
      (Filter.Eventually.of_forall fun ρ ↦ (lowerRayCombo_def J qw c (ρ, z)).symm)
  have hQ1 : Tendsto
      (fun ρ ↦ ∑ i ∈ I, ∑ i' ∈ I, pw i * pw i' * rayPairQuad (a i) (a i') (ρ, z)) (𝓝[>] 0)
      (𝓝 (∑ i ∈ I, ∑ i' ∈ I, pw i * pw i' * ((1 / 2) * (f i + f i')))) :=
    tendsto_finset_sum I fun i hi ↦ tendsto_finset_sum I fun i' hi' ↦ tendsto_const_nhds.mul <| by
      simpa [f, Real.log_mul (sub_pos.mpr (ha i hi)).ne' (sub_pos.mpr (ha i' hi')).ne'] using
        tendsto_rayPairQuad_nhdsWithin_zero_of_gt_of_gt (ha i hi) (ha i' hi')
  have hQ2 : Tendsto
      (fun ρ ↦ ∑ j ∈ J, ∑ j' ∈ J, qw j * qw j' * rayPairQuad (c j) (c j') (ρ, z)) (𝓝[>] 0)
      (𝓝 (∑ j ∈ J, ∑ j' ∈ J, qw j * qw j' * ((1 / 2) * (g j + g j')))) :=
    tendsto_finset_sum J fun j hj ↦ tendsto_finset_sum J fun j' hj' ↦ tendsto_const_nhds.mul <| by
      simpa [g, Real.log_mul (sub_pos.mpr (hc j hj)).ne' (sub_pos.mpr (hc j' hj')).ne'] using
        tendsto_rayPairQuad_nhdsWithin_zero_of_gt_of_gt (hc j hj) (hc j' hj')
  have hQ3 : Tendsto
      (fun ρ ↦ ∑ i ∈ I, ∑ j ∈ J, pw i * qw j * rayPairQuad (a i) (c j) (ρ, z)) (𝓝[>] 0)
      (𝓝 (∑ i ∈ I, ∑ j ∈ J, pw i * qw j * ((1 / 2) * (f i + g j)))) :=
    tendsto_finset_sum I fun i hi ↦ tendsto_finset_sum J fun j hj ↦ tendsto_const_nhds.mul <| by
      simpa [f, g, Real.log_mul (sub_pos.mpr (ha i hi)).ne' (sub_pos.mpr (hc j hj)).ne'] using
        tendsto_rayPairQuad_nhdsWithin_zero_of_gt_of_gt (ha i hi) (hc j hj)
  have h_tot := ((((tendsto_const_nhds (x := -(1 / 4 : ℝ))).mul hA).add
    ((tendsto_const_nhds (x := (1 / 4 : ℝ))).mul hB)).sub
    ((tendsto_const_nhds (x := (1 / 2 : ℝ))).mul ((hQ1.add hQ2).add hQ3))).sub
    (tendsto_const_nhds (x := (1 / 2 : ℝ) * Real.log 2))
  rw [wp5_defect_cancel I J pw f qw g hpw hqw] at h_tot
  refine h_tot.congr' (Filter.Eventually.of_forall fun ρ ↦ ?_)
  dsimp only; rw [wp5RayComboAlpha_def, wp5RayComboU_def, zAxisGreen_apply]; ring

/-- Vanishing of the 5D `(0, 1)` logarithmic angle defect on the semi-infinite south axis rod
($z < a_i, c_j$) when $\sum p_i = -1$ and $\sum q_j = 1$. -/
theorem tendsto_wp5RayCombo_defect_south {ι₁ ι₂ : Type*} (I : Finset ι₁) (J : Finset ι₂)
    (pw a : ι₁ → ℝ) (qw c : ι₂ → ℝ) (hpw : ∑ i ∈ I, pw i = -1) (hqw : ∑ j ∈ J, qw j = 1)
    {z : ℝ} (ha : ∀ i ∈ I, z < a i) (hc : ∀ j ∈ J, z < c j) :
    Tendsto (fun ρ ↦ Real.log ρ + wp5RayComboAlpha I J pw a qw c (ρ, z) -
      (1 / 2) * wp5RayComboV J qw c (ρ, z)) (𝓝[>] 0) (𝓝 0) := by
  set f := fun i ↦ Real.log (a i - z)
  set g := fun j ↦ Real.log (c j - z)
  have hA : Tendsto (fun ρ ↦ ∑ i ∈ I, pw i * upperRayGreen (a i) (ρ, z)) (𝓝[>] 0)
      (𝓝 (∑ i ∈ I, pw i * (Real.log 2 + f i))) :=
    tendsto_finset_sum I fun i hi ↦ tendsto_const_nhds.mul <| by
      simpa [f, Real.log_mul two_ne_zero (sub_pos.mpr (ha i hi)).ne'] using
        tendsto_upperRayGreen_nhdsWithin_zero_of_lt (ha i hi)
  have hB : Tendsto (fun ρ ↦ ∑ j ∈ J, qw j * upperRayGreen (c j) (ρ, z)) (𝓝[>] 0)
      (𝓝 (∑ j ∈ J, qw j * (Real.log 2 + g j))) :=
    tendsto_finset_sum J fun j hj ↦ tendsto_const_nhds.mul <| by
      simpa [g, Real.log_mul two_ne_zero (sub_pos.mpr (hc j hj)).ne'] using
        tendsto_upperRayGreen_nhdsWithin_zero_of_lt (hc j hj)
  have hQ1 : Tendsto
      (fun ρ ↦ ∑ i ∈ I, ∑ i' ∈ I, pw i * pw i' * rayPairQuad (a i) (a i') (ρ, z)) (𝓝[>] 0)
      (𝓝 (∑ i ∈ I, ∑ i' ∈ I, pw i * pw i' * ((1 / 2) * (f i + f i')))) :=
    tendsto_finset_sum I fun i hi ↦ tendsto_finset_sum I fun i' hi' ↦ tendsto_const_nhds.mul <| by
      simpa [f, Real.log_mul (sub_pos.mpr (ha i hi)).ne' (sub_pos.mpr (ha i' hi')).ne'] using
        tendsto_rayPairQuad_nhdsWithin_zero_of_lt_of_lt (ha i hi) (ha i' hi')
  have hQ2 : Tendsto
      (fun ρ ↦ ∑ j ∈ J, ∑ j' ∈ J, qw j * qw j' * rayPairQuad (c j) (c j') (ρ, z)) (𝓝[>] 0)
      (𝓝 (∑ j ∈ J, ∑ j' ∈ J, qw j * qw j' * ((1 / 2) * (g j + g j')))) :=
    tendsto_finset_sum J fun j hj ↦ tendsto_finset_sum J fun j' hj' ↦ tendsto_const_nhds.mul <| by
      simpa [g, Real.log_mul (sub_pos.mpr (hc j hj)).ne' (sub_pos.mpr (hc j' hj')).ne'] using
        tendsto_rayPairQuad_nhdsWithin_zero_of_lt_of_lt (hc j hj) (hc j' hj')
  have hQ3 : Tendsto
      (fun ρ ↦ ∑ i ∈ I, ∑ j ∈ J, pw i * qw j * rayPairQuad (a i) (c j) (ρ, z)) (𝓝[>] 0)
      (𝓝 (∑ i ∈ I, ∑ j ∈ J, pw i * qw j * ((1 / 2) * (f i + g j)))) :=
    tendsto_finset_sum I fun i hi ↦ tendsto_finset_sum J fun j hj ↦ tendsto_const_nhds.mul <| by
      simpa [f, g, Real.log_mul (sub_pos.mpr (ha i hi)).ne' (sub_pos.mpr (hc j hj)).ne'] using
        tendsto_rayPairQuad_nhdsWithin_zero_of_lt_of_lt (ha i hi) (hc j hj)
  have h_tot := ((((tendsto_const_nhds (x := -(1 / 4 : ℝ))).mul hA).add
    ((tendsto_const_nhds (x := (1 / 4 : ℝ))).mul hB)).sub
    ((tendsto_const_nhds (x := (1 / 2 : ℝ))).mul ((hQ1.add hQ2).add hQ3))).sub
    (tendsto_const_nhds (x := (1 / 2 : ℝ) * Real.log 2))
  rw [wp5_defect_cancel I J pw f qw g hpw hqw] at h_tot
  refine h_tot.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ρ (hρ : 0 < ρ)
  have h_partA : lowerRayCombo I pw a (ρ, z) =
      (∑ i ∈ I, pw i) * (2 * Real.log ρ) - ∑ i ∈ I, pw i * upperRayGreen (a i) (ρ, z) := by
    rw [lowerRayCombo_def, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h := lowerRayGreen_add_upperRayGreen (a := a i) (p := (ρ, z)) hρ
    rw [zAxisGreen_apply] at h; rw [eq_sub_of_add_eq h]; ring
  have h_partB : lowerRayCombo J qw c (ρ, z) =
      (∑ j ∈ J, qw j) * (2 * Real.log ρ) - ∑ j ∈ J, qw j * upperRayGreen (c j) (ρ, z) := by
    rw [lowerRayCombo_def, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have h := lowerRayGreen_add_upperRayGreen (a := c j) (p := (ρ, z)) hρ
    rw [zAxisGreen_apply] at h; rw [eq_sub_of_add_eq h]; ring
  rw [wp5RayComboAlpha_def, wp5RayComboV_def, h_partA, h_partB, hpw, hqw]; ring

end Papers.arxiv_2105_13260
