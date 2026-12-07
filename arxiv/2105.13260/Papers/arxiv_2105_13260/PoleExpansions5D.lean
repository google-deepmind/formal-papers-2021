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

public import Papers.arxiv_2105_13260.HalfBallExtension
public import Papers.arxiv_2105_13260.WeylPapapetrou5D

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# 5D Pole Expansions of Conformal Factor $\alpha$ and Uniform Rod Decay (Section 6)

Derives the local continuous-remainder pole expansions of the 5D Weyl–Papapetrou conformal factor
$\alpha$ directly from the vacuum system `IsWp5VacuumOn meridionalHalfPlane u v α` and $C^1$
regularity of the regular parts, together with uniform decay of $\rho\,Q_5(f, g)$ along vertical
slices approaching an interior open rod interval:
1. `wp5_alpha_expansion_corner`: corner pole expansion (Section 6.1, `\cite[(5.8)]`).
2. `wp5_alpha_expansion_horizon_north`, `wp5_alpha_expansion_horizon_south`: north and south
   horizon pole expansions (Sections 6.2–6.3, `\eqref{1haudh}`).
3. `wp5_alpha_expansion_nms_north`, `wp5_alpha_expansion_nms_south`: north and south
   negative-mass singularity (NMS) pole expansions (Sections 6.4–6.5, `\eqref{+++++}`,
   `\eqref{-----}`, `\eqref{-----1}`).
4. `wp5_unif_rod_decay_of_contDiffOn`: uniform $\rho \to 0^+$ decay of the $Q_5$ integrand along
   compact interior rod subintervals $[z_s + \varepsilon, z_n - \varepsilon]$.

## Source correspondence

`Khuri_Weinstein_Yamada_NegativeMass.tex` (`arXiv:2105.13260v2`):
- Section 6.1 (``): `wp5_alpha_expansion_corner`.
- Sections 6.2–6.3 (``, ``): `wp5_alpha_expansion_horizon_north`,
  `wp5_alpha_expansion_horizon_south`.
- Sections 6.4–6.5 (``, ``, ``):
  `wp5_alpha_expansion_nms_north`, `wp5_alpha_expansion_nms_south`.
- Uniform rod slice bound (``): `wp5_unif_rod_decay_of_contDiffOn`.

## Formalization Notes

None.
-/

public section

open scoped ContDiff Topology
open Filter Metric Set TauCeti.PDE

namespace Papers.arxiv_2105_13260

/-! ### 1. Pole Ratio Calculus, Reflection Symmetry, and Uniform Bounds -/

section PoleExpansionHelpers

private noncomputable def negHalfLogPole (z₀ : ℝ) (p : ℝ × ℝ) : ℝ :=
  -(1 / 2) * Real.log (poleDist z₀ p)

private noncomputable def halfLowerLogRatio (z₀ : ℝ) (p : ℝ × ℝ) : ℝ :=
  (1 / 2) * (lowerRayGreen z₀ p - Real.log (poleDist z₀ p))

private noncomputable def affinePoleTerm (a b z₀ c : ℝ) (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  (a + b * ((p.2 - z₀) / poleDist z₀ p)) * (f p - c)

private theorem differentiableAt_poleDist_of_fst_pos {z₀ : ℝ} {p : ℝ × ℝ} (hp : 0 < p.1) :
    DifferentiableAt ℝ (poleDist z₀) p :=
  (contDiffAt_poleDist (n := 1) (Or.inl hp.ne')).differentiableAt one_ne_zero

private theorem differentiableAt_negHalfLogPole {z₀ : ℝ} {p : ℝ × ℝ} (hp : 0 < p.1) :
    DifferentiableAt ℝ (negHalfLogPole z₀) p :=
  ((differentiableAt_poleDist_of_fst_pos hp).log
    (poleDist_pos_of_fst_pos hp).ne').const_mul (-(1 / 2))

private theorem partialRho_negHalfLogPole {z₀ : ℝ} {p : ℝ × ℝ} (hp : 0 < p.1) :
    partialRho (negHalfLogPole z₀) p = -p.1 / (2 * poleDist z₀ p ^ 2) := by
  have hr := poleDist_pos_of_fst_pos (a := z₀) hp
  have hd := ((hasDerivAt_poleDist_fst (a := z₀) (Or.inl hp.ne')).log hr.ne').const_mul
    (-(1 / 2 : ℝ))
  rw [partialRho_def]
  change deriv (fun r ↦ -(1 / 2 : ℝ) * Real.log (poleDist z₀ (r, p.2))) p.1 = _
  rw [hd.deriv]; field_simp [hr.ne']

private theorem partialZ_negHalfLogPole {z₀ : ℝ} {p : ℝ × ℝ} (hp : 0 < p.1) :
    partialZ (negHalfLogPole z₀) p = -(p.2 - z₀) / (2 * poleDist z₀ p ^ 2) := by
  have hr := poleDist_pos_of_fst_pos (a := z₀) hp
  have hd := ((hasDerivAt_poleDist_snd (a := z₀) (Or.inl hp.ne')).log hr.ne').const_mul
    (-(1 / 2 : ℝ))
  rw [partialZ_def]
  change deriv (fun z ↦ -(1 / 2 : ℝ) * Real.log (poleDist z₀ (p.1, z))) p.2 = _
  rw [hd.deriv]; field_simp [hr.ne']

private theorem differentiableAt_halfLowerLogRatio {z₀ : ℝ} {p : ℝ × ℝ} (hp : 0 < p.1) :
    DifferentiableAt ℝ (halfLowerLogRatio z₀) p := by
  have hL : DifferentiableAt ℝ (lowerRayGreen z₀) p :=
    ((contDiffOn_lowerRayGreen z₀ (n := 1)).contDiffAt
      (isOpen_meridionalHalfPlane.mem_nhds hp)).differentiableAt one_ne_zero
  have hr : DifferentiableAt ℝ (fun q ↦ Real.log (poleDist z₀ q)) p :=
    (differentiableAt_poleDist_of_fst_pos hp).log (poleDist_pos_of_fst_pos hp).ne'
  exact (hL.sub hr).const_mul (1 / 2)

private theorem partialRho_halfLowerLogRatio {z₀ : ℝ} {p : ℝ × ℝ} (hp : 0 < p.1) :
    partialRho (halfLowerLogRatio z₀) p =
      (1 / 2) * ((poleDist z₀ p - (p.2 - z₀)) / (p.1 * poleDist z₀ p) -
        p.1 / poleDist z₀ p ^ 2) := by
  have hr := poleDist_pos_of_fst_pos (a := z₀) hp
  have hd_log := (hasDerivAt_poleDist_fst (a := z₀) (Or.inl hp.ne')).log hr.ne'
  have hd_L : HasDerivAt (fun s ↦ lowerRayGreen z₀ (s, p.2))
      ((poleDist z₀ p - (p.2 - z₀)) / (p.1 * poleDist z₀ p)) p.1 := by
    rw [← partialRho_lowerRayGreen hp]
    exact hasDerivAt_partialRho_slice
      (((contDiffOn_lowerRayGreen z₀ (n := 1)).contDiffAt
        (isOpen_meridionalHalfPlane.mem_nhds hp)).differentiableAt one_ne_zero)
  have hd := (hd_L.sub hd_log).const_mul (1 / 2 : ℝ)
  rw [partialRho_def]
  exact hd.deriv.trans (by simp only [Prod.mk.eta]; field_simp [hp.ne', hr.ne'])

private theorem partialZ_halfLowerLogRatio {z₀ : ℝ} {p : ℝ × ℝ} (hp : 0 < p.1) :
    partialZ (halfLowerLogRatio z₀) p =
      (poleDist z₀ p - (p.2 - z₀)) / (2 * poleDist z₀ p ^ 2) := by
  have hr := poleDist_pos_of_fst_pos (a := z₀) hp
  have hd_log := (hasDerivAt_poleDist_snd (a := z₀) (Or.inl hp.ne')).log hr.ne'
  have hd := ((hasDerivAt_lowerRayGreen_snd (a := z₀) hp).sub hd_log).const_mul (1 / 2 : ℝ)
  rw [partialZ_def]
  exact hd.deriv.trans (by simp only [Prod.mk.eta]; field_simp [hr.ne'])

private theorem differentiableAt_affinePoleTerm {a b z₀ c : ℝ} {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hp : 0 < p.1) (hf : DifferentiableAt ℝ f p) :
    DifferentiableAt ℝ (affinePoleTerm a b z₀ c f) p := by
  have h1 : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ q.2 - z₀) p :=
    differentiableAt_snd.sub (differentiableAt_const z₀)
  have h2 : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ (q.2 - z₀) / poleDist z₀ q) p := by
    simpa only [div_eq_mul_inv] using h1.fun_mul
      ((differentiableAt_poleDist_of_fst_pos hp).fun_inv (poleDist_pos_of_fst_pos hp).ne')
  exact ((differentiableAt_const a).add (h2.const_mul b)).mul (hf.sub (differentiableAt_const c))

private theorem partialRho_affinePoleTerm {a b z₀ c : ℝ} {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hp : 0 < p.1) (hf : DifferentiableAt ℝ f p) :
    partialRho (affinePoleTerm a b z₀ c f) p =
      (a + b * ((p.2 - z₀) / poleDist z₀ p)) * partialRho f p -
        b * ((p.1 * (p.2 - z₀) / poleDist z₀ p ^ 3) * (f p - c)) := by
  have hr := poleDist_pos_of_fst_pos (a := z₀) hp
  have h_quot : HasDerivAt (fun s ↦ (p.2 - z₀) / poleDist z₀ (s, p.2))
      (-(p.1 * (p.2 - z₀) / poleDist z₀ p ^ 3)) p.1 := by
    have hd := (hasDerivAt_const p.1 (p.2 - z₀)).div
      (hasDerivAt_poleDist_fst (a := z₀) (Or.inl hp.ne')) hr.ne'
    have heq : (0 * poleDist z₀ p - (p.2 - z₀) * (p.1 / poleDist z₀ p)) / poleDist z₀ p ^ 2 =
        -(p.1 * (p.2 - z₀) / poleDist z₀ p ^ 3) := by field_simp [hr.ne']; ring
    rwa [heq] at hd
  have hd := ((hasDerivAt_const p.1 a).add (h_quot.const_mul b)).mul
    ((hasDerivAt_partialRho_slice hf).sub (hasDerivAt_const p.1 c))
  rw [partialRho_def]
  exact hd.deriv.trans (by simp only [Pi.add_apply, Pi.sub_apply, Prod.mk.eta]; ring)

private theorem partialZ_affinePoleTerm {a b z₀ c : ℝ} {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hp : 0 < p.1) (hf : DifferentiableAt ℝ f p) :
    partialZ (affinePoleTerm a b z₀ c f) p =
      (a + b * ((p.2 - z₀) / poleDist z₀ p)) * partialZ f p +
        b * ((p.1 ^ 2 / poleDist z₀ p ^ 3) * (f p - c)) := by
  have hr := poleDist_pos_of_fst_pos (a := z₀) hp
  have h_quot : HasDerivAt (fun s ↦ (s - z₀) / poleDist z₀ (p.1, s))
      (p.1 ^ 2 / poleDist z₀ p ^ 3) p.2 := by
    have hd := ((hasDerivAt_id p.2).sub_const z₀).div
      (hasDerivAt_poleDist_snd (a := z₀) (Or.inl hp.ne')) hr.ne'
    simp only [id] at hd
    have hsq : poleDist z₀ p ^ 2 = p.1 ^ 2 + (p.2 - z₀) ^ 2 := poleDist_sq z₀ p
    have heq : (1 * poleDist z₀ p - (p.2 - z₀) * ((p.2 - z₀) / poleDist z₀ p)) /
        poleDist z₀ p ^ 2 = p.1 ^ 2 / poleDist z₀ p ^ 3 := by
      field_simp [hr.ne']; linarith
    rwa [heq] at hd
  have hd := ((hasDerivAt_const p.2 a).add (h_quot.const_mul b)).mul
    ((hasDerivAt_partialZ_slice hf).sub (hasDerivAt_const p.2 c))
  rw [partialZ_def]
  exact hd.deriv.trans (by simp only [Pi.add_apply, Pi.sub_apply, Prod.mk.eta]; ring)

private theorem partialRho_sub_model {α m₀ f g : ℝ × ℝ → ℝ} {a₁ b₁ a₂ b₂ z₀ c₁ c₂ : ℝ}
    {p : ℝ × ℝ} (hp : 0 < p.1)
    (hα : DifferentiableAt ℝ α p) (hm₀ : DifferentiableAt ℝ m₀ p)
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    partialRho (fun q ↦ α q - (m₀ q + affinePoleTerm a₁ b₁ z₀ c₁ f q +
      affinePoleTerm a₂ b₂ z₀ c₂ g q)) p =
      partialRho α p - (partialRho m₀ p + partialRho (affinePoleTerm a₁ b₁ z₀ c₁ f) p +
        partialRho (affinePoleTerm a₂ b₂ z₀ c₂ g) p) := by
  have hd1 : HasDerivAt (fun s ↦ (m₀ + affinePoleTerm a₁ b₁ z₀ c₁ f +
      affinePoleTerm a₂ b₂ z₀ c₂ g) (s, p.2))
      (partialRho m₀ p + partialRho (affinePoleTerm a₁ b₁ z₀ c₁ f) p +
        partialRho (affinePoleTerm a₂ b₂ z₀ c₂ g) p) p.1 :=
    ((hasDerivAt_partialRho_slice hm₀).add
      (hasDerivAt_partialRho_slice (differentiableAt_affinePoleTerm hp hf))).add
      (hasDerivAt_partialRho_slice (differentiableAt_affinePoleTerm hp hg))
  rw [partialRho_def]; exact ((hasDerivAt_partialRho_slice hα).sub hd1).deriv

private theorem partialZ_sub_model {α m₀ f g : ℝ × ℝ → ℝ} {a₁ b₁ a₂ b₂ z₀ c₁ c₂ : ℝ}
    {p : ℝ × ℝ} (hp : 0 < p.1)
    (hα : DifferentiableAt ℝ α p) (hm₀ : DifferentiableAt ℝ m₀ p)
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    partialZ (fun q ↦ α q - (m₀ q + affinePoleTerm a₁ b₁ z₀ c₁ f q +
      affinePoleTerm a₂ b₂ z₀ c₂ g q)) p =
      partialZ α p - (partialZ m₀ p + partialZ (affinePoleTerm a₁ b₁ z₀ c₁ f) p +
        partialZ (affinePoleTerm a₂ b₂ z₀ c₂ g) p) := by
  have hd1 : HasDerivAt (fun s ↦ (m₀ + affinePoleTerm a₁ b₁ z₀ c₁ f +
      affinePoleTerm a₂ b₂ z₀ c₂ g) (p.1, s))
      (partialZ m₀ p + partialZ (affinePoleTerm a₁ b₁ z₀ c₁ f) p +
        partialZ (affinePoleTerm a₂ b₂ z₀ c₂ g) p) p.2 :=
    ((hasDerivAt_partialZ_slice hm₀).add
      (hasDerivAt_partialZ_slice (differentiableAt_affinePoleTerm hp hf))).add
      (hasDerivAt_partialZ_slice (differentiableAt_affinePoleTerm hp hg))
  rw [partialZ_def]; exact ((hasDerivAt_partialZ_slice hα).sub hd1).deriv

private theorem partialRho_add_eqOn {B : Set (ℝ × ℝ)} {u g₀ f : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hB : IsOpen B) (hp : p ∈ B) (heq : ∀ q ∈ B, u q = g₀ q + f q)
    (hg₀ : DifferentiableAt ℝ g₀ p) (hf : DifferentiableAt ℝ f p) :
    partialRho u p = partialRho g₀ p + partialRho f p := by
  have heq' : EqOn u (g₀ + f) B := fun q hq ↦ heq q hq
  rw [partialRho_congr_open hB heq' hp, partialRho_add hg₀ hf]

private theorem partialZ_add_eqOn {B : Set (ℝ × ℝ)} {u g₀ f : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hB : IsOpen B) (hp : p ∈ B) (heq : ∀ q ∈ B, u q = g₀ q + f q)
    (hg₀ : DifferentiableAt ℝ g₀ p) (hf : DifferentiableAt ℝ f p) :
    partialZ u p = partialZ g₀ p + partialZ f p := by
  have heq' : EqOn u (g₀ + f) B := fun q hq ↦ heq q hq
  rw [partialZ_congr_open hB heq' hp, partialZ_add hg₀ hf]

private theorem differentiableAt_zAxisGreen {p : ℝ × ℝ} (hp : 0 < p.1) :
    DifferentiableAt ℝ zAxisGreen p :=
  (contDiffOn_zAxisGreen.contDiffAt (isOpen_meridionalHalfPlane.mem_nhds hp)).differentiableAt
    one_ne_zero

private theorem partialRho_zAxisGreen {p : ℝ × ℝ} (hp : 0 < p.1) :
    partialRho zAxisGreen p = 2 / p.1 := by
  have hd := ((Real.hasDerivAt_log hp.ne').const_mul (2 : ℝ))
  rw [partialRho_def]
  change deriv (fun r ↦ zAxisGreen (r, p.2)) p.1 = 2 / p.1
  have hfun : (fun r ↦ zAxisGreen (r, p.2)) = fun r ↦ 2 * Real.log r := by
    ext r; rw [zAxisGreen_def]
  rw [hfun, hd.deriv]; ring

private theorem partialZ_zAxisGreen (p : ℝ × ℝ) : partialZ zAxisGreen p = 0 := by
  simp [partialZ_def, zAxisGreen_def]

private theorem differentiableAt_upperRayGreen {z₀ : ℝ} {p : ℝ × ℝ} (hp : 0 < p.1) :
    DifferentiableAt ℝ (upperRayGreen z₀) p :=
  ((contDiffOn_upperRayGreen z₀ (n := 1)).contDiffAt
    (isOpen_meridionalHalfPlane.mem_nhds hp)).differentiableAt one_ne_zero

private theorem differentiableAt_lowerRayGreen {z₀ : ℝ} {p : ℝ × ℝ} (hp : 0 < p.1) :
    DifferentiableAt ℝ (lowerRayGreen z₀) p :=
  ((contDiffOn_lowerRayGreen z₀ (n := 1)).contDiffAt
    (isOpen_meridionalHalfPlane.mem_nhds hp)).differentiableAt one_ne_zero

private theorem abs_quad_P5_le {ρ δ M uHr uHz vHr vHz : ℝ}
    (hρ : 0 < ρ) (hρδ : ρ < δ) (hM : 0 ≤ M)
    (huHr : |uHr| ≤ M) (huHz : |uHz| ≤ M) (hvHr : |vHr| ≤ M) (hvHz : |vHz| ≤ M) :
    |(ρ / 4) * (uHr ^ 2 - uHz ^ 2 + vHr ^ 2 - vHz ^ 2 + uHr * vHr - uHz * vHz)| ≤
      (3 / 2) * δ * M ^ 2 := by
  have h1 : |uHr ^ 2| ≤ M ^ 2 := by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) huHr 2
  have h2 : |uHz ^ 2| ≤ M ^ 2 := by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) huHz 2
  have h3 : |vHr ^ 2| ≤ M ^ 2 := by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hvHr 2
  have h4 : |vHz ^ 2| ≤ M ^ 2 := by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hvHz 2
  have h5 : |uHr * vHr| ≤ M ^ 2 := by
    rw [abs_mul, sq]; exact mul_le_mul huHr hvHr (abs_nonneg _) hM
  have h6 : |uHz * vHz| ≤ M ^ 2 := by
    rw [abs_mul, sq]; exact mul_le_mul huHz hvHz (abs_nonneg _) hM
  have h_inner : |uHr ^ 2 - uHz ^ 2 + vHr ^ 2 - vHz ^ 2 + uHr * vHr - uHz * vHz| ≤
      6 * M ^ 2 := by
    calc |uHr ^ 2 - uHz ^ 2 + vHr ^ 2 - vHz ^ 2 + uHr * vHr - uHz * vHz|
        ≤ |uHr ^ 2 - uHz ^ 2 + vHr ^ 2 - vHz ^ 2 + uHr * vHr| + |uHz * vHz| := abs_sub _ _
      _ ≤ |uHr ^ 2 - uHz ^ 2 + vHr ^ 2 - vHz ^ 2| + |uHr * vHr| + |uHz * vHz| := by
          linarith [abs_add_le (uHr ^ 2 - uHz ^ 2 + vHr ^ 2 - vHz ^ 2) (uHr * vHr)]
      _ ≤ |uHr ^ 2 - uHz ^ 2 + vHr ^ 2| + |vHz ^ 2| + |uHr * vHr| + |uHz * vHz| := by
          linarith [abs_sub (uHr ^ 2 - uHz ^ 2 + vHr ^ 2) (vHz ^ 2)]
      _ ≤ |uHr ^ 2 - uHz ^ 2| + |vHr ^ 2| + |vHz ^ 2| + |uHr * vHr| + |uHz * vHz| := by
          linarith [abs_add_le (uHr ^ 2 - uHz ^ 2) (vHr ^ 2)]
      _ ≤ |uHr ^ 2| + |uHz ^ 2| + |vHr ^ 2| + |vHz ^ 2| + |uHr * vHr| + |uHz * vHz| := by
          linarith [abs_sub (uHr ^ 2) (uHz ^ 2)]
      _ ≤ 6 * M ^ 2 := by linarith
  rw [abs_mul, abs_of_pos (div_pos hρ (by norm_num : (0 : ℝ) < 4))]
  calc (ρ / 4) * |uHr ^ 2 - uHz ^ 2 + vHr ^ 2 - vHz ^ 2 + uHr * vHr - uHz * vHz|
      ≤ (δ / 4) * (6 * M ^ 2) :=
        mul_le_mul (div_le_div_of_nonneg_right hρδ.le (by norm_num)) h_inner (abs_nonneg _)
          (by linarith)
    _ = (3 / 2) * δ * M ^ 2 := by ring

private theorem abs_quad_Q5_le {ρ δ M uHr uHz vHr vHz : ℝ}
    (hρ : 0 < ρ) (hρδ : ρ ≤ δ) (hM : 0 ≤ M)
    (huHr : |uHr| ≤ M) (huHz : |uHz| ≤ M) (hvHr : |vHr| ≤ M) (hvHz : |vHz| ≤ M) :
    |(ρ / 4) * (2 * uHr * uHz + 2 * vHr * vHz + uHr * vHz + uHz * vHr)| ≤
      (3 / 2) * δ * M ^ 2 := by
  have h1 : |2 * uHr * uHz| ≤ 2 * M ^ 2 := by
    rw [abs_mul, abs_mul, abs_two, mul_assoc, sq]
    exact mul_le_mul_of_nonneg_left (mul_le_mul huHr huHz (abs_nonneg _) hM) (by norm_num)
  have h2 : |2 * vHr * vHz| ≤ 2 * M ^ 2 := by
    rw [abs_mul, abs_mul, abs_two, mul_assoc, sq]
    exact mul_le_mul_of_nonneg_left (mul_le_mul hvHr hvHz (abs_nonneg _) hM) (by norm_num)
  have h3 : |uHr * vHz| ≤ M ^ 2 := by
    rw [abs_mul, sq]; exact mul_le_mul huHr hvHz (abs_nonneg _) hM
  have h4 : |uHz * vHr| ≤ M ^ 2 := by
    rw [abs_mul, sq]; exact mul_le_mul huHz hvHr (abs_nonneg _) hM
  have h_inner : |2 * uHr * uHz + 2 * vHr * vHz + uHr * vHz + uHz * vHr| ≤ 6 * M ^ 2 := by
    calc |2 * uHr * uHz + 2 * vHr * vHz + uHr * vHz + uHz * vHr|
        ≤ |2 * uHr * uHz + 2 * vHr * vHz + uHr * vHz| + |uHz * vHr| := abs_add_le _ _
      _ ≤ |2 * uHr * uHz + 2 * vHr * vHz| + |uHr * vHz| + |uHz * vHr| := by
          linarith [abs_add_le (2 * uHr * uHz + 2 * vHr * vHz) (uHr * vHz)]
      _ ≤ |2 * uHr * uHz| + |2 * vHr * vHz| + |uHr * vHz| + |uHz * vHr| := by
          linarith [abs_add_le (2 * uHr * uHz) (2 * vHr * vHz)]
      _ ≤ 6 * M ^ 2 := by linarith
  rw [abs_mul, abs_of_pos (div_pos hρ (by norm_num : (0 : ℝ) < 4))]
  calc (ρ / 4) * |2 * uHr * uHz + 2 * vHr * vHz + uHr * vHz + uHz * vHr|
      ≤ (δ / 4) * (6 * M ^ 2) :=
        mul_le_mul (div_le_div_of_nonneg_right hρδ (by norm_num)) h_inner (abs_nonneg _)
          (by linarith)
    _ = (3 / 2) * δ * M ^ 2 := by ring

private theorem abs_four_add_le (a b c d : ℝ) :
    |a + b + c + d| ≤ |a| + |b| + |c| + |d| := by
  calc |a + b + c + d| ≤ |a + b + c| + |d| := abs_add_le _ _
    _ ≤ |a + b| + |c| + |d| := by linarith [abs_add_le (a + b) c]
    _ ≤ |a| + |b| + |c| + |d| := by linarith [abs_add_le a b]

private theorem abs_pole_rho_remainder_le {z₀ δ M : ℝ} {p : ℝ × ℝ}
    {c₁ c₂ k₁ k₂ uHr uHz vHr vHz du dv : ℝ}
    (hp : 0 < p.1) (hpδ : p.1 < δ) (hM : 0 ≤ M)
    (hc : |c₁| + |c₂| ≤ 3) (hk : |k₁| + |k₂| ≤ 1)
    (huHr : |uHr| ≤ M) (huHz : |uHz| ≤ M) (hvHr : |vHr| ≤ M) (hvHz : |vHz| ≤ M)
    (hdu : |du| ≤ 2 * M * poleDist z₀ p) (hdv : |dv| ≤ 2 * M * poleDist z₀ p) :
    |(p.1 / (4 * poleDist z₀ p)) * (c₁ * uHz + c₂ * vHz) +
        (p.1 / 4) * (uHr ^ 2 - uHz ^ 2 + vHr ^ 2 - vHz ^ 2 + uHr * vHr - uHz * vHz) +
        k₁ * ((p.1 * (p.2 - z₀) / poleDist z₀ p ^ 3) * du) +
        k₂ * ((p.1 * (p.2 - z₀) / poleDist z₀ p ^ 3) * dv)| ≤ 3 * M + 2 * δ * M ^ 2 := by
  have hr : 0 < poleDist z₀ p := poleDist_pos_of_fst_pos hp
  have hpr : |p.1 / (4 * poleDist z₀ p)| ≤ 1 / 4 := by
    rw [show p.1 / (4 * poleDist z₀ p) = (1 / 4) * (p.1 / poleDist z₀ p) by ring, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4), abs_div, abs_of_pos hr]
    linarith [div_le_one_of_le₀ (abs_fst_le_poleDist z₀ p) hr.le]
  have ha1 : |(p.1 / (4 * poleDist z₀ p)) * (c₁ * uHz + c₂ * vHz)| ≤ (3 / 4) * M := by
    rw [abs_mul]
    have hlin : |c₁ * uHz + c₂ * vHz| ≤ 3 * M := by
      calc |c₁ * uHz + c₂ * vHz| ≤ |c₁| * |uHz| + |c₂| * |vHz| := by
            simpa only [abs_mul] using abs_add_le (c₁ * uHz) (c₂ * vHz)
        _ ≤ |c₁| * M + |c₂| * M :=
            add_le_add (mul_le_mul_of_nonneg_left huHz (abs_nonneg _))
              (mul_le_mul_of_nonneg_left hvHz (abs_nonneg _))
        _ = (|c₁| + |c₂|) * M := by ring
        _ ≤ 3 * M := mul_le_mul_of_nonneg_right hc hM
    exact (mul_le_mul hpr hlin (abs_nonneg _) (by norm_num)).trans_eq (by ring)
  have h_fac : ∀ d : ℝ, |d| ≤ 2 * M * poleDist z₀ p →
      |(p.1 * (p.2 - z₀) / poleDist z₀ p ^ 3) * d| ≤ 2 * M := fun d hd ↦ by
    rw [abs_mul, abs_div, abs_mul, abs_pow, abs_of_pos hr, div_mul_eq_mul_div,
      div_le_iff₀ (pow_pos hr 3)]
    calc |p.1| * |p.2 - z₀| * |d|
        ≤ poleDist z₀ p * poleDist z₀ p * (2 * M * poleDist z₀ p) :=
          mul_le_mul (mul_le_mul (abs_fst_le_poleDist z₀ p) (abs_sub_le_poleDist z₀ p)
            (abs_nonneg _) hr.le) hd (abs_nonneg _) (mul_nonneg hr.le hr.le)
      _ = 2 * M * poleDist z₀ p ^ 3 := by ring
  have ha2 := abs_quad_P5_le hp hpδ hM huHr huHz hvHr hvHz
  have ha3 : |k₁ * ((p.1 * (p.2 - z₀) / poleDist z₀ p ^ 3) * du)| ≤ |k₁| * (2 * M) := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (h_fac du hdu) (abs_nonneg _)
  have ha4 : |k₂ * ((p.1 * (p.2 - z₀) / poleDist z₀ p ^ 3) * dv)| ≤ |k₂| * (2 * M) := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (h_fac dv hdv) (abs_nonneg _)
  have h_dm : 0 ≤ δ * M ^ 2 := mul_nonneg (hp.trans hpδ).le (sq_nonneg M)
  refine (abs_four_add_le _ _ _ _).trans ?_
  calc _ ≤ (3 / 4) * M + (3 / 2) * δ * M ^ 2 + (|k₁| + |k₂|) * (2 * M) := by linarith
    _ ≤ (3 / 4) * M + (3 / 2) * δ * M ^ 2 + 1 * (2 * M) := by
        linarith [mul_le_mul_of_nonneg_right hk (by linarith : 0 ≤ 2 * M)]
    _ ≤ 3 * M + 2 * δ * M ^ 2 := by linarith

private theorem abs_pole_z_remainder_le {z₀ δ M : ℝ} {p : ℝ × ℝ}
    {c₁ c₂ k₁ k₂ uHr uHz vHr vHz du dv : ℝ}
    (hp : 0 < p.1) (hpδ : p.1 < δ) (hM : 0 ≤ M)
    (hc : |c₁| + |c₂| ≤ 3) (hk : |k₁| + |k₂| ≤ 1)
    (huHr : |uHr| ≤ M) (huHz : |uHz| ≤ M) (hvHr : |vHr| ≤ M) (hvHz : |vHz| ≤ M)
    (hdu : |du| ≤ 2 * M * poleDist z₀ p) (hdv : |dv| ≤ 2 * M * poleDist z₀ p) :
    |(p.1 / (4 * poleDist z₀ p)) * (c₁ * uHr + c₂ * vHr) +
        (p.1 / 4) * (2 * uHr * uHz + 2 * vHr * vHz + uHr * vHz + uHz * vHr) +
        k₁ * ((p.1 ^ 2 / poleDist z₀ p ^ 3) * du) +
        k₂ * ((p.1 ^ 2 / poleDist z₀ p ^ 3) * dv)| ≤ 3 * M + 2 * δ * M ^ 2 := by
  have hr : 0 < poleDist z₀ p := poleDist_pos_of_fst_pos hp
  have hpr : |p.1 / (4 * poleDist z₀ p)| ≤ 1 / 4 := by
    rw [show p.1 / (4 * poleDist z₀ p) = (1 / 4) * (p.1 / poleDist z₀ p) by ring, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4), abs_div, abs_of_pos hr]
    linarith [div_le_one_of_le₀ (abs_fst_le_poleDist z₀ p) hr.le]
  have ha1 : |(p.1 / (4 * poleDist z₀ p)) * (c₁ * uHr + c₂ * vHr)| ≤ (3 / 4) * M := by
    rw [abs_mul]
    have hlin : |c₁ * uHr + c₂ * vHr| ≤ 3 * M := by
      calc |c₁ * uHr + c₂ * vHr| ≤ |c₁| * |uHr| + |c₂| * |vHr| := by
            simpa only [abs_mul] using abs_add_le (c₁ * uHr) (c₂ * vHr)
        _ ≤ |c₁| * M + |c₂| * M :=
            add_le_add (mul_le_mul_of_nonneg_left huHr (abs_nonneg _))
              (mul_le_mul_of_nonneg_left hvHr (abs_nonneg _))
        _ = (|c₁| + |c₂|) * M := by ring
        _ ≤ 3 * M := mul_le_mul_of_nonneg_right hc hM
    exact (mul_le_mul hpr hlin (abs_nonneg _) (by norm_num)).trans_eq (by ring)
  have h_fac : ∀ d : ℝ, |d| ≤ 2 * M * poleDist z₀ p →
      |(p.1 ^ 2 / poleDist z₀ p ^ 3) * d| ≤ 2 * M := fun d hd ↦ by
    rw [abs_mul, abs_div, abs_pow, abs_pow, abs_of_pos hr, div_mul_eq_mul_div,
      div_le_iff₀ (pow_pos hr 3)]
    calc |p.1| ^ 2 * |d|
        ≤ poleDist z₀ p ^ 2 * (2 * M * poleDist z₀ p) :=
          mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (abs_fst_le_poleDist z₀ p) 2)
            hd (abs_nonneg _) (pow_nonneg hr.le 2)
      _ = 2 * M * poleDist z₀ p ^ 3 := by ring
  have ha2 := abs_quad_Q5_le hp hpδ.le hM huHr huHz hvHr hvHz
  have ha3 : |k₁ * ((p.1 ^ 2 / poleDist z₀ p ^ 3) * du)| ≤ |k₁| * (2 * M) := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (h_fac du hdu) (abs_nonneg _)
  have ha4 : |k₂ * ((p.1 ^ 2 / poleDist z₀ p ^ 3) * dv)| ≤ |k₂| * (2 * M) := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (h_fac dv hdv) (abs_nonneg _)
  have h_dm : 0 ≤ δ * M ^ 2 := mul_nonneg (hp.trans hpδ).le (sq_nonneg M)
  refine (abs_four_add_le _ _ _ _).trans ?_
  calc _ ≤ (3 / 4) * M + (3 / 2) * δ * M ^ 2 + (|k₁| + |k₂|) * (2 * M) := by linarith
    _ ≤ (3 / 4) * M + (3 / 2) * δ * M ^ 2 + 1 * (2 * M) := by
        linarith [mul_le_mul_of_nonneg_right hk (by linarith : 0 ≤ 2 * M)]
    _ ≤ 3 * M + 2 * δ * M ^ 2 := by linarith

private theorem pole_nhds_setup {u v α f g gu gv : ℝ × ℝ → ℝ} {U V : Set (ℝ × ℝ)} {z₀ : ℝ}
    (hvac : IsWp5VacuumOn meridionalHalfPlane u v α)
    (hU : U ∈ 𝓝 (0, z₀)) (hV : V ∈ 𝓝 (0, z₀))
    (hf : ContDiffOn ℝ 1 f U) (hg : ContDiffOn ℝ 1 g V)
    (hu_eq : ∀ᶠ p in 𝓝 (0, z₀), 0 < p.1 → u p = gu p + f p)
    (hv_eq : ∀ᶠ p in 𝓝 (0, z₀), 0 < p.1 → v p = gv p + g p) :
    ∃ δ > 0, ∃ M ≥ 0,
      (∀ p ∈ ball (0, z₀) δ ∩ meridionalHalfPlane, u p = gu p + f p ∧ v p = gv p + g p) ∧
      (∀ p ∈ meridionalHalfPlane,
        partialRho α p = wp5AlphaRhoRhs u v p ∧ partialZ α p = wp5AlphaZRhs u v p) ∧
      (∀ p ∈ ball (0, z₀) δ ∩ meridionalHalfPlane,
        DifferentiableAt ℝ f p ∧ DifferentiableAt ℝ g p ∧ DifferentiableAt ℝ α p ∧
        p.1 < δ ∧
        |partialRho f p| ≤ M ∧ |partialZ f p| ≤ M ∧
        |f p - f (0, z₀)| ≤ 2 * M * poleDist z₀ p ∧
        |partialRho g p| ≤ M ∧ |partialZ g p| ≤ M ∧
        |g p - g (0, z₀)| ≤ 2 * M * poleDist z₀ p) := by
  obtain ⟨δ₁, hδ₁, M₁, hM₁, hsub₁, hbd₁⟩ := exists_bound_of_contDiffOn_nhds hU hf
  obtain ⟨δ₂, hδ₂, M₂, _, hsub₂, hbd₂⟩ := exists_bound_of_contDiffOn_nhds hV hg
  obtain ⟨δ₃, hδ₃, hsub₃⟩ := Metric.mem_nhds_iff.mp (hu_eq.and hv_eq)
  have hvac' := hvac
  rw [isWp5VacuumOn_def] at hvac'
  rcases hvac' with ⟨_, _, hα_cd, _, _, hquad⟩
  set δ := min (min δ₁ δ₂) δ₃
  set M := max M₁ M₂
  refine ⟨δ, lt_min (lt_min hδ₁ hδ₂) hδ₃, M, le_trans hM₁ (le_max_left _ _), ?_, hquad, ?_⟩
  · intro p hp
    have hp3 := hsub₃ (ball_subset_ball (min_le_right _ _) hp.1)
    exact ⟨hp3.1 hp.2, hp3.2 hp.2⟩
  · intro p hp
    have hp1 : p ∈ ball (0, z₀) δ₁ :=
      ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)) hp.1
    have hp2 : p ∈ ball (0, z₀) δ₂ :=
      ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _)) hp.1
    obtain ⟨h1a, h1b, h1c⟩ := hbd₁ p hp1
    obtain ⟨h2a, h2b, h2c⟩ := hbd₂ p hp2
    have hpb : p.1 < δ := by
      have hb := hp.1
      rw [mem_ball, Prod.dist_eq, Real.dist_eq, sub_zero] at hb
      exact lt_of_le_of_lt ((le_abs_self p.1).trans (le_max_left _ _)) hb
    have h1_nhds : U ∈ 𝓝 p := mem_nhds_iff.mpr ⟨ball (0, z₀) δ₁, hsub₁, isOpen_ball, hp1⟩
    have h2_nhds : V ∈ 𝓝 p := mem_nhds_iff.mpr ⟨ball (0, z₀) δ₂, hsub₂, isOpen_ball, hp2⟩
    refine ⟨(hf.contDiffAt h1_nhds).differentiableAt one_ne_zero,
      (hg.contDiffAt h2_nhds).differentiableAt one_ne_zero,
      (hα_cd.contDiffAt (isOpen_meridionalHalfPlane.mem_nhds hp.2)).differentiableAt
        (by norm_num),
      hpb, h1a.trans (le_max_left _ _), h1b.trans (le_max_left _ _),
      h1c.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_left _ _)
        (by norm_num)) (poleDist_nonneg _ _)),
      h2a.trans (le_max_right _ _), h2b.trans (le_max_right _ _),
      h2c.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_right _ _)
        (by norm_num)) (poleDist_nonneg _ _))⟩

private def reflectZ (p : ℝ × ℝ) : ℝ × ℝ := (p.1, -p.2)

private theorem reflectZ_reflectZ (p : ℝ × ℝ) : reflectZ (reflectZ p) = p := by simp [reflectZ]

private theorem continuous_reflectZ : Continuous reflectZ :=
  continuous_fst.prodMk continuous_snd.neg

private theorem contDiff_reflectZ {n : ℕ∞ω} : ContDiff ℝ n reflectZ :=
  contDiff_fst.prodMk contDiff_snd.neg

private theorem tendsto_reflectZ (z₀ : ℝ) : Tendsto reflectZ (𝓝 (0, z₀)) (𝓝 (0, -z₀)) := by
  simpa [reflectZ] using continuous_reflectZ.tendsto (0, z₀)

private theorem poleDist_reflectZ (a : ℝ) (p : ℝ × ℝ) :
    poleDist a (reflectZ p) = poleDist (-a) p := by
  rw [poleDist_def, poleDist_def, reflectZ]; ring_nf

private theorem lowerRayGreen_reflectZ (a : ℝ) (p : ℝ × ℝ) :
    lowerRayGreen a (reflectZ p) = upperRayGreen (-a) p := by
  rw [lowerRayGreen_def, upperRayGreen_def, lowerRayArg_def, upperRayArg_def,
    poleDist_reflectZ, reflectZ]
  congr 1; ring

private theorem upperRayGreen_reflectZ (b : ℝ) (p : ℝ × ℝ) :
    upperRayGreen b (reflectZ p) = lowerRayGreen (-b) p := by
  rw [upperRayGreen_def, lowerRayGreen_def, upperRayArg_def, lowerRayArg_def,
    poleDist_reflectZ, reflectZ]
  congr 1; ring

private theorem zAxisGreen_reflectZ (p : ℝ × ℝ) : zAxisGreen (reflectZ p) = zAxisGreen p := by
  simp [zAxisGreen_def, reflectZ]

private theorem partialRho_reflectZ (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    partialRho (f ∘ reflectZ) p = partialRho f (reflectZ p) := rfl

private theorem partialZ_reflectZ (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    partialZ (f ∘ reflectZ) p = -partialZ f (reflectZ p) := by
  rw [partialZ_def, partialZ_def]; exact deriv_comp_neg (fun z ↦ f (p.1, z)) p.2

private theorem axisymmetricLaplacian_reflectZ (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    axisymmetricLaplacian (f ∘ reflectZ) p = axisymmetricLaplacian f (reflectZ p) := by
  have hr : partialRho (f ∘ reflectZ) = (partialRho f) ∘ reflectZ := rfl
  have hz : partialZ (f ∘ reflectZ) = fun q ↦ -partialZ f (reflectZ q) :=
    funext (partialZ_reflectZ f)
  have hzz : partialZ (partialZ (f ∘ reflectZ)) p = partialZ (partialZ f) (reflectZ p) := by
    rw [partialZ_def, hz, partialZ_def]
    have hd : deriv (fun z ↦ -partialZ f (p.1, -z)) p.2 =
        -deriv (fun z ↦ partialZ f (p.1, -z)) p.2 := deriv.fun_neg
    change deriv (fun z ↦ -partialZ f (p.1, -z)) p.2 = _
    rw [hd, deriv_comp_neg (fun z ↦ partialZ f (p.1, z)) p.2, neg_neg]; rfl
  rw [axisymmetricLaplacian_def, show partialRho (partialRho (f ∘ reflectZ)) p =
      partialRho (partialRho f) (reflectZ p) from rfl, hr, hzz, axisymmetricLaplacian_def]; rfl

private theorem isWp5VacuumOn_reflectZ {u v α : ℝ × ℝ → ℝ}
    (hvac : IsWp5VacuumOn meridionalHalfPlane u v α) :
    IsWp5VacuumOn meridionalHalfPlane (u ∘ reflectZ) (v ∘ reflectZ) (α ∘ reflectZ) := by
  rw [isWp5VacuumOn_def] at hvac ⊢
  rcases hvac with ⟨hu, hv, hα, hdu, hdv, hquad⟩
  refine ⟨hu.comp contDiff_reflectZ.contDiffOn fun _ h ↦ h,
    hv.comp contDiff_reflectZ.contDiffOn fun _ h ↦ h,
    hα.comp contDiff_reflectZ.contDiffOn fun _ h ↦ h,
    fun p hp ↦ ?_, fun p hp ↦ ?_, fun p hp ↦ ?_⟩
  · rw [axisymmetricLaplacian_reflectZ]; exact hdu (reflectZ p) hp
  · rw [axisymmetricLaplacian_reflectZ]; exact hdv (reflectZ p) hp
  · obtain ⟨hpr, hpz⟩ := hquad (reflectZ p) hp
    refine ⟨?_, ?_⟩
    · rw [partialRho_reflectZ, hpr, wp5AlphaRhoRhs_def, wp5AlphaRhoRhs_def,
        partialRho_reflectZ, partialRho_reflectZ, partialZ_reflectZ, partialZ_reflectZ]
      dsimp only [reflectZ]; ring
    · rw [partialZ_reflectZ, hpz, wp5AlphaZRhs_def, wp5AlphaZRhs_def,
        partialRho_reflectZ, partialRho_reflectZ, partialZ_reflectZ, partialZ_reflectZ]
      dsimp only [reflectZ]; ring

end PoleExpansionHelpers

/-! ### 2. Corner Pole Expansion (Section 6.1) -/

section CornerExpansion

private theorem corner_rho_alg {ρ ζ r uHr uHz vHr vHz du dv : ℝ}
    (hρ : ρ ≠ 0) (hr : r ≠ 0) (hsq : r ^ 2 = ρ ^ 2 + ζ ^ 2) :
    (ρ / 4) * (((r + ζ) / (ρ * r) + uHr) ^ 2 - (-1 / r + uHz) ^ 2 +
      ((r - ζ) / (ρ * r) + vHr) ^ 2 - (1 / r + vHz) ^ 2 +
      ((r + ζ) / (ρ * r) + uHr) * ((r - ζ) / (ρ * r) + vHr) -
      (-1 / r + uHz) * (1 / r + vHz) -
      (2 / ρ) * (((r + ζ) / (ρ * r) + uHr) + ((r - ζ) / (ρ * r) + vHr))) -
    (-ρ / (2 * r ^ 2) + ((1 / 4 + (1 / 4) * (ζ / r)) * uHr - (1 / 4) * (ρ * ζ / r ^ 3) * du) +
      ((1 / 4 - (1 / 4) * (ζ / r)) * vHr + (1 / 4) * (ρ * ζ / r ^ 3) * dv)) =
    (ρ / (4 * r)) * (1 * uHz + (-1) * vHz) +
      (ρ / 4) * (uHr ^ 2 - uHz ^ 2 + vHr ^ 2 - vHz ^ 2 + uHr * vHr - uHz * vHz) +
      (1 / 4) * ((ρ * ζ / r ^ 3) * du) + (-(1 / 4)) * ((ρ * ζ / r ^ 3) * dv) := by
  field_simp [hρ, hr]; ring_nf
  simp only [show r ^ 3 = r * r ^ 2 by ring, hsq]; ring

private theorem corner_z_alg {ρ ζ r uHr uHz vHr vHz du dv : ℝ}
    (hρ : ρ ≠ 0) (hr : r ≠ 0) :
    (ρ / 4) * (2 * ((r + ζ) / (ρ * r) + uHr) * (-1 / r + uHz) +
      2 * ((r - ζ) / (ρ * r) + vHr) * (1 / r + vHz) +
      ((r + ζ) / (ρ * r) + uHr) * (1 / r + vHz) +
      (-1 / r + uHz) * ((r - ζ) / (ρ * r) + vHr) -
      (2 / ρ) * ((-1 / r + uHz) + (1 / r + vHz))) -
    (-ζ / (2 * r ^ 2) + ((1 / 4 + (1 / 4) * (ζ / r)) * uHz + (1 / 4) * (ρ ^ 2 / r ^ 3) * du) +
      ((1 / 4 - (1 / 4) * (ζ / r)) * vHz - (1 / 4) * (ρ ^ 2 / r ^ 3) * dv)) =
    (ρ / (4 * r)) * ((-1) * uHr + 1 * vHr) +
      (ρ / 4) * (2 * uHr * uHz + 2 * vHr * vHz + uHr * vHz + uHz * vHr) +
      (-(1 / 4)) * ((ρ ^ 2 / r ^ 3) * du) + (1 / 4) * ((ρ ^ 2 / r ^ 3) * dv) := by
  field_simp [hρ, hr]; ring

/-- Corner pole expansion of the 5D conformal factor $\alpha$ near $C = (0, z_c)$ where an upper
ray Green's function for $u$ meets a lower ray Green's function for $v$
(Section 6.1, `\cite[(5.8)]{KhuriWeinsteinYamadaJHEP}`). -/
theorem wp5_alpha_expansion_corner {u v α uHat vHat : ℝ × ℝ → ℝ}
    {U V : Set (ℝ × ℝ)} {z_c : ℝ}
    (hvac : IsWp5VacuumOn meridionalHalfPlane u v α)
    (hU : U ∈ 𝓝 (0, z_c)) (hV : V ∈ 𝓝 (0, z_c))
    (huHat : ContDiffOn ℝ 1 uHat U) (hvHat : ContDiffOn ℝ 1 vHat V)
    (hu_eq : ∀ᶠ p in 𝓝 (0, z_c), 0 < p.1 → u p = upperRayGreen z_c p + uHat p)
    (hv_eq : ∀ᶠ p in 𝓝 (0, z_c), 0 < p.1 → v p = lowerRayGreen z_c p + vHat p) :
    ∃ cHat : ℝ, ∃ err : ℝ × ℝ → ℝ, (∃ W ∈ 𝓝 (0, z_c), ContinuousOn err W) ∧
      ∀ᶠ p in 𝓝 (0, z_c), 0 < p.1 →
        α p = -(1 / 2) * Real.log (poleDist z_c p) +
          ((poleDist z_c p + (p.2 - z_c)) / (4 * poleDist z_c p)) * (uHat p - uHat (0, z_c)) +
          ((poleDist z_c p - (p.2 - z_c)) / (4 * poleDist z_c p)) * (vHat p - vHat (0, z_c)) +
          cHat + err p := by
  obtain ⟨δ, hδ, M, hM, heq, hquad, hbd⟩ :=
    pole_nhds_setup hvac hU hV huHat hvHat hu_eq hv_eq
  set B : Set (ℝ × ℝ) := ball (0, z_c) δ ∩ meridionalHalfPlane
  have hB_open : IsOpen B := isOpen_ball.inter isOpen_meridionalHalfPlane
  set modFn : ℝ × ℝ → ℝ := fun p ↦
    negHalfLogPole z_c p +
      affinePoleTerm (1 / 4) (1 / 4) z_c (uHat (0, z_c)) uHat p +
      affinePoleTerm (1 / 4) (-(1 / 4)) z_c (vHat (0, z_c)) vHat p
  set R : ℝ × ℝ → ℝ := fun p ↦ α p - modFn p
  have hdiff : ∀ p ∈ B, DifferentiableAt ℝ R p := fun p hp ↦ by
    obtain ⟨huH, hvH, hαd, _⟩ := hbd p hp
    exact hαd.sub (((differentiableAt_negHalfLogPole hp.2).add
      (differentiableAt_affinePoleTerm hp.2 huH)).add
      (differentiableAt_affinePoleTerm hp.2 hvH))
  have hbd_R : ∀ p ∈ B,
      |partialRho R p| ≤ 3 * M + 2 * δ * M ^ 2 ∧
        |partialZ R p| ≤ 3 * M + 2 * δ * M ^ 2 := by
    intro p hp
    obtain ⟨huH, hvH, hαd, hpδ, huHr, huHz, hdu, hvHr, hvHz, hdv⟩ := hbd p hp
    have hp_pos : 0 < p.1 := hp.2
    have hr_pos : 0 < poleDist z_c p := poleDist_pos_of_fst_pos hp_pos
    have hur : partialRho u p =
        (poleDist z_c p + (p.2 - z_c)) / (p.1 * poleDist z_c p) + partialRho uHat p := by
      rw [partialRho_add_eqOn hB_open hp (fun q hq ↦ (heq q hq).1)
        (differentiableAt_upperRayGreen hp_pos) huH, partialRho_upperRayGreen hp_pos]
    have huz : partialZ u p = -1 / poleDist z_c p + partialZ uHat p := by
      rw [partialZ_add_eqOn hB_open hp (fun q hq ↦ (heq q hq).1)
        (differentiableAt_upperRayGreen hp_pos) huH, partialZ_upperRayGreen hp_pos]
    have hvr : partialRho v p =
        (poleDist z_c p - (p.2 - z_c)) / (p.1 * poleDist z_c p) + partialRho vHat p := by
      rw [partialRho_add_eqOn hB_open hp (fun q hq ↦ (heq q hq).2)
        (differentiableAt_lowerRayGreen hp_pos) hvH, partialRho_lowerRayGreen hp_pos]
    have hvz : partialZ v p = 1 / poleDist z_c p + partialZ vHat p := by
      rw [partialZ_add_eqOn hB_open hp (fun q hq ↦ (heq q hq).2)
        (differentiableAt_lowerRayGreen hp_pos) hvH, partialZ_lowerRayGreen hp_pos]
    have hqr_eq : partialRho R p =
        (p.1 / (4 * poleDist z_c p)) * (1 * partialZ uHat p + (-1) * partialZ vHat p) +
          (p.1 / 4) * (partialRho uHat p ^ 2 - partialZ uHat p ^ 2 +
            partialRho vHat p ^ 2 - partialZ vHat p ^ 2 +
            partialRho uHat p * partialRho vHat p - partialZ uHat p * partialZ vHat p) +
          (1 / 4) * ((p.1 * (p.2 - z_c) / poleDist z_c p ^ 3) * (uHat p - uHat (0, z_c))) +
          (-(1 / 4)) * ((p.1 * (p.2 - z_c) / poleDist z_c p ^ 3) *
            (vHat p - vHat (0, z_c))) := by
      rw [show partialRho R p = _ from partialRho_sub_model hp_pos hαd
          (differentiableAt_negHalfLogPole hp_pos) huH hvH,
        (hquad p hp_pos).1, wp5AlphaRhoRhs_def, hur, huz, hvr, hvz,
        partialRho_negHalfLogPole hp_pos, partialRho_affinePoleTerm hp_pos huH,
        partialRho_affinePoleTerm hp_pos hvH]
      have halg := corner_rho_alg (uHr := partialRho uHat p) (uHz := partialZ uHat p)
        (vHr := partialRho vHat p) (vHz := partialZ vHat p)
        (du := uHat p - uHat (0, z_c)) (dv := vHat p - vHat (0, z_c))
        hp_pos.ne' hr_pos.ne' (poleDist_sq z_c p)
      linarith [halg]
    have hqz_eq : partialZ R p =
        (p.1 / (4 * poleDist z_c p)) * ((-1) * partialRho uHat p + 1 * partialRho vHat p) +
          (p.1 / 4) * (2 * partialRho uHat p * partialZ uHat p +
            2 * partialRho vHat p * partialZ vHat p +
            partialRho uHat p * partialZ vHat p + partialZ uHat p * partialRho vHat p) +
          (-(1 / 4)) * ((p.1 ^ 2 / poleDist z_c p ^ 3) * (uHat p - uHat (0, z_c))) +
          (1 / 4) * ((p.1 ^ 2 / poleDist z_c p ^ 3) * (vHat p - vHat (0, z_c))) := by
      rw [show partialZ R p = _ from partialZ_sub_model hp_pos hαd
          (differentiableAt_negHalfLogPole hp_pos) huH hvH,
        (hquad p hp_pos).2, wp5AlphaZRhs_def, hur, huz, hvr, hvz,
        partialZ_negHalfLogPole hp_pos, partialZ_affinePoleTerm hp_pos huH,
        partialZ_affinePoleTerm hp_pos hvH]
      have halg := corner_z_alg (ζ := p.2 - z_c)
        (uHr := partialRho uHat p) (uHz := partialZ uHat p)
        (vHr := partialRho vHat p) (vHz := partialZ vHat p)
        (du := uHat p - uHat (0, z_c)) (dv := vHat p - vHat (0, z_c))
        hp_pos.ne' hr_pos.ne'
      linarith [halg]
    exact ⟨hqr_eq ▸ abs_pole_rho_remainder_le hp_pos hpδ hM (by norm_num) (by norm_num)
        huHr huHz hvHr hvHz hdu hdv,
      hqz_eq ▸ abs_pole_z_remainder_le hp_pos hpδ hM (by norm_num) (by norm_num)
        huHr huHz hvHr hvHz hdu hdv⟩
  obtain ⟨cHat, err, herr_cont, hR_ev⟩ :=
    exists_continuous_extension_of_bounded_partials hδ (by positivity) hdiff hbd_R
  refine ⟨cHat, err, herr_cont, ?_⟩
  filter_upwards [hR_ev] with p hp hρ
  have hRp := hp hρ
  have hr_ne : poleDist z_c p ≠ 0 := (poleDist_pos_of_fst_pos hρ).ne'
  have hm_eq : modFn p = -(1 / 2) * Real.log (poleDist z_c p) +
      ((poleDist z_c p + (p.2 - z_c)) / (4 * poleDist z_c p)) * (uHat p - uHat (0, z_c)) +
      ((poleDist z_c p - (p.2 - z_c)) / (4 * poleDist z_c p)) * (vHat p - vHat (0, z_c)) := by
    dsimp only [modFn, negHalfLogPole, affinePoleTerm]; field_simp [hr_ne]; ring
  dsimp only [R] at hRp; linarith

end CornerExpansion

/-! ### 3. Horizon Pole Expansions (Sections 6.2–6.3) -/

section HorizonExpansions

private theorem horizon_north_rho_alg {ρ ζ r uHr uHz vHr vHz du dv : ℝ}
    (hρ : ρ ≠ 0) (hr : r ≠ 0) (hsq : r ^ 2 = ρ ^ 2 + ζ ^ 2) :
    (ρ / 4) * (((r + ζ) / (ρ * r) + uHr) ^ 2 - (-1 / r + uHz) ^ 2 + vHr ^ 2 - vHz ^ 2 +
      ((r + ζ) / (ρ * r) + uHr) * vHr - (-1 / r + uHz) * vHz -
      (2 / ρ) * (((r + ζ) / (ρ * r) + uHr) + vHr)) -
    (-ρ / (2 * r ^ 2) + ((0 + (1 / 2) * (ζ / r)) * uHr - (1 / 2) * (ρ * ζ / r ^ 3) * du) +
      ((-(1 / 4) + (1 / 4) * (ζ / r)) * vHr - (1 / 4) * (ρ * ζ / r ^ 3) * dv)) =
    (ρ / (4 * r)) * (2 * uHz + 1 * vHz) +
      (ρ / 4) * (uHr ^ 2 - uHz ^ 2 + vHr ^ 2 - vHz ^ 2 + uHr * vHr - uHz * vHz) +
      (1 / 2) * ((ρ * ζ / r ^ 3) * du) + (1 / 4) * ((ρ * ζ / r ^ 3) * dv) := by
  field_simp [hρ, hr]; ring_nf
  simp only [show r ^ 3 = r * r ^ 2 by ring, hsq]; ring

private theorem horizon_north_z_alg {ρ ζ r uHr uHz vHr vHz du dv : ℝ}
    (hρ : ρ ≠ 0) (hr : r ≠ 0) :
    (ρ / 4) * (2 * ((r + ζ) / (ρ * r) + uHr) * (-1 / r + uHz) + 2 * vHr * vHz +
      ((r + ζ) / (ρ * r) + uHr) * vHz + (-1 / r + uHz) * vHr -
      (2 / ρ) * ((-1 / r + uHz) + vHz)) -
    (-ζ / (2 * r ^ 2) + ((0 + (1 / 2) * (ζ / r)) * uHz + (1 / 2) * (ρ ^ 2 / r ^ 3) * du) +
      ((-(1 / 4) + (1 / 4) * (ζ / r)) * vHz + (1 / 4) * (ρ ^ 2 / r ^ 3) * dv)) =
    (ρ / (4 * r)) * ((-2) * uHr + (-1) * vHr) +
      (ρ / 4) * (2 * uHr * uHz + 2 * vHr * vHz + uHr * vHz + uHz * vHr) +
      (-(1 / 2)) * ((ρ ^ 2 / r ^ 3) * du) + (-(1 / 4)) * ((ρ ^ 2 / r ^ 3) * dv) := by
  field_simp [hρ, hr]; ring

/-- North horizon pole expansion of the 5D conformal factor $\alpha$ near $N = (0, z_n)$ where
$u = G_{\{z > z_n\}} + \hat{u}_n$ and $v$ is $C^1$ (Sections 6.2–6.3, `\eqref{1haudh}`). -/
theorem wp5_alpha_expansion_horizon_north {u v α uHatN : ℝ × ℝ → ℝ}
    {U V : Set (ℝ × ℝ)} {z_n : ℝ}
    (hvac : IsWp5VacuumOn meridionalHalfPlane u v α)
    (hU : U ∈ 𝓝 (0, z_n)) (hV : V ∈ 𝓝 (0, z_n))
    (huHatN : ContDiffOn ℝ 1 uHatN U) (hv : ContDiffOn ℝ 1 v V)
    (hu_eq : ∀ᶠ p in 𝓝 (0, z_n), 0 < p.1 → u p = upperRayGreen z_n p + uHatN p) :
    ∃ c_n : ℝ, ∃ errN : ℝ × ℝ → ℝ, (∃ W ∈ 𝓝 (0, z_n), ContinuousOn errN W) ∧
      ∀ᶠ p in 𝓝 (0, z_n), 0 < p.1 →
        α p = -(1 / 2) * Real.log (poleDist z_n p) +
          ((p.2 - z_n) / (2 * poleDist z_n p)) * (uHatN p - uHatN (0, z_n)) +
          (((p.2 - z_n) - poleDist z_n p) / (4 * poleDist z_n p)) * (v p - v (0, z_n)) +
          c_n + errN p := by
  have hv_eq : ∀ᶠ p in 𝓝 (0, z_n), 0 < p.1 → v p = (0 : ℝ × ℝ → ℝ) p + v p :=
    Filter.Eventually.of_forall fun _ _ ↦ (zero_add _).symm
  obtain ⟨δ, hδ, M, hM, heq, hquad, hbd⟩ :=
    pole_nhds_setup hvac hU hV huHatN hv hu_eq hv_eq
  set B : Set (ℝ × ℝ) := ball (0, z_n) δ ∩ meridionalHalfPlane
  have hB_open : IsOpen B := isOpen_ball.inter isOpen_meridionalHalfPlane
  set modFn : ℝ × ℝ → ℝ := fun p ↦
    negHalfLogPole z_n p +
      affinePoleTerm 0 (1 / 2) z_n (uHatN (0, z_n)) uHatN p +
      affinePoleTerm (-(1 / 4)) (1 / 4) z_n (v (0, z_n)) v p
  set R : ℝ × ℝ → ℝ := fun p ↦ α p - modFn p
  have hdiff : ∀ p ∈ B, DifferentiableAt ℝ R p := fun p hp ↦ by
    obtain ⟨huH, hvH, hαd, _⟩ := hbd p hp
    exact hαd.sub (((differentiableAt_negHalfLogPole hp.2).add
      (differentiableAt_affinePoleTerm hp.2 huH)).add
      (differentiableAt_affinePoleTerm hp.2 hvH))
  have hbd_R : ∀ p ∈ B,
      |partialRho R p| ≤ 3 * M + 2 * δ * M ^ 2 ∧
        |partialZ R p| ≤ 3 * M + 2 * δ * M ^ 2 := by
    intro p hp
    obtain ⟨huH, hvH, hαd, hpδ, huHr, huHz, hdu, hvHr, hvHz, hdv⟩ := hbd p hp
    have hp_pos : 0 < p.1 := hp.2
    have hr_pos : 0 < poleDist z_n p := poleDist_pos_of_fst_pos hp_pos
    have hur : partialRho u p =
        (poleDist z_n p + (p.2 - z_n)) / (p.1 * poleDist z_n p) + partialRho uHatN p := by
      rw [partialRho_add_eqOn hB_open hp (fun q hq ↦ (heq q hq).1)
        (differentiableAt_upperRayGreen hp_pos) huH, partialRho_upperRayGreen hp_pos]
    have huz : partialZ u p = -1 / poleDist z_n p + partialZ uHatN p := by
      rw [partialZ_add_eqOn hB_open hp (fun q hq ↦ (heq q hq).1)
        (differentiableAt_upperRayGreen hp_pos) huH, partialZ_upperRayGreen hp_pos]
    have hqr_eq : partialRho R p =
        (p.1 / (4 * poleDist z_n p)) * (2 * partialZ uHatN p + 1 * partialZ v p) +
          (p.1 / 4) * (partialRho uHatN p ^ 2 - partialZ uHatN p ^ 2 +
            partialRho v p ^ 2 - partialZ v p ^ 2 +
            partialRho uHatN p * partialRho v p - partialZ uHatN p * partialZ v p) +
          (1 / 2) * ((p.1 * (p.2 - z_n) / poleDist z_n p ^ 3) * (uHatN p - uHatN (0, z_n))) +
          (1 / 4) * ((p.1 * (p.2 - z_n) / poleDist z_n p ^ 3) * (v p - v (0, z_n))) := by
      rw [show partialRho R p = _ from partialRho_sub_model hp_pos hαd
          (differentiableAt_negHalfLogPole hp_pos) huH hvH,
        (hquad p hp_pos).1, wp5AlphaRhoRhs_def, hur, huz,
        partialRho_negHalfLogPole hp_pos, partialRho_affinePoleTerm hp_pos huH,
        partialRho_affinePoleTerm hp_pos hvH]
      have halg := horizon_north_rho_alg (uHr := partialRho uHatN p) (uHz := partialZ uHatN p)
        (vHr := partialRho v p) (vHz := partialZ v p)
        (du := uHatN p - uHatN (0, z_n)) (dv := v p - v (0, z_n))
        hp_pos.ne' hr_pos.ne' (poleDist_sq z_n p)
      linarith [halg]
    have hqz_eq : partialZ R p =
        (p.1 / (4 * poleDist z_n p)) * ((-2) * partialRho uHatN p + (-1) * partialRho v p) +
          (p.1 / 4) * (2 * partialRho uHatN p * partialZ uHatN p +
            2 * partialRho v p * partialZ v p +
            partialRho uHatN p * partialZ v p + partialZ uHatN p * partialRho v p) +
          (-(1 / 2)) * ((p.1 ^ 2 / poleDist z_n p ^ 3) * (uHatN p - uHatN (0, z_n))) +
          (-(1 / 4)) * ((p.1 ^ 2 / poleDist z_n p ^ 3) * (v p - v (0, z_n))) := by
      rw [show partialZ R p = _ from partialZ_sub_model hp_pos hαd
          (differentiableAt_negHalfLogPole hp_pos) huH hvH,
        (hquad p hp_pos).2, wp5AlphaZRhs_def, hur, huz,
        partialZ_negHalfLogPole hp_pos, partialZ_affinePoleTerm hp_pos huH,
        partialZ_affinePoleTerm hp_pos hvH]
      have halg := horizon_north_z_alg (ζ := p.2 - z_n)
        (uHr := partialRho uHatN p) (uHz := partialZ uHatN p)
        (vHr := partialRho v p) (vHz := partialZ v p)
        (du := uHatN p - uHatN (0, z_n)) (dv := v p - v (0, z_n))
        hp_pos.ne' hr_pos.ne'
      linarith [halg]
    exact ⟨hqr_eq ▸ abs_pole_rho_remainder_le hp_pos hpδ hM (by norm_num) (by norm_num)
        huHr huHz hvHr hvHz hdu hdv,
      hqz_eq ▸ abs_pole_z_remainder_le hp_pos hpδ hM (by norm_num) (by norm_num)
        huHr huHz hvHr hvHz hdu hdv⟩
  obtain ⟨c_n, errN, herr_cont, hR_ev⟩ :=
    exists_continuous_extension_of_bounded_partials hδ (by positivity) hdiff hbd_R
  refine ⟨c_n, errN, herr_cont, ?_⟩
  filter_upwards [hR_ev] with p hp hρ
  have hRp := hp hρ
  have hr_ne : poleDist z_n p ≠ 0 := (poleDist_pos_of_fst_pos hρ).ne'
  have hm_eq : modFn p = -(1 / 2) * Real.log (poleDist z_n p) +
      ((p.2 - z_n) / (2 * poleDist z_n p)) * (uHatN p - uHatN (0, z_n)) +
      (((p.2 - z_n) - poleDist z_n p) / (4 * poleDist z_n p)) * (v p - v (0, z_n)) := by
    dsimp only [modFn, negHalfLogPole, affinePoleTerm]; field_simp [hr_ne]; ring
  dsimp only [R] at hRp; linarith

/-- South horizon pole expansion of the 5D conformal factor $\alpha$ near $S = (0, z_s)$ where
$u = G_{\{z < z_s\}} + \hat{u}_s$ and $v$ is $C^1$ (Sections 6.2–6.3). -/
theorem wp5_alpha_expansion_horizon_south {u v α uHatS : ℝ × ℝ → ℝ}
    {U V : Set (ℝ × ℝ)} {z_s : ℝ}
    (hvac : IsWp5VacuumOn meridionalHalfPlane u v α)
    (hU : U ∈ 𝓝 (0, z_s)) (hV : V ∈ 𝓝 (0, z_s))
    (huHatS : ContDiffOn ℝ 1 uHatS U) (hv : ContDiffOn ℝ 1 v V)
    (hu_eq : ∀ᶠ p in 𝓝 (0, z_s), 0 < p.1 → u p = lowerRayGreen z_s p + uHatS p) :
    ∃ c_s : ℝ, ∃ errS : ℝ × ℝ → ℝ, (∃ W ∈ 𝓝 (0, z_s), ContinuousOn errS W) ∧
      ∀ᶠ p in 𝓝 (0, z_s), 0 < p.1 →
        α p = -(1 / 2) * Real.log (poleDist z_s p) -
          ((p.2 - z_s) / (2 * poleDist z_s p)) * (uHatS p - uHatS (0, z_s)) -
          (((p.2 - z_s) + poleDist z_s p) / (4 * poleDist z_s p)) * (v p - v (0, z_s)) +
          c_s + errS p := by
  have hvac_r := isWp5VacuumOn_reflectZ hvac
  have hU_r : reflectZ ⁻¹' U ∈ 𝓝 (0, -z_s) :=
    tendsto_reflectZ (-z_s) (by simpa only [neg_neg] using hU)
  have hV_r : reflectZ ⁻¹' V ∈ 𝓝 (0, -z_s) :=
    tendsto_reflectZ (-z_s) (by simpa only [neg_neg] using hV)
  have huHatS_r : ContDiffOn ℝ 1 (uHatS ∘ reflectZ) (reflectZ ⁻¹' U) :=
    huHatS.comp contDiff_reflectZ.contDiffOn fun _ h ↦ h
  have hv_r : ContDiffOn ℝ 1 (v ∘ reflectZ) (reflectZ ⁻¹' V) :=
    hv.comp contDiff_reflectZ.contDiffOn fun _ h ↦ h
  have hu_eq_r : ∀ᶠ p in 𝓝 (0, -z_s), 0 < p.1 →
      (u ∘ reflectZ) p = upperRayGreen (-z_s) p + (uHatS ∘ reflectZ) p := by
    have h_ev := (tendsto_reflectZ (-z_s)).eventually (by simpa only [neg_neg] using hu_eq)
    filter_upwards [h_ev] with p hp hρ
    have hp1 := hp hρ
    dsimp only [Function.comp_def] at hp1 ⊢
    rwa [lowerRayGreen_reflectZ] at hp1
  obtain ⟨c_s, err, ⟨W, hW, herr⟩, hα⟩ :=
    wp5_alpha_expansion_horizon_north hvac_r hU_r hV_r huHatS_r hv_r hu_eq_r
  refine ⟨c_s, err ∘ reflectZ,
    ⟨reflectZ ⁻¹' W, tendsto_reflectZ z_s hW,
      herr.comp continuous_reflectZ.continuousOn fun _ h ↦ h⟩, ?_⟩
  filter_upwards [(tendsto_reflectZ z_s).eventually hα] with p hp hρ
  have hp1 := hp hρ
  dsimp only [Function.comp_def] at hp1 ⊢
  rw [reflectZ_reflectZ, poleDist_reflectZ, neg_neg] at hp1
  have h0 : reflectZ (0, -z_s) = (0, z_s) := by simp [reflectZ]
  rw [h0] at hp1
  have h2 : (reflectZ p).2 - (-z_s) = -(p.2 - z_s) := by simp [reflectZ]; ring
  rw [h2] at hp1
  rw [show (-(p.2 - z_s) / (2 * poleDist z_s p)) =
      -((p.2 - z_s) / (2 * poleDist z_s p)) by ring,
    show (-(p.2 - z_s) - poleDist z_s p) / (4 * poleDist z_s p) =
      -(((p.2 - z_s) + poleDist z_s p) / (4 * poleDist z_s p)) by ring] at hp1
  linarith

end HorizonExpansions

/-! ### 4. Negative-Mass Singularity Pole Expansions (Sections 6.4–6.5) -/

section NmsExpansions

private theorem nms_north_rho_alg {ρ ζ r uBr uBz vTr vTz du dv : ℝ}
    (hρ : ρ ≠ 0) (hr : r ≠ 0) (hsq : r ^ 2 = ρ ^ 2 + ζ ^ 2) :
    (ρ / 4) * ((2 / ρ + uBr) ^ 2 - uBz ^ 2 + ((r - ζ) / (ρ * r) + vTr) ^ 2 - (1 / r + vTz) ^ 2 +
      (2 / ρ + uBr) * ((r - ζ) / (ρ * r) + vTr) - uBz * (1 / r + vTz) -
      (2 / ρ) * ((2 / ρ + uBr) + ((r - ζ) / (ρ * r) + vTr))) -
    ((1 / 2) * ((r - ζ) / (ρ * r) - ρ / r ^ 2) +
      ((3 / 4 + -(1 / 4) * (ζ / r)) * uBr - -(1 / 4) * (ρ * ζ / r ^ 3) * du) +
      ((1 / 2 + -(1 / 2) * (ζ / r)) * vTr - -(1 / 2) * (ρ * ζ / r ^ 3) * dv)) =
    (ρ / (4 * r)) * ((-1) * uBz + (-2) * vTz) +
      (ρ / 4) * (uBr ^ 2 - uBz ^ 2 + vTr ^ 2 - vTz ^ 2 + uBr * vTr - uBz * vTz) +
      (-(1 / 4)) * ((ρ * ζ / r ^ 3) * du) + (-(1 / 2)) * ((ρ * ζ / r ^ 3) * dv) := by
  field_simp [hρ, hr]; ring_nf
  simp only [show r ^ 3 = r * r ^ 2 by ring, hsq]; ring

private theorem nms_north_z_alg {ρ ζ r uBr uBz vTr vTz du dv : ℝ}
    (hρ : ρ ≠ 0) (hr : r ≠ 0) :
    (ρ / 4) * (2 * (2 / ρ + uBr) * uBz + 2 * ((r - ζ) / (ρ * r) + vTr) * (1 / r + vTz) +
      (2 / ρ + uBr) * (1 / r + vTz) + uBz * ((r - ζ) / (ρ * r) + vTr) -
      (2 / ρ) * (uBz + (1 / r + vTz))) -
    ((r - ζ) / (2 * r ^ 2) +
      ((3 / 4 + -(1 / 4) * (ζ / r)) * uBz + -(1 / 4) * (ρ ^ 2 / r ^ 3) * du) +
      ((1 / 2 + -(1 / 2) * (ζ / r)) * vTz + -(1 / 2) * (ρ ^ 2 / r ^ 3) * dv)) =
    (ρ / (4 * r)) * (1 * uBr + 2 * vTr) +
      (ρ / 4) * (2 * uBr * uBz + 2 * vTr * vTz + uBr * vTz + uBz * vTr) +
      (1 / 4) * ((ρ ^ 2 / r ^ 3) * du) + (1 / 2) * ((ρ ^ 2 / r ^ 3) * dv) := by
  field_simp [hρ, hr]; ring

/-- North NMS pole expansion of the 5D conformal factor $\alpha$ near $N = (0, z_n)$ where
$u = 2\log\rho + \bar{u}$ and $v = G_{\{z < z_n\}} + \tilde{v}_n$ (Sections 6.4–6.5,
`\eqref{+++++}`). -/
theorem wp5_alpha_expansion_nms_north {u v α uBar vTildeN : ℝ × ℝ → ℝ}
    {U V : Set (ℝ × ℝ)} {z_n : ℝ}
    (hvac : IsWp5VacuumOn meridionalHalfPlane u v α)
    (hU : U ∈ 𝓝 (0, z_n)) (hV : V ∈ 𝓝 (0, z_n))
    (huBar : ContDiffOn ℝ 1 uBar U) (hvTildeN : ContDiffOn ℝ 1 vTildeN V)
    (hu_eq : ∀ᶠ p in 𝓝 (0, z_n), 0 < p.1 → u p = zAxisGreen p + uBar p)
    (hv_eq : ∀ᶠ p in 𝓝 (0, z_n), 0 < p.1 → v p = lowerRayGreen z_n p + vTildeN p) :
    ∃ c_n : ℝ, ∃ errN : ℝ × ℝ → ℝ, (∃ W ∈ 𝓝 (0, z_n), ContinuousOn errN W) ∧
      ∀ᶠ p in 𝓝 (0, z_n), 0 < p.1 →
        α p = (1 / 2) * Real.log ((poleDist z_n p + (p.2 - z_n)) / poleDist z_n p) +
          ((1 / 2) + (p.1 ^ 2 / (4 * poleDist z_n p * (poleDist z_n p + (p.2 - z_n))))) *
            (uBar p - uBar (0, z_n)) +
          (p.1 ^ 2 / (2 * poleDist z_n p * (poleDist z_n p + (p.2 - z_n)))) *
            (vTildeN p - vTildeN (0, z_n)) + c_n + errN p := by
  obtain ⟨δ, hδ, M, hM, heq, hquad, hbd⟩ :=
    pole_nhds_setup hvac hU hV huBar hvTildeN hu_eq hv_eq
  set B : Set (ℝ × ℝ) := ball (0, z_n) δ ∩ meridionalHalfPlane
  have hB_open : IsOpen B := isOpen_ball.inter isOpen_meridionalHalfPlane
  set modFn : ℝ × ℝ → ℝ := fun p ↦
    halfLowerLogRatio z_n p +
      affinePoleTerm (3 / 4) (-(1 / 4)) z_n (uBar (0, z_n)) uBar p +
      affinePoleTerm (1 / 2) (-(1 / 2)) z_n (vTildeN (0, z_n)) vTildeN p
  set R : ℝ × ℝ → ℝ := fun p ↦ α p - modFn p
  have hdiff : ∀ p ∈ B, DifferentiableAt ℝ R p := fun p hp ↦ by
    obtain ⟨huB, hvT, hαd, _⟩ := hbd p hp
    exact hαd.sub (((differentiableAt_halfLowerLogRatio hp.2).add
      (differentiableAt_affinePoleTerm hp.2 huB)).add
      (differentiableAt_affinePoleTerm hp.2 hvT))
  have hbd_R : ∀ p ∈ B,
      |partialRho R p| ≤ 3 * M + 2 * δ * M ^ 2 ∧
        |partialZ R p| ≤ 3 * M + 2 * δ * M ^ 2 := by
    intro p hp
    obtain ⟨huB, hvT, hαd, hpδ, huBr, huBz, hdu, hvTr, hvTz, hdv⟩ := hbd p hp
    have hp_pos : 0 < p.1 := hp.2
    have hr_pos : 0 < poleDist z_n p := poleDist_pos_of_fst_pos hp_pos
    have hur : partialRho u p = 2 / p.1 + partialRho uBar p := by
      rw [partialRho_add_eqOn hB_open hp (fun q hq ↦ (heq q hq).1)
        (differentiableAt_zAxisGreen hp_pos) huB, partialRho_zAxisGreen hp_pos]
    have huz : partialZ u p = partialZ uBar p := by
      rw [partialZ_add_eqOn hB_open hp (fun q hq ↦ (heq q hq).1)
        (differentiableAt_zAxisGreen hp_pos) huB, partialZ_zAxisGreen, zero_add]
    have hvr : partialRho v p =
        (poleDist z_n p - (p.2 - z_n)) / (p.1 * poleDist z_n p) + partialRho vTildeN p := by
      rw [partialRho_add_eqOn hB_open hp (fun q hq ↦ (heq q hq).2)
        (differentiableAt_lowerRayGreen hp_pos) hvT, partialRho_lowerRayGreen hp_pos]
    have hvz : partialZ v p = 1 / poleDist z_n p + partialZ vTildeN p := by
      rw [partialZ_add_eqOn hB_open hp (fun q hq ↦ (heq q hq).2)
        (differentiableAt_lowerRayGreen hp_pos) hvT, partialZ_lowerRayGreen hp_pos]
    have hqr_eq : partialRho R p =
        (p.1 / (4 * poleDist z_n p)) * ((-1) * partialZ uBar p + (-2) * partialZ vTildeN p) +
          (p.1 / 4) * (partialRho uBar p ^ 2 - partialZ uBar p ^ 2 +
            partialRho vTildeN p ^ 2 - partialZ vTildeN p ^ 2 +
            partialRho uBar p * partialRho vTildeN p - partialZ uBar p * partialZ vTildeN p) +
          (-(1 / 4)) * ((p.1 * (p.2 - z_n) / poleDist z_n p ^ 3) * (uBar p - uBar (0, z_n))) +
          (-(1 / 2)) * ((p.1 * (p.2 - z_n) / poleDist z_n p ^ 3) *
            (vTildeN p - vTildeN (0, z_n))) := by
      rw [show partialRho R p = _ from partialRho_sub_model hp_pos hαd
          (differentiableAt_halfLowerLogRatio hp_pos) huB hvT,
        (hquad p hp_pos).1, wp5AlphaRhoRhs_def, hur, huz, hvr, hvz,
        partialRho_halfLowerLogRatio hp_pos, partialRho_affinePoleTerm hp_pos huB,
        partialRho_affinePoleTerm hp_pos hvT]
      have halg := nms_north_rho_alg (uBr := partialRho uBar p) (uBz := partialZ uBar p)
        (vTr := partialRho vTildeN p) (vTz := partialZ vTildeN p)
        (du := uBar p - uBar (0, z_n)) (dv := vTildeN p - vTildeN (0, z_n))
        hp_pos.ne' hr_pos.ne' (poleDist_sq z_n p)
      linarith [halg]
    have hqz_eq : partialZ R p =
        (p.1 / (4 * poleDist z_n p)) * (1 * partialRho uBar p + 2 * partialRho vTildeN p) +
          (p.1 / 4) * (2 * partialRho uBar p * partialZ uBar p +
            2 * partialRho vTildeN p * partialZ vTildeN p +
            partialRho uBar p * partialZ vTildeN p + partialZ uBar p * partialRho vTildeN p) +
          (1 / 4) * ((p.1 ^ 2 / poleDist z_n p ^ 3) * (uBar p - uBar (0, z_n))) +
          (1 / 2) * ((p.1 ^ 2 / poleDist z_n p ^ 3) * (vTildeN p - vTildeN (0, z_n))) := by
      rw [show partialZ R p = _ from partialZ_sub_model hp_pos hαd
          (differentiableAt_halfLowerLogRatio hp_pos) huB hvT,
        (hquad p hp_pos).2, wp5AlphaZRhs_def, hur, huz, hvr, hvz,
        partialZ_halfLowerLogRatio hp_pos, partialZ_affinePoleTerm hp_pos huB,
        partialZ_affinePoleTerm hp_pos hvT]
      have halg := nms_north_z_alg (ζ := p.2 - z_n)
        (uBr := partialRho uBar p) (uBz := partialZ uBar p)
        (vTr := partialRho vTildeN p) (vTz := partialZ vTildeN p)
        (du := uBar p - uBar (0, z_n)) (dv := vTildeN p - vTildeN (0, z_n))
        hp_pos.ne' hr_pos.ne'
      linarith [halg]
    exact ⟨hqr_eq ▸ abs_pole_rho_remainder_le hp_pos hpδ hM (by norm_num) (by norm_num)
        huBr huBz hvTr hvTz hdu hdv,
      hqz_eq ▸ abs_pole_z_remainder_le hp_pos hpδ hM (by norm_num) (by norm_num)
        huBr huBz hvTr hvTz hdu hdv⟩
  obtain ⟨c_n, errN, herr_cont, hR_ev⟩ :=
    exists_continuous_extension_of_bounded_partials hδ (by positivity) hdiff hbd_R
  refine ⟨c_n, errN, herr_cont, ?_⟩
  filter_upwards [hR_ev] with p hp hρ
  have hRp := hp hρ
  have hr_ne : poleDist z_n p ≠ 0 := (poleDist_pos_of_fst_pos hρ).ne'
  have hL_ne : poleDist z_n p + (p.2 - z_n) ≠ 0 := by
    rw [← lowerRayArg_def]; exact (lowerRayArg_pos_of_fst_pos hρ).ne'
  have hsq : poleDist z_n p ^ 2 = p.1 ^ 2 + (p.2 - z_n) ^ 2 := poleDist_sq z_n p
  have hm_eq : modFn p =
      (1 / 2) * Real.log ((poleDist z_n p + (p.2 - z_n)) / poleDist z_n p) +
        ((1 / 2) + (p.1 ^ 2 / (4 * poleDist z_n p * (poleDist z_n p + (p.2 - z_n))))) *
          (uBar p - uBar (0, z_n)) +
        (p.1 ^ 2 / (2 * poleDist z_n p * (poleDist z_n p + (p.2 - z_n)))) *
          (vTildeN p - vTildeN (0, z_n)) := by
    dsimp only [modFn, halfLowerLogRatio, affinePoleTerm]
    rw [lowerRayGreen_def, lowerRayArg_def, Real.log_div hL_ne hr_ne]
    have h1 : 3 / 4 + -(1 / 4) * ((p.2 - z_n) / poleDist z_n p) =
        1 / 2 + p.1 ^ 2 / (4 * poleDist z_n p * (poleDist z_n p + (p.2 - z_n))) := by
      field_simp [hr_ne, hL_ne]; linarith
    have h2 : 1 / 2 + -(1 / 2) * ((p.2 - z_n) / poleDist z_n p) =
        p.1 ^ 2 / (2 * poleDist z_n p * (poleDist z_n p + (p.2 - z_n))) := by
      field_simp [hr_ne, hL_ne]; linarith
    rw [h1, h2]
  dsimp only [R] at hRp; linarith

/-- South NMS pole expansion of the 5D conformal factor $\alpha$ near $S = (0, z_s)$ where
$u = 2\log\rho + \bar{u}$ and $v = G_{\{z > z_s\}} + \tilde{v}_s$ (Sections 6.4–6.5,
`\eqref{-----}`, `\eqref{-----1}`). -/
theorem wp5_alpha_expansion_nms_south {u v α uBar vTildeS : ℝ × ℝ → ℝ}
    {U V : Set (ℝ × ℝ)} {z_s : ℝ}
    (hvac : IsWp5VacuumOn meridionalHalfPlane u v α)
    (hU : U ∈ 𝓝 (0, z_s)) (hV : V ∈ 𝓝 (0, z_s))
    (huBar : ContDiffOn ℝ 1 uBar U) (hvTildeS : ContDiffOn ℝ 1 vTildeS V)
    (hu_eq : ∀ᶠ p in 𝓝 (0, z_s), 0 < p.1 → u p = zAxisGreen p + uBar p)
    (hv_eq : ∀ᶠ p in 𝓝 (0, z_s), 0 < p.1 → v p = upperRayGreen z_s p + vTildeS p) :
    ∃ c_s : ℝ, ∃ errS : ℝ × ℝ → ℝ, (∃ W ∈ 𝓝 (0, z_s), ContinuousOn errS W) ∧
      ∀ᶠ p in 𝓝 (0, z_s), 0 < p.1 →
        α p = (1 / 2) * Real.log ((poleDist z_s p - (p.2 - z_s)) / poleDist z_s p) +
          ((1 / 2) + (p.1 ^ 2 / (4 * poleDist z_s p * (poleDist z_s p - (p.2 - z_s))))) *
            (uBar p - uBar (0, z_s)) +
          (p.1 ^ 2 / (2 * poleDist z_s p * (poleDist z_s p - (p.2 - z_s)))) *
            (vTildeS p - vTildeS (0, z_s)) + c_s + errS p := by
  have hvac_r := isWp5VacuumOn_reflectZ hvac
  have hU_r : reflectZ ⁻¹' U ∈ 𝓝 (0, -z_s) :=
    tendsto_reflectZ (-z_s) (by simpa only [neg_neg] using hU)
  have hV_r : reflectZ ⁻¹' V ∈ 𝓝 (0, -z_s) :=
    tendsto_reflectZ (-z_s) (by simpa only [neg_neg] using hV)
  have huBar_r : ContDiffOn ℝ 1 (uBar ∘ reflectZ) (reflectZ ⁻¹' U) :=
    huBar.comp contDiff_reflectZ.contDiffOn fun _ h ↦ h
  have hvTildeS_r : ContDiffOn ℝ 1 (vTildeS ∘ reflectZ) (reflectZ ⁻¹' V) :=
    hvTildeS.comp contDiff_reflectZ.contDiffOn fun _ h ↦ h
  have hu_eq_r : ∀ᶠ p in 𝓝 (0, -z_s), 0 < p.1 →
      (u ∘ reflectZ) p = zAxisGreen p + (uBar ∘ reflectZ) p := by
    have h_ev := (tendsto_reflectZ (-z_s)).eventually (by simpa only [neg_neg] using hu_eq)
    filter_upwards [h_ev] with p hp hρ
    have hp1 := hp hρ
    dsimp only [Function.comp_def] at hp1 ⊢
    rwa [zAxisGreen_reflectZ] at hp1
  have hv_eq_r : ∀ᶠ p in 𝓝 (0, -z_s), 0 < p.1 →
      (v ∘ reflectZ) p = lowerRayGreen (-z_s) p + (vTildeS ∘ reflectZ) p := by
    have h_ev := (tendsto_reflectZ (-z_s)).eventually (by simpa only [neg_neg] using hv_eq)
    filter_upwards [h_ev] with p hp hρ
    have hp1 := hp hρ
    dsimp only [Function.comp_def] at hp1 ⊢
    rwa [upperRayGreen_reflectZ] at hp1
  obtain ⟨c_s, err, ⟨W, hW, herr⟩, hα⟩ :=
    wp5_alpha_expansion_nms_north hvac_r hU_r hV_r huBar_r hvTildeS_r hu_eq_r hv_eq_r
  refine ⟨c_s, err ∘ reflectZ,
    ⟨reflectZ ⁻¹' W, tendsto_reflectZ z_s hW,
      herr.comp continuous_reflectZ.continuousOn fun _ h ↦ h⟩, ?_⟩
  filter_upwards [(tendsto_reflectZ z_s).eventually hα] with p hp hρ
  have hp1 := hp hρ
  dsimp only [Function.comp_def] at hp1 ⊢
  rw [reflectZ_reflectZ, poleDist_reflectZ, neg_neg] at hp1
  have h0 : reflectZ (0, -z_s) = (0, z_s) := by simp [reflectZ]
  rw [h0] at hp1
  have h1 : (reflectZ p).1 = p.1 := rfl
  have h2 : (reflectZ p).2 - (-z_s) = -(p.2 - z_s) := by simp [reflectZ]; ring
  rw [h1, h2] at hp1
  simpa only [sub_neg_eq_add, ← sub_eq_add_neg] using hp1

end NmsExpansions

/-! ### 5. Uniform $Q_5$ Rod Decay Along Vertical Slices (Section 6) -/

section UniformRodDecay

/-- Uniform decay as $\rho \to 0^+$ of $\rho Q_5(f, g)(\rho, z)$ over compact interior
subintervals $[z_s + \varepsilon, z_n - \varepsilon]$ of an open axis rod $\{0\} \times
(z_s, z_n)$ on a neighborhood of which $f$ and $g$ are $C^1$. -/
theorem wp5_unif_rod_decay_of_contDiffOn
    {f g : ℝ × ℝ → ℝ} {W : Set (ℝ × ℝ)} {z_s z_n : ℝ}
    (hW : IsOpen W) (hsub : ∀ z ∈ Ioo z_s z_n, ((0 : ℝ), z) ∈ W)
    (hf : ContDiffOn ℝ 1 f W) (hg : ContDiffOn ℝ 1 g W) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ E : ℝ → ℝ, Tendsto E (𝓝[>] 0) (𝓝 0) ∧
      ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ z ∈ Icc (z_s + ε) (z_n - ε),
        |ρ * (2 * partialRho f (ρ, z) * partialZ f (ρ, z) +
          2 * partialRho g (ρ, z) * partialZ g (ρ, z) +
          partialRho f (ρ, z) * partialZ g (ρ, z) +
          partialZ f (ρ, z) * partialRho g (ρ, z))| ≤ E ρ := by
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  obtain ⟨δ₁, hδ₁, M₁, hM₁, hbd₁⟩ := exists_unif_rod_bound_of_contDiffOn hW hsub hf hε
  obtain ⟨δ₂, hδ₂, M₂, hM₂, hbd₂⟩ := exists_unif_rod_bound_of_contDiffOn hW hsub hg hε
  set δ : ℝ := min δ₁ δ₂
  set M : ℝ := max M₁ M₂
  have hδ : 0 < δ := lt_min hδ₁ hδ₂
  have hM : 0 ≤ M := le_trans hM₁ (le_max_left _ _)
  refine ⟨fun ρ ↦ (6 * M ^ 2) * ρ, ?_, ?_⟩
  · have hc : Continuous fun ρ : ℝ ↦ (6 * M ^ 2) * ρ := continuous_const.mul continuous_id
    simpa using tendsto_nhdsWithin_of_tendsto_nhds (hc.tendsto 0)
  · filter_upwards [Ioo_mem_nhdsGT hδ] with ρ hρ z hz
    obtain ⟨hfr, hfz⟩ := hbd₁ ρ ⟨hρ.1, lt_of_lt_of_le hρ.2 (min_le_left _ _)⟩ z hz
    obtain ⟨hgr, hgz⟩ := hbd₂ ρ ⟨hρ.1, lt_of_lt_of_le hρ.2 (min_le_right _ _)⟩ z hz
    have hq := abs_quad_Q5_le (ρ := ρ) (δ := ρ) (M := M) hρ.1 le_rfl hM
      (hfr.trans (le_max_left _ _)) (hfz.trans (le_max_left _ _))
      (hgr.trans (le_max_right _ _)) (hgz.trans (le_max_right _ _))
    have h_eq : ρ * (2 * partialRho f (ρ, z) * partialZ f (ρ, z) +
        2 * partialRho g (ρ, z) * partialZ g (ρ, z) +
        partialRho f (ρ, z) * partialZ g (ρ, z) +
        partialZ f (ρ, z) * partialRho g (ρ, z)) =
        4 * ((ρ / 4) * (2 * partialRho f (ρ, z) * partialZ f (ρ, z) +
          2 * partialRho g (ρ, z) * partialZ g (ρ, z) +
          partialRho f (ρ, z) * partialZ g (ρ, z) +
          partialZ f (ρ, z) * partialRho g (ρ, z))) := by ring
    rw [h_eq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    linarith

end UniformRodDecay

end Papers.arxiv_2105_13260
