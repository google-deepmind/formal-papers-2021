module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Péter E. Frenkel, "Classical simulations of
   communication channels", arXiv:2101.10985 (v4), https://arxiv.org/abs/2101.10985, DOI:
   https://doi.org/10.22331/q-2022-06-29-751. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2101_10985.GeneralProbabilistic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
public import Mathlib.Topology.MetricSpace.Basic

import Mathlib.Analysis.Convex.Radon
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.Analysis.Normed.Affine.Convex
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Pi

/-!
# Minkowski Measure of Asymmetry and the Regular Octahedron

Formalizes the remainder of Section 1.1 of Péter E. Frenkel, *Classical simulations of
communication channels* (`arXiv:2101.10985v4`): Proposition 1.3 (`inf.stor S = asymm S + 1`, via
Helly's theorem and Hahn–Banach separation) and Corollary 1.4 (computing `asymm`, `inf.stor`,
`aff.dim`, `lin.dim`, and `sign.dim` for the regular octahedron).

## Main declarations
- `Papers.arxiv_2101_10985.asymm_chord_bound`: chord-segment bound for the Minkowski asymmetry
  homothety witness.
- `Papers.arxiv_2101_10985.infStor_eq_asymm_add_one`: Proposition 1.3 (`infStor S = asymm S + 1`).
- `Papers.arxiv_2101_10985.regularOctahedron`: regular octahedron `{x ∈ ℝ³ | ∑ i, |x i| ≤ 1}`.
- `Papers.arxiv_2101_10985.affDim_regularOctahedron`,
  `Papers.arxiv_2101_10985.linDim_regularOctahedron`,
  `Papers.arxiv_2101_10985.asymm_regularOctahedron`,
  `Papers.arxiv_2101_10985.infStor_regularOctahedron`,
  `Papers.arxiv_2101_10985.signDim_regularOctahedron`: Corollary 1.4.

## Source correspondence
- `asymm_chord_bound`, `infStor_eq_asymm_add_one`:
  `main.tex`, Section 1.1, Proposition 1.3 (``,
  lines 196–213).
- `regularOctahedron`, `affDim_regularOctahedron`, `linDim_regularOctahedron`,
  `asymm_regularOctahedron`, `infStor_regularOctahedron`, `signDim_regularOctahedron`:
  `main.tex`, Section 1.1, Corollary 1.4 (lines 215–225).

## Formalization Notes
None.
-/

namespace Papers.arxiv_2101_10985

open scoped BigOperators Matrix Pointwise

public section

section Helpers

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

private def affSub (S : Set V) : Set (affineSpan ℝ S) :=
  {x | (x : V) ∈ S}

private lemma affSub_nonempty {S : Set V} (hS : S.Nonempty) : (affSub S).Nonempty := by
  rcases hS with ⟨x, hx⟩
  exact ⟨⟨x, subset_affineSpan ℝ S hx⟩, hx⟩

private lemma val_image_affSub (S : Set V) :
    ((↑) : affineSpan ℝ S → V) '' affSub S = S := by
  ext y
  simp only [Set.mem_image, affSub, Set.mem_ofPred_eq, Subtype.exists, exists_prop]
  exact ⟨fun ⟨_, _, hw, hwy⟩ ↦ hwy ▸ hw, fun hy ↦ ⟨y, subset_affineSpan ℝ S hy, hy, rfl⟩⟩

private lemma isCompact_affSub {S : Set V} (hS : IsCompact S) : IsCompact (affSub S) := by
  rw [Topology.IsInducing.subtypeVal.isCompact_iff, val_image_affSub]
  exact hS

private lemma affineSpan_affSub (S : Set V) [Nonempty (affineSpan ℝ S)] :
    affineSpan ℝ (affSub S) = ⊤ := by
  rw [eq_top_iff]
  rintro x _
  have hmap : AffineSubspace.map (affineSpan ℝ S).subtype (affineSpan ℝ (affSub S)) =
      affineSpan ℝ S := by
    rw [AffineSubspace.map_span]
    change affineSpan ℝ (((↑) : affineSpan ℝ S → V) '' affSub S) = affineSpan ℝ S
    rw [val_image_affSub]
  have hx' : (x : V) ∈ AffineSubspace.map (affineSpan ℝ S).subtype (affineSpan ℝ (affSub S)) := by
    rw [hmap]; exact x.2
  rcases hx' with ⟨y, hy, hyx⟩
  rwa [← Subtype.ext hyx]

private lemma sum_affineMap_apply {P V' : Type*} [AddCommGroup V'] [Module ℝ V']
    [AddTorsor V' P] {ι : Type*} (s : Finset ι) (f : ι → P →ᵃ[ℝ] ℝ) (x : P) :
    (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact congrArg (f a x + ·) ih

private lemma effectMax_attained [FiniteDimensional ℝ V] {S : Set V} [Nonempty (affineSpan ℝ S)]
    (hS_comp : IsCompact S) (hS_ne : S.Nonempty) (e : (affineSpan ℝ S) →ᵃ[ℝ] ℝ) :
    ∃ x : affineSpan ℝ S, (x : V) ∈ S ∧ e x = effectMax S e := by
  have hcomp : IsCompact ((fun x : affineSpan ℝ S ↦ e x) '' affSub S) :=
    (isCompact_affSub hS_comp).image (AffineMap.continuous_of_finiteDimensional e)
  obtain ⟨x, hx, hxeq⟩ := hcomp.sSup_mem ((affSub_nonempty hS_ne).image _)
  exact ⟨x, hx, hxeq⟩

private lemma le_effectMax [FiniteDimensional ℝ V] {S : Set V} [Nonempty (affineSpan ℝ S)]
    (hS_comp : IsCompact S) (e : (affineSpan ℝ S) →ᵃ[ℝ] ℝ)
    {x : affineSpan ℝ S} (hx : (x : V) ∈ S) :
    e x ≤ effectMax S e :=
  le_csSup ((isCompact_affSub hS_comp).image
    (AffineMap.continuous_of_finiteDimensional e)).bddAbove ⟨x, hx, rfl⟩

private lemma effectMax_le {S : Set V} [Nonempty (affineSpan ℝ S)]
    (hS_ne : S.Nonempty) (e : (affineSpan ℝ S) →ᵃ[ℝ] ℝ)
    {c : ℝ} (hc : ∀ x : affineSpan ℝ S, (x : V) ∈ S → e x ≤ c) :
    effectMax S e ≤ c := by
  refine csSup_le ((affSub_nonempty hS_ne).image _) ?_
  rintro _ ⟨x, hx, rfl⟩
  exact hc x hx

end Helpers

section Proposition1_3

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- If `O` satisfies the homothety condition `(x - O) = -m • (y - O)` on `S` (with `S` convex and
`m ≥ 1`), then for every chord `AOB` with `A, B` in the relative frontier of `S`,
`‖B - O‖ ≤ m * ‖O - A‖`. -/
theorem asymm_chord_bound {S : Set V} [Nonempty (affineSpan ℝ S)]
    (hS_comp : IsCompact S) (hS_conv : Convex ℝ S) {m : ℝ} (hm : 1 ≤ m)
    {O : affineSpan ℝ S}
    (hO : ∀ x : affineSpan ℝ S, (x : V) ∈ S →
      ∃ y : affineSpan ℝ S, (y : V) ∈ S ∧ (x : V) - (O : V) = -m • ((y : V) - (O : V)))
    {A B : affineSpan ℝ S} (hA : A ∈ frontier {x : affineSpan ℝ S | (x : V) ∈ S})
    (hB : B ∈ frontier {x : affineSpan ℝ S | (x : V) ∈ S})
    (hseg : (O : V) ∈ segment ℝ (A : V) (B : V)) :
    ‖(B : V) - (O : V)‖ ≤ m * ‖(O : V) - (A : V)‖ := by
  rcases hseg with ⟨a, b, ha, hb, hab, hO_comb⟩
  have hAO : (O : V) - (A : V) = b • ((B : V) - (A : V)) := by
    have : (A : V) = (a + b) • (A : V) := by rw [hab, one_smul]
    calc (O : V) - (A : V) = (a • (A : V) + b • (B : V)) - (a + b) • (A : V) := by
          rw [hO_comb, ← this]
      _ = b • ((B : V) - (A : V)) := by module
  have hBO : (B : V) - (O : V) = a • ((B : V) - (A : V)) := by
    have : (B : V) = (a + b) • (B : V) := by rw [hab, one_smul]
    calc (B : V) - (O : V) = (a + b) • (B : V) - (a • (A : V) + b • (B : V)) := by
          rw [hO_comb, ← this]
      _ = a • ((B : V) - (A : V)) := by module
  rw [hBO, hAO, norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  by_cases hBA : (B : V) = (A : V)
  · simp [hBA]
  · have hBA_pos : 0 < ‖(B : V) - (A : V)‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hBA)
    suffices h_ab : a ≤ m * b by
      calc a * ‖(B : V) - (A : V)‖ ≤ (m * b) * ‖(B : V) - (A : V)‖ :=
            mul_le_mul_of_nonneg_right h_ab hBA_pos.le
        _ = m * (b * ‖(B : V) - (A : V)‖) := mul_assoc _ _ _
    by_contra h_gt
    push Not at h_gt
    have hB_mem : (B : V) ∈ S := by
      have : B ∈ closure (affSub S) := hB.1
      rwa [(isCompact_affSub hS_comp).isClosed.closure_eq] at this
    rcases hO B hB_mem with ⟨y, hyS, hy_eq⟩
    let E := (affineSpan ℝ S).direction
    let ψ : affineSpan ℝ S ≃ᵃ[ℝ] E := (AffineEquiv.vaddConst ℝ O).symm
    let K₀ : Set E := ψ '' affSub S
    have hK₀_conv : Convex ℝ K₀ := by
      rintro _ ⟨x₁, hx₁, rfl⟩ _ ⟨x₂, hx₂, rfl⟩ c₁ c₂ hc₁ hc₂ hc12
      have hmem : c₁ • (x₁ : V) + c₂ • (x₂ : V) ∈ S := hS_conv hx₁ hx₂ hc₁ hc₂ hc12
      refine ⟨⟨c₁ • (x₁ : V) + c₂ • (x₂ : V), subset_affineSpan ℝ S hmem⟩, hmem, ?_⟩
      apply Subtype.ext
      change c₁ • (x₁ : V) + c₂ • (x₂ : V) -ᵥ (O : V) =
        c₁ • ((x₁ : V) -ᵥ (O : V)) + c₂ • ((x₂ : V) -ᵥ (O : V))
      simp only [vsub_eq_sub]
      calc c₁ • (x₁ : V) + c₂ • (x₂ : V) - (O : V)
          = c₁ • (x₁ : V) + c₂ • (x₂ : V) - (c₁ + c₂) • (O : V) := by rw [hc12, one_smul]
        _ = c₁ • ((x₁ : V) - (O : V)) + c₂ • ((x₂ : V) - (O : V)) := by module
    have hK₀_span : affineSpan ℝ K₀ = ⊤ := by
      rw [eq_top_iff]
      rintro v _
      have hv : ψ.symm v ∈ affineSpan ℝ (affSub S) := by rw [affineSpan_affSub S]; trivial
      have hmem : v ∈ AffineSubspace.map ψ.toAffineMap (affineSpan ℝ (affSub S)) :=
        ⟨ψ.symm v, hv, ψ.apply_symm_apply v⟩
      rwa [AffineSubspace.map_span] at hmem
    have hK₀_int_ne : (interior K₀).Nonempty :=
      hK₀_conv.interior_nonempty_iff_affineSpan_eq_top.mpr hK₀_span
    have h0_int : (0 : E) ∈ interior K₀ := by
      by_contra h0_not
      obtain ⟨L, hLu⟩ :=
        geometric_hahn_banach_point_open hK₀_conv.interior isOpen_interior h0_not
      rw [map_zero] at hLu
      have hL_ge : ∀ z ∈ K₀, 0 ≤ L z := by
        intro z hz
        have hz_cl : z ∈ closure (interior K₀) := by
          simpa [hK₀_conv.closure_interior_eq_closure_of_nonempty_interior hK₀_int_ne] using
            subset_closure hz
        exact ((isClosed_le continuous_const L.continuous).closure_subset_iff.mpr
          fun w hw ↦ (hLu w hw).le) hz_cl
      rcases hK₀_int_ne with ⟨z₀, hz₀⟩
      rcases interior_subset hz₀ with ⟨x₀, hx₀, rfl⟩
      rcases hO x₀ hx₀ with ⟨y₀, hy₀, hy₀_eq⟩
      have hrel : ψ x₀ = -m • ψ y₀ := by
        apply Subtype.ext
        change (x₀ : V) -ᵥ (O : V) = -m • ((y₀ : V) -ᵥ (O : V))
        simpa only [vsub_eq_sub] using hy₀_eq
      have h1 : 0 < L (ψ x₀) := hLu (ψ x₀) hz₀
      have h2 : 0 ≤ L (ψ y₀) := hL_ge (ψ y₀) ⟨y₀, hy₀, rfl⟩
      rw [hrel, map_smul, smul_eq_mul] at h1
      nlinarith
    let hψ_homeo := ψ.toContinuousAffineEquiv.toHomeomorph
    have hA_front : ψ A ∈ frontier K₀ := by
      have hmem : hψ_homeo A ∈ frontier (hψ_homeo '' affSub S) := by
        rw [← hψ_homeo.image_frontier]
        exact ⟨A, hA, rfl⟩
      exact hmem
    have ha_pos : 0 < a := by linarith [mul_nonneg (by linarith : 0 ≤ m) hb]
    have hb_pos : 0 < b := by
      by_contra hb0
      have hb_eq : b = 0 := le_antisymm (not_lt.mp hb0) hb
      rw [hb_eq, add_zero] at hab
      have hOA : ψ A = 0 := by
        have hAO_val : (O : V) = (A : V) := by
          rw [← hO_comb, hab, hb_eq, one_smul, zero_smul, add_zero]
        have : A = O := Subtype.ext hAO_val.symm
        rw [this]; exact vsub_self O
      exact hA_front.2 (hOA ▸ h0_int)
    have hA_open : ψ A ∈ openSegment ℝ (0 : E) (ψ y) := by
      refine ⟨1 - m * b / a, m * b / a, ?_, ?_, sub_add_cancel _ _, ?_⟩
      · rw [sub_pos, div_lt_one ha_pos]; exact h_gt
      · exact div_pos (mul_pos (by linarith) hb_pos) ha_pos
      · apply Subtype.ext
        have h1 : (y : V) - (O : V) = -(a / m) • ((B : V) - (A : V)) := by
          have hm_pos : 0 < m := by linarith
          calc (y : V) - (O : V) = (-m⁻¹ * -m) • ((y : V) - (O : V)) := by
                have : -m⁻¹ * -m = 1 := by field_simp
                rw [this, one_smul]
            _ = -m⁻¹ • (-m • ((y : V) - (O : V))) := by rw [mul_smul]
            _ = -m⁻¹ • (a • ((B : V) - (A : V))) := by rw [← hy_eq, hBO]
            _ = -(a / m) • ((B : V) - (A : V)) := by rw [smul_smul]; ring_nf
        change (1 - m * b / a) • (0 : V) + (m * b / a) • ((y : V) -ᵥ (O : V)) =
          (A : V) -ᵥ (O : V)
        simp only [smul_zero, zero_add, vsub_eq_sub]
        calc (m * b / a) • ((y : V) - (O : V))
            = (m * b / a) • (-(a / m) • ((B : V) - (A : V))) := by rw [h1]
          _ = -b • ((B : V) - (A : V)) := by
              rw [smul_smul]
              have : m * b / a * -(a / m) = -b := by field_simp
              rw [this]
          _ = (A : V) - (O : V) := by
              have hneg : -b • ((B : V) - (A : V)) = -(b • ((B : V) - (A : V))) := neg_smul _ _
              rw [hneg, ← hAO]; abel
    exact hA_front.2 (hK₀_conv.openSegment_interior_self_subset_interior h0_int ⟨y, hyS, rfl⟩
      hA_open)

/-- **Proposition 1.3**: For a compact convex state space `S` of affine dimension at least `1`,
its information storability equals its Minkowski measure of asymmetry plus `1`. -/
theorem infStor_eq_asymm_add_one {S : Set V} [Nonempty (affineSpan ℝ S)]
    (hS_comp : IsCompact S) (hS_conv : Convex ℝ S) (hS_dim : 1 ≤ affDim S) :
    infStor S = asymm S + 1 := by
  classical
  have hS_ne : S.Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    simp [affDim_def, hempty] at hS_dim
  have htwo_le : (2 : ℝ) ≤ infStor S := by
    have hex_ne : ∃ a b : affineSpan ℝ S, (a : V) ∈ S ∧ (b : V) ∈ S ∧ (a : V) ≠ (b : V) := by
      rcases affSub_nonempty hS_ne with ⟨a, ha⟩
      by_contra hall
      push Not at hall
      have hsub : S ⊆ {(a : V)} := fun x hx ↦ hall ⟨x, subset_affineSpan ℝ S hx⟩ a hx ha
      have hle : affDim S ≤ affDim ({(a : V)} : Set V) :=
        Submodule.finrank_mono (AffineSubspace.direction_le (affineSpan_mono ℝ hsub))
      rw [affDim_def, direction_affineSpan] at hS_dim hle
      rw [affDim_def, direction_affineSpan, vectorSpan_singleton, finrank_bot] at hle
      omega
    rcases hex_ne with ⟨a, b, ha, hb, hab⟩
    obtain ⟨f, hfab⟩ := geometric_hahn_banach_point_point hab
    let u : ℝ := (f a + f b) / 2
    have hfa : f a < u := by dsimp only [u]; linarith
    have hfb : u < f b := by dsimp only [u]; linarith
    let f_aff : (affineSpan ℝ S) →ᵃ[ℝ] ℝ := f.toAffineMap.comp (affineSpan ℝ S).subtype
    let M_f := effectMax S f_aff
    let m_f := -effectMax S (-f_aff)
    have hM_ge : u < M_f := lt_of_lt_of_le hfb (le_effectMax hS_comp f_aff hb)
    have hm_le : m_f < u := by
      have h1 : -(f a) ≤ effectMax S (-f_aff) := le_effectMax hS_comp (-f_aff) ha
      dsimp only [m_f]
      linarith
    have hdiff_pos : 0 < M_f - m_f := by linarith
    let e₀ : (affineSpan ℝ S) →ᵃ[ℝ] ℝ :=
      (M_f - m_f)⁻¹ • (f_aff - AffineMap.const ℝ (affineSpan ℝ S) m_f)
    let e₁ : (affineSpan ℝ S) →ᵃ[ℝ] ℝ :=
      (M_f - m_f)⁻¹ • (AffineMap.const ℝ (affineSpan ℝ S) M_f - f_aff)
    have he_pu : IsPartitionOfUnity S 2 ![e₀, e₁] := by
      refine ⟨fun i x hx ↦ ?_, ?_⟩
      · fin_cases i
        · have h1 : -(f_aff x) ≤ effectMax S (-f_aff) := le_effectMax hS_comp (-f_aff) hx
          dsimp only [m_f] at hdiff_pos ⊢
          change 0 ≤ (M_f - -effectMax S (-f_aff))⁻¹ * (f_aff x - -effectMax S (-f_aff))
          exact mul_nonneg (inv_nonneg.mpr hdiff_pos.le) (by linarith)
        · have h1 : f_aff x ≤ M_f := le_effectMax hS_comp f_aff hx
          change 0 ≤ (M_f - m_f)⁻¹ * (M_f - f_aff x)
          exact mul_nonneg (inv_nonneg.mpr hdiff_pos.le) (by linarith)
      · ext x
        simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
        change (M_f - m_f)⁻¹ * (f_aff x - m_f) + (M_f - m_f)⁻¹ * (M_f - f_aff x) = 1
        field_simp; ring
    obtain ⟨x_max, hx_max, hxmax_eq⟩ := effectMax_attained hS_comp hS_ne f_aff
    obtain ⟨x_min, hx_min, hxmin_eq⟩ := effectMax_attained hS_comp hS_ne (-f_aff)
    have he₀_max : 1 ≤ effectMax S (![e₀, e₁] 0) := by
      calc (1 : ℝ) = e₀ x_max := by
            change (1 : ℝ) = (M_f - m_f)⁻¹ * (f_aff x_max - m_f)
            have hne : M_f - m_f ≠ 0 := hdiff_pos.ne'
            dsimp only [M_f] at hne ⊢
            rw [hxmax_eq]
            exact (inv_mul_cancel₀ hne).symm
        _ ≤ effectMax S (![e₀, e₁] 0) := le_effectMax hS_comp e₀ hx_max
    have he₁_max : 1 ≤ effectMax S (![e₀, e₁] 1) := by
      calc (1 : ℝ) = e₁ x_min := by
            change (1 : ℝ) = (M_f - m_f)⁻¹ * (M_f - f_aff x_min)
            have h0 : -(f_aff x_min) = effectMax S (-f_aff) := hxmin_eq
            have : f_aff x_min = m_f := by dsimp only [m_f]; linarith
            rw [this]
            exact (inv_mul_cancel₀ hdiff_pos.ne').symm
        _ ≤ effectMax S (![e₀, e₁] 1) := le_effectMax hS_comp e₁ hx_min
    calc (2 : ℝ) ≤ ∑ i : Fin 2, effectMax S (![e₀, e₁] i) := by
          simp only [Fin.sum_univ_two]; linarith
      _ ≤ infStor S := sum_effectMax_le_infStor hS_comp hS_ne he_pu
  let M : ℝ := infStor S
  let m_star : ℝ := M - 1
  have hm_star_ge1 : 1 ≤ m_star := by dsimp only [m_star]; linarith
  have hM_pos : 0 < M := by linarith
  rcases affSub_nonempty hS_ne with ⟨O₀, hO₀⟩
  let E := (affineSpan ℝ S).direction
  let ψ : affineSpan ℝ S ≃ᵃ[ℝ] E := (AffineEquiv.vaddConst ℝ O₀).symm
  have hψ_cont : Continuous ψ := AffineEquiv.continuous_of_finiteDimensional ψ
  let K : Set E := ψ '' affSub S
  have hK_comp : IsCompact K := (isCompact_affSub hS_comp).image hψ_cont
  have hK_conv : Convex ℝ K := by
    rintro _ ⟨x₁, hx₁, rfl⟩ _ ⟨x₂, hx₂, rfl⟩ a b ha hb hab
    have hmem : a • (x₁ : V) + b • (x₂ : V) ∈ S := hS_conv hx₁ hx₂ ha hb hab
    refine ⟨⟨a • (x₁ : V) + b • (x₂ : V), subset_affineSpan ℝ S hmem⟩, hmem, ?_⟩
    apply Subtype.ext
    change a • (x₁ : V) + b • (x₂ : V) -ᵥ (O₀ : V) =
      a • ((x₁ : V) -ᵥ (O₀ : V)) + b • ((x₂ : V) -ᵥ (O₀ : V))
    simp only [vsub_eq_sub]
    calc a • (x₁ : V) + b • (x₂ : V) - (O₀ : V)
        = a • (x₁ : V) + b • (x₂ : V) - (a + b) • (O₀ : V) := by rw [hab, one_smul]
      _ = a • ((x₁ : V) - (O₀ : V)) + b • ((x₂ : V) - (O₀ : V)) := by module
  have hK_ne : K.Nonempty := ⟨ψ O₀, O₀, hO₀, rfl⟩
  let C : E → Set E := fun p ↦ (fun r : E ↦ (1 / M) • p + (m_star / M) • r) '' K
  have hC_sub : ∀ p ∈ K, C p ⊆ K := by
    rintro p hp _ ⟨r, hr, rfl⟩
    exact hK_conv hp hr (by positivity) (by positivity) (by simp only [m_star]; field_simp; ring)
  have hC_comp : ∀ p : K, IsCompact (C p.1) := fun p ↦
    hK_comp.image (continuous_const.add (continuous_id.const_smul (m_star / M)))
  have hC_conv : ∀ p : K, Convex ℝ (C p.1) := fun p ↦
    hK_conv.affine_image
      { toFun := fun r ↦ (1 / M) • p.1 + (m_star / M) • r
        linear := (m_star / M) • LinearMap.id
        map_vadd' := fun r v ↦ by
          simp only [vadd_eq_add, LinearMap.smul_apply, LinearMap.id_apply, smul_add]; abel }
  have hhelly : (⋂ p : K, C p.1).Nonempty := by
    refine Convex.helly_theorem_compact' hC_conv hC_comp fun I _ ↦ ?_
    by_cases hI0 : I = ∅
    · subst hI0; simp
    · have hI_ne : I.Nonempty := Finset.nonempty_iff_ne_empty.mpr hI0
      let k := I.card
      let emb := I.equivFin
      let p : Fin k → E := fun i ↦ (emb.symm i).1.1
      have hpK : ∀ i, p i ∈ K := fun i ↦ (emb.symm i).1.2
      by_contra hinter_empty
      rw [Set.not_nonempty_iff_eq_empty] at hinter_empty
      let A : Set (Fin k → E) := Set.pi Set.univ fun i ↦ C (p i)
      let Δ : Set (Fin k → E) := {u : Fin k → E | ∀ i j : Fin k, u i = u j}
      have hA_comp : IsCompact A := isCompact_univ_pi fun i ↦ hC_comp (emb.symm i).1
      have hA_conv : Convex ℝ A := convex_pi fun i _ ↦ hC_conv (emb.symm i).1
      have hΔ_closed : IsClosed Δ := by
        have : Δ = ⋂ (i : Fin k) (j : Fin k), {u : Fin k → E | u i = u j} := by
          ext u; simp [Δ]
        rw [this]
        exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦
          isClosed_eq (continuous_apply i) (continuous_apply j)
      have hΔ_conv : Convex ℝ Δ := fun u hu v hv a b _ _ _ i j ↦ by simp [hu i j, hv i j]
      have hdisj : Disjoint A Δ := by
        rw [Set.disjoint_left]
        intro u huA huΔ
        let i₀ : Fin k := ⟨0, Finset.card_pos.mpr hI_ne⟩
        have hmem : u i₀ ∈ ⋂ q ∈ I, C q.1 := by
          rw [Set.mem_iInter₂]
          intro q hq
          have hi : u (emb ⟨q, hq⟩) ∈ C (p (emb ⟨q, hq⟩)) := huA (emb ⟨q, hq⟩) trivial
          have hp_eq : p (emb ⟨q, hq⟩) = q.1 := by simp [p]
          rw [hp_eq, ← huΔ i₀ (emb ⟨q, hq⟩)] at hi
          exact hi
        rw [hinter_empty] at hmem
        exact hmem
      obtain ⟨L, u₀, v₀, hLA, huv, hLΔ⟩ := geometric_hahn_banach_compact_closed hA_conv hA_comp
        hΔ_conv hΔ_closed hdisj
      have hv₀_neg : v₀ < 0 := by
        have := hLΔ 0 (fun _ _ ↦ rfl)
        rwa [map_zero] at this
      have hu₀_neg : u₀ < 0 := lt_trans huv hv₀_neg
      have hL_diag_zero : ∀ v : E, L (fun _ ↦ v) = 0 := by
        intro v
        by_contra hv0
        let c : ℝ := (v₀ - 1) / L (fun _ ↦ v)
        have h1 := hLΔ (fun _ ↦ c • v) (fun _ _ ↦ rfl)
        have h2 : L (fun _ ↦ c • v) = c * L (fun _ ↦ v) := by
          have : (fun _ : Fin k ↦ c • v) = c • (fun _ : Fin k ↦ v) := rfl
          rw [this, map_smul, smul_eq_mul]
        rw [h2] at h1
        have h3 : c * L (fun _ ↦ v) = v₀ - 1 := div_mul_cancel₀ _ hv0
        linarith
      let Li : Fin k → (E →L[ℝ] ℝ) := fun i ↦ L.comp (ContinuousLinearMap.single ℝ (fun _ ↦ E) i)
      have hL_sum : ∀ w : Fin k → E, L w = ∑ i : Fin k, Li i (w i) := fun w ↦ by
        have hw : w = ∑ i : Fin k, ContinuousLinearMap.single ℝ (fun _ ↦ E) i (w i) := by
          ext j; simp [ContinuousLinearMap.single_apply]
        conv_lhs => rw [hw, map_sum]
        rfl
      have hLi_sum_zero : ∀ v : E, ∑ i : Fin k, Li i v = 0 := fun v ↦ by
        rw [← hL_sum (fun _ ↦ v), hL_diag_zero v]
      let α : Fin k → ℝ := fun i ↦ sSup ((Li i) '' K)
      have hα_att : ∀ i : Fin k, ∃ r ∈ K, Li i r = α i := fun i ↦
        (hK_comp.image (Li i).continuous).sSup_mem (hK_ne.image _)
      have hα_ge : ∀ i : Fin k, ∀ z ∈ K, Li i z ≤ α i := fun i z hz ↦
        le_csSup (hK_comp.image (Li i).continuous).bddAbove ⟨z, hz, rfl⟩
      let r_star : Fin k → E := fun i ↦ (hα_att i).choose
      let a_pt : Fin k → E := fun i ↦ (1 / M) • p i + (m_star / M) • r_star i
      have hLa_lt : L a_pt < u₀ := hLA a_pt fun i _ ↦ ⟨r_star i, (hα_att i).choose_spec.1, rfl⟩
      have hLa_eq : L a_pt = (1 / M) * ∑ i : Fin k, Li i (p i) +
          (m_star / M) * ∑ i : Fin k, α i := by
        rw [hL_sum]
        simp only [a_pt, map_add, map_smul, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
        congr 2
        exact Finset.sum_congr rfl fun i _ ↦ (hα_att i).choose_spec.2
      let S_tot : ℝ := ∑ i : Fin k, α i
      have hStot_nonneg : 0 ≤ S_tot := by
        rcases hK_ne with ⟨z₀, hz₀⟩
        calc (0 : ℝ) = ∑ i : Fin k, Li i z₀ := (hLi_sum_zero z₀).symm
          _ ≤ ∑ i : Fin k, α i := Finset.sum_le_sum fun i _ ↦ hα_ge i z₀ hz₀
      have hgap : M * S_tot - M * u₀ < ∑ i : Fin k, (α i - Li i (p i)) := by
        rw [Finset.sum_sub_distrib]
        have hmul : M * L a_pt < M * u₀ := mul_lt_mul_of_pos_left hLa_lt hM_pos
        rw [hLa_eq] at hmul
        have hM_clear : M * ((1 / M) * ∑ i, Li i (p i) + (m_star / M) * S_tot) =
            ∑ i, Li i (p i) + (M - 1) * S_tot := by simp only [m_star]; field_simp
        linarith
      have hStot_pos : 0 < S_tot := by
        rcases eq_or_lt_of_le hStot_nonneg with hS0 | hStot_pos
        · exfalso
          have hz_eq : ∀ z ∈ K, ∀ i : Fin k, α i - Li i z = 0 := by
            intro z hz i
            have hle_sum : α i - Li i z ≤ ∑ j : Fin k, (α j - Li j z) :=
              Finset.single_le_sum (fun j _ ↦ sub_nonneg.mpr (hα_ge j z hz))
                (Finset.mem_univ i)
            have hsum_eq0 : ∑ j : Fin k, (α j - Li j z) = 0 := by
              rw [Finset.sum_sub_distrib, hLi_sum_zero z, sub_zero]; exact hS0.symm
            linarith [sub_nonneg.mpr (hα_ge i z hz)]
          have hsum0 : ∑ i : Fin k, (α i - Li i (p i)) = 0 :=
            Finset.sum_eq_zero fun i _ ↦ hz_eq (p i) (hpK i) i
          have hMu : M * u₀ < 0 := mul_neg_of_pos_of_neg hM_pos hu₀_neg
          rw [← hS0, mul_zero, zero_sub, hsum0] at hgap
          linarith
        · exact hStot_pos
      let e : Fin k → (affineSpan ℝ S) →ᵃ[ℝ] ℝ := fun i ↦
        S_tot⁻¹ • (AffineMap.const ℝ (affineSpan ℝ S) (α i) -
          (Li i).toAffineMap.comp ψ.toAffineMap)
      have he_pu : IsPartitionOfUnity S k e := by
        refine ⟨fun i x hx ↦ ?_, ?_⟩
        · have h1 : Li i (ψ x) ≤ α i := hα_ge i (ψ x) ⟨x, hx, rfl⟩
          change 0 ≤ S_tot⁻¹ * (α i - Li i (ψ x))
          exact mul_nonneg (inv_nonneg.mpr hStot_pos.le) (by linarith)
        · ext x
          rw [sum_affineMap_apply, AffineMap.const_apply]
          have hterm : ∑ i : Fin k, e i x = S_tot⁻¹ * ∑ i : Fin k, (α i - Li i (ψ x)) := by
            rw [Finset.mul_sum]; rfl
          rw [hterm, Finset.sum_sub_distrib, hLi_sum_zero, sub_zero]
          exact inv_mul_cancel₀ hStot_pos.ne'
      have hsum_gt : M < ∑ i : Fin k, effectMax S (e i) := by
        have hle : ∑ i : Fin k, e i (ψ.symm (p i)) ≤ ∑ i : Fin k, effectMax S (e i) :=
          Finset.sum_le_sum fun i _ ↦ by
            rcases hpK i with ⟨xi, hxi, hpxi⟩
            have hsymm : ψ.symm (p i) = xi := ψ.injective (by simp [hpxi])
            rw [hsymm]
            exact le_effectMax hS_comp (e i) hxi
        have heval : ∑ i : Fin k, e i (ψ.symm (p i)) =
            S_tot⁻¹ * ∑ i : Fin k, (α i - Li i (p i)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          change S_tot⁻¹ * (α i - Li i (ψ (ψ.symm (p i)))) = S_tot⁻¹ * (α i - Li i (p i))
          simp
        rw [heval] at hle
        have hMu : M * u₀ < 0 := mul_neg_of_pos_of_neg hM_pos hu₀_neg
        have h1 : M < S_tot⁻¹ * ∑ i : Fin k, (α i - Li i (p i)) := by
          rw [inv_mul_eq_div, lt_div_iff₀ hStot_pos]; linarith
        exact lt_of_lt_of_le h1 hle
      linarith [sum_effectMax_le_infStor hS_comp hS_ne he_pu]
  rcases hhelly with ⟨q_star, hq_star⟩
  rw [Set.mem_iInter] at hq_star
  rcases hK_ne with ⟨p₀, hp₀⟩
  rcases hC_sub p₀ hp₀ (hq_star ⟨p₀, hp₀⟩) with ⟨O_star, hO_star_mem, hO_star_eq⟩
  have hO_witness : ∀ x : affineSpan ℝ S, (x : V) ∈ S →
      ∃ y : affineSpan ℝ S, (y : V) ∈ S ∧
        (x : V) - (O_star : V) = -m_star • ((y : V) - (O_star : V)) := by
    intro x hx
    rcases hq_star ⟨ψ x, ⟨x, hx, rfl⟩⟩ with ⟨r, ⟨y, hy, rfl⟩, hr_eq⟩
    refine ⟨y, hy, ?_⟩
    have hq_eq : ψ O_star = (1 / M) • ψ x + (m_star / M) • ψ y := hO_star_eq.trans hr_eq.symm
    have hv : (O_star : V) -ᵥ (O₀ : V) =
        (1 / M) • ((x : V) -ᵥ (O₀ : V)) + (m_star / M) • ((y : V) -ᵥ (O₀ : V)) :=
      congrArg Subtype.val hq_eq
    simp only [vsub_eq_sub] at hv
    have hM_mul : M • ((O_star : V) - (O₀ : V)) =
        ((x : V) - (O₀ : V)) + m_star • ((y : V) - (O₀ : V)) := by
      calc M • ((O_star : V) - (O₀ : V))
          = M • ((1 / M) • ((x : V) - (O₀ : V)) + (m_star / M) • ((y : V) - (O₀ : V))) := by
            rw [hv]
        _ = (M * (1 / M)) • ((x : V) - (O₀ : V)) + (M * (m_star / M)) • ((y : V) - (O₀ : V)) := by
            rw [smul_add, smul_smul, smul_smul]
        _ = ((x : V) - (O₀ : V)) + m_star • ((y : V) - (O₀ : V)) := by
            have h1 : M * (1 / M) = 1 := by field_simp
            have h2 : M * (m_star / M) = m_star := by field_simp
            rw [h1, h2, one_smul]
    have hM_split : M • ((O_star : V) - (O₀ : V)) =
        ((O_star : V) - (O₀ : V)) + m_star • ((O_star : V) - (O₀ : V)) := by
      have : M = 1 + m_star := by simp [m_star]
      rw [this, add_smul, one_smul]
    calc (x : V) - (O_star : V)
        = (((x : V) - (O₀ : V)) + m_star • ((y : V) - (O₀ : V))) -
            (((O_star : V) - (O₀ : V)) + m_star • ((O_star : V) - (O₀ : V))) -
            m_star • ((y : V) - (O_star : V)) := by module
      _ = -(m_star • ((y : V) - (O_star : V))) := by rw [← hM_mul, ← hM_split, sub_self, zero_sub]
      _ = -m_star • ((y : V) - (O_star : V)) := (neg_smul _ _).symm
  have hm_star_in : m_star ∈ {m : ℝ | 1 ≤ m ∧ ∃ O : affineSpan ℝ S, (O : V) ∈ S ∧
      ∀ x : affineSpan ℝ S, (x : V) ∈ S →
        ∃ y : affineSpan ℝ S, (y : V) ∈ S ∧ (x : V) - (O : V) = -m • ((y : V) - (O : V))} :=
    ⟨hm_star_ge1, O_star, hO_star_mem, hO_witness⟩
  have hge : asymm S + 1 ≤ infStor S := by
    have hle_mstar : asymm S ≤ m_star := csInf_le ⟨1, fun _ hm ↦ hm.1⟩ hm_star_in
    dsimp only [m_star, M] at hle_mstar
    linarith
  have hle : infStor S ≤ asymm S + 1 := by
    suffices h : infStor S - 1 ≤ asymm S by linarith
    refine le_csInf ⟨m_star, hm_star_in⟩ ?_
    rintro m ⟨hm1, O, hO_mem, hO_prop⟩
    have hm_pos : 0 < m + 1 := by linarith
    suffices h_inf_le : infStor S ≤ m + 1 by linarith
    refine csSup_le ⟨∑ _ : Fin 1, effectMax S (AffineMap.const ℝ (affineSpan ℝ S) (1 : ℝ)),
      ⟨1, fun _ ↦ AffineMap.const ℝ (affineSpan ℝ S) (1 : ℝ),
        ⟨fun _ _ _ ↦ zero_le_one, by ext z; simp⟩, rfl⟩⟩ ?_
    rintro _ ⟨k, e, he, rfl⟩
    have he_O : ∀ i : Fin k, effectMax S (e i) ≤ (m + 1) * e i O := by
      intro i
      refine effectMax_le hS_ne (e i) fun x hx ↦ ?_
      rcases hO_prop x hx with ⟨y, hy, hy_eq⟩
      have hO_line : O = AffineMap.lineMap x y (m / (m + 1)) := by
        apply Subtype.ext
        change (O : V) = (m / (m + 1)) • ((y : V) -ᵥ (x : V)) +ᵥ (x : V)
        simp only [vsub_eq_sub, vadd_eq_add]
        have h1 : (m + 1) • ((O : V) - (x : V)) = m • ((y : V) - (x : V)) := by
          calc (m + 1) • ((O : V) - (x : V))
              = -((x : V) - (O : V)) + m • ((O : V) - (x : V)) := by module
            _ = m • ((y : V) - (O : V)) + m • ((O : V) - (x : V)) := by rw [hy_eq]; module
            _ = m • ((y : V) - (x : V)) := by module
        calc (O : V) = (x : V) + ((m + 1)⁻¹ * (m + 1)) • ((O : V) - (x : V)) := by
              have : (m + 1)⁻¹ * (m + 1) = 1 := inv_mul_cancel₀ hm_pos.ne'
              rw [this, one_smul]; module
          _ = (x : V) + (m + 1)⁻¹ • (m • ((y : V) - (x : V))) := by rw [mul_smul, h1]
          _ = (m / (m + 1)) • ((y : V) - (x : V)) + (x : V) := by
              rw [smul_smul, div_eq_mul_inv, mul_comm]; module
      have he_line := congrArg (e i) hO_line
      rw [AffineMap.apply_lineMap] at he_line
      change e i O = (m / (m + 1)) * (e i y - e i x) + e i x at he_line
      have hey_nonneg : 0 ≤ e i y := he.1 i y hy
      have hmul : (m + 1) * e i O = e i x + m * e i y := by
        calc (m + 1) * e i O = (m + 1) * ((m / (m + 1)) * (e i y - e i x) + e i x) := by
              rw [he_line]
          _ = m * (e i y - e i x) + (m + 1) * e i x := by field_simp
          _ = e i x + m * e i y := by ring
      nlinarith
    calc ∑ i : Fin k, effectMax S (e i)
        ≤ ∑ i : Fin k, (m + 1) * e i O := Finset.sum_le_sum fun i _ ↦ he_O i
      _ = (m + 1) * ∑ i : Fin k, e i O := by rw [← Finset.mul_sum]
      _ = m + 1 := by
          have hsum1 : ∑ i : Fin k, e i O = 1 := by rw [← sum_affineMap_apply, he.2]; rfl
          rw [hsum1, mul_one]
  exact le_antisymm hle hge

end Proposition1_3

section Corollary1_4

/-- The regular octahedron `{x ∈ ℝ³ | |x₀| + |x₁| + |x₂| ≤ 1}`. -/
@[expose] def regularOctahedron : Set (Fin 3 → ℝ) :=
  {x | ∑ i : Fin 3, |x i| ≤ 1}

/-- Definitional expansion of `regularOctahedron`. -/
theorem regularOctahedron_def :
    regularOctahedron = {x | ∑ i : Fin 3, |x i| ≤ 1} := rfl

/-- Membership in `regularOctahedron`. -/
@[simp]
theorem mem_regularOctahedron_iff {x : Fin 3 → ℝ} :
    x ∈ regularOctahedron ↔ ∑ i : Fin 3, |x i| ≤ 1 := Iff.rfl

private lemma zero_mem_regularOctahedron : (0 : Fin 3 → ℝ) ∈ regularOctahedron := by
  simp [regularOctahedron]

/-- The affine span of the regular octahedron is nonempty. -/
instance instNonemptyAffineSpanRegularOctahedron :
    Nonempty (affineSpan ℝ regularOctahedron) :=
  ⟨⟨0, subset_affineSpan ℝ regularOctahedron zero_mem_regularOctahedron⟩⟩

private lemma isCompact_regularOctahedron : IsCompact regularOctahedron := by
  refine Metric.isCompact_of_isClosed_isBounded
    (isClosed_le (by fun_prop) continuous_const) ?_
  rw [Metric.isBounded_iff_subset_closedBall (0 : Fin 3 → ℝ)]
  refine ⟨1, fun x hx ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  rw [Real.norm_eq_abs]
  exact le_trans (Finset.single_le_sum (fun j _ ↦ abs_nonneg (x j)) (Finset.mem_univ i)) hx

private lemma convex_regularOctahedron : Convex ℝ regularOctahedron := by
  intro x hx y hy a b ha hb hab
  rw [mem_regularOctahedron_iff] at hx hy ⊢
  calc ∑ i : Fin 3, |(a • x + b • y) i|
      ≤ ∑ i : Fin 3, (a * |x i| + b * |y i|) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        calc |a * x i + b * y i| ≤ |a * x i| + |b * y i| := abs_add_le _ _
          _ = a * |x i| + b * |y i| := by
              rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    _ = a * ∑ i : Fin 3, |x i| + b * ∑ i : Fin 3, |y i| := by
        simp only [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ a * 1 + b * 1 := add_le_add (mul_le_mul_of_nonneg_left hx ha)
        (mul_le_mul_of_nonneg_left hy hb)
    _ = 1 := by linarith

/-- **Corollary 1.4 (aff.dim)**: The regular octahedron has affine dimension `3`. -/
theorem affDim_regularOctahedron : affDim regularOctahedron = 3 := by
  have hdir : (affineSpan ℝ regularOctahedron).direction = ⊤ := by
    rw [eq_top_iff]
    intro v _
    have hbasis :
        ∀ i : Fin 3, Pi.single i (1 : ℝ) ∈ (affineSpan ℝ regularOctahedron).direction := by
      intro i
      have hsingle : (Pi.single i (1 : ℝ) : Fin 3 → ℝ) ∈ regularOctahedron := by
        fin_cases i <;> simp [regularOctahedron, Fin.sum_univ_three]
      have hsub := AffineSubspace.vsub_mem_direction
        (subset_affineSpan ℝ regularOctahedron hsingle)
        (subset_affineSpan ℝ regularOctahedron zero_mem_regularOctahedron)
      simpa using hsub
    have hv : v = ∑ i : Fin 3, v i • Pi.single i (1 : ℝ) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    rw [hv]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (hbasis i)
  rw [affDim_def, hdir, finrank_top, Module.finrank_fin_fun]

/-- **Corollary 1.4 (lin.dim)**: The regular octahedron has linear dimension `4`. -/
theorem linDim_regularOctahedron : linDim regularOctahedron = 4 := by
  rw [linDim_def, affDim_regularOctahedron]

/-- **Corollary 1.4 (asymm)**: The regular octahedron is centrally symmetric, so `asymm = 1`. -/
theorem asymm_regularOctahedron : asymm regularOctahedron = 1 := by
  let O : affineSpan ℝ regularOctahedron :=
    ⟨0, subset_affineSpan ℝ regularOctahedron zero_mem_regularOctahedron⟩
  have h1_mem : (1 : ℝ) ∈ {m : ℝ | 1 ≤ m ∧ ∃ O : affineSpan ℝ regularOctahedron,
      (O : Fin 3 → ℝ) ∈ regularOctahedron ∧ ∀ x : affineSpan ℝ regularOctahedron,
        (x : Fin 3 → ℝ) ∈ regularOctahedron → ∃ y : affineSpan ℝ regularOctahedron,
          (y : Fin 3 → ℝ) ∈ regularOctahedron ∧ (x : Fin 3 → ℝ) - (O : Fin 3 → ℝ) =
            -m • ((y : Fin 3 → ℝ) - (O : Fin 3 → ℝ))} := by
    refine ⟨le_rfl, O, zero_mem_regularOctahedron, fun x hx ↦ ?_⟩
    have hneg_mem : -(x : Fin 3 → ℝ) ∈ regularOctahedron := by
      simpa [regularOctahedron] using hx
    refine ⟨⟨-(x : Fin 3 → ℝ), subset_affineSpan ℝ regularOctahedron hneg_mem⟩, hneg_mem, ?_⟩
    simp [O]
  exact le_antisymm (csInf_le ⟨1, fun _ hm ↦ hm.1⟩ h1_mem) (le_csInf ⟨1, h1_mem⟩ fun _ hm ↦ hm.1)

/-- **Corollary 1.4 (inf.stor)**: The regular octahedron has information storability `2`. -/
theorem infStor_regularOctahedron : infStor regularOctahedron = 2 := by
  rw [infStor_eq_asymm_add_one isCompact_regularOctahedron convex_regularOctahedron
    (by simp [affDim_regularOctahedron]), asymm_regularOctahedron]
  norm_num

private def octaV : Fin 4 → Fin 3 → ℤ
  | 0, _ => 1
  | 1, 0 => 1
  | 1, _ => -1
  | 2, 1 => 1
  | 2, _ => -1
  | 3, 2 => 1
  | 3, _ => -1

private def octaX : Fin 6 → Fin 3 → ℤ
  | 0, 0 => 1
  | 1, 0 => -1
  | 2, 1 => 1
  | 3, 1 => -1
  | 4, 2 => 1
  | 5, 2 => -1
  | _, _ => 0

private def octaPair : Fin 6 → Fin 4 × Fin 4
  | 0 => (0, 1)
  | 1 => (2, 3)
  | 2 => (0, 2)
  | 3 => (1, 3)
  | 4 => (0, 3)
  | 5 => (1, 2)

private lemma octa_int_dot : ∀ (i : Fin 4) (j : Fin 6),
    1 + ∑ c : Fin 3, octaV i c * octaX j c =
      if (octaPair j).1 = i ∨ (octaPair j).2 = i then 2 else 0 := by decide

private lemma octa_eval_eq (i : Fin 4) (j : Fin 6) :
    (1 + ∑ c : Fin 3, (octaV i c : ℝ) * (octaX j c : ℝ)) / 4 =
      if (octaPair j).1 = i ∨ (octaPair j).2 = i then (1 / 2 : ℝ) else 0 := by
  have hz : ((1 + ∑ c : Fin 3, octaV i c * octaX j c : ℤ) : ℝ) =
      ((if (octaPair j).1 = i ∨ (octaPair j).2 = i then (2 : ℤ) else 0 : ℤ) : ℝ) :=
    congrArg Int.cast (octa_int_dot i j)
  push_cast at hz
  rw [hz]
  split_ifs <;> norm_num

private lemma exists_octaPair_ne : ∀ {i₁ i₂ : Fin 4}, i₁ ≠ i₂ →
    ∃ j : Fin 6, octaPair j = (i₁, i₂) ∨ octaPair j = (i₂, i₁) := by decide

private lemma octaV_abs_one : ∀ (i : Fin 4) (c : Fin 3), |octaV i c| = 1 := by decide

private lemma octaV_col_sum : ∀ c : Fin 3, ∑ i : Fin 4, octaV i c = 0 := by decide

private noncomputable def octaEffect (i : Fin 4) : (affineSpan ℝ regularOctahedron) →ᵃ[ℝ] ℝ where
  toFun x := (1 + ∑ c : Fin 3, (octaV i c : ℝ) * (x : Fin 3 → ℝ) c) / 4
  linear :=
    { toFun := fun w ↦ (∑ c : Fin 3, (octaV i c : ℝ) * (w : Fin 3 → ℝ) c) / 4
      map_add' := fun w₁ w₂ ↦ by simp [mul_add, Finset.sum_add_distrib, add_div]
      map_smul' := fun r w ↦ by
        simp only [Submodule.coe_smul_of_tower, Pi.smul_apply, smul_eq_mul,
          RingHom.id_apply, Fin.sum_univ_three]
        ring }
  map_vadd' := fun p w ↦ by
    simp only [AffineSubspace.coe_vadd, Pi.add_apply, vadd_eq_add]
    simp [mul_add, Finset.sum_add_distrib]; ring

private lemma octaEffect_isPartitionOfUnity :
    IsPartitionOfUnity regularOctahedron 4 octaEffect := by
  refine ⟨fun i x hx ↦ ?_, ?_⟩
  · refine div_nonneg ?_ (by norm_num)
    have hbound : |∑ c : Fin 3, (octaV i c : ℝ) * (x : Fin 3 → ℝ) c| ≤ 1 := by
      calc |∑ c : Fin 3, (octaV i c : ℝ) * (x : Fin 3 → ℝ) c|
          ≤ ∑ c : Fin 3, |(octaV i c : ℝ) * (x : Fin 3 → ℝ) c| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ c : Fin 3, |(x : Fin 3 → ℝ) c| := by
            refine Finset.sum_congr rfl fun c _ ↦ ?_
            have hv1 : |(octaV i c : ℝ)| = 1 := by exact_mod_cast octaV_abs_one i c
            rw [abs_mul, hv1, one_mul]
        _ ≤ 1 := hx
    linarith [(abs_le.mp hbound).1]
  · ext x
    rw [sum_affineMap_apply]
    simp only [octaEffect, AffineMap.coe_mk, AffineMap.const_apply]
    have hsum : ∑ i : Fin 4, (1 + ∑ c : Fin 3, (octaV i c : ℝ) * (x : Fin 3 → ℝ) c) / 4 =
        (4 + ∑ c : Fin 3, (∑ i : Fin 4, (octaV i c : ℝ)) * (x : Fin 3 → ℝ) c) / 4 := by
      rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_one, Finset.sum_comm]
      simp [Finset.sum_mul]
    rw [hsum]
    have hcol : ∀ c : Fin 3, ∑ i : Fin 4, (octaV i c : ℝ) = 0 := fun c ↦ by
      exact_mod_cast octaV_col_sum c
    simp [hcol]

private lemma octaX_int_sum : ∀ j : Fin 6, ∑ c : Fin 3, |octaX j c| ≤ 1 := by decide

private lemma octaX_mem (j : Fin 6) : (fun c ↦ (octaX j c : ℝ)) ∈ regularOctahedron := by
  rw [mem_regularOctahedron_iff]
  exact_mod_cast octaX_int_sum j

/-- **Corollary 1.4 (sign.dim)**: The regular octahedron has signalling dimension `3`. -/
theorem signDim_regularOctahedron :
    signDim (channelOfConvexBody regularOctahedron) = 3 := by
  classical
  refine le_antisymm ?_ ?_
  · exact le_trans
      (signDim_le_affDim_of_infStor_le_affDim isCompact_regularOctahedron
        ⟨0, zero_mem_regularOctahedron⟩
        (by rw [infStor_regularOctahedron, affDim_regularOctahedron]; norm_num))
      (by rw [affDim_regularOctahedron])
  · refine le_signDim
      ⟨linDim regularOctahedron, Nat.succ_pos _, fun _ _ _ hl _ hA ↦
        channelOfConvexBody_subset_convexHull_classical_linDim hl hA⟩
      fun m hm_pos hm_lt hsim ↦ ?_
    have hm_le2 : m ≤ 2 := by omega
    let xAff : Fin 6 → affineSpan ℝ regularOctahedron := fun j ↦
      ⟨fun c ↦ (octaX j c : ℝ), subset_affineSpan ℝ regularOctahedron (octaX_mem j)⟩
    let A : Matrix (Fin 4) (Fin 6) ℝ := Matrix.of fun i j ↦ octaEffect i (xAff j)
    have hA_mem : A ∈ channelOfConvexBody regularOctahedron 4 6 :=
      ⟨octaEffect, xAff, octaEffect_isPartitionOfUnity, octaX_mem, rfl⟩
    let Φ : Matrix (Fin 4) (Fin 6) ℝ →ₗ[ℝ] ℝ :=
      { toFun := fun M ↦ ∑ j : Fin 6, (M (octaPair j).1 j + M (octaPair j).2 j)
        map_add' := fun M₁ M₂ ↦ by simp [Finset.sum_add_distrib]; ring
        map_smul' := fun r M ↦ by simp [Finset.mul_sum, mul_add] }
    have hΦ_A : Φ A = 6 := by
      have hpair : ∀ j : Fin 6,
          octaEffect (octaPair j).1 (xAff j) + octaEffect (octaPair j).2 (xAff j) = 1 := by
        intro j
        change (1 + ∑ c : Fin 3, (octaV (octaPair j).1 c : ℝ) * (octaX j c : ℝ)) / 4 +
            (1 + ∑ c : Fin 3, (octaV (octaPair j).2 c : ℝ) * (octaX j c : ℝ)) / 4 = 1
        rw [octa_eval_eq, octa_eval_eq]
        simp only [true_or, or_true, ↓reduceIte]
        norm_num
      change ∑ j : Fin 6,
        (octaEffect (octaPair j).1 (xAff j) + octaEffect (octaPair j).2 (xAff j)) = 6
      simp [hpair]
    have hΦ_le : ∀ B ∈ classicalChannel m 4 6, Φ B ≤ 5 := by
      rintro B ⟨hB01, R, hR_card, hR_zero⟩
      let Rc := Finset.univ \ R
      have hRc_card : 2 ≤ Rc.card := by
        have hsum := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ R)
        simp only [Finset.card_univ, Fintype.card_fin] at hsum
        dsimp only [Rc]
        omega
      obtain ⟨i₁, hi₁, i₂, hi₂, hi₁₂⟩ := Finset.one_lt_card.mp (by omega : 1 < Rc.card)
      simp only [Rc, Finset.mem_sdiff, Finset.mem_univ, true_and] at hi₁ hi₂
      obtain ⟨j₀, hj₀⟩ := exists_octaPair_ne hi₁₂
      have hj₀_zero : B (octaPair j₀).1 j₀ + B (octaPair j₀).2 j₀ = 0 := by
        rcases hj₀ with hj | hj <;> simp [hj, hR_zero i₁ hi₁ j₀, hR_zero i₂ hi₂ j₀]
      have hcol_le1 : ∀ j : Fin 6, B (octaPair j).1 j + B (octaPair j).2 j ≤ 1 := by
        intro j
        have hne_pair : (octaPair j).1 ≠ (octaPair j).2 := by fin_cases j <;> decide
        calc B (octaPair j).1 j + B (octaPair j).2 j
            ≤ ∑ i : Fin 4, B i j := Finset.add_le_sum (fun i _ ↦ hB01.1.1 i j)
              (Finset.mem_univ _) (Finset.mem_univ _) hne_pair
          _ = 1 := hB01.1.2 j
      change ∑ j : Fin 6, (B (octaPair j).1 j + B (octaPair j).2 j) ≤ 5
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀), hj₀_zero, zero_add]
      calc ∑ j ∈ Finset.univ.erase j₀, (B (octaPair j).1 j + B (octaPair j).2 j)
          ≤ ∑ _ ∈ Finset.univ.erase j₀, (1 : ℝ) := Finset.sum_le_sum fun j _ ↦ hcol_le1 j
        _ = ((Finset.univ.erase j₀).card : ℝ) := by simp
        _ = 5 := by simp [Finset.card_erase_of_mem (Finset.mem_univ j₀)]
    have hΦ_conv : Φ A ≤ 5 := by
      have hconv := hsim 4 6 (by omega) (by omega) hA_mem
      let H : Set (Matrix (Fin 4) (Fin 6) ℝ) := {M | Φ M ≤ 5}
      have hH_conv : Convex ℝ H := fun M₁ hM₁ M₂ hM₂ a b ha hb hab ↦ by
        change Φ M₁ ≤ 5 at hM₁
        change Φ M₂ ≤ 5 at hM₂
        change Φ (a • M₁ + b • M₂) ≤ 5
        rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
        nlinarith
      exact convexHull_min (fun B hB ↦ hΦ_le B hB) hH_conv hconv
    exact absurd (hΦ_A ▸ hΦ_conv) (by norm_num)

end Corollary1_4

end

end Papers.arxiv_2101_10985
