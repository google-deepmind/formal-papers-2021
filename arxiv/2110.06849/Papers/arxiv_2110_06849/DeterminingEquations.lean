module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yadollah AryaNejad, Nishteman Zandi, "2D
   viscoelastic equation from the perspective of Lie groups", arXiv:2110.06849 (v2),
   https://arxiv.org/abs/2110.06849. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2110_06849.JetProbes

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Determining Equations and Integration of Spatial/Temporal Infinitesimals

Formalization in Lean 4 under standard Lean axioms of the determining PDE extraction and
integration of `ξ = (ξ¹, ξ², ξ³)` from Section 2 of Yadollah AryaNejad and Nishteman Zandi,
*2D viscoelastic equation from the perspective of Lie groups* (`arXiv:2110.06849v2`,
`ViscoelasticEQ.tex`, lines 148–185):

1. **Determining PDEs for `ξ` and `φ¹` (`a ≠ 0`)**: extracts vanishing of `∂_t ξ¹`, `∂_u ξ^k`,
   `∂_f ξ^k`, `∂_x ξ³`, `∂_y ξ³`, `∂_y ξ¹ + ∂_x ξ²`, `∂_f φ¹`, and the scaling relations
   `2 ∂_x ξ¹ = ∂_t ξ³` and `2 ∂_y ξ² = ∂_t ξ³`.
2. **Excerpted determining system**: proves the unconditional 7-equation system
   `determining_system_excerpt` matching `ViscoelasticEQ.tex` lines 157–163.
3. **Integration of `ξ` (`a ≠ 0`)**: proves `xi_classification_of_ne_zero`, showing
   `ξ¹ = k₀ x + c₄ y + c₁`, `ξ² = -c₄ x + k₀ y + c₂`, `ξ³ = 2 k₀ t + c₃`.

## Main declarations

- `Papers.arxiv_2110_06849.phi0_f_partial_zero_of_ne_zero`.
- `Papers.arxiv_2110_06849.determining_system_excerpt`.
- `Papers.arxiv_2110_06849.xi_classification_of_ne_zero`.

## Source correspondence

`ViscoelasticEQ.tex` (`arXiv:2110.06849v2`, staged snapshot `2021-10-13`), lines 148–185:
- Excerpted determining equations (lines 157–163): `determining_system_excerpt`.
- Partial determining equation `∂_f φ¹ = 0` (`a ≠ 0`): `phi0_f_partial_zero_of_ne_zero`.
- Infinitesimal forms for `ξ¹, ξ², ξ³` (`a ≠ 0`): `xi_classification_of_ne_zero`.

## Formalization Notes

See `Papers/arxiv_2110_06849/Foundations.lean` and `README.md#formalization-notes`.
-/

public section

open scoped ContDiff

namespace Papers.arxiv_2110_06849

open Manifold

section DeterminingXi

private lemma xi1_partials_zero {a b : ℝ} (ha : a ≠ 0) {V : PdePointVectorField 3 2}
    (hxi : ContDiff ℝ 3 (fun p : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ V.xi p.1 p.2))
    (hphi : ContDiff ℝ 3 (fun p : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ V.phi p.1 p.2))
    (hsym : IsPdePointSymmetryOn Set.univ V 3 (viscoelasticPde a b)) :
    (∀ p uf, fderiv ℝ (fun q : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ V.xi q.1 q.2 1)
        (p, uf) (Pi.single 2 1, 0) = 0) ∧
    (∀ p uf, fderiv ℝ (fun q : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ V.xi q.1 q.2 1)
        (p, uf) (0, Pi.single 0 1) = 0) ∧
    (∀ p uf, fderiv ℝ (fun q : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ V.xi q.1 q.2 1)
        (p, uf) (0, Pi.single 1 1) = 0) := by
  refine probe_totalDeriv_of_order3 (a := a) (b := b) hxi (i := 2) (k := 1) fun p uf g₀ ↦ ?_
  have h := probe_order3_diff hxi hphi hsym p uf g₀ (J₀ := idxXXY)
    (by simp [idxXXY_eq])
    (jmi_ne_of_tuple (by simp [idxXXY_eq, idxXXT_eq]))
    (jmi_ne_of_tuple (by simp [idxXXY_eq, idxYYT_eq]))
  simp only [Fin.sum_univ_three, idxXXY_eq, JetMultiIndex.coe_addSingle,
    JetMultiIndex.coe_single, fin3_fun_eq_iff, Pi.add_apply, Pi.single_apply, Fin.isValue] at h
  norm_num at h
  exact h.resolve_left ha

private lemma xi0_partials_zero {a b : ℝ} (ha : a ≠ 0) {V : PdePointVectorField 3 2}
    (hxi : ContDiff ℝ 3 (fun p : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ V.xi p.1 p.2))
    (hphi : ContDiff ℝ 3 (fun p : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ V.phi p.1 p.2))
    (hsym : IsPdePointSymmetryOn Set.univ V 3 (viscoelasticPde a b)) :
    (∀ p uf, fderiv ℝ (fun q : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ V.xi q.1 q.2 0)
        (p, uf) (Pi.single 2 1, 0) = 0) ∧
    (∀ p uf, fderiv ℝ (fun q : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ V.xi q.1 q.2 0)
        (p, uf) (0, Pi.single 0 1) = 0) ∧
    (∀ p uf, fderiv ℝ (fun q : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ V.xi q.1 q.2 0)
        (p, uf) (0, Pi.single 1 1) = 0) := by
  refine probe_totalDeriv_of_order3 (a := a) (b := b) hxi (i := 2) (k := 0) fun p uf g₀ ↦ ?_
  have h := probe_order3_diff hxi hphi hsym p uf g₀ (J₀ := idxXXX)
    (by simp [idxXXX_eq])
    (jmi_ne_of_tuple (by simp [idxXXX_eq, idxXXT_eq]))
    (jmi_ne_of_tuple (by simp [idxXXX_eq, idxYYT_eq]))
  simp only [Fin.sum_univ_three, idxXXX_eq, JetMultiIndex.coe_addSingle,
    JetMultiIndex.coe_single, fin3_fun_eq_iff, Pi.add_apply, Pi.single_apply, Fin.isValue] at h
  norm_num at h
  exact h.resolve_left ha

private lemma xi2_partials_x_zero {a b : ℝ} (ha : a ≠ 0) {V : PdePointVectorField 3 2}
    (hxi : ContDiff ℝ 3 (fun p : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ V.xi p.1 p.2))
    (hphi : ContDiff ℝ 3 (fun p : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ V.phi p.1 p.2))
    (hsym : IsPdePointSymmetryOn Set.univ V 3 (viscoelasticPde a b)) :
    (∀ p uf, fderiv ℝ (fun q : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ V.xi q.1 q.2 2)
        (p, uf) (Pi.single 0 1, 0) = 0) ∧
    (∀ p uf, fderiv ℝ (fun q : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ V.xi q.1 q.2 2)
        (p, uf) (0, Pi.single 0 1) = 0) ∧
    (∀ p uf, fderiv ℝ (fun q : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ V.xi q.1 q.2 2)
        (p, uf) (0, Pi.single 1 1) = 0) := by
  refine probe_totalDeriv_of_order3 (a := a) (b := b) hxi (i := 0) (k := 2) fun p uf g₀ ↦ ?_
  have h := probe_order3_diff hxi hphi hsym p uf g₀ (J₀ := idxXTT)
    (by simp [idxXTT_eq])
    (jmi_ne_of_tuple (by simp [idxXTT_eq, idxXXT_eq]))
    (jmi_ne_of_tuple (by simp [idxXTT_eq, idxYYT_eq]))
  simp only [Fin.sum_univ_three, idxXTT_eq, JetMultiIndex.coe_addSingle,
    JetMultiIndex.coe_single, fin3_fun_eq_iff, Pi.add_apply, Pi.single_apply, Fin.isValue] at h
  norm_num at h
  rcases h with ha0 | h0
  · exact absurd ha0 ha
  · linarith

private lemma xi2_partials_y_zero {a b : ℝ} (ha : a ≠ 0) {V : PdePointVectorField 3 2}
    (hxi : ContDiff ℝ 3 (fun p : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ V.xi p.1 p.2))
    (hphi : ContDiff ℝ 3 (fun p : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ V.phi p.1 p.2))
    (hsym : IsPdePointSymmetryOn Set.univ V 3 (viscoelasticPde a b)) :
    (∀ p uf, fderiv ℝ (fun q : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ V.xi q.1 q.2 2)
        (p, uf) (Pi.single 1 1, 0) = 0) ∧
    (∀ p uf, fderiv ℝ (fun q : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ V.xi q.1 q.2 2)
        (p, uf) (0, Pi.single 0 1) = 0) ∧
    (∀ p uf, fderiv ℝ (fun q : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ V.xi q.1 q.2 2)
        (p, uf) (0, Pi.single 1 1) = 0) := by
  refine probe_totalDeriv_of_order3 (a := a) (b := b) hxi (i := 1) (k := 2) fun p uf g₀ ↦ ?_
  have h := probe_order3_diff hxi hphi hsym p uf g₀ (J₀ := idxYTT)
    (by simp [idxYTT_eq])
    (jmi_ne_of_tuple (by simp [idxYTT_eq, idxXXT_eq]))
    (jmi_ne_of_tuple (by simp [idxYTT_eq, idxYYT_eq]))
  simp only [Fin.sum_univ_three, idxYTT_eq, JetMultiIndex.coe_addSingle,
    JetMultiIndex.coe_single, fin3_fun_eq_iff, Pi.add_apply, Pi.single_apply, Fin.isValue] at h
  norm_num at h
  rcases h with ha0 | h0
  · exact absurd ha0 ha
  · linarith

private lemma xi0_y_add_xi1_x_eq_zero {a b : ℝ} (ha : a ≠ 0) {V : PdePointVectorField 3 2}
    (hxi : ContDiff ℝ 3 (fun p : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ V.xi p.1 p.2))
    (hphi : ContDiff ℝ 3 (fun p : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ V.phi p.1 p.2))
    (hsym : IsPdePointSymmetryOn Set.univ V 3 (viscoelasticPde a b))
    (p : Fin 3 → ℝ) (uf : Fin 2 → ℝ) :
    fderiv ℝ (fun q : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ V.xi q.1 q.2 0) (p, uf) (Pi.single 1 1, 0) +
      fderiv ℝ (fun q : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ V.xi q.1 q.2 1) (p, uf)
        (Pi.single 0 1, 0) = 0 := by
  have h := probe_order3_diff hxi hphi hsym p uf 0 (J₀ := idxXYT)
    (by simp [idxXYT_eq])
    (jmi_ne_of_tuple (by simp [idxXYT_eq, idxXXT_eq]))
    (jmi_ne_of_tuple (by simp [idxXYT_eq, idxYYT_eq]))
  simp only [Fin.sum_univ_three, idxXYT_eq, JetMultiIndex.coe_addSingle,
    JetMultiIndex.coe_single, fin3_fun_eq_iff, Pi.add_apply, Pi.single_apply, Fin.isValue] at h
  norm_num at h
  have hxic : ∀ k : Fin 3,
      Differentiable ℝ (fun q : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ V.xi q.1 q.2 k) := fun k ↦
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) k).contDiff.comp
      hxi).differentiable (by norm_num)
  have hs0 : (onShellJet a b p uf 0).2 (JetMultiIndex.single 0) = 0 := by
    ext β
    exact onShellJet_snd_of_ne a b p uf 0 (JetMultiIndex.single_ne_zero 0) fun hc ↦ by
      have ho := congrArg JetMultiIndex.order hc.1; simp [idxTT_eq] at ho
  have hs1 : (onShellJet a b p uf 0).2 (JetMultiIndex.single 1) = 0 := by
    ext β
    exact onShellJet_snd_of_ne a b p uf 0 (JetMultiIndex.single_ne_zero 1) fun hc ↦ by
      have ho := congrArg JetMultiIndex.order hc.1; simp [idxTT_eq] at ho
  rw [totalDeriv_liftBase 0 ((hxic 1) _), totalDeriv_liftBase 1 ((hxic 0) _),
    onShellJet_fst, onShellJet_snd_zero, hs0, hs1] at h
  rcases h with ha0 | h0
  · exact absurd ha0 ha
  · linarith

private lemma xi_indep_of_ne_zero {a b : ℝ} (ha : a ≠ 0) {V : PdePointVectorField 3 2}
    (hxi : ContDiff ℝ 3 (fun p : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ V.xi p.1 p.2))
    (hphi : ContDiff ℝ 3 (fun p : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ V.phi p.1 p.2))
    (hsym : IsPdePointSymmetryOn Set.univ V 3 (viscoelasticPde a b)) :
    (∀ p uf k, V.xi p uf k = V.xi p 0 k) ∧
    (∀ p, V.xi p 0 0 = V.xi ![p 0, p 1, 0] 0 0) ∧
    (∀ p, V.xi p 0 1 = V.xi ![p 0, p 1, 0] 0 1) ∧
    (∀ p, V.xi p 0 2 = V.xi ![0, 0, p 2] 0 2) := by
  obtain ⟨hx0t, hx0u, hx0f⟩ := xi0_partials_zero ha hxi hphi hsym
  obtain ⟨hx1t, hx1u, hx1f⟩ := xi1_partials_zero ha hxi hphi hsym
  obtain ⟨hx2x, hx2u, hx2f⟩ := xi2_partials_x_zero ha hxi hphi hsym
  obtain ⟨hx2y, _, _⟩ := xi2_partials_y_zero ha hxi hphi hsym
  have hxic : ∀ k : Fin 3,
      Differentiable ℝ (fun q : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ V.xi q.1 q.2 k) := fun k ↦
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) k).contDiff.comp
      hxi).differentiable (by norm_num)
  have hind : ∀ p uf k, V.xi p uf k = V.xi p 0 k := fun p uf k ↦ by
    fin_cases k
    · exact fun_indep_dep_of_fderiv_eq_zero (hxic 0) hx0u hx0f p uf
    · exact fun_indep_dep_of_fderiv_eq_zero (hxic 1) hx1u hx1f p uf
    · exact fun_indep_dep_of_fderiv_eq_zero (hxic 2) hx2u hx2f p uf
  refine ⟨hind, ?_, ?_, ?_⟩
  · intro p
    have hpt : (p, (0 : Fin 2 → ℝ)) =
        (![p 0, p 1, 0], (0 : Fin 2 → ℝ)) + p 2 • (Pi.single 2 (1 : ℝ), (0 : Fin 2 → ℝ)) := by
      refine Prod.ext (funext fun i ↦ ?_) (by simp)
      change p i = ![p 0, p 1, 0] i + p 2 * (Pi.single 2 (1 : ℝ) : Fin 3 → ℝ) i
      fin_cases i <;> simp
    have hA := eq_add_smul_of_fderiv_eq_zero (hxic 0)
      (Pi.single 2 1, 0) (fun z ↦ hx0t z.1 z.2) (![p 0, p 1, 0], 0) (p 2)
    rw [← hpt] at hA; exact hA
  · intro p
    have hpt : (p, (0 : Fin 2 → ℝ)) =
        (![p 0, p 1, 0], (0 : Fin 2 → ℝ)) + p 2 • (Pi.single 2 (1 : ℝ), (0 : Fin 2 → ℝ)) := by
      refine Prod.ext (funext fun i ↦ ?_) (by simp)
      change p i = ![p 0, p 1, 0] i + p 2 * (Pi.single 2 (1 : ℝ) : Fin 3 → ℝ) i
      fin_cases i <;> simp
    have hA := eq_add_smul_of_fderiv_eq_zero (hxic 1)
      (Pi.single 2 1, 0) (fun z ↦ hx1t z.1 z.2) (![p 0, p 1, 0], 0) (p 2)
    rw [← hpt] at hA; exact hA
  · intro p
    have hpt1 : (p, (0 : Fin 2 → ℝ)) =
        (![0, p 1, p 2], (0 : Fin 2 → ℝ)) + p 0 • (Pi.single 0 (1 : ℝ), (0 : Fin 2 → ℝ)) := by
      refine Prod.ext (funext fun i ↦ ?_) (by simp)
      change p i = ![0, p 1, p 2] i + p 0 * (Pi.single 0 (1 : ℝ) : Fin 3 → ℝ) i
      fin_cases i <;> simp
    have hpt2 : (![0, p 1, p 2], (0 : Fin 2 → ℝ)) =
        (![0, 0, p 2], (0 : Fin 2 → ℝ)) + p 1 • (Pi.single 1 (1 : ℝ), (0 : Fin 2 → ℝ)) := by
      refine Prod.ext (funext fun i ↦ ?_) (by simp)
      change ![0, p 1, p 2] i = ![0, 0, p 2] i + p 1 * (Pi.single 1 (1 : ℝ) : Fin 3 → ℝ) i
      fin_cases i <;> simp
    have hA := eq_add_smul_of_fderiv_eq_zero (hxic 2)
      (Pi.single 0 1, 0) (fun z ↦ hx2x z.1 z.2) (![0, p 1, p 2], 0) (p 0)
    have hB := eq_add_smul_of_fderiv_eq_zero (hxic 2)
      (Pi.single 1 1, 0) (fun z ↦ hx2y z.1 z.2) (![0, 0, p 2], 0) (p 1)
    rw [← hpt1] at hA
    rw [← hpt2] at hB
    exact hA.trans hB

/-- Whenever `a ≠ 0`, any `C^3` symmetry `V` of `viscoelasticPde a b` satisfies `∂_f φ¹ = 0`
everywhere. -/
theorem phi0_f_partial_zero_of_ne_zero {a b : ℝ} (ha : a ≠ 0) {V : PdePointVectorField 3 2}
    (hxi : ContDiff ℝ 3 (fun p : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ V.xi p.1 p.2))
    (hphi : ContDiff ℝ 3 (fun p : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ V.phi p.1 p.2))
    (hsym : IsPdePointSymmetryOn Set.univ V 3 (viscoelasticPde a b))
    (p : Fin 3 → ℝ) (uf : Fin 2 → ℝ) :
    fderiv ℝ (fun q : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ V.phi q.1 q.2 0) (p, uf)
      (0, Pi.single 1 1) = 0 := by
  obtain ⟨hxi_ind, _, _, _⟩ := xi_indep_of_ne_zero ha hxi hphi hsym
  let w₀ := onShellJet a b p uf 0
  let w₁ := onShellJet a b p uf (unitJet idxXXT 1)
  have ht : truncJet (Nat.le_succ 2) w₁ = truncJet (Nat.le_succ 2) w₀ := by
    ext
    · simp [w₁, w₀]
    · rename_i K β
      simp only [truncJet_snd_apply]
      by_cases h0 : K.castLe (Nat.le_succ 2) = 0
      · simp [h0, w₁, w₀]
      · by_cases htt : K.castLe (Nat.le_succ 2) = idxTT.castLe (by norm_num) ∧ β = 0
        · rcases htt with ⟨hK, rfl⟩
          simp only [w₁, w₀, hK, onShellJet_snd_idxTT, Pi.zero_apply,
            unitJet_eq_zero_of_ne (Or.inr zero_ne_one)]
        · have hne : K.castLe (Nat.le_succ 2) ≠ idxXXT := fun h ↦ by
            have ho := congrArg JetMultiIndex.order h
            rw [JetMultiIndex.order_castLe] at ho
            have hK := K.order_le
            simp [idxXXT_eq] at ho; omega
          simp only [w₁, w₀, onShellJet_snd_of_ne _ _ _ _ _ h0 htt,
            unitJet_eq_zero_of_ne (Or.inl hne), Pi.zero_apply]
  have hxi_eq : ∀ (k : Fin 3),
      (fun q : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ V.xi q.1 q.2 k) =
        fun q ↦ (fun z : Fin 3 → ℝ ↦ V.xi z 0 k) q.1 :=
    fun k ↦ funext fun q ↦ hxi_ind q.1 q.2 k
  have hxi_cd : ∀ k : Fin 3, ContDiff ℝ 3 (fun z : Fin 3 → ℝ ↦ V.xi z 0 k) := fun k ↦
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) k).contDiff.comp hxi).comp
      (contDiff_id.prodMk contDiff_const)
  have hD1 : ∀ c k, totalDeriv c (liftBase (r := 2) (fun q ↦ V.xi q.1 q.2 k)) w₁ =
      totalDeriv c (liftBase (r := 2) (fun q ↦ V.xi q.1 q.2 k)) w₀ := fun c k ↦ by
    rw [hxi_eq k, totalDeriv_liftBase_fst_only ((hxi_cd k).differentiable (by norm_num)),
      totalDeriv_liftBase_fst_only ((hxi_cd k).differentiable (by norm_num))]
    simp [w₁, w₀]
  have hD2 : ∀ c d k,
      totalDeriv c (totalDeriv d (liftBase (r := 1) (fun q ↦ V.xi q.1 q.2 k))) w₁ =
        totalDeriv c (totalDeriv d (liftBase (r := 1) (fun q ↦ V.xi q.1 q.2 k))) w₀ :=
    fun c d k ↦ by
      rw [hxi_eq k, totalDeriv2_liftBase_fst_only ((hxi_cd k).of_le (by norm_num)),
        totalDeriv2_liftBase_fst_only ((hxi_cd k).of_le (by norm_num))]
      simp [w₁, w₀]
  have hD3x : ∀ c d l k,
      totalDeriv c (totalDeriv d (totalDeriv l (liftBase (r := 0) (fun q ↦ V.xi q.1 q.2 k)))) w₁ =
        totalDeriv c (totalDeriv d (totalDeriv l (liftBase (r := 0) (fun q ↦ V.xi q.1 q.2 k))))
          w₀ := fun c d l k ↦ by
    rw [hxi_eq k, totalDeriv3_liftBase_fst_only (hxi_cd k),
      totalDeriv3_liftBase_fst_only (hxi_cd k)]
    simp [w₁, w₀]
  have hw_zero : ∀ K : JetMultiIndex 3 3, w₁.2 K 0 = w₀.2 K 0 := fun K ↦ by
    by_cases h0 : K = 0
    · subst h0; simp [w₁, w₀]
    · by_cases htt : K = idxTT.castLe (by norm_num)
      · subst htt; simp only [w₁, w₀, onShellJet_snd_idxTT, Pi.zero_apply,
          unitJet_eq_zero_of_ne (Or.inr zero_ne_one)]
      · rw [onShellJet_snd_of_ne _ _ _ _ _ h0 (fun h ↦ htt h.1),
          onShellJet_snd_of_ne _ _ _ _ _ h0 (fun h ↦ htt h.1)]
        simp only [Pi.zero_apply, unitJet_eq_zero_of_ne (Or.inr zero_ne_one)]
  have hyyt_eq : w₁.2 idxYYT = w₀.2 idxYYT := by
    ext β
    have h0' : idxYYT ≠ 0 := jmi_ne_of_tuple (by simp [idxYYT_eq])
    have htt : idxYYT ≠ idxTT.castLe (by norm_num) :=
      jmi_ne_of_tuple (by simp [idxYYT_eq, idxTT_eq])
    have hne : idxYYT ≠ idxXXT := jmi_ne_of_tuple (by simp [idxYYT_eq, idxXXT_eq])
    rw [onShellJet_snd_of_ne _ _ _ _ _ h0' (fun h ↦ htt h.1),
      onShellJet_snd_of_ne _ _ _ _ _ h0' (fun h ↦ htt h.1)]
    simp only [Pi.zero_apply, unitJet_eq_zero_of_ne (Or.inl hne)]
  have hphi0_cd : ContDiff ℝ 3 (fun q : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ V.phi q.1 q.2 0) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).contDiff.comp hphi
  have hD3p1 :
      totalDeriv 2 (totalDeriv 1 (totalDeriv 1 (liftBase (fun q ↦ V.phi q.1 q.2 0)))) w₁ =
        totalDeriv 2 (totalDeriv 1 (totalDeriv 1 (liftBase (fun q ↦ V.phi q.1 q.2 0)))) w₀ :=
    totalDeriv3_liftBase_eq_trunc hphi0_cd ht hyyt_eq
  have hw₁_s : ∀ i : Fin 3, w₁.2 (JetMultiIndex.single i) = 0 := fun i ↦ by
    ext β
    have h0' : (JetMultiIndex.single (m := 3) (r := 2) i : JetMultiIndex 3 3) ≠ 0 :=
      JetMultiIndex.single_ne_zero i
    have htt : (JetMultiIndex.single (m := 3) (r := 2) i : JetMultiIndex 3 3) ≠
        idxTT.castLe (by norm_num) := fun h ↦ by
      have ho := congrArg JetMultiIndex.order h; simp [idxTT_eq] at ho
    have hne : (JetMultiIndex.single (m := 3) (r := 2) i : JetMultiIndex 3 3) ≠ idxXXT :=
      fun h ↦ by have ho := congrArg JetMultiIndex.order h; simp [idxXXT_eq] at ho
    rw [onShellJet_snd_of_ne _ _ _ _ _ h0' (fun h ↦ htt h.1)]
    simp only [unitJet_eq_zero_of_ne (Or.inl hne), Pi.zero_apply]
  have hw₀_s : ∀ i : Fin 3, w₀.2 (JetMultiIndex.single i) = 0 := fun i ↦ by
    ext β
    have h0' : (JetMultiIndex.single (m := 3) (r := 2) i : JetMultiIndex 3 3) ≠ 0 :=
      JetMultiIndex.single_ne_zero i
    have htt : (JetMultiIndex.single (m := 3) (r := 2) i : JetMultiIndex 3 3) ≠
        idxTT.castLe (by norm_num) := fun h ↦ by
      have ho := congrArg JetMultiIndex.order h; simp [idxTT_eq] at ho
    rw [onShellJet_snd_of_ne _ _ _ _ _ h0' (fun h ↦ htt h.1)]; rfl
  have hw_2 : ∀ c d : Fin 3,
      w₁.2 ((JetMultiIndex.single c).addSingle d) =
        w₀.2 ((JetMultiIndex.single c).addSingle d) := fun c d ↦ by
    have := congrArg (fun z : JetPoint 3 2 2 ↦ z.2 ((JetMultiIndex.single c).addSingle d)) ht
    simpa using this
  have hxxt₁ : w₁.2 idxXXT = Pi.single (1 : Fin 2) (1 : ℝ) := by
    ext β
    have h0' : idxXXT ≠ 0 := jmi_ne_of_tuple (by simp [idxXXT_eq])
    have htt : idxXXT ≠ idxTT.castLe (by norm_num) :=
      jmi_ne_of_tuple (by simp [idxXXT_eq, idxTT_eq])
    rw [onShellJet_snd_of_ne _ _ _ _ _ h0' (fun h ↦ htt h.1)]
    fin_cases β <;> simp
  have hxxt₀ : w₀.2 idxXXT = 0 := by
    ext β
    have h0' : idxXXT ≠ 0 := jmi_ne_of_tuple (by simp [idxXXT_eq])
    have htt : idxXXT ≠ idxTT.castLe (by norm_num) :=
      jmi_ne_of_tuple (by simp [idxXXT_eq, idxTT_eq])
    rw [onShellJet_snd_of_ne _ _ _ _ _ h0' (fun h ↦ htt h.1)]; rfl
  have hD3p0 :
      totalDeriv 2 (totalDeriv 0 (totalDeriv 0 (liftBase (fun q ↦ V.phi q.1 q.2 0)))) w₁ -
        totalDeriv 2 (totalDeriv 0 (totalDeriv 0 (liftBase (fun q ↦ V.phi q.1 q.2 0)))) w₀ =
      fderiv ℝ (fun q ↦ V.phi q.1 q.2 0) (p, uf) (0, Pi.single 1 1) := by
    rw [totalDeriv_totalDeriv_totalDeriv_liftBase 2 0 0 hphi0_cd.contDiffAt,
      totalDeriv_totalDeriv_totalDeriv_liftBase 2 0 0 hphi0_cd.contDiffAt]
    simp only [onShellJet_fst, onShellJet_snd_zero, hw₁_s, hw₀_s, hw_2, w₁, w₀]
    have hadd : ((JetMultiIndex.single (m := 3) (r := 0) 0).addSingle 0).addSingle 2 = idxXXT := rfl
    rw [hadd, hxxt₁, hxxt₀]
    simp only [← Prod.zero_eq_mk, map_zero, add_zero]
    ring
  have ha0 : V.prolongAction 3 (viscoelasticPde a b) w₀ = 0 :=
    V_prolongAction_onShellJet hsym p uf 0
  have ha1 : V.prolongAction 3 (viscoelasticPde a b) w₁ = 0 :=
    V_prolongAction_onShellJet hsym p uf (unitJet idxXXT 1)
  have hdiff : V.prolongAction 3 (viscoelasticPde a b) w₁ -
      V.prolongAction 3 (viscoelasticPde a b) w₀ = 0 := by rw [ha1, ha0, sub_zero]
  rw [prolongAction_viscoelasticPde_eq a b V hxi hphi w₁,
    prolongAction_viscoelasticPde_eq a b V hxi hphi w₀] at hdiff
  rw [ht] at hdiff
  have h1 : w₁.1 = w₀.1 := by simp [w₁, w₀]
  have h0 : w₁.2 0 = w₀.2 0 := by simp [w₁, w₀]
  rw [h1, h0, hD3p1] at hdiff
  simp only [hD1, hD2, hD3x, hw_zero] at hdiff
  have hlin : -a * (totalDeriv 2 (totalDeriv 0 (totalDeriv 0 (liftBase (fun q ↦ V.phi q.1 q.2 0))))
      w₁ - totalDeriv 2 (totalDeriv 0 (totalDeriv 0 (liftBase (fun q ↦ V.phi q.1 q.2 0)))) w₀) =
      0 := by linear_combination hdiff
  rw [hD3p0] at hlin
  exact (mul_eq_zero.mp hlin).resolve_left (neg_ne_zero.mpr ha)

/-- The unconditional excerpted determining equations printed in `ViscoelasticEQ.tex`
(lines 157–163): for every `a, b : ℝ` and every `C^3` symmetry `V`,
`-a ξ¹_t = 0`, `a ξ¹_f = 0`, `a ξ¹_uu = 0`, `a ξ²_uf = 0`, `a ξ³_uuf = 0`,
`-3a φ¹_ff = 0`, and `-a φ¹_fff = 0`. -/
theorem determining_system_excerpt {a b : ℝ} {V : PdePointVectorField 3 2}
    (hxi : ContDiff ℝ 3 (fun p : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ V.xi p.1 p.2))
    (hphi : ContDiff ℝ 3 (fun p : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ V.phi p.1 p.2))
    (hsym : IsPdePointSymmetryOn Set.univ V 3 (viscoelasticPde a b))
    (p : Fin 3 → ℝ) (uf : Fin 2 → ℝ) :
    -a * fderiv ℝ (fun q : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ V.xi q.1 q.2 0)
        (p, uf) (Pi.single 2 1, 0) = 0 ∧
    a * fderiv ℝ (fun q : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ V.xi q.1 q.2 0)
        (p, uf) (0, Pi.single 1 1) = 0 ∧
    a * TauCeti.iteratedFDerivAlong ℝ [(0, Pi.single 0 1), (0, Pi.single 0 1)]
        (fun q : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ V.xi q.1 q.2 0) (p, uf) = 0 ∧
    a * TauCeti.iteratedFDerivAlong ℝ [(0, Pi.single 1 1), (0, Pi.single 0 1)]
        (fun q : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ V.xi q.1 q.2 1) (p, uf) = 0 ∧
    a * TauCeti.iteratedFDerivAlong ℝ [(0, Pi.single 1 1), (0, Pi.single 0 1), (0, Pi.single 0 1)]
        (fun q : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ V.xi q.1 q.2 2) (p, uf) = 0 ∧
    -3 * a * TauCeti.iteratedFDerivAlong ℝ [(0, Pi.single 1 1), (0, Pi.single 1 1)]
        (fun q : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ V.phi q.1 q.2 0) (p, uf) = 0 ∧
    -a * TauCeti.iteratedFDerivAlong ℝ [(0, Pi.single 1 1), (0, Pi.single 1 1), (0, Pi.single 1 1)]
        (fun q : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ V.phi q.1 q.2 0) (p, uf) = 0 := by
  by_cases ha : a = 0
  · subst ha; simp
  · obtain ⟨hx0t, hx0u, hx0f⟩ := xi0_partials_zero ha hxi hphi hsym
    obtain ⟨_, hx1u, _⟩ := xi1_partials_zero ha hxi hphi hsym
    obtain ⟨_, hx2u, _⟩ := xi2_partials_x_zero ha hxi hphi hsym
    have hf0 : TauCeti.iteratedFDerivAlong ℝ [(0, Pi.single 0 1)]
        (fun z : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ V.xi z.1 z.2 0) = 0 := funext fun q ↦ by
      rw [TauCeti.iteratedFDerivAlong_cons_apply, TauCeti.iteratedFDerivAlong_nil]
      exact hx0u q.1 q.2
    have hf1 : TauCeti.iteratedFDerivAlong ℝ [(0, Pi.single 0 1)]
        (fun z : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ V.xi z.1 z.2 1) = 0 := funext fun q ↦ by
      rw [TauCeti.iteratedFDerivAlong_cons_apply, TauCeti.iteratedFDerivAlong_nil]
      exact hx1u q.1 q.2
    have hf2 : TauCeti.iteratedFDerivAlong ℝ [(0, Pi.single 0 1)]
        (fun z : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ V.xi z.1 z.2 2) = 0 := funext fun q ↦ by
      rw [TauCeti.iteratedFDerivAlong_cons_apply, TauCeti.iteratedFDerivAlong_nil]
      exact hx2u q.1 q.2
    have hf2'' : TauCeti.iteratedFDerivAlong ℝ [(0, Pi.single 0 1), (0, Pi.single 0 1)]
        (fun z : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ V.xi z.1 z.2 2) = 0 := funext fun q ↦ by
      rw [TauCeti.iteratedFDerivAlong_cons_apply, hf2]; simp
    have hpf : TauCeti.iteratedFDerivAlong ℝ [(0, Pi.single 1 1)]
        (fun z : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ V.phi z.1 z.2 0) = 0 := funext fun q ↦ by
      rw [TauCeti.iteratedFDerivAlong_cons_apply, TauCeti.iteratedFDerivAlong_nil]
      exact phi0_f_partial_zero_of_ne_zero ha hxi hphi hsym q.1 q.2
    have hpf'' : TauCeti.iteratedFDerivAlong ℝ [(0, Pi.single 1 1), (0, Pi.single 1 1)]
        (fun z : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ V.phi z.1 z.2 0) = 0 := funext fun q ↦ by
      rw [TauCeti.iteratedFDerivAlong_cons_apply, hpf]; simp
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [hx0t p uf]
    · simp [hx0f p uf]
    · rw [TauCeti.iteratedFDerivAlong_cons_apply, hf0]; simp
    · rw [TauCeti.iteratedFDerivAlong_cons_apply, hf1]; simp
    · rw [TauCeti.iteratedFDerivAlong_cons_apply, hf2'']; simp
    · rw [TauCeti.iteratedFDerivAlong_cons_apply, hpf]; simp
    · rw [TauCeti.iteratedFDerivAlong_cons_apply, hpf'']; simp

private lemma xi_probe_unit0_order3 {a b : ℝ} {V : PdePointVectorField 3 2}
    (hxi : ContDiff ℝ 3 (fun p : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ V.xi p.1 p.2))
    (hphi : ContDiff ℝ 3 (fun p : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ V.phi p.1 p.2))
    (hsym : IsPdePointSymmetryOn Set.univ V 3 (viscoelasticPde a b))
    (hxi_ind : ∀ p uf k, V.xi p uf k = V.xi p 0 k)
    (hx2_d0 : MultiIndex.coordDeriv ℝ 0 (fun z : Fin 3 → ℝ ↦ V.xi z 0 2) = 0)
    (hx2_d1 : MultiIndex.coordDeriv ℝ 1 (fun z : Fin 3 → ℝ ↦ V.xi z 0 2) = 0)
    (p : Fin 3 → ℝ) {J₀ : JetMultiIndex 3 3} (hJ : J₀ = idxXXT ∨ J₀ = idxYYT) :
    let ξb : Fin 3 → (Fin 3 → ℝ) → ℝ := fun k z ↦ V.xi z 0 k
    a * ((if (J₀ : Fin 3 → ℕ) = idxXXT then 2 * MultiIndex.coordDeriv ℝ 0 (ξb 0) p else
        2 * MultiIndex.coordDeriv ℝ 1 (ξb 1) p) - MultiIndex.coordDeriv ℝ 2 (ξb 2) p) = 0 := by
  let ξb : Fin 3 → (Fin 3 → ℝ) → ℝ := fun k z ↦ V.xi z 0 k
  have hxi_eq : ∀ k : Fin 3,
      (fun q : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ V.xi q.1 q.2 k) = fun q ↦ ξb k q.1 :=
    fun k ↦ funext fun q ↦ hxi_ind q.1 q.2 k
  have hxi_cd : ∀ k : Fin 3, ContDiff ℝ 3 (ξb k) := fun k ↦
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) k).contDiff.comp hxi).comp
      (contDiff_id.prodMk contDiff_const)
  have hphi0_cd : ContDiff ℝ 3 (fun q : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ V.phi q.1 q.2 0) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).contDiff.comp hphi
  let w₀ := onShellJet a b p 0 0
  let w₁ := onShellJet a b p 0 (unitJet J₀ 0)
  have ha0 : V.prolongAction 3 (viscoelasticPde a b) w₀ = 0 :=
    V_prolongAction_onShellJet hsym p 0 0
  have ha1 : V.prolongAction 3 (viscoelasticPde a b) w₁ = 0 :=
    V_prolongAction_onShellJet hsym p 0 (unitJet J₀ 0)
  have hdiff : V.prolongAction 3 (viscoelasticPde a b) w₁ -
      V.prolongAction 3 (viscoelasticPde a b) w₀ = 0 := by rw [ha1, ha0, sub_zero]
  have hw₀_all : ∀ K : JetMultiIndex 3 3, w₀.2 K = 0 := fun K ↦ by
    ext β; by_cases h0 : K = 0
    · subst h0; simp [w₀]
    · by_cases htt : K = idxTT.castLe (by norm_num)
      · subst htt
        match β with
        | 0 => simp [w₀]
        | 1 => exact onShellJet_snd_of_ne _ _ _ _ _ h0 (fun h ↦ by simp at h)
      · rw [onShellJet_snd_of_ne _ _ _ _ _ h0 (fun h ↦ htt h.1)]; rfl
  have hw₁_s : ∀ i : Fin 3, w₁.2 (JetMultiIndex.single i) = 0 := fun i ↦ by
    ext β
    have h0' : (JetMultiIndex.single (m := 3) (r := 2) i : JetMultiIndex 3 3) ≠ 0 :=
      JetMultiIndex.single_ne_zero i
    have htt : (JetMultiIndex.single (m := 3) (r := 2) i : JetMultiIndex 3 3) ≠
        idxTT.castLe (by norm_num) := fun h ↦ by
      have ho := congrArg JetMultiIndex.order h; simp [idxTT_eq] at ho
    have hne : (JetMultiIndex.single (m := 3) (r := 2) i : JetMultiIndex 3 3) ≠ J₀ := fun h ↦ by
      have ho := congrArg JetMultiIndex.order h
      rcases hJ with rfl | rfl <;> simp [idxXXT_eq, idxYYT_eq] at ho
    rw [onShellJet_snd_of_ne _ _ _ _ _ h0' (fun h ↦ htt h.1)]
    simp only [unitJet_eq_zero_of_ne (Or.inl hne), Pi.zero_apply]
  have hw₁_2 : ∀ c d : Fin 3,
      w₁.2 ((JetMultiIndex.single (m := 3) (r := 1) c).addSingle d) =
        if c = 2 ∧ d = 2 then a • Pi.single (0 : Fin 2) (1 : ℝ) else 0 := fun c d ↦ by
    by_cases hcd : c = 2 ∧ d = 2
    · rcases hcd with ⟨rfl, rfl⟩
      have hidx : (JetMultiIndex.single (m := 3) (r := 1) 2).addSingle 2 =
          idxTT.castLe (by norm_num) := by ext i; fin_cases i <;> simp [idxTT_eq]
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨rfl, rfl⟩ h), hidx]
      have hw0 : w₁.2 (idxTT.castLe (by norm_num)) 0 = a := by
        dsimp only [w₁]
        rw [onShellJet_snd_idxTT]
        rcases hJ with rfl | rfl <;>
        · simp only [unitJet_apply, coe_idxXXT, coe_idxYYT, coe_idxXX3, coe_idxYY3,
            fin3_fun_eq_iff, mXXT_def, mYYT_def, mXX_def, mYY_def]
          norm_num
      have hw1 : w₁.2 (idxTT.castLe (by norm_num)) 1 = 0 := by
        dsimp only [w₁]
        have h0' : idxTT.castLe (by norm_num : 2 ≤ 3) ≠ 0 :=
          jmi_ne_of_tuple (by simp [idxTT_eq])
        rw [onShellJet_snd_of_ne _ _ _ _ _ h0' (fun h ↦ by simp at h),
          unitJet_eq_zero_of_ne (Or.inr one_ne_zero)]
      ext β; match β with
      | 0 => simpa using hw0
      | 1 => simpa using hw1
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hcd)]
      ext β
      have h0' : (JetMultiIndex.single (m := 3) (r := 1) c).addSingle d ≠ 0 := fun h ↦ by
        have ho := congrArg JetMultiIndex.order h; simp at ho
      have htt : (JetMultiIndex.single (m := 3) (r := 1) c).addSingle d ≠
          idxTT.castLe (by norm_num) := fun h ↦ hcd ⟨by
        have h0c := congrArg (fun K : JetMultiIndex 3 3 ↦ K 2) h
        fin_cases c <;> fin_cases d <;> simp [idxTT_eq] at h0c ⊢, by
        have h0c := congrArg (fun K : JetMultiIndex 3 3 ↦ K 2) h
        fin_cases c <;> fin_cases d <;> simp [idxTT_eq] at h0c ⊢⟩
      have hne : (JetMultiIndex.single (m := 3) (r := 1) c).addSingle d ≠ J₀ := fun h ↦ by
        have ho := congrArg JetMultiIndex.order h
        rcases hJ with rfl | rfl <;> simp [idxXXT_eq, idxYYT_eq] at ho
      rw [onShellJet_snd_of_ne _ _ _ _ _ h0' (fun h ↦ htt h.1)]
      simp only [unitJet_eq_zero_of_ne (Or.inl hne), Pi.zero_apply]
  have hw₁_3 : ∀ c d l : Fin 3,
      w₁.2 (((JetMultiIndex.single (m := 3) (r := 0) c).addSingle d).addSingle l) 0 =
        if (((JetMultiIndex.single (m := 3) (r := 0) c).addSingle d).addSingle l :
            JetMultiIndex 3 3) = (J₀ : Fin 3 → ℕ) then 1 else 0 := fun c d l ↦ by
    have h0' : (((JetMultiIndex.single (m := 3) (r := 0) c).addSingle d).addSingle l :
        JetMultiIndex 3 3) ≠ 0 := fun h ↦ by
      have ho := congrArg JetMultiIndex.order h; simp at ho
    have htt : (((JetMultiIndex.single (m := 3) (r := 0) c).addSingle d).addSingle l :
        JetMultiIndex 3 3) ≠ idxTT.castLe (by norm_num) := fun h ↦ by
      have ho := congrArg JetMultiIndex.order h; simp [idxTT_eq] at ho
    rw [onShellJet_snd_of_ne _ _ _ _ _ h0' (fun h ↦ htt h.1)]
    simp only [unitJet_apply, and_true]
  have hw₁_xxt :
      w₁.2 idxXXT = if (J₀ : Fin 3 → ℕ) = idxXXT then Pi.single 0 1 else 0 := by
    have h0' : idxXXT ≠ 0 := jmi_ne_of_tuple (by simp [idxXXT_eq])
    have htt : idxXXT ≠ idxTT.castLe (by norm_num) :=
      jmi_ne_of_tuple (by simp [idxXXT_eq, idxTT_eq])
    have h1 : w₁.2 idxXXT 1 = 0 := by
      dsimp only [w₁]
      rw [onShellJet_snd_of_ne _ _ _ _ _ h0' (fun h ↦ htt h.1),
        unitJet_eq_zero_of_ne (Or.inr one_ne_zero)]
    have h0 : w₁.2 idxXXT 0 = if (J₀ : Fin 3 → ℕ) = idxXXT then 1 else 0 := by
      have h3 := hw₁_3 0 0 2
      have hEq : (((JetMultiIndex.single (m := 3) (r := 0) 0).addSingle 0).addSingle 2 :
          JetMultiIndex 3 3) = idxXXT := rfl
      rw [hEq] at h3; rw [h3]; simp only [eq_comm]
    ext β; match β with
    | 0 => rw [h0]; split_ifs <;> simp
    | 1 => rw [h1]; split_ifs <;> simp
  have hw₁_yyt :
      w₁.2 idxYYT = if (J₀ : Fin 3 → ℕ) = idxYYT then Pi.single 0 1 else 0 := by
    have h0' : idxYYT ≠ 0 := jmi_ne_of_tuple (by simp [idxYYT_eq])
    have htt : idxYYT ≠ idxTT.castLe (by norm_num) :=
      jmi_ne_of_tuple (by simp [idxYYT_eq, idxTT_eq])
    have h1 : w₁.2 idxYYT 1 = 0 := by
      dsimp only [w₁]
      rw [onShellJet_snd_of_ne _ _ _ _ _ h0' (fun h ↦ htt h.1),
        unitJet_eq_zero_of_ne (Or.inr one_ne_zero)]
    have h0 : w₁.2 idxYYT 0 = if (J₀ : Fin 3 → ℕ) = idxYYT then 1 else 0 := by
      have h3 := hw₁_3 1 1 2
      have hEq : (((JetMultiIndex.single (m := 3) (r := 0) 1).addSingle 1).addSingle 2 :
          JetMultiIndex 3 3) = idxYYT := rfl
      rw [hEq] at h3; rw [h3]; simp only [eq_comm]
    ext β; match β with
    | 0 => rw [h0]; split_ifs <;> simp
    | 1 => rw [h1]; split_ifs <;> simp
  have hw1_fst : w₁.1 = p := by simp [w₁]
  have hw0_fst : w₀.1 = p := by simp [w₀]
  have hw1_snd0 : w₁.2 0 = 0 := by simp [w₁]
  have hphi0_2 : ContDiff ℝ 2 (fun q : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ V.phi q.1 q.2 0) :=
    hphi0_cd.of_le (by norm_num)
  have hD2p : ∀ i j : Fin 3,
      totalDeriv i (totalDeriv j (liftBase (r := 0) (fun q ↦ V.phi q.1 q.2 0)))
          (truncJet (Nat.le_succ 2) w₁) -
        totalDeriv i (totalDeriv j (liftBase (r := 0) (fun q ↦ V.phi q.1 q.2 0)))
          (truncJet (Nat.le_succ 2) w₀) =
      if i = 2 ∧ j = 2 then
        a * fderiv ℝ (fun q ↦ V.phi q.1 q.2 0) (p, 0) (0, Pi.single 0 1) else 0 := fun i j ↦ by
    rw [totalDeriv_totalDeriv_liftBase i j hphi0_2.contDiffAt,
      totalDeriv_totalDeriv_liftBase i j hphi0_2.contDiffAt]
    have hcast : ((JetMultiIndex.single (m := 3) (r := 0) j).addSingle i).castLe (Nat.le_succ 2) =
        (JetMultiIndex.single (m := 3) (r := 1) j).addSingle i := rfl
    simp only [truncJet_fst, truncJet_snd_apply, JetMultiIndex.castLe_zero,
      JetMultiIndex.castLe_single, hcast, hw₁_s, hw₀_all, hw₁_2, hw1_fst, hw0_fst, hw1_snd0]
    by_cases hij : i = 2 ∧ j = 2
    · rcases hij with ⟨rfl, rfl⟩
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨rfl, rfl⟩ h),
        ite_eq_left_iff.mpr (fun h ↦ absurd ⟨rfl, rfl⟩ h)]
      have hsm : ((0 : Fin 3 → ℝ), a • Pi.single (0 : Fin 2) (1 : ℝ)) =
          a • ((0 : Fin 3 → ℝ), Pi.single (0 : Fin 2) (1 : ℝ)) := by ext <;> simp
      rw [hsm, map_smul, smul_eq_mul, ← Prod.zero_eq_mk, map_zero]
      ring
    · have hji : ¬(j = 2 ∧ i = 2) := fun h ↦ hij ⟨h.2, h.1⟩
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hji),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hij), ← Prod.zero_eq_mk, map_zero]
      ring
  have hD3p_xxt :
      totalDeriv 2 (totalDeriv 0 (totalDeriv 0 (liftBase (fun q ↦ V.phi q.1 q.2 0)))) w₁ -
        totalDeriv 2 (totalDeriv 0 (totalDeriv 0 (liftBase (fun q ↦ V.phi q.1 q.2 0)))) w₀ =
      if (J₀ : Fin 3 → ℕ) = idxXXT then
        fderiv ℝ (fun q ↦ V.phi q.1 q.2 0) (p, 0) (0, Pi.single 0 1) else 0 := by
    rw [totalDeriv_totalDeriv_totalDeriv_liftBase 2 0 0 hphi0_cd.contDiffAt,
      totalDeriv_totalDeriv_totalDeriv_liftBase 2 0 0 hphi0_cd.contDiffAt]
    simp only [hw1_fst, hw0_fst, hw1_snd0, hw₁_s, hw₀_all]
    have h002 : ((JetMultiIndex.single (m := 3) (r := 0) 0).addSingle 0).addSingle 2 = idxXXT := rfl
    have h02 : (0 : Fin 3) ≠ 2 := by decide
    rw [h002, hw₁_2, hw₁_2, hw₁_xxt]
    simp only [h02, and_false, ↓reduceIte, ← Prod.zero_eq_mk, map_zero, add_zero]
    split_ifs <;> simp [← Prod.zero_eq_mk]
  have hD3p_yyt :
      totalDeriv 2 (totalDeriv 1 (totalDeriv 1 (liftBase (fun q ↦ V.phi q.1 q.2 0)))) w₁ -
        totalDeriv 2 (totalDeriv 1 (totalDeriv 1 (liftBase (fun q ↦ V.phi q.1 q.2 0)))) w₀ =
      if (J₀ : Fin 3 → ℕ) = idxYYT then
        fderiv ℝ (fun q ↦ V.phi q.1 q.2 0) (p, 0) (0, Pi.single 0 1) else 0 := by
    rw [totalDeriv_totalDeriv_totalDeriv_liftBase 2 1 1 hphi0_cd.contDiffAt,
      totalDeriv_totalDeriv_totalDeriv_liftBase 2 1 1 hphi0_cd.contDiffAt]
    simp only [hw1_fst, hw0_fst, hw1_snd0, hw₁_s, hw₀_all]
    have h112 : ((JetMultiIndex.single (m := 3) (r := 0) 1).addSingle 1).addSingle 2 = idxYYT := rfl
    have h12 : (1 : Fin 3) ≠ 2 := by decide
    rw [h112, hw₁_2, hw₁_2, hw₁_yyt]
    simp only [h12, and_false, ↓reduceIte, ← Prod.zero_eq_mk, map_zero, add_zero]
    split_ifs <;> simp [← Prod.zero_eq_mk]
  have hD1w : ∀ c k, totalDeriv c (liftBase (r := 2) (fun q ↦ V.xi q.1 q.2 k)) w₁ =
      MultiIndex.coordDeriv ℝ c (ξb k) p := fun c k ↦ by
    rw [hxi_eq k, totalDeriv_liftBase_fst_only ((hxi_cd k).differentiable (by norm_num))]
    simp [w₁]
  have hD1t : ∀ c k,
      totalDeriv c (liftBase (r := 1) (fun q ↦ V.xi q.1 q.2 k)) (truncJet (Nat.le_succ 2) w₁) =
        MultiIndex.coordDeriv ℝ c (ξb k) p := fun c k ↦ by
    rw [hxi_eq k, totalDeriv_liftBase_fst_only ((hxi_cd k).differentiable (by norm_num))]
    simp [w₁]
  have hD2w : ∀ c d k,
      totalDeriv c (totalDeriv d (liftBase (r := 1) (fun q ↦ V.xi q.1 q.2 k))) w₁ =
        MultiIndex.coordDeriv ℝ c (MultiIndex.coordDeriv ℝ d (ξb k)) p := fun c d k ↦ by
    rw [hxi_eq k, totalDeriv2_liftBase_fst_only ((hxi_cd k).of_le (by norm_num))]
    simp [w₁]
  have hφ1 : V.phi w₁.1 (w₁.2 0) 1 = V.phi w₀.1 0 1 := by
    simp [w₁, w₀]
  have hcast2 : ∀ (c d : Fin 3),
      ((JetMultiIndex.single (m := 3) (r := 0) c).addSingle d).castLe (Nat.le_succ 2) =
        (JetMultiIndex.single (m := 3) (r := 1) c).addSingle d := fun _ _ ↦ rfl
  rw [prolongAction_viscoelasticPde_eq a b V hxi hphi w₁,
    prolongAction_viscoelasticPde_eq a b V hxi hphi w₀] at hdiff
  simp only [truncJet_snd_apply, JetMultiIndex.castLe_single, hcast2,
    hw₀_all, Pi.zero_apply, zero_mul, Finset.sum_const_zero, sub_zero] at hdiff
  have hd22 := hD2p 2 2
  have hd00 := hD2p 0 0
  have hd11 := hD2p 1 1
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  simp only [and_self, ↓reduceIte] at hd22
  simp only [h02, h12, and_self, ↓reduceIte] at hd00 hd11
  simp only [Fin.sum_univ_three, hD1w, hD1t, hD2w, hw₁_s, hw₁_2, hw₁_3, Pi.zero_apply] at hdiff
  have hx2_d00 : MultiIndex.coordDeriv ℝ 0 (MultiIndex.coordDeriv ℝ 0 (ξb 2)) p = 0 := by
    change MultiIndex.coordDeriv ℝ 0 (MultiIndex.coordDeriv ℝ 0 (fun z ↦ V.xi z 0 2)) p = 0
    rw [hx2_d0]; simp [MultiIndex.coordDeriv_apply]
  have hx2_d11 : MultiIndex.coordDeriv ℝ 1 (MultiIndex.coordDeriv ℝ 1 (ξb 2)) p = 0 := by
    change MultiIndex.coordDeriv ℝ 1 (MultiIndex.coordDeriv ℝ 1 (fun z ↦ V.xi z 0 2)) p = 0
    rw [hx2_d1]; simp [MultiIndex.coordDeriv_apply]
  dsimp only
  dsimp only [ξb] at hdiff hx2_d00 hx2_d11
  rcases hJ with rfl | rfl
  · have hneq : ((idxXXT : JetMultiIndex 3 3) : Fin 3 → ℕ) ≠ idxYYT := fun hc ↦
      jmi_ne_of_tuple (by simp [idxXXT_eq, idxYYT_eq]) (JetMultiIndex.ext (congrFun hc))
    have hD3p_x := hD3p_xxt
    have hD3p_y := hD3p_yyt
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)] at hD3p_x
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hneq)] at hD3p_y
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
    simp only [h02, h12, Fin.isValue, fin3_fun_eq_iff, JetMultiIndex.coe_addSingle,
      JetMultiIndex.coe_single, coe_idxXXT, mXXT_def, Pi.add_apply, Pi.single_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hdiff
    norm_num at hdiff
    simp only [← MultiIndex.coordDeriv_apply] at hdiff
    linear_combination hdiff + a * hD3p_x + a * hD3p_y - hd22 + b * hd00 + b * hd11 -
      a ^ 2 * hx2_d00 - a ^ 2 * hx2_d11 + hφ1
  · have hneq : ((idxYYT : JetMultiIndex 3 3) : Fin 3 → ℕ) ≠ idxXXT := fun hc ↦
      jmi_ne_of_tuple (by simp [idxYYT_eq, idxXXT_eq]) (JetMultiIndex.ext (congrFun hc))
    have hD3p_x := hD3p_xxt
    have hD3p_y := hD3p_yyt
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hneq)] at hD3p_x
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)] at hD3p_y
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hneq)]
    simp only [h02, h12, Fin.isValue, fin3_fun_eq_iff, JetMultiIndex.coe_addSingle,
      JetMultiIndex.coe_single, coe_idxYYT, mYYT_def, Pi.add_apply, Pi.single_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hdiff
    norm_num at hdiff
    simp only [← MultiIndex.coordDeriv_apply] at hdiff
    linear_combination hdiff + a * hD3p_x + a * hD3p_y - hd22 + b * hd00 + b * hd11 -
      a ^ 2 * hx2_d00 - a ^ 2 * hx2_d11 + hφ1

private lemma xi_scaling_eq_of_ne_zero {a b : ℝ} (ha : a ≠ 0) {V : PdePointVectorField 3 2}
    (hxi : ContDiff ℝ 3 (fun p : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ V.xi p.1 p.2))
    (hphi : ContDiff ℝ 3 (fun p : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ V.phi p.1 p.2))
    (hsym : IsPdePointSymmetryOn Set.univ V 3 (viscoelasticPde a b))
    (p : Fin 3 → ℝ) :
    (2 * MultiIndex.coordDeriv ℝ 0 (fun z : Fin 3 → ℝ ↦ V.xi z 0 0) p =
        MultiIndex.coordDeriv ℝ 2 (fun z : Fin 3 → ℝ ↦ V.xi z 0 2) p) ∧
    (2 * MultiIndex.coordDeriv ℝ 1 (fun z : Fin 3 → ℝ ↦ V.xi z 0 1) p =
        MultiIndex.coordDeriv ℝ 2 (fun z : Fin 3 → ℝ ↦ V.xi z 0 2) p) := by
  obtain ⟨hxi_ind, _, _, hx2xy⟩ := xi_indep_of_ne_zero ha hxi hphi hsym
  have hxi_cd : ContDiff ℝ 3 (fun z : Fin 3 → ℝ ↦ V.xi z 0 2) :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 2).contDiff.comp hxi).comp
      (contDiff_id.prodMk contDiff_const)
  have hx2_d : ∀ i : Fin 3, i = 0 ∨ i = 1 →
      MultiIndex.coordDeriv ℝ i (fun z : Fin 3 → ℝ ↦ V.xi z 0 2) = 0 := fun i hi ↦ by
    funext z; rw [MultiIndex.coordDeriv_apply]
    have hconst : (fun s : ℝ ↦ V.xi (z + s • Pi.single i (1 : ℝ)) 0 2) =
        fun _ ↦ V.xi z 0 2 := by
      funext s; rw [hx2xy (z + s • Pi.single i 1), hx2xy z]
      rcases hi with rfl | rfl <;> simp
    have hd : HasDerivAt (fun s : ℝ ↦ V.xi (z + s • Pi.single i (1 : ℝ)) 0 2) 0 0 := by
      rw [hconst]; exact hasDerivAt_const 0 _
    have hγ : HasDerivAt (fun s : ℝ ↦ z + s • Pi.single i (1 : ℝ)) (Pi.single i (1 : ℝ)) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single i (1 : ℝ))).const_add z
    have hfd := (hxi_cd.differentiable (by norm_num) (z + (0 : ℝ) • Pi.single i 1)).hasFDerivAt
      |>.comp_hasDerivAt 0 hγ
    simpa using (hd.unique hfd).symm
  have h1 := xi_probe_unit0_order3 hxi hphi hsym hxi_ind
    (hx2_d 0 (Or.inl rfl)) (hx2_d 1 (Or.inr rfl)) p (Or.inl rfl)
  have h2 := xi_probe_unit0_order3 hxi hphi hsym hxi_ind
    (hx2_d 0 (Or.inl rfl)) (hx2_d 1 (Or.inr rfl)) p (Or.inr rfl)
  have hneq : ((idxYYT : JetMultiIndex 3 3) : Fin 3 → ℕ) ≠ idxXXT := fun hc ↦
    jmi_ne_of_tuple (by simp [idxYYT_eq, idxXXT_eq]) (JetMultiIndex.ext (congrFun hc))
  dsimp only at h1 h2
  rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)] at h1
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hneq)] at h2
  exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left ha),
    sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left ha)⟩

/-- Whenever `a ≠ 0`, any `C^3` symmetry `V` of `viscoelasticPde a b` has Euclidean-plus-scaling
base components `ξ¹ = k₀ x + c₄ y + c₁`, `ξ² = -c₄ x + k₀ y + c₂`, `ξ³ = 2 k₀ t + c₃`. -/
theorem xi_classification_of_ne_zero {a b : ℝ} (ha : a ≠ 0) {V : PdePointVectorField 3 2}
    (hxi : ContDiff ℝ 3 (fun p : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ V.xi p.1 p.2))
    (hphi : ContDiff ℝ 3 (fun p : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ V.phi p.1 p.2))
    (hsym : IsPdePointSymmetryOn Set.univ V 3 (viscoelasticPde a b)) :
    ∃ k₀ c₁ c₂ c₃ c₄ : ℝ, ∀ p uf,
      V.xi p uf 0 = k₀ * p 0 + c₄ * p 1 + c₁ ∧
      V.xi p uf 1 = -c₄ * p 0 + k₀ * p 1 + c₂ ∧
      V.xi p uf 2 = 2 * k₀ * p 2 + c₃ := by
  obtain ⟨hxi_ind, hx0t, hx1t, hx2xy⟩ := xi_indep_of_ne_zero ha hxi hphi hsym
  let ξb : Fin 3 → (Fin 3 → ℝ) → ℝ := fun k z ↦ V.xi z 0 k
  have hξcd : ∀ k : Fin 3, ContDiff ℝ 3 (ξb k) := fun k ↦
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) k).contDiff.comp hxi).comp
      (contDiff_id.prodMk contDiff_const)
  have hξdiff : ∀ k : Fin 3, Differentiable ℝ (ξb k) := fun k ↦
    (hξcd k).differentiable (by norm_num)
  have hscale := xi_scaling_eq_of_ne_zero ha hxi hphi hsym
  let k₀ : ℝ := (1 / 2 : ℝ) * MultiIndex.coordDeriv ℝ 2 (ξb 2) 0
  have hcd2_xy : ∀ z : Fin 3 → ℝ,
      MultiIndex.coordDeriv ℝ 2 (ξb 2) z = MultiIndex.coordDeriv ℝ 2 (ξb 2) ![0, 0, z 2] :=
    fun z ↦ by
      rw [MultiIndex.coordDeriv_apply, MultiIndex.coordDeriv_apply]
      have hfun : (fun s : ℝ ↦ ξb 2 (z + s • Pi.single 2 (1 : ℝ))) =
          fun s ↦ ξb 2 (![0, 0, z 2] + s • Pi.single 2 (1 : ℝ)) := by
        funext s; change V.xi (z + s • Pi.single 2 1) 0 2 =
          V.xi (![0, 0, z 2] + s • Pi.single 2 1) 0 2
        rw [hx2xy (z + s • Pi.single 2 1), hx2xy (![0, 0, z 2] + s • Pi.single 2 1)]
        simp [Pi.add_apply]
      have hγ1 : HasDerivAt (fun s : ℝ ↦ z + s • Pi.single 2 (1 : ℝ))
          (Pi.single 2 (1 : ℝ)) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single 2 (1 : ℝ))).const_add z
      have hγ0 : HasDerivAt (fun s : ℝ ↦ ![0, 0, z 2] + s • Pi.single 2 (1 : ℝ))
          (Pi.single 2 (1 : ℝ)) 0 := by
        simpa using
          ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single 2 (1 : ℝ))).const_add ![0, 0, z 2]
      have hd1 :=
        ((hξdiff 2 (z + (0 : ℝ) • Pi.single 2 1)).hasFDerivAt).comp_hasDerivAt (0 : ℝ) hγ1
      have hd0 :=
        ((hξdiff 2 (![0, 0, z 2] + (0 : ℝ) • Pi.single 2 1)).hasFDerivAt).comp_hasDerivAt
          (0 : ℝ) hγ0
      simp only [zero_smul, add_zero] at hd1 hd0
      change HasDerivAt (fun s : ℝ ↦ ξb 2 (z + s • Pi.single 2 (1 : ℝ))) _ 0 at hd1
      change HasDerivAt (fun s : ℝ ↦ ξb 2 (![0, 0, z 2] + s • Pi.single 2 (1 : ℝ))) _ 0 at hd0
      rw [hfun] at hd1
      exact hd1.unique hd0
  have hcd0_t : ∀ z : Fin 3 → ℝ,
      MultiIndex.coordDeriv ℝ 0 (ξb 0) z = MultiIndex.coordDeriv ℝ 0 (ξb 0) ![z 0, z 1, 0] :=
    fun z ↦ by
      rw [MultiIndex.coordDeriv_apply, MultiIndex.coordDeriv_apply]
      have hfun : (fun s : ℝ ↦ ξb 0 (z + s • Pi.single 0 (1 : ℝ))) =
          fun s ↦ ξb 0 (![z 0, z 1, 0] + s • Pi.single 0 (1 : ℝ)) := by
        funext s; change V.xi (z + s • Pi.single 0 1) 0 0 =
          V.xi (![z 0, z 1, 0] + s • Pi.single 0 1) 0 0
        rw [hx0t (z + s • Pi.single 0 1), hx0t (![z 0, z 1, 0] + s • Pi.single 0 1)]
        simp [Pi.add_apply]
      have hγ1 : HasDerivAt (fun s : ℝ ↦ z + s • Pi.single 0 (1 : ℝ))
          (Pi.single 0 (1 : ℝ)) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single 0 (1 : ℝ))).const_add z
      have hγ0 : HasDerivAt (fun s : ℝ ↦ ![z 0, z 1, 0] + s • Pi.single 0 (1 : ℝ))
          (Pi.single 0 (1 : ℝ)) 0 := by
        simpa using
          ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single 0 (1 : ℝ))).const_add ![z 0, z 1, 0]
      have hd1 :=
        ((hξdiff 0 (z + (0 : ℝ) • Pi.single 0 1)).hasFDerivAt).comp_hasDerivAt (0 : ℝ) hγ1
      have hd0 :=
        ((hξdiff 0 (![z 0, z 1, 0] + (0 : ℝ) • Pi.single 0 1)).hasFDerivAt).comp_hasDerivAt
          (0 : ℝ) hγ0
      simp only [zero_smul, add_zero] at hd1 hd0
      change HasDerivAt (fun s : ℝ ↦ ξb 0 (z + s • Pi.single 0 (1 : ℝ))) _ 0 at hd1
      change HasDerivAt (fun s : ℝ ↦ ξb 0 (![z 0, z 1, 0] + s • Pi.single 0 (1 : ℝ))) _ 0 at hd0
      rw [hfun] at hd1
      exact hd1.unique hd0
  have hcd2_z : ∀ z : Fin 3 → ℝ,
      MultiIndex.coordDeriv ℝ 2 (ξb 2) z = MultiIndex.coordDeriv ℝ 2 (ξb 2) 0 := fun z ↦ by
    have h00 : (![0, 0, 0] : Fin 3 → ℝ) = 0 := by ext i; fin_cases i <;> rfl
    have h1 := (hscale ![0, 0, z 2]).1
    have h2 := (hscale (0 : Fin 3 → ℝ)).1
    have h3 : MultiIndex.coordDeriv ℝ 0 (ξb 0) ![0, 0, z 2] =
        MultiIndex.coordDeriv ℝ 0 (ξb 0) 0 := by
      rw [hcd0_t ![0, 0, z 2]]
      change MultiIndex.coordDeriv ℝ 0 (ξb 0) ![0, 0, 0] = MultiIndex.coordDeriv ℝ 0 (ξb 0) 0
      rw [h00]
    rw [hcd2_xy z]; change MultiIndex.coordDeriv ℝ 2 (ξb 2) ![0, 0, z 2] = _
    change 2 * MultiIndex.coordDeriv ℝ 0 (ξb 0) ![0, 0, z 2] =
      MultiIndex.coordDeriv ℝ 2 (ξb 2) ![0, 0, z 2] at h1
    change 2 * MultiIndex.coordDeriv ℝ 0 (ξb 0) 0 = MultiIndex.coordDeriv ℝ 2 (ξb 2) 0 at h2
    linarith
  have hx0_d : ∀ z : Fin 3 → ℝ, MultiIndex.coordDeriv ℝ 0 (ξb 0) z = k₀ := fun z ↦ by
    have h1 := (hscale z).1
    change 2 * MultiIndex.coordDeriv ℝ 0 (ξb 0) z = MultiIndex.coordDeriv ℝ 2 (ξb 2) z at h1
    rw [hcd2_z z] at h1
    dsimp only [k₀]; linarith
  have hx1_d : ∀ z : Fin 3 → ℝ, MultiIndex.coordDeriv ℝ 1 (ξb 1) z = k₀ := fun z ↦ by
    have h2 := (hscale z).2
    change 2 * MultiIndex.coordDeriv ℝ 1 (ξb 1) z = MultiIndex.coordDeriv ℝ 2 (ξb 2) z at h2
    rw [hcd2_z z] at h2
    dsimp only [k₀]; linarith
  have hx2_eq : ∀ t : ℝ, ξb 2 ![0, 0, t] = 2 * k₀ * t + ξb 2 0 := fun t ↦ by
    have hlin := fun_line_eq_linear (hξdiff 2) 0 (fun s ↦ hcd2_z _) t
    have hpt : (0 : Fin 3 → ℝ) + t • Pi.single 2 (1 : ℝ) = ![0, 0, t] := by
      ext i; fin_cases i <;> simp
    rw [hpt] at hlin
    rw [hlin]; dsimp only [k₀]; ring
  have hx0_x : ∀ x y : ℝ, ξb 0 ![x, y, 0] = k₀ * x + ξb 0 ![0, y, 0] := fun x y ↦ by
    have hlin := fun_line_eq_linear (hξdiff 0) ![0, y, 0] (fun s ↦ hx0_d _) x
    have hpt : ![0, y, 0] + x • Pi.single 0 (1 : ℝ) = ![x, y, 0] := by
      ext i; rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
      fin_cases i <;> simp
    rwa [hpt] at hlin
  have hx1_y : ∀ x y : ℝ, ξb 1 ![x, y, 0] = k₀ * y + ξb 1 ![x, 0, 0] := fun x y ↦ by
    have hlin := fun_line_eq_linear (hξdiff 1) ![x, 0, 0] (fun s ↦ hx1_d _) y
    have hpt : ![x, 0, 0] + y • Pi.single 1 (1 : ℝ) = ![x, y, 0] := by
      ext i; rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
      fin_cases i <;> simp
    rwa [hpt] at hlin
  let A : ℝ → ℝ := fun y ↦ ξb 0 ![0, y, 0]
  let B : ℝ → ℝ := fun x ↦ ξb 1 ![x, 0, 0]
  have hAdiff : Differentiable ℝ A :=
    (hξdiff 0).comp (differentiable_pi.mpr fun i ↦ by
      fin_cases i
      · exact differentiable_const 0
      · exact differentiable_id
      · exact differentiable_const 0)
  have hBdiff : Differentiable ℝ B :=
    (hξdiff 1).comp (differentiable_pi.mpr fun i ↦ by
      fin_cases i
      · exact differentiable_id
      · exact differentiable_const 0
      · exact differentiable_const 0)
  have hAB : ∀ x y : ℝ, deriv A y + deriv B x = 0 := fun x y ↦ by
    have heqA : (fun r : ℝ ↦ ξb 0 ![x, r, 0]) = fun r ↦ k₀ * x + A r :=
      funext fun r ↦ hx0_x x r
    have hγA : HasDerivAt (fun r : ℝ ↦ ((![x, r, 0] : Fin 3 → ℝ), (0 : Fin 2 → ℝ)))
        (Pi.single 1 (1 : ℝ), 0) y := by
      have h1 : HasDerivAt (fun r : ℝ ↦ ![x, 0, 0] + r • Pi.single 1 (1 : ℝ))
          (Pi.single 1 (1 : ℝ)) y := by
        simpa using ((hasDerivAt_id y).smul_const (Pi.single 1 (1 : ℝ))).const_add ![x, 0, 0]
      have h1' : (fun r : ℝ ↦ ![x, 0, 0] + r • Pi.single 1 (1 : ℝ)) = fun r ↦ ![x, r, 0] := by
        funext r; ext i; rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
        fin_cases i <;> simp
      rw [h1'] at h1
      exact h1.prodMk (hasDerivAt_const y (0 : Fin 2 → ℝ))
    have hdA_lhs : HasDerivAt (fun r : ℝ ↦ ξb 0 ![x, r, 0])
        (fderiv ℝ (fun q : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ V.xi q.1 q.2 0)
          (![x, y, 0], 0) (Pi.single 1 1, 0)) y := by
      have hfd := ((((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0).contDiff.comp
        hxi).differentiable (by norm_num) (![x, y, 0], 0)).hasFDerivAt).comp_hasDerivAt y hγA
      exact hfd
    have hdA_rhs : HasDerivAt (fun r : ℝ ↦ k₀ * x + A r) (deriv A y) y :=
      (hAdiff y).hasDerivAt.const_add (k₀ * x)
    rw [heqA] at hdA_lhs
    have hA_val : deriv A y = fderiv ℝ (fun q : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ V.xi q.1 q.2 0)
        (![x, y, 0], 0) (Pi.single 1 1, 0) := hdA_rhs.unique hdA_lhs
    have heqB : (fun r : ℝ ↦ ξb 1 ![r, y, 0]) = fun r ↦ k₀ * y + B r :=
      funext fun r ↦ hx1_y r y
    have hγB : HasDerivAt (fun r : ℝ ↦ ((![r, y, 0] : Fin 3 → ℝ), (0 : Fin 2 → ℝ)))
        (Pi.single 0 (1 : ℝ), 0) x := by
      have h1 : HasDerivAt (fun r : ℝ ↦ ![0, y, 0] + r • Pi.single 0 (1 : ℝ))
          (Pi.single 0 (1 : ℝ)) x := by
        simpa using ((hasDerivAt_id x).smul_const (Pi.single 0 (1 : ℝ))).const_add ![0, y, 0]
      have h1' : (fun r : ℝ ↦ ![0, y, 0] + r • Pi.single 0 (1 : ℝ)) = fun r ↦ ![r, y, 0] := by
        funext r; ext i; rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
        fin_cases i <;> simp
      rw [h1'] at h1
      exact h1.prodMk (hasDerivAt_const x (0 : Fin 2 → ℝ))
    have hdB_lhs : HasDerivAt (fun r : ℝ ↦ ξb 1 ![r, y, 0])
        (fderiv ℝ (fun q : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ V.xi q.1 q.2 1)
          (![x, y, 0], 0) (Pi.single 0 1, 0)) x := by
      have hfd := ((((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 1).contDiff.comp
        hxi).differentiable (by norm_num) (![x, y, 0], 0)).hasFDerivAt).comp_hasDerivAt x hγB
      exact hfd
    have hdB_rhs : HasDerivAt (fun r : ℝ ↦ k₀ * y + B r) (deriv B x) x :=
      (hBdiff x).hasDerivAt.const_add (k₀ * y)
    rw [heqB] at hdB_lhs
    have hB_val : deriv B x = fderiv ℝ (fun q : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ V.xi q.1 q.2 1)
        (![x, y, 0], 0) (Pi.single 0 1, 0) := hdB_rhs.unique hdB_lhs
    rw [hA_val, hB_val]
    exact xi0_y_add_xi1_x_eq_zero ha hxi hphi hsym ![x, y, 0] 0
  let c₄ : ℝ := deriv A 0
  have hAd : ∀ y : ℝ, deriv A y = c₄ := fun y ↦ by
    have h0 := hAB 0 0
    have hy := hAB 0 y
    dsimp only [c₄]; linarith
  have hBd : ∀ x : ℝ, deriv B x = -c₄ := fun x ↦ by
    have hx := hAB x 0
    dsimp only [c₄]; linarith
  have hA_eq : ∀ y : ℝ, A y = c₄ * y + ξb 0 0 := fun y ↦ by
    have h := fun1_eq_linear hAdiff hAd y
    have h0 : A 0 = ξb 0 ![0, 0, 0] := rfl
    have hz : (![0, 0, 0] : Fin 3 → ℝ) = 0 := by ext i; fin_cases i <;> rfl
    rw [hz] at h0; rwa [h0] at h
  have hB_eq : ∀ x : ℝ, B x = -c₄ * x + ξb 1 0 := fun x ↦ by
    have h := fun1_eq_linear hBdiff hBd x
    have h0 : B 0 = ξb 1 ![0, 0, 0] := rfl
    have hz : (![0, 0, 0] : Fin 3 → ℝ) = 0 := by ext i; fin_cases i <;> rfl
    rw [hz] at h0; rwa [h0] at h
  refine ⟨k₀, ξb 0 0, ξb 1 0, ξb 2 0, c₄, fun p uf ↦ ⟨?_, ?_, ?_⟩⟩
  · rw [hxi_ind p uf 0, hx0t p]
    change ξb 0 ![p 0, p 1, 0] = _
    rw [hx0_x (p 0) (p 1)]
    change k₀ * p 0 + A (p 1) = _
    rw [hA_eq (p 1)]; ring
  · rw [hxi_ind p uf 1, hx1t p]
    change ξb 1 ![p 0, p 1, 0] = _
    rw [hx1_y (p 0) (p 1)]
    change k₀ * p 1 + B (p 0) = _
    rw [hB_eq (p 0)]; ring
  · rw [hxi_ind p uf 2, hx2xy p]
    exact hx2_eq (p 2)

end DeterminingXi

end Papers.arxiv_2110_06849
