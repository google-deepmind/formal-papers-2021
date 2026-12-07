module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maria I. Delova, Olga S. Rozanova,
   "The Interplay of Regularizing Factors in the Model of Upper Hybrid Oscillations of Cold
   Plasma", arXiv:2111.07826 (v3), https://arxiv.org/abs/2111.07826, DOI:
   https://doi.org/10.1016/j.jmaa.2022.126449. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_07826.Equations

import PaperLib.Analysis.ODE.NonautonomousFlow
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.TangentCone.Prod

/-!
# Upper Hybrid Plasma Oscillations: Characteristic Flow, Inversion, and Global Existence

This module develops the method of characteristics and the Lagrangian-Eulerian diffeomorphism
criterion for the one-dimensional upper hybrid plasma oscillation Cauchy problem (`\eqref{3gl5non}`,
`\eqref{cd2}`, `\eqref{charV}`, `` in `arXiv:2111.07826v3`,
`Hybrid2.tex`):

1. **Existence and uniqueness of characteristics on `C¹` solutions**: without requiring `C²`
   regularity, every `C¹` solution `(V₁, V₂, E)` on `[a, b] ⊆ J` (`a < b`) admits unique
   characteristic curves `γ'(s) = V₁ s (γ s)` via a spatially clamped Bielecki-Picard flow and
   an energy-trapping exit-time argument, yielding `IsUpperHybridSolOn.eval_uhCharMap`,
   `IsUpperHybridSolOn.surjective_uhCharMap`, and Cauchy uniqueness `eq_of_isUpperHybridSolOn`.
2. **Spatial derivatives and necessity of `0 < uhQ`**: differentiation of `uhCharState` and
   `uhCharMap` in `ρ₀`, the Jacobian product identity `∂_ρ(V₁, V₂, E) * uhQ = (uhP₁, uhP₂, uhP₃)`,
   nonvanishing and strict positivity `0 < uhQ` on `J × ℝ`, strict monotonicity and bijectivity of
   `uhCharMap`, the Lagrangian electron density formula `N = (1 - ∂_ρ E₀) / uhQ`, and the Riccati
   ODE `\eqref{ch}` along every characteristic.
3. **Inverse characteristic map and sufficiency via the inverse function theorem**: definition and
   API of `uhCharInv`, `uhEulerV₁`, `uhEulerV₂`, `uhEulerE`; `C^n` regularity and exact Fréchet
   derivative of `uhCharInv` on `J ×ˢ univ` (`1 ≤ n`) via `ContDiffAt.to_localInverse`; and
   verification that `(uhEulerV₁, uhEulerV₂, uhEulerE)` solves `\eqref{3gl5non}`, `\eqref{cd2}`
   whenever `0 < uhQ` and `uhCharMap` is surjective.
4. **Bounded initial data and Eulerian energy propagation**: automatic surjectivity of `uhCharMap`
   for continuous bounded initial data, sufficiency without an explicit surjectivity hypothesis, and
   global Eulerian Grönwall and monotone energy bounds.

## Main declarations

* `eqOn_of_hasDerivWithinAt_char`, `existsUnique_charCurve_on_Icc`,
  `IsUpperHybridSolOn.eval_uhCharMap`, `IsUpperHybridSolOn.surjective_uhCharMap`,
  `eq_of_isUpperHybridSolOn`.
* `hasDerivAt_uhCharState_init`, `hasDerivAt_uhCharMap_space`,
  `IsUpperHybridSolOn.hasDerivAt_eval_uhCharMap`, `IsUpperHybridSolOn.deriv_mul_uhQ_eq`,
  `IsUpperHybridSolOn.uhQ_pos`, `IsUpperHybridSolOn.strictMono_uhCharMap`,
  `IsUpperHybridSolOn.bijective_uhCharMap`, `IsUpperHybridSolOn.deriv_space_eval_uhCharMap`,
  `IsUpperHybridSolOn.electronDensity_eval_uhCharMap`,
  `IsUpperHybridSolOn.isUpperHybridRiccatiSolOn`.
* `uhCharInv`, `uhEulerV₁`, `uhEulerV₂`, `uhEulerE`, `strictMono_uhCharMap_of_uhQ_pos`,
  `contDiffWithinAt_uhCharInv`, `hasFDerivWithinAt_uhCharInv`, `contDiffOn_uhCharInv`,
  `contDiffOn_uhEuler`, `isUpperHybridSolOn_uhEuler`.
* `surjective_uhCharMap_of_bdd`, `isUpperHybridSolOn_uhEuler_of_bdd`,
  `uhEnergy_le_of_isUpperHybridSolOn`, `uhEnergy_le_of_isUpperHybridSolOn_nonneg`.

## Source correspondence

* `Hybrid2.tex` (`arXiv:2111.07826v3`):
  * Characteristic ODEs `\eqref{charV}` along `C¹` solutions `\eqref{3gl5non}`, `\eqref{cd2}`:
    `existsUnique_charCurve_on_Icc`, `IsUpperHybridSolOn.eval_uhCharMap`,
    `IsUpperHybridSolOn.surjective_uhCharMap`, `eq_of_isUpperHybridSolOn`.
  * Spatial-derivative equations `\eqref{ch}`–`\eqref{cd222}` and density `\eqref{3gl4den}`:
    `IsUpperHybridSolOn.deriv_space_eval_uhCharMap`,
    `IsUpperHybridSolOn.electronDensity_eval_uhCharMap`,
    `IsUpperHybridSolOn.isUpperHybridRiccatiSolOn`.
  * Necessary and sufficient criterion `` (`Q ≠ 0` / `0 < uhQ`):
    `IsUpperHybridSolOn.uhQ_pos`, `isUpperHybridSolOn_uhEuler`,
    `isUpperHybridSolOn_uhEuler_of_bdd`.
  * Energy estimate along characteristics (`\eqref{charV}`):
    `uhEnergy_le_of_isUpperHybridSolOn`, `uhEnergy_le_of_isUpperHybridSolOn_nonneg`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2111_07826

open Filter Function Real Set Topology
open scoped ContDiff

/-! ### 1. Existence & Uniqueness of Characteristic Curves on `C¹` Solutions -/

section CharacteristicCurves

private lemma abs_projIcc_sub_projIcc_le {a b : ℝ} (h : a ≤ b) (x y : ℝ) :
    |(projIcc a b h x : ℝ) - (projIcc a b h y : ℝ)| ≤ |x - y| := by
  simp only [coe_projIcc]
  have hmin : |min b x - min b y| ≤ |x - y| := by
    rcases le_total b x with hbx | hxb <;> rcases le_total b y with hby | hyb
    · simp [min_eq_left hbx, min_eq_left hby]
    · rw [min_eq_left hbx, min_eq_right hyb, abs_le]
      constructor <;> linarith [le_abs_self (x - y), neg_le_abs (x - y)]
    · rw [min_eq_right hxb, min_eq_left hby, abs_le]
      constructor <;> linarith [le_abs_self (x - y), neg_le_abs (x - y)]
    · simp [min_eq_right hxb, min_eq_right hyb]
  have hmax : ∀ u v : ℝ, |max a u - max a v| ≤ |u - v| := by
    intro u v
    rcases le_total a u with hau | hua <;> rcases le_total a v with hav | hva
    · simp [max_eq_right hau, max_eq_right hav]
    · rw [max_eq_right hau, max_eq_left hva, abs_le]
      constructor <;> linarith [le_abs_self (u - v), neg_le_abs (u - v)]
    · rw [max_eq_left hua, max_eq_right hav, abs_le]
      constructor <;> linarith [le_abs_self (u - v), neg_le_abs (u - v)]
    · simp [max_eq_left hua, max_eq_left hva]
  exact (hmax _ _).trans hmin

private lemma clampedField_cont_lip {J : Set ℝ} {V₁ : ℝ → ℝ → ℝ}
    (hV₁ : ContDiffOn ℝ 1 (uncurry V₁) (J ×ˢ univ)) {a b R : ℝ}
    (hab : a < b) (hsub : Icc a b ⊆ J) (hR0 : 0 ≤ R) :
    let hR : -R ≤ R := by linarith
    let V₁_clamp : ℝ → ℝ → ℝ := fun t x ↦ V₁ t (projIcc (-R) R hR x)
    ContinuousOn (uncurry V₁_clamp) (Icc a b ×ˢ univ) ∧
      ∃ L : ℝ, 0 ≤ L ∧ ∀ t ∈ Icc a b, ∀ x y, ‖V₁_clamp t x - V₁_clamp t y‖ ≤ L * ‖x - y‖ := by
  intro hR V₁_clamp
  have hs_diff : ContDiffOn ℝ 1 (uncurry V₁) (Icc a b ×ˢ univ) :=
    hV₁.mono (prod_mono_left hsub)
  have hcont_map : Continuous fun p : ℝ × ℝ ↦ (p.1, (projIcc (-R) R hR p.2 : ℝ)) :=
    continuous_fst.prodMk ((continuous_subtype_val.comp (continuous_projIcc (h := hR))).comp
      continuous_snd)
  have hV₁_cont : ContinuousOn (uncurry V₁_clamp) (Icc a b ×ˢ univ) :=
    hs_diff.continuousOn.comp hcont_map.continuousOn fun p hp ↦ ⟨hp.1, mem_univ _⟩
  have hs_uniq : UniqueDiffOn ℝ (Icc a b ×ˢ (univ : Set ℝ)) :=
    (uniqueDiffOn_Icc hab).prod uniqueDiffOn_univ
  have hfderiv_cont : ContinuousOn (fderivWithin ℝ (uncurry V₁) (Icc a b ×ˢ univ))
      (Icc a b ×ˢ univ) :=
    hs_diff.continuousOn_fderivWithin hs_uniq le_rfl
  have hK_compact : IsCompact (Icc a b ×ˢ Icc (-R) R) := isCompact_Icc.prod isCompact_Icc
  have hK_sub : Icc a b ×ˢ Icc (-R) R ⊆ Icc a b ×ˢ (univ : Set ℝ) :=
    prod_mono_right (subset_univ _)
  obtain ⟨C, hC⟩ := hK_compact.exists_bound_of_continuousOn
    ((hfderiv_cont.mono hK_sub).norm)
  refine ⟨hV₁_cont, max C 0, le_max_right C 0, fun t ht x y ↦ ?_⟩
  have hderiv_at : ∀ z ∈ Icc (-R) R, HasDerivAt (V₁ t)
      (fderivWithin ℝ (uncurry V₁) (Icc a b ×ˢ univ) (t, z) (0, 1)) z := by
    intro z _
    have hdwa : HasFDerivWithinAt (uncurry V₁)
        (fderivWithin ℝ (uncurry V₁) (Icc a b ×ˢ univ) (t, z)) (Icc a b ×ˢ univ) (t, z) :=
      ((hs_diff.differentiableOn (by simp)) (t, z) ⟨ht, mem_univ z⟩).hasFDerivWithinAt
    have hline : HasDerivWithinAt (fun w : ℝ ↦ (t, w)) (0, 1) univ z :=
      (hasDerivWithinAt_const z univ t).prodMk (hasDerivWithinAt_id z univ)
    exact hasDerivWithinAt_univ.1 <| hdwa.comp_hasDerivWithinAt (f := fun w : ℝ ↦ (t, w)) z
      hline fun w _ ↦ ⟨ht, mem_univ w⟩
  have hbound : ∀ z ∈ Icc (-R) R, ‖deriv (V₁ t) z‖ ≤ max C 0 := by
    intro z hz
    rw [(hderiv_at z hz).deriv]
    have hnorm01 : ‖((0 : ℝ), (1 : ℝ))‖ = 1 := by simp [Prod.norm_def]
    calc ‖fderivWithin ℝ (uncurry V₁) (Icc a b ×ˢ univ) (t, z) (0, 1)‖
        ≤ ‖fderivWithin ℝ (uncurry V₁) (Icc a b ×ˢ univ) (t, z)‖ * ‖((0 : ℝ), (1 : ℝ))‖ :=
            ContinuousLinearMap.le_opNorm _ _
      _ = ‖fderivWithin ℝ (uncurry V₁) (Icc a b ×ˢ univ) (t, z)‖ := by rw [hnorm01, mul_one]
      _ ≤ C := by simpa only [Real.norm_of_nonneg (norm_nonneg _)] using hC (t, z) ⟨ht, hz⟩
      _ ≤ max C 0 := le_max_left C 0
  have hmvt := (convex_Icc (-R) R).norm_image_sub_le_of_norm_deriv_le
    (fun z hz ↦ (hderiv_at z hz).differentiableAt) hbound (projIcc (-R) R hR y).2
    (projIcc (-R) R hR x).2
  refine hmvt.trans (mul_le_mul_of_nonneg_left ?_ (le_max_right C 0))
  simpa only [Real.norm_eq_abs] using abs_projIcc_sub_projIcc_le hR x y

/-- Uniqueness of characteristic curves `γ'(s) = V₁ s (γ s)` on `[a, b] ⊆ J` (`a < b`) for any
`C¹` velocity field `V₁` on `J ×ˢ univ`. -/
theorem eqOn_of_hasDerivWithinAt_char {J : Set ℝ} {V₁ : ℝ → ℝ → ℝ}
    (hV₁ : ContDiffOn ℝ 1 (uncurry V₁) (J ×ˢ univ)) {a b t₀ : ℝ} (hab : a < b)
    (hsub : Icc a b ⊆ J) (ht₀ : t₀ ∈ Icc a b) {γ₁ γ₂ : ℝ → ℝ}
    (hinit : γ₁ t₀ = γ₂ t₀)
    (hγ₁ : ∀ s ∈ Icc a b, HasDerivWithinAt γ₁ (V₁ s (γ₁ s)) (Icc a b) s)
    (hγ₂ : ∀ s ∈ Icc a b, HasDerivWithinAt γ₂ (V₁ s (γ₂ s)) (Icc a b) s) :
    EqOn γ₁ γ₂ (Icc a b) := by
  have hcont₁ : ContinuousOn γ₁ (Icc a b) := fun s hs ↦ (hγ₁ s hs).continuousWithinAt
  have hcont₂ : ContinuousOn γ₂ (Icc a b) := fun s hs ↦ (hγ₂ s hs).continuousWithinAt
  obtain ⟨C₁, hC₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont₁
  obtain ⟨C₂, hC₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont₂
  let R₀ : ℝ := max (max C₁ C₂) 0 + 1
  have hR₀0 : 0 ≤ R₀ := by positivity
  have hR₀ : -R₀ ≤ R₀ := by linarith
  let V₁_clamp : ℝ → ℝ → ℝ := fun t x ↦ V₁ t (projIcc (-R₀) R₀ hR₀ x)
  obtain ⟨hcont_c, L, _, hlip_c⟩ := clampedField_cont_lip hV₁ hab hsub hR₀0
  have hmem₁ : ∀ s ∈ Icc a b, γ₁ s ∈ Icc (-R₀) R₀ := fun s hs ↦ by
    have habs : |γ₁ s| ≤ C₁ := by simpa only [Real.norm_eq_abs] using hC₁ s hs
    exact abs_le.mp (habs.trans (by linarith [le_max_left C₁ C₂, le_max_left (max C₁ C₂) 0]))
  have hmem₂ : ∀ s ∈ Icc a b, γ₂ s ∈ Icc (-R₀) R₀ := fun s hs ↦ by
    have habs : |γ₂ s| ≤ C₂ := by simpa only [Real.norm_eq_abs] using hC₂ s hs
    exact abs_le.mp (habs.trans (by linarith [le_max_right C₁ C₂, le_max_left (max C₁ C₂) 0]))
  have heq₁ : EqOn γ₁ (ODE.nonautFlow V₁_clamp a b t₀ (γ₁ t₀)) (Icc a b) :=
    ODE.eq_nonautFlow_of_hasDerivWithinAt ht₀ hcont_c hlip_c hcont₁ rfl fun s hs ↦ by
      have hclamp : V₁ s (projIcc (-R₀) R₀ hR₀ (γ₁ s) : ℝ) = V₁ s (γ₁ s) := by
        simp [projIcc_of_mem hR₀ (hmem₁ s hs)]
      change HasDerivWithinAt γ₁ (V₁ s (projIcc (-R₀) R₀ hR₀ (γ₁ s) : ℝ)) (Icc a b) s
      rw [hclamp]
      exact hγ₁ s hs
  have heq₂ : EqOn γ₂ (ODE.nonautFlow V₁_clamp a b t₀ (γ₁ t₀)) (Icc a b) :=
    ODE.eq_nonautFlow_of_hasDerivWithinAt ht₀ hcont_c hlip_c hcont₂ hinit.symm fun s hs ↦ by
      have hclamp : V₁ s (projIcc (-R₀) R₀ hR₀ (γ₂ s) : ℝ) = V₁ s (γ₂ s) := by
        simp [projIcc_of_mem hR₀ (hmem₂ s hs)]
      change HasDerivWithinAt γ₂ (V₁ s (projIcc (-R₀) R₀ hR₀ (γ₂ s) : ℝ)) (Icc a b) s
      rw [hclamp]
      exact hγ₂ s hs
  intro s hs
  exact (heq₁ hs).trans (heq₂ hs).symm

private lemma char_trapped_subinterval {B₀ ν : ℝ} {J : Set ℝ}
    {V₁₀ V₂₀ E₀ : ℝ → ℝ} {V₁ V₂ E : ℝ → ℝ → ℝ}
    (hsol : IsUpperHybridSolOn B₀ ν J V₁₀ V₂₀ E₀ V₁ V₂ E)
    {a b t₀ x₀ R M : ℝ} (hsub : Icc a b ⊆ J) (ht₀ : t₀ ∈ Icc a b)
    (hR : -R ≤ R) (hM : 0 ≤ M)
    (hM_eq : M ^ 2 = uhEnergy (V₁ t₀ x₀) (V₂ t₀ x₀) (E t₀ x₀) * Real.exp (2 * |ν| * (b - a)))
    (hR_eq : R = |x₀| + M * (b - a) + 1)
    {γ : ℝ → ℝ} (hγ_init : γ t₀ = x₀)
    (hγ_deriv : ∀ s ∈ Icc a b,
      HasDerivWithinAt γ (V₁ s (projIcc (-R) R hR (γ s))) (Icc a b) s)
    {u v : ℝ} (huv : u < v) (huv_sub : Icc u v ⊆ Icc a b) (ht₀_uv : t₀ ∈ Icc u v)
    (hγ_box : ∀ s ∈ Icc u v, |γ s| ≤ R) :
    ∀ s ∈ Icc u v, |γ s| < R := by
  have hsol_uv := hsol.mono (uniqueDiffOn_Icc huv) (huv_sub.trans hsub)
  have hγ_uv : ∀ s ∈ Icc u v, HasDerivWithinAt γ (V₁ s (γ s)) (Icc u v) s := fun s hs ↦ by
    have hd := (hγ_deriv s (huv_sub hs)).mono huv_sub
    have hcl : (projIcc (-R) R hR (γ s) : ℝ) = γ s := by
      simp [projIcc_of_mem hR (abs_le.mp (hγ_box s hs))]
    simpa only [hcl] using hd
  have hode := fun s hs ↦ hsol_uv.hasDerivWithinAt_along_char (uniqueDiffOn_Icc huv) hs (hγ_uv s hs)
  have hbound : ∀ s ∈ Icc u v, ‖V₁ s (γ s)‖ ≤ M := fun s hs ↦ by
    have hen := uhEnergy_le_exp (convex_Icc u v).ordConnected ht₀_uv hs
      (fun τ hτ ↦ (hode τ hτ).1) (fun τ hτ ↦ (hode τ hτ).2.1) (fun τ hτ ↦ (hode τ hτ).2.2)
    have hE₀_nn : 0 ≤ uhEnergy (V₁ t₀ (γ t₀)) (V₂ t₀ (γ t₀)) (E t₀ (γ t₀)) := uhEnergy_nonneg _ _ _
    have hs_ab := huv_sub hs
    have hdist : |s - t₀| ≤ b - a := by
      rw [abs_le]
      constructor <;> linarith [hs_ab.1, hs_ab.2, ht₀.1, ht₀.2]
    have hexp : Real.exp (2 * |ν| * |s - t₀|) ≤ Real.exp (2 * |ν| * (b - a)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hdist (by positivity))
    have hv1_sq : (V₁ s (γ s)) ^ 2 ≤ M ^ 2 := by
      have h1 : (V₁ s (γ s)) ^ 2 ≤ uhEnergy (V₁ s (γ s)) (V₂ s (γ s)) (E s (γ s)) := by
        rw [uhEnergy_def]
        linarith [sq_nonneg (V₂ s (γ s)), sq_nonneg (E s (γ s))]
      have h2 : uhEnergy (V₁ s (γ s)) (V₂ s (γ s)) (E s (γ s)) ≤ M ^ 2 := by
        calc uhEnergy (V₁ s (γ s)) (V₂ s (γ s)) (E s (γ s))
            ≤ uhEnergy (V₁ t₀ (γ t₀)) (V₂ t₀ (γ t₀)) (E t₀ (γ t₀)) *
                Real.exp (2 * |ν| * |s - t₀|) := hen
          _ ≤ uhEnergy (V₁ t₀ x₀) (V₂ t₀ x₀) (E t₀ x₀) * Real.exp (2 * |ν| * (b - a)) := by
              rw [hγ_init]
              exact mul_le_mul_of_nonneg_left hexp (by rw [← hγ_init]; exact hE₀_nn)
          _ = M ^ 2 := hM_eq.symm
      exact h1.trans h2
    have habs : |V₁ s (γ s)| ≤ M := by
      rw [← Real.sqrt_sq (abs_nonneg _), ← Real.sqrt_sq hM, sq_abs]
      exact Real.sqrt_le_sqrt hv1_sq
    simpa only [Real.norm_eq_abs] using habs
  intro s hs
  have hmvt := (convex_Icc u v).norm_image_sub_le_of_norm_hasDerivWithin_le hγ_uv hbound ht₀_uv hs
  have hs_ab := huv_sub hs
  have hdist : |s - t₀| ≤ b - a := by
    rw [abs_le]
    constructor <;> linarith [hs_ab.1, hs_ab.2, ht₀.1, ht₀.2]
  have hdiff_le : |γ s - x₀| ≤ M * (b - a) := by
    rw [← hγ_init]
    calc |γ s - γ t₀| = ‖γ s - γ t₀‖ := (Real.norm_eq_abs _).symm
      _ ≤ M * ‖s - t₀‖ := hmvt
      _ = M * |s - t₀| := by rw [Real.norm_eq_abs]
      _ ≤ M * (b - a) := mul_le_mul_of_nonneg_left hdist hM
  calc |γ s| = |x₀ + (γ s - x₀)| := by ring_nf
    _ ≤ |x₀| + |γ s - x₀| := abs_add_le _ _
    _ ≤ |x₀| + M * (b - a) := by gcongr
    _ < |x₀| + M * (b - a) + 1 := lt_add_one _
    _ = R := hR_eq.symm

/-- Existence and uniqueness of a characteristic curve `γ` solving `γ'(s) = V₁ s (γ s)` on
`[a, b] ⊆ J` (`a < b`) with `γ t₀ = x₀` for any `C¹` upper hybrid solution `(V₁, V₂, E)` on
`J ×ˢ univ`. -/
theorem existsUnique_charCurve_on_Icc {B₀ ν : ℝ} {J : Set ℝ}
    {V₁₀ V₂₀ E₀ : ℝ → ℝ} {V₁ V₂ E : ℝ → ℝ → ℝ}
    (hsol : IsUpperHybridSolOn B₀ ν J V₁₀ V₂₀ E₀ V₁ V₂ E)
    {a b t₀ : ℝ} (hab : a < b) (hsub : Icc a b ⊆ J) (ht₀ : t₀ ∈ Icc a b) (x₀ : ℝ) :
    ∃ γ : ℝ → ℝ,
      γ t₀ = x₀ ∧
      (∀ s ∈ Icc a b, HasDerivWithinAt γ (V₁ s (γ s)) (Icc a b) s) ∧
      ∀ γ' : ℝ → ℝ, γ' t₀ = x₀ →
        (∀ s ∈ Icc a b, HasDerivWithinAt γ' (V₁ s (γ' s)) (Icc a b) s) →
        EqOn γ' γ (Icc a b) := by
  have hC1 : ContDiffOn ℝ 1 (uncurry V₁) (J ×ˢ univ) :=
    (isUpperHybridSolOn_iff _ _ _ _ _ _ _ _ _).1 hsol |>.1
  let E₀_val : ℝ := uhEnergy (V₁ t₀ x₀) (V₂ t₀ x₀) (E t₀ x₀)
  let M : ℝ := Real.sqrt (E₀_val * Real.exp (2 * |ν| * (b - a)))
  let R : ℝ := |x₀| + M * (b - a) + 1
  have hE₀_nn : 0 ≤ E₀_val := uhEnergy_nonneg _ _ _
  have hM : 0 ≤ M := Real.sqrt_nonneg _
  have hM_sq : M ^ 2 = E₀_val * Real.exp (2 * |ν| * (b - a)) :=
    Real.sq_sqrt (mul_nonneg hE₀_nn (Real.exp_pos _).le)
  have hba : 0 ≤ b - a := sub_nonneg.mpr hab.le
  have hR0 : 0 ≤ R := by positivity
  have hR : -R ≤ R := by linarith
  have hx₀_lt : |x₀| < R := by
    have h1 : 0 ≤ M * (b - a) := mul_nonneg hM hba
    linarith
  let V₁_clamp : ℝ → ℝ → ℝ := fun t x ↦ V₁ t (projIcc (-R) R hR x)
  obtain ⟨hcont_c, L, _, hlip_c⟩ := clampedField_cont_lip hC1 hab hsub hR0
  let γ : ℝ → ℝ := ODE.nonautFlow V₁_clamp a b t₀ x₀
  have hγ_init : γ t₀ = x₀ := ODE.nonautFlow_init V₁_clamp ht₀ x₀
  have hγ_cont : ContinuousOn γ (Icc a b) := ODE.continuousOn_nonautFlow ht₀ hcont_c hlip_c x₀
  have hγ_deriv : ∀ s ∈ Icc a b, HasDerivWithinAt γ (V₁_clamp s (γ s)) (Icc a b) s :=
    fun s hs ↦ ODE.hasDerivWithinAt_nonautFlow ht₀ hcont_c hlip_c x₀ hs
  have hfwd : ∀ s ∈ Icc t₀ b, |γ s| < R := by
    by_contra hnot
    push Not at hnot
    let S : Set ℝ := Icc t₀ b ∩ (fun s ↦ |γ s|) ⁻¹' Ici R
    have hS_ne : S.Nonempty := hnot
    have hcont_abs : ContinuousOn (fun s ↦ |γ s|) (Icc t₀ b) :=
      (hγ_cont.mono (Icc_subset_Icc_left ht₀.1)).abs
    have hS_closed : IsClosed S :=
      hcont_abs.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    have hS_bdd : BddBelow S := ⟨t₀, fun _ hs ↦ hs.1.1⟩
    let t₁ : ℝ := sInf S
    have ht₁ : t₁ ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
    have ht₀_lt : t₀ < t₁ := by
      refine lt_of_le_of_ne ht₁.1.1 ?_
      intro heq
      have h1 : R ≤ |γ t₀| := by simpa [← heq] using ht₁.2
      rw [hγ_init] at h1
      linarith [hx₀_lt, h1]
    have hlt_Ico : ∀ s ∈ Ico t₀ t₁, |γ s| ≤ R := fun s hs ↦ by
      by_contra hge
      push Not at hge
      have hsS : s ∈ S := ⟨⟨hs.1, hs.2.le.trans ht₁.1.2⟩, hge.le⟩
      exact (not_le_of_gt hs.2) (csInf_le hS_bdd hsS)
    have ht₁_le : |γ t₁| ≤ R := by
      have ht₁_cl : t₁ ∈ closure (Ico t₀ t₁) := by
        rw [closure_Ico ht₀_lt.ne]
        exact right_mem_Icc.mpr ht₀_lt.le
      have hne : (𝓝[Ico t₀ t₁] t₁).NeBot := mem_closure_iff_nhdsWithin_neBot.mp ht₁_cl
      have htend : Tendsto (fun s ↦ |γ s|) (𝓝[Ico t₀ t₁] t₁) (𝓝 |γ t₁|) :=
        (hcont_abs t₁ ht₁.1).mono_left
          (nhdsWithin_mono t₁ (Ico_subset_Icc_self.trans (Icc_subset_Icc_right ht₁.1.2)))
      exact le_of_tendsto htend (eventually_nhdsWithin_of_forall fun s hs ↦ hlt_Ico s hs)
    have hbox : ∀ s ∈ Icc t₀ t₁, |γ s| ≤ R := fun s hs ↦ by
      rcases eq_or_lt_of_le hs.2 with rfl | hlt
      · exact ht₁_le
      · exact hlt_Ico s ⟨hs.1, hlt⟩
    have ht₁_lt := char_trapped_subinterval hsol hsub ht₀ hR hM hM_sq rfl hγ_init hγ_deriv
      ht₀_lt (Icc_subset_Icc ht₀.1 ht₁.1.2) (left_mem_Icc.mpr ht₀_lt.le) hbox
      t₁ (right_mem_Icc.mpr ht₀_lt.le)
    exact (not_le_of_gt ht₁_lt) ht₁.2
  have hbwd : ∀ s ∈ Icc a t₀, |γ s| < R := by
    by_contra hnot
    push Not at hnot
    let S : Set ℝ := Icc a t₀ ∩ (fun s ↦ |γ s|) ⁻¹' Ici R
    have hS_ne : S.Nonempty := hnot
    have hcont_abs : ContinuousOn (fun s ↦ |γ s|) (Icc a t₀) :=
      (hγ_cont.mono (Icc_subset_Icc_right ht₀.2)).abs
    have hS_closed : IsClosed S :=
      hcont_abs.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    have hS_bdd : BddAbove S := ⟨t₀, fun _ hs ↦ hs.1.2⟩
    let t₂ : ℝ := sSup S
    have ht₂ : t₂ ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
    have ht₂_lt : t₂ < t₀ := by
      refine lt_of_le_of_ne ht₂.1.2 ?_
      intro heq
      have h1 : R ≤ |γ t₀| := by simpa [heq] using ht₂.2
      rw [hγ_init] at h1
      linarith [hx₀_lt, h1]
    have hlt_Ioc : ∀ s ∈ Ioc t₂ t₀, |γ s| ≤ R := fun s hs ↦ by
      by_contra hge
      push Not at hge
      have hsS : s ∈ S := ⟨⟨ht₂.1.1.trans hs.1.le, hs.2⟩, hge.le⟩
      exact (not_le_of_gt hs.1) (le_csSup hS_bdd hsS)
    have ht₂_le : |γ t₂| ≤ R := by
      have ht₂_cl : t₂ ∈ closure (Ioc t₂ t₀) := by
        rw [closure_Ioc ht₂_lt.ne]
        exact left_mem_Icc.mpr ht₂_lt.le
      have hne : (𝓝[Ioc t₂ t₀] t₂).NeBot := mem_closure_iff_nhdsWithin_neBot.mp ht₂_cl
      have htend : Tendsto (fun s ↦ |γ s|) (𝓝[Ioc t₂ t₀] t₂) (𝓝 |γ t₂|) :=
        (hcont_abs t₂ ht₂.1).mono_left
          (nhdsWithin_mono t₂ (Ioc_subset_Icc_self.trans (Icc_subset_Icc_left ht₂.1.1)))
      exact le_of_tendsto htend (eventually_nhdsWithin_of_forall fun s hs ↦ hlt_Ioc s hs)
    have hbox : ∀ s ∈ Icc t₂ t₀, |γ s| ≤ R := fun s hs ↦ by
      rcases eq_or_lt_of_le hs.1 with rfl | hlt
      · exact ht₂_le
      · exact hlt_Ioc s ⟨hlt, hs.2⟩
    have ht₂_lt' := char_trapped_subinterval hsol hsub ht₀ hR hM hM_sq rfl hγ_init hγ_deriv
      ht₂_lt (Icc_subset_Icc ht₂.1.1 ht₀.2) (right_mem_Icc.mpr ht₂_lt.le) hbox
      t₂ (left_mem_Icc.mpr ht₂_lt.le)
    exact (not_le_of_gt ht₂_lt') ht₂.2
  have hγ_true : ∀ s ∈ Icc a b, HasDerivWithinAt γ (V₁ s (γ s)) (Icc a b) s := fun s hs ↦ by
    have hlt : |γ s| < R := by
      rcases le_total t₀ s with hts | hst
      · exact hfwd s ⟨hts, hs.2⟩
      · exact hbwd s ⟨hs.1, hst⟩
    have hclamp : V₁_clamp s (γ s) = V₁ s (γ s) := by
      simp [V₁_clamp, projIcc_of_mem hR (abs_le.mp hlt.le)]
    simpa only [hclamp] using hγ_deriv s hs
  exact ⟨γ, hγ_init, hγ_true, fun γ' hγ'0 hγ'd ↦
    eqOn_of_hasDerivWithinAt_char hC1 hab hsub ht₀ (hγ'0.trans hγ_init.symm) hγ'd hγ_true⟩

/-- Along the Lagrangian characteristic map `uhCharMap B₀ ν V₁₀ V₂₀ E₀ θ ρ₀`, any `C¹` upper
hybrid solution on an order-connected interval `J` (`0 ∈ J`) coincides with
`uhCharState B₀ ν (V₁₀ ρ₀) (V₂₀ ρ₀) (E₀ ρ₀) θ`. -/
theorem IsUpperHybridSolOn.eval_uhCharMap {B₀ ν : ℝ} {J : Set ℝ}
    {V₁₀ V₂₀ E₀ : ℝ → ℝ} {V₁ V₂ E : ℝ → ℝ → ℝ}
    (hsol : IsUpperHybridSolOn B₀ ν J V₁₀ V₂₀ E₀ V₁ V₂ E)
    (hJ : J.OrdConnected) (h0 : 0 ∈ J) {θ : ℝ} (hθ : θ ∈ J) (ρ₀ : ℝ) :
    (V₁ θ (uhCharMap B₀ ν V₁₀ V₂₀ E₀ θ ρ₀),
      V₂ θ (uhCharMap B₀ ν V₁₀ V₂₀ E₀ θ ρ₀),
      E θ (uhCharMap B₀ ν V₁₀ V₂₀ E₀ θ ρ₀)) =
      uhCharState B₀ ν (V₁₀ ρ₀) (V₂₀ ρ₀) (E₀ ρ₀) θ := by
  have hic := (isUpperHybridSolOn_iff _ _ _ _ _ _ _ _ _).1 hsol |>.2.2.2.2.2.2 ρ₀
  by_cases hθ0 : θ = 0
  · subst hθ0
    simp [hic.1, hic.2.1, hic.2.2]
  · let a : ℝ := min 0 θ
    let b : ℝ := max 0 θ
    have hab : a < b := min_lt_max.mpr (Ne.symm hθ0)
    have hsub : Icc a b ⊆ J :=
      hJ.out (min_rec (fun _ ↦ h0) (fun _ ↦ hθ)) (max_rec (fun _ ↦ h0) (fun _ ↦ hθ))
    have h0_ab : 0 ∈ Icc a b := ⟨min_le_left _ _, le_max_left _ _⟩
    have hθ_ab : θ ∈ Icc a b := ⟨min_le_right _ _, le_max_right _ _⟩
    obtain ⟨η, hη0, hηd, _⟩ := existsUnique_charCurve_on_Icc hsol hab hsub h0_ab ρ₀
    have hsol_ab := hsol.mono (uniqueDiffOn_Icc hab) hsub
    have hode := fun s hs ↦ hsol_ab.hasDerivWithinAt_along_char (uniqueDiffOn_Icc hab) hs (hηd s hs)
    have hstate : ∀ s ∈ Icc a b,
        (V₁ s (η s), V₂ s (η s), E s (η s)) = uhCharState B₀ ν (V₁₀ ρ₀) (V₂₀ ρ₀) (E₀ ρ₀) s :=
      fun s hs ↦ eq_uhCharState_of_hasDerivWithinAt (convex_Icc a b).ordConnected h0_ab
        (by rw [hη0]; exact hic.1) (by rw [hη0]; exact hic.2.1) (by rw [hη0]; exact hic.2.2)
        (fun τ hτ ↦ (hode τ hτ).1) (fun τ hτ ↦ (hode τ hτ).2.1) (fun τ hτ ↦ (hode τ hτ).2.2) hs
    have hdiff0 : ∀ s ∈ Icc a b,
        HasDerivWithinAt (fun τ ↦ η τ - uhCharMap B₀ ν V₁₀ V₂₀ E₀ τ ρ₀) 0 (Icc a b) s := by
      intro s hs
      have hv1 : V₁ s (η s) = (uhCharState B₀ ν (V₁₀ ρ₀) (V₂₀ ρ₀) (E₀ ρ₀) s).1 :=
        congrArg Prod.fst (hstate s hs)
      have h1 : HasDerivWithinAt η (V₁ s (η s)) (Icc a b) s := hηd s hs
      have h2 : HasDerivWithinAt (fun τ ↦ uhCharMap B₀ ν V₁₀ V₂₀ E₀ τ ρ₀)
          (V₁ s (η s)) (Icc a b) s := by
        rw [hv1]
        exact (hasDerivAt_uhCharMap_time B₀ ν V₁₀ V₂₀ E₀ s ρ₀).hasDerivWithinAt
      simpa only [sub_self] using h1.fun_sub h2
    have hmvt := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0) hdiff0
      (fun _ _ ↦ by simp) h0_ab hθ_ab
    rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hmvt
    have hη_eq : η θ = uhCharMap B₀ ν V₁₀ V₂₀ E₀ θ ρ₀ := by
      have hinit : η 0 - uhCharMap B₀ ν V₁₀ V₂₀ E₀ 0 ρ₀ = 0 := by simp [hη0]
      linarith [hmvt]
    simpa only [hη_eq] using hstate θ hθ_ab

/-- For any `C¹` upper hybrid solution on an order-connected interval `J` (`0 ∈ J`), the
Lagrangian characteristic map `uhCharMap B₀ ν V₁₀ V₂₀ E₀ θ` is surjective onto `ℝ` for every
`θ ∈ J`. -/
theorem IsUpperHybridSolOn.surjective_uhCharMap {B₀ ν : ℝ} {J : Set ℝ}
    {V₁₀ V₂₀ E₀ : ℝ → ℝ} {V₁ V₂ E : ℝ → ℝ → ℝ}
    (hsol : IsUpperHybridSolOn B₀ ν J V₁₀ V₂₀ E₀ V₁ V₂ E)
    (hJ : J.OrdConnected) (h0 : 0 ∈ J) {θ : ℝ} (hθ : θ ∈ J) :
    Function.Surjective (uhCharMap B₀ ν V₁₀ V₂₀ E₀ θ) := by
  intro ρ
  by_cases hθ0 : θ = 0
  · subst hθ0
    exact ⟨ρ, by simp⟩
  · let a : ℝ := min 0 θ
    let b : ℝ := max 0 θ
    have hab : a < b := min_lt_max.mpr (Ne.symm hθ0)
    have hsub : Icc a b ⊆ J :=
      hJ.out (min_rec (fun _ ↦ h0) (fun _ ↦ hθ)) (max_rec (fun _ ↦ h0) (fun _ ↦ hθ))
    have h0_ab : 0 ∈ Icc a b := ⟨min_le_left _ _, le_max_left _ _⟩
    have hθ_ab : θ ∈ Icc a b := ⟨min_le_right _ _, le_max_right _ _⟩
    obtain ⟨γ, hγθ, hγd, _⟩ := existsUnique_charCurve_on_Icc hsol hab hsub hθ_ab ρ
    let ρ₀ : ℝ := γ 0
    have hC1 : ContDiffOn ℝ 1 (uncurry V₁) (J ×ˢ univ) :=
      (isUpperHybridSolOn_iff _ _ _ _ _ _ _ _ _).1 hsol |>.1
    have hφ_deriv : ∀ s ∈ Icc a b,
        HasDerivWithinAt (fun τ ↦ uhCharMap B₀ ν V₁₀ V₂₀ E₀ τ ρ₀)
          (V₁ s (uhCharMap B₀ ν V₁₀ V₂₀ E₀ s ρ₀)) (Icc a b) s := by
      intro s hs
      have hv1 : (uhCharState B₀ ν (V₁₀ ρ₀) (V₂₀ ρ₀) (E₀ ρ₀) s).1 =
          V₁ s (uhCharMap B₀ ν V₁₀ V₂₀ E₀ s ρ₀) :=
        (congrArg Prod.fst (hsol.eval_uhCharMap hJ h0 (hsub hs) ρ₀)).symm
      rw [← hv1]
      exact (hasDerivAt_uhCharMap_time B₀ ν V₁₀ V₂₀ E₀ s ρ₀).hasDerivWithinAt
    have heq := eqOn_of_hasDerivWithinAt_char hC1 hab hsub h0_ab
      (by simp [ρ₀]) hφ_deriv hγd hθ_ab
    exact ⟨ρ₀, heq.trans hγθ⟩

/-- Uniqueness of `C¹` solutions to the upper hybrid Cauchy problem `\eqref{3gl5non}`,
`\eqref{cd2}` with the same initial data `(V₁₀, V₂₀, E₀)` on an order-connected interval `J`
containing `0`. -/
theorem eq_of_isUpperHybridSolOn {B₀ ν : ℝ} {J : Set ℝ}
    {V₁₀ V₂₀ E₀ : ℝ → ℝ} {V₁ V₂ E V₁' V₂' E' : ℝ → ℝ → ℝ}
    (hsol : IsUpperHybridSolOn B₀ ν J V₁₀ V₂₀ E₀ V₁ V₂ E)
    (hsol' : IsUpperHybridSolOn B₀ ν J V₁₀ V₂₀ E₀ V₁' V₂' E')
    (hJ : J.OrdConnected) (h0 : 0 ∈ J) {θ : ℝ} (hθ : θ ∈ J) (ρ : ℝ) :
    V₁ θ ρ = V₁' θ ρ ∧ V₂ θ ρ = V₂' θ ρ ∧ E θ ρ = E' θ ρ := by
  obtain ⟨ρ₀, hρ₀⟩ := hsol.surjective_uhCharMap hJ h0 hθ ρ
  have h1 := hsol.eval_uhCharMap hJ h0 hθ ρ₀
  have h2 := hsol'.eval_uhCharMap hJ h0 hθ ρ₀
  rw [hρ₀] at h1 h2
  have heq := h1.trans h2.symm
  exact ⟨congrArg Prod.fst heq, congrArg (fun p ↦ p.2.1) heq, congrArg (fun p ↦ p.2.2) heq⟩

end CharacteristicCurves

/-! ### 2. Spatial Derivatives of the Characteristic Flow & Necessity of `0 < uhQ` -/

section SpatialDerivatives

private lemma uhCharState_linear (B₀ ν v₁₀ v₂₀ e₀ θ : ℝ) :
    let c₁ := uhCharState B₀ ν 1 0 0 θ
    let c₂ := uhCharState B₀ ν 0 1 0 θ
    let c₃ := uhCharState B₀ ν 0 0 1 θ
    uhCharState B₀ ν v₁₀ v₂₀ e₀ θ =
      (v₁₀ * c₁.1 + v₂₀ * c₂.1 + e₀ * c₃.1,
        v₁₀ * c₁.2.1 + v₂₀ * c₂.2.1 + e₀ * c₃.2.1,
        v₁₀ * c₁.2.2 + v₂₀ * c₂.2.2 + e₀ * c₃.2.2) := by
  have heq : uhCharState B₀ ν v₁₀ v₂₀ e₀ θ =
      uhCharState B₀ ν (v₁₀ * 1 + (v₂₀ * 0 + e₀ * 0)) (v₁₀ * 0 + (v₂₀ * 1 + e₀ * 0))
        (v₁₀ * 0 + (v₂₀ * 0 + e₀ * 1)) θ := by
    ring_nf
  rw [heq, uhCharState_add_init, uhCharState_add_init,
    uhCharState_smul, uhCharState_smul, uhCharState_smul]
  dsimp only
  ext <;> ring

/-- Spatial derivative of `uhCharState B₀ ν (V₁₀ r) (V₂₀ r) (E₀ r) θ` with respect to initial
parameter `r` at `ρ₀`, obtained via linearity in initial data. -/
theorem hasDerivAt_uhCharState_init (B₀ ν : ℝ) {V₁₀ V₂₀ E₀ : ℝ → ℝ}
    {q₁₀ q₂₀ s₀ ρ₀ : ℝ}
    (hV₁₀ : HasDerivAt V₁₀ q₁₀ ρ₀) (hV₂₀ : HasDerivAt V₂₀ q₂₀ ρ₀)
    (hE₀ : HasDerivAt E₀ s₀ ρ₀) (θ : ℝ) :
    let d := uhCharState B₀ ν q₁₀ q₂₀ s₀ θ
    HasDerivAt (fun r ↦ (uhCharState B₀ ν (V₁₀ r) (V₂₀ r) (E₀ r) θ).1) d.1 ρ₀ ∧
      HasDerivAt (fun r ↦ (uhCharState B₀ ν (V₁₀ r) (V₂₀ r) (E₀ r) θ).2.1) d.2.1 ρ₀ ∧
      HasDerivAt (fun r ↦ (uhCharState B₀ ν (V₁₀ r) (V₂₀ r) (E₀ r) θ).2.2) d.2.2 ρ₀ := by
  let c₁ := uhCharState B₀ ν 1 0 0 θ
  let c₂ := uhCharState B₀ ν 0 1 0 θ
  let c₃ := uhCharState B₀ ν 0 0 1 θ
  have hlin_d := uhCharState_linear B₀ ν q₁₀ q₂₀ s₀ θ
  have hd₁ : HasDerivAt (fun r ↦ V₁₀ r * c₁.1 + V₂₀ r * c₂.1 + E₀ r * c₃.1)
      (uhCharState B₀ ν q₁₀ q₂₀ s₀ θ).1 ρ₀ := by
    rw [congrArg Prod.fst hlin_d]
    exact ((hV₁₀.mul_const c₁.1).fun_add (hV₂₀.mul_const c₂.1)).fun_add (hE₀.mul_const c₃.1)
  have hd₂ : HasDerivAt (fun r ↦ V₁₀ r * c₁.2.1 + V₂₀ r * c₂.2.1 + E₀ r * c₃.2.1)
      (uhCharState B₀ ν q₁₀ q₂₀ s₀ θ).2.1 ρ₀ := by
    rw [congrArg (fun p ↦ p.2.1) hlin_d]
    exact ((hV₁₀.mul_const c₁.2.1).fun_add (hV₂₀.mul_const c₂.2.1)).fun_add
      (hE₀.mul_const c₃.2.1)
  have hd₃ : HasDerivAt (fun r ↦ V₁₀ r * c₁.2.2 + V₂₀ r * c₂.2.2 + E₀ r * c₃.2.2)
      (uhCharState B₀ ν q₁₀ q₂₀ s₀ θ).2.2 ρ₀ := by
    rw [congrArg (fun p ↦ p.2.2) hlin_d]
    exact ((hV₁₀.mul_const c₁.2.2).fun_add (hV₂₀.mul_const c₂.2.2)).fun_add
      (hE₀.mul_const c₃.2.2)
  refine ⟨hd₁.congr_of_eventuallyEq (Eventually.of_forall fun r ↦ ?_),
    hd₂.congr_of_eventuallyEq (Eventually.of_forall fun r ↦ ?_),
    hd₃.congr_of_eventuallyEq (Eventually.of_forall fun r ↦ ?_)⟩
  · exact congrArg Prod.fst (uhCharState_linear B₀ ν (V₁₀ r) (V₂₀ r) (E₀ r) θ)
  · exact congrArg (fun p ↦ p.2.1) (uhCharState_linear B₀ ν (V₁₀ r) (V₂₀ r) (E₀ r) θ)
  · exact congrArg (fun p ↦ p.2.2) (uhCharState_linear B₀ ν (V₁₀ r) (V₂₀ r) (E₀ r) θ)

/-- Spatial derivative of the Lagrangian characteristic map `uhCharMap B₀ ν V₁₀ V₂₀ E₀ θ` with
respect to `ρ₀` equals `uhQ B₀ ν q₁₀ q₂₀ s₀ θ`. -/
theorem hasDerivAt_uhCharMap_space (B₀ ν : ℝ) {V₁₀ V₂₀ E₀ : ℝ → ℝ}
    {q₁₀ q₂₀ s₀ ρ₀ : ℝ}
    (hV₁₀ : HasDerivAt V₁₀ q₁₀ ρ₀) (hV₂₀ : HasDerivAt V₂₀ q₂₀ ρ₀)
    (hE₀ : HasDerivAt E₀ s₀ ρ₀) (θ : ℝ) :
    HasDerivAt (uhCharMap B₀ ν V₁₀ V₂₀ E₀ θ) (uhQ B₀ ν q₁₀ q₂₀ s₀ θ) ρ₀ := by
  have he₃ := (hasDerivAt_uhCharState_init B₀ ν hV₁₀ hV₂₀ hE₀ θ).2.2
  have h := ((hasDerivAt_id ρ₀).fun_add he₃).fun_sub hE₀
  rw [uhQ_eq_one_add_charState_sub]
  refine h.congr_of_eventuallyEq (Eventually.of_forall fun r ↦ ?_)
  simpa using uhCharMap_def B₀ ν V₁₀ V₂₀ E₀ θ r

/-- Derivatives with respect to `ρ₀` of `(V₁ θ, V₂ θ, E θ)` evaluated along the characteristic
map `uhCharMap B₀ ν V₁₀ V₂₀ E₀ θ` equal `(uhP₁, uhP₂, uhP₃)`. -/
theorem IsUpperHybridSolOn.hasDerivAt_eval_uhCharMap {B₀ ν : ℝ} {J : Set ℝ}
    {V₁₀ V₂₀ E₀ : ℝ → ℝ} {V₁ V₂ E : ℝ → ℝ → ℝ}
    (hsol : IsUpperHybridSolOn B₀ ν J V₁₀ V₂₀ E₀ V₁ V₂ E)
    (hJ : J.OrdConnected) (h0 : 0 ∈ J) {θ : ℝ} (hθ : θ ∈ J) (ρ₀ : ℝ) :
    let q₁₀ := deriv V₁₀ ρ₀
    let q₂₀ := deriv V₂₀ ρ₀
    let s₀ := deriv E₀ ρ₀
    HasDerivAt (fun r ↦ V₁ θ (uhCharMap B₀ ν V₁₀ V₂₀ E₀ θ r))
        (uhP₁ B₀ ν q₁₀ q₂₀ s₀ θ) ρ₀ ∧
      HasDerivAt (fun r ↦ V₂ θ (uhCharMap B₀ ν V₁₀ V₂₀ E₀ θ r))
        (uhP₂ B₀ ν q₁₀ q₂₀ s₀ θ) ρ₀ ∧
      HasDerivAt (fun r ↦ E θ (uhCharMap B₀ ν V₁₀ V₂₀ E₀ θ r))
        (uhP₃ B₀ ν q₁₀ q₂₀ s₀ θ) ρ₀ := by
  obtain ⟨hV₁₀, hV₂₀, hE₀⟩ := hsol.contDiff_init h0
  have hd₁ : HasDerivAt V₁₀ (deriv V₁₀ ρ₀) ρ₀ := (hV₁₀.differentiable (by simp) ρ₀).hasDerivAt
  have hd₂ : HasDerivAt V₂₀ (deriv V₂₀ ρ₀) ρ₀ := (hV₂₀.differentiable (by simp) ρ₀).hasDerivAt
  have hd₃ : HasDerivAt E₀ (deriv E₀ ρ₀) ρ₀ := (hE₀.differentiable (by simp) ρ₀).hasDerivAt
  obtain ⟨hs₁, hs₂, hs₃⟩ := hasDerivAt_uhCharState_init B₀ ν hd₁ hd₂ hd₃ θ
  have hp := uhP_eq_uhCharState B₀ ν (deriv V₁₀ ρ₀) (deriv V₂₀ ρ₀) (deriv E₀ ρ₀) θ
  rw [← congrArg Prod.fst hp] at hs₁
  rw [← congrArg (fun p ↦ p.2.1) hp] at hs₂
  rw [← congrArg (fun p ↦ p.2.2) hp] at hs₃
  refine ⟨hs₁.congr_of_eventuallyEq (Eventually.of_forall fun r ↦ ?_),
    hs₂.congr_of_eventuallyEq (Eventually.of_forall fun r ↦ ?_),
    hs₃.congr_of_eventuallyEq (Eventually.of_forall fun r ↦ ?_)⟩
  · exact congrArg Prod.fst (hsol.eval_uhCharMap hJ h0 hθ r)
  · exact congrArg (fun p ↦ p.2.1) (hsol.eval_uhCharMap hJ h0 hθ r)
  · exact congrArg (fun p ↦ p.2.2) (hsol.eval_uhCharMap hJ h0 hθ r)

/-- Characteristic Jacobian product identities `∂_ρ V₁ * uhQ = uhP₁`, `∂_ρ V₂ * uhQ = uhP₂`,
`∂_ρ E * uhQ = uhP₃` along every characteristic of a `C¹` upper hybrid solution. -/
theorem IsUpperHybridSolOn.deriv_mul_uhQ_eq {B₀ ν : ℝ} {J : Set ℝ}
    {V₁₀ V₂₀ E₀ : ℝ → ℝ} {V₁ V₂ E : ℝ → ℝ → ℝ}
    (hsol : IsUpperHybridSolOn B₀ ν J V₁₀ V₂₀ E₀ V₁ V₂ E)
    (hJ : J.OrdConnected) (h0 : 0 ∈ J) {θ : ℝ} (hθ : θ ∈ J) (ρ₀ : ℝ) :
    let ρL := uhCharMap B₀ ν V₁₀ V₂₀ E₀ θ ρ₀
    let q₁₀ := deriv V₁₀ ρ₀
    let q₂₀ := deriv V₂₀ ρ₀
    let s₀ := deriv E₀ ρ₀
    let Q := uhQ B₀ ν q₁₀ q₂₀ s₀ θ
    deriv (V₁ θ) ρL * Q = uhP₁ B₀ ν q₁₀ q₂₀ s₀ θ ∧
      deriv (V₂ θ) ρL * Q = uhP₂ B₀ ν q₁₀ q₂₀ s₀ θ ∧
      deriv (E θ) ρL * Q = uhP₃ B₀ ν q₁₀ q₂₀ s₀ θ := by
  obtain ⟨hV₁₀, hV₂₀, hE₀⟩ := hsol.contDiff_init h0
  have hd₁ : HasDerivAt V₁₀ (deriv V₁₀ ρ₀) ρ₀ := (hV₁₀.differentiable (by simp) ρ₀).hasDerivAt
  have hd₂ : HasDerivAt V₂₀ (deriv V₂₀ ρ₀) ρ₀ := (hV₂₀.differentiable (by simp) ρ₀).hasDerivAt
  have hd₃ : HasDerivAt E₀ (deriv E₀ ρ₀) ρ₀ := (hE₀.differentiable (by simp) ρ₀).hasDerivAt
  have hQ := hasDerivAt_uhCharMap_space B₀ ν hd₁ hd₂ hd₃ θ
  obtain ⟨hs₁, hs₂, hs₃⟩ := hsol.hasDerivAt_space hθ (uhCharMap B₀ ν V₁₀ V₂₀ E₀ θ ρ₀)
  obtain ⟨he₁, he₂, he₃⟩ := hsol.hasDerivAt_eval_uhCharMap hJ h0 hθ ρ₀
  exact ⟨(hs₁.comp ρ₀ hQ).unique he₁, (hs₂.comp ρ₀ hQ).unique he₂, (hs₃.comp ρ₀ hQ).unique he₃⟩

/-- **Necessity of `0 < uhQ`**: for any `C¹` upper hybrid solution on an order-connected interval
`J` containing `0`, the Jacobian factor `uhQ` stays strictly positive on `J × ℝ`. -/
theorem IsUpperHybridSolOn.uhQ_pos {B₀ ν : ℝ} {J : Set ℝ}
    {V₁₀ V₂₀ E₀ : ℝ → ℝ} {V₁ V₂ E : ℝ → ℝ → ℝ}
    (hsol : IsUpperHybridSolOn B₀ ν J V₁₀ V₂₀ E₀ V₁ V₂ E)
    (hJ : J.OrdConnected) (h0 : 0 ∈ J) {θ : ℝ} (hθ : θ ∈ J) (ρ₀ : ℝ) :
    0 < uhQ B₀ ν (deriv V₁₀ ρ₀) (deriv V₂₀ ρ₀) (deriv E₀ ρ₀) θ := by
  have hne : ∀ τ ∈ J, uhQ B₀ ν (deriv V₁₀ ρ₀) (deriv V₂₀ ρ₀) (deriv E₀ ρ₀) τ ≠ 0 := by
    intro τ hτ hQ0
    obtain ⟨h1, h2, h3⟩ := hsol.deriv_mul_uhQ_eq hJ h0 hτ ρ₀
    rw [hQ0, mul_zero] at h1 h2 h3
    have hY0 : uhY B₀ ν (deriv V₁₀ ρ₀) (deriv V₂₀ ρ₀) (deriv E₀ ρ₀) τ = 0 := by
      ext i j
      fin_cases j
      rcases i with i | i <;> fin_cases i
      · simpa [← uhQ_def] using hQ0
      · simpa [← uhP₁_def] using h1.symm
      · simpa [← uhP₂_def] using h2.symm
      · simpa [← uhP₃_def] using h3.symm
    exact uhY_ne_zero B₀ ν (deriv V₁₀ ρ₀) (deriv V₂₀ ρ₀) (deriv E₀ ρ₀) τ hY0
  by_contra hle
  push Not at hle
  have hlt : uhQ B₀ ν (deriv V₁₀ ρ₀) (deriv V₂₀ ρ₀) (deriv E₀ ρ₀) θ < 0 :=
    lt_of_le_of_ne hle (hne θ hθ)
  let f : ℝ → ℝ := fun τ ↦ uhQ B₀ ν (deriv V₁₀ ρ₀) (deriv V₂₀ ρ₀) (deriv E₀ ρ₀) τ
  have hf_cont : Continuous f := by
    have hmap : Continuous fun τ : ℝ ↦ ((deriv V₁₀ ρ₀, deriv V₂₀ ρ₀, deriv E₀ ρ₀), τ) :=
      continuous_const.prodMk continuous_id
    exact (contDiff_uhQ B₀ ν).continuous.comp hmap
  have h0_mem : (0 : ℝ) ∈ uIcc (f 0) (f θ) := by
    have hf0 : f 0 = 1 := uhQ_zero B₀ ν (deriv V₁₀ ρ₀) (deriv V₂₀ ρ₀) (deriv E₀ ρ₀)
    rw [uIcc_of_ge (by linarith [hlt, hf0])]
    exact ⟨hlt.le, by linarith [hf0]⟩
  obtain ⟨τ, hτ_uIcc, hτ0⟩ := intermediate_value_uIcc hf_cont.continuousOn h0_mem
  have hsub : uIcc 0 θ ⊆ J := by
    rw [uIcc]
    exact hJ.out (min_rec (fun _ ↦ h0) (fun _ ↦ hθ)) (max_rec (fun _ ↦ h0) (fun _ ↦ hθ))
  exact hne τ (hsub hτ_uIcc) hτ0

/-- Strict monotonicity of the Lagrangian characteristic map `uhCharMap ... θ` on `ℝ` for every
`θ ∈ J` of a `C¹` upper hybrid solution. -/
theorem IsUpperHybridSolOn.strictMono_uhCharMap {B₀ ν : ℝ} {J : Set ℝ}
    {V₁₀ V₂₀ E₀ : ℝ → ℝ} {V₁ V₂ E : ℝ → ℝ → ℝ}
    (hsol : IsUpperHybridSolOn B₀ ν J V₁₀ V₂₀ E₀ V₁ V₂ E)
    (hJ : J.OrdConnected) (h0 : 0 ∈ J) {θ : ℝ} (hθ : θ ∈ J) :
    StrictMono (uhCharMap B₀ ν V₁₀ V₂₀ E₀ θ) := by
  obtain ⟨hV₁₀, hV₂₀, hE₀⟩ := hsol.contDiff_init h0
  refine strictMono_of_deriv_pos fun ρ₀ ↦ ?_
  have hd₁ : HasDerivAt V₁₀ (deriv V₁₀ ρ₀) ρ₀ := (hV₁₀.differentiable (by simp) ρ₀).hasDerivAt
  have hd₂ : HasDerivAt V₂₀ (deriv V₂₀ ρ₀) ρ₀ := (hV₂₀.differentiable (by simp) ρ₀).hasDerivAt
  have hd₃ : HasDerivAt E₀ (deriv E₀ ρ₀) ρ₀ := (hE₀.differentiable (by simp) ρ₀).hasDerivAt
  rw [(hasDerivAt_uhCharMap_space B₀ ν hd₁ hd₂ hd₃ θ).deriv]
  exact hsol.uhQ_pos hJ h0 hθ ρ₀

/-- Bijectivity of the Lagrangian characteristic map `uhCharMap ... θ` on `ℝ` for every `θ ∈ J`
of a `C¹` upper hybrid solution. -/
theorem IsUpperHybridSolOn.bijective_uhCharMap {B₀ ν : ℝ} {J : Set ℝ}
    {V₁₀ V₂₀ E₀ : ℝ → ℝ} {V₁ V₂ E : ℝ → ℝ → ℝ}
    (hsol : IsUpperHybridSolOn B₀ ν J V₁₀ V₂₀ E₀ V₁ V₂ E)
    (hJ : J.OrdConnected) (h0 : 0 ∈ J) {θ : ℝ} (hθ : θ ∈ J) :
    Function.Bijective (uhCharMap B₀ ν V₁₀ V₂₀ E₀ θ) :=
  ⟨(hsol.strictMono_uhCharMap hJ h0 hθ).injective, hsol.surjective_uhCharMap hJ h0 hθ⟩

/-- Explicit spatial derivatives `(∂_ρ V₁, ∂_ρ V₂, ∂_ρ E) = (uhP₁ / uhQ, uhP₂ / uhQ,
uhP₃ / uhQ)` along any characteristic of a `C¹` upper hybrid solution. -/
theorem IsUpperHybridSolOn.deriv_space_eval_uhCharMap {B₀ ν : ℝ} {J : Set ℝ}
    {V₁₀ V₂₀ E₀ : ℝ → ℝ} {V₁ V₂ E : ℝ → ℝ → ℝ}
    (hsol : IsUpperHybridSolOn B₀ ν J V₁₀ V₂₀ E₀ V₁ V₂ E)
    (hJ : J.OrdConnected) (h0 : 0 ∈ J) {θ : ℝ} (hθ : θ ∈ J) (ρ₀ : ℝ) :
    let ρL := uhCharMap B₀ ν V₁₀ V₂₀ E₀ θ ρ₀
    let q₁₀ := deriv V₁₀ ρ₀
    let q₂₀ := deriv V₂₀ ρ₀
    let s₀ := deriv E₀ ρ₀
    let Q := uhQ B₀ ν q₁₀ q₂₀ s₀ θ
    deriv (V₁ θ) ρL = uhP₁ B₀ ν q₁₀ q₂₀ s₀ θ / Q ∧
      deriv (V₂ θ) ρL = uhP₂ B₀ ν q₁₀ q₂₀ s₀ θ / Q ∧
      deriv (E θ) ρL = uhP₃ B₀ ν q₁₀ q₂₀ s₀ θ / Q := by
  have hQne : uhQ B₀ ν (deriv V₁₀ ρ₀) (deriv V₂₀ ρ₀) (deriv E₀ ρ₀) θ ≠ 0 :=
    (hsol.uhQ_pos hJ h0 hθ ρ₀).ne'
  obtain ⟨h1, h2, h3⟩ := hsol.deriv_mul_uhQ_eq hJ h0 hθ ρ₀
  exact ⟨eq_div_of_mul_eq hQne h1, eq_div_of_mul_eq hQne h2, eq_div_of_mul_eq hQne h3⟩

/-- Exact Lagrangian evolution law for the electron density:
`N(θ, ρL(θ, ρ₀)) = (1 - E₀'(ρ₀)) / uhQ(θ, ρ₀)`. -/
theorem IsUpperHybridSolOn.electronDensity_eval_uhCharMap {B₀ ν : ℝ} {J : Set ℝ}
    {V₁₀ V₂₀ E₀ : ℝ → ℝ} {V₁ V₂ E : ℝ → ℝ → ℝ}
    (hsol : IsUpperHybridSolOn B₀ ν J V₁₀ V₂₀ E₀ V₁ V₂ E)
    (hJ : J.OrdConnected) (h0 : 0 ∈ J) {θ : ℝ} (hθ : θ ∈ J) (ρ₀ : ℝ) :
    electronDensity E θ (uhCharMap B₀ ν V₁₀ V₂₀ E₀ θ ρ₀) =
      (1 - deriv E₀ ρ₀) / uhQ B₀ ν (deriv V₁₀ ρ₀) (deriv V₂₀ ρ₀) (deriv E₀ ρ₀) θ := by
  have hQne : uhQ B₀ ν (deriv V₁₀ ρ₀) (deriv V₂₀ ρ₀) (deriv E₀ ρ₀) θ ≠ 0 :=
    (hsol.uhQ_pos hJ h0 hθ ρ₀).ne'
  have hE := (hsol.deriv_space_eval_uhCharMap hJ h0 hθ ρ₀).2.2
  have hQ := uhQ_eq_one_add_uhP₃_sub B₀ ν (deriv V₁₀ ρ₀) (deriv V₂₀ ρ₀) (deriv E₀ ρ₀) θ
  have h1 : uhQ B₀ ν (deriv V₁₀ ρ₀) (deriv V₂₀ ρ₀) (deriv E₀ ρ₀) θ -
      uhP₃ B₀ ν (deriv V₁₀ ρ₀) (deriv V₂₀ ρ₀) (deriv E₀ ρ₀) θ = 1 - deriv E₀ ρ₀ := by linarith
  rw [electronDensity_apply, hE, ← h1]
  field_simp [hQne]

/-- Along every characteristic starting at `ρ₀`, the spatial derivatives `(∂_ρ V₁, ∂_ρ V₂, ∂_ρ E)`
of any `C¹` upper hybrid solution solve the Riccati ODE system `\eqref{ch}` on `J`. -/
theorem IsUpperHybridSolOn.isUpperHybridRiccatiSolOn {B₀ ν : ℝ} {J : Set ℝ}
    {V₁₀ V₂₀ E₀ : ℝ → ℝ} {V₁ V₂ E : ℝ → ℝ → ℝ}
    (hsol : IsUpperHybridSolOn B₀ ν J V₁₀ V₂₀ E₀ V₁ V₂ E)
    (hJ : J.OrdConnected) (h0 : 0 ∈ J) (ρ₀ : ℝ) :
    IsUpperHybridRiccatiSolOn B₀ ν
      (fun θ ↦ deriv (V₁ θ) (uhCharMap B₀ ν V₁₀ V₂₀ E₀ θ ρ₀))
      (fun θ ↦ deriv (V₂ θ) (uhCharMap B₀ ν V₁₀ V₂₀ E₀ θ ρ₀))
      (fun θ ↦ deriv (E θ) (uhCharMap B₀ ν V₁₀ V₂₀ E₀ θ ρ₀)) J := by
  have hrad := upperHybrid_radon_forward B₀ ν (deriv V₁₀ ρ₀) (deriv V₂₀ ρ₀) (deriv E₀ ρ₀)
    (fun θ hθ ↦ (hsol.uhQ_pos hJ h0 hθ ρ₀).ne')
  rw [isUpperHybridRiccatiSolOn_iff] at hrad ⊢
  have heq : ∀ θ ∈ J,
      deriv (V₁ θ) (uhCharMap B₀ ν V₁₀ V₂₀ E₀ θ ρ₀) =
        uhP₁ B₀ ν (deriv V₁₀ ρ₀) (deriv V₂₀ ρ₀) (deriv E₀ ρ₀) θ /
          uhQ B₀ ν (deriv V₁₀ ρ₀) (deriv V₂₀ ρ₀) (deriv E₀ ρ₀) θ ∧
      deriv (V₂ θ) (uhCharMap B₀ ν V₁₀ V₂₀ E₀ θ ρ₀) =
        uhP₂ B₀ ν (deriv V₁₀ ρ₀) (deriv V₂₀ ρ₀) (deriv E₀ ρ₀) θ /
          uhQ B₀ ν (deriv V₁₀ ρ₀) (deriv V₂₀ ρ₀) (deriv E₀ ρ₀) θ ∧
      deriv (E θ) (uhCharMap B₀ ν V₁₀ V₂₀ E₀ θ ρ₀) =
        uhP₃ B₀ ν (deriv V₁₀ ρ₀) (deriv V₂₀ ρ₀) (deriv E₀ ρ₀) θ /
          uhQ B₀ ν (deriv V₁₀ ρ₀) (deriv V₂₀ ρ₀) (deriv E₀ ρ₀) θ :=
    fun θ hθ ↦ hsol.deriv_space_eval_uhCharMap hJ h0 hθ ρ₀
  refine ⟨fun θ hθ ↦ ?_, fun θ hθ ↦ ?_, fun θ hθ ↦ ?_⟩
  · obtain ⟨e1, e2, e3⟩ := heq θ hθ
    rw [e1, e2, e3]
    exact (hrad.1 θ hθ).congr (fun τ hτ ↦ (heq τ hτ).1) e1
  · obtain ⟨e1, e2, e3⟩ := heq θ hθ
    rw [e1, e2]
    exact (hrad.2.1 θ hθ).congr (fun τ hτ ↦ (heq τ hτ).2.1) e2
  · obtain ⟨e1, _, e3⟩ := heq θ hθ
    rw [e1, e3]
    exact (hrad.2.2 θ hθ).congr (fun τ hτ ↦ (heq τ hτ).2.2) e3

end SpatialDerivatives

/-! ### 3. Inverse Characteristic Map and Sufficiency via Inverse Function Theorem -/

section InverseCharacteristic

/-- Inverse Lagrangian characteristic map `ρ₀(θ, ρ)` defined as the right/left inverse of
`uhCharMap B₀ ν V₁₀ V₂₀ E₀ θ`. -/
noncomputable def uhCharInv (B₀ ν : ℝ) (V₁₀ V₂₀ E₀ : ℝ → ℝ) (θ ρ : ℝ) : ℝ :=
  Function.invFun (uhCharMap B₀ ν V₁₀ V₂₀ E₀ θ) ρ

/-- Definitional expansion of `uhCharInv`. -/
theorem uhCharInv_def (B₀ ν : ℝ) (V₁₀ V₂₀ E₀ : ℝ → ℝ) (θ ρ : ℝ) :
    uhCharInv B₀ ν V₁₀ V₂₀ E₀ θ ρ = Function.invFun (uhCharMap B₀ ν V₁₀ V₂₀ E₀ θ) ρ := by rfl

/-- Initial value of `uhCharInv` at `θ = 0`. -/
@[simp, grind =]
theorem uhCharInv_zero (B₀ ν : ℝ) (V₁₀ V₂₀ E₀ : ℝ → ℝ) (ρ : ℝ) :
    uhCharInv B₀ ν V₁₀ V₂₀ E₀ 0 ρ = ρ := by
  rw [uhCharInv_def]
  have hid : uhCharMap B₀ ν V₁₀ V₂₀ E₀ 0 = id := funext (uhCharMap_zero B₀ ν V₁₀ V₂₀ E₀)
  rw [hid]
  exact Function.leftInverse_invFun Function.injective_id ρ

/-- Right-inverse property `uhCharMap θ (uhCharInv θ ρ) = ρ` when `uhCharMap θ` is surjective. -/
theorem uhCharMap_uhCharInv {B₀ ν : ℝ} {V₁₀ V₂₀ E₀ : ℝ → ℝ} {θ : ℝ}
    (hsurj : Function.Surjective (uhCharMap B₀ ν V₁₀ V₂₀ E₀ θ)) (ρ : ℝ) :
    uhCharMap B₀ ν V₁₀ V₂₀ E₀ θ (uhCharInv B₀ ν V₁₀ V₂₀ E₀ θ ρ) = ρ :=
  Function.invFun_eq (hsurj ρ)

/-- Left-inverse property `uhCharInv θ (uhCharMap θ ρ₀) = ρ₀` when `uhCharMap θ` is injective. -/
theorem uhCharInv_uhCharMap {B₀ ν : ℝ} {V₁₀ V₂₀ E₀ : ℝ → ℝ} {θ : ℝ}
    (hinj : Function.Injective (uhCharMap B₀ ν V₁₀ V₂₀ E₀ θ)) (ρ₀ : ℝ) :
    uhCharInv B₀ ν V₁₀ V₂₀ E₀ θ (uhCharMap B₀ ν V₁₀ V₂₀ E₀ θ ρ₀) = ρ₀ :=
  Function.leftInverse_invFun hinj ρ₀

/-- Eulerian velocity component `V₁(θ, ρ)` reconstructed by transporting initial data along
characteristics back to `ρ₀ = uhCharInv B₀ ν V₁₀ V₂₀ E₀ θ ρ`. -/
noncomputable def uhEulerV₁ (B₀ ν : ℝ) (V₁₀ V₂₀ E₀ : ℝ → ℝ) (θ ρ : ℝ) : ℝ :=
  let ρ₀ := uhCharInv B₀ ν V₁₀ V₂₀ E₀ θ ρ
  (uhCharState B₀ ν (V₁₀ ρ₀) (V₂₀ ρ₀) (E₀ ρ₀) θ).1

/-- Definitional expansion of `uhEulerV₁`. -/
theorem uhEulerV₁_def (B₀ ν : ℝ) (V₁₀ V₂₀ E₀ : ℝ → ℝ) (θ ρ : ℝ) :
    uhEulerV₁ B₀ ν V₁₀ V₂₀ E₀ θ ρ =
      let ρ₀ := uhCharInv B₀ ν V₁₀ V₂₀ E₀ θ ρ
      (uhCharState B₀ ν (V₁₀ ρ₀) (V₂₀ ρ₀) (E₀ ρ₀) θ).1 := by rfl

/-- Initial value of `uhEulerV₁` at `θ = 0`. -/
@[simp, grind =]
theorem uhEulerV₁_zero (B₀ ν : ℝ) (V₁₀ V₂₀ E₀ : ℝ → ℝ) (ρ : ℝ) :
    uhEulerV₁ B₀ ν V₁₀ V₂₀ E₀ 0 ρ = V₁₀ ρ := by
  simp [uhEulerV₁_def]

/-- Evaluation of `uhEulerV₁` along a characteristic when `uhCharMap θ` is injective.
-/
theorem uhEulerV₁_eval_uhCharMap {B₀ ν : ℝ} {V₁₀ V₂₀ E₀ : ℝ → ℝ} {θ : ℝ}
    (hinj : Function.Injective (uhCharMap B₀ ν V₁₀ V₂₀ E₀ θ)) (ρ₀ : ℝ) :
    uhEulerV₁ B₀ ν V₁₀ V₂₀ E₀ θ (uhCharMap B₀ ν V₁₀ V₂₀ E₀ θ ρ₀) =
      (uhCharState B₀ ν (V₁₀ ρ₀) (V₂₀ ρ₀) (E₀ ρ₀) θ).1 := by
  simp [uhEulerV₁_def, uhCharInv_uhCharMap hinj ρ₀]

/-- Eulerian transverse velocity component `V₂(θ, ρ)` reconstructed along characteristics. -/
noncomputable def uhEulerV₂ (B₀ ν : ℝ) (V₁₀ V₂₀ E₀ : ℝ → ℝ) (θ ρ : ℝ) : ℝ :=
  let ρ₀ := uhCharInv B₀ ν V₁₀ V₂₀ E₀ θ ρ
  (uhCharState B₀ ν (V₁₀ ρ₀) (V₂₀ ρ₀) (E₀ ρ₀) θ).2.1

/-- Definitional expansion of `uhEulerV₂`. -/
theorem uhEulerV₂_def (B₀ ν : ℝ) (V₁₀ V₂₀ E₀ : ℝ → ℝ) (θ ρ : ℝ) :
    uhEulerV₂ B₀ ν V₁₀ V₂₀ E₀ θ ρ =
      let ρ₀ := uhCharInv B₀ ν V₁₀ V₂₀ E₀ θ ρ
      (uhCharState B₀ ν (V₁₀ ρ₀) (V₂₀ ρ₀) (E₀ ρ₀) θ).2.1 := by rfl

/-- Initial value of `uhEulerV₂` at `θ = 0`. -/
@[simp, grind =]
theorem uhEulerV₂_zero (B₀ ν : ℝ) (V₁₀ V₂₀ E₀ : ℝ → ℝ) (ρ : ℝ) :
    uhEulerV₂ B₀ ν V₁₀ V₂₀ E₀ 0 ρ = V₂₀ ρ := by
  simp [uhEulerV₂_def]

/-- Evaluation of `uhEulerV₂` along a characteristic when `uhCharMap θ` is injective.
-/
theorem uhEulerV₂_eval_uhCharMap {B₀ ν : ℝ} {V₁₀ V₂₀ E₀ : ℝ → ℝ} {θ : ℝ}
    (hinj : Function.Injective (uhCharMap B₀ ν V₁₀ V₂₀ E₀ θ)) (ρ₀ : ℝ) :
    uhEulerV₂ B₀ ν V₁₀ V₂₀ E₀ θ (uhCharMap B₀ ν V₁₀ V₂₀ E₀ θ ρ₀) =
      (uhCharState B₀ ν (V₁₀ ρ₀) (V₂₀ ρ₀) (E₀ ρ₀) θ).2.1 := by
  simp [uhEulerV₂_def, uhCharInv_uhCharMap hinj ρ₀]

/-- Eulerian electric field `E(θ, ρ)` reconstructed along characteristics. -/
noncomputable def uhEulerE (B₀ ν : ℝ) (V₁₀ V₂₀ E₀ : ℝ → ℝ) (θ ρ : ℝ) : ℝ :=
  let ρ₀ := uhCharInv B₀ ν V₁₀ V₂₀ E₀ θ ρ
  (uhCharState B₀ ν (V₁₀ ρ₀) (V₂₀ ρ₀) (E₀ ρ₀) θ).2.2

/-- Definitional expansion of `uhEulerE`. -/
theorem uhEulerE_def (B₀ ν : ℝ) (V₁₀ V₂₀ E₀ : ℝ → ℝ) (θ ρ : ℝ) :
    uhEulerE B₀ ν V₁₀ V₂₀ E₀ θ ρ =
      let ρ₀ := uhCharInv B₀ ν V₁₀ V₂₀ E₀ θ ρ
      (uhCharState B₀ ν (V₁₀ ρ₀) (V₂₀ ρ₀) (E₀ ρ₀) θ).2.2 := by rfl

/-- Initial value of `uhEulerE` at `θ = 0`. -/
@[simp, grind =]
theorem uhEulerE_zero (B₀ ν : ℝ) (V₁₀ V₂₀ E₀ : ℝ → ℝ) (ρ : ℝ) :
    uhEulerE B₀ ν V₁₀ V₂₀ E₀ 0 ρ = E₀ ρ := by
  simp [uhEulerE_def]

/-- Evaluation of `uhEulerE` along a characteristic when `uhCharMap θ` is injective.
-/
theorem uhEulerE_eval_uhCharMap {B₀ ν : ℝ} {V₁₀ V₂₀ E₀ : ℝ → ℝ} {θ : ℝ}
    (hinj : Function.Injective (uhCharMap B₀ ν V₁₀ V₂₀ E₀ θ)) (ρ₀ : ℝ) :
    uhEulerE B₀ ν V₁₀ V₂₀ E₀ θ (uhCharMap B₀ ν V₁₀ V₂₀ E₀ θ ρ₀) =
      (uhCharState B₀ ν (V₁₀ ρ₀) (V₂₀ ρ₀) (E₀ ρ₀) θ).2.2 := by
  simp [uhEulerE_def, uhCharInv_uhCharMap hinj ρ₀]

/-- Positivity of `uhQ` for differentiable initial data implies strict monotonicity (hence
injectivity) of `uhCharMap` at time `θ`. -/
theorem strictMono_uhCharMap_of_uhQ_pos {B₀ ν : ℝ} {V₁₀ V₂₀ E₀ : ℝ → ℝ} {θ : ℝ}
    (hV₁₀ : Differentiable ℝ V₁₀) (hV₂₀ : Differentiable ℝ V₂₀) (hE₀ : Differentiable ℝ E₀)
    (hQ : ∀ ρ₀, 0 < uhQ B₀ ν (deriv V₁₀ ρ₀) (deriv V₂₀ ρ₀) (deriv E₀ ρ₀) θ) :
    StrictMono (uhCharMap B₀ ν V₁₀ V₂₀ E₀ θ) := by
  refine strictMono_of_deriv_pos fun ρ₀ ↦ ?_
  rw [(hasDerivAt_uhCharMap_space B₀ ν (hV₁₀ ρ₀).hasDerivAt (hV₂₀ ρ₀).hasDerivAt
    (hE₀ ρ₀).hasDerivAt θ).deriv]
  exact hQ ρ₀

private noncomputable def uhJacobianEquiv (v₁L Q : ℝ) (hQ : Q ≠ 0) :
    (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) where
  toFun p := (p.1, v₁L * p.1 + Q * p.2)
  invFun p := (p.1, (p.2 - v₁L * p.1) / Q)
  map_add' p q := by ext <;> [rfl; (dsimp; ring)]
  map_smul' c p := by ext <;> [rfl; (dsimp; ring)]
  left_inv p := by ext <;> [rfl; (dsimp; field_simp; ring)]
  right_inv p := by ext <;> [rfl; (dsimp; field_simp; ring)]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

private lemma contDiff_uhCharMap {B₀ ν : ℝ} {V₁₀ V₂₀ E₀ : ℝ → ℝ} {n : ℕ∞ω}
    (hV₁₀ : ContDiff ℝ n V₁₀) (hV₂₀ : ContDiff ℝ n V₂₀) (hE₀ : ContDiff ℝ n E₀) :
    ContDiff ℝ n (uncurry (uhCharMap B₀ ν V₁₀ V₂₀ E₀)) := by
  have heq : uncurry (uhCharMap B₀ ν V₁₀ V₂₀ E₀) =
      fun p : ℝ × ℝ ↦
        p.2 + (uhCharState B₀ ν (V₁₀ p.2) (V₂₀ p.2) (E₀ p.2) p.1).2.2 - E₀ p.2 := by
    ext p
    exact uhCharMap_def B₀ ν V₁₀ V₂₀ E₀ p.1 p.2
  rw [heq]
  have harg : ContDiff ℝ n (fun p : ℝ × ℝ ↦ ((V₁₀ p.2, V₂₀ p.2, E₀ p.2), p.1)) :=
    ((hV₁₀.comp contDiff_snd).prodMk
      ((hV₂₀.comp contDiff_snd).prodMk (hE₀.comp contDiff_snd))).prodMk contDiff_fst
  have hst := ((contDiff_uhCharState B₀ ν).of_le le_top).comp harg
  exact (contDiff_snd.add hst.snd.snd).sub (hE₀.comp contDiff_snd)

private lemma uhCharInv_ift_local {B₀ ν : ℝ} {J : Set ℝ} {V₁₀ V₂₀ E₀ : ℝ → ℝ}
    {n : ℕ∞ω} (hn : 1 ≤ n)
    (hV₁₀ : ContDiff ℝ n V₁₀) (hV₂₀ : ContDiff ℝ n V₂₀) (hE₀ : ContDiff ℝ n E₀)
    (hQ : ∀ τ ∈ J, ∀ ρ₀, 0 < uhQ B₀ ν (deriv V₁₀ ρ₀) (deriv V₂₀ ρ₀) (deriv E₀ ρ₀) τ)
    {θ : ℝ} (hθ : θ ∈ J) (ρ : ℝ)
    (hsurj : Function.Surjective (uhCharMap B₀ ν V₁₀ V₂₀ E₀ θ)) :
    let ρ₀ := uhCharInv B₀ ν V₁₀ V₂₀ E₀ θ ρ
    let v₁L := (uhCharState B₀ ν (V₁₀ ρ₀) (V₂₀ ρ₀) (E₀ ρ₀) θ).1
    let Q := uhQ B₀ ν (deriv V₁₀ ρ₀) (deriv V₂₀ ρ₀) (deriv E₀ ρ₀) θ
    ContDiffWithinAt ℝ n (uncurry (uhCharInv B₀ ν V₁₀ V₂₀ E₀)) (J ×ˢ univ) (θ, ρ) ∧
      HasFDerivWithinAt (uncurry (uhCharInv B₀ ν V₁₀ V₂₀ E₀))
        ((-v₁L / Q) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          (1 / Q) • ContinuousLinearMap.snd ℝ ℝ ℝ) (J ×ˢ univ) (θ, ρ) := by
  intro ρ₀ v₁L Q
  have hn0 : n ≠ 0 := (zero_lt_one.trans_le hn).ne'
  have hΦ_cd : ContDiff ℝ n (fun p : ℝ × ℝ ↦ (p.1, uhCharMap B₀ ν V₁₀ V₂₀ E₀ p.1 p.2)) :=
    contDiff_fst.prodMk (contDiff_uhCharMap hV₁₀ hV₂₀ hE₀)
  have hdV₁₀ : Differentiable ℝ V₁₀ := (hV₁₀.of_le hn).differentiable (by simp)
  have hdV₂₀ : Differentiable ℝ V₂₀ := (hV₂₀.of_le hn).differentiable (by simp)
  have hdE₀ : Differentiable ℝ E₀ := (hE₀.of_le hn).differentiable (by simp)
  have hQ_pos : 0 < Q := hQ θ hθ ρ₀
  let L := uhJacobianEquiv v₁L Q hQ_pos.ne'
  have hΦ_diff : DifferentiableAt ℝ
      (fun p : ℝ × ℝ ↦ (p.1, uhCharMap B₀ ν V₁₀ V₂₀ E₀ p.1 p.2)) (θ, ρ₀) :=
    (hΦ_cd.of_le hn).differentiable (by simp) (θ, ρ₀)
  have hD : HasFDerivAt (fun p : ℝ × ℝ ↦ (p.1, uhCharMap B₀ ν V₁₀ V₂₀ E₀ p.1 p.2))
      (L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (θ, ρ₀) := by
    let D := fderiv ℝ (fun p : ℝ × ℝ ↦ (p.1, uhCharMap B₀ ν V₁₀ V₂₀ E₀ p.1 p.2)) (θ, ρ₀)
    have hD_at : HasFDerivAt _ D (θ, ρ₀) := hΦ_diff.hasFDerivAt
    have ht : HasDerivAt (fun τ ↦ (τ, uhCharMap B₀ ν V₁₀ V₂₀ E₀ τ ρ₀)) (1, v₁L) θ :=
      (hasDerivAt_id θ).prodMk (hasDerivAt_uhCharMap_time B₀ ν V₁₀ V₂₀ E₀ θ ρ₀)
    have hline_t : HasDerivAt (fun τ : ℝ ↦ (τ, ρ₀)) (1, 0) θ :=
      (hasDerivAt_id θ).prodMk (hasDerivAt_const θ ρ₀)
    have ht' : HasDerivAt (fun τ ↦ (τ, uhCharMap B₀ ν V₁₀ V₂₀ E₀ τ ρ₀)) (D (1, 0)) θ :=
      hD_at.comp_hasDerivAt θ hline_t
    have hD10 : D (1, 0) = (1, v₁L) := ht'.unique ht
    have hr : HasDerivAt (fun r₀ ↦ (θ, uhCharMap B₀ ν V₁₀ V₂₀ E₀ θ r₀)) (0, Q) ρ₀ :=
      (hasDerivAt_const ρ₀ θ).prodMk
        (hasDerivAt_uhCharMap_space B₀ ν (hdV₁₀ ρ₀).hasDerivAt (hdV₂₀ ρ₀).hasDerivAt
          (hdE₀ ρ₀).hasDerivAt θ)
    have hline_r : HasDerivAt (fun r₀ : ℝ ↦ (θ, r₀)) (0, 1) ρ₀ :=
      (hasDerivAt_const ρ₀ θ).prodMk (hasDerivAt_id ρ₀)
    have hr' : HasDerivAt (fun r₀ ↦ (θ, uhCharMap B₀ ν V₁₀ V₂₀ E₀ θ r₀)) (D (0, 1)) ρ₀ :=
      hD_at.comp_hasDerivAt ρ₀ hline_r
    have hD01 : D (0, 1) = (0, Q) := hr'.unique hr
    have hDL : D = (L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) := by
      refine DFunLike.ext _ _ fun p ↦ ?_
      have hp : p = p.1 • ((1 : ℝ), 0) + p.2 • (0, (1 : ℝ)) := by ext <;> simp
      conv_lhs => rw [hp, map_add, map_smul, map_smul, hD10, hD01]
      exact Prod.ext (by simp [L, uhJacobianEquiv]) (by simp [L, uhJacobianEquiv]; ring)
    rwa [← hDL]
  have hΦ_at : ContDiffAt ℝ n (fun p : ℝ × ℝ ↦ (p.1, uhCharMap B₀ ν V₁₀ V₂₀ E₀ p.1 p.2))
      (θ, ρ₀) := hΦ_cd.contDiffAt
  have hΦ_val : (θ, uhCharMap B₀ ν V₁₀ V₂₀ E₀ θ ρ₀) = (θ, ρ) := by
    ext
    · rfl
    · exact uhCharMap_uhCharInv hsurj ρ
  let hs := hΦ_at.hasStrictFDerivAt hD hn0
  let g := hΦ_at.localInverse hD hn0
  have hg_cd : ContDiffAt ℝ n g (θ, ρ) := by
    rw [← hΦ_val]
    exact hΦ_at.to_localInverse hD hn0
  have hg_fderiv : HasStrictFDerivAt g (L.symm : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (θ, ρ) := by
    rw [← hΦ_val]
    exact hs.to_localInverse
  have hrinv : ∀ᶠ q in 𝓝 (θ, ρ),
      (g q).1 = q.1 ∧ uhCharMap B₀ ν V₁₀ V₂₀ E₀ (g q).1 (g q).2 = q.2 := by
    have h := hs.eventually_right_inverse
    rw [hΦ_val] at h
    change ∀ᶠ q in 𝓝 (θ, ρ),
      ((g q).1, uhCharMap B₀ ν V₁₀ V₂₀ E₀ (g q).1 (g q).2) = q at h
    exact h.mono fun q hq ↦ ⟨(Prod.ext_iff.mp hq).1, (Prod.ext_iff.mp hq).2⟩
  have hev : g =ᶠ[𝓝[J ×ˢ univ] (θ, ρ)]
      (fun q : ℝ × ℝ ↦ (q.1, uhCharInv B₀ ν V₁₀ V₂₀ E₀ q.1 q.2)) := by
    filter_upwards [hrinv.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with
      q ⟨hq1, hq2⟩ hq_mem
    have hinj : Function.Injective (uhCharMap B₀ ν V₁₀ V₂₀ E₀ q.1) :=
      (strictMono_uhCharMap_of_uhQ_pos hdV₁₀ hdV₂₀ hdE₀ (hQ q.1 hq_mem.1)).injective
    rw [hq1] at hq2
    ext
    · exact hq1
    · rw [← hq2, uhCharInv_uhCharMap hinj]
  have hself : g (θ, ρ) = (θ, uhCharInv B₀ ν V₁₀ V₂₀ E₀ θ ρ) := by
    have h := hΦ_at.localInverse_apply_image hD hn0
    change g (θ, uhCharMap B₀ ν V₁₀ V₂₀ E₀ θ ρ₀) = (θ, ρ₀) at h
    rwa [hΦ_val] at h
  have hcd_pair : ContDiffWithinAt ℝ n
      (fun q : ℝ × ℝ ↦ (q.1, uhCharInv B₀ ν V₁₀ V₂₀ E₀ q.1 q.2)) (J ×ˢ univ) (θ, ρ) :=
    hg_cd.contDiffWithinAt.congr_of_eventuallyEq hev.symm hself.symm
  have hfderiv_pair : HasFDerivWithinAt
      (fun q : ℝ × ℝ ↦ (q.1, uhCharInv B₀ ν V₁₀ V₂₀ E₀ q.1 q.2))
      (L.symm : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (J ×ˢ univ) (θ, ρ) :=
    hg_fderiv.hasFDerivAt.hasFDerivWithinAt.congr_of_eventuallyEq hev.symm hself.symm
  refine ⟨contDiffWithinAt_snd.comp (θ, ρ) hcd_pair (mapsTo_univ _ _), ?_⟩
  have hcomp := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasFDerivWithinAt (θ, ρ)
    hfderiv_pair
  refine hcomp.congr_fderiv (DFunLike.ext _ _ fun p ↦ ?_)
  have hsymm : (L.symm : (ℝ × ℝ) → (ℝ × ℝ)) p = (p.1, (p.2 - v₁L * p.1) / Q) := by rfl
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd',
    ContinuousLinearEquiv.coe_coe, hsymm]
  simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    smul_eq_mul]
  field_simp [hQ_pos.ne']
  ring

/-- Local `C^n` regularity (`1 ≤ n`) of the inverse characteristic map `uhCharInv` at `(θ, ρ) ∈
J ×ˢ univ`. -/
theorem contDiffWithinAt_uhCharInv {B₀ ν : ℝ} {J : Set ℝ} {V₁₀ V₂₀ E₀ : ℝ → ℝ}
    {n : ℕ∞ω} (hn : 1 ≤ n)
    (hV₁₀ : ContDiff ℝ n V₁₀) (hV₂₀ : ContDiff ℝ n V₂₀) (hE₀ : ContDiff ℝ n E₀)
    (hQ : ∀ τ ∈ J, ∀ ρ₀, 0 < uhQ B₀ ν (deriv V₁₀ ρ₀) (deriv V₂₀ ρ₀) (deriv E₀ ρ₀) τ)
    {θ : ℝ} (hθ : θ ∈ J) (ρ : ℝ)
    (hsurj : Function.Surjective (uhCharMap B₀ ν V₁₀ V₂₀ E₀ θ)) :
    ContDiffWithinAt ℝ n (uncurry (uhCharInv B₀ ν V₁₀ V₂₀ E₀)) (J ×ˢ univ) (θ, ρ) :=
  (uhCharInv_ift_local hn hV₁₀ hV₂₀ hE₀ hQ hθ ρ hsurj).1

/-- Exact Fréchet derivative of `uhCharInv` on `J ×ˢ univ` at `(θ, ρ)`:
`D(uhCharInv)(θ, ρ)(dt, dr) = (-v₁L / Q) * dt + (1 / Q) * dr`. -/
theorem hasFDerivWithinAt_uhCharInv {B₀ ν : ℝ} {J : Set ℝ} {V₁₀ V₂₀ E₀ : ℝ → ℝ}
    {n : ℕ∞ω} (hn : 1 ≤ n)
    (hV₁₀ : ContDiff ℝ n V₁₀) (hV₂₀ : ContDiff ℝ n V₂₀) (hE₀ : ContDiff ℝ n E₀)
    (hQ : ∀ τ ∈ J, ∀ ρ₀, 0 < uhQ B₀ ν (deriv V₁₀ ρ₀) (deriv V₂₀ ρ₀) (deriv E₀ ρ₀) τ)
    {θ : ℝ} (hθ : θ ∈ J) (ρ : ℝ)
    (hsurj : Function.Surjective (uhCharMap B₀ ν V₁₀ V₂₀ E₀ θ)) :
    let ρ₀ := uhCharInv B₀ ν V₁₀ V₂₀ E₀ θ ρ
    let v₁L := (uhCharState B₀ ν (V₁₀ ρ₀) (V₂₀ ρ₀) (E₀ ρ₀) θ).1
    let Q := uhQ B₀ ν (deriv V₁₀ ρ₀) (deriv V₂₀ ρ₀) (deriv E₀ ρ₀) θ
    HasFDerivWithinAt (uncurry (uhCharInv B₀ ν V₁₀ V₂₀ E₀))
      ((-v₁L / Q) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (1 / Q) • ContinuousLinearMap.snd ℝ ℝ ℝ) (J ×ˢ univ) (θ, ρ) :=
  (uhCharInv_ift_local hn hV₁₀ hV₂₀ hE₀ hQ hθ ρ hsurj).2

/-- Global `C^n` regularity (`1 ≤ n`) of the inverse characteristic map `uhCharInv` on
`J ×ˢ univ` when `uhQ > 0` and `uhCharMap ... θ` is surjective for all `θ ∈ J`. -/
theorem contDiffOn_uhCharInv {B₀ ν : ℝ} {J : Set ℝ} {V₁₀ V₂₀ E₀ : ℝ → ℝ}
    {n : ℕ∞ω} (hn : 1 ≤ n)
    (hV₁₀ : ContDiff ℝ n V₁₀) (hV₂₀ : ContDiff ℝ n V₂₀) (hE₀ : ContDiff ℝ n E₀)
    (hQ : ∀ θ ∈ J, ∀ ρ₀, 0 < uhQ B₀ ν (deriv V₁₀ ρ₀) (deriv V₂₀ ρ₀) (deriv E₀ ρ₀) θ)
    (hsurj : ∀ θ ∈ J, Function.Surjective (uhCharMap B₀ ν V₁₀ V₂₀ E₀ θ)) :
    ContDiffOn ℝ n (uncurry (uhCharInv B₀ ν V₁₀ V₂₀ E₀)) (J ×ˢ univ) :=
  fun p hp ↦ contDiffWithinAt_uhCharInv hn hV₁₀ hV₂₀ hE₀ hQ hp.1 p.2 (hsurj p.1 hp.1)

/-- Joint `C^n` regularity (`1 ≤ n`) of `(uhEulerV₁, uhEulerV₂, uhEulerE)` on `J ×ˢ univ`. -/
theorem contDiffOn_uhEuler {B₀ ν : ℝ} {J : Set ℝ} {V₁₀ V₂₀ E₀ : ℝ → ℝ}
    {n : ℕ∞ω} (hn : 1 ≤ n)
    (hV₁₀ : ContDiff ℝ n V₁₀) (hV₂₀ : ContDiff ℝ n V₂₀) (hE₀ : ContDiff ℝ n E₀)
    (hQ : ∀ θ ∈ J, ∀ ρ₀, 0 < uhQ B₀ ν (deriv V₁₀ ρ₀) (deriv V₂₀ ρ₀) (deriv E₀ ρ₀) θ)
    (hsurj : ∀ θ ∈ J, Function.Surjective (uhCharMap B₀ ν V₁₀ V₂₀ E₀ θ)) :
    ContDiffOn ℝ n (uncurry (uhEulerV₁ B₀ ν V₁₀ V₂₀ E₀)) (J ×ˢ univ) ∧
      ContDiffOn ℝ n (uncurry (uhEulerV₂ B₀ ν V₁₀ V₂₀ E₀)) (J ×ˢ univ) ∧
      ContDiffOn ℝ n (uncurry (uhEulerE B₀ ν V₁₀ V₂₀ E₀)) (J ×ˢ univ) := by
  have hinv := contDiffOn_uhCharInv hn hV₁₀ hV₂₀ hE₀ hQ hsurj
  have h1 : ContDiffOn ℝ n (fun p : ℝ × ℝ ↦ V₁₀ (uhCharInv B₀ ν V₁₀ V₂₀ E₀ p.1 p.2))
      (J ×ˢ univ) := hV₁₀.comp_contDiffOn hinv
  have h2 : ContDiffOn ℝ n (fun p : ℝ × ℝ ↦ V₂₀ (uhCharInv B₀ ν V₁₀ V₂₀ E₀ p.1 p.2))
      (J ×ˢ univ) := hV₂₀.comp_contDiffOn hinv
  have h3 : ContDiffOn ℝ n (fun p : ℝ × ℝ ↦ E₀ (uhCharInv B₀ ν V₁₀ V₂₀ E₀ p.1 p.2))
      (J ×ˢ univ) := hE₀.comp_contDiffOn hinv
  have harg : ContDiffOn ℝ n
      (fun p : ℝ × ℝ ↦
        ((V₁₀ (uhCharInv B₀ ν V₁₀ V₂₀ E₀ p.1 p.2),
          V₂₀ (uhCharInv B₀ ν V₁₀ V₂₀ E₀ p.1 p.2),
          E₀ (uhCharInv B₀ ν V₁₀ V₂₀ E₀ p.1 p.2)), p.1)) (J ×ˢ univ) :=
    (h1.prodMk (h2.prodMk h3)).prodMk contDiffOn_fst
  have hst := ((contDiff_uhCharState B₀ ν).of_le le_top).comp_contDiffOn harg
  have hE1 : uncurry (uhEulerV₁ B₀ ν V₁₀ V₂₀ E₀) =
      fun p : ℝ × ℝ ↦
        (uhCharState B₀ ν (V₁₀ (uhCharInv B₀ ν V₁₀ V₂₀ E₀ p.1 p.2))
          (V₂₀ (uhCharInv B₀ ν V₁₀ V₂₀ E₀ p.1 p.2))
          (E₀ (uhCharInv B₀ ν V₁₀ V₂₀ E₀ p.1 p.2)) p.1).1 := by
    ext p; exact uhEulerV₁_def B₀ ν V₁₀ V₂₀ E₀ p.1 p.2
  have hE2 : uncurry (uhEulerV₂ B₀ ν V₁₀ V₂₀ E₀) =
      fun p : ℝ × ℝ ↦
        (uhCharState B₀ ν (V₁₀ (uhCharInv B₀ ν V₁₀ V₂₀ E₀ p.1 p.2))
          (V₂₀ (uhCharInv B₀ ν V₁₀ V₂₀ E₀ p.1 p.2))
          (E₀ (uhCharInv B₀ ν V₁₀ V₂₀ E₀ p.1 p.2)) p.1).2.1 := by
    ext p; exact uhEulerV₂_def B₀ ν V₁₀ V₂₀ E₀ p.1 p.2
  have hE3 : uncurry (uhEulerE B₀ ν V₁₀ V₂₀ E₀) =
      fun p : ℝ × ℝ ↦
        (uhCharState B₀ ν (V₁₀ (uhCharInv B₀ ν V₁₀ V₂₀ E₀ p.1 p.2))
          (V₂₀ (uhCharInv B₀ ν V₁₀ V₂₀ E₀ p.1 p.2))
          (E₀ (uhCharInv B₀ ν V₁₀ V₂₀ E₀ p.1 p.2)) p.1).2.2 := by
    ext p; exact uhEulerE_def B₀ ν V₁₀ V₂₀ E₀ p.1 p.2
  refine ⟨?_, ?_, ?_⟩
  · rw [hE1]; exact hst.fst
  · rw [hE2]; exact hst.snd.fst
  · rw [hE3]; exact hst.snd.snd

private lemma uhEuler_hasDeriv_triple {B₀ ν : ℝ} {J : Set ℝ} {V₁₀ V₂₀ E₀ : ℝ → ℝ}
    {n : ℕ∞ω} (hn : 1 ≤ n)
    (hV₁₀ : ContDiff ℝ n V₁₀) (hV₂₀ : ContDiff ℝ n V₂₀) (hE₀ : ContDiff ℝ n E₀)
    (hQ : ∀ θ ∈ J, ∀ ρ₀, 0 < uhQ B₀ ν (deriv V₁₀ ρ₀) (deriv V₂₀ ρ₀) (deriv E₀ ρ₀) θ)
    {θ : ℝ} (hθ : θ ∈ J) (ρ : ℝ)
    (hsurj : Function.Surjective (uhCharMap B₀ ν V₁₀ V₂₀ E₀ θ)) :
    let ρ₀ := uhCharInv B₀ ν V₁₀ V₂₀ E₀ θ ρ
    let v₁L := uhEulerV₁ B₀ ν V₁₀ V₂₀ E₀ θ ρ
    let v₂L := uhEulerV₂ B₀ ν V₁₀ V₂₀ E₀ θ ρ
    let eL := uhEulerE B₀ ν V₁₀ V₂₀ E₀ θ ρ
    let Q := uhQ B₀ ν (deriv V₁₀ ρ₀) (deriv V₂₀ ρ₀) (deriv E₀ ρ₀) θ
    let p := uhCharState B₀ ν (deriv V₁₀ ρ₀) (deriv V₂₀ ρ₀) (deriv E₀ ρ₀) θ
    HasDerivWithinAt
        (fun τ ↦ (uhEulerV₁ B₀ ν V₁₀ V₂₀ E₀ τ ρ,
          uhEulerV₂ B₀ ν V₁₀ V₂₀ E₀ τ ρ,
          uhEulerE B₀ ν V₁₀ V₂₀ E₀ τ ρ))
        ((-v₁L / Q) • p + (-eL - B₀ * v₂L - ν * v₁L, B₀ * v₁L - ν * v₂L, v₁L)) J θ ∧
      HasDerivAt
        (fun r ↦ (uhEulerV₁ B₀ ν V₁₀ V₂₀ E₀ θ r,
          uhEulerV₂ B₀ ν V₁₀ V₂₀ E₀ θ r,
          uhEulerE B₀ ν V₁₀ V₂₀ E₀ θ r))
        ((1 / Q) • p) ρ := by
  intro ρ₀ v₁L v₂L eL Q p
  have hdV₁₀ : Differentiable ℝ V₁₀ := (hV₁₀.of_le hn).differentiable (by simp)
  have hdV₂₀ : Differentiable ℝ V₂₀ := (hV₂₀.of_le hn).differentiable (by simp)
  have hdE₀ : Differentiable ℝ E₀ := (hE₀.of_le hn).differentiable (by simp)
  have hinv_fd := hasFDerivWithinAt_uhCharInv hn hV₁₀ hV₂₀ hE₀ hQ hθ ρ hsurj
  have hinv_t : HasDerivWithinAt (fun τ ↦ uhCharInv B₀ ν V₁₀ V₂₀ E₀ τ ρ) (-v₁L / Q) J θ := by
    have hline : HasDerivWithinAt (fun τ : ℝ ↦ (τ, ρ)) (1, 0) J θ :=
      (hasDerivWithinAt_id θ J).prodMk (hasDerivWithinAt_const θ J ρ)
    have hc := hinv_fd.comp_hasDerivWithinAt (f := fun τ : ℝ ↦ (τ, ρ)) θ hline
      fun τ hτ ↦ ⟨hτ, mem_univ ρ⟩
    change HasDerivWithinAt (fun τ ↦ uhCharInv B₀ ν V₁₀ V₂₀ E₀ τ ρ) _ J θ at hc
    refine hc.congr_deriv ?_
    simp [v₁L, uhEulerV₁_def, ρ₀, Q]
  have hinv_r : HasDerivAt (fun r ↦ uhCharInv B₀ ν V₁₀ V₂₀ E₀ θ r) (1 / Q) ρ := by
    have hline : HasDerivWithinAt (fun r : ℝ ↦ (θ, r)) (0, 1) univ ρ :=
      (hasDerivWithinAt_const ρ univ θ).prodMk (hasDerivWithinAt_id ρ univ)
    have hc := hasDerivWithinAt_univ.1 <| hinv_fd.comp_hasDerivWithinAt (f := fun r : ℝ ↦ (θ, r))
      ρ hline fun r _ ↦ ⟨hθ, mem_univ r⟩
    change HasDerivAt (fun r ↦ uhCharInv B₀ ν V₁₀ V₂₀ E₀ θ r) _ ρ at hc
    refine hc.congr_deriv ?_
    simp [ρ₀, Q]
  let H : ℝ × ℝ → ℝ × ℝ × ℝ := fun q ↦ uhCharState B₀ ν (V₁₀ q.1) (V₂₀ q.1) (E₀ q.1) q.2
  have hH_cd : ContDiff ℝ n H := by
    have harg : ContDiff ℝ n (fun q : ℝ × ℝ ↦ ((V₁₀ q.1, V₂₀ q.1, E₀ q.1), q.2)) :=
      ((hV₁₀.comp contDiff_fst).prodMk
        ((hV₂₀.comp contDiff_fst).prodMk (hE₀.comp contDiff_fst))).prodMk contDiff_snd
    exact ((contDiff_uhCharState B₀ ν).of_le le_top).comp harg
  have hH_diff : DifferentiableAt ℝ H (ρ₀, θ) :=
    (hH_cd.of_le hn).differentiable (by simp) (ρ₀, θ)
  have hH_at : HasFDerivAt H (fderiv ℝ H (ρ₀, θ)) (ρ₀, θ) := hH_diff.hasFDerivAt
  have hH_r0 : HasDerivAt (fun r₀ ↦ H (r₀, θ)) p ρ₀ := by
    obtain ⟨hs1, hs2, hs3⟩ := hasDerivAt_uhCharState_init B₀ ν
      (hdV₁₀ ρ₀).hasDerivAt (hdV₂₀ ρ₀).hasDerivAt (hdE₀ ρ₀).hasDerivAt θ
    exact hs1.prodMk (hs2.prodMk hs3)
  have hH_tau : HasDerivAt (fun τ ↦ H (ρ₀, τ))
      (-eL - B₀ * v₂L - ν * v₁L, B₀ * v₁L - ν * v₂L, v₁L) θ := by
    obtain ⟨ht1, ht2, ht3⟩ := hasDerivAt_uhCharState B₀ ν (V₁₀ ρ₀) (V₂₀ ρ₀) (E₀ ρ₀) θ
    exact ht1.prodMk (ht2.prodMk ht3)
  have hDH10 : fderiv ℝ H (ρ₀, θ) (1, 0) = p := by
    have hline : HasDerivAt (fun r₀ : ℝ ↦ (r₀, θ)) (1, 0) ρ₀ :=
      (hasDerivAt_id ρ₀).prodMk (hasDerivAt_const ρ₀ θ)
    have hcomp := hH_at.comp_hasDerivAt ρ₀ hline
    change HasDerivAt (fun r₀ ↦ H (r₀, θ)) _ ρ₀ at hcomp
    exact hcomp.unique hH_r0
  have hDH01 : fderiv ℝ H (ρ₀, θ) (0, 1) =
      (-eL - B₀ * v₂L - ν * v₁L, B₀ * v₁L - ν * v₂L, v₁L) := by
    have hline : HasDerivAt (fun τ : ℝ ↦ (ρ₀, τ)) (0, 1) θ :=
      (hasDerivAt_const θ ρ₀).prodMk (hasDerivAt_id θ)
    have hcomp := hH_at.comp_hasDerivAt θ hline
    change HasDerivAt (fun τ ↦ H (ρ₀, τ)) _ θ at hcomp
    exact hcomp.unique hH_tau
  refine ⟨?_, ?_⟩
  · have hpair : HasDerivWithinAt (fun τ ↦ (uhCharInv B₀ ν V₁₀ V₂₀ E₀ τ ρ, τ))
        (-v₁L / Q, 1) J θ := hinv_t.prodMk (hasDerivWithinAt_id θ J)
    have hc := hH_at.comp_hasDerivWithinAt
      (f := fun τ ↦ (uhCharInv B₀ ν V₁₀ V₂₀ E₀ τ ρ, τ)) θ hpair
    change HasDerivWithinAt
        (fun τ ↦ (uhEulerV₁ B₀ ν V₁₀ V₂₀ E₀ τ ρ,
          uhEulerV₂ B₀ ν V₁₀ V₂₀ E₀ τ ρ,
          uhEulerE B₀ ν V₁₀ V₂₀ E₀ τ ρ)) _ J θ at hc
    refine hc.congr_deriv ?_
    have hv : (-v₁L / Q, (1 : ℝ)) = (-v₁L / Q) • (1, 0) + (1 : ℝ) • (0, 1) := by ext <;> simp
    rw [hv, map_add, map_smul, map_smul, hDH10, hDH01, one_smul]
  · have hpair : HasDerivAt (fun r ↦ (uhCharInv B₀ ν V₁₀ V₂₀ E₀ θ r, θ)) (1 / Q, 0) ρ :=
      hinv_r.prodMk (hasDerivAt_const ρ θ)
    have hc := hH_at.comp_hasDerivAt (f := fun r ↦ (uhCharInv B₀ ν V₁₀ V₂₀ E₀ θ r, θ)) ρ hpair
    change HasDerivAt
        (fun r ↦ (uhEulerV₁ B₀ ν V₁₀ V₂₀ E₀ θ r,
          uhEulerV₂ B₀ ν V₁₀ V₂₀ E₀ θ r,
          uhEulerE B₀ ν V₁₀ V₂₀ E₀ θ r)) _ ρ at hc
    refine hc.congr_deriv ?_
    have hv : (1 / Q, (0 : ℝ)) = (1 / Q) • (1, 0) + (0 : ℝ) • (0, 1) := by ext <;> simp
    rw [hv, map_add, map_smul, map_smul, hDH10, hDH01, zero_smul, add_zero]

/-- **Sufficiency of `0 < uhQ` + surjectivity**: if `V₁₀, V₂₀, E₀` are `C^n` (`1 ≤ n`),
`uhQ > 0` on `J × ℝ` (`UniqueDiffOn ℝ J`), and `uhCharMap ... θ` is surjective for all `θ ∈ J`,
then `(uhEulerV₁, uhEulerV₂, uhEulerE)` is a `C¹` upper hybrid solution on `J ×ˢ univ`. -/
theorem isUpperHybridSolOn_uhEuler {B₀ ν : ℝ} {J : Set ℝ} (hJ : UniqueDiffOn ℝ J)
    {V₁₀ V₂₀ E₀ : ℝ → ℝ} {n : ℕ∞ω} (hn : 1 ≤ n)
    (hV₁₀ : ContDiff ℝ n V₁₀) (hV₂₀ : ContDiff ℝ n V₂₀) (hE₀ : ContDiff ℝ n E₀)
    (hQ : ∀ θ ∈ J, ∀ ρ₀, 0 < uhQ B₀ ν (deriv V₁₀ ρ₀) (deriv V₂₀ ρ₀) (deriv E₀ ρ₀) θ)
    (hsurj : ∀ θ ∈ J, Function.Surjective (uhCharMap B₀ ν V₁₀ V₂₀ E₀ θ)) :
    IsUpperHybridSolOn B₀ ν J V₁₀ V₂₀ E₀
      (uhEulerV₁ B₀ ν V₁₀ V₂₀ E₀) (uhEulerV₂ B₀ ν V₁₀ V₂₀ E₀) (uhEulerE B₀ ν V₁₀ V₂₀ E₀) := by
  obtain ⟨hC1, hC2, hC3⟩ := contDiffOn_uhEuler hn hV₁₀ hV₂₀ hE₀ hQ hsurj
  rw [isUpperHybridSolOn_iff]
  refine ⟨hC1.of_le hn, hC2.of_le hn, hC3.of_le hn, ?_, ?_, ?_, fun ρ ↦ ?_⟩
  · intro θ hθ ρ
    obtain ⟨ht, hr⟩ := uhEuler_hasDeriv_triple hn hV₁₀ hV₂₀ hE₀ hQ hθ ρ (hsurj θ hθ)
    have hFt := (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivWithinAt θ ht
    have hFr := (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt ρ hr
    change HasDerivWithinAt (fun τ ↦ uhEulerV₁ B₀ ν V₁₀ V₂₀ E₀ τ ρ) _ J θ at hFt
    change HasDerivAt (uhEulerV₁ B₀ ν V₁₀ V₂₀ E₀ θ) _ ρ at hFr
    rw [hFt.derivWithin (hJ θ hθ), hFr.deriv]
    simp only [ContinuousLinearMap.coe_fst', Prod.fst_add, Prod.smul_fst, smul_eq_mul]
    ring
  · intro θ hθ ρ
    obtain ⟨ht, hr⟩ := uhEuler_hasDeriv_triple hn hV₁₀ hV₂₀ hE₀ hQ hθ ρ (hsurj θ hθ)
    have hFt := ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivWithinAt θ ht
    have hFr := ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivAt ρ hr
    change HasDerivWithinAt (fun τ ↦ uhEulerV₂ B₀ ν V₁₀ V₂₀ E₀ τ ρ) _ J θ at hFt
    change HasDerivAt (uhEulerV₂ B₀ ν V₁₀ V₂₀ E₀ θ) _ ρ at hFr
    rw [hFt.derivWithin (hJ θ hθ), hFr.deriv]
    simp only [ContinuousLinearMap.coe_comp, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', Function.comp_apply, Prod.snd_add, Prod.fst_add,
      Prod.smul_snd, Prod.smul_fst, smul_eq_mul]
    ring
  · intro θ hθ ρ
    obtain ⟨ht, hr⟩ := uhEuler_hasDeriv_triple hn hV₁₀ hV₂₀ hE₀ hQ hθ ρ (hsurj θ hθ)
    have hFt := ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivWithinAt θ ht
    have hFr := ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivAt ρ hr
    change HasDerivWithinAt (fun τ ↦ uhEulerE B₀ ν V₁₀ V₂₀ E₀ τ ρ) _ J θ at hFt
    change HasDerivAt (uhEulerE B₀ ν V₁₀ V₂₀ E₀ θ) _ ρ at hFr
    rw [hFt.derivWithin (hJ θ hθ), hFr.deriv]
    simp only [ContinuousLinearMap.coe_comp, ContinuousLinearMap.coe_snd',
      Function.comp_apply, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    ring
  · simp

end InverseCharacteristic

/-! ### 4. Bounded Initial Data — Automatic Surjectivity & Energy Propagation -/

section BoundedDataAndEnergy

/-- Any continuous, globally bounded initial data `(V₁₀, V₂₀, E₀)` induces a surjective Lagrangian
characteristic map `uhCharMap B₀ ν V₁₀ V₂₀ E₀ θ` for every time `θ : ℝ`. -/
theorem surjective_uhCharMap_of_bdd (B₀ ν : ℝ) {V₁₀ V₂₀ E₀ : ℝ → ℝ}
    (hV₁₀ : Continuous V₁₀) (hV₂₀ : Continuous V₂₀) (hE₀ : Continuous E₀)
    (hbdd : ∃ C : ℝ, ∀ ρ, |V₁₀ ρ| ≤ C ∧ |V₂₀ ρ| ≤ C ∧ |E₀ ρ| ≤ C) (θ : ℝ) :
    Function.Surjective (uhCharMap B₀ ν V₁₀ V₂₀ E₀ θ) := by
  obtain ⟨C, hC⟩ := hbdd
  have hC0 : 0 ≤ C := (abs_nonneg (V₁₀ 0)).trans (hC 0).1
  let c₁ := uhCharState B₀ ν 1 0 0 θ
  let c₂ := uhCharState B₀ ν 0 1 0 θ
  let c₃ := uhCharState B₀ ν 0 0 1 θ
  let K : ℝ := C * (|c₁.2.2| + |c₂.2.2| + |c₃.2.2| + 1)
  have hK0 : 0 ≤ K := by positivity
  have hdisp : ∀ ρ₀ : ℝ, |uhCharMap B₀ ν V₁₀ V₂₀ E₀ θ ρ₀ - ρ₀| ≤ K := fun ρ₀ ↦ by
    have hlin := congrArg (fun p ↦ p.2.2) (uhCharState_linear B₀ ν (V₁₀ ρ₀) (V₂₀ ρ₀) (E₀ ρ₀) θ)
    rw [uhCharMap_def, show ρ₀ + (uhCharState B₀ ν (V₁₀ ρ₀) (V₂₀ ρ₀) (E₀ ρ₀) θ).2.2 - E₀ ρ₀ - ρ₀ =
      (uhCharState B₀ ν (V₁₀ ρ₀) (V₂₀ ρ₀) (E₀ ρ₀) θ).2.2 - E₀ ρ₀ by ring, hlin]
    obtain ⟨h1, h2, h3⟩ := hC ρ₀
    calc |V₁₀ ρ₀ * c₁.2.2 + V₂₀ ρ₀ * c₂.2.2 + E₀ ρ₀ * c₃.2.2 - E₀ ρ₀|
        ≤ |V₁₀ ρ₀ * c₁.2.2 + V₂₀ ρ₀ * c₂.2.2 + E₀ ρ₀ * c₃.2.2| + |E₀ ρ₀| := abs_sub _ _
      _ ≤ |V₁₀ ρ₀ * c₁.2.2 + V₂₀ ρ₀ * c₂.2.2| + |E₀ ρ₀ * c₃.2.2| + |E₀ ρ₀| := by
            gcongr; exact abs_add_le _ _
      _ ≤ |V₁₀ ρ₀ * c₁.2.2| + |V₂₀ ρ₀ * c₂.2.2| + |E₀ ρ₀ * c₃.2.2| + |E₀ ρ₀| := by
            gcongr; exact abs_add_le _ _
      _ = |V₁₀ ρ₀| * |c₁.2.2| + |V₂₀ ρ₀| * |c₂.2.2| + |E₀ ρ₀| * |c₃.2.2| + |E₀ ρ₀| := by
            simp only [abs_mul]
      _ ≤ C * |c₁.2.2| + C * |c₂.2.2| + C * |c₃.2.2| + C := by gcongr
      _ = K := by ring
  have hcont : Continuous (uhCharMap B₀ ν V₁₀ V₂₀ E₀ θ) := by
    have heq : uhCharMap B₀ ν V₁₀ V₂₀ E₀ θ =
        fun ρ₀ ↦ ρ₀ + (uhCharState B₀ ν (V₁₀ ρ₀) (V₂₀ ρ₀) (E₀ ρ₀) θ).2.2 - E₀ ρ₀ :=
      funext (uhCharMap_def B₀ ν V₁₀ V₂₀ E₀ θ)
    rw [heq]
    have hst : Continuous fun ρ₀ : ℝ ↦
        uhCharState B₀ ν (V₁₀ ρ₀) (V₂₀ ρ₀) (E₀ ρ₀) θ :=
      ((contDiff_uhCharState B₀ ν).continuous.comp
        ((hV₁₀.prodMk (hV₂₀.prodMk hE₀)).prodMk continuous_const))
    exact (continuous_id.add hst.snd.snd).sub hE₀
  intro y
  let ρ₁ : ℝ := y - (K + 1)
  let ρ₂ : ℝ := y + (K + 1)
  have hle : ρ₁ ≤ ρ₂ := by linarith
  have hy₁ : uhCharMap B₀ ν V₁₀ V₂₀ E₀ θ ρ₁ ≤ y := by
    have h := (abs_le.mp (hdisp ρ₁)).2
    linarith
  have hy₂ : y ≤ uhCharMap B₀ ν V₁₀ V₂₀ E₀ θ ρ₂ := by
    have h := (abs_le.mp (hdisp ρ₂)).1
    linarith
  obtain ⟨ρ₀, _, hρ₀⟩ := intermediate_value_Icc hle hcont.continuousOn ⟨hy₁, hy₂⟩
  exact ⟨ρ₀, hρ₀⟩

/-- **Sufficiency for bounded `C^n` (`1 ≤ n`) initial data**: positivity of `uhQ` on `J × ℝ`
(`UniqueDiffOn ℝ J`) automatically implies surjectivity of `uhCharMap` and yields the `C¹` upper
hybrid solution `(uhEulerV₁, uhEulerV₂, uhEulerE)` on `J ×ˢ univ`. -/
theorem isUpperHybridSolOn_uhEuler_of_bdd {B₀ ν : ℝ} {J : Set ℝ} (hJ : UniqueDiffOn ℝ J)
    {V₁₀ V₂₀ E₀ : ℝ → ℝ} {n : ℕ∞ω} (hn : 1 ≤ n)
    (hV₁₀ : ContDiff ℝ n V₁₀) (hV₂₀ : ContDiff ℝ n V₂₀) (hE₀ : ContDiff ℝ n E₀)
    (hbdd : ∃ C : ℝ, ∀ ρ, |V₁₀ ρ| ≤ C ∧ |V₂₀ ρ| ≤ C ∧ |E₀ ρ| ≤ C)
    (hQ : ∀ θ ∈ J, ∀ ρ₀, 0 < uhQ B₀ ν (deriv V₁₀ ρ₀) (deriv V₂₀ ρ₀) (deriv E₀ ρ₀) θ) :
    IsUpperHybridSolOn B₀ ν J V₁₀ V₂₀ E₀
      (uhEulerV₁ B₀ ν V₁₀ V₂₀ E₀) (uhEulerV₂ B₀ ν V₁₀ V₂₀ E₀) (uhEulerE B₀ ν V₁₀ V₂₀ E₀) :=
  isUpperHybridSolOn_uhEuler hJ hn hV₁₀ hV₂₀ hE₀ hQ fun θ _ ↦
    surjective_uhCharMap_of_bdd B₀ ν hV₁₀.continuous hV₂₀.continuous hE₀.continuous hbdd θ

/-- Global Eulerian Grönwall energy bound for any `C¹` upper hybrid solution on an order-connected
interval `J` containing `0`. -/
theorem uhEnergy_le_of_isUpperHybridSolOn {B₀ ν C₀ : ℝ} {J : Set ℝ}
    {V₁₀ V₂₀ E₀ : ℝ → ℝ} {V₁ V₂ E : ℝ → ℝ → ℝ}
    (hsol : IsUpperHybridSolOn B₀ ν J V₁₀ V₂₀ E₀ V₁ V₂ E)
    (hJ : J.OrdConnected) (h0 : 0 ∈ J)
    (hE₀ : ∀ ρ₀, uhEnergy (V₁₀ ρ₀) (V₂₀ ρ₀) (E₀ ρ₀) ≤ C₀)
    {θ : ℝ} (hθ : θ ∈ J) (ρ : ℝ) :
    uhEnergy (V₁ θ ρ) (V₂ θ ρ) (E θ ρ) ≤ C₀ * Real.exp (2 * |ν| * |θ|) := by
  obtain ⟨ρ₀, hρ₀⟩ := hsol.surjective_uhCharMap hJ h0 hθ ρ
  have hev := hsol.eval_uhCharMap hJ h0 hθ ρ₀
  rw [hρ₀] at hev
  have h1 := congrArg Prod.fst hev
  have h2 := congrArg (fun p ↦ p.2.1) hev
  have h3 := congrArg (fun p ↦ p.2.2) hev
  dsimp only at h1 h2 h3
  rw [h1, h2, h3]
  have hen := uhEnergy_le_exp (B₀ := B₀) (ν := ν) ordConnected_univ (mem_univ 0) (mem_univ θ)
    (fun s _ ↦ (hasDerivAt_uhCharState B₀ ν (V₁₀ ρ₀) (V₂₀ ρ₀) (E₀ ρ₀) s).1.hasDerivWithinAt)
    (fun s _ ↦ (hasDerivAt_uhCharState B₀ ν (V₁₀ ρ₀) (V₂₀ ρ₀) (E₀ ρ₀) s).2.1.hasDerivWithinAt)
    (fun s _ ↦ (hasDerivAt_uhCharState B₀ ν (V₁₀ ρ₀) (V₂₀ ρ₀) (E₀ ρ₀) s).2.2.hasDerivWithinAt)
  simp only [uhCharState_zero, sub_zero] at hen
  exact hen.trans (mul_le_mul_of_nonneg_right (hE₀ ρ₀) (Real.exp_pos _).le)

/-- Monotone Eulerian energy bound for nonnegative damping `ν ≥ 0` and forward time `θ ≥ 0`. -/
theorem uhEnergy_le_of_isUpperHybridSolOn_nonneg {B₀ ν C₀ : ℝ} (hν : 0 ≤ ν) {J : Set ℝ}
    {V₁₀ V₂₀ E₀ : ℝ → ℝ} {V₁ V₂ E : ℝ → ℝ → ℝ}
    (hsol : IsUpperHybridSolOn B₀ ν J V₁₀ V₂₀ E₀ V₁ V₂ E)
    (hJ : J.OrdConnected) (h0 : 0 ∈ J)
    (hE₀ : ∀ ρ₀, uhEnergy (V₁₀ ρ₀) (V₂₀ ρ₀) (E₀ ρ₀) ≤ C₀)
    {θ : ℝ} (hθ : θ ∈ J) (hθ0 : 0 ≤ θ) (ρ : ℝ) :
    uhEnergy (V₁ θ ρ) (V₂ θ ρ) (E θ ρ) ≤ C₀ := by
  obtain ⟨ρ₀, hρ₀⟩ := hsol.surjective_uhCharMap hJ h0 hθ ρ
  have hev := hsol.eval_uhCharMap hJ h0 hθ ρ₀
  rw [hρ₀] at hev
  have h1 := congrArg Prod.fst hev
  have h2 := congrArg (fun p ↦ p.2.1) hev
  have h3 := congrArg (fun p ↦ p.2.2) hev
  dsimp only at h1 h2 h3
  rw [h1, h2, h3]
  have hen := uhEnergy_le_of_nu_nonneg (B₀ := B₀) hν ordConnected_univ (mem_univ 0) (mem_univ θ)
    hθ0
    (fun s _ ↦ (hasDerivAt_uhCharState B₀ ν (V₁₀ ρ₀) (V₂₀ ρ₀) (E₀ ρ₀) s).1.hasDerivWithinAt)
    (fun s _ ↦ (hasDerivAt_uhCharState B₀ ν (V₁₀ ρ₀) (V₂₀ ρ₀) (E₀ ρ₀) s).2.1.hasDerivWithinAt)
    (fun s _ ↦ (hasDerivAt_uhCharState B₀ ν (V₁₀ ρ₀) (V₂₀ ρ₀) (E₀ ρ₀) s).2.2.hasDerivWithinAt)
  simp only [uhCharState_zero] at hen
  exact hen.trans (hE₀ ρ₀)

end BoundedDataAndEnergy

end Papers.arxiv_2111_07826
