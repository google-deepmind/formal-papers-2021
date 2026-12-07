module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ewa M. Bednarczuk, Krzysztof W. Leśniewski,
   Krzysztof E. Rutkowski, "Abadie condition for infinite programming problems under Relaxed
   Constant Rank Constraint Qualification Plus", arXiv:2112.07460v5,
   https://arxiv.org/abs/2112.07460. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2112_07460.ConstantRank

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Nat.Pairing
import TauCeti.Analysis.Normed.Module.Dual.Adjoint
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.Basic

/-!
# Counterexample Witnesses for Section 4 and Section 6 (`arXiv:2112.07460v5`,
`README.md#formalization-notes`)

1. **Unshrunk neighborhood `V(x₀)` in Remark 4.4 (L1224–1244), Lemma 4.1 (L1261–1309), and
   Proposition 4.4 (L1523–1556) (`README.md#formalization-notes` Item 1)**:
   `unshrunkMap : ℝ² → ℓ^2(ℕ, ℝ)` satisfies
   `HoldsCRCPlus` at `0` on `unshrunkNbd = {x | x_0 < 1}` (`J₁ = J₂ = {0}`), yet at `x_* = !₂[0, 1]`
   the kernel rotates to `E₁ = (ker Df(0))ᗮ`, refuting Eq. (4.3), Eq. (4.5), and Eq. (4.12) unless
   `V(x₀)` is shrunk around `x₀`.
2. **Uncomplemented kernel on a reflexive Banach space in Corollary 4.3 (L1207–1222) and
   Remark 6.2 (L2011–2040) (`README.md#formalization-notes` Item 2)**: `RadSpace` is reflexive and
   `radMap : RadSpace
   →L[ℝ] ℓ^2(ℕ, ℝ)` satisfies `HoldsCRC`, closed range in `Y(ℕ)`, and shrinking, boundedly-complete,
   and Besselian qualifiers, yet `HasSubsetDualSection`, `HoldsCRCPlus`, `HoldsRCRCQPlus`, and
   kernel complementation all fail.
-/

@[expose] public section

namespace Papers.arxiv_2112_07460

noncomputable section

open Filter Function Set Topology
open scoped ENNReal InnerProductSpace NNReal NormedSpace.SeriesCoeffSpace Topology lp

/-- Canonical coordinate Schauder basis of `ℓ^2(ℕ, ℝ)`. -/
def lpTwoBasis : SchauderBasis ℝ ℓ^2(ℕ, ℝ) :=
  (lp.unconditionalBasis (ι := ℕ) (𝕜 := ℝ) (p := 2) (by norm_num)).toSchauderBasis

@[simp]
theorem lpTwoBasis_apply (i : ℕ) : lpTwoBasis i = lp.single (E := fun _ : ℕ ↦ ℝ) 2 i 1 := by
  change (lp.unconditionalBasis (ι := ℕ) (𝕜 := ℝ) (p := 2) (by norm_num)).toSchauderBasis i = _
  rw [UnconditionalSchauderBasis.coe_toSchauderBasis, lp.unconditionalBasis_apply]

@[simp]
theorem lpTwoBasis_coord_apply (i : ℕ) (y : ℓ^2(ℕ, ℝ)) : lpTwoBasis.coord i y = y i := by
  change (lp.unconditionalBasis (ι := ℕ) (𝕜 := ℝ) (p := 2) (by norm_num)).toSchauderBasis.coord i y
    = _
  rw [UnconditionalSchauderBasis.toSchauderBasis_coord, lp.unconditionalBasis_coord,
    lp.evalCLM_apply]

theorem isBesselian_lpTwoBasis : lpTwoBasis.IsBesselian := SchauderBasis.isBesselian_lp_two
theorem isHilbertian_lpTwoBasis : lpTwoBasis.IsHilbertian := SchauderBasis.isHilbertian_lp_two

/-! ### 1. Suite 1: Unshrunk Neighborhood Counterexample (Remark 4.4, Lemma 4.1, Prop. 4.4) -/

section UnshrunkNeighborhood

/-- Smooth scalar coordinate `f_0(x_0, x_1) = x_0 (1 - x_1) + (1 / 2) x_1^2` on `ℝ²`. -/
def unshrunkCoord0 (x : EuclideanSpace ℝ (Fin 2)) : ℝ := x 0 * (1 - x 1) + (1 / 2 : ℝ) * x 1 ^ 2

/-- Smooth map `f : ℝ² → ℓ^2(ℕ, ℝ)` given by `f(x) = f_0(x) b_0` (`J₁ = J₂ = {0}`). -/
def unshrunkMap (x : EuclideanSpace ℝ (Fin 2)) : ℓ^2(ℕ, ℝ) := unshrunkCoord0 x • lpTwoBasis 0

/-- Fréchet derivative `(1 - x_1) dx_0 + (-x_0 + x_1) dx_1` of `unshrunkCoord0` at `x`. -/
def unshrunkDeriv0 (x : EuclideanSpace ℝ (Fin 2)) : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) :=
  (1 - x 1) • EuclideanSpace.proj 0 + (-x 0 + x 1) • EuclideanSpace.proj 1

/-- Open convex neighborhood `{x ∈ ℝ² | x_0 < 1}` of `0` excluding `!₂[1, 1]`. -/
def unshrunkNbd : Set (EuclideanSpace ℝ (Fin 2)) := {x | x 0 < 1}

/-- Point `x_* = !₂[0, 1] ∈ unshrunkNbd` where `Df_0(x_*)` rotates from `dx_0` to `dx_1`. -/
def unshrunkPoint : EuclideanSpace ℝ (Fin 2) := !₂[0, 1]

/-- Canonical Riesz/Hilbert complement `E₁ = ℝ ∙ e_0 = (ker Df(0))ᗮ` at `x₀ = 0`. -/
def unshrunkE1 : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := ℝ ∙ EuclideanSpace.single 0 (1 : ℝ)

/-- Kernel `E₂ = ker Df(0) = {x | x_0 = 0}` at `x₀ = 0`. -/
def unshrunkE2 : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) :=
  LinearMap.ker (fderiv ℝ unshrunkMap 0).toLinearMap

@[simp]
theorem unshrunkDeriv0_apply (x v : EuclideanSpace ℝ (Fin 2)) :
    unshrunkDeriv0 x v = (1 - x 1) * v 0 + (-x 0 + x 1) * v 1 := by simp [unshrunkDeriv0]

theorem contDiff_unshrunkMap : ContDiff ℝ ⊤ unshrunkMap := by
  have hp0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff (n := ⊤)
  have hp1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff (n := ⊤)
  exact ((hp0.mul (contDiff_const.sub hp1)).add (contDiff_const.mul (hp1.pow 2))).smul
    contDiff_const

theorem unshrunkMap_mem_closedBasisSpan (x : EuclideanSpace ℝ (Fin 2)) :
    unshrunkMap x ∈ closedBasisSpan lpTwoBasis {0} := by
  rw [mem_closedBasisSpan_iff]; intro i hi
  simp [unshrunkMap, lp.single_apply, Pi.single_eq_of_ne (by simpa using hi : i ≠ 0)]

@[simp]
theorem coordConstraint_unshrunkMap_zero :
    coordConstraint lpTwoBasis unshrunkMap 0 = unshrunkCoord0 := by
  ext x; simp [unshrunkMap, lp.single_apply]

theorem hasFDerivAt_unshrunkCoord0 (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt unshrunkCoord0 (unshrunkDeriv0 x) x := by
  have hp0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt (x := x)
  have hp1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt (x := x)
  refine ((hp0.mul ((hasFDerivAt_const (1 : ℝ) x).sub hp1)).add
    ((hp1.pow 2).const_mul (1 / 2 : ℝ))).congr_fderiv ?_
  ext v; simp [unshrunkDeriv0_apply]; ring

@[simp]
theorem fderiv_unshrunkCoord0 (x : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ unshrunkCoord0 x = unshrunkDeriv0 x := (hasFDerivAt_unshrunkCoord0 x).fderiv

@[simp]
theorem fderiv_unshrunkMap (x : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ unshrunkMap x = (unshrunkDeriv0 x).smulRight (lpTwoBasis 0) :=
  ((hasFDerivAt_unshrunkCoord0 x).smul_const (lpTwoBasis 0)).fderiv

private lemma closedFamilySpan_singleton_eq {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (w : ℕ → Z) : closedFamilySpan w {0} = Submodule.span ℝ {w 0} := by
  change (Submodule.span ℝ (w '' ({0} : Set ℕ))).topologicalClosure = Submodule.span ℝ {w 0}
  rw [image_singleton]
  have _ : FiniteDimensional ℝ (Submodule.span ℝ {w 0}) :=
    FiniteDimensional.span_of_finite ℝ (finite_singleton (w 0))
  exact (Submodule.span ℝ {w 0}).isClosed_of_finiteDimensional.submodule_topologicalClosure_eq

private def singletonSpanCLE {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
    (w : ℕ → Z) (hw : w 0 ≠ 0) : ℝ ≃L[ℝ] closedFamilySpan w {0} := by
  let _ : CompleteSpace (closedFamilySpan w {0}) :=
    (isClosed_closedFamilySpan w {0}).completeSpace_coe
  let L : ℝ →L[ℝ] closedFamilySpan w {0} :=
    (ContinuousLinearMap.id ℝ ℝ).smulRight ⟨w 0, mem_closedFamilySpan_of_mem w (mem_singleton 0)⟩
  refine ContinuousLinearEquiv.ofBijective L
    (LinearMap.ker_eq_bot.mpr fun a b h ↦
      smul_left_injective ℝ hw (by simpa [L] using congrArg Subtype.val h))
    (LinearMap.range_eq_top.mpr fun z ↦ ?_)
  have hz : z.1 ∈ Submodule.span ℝ {w 0} := by rw [← closedFamilySpan_singleton_eq]; exact z.2
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hz
  exact ⟨c, Subtype.ext (by simpa [L] using hc)⟩

/-- `HoldsCRCPlus` holds for `unshrunkMap` at `x₀ = 0` on `unshrunkNbd` with `J₁ = J₂ = {0}`. -/
theorem holdsCRCPlus_unshrunkMap :
    HoldsCRCPlus lpTwoBasis (coordConstraint lpTwoBasis unshrunkMap) {0} 0 unshrunkNbd {0} := by
  rw [holdsCRCPlus_iff_holdsCRC_of_finite _ _ (finite_singleton 0)]
  let g := coordConstraint lpTwoBasis unshrunkMap
  let i₀ : ({0} : Set ℕ) := ⟨0, mem_singleton 0⟩
  have hV : unshrunkNbd ∈ 𝓝 (0 : EuclideanSpace ℝ (Fin 2)) :=
    (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous continuous_const).mem_nhds
      (by simp)
  have hw : ∀ x ∈ unshrunkNbd, fderiv ℝ (g 0) x ≠ 0 := fun x hx h0 ↦ by
    have hg0 : unshrunkDeriv0 x = 0 := by simpa [g] using h0
    have h1 : 1 - x 1 = 0 := by simpa using congrArg (fun φ ↦ φ (EuclideanSpace.single 0 1)) hg0
    have h2 : -x 0 + x 1 = 0 := by simpa using congrArg (fun φ ↦ φ (EuclideanSpace.single 1 1)) hg0
    linarith [show x 0 < 1 from hx]
  let e₀ := singletonSpanCLE (fun i ↦ fderiv ℝ (g i) 0) (hw 0 (mem_of_mem_nhds hV))
  refine ⟨hV, Subset.rfl, fun x hx ↦ ⟨fun i hi ↦ mem_closedFamilySpan_of_mem _ hi, fun z ↦ ?_⟩,
    fun x hx ↦ ?_⟩
  · have hsum1 : ∀ a : ({0} : Set ℕ) → ℝ,
        ∑ i : ({0} : Set ℕ), a i • fderiv ℝ (g i.1) x = a i₀ • fderiv ℝ (g 0) x := fun a ↦
      Finset.sum_eq_single i₀ (fun j _ hj ↦ False.elim (hj (Subtype.ext j.2)))
        fun h ↦ False.elim (h (Finset.mem_univ _))
    have hz : z.1 ∈ Submodule.span ℝ {fderiv ℝ (g 0) x} := by
      rw [← closedFamilySpan_singleton_eq (fun i ↦ fderiv ℝ (g i) x)]; exact z.2
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hz
    refine ⟨fun _ ↦ c, ?_, fun a ha ↦ ?_⟩
    · dsimp only; rw [hasSum_zeroExtend_of_finite, hsum1]; exact hc
    · dsimp only at ha; rw [hasSum_zeroExtend_of_finite, hsum1] at ha
      ext j; rw [show j = i₀ from Subtype.ext j.2]
      exact smul_left_injective ℝ (hw x hx) (ha.trans hc.symm)
  · let ex := singletonSpanCLE (fun i ↦ fderiv ℝ (g i) x) (hw x hx)
    refine ⟨ex.symm.trans e₀, fun i ↦ ?_⟩
    have hi : i = i₀ := Subtype.ext i.2; subst hi
    have hex1 : ex 1 = ⟨fderiv ℝ (g 0) x, mem_closedFamilySpan_of_mem _ (mem_singleton 0)⟩ :=
      Subtype.ext (one_smul ℝ _)
    have he₀1 : e₀ 1 = ⟨fderiv ℝ (g 0) 0, mem_closedFamilySpan_of_mem _ (mem_singleton 0)⟩ :=
      Subtype.ext (one_smul ℝ _)
    change (e₀ (ex.symm ⟨fderiv ℝ (g 0) x, _⟩) : StrongDual ℝ (EuclideanSpace ℝ (Fin 2))) = _
    rw [← hex1, ex.symm_apply_apply, he₀1]

theorem holdsCRC_unshrunkMap :
    HoldsCRC (coordConstraint lpTwoBasis unshrunkMap) {0} 0 unshrunkNbd {0} :=
  holdsCRCPlus_unshrunkMap.1

theorem mem_ker_fderiv_unshrunkMap_iff (x v : EuclideanSpace ℝ (Fin 2)) :
    v ∈ LinearMap.ker (fderiv ℝ unshrunkMap x).toLinearMap ↔ unshrunkDeriv0 x v = 0 := by
  rw [LinearMap.mem_ker, fderiv_unshrunkMap]
  exact smul_eq_zero_iff_left (lpTwoBasis.linearIndependent.ne_zero 0)

/-- `unshrunkE1 = ℝ ∙ e_0` is the Hilbert complement of `unshrunkE2 = ker Df(0)`. -/
theorem isCompl_unshrunkE1_unshrunkE2 :
    IsCompl unshrunkE1 unshrunkE2 ∧
      fderiv ℝ (coordConstraint lpTwoBasis unshrunkMap 0) 0 (EuclideanSpace.single 0 1) = 1 := by
  refine ⟨⟨?_, ?_⟩, by simp⟩
  · rw [disjoint_iff]; ext v; simp only [Submodule.mem_inf, Submodule.mem_bot]
    refine ⟨fun ⟨hv1, hv2⟩ ↦ ?_, fun h ↦ h ▸ ⟨Submodule.zero_mem _, Submodule.zero_mem _⟩⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv1
    simp [show c = 0 by simpa using (mem_ker_fderiv_unshrunkMap_iff 0 _).mp hv2]
  · rw [codisjoint_iff, eq_top_iff]; intro v _
    rw [show v = v 0 • EuclideanSpace.single 0 1 + v 1 • EuclideanSpace.single 1 1 by
      ext i; fin_cases i <;> simp]
    refine Submodule.add_mem_sup (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)) ?_
    rw [unshrunkE2, mem_ker_fderiv_unshrunkMap_iff]; simp

/-- **Counterexample to Remark 4.4 (`arXiv:2112.07460v5`, Eq. 4.3 `\label{eq:ker}`, L1224–1244)**:
At `x_* = !₂[0, 1] ∈ unshrunkNbd`, `ker Df(x_*) = unshrunkE1 ≠ ker Df(0)` and
`¬ IsCompl unshrunkE1 (ker Df(x_*))`. -/
theorem unshrunkMap_ker_ne_at_unshrunkPoint :
    unshrunkPoint ∈ unshrunkNbd ∧
      LinearMap.ker (fderiv ℝ unshrunkMap unshrunkPoint).toLinearMap = unshrunkE1 ∧
      LinearMap.ker (fderiv ℝ unshrunkMap unshrunkPoint).toLinearMap ≠
        LinearMap.ker (fderiv ℝ unshrunkMap 0).toLinearMap ∧
      ¬ IsCompl unshrunkE1 (LinearMap.ker (fderiv ℝ unshrunkMap unshrunkPoint).toLinearMap) := by
  have hker : LinearMap.ker (fderiv ℝ unshrunkMap unshrunkPoint).toLinearMap = unshrunkE1 := by
    ext v; rw [mem_ker_fderiv_unshrunkMap_iff, unshrunkE1, Submodule.mem_span_singleton]
    simp only [unshrunkDeriv0_apply, unshrunkPoint, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, sub_self, zero_mul, neg_zero, zero_add, one_mul]
    refine ⟨fun hv1 ↦ ⟨v 0, by ext i; fin_cases i <;> simp [hv1]⟩, by rintro ⟨c, rfl⟩; simp⟩
  refine ⟨by simp [unshrunkNbd, unshrunkPoint], hker, fun heq ↦ ?_, ?_⟩
  · have hmem : EuclideanSpace.single 0 (1 : ℝ) ∈
        LinearMap.ker (fderiv ℝ unshrunkMap 0).toLinearMap :=
      heq ▸ hker.symm ▸ Submodule.mem_span_singleton_self _
    rw [mem_ker_fderiv_unshrunkMap_iff] at hmem; simp at hmem
  · rw [hker]; intro hcompl
    have hmem : EuclideanSpace.single 0 (1 : ℝ) ∈ (⊥ : Submodule ℝ (EuclideanSpace ℝ (Fin 2))) :=
      (show unshrunkE1 = ⊥ by simpa using hcompl.inf_eq_bot) ▸ Submodule.mem_span_singleton_self _
    rw [Submodule.mem_bot] at hmem
    have h10 : (1 : ℝ) = 0 := by simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hmem
    norm_num at h10

/-- **Counterexample to Lemma 4.1 (`arXiv:2112.07460v5`, Eq. 4.5 `\label{coeficients}`, L1261–1309)
on unshrunk `V(x₀)`**: no `d₀ ∈ E` (`Df_0(0) d₀ = 1`) and `x`-independent `β : E → ℝ` satisfy
`Df_0(x) e = β(e) b_0*(Df(x) d₀)` across `unshrunkNbd`. -/
theorem unshrunkMap_not_exists_x_independent_coeff :
    ¬ ∃ (d₀ : EuclideanSpace ℝ (Fin 2)) (β : EuclideanSpace ℝ (Fin 2) → ℝ),
      fderiv ℝ (coordConstraint lpTwoBasis unshrunkMap 0) 0 d₀ = 1 ∧
      ∀ x ∈ unshrunkNbd, ∀ e : EuclideanSpace ℝ (Fin 2),
        fderiv ℝ (coordConstraint lpTwoBasis unshrunkMap 0) x e =
          β e * lpTwoBasis.coord 0 (fderiv ℝ unshrunkMap x d₀) := by
  rintro ⟨d₀, β, hd₀, hformula⟩
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have hβ0 : β e₁ = 0 := by
    simpa [e₁, show d₀ 0 = 1 by simpa using hd₀, lp.single_apply] using
      (hformula 0 (by simp [unshrunkNbd]) e₁).symm
  have h_pt := hformula unshrunkPoint (by simp [unshrunkNbd, unshrunkPoint]) e₁
  have h1 : fderiv ℝ (coordConstraint lpTwoBasis unshrunkMap 0) unshrunkPoint e₁ = 1 := by
    simp [e₁, unshrunkPoint]
  linarith [by rw [hβ0, zero_mul] at h_pt; exact h_pt]

/-- **Counterexample to Proposition 4.4 (`arXiv:2112.07460v5`, Eq. 4.12 `\label{isomorphism}`,
L1523–1556) on unshrunk `V(x₀)`**: at `x_* = !₂[0, 1] ∈ unshrunkNbd`, `(Df(x_*))|_{unshrunkE1}` and
`(Df_0(x_*))|_{unshrunkE1}` vanish identically and fail to be injective. -/
theorem unshrunkMap_not_injective_restrict_unshrunkE1 :
    unshrunkPoint ∈ unshrunkNbd ∧
      ¬ Injective ((fderiv ℝ unshrunkMap unshrunkPoint).comp unshrunkE1.subtypeL) ∧
      ¬ Injective ((fderiv ℝ (coordConstraint lpTwoBasis unshrunkMap 0) unshrunkPoint).comp
        unshrunkE1.subtypeL) := by
  let u : unshrunkE1 := ⟨EuclideanSpace.single 0 1, Submodule.mem_span_singleton_self _⟩
  have hu_ne : u ≠ 0 := fun h ↦ by
    have h10 : (1 : ℝ) = 0 := by
      simpa [u] using congrArg (fun v : unshrunkE1 ↦ (v : EuclideanSpace ℝ (Fin 2)) 0) h
    norm_num at h10
  have h0_coord : fderiv ℝ (coordConstraint lpTwoBasis unshrunkMap 0) unshrunkPoint u.1 = 0 := by
    simp [u, unshrunkPoint]
  refine ⟨by simp [unshrunkNbd, unshrunkPoint], fun hinj ↦ hu_ne (hinj ?_),
    fun hinj ↦ hu_ne (hinj ?_)⟩
  · change fderiv ℝ unshrunkMap unshrunkPoint u.1 = fderiv ℝ unshrunkMap unshrunkPoint 0
    simp [show unshrunkDeriv0 unshrunkPoint u.1 = 0 by simpa using h0_coord]
  · change fderiv ℝ (coordConstraint lpTwoBasis unshrunkMap 0) unshrunkPoint u.1 =
      fderiv ℝ (coordConstraint lpTwoBasis unshrunkMap 0) unshrunkPoint 0
    rw [map_zero, h0_coord]

end UnshrunkNeighborhood

/-! ### 2. Suite 2: Reflexive Banach Space Counterexample (Corollary 4.3 & Remark 6.2) -/

section ReflexiveUncomplemented

/-- Boolean hypercube `{0, 1}^{n + 1}` indexing the `n`-th finite-dimensional `ℓ^∞` block. -/
abbrev RadCube (n : ℕ) : Type := Fin (n + 1) → Bool

/-- `n`-th block `ℓ^∞({0, 1}^{n + 1}, ℝ)` of dimension `2^{n + 1}`. -/
abbrev RadBlock (n : ℕ) : Type := PiLp ⊤ (fun _ : RadCube n ↦ ℝ)

/-- Reflexive Banach space `E = (⨁_{n ∈ ℕ} ℓ^∞({0, 1}^{n + 1}))_{ℓ^2}`. -/
abbrev RadSpace : Type := lp RadBlock 2

private abbrev RadDualSpace : Type := lp (fun n : ℕ ↦ StrongDual ℝ (RadBlock n)) 2

private lemma exists_norm_le_one_dual {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    (v : B) : ∃ f : StrongDual ℝ B, ‖f‖ ≤ 1 ∧ f v = ‖v‖ := by
  by_cases hv : v = 0
  · subst hv; exact ⟨0, by norm_num, by simp⟩
  · obtain ⟨f, hfn, hfv⟩ := exists_dual_vector ℝ v (norm_ne_zero_iff.mpr hv)
    exact ⟨f, hfn.le, hfv⟩

private lemma sq_le_of_le_mul_sqrt {A C : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C) (h : A ≤ C * √A) :
    A ≤ C ^ 2 := by
  have hsq : √A ^ 2 = A := Real.sq_sqrt hA
  rcases eq_or_lt_of_le (Real.sqrt_nonneg A) with hs0 | hpos <;> nlinarith

private lemma memℓp_two_of_dual_witness {M N : ℕ → Type*}
    [∀ n, NormedAddCommGroup (M n)]
    [∀ n, NormedAddCommGroup (N n)] [∀ n, NormedSpace ℝ (N n)]
    (x : ∀ n, M n) (u : ∀ n, N n) (hu : ∀ n, ‖u n‖ ≤ 1) (Φ : StrongDual ℝ (lp N 2))
    (hpair : ∀ n, Φ (lp.single 2 n (‖x n‖ • u n)) = ‖x n‖ ^ 2) : Memℓp x 2 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  refine summable_of_sum_le (fun _ ↦ sq_nonneg _) (c := ‖Φ‖ ^ 2) fun s ↦ ?_
  let z : lp N 2 := ∑ n ∈ s, lp.single 2 n (‖x n‖ • u n)
  have hz_sq : ‖z‖ ^ 2 ≤ ∑ n ∈ s, ‖x n‖ ^ 2 := by
    rw [lp.norm_sum_single_sq]; refine Finset.sum_le_sum fun n _ ↦ ?_
    rw [norm_smul, Real.norm_of_nonneg (norm_nonneg _), mul_pow]
    exact mul_le_of_le_one_right (sq_nonneg _) (by nlinarith [norm_nonneg (u n), hu n])
  apply sq_le_of_le_mul_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (norm_nonneg Φ)
  have hΦz : ∑ n ∈ s, ‖x n‖ ^ 2 = Φ z := by
    dsimp [z]; rw [map_sum]; exact (Finset.sum_congr rfl fun n _ ↦ hpair n).symm
  exact hΦz.trans_le <| (le_abs_self _).trans <| (Φ.le_opNorm z).trans <|
    mul_le_mul_of_nonneg_left
      ((Real.le_sqrt (norm_nonneg z) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).mpr hz_sq)
      (norm_nonneg Φ)

private lemma summable_radPair (ψ : RadDualSpace) (e : RadSpace) :
    Summable (fun n : ℕ ↦ ‖ψ n‖ * ‖e n‖) ∧ ∑' n : ℕ, ‖ψ n‖ * ‖e n‖ ≤ ‖ψ‖ * ‖e‖ := by
  have hfin : ∀ s : Finset ℕ, ∑ n ∈ s, ‖ψ n‖ * ‖e n‖ ≤ ‖ψ‖ * ‖e‖ := fun s ↦ by
    have hψs : √(∑ n ∈ s, ‖ψ n‖ ^ 2) ≤ ‖ψ‖ := Real.sqrt_le_iff.mpr ⟨norm_nonneg _,
      by simpa [Real.rpow_two] using lp.sum_rpow_le_norm_rpow (p := 2) (by norm_num) ψ s⟩
    have hes : √(∑ n ∈ s, ‖e n‖ ^ 2) ≤ ‖e‖ := Real.sqrt_le_iff.mpr ⟨norm_nonneg _,
      by simpa [Real.rpow_two] using lp.sum_rpow_le_norm_rpow (p := 2) (by norm_num) e s⟩
    exact (Real.sum_mul_le_sqrt_mul_sqrt s _ _).trans
      (mul_le_mul hψs hes (Real.sqrt_nonneg _) (norm_nonneg _))
  have hsum := summable_of_sum_le (fun _ ↦ by positivity) hfin
  exact ⟨hsum, hsum.tsum_le_of_sum_le hfin⟩

private def radPairEvalCLM (ψ : RadDualSpace) : StrongDual ℝ RadSpace :=
  LinearMap.mkContinuous
    { toFun := fun e ↦ ∑' n : ℕ, ψ n (e n)
      map_add' := fun e₁ e₂ ↦ by
        have h1 := (summable_radPair ψ e₁).1.of_norm_bounded fun n ↦ (ψ n).le_opNorm (e₁ n)
        have h2 := (summable_radPair ψ e₂).1.of_norm_bounded fun n ↦ (ψ n).le_opNorm (e₂ n)
        simp only [lp.coeFn_add, Pi.add_apply, map_add]; exact h1.tsum_add h2
      map_smul' := fun _ _ ↦ by
        simp [lp.coeFn_smul, Pi.smul_apply, map_smul, smul_eq_mul, tsum_mul_left] }
    ‖ψ‖ fun e ↦ by
      have ⟨hsum, hle⟩ := summable_radPair ψ e
      have hv := hsum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ (ψ n).le_opNorm (e n)
      exact (norm_tsum_le_tsum_norm hv).trans
        ((hv.tsum_le_tsum (fun n ↦ (ψ n).le_opNorm _) hsum).trans hle)

private def radPairCLM : RadDualSpace →L[ℝ] StrongDual ℝ RadSpace :=
  LinearMap.mkContinuous
    { toFun := radPairEvalCLM
      map_add' := fun ψ₁ ψ₂ ↦ by
        ext e
        exact ((summable_radPair ψ₁ e).1.of_norm_bounded fun n ↦ (ψ₁ n).le_opNorm (e n)).tsum_add
          ((summable_radPair ψ₂ e).1.of_norm_bounded fun n ↦ (ψ₂ n).le_opNorm (e n))
      map_smul' := fun _ _ ↦ by ext e; exact tsum_mul_left }
    1 fun ψ ↦ by
      rw [one_mul]; exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg ψ) fun e ↦
        (radPairEvalCLM ψ).le_opNorm e |>.trans (mul_le_mul_of_nonneg_right
          (LinearMap.mkContinuous_norm_le _ (norm_nonneg ψ) _) (norm_nonneg e))

private lemma surjective_radPairCLM : Surjective radPairCLM := fun φ ↦ by
  let ψ : ∀ n, StrongDual ℝ (RadBlock n) :=
    fun n ↦ φ.comp (lp.singleContinuousLinearMap ℝ RadBlock 2 n)
  have hex : ∀ n, ∃ u : RadBlock n, ‖u‖ ≤ 1 ∧ ψ n u = ‖ψ n‖ := fun n ↦ by
    have _ : FiniteDimensional ℝ (RadBlock n) :=
      Module.Finite.of_basis (PiLp.basisFun ⊤ ℝ (RadCube n))
    obtain ⟨Ψ, hΨn, hΨv⟩ := exists_norm_le_one_dual (ψ n)
    obtain ⟨u, hu⟩ := TauCeti.surjective_inclusionInDoubleDual_of_finiteDimensional Ψ
    have hli : ‖NormedSpace.inclusionInDoubleDual ℝ (RadBlock n) u‖ = ‖u‖ :=
      (NormedSpace.inclusionInDoubleDualLi ℝ (E := RadBlock n)).norm_map u
    have hval : ψ n u = ‖ψ n‖ := by
      have h1 := congrArg (fun F : StrongDual ℝ (StrongDual ℝ (RadBlock n)) ↦ F (ψ n)) hu
      simpa [NormedSpace.dual_def, hΨv] using h1
    exact ⟨u, by linarith [hu ▸ hli], hval⟩
  choose u hu_norm hu_val using hex
  have hmem : Memℓp ψ 2 := memℓp_two_of_dual_witness ψ u hu_norm φ fun n ↦ by
    change ψ n (‖ψ n‖ • u n) = ‖ψ n‖ ^ 2; rw [map_smul, hu_val n, smul_eq_mul, sq]
  refine ⟨⟨ψ, hmem⟩, lp.ext_continuousLinearMap (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) fun n ↦ ?_⟩
  ext v; change ∑' m : ℕ, ψ m (lp.single 2 n v m) = ψ n v
  rw [tsum_eq_single n]; · simp [lp.single_apply]
  · intro m hmn; simp [lp.single_apply, Pi.single_eq_of_ne hmn]

/-- `RadSpace` (`(⨁_{n ∈ ℕ} ℓ^∞({0, 1}^{n + 1}))_{ℓ^2}`) is a reflexive Banach space. -/
theorem radSpace_surjective_inclusionInDoubleDual :
    Surjective (NormedSpace.inclusionInDoubleDual ℝ RadSpace) := fun Φ ↦ by
  let Φ' : StrongDual ℝ RadDualSpace := Φ.comp radPairCLM
  have hex : ∀ n, ∃ x : RadBlock n, NormedSpace.inclusionInDoubleDual ℝ (RadBlock n) x =
      Φ'.comp (lp.singleContinuousLinearMap ℝ _ 2 n) := fun n ↦ by
    have _ : FiniteDimensional ℝ (RadBlock n) :=
      Module.Finite.of_basis (PiLp.basisFun ⊤ ℝ (RadCube n))
    exact TauCeti.surjective_inclusionInDoubleDual_of_finiteDimensional _
  choose x hx using hex
  choose η hη_norm hη_val using fun n ↦ exists_norm_le_one_dual (x n)
  have hmem : Memℓp x 2 := memℓp_two_of_dual_witness x η hη_norm Φ' fun n ↦ by
    have hn := congrArg (fun Ψ : StrongDual ℝ (StrongDual ℝ (RadBlock n)) ↦ Ψ (‖x n‖ • η n)) (hx n)
    change (Φ'.comp (lp.singleContinuousLinearMap ℝ _ 2 n)) (‖x n‖ • η n) = ‖x n‖ ^ 2
    rw [← hn, NormedSpace.dual_def, smul_apply, hη_val n, smul_eq_mul, sq]
  refine ⟨⟨x, hmem⟩, ?_⟩
  have hcomp : (NormedSpace.inclusionInDoubleDual ℝ RadSpace ⟨x, hmem⟩).comp radPairCLM = Φ' := by
    refine lp.ext_continuousLinearMap (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) fun n ↦ ?_
    ext f
    have hn := congrArg (fun Ψ : StrongDual ℝ (StrongDual ℝ (RadBlock n)) ↦ Ψ f) (hx n)
    change ∑' m : ℕ, (lp.single (E := fun m ↦ StrongDual ℝ (RadBlock m)) 2 n f m) (x m) =
      (Φ'.comp (lp.singleContinuousLinearMap ℝ _ 2 n)) f
    rw [← hn, NormedSpace.dual_def, tsum_eq_single n]
    · simp [lp.single_apply]
    · intro m hmn; simp [lp.single_apply, Pi.single_eq_of_ne hmn]
  ext φ; obtain ⟨ψ, rfl⟩ := surjective_radPairCLM φ
  exact congrArg (fun Ψ : StrongDual ℝ RadDualSpace ↦ Ψ ψ) hcomp

/-- Bijection `(Σ n : ℕ, Fin (n + 1)) ≃ ℕ` enumerating block-coordinate pairs. -/
def radIdxEquiv : (Σ n : ℕ, Fin (n + 1)) ≃ ℕ :=
  Classical.choice ⟨Equiv.trans
    { toFun := fun p ↦ (p.1 - p.2.1, p.2.1)
      invFun := fun q ↦ ⟨q.1 + q.2, ⟨q.2, by omega⟩⟩
      left_inv := fun ⟨n, ⟨k, _⟩⟩ ↦ by
        dsimp; generalize hm : n - k = m; have hmn : m + k = n := by omega
        subst hmn; rfl
      right_inv := fun ⟨a, b⟩ ↦ by ext <;> dsimp; omega }
    Nat.pairEquiv⟩

/-- Rademacher sign `r_k(q) ∈ {-1, 1}` on `Fin m → Bool`. -/
def radSign {m : ℕ} (k : Fin m) (q : Fin m → Bool) : ℝ := if q k then 1 else -1

lemma avg_const_boolPi (m : ℕ) (r : ℝ) : (2 : ℝ)⁻¹ ^ m * ∑ _q : Fin m → Bool, r = r := by
  have hc : (Fintype.card (Fin m → Bool) : ℝ) = (2 : ℝ) ^ m := by simp
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hc, ← mul_assoc, ← mul_pow,
    inv_mul_cancel₀ (two_ne_zero : (2 : ℝ) ≠ 0), one_pow, one_mul]

private def radLin {m : ℕ} (c : Fin m → ℝ) (q : Fin m → Bool) : ℝ :=
  ∑ k : Fin m, c k * radSign k q

private lemma sum_cube_succ {m : ℕ} (F : (Fin (m + 1) → Bool) → ℝ) :
    ∑ q : Fin (m + 1) → Bool, F q =
      ∑ q' : Fin m → Bool, (F (Fin.cons true q') + F (Fin.cons false q')) := by
  rw [← (Fin.consEquiv (fun _ : Fin (m + 1) ↦ Bool)).sum_comp, Fintype.sum_prod_type,
    Finset.sum_comm]
  exact Finset.sum_congr rfl fun q' _ ↦ Fintype.sum_bool fun b ↦ F (Fin.cons b q')

private lemma avg_radLin_sq {m : ℕ} (c : Fin m → ℝ) :
    (2 : ℝ)⁻¹ ^ m * ∑ q : Fin m → Bool, (radLin c q) ^ 2 = ∑ k : Fin m, (c k) ^ 2 := by
  induction m with
  | zero => simp [radLin]
  | succ m ih =>
    rw [sum_cube_succ, Fin.sum_univ_succ]
    have h2 : ∀ q' : Fin m → Bool,
        (radLin c (Fin.cons true q')) ^ 2 + (radLin c (Fin.cons false q')) ^ 2 =
          2 * ((c 0) ^ 2 + (radLin (fun k ↦ c k.succ) q') ^ 2) := fun _ ↦ by
      simp only [radLin, radSign, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
        Bool.false_eq_true, ↓reduceIte]; ring
    simp_rw [h2, ← Finset.mul_sum, Finset.sum_add_distrib]
    rw [show (2 : ℝ)⁻¹ ^ (m + 1) * (2 * (∑ _q' : Fin m → Bool, (c 0) ^ 2 +
        ∑ q' : Fin m → Bool, (radLin (fun k ↦ c k.succ) q') ^ 2)) =
        (2 : ℝ)⁻¹ ^ m * ∑ _q' : Fin m → Bool, (c 0) ^ 2 +
          (2 : ℝ)⁻¹ ^ m * ∑ q' : Fin m → Bool, (radLin (fun k ↦ c k.succ) q') ^ 2 by
      rw [pow_succ']; ring, avg_const_boolPi, ih (fun k ↦ c k.succ)]

private lemma avg_radLin_pow_four_le {m : ℕ} (c : Fin m → ℝ) :
    (2 : ℝ)⁻¹ ^ m * ∑ q : Fin m → Bool, (radLin c q) ^ 4 ≤ 3 * (∑ k : Fin m, (c k) ^ 2) ^ 2 := by
  induction m with
  | zero => simp [radLin]
  | succ m ih =>
    rw [sum_cube_succ, Fin.sum_univ_succ]
    let c' : Fin m → ℝ := fun k ↦ c k.succ
    have h4 : ∀ q' : Fin m → Bool,
        (radLin c (Fin.cons true q')) ^ 4 + (radLin c (Fin.cons false q')) ^ 4 =
          2 * ((c 0) ^ 4 + 6 * (c 0) ^ 2 * (radLin c' q') ^ 2 + (radLin c' q') ^ 4) := fun _ ↦ by
      simp only [radLin, radSign, c', Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
        Bool.false_eq_true, ↓reduceIte]; ring
    simp_rw [h4, ← Finset.mul_sum, Finset.sum_add_distrib]
    rw [show (2 : ℝ)⁻¹ ^ (m + 1) * (2 * ((∑ _q' : Fin m → Bool, (c 0) ^ 4 +
        ∑ q' : Fin m → Bool, 6 * (c 0) ^ 2 * (radLin c' q') ^ 2) +
          ∑ q' : Fin m → Bool, (radLin c' q') ^ 4)) =
        (2 : ℝ)⁻¹ ^ m * ∑ _q' : Fin m → Bool, (c 0) ^ 4 +
          6 * (c 0) ^ 2 * ((2 : ℝ)⁻¹ ^ m * ∑ q' : Fin m → Bool, (radLin c' q') ^ 2) +
          (2 : ℝ)⁻¹ ^ m * ∑ q' : Fin m → Bool, (radLin c' q') ^ 4 by
      rw [pow_succ', ← Finset.mul_sum]; ring, avg_const_boolPi, avg_radLin_sq c']
    nlinarith [ih c', sq_nonneg ((c 0) ^ 2)]

private lemma khintchine_radCube_lower {n : ℕ} (c : Fin (n + 1) → ℝ) :
    (9 / 16 : ℝ) * √(∑ k : Fin (n + 1), (c k) ^ 2) ≤
      (2 : ℝ)⁻¹ ^ (n + 1) * ∑ q : RadCube n, |radLin c q| := by
  set A : ℝ := √(∑ k, (c k) ^ 2)
  set E1 : ℝ := (2 : ℝ)⁻¹ ^ (n + 1) * ∑ q : RadCube n, |radLin c q|
  have hA : 0 ≤ A := Real.sqrt_nonneg _
  have hA_sq : A ^ 2 = ∑ k, (c k) ^ 2 := Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  rcases eq_or_lt_of_le hA with hA0 | hA_pos
  · rw [← hA0, mul_zero]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  · have hpoly : ∀ q : RadCube n, A ^ 2 * (radLin c q) ^ 2 ≤
        (4 / 3 : ℝ) * A ^ 3 * |radLin c q| + (1 / 12 : ℝ) * (radLin c q) ^ 4 := fun q ↦ by
      have ht2 : |radLin c q| ^ 2 = (radLin c q) ^ 2 := sq_abs _
      have ht4 : |radLin c q| ^ 4 = (radLin c q) ^ 4 := by
        linear_combination (|radLin c q| ^ 2 + (radLin c q) ^ 2) * ht2
      have h4A : 0 ≤ |radLin c q| + 4 * A := by positivity
      nlinarith [mul_nonneg (abs_nonneg (radLin c q))
        (mul_nonneg (sq_nonneg (|radLin c q| - 2 * A)) h4A)]
    have hsum := mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun q (_ : q ∈ Finset.univ) ↦ hpoly q)
      (by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ (n + 1))
    have hLHS : (2 : ℝ)⁻¹ ^ (n + 1) * ∑ q, A ^ 2 * (radLin c q) ^ 2 = A ^ 4 := by
      rw [← Finset.mul_sum, ← mul_left_comm, avg_radLin_sq c, ← hA_sq]; ring
    have h4 := avg_radLin_pow_four_le c; rw [← hA_sq] at h4
    have hRHS : (2 : ℝ)⁻¹ ^ (n + 1) *
        ∑ q, ((4 / 3 : ℝ) * A ^ 3 * |radLin c q| + (1 / 12 : ℝ) * (radLin c q) ^ 4) ≤
        (4 / 3 : ℝ) * A ^ 3 * E1 + (1 / 4 : ℝ) * A ^ 4 := by
      rw [Finset.sum_add_distrib, mul_add, ← Finset.mul_sum, ← Finset.mul_sum]
      rw [show (2 : ℝ)⁻¹ ^ (n + 1) * ((4 / 3 : ℝ) * A ^ 3 * ∑ q, |radLin c q|) =
          (4 / 3 : ℝ) * A ^ 3 * E1 by ring,
        show (2 : ℝ)⁻¹ ^ (n + 1) * ((1 / 12 : ℝ) * ∑ q, (radLin c q) ^ 4) =
          (1 / 12 : ℝ) * ((2 : ℝ)⁻¹ ^ (n + 1) * ∑ q, (radLin c q) ^ 4) by ring]
      nlinarith
    exact le_of_mul_le_mul_left (a := A ^ 3) (by linarith [hLHS ▸ hsum.trans hRHS])
      (pow_pos hA_pos 3)

/-- Normalized Rademacher linear functional on `RadBlock n`. -/
def radFunc (n : ℕ) (k : Fin (n + 1)) : StrongDual ℝ (RadBlock n) :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ (2 : ℝ)⁻¹ ^ (n + 1) * ∑ q : RadCube n, radSign k q * u q
      map_add' := fun u v ↦ by simp [PiLp.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun r u ↦ by
        simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring }
    1 fun u ↦ by
      change |(2 : ℝ)⁻¹ ^ (n + 1) * ∑ q : RadCube n, radSign k q * u q| ≤ 1 * ‖u‖
      rw [one_mul, abs_mul, abs_of_nonneg (by positivity)]
      have hterm : ∀ q : RadCube n, |radSign k q * u q| ≤ ‖u‖ := fun q ↦ by
        rw [abs_mul, show |radSign k q| = 1 by unfold radSign; split_ifs <;> norm_num, one_mul,
          ← Real.norm_eq_abs]
        exact PiLp.norm_apply_le u q
      exact (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun q _ ↦ hterm q)) (by positivity)).trans_eq
          (avg_const_boolPi (n + 1) ‖u‖)

theorem radFunc_apply (n : ℕ) (k : Fin (n + 1)) (u : RadBlock n) :
    radFunc n k u = (2 : ℝ)⁻¹ ^ (n + 1) * ∑ q : RadCube n, radSign k q * u q := rfl

private lemma bessel_radFunc {n : ℕ} (u : RadBlock n) :
    ∑ k : Fin (n + 1), (radFunc n k u) ^ 2 ≤ ‖u‖ ^ 2 := by
  let r : Fin (n + 1) → ℝ := fun k ↦ radFunc n k u
  have hnonneg : 0 ≤ (2 : ℝ)⁻¹ ^ (n + 1) * ∑ q : RadCube n, (u q - radLin r q) ^ 2 :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hexp : (2 : ℝ)⁻¹ ^ (n + 1) * ∑ q : RadCube n, (u q - radLin r q) ^ 2 =
      ((2 : ℝ)⁻¹ ^ (n + 1) * ∑ q : RadCube n, (u q) ^ 2) - ∑ k, (r k) ^ 2 := by
    have hsq : ∀ q : RadCube n, (u q - radLin r q) ^ 2 =
        (u q) ^ 2 - 2 * (u q * radLin r q) + (radLin r q) ^ 2 := fun _ ↦ by ring
    simp_rw [hsq, Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_add, mul_sub, avg_radLin_sq r]
    have hcross : (2 : ℝ)⁻¹ ^ (n + 1) * ∑ q : RadCube n, 2 * (u q * radLin r q) =
        2 * ∑ k, (r k) ^ 2 := by
      have h1 : ∀ q : RadCube n, 2 * (u q * radLin r q) =
          ∑ k, 2 * r k * (radSign k q * u q) := fun q ↦ by
        simp only [radLin, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      simp_rw [h1]; rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum]
      rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      linear_combination 2 * r k * (radFunc_apply n k u).symm
    rw [hcross]; ring
  have hu_le : (2 : ℝ)⁻¹ ^ (n + 1) * ∑ q : RadCube n, (u q) ^ 2 ≤ ‖u‖ ^ 2 :=
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun q _ ↦ by
      have h1 : |u q| ≤ ‖u‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le u q
      nlinarith [abs_nonneg (u q), sq_abs (u q)]) (by positivity)).trans_eq
      (avg_const_boolPi (n + 1) (‖u‖ ^ 2))
  linarith

private lemma exists_unit_radBlock_khintchine {n : ℕ} (c : Fin (n + 1) → ℝ) :
    ∃ u : RadBlock n, ‖u‖ ≤ 1 ∧
      (9 / 16 : ℝ) * √(∑ k : Fin (n + 1), (c k) ^ 2) ≤ ∑ k : Fin (n + 1), c k * radFunc n k u := by
  let f : RadCube n → ℝ := fun q ↦ if 0 ≤ radLin c q then 1 else -1
  let u : RadBlock n := WithLp.toLp ⊤ f
  have hu_norm : ‖u‖ ≤ 1 := by
    rw [PiLp.norm_toLp]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun q ↦ by dsimp [f]; split_ifs <;> norm_num
  refine ⟨u, hu_norm, (khintchine_radCube_lower c).trans_eq ?_⟩
  simp_rw [radFunc_apply, ← mul_assoc, mul_comm (c _), mul_assoc, ← Finset.mul_sum]
  congr 1; simp_rw [Finset.mul_sum]; conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  have hfq : radLin c q * u q = |radLin c q| := by
    change radLin c q * f q = |radLin c q|; dsimp [f]
    split_ifs with h
    · rw [mul_one, abs_of_nonneg h]
    · rw [mul_neg_one, abs_of_neg (lt_of_not_ge h)]
  rw [← hfq]; simp only [radLin, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- `i`-th coordinate continuous linear functional of `radMap` on `RadSpace`. -/
def radCoordCLM (i : ℕ) : StrongDual ℝ RadSpace :=
  (radFunc (radIdxEquiv.symm i).1 (radIdxEquiv.symm i).2).comp
    (lp.evalCLM ℝ RadBlock 2 (radIdxEquiv.symm i).1)

@[simp]
theorem radCoordCLM_apply (i : ℕ) (e : RadSpace) :
    radCoordCLM i e =
      radFunc (radIdxEquiv.symm i).1 (radIdxEquiv.symm i).2 (e (radIdxEquiv.symm i).1) := rfl

private lemma summable_sigma_le {F : ∀ n : ℕ, Fin (n + 1) → ℝ} {B : ℝ}
    (hnn : ∀ n k, 0 ≤ F n k)
    (hM_le : ∀ M : Finset ℕ, ∑ n ∈ M, ∑ k : Fin (n + 1), F n k ≤ B) :
    Summable (fun p : Σ n : ℕ, Fin (n + 1) ↦ F p.1 p.2) ∧
      (∑' p : Σ n : ℕ, Fin (n + 1), F p.1 p.2) ≤ B := by
  have hfin : ∀ s : Finset (Σ n : ℕ, Fin (n + 1)), ∑ p ∈ s, F p.1 p.2 ≤ B := fun s ↦ by
    let M : Finset ℕ := s.image Sigma.fst
    have hsub : s ⊆ M.sigma (fun _ ↦ Finset.univ) := fun p hp ↦
      Finset.mem_sigma.mpr ⟨Finset.mem_image_of_mem _ hp, Finset.mem_univ _⟩
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ ↦ hnn p.1 p.2).trans
      ((Finset.sum_sigma M (fun n : ℕ ↦ (Finset.univ : Finset (Fin (n + 1))))
        (fun p ↦ F p.1 p.2)).trans_le (hM_le M))
  have hsum := summable_of_sum_le (fun p : Σ n : ℕ, Fin (n + 1) ↦ hnn p.1 p.2) hfin
  exact ⟨hsum, hsum.tsum_le_of_sum_le hfin⟩

lemma summable_radCoordCLM_sq (e : RadSpace) :
    Memℓp (fun i : ℕ ↦ radCoordCLM i e) 2 ∧ ∑' i : ℕ, (radCoordCLM i e) ^ 2 ≤ ‖e‖ ^ 2 := by
  obtain ⟨hsum_p, htsum_p⟩ := summable_sigma_le (F := fun n k ↦ (radFunc n k (e n)) ^ 2)
    (B := ‖e‖ ^ 2) (fun _ _ ↦ sq_nonneg _) fun M ↦
      (Finset.sum_le_sum fun n _ ↦ bessel_radFunc (e n)).trans (by
        simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
          lp.sum_rpow_le_norm_rpow (p := 2) (by norm_num) e M)
  have hcongr : ∀ p : Σ n : ℕ, Fin (n + 1),
      (radCoordCLM (radIdxEquiv p) e) ^ 2 = (radFunc p.1 p.2 (e p.1)) ^ 2 := fun p ↦ by
    rw [radCoordCLM_apply, Equiv.symm_apply_apply]
  have hsum_i : Summable (fun i : ℕ ↦ (radCoordCLM i e) ^ 2) :=
    radIdxEquiv.summable_iff.mp (hsum_p.congr fun p ↦ (hcongr p).symm)
  have hmem : Memℓp (fun i : ℕ ↦ radCoordCLM i e) 2 := by
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] using hsum_i
  refine ⟨hmem, ?_⟩
  rw [← radIdxEquiv.tsum_eq (fun i : ℕ ↦ (radCoordCLM i e) ^ 2)]
  exact (tsum_congr hcongr).trans_le htsum_p

/-- Continuous linear Rademacher map `radMap : RadSpace →L[ℝ] ℓ^2(ℕ, ℝ)` with `‖radMap‖ ≤ 1`. -/
def radMap : RadSpace →L[ℝ] ℓ^2(ℕ, ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun e ↦ ⟨fun i ↦ radCoordCLM i e, (summable_radCoordCLM_sq e).1⟩
      map_add' := fun _ _ ↦ by ext i; exact map_add (radCoordCLM i) _ _
      map_smul' := fun _ _ ↦ by ext i; exact map_smul (radCoordCLM i) _ _ }
    1 fun e ↦ by
      rw [one_mul]
      refine lp.norm_le_of_tsum_le (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) (norm_nonneg e) ?_
      change ∑' i : ℕ, ‖radCoordCLM i e‖ ^ (2 : ℝ≥0∞).toReal ≤ ‖e‖ ^ (2 : ℝ≥0∞).toReal
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] using
        (summable_radCoordCLM_sq e).2

@[simp]
theorem radMap_apply (e : RadSpace) (i : ℕ) : radMap e i = radCoordCLM i e := rfl

@[simp]
theorem coordConstraint_radMap (i : ℕ) :
    coordConstraint lpTwoBasis radMap i = radCoordCLM i := by ext e; simp

theorem fderiv_coordConstraint_radMap (i : ℕ) (x : RadSpace) :
    fderiv ℝ (coordConstraint lpTwoBasis radMap i) x = radCoordCLM i := by
  rw [coordConstraint_radMap]; exact (radCoordCLM i).fderiv

theorem contDiff_radMap : ContDiff ℝ ⊤ radMap := radMap.contDiff

/-- Dual synthesis operator `ℓ^2(ℕ, ℝ) →L[ℝ] StrongDual ℝ RadSpace` sending `α ↦ ⟪α, radMap ·⟫`. -/
def radAdjointCLM : ℓ^2(ℕ, ℝ) →L[ℝ] StrongDual ℝ RadSpace :=
  (ContinuousLinearMap.precomp ℝ radMap).comp
    (InnerProductSpace.toDual ℝ ℓ^2(ℕ, ℝ)).toLinearIsometry.toContinuousLinearMap

@[simp]
theorem radAdjointCLM_apply (α : ℓ^2(ℕ, ℝ)) (e : RadSpace) :
    radAdjointCLM α e = ⟪α, radMap e⟫_ℝ := rfl

theorem radAdjointCLM_basis (i : ℕ) : radAdjointCLM (lpTwoBasis i) = radCoordCLM i := by
  ext e; rw [radAdjointCLM_apply, lpTwoBasis_apply, lp.inner_single_left]; simp

private lemma radAdjointCLM_apply_single (α : ℓ^2(ℕ, ℝ)) (n : ℕ) (u : RadBlock n) :
    radAdjointCLM α (lp.single 2 n u) =
      ∑ k : Fin (n + 1), α (radIdxEquiv ⟨n, k⟩) * radFunc n k u := by
  rw [radAdjointCLM_apply, lp.inner_eq_tsum]
  let emb : Fin (n + 1) ↪ ℕ := ⟨fun k ↦ radIdxEquiv ⟨n, k⟩,
    fun _ _ h ↦ eq_of_heq (Sigma.mk.inj (radIdxEquiv.injective h)).2⟩
  rw [tsum_eq_sum (s := Finset.univ.map emb), Finset.sum_map]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    change radMap (lp.single 2 n u) (radIdxEquiv ⟨n, k⟩) * α (radIdxEquiv ⟨n, k⟩) = _
    rw [radMap_apply, radCoordCLM_apply, Equiv.symm_apply_apply]; simp [lp.single_apply, mul_comm]
  · intro i hi
    rcases hp : radIdxEquiv.symm i with ⟨m, k⟩
    have hnm : n ≠ m := by
      rintro rfl
      exact hi (Finset.mem_map.mpr ⟨k, Finset.mem_univ k,
        (congrArg radIdxEquiv hp.symm).trans (radIdxEquiv.apply_symm_apply i)⟩)
    simp [radMap_apply, radCoordCLM_apply, hp, lp.single_apply, hnm]

/-- Khintchine lower bound `(9 / 16) ‖α‖ ≤ ‖radAdjointCLM α‖` on `ℓ^2(ℕ, ℝ)`. -/
theorem norm_radAdjointCLM_ge (α : ℓ^2(ℕ, ℝ)) : (9 / 16 : ℝ) * ‖α‖ ≤ ‖radAdjointCLM α‖ := by
  have hfin : ∀ s : Finset (Σ n : ℕ, Fin (n + 1)),
      (9 / 16 : ℝ) ^ 2 * ∑ p ∈ s, (α (radIdxEquiv p)) ^ 2 ≤ ‖radAdjointCLM α‖ ^ 2 := fun s ↦ by
    let M : Finset ℕ := s.image Sigma.fst
    have hsub : s ⊆ M.sigma (fun _ ↦ Finset.univ) := fun p hp ↦
      Finset.mem_sigma.mpr ⟨Finset.mem_image_of_mem _ hp, Finset.mem_univ _⟩
    let c : ∀ n : ℕ, Fin (n + 1) → ℝ := fun n k ↦ α (radIdxEquiv ⟨n, k⟩)
    choose u hu_norm hu_val using fun n ↦ exists_unit_radBlock_khintchine (c n)
    let b : ℕ → ℝ := fun n ↦ √(∑ k : Fin (n + 1), (c n k) ^ 2)
    let e : RadSpace := ∑ n ∈ M, lp.single 2 n (b n • u n)
    let S : ℝ := ∑ n ∈ M, (b n) ^ 2
    have he_sq : ‖e‖ ^ 2 ≤ S := by
      rw [lp.norm_sum_single_sq]; refine Finset.sum_le_sum fun n _ ↦ ?_
      rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow]
      exact mul_le_of_le_one_right (sq_nonneg _) (by nlinarith [norm_nonneg (u n), hu_norm n])
    have hTe : (9 / 16 : ℝ) * S ≤ radAdjointCLM α e := by
      have hmap : radAdjointCLM α e =
          ∑ n ∈ M, b n * ∑ k : Fin (n + 1), c n k * radFunc n k (u n) := by
        simp only [e, map_sum]; refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [lp.single_smul, map_smul, smul_eq_mul, radAdjointCLM_apply_single]
      rw [hmap, show (9 / 16 : ℝ) * S = ∑ n ∈ M, b n * ((9 / 16 : ℝ) * b n) by
        dsimp [S]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
      exact Finset.sum_le_sum fun n _ ↦ mul_le_mul_of_nonneg_left (hu_val n) (Real.sqrt_nonneg _)
    have hS_nonneg : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hS_bound : S ≤ (16 / 9 * ‖radAdjointCLM α‖) * √S := by
      have h1 : (9 / 16 : ℝ) * S ≤ ‖radAdjointCLM α‖ * √S :=
        hTe.trans <| (le_abs_self _).trans <| ((radAdjointCLM α).le_opNorm e).trans <|
          mul_le_mul_of_nonneg_left ((Real.le_sqrt (norm_nonneg e) hS_nonneg).mpr he_sq)
            (norm_nonneg _)
      linarith
    have hS_le := sq_le_of_le_mul_sqrt hS_nonneg (by positivity) hS_bound
    have hs_le : ∑ p ∈ s, (α (radIdxEquiv p)) ^ 2 ≤ S := by
      dsimp [S]
      rw [Finset.sum_congr rfl fun n _ ↦ Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ sq_nonneg _).trans_eq
        (Finset.sum_sigma M (fun _ ↦ Finset.univ) (fun p ↦ (α (radIdxEquiv p)) ^ 2))
    nlinarith [hs_le]
  have hsum_p : Summable (fun p : Σ n : ℕ, Fin (n + 1) ↦ (α (radIdxEquiv p)) ^ 2) :=
    (radIdxEquiv.summable_iff (f := fun i : ℕ ↦ (α i) ^ 2)).mpr
      (by simpa using isBesselian_lpTwoBasis α)
  have htsum_le : (9 / 16 : ℝ) ^ 2 * ‖α‖ ^ 2 ≤ ‖radAdjointCLM α‖ ^ 2 := by
    have hnorm_sq : ‖α‖ ^ 2 = ∑' p : Σ n : ℕ, Fin (n + 1), (α (radIdxEquiv p)) ^ 2 := by
      rw [radIdxEquiv.tsum_eq (fun i : ℕ ↦ (α i) ^ 2)]
      simpa [Real.rpow_two, Real.norm_eq_abs, sq_abs] using
        lp.norm_rpow_eq_tsum (p := 2) (by norm_num) α
    rw [hnorm_sq, ← tsum_mul_left]
    exact (hsum_p.mul_left _).tsum_le_of_sum_le fun s ↦ by rw [← Finset.mul_sum]; exact hfin s
  nlinarith [norm_nonneg α, norm_nonneg (radAdjointCLM α)]

/-- `radMap : RadSpace →L[ℝ] ℓ^2(ℕ, ℝ)` is surjective. -/
theorem surjective_radMap : Surjective radMap := by
  refine ContinuousLinearMap.surjective_of_norm_le_norm_comp radMap (K := (16 / 9 : ℝ≥0)) fun g ↦ ?_
  let riesz := InnerProductSpace.toDual ℝ ℓ^2(ℕ, ℝ)
  let α : ℓ^2(ℕ, ℝ) := riesz.symm g
  have hcomp : g.comp radMap = radAdjointCLM α := by
    ext e; change g (radMap e) = (riesz α) (radMap e); rw [riesz.apply_symm_apply]
  rw [(riesz.symm.norm_map g).symm, hcomp]
  have hge := norm_radAdjointCLM_ge α; simp only [NNReal.coe_div, NNReal.coe_ofNat]; linarith

/-- Closed dual span `X₁ = spanc{Dg_i(0) | i ∈ ℕ} ≤ StrongDual ℝ RadSpace`. -/
def radDualSpan : Submodule ℝ (StrongDual ℝ RadSpace) :=
  closedFamilySpan (fun i ↦ fderiv ℝ (coordConstraint lpTwoBasis radMap i) 0) Set.univ

private lemma radDualSpan_eq : radDualSpan = closedFamilySpan radCoordCLM Set.univ := by
  simp [radDualSpan]

private def radDualEquiv : ℓ^2(ℕ, ℝ) ≃L[ℝ] radDualSpan := by
  let _ : CompleteSpace radDualSpan := (isClosed_closedFamilySpan _ _).completeSpace_coe
  have hmem_range : ∀ α : ℓ^2(ℕ, ℝ), radAdjointCLM α ∈ radDualSpan := fun α ↦ by
    rw [radDualSpan_eq]
    refine mem_closure_of_tendsto ((radAdjointCLM.continuous.tendsto α).comp
      (lpTwoBasis.tendsto_proj α)) (Eventually.of_forall fun N ↦ ?_)
    simp only [Function.comp_apply, lpTwoBasis.proj_apply, map_sum, map_smul, radAdjointCLM_basis]
    exact Submodule.sum_mem _ fun i _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, mem_univ i, rfl⟩)
  let T : ℓ^2(ℕ, ℝ) →L[ℝ] radDualSpan := radAdjointCLM.codRestrict radDualSpan hmem_range
  have hanti : AntilipschitzWith (16 / 9 : ℝ≥0) radAdjointCLM :=
    AddMonoidHomClass.antilipschitz_of_bound radAdjointCLM fun α ↦ by
      have h := norm_radAdjointCLM_ge α; simp only [NNReal.coe_div, NNReal.coe_ofNat]; linarith
  have hclosed_R : IsClosed (LinearMap.range radAdjointCLM.toLinearMap :
      Set (StrongDual ℝ RadSpace)) :=
    (hanti.isUniformInducing radAdjointCLM.uniformContinuous).isComplete_range.isClosed
  refine ContinuousLinearEquiv.ofBijective T
    (LinearMap.ker_eq_bot.mpr fun α₁ α₂ h ↦ ?_) (LinearMap.range_eq_top.mpr fun u ↦ ?_)
  · have hval : radAdjointCLM α₁ = radAdjointCLM α₂ := congrArg Subtype.val h
    have h0 : ‖radAdjointCLM (α₁ - α₂)‖ = 0 := by simp [map_sub, hval]
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm
      (by linarith [norm_radAdjointCLM_ge (α₁ - α₂)]) (norm_nonneg _)))
  · have hsub : radDualSpan ≤ LinearMap.range radAdjointCLM.toLinearMap := by
      rw [radDualSpan_eq]; refine Submodule.topologicalClosure_minimal _ ?_ hclosed_R
      rw [Submodule.span_le]; rintro _ ⟨i, -, rfl⟩; exact ⟨lpTwoBasis i, radAdjointCLM_basis i⟩
    obtain ⟨α, hα⟩ := hsub u.2; exact ⟨α, Subtype.ext hα⟩

private lemma radDualEquiv_coe (α : ℓ^2(ℕ, ℝ)) :
    (radDualEquiv α : StrongDual ℝ RadSpace) = radAdjointCLM α := rfl

private def radDualSchauderBasis : SchauderBasis ℝ radDualSpan where
  basis k := radDualEquiv (lpTwoBasis k)
  coord k := (lpTwoBasis.coord k).comp radDualEquiv.symm.toContinuousLinearMap
  ortho i j := by
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      radDualEquiv.symm_apply_apply]
    exact lpTwoBasis.ortho i j
  expansion z := by
    simpa only [ContinuousLinearEquiv.coe_coe, radDualEquiv.apply_symm_apply, map_smul,
      ContinuousLinearMap.comp_apply] using
      radDualEquiv.toContinuousLinearMap.hasSum (lpTwoBasis.expansion (radDualEquiv.symm z))

/-- `(Dg_i(0))_{i ∈ ℕ}` forms a subset Schauder basis of `radDualSpan`. -/
theorem isSubsetBasis_radMap :
    IsSubsetBasis (fun i ↦ fderiv ℝ (coordConstraint lpTwoBasis radMap i) 0) Set.univ
      radDualSpan :=
  isSubsetBasis_of_schauderBasis (fun _ hi ↦ mem_closedFamilySpan_of_mem _ hi)
    strictMono_id range_id radDualSchauderBasis fun k ↦ by
      dsimp only [id]; change (radDualEquiv (lpTwoBasis k) : StrongDual ℝ RadSpace) = _
      rw [radDualEquiv_coe, radAdjointCLM_basis, fderiv_coordConstraint_radMap]

/-- `HoldsCRC` holds globally on `Set.univ` for `radMap` with `J₁ = J₂ = Set.univ`. -/
theorem holdsCRC_radMap :
    HoldsCRC (coordConstraint lpTwoBasis radMap) Set.univ 0 Set.univ Set.univ := by
  have hconst : ∀ x : RadSpace,
      (fun i ↦ fderiv ℝ (coordConstraint lpTwoBasis radMap i) x) =
        (fun i ↦ fderiv ℝ (coordConstraint lpTwoBasis radMap i) 0) := fun x ↦ by ext i e; simp
  refine ⟨Filter.univ_mem, Subset.rfl, fun x _ ↦ hconst x ▸ isSubsetBasis_radMap, fun x _ ↦ ?_⟩
  let heq := hconst x
  refine ⟨{ toLinearEquiv := LinearEquiv.ofEq _ _ (congrArg (closedFamilySpan · Set.univ) heq)
            continuous_toFun := continuous_id.subtype_map fun _ h ↦ heq ▸ h
            continuous_invFun := continuous_id.subtype_map fun _ h ↦ heq.symm ▸ h }, fun i ↦ ?_⟩
  change fderiv ℝ (coordConstraint lpTwoBasis radMap i.1) x =
    fderiv ℝ (coordConstraint lpTwoBasis radMap i.1) 0
  simp

/-- Condition 3 of `CRC+` and Remark 6.2 holds for `radMap` at `0` with `J₂ = Set.univ`. -/
theorem radMap_closed_coeff_range :
    ∃ hmem : ∀ e : RadSpace, ∃ y : ℓ^2(ℕ, ℝ),
        HasSum (fun n ↦ zeroExtend Set.univ
          (fun i : (Set.univ : Set ℕ) ↦
            fderiv ℝ (coordConstraint lpTwoBasis radMap i.1) 0 e) n • lpTwoBasis n) y
          (SummationFilter.conditional ℕ),
      IsClosed (range fun e : RadSpace ↦
        (⟨fun i : (Set.univ : Set ℕ) ↦ fderiv ℝ (coordConstraint lpTwoBasis radMap i.1) 0 e,
          hmem e⟩ : SubsetSeriesCoeffSpace (lpTwoBasis : ℕ → ℓ^2(ℕ, ℝ)) Set.univ)) := by
  refine ⟨fun e ↦ ⟨radMap e, (lpTwoBasis.expansion (radMap e)).congr_fun fun n ↦ by simp⟩, ?_⟩
  have hsurj : Surjective (fun e : RadSpace ↦
      (⟨fun i : (Set.univ : Set ℕ) ↦ fderiv ℝ (coordConstraint lpTwoBasis radMap i.1) 0 e,
        ⟨radMap e, (lpTwoBasis.expansion (radMap e)).congr_fun fun n ↦ by simp⟩⟩ :
          SubsetSeriesCoeffSpace (lpTwoBasis : ℕ → ℓ^2(ℕ, ℝ)) Set.univ)) := fun c ↦ by
    obtain ⟨y, hy⟩ := c.summable_cond; obtain ⟨e, rfl⟩ := surjective_radMap y
    refine ⟨e, ?_⟩; ext i
    have hc_eq := lpTwoBasis.coord_eq_of_hasSum hy i.1
    rw [zeroExtend_of_mem c i.2, lpTwoBasis_coord_apply] at hc_eq; simpa using hc_eq
  rw [hsurj.range_eq]; exact isClosed_univ

/-- Conditions 4 and 5 of `CRC+` (shrinking, boundedly-complete, and Besselian qualifiers) hold
for `(Dg_i(0))_{i ∈ ℕ}` on `radDualSpan`. -/
theorem radMap_subsetBasis_qualifiers :
    ∃ hB₀ : IsSubsetBasis (fun i ↦ fderiv ℝ (coordConstraint lpTwoBasis radMap i) 0) Set.univ
        radDualSpan,
      IsSubsetShrinking hB₀ (isClosed_closedFamilySpan _ Set.univ) ∧
        IsSubsetBoundedlyComplete hB₀ (isClosed_closedFamilySpan _ Set.univ) ∧
        IsSubsetBesselian hB₀ (isClosed_closedFamilySpan _ Set.univ) := by
  have hRefl_X₁ : Surjective (NormedSpace.inclusionInDoubleDual ℝ radDualSpan) :=
    radDualSpan.surjective_inclusionInDoubleDual (isClosed_closedFamilySpan _ Set.univ)
      (TauCeti.surjective_inclusionInDoubleDual_strongDual
        radSpace_surjective_inclusionInDoubleDual)
  obtain ⟨hShrink, hBC⟩ :=
    (isSubsetBasis_radMap.reflexive_iff (isClosed_closedFamilySpan _ Set.univ)).mp hRefl_X₁
  refine ⟨isSubsetBasis_radMap, hShrink, hBC, fun z ↦ ?_⟩
  let α : ℓ^2(ℕ, ℝ) := radDualEquiv.symm z
  let a : ↥(Set.univ : Set ℕ) → ℝ := fun i ↦ lpTwoBasis.coord i.1 α
  have hsum : HasSum (fun n ↦ zeroExtend Set.univ a n •
      fderiv ℝ (coordConstraint lpTwoBasis radMap n) 0)
      (z : StrongDual ℝ RadSpace) (SummationFilter.conditional ℕ) := by
    have hexp := radDualEquiv.toContinuousLinearMap.hasSum (lpTwoBasis.expansion α)
    rw [ContinuousLinearEquiv.coe_coe, radDualEquiv.apply_symm_apply] at hexp
    simp only [HasSum, SummationFilter.conditional_filter_eq_map_range, tendsto_map'_iff,
      Function.comp_def] at hexp ⊢
    refine (tendsto_subtype_rng.mp hexp).congr fun N ↦ ?_
    rw [Submodule.coe_sum]; refine Finset.sum_congr rfl fun n _ ↦ ?_
    refine (radDualEquiv_coe _).trans ?_
    rw [map_smul, radAdjointCLM_basis, zeroExtend_of_mem a (mem_univ n),
      fderiv_coordConstraint_radMap]
  exact ((Equiv.Set.univ ℕ).summable_iff.mpr (isBesselian_lpTwoBasis α)).congr fun i ↦
    congrArg (· ^ 2)
      (isSubsetBasis_radMap.coord_eq_of_hasSum (isClosed_closedFamilySpan _ Set.univ) hsum i).symm

/-- `radMap` admits no continuous linear right inverse `S : ℓ^2(ℕ, ℝ) →L[ℝ] RadSpace`. -/
theorem not_exists_clm_rightInverse_radMap :
    ¬ ∃ S : ℓ^2(ℕ, ℝ) →L[ℝ] RadSpace, ∀ y : ℓ^2(ℕ, ℝ), radMap (S y) = y := by
  rintro ⟨S, hS⟩
  let N : ℕ := Nat.ceil (‖S‖ ^ 2)
  let yVec : RadCube N → ℓ^2(ℕ, ℝ) :=
    fun q ↦ ∑ k : Fin (N + 1), radSign k q • lpTwoBasis (radIdxEquiv ⟨N, k⟩)
  have hy_norm : ∀ q : RadCube N, ‖yVec q‖ ≤ √((N : ℝ) + 1) := fun q ↦ by
    have hsq : ‖yVec q‖ ^ 2 = (N : ℝ) + 1 := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [yVec, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right,
        lpTwoBasis_apply, lp.inner_single_left]
      have hdiag : ∀ k : Fin (N + 1),
          ∑ j : Fin (N + 1), radSign k q * (radSign j q *
            ⟪(1 : ℝ), (lp.single (E := fun _ : ℕ ↦ ℝ) 2 (radIdxEquiv ⟨N, k⟩) 1)
              (radIdxEquiv ⟨N, j⟩)⟫_ℝ) = 1 := fun k ↦ by
        rw [Finset.sum_eq_single k]
        · have hrs : radSign k q * radSign k q = 1 := by unfold radSign; split_ifs <;> norm_num
          simp [lp.single_apply, hrs]
        · intro j _ hjk
          have hne : radIdxEquiv ⟨N, j⟩ ≠ radIdxEquiv ⟨N, k⟩ := fun h ↦
            hjk (eq_of_heq (Sigma.mk.inj (radIdxEquiv.injective h)).2)
          simp [lp.single_apply, Pi.single_eq_of_ne hne]
        · intro hk; exact False.elim (hk (Finset.mem_univ k))
      exact (Finset.sum_congr rfl fun k _ ↦ hdiag k).trans (by simp)
    exact (Real.le_sqrt (norm_nonneg _) (by positivity)).mpr hsq.le
  have hpt : ∀ q : RadCube N, (S (yVec q) N) q ≤ ‖S‖ * √((N : ℝ) + 1) := fun q ↦
    (le_abs_self _).trans <| (PiLp.norm_apply_le (S (yVec q) N) q).trans <|
      (lp.norm_apply_le_norm (by norm_num) (S (yVec q)) N).trans <|
      (S.le_opNorm (yVec q)).trans (mul_le_mul_of_nonneg_left (hy_norm q) (norm_nonneg S))
  have havg_upper : (2 : ℝ)⁻¹ ^ (N + 1) * ∑ q : RadCube N, (S (yVec q) N) q ≤
      ‖S‖ * √((N : ℝ) + 1) :=
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun q _ ↦ hpt q) (by positivity)).trans_eq
      (avg_const_boolPi (N + 1) (‖S‖ * √((N : ℝ) + 1)))
  have havg_eq : (2 : ℝ)⁻¹ ^ (N + 1) * ∑ q : RadCube N, (S (yVec q) N) q = (N : ℝ) + 1 := by
    have hlin : ∀ q : RadCube N, (S (yVec q) N) q =
        ∑ k : Fin (N + 1), radSign k q * (S (lpTwoBasis (radIdxEquiv ⟨N, k⟩)) N q) := fun q ↦ by
      let ev : ℓ^2(ℕ, ℝ) →ₗ[ℝ] ℝ :=
        (PiLp.projₗ (p := ⊤) (𝕜 := ℝ) (β := fun _ : RadCube N ↦ ℝ) q).comp
          ((lp.evalCLM ℝ RadBlock 2 N).comp S).toLinearMap
      have hev : ev (yVec q) =
          ∑ k : Fin (N + 1), ev (radSign k q • lpTwoBasis (radIdxEquiv ⟨N, k⟩)) :=
        map_sum ev _ Finset.univ
      exact hev.trans (Finset.sum_congr rfl fun k _ ↦ by rw [map_smul, smul_eq_mul]; rfl)
    simp_rw [hlin]; rw [Finset.sum_comm, Finset.mul_sum]
    have hk_eq : ∀ k : Fin (N + 1), (2 : ℝ)⁻¹ ^ (N + 1) *
        ∑ q : RadCube N, radSign k q * (S (lpTwoBasis (radIdxEquiv ⟨N, k⟩)) N q) = 1 := fun k ↦ by
      have hm := congrArg (fun y : ℓ^2(ℕ, ℝ) ↦ y (radIdxEquiv ⟨N, k⟩))
        (hS (lpTwoBasis (radIdxEquiv ⟨N, k⟩)))
      rw [radMap_apply, radCoordCLM_apply, Equiv.symm_apply_apply, radFunc_apply] at hm
      simpa [lp.single_apply] using hm
    rw [Finset.sum_congr rfl fun k _ ↦ hk_eq k]; simp
  rw [havg_eq] at havg_upper
  have hpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hle : (N : ℝ) + 1 ≤ ‖S‖ ^ 2 := by
    have hmul := mul_self_le_mul_self hpos.le havg_upper
    have hsq : √((N : ℝ) + 1) ^ 2 = (N : ℝ) + 1 := Real.sq_sqrt hpos.le
    nlinarith
  linarith [Nat.le_ceil (‖S‖ ^ 2)]

/-- **Counterexample to Condition 6 (`HasSubsetDualSection`) on Reflexive Banach Spaces
(`README.md#formalization-notes` Item 2)**: `radDualSpan` admits no continuous linear predual
section into
`RadSpace`. -/
theorem not_hasSubsetDualSection_radDualSpan : ¬ HasSubsetDualSection radDualSpan := by
  rintro ⟨ι, hι⟩; apply not_exists_clm_rightInverse_radMap
  let R : ℓ^2(ℕ, ℝ) →L[ℝ] StrongDual ℝ radDualSpan :=
    (ContinuousLinearMap.precomp ℝ radDualEquiv.symm.toContinuousLinearMap).comp
      (InnerProductSpace.toDual ℝ ℓ^2(ℕ, ℝ)).toLinearIsometry.toContinuousLinearMap
  refine ⟨ι.comp R, fun y ↦ ?_⟩; ext i
  let u_i : radDualSpan := radDualEquiv (lpTwoBasis i)
  have hu_coe : (u_i : StrongDual ℝ RadSpace) = radCoordCLM i := by
    change (radDualEquiv (lpTwoBasis i) : StrongDual ℝ RadSpace) = radCoordCLM i
    rw [radDualEquiv_coe, radAdjointCLM_basis]
  rw [radMap_apply, ← hu_coe, ContinuousLinearMap.comp_apply, hι (R y) u_i]
  change ⟪y, radDualEquiv.symm (radDualEquiv (lpTwoBasis i))⟫_ℝ = y i
  rw [radDualEquiv.symm_apply_apply, lpTwoBasis_apply, lp.inner_single_right]; simp

/-- `HoldsCRCPlus` fails for `radMap` at `0` for every neighborhood `V` and subset `J₂`. -/
theorem not_holdsCRCPlus_radMap (V : Set RadSpace) (J₂ : Set ℕ) :
    ¬ HoldsCRCPlus lpTwoBasis (coordConstraint lpTwoBasis radMap) Set.univ 0 V J₂ := fun h ↦
  not_hasSubsetDualSection_radDualSpan h.2.2.2

/-- **Counterexample to Remark 6.2 (`arXiv:2112.07460v5`, L2011–2040;
`README.md#formalization-notes` Item 2)**:
`RadSpace` is reflexive and `radMap` satisfies all four conditions listed in Remark 6.2 for
`I₀ = Set.univ`, `I₁ = ∅`, `x₀ = 0`, yet `HoldsRCRCQPlus` fails for every neighborhood `V`. -/
theorem not_holdsRCRCQPlus_radMap (V : Set RadSpace) :
    ¬ HoldsRCRCQPlus lpTwoBasis Set.univ ∅ (coordConstraint lpTwoBasis radMap) 0 V := by
  rw [holdsRCRCQPlus_empty_right_iff]; rintro ⟨J₂, h⟩; exact not_holdsCRCPlus_radMap V J₂ h

/-- **Counterexample to Corollary 4.3 (`arXiv:2112.07460v5`, L1207–1222;
`README.md#formalization-notes` Item 2)**:
On the reflexive Banach space `RadSpace`, `ker Df(0)` admits no closed algebraic complement `E₁`. -/
theorem not_isCompl_ker_radMap (E₁ : Submodule ℝ RadSpace) (hE₁ : IsClosed (E₁ : Set RadSpace)) :
    ¬ IsCompl E₁ (LinearMap.ker (fderiv ℝ radMap 0).toLinearMap) := by
  rw [radMap.fderiv]; intro hCompl; apply not_exists_clm_rightInverse_radMap
  let _ : CompleteSpace E₁ := hE₁.completeSpace_coe
  let res : E₁ →L[ℝ] ℓ^2(ℕ, ℝ) := radMap.comp E₁.subtypeL
  have hker : LinearMap.ker res.toLinearMap = ⊥ := LinearMap.ker_eq_bot.mpr fun e₁ e₂ h ↦ by
    apply Subtype.ext
    have hmem : (e₁ - e₂ : E₁).1 ∈ E₁ ⊓ LinearMap.ker radMap.toLinearMap :=
      ⟨(e₁ - e₂).2, by change radMap (e₁.1 - e₂.1) = 0; rw [map_sub, sub_eq_zero]; exact h⟩
    rw [hCompl.inf_eq_bot, Submodule.mem_bot] at hmem; exact sub_eq_zero.mp hmem
  have hrange : LinearMap.range res.toLinearMap = ⊤ := LinearMap.range_eq_top.mpr fun y ↦ by
    obtain ⟨x, rfl⟩ := surjective_radMap y
    have htop : x ∈ E₁ ⊔ LinearMap.ker radMap.toLinearMap := by rw [hCompl.sup_eq_top]; trivial
    obtain ⟨e₁, he₁, e₂, he₂, rfl⟩ := Submodule.mem_sup.mp htop
    have he₂0 : radMap e₂ = 0 := he₂
    exact ⟨⟨e₁, he₁⟩, by simp [res, map_add, he₂0]⟩
  let ev := ContinuousLinearEquiv.ofBijective res hker hrange
  exact ⟨E₁.subtypeL.comp ev.symm.toContinuousLinearMap, fun y ↦ ev.apply_symm_apply y⟩

end ReflexiveUncomplemented

end

end Papers.arxiv_2112_07460
