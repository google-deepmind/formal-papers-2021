module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shiho Oi, "ISOMETRIES AND HERMITIAN
   OPERATORS ON SPACES OF VECTOR-VALUED LIPSCHITZ MAPS", arXiv:2106.11546,
   https://arxiv.org/abs/2106.11546, DOI: https://doi.org/10.1017/s1474748023000415. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.CStarAlgebra.SinclairHermitian
public import PaperLib.Analysis.FunctionSpace.LipschitzSpace.SumNorm
public import PaperLib.Analysis.Normed.MyersTSet
public import Mathlib.Topology.Compactification.StoneCech

import Mathlib.Analysis.Normed.Module.HahnBanach
import TauCeti.Analysis.Normed.Module.DualitySet

/-!
# Shared Definitions for Vector-Valued Lipschitz Operators and Isometries

This module defines the paper-specific constructions used across sections 2–4 of
Shiho Oi, *"Isometries and hermitian operators on spaces of vector-valued Lipschitz maps"*
(`arXiv:2106.11546v2`), built on `LipschitzSum`, `NormedSpace.IsHermitianOperator`,
`Set.IsMyersTSet`, and `StoneCech`:

* Off-diagonal pairs `wx X`, dual unit ball `es E`, and target unit ball `unitBall E`.
* Continuous Stone–Čech extension `tildeExtend F` of `((x, y), e*) ↦ e*((F x - F y) / d(x, y))`,
  the de Leeuw–type embedding `gammaMap` / `gammaEmbed` into bounded continuous functions, and
  norm-attaining peak sets `peakSet G`.
* Myers T-set slice `tSetSlice x U T` (`S(x, U, T)`).
* Unital factor $C^*$-algebra predicate `IsFactorCStarAlgebra`, left constant-multiplication
  operator `mulLeftConst`, and pointwise derivation lift `liftDerivation`.

## Main declarations

* `Papers.arxiv_2106_11546.wx`, `Papers.arxiv_2106_11546.es`,
  `Papers.arxiv_2106_11546.unitBall`.
* `Papers.arxiv_2106_11546.tildeExtend`, `Papers.arxiv_2106_11546.gammaMap`,
  `Papers.arxiv_2106_11546.gammaEmbed`, `Papers.arxiv_2106_11546.peakSet`.
* `Papers.arxiv_2106_11546.tSetSlice`.
* `Papers.arxiv_2106_11546.IsFactorCStarAlgebra`,
  `Papers.arxiv_2106_11546.mulLeftConst`,
  `Papers.arxiv_2106_11546.liftDerivation`.

## Source correspondence

* `main.tex` (`arXiv:2106.11546v2`):
  - Section 1.3 (L277–289): `unitBall`, `es`, `tensor_one`.
  - Section 2 (L372–379): `wx`, `tildeExtend`, `gammaMap`, `gammaEmbed`, `peakSet`.
  - Section 3 (L706–709): `tSetSlice`.
  - Section 4 (L867, L895–904): `IsFactorCStarAlgebra`, `mulLeftConst`, `liftDerivation`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2106_11546

open Filter Function Set PaperLib
open scoped BoundedContinuousFunction Topology

section SpaceAbbreviations

/-- The off-diagonal subspace `{(x, y) ∈ X × X | x ≠ y}`. -/
abbrev wx (X : Type*) := {p : X × X // p.1 ≠ p.2}

/-- The closed unit ball of the continuous dual `StrongDual ℂ E`. -/
abbrev es (E : Type*) [SeminormedAddCommGroup E] [NormedSpace ℂ E] :=
  ↥(Metric.closedBall (0 : StrongDual ℂ E) 1)

/-- The closed unit ball of `E`. -/
abbrev unitBall (E : Type*) [SeminormedAddCommGroup E] :=
  ↥(Metric.closedBall (0 : E) 1)

end SpaceAbbreviations

section TensorHelpers

/-- Elementary tensor `1 ⊗ e` coincides with `LipschitzSum.const e`. -/
@[simp]
theorem tensor_one {X E : Type*} [PseudoMetricSpace X] [SeminormedAddCommGroup E]
    [NormedSpace ℂ E] (e : E) :
    LipschitzSum.tensor (1 : LipschitzSum X ℂ) e = LipschitzSum.const e := by
  ext x
  simp

end TensorHelpers

section StoneCechExtension

variable {X E : Type*} [MetricSpace X] [SeminormedAddCommGroup E] [NormedSpace ℂ E]

private lemma dist_wx_pos (p : wx X) : 0 < dist p.1.1 p.1.2 :=
  dist_pos.mpr p.2

private lemma continuous_strongDual_eval :
    Continuous (fun p : StrongDual ℂ E × E ↦ p.1 p.2) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨f₀, v₀⟩
  rw [Metric.continuousAt_iff]
  intro ε hε
  let M : ℝ := ‖f₀‖ + ‖v₀‖ + 1
  have hM : 0 < M := by positivity
  let δ : ℝ := min 1 (ε / (2 * M))
  have hδ : 0 < δ := lt_min one_pos (div_pos hε (by positivity))
  refine ⟨δ, hδ, fun {p} hp ↦ ?_⟩
  rcases p with ⟨f, v⟩
  rw [Prod.dist_eq, max_lt_iff] at hp
  have hf_lt : ‖f - f₀‖ < δ := by simpa [dist_eq_norm] using hp.1
  have hv_lt : ‖v - v₀‖ < δ := by simpa [dist_eq_norm] using hp.2
  have hv_le : ‖v‖ ≤ M := by
    calc ‖v‖ = ‖(v - v₀) + v₀‖ := by abel_nf
      _ ≤ ‖v - v₀‖ + ‖v₀‖ := norm_add_le _ _
      _ ≤ 1 + ‖v₀‖ := add_le_add (hv_lt.le.trans (min_le_left _ _)) le_rfl
      _ ≤ M := by dsimp [M]; linarith [norm_nonneg f₀]
  have hf₀_le : ‖f₀‖ ≤ M := by dsimp [M]; linarith [norm_nonneg v₀]
  have hdiff : f v - f₀ v₀ = (f - f₀) v + f₀ (v - v₀) := by
    simp only [sub_apply, map_sub]
    abel
  rw [dist_eq_norm, hdiff]
  calc ‖(f - f₀) v + f₀ (v - v₀)‖
    _ ≤ ‖(f - f₀) v‖ + ‖f₀ (v - v₀)‖ := norm_add_le _ _
    _ ≤ ‖f - f₀‖ * ‖v‖ + ‖f₀‖ * ‖v - v₀‖ :=
        add_le_add ((f - f₀).le_opNorm v) (f₀.le_opNorm (v - v₀))
    _ ≤ ‖f - f₀‖ * M + M * ‖v - v₀‖ :=
        add_le_add (mul_le_mul_of_nonneg_left hv_le (norm_nonneg _))
          (mul_le_mul_of_nonneg_right hf₀_le (norm_nonneg _))
    _ < δ * M + M * δ :=
        add_lt_add (mul_lt_mul_of_pos_right hf_lt hM) (mul_lt_mul_of_pos_left hv_lt hM)
    _ ≤ (ε / (2 * M)) * M + M * (ε / (2 * M)) := by
        have hdm : δ ≤ ε / (2 * M) := min_le_right _ _
        exact add_le_add (mul_le_mul_of_nonneg_right hdm hM.le)
          (mul_le_mul_of_nonneg_left hdm hM.le)
    _ = ε := by field_simp [hM.ne']; ring

private noncomputable def diffQuotScalar (F : LipschitzSum X E) (q : wx X × es E) : ℂ :=
  q.2.1 (((dist q.1.1.1 q.1.1.2 : ℂ)⁻¹) • (F q.1.1.1 - F q.1.1.2))

private lemma norm_diffQuotScalar_le (F : LipschitzSum X E) (q : wx X × es E) :
    ‖diffQuotScalar F q‖ ≤ F.lipConst := by
  have hd : 0 < dist q.1.1.1 q.1.1.2 := dist_wx_pos q.1
  have he : ‖q.2.1‖ ≤ 1 := mem_closedBall_zero_iff.mp q.2.2
  calc ‖q.2.1 (((dist q.1.1.1 q.1.1.2 : ℂ)⁻¹) • (F q.1.1.1 - F q.1.1.2))‖
    _ ≤ ‖q.2.1‖ * ‖((dist q.1.1.1 q.1.1.2 : ℂ)⁻¹) • (F q.1.1.1 - F q.1.1.2)‖ :=
        q.2.1.le_opNorm _
    _ ≤ 1 * (‖(dist q.1.1.1 q.1.1.2 : ℂ)⁻¹‖ * ‖F q.1.1.1 - F q.1.1.2‖) :=
        mul_le_mul he (norm_smul _ _).le (norm_nonneg _) zero_le_one
    _ = (dist q.1.1.1 q.1.1.2)⁻¹ * ‖F q.1.1.1 - F q.1.1.2‖ := by
        rw [one_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hd.le]
    _ ≤ (dist q.1.1.1 q.1.1.2)⁻¹ * (F.lipConst * dist q.1.1.1 q.1.1.2) :=
        mul_le_mul_of_nonneg_left (F.norm_sub_apply_le_lipConst_mul_dist _ _)
          (inv_nonneg.mpr hd.le)
    _ = F.lipConst := by
        rw [mul_left_comm, inv_mul_cancel₀ hd.ne', mul_one]

private noncomputable def diffQuotBall (F : LipschitzSum X E) (q : wx X × es E) :
    Metric.closedBall (0 : ℂ) F.lipConst :=
  ⟨diffQuotScalar F q, mem_closedBall_zero_iff.mpr (norm_diffQuotScalar_le F q)⟩

private lemma continuous_diffQuotBall (F : LipschitzSum X E) :
    Continuous (diffQuotBall F) := by
  refine Continuous.subtype_mk ?_ _
  have hp1 : Continuous (fun q : wx X × es E ↦ q.1.1.1) :=
    continuous_fst.comp (continuous_subtype_val.comp continuous_fst)
  have hp2 : Continuous (fun q : wx X × es E ↦ q.1.1.2) :=
    continuous_snd.comp (continuous_subtype_val.comp continuous_fst)
  have hdist : Continuous (fun q : wx X × es E ↦ (dist q.1.1.1 q.1.1.2 : ℂ)) :=
    Complex.continuous_ofReal.comp (hp1.dist hp2)
  have hdist_ne : ∀ q : wx X × es E, (dist q.1.1.1 q.1.1.2 : ℂ) ≠ 0 := fun q ↦
    Complex.ofReal_ne_zero.mpr (dist_wx_pos q.1).ne'
  have hvec : Continuous (fun q : wx X × es E ↦
      ((dist q.1.1.1 q.1.1.2 : ℂ)⁻¹) • (F q.1.1.1 - F q.1.1.2)) :=
    (hdist.inv₀ hdist_ne).smul ((F.continuous.comp hp1).sub (F.continuous.comp hp2))
  have hdual : Continuous (fun q : wx X × es E ↦ q.2.1) :=
    continuous_subtype_val.comp continuous_snd
  exact continuous_strongDual_eval.comp (hdual.prodMk hvec)

/-- Continuous Stone–Čech extension `tildeExtend F` of the bounded continuous function
`((x, y), e*) ↦ e*((F x - F y) / d(x, y))` on `wx X × es E`. -/
noncomputable def tildeExtend (F : LipschitzSum X E) :
    C(StoneCech (wx X × es E), ℂ) :=
  let _ : CompactSpace ↥(Metric.closedBall (0 : ℂ) F.lipConst) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : ℂ) F.lipConst)
  ⟨fun ξ ↦ Subtype.val (stoneCechExtend (continuous_diffQuotBall F) ξ),
    continuous_subtype_val.comp (continuous_stoneCechExtend _)⟩

/-- Evaluation of `tildeExtend F` on an embedded pair `stoneCechUnit (p, e)`. -/
@[simp, grind =]
theorem tildeExtend_stoneCechUnit (F : LipschitzSum X E) (p : wx X) (e : es E) :
    tildeExtend F (stoneCechUnit (p, e)) =
      e.1 (((dist p.1.1 p.1.2 : ℂ)⁻¹) • (F p.1.1 - F p.1.2)) := by
  let _ : CompactSpace ↥(Metric.closedBall (0 : ℂ) F.lipConst) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : ℂ) F.lipConst)
  change Subtype.val (stoneCechExtend (continuous_diffQuotBall F) (stoneCechUnit (p, e))) = _
  rw [stoneCechExtend_stoneCechUnit]
  rfl

/-- Uniqueness of `tildeExtend F`: any continuous map on `StoneCech (wx X × es E)` agreeing with
`tildeExtend F` on `stoneCechUnit` equals `tildeExtend F`. -/
theorem eq_tildeExtend_of_stoneCechUnit_eq {F : LipschitzSum X E}
    {g : C(StoneCech (wx X × es E), ℂ)}
    (hg : ∀ (p : wx X) (e : es E), g (stoneCechUnit (p, e)) =
      e.1 (((dist p.1.1 p.1.2 : ℂ)⁻¹) • (F p.1.1 - F p.1.2))) :
    g = tildeExtend F :=
  ContinuousMap.ext (congrFun (stoneCech_hom_ext g.continuous (tildeExtend F).continuous
    (funext fun ⟨p, e⟩ ↦ by simpa [tildeExtend_stoneCechUnit] using hg p e)))

/-- Pointwise bound `‖tildeExtend F ξ‖ ≤ F.lipConst`. -/
theorem norm_tildeExtend_apply_le (F : LipschitzSum X E) (ξ : StoneCech (wx X × es E)) :
    ‖tildeExtend F ξ‖ ≤ F.lipConst := by
  let _ : CompactSpace ↥(Metric.closedBall (0 : ℂ) F.lipConst) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : ℂ) F.lipConst)
  change ‖Subtype.val (stoneCechExtend (continuous_diffQuotBall F) ξ)‖ ≤ F.lipConst
  exact mem_closedBall_zero_iff.mp (stoneCechExtend (continuous_diffQuotBall F) ξ).2

/-- Uniform supremum bound `‖tildeExtend F‖ ≤ F.lipConst`. -/
theorem norm_tildeExtend_le (F : LipschitzSum X E) : ‖tildeExtend F‖ ≤ F.lipConst :=
  (ContinuousMap.norm_le _ F.lipConst_nonneg).mpr fun ξ ↦ norm_tildeExtend_apply_le F ξ

/-- Exact norm identity `‖tildeExtend F‖ = F.lipConst`. -/
theorem norm_tildeExtend_eq (F : LipschitzSum X E) : ‖tildeExtend F‖ = F.lipConst := by
  refine le_antisymm (norm_tildeExtend_le F) ?_
  rcases subsingleton_or_nontrivial X with hX | hX
  · have h0 : F.lipConst ≤ 0 := (F.lipConst_le_iff le_rfl).mpr fun x y ↦ by
      simp [Subsingleton.elim x y]
    exact h0.trans (norm_nonneg _)
  · rcases subsingleton_or_nontrivial E with hE | hE
    · have h0 : F.lipConst ≤ 0 := (F.lipConst_le_iff le_rfl).mpr fun x y ↦ by
        simp [Subsingleton.elim (F x) (F y)]
      exact h0.trans (norm_nonneg _)
    · rw [← F.norm_toLipschitzMap_eq_lipConst, LipschitzMap.norm_eq_sSup_quotient]
      refine Real.sSup_le ?_ (norm_nonneg _)
      rintro _ ⟨x, y, hxy, rfl⟩
      let p : wx X := ⟨(x, y), hxy⟩
      obtain ⟨f, hf⟩ := TauCeti.dualitySet_nonempty ℂ (F x - F y)
      obtain ⟨hff, hfn⟩ := TauCeti.mem_dualitySet_iff.mp hf
      by_cases hv : ‖F x - F y‖ = 0
      · simp [dist_eq_norm, hv]
      · have hpos : 0 < ‖F x - F y‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hv)
        let e' : StrongDual ℂ E := (‖F x - F y‖ : ℂ)⁻¹ • f
        have he'_norm : ‖e'‖ ≤ 1 := by
          rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hpos.le, hfn,
            inv_mul_cancel₀ hpos.ne']
        let e : es E := ⟨e', mem_closedBall_zero_iff.mpr he'_norm⟩
        have he_eval : e.1 (F x - F y) = (‖F x - F y‖ : ℂ) := by
          dsimp [e, e']
          rw [smul_apply, smul_eq_mul, hff]
          have hc : (‖F x - F y‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
          simp only [Complex.coe_algebraMap]
          field_simp [hc]
        have hd_pos : 0 < dist x y := dist_pos.mpr hxy
        have hval : tildeExtend F (stoneCechUnit (p, e)) =
            ((‖F x - F y‖ / dist x y : ℝ) : ℂ) := by
          rw [tildeExtend_stoneCechUnit, map_smul, he_eval, smul_eq_mul]
          push_cast
          ring
        have hle := ContinuousMap.norm_coe_le_norm (tildeExtend F) (stoneCechUnit (p, e))
        rw [hval, Complex.norm_real, Real.norm_of_nonneg (div_nonneg hpos.le hd_pos.le),
          ← dist_eq_norm, ← LipschitzSum.toLipschitzMap_apply F x,
          ← LipschitzSum.toLipschitzMap_apply F y] at hle
        exact hle

@[simp]
theorem tildeExtend_zero : tildeExtend (0 : LipschitzSum X E) = 0 := by
  refine (eq_tildeExtend_of_stoneCechUnit_eq (F := (0 : LipschitzSum X E))
    (g := 0) fun p e ↦ ?_).symm
  simp

@[simp]
theorem tildeExtend_add (F G : LipschitzSum X E) :
    tildeExtend (F + G) = tildeExtend F + tildeExtend G := by
  refine (eq_tildeExtend_of_stoneCechUnit_eq (F := F + G)
    (g := tildeExtend F + tildeExtend G) fun p e ↦ ?_).symm
  simp only [ContinuousMap.add_apply, tildeExtend_stoneCechUnit, LipschitzSum.add_apply]
  have hsub : (F p.1.1 + G p.1.1) - (F p.1.2 + G p.1.2) =
      (F p.1.1 - F p.1.2) + (G p.1.1 - G p.1.2) := by abel
  rw [hsub, smul_add, map_add]

@[simp]
theorem tildeExtend_smul (c : ℂ) (F : LipschitzSum X E) :
    tildeExtend (c • F) = c • tildeExtend F := by
  refine (eq_tildeExtend_of_stoneCechUnit_eq (F := c • F)
    (g := c • tildeExtend F) fun p e ↦ ?_).symm
  simp only [ContinuousMap.smul_apply, tildeExtend_stoneCechUnit, LipschitzSum.smul_apply,
    smul_eq_mul, ← smul_sub, map_smul]
  ring

@[simp]
theorem tildeExtend_neg (F : LipschitzSum X E) :
    tildeExtend (-F) = -tildeExtend F := by
  simpa using tildeExtend_smul (-1 : ℂ) F

@[simp]
theorem tildeExtend_sub (F G : LipschitzSum X E) :
    tildeExtend (F - G) = tildeExtend F - tildeExtend G := by
  rw [sub_eq_add_neg, tildeExtend_add, tildeExtend_neg, ← sub_eq_add_neg]

end StoneCechExtension

section GammaEmbedding

variable {X E : Type*} [MetricSpace X] [SeminormedAddCommGroup E] [NormedSpace ℂ E]

private lemma continuous_gammaFun (F : LipschitzSum X E) :
    Continuous (fun t : X × StoneCech (wx X × es E) × unitBall E ↦
      F t.1 + tildeExtend F t.2.1 • t.2.2.1) := by
  have hx : Continuous (fun t : X × StoneCech (wx X × es E) × unitBall E ↦ F t.1) :=
    F.continuous.comp continuous_fst
  have hxi : Continuous (fun t : X × StoneCech (wx X × es E) × unitBall E ↦
      tildeExtend F t.2.1) :=
    (tildeExtend F).continuous.comp (continuous_fst.comp continuous_snd)
  have he : Continuous (fun t : X × StoneCech (wx X × es E) × unitBall E ↦ t.2.2.1) :=
    continuous_subtype_val.comp (continuous_snd.comp continuous_snd)
  exact hx.add (hxi.smul he)

private lemma norm_gammaFun_le (F : LipschitzSum X E)
    (t : X × StoneCech (wx X × es E) × unitBall E) :
    ‖F t.1 + tildeExtend F t.2.1 • t.2.2.1‖ ≤ ‖F‖ := by
  have he : ‖t.2.2.1‖ ≤ 1 := mem_closedBall_zero_iff.mp t.2.2.2
  calc ‖F t.1 + tildeExtend F t.2.1 • t.2.2.1‖
    _ ≤ ‖F t.1‖ + ‖tildeExtend F t.2.1 • t.2.2.1‖ := norm_add_le _ _
    _ = ‖F t.1‖ + ‖tildeExtend F t.2.1‖ * ‖t.2.2.1‖ := by rw [norm_smul]
    _ ≤ F.supNorm + F.lipConst * 1 :=
        add_le_add (F.norm_apply_le_supNorm t.1)
          (mul_le_mul (norm_tildeExtend_apply_le F t.2.1) he (norm_nonneg _) F.lipConst_nonneg)
    _ = ‖F‖ := by rw [mul_one, LipschitzSum.norm_eq_supNorm_add_lipConst]

private noncomputable def gammaBCF (F : LipschitzSum X E) :
    (X × StoneCech (wx X × es E) × unitBall E) →ᵇ E :=
  BoundedContinuousFunction.ofNormedAddCommGroup _ (continuous_gammaFun F) ‖F‖
    (norm_gammaFun_le F)

/-- The continuous `ℂ`-linear operator `Γ : Lip(X, E) →L[ℂ] (X × β(wx X × es E) × 𝔹(E) →ᵇ E)`
defined by `Γ(F)(x, ξ, e) = F x + tildeExtend F ξ • e`. -/
noncomputable def gammaMap :
    LipschitzSum X E →L[ℂ] ((X × StoneCech (wx X × es E) × unitBall E) →ᵇ E) :=
  LinearMap.mkContinuous
    { toFun := gammaBCF
      map_add' := fun F G ↦ by
        ext ⟨x, ξ, e⟩
        rw [add_apply]
        change (F + G) x + tildeExtend (F + G) ξ • e.1 =
          (F x + tildeExtend F ξ • e.1) + (G x + tildeExtend G ξ • e.1)
        simp only [LipschitzSum.add_apply, tildeExtend_add, ContinuousMap.add_apply, add_smul]
        abel
      map_smul' := fun c F ↦ by
        ext ⟨x, ξ, e⟩
        rw [smul_apply]
        change (c • F) x + tildeExtend (c • F) ξ • e.1 = c • (F x + tildeExtend F ξ • e.1)
        simp only [LipschitzSum.smul_apply, tildeExtend_smul, ContinuousMap.smul_apply,
          smul_eq_mul, smul_add, smul_smul] }
    1 fun F ↦ by
      rw [one_mul]
      exact (BoundedContinuousFunction.norm_le (norm_nonneg F)).mpr fun t ↦
        norm_gammaFun_le F t

/-- Definitional unfolding of `gammaMap`. -/
theorem gammaMap_def (F : LipschitzSum X E) (t : X × StoneCech (wx X × es E) × unitBall E) :
    gammaMap F t = F t.1 + tildeExtend F t.2.1 • t.2.2.1 := by
  rfl

/-- Pointwise evaluation of `gammaMap`. -/
@[simp, grind =]
theorem gammaMap_apply (F : LipschitzSum X E)
    (t : X × StoneCech (wx X × es E) × unitBall E) :
    gammaMap F t = F t.1 + tildeExtend F t.2.1 • t.2.2.1 := by
  rfl

/-- Contraction bound `‖gammaMap F‖ ≤ ‖F‖`. -/
theorem norm_gammaMap_le (F : LipschitzSum X E) : ‖gammaMap F‖ ≤ ‖F‖ :=
  (BoundedContinuousFunction.norm_le (norm_nonneg F)).mpr fun t ↦ norm_gammaFun_le F t

/-- Norm-attaining peak set `P_G = {t | ‖gammaMap G t‖ = ‖G‖}`. -/
def peakSet (G : LipschitzSum X E) : Set (X × StoneCech (wx X × es E) × unitBall E) :=
  {t | ‖gammaMap G t‖ = ‖G‖}

/-- Definitional unfolding of `peakSet`. -/
theorem peakSet_def (G : LipschitzSum X E) :
    peakSet G = {t | ‖gammaMap G t‖ = ‖G‖} := by
  rfl

/-- Membership criterion for `peakSet`. -/
@[simp, grind =]
theorem mem_peakSet_iff {G : LipschitzSum X E}
    {t : X × StoneCech (wx X × es E) × unitBall E} :
    t ∈ peakSet G ↔ ‖gammaMap G t‖ = ‖G‖ :=
  Iff.rfl

end GammaEmbedding

section GammaEmbed

variable {X E : Type*} [MetricSpace X] [CompactSpace X] [Nontrivial X]
  [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Exact isometry `‖gammaMap F‖ = ‖F‖` when `X` is a nontrivial compact metric space and `E` is
separated. -/
theorem norm_gammaMap_eq (F : LipschitzSum X E) : ‖gammaMap F‖ = ‖F‖ := by
  refine le_antisymm (norm_gammaMap_le F) ?_
  obtain ⟨x₁, x₂, hne⟩ := exists_pair_ne X
  have _ : Nonempty (StoneCech (wx X × es E)) :=
    ⟨stoneCechUnit (⟨(x₁, x₂), hne⟩, ⟨0, by simp⟩)⟩
  have _ : Nonempty X := ⟨x₁⟩
  by_cases hF : F = 0
  · subst hF
    simp
  · have hsup_pos : 0 < F.supNorm := by
      by_contra hle
      push Not at hle
      have h0 : F.supNorm = 0 := le_antisymm hle F.supNorm_nonneg
      exact hF (LipschitzSum.ext fun x ↦ norm_eq_zero.mp (le_antisymm
        (h0 ▸ F.norm_apply_le_supNorm x) (norm_nonneg _)))
    obtain ⟨x₀, -, hx₀⟩ :=
      isCompact_univ.exists_isMaxOn Set.univ_nonempty F.continuous.norm.continuousOn
    have hGx₀ : ‖F x₀‖ = F.supNorm := le_antisymm (F.norm_apply_le_supNorm x₀)
      ((F.supNorm_le_iff (norm_nonneg _)).mpr fun x ↦ hx₀ (mem_univ x))
    obtain ⟨ξ, -, hξ⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
      (tildeExtend F).continuous.norm.continuousOn
    have htilde_norm : ‖tildeExtend F ξ‖ = F.lipConst := by
      rw [← norm_tildeExtend_eq F]
      exact le_antisymm (ContinuousMap.norm_coe_le_norm _ _)
        ((ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun η ↦ hξ (mem_univ η))
    let α : ℂ := if tildeExtend F ξ = 0 then 1 else star (tildeExtend F ξ) / ‖tildeExtend F ξ‖
    have hα_norm : ‖α‖ = 1 := by
      dsimp [α]
      split_ifs with h0
      · simp
      · rw [norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
          div_self (norm_ne_zero_iff.mpr h0)]
    have hα_mul : α * tildeExtend F ξ = (F.lipConst : ℂ) := by
      dsimp [α]
      split_ifs with h0
      · rw [h0, mul_zero, ← htilde_norm, h0, norm_zero, Complex.ofReal_zero]
      · have hn : (‖tildeExtend F ξ‖ : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h0)
        rw [div_mul_eq_mul_div, RCLike.conj_mul, sq, htilde_norm]
        exact mul_div_cancel_right₀ (F.lipConst : ℂ) (htilde_norm ▸ hn)
    let eVal : E := (α / (F.supNorm : ℂ)) • F x₀
    have heVal_norm : ‖eVal‖ = 1 := by
      dsimp [eVal]
      rw [norm_smul, norm_div, hα_norm, Complex.norm_real, Real.norm_of_nonneg hsup_pos.le,
        hGx₀, one_div, inv_mul_cancel₀ hsup_pos.ne']
    let e : unitBall E := ⟨eVal, mem_closedBall_zero_iff.mpr heVal_norm.le⟩
    have hval : gammaMap F (x₀, ξ, e) =
        ((1 + F.lipConst / F.supNorm : ℝ) : ℂ) • F x₀ := by
      simp only [gammaMap_apply, e, eVal]
      rw [smul_smul, show tildeExtend F ξ * (α / (F.supNorm : ℂ)) =
          ((F.lipConst / F.supNorm : ℝ) : ℂ) by
        rw [mul_div_assoc', mul_comm (tildeExtend F ξ) α, hα_mul]; push_cast; rfl]
      conv_lhs =>
        lhs
        rw [← one_smul ℂ (F x₀)]
      rw [← add_smul, Complex.ofReal_add, Complex.ofReal_one]
    have hpt_norm : ‖gammaMap F (x₀, ξ, e)‖ = ‖F‖ := by
      rw [hval, norm_smul, Complex.norm_real,
        Real.norm_of_nonneg (by positivity [hsup_pos, F.lipConst_nonneg]), hGx₀,
        add_mul, one_mul, div_mul_cancel₀ _ hsup_pos.ne',
        LipschitzSum.norm_eq_supNorm_add_lipConst]
    exact hpt_norm ▸ BoundedContinuousFunction.norm_coe_le_norm (gammaMap F) (x₀, ξ, e)

/-- The de Leeuw–type linear isometric embedding `Γ : Lip(X, E) →ₗᵢ[ℂ] (X × β(wx X × es E)
× 𝔹(E) →ᵇ E)` when `X` is a nontrivial compact metric space and `E` is normed. -/
noncomputable def gammaEmbed :
    LipschitzSum X E →ₗᵢ[ℂ] ((X × StoneCech (wx X × es E) × unitBall E) →ᵇ E) where
  __ := gammaMap.toLinearMap
  norm_map' := norm_gammaMap_eq

/-- Definitional unfolding of `gammaEmbed`. -/
theorem gammaEmbed_def (F : LipschitzSum X E) :
    gammaEmbed F = gammaMap F := by
  rfl

/-- Pointwise evaluation of `gammaEmbed`. -/
@[simp, grind =]
theorem gammaEmbed_apply (F : LipschitzSum X E)
    (t : X × StoneCech (wx X × es E) × unitBall E) :
    gammaEmbed F t = F t.1 + tildeExtend F t.2.1 • t.2.2.1 := by
  rfl

end GammaEmbed

section MyersSlice

/-- The Myers T-set slice `S(x, U, T) = {F | F x ∈ U ∧ ‖F x‖ = F.supNorm ∧ F.toLipschitzMap ∈ T}`
in `LipschitzSum X E`. -/
def tSetSlice {X E : Type*} [PseudoMetricSpace X] [SeminormedAddCommGroup E]
    (x : X) (U : Set E) (T : Set (LipschitzMap X E)) : Set (LipschitzSum X E) :=
  {F | F x ∈ U ∧ ‖F x‖ = F.supNorm ∧ F.toLipschitzMap ∈ T}

/-- Definitional unfolding of `tSetSlice`. -/
theorem tSetSlice_def {X E : Type*} [PseudoMetricSpace X] [SeminormedAddCommGroup E]
    (x : X) (U : Set E) (T : Set (LipschitzMap X E)) :
    tSetSlice x U T = {F | F x ∈ U ∧ ‖F x‖ = F.supNorm ∧ F.toLipschitzMap ∈ T} := by
  rfl

/-- Membership criterion for `tSetSlice`. -/
@[simp, grind =]
theorem mem_tSetSlice_iff {X E : Type*} [PseudoMetricSpace X] [SeminormedAddCommGroup E]
    {x : X} {U : Set E} {T : Set (LipschitzMap X E)} {F : LipschitzSum X E} :
    F ∈ tSetSlice x U T ↔ F x ∈ U ∧ ‖F x‖ = F.supNorm ∧ F.toLipschitzMap ∈ T :=
  Iff.rfl

end MyersSlice

section CStarFactorAndOperators

/-- A unital complex $C^*$-algebra `A` is a **factor** if its center is trivial
(`Subalgebra.center ℂ A = ⊥`, i.e., `A ∩ A' = ℂ 1`). -/
def IsFactorCStarAlgebra (A : Type*) [CStarAlgebra A] : Prop :=
  Subalgebra.center ℂ A = ⊥

/-- Definitional unfolding of `IsFactorCStarAlgebra`. -/
theorem isFactorCStarAlgebra_def (A : Type*) [CStarAlgebra A] :
    IsFactorCStarAlgebra A = (Subalgebra.center ℂ A = ⊥) := by
  rfl

/-- Characterization of `IsFactorCStarAlgebra`. -/
@[simp, grind =]
theorem isFactorCStarAlgebra_iff (A : Type*) [CStarAlgebra A] :
    IsFactorCStarAlgebra A ↔ Subalgebra.center ℂ A = ⊥ :=
  Iff.rfl

/-- Any element commuting with all elements of a unital factor $C^*$-algebra is a scalar multiple
of `1`. -/
theorem IsFactorCStarAlgebra.exists_eq_smul_one_of_forall_comm {A : Type*} [CStarAlgebra A]
    (hA : IsFactorCStarAlgebra A) {z : A} (hz : ∀ a : A, z * a = a * z) :
    ∃ c : ℂ, z = c • (1 : A) := by
  have hmem : z ∈ Subalgebra.center ℂ A := Subalgebra.mem_center_iff.mpr fun a ↦ (hz a).symm
  rw [hA] at hmem
  obtain ⟨c, rfl⟩ := Algebra.mem_bot.mp hmem
  exact ⟨c, Algebra.algebraMap_eq_smul_one c⟩

/-- Left constant-multiplication operator `M_{1 ⊗ h}(F) = (1 ⊗ h) * F` on `LipschitzSum X A`. -/
noncomputable def mulLeftConst {X A : Type*} [PseudoMetricSpace X] [NormedRing A]
    [NormedAlgebra ℂ A] (h : A) :
    LipschitzSum X A →L[ℂ] LipschitzSum X A :=
  LinearMap.mkContinuous
    { toFun := fun F ↦ LipschitzSum.const h * F
      map_add' := fun _ _ ↦ mul_add _ _ _
      map_smul' := fun _ _ ↦ by simp }
    ‖LipschitzSum.const (X := X) h‖ (fun F ↦ norm_mul_le _ F)

/-- Definitional unfolding of `mulLeftConst`. -/
theorem mulLeftConst_def {X A : Type*} [PseudoMetricSpace X] [NormedRing A] [NormedAlgebra ℂ A]
    (h : A) (F : LipschitzSum X A) :
    mulLeftConst (X := X) h F = LipschitzSum.const h * F := by
  rfl

/-- Pointwise evaluation of `mulLeftConst`. -/
@[simp, grind =]
theorem mulLeftConst_apply {X A : Type*} [PseudoMetricSpace X] [NormedRing A] [NormedAlgebra ℂ A]
    (h : A) (F : LipschitzSum X A) (x : X) :
    mulLeftConst h F x = h * F x := by
  rw [mulLeftConst_def, LipschitzSum.mul_apply, LipschitzSum.const_apply]

private noncomputable def liftFun {X A : Type*} [PseudoMetricSpace X] [NormedAddCommGroup A]
    [NormedSpace ℂ A] (D : A →L[ℂ] A) (F : LipschitzSum X A) : LipschitzSum X A :=
  ⟨fun x ↦ D (F x),
    Metric.isLipschitz_iff_exists_real.mpr ⟨‖D‖ * F.lipConst,
      mul_nonneg (norm_nonneg D) F.lipConst_nonneg, fun x y ↦ by
        rw [dist_eq_norm, ← map_sub, mul_assoc]
        exact (D.le_opNorm _).trans (mul_le_mul_of_nonneg_left
          (F.norm_sub_apply_le_lipConst_mul_dist x y) (norm_nonneg D))⟩,
    ⟨‖D‖ * F.supNorm, by
      rintro _ ⟨x, rfl⟩
      exact (D.le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (F.norm_apply_le_supNorm x) (norm_nonneg D))⟩⟩

private lemma liftFun_apply {X A : Type*} [PseudoMetricSpace X] [NormedAddCommGroup A]
    [NormedSpace ℂ A] (D : A →L[ℂ] A) (F : LipschitzSum X A) (x : X) :
    liftFun D F x = D (F x) :=
  congrFun (LipschitzSum.coe_mk _ _ _) x

/-- Pointwise lift `D̂(F)(x) = D (F x)` of a continuous `ℂ`-linear operator `D : A →L[ℂ] A`
to `LipschitzSum X A`. -/
noncomputable def liftDerivation {X A : Type*} [PseudoMetricSpace X] [NormedAddCommGroup A]
    [NormedSpace ℂ A] (D : A →L[ℂ] A) :
    LipschitzSum X A →L[ℂ] LipschitzSum X A :=
  LinearMap.mkContinuous
    { toFun := liftFun D
      map_add' := fun F G ↦ LipschitzSum.ext fun x ↦ by
        rw [liftFun_apply, LipschitzSum.add_apply, LipschitzSum.add_apply, map_add,
          liftFun_apply, liftFun_apply]
      map_smul' := fun c F ↦ LipschitzSum.ext fun x ↦ by
        rw [RingHom.id_apply, liftFun_apply, LipschitzSum.smul_apply, LipschitzSum.smul_apply,
          map_smul, liftFun_apply] }
    ‖D‖ fun F ↦ by
      have hsup : (liftFun D F).supNorm ≤ ‖D‖ * F.supNorm :=
        (LipschitzSum.supNorm_le_iff _ (mul_nonneg (norm_nonneg D) F.supNorm_nonneg)).mpr fun x ↦ by
          rw [liftFun_apply]
          exact (D.le_opNorm _).trans
            (mul_le_mul_of_nonneg_left (F.norm_apply_le_supNorm x) (norm_nonneg D))
      have hlip : (liftFun D F).lipConst ≤ ‖D‖ * F.lipConst :=
        (LipschitzSum.lipConst_le_iff _ (mul_nonneg (norm_nonneg D) F.lipConst_nonneg)).mpr
          fun x y ↦ by
            rw [dist_eq_norm, liftFun_apply, liftFun_apply, ← map_sub, mul_assoc]
            exact (D.le_opNorm _).trans (mul_le_mul_of_nonneg_left
              (F.norm_sub_apply_le_lipConst_mul_dist x y) (norm_nonneg D))
      change ‖liftFun D F‖ ≤ ‖D‖ * ‖F‖
      rw [LipschitzSum.norm_eq_supNorm_add_lipConst, LipschitzSum.norm_eq_supNorm_add_lipConst,
        mul_add]
      exact add_le_add hsup hlip

/-- Definitional unfolding of `liftDerivation`. -/
theorem liftDerivation_def {X A : Type*} [PseudoMetricSpace X] [NormedAddCommGroup A]
    [NormedSpace ℂ A] (D : A →L[ℂ] A) (F : LipschitzSum X A) :
    (liftDerivation D F : X → A) = fun x ↦ D (F x) := by
  ext x
  exact liftFun_apply D F x

/-- Pointwise evaluation of `liftDerivation`. -/
@[simp, grind =]
theorem liftDerivation_apply {X A : Type*} [PseudoMetricSpace X] [NormedAddCommGroup A]
    [NormedSpace ℂ A] (D : A →L[ℂ] A) (F : LipschitzSum X A) (x : X) :
    liftDerivation D F x = D (F x) :=
  congrFun (liftDerivation_def D F) x

end CStarFactorAndOperators

end Papers.arxiv_2106_11546
