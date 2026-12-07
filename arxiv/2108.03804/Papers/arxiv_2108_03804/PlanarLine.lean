module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gourab Ghatak, "Binomial Line Processes:
   Distance Distributions", arXiv:2108.03804 (v2), https://arxiv.org/abs/2108.03804. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Integral.BuffonNeedle
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Planar Lines, Hesse Normal Coordinates, and Arc-Length Parametrization (`arXiv:2108.03804v2`)

Unoriented 1-dimensional affine lines in `EuclideanSpace ℝ (Fin 2)`, canonical Hesse normal
coordinates on the half-cylinder $[0, \pi) \times \mathbb{R}$, Borel measurable embedding
structure, and isometric unit-speed line parametrization under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2108_03804.PlanarLine`,
  `Papers.arxiv_2108_03804.orientedLineToPlanarLine`,
  `Papers.arxiv_2108_03804.hesseLine`: 1-dimensional affine lines in `EuclideanSpace ℝ (Fin 2)`
  and Hesse normal parametrization $x \cos\theta + y \sin\theta = r$.
- `Papers.arxiv_2108_03804.planarLineToCylinder`,
  `Papers.arxiv_2108_03804.instMeasurableSpacePlanarLine`,
  `Papers.arxiv_2108_03804.hesseLine_injOn_halfCylinder`,
  `Papers.arxiv_2108_03804.range_planarLineToCylinder`,
  `Papers.arxiv_2108_03804.measurableEmbedding_planarLineToCylinder`: canonical bijection between
  `PlanarLine` and $[0, \pi) \times \mathbb{R}$ and its Borel measurable embedding structure.
- `Papers.arxiv_2108_03804.lineParam`,
  `Papers.arxiv_2108_03804.isometry_lineParam`,
  `Papers.arxiv_2108_03804.measurable_lineParam`: isometric arc-length parametrization of
  `hesseLine θ r`.

## Source correspondence

- `main.tex` (`\label{sec:Cons}`, L224–244: planar lines,
  projection distance $r_i$, normal angle $\theta_i \in [0, \pi)$, bijection with the half-cylinder,
  and Hesse line equation $x \cos\theta_i + y \sin\theta_i = r_i$).

## Formalization notes

None in this module; see `README.md#formalization-notes` for paper-wide formalization notes.
-/

public section

noncomputable section

namespace Papers.arxiv_2108_03804

open MeasureTheory Set
open scoped RealInnerProductSpace

/-! ### 1. Planar lines and Hesse normal coordinates -/

section PlanarLines

/-- An unoriented line in the Euclidean plane `EuclideanSpace ℝ (Fin 2)`, represented as a
1-dimensional affine subspace. -/
@[ext]
structure PlanarLine where
  /-- Underlying 1-dimensional affine subspace of `EuclideanSpace ℝ (Fin 2)`. -/
  subspace : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))
  /-- The direction submodule has dimension `1`. -/
  finrank_direction : Module.finrank ℝ subspace.direction = 1

/-- Set-membership coercion identifying a `PlanarLine` with its underlying set of points in
`EuclideanSpace ℝ (Fin 2)`. -/
instance instSetLikePlanarLine : SetLike PlanarLine (EuclideanSpace ℝ (Fin 2)) where
  coe L := (L.subspace : Set (EuclideanSpace ℝ (Fin 2)))
  coe_injective _ _ h := PlanarLine.ext (SetLike.coe_injective h)

theorem mem_planarLine_iff {L : PlanarLine} {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ L ↔ p ∈ L.subspace := Iff.rfl

/-- Canonical quotient map sending an oriented planar line `ℓ` to its underlying unoriented
1-dimensional affine subspace. -/
def orientedLineToPlanarLine (ℓ : OrientedLine (EuclideanSpace ℝ (Fin 2))) : PlanarLine where
  subspace := AffineSubspace.mk' ℓ.orthBase (ℝ ∙ (ℓ.dir : EuclideanSpace ℝ (Fin 2)))
  finrank_direction := by
    rw [AffineSubspace.direction_mk']
    exact finrank_span_singleton (OrientedLine.dir_ne_zero ℓ)

/-- Defining formula for `orientedLineToPlanarLine`. -/
theorem orientedLineToPlanarLine_def (ℓ : OrientedLine (EuclideanSpace ℝ (Fin 2))) :
    orientedLineToPlanarLine ℓ =
      ⟨AffineSubspace.mk' ℓ.orthBase (ℝ ∙ (ℓ.dir : EuclideanSpace ℝ (Fin 2))),
        by rw [AffineSubspace.direction_mk']; exact finrank_span_singleton ℓ.dir_ne_zero⟩ :=
  (rfl)

@[simp, grind =]
theorem coe_orientedLineToPlanarLine (ℓ : OrientedLine (EuclideanSpace ℝ (Fin 2))) :
    (orientedLineToPlanarLine ℓ : Set (EuclideanSpace ℝ (Fin 2))) = ℓ.carrier := by
  ext p
  rw [SetLike.mem_coe, mem_planarLine_iff, orientedLineToPlanarLine_def, AffineSubspace.mem_mk',
    OrientedLine.mem_carrier_iff, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨t, ht⟩
    exact ⟨t, eq_add_of_sub_eq' ht.symm⟩
  · rintro ⟨t, rfl⟩
    exact ⟨t, by simp⟩

/-- The planar line $L(\theta, r) = \{(x, y) \in \mathbb{R}^2 : x \cos\theta + y \sin\theta = r\}$
parametrized by normal angle $\theta \in \mathbb{R}$ and signed normal offset $r \in \mathbb{R}$. -/
def hesseLine (θ r : ℝ) : PlanarLine :=
  orientedLineToPlanarLine (needleOrientedLine θ r)

/-- Defining formula for `hesseLine`. -/
theorem hesseLine_def (θ r : ℝ) :
    hesseLine θ r = orientedLineToPlanarLine (needleOrientedLine θ r) :=
  (rfl)

@[simp, grind =]
theorem mem_hesseLine_iff {θ r : ℝ} {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ hesseLine θ r ↔ p 0 * Real.cos θ + p 1 * Real.sin θ = r := by
  rw [hesseLine_def, ← SetLike.mem_coe, coe_orientedLineToPlanarLine,
    OrientedLine.mem_carrier_iff, orthBase_needleOrientedLine, dir_needleOrientedLine]
  constructor
  · rintro ⟨s, rfl⟩
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, polarUnitVec_apply_zero,
      polarUnitVec_apply_one, polarOrthVec_apply_zero, polarOrthVec_apply_one]
    linear_combination r * Real.cos_sq_add_sin_sq θ
  · intro hp
    refine ⟨polarCoordProjOrth θ p, ?_⟩
    have hdecomp := (polarCoordProjUnit_smul_add_polarCoordProjOrth_smul θ p).symm
    rwa [polarCoordProjUnit_eq, hp] at hdecomp

/-- Reflection identity $L(\theta + \pi, -r) = L(\theta, r)$ for Hesse normal lines. -/
theorem hesseLine_add_pi_neg (θ r : ℝ) :
    hesseLine (θ + Real.pi) (-r) = hesseLine θ r := by
  refine SetLike.ext fun p ↦ ?_
  rw [mem_hesseLine_iff, mem_hesseLine_iff, Real.cos_add_pi, Real.sin_add_pi]
  constructor <;> intro h <;> linarith

/-- Periodicity $L(\theta + 2\pi, r) = L(\theta, r)$ for Hesse normal lines. -/
theorem hesseLine_add_two_pi (θ r : ℝ) :
    hesseLine (θ + 2 * Real.pi) r = hesseLine θ r := by
  refine SetLike.ext fun p ↦ ?_
  rw [mem_hesseLine_iff, mem_hesseLine_iff, Real.cos_add_two_pi, Real.sin_add_two_pi]

private def orientedLineNormal (ℓ : OrientedLine (EuclideanSpace ℝ (Fin 2))) :
    EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm
    ![(ℓ.dir : EuclideanSpace ℝ (Fin 2)) 1, -(ℓ.dir : EuclideanSpace ℝ (Fin 2)) 0]

private lemma orientedLineNormal_apply_zero (ℓ : OrientedLine (EuclideanSpace ℝ (Fin 2))) :
    orientedLineNormal ℓ 0 = (ℓ.dir : EuclideanSpace ℝ (Fin 2)) 1 := rfl

private lemma orientedLineNormal_apply_one (ℓ : OrientedLine (EuclideanSpace ℝ (Fin 2))) :
    orientedLineNormal ℓ 1 = -(ℓ.dir : EuclideanSpace ℝ (Fin 2)) 0 := rfl

private lemma norm_orientedLineNormal (ℓ : OrientedLine (EuclideanSpace ℝ (Fin 2))) :
    ‖orientedLineNormal ℓ‖ = 1 := by
  have hdir := ℓ.inner_dir_self
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two] at hdir
  rw [norm_eq_sqrt_real_inner, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
    Fin.sum_univ_two, orientedLineNormal_apply_zero, orientedLineNormal_apply_one]
  rw [show ((ℓ.dir : EuclideanSpace ℝ (Fin 2)) 1 * (ℓ.dir : EuclideanSpace ℝ (Fin 2)) 1 +
      -(ℓ.dir : EuclideanSpace ℝ (Fin 2)) 0 * -(ℓ.dir : EuclideanSpace ℝ (Fin 2)) 0) = 1 by
    linarith, Real.sqrt_one]

private lemma inner_orientedLineNormal_dir (ℓ : OrientedLine (EuclideanSpace ℝ (Fin 2))) :
    ⟪orientedLineNormal ℓ, (ℓ.dir : EuclideanSpace ℝ (Fin 2))⟫ = 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two,
    orientedLineNormal_apply_zero, orientedLineNormal_apply_one]
  ring

private def orientedLineUpperNormal (ℓ : OrientedLine (EuclideanSpace ℝ (Fin 2))) :
    EuclideanSpace ℝ (Fin 2) :=
  let n := orientedLineNormal ℓ
  if 0 < n 1 ∨ (n 1 = 0 ∧ 0 ≤ n 0) then n else -n

private lemma norm_orientedLineUpperNormal (ℓ : OrientedLine (EuclideanSpace ℝ (Fin 2))) :
    ‖orientedLineUpperNormal ℓ‖ = 1 := by
  dsimp [orientedLineUpperNormal]
  split_ifs <;> simp [norm_orientedLineNormal]

private lemma orientedLineUpperNormal_nonneg_one (ℓ : OrientedLine (EuclideanSpace ℝ (Fin 2))) :
    0 ≤ orientedLineUpperNormal ℓ 1 := by
  dsimp [orientedLineUpperNormal]
  split_ifs with h
  · rcases h with h1 | ⟨h1, _⟩
    · exact h1.le
    · exact h1.ge
  · push Not at h
    exact neg_nonneg.mpr h.1

private lemma orientedLineUpperNormal_mem_halfCircle
    (ℓ : OrientedLine (EuclideanSpace ℝ (Fin 2))) :
    0 < orientedLineUpperNormal ℓ 1 ∨
      (orientedLineUpperNormal ℓ 1 = 0 ∧ 0 ≤ orientedLineUpperNormal ℓ 0) := by
  dsimp [orientedLineUpperNormal]
  split_ifs with h
  · exact h
  · push Not at h
    rcases lt_or_eq_of_le h.1 with hlt | heq
    · left; simp [hlt]
    · right
      refine ⟨by simp [heq], ?_⟩
      have hle : orientedLineNormal ℓ 0 ≤ 0 := by
        by_contra hgt
        push Not at hgt
        linarith [hgt, h.2 heq]
      simp [hle]

private def orientedLineToCylinderRaw (ℓ : OrientedLine (EuclideanSpace ℝ (Fin 2))) : ℝ × ℝ :=
  let n' := orientedLineUpperNormal ℓ
  (Real.arccos (n' 0), ⟪n', ℓ.orthBase⟫)

private lemma orientedLineToCylinderRaw_needle (θ r : ℝ) (hθ0 : 0 ≤ θ) (hθpi : θ < Real.pi) :
    orientedLineToCylinderRaw (needleOrientedLine θ r) = (θ, r) := by
  have hn : orientedLineNormal (needleOrientedLine θ r) = polarUnitVec θ := by
    ext i
    fin_cases i
    · simp [orientedLineNormal_apply_zero, dir_needleOrientedLine]
    · simp [orientedLineNormal_apply_one, dir_needleOrientedLine]
  have hcond : 0 < polarUnitVec θ 1 ∨ (polarUnitVec θ 1 = 0 ∧ 0 ≤ polarUnitVec θ 0) := by
    rcases eq_or_lt_of_le hθ0 with rfl | hpos
    · right; simp
    · left; simpa using Real.sin_pos_of_pos_of_lt_pi hpos hθpi
  have hn' : orientedLineUpperNormal (needleOrientedLine θ r) = polarUnitVec θ := by
    dsimp [orientedLineUpperNormal]
    rw [hn]
    split_ifs <;> rfl
  simp only [orientedLineToCylinderRaw, hn', polarUnitVec_apply_zero,
    Real.arccos_cos hθ0 hθpi.le, orthBase_needleOrientedLine, inner_smul_right,
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two,
    polarUnitVec_apply_one]
  have hsq : Real.cos θ * Real.cos θ + Real.sin θ * Real.sin θ = 1 := by
    linear_combination Real.cos_sq_add_sin_sq θ
  rw [hsq, mul_one]

private lemma orientedLineToCylinderRaw_eq_of_subspace_eq
    {ℓ₁ ℓ₂ : OrientedLine (EuclideanSpace ℝ (Fin 2))}
    (h : AffineSubspace.mk' ℓ₁.orthBase (ℝ ∙ (ℓ₁.dir : EuclideanSpace ℝ (Fin 2))) =
      AffineSubspace.mk' ℓ₂.orthBase (ℝ ∙ (ℓ₂.dir : EuclideanSpace ℝ (Fin 2)))) :
    orientedLineToCylinderRaw ℓ₁ = orientedLineToCylinderRaw ℓ₂ := by
  let n₁ := orientedLineNormal ℓ₁
  let n₂ := orientedLineNormal ℓ₂
  let n₁' := orientedLineUpperNormal ℓ₁
  let n₂' := orientedLineUpperNormal ℓ₂
  have hnorm₂ := norm_orientedLineUpperNormal ℓ₂
  have hdir_span : (ℝ ∙ (ℓ₁.dir : EuclideanSpace ℝ (Fin 2))) =
      (ℝ ∙ (ℓ₂.dir : EuclideanSpace ℝ (Fin 2))) := by
    have hd := congrArg AffineSubspace.direction h
    simpa [AffineSubspace.direction_mk'] using hd
  have hmem_span : (ℓ₁.dir : EuclideanSpace ℝ (Fin 2)) ∈
      ℝ ∙ (ℓ₂.dir : EuclideanSpace ℝ (Fin 2)) := by
    rw [← hdir_span]
    exact Submodule.mem_span_singleton_self _
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem_span
  have hc_abs : |c| = 1 := by
    have hn1 := ℓ₁.norm_dir
    rw [← hc, norm_smul, Real.norm_eq_abs, ℓ₂.norm_dir, mul_one] at hn1
    exact hn1
  have hn_eq : n₁' = n₂' := by
    have hn12 : n₁ = c • n₂ := by
      ext i
      fin_cases i
      · simp [n₁, n₂, orientedLineNormal_apply_zero, ← hc]
      · simp [n₁, n₂, orientedLineNormal_apply_one, ← hc]
    have hcases : c = 1 ∨ c = -1 := abs_eq (by norm_num) |>.mp hc_abs
    have hsign_unique : ∀ (u v : EuclideanSpace ℝ (Fin 2)),
        (u = v ∨ u = -v) →
        (0 < u 1 ∨ (u 1 = 0 ∧ 0 ≤ u 0)) →
        (0 < v 1 ∨ (v 1 = 0 ∧ 0 ≤ v 0)) →
        ‖v‖ = 1 → u = v := by
      intro u v huv hu hv hvn
      rcases huv with rfl | rfl
      · rfl
      · exfalso
        rcases hu with hu1 | ⟨hu1, hu0⟩ <;> rcases hv with hv1 | ⟨hv1, hv0⟩
        · simp only [PiLp.neg_apply] at hu1; linarith
        · simp only [PiLp.neg_apply] at hu1; linarith
        · simp only [PiLp.neg_apply] at hu1; linarith
        · simp only [PiLp.neg_apply] at hu1 hu0
          have hv0_eq : v 0 = 0 := by linarith
          have hv_zero : v = 0 := by
            ext i; fin_cases i <;> simp [hv0_eq, hv1]
          rw [hv_zero, norm_zero] at hvn
          exact zero_ne_one hvn
    have huv : n₁' = n₂' ∨ n₁' = -n₂' := by
      rcases hcases with rfl | rfl
      · have hn12' : orientedLineNormal ℓ₁ = orientedLineNormal ℓ₂ := by simpa [n₁, n₂] using hn12
        dsimp only [n₁', n₂', orientedLineUpperNormal]
        rw [hn12']
        exact Or.inl rfl
      · have hn12' : orientedLineNormal ℓ₁ = -orientedLineNormal ℓ₂ := by
          simpa [n₁, n₂] using hn12
        dsimp only [n₁', n₂', orientedLineUpperNormal]
        rw [hn12']
        split_ifs <;> simp [neg_neg]
    exact hsign_unique n₁' n₂' huv
      (orientedLineUpperNormal_mem_halfCircle ℓ₁)
      (orientedLineUpperNormal_mem_halfCircle ℓ₂) hnorm₂
  have horth_diff : ℓ₁.orthBase - ℓ₂.orthBase ∈ ℝ ∙ (ℓ₂.dir : EuclideanSpace ℝ (Fin 2)) := by
    have hmem : ℓ₁.orthBase ∈ AffineSubspace.mk' ℓ₂.orthBase
        (ℝ ∙ (ℓ₂.dir : EuclideanSpace ℝ (Fin 2))) := by
      rw [← h]
      exact AffineSubspace.self_mem_mk' _ _
    rwa [AffineSubspace.mem_mk'] at hmem
  obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp horth_diff
  have hinner_orth : ⟪n₂', ℓ₁.orthBase⟫ = ⟪n₂', ℓ₂.orthBase⟫ := by
    have h0 : ⟪n₂', (ℓ₂.dir : EuclideanSpace ℝ (Fin 2))⟫ = 0 := by
      dsimp [n₂', orientedLineUpperNormal]
      split_ifs
      · exact inner_orientedLineNormal_dir ℓ₂
      · rw [inner_neg_left, inner_orientedLineNormal_dir ℓ₂, neg_zero]
    have hsub : ℓ₁.orthBase = t • (ℓ₂.dir : EuclideanSpace ℝ (Fin 2)) + ℓ₂.orthBase :=
      eq_add_of_sub_eq ht.symm
    rw [hsub, inner_add_right, inner_smul_right, h0, mul_zero, zero_add]
  change (Real.arccos (n₁' 0), ⟪n₁', ℓ₁.orthBase⟫) = (Real.arccos (n₂' 0), ⟪n₂', ℓ₂.orthBase⟫)
  rw [hn_eq, hinner_orth]

private lemma measurable_orientedLineToCylinderRaw : Measurable orientedLineToCylinderRaw := by
  have hdir : Continuous (fun ℓ : OrientedLine (EuclideanSpace ℝ (Fin 2)) ↦
      (ℓ.dir : EuclideanSpace ℝ (Fin 2))) :=
    continuous_subtype_val.comp continuous_fst
  have hbase : Continuous (fun ℓ : OrientedLine (EuclideanSpace ℝ (Fin 2)) ↦ ℓ.orthBase) := by
    rw [funext OrientedLine.orthBase_def]
    exact continuous_snd.sub
      (Continuous.smul (Continuous.inner (𝕜 := ℝ) hdir continuous_snd) hdir)
  have hn : Continuous orientedLineNormal := by
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp ?_
    refine continuous_pi fun i ↦ ?_
    fin_cases i
    · exact (EuclideanSpace.proj 1).continuous.comp hdir
    · exact ((EuclideanSpace.proj 0).continuous.comp hdir).neg
  have hset : MeasurableSet {ℓ : OrientedLine (EuclideanSpace ℝ (Fin 2)) |
      0 < orientedLineNormal ℓ 1 ∨ (orientedLineNormal ℓ 1 = 0 ∧ 0 ≤ orientedLineNormal ℓ 0)} := by
    have hm0 : Measurable (fun ℓ ↦ orientedLineNormal ℓ 0) :=
      ((EuclideanSpace.proj 0).continuous.comp hn).measurable
    have hm1 : Measurable (fun ℓ ↦ orientedLineNormal ℓ 1) :=
      ((EuclideanSpace.proj 1).continuous.comp hn).measurable
    exact (measurableSet_lt measurable_const hm1).union
      ((measurableSet_eq_fun hm1 measurable_const).inter (measurableSet_le measurable_const hm0))
  have hn' : Measurable orientedLineUpperNormal :=
    Measurable.ite hset hn.measurable hn.measurable.neg
  have hc0 : Measurable (fun ℓ ↦ orientedLineUpperNormal ℓ 0) :=
    (EuclideanSpace.proj 0).continuous.measurable.comp hn'
  have hinner : Measurable (fun ℓ : OrientedLine (EuclideanSpace ℝ (Fin 2)) ↦
      ⟪orientedLineUpperNormal ℓ, ℓ.orthBase⟫) := by
    have hexp : (fun ℓ : OrientedLine (EuclideanSpace ℝ (Fin 2)) ↦
        ⟪orientedLineUpperNormal ℓ, ℓ.orthBase⟫) =
        fun ℓ ↦ orientedLineUpperNormal ℓ 0 * ℓ.orthBase 0 +
          orientedLineUpperNormal ℓ 1 * ℓ.orthBase 1 := by
      ext ℓ
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two]
      ring
    rw [hexp]
    have hb0 : Measurable (fun ℓ : OrientedLine (EuclideanSpace ℝ (Fin 2)) ↦ ℓ.orthBase 0) :=
      (EuclideanSpace.proj 0).continuous.measurable.comp hbase.measurable
    have hb1 : Measurable (fun ℓ : OrientedLine (EuclideanSpace ℝ (Fin 2)) ↦ ℓ.orthBase 1) :=
      (EuclideanSpace.proj 1).continuous.measurable.comp hbase.measurable
    have hc1 : Measurable (fun ℓ ↦ orientedLineUpperNormal ℓ 1) :=
      (EuclideanSpace.proj 1).continuous.measurable.comp hn'
    exact (hc0.mul hb0).add (hc1.mul hb1)
  exact (Real.continuous_arccos.measurable.comp hc0).prodMk hinner

private lemma orientedLineToPlanarLine_surjective :
    Function.Surjective orientedLineToPlanarLine := by
  intro L
  have hne : (L.subspace : Set (EuclideanSpace ℝ (Fin 2))).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    have hbot : L.subspace.direction = ⊥ :=
      AffineSubspace.direction_eq_bot_iff.mpr (by rw [hempty]; exact Set.subsingleton_empty)
    have hfr := L.finrank_direction
    rw [hbot, finrank_bot] at hfr
    exact zero_ne_one hfr
  obtain ⟨p₀, hp₀⟩ := hne
  have hdir_ne : L.subspace.direction ≠ ⊥ := by
    intro hbot
    have hfr := L.finrank_direction
    rw [hbot, finrank_bot] at hfr
    exact zero_ne_one hfr
  obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hdir_ne
  let u : EuclideanSpace ℝ (Fin 2) := ‖v‖⁻¹ • v
  have hu_mem : u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv_ne)]
  have hu_span : (ℝ ∙ u) = L.subspace.direction := by
    have hu_in : u ∈ L.subspace.direction := Submodule.smul_mem _ _ hv_mem
    have hu_ne : u ≠ 0 := by
      rw [← norm_ne_zero_iff]
      intro hnorm
      rw [Metric.mem_sphere, dist_zero_right, hnorm] at hu_mem
      exact zero_ne_one hu_mem
    exact Submodule.eq_of_le_of_finrank_eq
      ((Submodule.span_singleton_le_iff_mem _ _).mpr hu_in)
      (by rw [finrank_span_singleton hu_ne, L.finrank_direction])
  refine ⟨(⟨u, hu_mem⟩, p₀), PlanarLine.ext ?_⟩
  change AffineSubspace.mk' (OrientedLine.orthBase (⟨u, hu_mem⟩, p₀)) (ℝ ∙ u) = L.subspace
  rw [hu_span]
  have horth_mem : OrientedLine.orthBase (⟨u, hu_mem⟩, p₀) ∈ L.subspace := by
    rw [OrientedLine.orthBase_mk]
    have hsub : -⟪u, p₀⟫ • u ∈ L.subspace.direction :=
      Submodule.smul_mem _ _ (hu_span ▸ Submodule.mem_span_singleton_self u)
    simpa [sub_eq_add_neg, vadd_eq_add, add_comm] using
      AffineSubspace.vadd_mem_of_mem_direction hsub hp₀
  ext q
  rw [AffineSubspace.mem_mk']
  constructor
  · intro hq
    have hadd := AffineSubspace.vadd_mem_of_mem_direction hq horth_mem
    simpa [vsub_vadd] using hadd
  · intro hq
    exact AffineSubspace.vsub_mem_direction hq horth_mem

/-- Canonical inverse map sending any planar line $L \subset \mathbb{R}^2$ to its unique Hesse
normal coordinates $(\theta, r) \in [0, \pi) \times \mathbb{R}$. -/
def planarLineToCylinder (L : PlanarLine) : ℝ × ℝ :=
  orientedLineToCylinderRaw (Classical.choose (orientedLineToPlanarLine_surjective L))

/-- Canonical Borel measurable structure on `PlanarLine` induced by `planarLineToCylinder`. -/
instance instMeasurableSpacePlanarLine : MeasurableSpace PlanarLine :=
  MeasurableSpace.comap planarLineToCylinder inferInstance

private lemma planarLineToCylinder_comp_orientedLine (ℓ : OrientedLine (EuclideanSpace ℝ (Fin 2))) :
    planarLineToCylinder (orientedLineToPlanarLine ℓ) = orientedLineToCylinderRaw ℓ := by
  dsimp [planarLineToCylinder]
  have hspec := Classical.choose_spec
    (orientedLineToPlanarLine_surjective (orientedLineToPlanarLine ℓ))
  exact orientedLineToCylinderRaw_eq_of_subspace_eq (congrArg PlanarLine.subspace hspec)

/-- `planarLineToCylinder` is measurable from `PlanarLine` into `ℝ × ℝ`. -/
@[fun_prop]
theorem measurable_planarLineToCylinder : Measurable planarLineToCylinder :=
  measurable_iff_comap_le.mpr le_rfl

/-- `hesseLine` is measurable from `ℝ × ℝ` into `PlanarLine`. -/
@[fun_prop]
theorem measurable_hesseLine : Measurable (fun p : ℝ × ℝ ↦ hesseLine p.1 p.2) := by
  refine measurable_iff_comap_le.mpr ?_
  rw [instMeasurableSpacePlanarLine, MeasurableSpace.comap_comp]
  have hcomp : planarLineToCylinder ∘ (fun p : ℝ × ℝ ↦ hesseLine p.1 p.2) =
      fun p : ℝ × ℝ ↦ orientedLineToCylinderRaw (needleOrientedLine p.1 p.2) := by
    ext1 p
    exact planarLineToCylinder_comp_orientedLine (needleOrientedLine p.1 p.2)
  rw [hcomp]
  have hneedle : Measurable (fun p : ℝ × ℝ ↦ needleOrientedLine p.1 p.2) :=
    ((continuous_polarOrthVec.comp continuous_fst).subtype_mk _).measurable.prodMk
      (continuous_snd.smul (continuous_polarUnitVec.comp continuous_fst)).measurable
  exact (measurable_orientedLineToCylinderRaw.comp hneedle).comap_le

/-- Recovering $(\theta, r) \in [0, \pi) \times \mathbb{R}$ from `hesseLine θ r`. -/
theorem planarLineToCylinder_hesseLine {θ r : ℝ} (hθ0 : 0 ≤ θ) (hθpi : θ < Real.pi) :
    planarLineToCylinder (hesseLine θ r) = (θ, r) := by
  rw [hesseLine_def, planarLineToCylinder_comp_orientedLine]
  exact orientedLineToCylinderRaw_needle θ r hθ0 hθpi

/-- Every planar line $L \subset \mathbb{R}^2$ is represented by its canonical Hesse normal
coordinates `planarLineToCylinder L`. -/
@[simp]
theorem hesseLine_planarLineToCylinder (L : PlanarLine) :
    hesseLine (planarLineToCylinder L).1 (planarLineToCylinder L).2 = L := by
  obtain ⟨ℓ, rfl⟩ := orientedLineToPlanarLine_surjective L
  rw [planarLineToCylinder_comp_orientedLine, hesseLine_def]
  apply PlanarLine.ext
  change AffineSubspace.mk' (needleOrientedLine _ _).orthBase
      (ℝ ∙ ((needleOrientedLine _ _).dir : EuclideanSpace ℝ (Fin 2))) =
    AffineSubspace.mk' ℓ.orthBase (ℝ ∙ (ℓ.dir : EuclideanSpace ℝ (Fin 2)))
  let n' := orientedLineUpperNormal ℓ
  set θ := Real.arccos (n' 0)
  set r := ⟪n', ℓ.orthBase⟫
  have hn_norm : n' 0 ^ 2 + n' 1 ^ 2 = 1 := by
    have hsq := norm_orientedLineUpperNormal ℓ
    rw [norm_eq_sqrt_real_inner, Real.sqrt_eq_one, EuclideanSpace.inner_eq_star_dotProduct,
      star_trivial, dotProduct, Fin.sum_univ_two] at hsq
    linarith
  have hc_le : |n' 0| ≤ 1 :=
    abs_le.mpr ⟨by nlinarith [sq_nonneg (n' 1)], by nlinarith [sq_nonneg (n' 1)]⟩
  have hcos : Real.cos θ = n' 0 := Real.cos_arccos (abs_le.mp hc_le).1 (abs_le.mp hc_le).2
  have hsin : Real.sin θ = n' 1 := by
    rw [Real.sin_arccos]
    have hsub : 1 - n' 0 ^ 2 = n' 1 ^ 2 := by linarith
    rw [hsub, Real.sqrt_sq (orientedLineUpperNormal_nonneg_one ℓ)]
  have hn_polar : polarUnitVec θ = n' := by
    ext i; fin_cases i <;> simp [hcos, hsin]
  have hdir_orth : ⟪n', (ℓ.dir : EuclideanSpace ℝ (Fin 2))⟫ = 0 := by
    dsimp [n', orientedLineUpperNormal]
    split_ifs
    · exact inner_orientedLineNormal_dir ℓ
    · rw [inner_neg_left, inner_orientedLineNormal_dir ℓ, neg_zero]
  have hdir_span : (ℝ ∙ polarOrthVec θ) = (ℝ ∙ (ℓ.dir : EuclideanSpace ℝ (Fin 2))) := by
    have horth_self : ⟪n', polarOrthVec θ⟫ = 0 := by
      rw [← hn_polar, real_inner_comm, inner_polarOrthVec_polarUnitVec]
    have hmem : polarOrthVec θ ∈ ℝ ∙ (ℓ.dir : EuclideanSpace ℝ (Fin 2)) := by
      have h1 : polarOrthVec θ - ⟪(ℓ.dir : EuclideanSpace ℝ (Fin 2)), polarOrthVec θ⟫ •
          (ℓ.dir : EuclideanSpace ℝ (Fin 2)) = 0 := by
        let w := polarOrthVec θ - ⟪(ℓ.dir : EuclideanSpace ℝ (Fin 2)), polarOrthVec θ⟫ •
          (ℓ.dir : EuclideanSpace ℝ (Fin 2))
        have hw_dir : ⟪(ℓ.dir : EuclideanSpace ℝ (Fin 2)), w⟫ = 0 := by
          dsimp [w]
          rw [inner_sub_right, inner_smul_right, ℓ.inner_dir_self, mul_one, sub_self]
        have hw_n : ⟪n', w⟫ = 0 := by
          dsimp [w]
          rw [inner_sub_right, inner_smul_right, horth_self, hdir_orth, mul_zero, sub_zero]
        have hdet : (ℓ.dir : EuclideanSpace ℝ (Fin 2)) 0 * n' 1 -
            (ℓ.dir : EuclideanSpace ℝ (Fin 2)) 1 * n' 0 ≠ 0 := by
          dsimp [n', orientedLineUpperNormal]
          split_ifs
          · simp only [orientedLineNormal_apply_zero, orientedLineNormal_apply_one]
            have hsq := ℓ.inner_dir_self
            rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
              Fin.sum_univ_two] at hsq
            linarith
          · simp only [PiLp.neg_apply, orientedLineNormal_apply_zero, orientedLineNormal_apply_one]
            have hsq := ℓ.inner_dir_self
            rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
              Fin.sum_univ_two] at hsq
            linarith
        have hw0 : w 0 = 0 := by
          have h1' := hw_dir
          have h2' := hw_n
          rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
            Fin.sum_univ_two] at h1' h2'
          have hmul : ((ℓ.dir : EuclideanSpace ℝ (Fin 2)) 0 * n' 1 -
              (ℓ.dir : EuclideanSpace ℝ (Fin 2)) 1 * n' 0) * w 0 = 0 := by
            linear_combination n' 1 * h1' - (ℓ.dir : EuclideanSpace ℝ (Fin 2)) 1 * h2'
          exact (mul_eq_zero.mp hmul).resolve_left hdet
        have hw1 : w 1 = 0 := by
          have h1' := hw_dir
          have h2' := hw_n
          rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
            Fin.sum_univ_two] at h1' h2'
          have hmul : ((ℓ.dir : EuclideanSpace ℝ (Fin 2)) 0 * n' 1 -
              (ℓ.dir : EuclideanSpace ℝ (Fin 2)) 1 * n' 0) * w 1 = 0 := by
            linear_combination (ℓ.dir : EuclideanSpace ℝ (Fin 2)) 0 * h2' - n' 0 * h1'
          exact (mul_eq_zero.mp hmul).resolve_left hdet
        ext i
        fin_cases i
        · simpa [w] using hw0
        · simpa [w] using hw1
      have hsub_eq : polarOrthVec θ =
          ⟪(ℓ.dir : EuclideanSpace ℝ (Fin 2)), polarOrthVec θ⟫ •
            (ℓ.dir : EuclideanSpace ℝ (Fin 2)) :=
        sub_eq_zero.mp h1
      rw [hsub_eq]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
    have hne_orth : polarOrthVec θ ≠ 0 := by
      rw [← norm_ne_zero_iff, norm_polarOrthVec]
      exact one_ne_zero
    exact Submodule.eq_of_le_of_finrank_eq
      ((Submodule.span_singleton_le_iff_mem _ _).mpr hmem)
      (by rw [finrank_span_singleton hne_orth, finrank_span_singleton ℓ.dir_ne_zero])
  have hsub_eq : ((needleOrientedLine (orientedLineToCylinderRaw ℓ).1
      (orientedLineToCylinderRaw ℓ).2).dir : EuclideanSpace ℝ (Fin 2)) = polarOrthVec θ := rfl
  rw [hsub_eq, hdir_span, orthBase_needleOrientedLine]
  have hbase_eq : (orientedLineToCylinderRaw ℓ).2 •
      polarUnitVec (orientedLineToCylinderRaw ℓ).1 =
      ℓ.orthBase + (-polarCoordProjOrth θ ℓ.orthBase) • polarOrthVec θ := by
    have hdecomp := polarCoordProjUnit_smul_add_polarCoordProjOrth_smul θ ℓ.orthBase
    have hunit_eq : polarCoordProjUnit θ ℓ.orthBase = r := by
      rw [polarCoordProjUnit_def, hn_polar]
    rw [hunit_eq] at hdecomp
    have h1 : (orientedLineToCylinderRaw ℓ).2 • polarUnitVec (orientedLineToCylinderRaw ℓ).1 =
        r • polarUnitVec θ := rfl
    rw [h1]
    calc r • polarUnitVec θ
        = (r • polarUnitVec θ + polarCoordProjOrth θ ℓ.orthBase • polarOrthVec θ) +
            (-polarCoordProjOrth θ ℓ.orthBase) • polarOrthVec θ := by module
      _ = ℓ.orthBase + (-polarCoordProjOrth θ ℓ.orthBase) • polarOrthVec θ := by rw [hdecomp]
  rw [hbase_eq]
  ext q
  simp only [AffineSubspace.mem_mk', vsub_eq_sub]
  constructor
  · intro hq
    have hmem : (-polarCoordProjOrth θ ℓ.orthBase) • polarOrthVec θ ∈
        ℝ ∙ (ℓ.dir : EuclideanSpace ℝ (Fin 2)) := by
      rw [← hdir_span]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
    have hadd := Submodule.add_mem _ hq hmem
    simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using hadd
  · intro hq
    have hmem : (polarCoordProjOrth θ ℓ.orthBase) • polarOrthVec θ ∈
        ℝ ∙ (ℓ.dir : EuclideanSpace ℝ (Fin 2)) := by
      rw [← hdir_span]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
    have hadd := Submodule.add_mem _ hq hmem
    simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using hadd

private lemma planarLineToCylinder_mem_halfCylinder (L : PlanarLine) :
    planarLineToCylinder L ∈ Set.Ico (0 : ℝ) Real.pi ×ˢ (Set.univ : Set ℝ) := by
  obtain ⟨ℓ, rfl⟩ := orientedLineToPlanarLine_surjective L
  rw [planarLineToCylinder_comp_orientedLine]
  refine ⟨?_, Set.mem_univ _⟩
  let n' := orientedLineUpperNormal ℓ
  have hn_norm : n' 0 ^ 2 + n' 1 ^ 2 = 1 := by
    have hsq := norm_orientedLineUpperNormal ℓ
    rw [norm_eq_sqrt_real_inner, Real.sqrt_eq_one, EuclideanSpace.inner_eq_star_dotProduct,
      star_trivial, dotProduct, Fin.sum_univ_two] at hsq
    linarith
  have hc_le : |n' 0| ≤ 1 :=
    abs_le.mpr ⟨by nlinarith [sq_nonneg (n' 1)], by nlinarith [sq_nonneg (n' 1)]⟩
  refine ⟨Real.arccos_nonneg _, ?_⟩
  rcases orientedLineUpperNormal_mem_halfCircle ℓ with hpos | ⟨hzero, hnonneg⟩
  · exact Real.arccos_lt_pi.mpr (by
      have hsq : n' 1 ^ 2 > 0 := sq_pos_of_pos hpos
      nlinarith [sq_nonneg (n' 0 + 1)])
  · have hsq : n' 0 ^ 2 = 1 := by nlinarith
    have h0 : n' 0 = 1 := by nlinarith [sq_nonneg (n' 0 - 1)]
    change Real.arccos (n' 0) < Real.pi
    rw [h0, Real.arccos_one]
    exact Real.pi_pos

/-- The Hesse parametrization $(\theta, r) \mapsto L(\theta, r)$ is injective on
$[0, \pi) \times \mathbb{R}$. -/
theorem hesseLine_injOn_halfCylinder :
    Set.InjOn (fun p : ℝ × ℝ ↦ hesseLine p.1 p.2) (Set.Ico 0 Real.pi ×ˢ Set.univ) := by
  rintro ⟨θ₁, r₁⟩ ⟨h1, _⟩ ⟨θ₂, r₂⟩ ⟨h2, _⟩ heq
  have h := congrArg planarLineToCylinder heq
  rwa [planarLineToCylinder_hesseLine h1.1 h1.2, planarLineToCylinder_hesseLine h2.1 h2.2] at h

/-- `planarLineToCylinder` is injective on `PlanarLine`. -/
theorem planarLineToCylinder_injective : Function.Injective planarLineToCylinder := by
  intro L₁ L₂ h
  have h1 := congrArg (fun p : ℝ × ℝ ↦ hesseLine p.1 p.2) h
  simpa only [hesseLine_planarLineToCylinder] using h1

/-- Image of `planarLineToCylinder` equals $[0, \pi) \times \mathbb{R}$. -/
theorem range_planarLineToCylinder :
    Set.range planarLineToCylinder = Set.Ico (0 : ℝ) Real.pi ×ˢ (Set.univ : Set ℝ) := by
  ext ⟨θ, r⟩
  constructor
  · rintro ⟨L, hcyl⟩
    rw [← hcyl]
    exact planarLineToCylinder_mem_halfCylinder L
  · rintro ⟨⟨hθ0, hθpi⟩, _⟩
    exact ⟨hesseLine θ r, planarLineToCylinder_hesseLine hθ0 hθpi⟩

/-- `planarLineToCylinder` is a measurable embedding from `PlanarLine` into `ℝ × ℝ`. -/
theorem measurableEmbedding_planarLineToCylinder : MeasurableEmbedding planarLineToCylinder := by
  refine ⟨planarLineToCylinder_injective, measurable_planarLineToCylinder, ?_⟩
  intro S hS
  rw [instMeasurableSpacePlanarLine] at hS
  obtain ⟨T, hT, rfl⟩ := hS
  rw [Set.image_preimage_eq_inter_range, range_planarLineToCylinder]
  exact hT.inter (measurableSet_Ico.prod MeasurableSet.univ)

end PlanarLines

/-! ### 2. Unit-speed line parametrization -/

section LineParam

/-- Unit-speed arc-length parametrization
$s \mapsto r (\cos\theta, \sin\theta) + s (-\sin\theta, \cos\theta)$ of $L(\theta, r)$. -/
def lineParam (θ r s : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  r • polarUnitVec θ + s • polarOrthVec θ

/-- Defining formula for `lineParam`. -/
theorem lineParam_def (θ r s : ℝ) :
    lineParam θ r s = r • polarUnitVec θ + s • polarOrthVec θ :=
  (rfl)

@[simp, grind =]
theorem lineParam_apply_zero (θ r s : ℝ) :
    lineParam θ r s 0 = r * Real.cos θ - s * Real.sin θ := by
  simp only [lineParam_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    polarUnitVec_apply_zero, polarOrthVec_apply_zero]
  ring

@[simp, grind =]
theorem lineParam_apply_one (θ r s : ℝ) :
    lineParam θ r s 1 = r * Real.sin θ + s * Real.cos θ := by
  simp only [lineParam_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    polarUnitVec_apply_one, polarOrthVec_apply_one]

/-- `lineParam θ r : ℝ → EuclideanSpace ℝ (Fin 2)` is an isometric embedding. -/
theorem isometry_lineParam (θ r : ℝ) : Isometry (lineParam θ r) := by
  refine Isometry.of_dist_eq fun s₁ s₂ ↦ ?_
  rw [dist_eq_norm]
  have hsub : lineParam θ r s₁ - lineParam θ r s₂ = (s₁ - s₂) • polarOrthVec θ := by
    rw [lineParam_def, lineParam_def]
    module
  rw [hsub, norm_smul, norm_polarOrthVec, mul_one, Real.norm_eq_abs, ← Real.dist_eq]

/-- `lineParam θ r` is a measurable embedding from `ℝ` into `EuclideanSpace ℝ (Fin 2)`. -/
theorem measurableEmbedding_lineParam (θ r : ℝ) : MeasurableEmbedding (lineParam θ r) :=
  (isometry_lineParam θ r).isClosedEmbedding.measurableEmbedding

/-- Joint measurability of `(θ, r, s) ↦ lineParam θ r s`. -/
@[fun_prop]
theorem measurable_lineParam :
    Measurable (fun p : (ℝ × ℝ) × ℝ ↦ lineParam p.1.1 p.1.2 p.2) := by
  have hcont : Continuous (fun p : (ℝ × ℝ) × ℝ ↦ lineParam p.1.1 p.1.2 p.2) := by
    simp only [lineParam_def]
    exact ((continuous_snd.comp continuous_fst).smul
      (continuous_polarUnitVec.comp (continuous_fst.comp continuous_fst))).add
      (continuous_snd.smul
        (continuous_polarOrthVec.comp (continuous_fst.comp continuous_fst)))
  exact hcont.measurable

@[simp, grind =]
theorem range_lineParam (θ r : ℝ) :
    Set.range (lineParam θ r) = (hesseLine θ r : Set (EuclideanSpace ℝ (Fin 2))) := by
  rw [hesseLine_def, coe_orientedLineToPlanarLine]
  ext p
  rw [Set.mem_range, OrientedLine.mem_carrier_iff, orthBase_needleOrientedLine,
    dir_needleOrientedLine]
  simp only [lineParam_def, eq_comm]

end LineParam

end Papers.arxiv_2108_03804
