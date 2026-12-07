module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kasso A. Okoudjou, Vignon Oussa, "The HRT
   conjecture for two classes of special configurations", arXiv:2110.04053 (v4),
   https://arxiv.org/abs/2110.04053. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_04053.Defs

/-!
# Zak Transform Properties and Lattice Commutativity (`arXiv:2110.04053v4`)

Formalizes integer-lattice time-frequency commutativity and linear independence (`hrt.tex:262-265`)
together with all seven properties of the Zak transform in Lemma 1 (`hrt.tex:280-304`) under
standard Lean axioms, including concrete disproofs of the typographical `[ZT\varphi]` left-hand side
in bullets 4 and 5 of `hrt.tex:292-295` alongside the repaired quasi-periodicity identities.

## Main declarations

- Integer-lattice operators: `timeFreqOp_int_comm`, `int_lattice_gaborSystem_linearIndependent`.
- Lemma 1 (`hrt.tex:280-304`):
  - Bullet 1 (`T = T_1`): `zakFun_unitTranslateFun`, `coeFn_zakOp_unitTranslateOp`.
  - Bullet 2 (`M = M_1`): `zakFun_unitModulateFun`, `coeFn_zakOp_unitModulateOp`.
  - Bullet 3 (`M_α T_β`): `zakFun_timeFreqFun`, `zakFun_timeFreqFun_of_pos`,
    `coeFn_zakOp_timeFreqOp_toLp`.
  - Bullets 4 & 5 (quasi-periodicity & errata counterexamples): `zakFun_add_int_left`,
    `zakFun_unitTranslateFun_add_int_left`, `not_literal_propZacT_bullet4`,
    `not_literal_propZacT_bullet4_memLp`, `zakFun_add_int_right`,
    `zakFun_unitTranslateFun_add_int_right`, `not_literal_propZacT_bullet5`,
    `not_literal_propZacT_bullet5_memLp`.
  - Bullets 6 & 7 (continuity & Zak's zero lemma): `continuous_zakFun_of_memWienerCont`,
    `continuous_zakFun_of_schwartz`, `continuous_zakFun_of_memWienerOrSchwartz`,
    `exists_zakFun_eq_zero_mem_unitCube`, `exists_zakFun_eq_zero_mem_unitSquare`,
    `zakZeroSet_nonempty_of_memWienerOrSchwartz`.

## Source correspondence

Corresponds to `arXiv:2110.04053v4` (`hrt.tex`):

- Lines 262--265: pairwise commutativity of `{M_{y_k} T_{x_k}}` for `(x_k, y_k) ∈ ℤ²` and
  integer-lattice linear independence (`\cite{MR1637388}`).
- Lemma 1 (`hrt.tex:280-304`): all seven properties of the Zak transform.

## Formalization Notes

In `hrt.tex:292-295` (Lemma 1, bullets 4 and 5), the left-hand sides of the quasi-periodicity
identities for the Zak transform are printed as `[ZT\varphi](t + j, \omega)` and
`[ZT\varphi](t, \omega + j)` with `[Z\varphi](t, \omega)` on the right-hand sides. Since
`[ZT\varphi](t, \omega) = e^{-2\pi i \omega} [Z\varphi](t, \omega)`, those literal identities fail
whenever `e^{-2\pi i \omega} ≠ 1` and `[Z\varphi](t, \omega) ≠ 0` (disproved on the genuine
`W(ℝ) ⊂ L²(ℝ)` window `φ = 1_{[0, 1)}` at `(t, ω) = (0, 1/4)`, `j = 0` in
`not_literal_propZacT_bullet4` and `not_literal_propZacT_bullet5`). The intended identities hold
both for `Z\varphi` (`zakFun_add_int_left`, `zakFun_add_int_right`) and with `ZT\varphi` on both
sides (`zakFun_unitTranslateFun_add_int_left`, `zakFun_unitTranslateFun_add_int_right`).
-/

public section
noncomputable section
open MeasureTheory Set
open scoped SchwartzMap

namespace Papers.arxiv_2110_04053

section IntegerLatticeOperators

private lemma timeFreqOp_int_eq_add (x y : ℤ) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    timeFreqOp (y : ℝ) (x : ℝ) f = Gabor.modulateLp (-(y : ℝ)) (Gabor.translateLp (x : ℝ) f) := by
  rw [timeFreqOp_apply, modulateOp_def, translateOp_def]

/-- Any two integer-lattice time-frequency shifts `M_{y₁} T_{x₁}` and `M_{y₂} T_{x₂}` with
`(x₁, y₁), (x₂, y₂) ∈ ℤ²` commute on `L²(ℝ, ℂ)` (`hrt.tex:262-265`). -/
theorem timeFreqOp_int_comm (x₁ y₁ x₂ y₂ : ℤ) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    timeFreqOp (y₁ : ℝ) (x₁ : ℝ) (timeFreqOp (y₂ : ℝ) (x₂ : ℝ) f) =
      timeFreqOp (y₂ : ℝ) (x₂ : ℝ) (timeFreqOp (y₁ : ℝ) (x₁ : ℝ) f) := by
  have hcomp : ∀ (a₁ b₁ a₂ b₂ : ℤ),
      timeFreqOp (b₁ : ℝ) (a₁ : ℝ) (timeFreqOp (b₂ : ℝ) (a₂ : ℝ) f) =
        timeFreqOp ((b₁ + b₂ : ℤ) : ℝ) ((a₁ + a₂ : ℤ) : ℝ) f := fun a₁ b₁ a₂ b₂ ↦ by
    rw [timeFreqOp_int_eq_add, timeFreqOp_int_eq_add, Gabor.translateLp_modulateLp_comm,
      Gabor.timeFreqShiftLp_apply, map_smul, ← Gabor.modulateLp_add, ← Gabor.translateLp_add,
      timeFreqOp_int_eq_add]
    have hexp :
        Complex.exp (-2 * Real.pi * Complex.I * ((a₁ : ℝ) : ℂ) * ((-(b₂ : ℝ) : ℝ) : ℂ)) = 1 := by
      rw [show -2 * (Real.pi : ℂ) * Complex.I * ((a₁ : ℝ) : ℂ) * ((-(b₂ : ℝ) : ℝ) : ℂ) =
        ((a₁ * b₂ : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring]
      exact Complex.exp_int_mul_two_pi_mul_I (a₁ * b₂)
    rw [hexp, one_smul]
    congr 1
    · congr 1; push_cast; ring
    · congr 1; congr 1; push_cast; ring
  rw [hcomp x₁ y₁ x₂ y₂, hcomp x₂ y₂ x₁ y₁, add_comm y₁ y₂, add_comm x₁ x₂]

/-- Unconditional linear independence of `{M_y T_x f : (x, y) ∈ Λ}` for any subset `Λ ⊆ ℤ²`
and any nonzero `f ∈ L²(ℝ, ℂ)` (`hrt.tex:181-184, 262-265`). -/
theorem int_lattice_gaborSystem_linearIndependent {Λ : Set (ℝ × ℝ)}
    (hΛ : ∀ p ∈ Λ, ∃ k m : ℤ, p = ((k : ℝ), (m : ℝ)))
    {f : Lp ℂ 2 (volume : Measure ℝ)} (hf : f ≠ 0) :
    LinearIndependent ℂ (gaborSystem f Λ) := by
  let flip : ℝ × ℝ → ℝ × ℝ := fun p ↦ (p.1, -p.2)
  have hflip_inv : Function.Involutive flip := fun p ↦ Prod.ext rfl (neg_neg p.2)
  have hΛ' : ∀ q ∈ flip '' Λ, ∃ k m : ℤ, q = ((k : ℝ), (m : ℝ)) := by
    rintro _ ⟨p, hp, rfl⟩; obtain ⟨k, m, hp_eq⟩ := hΛ p hp
    exact ⟨k, -m, by simp [flip, hp_eq]⟩
  have hli := (Gabor.linnell_int_lattice hΛ' hf).comp
    (fun p : ↥Λ ↦ ⟨flip p.1, ⟨p.1, p.2, rfl⟩⟩)
    (fun _ _ hpq ↦ Subtype.ext (hflip_inv.injective (congrArg Subtype.val hpq)))
  convert hli using 1; ext p : 1
  simp [gaborSystem_apply, timeFreqOp_def, flip]

end IntegerLatticeOperators

section ZakTransformLemma

/-- Lemma 1, bullet 1 (`hrt.tex:285`, pointwise form):
`[ZT\varphi](t, \omega) = e^{-2\pi \omega i} [Z\varphi](t, \omega)` where `T = T_1`. -/
theorem zakFun_unitTranslateFun (φ : ℝ → ℂ) (t ω : ℝ) :
    zakFun (translateFun 1 φ) t ω =
      Complex.exp (-2 * Real.pi * (ω : ℂ) * Complex.I) * zakFun φ t ω := by
  rw [zakFun_def, zakFun_def, translateFun_def, Gabor.zakTransform_translateFun]
  have hshift := Gabor.zakTransform_add_int_left φ (t - 1) ω 1
  rw [Int.cast_one, sub_add_cancel] at hshift
  rw [hshift, ← mul_assoc, ← Complex.exp_add,
    show -2 * (Real.pi : ℂ) * (ω : ℂ) * Complex.I +
      2 * Real.pi * Complex.I * (1 : ℤ) * (ω : ℂ) = 0 by push_cast; ring,
    Complex.exp_zero, one_mul]

/-- Lemma 1, bullet 1 (`hrt.tex:285`, `L²(ℝ)` form):
`[ZT\varphi](t, \omega) = e^{-2\pi \omega i} [Z\varphi](t, \omega)` almost everywhere on `[0, 1)²`.
-/
theorem coeFn_zakOp_unitTranslateOp (φ : Lp ℂ 2 (volume : Measure ℝ)) :
    (⇑(zakOp (unitTranslateOp φ)) : ℝ × ℝ → ℂ) =ᵐ[Gabor.unitSquareMeasure] fun p ↦
      Complex.exp (-2 * Real.pi * (p.2 : ℂ) * Complex.I) * zakOp φ p := by
  have h1 : unitTranslateOp φ = Gabor.timeFreqShiftLp (1 : ℤ) (0 : ℤ) φ := by
    rw [unitTranslateOp_def, translateOp_def, Gabor.timeFreqShiftLp_def]
    simp [Gabor.modulateLp_zero]
  rw [zakOp_def, h1]
  filter_upwards [Gabor.coeFn_zakTransformLp_timeFreqShiftLp_int 1 0 φ] with p hp
  rw [hp]; congr 2; push_cast; ring

/-- Lemma 1, bullet 2 (`hrt.tex:287`, pointwise form):
`[ZM\varphi](t, \omega) = e^{-2\pi i t} [Z\varphi](t, \omega)` where `M = M_1`. -/
theorem zakFun_unitModulateFun (φ : ℝ → ℂ) (t ω : ℝ) :
    zakFun (modulateFun 1 φ) t ω =
      Complex.exp (-2 * Real.pi * Complex.I * (t : ℂ)) * zakFun φ t ω := by
  rw [zakFun_def, zakFun_def, modulateFun_def]
  simpa using Gabor.zakTransform_modulateFun_int (-1) φ t ω

/-- Lemma 1, bullet 2 (`hrt.tex:287`, `L²(ℝ)` form):
`[ZM\varphi](t, \omega) = e^{-2\pi i t} [Z\varphi](t, \omega)` almost everywhere on `[0, 1)²`.
-/
theorem coeFn_zakOp_unitModulateOp (φ : Lp ℂ 2 (volume : Measure ℝ)) :
    (⇑(zakOp (unitModulateOp φ)) : ℝ × ℝ → ℂ) =ᵐ[Gabor.unitSquareMeasure] fun p ↦
      Complex.exp (-2 * Real.pi * Complex.I * (p.1 : ℂ)) * zakOp φ p := by
  have h1 : unitModulateOp φ = Gabor.timeFreqShiftLp (0 : ℤ) (-1 : ℤ) φ := by
    rw [unitModulateOp_def, modulateOp_def, Gabor.timeFreqShiftLp_def]
    simp [Gabor.translateLp_zero]
  rw [zakOp_def, h1]
  filter_upwards [Gabor.coeFn_zakTransformLp_timeFreqShiftLp_int 0 (-1) φ] with p hp
  rw [hp]; congr 2; push_cast; ring

/-- Lemma 1, bullet 3 (`hrt.tex:289-290`, general `α, β ∈ ℝ`):
`[ZM_\alpha T_\beta \varphi](t, \omega) =`
`e^{-2\pi i \alpha t} [Z\varphi](t - \beta, \omega + \alpha)`. -/
theorem zakFun_timeFreqFun (α β : ℝ) (φ : ℝ → ℂ) (t ω : ℝ) :
    zakFun (timeFreqFun α β φ) t ω =
      Complex.exp (-2 * Real.pi * Complex.I * (α : ℂ) * (t : ℂ)) *
        zakFun φ (t - β) (ω + α) := by
  rw [zakFun_def, zakFun_def, Gabor.zakTransform_def, Gabor.zakTransform_def,
    ← tsum_mul_left]
  refine tsum_congr fun m : ℤ ↦ ?_
  rw [timeFreqFun_apply]
  have hsub : t - (m : ℝ) - β = t - β - (m : ℝ) := by ring
  rw [hsub, mul_right_comm (Complex.exp _), ← Complex.exp_add,
    mul_comm (φ (t - β - (m : ℝ))), ← mul_assoc, ← Complex.exp_add]
  congr 2; push_cast; ring

/-- Lemma 1, bullet 3 (`hrt.tex:289-290` with `α, β > 0`). -/
theorem zakFun_timeFreqFun_of_pos {α β : ℝ} (_hα : 0 < α) (_hβ : 0 < β) (φ : ℝ → ℂ) (t ω : ℝ) :
    zakFun (timeFreqFun α β φ) t ω =
      Complex.exp (-2 * Real.pi * Complex.I * (α : ℂ) * (t : ℂ)) *
        zakFun φ (t - β) (ω + α) :=
  zakFun_timeFreqFun α β φ t ω

/-- Bridge between `zakOp (timeFreqOp α β φ.toLp)` and `zakFun (timeFreqFun α β φ)` for
`φ ∈ W₀(ℝ)`. -/
theorem coeFn_zakOp_timeFreqOp_toLp {φ : ℝ → ℂ} (hφ : MemWienerCont φ) (α β : ℝ) :
    (⇑(zakOp (timeFreqOp α β hφ.toLp)) : ℝ × ℝ → ℂ) =ᵐ[Gabor.unitSquareMeasure] fun p ↦
      zakFun (timeFreqFun α β φ) p.1 p.2 := by
  obtain ⟨hmem, hEq⟩ := timeFreqOp_toLp α β hφ.memLp_two
  have hW : MemWienerCont (timeFreqFun α β φ) := hφ.timeFreqFun α β
  have htoLp_eq : hmem.toLp (timeFreqFun α β φ) = hW.toLp := by
    apply Lp.ext
    exact hmem.coeFn_toLp.trans (by rw [hW.toLp_def]; exact hW.memLp_two.coeFn_toLp.symm)
  rw [hφ.toLp_def, hEq, htoLp_eq, hW.toLp_def, zakOp_def]; simp_rw [zakFun_def]
  exact Gabor.coeFn_zakTransformLp_toLp (memWienerCont_iff.mp hW).memWienerShiftSpace

/-- Lemma 1, bullet 4 (`hrt.tex:292-293`, repaired quasi-periodicity of `Z`):
for any integer `j`, `[Z\varphi](t + j, \omega) = e^{2\pi \omega j i} [Z\varphi](t, \omega)`. -/
theorem zakFun_add_int_left (φ : ℝ → ℂ) (t ω : ℝ) (j : ℤ) :
    zakFun φ (t + (j : ℝ)) ω =
      Complex.exp (2 * Real.pi * (ω : ℂ) * (j : ℂ) * Complex.I) * zakFun φ t ω := by
  rw [zakFun_def, zakFun_def, Gabor.zakTransform_add_int_left]
  congr 2; ring

/-- Lemma 1, bullet 4 (`hrt.tex:292-293`, repaired form for `ZT\varphi`):
for any integer `j`, `[ZT\varphi](t + j, \omega) = e^{2\pi \omega j i} [ZT\varphi](t, \omega)`. -/
theorem zakFun_unitTranslateFun_add_int_left (φ : ℝ → ℂ) (t ω : ℝ) (j : ℤ) :
    zakFun (translateFun 1 φ) (t + (j : ℝ)) ω =
      Complex.exp (2 * Real.pi * (ω : ℂ) * (j : ℂ) * Complex.I) *
        zakFun (translateFun 1 φ) t ω :=
  zakFun_add_int_left (translateFun 1 φ) t ω j

/-- In-domain disproof of the literal `[ZT\varphi](t + j, \omega) = e^{2\pi \omega j i}
[Z\varphi](t, \omega)` formula in `hrt.tex:292` under the standing hypotheses `φ ∈ L²(ℝ)` and
`(t, ω) ∈ [0, 1)²` (`hrt.tex:281`), using `φ = 1_{[0, 1)} ∈ W(ℝ) ⊂ L²(ℝ)` at `(0, 1/4)`, `j = 0`. -/
theorem not_literal_propZacT_bullet4_memLp :
    ¬ ∀ (φ : ℝ → ℂ), MemLp φ 2 volume → ∀ (t ω : ℝ), (t, ω) ∈ unitSquare → ∀ (j : ℤ),
      zakFun (translateFun 1 φ) (t + (j : ℝ)) ω =
        Complex.exp (2 * Real.pi * (ω : ℂ) * (j : ℂ) * Complex.I) * zakFun φ t ω := by
  intro hall
  let φ : ℝ → ℂ := Set.indicator (Set.Ico (0 : ℝ) 1) (fun _ ↦ (1 : ℂ))
  have hmem : MemLp φ 2 volume := Gabor.memWienerShiftSpace_indicator_Ico.memLp_two
  have hsq : ((0 : ℝ), (1 / 4 : ℝ)) ∈ unitSquare :=
    mem_unitSquare_iff.mpr ⟨⟨le_rfl, zero_lt_one⟩, ⟨by norm_num, by norm_num⟩⟩
  have h := hall φ hmem 0 (1 / 4) hsq 0
  have hz0 : zakFun φ 0 (1 / 4) = 1 := by
    rw [zakFun_def]; exact Gabor.zakTransform_indicator_Ico ⟨le_rfl, zero_lt_one⟩ (1 / 4)
  simp only [zakFun_unitTranslateFun, Int.cast_zero, add_zero, mul_zero, hz0] at h
  rw [zero_mul, Complex.exp_zero, one_mul] at h
  have harg :
      -2 * (Real.pi : ℂ) * ((1 / 4 : ℝ) : ℂ) * Complex.I = -Real.pi / 2 * Complex.I := by
    push_cast; ring
  rw [harg, Complex.exp_neg_pi_div_two_mul_I] at h
  have him := congrArg Complex.im h
  simp at him

/-- Disproof of the literal `[ZT\varphi](t + j, \omega) = e^{2\pi \omega j i} [Z\varphi](t, \omega)`
formula in `hrt.tex:292`: on the genuine `W(ℝ) ⊂ L²(ℝ)` window `φ = 1_{[0, 1)}` at
`(t, ω) = (0, 1/4)`, `j = 0`, the left-hand side is `-i` while the right-hand side is `1`. -/
theorem not_literal_propZacT_bullet4 :
    ¬ ∀ (φ : ℝ → ℂ) (t ω : ℝ) (j : ℤ),
      zakFun (translateFun 1 φ) (t + (j : ℝ)) ω =
        Complex.exp (2 * Real.pi * (ω : ℂ) * (j : ℂ) * Complex.I) * zakFun φ t ω :=
  fun hall ↦ not_literal_propZacT_bullet4_memLp (fun φ _ t ω _ j ↦ hall φ t ω j)

/-- Lemma 1, bullet 5 (`hrt.tex:295`, repaired periodicity of `Z`):
for any integer `j`, `[Z\varphi](t, \omega + j) = [Z\varphi](t, \omega)`. -/
theorem zakFun_add_int_right (φ : ℝ → ℂ) (t ω : ℝ) (j : ℤ) :
    zakFun φ t (ω + (j : ℝ)) = zakFun φ t ω := by
  rw [zakFun_def, zakFun_def]; exact Gabor.zakTransform_add_int_right φ t ω j

/-- Lemma 1, bullet 5 (`hrt.tex:295`, repaired form for `ZT\varphi`):
for any integer `j`, `[ZT\varphi](t, \omega + j) = [ZT\varphi](t, \omega)`. -/
theorem zakFun_unitTranslateFun_add_int_right (φ : ℝ → ℂ) (t ω : ℝ) (j : ℤ) :
    zakFun (translateFun 1 φ) t (ω + (j : ℝ)) = zakFun (translateFun 1 φ) t ω :=
  zakFun_add_int_right (translateFun 1 φ) t ω j

/-- In-domain disproof of the literal `[ZT\varphi](t, \omega + j) = [Z\varphi](t, \omega)`
formula in `hrt.tex:295` under the standing hypotheses `φ ∈ L²(ℝ)` and `(t, ω) ∈ [0, 1)²`
(`hrt.tex:281`), using `φ = 1_{[0, 1)} ∈ W(ℝ) ⊂ L²(ℝ)` at `(0, 1/4)`, `j = 0`. -/
theorem not_literal_propZacT_bullet5_memLp :
    ¬ ∀ (φ : ℝ → ℂ), MemLp φ 2 volume → ∀ (t ω : ℝ), (t, ω) ∈ unitSquare → ∀ (j : ℤ),
      zakFun (translateFun 1 φ) t (ω + (j : ℝ)) = zakFun φ t ω := by
  intro hall
  let φ : ℝ → ℂ := Set.indicator (Set.Ico (0 : ℝ) 1) (fun _ ↦ (1 : ℂ))
  have hmem : MemLp φ 2 volume := Gabor.memWienerShiftSpace_indicator_Ico.memLp_two
  have hsq : ((0 : ℝ), (1 / 4 : ℝ)) ∈ unitSquare :=
    mem_unitSquare_iff.mpr ⟨⟨le_rfl, zero_lt_one⟩, ⟨by norm_num, by norm_num⟩⟩
  have h := hall φ hmem 0 (1 / 4) hsq 0
  have hz0 : zakFun φ 0 (1 / 4) = 1 := by
    rw [zakFun_def]; exact Gabor.zakTransform_indicator_Ico ⟨le_rfl, zero_lt_one⟩ (1 / 4)
  simp only [zakFun_unitTranslateFun, Int.cast_zero, add_zero, hz0] at h
  have harg :
      -2 * (Real.pi : ℂ) * ((1 / 4 : ℝ) : ℂ) * Complex.I = -Real.pi / 2 * Complex.I := by
    push_cast; ring
  rw [harg, Complex.exp_neg_pi_div_two_mul_I] at h
  have him := congrArg Complex.im h
  simp at him

/-- Disproof of the literal `[ZT\varphi](t, \omega + j) = [Z\varphi](t, \omega)` formula in
`hrt.tex:295`: on `φ = 1_{[0, 1)} ∈ W(ℝ) ⊂ L²(ℝ)` at `(t, ω) = (0, 1/4)`, `j = 0`, the left-hand
side is `-i` while the right-hand side is `1`. -/
theorem not_literal_propZacT_bullet5 :
    ¬ ∀ (φ : ℝ → ℂ) (t ω : ℝ) (j : ℤ),
      zakFun (translateFun 1 φ) t (ω + (j : ℝ)) = zakFun φ t ω :=
  fun hall ↦ not_literal_propZacT_bullet5_memLp (fun φ _ t ω _ j ↦ hall φ t ω j)

/-- Lemma 1, bullet 6 (`hrt.tex:297-299`, `W₀(ℝ)` case):
if `φ ∈ W₀(ℝ)`, then `Zφ` is continuous on `ℝ²`. -/
theorem continuous_zakFun_of_memWienerCont {φ : ℝ → ℂ} (hφ : MemWienerCont φ) :
    Continuous (fun z : ℝ × ℝ ↦ zakFun φ z.1 z.2) := by
  simp_rw [zakFun_def]
  exact (memWienerCont_iff.mp hφ).memWienerShiftSpace.continuous_zakTransform hφ.continuous

/-- Lemma 1, bullet 6 (`hrt.tex:297-299`, `𝒮(ℝ)` case):
if `φ ∈ 𝒮(ℝ)`, then `Zφ` is continuous on `ℝ²`. -/
theorem continuous_zakFun_of_schwartz (φ : 𝓢(ℝ, ℂ)) :
    Continuous (fun z : ℝ × ℝ ↦ zakFun φ z.1 z.2) :=
  continuous_zakFun_of_memWienerCont (schwartz_memWienerCont φ)

/-- Lemma 1, bullet 6 (`hrt.tex:297-299`, combined form):
if `φ ∈ W₀(ℝ)` or `φ ∈ 𝒮(ℝ)`, then `Zφ` is continuous on `ℝ²`. -/
theorem continuous_zakFun_of_memWienerOrSchwartz {φ : ℝ → ℂ} (hφ : MemWienerOrSchwartz φ) :
    Continuous (fun z : ℝ × ℝ ↦ zakFun φ z.1 z.2) :=
  continuous_zakFun_of_memWienerCont hφ.memWienerCont

/-- Lemma 1, bullet 7 (`hrt.tex:301-303`, closed square `[0, 1]²`):
if `Zφ` is continuous on `ℝ²`, then `Zφ` has a zero in `[0, 1]²`. -/
theorem exists_zakFun_eq_zero_mem_unitCube {φ : ℝ → ℂ}
    (hcont : Continuous (fun z : ℝ × ℝ ↦ zakFun φ z.1 z.2)) :
    ∃ z ∈ unitCube, zakFun φ z.1 z.2 = 0 := by
  rw [unitCube_def]
  exact Gabor.exists_mem_Icc_eq_zero_of_quasiPeriodic hcont
    (fun t ω ↦ by simpa using zakFun_add_int_right φ t ω 1)
    (fun t ω ↦ by
      dsimp only
      have h := zakFun_add_int_left φ t ω 1
      rw [Int.cast_one] at h; rw [h]; congr 2; ring)

/-- Lemma 1, bullet 7 (`hrt.tex:301-303`, half-open square `[0, 1)²`):
if `Zφ` is continuous on `ℝ²`, then `Zφ` has a zero in `[0, 1)²`. -/
theorem exists_zakFun_eq_zero_mem_unitSquare {φ : ℝ → ℂ}
    (hcont : Continuous (fun z : ℝ × ℝ ↦ zakFun φ z.1 z.2)) :
    ∃ z ∈ unitSquare, zakFun φ z.1 z.2 = 0 := by
  rw [unitSquare_def]
  exact Gabor.exists_mem_Ico_eq_zero_of_quasiPeriodic hcont
    (fun t ω ↦ by simpa using zakFun_add_int_right φ t ω 1)
    (fun t ω ↦ by
      dsimp only
      have h := zakFun_add_int_left φ t ω 1
      rw [Int.cast_one] at h; rw [h]; congr 2; ring)

/-- For every `φ ∈ W₀(ℝ) ∪ 𝒮(ℝ)`, the zero set `zero(Zφ) ⊆ [0, 1)²` is nonempty. -/
theorem zakZeroSet_nonempty_of_memWienerOrSchwartz {φ : ℝ → ℂ} (hφ : MemWienerOrSchwartz φ) :
    (zakZeroSet φ).Nonempty := by
  rw [zakZeroSet_def]
  exact exists_zakFun_eq_zero_mem_unitSquare (continuous_zakFun_of_memWienerOrSchwartz hφ)

end ZakTransformLemma

end Papers.arxiv_2110_04053

end
