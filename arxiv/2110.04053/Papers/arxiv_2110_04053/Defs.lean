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

public import PaperLib.Analysis.Gabor.LinearIndependence
public import PaperLib.Analysis.Gabor.WienerAmalgam
public import Papers.arxiv_2110_04053.OrbitDynamics

import TauCeti.MeasureTheory.Function.Lp.Multiplication

/-!
# Definitions for Okoudjou–Oussa (`arXiv:2110.04053v4`)

Core definitions and basic API for *The HRT conjecture for two classes of special configurations*
(`arXiv:2110.04053v4`), built on canonical carriers from `PaperLib.Analysis.Gabor` and
`Papers.arxiv_2110_04053.OrbitDynamics`:

- Time-frequency operators `translateFun`, `modulateFun`, `timeFreqFun`, `translateOp`,
  `modulateOp`, `timeFreqOp`, `unitTranslateOp`, `unitModulateOp` matching the paper's sign
  convention $(M_y T_x f)(t) = e^{-2\pi i y t} f(t - x)$.
- Gabor systems `gaborSystem`, the Heil–Ramanathan–Topiwala conjecture `HRTConjecture`, and the
  unconditional collinear case `collinear_gaborSystem_linearIndependent`.
- Wiener amalgam spaces `wienerNorm`, `MemWiener`, `MemWienerCont`, `MemWienerOrSchwartz`, and
  inclusions $\mathcal{S}(\mathbb{R}) \subsetneq W_0(\mathbb{R}) \subsetneq L^1(\mathbb{R}) \cap
  L^2(\mathbb{R})$.
- Zak transform `zakFun`, `zakOp`, zero set `zakZeroSet`, integer-lattice Gabor operator `JOp`,
  and trigonometric polynomial `trigPoly`.

## Source correspondence

Corresponds to `arXiv:2110.04053v4` (`hrt.tex`):

- Lines 126--131: time-frequency shift $(M_y T_x f)(t) = e^{-2\pi i y t} f(t - x)$.
- Lines 146--151, 170--179: finite Gabor system $\mathcal{G}(f, \Lambda)$, HRT Conjecture, and
  collinear configuration case.
- Lines 214--230: Wiener amalgam spaces $W(\mathbb{R})$, $W_0(\mathbb{R})$, and strict
  inclusions $\mathcal{S}(\mathbb{R}) \subsetneq W_0(\mathbb{R}) \subsetneq L^1(\mathbb{R}) \cap
  L^2(\mathbb{R})$.
- Lines 267--275, 320--324, 344: operator $J = \sum_{k=1}^N c_k M_{y_k} T_{x_k}$, Zak transform
  $Zf$, trigonometric polynomial $p(t, \omega)$, and zero set $\mathrm{zero}(Zf)$.

## Formalization Notes

None.
-/

public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal SchwartzMap

namespace Papers.arxiv_2110_04053

section TimeFrequencyOperators

/-- Translation operator `(T_x f)(t) = f(t - x)` on functions `ℝ → ℂ`. -/
def translateFun (x : ℝ) (f : ℝ → ℂ) : ℝ → ℂ := Gabor.translateFun x f
theorem translateFun_def (x : ℝ) (f : ℝ → ℂ) :
    translateFun x f = Gabor.translateFun x f := by rfl

@[simp, grind =]
theorem translateFun_apply (x : ℝ) (f : ℝ → ℂ) (t : ℝ) : translateFun x f t = f (t - x) := by
  rw [translateFun_def, Gabor.translateFun_apply]

/-- Modulation operator `(M_y f)(t) = exp (-2π i y t) * f(t)` on functions `ℝ → ℂ`. -/
def modulateFun (y : ℝ) (f : ℝ → ℂ) : ℝ → ℂ := Gabor.modulateFun (-y) f
theorem modulateFun_def (y : ℝ) (f : ℝ → ℂ) :
    modulateFun y f = Gabor.modulateFun (-y) f := by rfl

@[simp, grind =]
theorem modulateFun_apply (y : ℝ) (f : ℝ → ℂ) (t : ℝ) :
    modulateFun y f t = Complex.exp (-2 * Real.pi * Complex.I * (y : ℂ) * (t : ℂ)) * f t := by
  rw [modulateFun_def, Gabor.modulateFun_apply]; congr 2; push_cast; ring

/-- Joint time-frequency shift `(M_y T_x f)(t) = exp (-2π i y t) * f(t - x)` (`hrt.tex:129`). -/
def timeFreqFun (y x : ℝ) (f : ℝ → ℂ) : ℝ → ℂ := Gabor.timeFreqShiftFun x (-y) f
theorem timeFreqFun_def (y x : ℝ) (f : ℝ → ℂ) :
    timeFreqFun y x f = Gabor.timeFreqShiftFun x (-y) f := by rfl

@[simp, grind =]
theorem timeFreqFun_apply (y x : ℝ) (f : ℝ → ℂ) (t : ℝ) :
    timeFreqFun y x f t =
      Complex.exp (-2 * Real.pi * Complex.I * (y : ℂ) * (t : ℂ)) * f (t - x) := by
  rw [timeFreqFun_def, Gabor.timeFreqShiftFun_apply]; congr 2; push_cast; ring

/-- Composition identity `M_y (T_x f) = M_y T_x f` on functions `ℝ → ℂ`. -/
theorem modulateFun_translateFun (y x : ℝ) (f : ℝ → ℂ) :
    modulateFun y (translateFun x f) = timeFreqFun y x f := by
  ext t; simp

/-- Unitary translation operator `T_x` on `L²(ℝ, ℂ)`. -/
def translateOp (x : ℝ) :
    Lp ℂ 2 (volume : Measure ℝ) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  Gabor.translateLp x
theorem translateOp_def (x : ℝ) : translateOp x = Gabor.translateLp x := by rfl

/-- Unitary modulation operator `M_y` on `L²(ℝ, ℂ)` with sign `exp (-2π i y t)`. -/
def modulateOp (y : ℝ) :
    Lp ℂ 2 (volume : Measure ℝ) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  Gabor.modulateLp (-y)
theorem modulateOp_def (y : ℝ) : modulateOp y = Gabor.modulateLp (-y) := by rfl

/-- Unitary time-frequency shift `M_y T_x` on `L²(ℝ, ℂ)` (`hrt.tex:129`). -/
def timeFreqOp (y x : ℝ) :
    Lp ℂ 2 (volume : Measure ℝ) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  Gabor.timeFreqShiftLp x (-y)
theorem timeFreqOp_def (y x : ℝ) : timeFreqOp y x = Gabor.timeFreqShiftLp x (-y) := by rfl

/-- Unit translation operator `T = T_1` on `L²(ℝ, ℂ)` (`hrt.tex:285`). -/
def unitTranslateOp :
    Lp ℂ 2 (volume : Measure ℝ) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  translateOp 1
theorem unitTranslateOp_def : unitTranslateOp = translateOp 1 := by rfl

/-- Unit modulation operator `M = M_1` on `L²(ℝ, ℂ)` (`hrt.tex:287`). -/
def unitModulateOp :
    Lp ℂ 2 (volume : Measure ℝ) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  modulateOp 1
theorem unitModulateOp_def : unitModulateOp = modulateOp 1 := by rfl

/-- Factorization `M_y T_x = M_y ∘ T_x` on `L²(ℝ, ℂ)`. -/
theorem timeFreqOp_apply (y x : ℝ) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    timeFreqOp y x f = modulateOp y (translateOp x f) :=
  Gabor.timeFreqShiftLp_apply x (-y) f

/-- Almost-everywhere representative of `translateOp x f`. -/
theorem coeFn_translateOp (x : ℝ) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    (⇑(translateOp x f) : ℝ → ℂ) =ᵐ[volume] translateFun x f :=
  Gabor.coeFn_translateLp x f

/-- Almost-everywhere representative of `modulateOp y f`. -/
theorem coeFn_modulateOp (y : ℝ) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    (⇑(modulateOp y f) : ℝ → ℂ) =ᵐ[volume] modulateFun y f := by
  filter_upwards [Gabor.coeFn_modulateLp (-y) f] with t ht
  rw [modulateOp_def, ht]; simp [Gabor.modulateFun_apply]

/-- Almost-everywhere representative of `timeFreqOp y x f`. -/
theorem coeFn_timeFreqOp (y x : ℝ) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    (⇑(timeFreqOp y x f) : ℝ → ℂ) =ᵐ[volume] timeFreqFun y x f := by
  filter_upwards [Gabor.coeFn_timeFreqShiftLp x (-y) f] with t ht
  rw [timeFreqOp_def, ht]; simp [Gabor.timeFreqShiftFun_apply]

/-- `timeFreqOp y x` acts on `MemLp` representatives by `timeFreqFun y x`. -/
theorem timeFreqOp_toLp (y x : ℝ) {g : ℝ → ℂ} (hg : MemLp g 2 volume) :
    ∃ hgf : MemLp (timeFreqFun y x g) 2 volume,
      timeFreqOp y x (hg.toLp g) = hgf.toLp (timeFreqFun y x g) := by
  have hae : (⇑(timeFreqOp y x (hg.toLp g)) : ℝ → ℂ) =ᵐ[volume] timeFreqFun y x g := by
    filter_upwards [Gabor.coeFn_timeFreqShiftLp_toLp x (-y) hg] with t ht
    rw [timeFreqOp_def, ht]; simp [Gabor.timeFreqShiftFun_apply]
  have hgf : MemLp (timeFreqFun y x g) 2 volume :=
    (Lp.memLp (timeFreqOp y x (hg.toLp g))).ae_eq hae
  exact ⟨hgf, Lp.ext (hae.trans (hgf.coeFn_toLp.symm))⟩

end TimeFrequencyOperators

section GaborSystemAndHRT

/-- The Gabor system `𝒢(f, Λ) = {M_y T_x f : (x, y) ∈ Λ}` in `L²(ℝ, ℂ)` (`hrt.tex:149`). -/
def gaborSystem (f : Lp ℂ 2 (volume : Measure ℝ)) (Λ : Set (ℝ × ℝ)) :
    ↥Λ → Lp ℂ 2 (volume : Measure ℝ) :=
  fun p ↦ timeFreqOp p.1.2 p.1.1 f
theorem gaborSystem_def (f : Lp ℂ 2 (volume : Measure ℝ)) (Λ : Set (ℝ × ℝ)) :
    gaborSystem f Λ = fun p ↦ timeFreqOp p.1.2 p.1.1 f := by rfl

@[simp, grind =]
theorem gaborSystem_apply (f : Lp ℂ 2 (volume : Measure ℝ)) (Λ : Set (ℝ × ℝ)) (p : ↥Λ) :
    gaborSystem f Λ p = timeFreqOp p.1.2 p.1.1 f := by rfl

/-- The **Heil–Ramanathan–Topiwala (HRT) Conjecture** (`hrt.tex:170-174`): for every finite set
`Λ ⊆ ℝ × ℝ` and every nonzero `f ∈ L²(ℝ, ℂ)`, `{M_y T_x f : (x, y) ∈ Λ}` is `ℂ`-linearly
independent in `L²(ℝ, ℂ)`. -/
def HRTConjecture : Prop :=
  ∀ (Λ : Set (ℝ × ℝ)), Λ.Finite →
    ∀ (f : Lp ℂ 2 (volume : Measure ℝ)), f ≠ 0 → LinearIndependent ℂ (gaborSystem f Λ)
theorem hrtConjecture_def : HRTConjecture = ∀ (Λ : Set (ℝ × ℝ)), Λ.Finite →
    ∀ (f : Lp ℂ 2 (volume : Measure ℝ)), f ≠ 0 → LinearIndependent ℂ (gaborSystem f Λ) := by rfl

@[simp, grind =]
theorem hrtConjecture_iff : HRTConjecture ↔ ∀ (Λ : Set (ℝ × ℝ)), Λ.Finite →
    ∀ (f : Lp ℂ 2 (volume : Measure ℝ)), f ≠ 0 → LinearIndependent ℂ (gaborSystem f Λ) := Iff.rfl

/-- Equivalence between `Papers.arxiv_2110_04053.HRTConjecture` and `Gabor.HRTConjecture`. -/
theorem hrtConjecture_iff_gaborHRTConjecture : HRTConjecture ↔ Gabor.HRTConjecture := by
  rw [hrtConjecture_iff, Gabor.hrtConjecture_iff]
  let flip : ℝ × ℝ → ℝ × ℝ := fun p ↦ (p.1, -p.2)
  have hflip_inv : Function.Involutive flip := fun p ↦ Prod.ext rfl (neg_neg p.2)
  refine ⟨fun h Λ hΛ f hf ↦ ?_, fun h Λ hΛ f hf ↦ ?_⟩
  · have hΛ' : (flip '' Λ).Finite := hΛ.image flip
    have hli := (h (flip '' Λ) hΛ' f hf).comp
      (fun p : ↥Λ ↦ ⟨flip p.1, ⟨p.1, p.2, rfl⟩⟩)
      (fun _ _ hpq ↦ Subtype.ext (hflip_inv.injective (congrArg Subtype.val hpq)))
    convert hli using 1; ext p : 1
    simp [gaborSystem_apply, timeFreqOp_def, flip]
  · have hΛ' : (flip '' Λ).Finite := hΛ.image flip
    have hli := (h (flip '' Λ) hΛ' f hf).comp
      (fun p : ↥Λ ↦ ⟨flip p.1, ⟨p.1, p.2, rfl⟩⟩)
      (fun _ _ hpq ↦ Subtype.ext (hflip_inv.injective (congrArg Subtype.val hpq)))
    convert hli using 1; ext p : 1
    simp [gaborSystem_apply, timeFreqOp_def, flip]

/-- Unconditional HRT theorem for collinear configurations `Λ ⊆ ℝ × ℝ` (`hrt.tex:176-179`). -/
theorem collinear_gaborSystem_linearIndependent {Λ : Set (ℝ × ℝ)}
    (hline : ∃ a b c : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ ∀ p ∈ Λ, a * p.1 + b * p.2 = c)
    {f : Lp ℂ 2 (volume : Measure ℝ)} (hf : f ≠ 0) :
    LinearIndependent ℂ (gaborSystem f Λ) := by
  obtain ⟨a, b, c, hab, hΛ⟩ := hline
  let flip : ℝ × ℝ → ℝ × ℝ := fun p ↦ (p.1, -p.2)
  have hflip_inv : Function.Involutive flip := fun p ↦ Prod.ext rfl (neg_neg p.2)
  have hline' : ∃ a' b' c' : ℝ, (a' ≠ 0 ∨ b' ≠ 0) ∧ ∀ q ∈ flip '' Λ, a' * q.1 + b' * q.2 = c' := by
    refine ⟨a, -b, c, hab.imp id neg_ne_zero.mpr, ?_⟩
    rintro _ ⟨p, hp, rfl⟩; dsimp only [flip]; linarith [hΛ p hp]
  have hli := (Gabor.heil_ramanathan_topiwala_collinear hline' hf).comp
    (fun p : ↥Λ ↦ ⟨flip p.1, ⟨p.1, p.2, rfl⟩⟩)
    (fun _ _ hpq ↦ Subtype.ext (hflip_inv.injective (congrArg Subtype.val hpq)))
  convert hli using 1; ext p : 1
  simp [gaborSystem_apply, timeFreqOp_def, flip]

end GaborSystemAndHRT

section WienerAmalgamSpaces

/-- Wiener amalgam norm `‖f‖_{W(ℝ)} = ∑' n : ℤ, essSup_{x ∈ [0, 1]} ‖f (x + n)‖ₑ`
(`hrt.tex:220`). -/
def wienerNorm (f : ℝ → ℂ) : ℝ≥0∞ := Gabor.wienerAmalgamNorm f
theorem wienerNorm_def (f : ℝ → ℂ) : wienerNorm f = Gabor.wienerAmalgamNorm f := by rfl

/-- The Wiener amalgam space `W(ℝ)` (`hrt.tex:217-222`). -/
def MemWiener (f : ℝ → ℂ) : Prop := Gabor.MemWienerAmalgam f
theorem memWiener_def (f : ℝ → ℂ) : MemWiener f = Gabor.MemWienerAmalgam f := by rfl

@[simp, grind =]
theorem memWiener_iff {f : ℝ → ℂ} : MemWiener f ↔ Gabor.MemWienerAmalgam f := Iff.rfl

/-- The continuous Wiener amalgam space `W₀(ℝ) = C(ℝ) ∩ W(ℝ)` (`hrt.tex:224`). -/
def MemWienerCont (f : ℝ → ℂ) : Prop := Gabor.MemWienerAmalgamCont f
theorem memWienerCont_def (f : ℝ → ℂ) : MemWienerCont f = Gabor.MemWienerAmalgamCont f := by rfl

@[simp, grind =]
theorem memWienerCont_iff {f : ℝ → ℂ} : MemWienerCont f ↔ Gabor.MemWienerAmalgamCont f := Iff.rfl

/-- Hypothesis of Theorem 2 (`hrt.tex:236`): `f ∈ W₀(ℝ)` or `f ∈ 𝒮(ℝ)`. -/
def MemWienerOrSchwartz (f : ℝ → ℂ) : Prop := MemWienerCont f ∨ ∃ φ : 𝓢(ℝ, ℂ), f = φ
theorem memWienerOrSchwartz_def (f : ℝ → ℂ) :
    MemWienerOrSchwartz f = (MemWienerCont f ∨ ∃ φ : 𝓢(ℝ, ℂ), f = φ) := by rfl

@[simp, grind =]
theorem memWienerOrSchwartz_iff {f : ℝ → ℂ} :
    MemWienerOrSchwartz f ↔ MemWienerCont f ∨ ∃ φ : 𝓢(ℝ, ℂ), f = φ := Iff.rfl

/-- Every Schwartz function belongs to `W₀(ℝ)` (`hrt.tex:228`). -/
theorem schwartz_memWienerCont (φ : 𝓢(ℝ, ℂ)) : MemWienerCont φ :=
  Gabor.memWienerAmalgamCont_schwartz φ

/-- Every function in `W₀(ℝ) ∪ 𝒮(ℝ)` belongs to `W₀(ℝ)`. -/
theorem MemWienerOrSchwartz.memWienerCont {f : ℝ → ℂ} (hf : MemWienerOrSchwartz f) :
    MemWienerCont f := by
  rcases hf with hfW | ⟨φ, rfl⟩
  · exact hfW
  · exact schwartz_memWienerCont φ

/-- Every function in `W₀(ℝ)` is continuous. -/
theorem MemWienerCont.continuous {f : ℝ → ℂ} (hf : MemWienerCont f) : Continuous f :=
  Gabor.MemWienerAmalgamCont.continuous hf

/-- Every function in `W₀(ℝ)` belongs to `L¹(ℝ, ℂ)` (`hrt.tex:228`). -/
theorem MemWienerCont.integrable {f : ℝ → ℂ} (hf : MemWienerCont f) : Integrable f volume :=
  Gabor.MemWienerAmalgamCont.integrable hf

/-- Every function in `W₀(ℝ)` belongs to `L²(ℝ, ℂ)` (`hrt.tex:229`). -/
theorem MemWienerCont.memLp_two {f : ℝ → ℂ} (hf : MemWienerCont f) : MemLp f 2 volume :=
  Gabor.MemWienerAmalgamCont.memLp_two hf

/-- Canonical `L²(ℝ, ℂ)` element associated with `f ∈ W₀(ℝ)`. -/
def MemWienerCont.toLp {f : ℝ → ℂ} (hf : MemWienerCont f) : Lp ℂ 2 (volume : Measure ℝ) :=
  hf.memLp_two.toLp f
theorem MemWienerCont.toLp_def {f : ℝ → ℂ} (hf : MemWienerCont f) :
    hf.toLp = hf.memLp_two.toLp f := by rfl

/-- Two continuous functions in `W₀(ℝ)` have the same `L²(ℝ, ℂ)` class iff they are equal
everywhere on `ℝ`. -/
theorem MemWienerCont.toLp_eq_iff {f g : ℝ → ℂ} (hf : MemWienerCont f) (hg : MemWienerCont g) :
    hf.toLp = hg.toLp ↔ f = g := by
  refine ⟨fun hEq ↦ ?_, fun hEq ↦ by subst hEq; rfl⟩
  have hae : f =ᵐ[volume] g :=
    hf.memLp_two.coeFn_toLp.symm.trans ((Lp.ext_iff.mp hEq).trans hg.memLp_two.coeFn_toLp)
  exact (hf.continuous.ae_eq_iff_eq volume hg.continuous).mp hae

/-- `MemWienerCont.toLp f = 0` iff `f = 0`. -/
theorem MemWienerCont.toLp_eq_zero_iff {f : ℝ → ℂ} (hf : MemWienerCont f) :
    hf.toLp = 0 ↔ f = 0 := by
  have h0 : MemWienerCont 0 := Gabor.memWienerAmalgamCont_zero
  have h0_toLp : h0.toLp = 0 := by
    rw [MemWienerCont.toLp]
    exact Lp.ext (h0.memLp_two.coeFn_toLp.trans (Lp.coeFn_zero ℂ 2 volume).symm)
  simpa [h0_toLp] using hf.toLp_eq_iff h0

/-- Closure of `W₀(ℝ)` under `0`, addition, scalar multiplication, and time-frequency shifts. -/
theorem memWienerCont_zero : MemWienerCont 0 := Gabor.memWienerAmalgamCont_zero

theorem MemWienerCont.add {f g : ℝ → ℂ} (hf : MemWienerCont f) (hg : MemWienerCont g) :
    MemWienerCont (fun t ↦ f t + g t) :=
  Gabor.MemWienerAmalgamCont.add hf hg

theorem MemWienerCont.const_mul {f : ℝ → ℂ} (hf : MemWienerCont f) (c : ℂ) :
    MemWienerCont (fun t ↦ c * f t) :=
  Gabor.MemWienerAmalgamCont.const_mul hf c

theorem MemWienerCont.timeFreqFun {f : ℝ → ℂ} (hf : MemWienerCont f) (y x : ℝ) :
    MemWienerCont (timeFreqFun y x f) :=
  Gabor.MemWienerAmalgamCont.timeFreqShiftFun hf x (-y)

/-- Strictness of `𝒮(ℝ) ⊊ W₀(ℝ)` (`hrt.tex:228`). -/
theorem exists_memWienerCont_not_schwartz :
    ∃ f : ℝ → ℂ, MemWienerCont f ∧ ¬ ∃ φ : 𝓢(ℝ, ℂ), f = φ :=
  Gabor.exists_memWienerAmalgamCont_not_schwartz

/-- Strictness of `W₀(ℝ) ⊊ C(ℝ) ∩ L¹(ℝ) ∩ L²(ℝ)` (`hrt.tex:228-229`). -/
theorem exists_cont_integrable_memLp_two_not_memWienerCont :
    ∃ f : ℝ → ℂ, Continuous f ∧ Integrable f volume ∧ MemLp f 2 volume ∧ ¬ MemWienerCont f :=
  Gabor.exists_continuous_integrable_memLp_two_not_memWienerAmalgamCont

end WienerAmalgamSpaces

section ZakAndLatticePolynomials

/-- Pointwise Zak transform `Zf(t, ω) = ∑' k : ℤ, f(t + k) * exp (-2π k ω i)` (`hrt.tex:273`). -/
def zakFun (f : ℝ → ℂ) (t ω : ℝ) : ℂ := Gabor.zakTransform f t ω
theorem zakFun_def (f : ℝ → ℂ) (t ω : ℝ) : zakFun f t ω = Gabor.zakTransform f t ω := by rfl

/-- Explicit series formula `Zf(t, ω) = ∑' k : ℤ, f(t + k) * exp (-2π k ω i)` (`hrt.tex:273`). -/
theorem zakFun_eq_tsum_add (f : ℝ → ℂ) (t ω : ℝ) :
    zakFun f t ω =
      ∑' k : ℤ, f (t + (k : ℝ)) * Complex.exp (-2 * Real.pi * (k : ℂ) * (ω : ℂ) * Complex.I) := by
  rw [zakFun_def, Gabor.zakTransform_def]
  refine (tsum_congr fun m : ℤ ↦ ?_).trans ((Equiv.neg ℤ).tsum_eq
    (fun k : ℤ ↦ f (t + (k : ℝ)) * Complex.exp (-2 * Real.pi * (k : ℂ) * (ω : ℂ) * Complex.I)))
  simp only [Equiv.neg_apply, Int.cast_neg, sub_eq_add_neg]; congr 2; ring

/-- Unitary Zak transform `Z : L²(ℝ, ℂ) ≃ₗᵢ[ℂ] L²([0, 1)², ℂ)` (`hrt.tex:270-271`). -/
def zakOp : Lp ℂ 2 (volume : Measure ℝ) ≃ₗᵢ[ℂ] Lp ℂ 2 Gabor.unitSquareMeasure :=
  Gabor.zakTransformLp
theorem zakOp_def : zakOp = Gabor.zakTransformLp := by rfl

/-- Zero set `zero(Zf) = {z ∈ [0, 1)² : Zf(z.1, z.2) = 0}` of the Zak transform
(`hrt.tex:344`). -/
def zakZeroSet (f : ℝ → ℂ) : Set (ℝ × ℝ) := {z ∈ unitSquare | zakFun f z.1 z.2 = 0}
theorem zakZeroSet_def (f : ℝ → ℂ) :
    zakZeroSet f = {z ∈ unitSquare | zakFun f z.1 z.2 = 0} := by rfl

@[simp, grind =]
theorem mem_zakZeroSet_iff {f : ℝ → ℂ} {z : ℝ × ℝ} :
    z ∈ zakZeroSet f ↔ z ∈ unitSquare ∧ zakFun f z.1 z.2 = 0 := Iff.rfl

/-- `zakZeroSet f` is a subset of `[0, 1)²`. -/
theorem zakZeroSet_subset_unitSquare (f : ℝ → ℂ) : zakZeroSet f ⊆ unitSquare := fun _ hz ↦ hz.1

/-- The finite integer-lattice Gabor operator `J = ∑_{k=1}^N c_k M_{y_k} T_{x_k}`
(`hrt.tex:268`). -/
def latticeTimeFreqSum {N : ℕ} (c : Fin N → ℂ) (x y : Fin N → ℤ)
    (f : Lp ℂ 2 (volume : Measure ℝ)) : Lp ℂ 2 (volume : Measure ℝ) :=
  ∑ k : Fin N, c k • timeFreqOp (y k : ℝ) (x k : ℝ) f
theorem latticeTimeFreqSum_def {N : ℕ} (c : Fin N → ℂ) (x y : Fin N → ℤ)
    (f : Lp ℂ 2 (volume : Measure ℝ)) :
    latticeTimeFreqSum c x y f = ∑ k : Fin N, c k • timeFreqOp (y k : ℝ) (x k : ℝ) f := by rfl

/-- Trigonometric polynomial `p(t, ω) = ∑_{k=1}^N c_k exp (-2π i (y_k t + x_k ω))`
(`hrt.tex:321-323`). -/
def trigPoly {N : ℕ} (c : Fin N → ℂ) (x y : Fin N → ℤ) (t ω : ℝ) : ℂ :=
  ∑ k : Fin N, c k *
    Complex.exp (-2 * Real.pi * Complex.I * ((y k : ℂ) * (t : ℂ) + (x k : ℂ) * (ω : ℂ)))
theorem trigPoly_def {N : ℕ} (c : Fin N → ℂ) (x y : Fin N → ℤ) (t ω : ℝ) :
    trigPoly c x y t ω = ∑ k : Fin N, c k *
      Complex.exp (-2 * Real.pi * Complex.I * ((y k : ℂ) * (t : ℂ) + (x k : ℂ) * (ω : ℂ))) := by
  rfl

/-- Continuity of `p(t, ω)` on `ℝ × ℝ`. -/
theorem continuous_trigPoly {N : ℕ} (c : Fin N → ℂ) (x y : Fin N → ℤ) :
    Continuous (fun z : ℝ × ℝ ↦ trigPoly c x y z.1 z.2) := by
  unfold trigPoly; fun_prop

end ZakAndLatticePolynomials

end Papers.arxiv_2110_04053

end
