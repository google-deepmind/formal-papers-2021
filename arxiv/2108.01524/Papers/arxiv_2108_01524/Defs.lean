module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Maxwell, "Generalising Kapranov's
   theorem for tropical geometry over hyperfields", arXiv:2108.01524,
   https://arxiv.org/abs/2108.01524, DOI: https://doi.org/10.1016/j.jalgebra.2023.09.018.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Hyperstructure.HyperPolynomial
public import PaperLib.Algebra.Hyperstructure.TropComplex
public import PaperLib.Algebra.Hyperstructure.TropicalHyperfield
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.FieldTheory.RatFunc.Basic

import Mathlib.FieldTheory.RatFunc.AsPolynomial

/-!
# Background, Relatively Algebraically Closed Homomorphisms, and Fundamental Examples

This module formalizes the foundational definitions, homomorphism bridges, and motivating examples
from Section 2 (Subsections 2.1–2.4, plus Lemma 2.30) of James Maxwell, *Generalising Kapranov's
theorem for tropical geometry over hyperfields* (`arXiv:2108.01524v3`, *Journal of Algebra* 637
(2024)), on top of the canonical `KrasnerHyperfield`, `HyperringHom`, `HyperPoly`, `MvHyperPoly`,
`TropComplex`, `MaxTropHyper`, `KrasnerHyper`, `SignHyper`, and `PhaseHyper` carriers from
`PaperLib.Algebra.Hyperstructure`, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2108_01524.eta`: the logarithmic-modulus hyperfield homomorphism
  `TropComplex → MaxTropHyper ℝ` (`z ↦ log ‖z‖` for `z ≠ 0`, `0 ↦ -∞`).
- `Papers.arxiv_2108_01524.norm_lt_of_eta_lt`: pullback strict-order preservation along `eta`.
- `Papers.arxiv_2108_01524.eval_ofFin_three`: reusable quadratic evaluation formula over any
  `KrasnerHyperring`.
- `Papers.arxiv_2108_01524.IsRelAlgClosed`: relatively algebraically closed (RAC) hyperfield
  homomorphisms and univariate variety equality `IsRelAlgClosed.variety_map_eq_image`.
- `Papers.arxiv_2108_01524.isRelAlgClosed_ratFuncInclHom`,
  `Papers.arxiv_2108_01524.not_surjective_ratFuncInclHom`: non-surjective RAC field embedding
  `K ↪ K(X)` (including `ℚ ↪ ℚ(X)`).
- `Papers.arxiv_2108_01524.IsHyperfieldAlgClosed`,
  `Papers.arxiv_2108_01524.isHyperfieldAlgClosed_iff_isRelAlgClosed_ofHyperfield`,
  `Papers.arxiv_2108_01524.isHyperfieldAlgClosed_maxTropHyper_real`: algebraic closure of
  hyperfields, characterization via `H → KrasnerHyper`, and algebraic closure of `MaxTropHyper ℝ`.
- `Papers.arxiv_2108_01524.not_isRelAlgClosed_signOfReal`,
  `Papers.arxiv_2108_01524.ofAngle_mem_variety_phase_quadratic`,
  `Papers.arxiv_2108_01524.not_isRelAlgClosed_phaseOfComplex`: explicit non-RAC counterexamples
  for `sgn : ℝ → 𝕊` and `ph : ℂ → ℙ`.

## Source correspondence

`main.tex` (`arXiv:2108.01524v3`):
- Section 2.1–2.3: canonical hyperfields, homomorphisms, and `eta : TropComplex → MaxTropHyper ℝ`.
- Section 2.4: univariate
  examples over `𝕂`, `𝕊`, and `ℝ`, `IsRelAlgClosed`, `K ↪ K(X)` non-surjective RAC example,
  `IsHyperfieldAlgClosed`, Krasner RAC equivalence, and non-RAC examples `ℝ → 𝕊` and `ℂ → ℙ`.
- Section 2.5: `norm_lt_of_eta_lt`.

## Formalization Notes

None in Sections 2.1–2.4 (see `README.md#formalization-notes` for Section 1 / Section 3).
-/

public section

namespace Papers.arxiv_2108_01524

open Hyperstructure Polynomial

/-! ### Section 1: Logarithmic-Modulus Homomorphism `eta : TropComplex → MaxTropHyper ℝ` -/

private noncomputable def etaFun (z : TropComplex) : MaxTropHyper ℝ := by
  classical
  exact if z = 0 then 0 else MaxTropHyper.ofVal (Real.log ‖z.val‖)

private lemma etaFun_zero : etaFun 0 = 0 := by
  classical
  change (if (0 : TropComplex) = 0 then 0 else _) = 0
  simp

private lemma etaFun_of_ne_zero {z : TropComplex} (hz : z ≠ 0) :
    etaFun z = MaxTropHyper.ofVal (Real.log ‖z.val‖) := by
  classical
  change (if z = 0 then 0 else _) = _
  simp [hz]

private lemma etaFun_le_of_norm_le {u z : TropComplex} (hle : ‖u.val‖ ≤ ‖z.val‖) :
    etaFun u ≤ etaFun z := by
  by_cases hu : u = 0
  · subst hu; rw [etaFun_zero]; exact MaxTropHyper.zero_le _
  · have hpos : 0 < ‖u.val‖ := norm_pos_iff.mpr (mt TropComplex.val_eq_zero_iff.mp hu)
    have hz : z ≠ 0 := fun hz0 ↦ (not_lt_of_ge hle (by simpa [hz0] using hpos)).elim
    rw [etaFun_of_ne_zero hu, etaFun_of_ne_zero hz, MaxTropHyper.ofVal_le_ofVal]
    exact Real.log_le_log hpos hle

private lemma etaFun_lt_of_norm_lt {u z : TropComplex} (hlt : ‖u.val‖ < ‖z.val‖) :
    etaFun u < etaFun z := by
  have hz : z ≠ 0 := fun hz0 ↦
    (not_lt_of_ge (norm_nonneg u.val) (by simpa [hz0] using hlt)).elim
  by_cases hu : u = 0
  · subst hu
    rw [etaFun_zero, etaFun_of_ne_zero hz]
    exact lt_of_le_of_ne (MaxTropHyper.zero_le _) (MaxTropHyper.ofVal_ne_zero _).symm
  · rw [etaFun_of_ne_zero hu, etaFun_of_ne_zero hz, MaxTropHyper.ofVal_lt_ofVal]
    exact Real.log_lt_log (norm_pos_iff.mpr (mt TropComplex.val_eq_zero_iff.mp hu)) hlt

private lemma etaFun_eq_of_norm_eq {u z : TropComplex} (heq : ‖u.val‖ = ‖z.val‖) :
    etaFun u = etaFun z :=
  le_antisymm (etaFun_le_of_norm_le heq.le) (etaFun_le_of_norm_le heq.symm.le)

/-- The logarithmic-modulus hyperfield homomorphism `η : 𝕋ℂ → 𝕋`, sending `0` to `0` (`-∞`) and
every nonzero `z : TropComplex` to `MaxTropHyper.ofVal (Real.log ‖z.val‖)`. -/
noncomputable def eta : HyperringHom TropComplex (MaxTropHyper ℝ) where
  toFun := etaFun
  map_zero' := etaFun_zero
  image_hadd_subset' z w := by
    rintro _ ⟨u, hu, rfl⟩
    by_cases hwz : w = -z
    · subst hwz
      have hneg : etaFun (-z) = etaFun z :=
        etaFun_eq_of_norm_eq (by rw [TropComplex.val_neg, norm_neg])
      rw [TropComplex.hadd_neg_self, Set.mem_ofPred_eq] at hu
      rw [hneg, MaxTropHyper.hadd_self, Set.mem_ofPred_eq]
      exact etaFun_le_of_norm_le hu
    · rcases lt_trichotomy ‖z.val‖ ‖w.val‖ with hlt | heq | hgt
      · rw [TropComplex.hadd_of_norm_lt hlt, Set.mem_singleton_iff] at hu; subst hu
        have heta := etaFun_lt_of_norm_lt hlt
        rw [MaxTropHyper.hadd_of_ne heta.ne, max_eq_right heta.le]; rfl
      · rw [TropComplex.hadd_of_norm_eq heq hwz] at hu
        rw [etaFun_eq_of_norm_eq heq, MaxTropHyper.hadd_self, Set.mem_ofPred_eq]
        exact (etaFun_eq_of_norm_eq (hu.1.trans heq)).le
      · rw [TropComplex.hadd_of_norm_gt hgt, Set.mem_singleton_iff] at hu; subst hu
        have heta := etaFun_lt_of_norm_lt hgt
        rw [MaxTropHyper.hadd_of_ne heta.ne', max_eq_left heta.le]; rfl
  map_mul' z w := by
    by_cases hz : z = 0; · subst hz; simp [etaFun_zero]
    by_cases hw : w = 0; · subst hw; simp [etaFun_zero]
    have hzw : z * w ≠ 0 := mul_ne_zero hz hw
    have hnz : ‖z.val‖ ≠ 0 := norm_ne_zero_iff.mpr (mt TropComplex.val_eq_zero_iff.mp hz)
    have hnw : ‖w.val‖ ≠ 0 := norm_ne_zero_iff.mpr (mt TropComplex.val_eq_zero_iff.mp hw)
    rw [etaFun_of_ne_zero hzw, etaFun_of_ne_zero hz, etaFun_of_ne_zero hw,
      ← MaxTropHyper.ofVal_add, TropComplex.val_mul, norm_mul, Real.log_mul hnz hnw]
  map_one' := by
    rw [etaFun_of_ne_zero one_ne_zero, TropComplex.val_one, norm_one, Real.log_one,
      MaxTropHyper.ofVal_zero]

/-- Unfolding formula for `eta` on nonzero elements of `TropComplex`. -/
@[simp, grind =] theorem eta_of_ne_zero {z : TropComplex} (hz : z ≠ 0) :
    eta z = MaxTropHyper.ofVal (Real.log ‖z.val‖) := etaFun_of_ne_zero hz

/-- `eta` sends `0` to `0`. -/
theorem eta_zero : eta 0 = 0 := eta.map_zero

/-- `eta` is invariant under negation (`eta (-z) = eta z`). -/
theorem eta_neg (z : TropComplex) : eta (-z) = eta z :=
  etaFun_eq_of_norm_eq (by rw [TropComplex.val_neg, norm_neg])

/-- Elements of equal complex modulus have equal image under `eta`. -/
theorem eta_eq_of_norm_eq {z w : TropComplex} (h : ‖z.val‖ = ‖w.val‖) : eta z = eta w :=
  etaFun_eq_of_norm_eq h

/-- Characterization of `eta z = MaxTropHyper.ofVal r` via `‖z.val‖ = Real.exp r`. -/
theorem eta_eq_ofVal_iff {z : TropComplex} {r : ℝ} :
    eta z = MaxTropHyper.ofVal r ↔ ‖z.val‖ = Real.exp r := by
  by_cases hz : z = 0
  · subst hz
    simp only [eta.map_zero, TropComplex.val_zero, norm_zero]
    exact ⟨fun h ↦ absurd h.symm (MaxTropHyper.ofVal_ne_zero r),
      fun h ↦ absurd h.symm (Real.exp_pos r).ne'⟩
  · have hpos : 0 < ‖z.val‖ := norm_pos_iff.mpr (mt TropComplex.val_eq_zero_iff.mp hz)
    rw [eta_of_ne_zero hz, MaxTropHyper.ofVal_inj]
    exact ⟨fun h ↦ by rw [← h, Real.exp_log hpos], fun h ↦ by rw [h, Real.log_exp]⟩

/-- `eta` is surjective onto `MaxTropHyper ℝ`. -/
theorem eta_surjective : Function.Surjective eta := by
  intro b
  rcases MaxTropHyper.eq_zero_or_exists_ofVal b with rfl | ⟨r, rfl⟩
  · exact ⟨0, eta.map_zero⟩
  · refine ⟨⟨(Real.exp r : ℂ)⟩, eta_eq_ofVal_iff.mpr ?_⟩
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos r).le]

/-- Pullback strict-order lemma: if `eta β < eta α`, then `‖β.val‖ < ‖α.val‖`. -/
theorem norm_lt_of_eta_lt {α β : TropComplex} (h : eta β < eta α) : ‖β.val‖ < ‖α.val‖ := by
  by_contra hge
  exact not_le_of_gt h (etaFun_le_of_norm_le (le_of_not_gt hge))

/-- Equal images under `eta` imply equal complex norms. -/
theorem norm_eq_of_eta_eq {α β : TropComplex} (h : eta α = eta β) : ‖α.val‖ = ‖β.val‖ :=
  le_antisymm (le_of_not_gt fun hgt ↦ h.not_gt (etaFun_lt_of_norm_lt hgt))
    (le_of_not_gt fun hlt ↦ h.not_lt (etaFun_lt_of_norm_lt hlt))

/-! ### Section 2: Quadratic Evaluation API and Examples over `𝕂`, `𝕊`, and `ℝ` -/

/-- Degree bound `(HyperPoly.ofFin c).natDegree ≤ n` for any `(n + 1)`-tuple of coefficients. -/
theorem natDegree_ofFin_le {H : Type*} [Zero H] {n : ℕ} (c : Fin (n + 1) → H) :
    (HyperPoly.ofFin c).natDegree ≤ n :=
  HyperPoly.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ by
    simp [show ¬ k < n + 1 by omega]

/-- Evaluation of a quadratic `HyperPoly.ofFin ![c₀, c₁, c₂]` at `a : H`. -/
theorem eval_ofFin_three {H : Type*} [KrasnerHyperring H] (c₀ c₁ c₂ a : H) :
    (HyperPoly.ofFin ![c₀, c₁, c₂]).eval a =
      haddLeft c₀ (HyperAdd.hadd (c₁ * a) (c₂ * a ^ 2)) := by
  have hc0 : (HyperPoly.ofFin ![c₀, c₁, c₂]).coeff 0 = c₀ := by simp
  have hc1 : (HyperPoly.ofFin ![c₀, c₁, c₂]).coeff 1 = c₁ := by simp
  have hc2 : (HyperPoly.ofFin ![c₀, c₁, c₂]).coeff 2 = c₂ := by simp
  rw [HyperPoly.eval_eq_haddFinset_range a (natDegree_ofFin_le ![c₀, c₁, c₂]),
    show (Finset.range 3 : Finset ℕ) = insert 0 (insert 1 {2}) by decide,
    AddCanonicalHypergroup.haddFinset_insert (by decide),
    AddCanonicalHypergroup.haddFinset_insert (by decide),
    AddCanonicalHypergroup.haddFinset_singleton,
    hc0, hc1, hc2, pow_zero, mul_one, pow_one, haddLeft_singleton]

/-- Over `KrasnerHyper`, `p(X) = X² ⊞ X ⊞ 1` evaluates to `Set.univ` at `1` and has `1` as a
root. -/
theorem krasner_quadratic_one_mem_variety :
    (1 : KrasnerHyper) ∈ (HyperPoly.ofFin ![1, 1, 1] : HyperPoly KrasnerHyper).variety ∧
      (HyperPoly.ofFin ![1, 1, 1] : HyperPoly KrasnerHyper).eval 1 = Set.univ := by
  have heval : (HyperPoly.ofFin ![1, 1, 1] : HyperPoly KrasnerHyper).eval 1 = Set.univ := by
    rw [eval_ofFin_three, one_mul, one_pow, one_mul, KrasnerHyper.hadd_one_one]
    ext x
    simp only [mem_haddLeft_iff, Set.mem_univ, iff_true]
    exact ⟨1, Set.mem_insert_of_mem 0 (Set.mem_singleton 1),
      by cases x; exacts [Set.mem_insert 0 {1}, Set.mem_insert_of_mem 0 (Set.mem_singleton 1)]⟩
  exact ⟨HyperPoly.mem_variety_iff.mpr (heval ▸ Set.mem_univ 0), heval⟩

/-- Over `SignHyper`, `p(X) = X² ⊞ X ⊞ -1` evaluates to `Set.univ` at `-1` and has `-1` as a
root. -/
theorem sign_quadratic_neg_one_mem_variety :
    (-1 : SignHyper) ∈ (HyperPoly.ofFin ![-1, 1, 1] : HyperPoly SignHyper).variety ∧
      (HyperPoly.ofFin ![-1, 1, 1] : HyperPoly SignHyper).eval (-1) = Set.univ := by
  have heval : (HyperPoly.ofFin ![-1, 1, 1] : HyperPoly SignHyper).eval (-1) = Set.univ := by
    have h2 : (-1 : SignHyper) ^ 2 = 1 := by decide
    rw [eval_ofFin_three, one_mul, h2, one_mul, SignHyper.hadd_neg_one_one]
    ext x
    simp only [mem_haddLeft_iff, Set.mem_univ, iff_true]
    exact ⟨1, Set.mem_univ 1, by rw [SignHyper.hadd_neg_one_one]; exact Set.mem_univ x⟩
  exact ⟨HyperPoly.mem_variety_iff.mpr (heval ▸ Set.mem_univ 0), heval⟩

/-- Pushing `4X² - 5X + 1 ∈ ℝ[X]` forward along `SignHyper.ofLinearOrderedField ℝ` produces
`X² ⊞ -X ⊞ 1 ∈ 𝕊[X]`. -/
theorem sign_map_real_quadratic_example :
    ((4 * Polynomial.X ^ 2 - 5 * Polynomial.X + 1 : ℝ[X]).toHyperPoly).map
      (SignHyper.ofLinearOrderedField ℝ) = HyperPoly.ofFin ![1, -1, 1] := by
  let q : ℝ[X] := 4 * Polynomial.X ^ 2 - 5 * Polynomial.X + 1
  apply HyperPoly.ext
  rintro (_ | _ | _ | k)
  · rw [HyperPoly.coeff_map, Polynomial.coeff_toHyperPoly,
      show q.coeff 0 = 1 by simp [q, Polynomial.coeff_X_pow, Polynomial.coeff_X],
      show (HyperPoly.ofFin ![1, -1, 1] : HyperPoly SignHyper).coeff 0 = 1 by simp]
    exact SignHyper.ofLinearOrderedField_of_pos (by norm_num : (0 : ℝ) < 1)
  · rw [HyperPoly.coeff_map, Polynomial.coeff_toHyperPoly,
      show q.coeff 1 = -5 by
        simp [q, Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_one],
      show (HyperPoly.ofFin ![1, -1, 1] : HyperPoly SignHyper).coeff 1 = -1 by simp]
    exact SignHyper.ofLinearOrderedField_of_neg (by norm_num : (-5 : ℝ) < 0)
  · rw [HyperPoly.coeff_map, Polynomial.coeff_toHyperPoly,
      show q.coeff 2 = 4 by
        simp [q, Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_one],
      show (HyperPoly.ofFin ![1, -1, 1] : HyperPoly SignHyper).coeff 2 = 1 by simp]
    exact SignHyper.ofLinearOrderedField_of_pos (by norm_num : (0 : ℝ) < 4)
  · rw [HyperPoly.coeff_map, Polynomial.coeff_toHyperPoly,
      show q.coeff (k + 3) = 0 by
        simp [q, Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_one,
          show ¬ k + 3 = 2 by omega],
      show (HyperPoly.ofFin ![1, -1, 1] : HyperPoly SignHyper).coeff (k + 3) = 0 by
        simp [show ¬ k + 3 < 3 by omega]]
    exact SignHyper.ofLinearOrderedField_zero

/-! ### Section 3: Relatively Algebraically Closed (RAC) Homomorphisms and `K ↪ K(X)` -/

/-- A hyperfield homomorphism `f : H₁ → H₂` is *relatively algebraically closed* (RAC) if for every
nonzero univariate polynomial `p : HyperPoly H₁` and every root `b ∈ (p.map f).variety`, there
exists a root `a ∈ p.variety` with `f a = b`. -/
def IsRelAlgClosed {H₁ H₂ : Type*} [KrasnerHyperfield H₁] [KrasnerHyperfield H₂]
    (f : HyperringHom H₁ H₂) : Prop :=
  ∀ p : HyperPoly H₁, p ≠ 0 → ∀ b ∈ (p.map f).variety, ∃ a ∈ p.variety, f a = b

lemma isRelAlgClosed_def {H₁ H₂ : Type*} [KrasnerHyperfield H₁] [KrasnerHyperfield H₂]
    (f : HyperringHom H₁ H₂) :
    IsRelAlgClosed f =
      ∀ p : HyperPoly H₁, p ≠ 0 → ∀ b ∈ (p.map f).variety, ∃ a ∈ p.variety, f a = b := by rfl

@[simp, grind =] theorem isRelAlgClosed_iff {H₁ H₂ : Type*} [KrasnerHyperfield H₁]
    [KrasnerHyperfield H₂] {f : HyperringHom H₁ H₂} :
    IsRelAlgClosed f ↔
      ∀ p : HyperPoly H₁, p ≠ 0 → ∀ b ∈ (p.map f).variety, ∃ a ∈ p.variety, f a = b := by rfl

/-- For any RAC hyperfield homomorphism `f` and nonzero univariate polynomial `p`, the variety of
the pushforward equals the image of the variety: `(p.map f).variety = f '' p.variety`. -/
theorem IsRelAlgClosed.variety_map_eq_image {H₁ H₂ : Type*} [KrasnerHyperfield H₁]
    [KrasnerHyperfield H₂] {f : HyperringHom H₁ H₂} (hf : IsRelAlgClosed f) {p : HyperPoly H₁}
    (hp : p ≠ 0) : (p.map f).variety = f '' p.variety :=
  Set.Subset.antisymm (fun b hb ↦ hf p hp b hb) (HyperPoly.image_variety_subset_variety_map f p)

/-- Canonical hyperfield homomorphism `DiscreteHyper K → DiscreteHyper (RatFunc K)` induced by the
transcendental field inclusion `K ↪ K(X)`. -/
noncomputable def ratFuncInclHom (K : Type*) [Field K] :
    HyperringHom (DiscreteHyper K) (DiscreteHyper (RatFunc K)) :=
  (algebraMap K (RatFunc K)).toHyperringHom

@[simp, grind =] theorem ratFuncInclHom_apply {K : Type*} [Field K] (c : DiscreteHyper K) :
    ratFuncInclHom K c = ⟨algebraMap K (RatFunc K) c.val⟩ :=
  RingHom.toHyperringHom_apply _ c

private lemma map_toHyperPoly_ringHom {K L : Type*} [Field K] [Field L] (φ : K →+* L) (p : K[X]) :
    (p.toHyperPoly).map φ.toHyperringHom = (p.map φ).toHyperPoly := by
  ext n; simp

/-- The transcendental field inclusion `K ↪ K(X)` induces a RAC hyperfield homomorphism. -/
theorem isRelAlgClosed_ratFuncInclHom (K : Type*) [Field K] :
    IsRelAlgClosed (ratFuncInclHom K) := by
  rw [isRelAlgClosed_iff]
  intro p hp ⟨b⟩ hb
  obtain ⟨p₀, rfl⟩ := Polynomial.equivHyperPoly.surjective p
  rw [Polynomial.equivHyperPoly_apply] at hp hb ⊢
  have hp₀ : p₀ ≠ 0 := mt Polynomial.toHyperPoly_eq_zero_iff.mpr hp
  rw [ratFuncInclHom, map_toHyperPoly_ringHom, Polynomial.mem_variety_toHyperPoly_iff,
    Polynomial.IsRoot.def, Polynomial.eval_map, ← Polynomial.aeval_def] at hb
  by_cases hdeg : p₀.natDegree = 0
  · have hc0 : p₀.coeff 0 ≠ 0 := fun h0 ↦
      hp₀ (by rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg, h0, map_zero])
    rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg, Polynomial.aeval_C] at hb
    exact absurd ((algebraMap K (RatFunc K)).injective (hb.trans (map_zero _).symm)) hc0
  · have hn_pos : 0 < p₀.natDegree := Nat.pos_of_ne_zero hdeg
    set n := p₀.natDegree
    let f := b.num
    let g := b.denom
    have hg0 : algebraMap K[X] (RatFunc K) g ≠ 0 := fun h ↦
      RatFunc.denom_ne_zero b ((RatFunc.algebraMap_injective K) (h.trans (map_zero _).symm))
    have hdiv : b = algebraMap K[X] (RatFunc K) f / algebraMap K[X] (RatFunc K) g :=
      (RatFunc.num_div_denom b).symm
    have hclear : (algebraMap K[X] (RatFunc K))
        (∑ i ∈ Finset.range (n + 1), Polynomial.C (p₀.coeff i) * f ^ i * g ^ (n - i)) = 0 := by
      rw [map_sum]
      have hterm : ∀ i ∈ Finset.range (n + 1),
          (algebraMap K[X] (RatFunc K)) (Polynomial.C (p₀.coeff i) * f ^ i * g ^ (n - i)) =
            (algebraMap K (RatFunc K) (p₀.coeff i) * b ^ i) *
              (algebraMap K[X] (RatFunc K) g) ^ n := fun i hi ↦ by
        have hle : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have hgn : (algebraMap K[X] (RatFunc K) g) ^ n =
            (algebraMap K[X] (RatFunc K) g) ^ i * (algebraMap K[X] (RatFunc K) g) ^ (n - i) := by
          rw [← pow_add, Nat.add_sub_cancel' hle]
        have hgi : (algebraMap K[X] (RatFunc K) f) ^ i / (algebraMap K[X] (RatFunc K) g) ^ i *
            (algebraMap K[X] (RatFunc K) g) ^ i = (algebraMap K[X] (RatFunc K) f) ^ i :=
          div_mul_cancel₀ _ (pow_ne_zero i hg0)
        rw [map_mul, map_mul, map_pow, map_pow, ← Polynomial.algebraMap_eq,
          ← IsScalarTower.algebraMap_apply K K[X] (RatFunc K), hdiv, div_pow, hgn]
        linear_combination (algebraMap K (RatFunc K) (p₀.coeff i)) *
          ((algebraMap K[X] (RatFunc K) g) ^ (n - i)) * hgi.symm
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, ← Polynomial.eval₂_eq_sum_range,
        ← Polynomial.aeval_def, hb, zero_mul]
    have hpoly0 : ∑ i ∈ Finset.range (n + 1), Polynomial.C (p₀.coeff i) * f ^ i * g ^ (n - i) =
        0 := (RatFunc.algebraMap_injective K) (hclear.trans (map_zero _).symm)
    rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one] at hpoly0
    have hdvd_cf : g ∣ Polynomial.C (p₀.coeff n) * f ^ n := by
      refine ⟨-∑ i ∈ Finset.range n, Polynomial.C (p₀.coeff i) * f ^ i * g ^ (n - 1 - i), ?_⟩
      have hfactor : ∑ i ∈ Finset.range n, Polynomial.C (p₀.coeff i) * f ^ i * g ^ (n - i) =
          g * ∑ i ∈ Finset.range n, Polynomial.C (p₀.coeff i) * f ^ i * g ^ (n - 1 - i) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hlt : i < n := Finset.mem_range.mp hi
        rw [show n - i = (n - 1 - i) + 1 by omega, pow_succ]
        ring
      rw [hfactor] at hpoly0
      linear_combination hpoly0
    have hcn : p₀.coeff n ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp₀
    have hdvd_fn : g ∣ f ^ n := by
      rcases hdvd_cf with ⟨u, hu⟩
      refine ⟨Polynomial.C (p₀.coeff n)⁻¹ * u, ?_⟩
      calc f ^ n = Polynomial.C (p₀.coeff n)⁻¹ * (Polynomial.C (p₀.coeff n) * f ^ n) := by
            rw [← mul_assoc, ← Polynomial.C_mul, inv_mul_cancel₀ hcn, Polynomial.C_1, one_mul]
        _ = g * (Polynomial.C (p₀.coeff n)⁻¹ * u) := by rw [hu]; ring
    have hunit_g : IsUnit g :=
      ((RatFunc.isCoprime_num_denom b).symm.pow_right).isUnit_of_dvd' (dvd_refl g) hdvd_fn
    have hg1 : g = 1 := (RatFunc.monic_denom b).eq_one_of_isUnit hunit_g
    have hb_poly : b = algebraMap K[X] (RatFunc K) f := by rw [hdiv, hg1, map_one, div_one]
    have hcomp : p₀.comp f = 0 := by
      apply RatFunc.algebraMap_injective K
      rw [map_zero, Polynomial.comp, Polynomial.hom_eval₂]
      have halg : (algebraMap K[X] (RatFunc K)).comp Polynomial.C = algebraMap K (RatFunc K) := by
        ext x; exact (IsScalarTower.algebraMap_apply K K[X] (RatFunc K) x).symm
      rwa [halg, ← hb_poly, ← Polynomial.aeval_def]
    have hf_deg : f.natDegree = 0 := by
      by_contra hf_ne
      have hpos_comp : 0 < (p₀.comp f).natDegree := by
        rw [Polynomial.natDegree_comp]
        exact Nat.mul_pos hn_pos (Nat.pos_of_ne_zero hf_ne)
      rw [hcomp, Polynomial.natDegree_zero] at hpos_comp
      omega
    let c : K := f.coeff 0
    have hfc : f = Polynomial.C c := Polynomial.eq_C_of_natDegree_eq_zero hf_deg
    have hbc : b = algebraMap K (RatFunc K) c := by
      rw [hb_poly, hfc, ← Polynomial.algebraMap_eq,
        ← IsScalarTower.algebraMap_apply K K[X] (RatFunc K)]
    refine ⟨⟨c⟩, Polynomial.mem_variety_toHyperPoly_iff.mpr ?_, ?_⟩
    · rw [hfc] at hcomp
      simpa [Polynomial.IsRoot.def, Polynomial.comp_C] using congrArg (fun q ↦ q.coeff 0) hcomp
    · simp [hbc]

/-- The transcendental field inclusion `K ↪ K(X)` is not surjective (`RatFunc.X` is not in the
range). -/
theorem not_surjective_ratFuncInclHom (K : Type*) [Field K] :
    ¬ Function.Surjective (ratFuncInclHom K) := by
  intro hsurj
  obtain ⟨⟨c⟩, hc⟩ := hsurj ⟨RatFunc.X⟩
  rw [ratFuncInclHom_apply, DiscreteHyper.mk.injEq,
    IsScalarTower.algebraMap_apply K K[X] (RatFunc K), Polynomial.algebraMap_eq,
    ← RatFunc.algebraMap_X] at hc
  have hpoly := (RatFunc.algebraMap_injective K) hc
  have h1 := congrArg (fun q : K[X] ↦ q.coeff 1) hpoly
  simp at h1

/-- Concrete specialization: `ℚ ↪ ℚ(X)` is a RAC hyperfield homomorphism that is not surjective. -/
theorem isRelAlgClosed_and_not_surjective_ratFunc_rat :
    IsRelAlgClosed (ratFuncInclHom ℚ) ∧ ¬ Function.Surjective (ratFuncInclHom ℚ) :=
  ⟨isRelAlgClosed_ratFuncInclHom ℚ, not_surjective_ratFuncInclHom ℚ⟩

/-! ### Section 4: Algebraically Closed Hyperfields, Krasner Criterion, and `MaxTropHyper ℝ` -/

/-- A hyperfield `H` is *algebraically closed* if every univariate polynomial of positive degree
over `H` has a root in `H`. -/
def IsHyperfieldAlgClosed (H : Type*) [KrasnerHyperfield H] : Prop :=
  ∀ p : HyperPoly H, 0 < p.natDegree → p.variety.Nonempty

lemma isHyperfieldAlgClosed_def (H : Type*) [KrasnerHyperfield H] :
    IsHyperfieldAlgClosed H = ∀ p : HyperPoly H, 0 < p.natDegree → p.variety.Nonempty := by rfl

@[simp, grind =] theorem isHyperfieldAlgClosed_iff {H : Type*} [KrasnerHyperfield H] :
    IsHyperfieldAlgClosed H ↔ ∀ p : HyperPoly H, 0 < p.natDegree → p.variety.Nonempty := by rfl

private lemma one_mem_haddFinset_krasner {ι : Type*} {s : Finset ι} {g : ι → KrasnerHyper}
    (hs : s.Nonempty) (hg : ∀ i ∈ s, g i = 1) :
    (1 : KrasnerHyper) ∈ AddCanonicalHypergroup.haddFinset s g := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton i =>
    rw [AddCanonicalHypergroup.haddFinset_singleton, hg i (Finset.mem_singleton_self i)]
    exact Set.mem_singleton 1
  | cons i t hi _ ih =>
    rw [Finset.cons_eq_insert, AddCanonicalHypergroup.haddFinset_insert hi, mem_haddLeft_iff]
    refine ⟨1, ih (fun j hj ↦ hg j (Finset.mem_cons_of_mem hj)), ?_⟩
    rw [hg i (Finset.mem_cons_self i t), KrasnerHyper.hadd_one_one]
    exact Set.mem_insert_of_mem 0 (Set.mem_singleton 1)

private lemma one_mem_variety_krasner_iff {p : HyperPoly KrasnerHyper} (hp : p ≠ 0) :
    (1 : KrasnerHyper) ∈ p.variety ↔ 2 ≤ p.support.card := by
  classical
  have hg1 : ∀ i ∈ p.support, p.coeff i * (1 : KrasnerHyper) ^ i = 1 := fun i hi ↦ by
    rw [one_pow, mul_one]
    exact (KrasnerHyper.eq_zero_or_eq_one _).resolve_left (HyperPoly.mem_support_iff.mp hi)
  rw [HyperPoly.mem_variety_iff, HyperPoly.eval_def]
  constructor
  · intro h0
    by_contra hlt
    have hne : p.support.Nonempty :=
      Finset.nonempty_iff_ne_empty.mpr (mt HyperPoly.support_eq_empty.mp hp)
    rcases Finset.card_le_one_iff_subset_singleton.mp (by omega : p.support.card ≤ 1) with ⟨i, hi⟩
    have hsup : p.support = {i} := Finset.Subset.antisymm hi (by
      rcases hne with ⟨j, hj⟩
      rw [← Finset.mem_singleton.mp (hi hj)]
      exact Finset.singleton_subset_iff.mpr hj)
    rw [hsup, AddCanonicalHypergroup.haddFinset_singleton,
      hg1 i (hsup ▸ Finset.mem_singleton_self i), Set.mem_singleton_iff] at h0
    exact KrasnerHyper.zero_ne_one h0
  · intro hcard
    obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp (by omega : 1 < p.support.card)
    rw [← Finset.insert_erase hi,
      AddCanonicalHypergroup.haddFinset_insert (Finset.notMem_erase i _), mem_haddLeft_iff]
    refine ⟨1, one_mem_haddFinset_krasner ⟨j, Finset.mem_erase.mpr ⟨hij.symm, hj⟩⟩
      (fun k hk ↦ hg1 k (Finset.mem_of_mem_erase hk)), ?_⟩
    rw [hg1 i hi, KrasnerHyper.hadd_one_one]
    exact Set.mem_insert 0 {1}

/-- The Krasner hyperfield `KrasnerHyper` (`𝕂`) is algebraically closed. -/
theorem isHyperfieldAlgClosed_krasnerHyper : IsHyperfieldAlgClosed KrasnerHyper := by
  intro p hdeg
  have hp : p ≠ 0 := fun h ↦ by simp [h] at hdeg
  by_cases hc0 : p.coeff 0 = 0
  · exact ⟨0, HyperPoly.zero_mem_variety_iff.mpr hc0⟩
  · refine ⟨1, (one_mem_variety_krasner_iff hp).mpr ?_⟩
    have h0 : 0 ∈ p.support := HyperPoly.mem_support_iff.mpr hc0
    have hn : p.natDegree ∈ p.support :=
      HyperPoly.mem_support_iff.mpr (HyperPoly.coeff_natDegree_ne_zero hp)
    exact Finset.one_lt_card.mpr ⟨0, h0, p.natDegree, hn, hdeg.ne⟩

/-- A hyperfield `H` is algebraically closed if and only if the canonical homomorphism
`KrasnerHyper.ofHyperfield H : H → KrasnerHyper` is RAC. -/
theorem isHyperfieldAlgClosed_iff_isRelAlgClosed_ofHyperfield {H : Type*} [KrasnerHyperfield H] :
    IsHyperfieldAlgClosed H ↔ IsRelAlgClosed (KrasnerHyper.ofHyperfield H) := by
  let f := KrasnerHyper.ofHyperfield H
  refine ⟨fun halg ↦ isRelAlgClosed_iff.mpr fun p hp b hb ↦ ?_, fun hrac p hdeg ↦ ?_⟩
  · rcases KrasnerHyper.eq_zero_or_eq_one b with rfl | rfl
    · have hc0 : p.coeff 0 = 0 := by
        have h0 := HyperPoly.zero_mem_variety_iff.mp hb
        rw [HyperPoly.coeff_map] at h0
        exact f.map_eq_zero_iff.mp h0
      exact ⟨0, HyperPoly.zero_mem_variety_iff.mpr hc0, f.map_zero⟩
    · have hcard : 2 ≤ p.support.card := by
        rw [← HyperPoly.support_map f p]
        exact (one_mem_variety_krasner_iff (mt (HyperPoly.map_eq_zero_iff f).mp hp)).mp hb
      have hne : p.support.Nonempty := Finset.nonempty_of_ne_empty (by
        intro hemp; rw [hemp] at hcard; simp at hcard)
      let k := p.support.min' hne
      have hk_mem : k ∈ p.support := Finset.min'_mem p.support hne
      obtain ⟨j, hj_mem, hkj⟩ : ∃ j ∈ p.support, k < j := by
        obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < p.support.card)
        by_cases hkx : x = k
        · exact ⟨y, hy, lt_of_le_of_ne (Finset.min'_le _ _ hy) (hkx ▸ hxy)⟩
        · exact ⟨x, hx, lt_of_le_of_ne (Finset.min'_le _ _ hx) (Ne.symm hkx)⟩
      let q : HyperPoly H := HyperPoly.ofFin (n := p.natDegree - k)
        (fun i ↦ p.coeff ((i : ℕ) + k))
      have hq_c0 : q.coeff 0 ≠ 0 := by
        simp only [q, HyperPoly.coeff_ofFin, Nat.zero_lt_succ, ↓reduceDIte, zero_add]
        exact HyperPoly.mem_support_iff.mp hk_mem
      have hq_cj : q.coeff (j - k) ≠ 0 := by
        have hle : j ≤ p.natDegree :=
          HyperPoly.le_natDegree_of_ne_zero (HyperPoly.mem_support_iff.mp hj_mem)
        simp only [q, HyperPoly.coeff_ofFin, show j - k < p.natDegree - k + 1 by omega, ↓reduceDIte,
          Nat.sub_add_cancel hkj.le]
        exact HyperPoly.mem_support_iff.mp hj_mem
      have hq_deg : 0 < q.natDegree :=
        lt_of_lt_of_le (Nat.sub_pos_of_lt hkj) (HyperPoly.le_natDegree_of_ne_zero hq_cj)
      obtain ⟨a, ha⟩ := halg q hq_deg
      have ha0 : a ≠ 0 := fun h0 ↦ hq_c0 (HyperPoly.zero_mem_variety_iff.mp (h0 ▸ ha))
      refine ⟨a, ?_, KrasnerHyper.ofHyperfield_of_ne_zero ha0⟩
      have hpeval : p.eval a = (· * a ^ k) '' q.eval a := by
        let e : ℕ ↪ ℕ := ⟨(· + k), fun _ _ h ↦ Nat.add_right_cancel h⟩
        have he_apply : ∀ i : ℕ, e i = i + k := fun _ ↦ rfl
        have hmap_sup : q.support.map e = p.support := by
          ext m
          simp only [Finset.mem_map, HyperPoly.mem_support_iff, he_apply]
          refine ⟨fun ⟨i, hi, him⟩ ↦ ?_, fun hm ↦ ?_⟩
          · subst him
            have hilt : i < p.natDegree - k + 1 := by
              by_contra hge; exact hi (by simp [q, hge])
            simpa [q, hilt] using hi
          · have hkm : k ≤ m := Finset.min'_le p.support m (HyperPoly.mem_support_iff.mpr hm)
            have hmd : m ≤ p.natDegree := HyperPoly.le_natDegree_of_ne_zero hm
            refine ⟨m - k, ?_, Nat.sub_add_cancel hkm⟩
            simpa [q, show m - k < p.natDegree - k + 1 by omega, Nat.sub_add_cancel hkm] using hm
        rw [HyperPoly.eval_def, HyperPoly.eval_def,
          NonUnitalKrasnerHyperring.image_mul_right_haddFinset, ← hmap_sup,
          AddCanonicalHypergroup.haddFinset_map]
        refine AddCanonicalHypergroup.haddFinset_congr rfl fun i hi ↦ ?_
        have hilt : i < p.natDegree - k + 1 := by
          by_contra hge
          exact (HyperPoly.mem_support_iff.mp hi) (by simp [q, hge])
        simp [he_apply, q, hilt, pow_add, mul_assoc]
      exact HyperPoly.mem_variety_iff.mpr (hpeval ▸ ⟨0, HyperPoly.mem_variety_iff.mp ha,
        zero_mul _⟩)
  · have hp : p ≠ 0 := fun h ↦ by simp [h] at hdeg
    obtain ⟨b, hb⟩ := isHyperfieldAlgClosed_krasnerHyper (p.map f)
      (by rwa [HyperPoly.natDegree_map])
    obtain ⟨a, ha, -⟩ := hrac p hp b hb
    exact ⟨a, ha⟩

/-- The real tropical hyperfield `MaxTropHyper ℝ` (`𝕋`) is algebraically closed. -/
theorem isHyperfieldAlgClosed_maxTropHyper_real :
    IsHyperfieldAlgClosed (MaxTropHyper ℝ) := by
  classical
  intro p hdeg
  have hp : p ≠ 0 := fun h ↦ by simp [h] at hdeg
  have hne : p.support.Nonempty :=
    Finset.nonempty_iff_ne_empty.mpr (mt HyperPoly.support_eq_empty.mp hp)
  by_cases hcard : p.support.card ≤ 1
  · rcases Finset.card_le_one_iff_subset_singleton.mp hcard with ⟨i, hi⟩
    have hn : p.natDegree ∈ p.support :=
      HyperPoly.mem_support_iff.mpr (HyperPoly.coeff_natDegree_ne_zero hp)
    have hin : i = p.natDegree := (Finset.mem_singleton.mp (hi hn)).symm
    subst hin
    have hsup : p.support = {p.natDegree} :=
      Finset.Subset.antisymm hi (Finset.singleton_subset_iff.mpr hn)
    have hc0 : p.coeff 0 = 0 := by
      by_contra h0
      have h0s : 0 ∈ p.support := HyperPoly.mem_support_iff.mpr h0
      rw [hsup, Finset.mem_singleton] at h0s
      omega
    exact ⟨0, HyperPoly.zero_mem_variety_iff.mpr hc0⟩
  · have h2 : 1 < p.support.card := by omega
    let i₀ := p.support.min' hne
    have hi₀ : i₀ ∈ p.support := Finset.min'_mem p.support hne
    let S := p.support.erase i₀
    have hS : S.Nonempty := by
      obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp h2
      by_cases hxi : x = i₀
      · exact ⟨y, Finset.mem_erase.mpr ⟨hxi ▸ hxy.symm, hy⟩⟩
      · exact ⟨x, Finset.mem_erase.mpr ⟨hxi, hx⟩⟩
    let cVal : ℕ → ℝ := fun k ↦
      if hk : p.coeff k ≠ 0 then
        Classical.choose ((MaxTropHyper.eq_zero_or_exists_ofVal (p.coeff k)).resolve_left hk)
      else 0
    have hcVal : ∀ k ∈ p.support, p.coeff k = MaxTropHyper.ofVal (cVal k) := fun k hk ↦ by
      have hk0 := HyperPoly.mem_support_iff.mp hk
      dsimp only [cVal]
      split_ifs with hk'
      · exact Classical.choose_spec
          ((MaxTropHyper.eq_zero_or_exists_ofVal (p.coeff k)).resolve_left hk')
      · exact absurd hk0 hk'
    let slope : ℕ → ℝ := fun j ↦ (cVal i₀ - cVal j) / ((j : ℝ) - (i₀ : ℝ))
    obtain ⟨j₀, hj₀S, hmin⟩ := S.exists_min_image slope hS
    let x := slope j₀
    refine ⟨MaxTropHyper.ofVal x, ?_⟩
    rw [HyperPoly.mem_variety_iff, HyperPoly.eval_def, MaxTropHyper.zero_mem_haddFinset_iff]
    right
    have hj₀ : j₀ ∈ p.support := Finset.mem_of_mem_erase hj₀S
    have hne_ij : i₀ ≠ j₀ := (Finset.ne_of_mem_erase hj₀S).symm
    have hterm : ∀ k ∈ p.support,
        p.coeff k * MaxTropHyper.ofVal x ^ k = MaxTropHyper.ofVal (cVal k + (k : ℝ) * x) :=
      fun k hk ↦ by
        rw [hcVal k hk, ← MaxTropHyper.ofVal_nsmul, ← MaxTropHyper.ofVal_add, nsmul_eq_mul]
    refine ⟨i₀, hi₀, j₀, hj₀, hne_ij, ?_, fun k hk ↦ ?_⟩
    · rw [hterm i₀ hi₀, hterm j₀ hj₀, MaxTropHyper.ofVal_inj]
      have hij_lt : i₀ < j₀ := lt_of_le_of_ne (Finset.min'_le _ _ hj₀) hne_ij
      have hpos : (0 : ℝ) < (j₀ : ℝ) - (i₀ : ℝ) := sub_pos.mpr (Nat.cast_lt.mpr hij_lt)
      have hxdef : (cVal i₀ - cVal j₀) / ((j₀ : ℝ) - (i₀ : ℝ)) = x := rfl
      have hmul := (div_eq_iff hpos.ne').mp hxdef
      linarith
    · rw [hterm k hk, hterm i₀ hi₀, MaxTropHyper.ofVal_le_ofVal]
      by_cases hki : k = i₀
      · subst hki; exact le_rfl
      · have hkS : k ∈ S := Finset.mem_erase.mpr ⟨hki, hk⟩
        have hik_lt : i₀ < k := lt_of_le_of_ne (Finset.min'_le _ _ hk) (Ne.symm hki)
        have hpos : (0 : ℝ) < (k : ℝ) - (i₀ : ℝ) := sub_pos.mpr (Nat.cast_lt.mpr hik_lt)
        have hle := hmin k hkS
        dsimp only [slope] at hle
        have hmul := (le_div_iff₀ hpos).mp hle
        linarith

/-! ### Section 5: Non-RAC Counterexamples `sgn : ℝ → 𝕊` and `ph : ℂ → ℙ` -/

/-- The real sign homomorphism `SignHyper.ofLinearOrderedField ℝ : ℝ → 𝕊` is not RAC, witnessed by
`p(X) = X² - X + 1 ∈ ℝ[X]` (`V(p) = ∅`, while `1 ∈ V(sgn_*(p))`). -/
theorem not_isRelAlgClosed_signOfReal :
    ¬ IsRelAlgClosed (SignHyper.ofLinearOrderedField ℝ) := by
  let f := SignHyper.ofLinearOrderedField ℝ
  let p₀ : ℝ[X] := Polynomial.X ^ 2 - Polynomial.X + 1
  have hp₀ : p₀ ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun q : ℝ[X] ↦ q.eval 0) h
    simp [p₀] at h0
  have hmap : (p₀.toHyperPoly).map f = HyperPoly.ofFin ![1, -1, 1] := by
    apply HyperPoly.ext
    rintro (_ | _ | _ | k)
    · rw [HyperPoly.coeff_map, Polynomial.coeff_toHyperPoly,
        show p₀.coeff 0 = 1 by simp [p₀, Polynomial.coeff_X_pow, Polynomial.coeff_X],
        show (HyperPoly.ofFin ![1, -1, 1] : HyperPoly SignHyper).coeff 0 = 1 by simp]
      exact SignHyper.ofLinearOrderedField_of_pos (by norm_num : (0 : ℝ) < 1)
    · rw [HyperPoly.coeff_map, Polynomial.coeff_toHyperPoly,
        show p₀.coeff 1 = -1 by
          simp [p₀, Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_one],
        show (HyperPoly.ofFin ![1, -1, 1] : HyperPoly SignHyper).coeff 1 = -1 by simp]
      exact SignHyper.ofLinearOrderedField_of_neg (by norm_num : (-1 : ℝ) < 0)
    · rw [HyperPoly.coeff_map, Polynomial.coeff_toHyperPoly,
        show p₀.coeff 2 = 1 by
          simp [p₀, Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_one],
        show (HyperPoly.ofFin ![1, -1, 1] : HyperPoly SignHyper).coeff 2 = 1 by simp]
      exact SignHyper.ofLinearOrderedField_of_pos (by norm_num : (0 : ℝ) < 1)
    · rw [HyperPoly.coeff_map, Polynomial.coeff_toHyperPoly,
        show p₀.coeff (k + 3) = 0 by
          simp [p₀, Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_one,
            show ¬ k + 3 = 2 by omega],
        show (HyperPoly.ofFin ![1, -1, 1] : HyperPoly SignHyper).coeff (k + 3) = 0 by
          simp [show ¬ k + 3 < 3 by omega]]
      exact SignHyper.ofLinearOrderedField_zero
  have h1_mem : (1 : SignHyper) ∈ ((p₀.toHyperPoly).map f).variety := by
    rw [hmap, HyperPoly.mem_variety_iff, eval_ofFin_three, mul_one, one_pow, mul_one,
      SignHyper.hadd_neg_one_one, mem_haddLeft_iff]
    exact ⟨-1, Set.mem_univ (-1), by rw [SignHyper.hadd_one_neg_one]; exact Set.mem_univ 0⟩
  intro hrac
  obtain ⟨⟨r⟩, hr, -⟩ :=
    hrac p₀.toHyperPoly (mt Polynomial.toHyperPoly_eq_zero_iff.mp hp₀) 1 h1_mem
  have hroot : r ^ 2 - r + 1 = 0 := by
    simpa [p₀, Polynomial.IsRoot.def] using Polynomial.mem_variety_toHyperPoly_iff.mp hr
  nlinarith [sq_nonneg (r - 1 / 2)]

/-- Every unit-circle point `PhaseHyper.ofAngle θ` with `π / 2 < θ < 3π / 2` is a root of the
pushforward of `X² + X + 1 ∈ ℂ[X]` along `PhaseHyper.ofComplex : ℂ → ℙ`. -/
theorem ofAngle_mem_variety_phase_quadratic {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (Real.pi / 2) (3 * Real.pi / 2)) :
    PhaseHyper.ofAngle θ ∈
      (((Polynomial.X ^ 2 + Polynomial.X + 1 : ℂ[X]).toHyperPoly).map
        PhaseHyper.ofComplex).variety := by
  let p₀ : ℂ[X] := Polynomial.X ^ 2 + Polynomial.X + 1
  have hmap : (p₀.toHyperPoly).map PhaseHyper.ofComplex = HyperPoly.ofFin ![1, 1, 1] := by
    apply HyperPoly.ext
    rintro (_ | _ | _ | k)
    · rw [HyperPoly.coeff_map, Polynomial.coeff_toHyperPoly,
        show p₀.coeff 0 = 1 by simp [p₀, Polynomial.coeff_X_pow, Polynomial.coeff_X],
        show (HyperPoly.ofFin ![1, 1, 1] : HyperPoly PhaseHyper).coeff 0 = 1 by simp]
      exact PhaseHyper.ofComplex.map_one
    · rw [HyperPoly.coeff_map, Polynomial.coeff_toHyperPoly,
        show p₀.coeff 1 = 1 by
          simp [p₀, Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_one],
        show (HyperPoly.ofFin ![1, 1, 1] : HyperPoly PhaseHyper).coeff 1 = 1 by simp]
      exact PhaseHyper.ofComplex.map_one
    · rw [HyperPoly.coeff_map, Polynomial.coeff_toHyperPoly,
        show p₀.coeff 2 = 1 by
          simp [p₀, Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_one],
        show (HyperPoly.ofFin ![1, 1, 1] : HyperPoly PhaseHyper).coeff 2 = 1 by simp]
      exact PhaseHyper.ofComplex.map_one
    · rw [HyperPoly.coeff_map, Polynomial.coeff_toHyperPoly,
        show p₀.coeff (k + 3) = 0 by
          simp [p₀, Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_one,
            show ¬ k + 3 = 2 by omega],
        show (HyperPoly.ofFin ![1, 1, 1] : HyperPoly PhaseHyper).coeff (k + 3) = 0 by
          simp [show ¬ k + 3 < 3 by omega]]
      exact PhaseHyper.ofComplex.map_zero
  rw [hmap, HyperPoly.mem_variety_iff, eval_ofFin_three, one_mul, one_mul,
    Polygroup.zero_mem_haddLeft_iff]
  have hsq : PhaseHyper.ofAngle θ ^ 2 = PhaseHyper.ofAngle (2 * θ) := by
    rw [sq, ← PhaseHyper.ofAngle_add, two_mul]
  rw [hsq]
  rcases lt_trichotomy θ Real.pi with hlt | rfl | hgt
  · rw [← PhaseHyper.ofAngle_pi]
    exact PhaseHyper.ofAngle_mem_hadd_ofAngle_of_lt hlt (by linarith [hθ.1]) (by linarith)
  · have h2pi : PhaseHyper.ofAngle (2 * Real.pi) = 1 := PhaseHyper.ext <| by
      rw [PhaseHyper.val_ofAngle, PhaseHyper.val_one]
      push_cast
      exact Complex.exp_two_pi_mul_I
    rw [PhaseHyper.ofAngle_pi, h2pi, AddCanonicalHypergroup.hadd_comm,
      PhaseHyper.hadd_neg_self_of_ne_zero (one_ne_zero : (1 : PhaseHyper) ≠ 0)]
    exact Set.mem_insert_of_mem 0 (Set.mem_insert_of_mem 1 (Set.mem_singleton (-1)))
  · have hper : PhaseHyper.ofAngle (2 * θ) = PhaseHyper.ofAngle (2 * θ - 2 * Real.pi) := by
      apply PhaseHyper.ext
      rw [PhaseHyper.val_ofAngle, PhaseHyper.val_ofAngle]
      push_cast
      rw [sub_mul, Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one]
    rw [hper, AddCanonicalHypergroup.hadd_comm, ← PhaseHyper.ofAngle_pi]
    exact PhaseHyper.ofAngle_mem_hadd_ofAngle_of_lt (by linarith [hθ.2]) hgt (by linarith)

/-- The complex phase homomorphism `PhaseHyper.ofComplex : ℂ → ℙ` is not RAC, witnessed by
`p(X) = X² + X + 1 ∈ ℂ[X]` at `-1 = PhaseHyper.ofAngle π`. -/
theorem not_isRelAlgClosed_phaseOfComplex :
    ¬ IsRelAlgClosed PhaseHyper.ofComplex := by
  let p₀ : ℂ[X] := Polynomial.X ^ 2 + Polynomial.X + 1
  have hp₀ : p₀ ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun q : ℂ[X] ↦ q.eval 0) h
    simp [p₀] at h0
  have hpi_mem : (-1 : PhaseHyper) ∈ ((p₀.toHyperPoly).map PhaseHyper.ofComplex).variety := by
    rw [← PhaseHyper.ofAngle_pi]
    exact ofAngle_mem_variety_phase_quadratic
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  intro hrac
  obtain ⟨⟨z⟩, hz_var, hz_ph⟩ :=
    hrac p₀.toHyperPoly (mt Polynomial.toHyperPoly_eq_zero_iff.mp hp₀) (-1) hpi_mem
  have hz0 : z ≠ 0 := fun h0 ↦ by
    subst h0
    have hv := congrArg PhaseHyper.val hz_ph
    simp at hv
  have hval : z = -(‖z‖ : ℂ) := by
    have hv := congrArg PhaseHyper.val hz_ph
    rw [PhaseHyper.ofComplex_apply, PhaseHyper.val_phase_of_ne_zero hz0, PhaseHyper.val_neg,
      PhaseHyper.val_one] at hv
    exact (div_eq_iff (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz0))).mp hv |>.trans
      (by ring)
  have hroot : z ^ 2 + z + 1 = 0 := by
    simpa [p₀, Polynomial.IsRoot.def] using Polynomial.mem_variety_toHyperPoly_iff.mp hz_var
  rw [hval] at hroot
  have hre := congrArg Complex.re hroot
  simp only [sq, neg_mul_neg, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero, Complex.neg_re, Complex.one_re, Complex.zero_re] at hre
  nlinarith [sq_nonneg (‖z‖ - 1 / 2)]

end Papers.arxiv_2108_01524
