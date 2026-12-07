module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Khodr Shamseddine, "On the analyticity of
   WLUD^\infty functions of one variable and WLUD^\infty functions of several variables in a
   complete non-Archimedean valued field", arXiv:2108.12933 (v2),
   https://arxiv.org/abs/2108.12933. Original paper copyright (c) 2021 Khodr Shamseddine,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original author is implied. See README.md.
-/

public import Papers.arxiv_2108_12933.HahnValuation
public import Papers.arxiv_2108_12933.OneVariableDefs

import Papers.arxiv_2108_12933.OneVariableWLUD

/-!
# One-Variable Non-Archimedean Calculus Theorems for `WLUD` and `WLUD^k` Functions

This module formalizes and proves the one-variable calculus theorems of Section 2 of Khodr
Shamseddine, *On the analyticity of $\mathrm{WLUD}^\infty$ functions of one variable and
$\mathrm{WLUD}^\infty$ functions of several variables in a complete non-Archimedean valued field*
(`arXiv:2108.12933v2`), under standard Lean axioms:

1. **Inverse Function Theorem (`Nonarchimedean.inverse_function_theorem`)**: If `f` is `WLUD` on
   `A` and `orderedDeriv f x₀ ≠ 0` at `x₀ ∈ A`, then there exists an open neighborhood `Ω ⊆ A` of
   `x₀` on which `f` is injective with open image `f '' Ω`, nonvanishing derivative, and a `WLUD`
   two-sided inverse `g` on `f '' Ω` satisfying `orderedDeriv g y = 1 / orderedDeriv f (g y)`.
2. **Local Intermediate Value Theorem (`Nonarchimedean.local_intermediate_value_theorem`)**: Under
   the same hypotheses, there exists an open neighborhood `Ω ⊆ A` of `x₀` on which `f` is
   injective and attains every intermediate value `c ∈ (a, b)` for `a < b` in `f '' Ω` strictly
   between `Function.invFunOn f Ω a` and `Function.invFunOn f Ω b`.
3. **Local Mean Value Theorem (`Nonarchimedean.local_mean_value_theorem`)**: If `f` is `WLUD^2` on
   `A` and `iterOrderedDeriv 2 f x₀ ≠ 0` at `x₀ ∈ A`, then on an open neighborhood `Ω ⊆ A` of `x₀`
   every pair `a < b` in `Ω` admits `c ∈ (a, b)` with `orderedDeriv f c = (f b - f a) / (b - a)`.
4. **Non-Archimedean L'Hôpital's Rule (`Nonarchimedean.lhopital_rule`)**: If `f` and `g` are
   `WLUD^2` on `A` with `f a = g a = 0`, `iterOrderedDeriv 2 g a ≠ 0`, `orderedDeriv g x ≠ 0` on a
   punctured neighborhood of `a`, and `orderedDeriv f x / orderedDeriv g x → L`, then `g x ≠ 0`
   near `a` (`x ≠ a`) and `f x / g x → L` as `x → a` (`x ≠ a`).
5. **Repaired Taylor's Theorem with Remainder (`Nonarchimedean.taylor_theorem_with_remainder`)**:
   If `f` is `WLUD^(k+2)` on `A`, `iterOrderedDeriv j f` is `WLUD^2` on `A` for all `j ≤ k`, and
   `iterOrderedDeriv (k + 2) f x ≠ 0` at `x ∈ A`, then on an open neighborhood `U ⊆ A` of `x`
   every `y ∈ U` admits `c ∈ [min y x, max y x]` satisfying the Lagrange remainder identity.

## Main declarations

* `Nonarchimedean.inverse_function_theorem`
* `Nonarchimedean.local_intermediate_value_theorem`
* `Nonarchimedean.local_mean_value_theorem`
* `Nonarchimedean.lhopital_rule`
* `Nonarchimedean.taylor_theorem_with_remainder`

## Source correspondence

* Section 2, Inverse Function Theorem (unlabelled, lines 145–154 of `arXiv:2108.12933v2`):
  `Nonarchimedean.inverse_function_theorem`.
* Section 2, Local Intermediate Value Theorem (``, lines 156–161 of
  `arXiv:2108.12933v2`): `Nonarchimedean.local_intermediate_value_theorem`.
* Section 2, Local Mean Value Theorem (``, lines 163–169 of `arXiv:2108.12933v2`):
  `Nonarchimedean.local_mean_value_theorem`.
* Section 2, L'Hôpital's Rule (unlabelled, lines 174–181 of `arXiv:2108.12933v2`):
  `Nonarchimedean.lhopital_rule` (generalized by omitting the unneeded hypothesis `f''(a) ≠ 0`).
* Section 2, Taylor's Theorem with Remainder (``, lines 191–200 of
  `arXiv:2108.12933v2`): `Nonarchimedean.taylor_theorem_with_remainder`.

## Formalization Notes

* In `arXiv:2108.12933v2`, Section 2, `` (lines 191–200), the Lagrange remainder
  statement omits the nondegeneracy condition $f^{(k+2)}(x) \neq 0$ needed at the expansion point
  $x \in A$ in a disconnected non-Archimedean field (analogous to the hypotheses $f'(x_0) \neq 0$
  in `` and $f''(x_0) \neq 0$ in ``). A counterexample satisfying all
  standing assumptions of the paper and all stated hypotheses of `` (with
  $f \in \mathrm{WLUD}^\infty(\mathcal{N})$) is formalized in
  `Papers/arxiv_2108_12933/OneVariableTaylorErratum.lean`
  (`Nonarchimedean.exists_isWLUDInftyOn_not_taylor_remainder`), and the repaired theorem with
  `iterOrderedDeriv (k + 2) f x ≠ 0` is proved here as
  `Nonarchimedean.taylor_theorem_with_remainder`.
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2108_12933

open scoped _root_.Papers.arxiv_2108_12933.FiniteArchimedeanClass Nonarchimedean
open scoped _root_.Papers.arxiv_2108_12933.HahnSeries

namespace Nonarchimedean

private lemma mem_Ioo_sub_add_iff {𝒩 : Type*} [Field 𝒩] [LinearOrder 𝒩] [IsStrictOrderedRing 𝒩]
    {x x₀ δ : 𝒩} :
    x ∈ Set.Ioo (x₀ - δ) (x₀ + δ) ↔ |x - x₀| < δ := by
  rw [Set.mem_Ioo, abs_sub_lt_iff]
  constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith

private lemma mem_Icc_sub_add_iff {𝒩 : Type*} [Field 𝒩] [LinearOrder 𝒩] [IsStrictOrderedRing 𝒩]
    {x x₀ R : 𝒩} :
    x ∈ Set.Icc (x₀ - R) (x₀ + R) ↔ |x - x₀| ≤ R := by
  rw [Set.mem_Icc, abs_sub_le_iff]
  constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith

/-! ### 1. Inverse Function Theorem, Local IVT, and Local MVT -/

private lemma uniform_linear_approx_around {𝒩 : Type*} [Field 𝒩] [LinearOrder 𝒩]
    [IsStrictOrderedRing 𝒩] [TopologicalSpace 𝒩] {f : 𝒩 → 𝒩} {A : Set 𝒩} {x₀ η : 𝒩}
    (hf : IsWLUDAt f A x₀) (hf' : orderedDeriv f x₀ ≠ 0) (hη : 0 < η) :
    ∃ δ₀ > 0, Set.Ioo (x₀ - δ₀) (x₀ + δ₀) ⊆ A ∧
      (∀ x ∈ Set.Ioo (x₀ - δ₀) (x₀ + δ₀), IsOrderedDiffAt f x) ∧
      (∀ x ∈ Set.Ioo (x₀ - δ₀) (x₀ + δ₀),
        |orderedDeriv f x - orderedDeriv f x₀| ≤ 2 * (η * |orderedDeriv f x₀| / 3)) ∧
      (∀ x ∈ Set.Ioo (x₀ - δ₀) (x₀ + δ₀), ∀ y ∈ Set.Ioo (x₀ - δ₀) (x₀ + δ₀),
        |f y - f x - orderedDeriv f x₀ * (y - x)| ≤ η * |orderedDeriv f x₀| * |y - x|) := by
  let c := orderedDeriv f x₀
  have hc_pos : 0 < |c| := abs_pos.mpr hf'
  have hε₀ : 0 < η * |c| / 3 := by positivity
  obtain ⟨Ω₀, _, _, hΩ₀A, hdiff₀, hb₀⟩ := (isWLUDAt_def f A x₀).mp hf
  obtain ⟨δ₀, hδ₀, hsub₀, hbound₀⟩ := hb₀ (η * |c| / 3) hε₀
  have hx₀_mem : x₀ ∈ Set.Ioo (x₀ - δ₀) (x₀ + δ₀) :=
    mem_Ioo_sub_add_iff.mpr (by simpa using hδ₀)
  have hderiv_osc : ∀ x ∈ Set.Ioo (x₀ - δ₀) (x₀ + δ₀),
      |orderedDeriv f x - c| ≤ 2 * (η * |c| / 3) := fun x hx ↦
    abs_orderedDeriv_sub_le_two_mul hbound₀ hx₀_mem hx hε₀.le
  refine ⟨δ₀, hδ₀, hsub₀.trans hΩ₀A, fun x hx ↦ hdiff₀ x (hsub₀ hx), hderiv_osc,
    fun x hx y hy ↦ ?_⟩
  have hsplit : f y - f x - c * (y - x) =
      (f y - f x - orderedDeriv f x * (y - x)) + (orderedDeriv f x - c) * (y - x) := by ring
  rw [hsplit]
  have h2 : |(orderedDeriv f x - c) * (y - x)| ≤ 2 * (η * |c| / 3) * |y - x| := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hderiv_osc x hx) (abs_nonneg _)
  linarith [hbound₀ x hx y hy,
    abs_add_le (f y - f x - orderedDeriv f x * (y - x)) ((orderedDeriv f x - c) * (y - x)),
    show η * |c| / 3 * |y - x| + 2 * (η * |c| / 3) * |y - x| = η * |c| * |y - x| by ring]

private lemma inverse_remainder_bound {𝒩 : Type*} [Field 𝒩] [LinearOrder 𝒩]
    [IsStrictOrderedRing 𝒩] {f : 𝒩 → 𝒩} {x y c ε' : 𝒩}
    (hc : c ≠ 0) (hdx_lb : |c| / 2 ≤ |orderedDeriv f x|)
    (hyx_le : |y - x| ≤ 2 / |c| * |f y - f x|) (hε' : 0 ≤ ε')
    (hrem : |f y - f x - orderedDeriv f x * (y - x)| ≤ ε' * |y - x|) :
    |y - x - (1 / orderedDeriv f x) * (f y - f x)| ≤ 4 / |c| ^ 2 * ε' * |f y - f x| := by
  have hc_pos : 0 < |c| := abs_pos.mpr hc
  have hdx_pos : 0 < |orderedDeriv f x| := lt_of_lt_of_le (half_pos hc_pos) hdx_lb
  have hdx_ne : orderedDeriv f x ≠ 0 := abs_pos.mp hdx_pos
  have hinv_le : |1 / orderedDeriv f x| ≤ 2 / |c| := by
    rw [one_div, abs_inv, inv_eq_one_div, div_le_div_iff₀ hdx_pos hc_pos]; linarith
  have hid : y - x - (1 / orderedDeriv f x) * (f y - f x) =
      -(1 / orderedDeriv f x) * (f y - f x - orderedDeriv f x * (y - x)) := by
    field_simp [hdx_ne]; ring
  rw [hid, abs_mul, abs_neg]
  calc |1 / orderedDeriv f x| * |f y - f x - orderedDeriv f x * (y - x)|
      ≤ (2 / |c|) * (ε' * |y - x|) :=
        mul_le_mul hinv_le hrem (abs_nonneg _) (by positivity)
    _ ≤ (2 / |c|) * (ε' * (2 / |c| * |f y - f x|)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hyx_le hε') (by positivity)
    _ = 4 / |c| ^ 2 * ε' * |f y - f x| := by ring

section CompleteCalculus

variable {𝒩 : Type*} [Field 𝒩] [LinearOrder 𝒩] [IsStrictOrderedRing 𝒩]
  [Archimedean (FiniteArchimedeanClass 𝒩)] [Nontrivial (FiniteArchimedeanClass 𝒩)]
  [UniformSpace 𝒩] [OrderTopology 𝒩] [IsUniformAddGroup 𝒩] [CompleteSpace 𝒩]

private lemma exists_preimage_in_Icc_of_linear_approx {f : 𝒩 → 𝒩} {x₁ r c η w : 𝒩}
    (hc : c ≠ 0) (hr : 0 ≤ r) (hη₀ : 0 ≤ η) (hη_val : (0 : EReal) < hahnVal η)
    (hlin : ∀ x ∈ Set.Icc (x₁ - r) (x₁ + r), ∀ y ∈ Set.Icc (x₁ - r) (x₁ + r),
      |f y - f x - c * (y - x)| ≤ η * |c| * |y - x|)
    (hw : |w - f x₁| ≤ (1 - η) * |c| * r) :
    ∃ xStar ∈ Set.Icc (x₁ - r) (x₁ + r), f xStar = w := by
  have hc_pos : 0 < |c| := abs_pos.mpr hc
  let φ : 𝒩 → 𝒩 := fun x ↦ x + c⁻¹ * (w - f x)
  have hφ_lip : ∀ x ∈ Set.Icc (x₁ - r) (x₁ + r), ∀ y ∈ Set.Icc (x₁ - r) (x₁ + r),
      |φ y - φ x| ≤ η * |y - x| := by
    intro x hx y hy
    have hid : φ y - φ x = -c⁻¹ * (f y - f x - c * (y - x)) := by
      calc φ y - φ x = (y - x) - c⁻¹ * (f y - f x) := by dsimp [φ]; ring
        _ = c⁻¹ * (c * (y - x)) - c⁻¹ * (f y - f x) := by
            rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul]
        _ = -c⁻¹ * (f y - f x - c * (y - x)) := by ring
    rw [hid, abs_mul, abs_neg, abs_inv]
    calc |c|⁻¹ * |f y - f x - c * (y - x)|
        ≤ |c|⁻¹ * (η * |c| * |y - x|) :=
          mul_le_mul_of_nonneg_left (hlin x hx y hy) (inv_nonneg.mpr hc_pos.le)
      _ = η * |y - x| := by field_simp [hc_pos.ne']
  have hφ_maps : MapsTo φ (Set.Icc (x₁ - r) (x₁ + r)) (Set.Icc (x₁ - r) (x₁ + r)) := by
    intro x hx
    rw [mem_Icc_sub_add_iff] at hx ⊢
    have hx₁_mem : x₁ ∈ Set.Icc (x₁ - r) (x₁ + r) :=
      mem_Icc_sub_add_iff.mpr (by simpa using hr)
    have hstep := hφ_lip x₁ hx₁_mem x (mem_Icc_sub_add_iff.mpr hx)
    have hcenter : |φ x₁ - x₁| ≤ (1 - η) * r := by
      have hsub_eq : φ x₁ - x₁ = c⁻¹ * (w - f x₁) := by dsimp [φ]; ring
      rw [hsub_eq, abs_mul, abs_inv]
      calc |c|⁻¹ * |w - f x₁|
          ≤ |c|⁻¹ * ((1 - η) * |c| * r) :=
            mul_le_mul_of_nonneg_left hw (inv_nonneg.mpr hc_pos.le)
        _ = (1 - η) * r := by field_simp [hc_pos.ne']
    have htri : |φ x - x₁| ≤ |φ x - φ x₁| + |φ x₁ - x₁| := by
      calc |φ x - x₁| = |(φ x - φ x₁) + (φ x₁ - x₁)| := by ring_nf
        _ ≤ |φ x - φ x₁| + |φ x₁ - x₁| := abs_add_le _ _
    calc |φ x - x₁| ≤ η * |x - x₁| + (1 - η) * r := by linarith
      _ ≤ η * r + (1 - η) * r := by linarith [mul_le_mul_of_nonneg_left hx hη₀]
      _ = r := by ring
  obtain ⟨xStar, ⟨hxStar_mem, hxStar_fix⟩, -⟩ :=
    exists_fixedPoint_of_infinitesimal_contraction_Icc x₁ hr hη₀ hη_val φ hφ_maps hφ_lip
  refine ⟨xStar, hxStar_mem, ?_⟩
  have hzero : c⁻¹ * (w - f xStar) = 0 := by dsimp [φ] at hxStar_fix; linarith
  have hw_eq : w - f xStar = 0 := (mul_eq_zero.mp hzero).resolve_left (inv_ne_zero hc)
  linarith

/-- One-variable non-Archimedean Inverse Function Theorem: if `f` is `WLUD` on `A` and
`orderedDeriv f x₀ ≠ 0` at `x₀ ∈ A`, then there exists an open neighborhood `Ω ⊆ A` of `x₀` on
which `f` is injective with open image `f '' Ω`, nonvanishing derivative, and a `WLUD` two-sided
inverse `g : 𝒩 → 𝒩` satisfying `orderedDeriv g y = 1 / orderedDeriv f (g y)` on `f '' Ω`. -/
theorem inverse_function_theorem {f : 𝒩 → 𝒩} {A : Set 𝒩} {x₀ : 𝒩}
    (hf : IsWLUDOn f A) (hx₀ : x₀ ∈ A) (hf' : orderedDeriv f x₀ ≠ 0) :
    ∃ Ω, IsOpen Ω ∧ x₀ ∈ Ω ∧ Ω ⊆ A ∧ Set.InjOn f Ω ∧ IsOpen (f '' Ω) ∧
      (∀ x ∈ Ω, orderedDeriv f x ≠ 0) ∧
      ∃ g : 𝒩 → 𝒩, (∀ x ∈ Ω, g (f x) = x) ∧ (∀ y ∈ f '' Ω, f (g y) = y ∧ g y ∈ Ω) ∧
        IsWLUDOn g (f '' Ω) ∧ ∀ y ∈ f '' Ω, orderedDeriv g y = 1 / orderedDeriv f (g y) := by
  let c := orderedDeriv f x₀
  have hc_pos : 0 < |c| := abs_pos.mpr hf'
  obtain ⟨η, hη_pos, hη_val, hη_lt⟩ := exists_pos_infinitesimal (𝒩 := 𝒩)
  obtain ⟨δ₀, hδ₀, hI₀_A, hI₀_diff, hI₀_osc, hI₀_lin⟩ :=
    uniform_linear_approx_around ((isWLUDOn_def f A).mp hf x₀ hx₀) hf' hη_pos
  let I₀ := Set.Ioo (x₀ - δ₀) (x₀ + δ₀)
  let Ω := Set.Ioo (x₀ - δ₀ / 4) (x₀ + δ₀ / 4)
  have hΩ_open : IsOpen Ω := isOpen_Ioo
  have hx₀Ω : x₀ ∈ Ω := mem_Ioo_sub_add_iff.mpr (by simpa using (by positivity : 0 < δ₀ / 4))
  have hΩ_sub_I₀ : Ω ⊆ I₀ := fun x hx ↦
    mem_Ioo_sub_add_iff.mpr (by linarith [mem_Ioo_sub_add_iff.mp hx])
  have hΩ_sub_A : Ω ⊆ A := hΩ_sub_I₀.trans hI₀_A
  have h1mη : 0 < 1 - η := by linarith
  have h_lower_I₀ : ∀ x ∈ I₀, ∀ y ∈ I₀, (1 - η) * |c| * |y - x| ≤ |f y - f x| := by
    intro x hx y hy
    have htri : |c * (y - x)| ≤ |f y - f x| + |f y - f x - c * (y - x)| := by
      calc |c * (y - x)| = |f y - f x - (f y - f x - c * (y - x))| := by ring_nf
        _ ≤ |f y - f x| + |f y - f x - c * (y - x)| := abs_sub _ _
    rw [abs_mul] at htri
    linarith [hI₀_lin x hx y hy,
      show |c| * |y - x| - η * |c| * |y - x| = (1 - η) * |c| * |y - x| by ring]
  have h_deriv_lb : ∀ x ∈ Ω, |c| / 2 ≤ |orderedDeriv f x| := by
    intro x hx
    have htri : |c| ≤ |orderedDeriv f x| + |orderedDeriv f x - c| := by
      calc |c| = |orderedDeriv f x - (orderedDeriv f x - c)| := by ring_nf
        _ ≤ |orderedDeriv f x| + |orderedDeriv f x - c| := abs_sub _ _
    linarith [hI₀_osc x (hΩ_sub_I₀ hx), mul_lt_mul_of_pos_right hη_lt hc_pos]
  have h_deriv_ne : ∀ x ∈ Ω, orderedDeriv f x ≠ 0 := fun x hx ↦
    abs_pos.mp (lt_of_lt_of_le (half_pos hc_pos) (h_deriv_lb x hx))
  have hinj : Set.InjOn f Ω := by
    intro x hx y hy hfxy
    have hlb := h_lower_I₀ x (hΩ_sub_I₀ hx) y (hΩ_sub_I₀ hy)
    rw [hfxy, sub_self, abs_zero] at hlb
    exact (sub_eq_zero.mp (abs_nonpos_iff.mp
      (nonpos_of_mul_nonpos_right hlb (mul_pos h1mη hc_pos)))).symm
  have himg_open : IsOpen (f '' Ω) := by
    rw [isOpen_iff_forall_mem_open]
    rintro _ ⟨x₁, hx₁Ω, rfl⟩
    have hx₁_abs : |x₁ - x₀| < δ₀ / 4 := mem_Ioo_sub_add_iff.mp hx₁Ω
    let r := (δ₀ / 4 - |x₁ - x₀|) / 2
    have hr_pos : 0 < r := by dsimp [r]; linarith
    let ρ := (1 - η) * |c| * r
    have hρ_pos : 0 < ρ := mul_pos (mul_pos h1mη hc_pos) hr_pos
    have hball_sub_Ω : Set.Icc (x₁ - r) (x₁ + r) ⊆ Ω := fun z hz ↦ by
      rw [mem_Ioo_sub_add_iff]
      have hz_abs : |z - x₁| ≤ r := mem_Icc_sub_add_iff.mp hz
      have htri : |z - x₀| ≤ |z - x₁| + |x₁ - x₀| := by
        calc |z - x₀| = |(z - x₁) + (x₁ - x₀)| := by ring_nf
          _ ≤ |z - x₁| + |x₁ - x₀| := abs_add_le _ _
      dsimp [r] at hz_abs; linarith
    refine ⟨Set.Ioo (f x₁ - ρ) (f x₁ + ρ), fun w hw ↦ ?_, isOpen_Ioo,
      mem_Ioo_sub_add_iff.mpr (by simpa using hρ_pos)⟩
    obtain ⟨xStar, hxStar_mem, hxStar_eq⟩ := exists_preimage_in_Icc_of_linear_approx hf'
      hr_pos.le hη_pos.le hη_val
      (fun x hx y hy ↦ hI₀_lin x (hΩ_sub_I₀ (hball_sub_Ω hx)) y (hΩ_sub_I₀ (hball_sub_Ω hy)))
      (mem_Ioo_sub_add_iff.mp hw).le
    exact ⟨xStar, hball_sub_Ω hxStar_mem, hxStar_eq⟩
  let g : 𝒩 → 𝒩 := Function.invFunOn f Ω
  have hg_left : ∀ x ∈ Ω, g (f x) = x := fun x hx ↦ hinj.leftInvOn_invFunOn hx
  have hg_right : ∀ y ∈ f '' Ω, f (g y) = y ∧ g y ∈ Ω := fun y hy ↦
    ⟨Function.invFunOn_eq hy, Function.invFunOn_mem hy⟩
  have hg_lip : ∀ u ∈ f '' Ω, ∀ v ∈ f '' Ω, |g v - g u| ≤ 2 / |c| * |v - u| := by
    intro u hu v hv
    have hlb := h_lower_I₀ (g u) (hΩ_sub_I₀ (hg_right u hu).2) (g v) (hΩ_sub_I₀ (hg_right v hv).2)
    rw [(hg_right u hu).1, (hg_right v hv).1] at hlb
    have h1 : |c| / 2 ≤ (1 - η) * |c| := by
      linarith [mul_lt_mul_of_pos_right hη_lt hc_pos]
    have h3 : |c| / 2 * |g v - g u| ≤ |v - u| :=
      (mul_le_mul_of_nonneg_right h1 (abs_nonneg _)).trans hlb
    calc |g v - g u| = 2 / |c| * (|c| / 2 * |g v - g u|) := by field_simp [hc_pos.ne']
      _ ≤ 2 / |c| * |v - u| := mul_le_mul_of_nonneg_left h3 (by positivity)
  have hg_hasDeriv : ∀ y ∈ f '' Ω, HasOrderedDerivAt g (1 / orderedDeriv f (g y)) y := by
    intro y hy
    rw [hasOrderedDerivAt_def]
    intro ε hε
    obtain ⟨r₁, hr₁, hr₁_sub⟩ := (nhds_basis_abs_sub_lt y).mem_iff.mp (himg_open.mem_nhds hy)
    let ε' := ε * |c| ^ 2 / 4
    have hε' : 0 < ε' := by positivity
    obtain ⟨δ₁, hδ₁, hb₁⟩ := (hasOrderedDerivAt_def f (orderedDeriv f (g y)) (g y)).mp
      (hI₀_diff (g y) (hΩ_sub_I₀ (hg_right y hy).2)).hasOrderedDerivAt ε' hε'
    refine ⟨min r₁ (δ₁ * |c| / 2), lt_min hr₁ (by positivity), fun v hv ↦ ?_⟩
    have hv_mem : v ∈ f '' Ω := hr₁_sub (lt_of_lt_of_le hv (min_le_left _ _))
    have hdist : |g v - g y| < δ₁ := by
      calc |g v - g y| ≤ 2 / |c| * |v - y| := hg_lip y hy v hv_mem
        _ < 2 / |c| * (δ₁ * |c| / 2) :=
            mul_lt_mul_of_pos_left (lt_of_lt_of_le hv (min_le_right _ _)) (by positivity)
        _ = δ₁ := by field_simp [hc_pos.ne']
    have hyx_le : |g v - g y| ≤ 2 / |c| * |f (g v) - f (g y)| := by
      rw [(hg_right v hv_mem).1, (hg_right y hy).1]; exact hg_lip y hy v hv_mem
    have hbound := inverse_remainder_bound hf' (h_deriv_lb (g y) (hg_right y hy).2) hyx_le
      hε'.le (hb₁ (g v) hdist)
    rw [(hg_right v hv_mem).1, (hg_right y hy).1] at hbound
    calc |g v - g y - 1 / orderedDeriv f (g y) * (v - y)|
        ≤ 4 / |c| ^ 2 * ε' * |v - y| := hbound
      _ = ε * |v - y| := by dsimp [ε']; field_simp [hc_pos.ne']
  have hg_deriv_eq : ∀ y ∈ f '' Ω, orderedDeriv g y = 1 / orderedDeriv f (g y) :=
    fun y hy ↦ (hg_hasDeriv y hy).orderedDeriv_eq
  have hg_wlud : IsWLUDOn g (f '' Ω) := by
    rw [isWLUDOn_def]
    intro y₀ hy₀
    rw [isWLUDAt_def]
    refine ⟨f '' Ω, himg_open, hy₀, Set.Subset.rfl,
      fun y hy ↦ (hg_hasDeriv y hy).isOrderedDiffAt, fun ε hε ↦ ?_⟩
    obtain ⟨r₀, hr₀, hr₀_sub⟩ := (nhds_basis_abs_sub_lt y₀).mem_iff.mp (himg_open.mem_nhds hy₀)
    let ε' := ε * |c| ^ 2 / 4
    have hε' : 0 < ε' := by positivity
    obtain ⟨_, _, _, _, _, hbf₁⟩ :=
      (isWLUDAt_def f A (g y₀)).mp ((isWLUDOn_def f A).mp hf (g y₀) (hΩ_sub_A (hg_right y₀ hy₀).2))
    obtain ⟨δ₁, hδ₁, _, hbound₁⟩ := hbf₁ ε' hε'
    let δ := min r₀ (δ₁ * |c| / 2)
    have hIoo_sub : Set.Ioo (y₀ - δ) (y₀ + δ) ⊆ f '' Ω := fun z hz ↦
      hr₀_sub (lt_of_lt_of_le (mem_Ioo_sub_add_iff.mp hz) (min_le_left _ _))
    have hmap_δ₁ : ∀ z ∈ Set.Ioo (y₀ - δ) (y₀ + δ), g z ∈ Set.Ioo (g y₀ - δ₁) (g y₀ + δ₁) := by
      intro z hz
      rw [mem_Ioo_sub_add_iff]
      calc |g z - g y₀| ≤ 2 / |c| * |z - y₀| := hg_lip y₀ hy₀ z (hIoo_sub hz)
        _ < 2 / |c| * (δ₁ * |c| / 2) := mul_lt_mul_of_pos_left
            (lt_of_lt_of_le (mem_Ioo_sub_add_iff.mp hz) (min_le_right _ _)) (by positivity)
        _ = δ₁ := by field_simp [hc_pos.ne']
    refine ⟨δ, lt_min hr₀ (by positivity), hIoo_sub, fun u hu v hv ↦ ?_⟩
    have hu_img : u ∈ f '' Ω := hIoo_sub hu
    have hv_img : v ∈ f '' Ω := hIoo_sub hv
    have hyx_le : |g v - g u| ≤ 2 / |c| * |f (g v) - f (g u)| := by
      rw [(hg_right v hv_img).1, (hg_right u hu_img).1]; exact hg_lip u hu_img v hv_img
    have hbound := inverse_remainder_bound hf' (h_deriv_lb (g u) (hg_right u hu_img).2) hyx_le
      hε'.le (hbound₁ (g u) (hmap_δ₁ u hu) (g v) (hmap_δ₁ v hv))
    rw [(hg_right u hu_img).1, (hg_right v hv_img).1, ← hg_deriv_eq u hu_img] at hbound
    calc |g v - g u - orderedDeriv g u * (v - u)|
        ≤ 4 / |c| ^ 2 * ε' * |v - u| := hbound
      _ = ε * |v - u| := by dsimp [ε']; field_simp [hc_pos.ne']
  exact ⟨Ω, hΩ_open, hx₀Ω, hΩ_sub_A, hinj, himg_open, h_deriv_ne,
    g, hg_left, hg_right, hg_wlud, hg_deriv_eq⟩

/-- Local Intermediate Value Theorem for one-variable `WLUD` functions: if `f` is `WLUD` on `A`
and `orderedDeriv f x₀ ≠ 0` at `x₀ ∈ A`, then there exists an open neighborhood `Ω ⊆ A` of `x₀` on
which `f` is injective and for any `a < b` in `f '' Ω` and `c ∈ Set.Ioo a b`, there exists `x`
strictly between `Function.invFunOn f Ω a` and `Function.invFunOn f Ω b` with `f x = c`. -/
theorem local_intermediate_value_theorem {f : 𝒩 → 𝒩} {A : Set 𝒩} {x₀ : 𝒩}
    (hf : IsWLUDOn f A) (hx₀ : x₀ ∈ A) (hf' : orderedDeriv f x₀ ≠ 0) :
    ∃ Ω, IsOpen Ω ∧ x₀ ∈ Ω ∧ Ω ⊆ A ∧ Set.InjOn f Ω ∧
      ∀ a ∈ f '' Ω, ∀ b ∈ f '' Ω, a < b → ∀ c ∈ Set.Ioo a b,
        ∃ x ∈ Set.Ioo (min (Function.invFunOn f Ω a) (Function.invFunOn f Ω b))
          (max (Function.invFunOn f Ω a) (Function.invFunOn f Ω b)),
          f x = c := by
  let m := orderedDeriv f x₀
  have hm_pos : 0 < |m| := abs_pos.mpr hf'
  obtain ⟨η, hη_pos, hη_val, hη_lt⟩ := exists_pos_infinitesimal (𝒩 := 𝒩)
  obtain ⟨δ₀, hδ₀, hI_A, _, _, hI_lin⟩ :=
    uniform_linear_approx_around ((isWLUDOn_def f A).mp hf x₀ hx₀) hf' hη_pos
  let I := Set.Ioo (x₀ - δ₀) (x₀ + δ₀)
  have h1mη : 0 < 1 - η := by linarith
  have h_mono_pos : 0 < m → StrictMonoOn f I := by
    intro hm x hx y hy hxy
    have hyx_pos : 0 < y - x := sub_pos.mpr hxy
    have hlin := hI_lin x hx y hy
    rw [abs_of_pos hm, abs_of_pos hyx_pos] at hlin
    have h1 := (abs_le.mp hlin).1
    have hpos : 0 < (1 - η) * m * (y - x) := mul_pos (mul_pos h1mη hm) hyx_pos
    linarith [show m * (y - x) - η * m * (y - x) = (1 - η) * m * (y - x) by ring]
  have h_anti_neg : m < 0 → StrictAntiOn f I := by
    intro hm x hx y hy hxy
    have hyx_pos : 0 < y - x := sub_pos.mpr hxy
    have hlin := hI_lin x hx y hy
    rw [abs_of_neg hm, abs_of_pos hyx_pos] at hlin
    have h2 := (abs_le.mp hlin).2
    have hneg : (1 - η) * m * (y - x) < 0 :=
      mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg h1mη hm) hyx_pos
    linarith [show m * (y - x) + η * -m * (y - x) = (1 - η) * m * (y - x) by ring]
  have hinj_I : Set.InjOn f I := by
    rcases lt_trichotomy 0 m with hm | hm | hm
    · exact (h_mono_pos hm).injOn
    · exact absurd hm.symm hf'
    · exact (h_anti_neg hm).injOn
  let δ := δ₀ / 6
  have hδ_pos : 0 < δ := by dsimp [δ]; positivity
  let Ω := Set.Ioo (x₀ - δ) (x₀ + δ)
  have hΩ_sub_I : Ω ⊆ I := fun z hz ↦ by
    have hz' : |z - x₀| < δ := mem_Ioo_sub_add_iff.mp hz
    dsimp [δ] at hz'
    exact mem_Ioo_sub_add_iff.mpr (by linarith)
  refine ⟨Ω, isOpen_Ioo, mem_Ioo_sub_add_iff.mpr (by simpa using hδ_pos), hΩ_sub_I.trans hI_A,
    hinj_I.mono hΩ_sub_I, fun a ha b hb hab c hc ↦ ?_⟩
  let u := Function.invFunOn f Ω a
  let v := Function.invFunOn f Ω b
  have huΩ : u ∈ Ω := Function.invFunOn_mem ha
  have hvΩ : v ∈ Ω := Function.invFunOn_mem hb
  have hfu : f u = a := Function.invFunOn_eq ha
  have hfv : f v = b := Function.invFunOn_eq hb
  have hu_abs : |u - x₀| < δ := mem_Ioo_sub_add_iff.mp huΩ
  have hv_abs : |v - x₀| < δ := mem_Ioo_sub_add_iff.mp hvΩ
  have hvu_lt : |v - u| < 2 * δ := by
    have htri : |v - u| ≤ |v - x₀| + |u - x₀| := by
      calc |v - u| = |(v - x₀) - (u - x₀)| := by ring_nf
        _ ≤ |v - x₀| + |u - x₀| := abs_sub _ _
    linarith
  have hfvu_le : |b - a| ≤ (1 + η) * |m| * |v - u| := by
    rw [← hfv, ← hfu]
    have hlin := hI_lin u (hΩ_sub_I huΩ) v (hΩ_sub_I hvΩ)
    have htri : |f v - f u| ≤ |f v - f u - m * (v - u)| + |m * (v - u)| := by
      calc |f v - f u| = |(f v - f u - m * (v - u)) + m * (v - u)| := by ring_nf
        _ ≤ |f v - f u - m * (v - u)| + |m * (v - u)| := abs_add_le _ _
    rw [abs_mul] at htri
    linarith [show η * |m| * |v - u| + |m| * |v - u| = (1 + η) * |m| * |v - u| by ring]
  have hca_lt : |c - f u| < (1 + η) * |m| * (2 * δ) := by
    rw [hfu, abs_of_pos (sub_pos.mpr hc.1)]
    have hba : c - a < |b - a| := by
      rw [abs_of_pos (sub_pos.mpr hab)]
      linarith [hc.2]
    have hmul_lt : (1 + η) * |m| * |v - u| < (1 + η) * |m| * (2 * δ) :=
      mul_lt_mul_of_pos_left hvu_lt (by positivity)
    exact hba.trans_le hfvu_le |>.trans hmul_lt
  let R := |m|⁻¹ * |c - f u| / (1 - η)
  have hR_nonneg : 0 ≤ R := by dsimp [R]; positivity
  have hR_lt : R < 4 * δ := by
    have h1 : |m|⁻¹ * |c - f u| < (1 + η) * (2 * δ) := by
      calc |m|⁻¹ * |c - f u|
          < |m|⁻¹ * ((1 + η) * |m| * (2 * δ)) :=
            mul_lt_mul_of_pos_left hca_lt (inv_pos.mpr hm_pos)
        _ = (1 + η) * (2 * δ) := by field_simp [hm_pos.ne']
    have h2 : (1 + η) * (2 * δ) < 4 * δ * (1 - η) := by
      have h3 : 1 + η < 2 * (1 - η) := by linarith
      nlinarith
    rw [div_lt_iff₀ h1mη]
    exact h1.trans h2
  have hball_sub_I : Set.Icc (u - R) (u + R) ⊆ I := fun z hz ↦ by
    rw [mem_Ioo_sub_add_iff]
    have hz_abs : |z - u| ≤ R := mem_Icc_sub_add_iff.mp hz
    have htri : |z - x₀| ≤ |z - u| + |u - x₀| := by
      calc |z - x₀| = |(z - u) + (u - x₀)| := by ring_nf
        _ ≤ |z - u| + |u - x₀| := abs_add_le _ _
    dsimp [δ] at hR_lt hu_abs hδ_pos
    linarith
  have hcenter_le : |c - f u| ≤ (1 - η) * |m| * R := by
    dsimp [R]; field_simp [hm_pos.ne', h1mη.ne']; rfl
  obtain ⟨x, hx_mem, hfx⟩ := exists_preimage_in_Icc_of_linear_approx hf' hR_nonneg hη_pos.le
    hη_val (fun x hx y hy ↦ hI_lin x (hball_sub_I hx) y (hball_sub_I hy)) hcenter_le
  have hxI : x ∈ I := hball_sub_I hx_mem
  refine ⟨x, ?_, hfx⟩
  have huI : u ∈ I := hΩ_sub_I huΩ
  have hvI : v ∈ I := hΩ_sub_I hvΩ
  rcases lt_trichotomy 0 m with hm | hm | hm
  · have hmono := h_mono_pos hm
    have huv : u < v := by
      by_contra hle
      have hfv_le : f v ≤ f u := hmono.monotoneOn hvI huI (le_of_not_gt hle)
      linarith [hfu, hfv]
    have hux : u < x := by
      by_contra hle
      have hfx_le : f x ≤ f u := hmono.monotoneOn hxI huI (le_of_not_gt hle)
      linarith [hfu, hfx, hc.1]
    have hxv : x < v := by
      by_contra hle
      have hfv_le : f v ≤ f x := hmono.monotoneOn hvI hxI (le_of_not_gt hle)
      linarith [hfv, hfx, hc.2]
    rw [min_eq_left huv.le, max_eq_right huv.le]
    exact ⟨hux, hxv⟩
  · exact absurd hm.symm hf'
  · have hanti := h_anti_neg hm
    have hvu : v < u := by
      by_contra hle
      have hfv_le : f v ≤ f u := hanti.antitoneOn huI hvI (le_of_not_gt hle)
      linarith [hfu, hfv]
    have hvx : v < x := by
      by_contra hle
      have hfv_le : f v ≤ f x := hanti.antitoneOn hxI hvI (le_of_not_gt hle)
      linarith [hfv, hfx, hc.2]
    have hxu : x < u := by
      by_contra hle
      have hfx_le : f x ≤ f u := hanti.antitoneOn huI hxI (le_of_not_gt hle)
      linarith [hfu, hfx, hc.1]
    rw [min_eq_right hvu.le, max_eq_left hvu.le]
    exact ⟨hvx, hxu⟩

/-- Local Mean Value Theorem for one-variable `WLUD^2` functions: if `f` is `WLUD^2` on `A` and
`iterOrderedDeriv 2 f x₀ ≠ 0` at `x₀ ∈ A`, then there exists an open neighborhood `Ω ⊆ A` of `x₀`
such that for all `a, b ∈ Ω` with `a < b`, there exists `c ∈ Set.Ioo a b` with
`orderedDeriv f c = (f b - f a) / (b - a)`. -/
theorem local_mean_value_theorem {f : 𝒩 → 𝒩} {A : Set 𝒩} {x₀ : 𝒩}
    (hf : IsWLUDOrderOn 2 f A) (hx₀ : x₀ ∈ A) (hf'' : iterOrderedDeriv 2 f x₀ ≠ 0) :
    ∃ Ω, IsOpen Ω ∧ x₀ ∈ Ω ∧ Ω ⊆ A ∧
      ∀ a ∈ Ω, ∀ b ∈ Ω, a < b →
        ∃ c ∈ Set.Ioo a b, orderedDeriv f c = (f b - f a) / (b - a) := by
  let g := orderedDeriv f
  let m := iterOrderedDeriv 2 f x₀
  have hm_pos : 0 < |m| := abs_pos.mpr hf''
  have hg_wlud : IsWLUDOn g A := hf.isWLUDOn_orderedDeriv
  have hg'_ne : orderedDeriv g x₀ ≠ 0 := by
    have heq : iterOrderedDeriv 2 f x₀ = orderedDeriv g x₀ := by
      rw [show (2 : ℕ) = 1 + 1 from rfl, iterOrderedDeriv_succ, iterOrderedDeriv_one]
    exact heq ▸ hf''
  obtain ⟨Ω₁, hΩ₁_open, hx₀Ω₁, hΩ₁A, hinj₁, hlivt⟩ :=
    local_intermediate_value_theorem hg_wlud hx₀ hg'_ne
  obtain ⟨r₁, hr₁, hr₁_sub⟩ :=
    (nhds_basis_abs_sub_lt x₀).mem_iff.mp (hΩ₁_open.mem_nhds hx₀Ω₁)
  have hf_at : IsWLUDOrderAt 2 f A x₀ := (isWLUDOrderOn_def 2 f A).mp hf x₀ hx₀
  obtain ⟨r₂, hr₂, hr₂_d2⟩ := (nhds_basis_abs_sub_lt x₀).mem_iff.mp
    (hf_at.continuousAt_iterOrderedDeriv_two
      ((nhds_basis_abs_sub_lt m).mem_of_mem (by positivity : 0 < |m| / 4)))
  obtain ⟨_, _, _, _, _, hb₂⟩ := (isWLUDOrderAt_def 2 f A x₀).mp hf_at
  obtain ⟨δ₂, hδ₂, _, hbound₂⟩ := hb₂ (|m| / 8) (by positivity)
  let δ := min r₁ (min r₂ δ₂)
  have hδ_pos : 0 < δ := lt_min hr₁ (lt_min hr₂ hδ₂)
  let Ω := Set.Ioo (x₀ - δ) (x₀ + δ)
  have hΩ_sub_Ω₁ : Ω ⊆ Ω₁ := fun z hz ↦
    hr₁_sub (lt_of_lt_of_le (mem_Ioo_sub_add_iff.mp hz) (min_le_left _ _))
  refine ⟨Ω, isOpen_Ioo, mem_Ioo_sub_add_iff.mpr (by simpa using hδ_pos),
    hΩ_sub_Ω₁.trans hΩ₁A, fun a ha b hb hab ↦ ?_⟩
  have haΩ₁ : a ∈ Ω₁ := hΩ_sub_Ω₁ ha
  have hbΩ₁ : b ∈ Ω₁ := hΩ_sub_Ω₁ hb
  have ha_abs := mem_Ioo_sub_add_iff.mp ha
  have hb_abs := mem_Ioo_sub_add_iff.mp hb
  have ha_δ₂ : a ∈ Set.Ioo (x₀ - δ₂) (x₀ + δ₂) :=
    mem_Ioo_sub_add_iff.mpr
      (lt_of_lt_of_le ha_abs ((min_le_right _ _).trans (min_le_right _ _)))
  have hb_δ₂ : b ∈ Set.Ioo (x₀ - δ₂) (x₀ + δ₂) :=
    mem_Ioo_sub_add_iff.mpr
      (lt_of_lt_of_le hb_abs ((min_le_right _ _).trans (min_le_right _ _)))
  have hd2_a : |iterOrderedDeriv 2 f a - m| ≤ |m| / 4 :=
    le_of_lt (hr₂_d2 (lt_of_lt_of_le ha_abs ((min_le_right _ _).trans (min_le_left _ _))))
  have hd2_b : |iterOrderedDeriv 2 f b - m| ≤ |m| / 4 :=
    le_of_lt (hr₂_d2 (lt_of_lt_of_le hb_abs ((min_le_right _ _).trans (min_le_left _ _))))
  let h := b - a
  have hh_pos : 0 < h := sub_pos.mpr hab
  let q := (f b - f a) / h
  have hq_a : |(q - g a) - m / 2 * h| ≤ |m| / 4 * h := by
    have hrem_ab := hbound₂ a ha_δ₂ b hb_δ₂
    rw [taylorPoly_two, show b - a = h from rfl, abs_of_pos hh_pos] at hrem_ab
    have hid : (q - g a) - m / 2 * h =
        (f b - (f a + orderedDeriv f a * h + iterOrderedDeriv 2 f a / 2 * h ^ 2)) / h +
          (iterOrderedDeriv 2 f a - m) / 2 * h := by
      dsimp [q, g]; field_simp [hh_pos.ne']; ring
    rw [hid]
    have ht1 : |(f b - (f a + orderedDeriv f a * h +
        iterOrderedDeriv 2 f a / 2 * h ^ 2)) / h| ≤ |m| / 8 * h := by
      rw [abs_div, abs_of_pos hh_pos, div_le_iff₀ hh_pos]
      linarith [hrem_ab, show |m| / 8 * h ^ 2 = |m| / 8 * h * h by ring]
    have ht2 : |(iterOrderedDeriv 2 f a - m) / 2 * h| ≤ |m| / 8 * h := by
      rw [abs_mul, abs_div, abs_of_pos (zero_lt_two' 𝒩), abs_of_pos hh_pos]
      exact mul_le_mul_of_nonneg_right (by linarith) hh_pos.le
    linarith [abs_add_le
      ((f b - (f a + orderedDeriv f a * h + iterOrderedDeriv 2 f a / 2 * h ^ 2)) / h)
      ((iterOrderedDeriv 2 f a - m) / 2 * h)]
  have hq_b : |(g b - q) - m / 2 * h| ≤ |m| / 4 * h := by
    have hrem_ba := hbound₂ b hb_δ₂ a ha_δ₂
    rw [taylorPoly_two, show a - b = -h by dsimp [h]; ring, abs_neg, abs_of_pos hh_pos] at hrem_ba
    have hid : (g b - q) - m / 2 * h =
        (f a - (f b + orderedDeriv f b * -h + iterOrderedDeriv 2 f b / 2 * (-h) ^ 2)) / h +
          (iterOrderedDeriv 2 f b - m) / 2 * h := by
      dsimp [q, g]; field_simp [hh_pos.ne']; ring
    rw [hid]
    have ht1 : |(f a - (f b + orderedDeriv f b * -h +
        iterOrderedDeriv 2 f b / 2 * (-h) ^ 2)) / h| ≤ |m| / 8 * h := by
      rw [abs_div, abs_of_pos hh_pos, div_le_iff₀ hh_pos]
      linarith [hrem_ba, show |m| / 8 * h ^ 2 = |m| / 8 * h * h by ring]
    have ht2 : |(iterOrderedDeriv 2 f b - m) / 2 * h| ≤ |m| / 8 * h := by
      rw [abs_mul, abs_div, abs_of_pos (zero_lt_two' 𝒩), abs_of_pos hh_pos]
      exact mul_le_mul_of_nonneg_right (by linarith) hh_pos.le
    linarith [abs_add_le
      ((f a - (f b + orderedDeriv f b * -h + iterOrderedDeriv 2 f b / 2 * (-h) ^ 2)) / h)
      ((iterOrderedDeriv 2 f b - m) / 2 * h)]
  have hinv_a : Function.invFunOn g Ω₁ (g a) = a := hinj₁.leftInvOn_invFunOn haΩ₁
  have hinv_b : Function.invFunOn g Ω₁ (g b) = b := hinj₁.leftInvOn_invFunOn hbΩ₁
  rcases lt_trichotomy 0 m with hm | hm | hm
  · rw [abs_of_pos hm] at hq_a hq_b
    have hpos4 : 0 < m / 4 * h := mul_pos (by linarith) hh_pos
    have hga_lt_q : g a < q := by linarith [(abs_le.mp hq_a).1]
    have hq_lt_gb : q < g b := by linarith [(abs_le.mp hq_b).1]
    obtain ⟨c, hc_mem, hgc⟩ := hlivt (g a) (Set.mem_image_of_mem g haΩ₁)
      (g b) (Set.mem_image_of_mem g hbΩ₁) (hga_lt_q.trans hq_lt_gb) q ⟨hga_lt_q, hq_lt_gb⟩
    rw [hinv_a, hinv_b, min_eq_left hab.le, max_eq_right hab.le] at hc_mem
    exact ⟨c, hc_mem, hgc⟩
  · exact absurd hm.symm hf''
  · rw [abs_of_neg hm] at hq_a hq_b
    have hneg4 : m / 4 * h < 0 := mul_neg_of_neg_of_pos (by linarith) hh_pos
    have hq_lt_ga : q < g a := by linarith [(abs_le.mp hq_a).2]
    have hgb_lt_q : g b < q := by linarith [(abs_le.mp hq_b).2]
    obtain ⟨c, hc_mem, hgc⟩ := hlivt (g b) (Set.mem_image_of_mem g hbΩ₁)
      (g a) (Set.mem_image_of_mem g haΩ₁) (hgb_lt_q.trans hq_lt_ga) q ⟨hgb_lt_q, hq_lt_ga⟩
    rw [hinv_b, hinv_a, min_eq_right hab.le, max_eq_left hab.le] at hc_mem
    exact ⟨c, hc_mem, hgc⟩

end CompleteCalculus

/-! ### 2. Non-Archimedean L'Hôpital's Rule -/

section LHopital

variable {𝒩 : Type*} [Field 𝒩] [LinearOrder 𝒩] [IsStrictOrderedRing 𝒩]
  [TopologicalSpace 𝒩] [OrderTopology 𝒩]

private lemma nhdsWithin_compl_singleton_neBot (a : 𝒩) :
    (nhdsWithin a ({a}ᶜ : Set 𝒩)).NeBot := by
  rw [Filter.neBot_iff]
  intro hbot
  have hemp : (∅ : Set 𝒩) ∈ nhdsWithin a ({a}ᶜ : Set 𝒩) := by
    rw [hbot]; exact Filter.mem_bot
  rw [mem_nhdsWithin] at hemp
  obtain ⟨U, hU_open, haU, hU_inter⟩ := hemp
  obtain ⟨δ, hδ, hδU⟩ := (nhds_basis_abs_sub_lt a).mem_iff.mp (hU_open.mem_nhds haU)
  have hxU : a + δ / 2 ∈ U := hδU (by
    change |a + δ / 2 - a| < δ
    rw [show a + δ / 2 - a = δ / 2 by ring, abs_of_pos (half_pos hδ)]
    exact half_lt_self hδ)
  have hxne : a + δ / 2 ∈ ({a}ᶜ : Set 𝒩) := by
    rw [Set.mem_compl_singleton_iff]
    linarith
  exact Set.notMem_empty _ (hU_inter ⟨hxU, hxne⟩)

private lemma tendsto_quadratic_quotient {h : 𝒩 → 𝒩} {A : Set 𝒩} {a : 𝒩}
    (hh : IsWLUDOrderAt 2 h A a) (hha : h a = 0) (hh'a : orderedDeriv h a = 0) :
    Tendsto (fun x ↦ h x / (x - a) ^ 2) (nhdsWithin a {a}ᶜ)
      (𝓝 (iterOrderedDeriv 2 h a / 2)) := by
  rw [(nhds_basis_abs_sub_lt (iterOrderedDeriv 2 h a / 2)).tendsto_right_iff]
  intro ε hε
  obtain ⟨_, _, _, _, _, hb⟩ := (isWLUDOrderAt_def 2 h A a).mp hh
  obtain ⟨δ, hδ, _, hbound⟩ := hb (ε / 2) (half_pos hε)
  rw [eventually_nhdsWithin_iff]
  filter_upwards [(nhds_basis_abs_sub_lt a).mem_of_mem hδ] with x hx hx_ne
  have ha_mem : a ∈ Set.Ioo (a - δ) (a + δ) := mem_Ioo_sub_add_iff.mpr (by simpa using hδ)
  have hx_mem : x ∈ Set.Ioo (a - δ) (a + δ) := mem_Ioo_sub_add_iff.mpr hx
  have hrem := hbound a ha_mem x hx_mem
  rw [taylorPoly_two, hha, hh'a, zero_mul, zero_add, zero_add] at hrem
  have hsub_ne : x - a ≠ 0 := sub_ne_zero.mpr (Set.mem_compl_singleton_iff.mp hx_ne)
  have hsq_pos : 0 < |x - a| ^ 2 := pow_pos (abs_pos.mpr hsub_ne) 2
  have hquot : h x / (x - a) ^ 2 - iterOrderedDeriv 2 h a / 2 =
      (h x - iterOrderedDeriv 2 h a / 2 * (x - a) ^ 2) / (x - a) ^ 2 := by
    field_simp [pow_ne_zero 2 hsub_ne]
  rw [hquot, abs_div, abs_pow]
  calc |h x - iterOrderedDeriv 2 h a / 2 * (x - a) ^ 2| / |x - a| ^ 2
      ≤ (ε / 2 * |x - a| ^ 2) / |x - a| ^ 2 := div_le_div_of_nonneg_right hrem hsq_pos.le
    _ = ε / 2 := mul_div_cancel_right₀ _ hsq_pos.ne'
    _ < ε := half_lt_self hε

/-- Non-Archimedean L'Hôpital's Rule for `WLUD^2` functions: if `f` and `g` are `WLUD^2` on `A`
with `a ∈ A`, `iterOrderedDeriv 2 g a ≠ 0`, `f a = 0`, `g a = 0`, `orderedDeriv g x ≠ 0` on a
punctured neighborhood `Ω \ {a}` of `a`, and `orderedDeriv f x / orderedDeriv g x → L` along
`nhdsWithin a {a}ᶜ`, then `g` is nonzero on a punctured neighborhood of `a` and `f x / g x → L`
along `nhdsWithin a {a}ᶜ`. -/
theorem lhopital_rule {f g : 𝒩 → 𝒩} {A Ω : Set 𝒩} {a L : 𝒩}
    (hf : IsWLUDOrderOn 2 f A) (hg : IsWLUDOrderOn 2 g A) (ha : a ∈ A)
    (hg'' : iterOrderedDeriv 2 g a ≠ 0) (hfa : f a = 0) (hga : g a = 0)
    (hΩ : Ω ∈ 𝓝 a) (hg'_ne : ∀ x ∈ Ω, x ≠ a → orderedDeriv g x ≠ 0)
    (hlim : Tendsto (fun x ↦ orderedDeriv f x / orderedDeriv g x) (nhdsWithin a {a}ᶜ) (𝓝 L)) :
    (∃ U ∈ 𝓝 a, ∀ x ∈ U, x ≠ a → g x ≠ 0) ∧
      Tendsto (fun x ↦ f x / g x) (nhdsWithin a {a}ᶜ) (𝓝 L) := by
  have hneBot : (nhdsWithin a ({a}ᶜ : Set 𝒩)).NeBot := nhdsWithin_compl_singleton_neBot a
  have hf_at : IsWLUDOrderAt 2 f A a := (isWLUDOrderOn_def 2 f A).mp hf a ha
  have hg_at : IsWLUDOrderAt 2 g A a := (isWLUDOrderOn_def 2 g A).mp hg a ha
  have hf1 : IsWLUDAt f A a := hf_at.isWLUDAt
  have hg1 : IsWLUDAt g A a := hg_at.isWLUDAt
  have hf'_cont : ContinuousAt (orderedDeriv f) a := hf1.continuousAt_orderedDeriv
  have hg'_cont : ContinuousAt (orderedDeriv g) a := hg1.continuousAt_orderedDeriv
  by_cases hg'0 : orderedDeriv g a = 0
  · -- Degenerate first-order case `g'(a) = 0`: deduce `f'(a) = 0`, then expand to second order.
    have hf'_lim0 : Tendsto (orderedDeriv f) (nhdsWithin a {a}ᶜ) (𝓝 0) := by
      have hprod : Tendsto
          (fun x ↦ (orderedDeriv f x / orderedDeriv g x) * orderedDeriv g x)
          (nhdsWithin a {a}ᶜ) (𝓝 (L * 0)) :=
        hlim.mul (hg'0 ▸ hg'_cont.tendsto.mono_left nhdsWithin_le_nhds)
      rw [mul_zero] at hprod
      refine hprod.congr' ?_
      rw [Filter.EventuallyEq, eventually_nhdsWithin_iff]
      filter_upwards [hΩ] with x hxΩ hx_ne
      exact div_mul_cancel₀ _ (hg'_ne x hxΩ (Set.mem_compl_singleton_iff.mp hx_ne))
    have hf'0 : orderedDeriv f a = 0 :=
      tendsto_nhds_unique (hf'_cont.tendsto.mono_left nhdsWithin_le_nhds) hf'_lim0
    have hf'_slope : Tendsto (fun x ↦ orderedDeriv f x / (x - a))
        (nhdsWithin a {a}ᶜ) (𝓝 (iterOrderedDeriv 2 f a)) := by
      have hd : HasOrderedDerivAt (orderedDeriv f) (iterOrderedDeriv 2 f a) a := by
        have heq : iterOrderedDeriv 2 f a = orderedDeriv (orderedDeriv f) a := by
          rw [show (2 : ℕ) = 1 + 1 from rfl, iterOrderedDeriv_succ, iterOrderedDeriv_one]
        exact heq ▸ hf_at.isWLUDAt_orderedDeriv.isOrderedDiffAt.hasOrderedDerivAt
      simpa [hf'0] using hasOrderedDerivAt_iff_tendsto_slope.mp hd
    have hg'_slope : Tendsto (fun x ↦ orderedDeriv g x / (x - a))
        (nhdsWithin a {a}ᶜ) (𝓝 (iterOrderedDeriv 2 g a)) := by
      have hd : HasOrderedDerivAt (orderedDeriv g) (iterOrderedDeriv 2 g a) a := by
        have heq : iterOrderedDeriv 2 g a = orderedDeriv (orderedDeriv g) a := by
          rw [show (2 : ℕ) = 1 + 1 from rfl, iterOrderedDeriv_succ, iterOrderedDeriv_one]
        exact heq ▸ hg_at.isWLUDAt_orderedDeriv.isOrderedDiffAt.hasOrderedDerivAt
      simpa [hg'0] using hasOrderedDerivAt_iff_tendsto_slope.mp hd
    have hderiv_ratio : Tendsto (fun x ↦ orderedDeriv f x / orderedDeriv g x)
        (nhdsWithin a {a}ᶜ) (𝓝 (iterOrderedDeriv 2 f a / iterOrderedDeriv 2 g a)) := by
      refine (hf'_slope.div hg'_slope hg'').congr' ?_
      rw [Filter.EventuallyEq, eventually_nhdsWithin_iff]
      filter_upwards [hΩ] with x hxΩ hx_ne
      have hsub_ne : x - a ≠ 0 := sub_ne_zero.mpr (Set.mem_compl_singleton_iff.mp hx_ne)
      have hgx_ne : orderedDeriv g x ≠ 0 := hg'_ne x hxΩ (Set.mem_compl_singleton_iff.mp hx_ne)
      change (orderedDeriv f x / (x - a)) / (orderedDeriv g x / (x - a)) =
        orderedDeriv f x / orderedDeriv g x
      field_simp [hsub_ne, hgx_ne]
    have hL_eq : L = iterOrderedDeriv 2 f a / iterOrderedDeriv 2 g a :=
      tendsto_nhds_unique hlim hderiv_ratio
    have hf_quad := tendsto_quadratic_quotient hf_at hfa hf'0
    have hg_quad := tendsto_quadratic_quotient hg_at hga hg'0
    have hg''_half_pos : 0 < |iterOrderedDeriv 2 g a / 2| := by
      rw [abs_div, abs_of_pos (zero_lt_two' 𝒩)]
      exact div_pos (abs_pos.mpr hg'') (zero_lt_two' 𝒩)
    have hg_ev_ne : ∀ᶠ x in nhdsWithin a {a}ᶜ, g x ≠ 0 := by
      have hev := (nhds_basis_abs_sub_lt (iterOrderedDeriv 2 g a / 2)).tendsto_right_iff.mp hg_quad
        (|iterOrderedDeriv 2 g a / 2| / 2) (half_pos hg''_half_pos)
      filter_upwards [hev, self_mem_nhdsWithin] with x hx hx_ne hgx0
      rw [hgx0, zero_div, zero_sub, abs_neg] at hx
      linarith
    rw [eventually_nhdsWithin_iff] at hg_ev_ne
    refine ⟨⟨{x | x ≠ a → g x ≠ 0}, hg_ev_ne, fun x hx hxa ↦ hx hxa⟩, ?_⟩
    have hg''_half_ne : iterOrderedDeriv 2 g a / 2 ≠ 0 :=
      div_ne_zero hg'' (two_ne_zero' 𝒩)
    have hval_eq : (iterOrderedDeriv 2 f a / 2) / (iterOrderedDeriv 2 g a / 2) = L := by
      rw [hL_eq]; field_simp [hg'']
    rw [← hval_eq]
    refine (hf_quad.div hg_quad hg''_half_ne).congr' ?_
    rw [Filter.EventuallyEq, eventually_nhdsWithin_iff]
    filter_upwards [hg_ev_ne] with x hxg hx_ne
    have hxa : x ≠ a := Set.mem_compl_singleton_iff.mp hx_ne
    have hsq_ne : (x - a) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr hxa)
    have hgx_ne : g x ≠ 0 := hxg hxa
    change (f x / (x - a) ^ 2) / (g x / (x - a) ^ 2) = f x / g x
    field_simp [hsq_ne, hgx_ne]
  · -- Nondegenerate first-order case `g'(a) ≠ 0`.
    have hf_slope : Tendsto (fun x ↦ f x / (x - a)) (nhdsWithin a {a}ᶜ) (𝓝 (orderedDeriv f a)) := by
      simpa [hfa] using hasOrderedDerivAt_iff_tendsto_slope.mp hf1.isOrderedDiffAt.hasOrderedDerivAt
    have hg_slope : Tendsto (fun x ↦ g x / (x - a)) (nhdsWithin a {a}ᶜ) (𝓝 (orderedDeriv g a)) := by
      simpa [hga] using hasOrderedDerivAt_iff_tendsto_slope.mp hg1.isOrderedDiffAt.hasOrderedDerivAt
    have hderiv_lim : Tendsto (fun x ↦ orderedDeriv f x / orderedDeriv g x)
        (nhdsWithin a {a}ᶜ) (𝓝 (orderedDeriv f a / orderedDeriv g a)) :=
      (hf'_cont.tendsto.mono_left nhdsWithin_le_nhds).div
        (hg'_cont.tendsto.mono_left nhdsWithin_le_nhds) hg'0
    have hL_eq : L = orderedDeriv f a / orderedDeriv g a :=
      tendsto_nhds_unique hlim hderiv_lim
    have hg'_pos : 0 < |orderedDeriv g a| := abs_pos.mpr hg'0
    have hg_ev_ne : ∀ᶠ x in nhdsWithin a {a}ᶜ, g x ≠ 0 := by
      have hev := (nhds_basis_abs_sub_lt (orderedDeriv g a)).tendsto_right_iff.mp hg_slope
        (|orderedDeriv g a| / 2) (half_pos hg'_pos)
      filter_upwards [hev, self_mem_nhdsWithin] with x hx hx_ne hgx0
      rw [hgx0, zero_div, zero_sub, abs_neg] at hx
      linarith
    rw [eventually_nhdsWithin_iff] at hg_ev_ne
    refine ⟨⟨{x | x ≠ a → g x ≠ 0}, hg_ev_ne, fun x hx hxa ↦ hx hxa⟩, ?_⟩
    rw [hL_eq]
    refine (hf_slope.div hg_slope hg'0).congr' ?_
    rw [Filter.EventuallyEq, eventually_nhdsWithin_iff]
    filter_upwards [hg_ev_ne] with x hxg hx_ne
    have hxa : x ≠ a := Set.mem_compl_singleton_iff.mp hx_ne
    have hsub_ne : x - a ≠ 0 := sub_ne_zero.mpr hxa
    have hgx_ne : g x ≠ 0 := hxg hxa
    change (f x / (x - a)) / (g x / (x - a)) = f x / g x
    field_simp [hsub_ne, hgx_ne]

end LHopital

/-! ### 3. Repaired One-Variable Taylor's Theorem with Remainder -/

section TaylorRemainder

variable {𝒩 : Type*} [Field 𝒩] [LinearOrder 𝒩] [IsStrictOrderedRing 𝒩]
  [Archimedean (FiniteArchimedeanClass 𝒩)] [Nontrivial (FiniteArchimedeanClass 𝒩)]
  [UniformSpace 𝒩] [OrderTopology 𝒩] [IsUniformAddGroup 𝒩] [CompleteSpace 𝒩]

/-- Repaired one-variable Taylor's Theorem with Lagrange Remainder over a complete non-Archimedean
ordered field: if `f` is `WLUD^(k + 2)` on `A`, `iterOrderedDeriv j f` is `WLUD^2` on `A` for all
`j ≤ k`, `x ∈ A`, and `iterOrderedDeriv (k + 2) f x ≠ 0`, then there exists an open neighborhood
`U ⊆ A` of `x` such that every `y ∈ U` admits `c ∈ Set.Icc (min y x) (max y x)` satisfying
`f y = taylorPoly k f x y + iterOrderedDeriv (k + 1) f c / ((k + 1).factorial : 𝒩) * (y - x)^(k+1)`.
-/
theorem taylor_theorem_with_remainder {k : ℕ} {f : 𝒩 → 𝒩} {A : Set 𝒩} {x : 𝒩}
    (hf : IsWLUDOrderOn (k + 2) f A)
    (hfj : ∀ j ≤ k, IsWLUDOrderOn 2 (iterOrderedDeriv j f) A)
    (hx : x ∈ A)
    (hx_ne : iterOrderedDeriv (k + 2) f x ≠ 0) :
    ∃ U, IsOpen U ∧ x ∈ U ∧ U ⊆ A ∧
      ∀ y ∈ U, ∃ c ∈ Set.Icc (min y x) (max y x),
        f y = taylorPoly k f x y +
          iterOrderedDeriv (k + 1) f c / ((k + 1).factorial : 𝒩) * (y - x) ^ (k + 1) := by
  let g := iterOrderedDeriv (k + 1) f
  let m := iterOrderedDeriv (k + 2) f x
  have hm_pos : 0 < |m| := abs_pos.mpr hx_ne
  have hg_wlud : IsWLUDOn g A := by
    simpa [g, iterOrderedDeriv_succ] using (hfj k le_rfl).isWLUDOn_orderedDeriv
  have hg'_x : orderedDeriv g x = m := (congrFun (iterOrderedDeriv_succ (k + 1) f) x).symm
  have hg'_ne : orderedDeriv g x ≠ 0 := hg'_x.symm ▸ hx_ne
  obtain ⟨Ω₁, hΩ₁_open, hxΩ₁, hΩ₁A, hinj₁, hlivt⟩ :=
    local_intermediate_value_theorem hg_wlud hx hg'_ne
  obtain ⟨r₁, hr₁, hr₁_sub⟩ :=
    (nhds_basis_abs_sub_lt x).mem_iff.mp (hΩ₁_open.mem_nhds hxΩ₁)
  let K : 𝒩 := ((k + 2 : ℕ) : 𝒩)
  have hK_ge2 : (2 : 𝒩) ≤ K := by
    dsimp [K]
    exact_mod_cast Nat.le_add_left 2 k
  have hK_pos : 0 < K := by linarith
  have hfac_k1_pos : (0 : 𝒩) < ((k + 1).factorial : 𝒩) :=
    Nat.cast_pos.mpr (Nat.factorial_pos (k + 1))
  have hfac_k2_pos : (0 : 𝒩) < ((k + 2).factorial : 𝒩) :=
    Nat.cast_pos.mpr (Nat.factorial_pos (k + 2))
  have hfac_k2_eq : ((k + 2).factorial : 𝒩) = K * ((k + 1).factorial : 𝒩) := by
    dsimp [K]; rw [Nat.factorial_succ (k + 1), Nat.cast_mul]
  obtain ⟨_, _, _, _, _, hbf⟩ :=
    (isWLUDOrderAt_def (k + 2) f A x).mp ((isWLUDOrderOn_def (k + 2) f A).mp hf x hx)
  obtain ⟨δ₁, hδ₁, _, hbound_f⟩ := hbf (|m| / (4 * ((k + 2).factorial : 𝒩))) (by positivity)
  obtain ⟨_, _, _, _, _, hbg⟩ :=
    (isWLUDAt_def g A x).mp ((isWLUDOn_def g A).mp hg_wlud x hx)
  obtain ⟨δ₂, hδ₂, _, hbound_g⟩ := hbg (|m| / (4 * K)) (by positivity)
  let δ := min r₁ (min δ₁ δ₂)
  have hδ_pos : 0 < δ := lt_min hr₁ (lt_min hδ₁ hδ₂)
  let U := Set.Ioo (x - δ) (x + δ)
  have hU_sub_Ω₁ : U ⊆ Ω₁ := fun z hz ↦
    hr₁_sub (lt_of_lt_of_le (mem_Ioo_sub_add_iff.mp hz) (min_le_left _ _))
  refine ⟨U, isOpen_Ioo, mem_Ioo_sub_add_iff.mpr (by simpa using hδ_pos),
    hU_sub_Ω₁.trans hΩ₁A, fun y hy ↦ ?_⟩
  by_cases hyx : y = x
  · subst hyx; exact ⟨y, ⟨min_le_left y y, le_max_left y y⟩, by simp⟩
  · let h := y - x
    have hh_ne : h ≠ 0 := sub_ne_zero.mpr hyx
    have hh_pos : 0 < |h| := abs_pos.mpr hh_ne
    have hpow_ne : h ^ (k + 1) ≠ 0 := pow_ne_zero (k + 1) hh_ne
    have hpow_pos : 0 < |h| ^ (k + 1) := pow_pos hh_pos (k + 1)
    let v := ((k + 1).factorial : 𝒩) * (f y - taylorPoly k f x y) / h ^ (k + 1)
    have hy_abs := mem_Ioo_sub_add_iff.mp hy
    have hx_δ₁ : x ∈ Set.Ioo (x - δ₁) (x + δ₁) := mem_Ioo_sub_add_iff.mpr (by simpa using hδ₁)
    have hy_δ₁ : y ∈ Set.Ioo (x - δ₁) (x + δ₁) :=
      mem_Ioo_sub_add_iff.mpr
        (lt_of_lt_of_le hy_abs ((min_le_right _ _).trans (min_le_left _ _)))
    have hx_δ₂ : x ∈ Set.Ioo (x - δ₂) (x + δ₂) := mem_Ioo_sub_add_iff.mpr (by simpa using hδ₂)
    have hy_δ₂ : y ∈ Set.Ioo (x - δ₂) (x + δ₂) :=
      mem_Ioo_sub_add_iff.mpr
        (lt_of_lt_of_le hy_abs ((min_le_right _ _).trans (min_le_right _ _)))
    have hrem_f := hbound_f x hx_δ₁ y hy_δ₁
    have htaylor_expand : taylorPoly (k + 2) f x y =
        taylorPoly k f x y + g x / ((k + 1).factorial : 𝒩) * h ^ (k + 1) +
          m / ((k + 2).factorial : 𝒩) * h ^ (k + 2) := by
      rw [show k + 2 = (k + 1) + 1 from rfl, taylorPoly_succ, taylorPoly_succ]
    have hv_id : (v - g x) - m * h / K =
        ((k + 1).factorial : 𝒩) * (f y - taylorPoly (k + 2) f x y) / h ^ (k + 1) := by
      rw [htaylor_expand, hfac_k2_eq]
      dsimp [v, h]
      have hpow_succ : (y - x) ^ (k + 2) = (y - x) ^ (k + 1) * (y - x) := pow_succ _ _
      rw [hpow_succ]
      field_simp [hpow_ne, hfac_k1_pos.ne', hK_pos.ne']
      ring
    have hv_gx : |(v - g x) - m * h / K| ≤ |m * h| / (4 * K) := by
      rw [hv_id, abs_div, abs_mul, abs_of_pos hfac_k1_pos, abs_pow, abs_mul m h]
      rw [div_le_iff₀ hpow_pos]
      calc ((k + 1).factorial : 𝒩) * |f y - taylorPoly (k + 2) f x y|
          ≤ ((k + 1).factorial : 𝒩) * (|m| / (4 * ((k + 2).factorial : 𝒩)) * |h| ^ (k + 2)) :=
            mul_le_mul_of_nonneg_left hrem_f hfac_k1_pos.le
        _ = |m| * |h| / (4 * K) * |h| ^ (k + 1) := by
            rw [hfac_k2_eq, pow_succ |h| (k + 1)]
            field_simp [hfac_k1_pos.ne', hK_pos.ne']
    have hrem_g := hbound_g x hx_δ₂ y hy_δ₂
    rw [hg'_x, show y - x = h from rfl] at hrem_g
    have hgy_v : |(g y - v) - (K - 1) / K * (m * h)| ≤ |m * h| / (2 * K) := by
      have hid2 : (g y - v) - (K - 1) / K * (m * h) =
          (g y - g x - m * h) - ((v - g x) - m * h / K) := by
        field_simp [hK_pos.ne']; ring
      rw [hid2]
      have hrg : |g y - g x - m * h| ≤ |m * h| / (4 * K) := by
        rw [abs_mul]
        calc |g y - g x - m * h| ≤ |m| / (4 * K) * |h| := hrem_g
          _ = |m| * |h| / (4 * K) := by ring
      linarith [abs_sub (g y - g x - m * h) ((v - g x) - m * h / K),
        show |m * h| / (4 * K) + |m * h| / (4 * K) = |m * h| / (2 * K) by
          field_simp [hK_pos.ne']; ring]
    let s := m * h
    have hs_ne : s ≠ 0 := mul_ne_zero hx_ne hh_ne
    have hyΩ₁ : y ∈ Ω₁ := hU_sub_Ω₁ hy
    have hinv_x : Function.invFunOn g Ω₁ (g x) = x := hinj₁.leftInvOn_invFunOn hxΩ₁
    have hinv_y : Function.invFunOn g Ω₁ (g y) = y := hinj₁.leftInvOn_invFunOn hyΩ₁
    have hc_of_gc : ∀ c ∈ Set.Ioo (min y x) (max y x), g c = v →
        ∃ c' ∈ Set.Icc (min y x) (max y x),
          f y = taylorPoly k f x y +
            iterOrderedDeriv (k + 1) f c' / ((k + 1).factorial : 𝒩) * (y - x) ^ (k + 1) := by
      intro c hc hgc
      refine ⟨c, Set.Ioo_subset_Icc_self hc, ?_⟩
      change f y = taylorPoly k f x y + g c / ((k + 1).factorial : 𝒩) * h ^ (k + 1)
      rw [hgc]
      dsimp [v]
      field_simp [hfac_k1_pos.ne', hpow_ne]
      ring
    rcases lt_trichotomy 0 s with hs | hs | hs
    · change |(v - g x) - s / K| ≤ |s| / (4 * K) at hv_gx
      change |(g y - v) - (K - 1) / K * s| ≤ |s| / (2 * K) at hgy_v
      rw [abs_of_pos hs] at hv_gx hgy_v
      have hgx_lt_v : g x < v := by
        have h1 := (abs_le.mp hv_gx).1
        have hpos : 0 < 3 * s / (4 * K) := by positivity
        have heq : s / K - s / (4 * K) = 3 * s / (4 * K) := by field_simp [hK_pos.ne']; ring
        linarith
      have hv_lt_gy : v < g y := by
        have h1 := (abs_le.mp hgy_v).1
        have hKm : 0 < 2 * K - 3 := by linarith
        have hpos : 0 < (2 * K - 3) * s / (2 * K) := by positivity
        have heq : (K - 1) / K * s - s / (2 * K) = (2 * K - 3) * s / (2 * K) := by
          field_simp [hK_pos.ne']; ring
        linarith
      obtain ⟨c, hc_mem, hgc⟩ := hlivt (g x) (Set.mem_image_of_mem g hxΩ₁)
        (g y) (Set.mem_image_of_mem g hyΩ₁) (hgx_lt_v.trans hv_lt_gy) v ⟨hgx_lt_v, hv_lt_gy⟩
      rw [hinv_x, hinv_y, min_comm x y, max_comm x y] at hc_mem
      exact hc_of_gc c hc_mem hgc
    · exact absurd hs.symm hs_ne
    · change |(v - g x) - s / K| ≤ |s| / (4 * K) at hv_gx
      change |(g y - v) - (K - 1) / K * s| ≤ |s| / (2 * K) at hgy_v
      rw [abs_of_neg hs] at hv_gx hgy_v
      have hv_lt_gx : v < g x := by
        have hneg : 3 * s / (4 * K) < 0 := div_neg_of_neg_of_pos (by linarith) (by positivity)
        linarith [(abs_le.mp hv_gx).2,
          show s / K + -s / (4 * K) = 3 * s / (4 * K) by field_simp [hK_pos.ne']; ring]
      have hgy_lt_v : g y < v := by
        have hKm : 0 < 2 * K - 3 := by linarith
        have hneg : (2 * K - 3) * s / (2 * K) < 0 :=
          div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hKm hs) (by positivity)
        linarith [(abs_le.mp hgy_v).2,
          show (K - 1) / K * s + -s / (2 * K) = (2 * K - 3) * s / (2 * K) by
            field_simp [hK_pos.ne']; ring]
      obtain ⟨c, hc_mem, hgc⟩ := hlivt (g y) (Set.mem_image_of_mem g hyΩ₁)
        (g x) (Set.mem_image_of_mem g hxΩ₁) (hgy_lt_v.trans hv_lt_gx) v ⟨hgy_lt_v, hv_lt_gx⟩
      rw [hinv_y, hinv_x] at hc_mem
      exact hc_of_gc c hc_mem hgc

end TaylorRemainder

end Nonarchimedean

end Papers.arxiv_2108_12933
