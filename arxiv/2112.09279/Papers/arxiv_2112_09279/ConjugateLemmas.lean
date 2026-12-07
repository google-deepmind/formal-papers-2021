module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimitris Bertsimas, Xavier Boix, Kimberly
   Villalobos Carballo, Dick den Hertog, "Robust Upper Bounds for Adversarial Training",
   arXiv:2112.09279 (v1), https://arxiv.org/abs/2112.09279. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.VariationalAnalysis.ConcaveConjugate
public import Papers.arxiv_2112_09279.Defs
public import TauCeti.Analysis.Convex.Conjugate

import TauCeti.Analysis.Convex.EffectiveDomain

/-!
# Composite Convex–Concave Conjugate Duality and ReLU Conjugate Computations

Formalizes the convex and concave conjugate duality lemmas and single-layer ReLU saddle
reductions of `arXiv:2112.09279v2` (Section 5 and Appendix A) under standard Lean axioms:

1. **Composite convex and concave conjugate duality**:
   `lemma1_convex_comp` (Lemma 1), unconditional weak duality `lemma2_concave_weak`, and
   convex-image / affine-map strong duality `lemma2_concave_eq_of_convex` and
   `lemma2_concave_eq_affine` (Lemma 2).
2. **Exact convex and concave conjugates for weighted ReLU functions**:
   `reluLinearConvexReal`, `reluLinearConvex`, `lemma3a_relu_conj` (Lemma 3(a)), and
   `reluAffineConcaveReal`, `reluAffineConcave`, `lemma3b_relu_concaveConj` (Lemma 3(b)) on
   `EuclideanSpace ℝ ι`.
3. **Unit-box effective-domain parameterizations and single-layer ReLU saddle step**:
   `dom_fenchelConjugate_reluLinearConvex_eq`, `dom_concaveConjugate_reluAffineConcave_eq`,
   extended-real saddle bounds/identities `ereal_iSup_reluDiff_le_unitBox` and
   `ereal_iSup_reluDiff_eq_unitBox_of_convex`, finite real `sSup`/`sInf` counterparts
   `sSup_reluDiff_le_unitBox` and `sSup_reluDiff_eq_unitBox_of_convex`, and the matrix-transpose
   ReLU splitting identity `dotProduct_mulVec_reluVec_decomp`.

## Main declarations

* `lemma1_convex_comp`, `lemma2_concave_weak`, `lemma2_concave_eq_of_convex`,
  `lemma2_concave_eq_affine`.
* `reluLinearConvexReal`, `reluLinearConvex`, `convexOn_reluLinearConvexReal`,
  `convex_epigraph_reluLinearConvex`, `continuous_reluLinearConvexReal`,
  `lowerSemicontinuous_reluLinearConvex`, `reluLinearConvex_ne_bot`, `lemma3a_relu_conj`.
* `reluAffineConcaveReal`, `reluAffineConcave`, `concaveOn_reluAffineConcaveReal`,
  `continuous_reluAffineConcaveReal`, `lemma3b_relu_concaveConj`.
* `dom_fenchelConjugate_reluLinearConvex_eq`, `dom_concaveConjugate_reluAffineConcave_eq`,
  `ereal_iSup_reluDiff_le_unitBox`, `ereal_iSup_reluDiff_eq_unitBox_of_convex`,
  `sSup_reluDiff_le_unitBox`, `sSup_reluDiff_eq_unitBox_of_convex`,
  `dotProduct_mulVec_reluVec_decomp`.

## Source correspondence

Corresponds to `robustness.tex` (`arXiv:2112.09279v2`), Section 5
(`sec:RUB`, lines 338–370, Lemmas `convex-bound`, `concave-bound`, `conjugate-computation`) and
Appendix A (`sec:appendixA`, lines 778–824, Subsections A1–A3).

## Formalization Notes

Lemma 2 (`\label{concave-bound}`, `arXiv:2112.09279v2`, Section 5, lines 349–358; Appendix A2,
lines 796–804) states equality without requiring convexity of the image `z '' U`, whereas the
indicator function `γ(· | z '' U)` in Appendix A2 is convex only when `z '' U` is convex.
Unconditional weak duality (`≤`) holds for arbitrary `z` (`lemma2_concave_weak`), and strong
equality holds when `g : G → ℝ` is continuous and concave and `z '' U` is nonempty and convex
(`lemma2_concave_eq_of_convex`, `lemma2_concave_eq_affine`); see `README.md#formalization-notes`
Item 1.
-/

public section

namespace Papers.arxiv_2112_09279

open Matrix
open scoped InnerProductSpace

/-! ### Internal helpers -/

private theorem inner_eq_dotProduct {ι : Type*} [Fintype ι] (x y : EuclideanSpace ℝ ι) :
    ⟪x, y⟫_ℝ = dotProduct x.ofLp y.ofLp := by
  rw [PiLp.inner_apply, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [mul_comm]

private theorem continuous_sum_univ_conj {α ι : Type*} [TopologicalSpace α] [Fintype ι]
    {f : ι → α → ℝ} (hf : ∀ i, Continuous (f i)) :
    Continuous (fun a ↦ ∑ i : ι, f i a) := by
  classical
  suffices ∀ s : Finset ι, Continuous (fun a ↦ ∑ i ∈ s, f i a) from this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert i s hi ih =>
    have heq : (fun a ↦ ∑ j ∈ insert i s, f j a) = fun a ↦ f i a + ∑ j ∈ s, f j a := by
      ext a; exact Finset.sum_insert hi
    rw [heq]
    exact (hf i).add ih

private theorem ereal_eq_top_of_forall_coe_le {a : EReal}
    (h : ∀ M : ℝ, (M : EReal) ≤ a) : a = ⊤ := by
  induction a with
  | bot => exact absurd (h 0) (by simp)
  | coe r =>
    have hr := EReal.coe_le_coe_iff.mp (h (r + 1))
    linarith
  | top => rfl

private theorem ereal_eq_bot_of_forall_le_coe {a : EReal}
    (h : ∀ M : ℝ, a ≤ (M : EReal)) : a = ⊥ := by
  induction a with
  | bot => rfl
  | coe r =>
    have hr := EReal.coe_le_coe_iff.mp (h (r - 1))
    linarith
  | top => exact absurd (h 0) (by simp)

private theorem dotProduct_ite_single {ι : Type*} [Fintype ι] [DecidableEq ι] (v : ι → ℝ)
    (i₀ : ι) (t : ℝ) :
    dotProduct v (fun i ↦ if i = i₀ then t else 0) = v i₀ * t := by
  simp only [dotProduct, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private theorem reluVec_ite_single {ι : Type*} [DecidableEq ι] (i₀ : ι) (t : ℝ) :
    reluVec (fun i ↦ if i = i₀ then t else 0) = fun i ↦ if i = i₀ then max t 0 else 0 := by
  ext i
  rw [reluVec_apply]
  split_ifs <;> simp

private theorem ereal_biSup_image {α β : Type*} (S : Set α) (h : α → β) (F : β → EReal) :
    (⨆ y ∈ h '' S, F y) = ⨆ x ∈ S, F (h x) := by
  refine le_antisymm (iSup₂_le ?_) (iSup₂_le fun x hx ↦ ?_)
  · rintro y ⟨x, hx, rfl⟩
    exact le_iSup₂ (f := fun x (_ : x ∈ S) ↦ F (h x)) x hx
  · exact le_iSup₂ (f := fun y (_ : y ∈ h '' S) ↦ F y) (h x) ⟨x, hx, rfl⟩

private theorem ereal_biInf_image {α β : Type*} (S : Set α) (h : α → β) (F : β → EReal) :
    (⨅ y ∈ h '' S, F y) = ⨅ x ∈ S, F (h x) := by
  refine le_antisymm (le_iInf₂ fun x hx ↦ ?_) (le_iInf₂ ?_)
  · exact iInf₂_le (f := fun y (_ : y ∈ h '' S) ↦ F y) (h x) ⟨x, hx, rfl⟩
  · rintro y ⟨x, hx, rfl⟩
    exact iInf₂_le (f := fun x (_ : x ∈ S) ↦ F (h x)) x hx

private theorem ereal_coe_sSup_image {α : Type*} {S : Set α} (hS : S.Nonempty) (f : α → ℝ)
    (hbdd : BddAbove (f '' S)) :
    ((sSup (f '' S) : ℝ) : EReal) = ⨆ x ∈ S, (f x : EReal) := by
  refine le_antisymm ?_ (iSup₂_le fun x hx ↦
    EReal.coe_le_coe_iff.mpr (le_csSup hbdd ⟨x, hx, rfl⟩))
  obtain ⟨x₀, hx₀⟩ := hS
  have hy_bot : (⨆ x ∈ S, (f x : EReal)) ≠ ⊥ :=
    ne_bot_of_le_ne_bot (EReal.coe_ne_bot (f x₀))
      (le_iSup₂ (f := fun x (_ : x ∈ S) ↦ (f x : EReal)) x₀ hx₀)
  rcases eq_or_ne (⨆ x ∈ S, (f x : EReal)) ⊤ with htop | hne_top
  · rw [htop]; exact le_top
  · lift (⨆ x ∈ S, (f x : EReal)) to ℝ using ⟨hne_top, hy_bot⟩ with r hr
    rw [EReal.coe_le_coe_iff]
    refine csSup_le ⟨f x₀, x₀, hx₀, rfl⟩ ?_
    rintro _ ⟨x, hx, rfl⟩
    have hle := le_iSup₂ (f := fun x (_ : x ∈ S) ↦ (f x : EReal)) x hx
    rw [← hr, EReal.coe_le_coe_iff] at hle
    exact hle

private theorem ereal_coe_sInf_image {α : Type*} {S : Set α} (hS : S.Nonempty) (f : α → ℝ)
    (hbdd : BddBelow (f '' S)) :
    ((sInf (f '' S) : ℝ) : EReal) = ⨅ x ∈ S, (f x : EReal) := by
  refine le_antisymm (le_iInf₂ fun x hx ↦
    EReal.coe_le_coe_iff.mpr (csInf_le hbdd ⟨x, hx, rfl⟩)) ?_
  obtain ⟨x₀, hx₀⟩ := hS
  have hy_top : (⨅ x ∈ S, (f x : EReal)) ≠ ⊤ :=
    ne_top_of_le_ne_top (EReal.coe_ne_top (f x₀))
      (iInf₂_le (f := fun x (_ : x ∈ S) ↦ (f x : EReal)) x₀ hx₀)
  rcases eq_or_ne (⨅ x ∈ S, (f x : EReal)) ⊥ with hbot | hne_bot
  · rw [hbot]; exact bot_le
  · lift (⨅ x ∈ S, (f x : EReal)) to ℝ using ⟨hy_top, hne_bot⟩ with r hr
    rw [EReal.coe_le_coe_iff]
    refine le_csInf ⟨f x₀, x₀, hx₀, rfl⟩ ?_
    rintro _ ⟨x, hx, rfl⟩
    have hle := iInf₂_le (f := fun x (_ : x ∈ S) ↦ (f x : EReal)) x hx
    rw [← hr, EReal.coe_le_coe_iff] at hle
    exact hle

private theorem exists_abs_le_of_isBounded_image {α ι : Type*} [Finite ι] {U : Set α}
    {z : α → (ι → ℝ)} (hz_bdd : Bornology.IsBounded (z '' U)) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ δ ∈ U, ∀ i : ι, |z δ i| ≤ R := by
  cases nonempty_fintype ι
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hz_bdd
  refine ⟨max C 0, le_max_right C 0, fun δ hδ i ↦ ?_⟩
  have hnorm : ‖z δ‖ ≤ C := hC (z δ) ⟨δ, hδ, rfl⟩
  have hi : ‖z δ i‖ ≤ ‖z δ‖ := norm_le_pi_norm (z δ) i
  rw [Real.norm_eq_abs] at hi
  exact hi.trans (hnorm.trans (le_max_left C 0))

/-! ### Composite convex and concave conjugate duality -/

/-- Composite convex biconjugate supremum identity on a complete real inner product space:
for lower semicontinuous convex `f : G → EReal` avoiding `⊥` and arbitrary `g : G → EReal`,
`⨆ δ ∈ U, (f (z δ) + g (z δ))` equals the iterated supremum over `{u | f^*(u) ≠ ⊤}` and `δ ∈ U`
after replacing `f (z δ)` by `⟪z δ, u⟫_ℝ - f^*(u)`. -/
theorem lemma1_convex_comp {α G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    [CompleteSpace G] {f g : G → EReal}
    (hf_conv : Convex ℝ {p : G × ℝ | f p.1 ≤ (p.2 : EReal)})
    (hf_lsc : LowerSemicontinuous f) (hf_bot : ∀ x, f x ≠ ⊥) (U : Set α) (z : α → G) :
    (⨆ δ ∈ U, (f (z δ) + g (z δ))) =
      ⨆ u ∈ {u : G | TauCeti.fenchelConjugate (innerₗ G) f u ≠ ⊤},
        ⨆ δ ∈ U,
          (((⟪z δ, u⟫_ℝ : EReal) - TauCeti.fenchelConjugate (innerₗ G) f u) + g (z δ)) :=
  VariationalAnalysis.iSup_add_eq_iSup_sub_fenchelConjugate hf_conv hf_lsc hf_bot U z

/-- Unconditional weak concave conjugate duality along an arbitrary map `z : α → G`:
`⨆ δ ∈ U, g (z δ)` is bounded above by the infimum over `{v | g_*(v) ≠ ⊥}` of
`⨆ δ ∈ U, (⟪z δ, v⟫_ℝ - g_*(v))`. -/
theorem lemma2_concave_weak {α G : Type*} [SeminormedAddCommGroup G] [InnerProductSpace ℝ G]
    (g : G → EReal) (U : Set α) (z : α → G) :
    (⨆ δ ∈ U, g (z δ)) ≤
      ⨅ v ∈ {v : G | VariationalAnalysis.erealConcaveConjugate (innerₗ G) g v ≠ ⊥},
        ⨆ δ ∈ U,
          ((⟪z δ, v⟫_ℝ : EReal) - VariationalAnalysis.erealConcaveConjugate (innerₗ G) g v) :=
  VariationalAnalysis.iSup_le_iInf_sub_erealConcaveConjugate g U z

/-- Strong concave conjugate duality on a complete real inner product space when `g : G → ℝ` is
continuous and concave, `U` is nonempty, and the image `z '' U` is convex. -/
theorem lemma2_concave_eq_of_convex {α G : Type*} [NormedAddCommGroup G]
    [InnerProductSpace ℝ G] [CompleteSpace G] {g : G → ℝ}
    (hg_conc : ConcaveOn ℝ Set.univ g) (hg_cont : Continuous g)
    {U : Set α} {z : α → G} (hU_ne : U.Nonempty) (hz_conv : Convex ℝ (z '' U)) :
    (⨆ δ ∈ U, (g (z δ) : EReal)) =
      ⨅ v ∈ {v : G |
          VariationalAnalysis.erealConcaveConjugate (innerₗ G) (fun x ↦ (g x : EReal)) v ≠ ⊥},
        ⨆ δ ∈ U,
          ((⟪z δ, v⟫_ℝ : EReal) -
            VariationalAnalysis.erealConcaveConjugate (innerₗ G) (fun x ↦ (g x : EReal)) v) :=
  VariationalAnalysis.iSup_coe_eq_iInf_sub_erealConcaveConjugate_of_convex
    hg_conc hg_cont hU_ne hz_conv

/-- Strong concave conjugate duality for an affine parameterization `z : V →ᵃ[ℝ] G` over a
nonempty convex uncertainty set `U : Set V`. -/
theorem lemma2_concave_eq_affine {V G : Type*} [AddCommGroup V] [Module ℝ V]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G] {g : G → ℝ}
    (hg_conc : ConcaveOn ℝ Set.univ g) (hg_cont : Continuous g)
    {U : Set V} (hU_ne : U.Nonempty) (hU_conv : Convex ℝ U) (z : V →ᵃ[ℝ] G) :
    (⨆ δ ∈ U, (g (z δ) : EReal)) =
      ⨅ v ∈ {v : G |
          VariationalAnalysis.erealConcaveConjugate (innerₗ G) (fun x ↦ (g x : EReal)) v ≠ ⊥},
        ⨆ δ ∈ U,
          ((⟪z δ, v⟫_ℝ : EReal) -
            VariationalAnalysis.erealConcaveConjugate (innerₗ G) (fun x ↦ (g x : EReal)) v) :=
  VariationalAnalysis.iSup_coe_eq_iInf_sub_erealConcaveConjugate_of_affine
    hg_conc hg_cont hU_ne hU_conv z

/-! ### Weighted ReLU convex and concave conjugate computations on `EuclideanSpace ℝ ι` -/

/-- Real-valued weighted ReLU function `x ↦ p ⬝ᵥ [x]^+` on `EuclideanSpace ℝ ι`. -/
def reluLinearConvexReal {ι : Type*} [Fintype ι] (p : ι → ℝ)
    (x : EuclideanSpace ℝ ι) : ℝ :=
  dotProduct p (reluVec x.ofLp)

/-- Unapplied definition of `reluLinearConvexReal`. -/
theorem reluLinearConvexReal_def {ι : Type*} [Fintype ι] (p : ι → ℝ) :
    reluLinearConvexReal p = fun x : EuclideanSpace ℝ ι ↦ dotProduct p (reluVec x.ofLp) := by
  rfl

/-- Pointwise evaluation of `reluLinearConvexReal`. -/
@[simp, grind =]
theorem reluLinearConvexReal_apply {ι : Type*} [Fintype ι] (p : ι → ℝ)
    (x : EuclideanSpace ℝ ι) :
    reluLinearConvexReal p x = dotProduct p (reluVec x.ofLp) := by
  rfl

/-- Extended-real weighted ReLU function `x ↦ (p ⬝ᵥ [x]^+ : EReal)` on `EuclideanSpace ℝ ι`. -/
def reluLinearConvex {ι : Type*} [Fintype ι] (p : ι → ℝ)
    (x : EuclideanSpace ℝ ι) : EReal :=
  (reluLinearConvexReal p x : EReal)

/-- Unapplied definition of `reluLinearConvex`. -/
theorem reluLinearConvex_def {ι : Type*} [Fintype ι] (p : ι → ℝ) :
    reluLinearConvex p = fun x : EuclideanSpace ℝ ι ↦ (reluLinearConvexReal p x : EReal) := by
  rfl

/-- Pointwise evaluation of `reluLinearConvex`. -/
@[simp, grind =]
theorem reluLinearConvex_apply {ι : Type*} [Fintype ι] (p : ι → ℝ)
    (x : EuclideanSpace ℝ ι) :
    reluLinearConvex p x = (reluLinearConvexReal p x : EReal) := by
  rfl

/-- For nonnegative weights `p ≥ 0`, `reluLinearConvexReal p` is convex on `Set.univ`. -/
theorem convexOn_reluLinearConvexReal {ι : Type*} [Fintype ι] {p : ι → ℝ}
    (hp : ∀ i, 0 ≤ p i) :
    ConvexOn ℝ Set.univ (reluLinearConvexReal p) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ ?_⟩
  simp only [reluLinearConvexReal_apply, dotProduct, smul_eq_mul, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hmax : reluVec (a • x + b • y).ofLp i ≤ a * reluVec x.ofLp i + b * reluVec y.ofLp i := by
    simp only [reluVec_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    refine max_le ?_ (add_nonneg (mul_nonneg ha (le_max_right _ _))
      (mul_nonneg hb (le_max_right _ _)))
    exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
      (mul_le_mul_of_nonneg_left (le_max_left _ _) hb)
  have hmul := mul_le_mul_of_nonneg_left hmax (hp i)
  linarith

/-- For nonnegative weights `p ≥ 0`, the real epigraph of `reluLinearConvex p` is convex. -/
theorem convex_epigraph_reluLinearConvex {ι : Type*} [Fintype ι] {p : ι → ℝ}
    (hp : ∀ i, 0 ≤ p i) :
    Convex ℝ {q : EuclideanSpace ℝ ι × ℝ | reluLinearConvex p q.1 ≤ (q.2 : EReal)} := by
  intro q₁ hq₁ q₂ hq₂ a b ha hb hab
  change reluLinearConvex p q₁.1 ≤ (q₁.2 : EReal) at hq₁
  change reluLinearConvex p q₂.1 ≤ (q₂.2 : EReal) at hq₂
  change reluLinearConvex p (a • q₁ + b • q₂).1 ≤ ((a • q₁ + b • q₂).2 : EReal)
  rw [reluLinearConvex_apply, EReal.coe_le_coe_iff] at hq₁ hq₂ ⊢
  have hconv := (convexOn_reluLinearConvexReal hp).2 (x := q₁.1) trivial (y := q₂.1) trivial
    ha hb hab
  simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, smul_eq_mul] at hconv ⊢
  linarith [mul_le_mul_of_nonneg_left hq₁ ha, mul_le_mul_of_nonneg_left hq₂ hb]

/-- `reluLinearConvexReal p` is continuous on `EuclideanSpace ℝ ι`. -/
theorem continuous_reluLinearConvexReal {ι : Type*} [Fintype ι] (p : ι → ℝ) :
    Continuous (reluLinearConvexReal p) := by
  rw [reluLinearConvexReal_def]
  have hrelu : Continuous (fun x : EuclideanSpace ℝ ι ↦ reluVec x.ofLp) :=
    continuous_reluVec.comp (PiLp.continuous_ofLp 2 _)
  simp only [dotProduct]
  exact continuous_sum_univ_conj fun i ↦ continuous_const.mul ((continuous_apply i).comp hrelu)

/-- `reluLinearConvex p` is lower semicontinuous on `EuclideanSpace ℝ ι`. -/
theorem lowerSemicontinuous_reluLinearConvex {ι : Type*} [Fintype ι] (p : ι → ℝ) :
    LowerSemicontinuous (reluLinearConvex p) := by
  rw [reluLinearConvex_def]
  exact (continuous_coe_real_ereal.comp (continuous_reluLinearConvexReal p)).lowerSemicontinuous

/-- `reluLinearConvex p` never takes the value `⊥`. -/
theorem reluLinearConvex_ne_bot {ι : Type*} [Fintype ι] (p : ι → ℝ)
    (x : EuclideanSpace ℝ ι) :
    reluLinearConvex p x ≠ ⊥ := by
  rw [reluLinearConvex_apply]
  exact EReal.coe_ne_bot _

/-- Fenchel conjugate of `x ↦ p ⬝ᵥ [x]^+`: equals `0` on the box `0 ≤ z ≤ p` and `⊤` elsewhere
(holding unconditionally for all `p : ι → ℝ`, and in particular when `0 ≤ p`). -/
theorem lemma3a_relu_conj {ι : Type*} [Fintype ι] (p : ι → ℝ) (z : EuclideanSpace ℝ ι) :
    TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ ι)) (reluLinearConvex p) z =
      if (∀ i, 0 ≤ z.ofLp i ∧ z.ofLp i ≤ p i) then 0 else ⊤ := by
  classical
  rw [TauCeti.fenchelConjugate_apply]
  have hobj : ∀ x : EuclideanSpace ℝ ι,
      (innerₗ (EuclideanSpace ℝ ι) x z : EReal) - reluLinearConvex p x =
        ((dotProduct z.ofLp x.ofLp - dotProduct p (reluVec x.ofLp) : ℝ) : EReal) := fun x ↦ by
    rw [innerₗ_apply_apply, inner_eq_dotProduct, dotProduct_comm x.ofLp z.ofLp,
      reluLinearConvex_apply, reluLinearConvexReal_apply, ← EReal.coe_sub]
  simp_rw [hobj]
  split_ifs with hz
  · refine le_antisymm (iSup_le fun x ↦ ?_) ?_
    · rw [← EReal.coe_zero, EReal.coe_le_coe_iff, sub_nonpos]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      calc z.ofLp i * x.ofLp i
          ≤ z.ofLp i * reluVec x.ofLp i :=
            mul_le_mul_of_nonneg_left (le_reluVec x.ofLp i) (hz i).1
        _ ≤ p i * reluVec x.ofLp i :=
            mul_le_mul_of_nonneg_right (hz i).2 (reluVec_nonneg x.ofLp i)
    · refine le_trans ?_ (le_iSup
        (fun x : EuclideanSpace ℝ ι ↦
          ((dotProduct z.ofLp x.ofLp - dotProduct p (reluVec x.ofLp) : ℝ) : EReal)) 0)
      have h0 : reluVec (0 : ι → ℝ) = 0 := by
        ext i; simp [reluVec_apply]
      simp [h0]
  · refine ereal_eq_top_of_forall_coe_le fun M ↦ ?_
    push Not at hz
    rcases hz with ⟨i₀, hi₀⟩
    by_cases hneg : z.ofLp i₀ < 0
    · let t : ℝ := -max M 0 / (-z.ofLp i₀)
      have ht_nonpos : t ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (le_max_right M 0)) (by linarith)
      let x₀ : EuclideanSpace ℝ ι := WithLp.toLp 2 (fun i ↦ if i = i₀ then t else 0)
      refine le_trans ?_ (le_iSup
        (fun x : EuclideanSpace ℝ ι ↦
          ((dotProduct z.ofLp x.ofLp - dotProduct p (reluVec x.ofLp) : ℝ) : EReal)) x₀)
      rw [EReal.coe_le_coe_iff]
      change M ≤ dotProduct z.ofLp (fun i ↦ if i = i₀ then t else 0) -
        dotProduct p (reluVec (fun i ↦ if i = i₀ then t else 0))
      rw [dotProduct_ite_single, reluVec_ite_single, dotProduct_ite_single,
        max_eq_right ht_nonpos, mul_zero, sub_zero]
      have hprod : z.ofLp i₀ * t = max M 0 := by
        dsimp only [t]
        have hne : -z.ofLp i₀ ≠ 0 := by linarith
        calc z.ofLp i₀ * (-max M 0 / -z.ofLp i₀)
            = (-z.ofLp i₀) * (max M 0 / -z.ofLp i₀) := by ring
          _ = max M 0 := mul_div_cancel₀ (max M 0) hne
      linarith [le_max_left M 0]
    · have hp_lt : p i₀ < z.ofLp i₀ := hi₀ (not_lt.mp hneg)
      let t : ℝ := max M 0 / (z.ofLp i₀ - p i₀)
      have ht_nonneg : 0 ≤ t := div_nonneg (le_max_right M 0) (by linarith)
      let x₀ : EuclideanSpace ℝ ι := WithLp.toLp 2 (fun i ↦ if i = i₀ then t else 0)
      refine le_trans ?_ (le_iSup
        (fun x : EuclideanSpace ℝ ι ↦
          ((dotProduct z.ofLp x.ofLp - dotProduct p (reluVec x.ofLp) : ℝ) : EReal)) x₀)
      rw [EReal.coe_le_coe_iff]
      change M ≤ dotProduct z.ofLp (fun i ↦ if i = i₀ then t else 0) -
        dotProduct p (reluVec (fun i ↦ if i = i₀ then t else 0))
      rw [dotProduct_ite_single, reluVec_ite_single, dotProduct_ite_single,
        max_eq_left ht_nonneg]
      have hprod : z.ofLp i₀ * t - p i₀ * t = max M 0 := by
        dsimp only [t]
        have hne : z.ofLp i₀ - p i₀ ≠ 0 := by linarith
        calc z.ofLp i₀ * (max M 0 / (z.ofLp i₀ - p i₀)) -
              p i₀ * (max M 0 / (z.ofLp i₀ - p i₀))
            = (z.ofLp i₀ - p i₀) * (max M 0 / (z.ofLp i₀ - p i₀)) := by ring
          _ = max M 0 := mul_div_cancel₀ (max M 0) hne
      linarith [le_max_left M 0]

/-- Real-valued affine-minus-ReLU function `x ↦ x ⬝ᵥ u - q ⬝ᵥ [x]^+` on `EuclideanSpace ℝ ι`. -/
def reluAffineConcaveReal {ι : Type*} [Fintype ι] (u q : ι → ℝ)
    (x : EuclideanSpace ℝ ι) : ℝ :=
  dotProduct x.ofLp u - dotProduct q (reluVec x.ofLp)

/-- Unapplied definition of `reluAffineConcaveReal`. -/
theorem reluAffineConcaveReal_def {ι : Type*} [Fintype ι] (u q : ι → ℝ) :
    reluAffineConcaveReal u q =
      fun x : EuclideanSpace ℝ ι ↦ dotProduct x.ofLp u - dotProduct q (reluVec x.ofLp) := by
  rfl

/-- Pointwise evaluation of `reluAffineConcaveReal`. -/
@[simp, grind =]
theorem reluAffineConcaveReal_apply {ι : Type*} [Fintype ι] (u q : ι → ℝ)
    (x : EuclideanSpace ℝ ι) :
    reluAffineConcaveReal u q x = dotProduct x.ofLp u - dotProduct q (reluVec x.ofLp) := by
  rfl

/-- Extended-real affine-minus-ReLU function `x ↦ (x ⬝ᵥ u - q ⬝ᵥ [x]^+ : EReal)` on
`EuclideanSpace ℝ ι`. -/
def reluAffineConcave {ι : Type*} [Fintype ι] (u q : ι → ℝ)
    (x : EuclideanSpace ℝ ι) : EReal :=
  (reluAffineConcaveReal u q x : EReal)

/-- Unapplied definition of `reluAffineConcave`. -/
theorem reluAffineConcave_def {ι : Type*} [Fintype ι] (u q : ι → ℝ) :
    reluAffineConcave u q =
      fun x : EuclideanSpace ℝ ι ↦ (reluAffineConcaveReal u q x : EReal) := by
  rfl

/-- Pointwise evaluation of `reluAffineConcave`. -/
@[simp, grind =]
theorem reluAffineConcave_apply {ι : Type*} [Fintype ι] (u q : ι → ℝ)
    (x : EuclideanSpace ℝ ι) :
    reluAffineConcave u q x = (reluAffineConcaveReal u q x : EReal) := by
  rfl

/-- For nonnegative weights `q ≥ 0` and any linear vector `u`, `reluAffineConcaveReal u q` is
concave on `Set.univ`. -/
theorem concaveOn_reluAffineConcaveReal {ι : Type*} [Fintype ι] (u : ι → ℝ) {q : ι → ℝ}
    (hq : ∀ i, 0 ≤ q i) :
    ConcaveOn ℝ Set.univ (reluAffineConcaveReal u q) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hconv := (convexOn_reluLinearConvexReal hq).2 (x := x) trivial (y := y) trivial ha hb hab
  simp only [reluLinearConvexReal_apply, smul_eq_mul] at hconv
  have hlin : dotProduct (a • x + b • y).ofLp u =
      a * dotProduct x.ofLp u + b * dotProduct y.ofLp u := by
    simp only [PiLp.add_apply, PiLp.smul_apply, dotProduct, add_mul, smul_eq_mul, mul_assoc,
      Finset.sum_add_distrib, ← Finset.mul_sum]
  simp only [reluAffineConcaveReal_apply, smul_eq_mul]
  linarith

/-- `reluAffineConcaveReal u q` is continuous on `EuclideanSpace ℝ ι`. -/
theorem continuous_reluAffineConcaveReal {ι : Type*} [Fintype ι] (u q : ι → ℝ) :
    Continuous (reluAffineConcaveReal u q) := by
  have hlin : Continuous (fun x : EuclideanSpace ℝ ι ↦ dotProduct x.ofLp u) := by
    simp only [dotProduct]
    exact continuous_sum_univ_conj fun i ↦
      ((continuous_apply i).comp (PiLp.continuous_ofLp 2 _)).mul continuous_const
  have heq : reluAffineConcaveReal u q =
      fun x ↦ dotProduct x.ofLp u - reluLinearConvexReal q x := by
    ext x; rw [reluAffineConcaveReal_apply, reluLinearConvexReal_apply]
  rw [heq]
  exact hlin.sub (continuous_reluLinearConvexReal q)

/-- Concave conjugate of `x ↦ x ⬝ᵥ u - q ⬝ᵥ [x]^+`: equals `0` on the shifted box `u - q ≤ z ≤ u`
and `⊥` elsewhere (holding unconditionally for all `u q : ι → ℝ`, and in particular when
`0 ≤ u, q`). -/
theorem lemma3b_relu_concaveConj {ι : Type*} [Fintype ι] (u q : ι → ℝ)
    (z : EuclideanSpace ℝ ι) :
    VariationalAnalysis.erealConcaveConjugate (innerₗ (EuclideanSpace ℝ ι))
        (reluAffineConcave u q) z =
      if (∀ i, u i - q i ≤ z.ofLp i ∧ z.ofLp i ≤ u i) then 0 else ⊥ := by
  classical
  rw [VariationalAnalysis.erealConcaveConjugate_apply]
  have hobj : ∀ x : EuclideanSpace ℝ ι,
      (innerₗ (EuclideanSpace ℝ ι) x z : EReal) - reluAffineConcave u q x =
        ((dotProduct (z.ofLp - u) x.ofLp + dotProduct q (reluVec x.ofLp) : ℝ) : EReal) := fun x ↦ by
    rw [innerₗ_apply_apply, inner_eq_dotProduct, reluAffineConcave_apply,
      reluAffineConcaveReal_apply, ← EReal.coe_sub]
    congr 1
    rw [dotProduct_comm x.ofLp z.ofLp, dotProduct_comm x.ofLp u, sub_dotProduct]
    ring
  simp_rw [hobj]
  split_ifs with hz
  · refine le_antisymm ?_ (le_iInf fun x ↦ ?_)
    · refine le_trans (iInf_le
        (fun x : EuclideanSpace ℝ ι ↦
          ((dotProduct (z.ofLp - u) x.ofLp + dotProduct q (reluVec x.ofLp) : ℝ) : EReal)) 0) ?_
      have h0 : reluVec (0 : ι → ℝ) = 0 := by
        ext i; simp [reluVec_apply]
      simp [h0]
    · rw [← EReal.coe_zero, EReal.coe_le_coe_iff]
      simp only [dotProduct, Pi.sub_apply, ← Finset.sum_add_distrib]
      refine Finset.sum_nonneg fun i _ ↦ ?_
      have h1 : 0 ≤ u i - z.ofLp i := sub_nonneg.mpr (hz i).2
      have h2 : u i - z.ofLp i ≤ q i := by linarith [(hz i).1]
      have h3 : 0 ≤ reluVec x.ofLp i - x.ofLp i := sub_nonneg.mpr (le_reluVec x.ofLp i)
      have h4 : (u i - z.ofLp i) * reluVec x.ofLp i ≤ q i * reluVec x.ofLp i :=
        mul_le_mul_of_nonneg_right h2 (reluVec_nonneg x.ofLp i)
      have h5 : 0 ≤ (u i - z.ofLp i) * (reluVec x.ofLp i - x.ofLp i) := mul_nonneg h1 h3
      linarith
  · refine ereal_eq_bot_of_forall_le_coe fun M ↦ ?_
    push Not at hz
    rcases hz with ⟨i₀, hi₀⟩
    by_cases hgt : u i₀ < z.ofLp i₀
    · let t : ℝ := -max (-M) 0 / (z.ofLp i₀ - u i₀)
      have ht_nonpos : t ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (le_max_right (-M) 0)) (by linarith)
      let x₀ : EuclideanSpace ℝ ι := WithLp.toLp 2 (fun i ↦ if i = i₀ then t else 0)
      refine le_trans (iInf_le
        (fun x : EuclideanSpace ℝ ι ↦
          ((dotProduct (z.ofLp - u) x.ofLp + dotProduct q (reluVec x.ofLp) : ℝ) : EReal)) x₀) ?_
      rw [EReal.coe_le_coe_iff]
      change dotProduct (z.ofLp - u) (fun i ↦ if i = i₀ then t else 0) +
        dotProduct q (reluVec (fun i ↦ if i = i₀ then t else 0)) ≤ M
      rw [dotProduct_ite_single, reluVec_ite_single, dotProduct_ite_single,
        max_eq_right ht_nonpos, mul_zero, add_zero, Pi.sub_apply]
      have hprod : (z.ofLp i₀ - u i₀) * t = -max (-M) 0 := by
        dsimp only [t]
        have hne : z.ofLp i₀ - u i₀ ≠ 0 := by linarith
        calc (z.ofLp i₀ - u i₀) * (-max (-M) 0 / (z.ofLp i₀ - u i₀))
            = -((z.ofLp i₀ - u i₀) * (max (-M) 0 / (z.ofLp i₀ - u i₀))) := by ring
          _ = -max (-M) 0 := by rw [mul_div_cancel₀ (max (-M) 0) hne]
      linarith [le_max_left (-M) 0]
    · have hlt : z.ofLp i₀ < u i₀ - q i₀ := by
        by_contra hge
        exact hgt (hi₀ (not_lt.mp hge))
      let t : ℝ := max (-M) 0 / (u i₀ - q i₀ - z.ofLp i₀)
      have ht_nonneg : 0 ≤ t := div_nonneg (le_max_right (-M) 0) (by linarith)
      let x₀ : EuclideanSpace ℝ ι := WithLp.toLp 2 (fun i ↦ if i = i₀ then t else 0)
      refine le_trans (iInf_le
        (fun x : EuclideanSpace ℝ ι ↦
          ((dotProduct (z.ofLp - u) x.ofLp + dotProduct q (reluVec x.ofLp) : ℝ) : EReal)) x₀) ?_
      rw [EReal.coe_le_coe_iff]
      change dotProduct (z.ofLp - u) (fun i ↦ if i = i₀ then t else 0) +
        dotProduct q (reluVec (fun i ↦ if i = i₀ then t else 0)) ≤ M
      rw [dotProduct_ite_single, reluVec_ite_single, dotProduct_ite_single,
        max_eq_left ht_nonneg, Pi.sub_apply]
      have hprod : (z.ofLp i₀ - u i₀) * t + q i₀ * t = -max (-M) 0 := by
        dsimp only [t]
        have hne : u i₀ - q i₀ - z.ofLp i₀ ≠ 0 := by linarith
        calc (z.ofLp i₀ - u i₀) * (max (-M) 0 / (u i₀ - q i₀ - z.ofLp i₀)) +
              q i₀ * (max (-M) 0 / (u i₀ - q i₀ - z.ofLp i₀))
            = -((u i₀ - q i₀ - z.ofLp i₀) *
                (max (-M) 0 / (u i₀ - q i₀ - z.ofLp i₀))) := by ring
          _ = -max (-M) 0 := by rw [mul_div_cancel₀ (max (-M) 0) hne]
      linarith [le_max_left (-M) 0]

/-! ### Unit-box effective-domain parameterizations and single-layer ReLU saddle step -/

/-- Effective domain `{z | f^*(z) ≠ ⊤}` of `reluLinearConvex p` (`p ≥ 0`) parameterized by
`s ∈ unitBox ι` via `s ↦ p ⊙ s`. -/
theorem dom_fenchelConjugate_reluLinearConvex_eq {ι : Type*} [Fintype ι] {p : ι → ℝ}
    (hp : ∀ i, 0 ≤ p i) :
    {z : EuclideanSpace ℝ ι |
        TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ ι)) (reluLinearConvex p) z ≠ ⊤} =
      (fun s ↦ WithLp.toLp 2 (hadamard p s)) '' unitBox ι := by
  ext z
  have hiff : TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ ι)) (reluLinearConvex p) z ≠ ⊤ ↔
      ∀ i, 0 ≤ z.ofLp i ∧ z.ofLp i ≤ p i := by
    rw [lemma3a_relu_conj p z]
    split_ifs with hz
    · exact ⟨fun _ ↦ hz, fun _ ↦ EReal.zero_ne_top⟩
    · exact ⟨fun h ↦ (h rfl).elim, fun h ↦ (hz h).elim⟩
  change TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ ι)) (reluLinearConvex p) z ≠ ⊤ ↔
    z ∈ (fun s ↦ WithLp.toLp 2 (hadamard p s)) '' unitBox ι
  rw [hiff, Set.mem_image]
  constructor
  · intro hz
    refine ⟨fun i ↦ if p i = 0 then 0 else z.ofLp i / p i, ?_, ?_⟩
    · rw [mem_unitBox_iff]
      intro i
      by_cases hpi : p i = 0
      · simp [hpi]
      · have hp_pos : 0 < p i := lt_of_le_of_ne (hp i) (Ne.symm hpi)
        simp only [hpi, ↓reduceIte]
        exact ⟨div_nonneg (hz i).1 (hp i), (div_le_one hp_pos).mpr (hz i).2⟩
    · have heq : hadamard p (fun i ↦ if p i = 0 then 0 else z.ofLp i / p i) = z.ofLp := by
        ext i
        rw [hadamard_apply]
        by_cases hpi : p i = 0
        · simp only [hpi, ↓reduceIte, mul_zero]
          linarith [(hz i).1, (hz i).2]
        · simp only [hpi, ↓reduceIte, mul_div_cancel₀ _ hpi]
      rw [heq, WithLp.toLp_ofLp]
  · rintro ⟨s, hs, rfl⟩
    rw [mem_unitBox_iff] at hs
    intro i
    change 0 ≤ hadamard p s i ∧ hadamard p s i ≤ p i
    rw [hadamard_apply]
    exact ⟨mul_nonneg (hp i) (hs i).1, mul_le_of_le_one_right (hp i) (hs i).2⟩

/-- Effective domain `{v | g_*(v) ≠ ⊥}` of `reluAffineConcave u q` (`q ≥ 0`) parameterized by
`t ∈ unitBox ι` via `t ↦ u - q ⊙ t`. -/
theorem dom_concaveConjugate_reluAffineConcave_eq {ι : Type*} [Fintype ι] (u : ι → ℝ)
    {q : ι → ℝ} (hq : ∀ i, 0 ≤ q i) :
    {v : EuclideanSpace ℝ ι |
        VariationalAnalysis.erealConcaveConjugate (innerₗ (EuclideanSpace ℝ ι))
          (reluAffineConcave u q) v ≠ ⊥} =
      (fun t ↦ WithLp.toLp 2 (u - hadamard q t)) '' unitBox ι := by
  ext v
  have hiff : VariationalAnalysis.erealConcaveConjugate (innerₗ (EuclideanSpace ℝ ι))
      (reluAffineConcave u q) v ≠ ⊥ ↔ ∀ i, u i - q i ≤ v.ofLp i ∧ v.ofLp i ≤ u i := by
    rw [lemma3b_relu_concaveConj u q v]
    split_ifs with hv
    · exact ⟨fun _ ↦ hv, fun _ ↦ EReal.zero_ne_bot⟩
    · exact ⟨fun h ↦ (h rfl).elim, fun h ↦ (hv h).elim⟩
  change VariationalAnalysis.erealConcaveConjugate (innerₗ (EuclideanSpace ℝ ι))
    (reluAffineConcave u q) v ≠ ⊥ ↔
      v ∈ (fun t ↦ WithLp.toLp 2 (u - hadamard q t)) '' unitBox ι
  rw [hiff, Set.mem_image]
  constructor
  · intro hv
    refine ⟨fun i ↦ if q i = 0 then 0 else (u i - v.ofLp i) / q i, ?_, ?_⟩
    · rw [mem_unitBox_iff]
      intro i
      by_cases hqi : q i = 0
      · simp [hqi]
      · have hq_pos : 0 < q i := lt_of_le_of_ne (hq i) (Ne.symm hqi)
        simp only [hqi, ↓reduceIte]
        refine ⟨div_nonneg (sub_nonneg.mpr (hv i).2) (hq i),
          (div_le_one hq_pos).mpr (by linarith [(hv i).1])⟩
    · have heq : u - hadamard q (fun i ↦ if q i = 0 then 0 else (u i - v.ofLp i) / q i) =
          v.ofLp := by
        ext i
        rw [Pi.sub_apply, hadamard_apply]
        by_cases hqi : q i = 0
        · simp only [hqi, ↓reduceIte, mul_zero, sub_zero]
          linarith [(hv i).1, (hv i).2]
        · simp only [hqi, ↓reduceIte, mul_div_cancel₀ _ hqi, sub_sub_cancel]
      rw [heq, WithLp.toLp_ofLp]
  · rintro ⟨t, ht, rfl⟩
    rw [mem_unitBox_iff] at ht
    intro i
    change u i - q i ≤ (u - hadamard q t) i ∧ (u - hadamard q t) i ≤ u i
    rw [Pi.sub_apply, hadamard_apply]
    have hqt_nonneg : 0 ≤ q i * t i := mul_nonneg (hq i) (ht i).1
    have hqt_le : q i * t i ≤ q i := mul_le_of_le_one_right (hq i) (ht i).2
    exact ⟨by linarith, by linarith⟩

private theorem ereal_convexStep_reluDiff {α ι : Type*} [Fintype ι] {wPos : ι → ℝ}
    (hwPos : ∀ i, 0 ≤ wPos i) (wNeg : ι → ℝ) (U : Set α) (z : α → (ι → ℝ)) :
    (⨆ δ ∈ U,
        ((dotProduct wPos (reluVec (z δ)) - dotProduct wNeg (reluVec (z δ)) : ℝ) : EReal)) =
      ⨆ s ∈ unitBox ι, ⨆ δ ∈ U,
        reluAffineConcave (hadamard wPos s) wNeg (WithLp.toLp 2 (z δ)) := by
  have h1 : (⨆ δ ∈ U,
      ((dotProduct wPos (reluVec (z δ)) - dotProduct wNeg (reluVec (z δ)) : ℝ) : EReal)) =
      ⨆ δ ∈ U,
        (reluLinearConvex wPos (WithLp.toLp 2 (z δ)) +
          ((-dotProduct wNeg (reluVec (WithLp.toLp 2 (z δ)).ofLp) : ℝ) : EReal)) := by
    refine iSup_congr fun δ ↦ iSup_congr fun _ ↦ ?_
    rw [reluLinearConvex_apply, reluLinearConvexReal_apply, ← EReal.coe_add, sub_eq_add_neg]
  have h2 := lemma1_convex_comp
    (g := fun x : EuclideanSpace ℝ ι ↦ ((-dotProduct wNeg (reluVec x.ofLp) : ℝ) : EReal))
    (convex_epigraph_reluLinearConvex hwPos)
    (lowerSemicontinuous_reluLinearConvex wPos)
    (reluLinearConvex_ne_bot wPos) U (fun δ ↦ WithLp.toLp 2 (z δ))
  refine h1.trans (h2.trans ?_)
  rw [dom_fenchelConjugate_reluLinearConvex_eq hwPos]
  refine (ereal_biSup_image (unitBox ι) (fun s ↦ WithLp.toLp 2 (hadamard wPos s)) _).trans ?_
  refine iSup_congr fun s ↦ iSup_congr fun hs ↦ iSup_congr fun δ ↦ iSup_congr fun _ ↦ ?_
  have hs_box : ∀ i, 0 ≤ (WithLp.toLp 2 (hadamard wPos s)).ofLp i ∧
      (WithLp.toLp 2 (hadamard wPos s)).ofLp i ≤ wPos i := by
    rw [mem_unitBox_iff] at hs
    intro i
    change 0 ≤ hadamard wPos s i ∧ hadamard wPos s i ≤ wPos i
    rw [hadamard_apply]
    exact ⟨mul_nonneg (hwPos i) (hs i).1, mul_le_of_le_one_right (hwPos i) (hs i).2⟩
  have hconj : TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ ι)) (reluLinearConvex wPos)
      (WithLp.toLp 2 (hadamard wPos s)) = 0 := by
    rw [lemma3a_relu_conj wPos]
    split_ifs with h
    · rfl
    · exact (h hs_box).elim
  dsimp only
  rw [hconj, sub_zero, inner_eq_dotProduct, reluAffineConcave_apply,
    reluAffineConcaveReal_apply, ← EReal.coe_add, sub_eq_add_neg]

private theorem ereal_concaveDual_reluAffineConcave {α ι : Type*} [Fintype ι] (u : ι → ℝ)
    {wNeg : ι → ℝ} (hwNeg : ∀ i, 0 ≤ wNeg i) (U : Set α) (z : α → (ι → ℝ)) :
    (⨅ v ∈ {v : EuclideanSpace ℝ ι |
        VariationalAnalysis.erealConcaveConjugate (innerₗ (EuclideanSpace ℝ ι))
          (reluAffineConcave u wNeg) v ≠ ⊥},
      ⨆ δ ∈ U,
        ((⟪WithLp.toLp 2 (z δ), v⟫_ℝ : EReal) -
          VariationalAnalysis.erealConcaveConjugate (innerₗ (EuclideanSpace ℝ ι))
            (reluAffineConcave u wNeg) v)) =
      ⨅ t ∈ unitBox ι, ⨆ δ ∈ U,
        ((dotProduct (u - hadamard wNeg t) (z δ) : ℝ) : EReal) := by
  let G : EuclideanSpace ℝ ι → EReal := fun v ↦
    ⨆ δ ∈ U,
      ((⟪WithLp.toLp 2 (z δ), v⟫_ℝ : EReal) -
        VariationalAnalysis.erealConcaveConjugate (innerₗ (EuclideanSpace ℝ ι))
          (reluAffineConcave u wNeg) v)
  have h1 : (⨅ v ∈ {v : EuclideanSpace ℝ ι |
        VariationalAnalysis.erealConcaveConjugate (innerₗ (EuclideanSpace ℝ ι))
          (reluAffineConcave u wNeg) v ≠ ⊥}, G v) =
      ⨅ t ∈ unitBox ι, G (WithLp.toLp 2 (u - hadamard wNeg t)) := by
    rw [dom_concaveConjugate_reluAffineConcave_eq u hwNeg]
    exact ereal_biInf_image (unitBox ι) (fun t ↦ WithLp.toLp 2 (u - hadamard wNeg t)) G
  change (⨅ v ∈ {v : EuclideanSpace ℝ ι |
      VariationalAnalysis.erealConcaveConjugate (innerₗ (EuclideanSpace ℝ ι))
        (reluAffineConcave u wNeg) v ≠ ⊥}, G v) = _
  rw [h1]
  refine iInf_congr fun t ↦ iInf_congr fun ht ↦ iSup_congr fun δ ↦ iSup_congr fun _ ↦ ?_
  have ht_box : ∀ i, u i - wNeg i ≤ (u - hadamard wNeg t) i ∧ (u - hadamard wNeg t) i ≤ u i := by
    rw [mem_unitBox_iff] at ht
    intro i
    rw [Pi.sub_apply, hadamard_apply]
    exact ⟨by linarith [mul_le_of_le_one_right (hwNeg i) (ht i).2],
      by linarith [mul_nonneg (hwNeg i) (ht i).1]⟩
  have hcc : VariationalAnalysis.erealConcaveConjugate (innerₗ (EuclideanSpace ℝ ι))
      (reluAffineConcave u wNeg) (WithLp.toLp 2 (u - hadamard wNeg t)) = 0 := by
    rw [lemma3b_relu_concaveConj u wNeg]
    split_ifs with h
    · rfl
    · exact (h ht_box).elim
  dsimp only [G]
  rw [hcc, sub_zero, inner_eq_dotProduct, dotProduct_comm]

/-- Unconditional single-layer ReLU convex–concave saddle upper bound in `EReal`:
for `wPos, wNeg ≥ 0` and arbitrary `z : α → (ι → ℝ)` over `U : Set α`, replacing
`wPos ⬝ᵥ [z(δ)]^+ - wNeg ⬝ᵥ [z(δ)]^+` by the unit-box saddle over `s, t ∈ unitBox ι` yields an
upper bound. -/
theorem ereal_iSup_reluDiff_le_unitBox {α ι : Type*} [Fintype ι] {wPos wNeg : ι → ℝ}
    (hwPos : ∀ i, 0 ≤ wPos i) (hwNeg : ∀ i, 0 ≤ wNeg i) (U : Set α) (z : α → (ι → ℝ)) :
    (⨆ δ ∈ U,
        ((dotProduct wPos (reluVec (z δ)) - dotProduct wNeg (reluVec (z δ)) : ℝ) : EReal)) ≤
      ⨆ s ∈ unitBox ι, ⨅ t ∈ unitBox ι, ⨆ δ ∈ U,
        ((dotProduct (hadamard wPos s - hadamard wNeg t) (z δ) : ℝ) : EReal) := by
  rw [ereal_convexStep_reluDiff hwPos wNeg U z]
  refine iSup₂_mono fun s _ ↦ ?_
  rw [← ereal_concaveDual_reluAffineConcave (hadamard wPos s) hwNeg U z]
  exact lemma2_concave_weak (reluAffineConcave (hadamard wPos s) wNeg) U
    (fun δ ↦ WithLp.toLp 2 (z δ))

/-- Exact single-layer ReLU convex–concave saddle identity in `EReal` when `U` is nonempty and
the image `z '' U` is convex. -/
theorem ereal_iSup_reluDiff_eq_unitBox_of_convex {α ι : Type*} [Fintype ι]
    {wPos wNeg : ι → ℝ} (hwPos : ∀ i, 0 ≤ wPos i) (hwNeg : ∀ i, 0 ≤ wNeg i)
    {U : Set α} {z : α → (ι → ℝ)} (hU_ne : U.Nonempty) (hz_conv : Convex ℝ (z '' U)) :
    (⨆ δ ∈ U,
        ((dotProduct wPos (reluVec (z δ)) - dotProduct wNeg (reluVec (z δ)) : ℝ) : EReal)) =
      ⨆ s ∈ unitBox ι, ⨅ t ∈ unitBox ι, ⨆ δ ∈ U,
        ((dotProduct (hadamard wPos s - hadamard wNeg t) (z δ) : ℝ) : EReal) := by
  rw [ereal_convexStep_reluDiff hwPos wNeg U z]
  have hzLp_conv : Convex ℝ ((fun δ ↦ WithLp.toLp 2 (z δ)) '' U) := by
    rintro _ ⟨δ₁, hδ₁, rfl⟩ _ ⟨δ₂, hδ₂, rfl⟩ a b ha hb hab
    obtain ⟨δ₃, hδ₃, hδ₃_eq⟩ := hz_conv ⟨δ₁, hδ₁, rfl⟩ ⟨δ₂, hδ₂, rfl⟩ ha hb hab
    refine ⟨δ₃, hδ₃, ?_⟩
    refine PiLp.ext fun i ↦ ?_
    simp only [PiLp.add_apply, PiLp.smul_apply]
    simpa only [Pi.add_apply, Pi.smul_apply] using congrFun hδ₃_eq i
  refine iSup_congr fun s ↦ iSup_congr fun _ ↦ ?_
  rw [← ereal_concaveDual_reluAffineConcave (hadamard wPos s) hwNeg U z]
  exact lemma2_concave_eq_of_convex
    (concaveOn_reluAffineConcaveReal (hadamard wPos s) hwNeg)
    (continuous_reluAffineConcaveReal (hadamard wPos s) wNeg)
    hU_ne hzLp_conv

private theorem ereal_coe_sSup_reluDiff_sides {α ι : Type*} [Fintype ι] (wPos wNeg : ι → ℝ)
    {U : Set α} {z : α → (ι → ℝ)} (hU_ne : U.Nonempty)
    (hz_bdd : Bornology.IsBounded (z '' U)) :
    ((sSup ((fun δ ↦ dotProduct wPos (reluVec (z δ)) -
        dotProduct wNeg (reluVec (z δ))) '' U) : ℝ) : EReal) =
      (⨆ δ ∈ U,
        ((dotProduct wPos (reluVec (z δ)) - dotProduct wNeg (reluVec (z δ)) : ℝ) : EReal)) ∧
    ((sSup ((fun s ↦ sInf ((fun t ↦
        sSup ((fun δ ↦ dotProduct (hadamard wPos s - hadamard wNeg t) (z δ)) '' U)) ''
          unitBox ι)) '' unitBox ι) : ℝ) : EReal) =
      (⨆ s ∈ unitBox ι, ⨅ t ∈ unitBox ι, ⨆ δ ∈ U,
        ((dotProduct (hadamard wPos s - hadamard wNeg t) (z δ) : ℝ) : EReal)) := by
  obtain ⟨R, hR_nonneg, hR⟩ := exists_abs_le_of_isBounded_image hz_bdd
  let B : ℝ := ∑ i : ι, (|wPos i| + |wNeg i|) * R
  have hB_lhs : BddAbove
      ((fun δ ↦ dotProduct wPos (reluVec (z δ)) - dotProduct wNeg (reluVec (z δ))) '' U) := by
    refine ⟨B, ?_⟩
    rintro _ ⟨δ, hδ, rfl⟩
    simp only [B, dotProduct, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hrelu_le : reluVec (z δ) i ≤ R := by
      rw [reluVec_apply]
      exact max_le ((le_abs_self _).trans (hR δ hδ i)) hR_nonneg
    have hrelu_nn : 0 ≤ reluVec (z δ) i := reluVec_nonneg (z δ) i
    have h1 : wPos i * reluVec (z δ) i ≤ |wPos i| * R :=
      (le_abs_self _).trans <| by
        rw [abs_mul, abs_of_nonneg hrelu_nn]
        exact mul_le_mul_of_nonneg_left hrelu_le (abs_nonneg _)
    have h2 : -(wNeg i * reluVec (z δ) i) ≤ |wNeg i| * R :=
      (neg_le_abs _).trans <| by
        rw [abs_mul, abs_of_nonneg hrelu_nn]
        exact mul_le_mul_of_nonneg_left hrelu_le (abs_nonneg _)
    linarith
  have hψ_abs : ∀ s ∈ unitBox ι, ∀ t ∈ unitBox ι, ∀ δ ∈ U,
      |dotProduct (hadamard wPos s - hadamard wNeg t) (z δ)| ≤ B := by
    intro s hs t ht δ hδ
    rw [mem_unitBox_iff] at hs ht
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [abs_mul, Pi.sub_apply, hadamard_apply, hadamard_apply]
    have hcoef : |wPos i * s i - wNeg i * t i| ≤ |wPos i| + |wNeg i| := by
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg (hs i).1, abs_of_nonneg (ht i).1]
      exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) (hs i).2)
        (mul_le_of_le_one_right (abs_nonneg _) (ht i).2)
    exact mul_le_mul hcoef (hR δ hδ i) (abs_nonneg _) (add_nonneg (abs_nonneg _) (abs_nonneg _))
  have hF_bdd : ∀ s ∈ unitBox ι, ∀ t ∈ unitBox ι,
      BddAbove ((fun δ ↦ dotProduct (hadamard wPos s - hadamard wNeg t) (z δ)) '' U) := by
    intro s hs t ht
    refine ⟨B, ?_⟩
    rintro _ ⟨δ, hδ, rfl⟩
    exact (le_abs_self _).trans (hψ_abs s hs t ht δ hδ)
  have ⟨δ₀, hδ₀⟩ := hU_ne
  have hF_bounds : ∀ s ∈ unitBox ι, ∀ t ∈ unitBox ι,
      -B ≤ sSup ((fun δ ↦ dotProduct (hadamard wPos s - hadamard wNeg t) (z δ)) '' U) ∧
        sSup ((fun δ ↦ dotProduct (hadamard wPos s - hadamard wNeg t) (z δ)) '' U) ≤ B := by
    intro s hs t ht
    refine ⟨?_, csSup_le ⟨dotProduct (hadamard wPos s - hadamard wNeg t) (z δ₀), δ₀, hδ₀, rfl⟩ ?_⟩
    · have h0 := neg_le_of_abs_le (hψ_abs s hs t ht δ₀ hδ₀)
      exact h0.trans (le_csSup (hF_bdd s hs t ht) ⟨δ₀, hδ₀, rfl⟩)
    · rintro _ ⟨δ, hδ, rfl⟩
      exact (le_abs_self _).trans (hψ_abs s hs t ht δ hδ)
  have hG_bddBelow : ∀ s ∈ unitBox ι,
      BddBelow ((fun t ↦
        sSup ((fun δ ↦ dotProduct (hadamard wPos s - hadamard wNeg t) (z δ)) '' U)) ''
          unitBox ι) := by
    intro s hs
    refine ⟨-B, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    exact (hF_bounds s hs t ht).1
  have hG_bddAbove : BddAbove ((fun s ↦ sInf ((fun t ↦
      sSup ((fun δ ↦ dotProduct (hadamard wPos s - hadamard wNeg t) (z δ)) '' U)) ''
        unitBox ι)) '' unitBox ι) := by
    refine ⟨B, ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    exact (csInf_le (hG_bddBelow s hs) ⟨0, zero_mem_unitBox ι, rfl⟩).trans
      (hF_bounds s hs 0 (zero_mem_unitBox ι)).2
  refine ⟨ereal_coe_sSup_image hU_ne _ hB_lhs, ?_⟩
  rw [ereal_coe_sSup_image (nonempty_unitBox ι) _ hG_bddAbove]
  refine iSup_congr fun s ↦ iSup_congr fun hs ↦ ?_
  rw [ereal_coe_sInf_image (nonempty_unitBox ι) _ (hG_bddBelow s hs)]
  refine iInf_congr fun t ↦ iInf_congr fun ht ↦ ?_
  exact ereal_coe_sSup_image hU_ne _ (hF_bdd s hs t ht)

/-- Single-layer ReLU convex–concave saddle upper bound in `ℝ` over a nonempty uncertainty set
`U` with bounded image `z '' U`. -/
theorem sSup_reluDiff_le_unitBox {α ι : Type*} [Fintype ι] {wPos wNeg : ι → ℝ}
    (hwPos : ∀ i, 0 ≤ wPos i) (hwNeg : ∀ i, 0 ≤ wNeg i)
    {U : Set α} {z : α → (ι → ℝ)} (hU_ne : U.Nonempty)
    (hz_bdd : Bornology.IsBounded (z '' U)) :
    sSup ((fun δ ↦ dotProduct wPos (reluVec (z δ)) - dotProduct wNeg (reluVec (z δ))) '' U) ≤
      sSup ((fun s ↦ sInf ((fun t ↦
        sSup ((fun δ ↦ dotProduct (hadamard wPos s - hadamard wNeg t) (z δ)) '' U)) ''
          unitBox ι)) '' unitBox ι) := by
  obtain ⟨hlhs, hrhs⟩ := ereal_coe_sSup_reluDiff_sides wPos wNeg hU_ne hz_bdd
  rw [← EReal.coe_le_coe_iff, hlhs, hrhs]
  exact ereal_iSup_reluDiff_le_unitBox hwPos hwNeg U z

/-- Exact single-layer ReLU convex–concave saddle identity in `ℝ` over a nonempty uncertainty set
`U` whose image `z '' U` is convex and bounded. -/
theorem sSup_reluDiff_eq_unitBox_of_convex {α ι : Type*} [Fintype ι] {wPos wNeg : ι → ℝ}
    (hwPos : ∀ i, 0 ≤ wPos i) (hwNeg : ∀ i, 0 ≤ wNeg i)
    {U : Set α} {z : α → (ι → ℝ)} (hU_ne : U.Nonempty) (hz_conv : Convex ℝ (z '' U))
    (hz_bdd : Bornology.IsBounded (z '' U)) :
    sSup ((fun δ ↦ dotProduct wPos (reluVec (z δ)) - dotProduct wNeg (reluVec (z δ))) '' U) =
      sSup ((fun s ↦ sInf ((fun t ↦
        sSup ((fun δ ↦ dotProduct (hadamard wPos s - hadamard wNeg t) (z δ)) '' U)) ''
          unitBox ι)) '' unitBox ι) := by
  obtain ⟨hlhs, hrhs⟩ := ereal_coe_sSup_reluDiff_sides wPos wNeg hU_ne hz_bdd
  rw [← EReal.coe_eq_coe_iff, hlhs, hrhs]
  exact ereal_iSup_reluDiff_eq_unitBox_of_convex hwPos hwNeg hU_ne hz_conv

/-- Matrix-transpose ReLU splitting identity:
`c ⬝ᵥ (W *ᵥ [z]^+) = [Wᵀ *ᵥ c]^+ ⬝ᵥ [z]^+ - [-(Wᵀ *ᵥ c)]^+ ⬝ᵥ [z]^+`. -/
theorem dotProduct_mulVec_reluVec_decomp {κ ι : Type*} [Fintype κ] [Fintype ι]
    (c : κ → ℝ) (W : Matrix κ ι ℝ) (z : ι → ℝ) :
    dotProduct c (W *ᵥ reluVec z) =
      dotProduct (reluVec (W.transpose *ᵥ c)) (reluVec z) -
        dotProduct (reluVec (-(W.transpose *ᵥ c))) (reluVec z) := by
  have htr : dotProduct c (W *ᵥ reluVec z) = dotProduct (W.transpose *ᵥ c) (reluVec z) := by
    simp only [dotProduct, mulVec, transpose_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  rw [htr, ← sub_dotProduct, reluVec_sub_reluVec_neg]

end Papers.arxiv_2112_09279
