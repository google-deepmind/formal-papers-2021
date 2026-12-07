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

/-!
# Convolutional MaxPool–ReLU Convex and Concave Conjugates

Formalizes the two-dimensional MaxPool operator, Frobenius grid contraction, and repaired Fenchel
convex and concave conjugate formulas for composite MaxPool–ReLU functionals from Appendix D of
`arXiv:2112.09279v2` under standard Lean axioms:

1. **Two-dimensional MaxPool and Frobenius contraction**:
   `maxPool2d` over nonempty pooling windows `I : γ → δ → Finset (α × β)`, commutativity with
   coordinatewise ReLU (`maxPool2d_reluVec_eq`), continuity, `frobInner2d` contraction, and the
   uncurried dot-product bridge `frobInner2d_eq_dotProduct_uncurry`.
2. **Convex and concave MaxPool–ReLU functionals on `EuclideanSpace ℝ (α × β)`**:
   `maxPoolReluConvex` and `maxPoolReluConcave`, together with convexity/concavity, epigraph and
   hypograph convexity, continuity, and lower/upper semicontinuity under nonnegative pooling
   weights.
3. **Exact Fenchel convex and concave conjugates over pairwise-disjoint windows**:
   `lemma5a_maxPoolRelu_conj` and `lemma5b_maxPoolRelu_concaveConj`, effective-domain nonemptiness
   characterizations under nonnegative weights, partitioning-window specializations
   `lemma5a_maxPoolRelu_conj_of_cover` and `lemma5b_maxPoolRelu_concaveConj_of_cover`, and
   singleton-window specializations recovering coordinatewise ReLU conjugates.

## Main declarations

* `maxPool2d`, `maxPool2d_reluVec_eq`, `frobInner2d`, `frobInner2d_eq_dotProduct_uncurry`:
  2D MaxPool over finite index windows, ReLU commutation, and Frobenius grid contraction.
* `maxPoolReluConvex`, `convex_epigraph_maxPoolReluConvex`, `lowerSemicontinuous_maxPoolReluConvex`,
  `maxPoolReluConcave`, `concaveOn_sub_frobInner2d_maxPool2d_reluVec`,
  `convex_hypograph_maxPoolReluConcave`, `upperSemicontinuous_maxPoolReluConcave`:
  `EReal`-valued MaxPool–ReLU functionals and their convexity, concavity, and semicontinuity.
* `lemma5a_maxPoolRelu_conj`, `concaveConjugate_maxPoolReluConcave_eq_neg_fenchelConjugate`,
  `lemma5b_maxPoolRelu_concaveConj`, `exists_fenchelConjugate_maxPoolReluConvex_ne_top_iff`,
  `exists_concaveConjugate_maxPoolReluConcave_ne_bot_iff`: exact repaired convex and concave
  conjugate formulas and effective-domain characterizations.
* `lemma5a_maxPoolRelu_conj_of_cover`, `lemma5b_maxPoolRelu_concaveConj_of_cover`,
  `singletonWindow`, `lemma5a_singletonWindow_eq`, `lemma5b_singletonWindow_eq`:
  partitioning-window and singleton-window specializations.

## Source correspondence

Corresponds to `robustness.tex` (`arXiv:2112.09279v2`), Appendix D
(`sec:appendixD`, lines 1135–1146, Lemma 5 `\label{conjugate-computation-cnn}`).

## Formalization Notes

As recorded in `README.md#formalization-notes` (Item 3), the exact block-separable conjugate
characterization of Lemma 5 (`\label{conjugate-computation-cnn}`, lines 1138–1144) requires
pairwise disjointness of the nonempty pooling windows `{I_{cd}}`, per-coordinate bounds
`∀ i ∈ I_{cd}, 0 ≤ z_i` in part (a) and `∀ i ∈ I_{cd}, z_i ≤ u_i` in part (b), boundary values
`z_i = 0` (respectively `z_i = u_i`) outside `⋃_{c,d} I_{cd}`, and the window-sum lower bound
`(∑_{i ∈ I_{cd}} u_i) - q_{cd} ≤ ∑_{i ∈ I_{cd}} z_i` in part (b).
-/

public section

namespace Papers.arxiv_2112_09279

open scoped InnerProductSpace

attribute [local instance] Classical.propDecidable

/-! ### Private analytical and `EReal` helpers -/

private theorem continuous_sum_univ_conv {X ι : Type*} [TopologicalSpace X] [Fintype ι]
    {f : ι → X → ℝ} (hf : ∀ i, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i : ι, f i x) := by
  suffices ∀ s : Finset ι, Continuous (fun x ↦ ∑ i ∈ s, f i x) from this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert i s hi ih =>
    have heq : (fun x ↦ ∑ j ∈ insert i s, f j x) = fun x ↦ f i x + ∑ j ∈ s, f j x := by
      ext x; exact Finset.sum_insert hi
    rw [heq]
    exact (hf i).add ih

private theorem continuous_finset_sup' {X ι : Type*} [TopologicalSpace X] {s : Finset ι}
    (hs : s.Nonempty) {f : ι → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ s.sup' hs fun i ↦ f i x) := by
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | insert a s ha ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs'
    · have heq : (fun x ↦ (insert a ∅ : Finset ι).sup' hs fun i ↦ f i x) = f a := by
        ext x
        refine le_antisymm ((Finset.sup'_le hs _) fun i hi ↦ ?_)
          (Finset.le_sup' (fun i ↦ f i x) (Finset.mem_insert_self a ∅))
        simp only [Finset.mem_insert, Finset.notMem_empty, or_false] at hi
        rw [hi]
      rw [heq]
      exact hf a (Finset.mem_insert_self a ∅)
    · have heq : (fun x ↦ (insert a s).sup' hs fun i ↦ f i x) =
          fun x ↦ max (f a x) (s.sup' hs' fun i ↦ f i x) := by
        ext x; exact Finset.sup'_insert hs' (fun i ↦ f i x)
      rw [heq]
      exact (hf a (Finset.mem_insert_self a s)).max
        (ih hs' fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma euclidean_inner_eq_dotProduct {ι : Type*} [Fintype ι]
    (x y : EuclideanSpace ℝ ι) :
    ⟪x, y⟫_ℝ = dotProduct x.ofLp y.ofLp := by
  rw [PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial, dotProduct]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

private lemma ereal_eq_top_of_forall_coe_le {a : EReal} (h : ∀ B : ℝ, (B : EReal) ≤ a) :
    a = ⊤ := by
  induction a with
  | bot => exact absurd (h 0) (by simp)
  | coe r =>
    have hr := EReal.coe_le_coe_iff.mp (h (r + 1))
    linarith
  | top => rfl

private lemma ite_congr_prop {V : Type*} {P Q : Prop} [Decidable P] [Decidable Q]
    (h : P ↔ Q) (a b : V) :
    (if P then a else b) = if Q then a else b := by
  by_cases hP : P
  · rw [ite_eq_left hP, ite_eq_left (h.mp hP)]
  · rw [ite_eq_right hP, ite_eq_right (mt h.mpr hP)]

/-! ### Two-dimensional MaxPool and Frobenius contraction -/

/-- Two-dimensional MaxPool operator evaluating the maximum of `x : α × β → ℝ` over each nonempty
pooling window `I c d`. -/
def maxPool2d {α β γ δ : Type*} (I : γ → δ → Finset (α × β))
    (hI_ne : ∀ c d, (I c d).Nonempty) (x : α × β → ℝ) (c : γ) (d : δ) : ℝ :=
  (I c d).sup' (hI_ne c d) x

/-- Unapplied definition of `maxPool2d`. -/
theorem maxPool2d_def {α β γ δ : Type*} (I : γ → δ → Finset (α × β))
    (hI_ne : ∀ c d, (I c d).Nonempty) :
    maxPool2d I hI_ne = fun x c d ↦ (I c d).sup' (hI_ne c d) x := by rfl

/-- Coordinatewise evaluation of `maxPool2d`. -/
@[simp, grind =]
theorem maxPool2d_apply {α β γ δ : Type*} (I : γ → δ → Finset (α × β))
    (hI_ne : ∀ c d, (I c d).Nonempty) (x : α × β → ℝ) (c : γ) (d : δ) :
    maxPool2d I hI_ne x c d = (I c d).sup' (hI_ne c d) x := by rfl

/-- Every input entry inside the pooling window `I c d` is bounded above by `maxPool2d`. -/
theorem le_maxPool2d {α β γ δ : Type*} (I : γ → δ → Finset (α × β))
    (hI_ne : ∀ c d, (I c d).Nonempty) (x : α × β → ℝ) {c : γ} {d : δ} {i : α × β}
    (hi : i ∈ I c d) : x i ≤ maxPool2d I hI_ne x c d := by
  rw [maxPool2d_apply]; exact Finset.le_sup' x hi

/-- Upper-bound characterization for `maxPool2d` at window `(c, d)`. -/
theorem maxPool2d_le_iff {α β γ δ : Type*} (I : γ → δ → Finset (α × β))
    (hI_ne : ∀ c d, (I c d).Nonempty) (x : α × β → ℝ) (c : γ) (d : δ) (r : ℝ) :
    maxPool2d I hI_ne x c d ≤ r ↔ ∀ i ∈ I c d, x i ≤ r := by
  rw [maxPool2d_apply]; exact Finset.sup'_le_iff (hI_ne c d) x

/-- `maxPool2d` of a constant grid equals that constant on every window. -/
theorem maxPool2d_const {α β γ δ : Type*} (I : γ → δ → Finset (α × β))
    (hI_ne : ∀ c d, (I c d).Nonempty) (r : ℝ) (c : γ) (d : δ) :
    maxPool2d I hI_ne (fun _ ↦ r) c d = r := by
  refine le_antisymm ((maxPool2d_le_iff I hI_ne _ c d r).mpr fun _ _ ↦ le_rfl) ?_
  obtain ⟨i₀, hi₀⟩ := hI_ne c d
  exact le_maxPool2d I hI_ne (fun _ ↦ r) hi₀

/-- `maxPool2d` maps the zero grid to zero at every window. -/
theorem maxPool2d_zero {α β γ δ : Type*} (I : γ → δ → Finset (α × β))
    (hI_ne : ∀ c d, (I c d).Nonempty) (c : γ) (d : δ) :
    maxPool2d I hI_ne 0 c d = 0 :=
  maxPool2d_const I hI_ne 0 c d

/-- Windowwise monotonicity of `maxPool2d`. -/
theorem maxPool2d_mono {α β γ δ : Type*} (I : γ → δ → Finset (α × β))
    (hI_ne : ∀ c d, (I c d).Nonempty) {x y : α × β → ℝ} {c : γ} {d : δ}
    (hxy : ∀ i ∈ I c d, x i ≤ y i) :
    maxPool2d I hI_ne x c d ≤ maxPool2d I hI_ne y c d :=
  (maxPool2d_le_iff I hI_ne x c d _).mpr fun i hi ↦ (hxy i hi).trans (le_maxPool2d I hI_ne y hi)

/-- Commutativity of two-dimensional MaxPool and ReLU on nonempty pooling windows:
`maxPool2d I hI_ne (reluVec x) c d = reluScalar (maxPool2d I hI_ne x c d)`. -/
theorem maxPool2d_reluVec_eq {α β γ δ : Type*} (I : γ → δ → Finset (α × β))
    (hI_ne : ∀ c d, (I c d).Nonempty) (x : α × β → ℝ) (c : γ) (d : δ) :
    maxPool2d I hI_ne (reluVec x) c d = reluScalar (maxPool2d I hI_ne x c d) := by
  apply le_antisymm
  · rw [maxPool2d_le_iff, reluScalar_apply]
    exact fun i hi ↦ (reluVec_apply x i).symm ▸ max_le_max (le_maxPool2d I hI_ne x hi) le_rfl
  · rw [reluScalar_apply]
    refine max_le (maxPool2d_mono I hI_ne fun i _ ↦ le_reluVec x i) ?_
    obtain ⟨i₀, hi₀⟩ := hI_ne c d
    exact (reluVec_nonneg x i₀).trans (le_maxPool2d I hI_ne (reluVec x) hi₀)

/-- `maxPool2d` applied to `reluVec x` is nonnegative on every window. -/
theorem maxPool2d_reluVec_nonneg {α β γ δ : Type*} (I : γ → δ → Finset (α × β))
    (hI_ne : ∀ c d, (I c d).Nonempty) (x : α × β → ℝ) (c : γ) (d : δ) :
    0 ≤ maxPool2d I hI_ne (reluVec x) c d := by
  rw [maxPool2d_reluVec_eq]; exact reluScalar_nonneg _

/-- Coordinatewise continuity of `maxPool2d` in the product topology on `α × β → ℝ`. -/
theorem continuous_maxPool2d {α β γ δ : Type*} (I : γ → δ → Finset (α × β))
    (hI_ne : ∀ c d, (I c d).Nonempty) (c : γ) (d : δ) :
    Continuous (fun x : α × β → ℝ ↦ maxPool2d I hI_ne x c d) :=
  continuous_finset_sup' (hI_ne c d) fun i _ ↦ continuous_apply i

/-- Frobenius inner contraction `∑ c, ∑ d, p c d * m c d` of two 2D real arrays
`p, m : γ → δ → ℝ`. -/
def frobInner2d {γ δ : Type*} [Fintype γ] [Fintype δ] (p m : γ → δ → ℝ) : ℝ :=
  ∑ c : γ, ∑ d : δ, p c d * m c d

/-- Unapplied definition of `frobInner2d`. -/
theorem frobInner2d_def {γ δ : Type*} [Fintype γ] [Fintype δ] :
    frobInner2d (γ := γ) (δ := δ) = fun p m ↦ ∑ c : γ, ∑ d : δ, p c d * m c d := by rfl

/-- Evaluation of `frobInner2d`. -/
@[simp, grind =]
theorem frobInner2d_apply {γ δ : Type*} [Fintype γ] [Fintype δ] (p m : γ → δ → ℝ) :
    frobInner2d p m = ∑ c : γ, ∑ d : δ, p c d * m c d := by rfl

/-- `frobInner2d` coincides with `dotProduct` after `Function.uncurry` on `γ × δ`. -/
theorem frobInner2d_eq_dotProduct_uncurry {γ δ : Type*} [Fintype γ] [Fintype δ]
    (p m : γ → δ → ℝ) :
    frobInner2d p m = dotProduct (Function.uncurry p) (Function.uncurry m) := by
  rw [frobInner2d_apply, dotProduct, Fintype.sum_prod_type]; rfl

/-! ### Convex and concave MaxPool–ReLU functionals on `EuclideanSpace ℝ (α × β)` -/

/-- Extended-real MaxPool–ReLU functional `x ↦ (frobInner2d p (maxPool2d I hI_ne [x]^+) : EReal)`
on `EuclideanSpace ℝ (α × β)`. -/
def maxPoolReluConvex {α β γ δ : Type*} [Fintype γ] [Fintype δ]
    (I : γ → δ → Finset (α × β)) (hI_ne : ∀ c d, (I c d).Nonempty)
    (p : γ → δ → ℝ) (x : EuclideanSpace ℝ (α × β)) : EReal :=
  ((frobInner2d p (maxPool2d I hI_ne (reluVec x.ofLp)) : ℝ) : EReal)

/-- Unapplied definition of `maxPoolReluConvex`. -/
theorem maxPoolReluConvex_def {α β γ δ : Type*} [Fintype γ] [Fintype δ]
    (I : γ → δ → Finset (α × β)) (hI_ne : ∀ c d, (I c d).Nonempty) (p : γ → δ → ℝ) :
    maxPoolReluConvex I hI_ne p =
      fun x ↦ ((frobInner2d p (maxPool2d I hI_ne (reluVec x.ofLp)) : ℝ) : EReal) := by rfl

/-- Pointwise evaluation of `maxPoolReluConvex`. -/
@[simp, grind =]
theorem maxPoolReluConvex_apply {α β γ δ : Type*} [Fintype γ] [Fintype δ]
    (I : γ → δ → Finset (α × β)) (hI_ne : ∀ c d, (I c d).Nonempty)
    (p : γ → δ → ℝ) (x : EuclideanSpace ℝ (α × β)) :
    maxPoolReluConvex I hI_ne p x =
      ((frobInner2d p (maxPool2d I hI_ne (reluVec x.ofLp)) : ℝ) : EReal) := by rfl

/-- `maxPoolReluConvex` vanishes at the origin. -/
theorem maxPoolReluConvex_zero {α β γ δ : Type*} [Fintype γ] [Fintype δ]
    (I : γ → δ → Finset (α × β)) (hI_ne : ∀ c d, (I c d).Nonempty) (p : γ → δ → ℝ) :
    maxPoolReluConvex I hI_ne p 0 = 0 := by
  have hrelu : reluVec (0 : EuclideanSpace ℝ (α × β)).ofLp = 0 := by ext i; simp [reluVec_apply]
  have hmp : maxPool2d I hI_ne (0 : α × β → ℝ) = fun _ _ ↦ 0 :=
    funext fun c ↦ funext fun d ↦ maxPool2d_zero I hI_ne c d
  rw [maxPoolReluConvex_apply, hrelu, hmp, frobInner2d_apply]; simp

/-- `maxPoolReluConvex` never takes the value `⊥`. -/
theorem maxPoolReluConvex_ne_bot {α β γ δ : Type*} [Fintype γ] [Fintype δ]
    (I : γ → δ → Finset (α × β)) (hI_ne : ∀ c d, (I c d).Nonempty)
    (p : γ → δ → ℝ) (x : EuclideanSpace ℝ (α × β)) :
    maxPoolReluConvex I hI_ne p x ≠ ⊥ :=
  maxPoolReluConvex_apply I hI_ne p x ▸ EReal.coe_ne_bot _

/-- `maxPoolReluConvex` never takes the value `⊤`. -/
theorem maxPoolReluConvex_ne_top {α β γ δ : Type*} [Fintype γ] [Fintype δ]
    (I : γ → δ → Finset (α × β)) (hI_ne : ∀ c d, (I c d).Nonempty)
    (p : γ → δ → ℝ) (x : EuclideanSpace ℝ (α × β)) :
    maxPoolReluConvex I hI_ne p x ≠ ⊤ :=
  maxPoolReluConvex_apply I hI_ne p x ▸ EReal.coe_ne_top _

/-- Under nonnegative weights `p ≥ 0`, the real MaxPool–ReLU contraction
`x ↦ frobInner2d p (maxPool2d I hI_ne (reluVec x.ofLp))` is convex on `EuclideanSpace ℝ (α × β)`. -/
theorem convexOn_frobInner2d_maxPool2d_reluVec {α β γ δ : Type*}
    [Fintype γ] [Fintype δ] (I : γ → δ → Finset (α × β)) (hI_ne : ∀ c d, (I c d).Nonempty)
    {p : γ → δ → ℝ} (hp : ∀ c d, 0 ≤ p c d) :
    ConvexOn ℝ Set.univ
      (fun x : EuclideanSpace ℝ (α × β) ↦ frobInner2d p (maxPool2d I hI_ne (reluVec x.ofLp))) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ ?_⟩
  simp only [frobInner2d_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun c _ ↦ Finset.sum_le_sum fun d _ ↦ ?_
  have hmp : maxPool2d I hI_ne (reluVec (a • x + b • y).ofLp) c d ≤
      a * maxPool2d I hI_ne (reluVec x.ofLp) c d +
        b * maxPool2d I hI_ne (reluVec y.ofLp) c d := by
    rw [maxPool2d_le_iff]
    intro i hi
    have hrelu_le : reluVec (a • x + b • y).ofLp i ≤
        a * reluVec x.ofLp i + b * reluVec y.ofLp i := by
      rw [reluVec_apply]
      refine max_le ?_ (add_nonneg (mul_nonneg ha (reluVec_nonneg x.ofLp i))
        (mul_nonneg hb (reluVec_nonneg y.ofLp i)))
      change a * x.ofLp i + b * y.ofLp i ≤ a * reluVec x.ofLp i + b * reluVec y.ofLp i
      exact add_le_add (mul_le_mul_of_nonneg_left (le_reluVec x.ofLp i) ha)
        (mul_le_mul_of_nonneg_left (le_reluVec y.ofLp i) hb)
    exact hrelu_le.trans (add_le_add
      (mul_le_mul_of_nonneg_left (le_maxPool2d I hI_ne (reluVec x.ofLp) hi) ha)
      (mul_le_mul_of_nonneg_left (le_maxPool2d I hI_ne (reluVec y.ofLp) hi) hb))
  calc p c d * maxPool2d I hI_ne (reluVec (a • x + b • y).ofLp) c d
      ≤ p c d * (a * maxPool2d I hI_ne (reluVec x.ofLp) c d +
          b * maxPool2d I hI_ne (reluVec y.ofLp) c d) :=
        mul_le_mul_of_nonneg_left hmp (hp c d)
    _ = a * (p c d * maxPool2d I hI_ne (reluVec x.ofLp) c d) +
          b * (p c d * maxPool2d I hI_ne (reluVec y.ofLp) c d) := by ring

/-- Under nonnegative weights `p ≥ 0`, the real epigraph of `maxPoolReluConvex I hI_ne p` is
convex. -/
theorem convex_epigraph_maxPoolReluConvex {α β γ δ : Type*}
    [Fintype γ] [Fintype δ] (I : γ → δ → Finset (α × β)) (hI_ne : ∀ c d, (I c d).Nonempty)
    {p : γ → δ → ℝ} (hp : ∀ c d, 0 ≤ p c d) :
    Convex ℝ {q : EuclideanSpace ℝ (α × β) × ℝ |
      maxPoolReluConvex I hI_ne p q.1 ≤ (q.2 : EReal)} := by
  have hconv := (convexOn_frobInner2d_maxPool2d_reluVec I hI_ne hp).2
  rintro ⟨x, r⟩ hxr ⟨y, s⟩ hys a b ha hb hab
  simp only [Set.mem_ofPred_eq, maxPoolReluConvex_apply, EReal.coe_le_coe_iff, Prod.smul_fst,
    Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul] at hxr hys ⊢
  calc frobInner2d p (maxPool2d I hI_ne (reluVec (a • x + b • y).ofLp))
      ≤ a * frobInner2d p (maxPool2d I hI_ne (reluVec x.ofLp)) +
          b * frobInner2d p (maxPool2d I hI_ne (reluVec y.ofLp)) :=
        hconv trivial trivial ha hb hab
    _ ≤ a * r + b * s := add_le_add (mul_le_mul_of_nonneg_left hxr ha)
        (mul_le_mul_of_nonneg_left hys hb)

/-- Continuity of the real MaxPool–ReLU contraction on `EuclideanSpace ℝ (α × β)`. -/
theorem continuous_frobInner2d_maxPool2d_reluVec {α β γ δ : Type*}
    [Fintype γ] [Fintype δ] (I : γ → δ → Finset (α × β)) (hI_ne : ∀ c d, (I c d).Nonempty)
    (p : γ → δ → ℝ) :
    Continuous
      (fun x : EuclideanSpace ℝ (α × β) ↦ frobInner2d p (maxPool2d I hI_ne (reluVec x.ofLp))) := by
  have hofLp : Continuous (fun x : EuclideanSpace ℝ (α × β) ↦ reluVec x.ofLp) :=
    continuous_reluVec.comp (PiLp.continuous_ofLp 2 (fun _ : α × β ↦ ℝ))
  have hsum : Continuous (fun x : EuclideanSpace ℝ (α × β) ↦
      ∑ c : γ, ∑ d : δ, p c d * maxPool2d I hI_ne (reluVec x.ofLp) c d) :=
    continuous_sum_univ_conv fun c ↦ continuous_sum_univ_conv fun d ↦
      continuous_const.mul ((continuous_maxPool2d I hI_ne c d).comp hofLp)
  simpa only [frobInner2d_apply] using hsum

/-- Continuity of `maxPoolReluConvex I hI_ne p` on `EuclideanSpace ℝ (α × β)`. -/
theorem continuous_maxPoolReluConvex {α β γ δ : Type*}
    [Fintype γ] [Fintype δ] (I : γ → δ → Finset (α × β)) (hI_ne : ∀ c d, (I c d).Nonempty)
    (p : γ → δ → ℝ) :
    Continuous (maxPoolReluConvex I hI_ne p) := by
  rw [maxPoolReluConvex_def]
  exact continuous_coe_real_ereal.comp (continuous_frobInner2d_maxPool2d_reluVec I hI_ne p)

/-- Lower semicontinuity of `maxPoolReluConvex I hI_ne p` on `EuclideanSpace ℝ (α × β)`. -/
theorem lowerSemicontinuous_maxPoolReluConvex {α β γ δ : Type*}
    [Fintype γ] [Fintype δ] (I : γ → δ → Finset (α × β)) (hI_ne : ∀ c d, (I c d).Nonempty)
    (p : γ → δ → ℝ) :
    LowerSemicontinuous (maxPoolReluConvex I hI_ne p) :=
  (continuous_maxPoolReluConvex I hI_ne p).lowerSemicontinuous

/-- Extended-real MaxPool–ReLU functional
`x ↦ (dotProduct x.ofLp u - frobInner2d q (maxPool2d I hI_ne [x]^+) : EReal)` on
`EuclideanSpace ℝ (α × β)`. -/
def maxPoolReluConcave {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (I : γ → δ → Finset (α × β)) (hI_ne : ∀ c d, (I c d).Nonempty)
    (u : α × β → ℝ) (q : γ → δ → ℝ) (x : EuclideanSpace ℝ (α × β)) : EReal :=
  ((dotProduct x.ofLp u - frobInner2d q (maxPool2d I hI_ne (reluVec x.ofLp)) : ℝ) : EReal)

/-- Unapplied definition of `maxPoolReluConcave`. -/
theorem maxPoolReluConcave_def {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (I : γ → δ → Finset (α × β)) (hI_ne : ∀ c d, (I c d).Nonempty)
    (u : α × β → ℝ) (q : γ → δ → ℝ) :
    maxPoolReluConcave I hI_ne u q = fun x ↦
      ((dotProduct x.ofLp u - frobInner2d q (maxPool2d I hI_ne (reluVec x.ofLp)) : ℝ) : EReal) :=
  by rfl

/-- Pointwise evaluation of `maxPoolReluConcave`. -/
@[simp, grind =]
theorem maxPoolReluConcave_apply {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (I : γ → δ → Finset (α × β)) (hI_ne : ∀ c d, (I c d).Nonempty)
    (u : α × β → ℝ) (q : γ → δ → ℝ) (x : EuclideanSpace ℝ (α × β)) :
    maxPoolReluConcave I hI_ne u q x =
      ((dotProduct x.ofLp u - frobInner2d q (maxPool2d I hI_ne (reluVec x.ofLp)) : ℝ) : EReal) :=
  by rfl

/-- `maxPoolReluConcave` never takes the value `⊥`. -/
theorem maxPoolReluConcave_ne_bot {α β γ δ : Type*} [Fintype α] [Fintype β]
    [Fintype γ] [Fintype δ] (I : γ → δ → Finset (α × β)) (hI_ne : ∀ c d, (I c d).Nonempty)
    (u : α × β → ℝ) (q : γ → δ → ℝ) (x : EuclideanSpace ℝ (α × β)) :
    maxPoolReluConcave I hI_ne u q x ≠ ⊥ :=
  maxPoolReluConcave_apply I hI_ne u q x ▸ EReal.coe_ne_bot _

/-- `maxPoolReluConcave` never takes the value `⊤`. -/
theorem maxPoolReluConcave_ne_top {α β γ δ : Type*} [Fintype α] [Fintype β]
    [Fintype γ] [Fintype δ] (I : γ → δ → Finset (α × β)) (hI_ne : ∀ c d, (I c d).Nonempty)
    (u : α × β → ℝ) (q : γ → δ → ℝ) (x : EuclideanSpace ℝ (α × β)) :
    maxPoolReluConcave I hI_ne u q x ≠ ⊤ :=
  maxPoolReluConcave_apply I hI_ne u q x ▸ EReal.coe_ne_top _

/-- Under nonnegative weights `q ≥ 0`, the real function underlying `maxPoolReluConcave` is concave
on `EuclideanSpace ℝ (α × β)`. -/
theorem concaveOn_sub_frobInner2d_maxPool2d_reluVec {α β γ δ : Type*} [Fintype α] [Fintype β]
    [Fintype γ] [Fintype δ] (I : γ → δ → Finset (α × β)) (hI_ne : ∀ c d, (I c d).Nonempty)
    (u : α × β → ℝ) {q : γ → δ → ℝ} (hq : ∀ c d, 0 ≤ q c d) :
    ConcaveOn ℝ Set.univ (fun x : EuclideanSpace ℝ (α × β) ↦
      dotProduct x.ofLp u - frobInner2d q (maxPool2d I hI_ne (reluVec x.ofLp))) := by
  have hconv := (convexOn_frobInner2d_maxPool2d_reluVec I hI_ne hq).2
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hdot : dotProduct (a • x + b • y).ofLp u =
      a * dotProduct x.ofLp u + b * dotProduct y.ofLp u := by
    simp only [dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change (a * x.ofLp i + b * y.ofLp i) * u i = a * (x.ofLp i * u i) + b * (y.ofLp i * u i)
    ring
  have hmp_le := hconv (x := x) trivial (y := y) trivial ha hb hab
  simp only [smul_eq_mul] at hmp_le ⊢
  linarith

/-- Under nonnegative weights `q ≥ 0`, the real hypograph of `maxPoolReluConcave I hI_ne u q` is
convex. -/
theorem convex_hypograph_maxPoolReluConcave {α β γ δ : Type*} [Fintype α] [Fintype β]
    [Fintype γ] [Fintype δ] (I : γ → δ → Finset (α × β)) (hI_ne : ∀ c d, (I c d).Nonempty)
    (u : α × β → ℝ) {q : γ → δ → ℝ} (hq : ∀ c d, 0 ≤ q c d) :
    Convex ℝ {p : EuclideanSpace ℝ (α × β) × ℝ |
      (p.2 : EReal) ≤ maxPoolReluConcave I hI_ne u q p.1} := by
  have hconc := (concaveOn_sub_frobInner2d_maxPool2d_reluVec I hI_ne u hq).2
  rintro ⟨x, r⟩ hxr ⟨y, s⟩ hys a b ha hb hab
  simp only [Set.mem_ofPred_eq, maxPoolReluConcave_apply, EReal.coe_le_coe_iff, Prod.smul_fst,
    Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul] at hxr hys ⊢
  calc a * r + b * s
      ≤ a * (dotProduct x.ofLp u - frobInner2d q (maxPool2d I hI_ne (reluVec x.ofLp))) +
          b * (dotProduct y.ofLp u - frobInner2d q (maxPool2d I hI_ne (reluVec y.ofLp))) :=
        add_le_add (mul_le_mul_of_nonneg_left hxr ha) (mul_le_mul_of_nonneg_left hys hb)
    _ ≤ dotProduct (a • x + b • y).ofLp u -
          frobInner2d q (maxPool2d I hI_ne (reluVec (a • x + b • y).ofLp)) :=
        hconc trivial trivial ha hb hab

/-- Continuity of the real function underlying `maxPoolReluConcave` on
`EuclideanSpace ℝ (α × β)`. -/
theorem continuous_sub_frobInner2d_maxPool2d_reluVec {α β γ δ : Type*} [Fintype α] [Fintype β]
    [Fintype γ] [Fintype δ] (I : γ → δ → Finset (α × β)) (hI_ne : ∀ c d, (I c d).Nonempty)
    (u : α × β → ℝ) (q : γ → δ → ℝ) :
    Continuous (fun x : EuclideanSpace ℝ (α × β) ↦
      dotProduct x.ofLp u - frobInner2d q (maxPool2d I hI_ne (reluVec x.ofLp))) := by
  have hofLp := PiLp.continuous_ofLp 2 (fun _ : α × β ↦ ℝ)
  have hterm : ∀ i : α × β, Continuous (fun x : EuclideanSpace ℝ (α × β) ↦ x.ofLp i * u i) :=
    fun i ↦ ((continuous_apply i).comp hofLp).mul continuous_const
  have hdot : Continuous (fun x : EuclideanSpace ℝ (α × β) ↦ dotProduct x.ofLp u) := by
    simpa only [dotProduct] using continuous_sum_univ_conv hterm
  exact hdot.sub (continuous_frobInner2d_maxPool2d_reluVec I hI_ne q)

/-- Continuity of `maxPoolReluConcave I hI_ne u q` on `EuclideanSpace ℝ (α × β)`. -/
theorem continuous_maxPoolReluConcave {α β γ δ : Type*} [Fintype α] [Fintype β]
    [Fintype γ] [Fintype δ] (I : γ → δ → Finset (α × β)) (hI_ne : ∀ c d, (I c d).Nonempty)
    (u : α × β → ℝ) (q : γ → δ → ℝ) :
    Continuous (maxPoolReluConcave I hI_ne u q) := by
  rw [maxPoolReluConcave_def]
  exact continuous_coe_real_ereal.comp (continuous_sub_frobInner2d_maxPool2d_reluVec I hI_ne u q)

/-- Upper semicontinuity of `maxPoolReluConcave I hI_ne u q` on `EuclideanSpace ℝ (α × β)`. -/
theorem upperSemicontinuous_maxPoolReluConcave {α β γ δ : Type*} [Fintype α] [Fintype β]
    [Fintype γ] [Fintype δ] (I : γ → δ → Finset (α × β)) (hI_ne : ∀ c d, (I c d).Nonempty)
    (u : α × β → ℝ) (q : γ → δ → ℝ) :
    UpperSemicontinuous (maxPoolReluConcave I hI_ne u q) :=
  (continuous_maxPoolReluConcave I hI_ne u q).upperSemicontinuous

/-! ### Exact Fenchel convex and concave conjugates over pairwise-disjoint pooling windows -/

private lemma fenchelConjugate_maxPoolReluConvex_eq_top_of_ray {α β γ δ : Type*}
    [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (I : γ → δ → Finset (α × β)) (hI_ne : ∀ c d, (I c d).Nonempty)
    (p : γ → δ → ℝ) (z : EuclideanSpace ℝ (α × β))
    {κ : ℝ} (hκ : 0 < κ) (x : ℝ → EuclideanSpace ℝ (α × β))
    (hray : ∀ t : ℝ, 0 < t →
      κ * t ≤ ⟪x t, z⟫_ℝ - frobInner2d p (maxPool2d I hI_ne (reluVec (x t).ofLp))) :
    TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (α × β)))
      (maxPoolReluConvex I hI_ne p) z = ⊤ := by
  refine ereal_eq_top_of_forall_coe_le fun B ↦ ?_
  set t : ℝ := (max B 0 + 1) / κ
  have ht : 0 < t := div_pos (by positivity) hκ
  have hBt : B ≤ κ * t := by
    have hmul : κ * t = max B 0 + 1 := mul_div_cancel₀ (max B 0 + 1) hκ.ne'
    linarith [le_max_left B 0]
  refine le_trans ?_
    (TauCeti.sub_le_fenchelConjugate (innerₗ (EuclideanSpace ℝ (α × β)))
      (maxPoolReluConvex I hI_ne p) (x t) z)
  rw [innerₗ_apply_apply, maxPoolReluConvex_apply, ← EReal.coe_sub, EReal.coe_le_coe_iff]
  exact hBt.trans (hray t ht)

/-- Exact Fenchel convex conjugate of `maxPoolReluConvex I hI_ne p` over pairwise-disjoint nonempty
pooling windows `{I c d}`: the conjugate equals `0` when `z` is coordinatewise nonnegative on every
window `I c d`, has window sum `∑ i ∈ I c d, z.ofLp i ≤ p c d` on every window, and vanishes
outside `⋃ c d, I c d`, and equals `⊤` otherwise. -/
theorem lemma5a_maxPoolRelu_conj {α β γ δ : Type*} [Fintype α] [Fintype β]
    [Fintype γ] [Fintype δ] (I : γ → δ → Finset (α × β))
    (hI_ne : ∀ c d, (I c d).Nonempty)
    (hI_disj : Pairwise fun cd₁ cd₂ : γ × δ ↦ Disjoint (I cd₁.1 cd₁.2) (I cd₂.1 cd₂.2))
    (p : γ → δ → ℝ) (z : EuclideanSpace ℝ (α × β)) :
    TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (α × β)))
        (maxPoolReluConvex I hI_ne p) z =
      if ((∀ c d, (∀ i ∈ I c d, 0 ≤ z.ofLp i) ∧ ∑ i ∈ I c d, z.ofLp i ≤ p c d) ∧
          (∀ i, (∀ c d, i ∉ I c d) → z.ofLp i = 0))
      then 0 else ⊤ := by
  split_ifs with hP
  · refine le_antisymm ?_ ?_
    · rw [TauCeti.fenchelConjugate_apply]
      refine iSup_le fun x ↦ ?_
      rw [innerₗ_apply_apply, maxPoolReluConvex_apply, ← EReal.coe_sub, ← EReal.coe_zero,
        EReal.coe_le_coe_iff, sub_nonpos, euclidean_inner_eq_dotProduct, dotProduct,
        frobInner2d_apply]
      let U : Finset (α × β) := Finset.univ.biUnion fun cd : γ × δ ↦ I cd.1 cd.2
      have hsplit : (∑ i : α × β, x.ofLp i * z.ofLp i) =
          (∑ i ∈ Finset.univ \ U, x.ofLp i * z.ofLp i) + ∑ i ∈ U, x.ofLp i * z.ofLp i :=
        (Finset.sum_sdiff (Finset.subset_univ U)).symm
      have hsdiff : ∑ i ∈ Finset.univ \ U, x.ofLp i * z.ofLp i = 0 := by
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        have hiU : i ∉ U := (Finset.mem_sdiff.mp hi).2
        have huncov : ∀ c d, i ∉ I c d := by
          intro c d hicd
          exact hiU (Finset.mem_biUnion.mpr ⟨(c, d), Finset.mem_univ _, hicd⟩)
        rw [hP.2 i huncov, mul_zero]
      have hbiUnion : ∑ i ∈ U, x.ofLp i * z.ofLp i =
          ∑ c : γ, ∑ d : δ, ∑ i ∈ I c d, x.ofLp i * z.ofLp i := by
        have hpd : ((Finset.univ : Finset (γ × δ)) : Set (γ × δ)).PairwiseDisjoint
            (fun cd : γ × δ ↦ I cd.1 cd.2) := hI_disj.set_pairwise _
        rw [Finset.sum_biUnion hpd, Fintype.sum_prod_type]
      rw [hsplit, hsdiff, zero_add, hbiUnion]
      refine Finset.sum_le_sum fun c _ ↦ Finset.sum_le_sum fun d _ ↦ ?_
      set M : ℝ := maxPool2d I hI_ne (reluVec x.ofLp) c d
      have hM_nonneg : 0 ≤ M := maxPool2d_reluVec_nonneg I hI_ne x.ofLp c d
      calc ∑ i ∈ I c d, x.ofLp i * z.ofLp i
          ≤ ∑ i ∈ I c d, M * z.ofLp i := by
            refine Finset.sum_le_sum fun i hi ↦ ?_
            have hxi : x.ofLp i ≤ M :=
              (le_reluVec x.ofLp i).trans (le_maxPool2d I hI_ne (reluVec x.ofLp) hi)
            exact mul_le_mul_of_nonneg_right hxi ((hP.1 c d).1 i hi)
        _ = (∑ i ∈ I c d, z.ofLp i) * M := by rw [← Finset.mul_sum, mul_comm]
        _ ≤ p c d * M := mul_le_mul_of_nonneg_right (hP.1 c d).2 hM_nonneg
    · have h0 := TauCeti.sub_le_fenchelConjugate (innerₗ (EuclideanSpace ℝ (α × β)))
        (maxPoolReluConvex I hI_ne p) 0 z
      simpa only [map_zero, LinearMap.zero_apply, EReal.coe_zero,
        maxPoolReluConvex_zero, sub_zero] using h0
  · rw [not_and_or] at hP
    rcases hP with hwin | huncov
    · push Not at hwin
      obtain ⟨c₀, d₀, hcd⟩ := hwin
      by_cases hneg : ∃ i₀ ∈ I c₀ d₀, z.ofLp i₀ < 0
      · obtain ⟨i₀, _, hzi₀⟩ := hneg
        refine fenchelConjugate_maxPoolReluConvex_eq_top_of_ray I hI_ne p z
          (κ := -z.ofLp i₀) (neg_pos.mpr hzi₀)
          (fun t ↦ WithLp.toLp 2 (fun i : α × β ↦ if i = i₀ then -t else 0)) fun t ht ↦ ?_
        have hrelu : reluVec (fun i : α × β ↦ if i = i₀ then -t else 0) = 0 := by
          ext i
          rw [reluVec_apply, Pi.zero_apply]
          split_ifs
          · exact max_eq_right (by linarith)
          · exact max_self 0
        have hf : frobInner2d p
            (maxPool2d I hI_ne (reluVec (fun i : α × β ↦ if i = i₀ then -t else 0))) = 0 := by
          rw [hrelu, frobInner2d_apply]
          refine Finset.sum_eq_zero fun c _ ↦ Finset.sum_eq_zero fun d _ ↦ ?_
          rw [maxPool2d_zero, mul_zero]
        rw [euclidean_inner_eq_dotProduct]
        change _ ≤ dotProduct (fun i : α × β ↦ if i = i₀ then -t else 0) z.ofLp -
          frobInner2d p (maxPool2d I hI_ne (reluVec (fun i : α × β ↦ if i = i₀ then -t else 0)))
        rw [hf, sub_zero, dotProduct]
        simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        linarith
      · push Not at hneg
        have hsum_gt : p c₀ d₀ < ∑ i ∈ I c₀ d₀, z.ofLp i := hcd hneg
        refine fenchelConjugate_maxPoolReluConvex_eq_top_of_ray I hI_ne p z
          (κ := (∑ i ∈ I c₀ d₀, z.ofLp i) - p c₀ d₀) (sub_pos.mpr hsum_gt)
          (fun t ↦ WithLp.toLp 2 (fun i : α × β ↦ if i ∈ I c₀ d₀ then t else 0)) fun t ht ↦ ?_
        let v : α × β → ℝ := fun i ↦ if i ∈ I c₀ d₀ then t else 0
        have hrelu : reluVec v = v := by
          ext i
          rw [reluVec_apply]
          dsimp only [v]
          split_ifs <;> [exact max_eq_left ht.le; exact max_self 0]
        have hmp_eq : ∀ c d, maxPool2d I hI_ne v c d = if c = c₀ ∧ d = d₀ then t else 0 := by
          intro c d
          split_ifs with hcd_eq
          · rcases hcd_eq with ⟨rfl, rfl⟩
            apply le_antisymm
            · rw [maxPool2d_le_iff]
              intro i hi
              simp [v, hi]
            · obtain ⟨i₀, hi₀⟩ := hI_ne c d
              simpa only [v, hi₀, ↓reduceIte] using le_maxPool2d I hI_ne v hi₀
          · have hne_pair : (c, d) ≠ (c₀, d₀) := fun h ↦ hcd_eq ⟨congrArg Prod.fst h,
              congrArg Prod.snd h⟩
            have hdisj := hI_disj hne_pair
            apply le_antisymm
            · rw [maxPool2d_le_iff]
              intro i hi
              have hi_not : i ∉ I c₀ d₀ := Finset.disjoint_left.mp hdisj hi
              simp [v, hi_not]
            · obtain ⟨i₀, hi₀⟩ := hI_ne c d
              have hi₀_not : i₀ ∉ I c₀ d₀ := Finset.disjoint_left.mp hdisj hi₀
              simpa only [v, hi₀_not, ↓reduceIte] using le_maxPool2d I hI_ne v hi₀
        have hf : frobInner2d p (maxPool2d I hI_ne v) = p c₀ d₀ * t := by
          rw [frobInner2d_apply]
          have hstep : (∑ c : γ, ∑ d : δ, p c d * maxPool2d I hI_ne v c d) =
              ∑ c : γ, ∑ d : δ, if c = c₀ ∧ d = d₀ then p c d * t else 0 := by
            refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦ ?_
            rw [hmp_eq c d]
            split_ifs <;> ring
          rw [hstep, ← Fintype.sum_prod_type']
          have hprod : (∑ cd : γ × δ,
              (if cd.1 = c₀ ∧ cd.2 = d₀ then p cd.1 cd.2 * t else 0)) =
              ∑ cd : γ × δ, if cd = (c₀, d₀) then p c₀ d₀ * t else 0 := by
            refine Finset.sum_congr rfl fun ⟨c, d⟩ _ ↦ ?_
            by_cases hc : c = c₀ <;> by_cases hd : d = d₀ <;> simp [hc, hd]
          rw [hprod, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _)]
        have hdot : dotProduct v z.ofLp = (∑ i ∈ I c₀ d₀, z.ofLp i) * t := by
          rw [dotProduct]
          have hv : (∑ i : α × β, v i * z.ofLp i) =
              ∑ i : α × β, if i ∈ I c₀ d₀ then t * z.ofLp i else 0 := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            dsimp only [v]
            split_ifs <;> ring
          rw [hv, ← Finset.sum_filter]
          have hfilt : Finset.univ.filter (fun i ↦ i ∈ I c₀ d₀) = I c₀ d₀ := by
            ext i; simp
          rw [hfilt, ← Finset.mul_sum, mul_comm]
        rw [euclidean_inner_eq_dotProduct]
        change _ ≤ dotProduct v z.ofLp - frobInner2d p (maxPool2d I hI_ne (reluVec v))
        rw [hrelu, hdot, hf]
        linarith
    · push Not at huncov
      obtain ⟨i₀, hi₀_uncov, hzi₀⟩ := huncov
      have habs_pos : 0 < |z.ofLp i₀| := abs_pos.mpr hzi₀
      refine fenchelConjugate_maxPoolReluConvex_eq_top_of_ray I hI_ne p z
        (κ := |z.ofLp i₀|) habs_pos
        (fun t ↦ WithLp.toLp 2 (fun i : α × β ↦ if i = i₀ then t * Real.sign (z.ofLp i₀) else 0))
        fun t ht ↦ ?_
      let w : α × β → ℝ := fun i ↦ if i = i₀ then t * Real.sign (z.ofLp i₀) else 0
      have hmp_zero : ∀ c d, maxPool2d I hI_ne (reluVec w) c d = 0 := by
        intro c d
        apply le_antisymm
        · rw [maxPool2d_le_iff]
          intro i hi
          have hne : i ≠ i₀ := fun heq ↦ hi₀_uncov c d (heq ▸ hi)
          simp [reluVec_apply, w, hne]
        · exact maxPool2d_reluVec_nonneg I hI_ne w c d
      have hf : frobInner2d p (maxPool2d I hI_ne (reluVec w)) = 0 := by
        rw [frobInner2d_apply]
        refine Finset.sum_eq_zero fun c _ ↦ Finset.sum_eq_zero fun d _ ↦ ?_
        rw [hmp_zero c d, mul_zero]
      rw [euclidean_inner_eq_dotProduct]
      change _ ≤ dotProduct w z.ofLp - frobInner2d p (maxPool2d I hI_ne (reluVec w))
      rw [hf, sub_zero, dotProduct]
      dsimp only [w]
      simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have hsign : t * Real.sign (z.ofLp i₀) * z.ofLp i₀ = |z.ofLp i₀| * t := by
        calc t * Real.sign (z.ofLp i₀) * z.ofLp i₀
            = t * (Real.sign (z.ofLp i₀) * z.ofLp i₀) := mul_assoc _ _ _
          _ = t * |z.ofLp i₀| := by rw [real_sign_mul_self]
          _ = |z.ofLp i₀| * t := mul_comm _ _
      linarith

/-- Reduction of the concave conjugate of `maxPoolReluConcave I hI_ne u q` at `z` to the negated
Fenchel convex conjugate of `maxPoolReluConvex I hI_ne q` at `WithLp.toLp 2 u - z`. -/
theorem concaveConjugate_maxPoolReluConcave_eq_neg_fenchelConjugate
    {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (I : γ → δ → Finset (α × β)) (hI_ne : ∀ c d, (I c d).Nonempty)
    (u : α × β → ℝ) (q : γ → δ → ℝ) (z : EuclideanSpace ℝ (α × β)) :
    VariationalAnalysis.erealConcaveConjugate (innerₗ (EuclideanSpace ℝ (α × β)))
        (maxPoolReluConcave I hI_ne u q) z =
      -TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (α × β)))
        (maxPoolReluConvex I hI_ne q) (WithLp.toLp 2 u - z) := by
  let uLp : EuclideanSpace ℝ (α × β) := WithLp.toLp 2 u
  have hneg :
      -(⨆ x : EuclideanSpace ℝ (α × β),
          ((innerₗ (EuclideanSpace ℝ (α × β)) x (uLp - z) : EReal) -
            maxPoolReluConvex I hI_ne q x)) =
        ⨅ x : EuclideanSpace ℝ (α × β),
          -(((innerₗ (EuclideanSpace ℝ (α × β)) x (uLp - z) : EReal) -
            maxPoolReluConvex I hI_ne q x)) :=
    OrderIso.map_iSup EReal.negOrderIso _
  rw [VariationalAnalysis.erealConcaveConjugate_apply, TauCeti.fenchelConjugate_apply, hneg]
  refine iInf_congr fun x ↦ ?_
  rw [innerₗ_apply_apply, innerₗ_apply_apply, maxPoolReluConcave_apply, maxPoolReluConvex_apply,
    ← EReal.coe_sub, ← EReal.coe_sub, ← EReal.coe_neg]
  congr 1
  rw [euclidean_inner_eq_dotProduct, euclidean_inner_eq_dotProduct]
  have hdot_sub : dotProduct x.ofLp (uLp - z).ofLp =
      dotProduct x.ofLp u - dotProduct x.ofLp z.ofLp := by
    simp only [dotProduct, PiLp.sub_apply, mul_sub, Finset.sum_sub_distrib]
    rfl
  rw [hdot_sub]
  ring

/-- Exact concave conjugate of `maxPoolReluConcave I hI_ne u q` over pairwise-disjoint nonempty
pooling windows `{I c d}`: the conjugate equals `0` when `z.ofLp i ≤ u i` on every window `I c d`,
`(∑ i ∈ I c d, u i) - q c d ≤ ∑ i ∈ I c d, z.ofLp i` on every window, and `z.ofLp i = u i` outside
`⋃ c d, I c d`, and equals `⊥` otherwise. -/
theorem lemma5b_maxPoolRelu_concaveConj {α β γ δ : Type*} [Fintype α] [Fintype β]
    [Fintype γ] [Fintype δ] (I : γ → δ → Finset (α × β))
    (hI_ne : ∀ c d, (I c d).Nonempty)
    (hI_disj : Pairwise fun cd₁ cd₂ : γ × δ ↦ Disjoint (I cd₁.1 cd₁.2) (I cd₂.1 cd₂.2))
    (u : α × β → ℝ) (q : γ → δ → ℝ) (z : EuclideanSpace ℝ (α × β)) :
    VariationalAnalysis.erealConcaveConjugate (innerₗ (EuclideanSpace ℝ (α × β)))
        (maxPoolReluConcave I hI_ne u q) z =
      if ((∀ c d, (∀ i ∈ I c d, z.ofLp i ≤ u i) ∧
            ∑ i ∈ I c d, u i - q c d ≤ ∑ i ∈ I c d, z.ofLp i) ∧
          (∀ i, (∀ c d, i ∉ I c d) → z.ofLp i = u i))
      then 0 else ⊥ := by
  rw [concaveConjugate_maxPoolReluConcave_eq_neg_fenchelConjugate I hI_ne u q z,
    lemma5a_maxPoolRelu_conj I hI_ne hI_disj q (WithLp.toLp 2 u - z)]
  have hequiv :
      (((∀ c d, (∀ i ∈ I c d, 0 ≤ (WithLp.toLp 2 u - z).ofLp i) ∧
          ∑ i ∈ I c d, (WithLp.toLp 2 u - z).ofLp i ≤ q c d) ∧
        (∀ i, (∀ c d, i ∉ I c d) → (WithLp.toLp 2 u - z).ofLp i = 0)) ↔
      ((∀ c d, (∀ i ∈ I c d, z.ofLp i ≤ u i) ∧
          ∑ i ∈ I c d, u i - q c d ≤ ∑ i ∈ I c d, z.ofLp i) ∧
        (∀ i, (∀ c d, i ∉ I c d) → z.ofLp i = u i))) := by
    refine and_congr (forall_congr' fun c ↦ forall_congr' fun d ↦ and_congr ?_ ?_)
      (forall_congr' fun i ↦ imp_congr_right fun _ ↦ ?_)
    · refine forall_congr' fun i ↦ imp_congr_right fun _ ↦ ?_
      change 0 ≤ u i - z.ofLp i ↔ z.ofLp i ≤ u i
      exact sub_nonneg
    · change (∑ i ∈ I c d, (u i - z.ofLp i)) ≤ q c d ↔
        (∑ i ∈ I c d, u i) - q c d ≤ ∑ i ∈ I c d, z.ofLp i
      rw [Finset.sum_sub_distrib]
      constructor <;> intro h <;> linarith
    · change u i - z.ofLp i = 0 ↔ z.ofLp i = u i
      exact ⟨fun h ↦ (sub_eq_zero.mp h).symm, fun h ↦ sub_eq_zero.mpr h.symm⟩
  rw [ite_congr_prop hequiv 0 ⊤]
  split_ifs <;> simp

/-- Effective-domain nonemptiness for the convex conjugate of `maxPoolReluConvex`: over
pairwise-disjoint nonempty windows, `f^*(z) ≠ ⊤` holds for some `z` if and only if `p ≥ 0`. -/
theorem exists_fenchelConjugate_maxPoolReluConvex_ne_top_iff {α β γ δ : Type*}
    [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (I : γ → δ → Finset (α × β)) (hI_ne : ∀ c d, (I c d).Nonempty)
    (hI_disj : Pairwise fun cd₁ cd₂ : γ × δ ↦ Disjoint (I cd₁.1 cd₁.2) (I cd₂.1 cd₂.2))
    (p : γ → δ → ℝ) :
    (∃ z : EuclideanSpace ℝ (α × β),
      TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (α × β)))
        (maxPoolReluConvex I hI_ne p) z ≠ ⊤) ↔
      ∀ c d, 0 ≤ p c d := by
  constructor
  · rintro ⟨z, hz⟩ c d
    rw [lemma5a_maxPoolRelu_conj I hI_ne hI_disj p z] at hz
    split_ifs at hz with hP
    · exact (Finset.sum_nonneg fun i hi ↦ (hP.1 c d).1 i hi).trans (hP.1 c d).2
    · exact absurd rfl hz
  · intro hp
    refine ⟨0, ?_⟩
    rw [lemma5a_maxPoolRelu_conj I hI_ne hI_disj p 0]
    have h0 : ((∀ c d, (∀ i ∈ I c d, 0 ≤ (0 : EuclideanSpace ℝ (α × β)).ofLp i) ∧
          ∑ i ∈ I c d, (0 : EuclideanSpace ℝ (α × β)).ofLp i ≤ p c d) ∧
        (∀ i, (∀ c d, i ∉ I c d) → (0 : EuclideanSpace ℝ (α × β)).ofLp i = 0)) :=
      ⟨fun c d ↦ ⟨fun _ _ ↦ le_rfl, by simpa using hp c d⟩, fun _ _ ↦ rfl⟩
    rw [ite_eq_left h0]
    exact EReal.zero_ne_top

/-- Effective-domain nonemptiness for the concave conjugate of `maxPoolReluConcave`: over
pairwise-disjoint nonempty windows, `g_*(z) ≠ ⊥` holds for some `z` if and only if `q ≥ 0`. -/
theorem exists_concaveConjugate_maxPoolReluConcave_ne_bot_iff {α β γ δ : Type*}
    [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (I : γ → δ → Finset (α × β)) (hI_ne : ∀ c d, (I c d).Nonempty)
    (hI_disj : Pairwise fun cd₁ cd₂ : γ × δ ↦ Disjoint (I cd₁.1 cd₁.2) (I cd₂.1 cd₂.2))
    (u : α × β → ℝ) (q : γ → δ → ℝ) :
    (∃ z : EuclideanSpace ℝ (α × β),
      VariationalAnalysis.erealConcaveConjugate (innerₗ (EuclideanSpace ℝ (α × β)))
        (maxPoolReluConcave I hI_ne u q) z ≠ ⊥) ↔
      ∀ c d, 0 ≤ q c d := by
  constructor
  · rintro ⟨z, hz⟩ c d
    rw [lemma5b_maxPoolRelu_concaveConj I hI_ne hI_disj u q z] at hz
    split_ifs at hz with hP
    · have hsum_le : ∑ i ∈ I c d, z.ofLp i ≤ ∑ i ∈ I c d, u i :=
        Finset.sum_le_sum fun i hi ↦ (hP.1 c d).1 i hi
      linarith [(hP.1 c d).2]
    · exact absurd rfl hz
  · intro hq
    refine ⟨WithLp.toLp 2 u, ?_⟩
    rw [lemma5b_maxPoolRelu_concaveConj I hI_ne hI_disj u q (WithLp.toLp 2 u)]
    have hu : ((∀ c d, (∀ i ∈ I c d, (WithLp.toLp 2 u).ofLp i ≤ u i) ∧
          ∑ i ∈ I c d, u i - q c d ≤ ∑ i ∈ I c d, (WithLp.toLp 2 u).ofLp i) ∧
        (∀ i, (∀ c d, i ∉ I c d) → (WithLp.toLp 2 u).ofLp i = u i)) :=
      ⟨fun c d ↦ ⟨fun _ _ ↦ le_rfl, sub_le_self _ (hq c d)⟩, fun _ _ ↦ rfl⟩
    rw [ite_eq_left hu]
    exact EReal.zero_ne_bot

/-! ### Partitioning-window and singleton-window specializations -/

/-- When the pairwise-disjoint nonempty pooling windows `{I c d}` cover `α × β`, the uncovered
coordinate clause is vacuous and the Fenchel conjugate of `maxPoolReluConvex` simplifies to the
windowwise nonnegativity and sum-bound constraints. -/
theorem lemma5a_maxPoolRelu_conj_of_cover {α β γ δ : Type*} [Fintype α] [Fintype β]
    [Fintype γ] [Fintype δ] (I : γ → δ → Finset (α × β))
    (hI_ne : ∀ c d, (I c d).Nonempty)
    (hI_disj : Pairwise fun cd₁ cd₂ : γ × δ ↦ Disjoint (I cd₁.1 cd₁.2) (I cd₂.1 cd₂.2))
    (hcover : ∀ i : α × β, ∃ c d, i ∈ I c d)
    (p : γ → δ → ℝ) (z : EuclideanSpace ℝ (α × β)) :
    TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (α × β)))
        (maxPoolReluConvex I hI_ne p) z =
      if ∀ c d, (∀ i ∈ I c d, 0 ≤ z.ofLp i) ∧ ∑ i ∈ I c d, z.ofLp i ≤ p c d
      then 0 else ⊤ := by
  rw [lemma5a_maxPoolRelu_conj I hI_ne hI_disj p z]
  have hvac : ∀ i : α × β, (∀ c d, i ∉ I c d) → z.ofLp i = 0 := by
    intro i hi
    obtain ⟨c, d, hmem⟩ := hcover i
    exact absurd hmem (hi c d)
  exact ite_congr_prop ⟨fun h ↦ h.1, fun h ↦ ⟨h, hvac⟩⟩ 0 ⊤

/-- When the pairwise-disjoint nonempty pooling windows `{I c d}` cover `α × β`, the uncovered
coordinate clause is vacuous and the concave conjugate of `maxPoolReluConcave` simplifies to the
windowwise upper-bound and sum-lower-bound constraints. -/
theorem lemma5b_maxPoolRelu_concaveConj_of_cover {α β γ δ : Type*} [Fintype α] [Fintype β]
    [Fintype γ] [Fintype δ] (I : γ → δ → Finset (α × β))
    (hI_ne : ∀ c d, (I c d).Nonempty)
    (hI_disj : Pairwise fun cd₁ cd₂ : γ × δ ↦ Disjoint (I cd₁.1 cd₁.2) (I cd₂.1 cd₂.2))
    (hcover : ∀ i : α × β, ∃ c d, i ∈ I c d)
    (u : α × β → ℝ) (q : γ → δ → ℝ) (z : EuclideanSpace ℝ (α × β)) :
    VariationalAnalysis.erealConcaveConjugate (innerₗ (EuclideanSpace ℝ (α × β)))
        (maxPoolReluConcave I hI_ne u q) z =
      if ∀ c d, (∀ i ∈ I c d, z.ofLp i ≤ u i) ∧
          ∑ i ∈ I c d, u i - q c d ≤ ∑ i ∈ I c d, z.ofLp i
      then 0 else ⊥ := by
  rw [lemma5b_maxPoolRelu_concaveConj I hI_ne hI_disj u q z]
  have hvac : ∀ i : α × β, (∀ c d, i ∉ I c d) → z.ofLp i = u i := by
    intro i hi
    obtain ⟨c, d, hmem⟩ := hcover i
    exact absurd hmem (hi c d)
  exact ite_congr_prop ⟨fun h ↦ h.1, fun h ↦ ⟨h, hvac⟩⟩ 0 ⊥

/-- Trivial `1 × 1` singleton pooling window `{(a, b)}` at grid coordinate `(a, b) : α × β`. -/
def singletonWindow {α β : Type*} (a : α) (b : β) : Finset (α × β) := {(a, b)}

/-- Unapplied definition of `singletonWindow`. -/
theorem singletonWindow_def {α β : Type*} :
    singletonWindow (α := α) (β := β) = fun a b ↦ {(a, b)} := by rfl

/-- Evaluation of `singletonWindow`. -/
@[simp, grind =]
theorem singletonWindow_apply {α β : Type*} (a : α) (b : β) :
    singletonWindow a b = {(a, b)} := by rfl

/-- Every singleton pooling window is nonempty. -/
theorem singletonWindow_nonempty {α β : Type*} (a : α) (b : β) : (singletonWindow a b).Nonempty :=
  Finset.singleton_nonempty (a, b)

/-- Distinct singleton pooling windows are disjoint. -/
theorem pairwise_disjoint_singletonWindow {α β : Type*} :
    Pairwise fun ab₁ ab₂ : α × β ↦
      Disjoint (singletonWindow ab₁.1 ab₁.2) (singletonWindow ab₂.1 ab₂.2) :=
  fun _ _ hne ↦ Finset.disjoint_singleton.mpr hne

/-- Singleton pooling windows cover the entire grid `α × β`. -/
theorem cover_singletonWindow {α β : Type*} (i : α × β) : ∃ a b, i ∈ singletonWindow a b :=
  ⟨i.1, i.2, Finset.mem_singleton_self i⟩

/-- On singleton pooling windows, `maxPool2d` acts as the identity on `α × β → ℝ`. -/
theorem maxPool2d_singletonWindow {α β : Type*} (x : α × β → ℝ) (a : α) (b : β) :
    maxPool2d singletonWindow singletonWindow_nonempty x a b = x (a, b) := by
  simp [maxPool2d_apply, singletonWindow_apply]

/-- On singleton pooling windows, `maxPoolReluConvex` reduces to the coordinatewise ReLU inner
product `dotProduct (Function.uncurry p) (reluVec x.ofLp)`. -/
theorem maxPoolReluConvex_singletonWindow {α β : Type*} [Fintype α] [Fintype β]
    (p : α → β → ℝ) (x : EuclideanSpace ℝ (α × β)) :
    maxPoolReluConvex singletonWindow singletonWindow_nonempty p x =
      ((dotProduct (Function.uncurry p) (reluVec x.ofLp) : ℝ) : EReal) := by
  have hmp : Function.uncurry (maxPool2d singletonWindow singletonWindow_nonempty
      (reluVec x.ofLp)) = reluVec x.ofLp := funext fun ⟨a, b⟩ ↦ maxPool2d_singletonWindow _ a b
  rw [maxPoolReluConvex_apply, frobInner2d_eq_dotProduct_uncurry, hmp]

/-- On singleton pooling windows, `maxPoolReluConcave` reduces to the coordinatewise ReLU
difference `dotProduct x.ofLp u - dotProduct (Function.uncurry q) (reluVec x.ofLp)`. -/
theorem maxPoolReluConcave_singletonWindow {α β : Type*} [Fintype α] [Fintype β]
    (u : α × β → ℝ) (q : α → β → ℝ) (x : EuclideanSpace ℝ (α × β)) :
    maxPoolReluConcave singletonWindow singletonWindow_nonempty u q x =
      ((dotProduct x.ofLp u - dotProduct (Function.uncurry q) (reluVec x.ofLp) : ℝ) : EReal) := by
  have hmp : Function.uncurry (maxPool2d singletonWindow singletonWindow_nonempty
      (reluVec x.ofLp)) = reluVec x.ofLp := funext fun ⟨a, b⟩ ↦ maxPool2d_singletonWindow _ a b
  rw [maxPoolReluConcave_apply, frobInner2d_eq_dotProduct_uncurry, hmp]

/-- Fenchel convex conjugate of `maxPoolReluConvex` over singleton pooling windows, recovering the
coordinatewise ReLU convex conjugate characterization `0 ≤ z ≤ uncurry p`. -/
theorem lemma5a_singletonWindow_eq {α β : Type*} [Fintype α] [Fintype β]
    (p : α → β → ℝ) (z : EuclideanSpace ℝ (α × β)) :
    TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (α × β)))
        (maxPoolReluConvex singletonWindow singletonWindow_nonempty p) z =
      if ∀ i : α × β, 0 ≤ z.ofLp i ∧ z.ofLp i ≤ Function.uncurry p i
      then 0 else ⊤ := by
  rw [lemma5a_maxPoolRelu_conj_of_cover singletonWindow singletonWindow_nonempty
    pairwise_disjoint_singletonWindow cover_singletonWindow p z]
  have hequiv :
      (∀ a b, (∀ i ∈ singletonWindow a b, 0 ≤ z.ofLp i) ∧
          ∑ i ∈ singletonWindow a b, z.ofLp i ≤ p a b) ↔
        ∀ i : α × β, 0 ≤ z.ofLp i ∧ z.ofLp i ≤ Function.uncurry p i := by
    simp only [singletonWindow_apply, Finset.mem_singleton, forall_eq, Finset.sum_singleton]
    exact ⟨fun h ⟨a, b⟩ ↦ h a b, fun h a b ↦ h (a, b)⟩
  exact ite_congr_prop hequiv 0 ⊤

/-- Concave conjugate of `maxPoolReluConcave` over singleton pooling windows, recovering the
coordinatewise ReLU concave conjugate characterization `u - uncurry q ≤ z ≤ u`. -/
theorem lemma5b_singletonWindow_eq {α β : Type*} [Fintype α] [Fintype β]
    (u : α × β → ℝ) (q : α → β → ℝ) (z : EuclideanSpace ℝ (α × β)) :
    VariationalAnalysis.erealConcaveConjugate (innerₗ (EuclideanSpace ℝ (α × β)))
        (maxPoolReluConcave singletonWindow singletonWindow_nonempty u q) z =
      if ∀ i : α × β, u i - Function.uncurry q i ≤ z.ofLp i ∧ z.ofLp i ≤ u i
      then 0 else ⊥ := by
  rw [lemma5b_maxPoolRelu_concaveConj_of_cover singletonWindow singletonWindow_nonempty
    pairwise_disjoint_singletonWindow cover_singletonWindow u q z]
  have hequiv :
      (∀ a b, (∀ i ∈ singletonWindow a b, z.ofLp i ≤ u i) ∧
          ∑ i ∈ singletonWindow a b, u i - q a b ≤ ∑ i ∈ singletonWindow a b, z.ofLp i) ↔
        ∀ i : α × β, u i - Function.uncurry q i ≤ z.ofLp i ∧ z.ofLp i ≤ u i := by
    simp only [singletonWindow_apply, Finset.mem_singleton, forall_eq, Finset.sum_singleton]
    exact ⟨fun h ⟨a, b⟩ ↦ (h a b).symm, fun h a b ↦ (h (a, b)).symm⟩
  exact ite_congr_prop hequiv 0 ⊥

end Papers.arxiv_2112_09279
