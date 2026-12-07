module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Richárd Grünwald, Zsolt Páles, "Local and
   global comparison of generalized Bajraktarević means", arXiv:2112.11871 (v2),
   https://arxiv.org/abs/2112.11871. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_11871.Defs

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Local Comparison of Generalized Bajraktarević Means

This module formalizes the local comparison theory of generalized Bajraktarević means from
Richárd Grünwald and Zsolt Páles, *"Local and global comparison of generalized Bajraktarević
means"* (`arXiv:2112.11871v2`, Section 2), under standard Lean axioms:

1. **First- and second-order local comparison characterization**:
   `thm1NC_necessary_weights` (equality of normalized weights
   `p i / weightSum p = q i / weightSum q`), `thm1NC_necessary_monotone` (monotonicity of
   `weightSum q ^ 2 * |deriv g| / (weightSum p ^ 2 * |deriv f|)`), `thm1NC_sufficient`
   (second-order sufficient condition under `C²` regularity and positive derivative), and the
   combined characterization `thm1NC`.
2. **Local comparison for power-weight families**:
   `corLCp_necessary_params` (proportionality `mu i = gamma * lam i` and constant exponent shift
   `beta i = alpha i + delta`), `corLCp_necessary_monotone`, `corLCp_sufficient`, and `corLCp`.
3. **Local comparison for generalized power means**:
   `corLCpp_necessary` (`a ≤ b + 2 * delta`), `corLCpp_sufficient` (`a < b + 2 * delta`),
   `corLCpp`, the counterexamples `corLCpp_literal_counterexample` and
   `corLCpp_literal_counterexample_identical` to the source misprint, and the 3-variable witness
   `localComparison_not_globalComparison_witness` separating local and global comparability on
   `(0, ∞)`.

## Main declarations

* `Papers.arxiv_2112_11871.thm1NC_necessary_weights`
* `Papers.arxiv_2112_11871.thm1NC_necessary_monotone`
* `Papers.arxiv_2112_11871.thm1NC_sufficient`
* `Papers.arxiv_2112_11871.thm1NC`
* `Papers.arxiv_2112_11871.corLCp_necessary_params`
* `Papers.arxiv_2112_11871.corLCp_necessary_monotone`
* `Papers.arxiv_2112_11871.corLCp_sufficient`
* `Papers.arxiv_2112_11871.corLCp`
* `Papers.arxiv_2112_11871.corLCpp_necessary`
* `Papers.arxiv_2112_11871.corLCpp_sufficient`
* `Papers.arxiv_2112_11871.corLCpp`
* `Papers.arxiv_2112_11871.corLCpp_literal_counterexample`
* `Papers.arxiv_2112_11871.corLCpp_literal_counterexample_identical`
* `Papers.arxiv_2112_11871.localComparison_not_globalComparison_witness`

## Source correspondence

* `main.tex` (`arXiv:2112.11871v2`, Section 2):
  * `\Thm{1NC}`: `thm1NC_necessary_weights`, `thm1NC_necessary_monotone`, `thm1NC_sufficient`,
    `thm1NC`.
  * `\Cor{LCp}`: `corLCp_necessary_params`, `corLCp_necessary_monotone`, `corLCp_sufficient`,
    `corLCp`.
  * `\Cor{LCpp}`: `corLCpp_necessary`, `corLCpp_sufficient`, `corLCpp`,
    `corLCpp_literal_counterexample`, `corLCpp_literal_counterexample_identical`.

## Formalization Notes

* In `main.tex` (`arXiv:2112.11871v2`, Section 2, Corollary 2 /
  `\Cor{LCpp}`), the necessity clause contains the typographical misprint
  "If $A_{f,p}$ is locally smaller than $A_{f,p}$" (comparing `A_{f,p}` with itself rather than
  with `A_{g,q}`), while the proof uses `\Cor{LCp}` applied to `(A_{f,p}, A_{g,q})`.
  `corLCpp_literal_counterexample` and `corLCpp_literal_counterexample_identical` prove that the
  literal statement with `A_{f,p}` on both sides is false (witnessed on `Set.Ioo 1 2` with `n = 2`,
  `a = 2`, `b = 0`, `lam = mu = fun _ ↦ 1`, `alpha = beta = fun _ ↦ 0`), and `corLCpp_necessary`
  / `corLCpp` formalize the repaired statement comparing `A_{f,p}` with `A_{g,q}`.
-/

@[expose] public section

open Filter Function PaperLib Set
open scoped Matrix Topology

namespace Papers.arxiv_2112_11871

/-! ### 1. Private Helpers for Local Comparison -/

private lemma isMeanOn_genBajraktarevicMean {I : Set ℝ} (hI : Real.IsOpenInterval I)
    {f : ℝ → ℝ} (hf : DifferentiableOn ℝ f I) (hf' : ∀ x ∈ I, deriv f x ≠ 0)
    {n : ℕ} (hn : 0 < n) {p : Fin n → ℝ → ℝ} (hp_pos : ∀ i, ∀ x ∈ I, 0 < p i x) :
    Real.IsMeanOn I n (genBajraktarevicMean I f p) :=
  (genBajraktarevicMean_strictMean hI hf.continuousOn
    (hI.strictMonoOn_or_strictAntiOn hf hf') hn hp_pos).isMeanOn

private lemma exists_sign_abs_deriv_div {I : Set ℝ} (hI : Real.IsOpenInterval I)
    {f g : ℝ → ℝ} (hf : DifferentiableOn ℝ f I) (hf' : ∀ x ∈ I, deriv f x ≠ 0)
    (hg : DifferentiableOn ℝ g I) (hg' : ∀ x ∈ I, deriv g x ≠ 0) :
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
      ∀ x ∈ I, |deriv g x| / |deriv f x| = ε * (deriv g x / deriv f x) := by
  rcases hI.deriv_pos_or_neg hf hf' with hf_pos | hf_neg <;>
    rcases hI.deriv_pos_or_neg hg hg' with hg_pos | hg_neg
  · refine ⟨1, Or.inl rfl, fun x hx ↦ ?_⟩
    rw [abs_of_pos (hg_pos x hx), abs_of_pos (hf_pos x hx), one_mul]
  · refine ⟨-1, Or.inr rfl, fun x hx ↦ ?_⟩
    rw [abs_of_neg (hg_neg x hx), abs_of_pos (hf_pos x hx)]
    ring
  · refine ⟨-1, Or.inr rfl, fun x hx ↦ ?_⟩
    rw [abs_of_pos (hg_pos x hx), abs_of_neg (hf_neg x hx)]
    ring
  · refine ⟨1, Or.inl rfl, fun x hx ↦ ?_⟩
    rw [abs_of_neg (hg_neg x hx), abs_of_neg (hf_neg x hx), one_mul, neg_div_neg_eq]

private lemma differentiableOn_of_contDiffOn_one {I : Set ℝ} {h : ℝ → ℝ}
    (hc : ContDiffOn ℝ 1 h I) : DifferentiableOn ℝ h I :=
  hc.differentiableOn one_ne_zero

private lemma differentiableAt_of_contDiffOn_one {I : Set ℝ} (hI : Real.IsOpenInterval I)
    {h : ℝ → ℝ} (hc : ContDiffOn ℝ 1 h I) {y : ℝ} (hy : y ∈ I) :
    DifferentiableAt ℝ h y :=
  (hc.contDiffAt (hI.isOpen.mem_nhds hy)).differentiableAt one_ne_zero

private lemma differentiableAt_deriv_of_contDiffOn_two {I : Set ℝ} (hI : Real.IsOpenInterval I)
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f I) {y : ℝ} (hy : y ∈ I) :
    DifferentiableAt ℝ (deriv f) y := by
  have hf1 : ContDiffOn ℝ 1 (deriv f) I :=
    (contDiffOn_succ_iff_deriv_of_isOpen hI.isOpen (n := 1)).mp hf |>.2.2
  exact differentiableAt_of_contDiffOn_one hI hf1 hy

private lemma hasDerivAt_ratioFun {I : Set ℝ} (hI : Real.IsOpenInterval I)
    {n : ℕ} (hn : 0 < n) {f g : ℝ → ℝ}
    (hf : DifferentiableOn ℝ f I) (hf' : ∀ x ∈ I, deriv f x ≠ 0)
    (hf'' : ∀ x ∈ I, DifferentiableAt ℝ (deriv f) x)
    (hg : DifferentiableOn ℝ g I) (hg' : ∀ x ∈ I, deriv g x ≠ 0)
    (hg'' : ∀ x ∈ I, DifferentiableAt ℝ (deriv g) x)
    {p q : Fin n → ℝ → ℝ}
    (hp_pos : ∀ i, ∀ x ∈ I, 0 < p i x) (hp_c1 : ∀ i, ContDiffOn ℝ 1 (p i) I)
    (hq_pos : ∀ i, ∀ x ∈ I, 0 < q i x) (hq_c1 : ∀ i, ContDiffOn ℝ 1 (q i) I)
    {y : ℝ} (hy : y ∈ I) :
    let r0 : ℝ → ℝ := fun x ↦ weightSum q x / weightSum p x
    HasDerivAt
      (fun x ↦ weightSum q x ^ 2 * |deriv g x| / (weightSum p x ^ 2 * |deriv f x|))
      (r0 y ^ 2 * (|deriv g y| / |deriv f y|) *
        (2 * deriv r0 y / r0 y + deriv (deriv g) y / deriv g y -
          deriv (deriv f) y / deriv f y)) y := by
  intro r0
  obtain ⟨ε, _, habs⟩ := exists_sign_abs_deriv_div hI hf hf' hg hg'
  have hp_diff : DifferentiableOn ℝ (weightSum p) I :=
    differentiableOn_weightSum fun i ↦ differentiableOn_of_contDiffOn_one (hp_c1 i)
  have hq_diff : DifferentiableOn ℝ (weightSum q) I :=
    differentiableOn_weightSum fun i ↦ differentiableOn_of_contDiffOn_one (hq_c1 i)
  have hp_at : DifferentiableAt ℝ (weightSum p) y :=
    hp_diff.differentiableAt (hI.isOpen.mem_nhds hy)
  have hq_at : DifferentiableAt ℝ (weightSum q) y :=
    hq_diff.differentiableAt (hI.isOpen.mem_nhds hy)
  have hp0_pos : 0 < weightSum p y := weightSum_pos hn fun i ↦ hp_pos i y hy
  have hq0_pos : 0 < weightSum q y := weightSum_pos hn fun i ↦ hq_pos i y hy
  have hr0_pos : 0 < r0 y := div_pos hq0_pos hp0_pos
  have hr0_at : DifferentiableAt ℝ r0 y := hq_at.div hp_at hp0_pos.ne'
  have hderiv_at : HasDerivAt
      (fun x ↦ ε * (r0 x ^ 2 * (deriv g x / deriv f x)))
      (ε * ((2 * r0 y ^ 1 * deriv r0 y) * (deriv g y / deriv f y) +
        r0 y ^ 2 * ((deriv (deriv g) y * deriv f y - deriv g y * deriv (deriv f) y) /
          deriv f y ^ 2))) y :=
    ((hr0_at.hasDerivAt.pow 2).mul
      ((hg'' y hy).hasDerivAt.div (hf'' y hy).hasDerivAt (hf' y hy))).const_mul ε
  have hev : (fun x ↦ weightSum q x ^ 2 * |deriv g x| / (weightSum p x ^ 2 * |deriv f x|)) =ᶠ[𝓝 y]
      fun x ↦ ε * (r0 x ^ 2 * (deriv g x / deriv f x)) := by
    refine eventually_of_mem (hI.isOpen.mem_nhds hy) fun x hx ↦ ?_
    dsimp only
    have hdiv : weightSum q x ^ 2 * |deriv g x| / (weightSum p x ^ 2 * |deriv f x|) =
        r0 x ^ 2 * (|deriv g x| / |deriv f x|) := by
      simp only [r0]
      ring
    rw [hdiv, habs x hx]
    ring
  have hval : ε * ((2 * r0 y ^ 1 * deriv r0 y) * (deriv g y / deriv f y) +
      r0 y ^ 2 * ((deriv (deriv g) y * deriv f y - deriv g y * deriv (deriv f) y) /
        deriv f y ^ 2)) =
      r0 y ^ 2 * (|deriv g y| / |deriv f y|) *
        (2 * deriv r0 y / r0 y + deriv (deriv g) y / deriv g y -
          deriv (deriv f) y / deriv f y) := by
    rw [habs y hy]
    field_simp [hr0_pos.ne', hf' y hy, hg' y hy]
    ring
  exact hval ▸ hderiv_at.congr_of_eventuallyEq hev

private lemma fderiv_two_diff_eq {I : Set ℝ} (hI : Real.IsOpenInterval I)
    {n : ℕ} (hn : 2 ≤ n) {f g : ℝ → ℝ}
    (hf : DifferentiableOn ℝ f I) (hf' : ∀ x ∈ I, deriv f x ≠ 0)
    (hf'' : ∀ x ∈ I, DifferentiableAt ℝ (deriv f) x)
    (hg : DifferentiableOn ℝ g I) (hg' : ∀ x ∈ I, deriv g x ≠ 0)
    (hg'' : ∀ x ∈ I, DifferentiableAt ℝ (deriv g) x)
    {p q : Fin n → ℝ → ℝ}
    (hp_pos : ∀ i, ∀ x ∈ I, 0 < p i x) (hp_c1 : ∀ i, ContDiffOn ℝ 1 (p i) I)
    (hq_pos : ∀ i, ∀ x ∈ I, 0 < q i x) (hq_c1 : ∀ i, ContDiffOn ℝ 1 (q i) I)
    (hw : ∀ i : Fin n, ∀ x ∈ I, p i x / weightSum p x = q i x / weightSum q x)
    {y : ℝ} (hy : y ∈ I) (i j : Fin (n - 1)) :
    let r0 : ℝ → ℝ := fun x ↦ weightSum q x / weightSum p x
    let emb : Fin (n - 1) → Fin n := Fin.castLE (Nat.sub_le n 1)
    fderiv ℝ (fderiv ℝ (genBajraktarevicMean I g q)) (fun _ ↦ y)
        (Pi.single (emb i) 1) (Pi.single (emb j) 1) -
      fderiv ℝ (fderiv ℝ (genBajraktarevicMean I f p)) (fun _ ↦ y)
        (Pi.single (emb i) 1) (Pi.single (emb j) 1) =
      (2 * deriv r0 y / r0 y + deriv (deriv g) y / deriv g y - deriv (deriv f) y / deriv f y) *
        (p (emb i) y * ((if i = j then ∑ k : Fin n, p k y else 0) - p (emb j) y)) /
        (∑ k : Fin n, p k y) ^ 2 := by
  intro r0 emb
  have hn0 : 0 < n := by omega
  have hp0_pos : 0 < weightSum p y := weightSum_pos hn0 fun k ↦ hp_pos k y hy
  have hq0_pos : 0 < weightSum q y := weightSum_pos hn0 fun k ↦ hq_pos k y hy
  have hr0_pos : 0 < r0 y := div_pos hq0_pos hp0_pos
  have hq_eq : ∀ k : Fin n, ∀ x ∈ I, q k x = r0 x * p k x := by
    intro k x hx
    have hpx : 0 < weightSum p x := weightSum_pos hn0 fun m ↦ hp_pos m x hx
    have hqx : 0 < weightSum q x := weightSum_pos hn0 fun m ↦ hq_pos m x hx
    have hwk := hw k x hx
    simp only [r0]
    field_simp [hpx.ne', hqx.ne'] at hwk ⊢
    linarith
  have hp_diff : DifferentiableOn ℝ (weightSum p) I :=
    differentiableOn_weightSum fun k ↦ differentiableOn_of_contDiffOn_one (hp_c1 k)
  have hq_diff : DifferentiableOn ℝ (weightSum q) I :=
    differentiableOn_weightSum fun k ↦ differentiableOn_of_contDiffOn_one (hq_c1 k)
  have hr0_at : DifferentiableAt ℝ r0 y :=
    (hq_diff.differentiableAt (hI.isOpen.mem_nhds hy)).div
      (hp_diff.differentiableAt (hI.isOpen.mem_nhds hy)) hp0_pos.ne'
  have hq_deriv_eq : ∀ k : Fin n,
      deriv (q k) y = deriv r0 y * p k y + r0 y * deriv (p k) y := by
    intro k
    have hpk_at := differentiableAt_of_contDiffOn_one hI (hp_c1 k) hy
    have hmul := hr0_at.hasDerivAt.mul hpk_at.hasDerivAt
    have hev : q k =ᶠ[𝓝 y] fun x ↦ r0 x * p k x :=
      eventually_of_mem (hI.isOpen.mem_nhds hy) fun x hx ↦ hq_eq k x hx
    exact (hmul.congr_of_eventuallyEq hev).deriv
  have hq0_eq : weightSum q y = r0 y * weightSum p y := by
    simp only [r0]
    field_simp [hp0_pos.ne']
  have hf_hess := Real.fderiv_two_bajraktarevicMean_diag_single
    hI hf hf' hf'' hp_pos hp_c1 hy (emb i) (emb j)
  have hg_hess := Real.fderiv_two_bajraktarevicMean_diag_single
    hI hg hg' hg'' hq_pos hq_c1 hy (emb i) (emb j)
  change fderiv ℝ (fderiv ℝ (Real.bajraktarevicMean I g q)) (fun _ ↦ y)
      (Pi.single (emb i) 1) (Pi.single (emb j) 1) -
    fderiv ℝ (fderiv ℝ (Real.bajraktarevicMean I f p)) (fun _ ↦ y)
      (Pi.single (emb i) 1) (Pi.single (emb j) 1) = _
  rw [hg_hess, hf_hess]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, ← weightSum_apply]
    rw [hq_eq (emb i) y hy, hq_deriv_eq (emb i), hq0_eq]
    field_simp [hp0_pos.ne', hr0_pos.ne', hf' y hy, hg' y hy]
    ring
  · have hij' : emb i ≠ emb j := fun h ↦ hij (Fin.castLE_injective _ h)
    simp only [hij, hij', ↓reduceIte, ← weightSum_apply]
    rw [hq_eq (emb i) y hy, hq_eq (emb j) y hy,
      hq_deriv_eq (emb i), hq_deriv_eq (emb j), hq0_eq]
    field_simp [hp0_pos.ne', hr0_pos.ne', hf' y hy, hg' y hy]
    ring

/-! ### 2. Local Comparison of Generalized Bajraktarević Means -/

/-- First-order necessary condition for local comparison of generalized Bajraktarević means: if
`A_{f,p}` is locally smaller than `A_{g,q}` on `I` (with `2 ≤ n`), then their normalized weights
`p i x / weightSum p x` and `q i x / weightSum q x` coincide at every `x ∈ I`. -/
theorem thm1NC_necessary_weights {I : Set ℝ} (hI : Real.IsOpenInterval I)
    {n : ℕ} (hn : 2 ≤ n) {f g : ℝ → ℝ}
    (hf : DifferentiableOn ℝ f I) (hf' : ∀ x ∈ I, deriv f x ≠ 0)
    (hg : DifferentiableOn ℝ g I) (hg' : ∀ x ∈ I, deriv g x ≠ 0)
    {p q : Fin n → ℝ → ℝ}
    (hp_pos : ∀ i, ∀ x ∈ I, 0 < p i x) (hp_cont : ∀ i, ContinuousOn (p i) I)
    (hq_pos : ∀ i, ∀ x ∈ I, 0 < q i x) (hq_cont : ∀ i, ContinuousOn (q i) I)
    (hloc : IsLocallySmaller I f p g q) :
    ∀ i : Fin n, ∀ x ∈ I, p i x / weightSum p x = q i x / weightSum q x := by
  have hn0 : 0 < n := by omega
  have hM := isMeanOn_genBajraktarevicMean hI hf hf' hn0 hp_pos
  have hN := isMeanOn_genBajraktarevicMean hI hg hg' hn0 hq_pos
  have hMd : ∀ i : Fin n, ∀ y ∈ I,
      DifferentiableAt ℝ (fun t ↦ genBajraktarevicMean I f p (Function.update (fun _ ↦ y) i t)) y :=
    fun i y hy ↦ (lemDB_part1 hI hf hf' hp_pos i (hp_cont i) hy).differentiableAt
  have hNd : ∀ i : Fin n, ∀ y ∈ I,
      DifferentiableAt ℝ (fun t ↦ genBajraktarevicMean I g q (Function.update (fun _ ↦ y) i t)) y :=
    fun i y hy ↦ (lemDB_part1 hI hg hg' hq_pos i (hq_cont i) hy).differentiableAt
  intro i x hx
  have h1 := (lemDB_part1 hI hf hf' hp_pos i (hp_cont i) hx).deriv
  have h2 := (lemDB_part1 hI hg hg' hq_pos i (hq_cont i) hx).deriv
  have h3 := thmPZ17_firstOrder hM hN hloc hMd hNd i hx
  exact h1.symm.trans (h3.trans h2)

/-- Second-order necessary condition for local comparison of generalized Bajraktarević means:
under twice differentiability of `f, g` and `C¹` regularity of `p, q`, local comparability
`IsLocallySmaller I f p g q` implies that
`weightSum q ^ 2 * |deriv g| / (weightSum p ^ 2 * |deriv f|)` is monotone nondecreasing on `I`. -/
theorem thm1NC_necessary_monotone {I : Set ℝ} (hI : Real.IsOpenInterval I)
    {n : ℕ} (hn : 2 ≤ n) {f g : ℝ → ℝ}
    (hf : DifferentiableOn ℝ f I) (hf' : ∀ x ∈ I, deriv f x ≠ 0)
    (hf'' : ∀ x ∈ I, DifferentiableAt ℝ (deriv f) x)
    (hg : DifferentiableOn ℝ g I) (hg' : ∀ x ∈ I, deriv g x ≠ 0)
    (hg'' : ∀ x ∈ I, DifferentiableAt ℝ (deriv g) x)
    {p q : Fin n → ℝ → ℝ}
    (hp_pos : ∀ i, ∀ x ∈ I, 0 < p i x) (hp_c1 : ∀ i, ContDiffOn ℝ 1 (p i) I)
    (hq_pos : ∀ i, ∀ x ∈ I, 0 < q i x) (hq_c1 : ∀ i, ContDiffOn ℝ 1 (q i) I)
    (hloc : IsLocallySmaller I f p g q) :
    MonotoneOn
      (fun x ↦ weightSum q x ^ 2 * |deriv g x| / (weightSum p x ^ 2 * |deriv f x|)) I := by
  have hn0 : 0 < n := by omega
  have hw := thm1NC_necessary_weights hI hn hf hf' hg hg'
    hp_pos (fun i ↦ (hp_c1 i).continuousOn) hq_pos (fun i ↦ (hq_c1 i).continuousOn) hloc
  have hM := isMeanOn_genBajraktarevicMean hI hf hf' hn0 hp_pos
  have hN := isMeanOn_genBajraktarevicMean hI hg hg' hn0 hq_pos
  have hM2 : ∀ y ∈ I,
      (∀ᶠ x in 𝓝 (fun _ : Fin n ↦ y), DifferentiableAt ℝ (genBajraktarevicMean I f p) x) ∧
        DifferentiableAt ℝ (fderiv ℝ (genBajraktarevicMean I f p)) (fun _ : Fin n ↦ y) :=
    fun y hy ↦ Real.twiceFDerivAt_bajraktarevicMean_diag hI hf hf' hf'' hn0 hp_pos hp_c1 hy
  have hN2 : ∀ y ∈ I,
      (∀ᶠ x in 𝓝 (fun _ : Fin n ↦ y), DifferentiableAt ℝ (genBajraktarevicMean I g q) x) ∧
        DifferentiableAt ℝ (fderiv ℝ (genBajraktarevicMean I g q)) (fun _ : Fin n ↦ y) :=
    fun y hy ↦ Real.twiceFDerivAt_bajraktarevicMean_diag hI hg hg' hg'' hn0 hq_pos hq_c1 hy
  let F : ℝ → ℝ := fun x ↦ weightSum q x ^ 2 * |deriv g x| / (weightSum p x ^ 2 * |deriv f x|)
  have hF_deriv : ∀ y ∈ I, ∃ d : ℝ, HasDerivAt F d y ∧ 0 ≤ d := by
    intro y hy
    let r0 : ℝ → ℝ := fun x ↦ weightSum q x / weightSum p x
    have hhd := hasDerivAt_ratioFun hI hn0 hf hf' hf'' hg hg' hg''
      hp_pos hp_c1 hq_pos hq_c1 hy
    refine ⟨_, hhd, ?_⟩
    have hpsd := thmPZ17_secondOrder_necessary hM hN hloc
      (fun z hz ↦ (hM2 z hz).1) (fun z hz ↦ (hM2 z hz).2)
      (fun z hz ↦ (hN2 z hz).1) (fun z hz ↦ (hN2 z hz).2) hy
    let i₀ : Fin (n - 1) := ⟨0, by omega⟩
    have hdiag : (0 : ℝ) ≤ _ := hpsd.diag_nonneg (i := i₀)
    have hhess := fderiv_two_diff_eq hI hn hf hf' hf'' hg hg' hg''
      hp_pos hp_c1 hq_pos hq_c1 hw hy i₀ i₀
    simp only [↓reduceIte, ← weightSum_apply] at hhess
    have hdiag_le : 0 ≤ (2 * deriv r0 y / r0 y + deriv (deriv g) y / deriv g y -
        deriv (deriv f) y / deriv f y) *
        (p ⟨0, by omega⟩ y * (weightSum p y - p ⟨0, by omega⟩ y)) /
        weightSum p y ^ 2 :=
      hdiag.trans_eq hhess
    have hp0_pos : 0 < weightSum p y := weightSum_pos hn0 fun k ↦ hp_pos k y hy
    have hq0_pos : 0 < weightSum q y := weightSum_pos hn0 fun k ↦ hq_pos k y hy
    have hr0_pos : 0 < r0 y := div_pos hq0_pos hp0_pos
    have hsub_pos : 0 < weightSum p y - p ⟨0, by omega⟩ y := by
      have h1_ne : (⟨1, by omega⟩ : Fin n) ≠ ⟨0, by omega⟩ := by
        intro h
        have hv : (1 : ℕ) = 0 := congrArg Fin.val h
        omega
      have hsplit := (Finset.add_sum_erase Finset.univ (fun k ↦ p k y)
        (Finset.mem_univ (⟨0, by omega⟩ : Fin n))).symm
      have hle : p ⟨1, by omega⟩ y ≤ ∑ k ∈ Finset.univ.erase ⟨0, by omega⟩, p k y :=
        Finset.single_le_sum (fun k _ ↦ (hp_pos k y hy).le)
          (Finset.mem_erase.mpr ⟨h1_ne, Finset.mem_univ _⟩)
      have hp1_pos : 0 < p ⟨1, by omega⟩ y := hp_pos ⟨1, by omega⟩ y hy
      rw [weightSum_apply]
      linarith
    have hfac_pos : 0 < p ⟨0, by omega⟩ y * (weightSum p y - p ⟨0, by omega⟩ y) /
        weightSum p y ^ 2 :=
      div_pos (mul_pos (hp_pos ⟨0, by omega⟩ y hy) hsub_pos) (sq_pos_of_pos hp0_pos)
    have hL_nonneg : 0 ≤ 2 * deriv r0 y / r0 y + deriv (deriv g) y / deriv g y -
        deriv (deriv f) y / deriv f y := by
      have hmul : 0 ≤ (2 * deriv r0 y / r0 y + deriv (deriv g) y / deriv g y -
          deriv (deriv f) y / deriv f y) *
          (p ⟨0, by omega⟩ y * (weightSum p y - p ⟨0, by omega⟩ y) /
            weightSum p y ^ 2) := by
        simpa only [mul_div_assoc] using hdiag_le
      exact nonneg_of_mul_nonneg_left hmul hfac_pos
    have hpre_nonneg : 0 ≤ r0 y ^ 2 * (|deriv g y| / |deriv f y|) :=
      mul_nonneg (sq_nonneg _) (div_nonneg (abs_nonneg _) (abs_nonneg _))
    exact mul_nonneg hpre_nonneg hL_nonneg
  have hF_diff : DifferentiableOn ℝ F I :=
    fun y hy ↦ (hF_deriv y hy).choose_spec.1.differentiableAt.differentiableWithinAt
  have hF_nonneg : ∀ y ∈ interior I, 0 ≤ deriv F y := by
    rw [hI.isOpen.interior_eq]
    intro y hy
    obtain ⟨d, hd, hd0⟩ := hF_deriv y hy
    rwa [hd.deriv]
  exact monotoneOn_of_deriv_nonneg hI.convex hF_diff.continuousOn
    (by simpa only [hI.isOpen.interior_eq] using hF_diff) hF_nonneg

/-- Second-order sufficient condition for local comparison of generalized Bajraktarević means:
when `f, g` and `p, q` are `C²` on `I` with nonvanishing `deriv f, deriv g` and positive weights
`p, q`, equality of normalized weights and strict positivity of the derivative of
`weightSum q ^ 2 * |deriv g| / (weightSum p ^ 2 * |deriv f|)` on `I` imply
`IsLocallySmaller I f p g q`. -/
theorem thm1NC_sufficient {I : Set ℝ} (hI : Real.IsOpenInterval I)
    {n : ℕ} (hn : 2 ≤ n) {f g : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f I) (hf' : ∀ x ∈ I, deriv f x ≠ 0)
    (hg : ContDiffOn ℝ 2 g I) (hg' : ∀ x ∈ I, deriv g x ≠ 0)
    {p q : Fin n → ℝ → ℝ}
    (hp_pos : ∀ i, ∀ x ∈ I, 0 < p i x) (hp_c2 : ∀ i, ContDiffOn ℝ 2 (p i) I)
    (hq_pos : ∀ i, ∀ x ∈ I, 0 < q i x) (hq_c2 : ∀ i, ContDiffOn ℝ 2 (q i) I)
    (hw : ∀ i : Fin n, ∀ x ∈ I, p i x / weightSum p x = q i x / weightSum q x)
    (hderiv_pos : ∀ x ∈ I,
      0 < deriv (fun t ↦ weightSum q t ^ 2 * |deriv g t| /
        (weightSum p t ^ 2 * |deriv f t|)) x) :
    IsLocallySmaller I f p g q := by
  have hn0 : 0 < n := by omega
  have hf_diff : DifferentiableOn ℝ f I := hf.differentiableOn (by norm_num)
  have hg_diff : DifferentiableOn ℝ g I := hg.differentiableOn (by norm_num)
  have hf'' : ∀ x ∈ I, DifferentiableAt ℝ (deriv f) x :=
    fun x hx ↦ differentiableAt_deriv_of_contDiffOn_two hI hf hx
  have hg'' : ∀ x ∈ I, DifferentiableAt ℝ (deriv g) x :=
    fun x hx ↦ differentiableAt_deriv_of_contDiffOn_two hI hg hx
  have hp_c1 : ∀ i, ContDiffOn ℝ 1 (p i) I := fun i ↦ (hp_c2 i).of_le (by norm_num)
  have hq_c1 : ∀ i, ContDiffOn ℝ 1 (q i) I := fun i ↦ (hq_c2 i).of_le (by norm_num)
  have hM := isMeanOn_genBajraktarevicMean hI hf_diff hf' hn0 hp_pos
  have hN := isMeanOn_genBajraktarevicMean hI hg_diff hg' hn0 hq_pos
  have hU_open : IsOpen (Set.pi Set.univ fun _ : Fin n ↦ I) :=
    isOpen_set_pi Set.finite_univ fun _ _ ↦ hI.isOpen
  have hMC2 : ∀ y ∈ I, ContDiffAt ℝ 2 (genBajraktarevicMean I f p) (fun _ : Fin n ↦ y) :=
    fun y hy ↦ (lemDB_contDiffOn hI (by norm_num) hf hf' hn0 hp_pos hp_c2).contDiffAt
      (hU_open.mem_nhds fun _ _ ↦ hy)
  have hNC2 : ∀ y ∈ I, ContDiffAt ℝ 2 (genBajraktarevicMean I g q) (fun _ : Fin n ↦ y) :=
    fun y hy ↦ (lemDB_contDiffOn hI (by norm_num) hg hg' hn0 hq_pos hq_c2).contDiffAt
      (hU_open.mem_nhds fun _ _ ↦ hy)
  have hfirst : ∀ i : Fin n, ∀ y ∈ I,
      deriv (fun t ↦ genBajraktarevicMean I f p (Function.update (fun _ ↦ y) i t)) y =
        deriv (fun t ↦ genBajraktarevicMean I g q (Function.update (fun _ ↦ y) i t)) y := by
    intro i y hy
    rw [(lemDB_part1 hI hf_diff hf' hp_pos i (hp_c1 i).continuousOn hy).deriv,
      (lemDB_part1 hI hg_diff hg' hq_pos i (hq_c1 i).continuousOn hy).deriv]
    exact hw i y hy
  have hpos : ∀ y ∈ I, Matrix.PosDef (fun i j : Fin (n - 1) ↦
      fderiv ℝ (fderiv ℝ (genBajraktarevicMean I g q)) (fun _ ↦ y)
        (Pi.single (Fin.castLE (Nat.sub_le n 1) i) 1)
        (Pi.single (Fin.castLE (Nat.sub_le n 1) j) 1) -
      fderiv ℝ (fderiv ℝ (genBajraktarevicMean I f p)) (fun _ ↦ y)
        (Pi.single (Fin.castLE (Nat.sub_le n 1) i) 1)
        (Pi.single (Fin.castLE (Nat.sub_le n 1) j) 1)) := by
    intro y hy
    let r0 : ℝ → ℝ := fun x ↦ weightSum q x / weightSum p x
    have hhd := hasDerivAt_ratioFun hI hn0 hf_diff hf' hf'' hg_diff hg' hg''
      hp_pos hp_c1 hq_pos hq_c1 hy
    have hderiv_y : 0 < r0 y ^ 2 * (|deriv g y| / |deriv f y|) *
        (2 * deriv r0 y / r0 y + deriv (deriv g) y / deriv g y -
          deriv (deriv f) y / deriv f y) := by
      simpa only [hhd.deriv] using hderiv_pos y hy
    have hp0_pos : 0 < weightSum p y := weightSum_pos hn0 fun k ↦ hp_pos k y hy
    have hq0_pos : 0 < weightSum q y := weightSum_pos hn0 fun k ↦ hq_pos k y hy
    have hr0_pos : 0 < r0 y := div_pos hq0_pos hp0_pos
    have hpre_pos : 0 < r0 y ^ 2 * (|deriv g y| / |deriv f y|) :=
      mul_pos (sq_pos_of_pos hr0_pos)
        (div_pos (abs_pos.mpr (hg' y hy)) (abs_pos.mpr (hf' y hy)))
    have hL_pos : 0 < 2 * deriv r0 y / r0 y + deriv (deriv g) y / deriv g y -
        deriv (deriv f) y / deriv f y :=
      pos_of_mul_pos_right hderiv_y hpre_pos.le
    have hmat_eq : (fun i j : Fin (n - 1) ↦
        fderiv ℝ (fderiv ℝ (genBajraktarevicMean I g q)) (fun _ ↦ y)
          (Pi.single (Fin.castLE (Nat.sub_le n 1) i) 1)
          (Pi.single (Fin.castLE (Nat.sub_le n 1) j) 1) -
        fderiv ℝ (fderiv ℝ (genBajraktarevicMean I f p)) (fun _ ↦ y)
          (Pi.single (Fin.castLE (Nat.sub_le n 1) i) 1)
          (Pi.single (Fin.castLE (Nat.sub_le n 1) j) 1)) =
        fun i j : Fin (n - 1) ↦
          (2 * deriv r0 y / r0 y + deriv (deriv g) y / deriv g y -
            deriv (deriv f) y / deriv f y) *
            (p (Fin.castLE (Nat.sub_le n 1) i) y *
              ((if i = j then (∑ k : Fin n, p k y) else 0) -
                p (Fin.castLE (Nat.sub_le n 1) j) y)) /
            (∑ k : Fin n, p k y) ^ 2 := by
      ext i j
      exact fderiv_two_diff_eq hI hn hf_diff hf' hf'' hg_diff hg' hg''
        hp_pos hp_c1 hq_pos hq_c1 hw hy i j
    rw [hmat_eq]
    exact Matrix.posDef_bajraktarevicHessianDiff hn hL_pos fun k ↦ hp_pos k y hy
  exact thmPZ17_sufficient hI hn hM hN hMC2 hNC2 hfirst hpos

/-- Full local comparison theorem for `n`-variable generalized Bajraktarević means (`2 ≤ n`) on a
nonempty open interval `I`, combining first-order necessary, second-order necessary, and
second-order sufficient conditions. -/
theorem thm1NC {I : Set ℝ} (hI : Real.IsOpenInterval I) {n : ℕ} (hn : 2 ≤ n)
    {f g : ℝ → ℝ} (hf' : ∀ x ∈ I, deriv f x ≠ 0) (hg' : ∀ x ∈ I, deriv g x ≠ 0)
    {p q : Fin n → ℝ → ℝ}
    (hp_pos : ∀ i, ∀ x ∈ I, 0 < p i x) (hq_pos : ∀ i, ∀ x ∈ I, 0 < q i x) :
    (DifferentiableOn ℝ f I → DifferentiableOn ℝ g I →
      (∀ i, ContinuousOn (p i) I) → (∀ i, ContinuousOn (q i) I) →
      IsLocallySmaller I f p g q →
      ∀ i : Fin n, ∀ x ∈ I, p i x / weightSum p x = q i x / weightSum q x) ∧
    (DifferentiableOn ℝ f I → (∀ x ∈ I, DifferentiableAt ℝ (deriv f) x) →
      DifferentiableOn ℝ g I → (∀ x ∈ I, DifferentiableAt ℝ (deriv g) x) →
      (∀ i, ContDiffOn ℝ 1 (p i) I) → (∀ i, ContDiffOn ℝ 1 (q i) I) →
      IsLocallySmaller I f p g q →
      MonotoneOn
        (fun x ↦ weightSum q x ^ 2 * |deriv g x| / (weightSum p x ^ 2 * |deriv f x|)) I) ∧
    (ContDiffOn ℝ 2 f I → ContDiffOn ℝ 2 g I →
      (∀ i, ContDiffOn ℝ 2 (p i) I) → (∀ i, ContDiffOn ℝ 2 (q i) I) →
      (∀ i : Fin n, ∀ x ∈ I, p i x / weightSum p x = q i x / weightSum q x) →
      (∀ x ∈ I, 0 < deriv (fun t ↦ weightSum q t ^ 2 * |deriv g t| /
        (weightSum p t ^ 2 * |deriv f t|)) x) →
      IsLocallySmaller I f p g q) :=
  ⟨fun hf hg hp hq hloc ↦
    thm1NC_necessary_weights hI hn hf hf' hg hg' hp_pos hp hq_pos hq hloc,
   fun hf hf'' hg hg'' hp hq hloc ↦
    thm1NC_necessary_monotone hI hn hf hf' hf'' hg hg' hg'' hp_pos hp hq_pos hq hloc,
   fun hf hg hp hq hw hderiv ↦
    thm1NC_sufficient hI hn hf hf' hg hg' hp_pos hp hq_pos hq hw hderiv⟩

/-! ### 3. Local Comparison for Power-Weight Families -/

private lemma exists_lt_mem_isOpenInterval {I : Set ℝ} (hI : Real.IsOpenInterval I) :
    ∃ x₁ x₂ : ℝ, x₁ ∈ I ∧ x₂ ∈ I ∧ x₁ < x₂ := by
  obtain ⟨x₁, hx₁⟩ := hI.nonempty
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hI.isOpen x₁ hx₁
  have hx₂ : x₁ + ε / 2 ∈ I :=
    hball (by rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left,
      abs_of_pos (half_pos hε)]; exact half_lt_self hε)
  exact ⟨x₁, x₁ + ε / 2, hx₁, hx₂, by linarith⟩

private lemma powerWeight_proportional {I : Set ℝ} (hI_pos : I ⊆ Set.Ioi 0)
    {n : ℕ} {lam mu alpha beta : Fin n → ℝ} {gamma delta : ℝ}
    (hrel : ∀ i : Fin n, mu i = gamma * lam i ∧ beta i = alpha i + delta)
    {x : ℝ} (hx : x ∈ I) :
    (∀ i : Fin n, powerWeight mu beta i x =
      (gamma * x ^ delta) * powerWeight lam alpha i x) ∧
    weightSum (powerWeight mu beta) x =
      (gamma * x ^ delta) * weightSum (powerWeight lam alpha) x := by
  have hx_pos : 0 < x := hI_pos hx
  have hterm : ∀ i : Fin n,
      powerWeight mu beta i x = (gamma * x ^ delta) * powerWeight lam alpha i x := by
    intro i
    simp only [powerWeight_apply, (hrel i).1, (hrel i).2, Real.rpow_add hx_pos]
    ring
  refine ⟨hterm, ?_⟩
  simp only [weightSum_apply]
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ hterm i

/-- First-order necessary condition for power-weight generalized Bajraktarević means on an open
subinterval `I ⊆ (0, ∞)`: local comparability implies `mu i = gamma * lam i` and
`beta i = alpha i + delta` for some `gamma > 0` and `delta : ℝ`. -/
theorem corLCp_necessary_params {I : Set ℝ} (hI : Real.IsOpenInterval I)
    (hI_pos : I ⊆ Set.Ioi 0) {n : ℕ} (hn : 2 ≤ n)
    {lam mu : Fin n → ℝ} (hlam : ∀ i, 0 < lam i) (hmu : ∀ i, 0 < mu i)
    (alpha beta : Fin n → ℝ) {f g : ℝ → ℝ}
    (hf : DifferentiableOn ℝ f I) (hf' : ∀ x ∈ I, deriv f x ≠ 0)
    (hg : DifferentiableOn ℝ g I) (hg' : ∀ x ∈ I, deriv g x ≠ 0)
    (hloc : IsLocallySmaller I f (powerWeight lam alpha) g (powerWeight mu beta)) :
    ∃ gamma > 0, ∃ delta : ℝ,
      ∀ i : Fin n, mu i = gamma * lam i ∧ beta i = alpha i + delta := by
  have hw := thm1NC_necessary_weights hI hn hf hf' hg hg'
    (fun i x hx ↦ powerWeight_pos lam alpha i (hlam i) (hI_pos hx))
    (fun i ↦ (contDiffOn_powerWeight lam alpha i hI_pos (ℓ := 0)).continuousOn)
    (fun i x hx ↦ powerWeight_pos mu beta i (hmu i) (hI_pos hx))
    (fun i ↦ (contDiffOn_powerWeight mu beta i hI_pos (ℓ := 0)).continuousOn) hloc
  obtain ⟨x₁, x₂, hx₁, hx₂, hx₁₂⟩ := exists_lt_mem_isOpenInterval hI
  have hx₁_pos : 0 < x₁ := hI_pos hx₁
  have hx₂_pos : 0 < x₂ := hI_pos hx₂
  let i₀ : Fin n := ⟨0, by omega⟩
  have hratio : ∀ i : Fin n, ∀ x ∈ I,
      (lam i * x ^ alpha i) / (lam i₀ * x ^ alpha i₀) =
        (mu i * x ^ beta i) / (mu i₀ * x ^ beta i₀) := by
    intro i x hx
    have hwi := hw i x hx
    have hwi₀ := hw i₀ x hx
    have hpx : 0 < weightSum (powerWeight lam alpha) x :=
      weightSum_pos (by omega) fun k ↦ powerWeight_pos lam alpha k (hlam k) (hI_pos hx)
    have hqx : 0 < weightSum (powerWeight mu beta) x :=
      weightSum_pos (by omega) fun k ↦ powerWeight_pos mu beta k (hmu k) (hI_pos hx)
    simp only [powerWeight_apply] at hwi hwi₀
    have hpi₀_pos : 0 < lam i₀ * x ^ alpha i₀ :=
      mul_pos (hlam i₀) (Real.rpow_pos_of_pos (hI_pos hx) (alpha i₀))
    have hqi₀_pos : 0 < mu i₀ * x ^ beta i₀ :=
      mul_pos (hmu i₀) (Real.rpow_pos_of_pos (hI_pos hx) (beta i₀))
    have h1 : lam i * x ^ alpha i * weightSum (powerWeight mu beta) x =
        mu i * x ^ beta i * weightSum (powerWeight lam alpha) x :=
      (div_eq_div_iff hpx.ne' hqx.ne').mp hwi
    have h2 : lam i₀ * x ^ alpha i₀ * weightSum (powerWeight mu beta) x =
        mu i₀ * x ^ beta i₀ * weightSum (powerWeight lam alpha) x :=
      (div_eq_div_iff hpx.ne' hqx.ne').mp hwi₀
    rw [div_eq_div_iff hpi₀_pos.ne' hqi₀_pos.ne']
    apply mul_right_cancel₀ hqx.ne'
    calc lam i * x ^ alpha i * (mu i₀ * x ^ beta i₀) * weightSum (powerWeight mu beta) x
        = (lam i * x ^ alpha i * weightSum (powerWeight mu beta) x) *
            (mu i₀ * x ^ beta i₀) := by ring
      _ = (mu i * x ^ beta i * weightSum (powerWeight lam alpha) x) *
            (mu i₀ * x ^ beta i₀) := by rw [h1]
      _ = mu i * x ^ beta i * (mu i₀ * x ^ beta i₀ * weightSum (powerWeight lam alpha) x) := by
          ring
      _ = mu i * x ^ beta i * (lam i₀ * x ^ alpha i₀ * weightSum (powerWeight mu beta) x) := by
          rw [← h2]
      _ = mu i * x ^ beta i * (lam i₀ * x ^ alpha i₀) * weightSum (powerWeight mu beta) x := by
          ring
  have hlog_eq : ∀ i : Fin n, ∀ x ∈ I,
      Real.log (lam i) + alpha i * Real.log x - Real.log (lam i₀) - alpha i₀ * Real.log x =
        Real.log (mu i) + beta i * Real.log x - Real.log (mu i₀) - beta i₀ * Real.log x := by
    intro i x hx
    have hx_pos : 0 < x := hI_pos hx
    have h1 := congrArg Real.log (hratio i x hx)
    rw [Real.log_div (mul_pos (hlam i) (Real.rpow_pos_of_pos hx_pos _)).ne'
        (mul_pos (hlam i₀) (Real.rpow_pos_of_pos hx_pos _)).ne',
      Real.log_div (mul_pos (hmu i) (Real.rpow_pos_of_pos hx_pos _)).ne'
        (mul_pos (hmu i₀) (Real.rpow_pos_of_pos hx_pos _)).ne',
      Real.log_mul (hlam i).ne' (Real.rpow_pos_of_pos hx_pos _).ne',
      Real.log_mul (hlam i₀).ne' (Real.rpow_pos_of_pos hx_pos _).ne',
      Real.log_mul (hmu i).ne' (Real.rpow_pos_of_pos hx_pos _).ne',
      Real.log_mul (hmu i₀).ne' (Real.rpow_pos_of_pos hx_pos _).ne',
      Real.log_rpow hx_pos (alpha i), Real.log_rpow hx_pos (alpha i₀),
      Real.log_rpow hx_pos (beta i), Real.log_rpow hx_pos (beta i₀)] at h1
    linarith
  have hdelta : ∀ i : Fin n, beta i = alpha i + (beta i₀ - alpha i₀) := by
    intro i
    have h1 := hlog_eq i x₁ hx₁
    have h2 := hlog_eq i x₂ hx₂
    have hlog_lt : Real.log x₁ < Real.log x₂ := Real.log_lt_log hx₁_pos hx₁₂
    have hmul : (alpha i - alpha i₀) * (Real.log x₂ - Real.log x₁) =
        (beta i - beta i₀) * (Real.log x₂ - Real.log x₁) := by
      linarith
    have hsub : alpha i - alpha i₀ = beta i - beta i₀ :=
      mul_right_cancel₀ (sub_ne_zero.mpr hlog_lt.ne') hmul
    linarith
  refine ⟨mu i₀ / lam i₀, div_pos (hmu i₀) (hlam i₀), beta i₀ - alpha i₀, fun i ↦ ?_⟩
  refine ⟨?_, hdelta i⟩
  let d : ℝ := beta i₀ - alpha i₀
  have hd_i : beta i = alpha i + d := hdelta i
  have hd_i0 : beta i₀ = alpha i₀ + d := hdelta i₀
  have hr := hratio i x₁ hx₁
  rw [hd_i, hd_i0, Real.rpow_add hx₁_pos (alpha i),
    Real.rpow_add hx₁_pos (alpha i₀)] at hr
  have ha1 : x₁ ^ alpha i ≠ 0 := (Real.rpow_pos_of_pos hx₁_pos _).ne'
  have ha0 : x₁ ^ alpha i₀ ≠ 0 := (Real.rpow_pos_of_pos hx₁_pos _).ne'
  have hd1 : x₁ ^ d ≠ 0 := (Real.rpow_pos_of_pos hx₁_pos _).ne'
  have hpi₀_pos : 0 < lam i₀ * x₁ ^ alpha i₀ :=
    mul_pos (hlam i₀) (Real.rpow_pos_of_pos hx₁_pos _)
  have hqi₀_pos : 0 < mu i₀ * (x₁ ^ alpha i₀ * x₁ ^ d) :=
    mul_pos (hmu i₀) (mul_pos (Real.rpow_pos_of_pos hx₁_pos _) (Real.rpow_pos_of_pos hx₁_pos _))
  rw [div_eq_div_iff hpi₀_pos.ne' hqi₀_pos.ne'] at hr
  have hmul_eq : lam i * mu i₀ * (x₁ ^ alpha i * x₁ ^ alpha i₀ * x₁ ^ d) =
      mu i * lam i₀ * (x₁ ^ alpha i * x₁ ^ alpha i₀ * x₁ ^ d) := by
    calc lam i * mu i₀ * (x₁ ^ alpha i * x₁ ^ alpha i₀ * x₁ ^ d)
        = lam i * x₁ ^ alpha i * (mu i₀ * (x₁ ^ alpha i₀ * x₁ ^ d)) := by ring
      _ = mu i * (x₁ ^ alpha i * x₁ ^ d) * (lam i₀ * x₁ ^ alpha i₀) := hr
      _ = mu i * lam i₀ * (x₁ ^ alpha i * x₁ ^ alpha i₀ * x₁ ^ d) := by ring
  have hprod_ne : x₁ ^ alpha i * x₁ ^ alpha i₀ * x₁ ^ d ≠ 0 :=
    mul_ne_zero (mul_ne_zero ha1 ha0) hd1
  have hlm : lam i * mu i₀ = mu i * lam i₀ := mul_right_cancel₀ hprod_ne hmul_eq
  rw [div_mul_eq_mul_div, eq_div_iff (hlam i₀).ne']
  linarith

/-- Second-order necessary condition for power-weight generalized Bajraktarević means on an open
subinterval `I ⊆ (0, ∞)`: under twice differentiability of `f, g` and the parameter relations
`mu i = gamma * lam i`, `beta i = alpha i + delta` (`gamma > 0`), local comparability implies that
`x ↦ x ^ (2 * delta) * (|deriv g x| / |deriv f x|)` is monotone nondecreasing on `I`. -/
theorem corLCp_necessary_monotone {I : Set ℝ} (hI : Real.IsOpenInterval I)
    (hI_pos : I ⊆ Set.Ioi 0) {n : ℕ} (hn : 2 ≤ n)
    {lam mu : Fin n → ℝ} (hlam : ∀ i, 0 < lam i) (hmu : ∀ i, 0 < mu i)
    (alpha beta : Fin n → ℝ) {f g : ℝ → ℝ}
    (hf : DifferentiableOn ℝ f I) (hf' : ∀ x ∈ I, deriv f x ≠ 0)
    (hf'' : ∀ x ∈ I, DifferentiableAt ℝ (deriv f) x)
    (hg : DifferentiableOn ℝ g I) (hg' : ∀ x ∈ I, deriv g x ≠ 0)
    (hg'' : ∀ x ∈ I, DifferentiableAt ℝ (deriv g) x)
    {gamma delta : ℝ} (hgamma : 0 < gamma)
    (hrel : ∀ i : Fin n, mu i = gamma * lam i ∧ beta i = alpha i + delta)
    (hloc : IsLocallySmaller I f (powerWeight lam alpha) g (powerWeight mu beta)) :
    MonotoneOn (fun x ↦ x ^ (2 * delta) * (|deriv g x| / |deriv f x|)) I := by
  have hmono := thm1NC_necessary_monotone hI hn hf hf' hf'' hg hg' hg''
    (fun i x hx ↦ powerWeight_pos lam alpha i (hlam i) (hI_pos hx))
    (fun i ↦ contDiffOn_powerWeight lam alpha i hI_pos)
    (fun i x hx ↦ powerWeight_pos mu beta i (hmu i) (hI_pos hx))
    (fun i ↦ contDiffOn_powerWeight mu beta i hI_pos) hloc
  have hid : ∀ x ∈ I,
      weightSum (powerWeight mu beta) x ^ 2 * |deriv g x| /
        (weightSum (powerWeight lam alpha) x ^ 2 * |deriv f x|) =
      gamma ^ 2 * (x ^ (2 * delta) * (|deriv g x| / |deriv f x|)) := by
    intro x hx
    have hW := (powerWeight_proportional hI_pos hrel hx).2
    have hWp : weightSum (powerWeight lam alpha) x ≠ 0 :=
      (weightSum_pos (by omega) fun i ↦
        powerWeight_pos lam alpha i (hlam i) (hI_pos hx)).ne'
    have hrp : (x ^ delta) ^ 2 = x ^ (2 * delta) := by
      rw [← Real.rpow_natCast (x ^ delta) 2, ← Real.rpow_mul (hI_pos hx).le]
      congr 1
      ring
    rw [hW, ← hrp]
    field_simp [hWp]
  intro x hx y hy hxy
  have hle := hmono hx hy hxy
  dsimp only at hle ⊢
  rw [hid x hx, hid y hy] at hle
  exact le_of_mul_le_mul_left hle (sq_pos_of_pos hgamma)

/-- Second-order sufficient condition for power-weight generalized Bajraktarević means on an open
subinterval `I ⊆ (0, ∞)`: under `C²` regularity of `f, g`, the parameter relations
`mu i = gamma * lam i`, `beta i = alpha i + delta` (`gamma > 0`), and strict positivity of the
derivative of `t ↦ t ^ (2 * delta) * (|deriv g t| / |deriv f t|)` on `I`,
`IsLocallySmaller I f (powerWeight lam alpha) g (powerWeight mu beta)` holds. -/
theorem corLCp_sufficient {I : Set ℝ} (hI : Real.IsOpenInterval I)
    (hI_pos : I ⊆ Set.Ioi 0) {n : ℕ} (hn : 2 ≤ n)
    {lam mu : Fin n → ℝ} (hlam : ∀ i, 0 < lam i) (hmu : ∀ i, 0 < mu i)
    (alpha beta : Fin n → ℝ) {f g : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f I) (hf' : ∀ x ∈ I, deriv f x ≠ 0)
    (hg : ContDiffOn ℝ 2 g I) (hg' : ∀ x ∈ I, deriv g x ≠ 0)
    {gamma delta : ℝ} (hgamma : 0 < gamma)
    (hrel : ∀ i : Fin n, mu i = gamma * lam i ∧ beta i = alpha i + delta)
    (hderiv_pos : ∀ x ∈ I,
      0 < deriv (fun t ↦ t ^ (2 * delta) * (|deriv g t| / |deriv f t|)) x) :
    IsLocallySmaller I f (powerWeight lam alpha) g (powerWeight mu beta) := by
  have hw : ∀ i : Fin n, ∀ x ∈ I,
      powerWeight lam alpha i x / weightSum (powerWeight lam alpha) x =
        powerWeight mu beta i x / weightSum (powerWeight mu beta) x := by
    intro i x hx
    obtain ⟨hterm, hW⟩ := powerWeight_proportional hI_pos hrel hx
    have hWp : weightSum (powerWeight lam alpha) x ≠ 0 :=
      (weightSum_pos (by omega) fun k ↦
        powerWeight_pos lam alpha k (hlam k) (hI_pos hx)).ne'
    have hxd : x ^ delta ≠ 0 := (Real.rpow_pos_of_pos (hI_pos hx) delta).ne'
    rw [hterm i, hW]
    field_simp [hWp, hgamma.ne', hxd]
  have hderiv' : ∀ x ∈ I,
      0 < deriv (fun t ↦ weightSum (powerWeight mu beta) t ^ 2 * |deriv g t| /
        (weightSum (powerWeight lam alpha) t ^ 2 * |deriv f t|)) x := by
    intro x hx
    obtain ⟨ε, _, habs⟩ := exists_sign_abs_deriv_div hI
      (hf.differentiableOn (by norm_num)) hf' (hg.differentiableOn (by norm_num)) hg'
    have hf'' := differentiableAt_deriv_of_contDiffOn_two hI hf hx
    have hg'' := differentiableAt_deriv_of_contDiffOn_two hI hg hx
    have hp_at : DifferentiableAt ℝ (fun t : ℝ ↦ t ^ (2 * delta)) x :=
      (Real.hasDerivAt_rpow_const (Or.inl (hI_pos hx).ne')).differentiableAt
    have hdiff_aux :
        DifferentiableAt ℝ (fun t ↦ t ^ (2 * delta) * (ε * (deriv g t / deriv f t))) x :=
      hp_at.mul ((hg''.div hf'' (hf' x hx)).const_mul ε)
    have hev_aux : (fun t ↦ t ^ (2 * delta) * (|deriv g t| / |deriv f t|)) =ᶠ[𝓝 x]
        fun t ↦ t ^ (2 * delta) * (ε * (deriv g t / deriv f t)) :=
      eventually_of_mem (hI.isOpen.mem_nhds hx) fun t ht ↦ by dsimp only; rw [habs t ht]
    have hd : DifferentiableAt ℝ (fun t ↦ t ^ (2 * delta) * (|deriv g t| / |deriv f t|)) x :=
      hdiff_aux.congr_of_eventuallyEq hev_aux
    have hev : (fun t ↦ weightSum (powerWeight mu beta) t ^ 2 * |deriv g t| /
        (weightSum (powerWeight lam alpha) t ^ 2 * |deriv f t|)) =ᶠ[𝓝 x]
        fun t ↦ gamma ^ 2 * (t ^ (2 * delta) * (|deriv g t| / |deriv f t|)) := by
      refine eventually_of_mem (hI.isOpen.mem_nhds hx) fun t ht ↦ ?_
      dsimp only
      have hW := (powerWeight_proportional hI_pos hrel ht).2
      have hWp : weightSum (powerWeight lam alpha) t ≠ 0 :=
        (weightSum_pos (by omega) fun k ↦
          powerWeight_pos lam alpha k (hlam k) (hI_pos ht)).ne'
      have hrp : (t ^ delta) ^ 2 = t ^ (2 * delta) := by
        rw [← Real.rpow_natCast (t ^ delta) 2, ← Real.rpow_mul (hI_pos ht).le]
        congr 1
        ring
      rw [hW, ← hrp]
      field_simp [hWp]
    rw [hev.deriv_eq, deriv_const_mul _ hd]
    exact mul_pos (sq_pos_of_pos hgamma) (hderiv_pos x hx)
  exact thm1NC_sufficient hI hn hf hf' hg hg'
    (fun i x hx ↦ powerWeight_pos lam alpha i (hlam i) (hI_pos hx))
    (fun i ↦ contDiffOn_powerWeight lam alpha i hI_pos)
    (fun i x hx ↦ powerWeight_pos mu beta i (hmu i) (hI_pos hx))
    (fun i ↦ contDiffOn_powerWeight mu beta i hI_pos) hw hderiv'

/-- Full local comparison theorem for power-weight generalized Bajraktarević means on an open
subinterval `I ⊆ (0, ∞)`. -/
theorem corLCp {I : Set ℝ} (hI : Real.IsOpenInterval I) (hI_pos : I ⊆ Set.Ioi 0)
    {n : ℕ} (hn : 2 ≤ n) {lam mu : Fin n → ℝ}
    (hlam : ∀ i, 0 < lam i) (hmu : ∀ i, 0 < mu i)
    (alpha beta : Fin n → ℝ) {f g : ℝ → ℝ}
    (hf' : ∀ x ∈ I, deriv f x ≠ 0) (hg' : ∀ x ∈ I, deriv g x ≠ 0) :
    (DifferentiableOn ℝ f I → DifferentiableOn ℝ g I →
      IsLocallySmaller I f (powerWeight lam alpha) g (powerWeight mu beta) →
      ∃ gamma > 0, ∃ delta : ℝ,
        (∀ i : Fin n, mu i = gamma * lam i ∧ beta i = alpha i + delta) ∧
        ((∀ x ∈ I, DifferentiableAt ℝ (deriv f) x) →
          (∀ x ∈ I, DifferentiableAt ℝ (deriv g) x) →
          MonotoneOn (fun x ↦ x ^ (2 * delta) * (|deriv g x| / |deriv f x|)) I)) ∧
    (ContDiffOn ℝ 2 f I → ContDiffOn ℝ 2 g I →
      ∀ {gamma delta : ℝ}, 0 < gamma →
        (∀ i : Fin n, mu i = gamma * lam i ∧ beta i = alpha i + delta) →
        (∀ x ∈ I, 0 < deriv (fun t ↦ t ^ (2 * delta) * (|deriv g t| / |deriv f t|)) x) →
        IsLocallySmaller I f (powerWeight lam alpha) g (powerWeight mu beta)) := by
  refine ⟨fun hf hg hloc ↦ ?_, fun hf hg gamma delta hgamma hrel hderiv ↦
    corLCp_sufficient hI hI_pos hn hlam hmu alpha beta hf hf' hg hg' hgamma hrel hderiv⟩
  obtain ⟨gamma, hgamma, delta, hrel⟩ :=
    corLCp_necessary_params hI hI_pos hn hlam hmu alpha beta hf hf' hg hg' hloc
  exact ⟨gamma, hgamma, delta, hrel, fun hf'' hg'' ↦
    corLCp_necessary_monotone hI hI_pos hn hlam hmu alpha beta
      hf hf' hf'' hg hg' hg'' hgamma hrel hloc⟩

/-! ### 4. Local Comparison for Generalized Power Means -/

private lemma powerLogGen_ratio_eq (a b delta : ℝ) {x : ℝ} (hx : 0 < x) :
    x ^ (2 * delta) * (|deriv (powerLogGen b) x| / |deriv (powerLogGen a) x|) =
      ((if b ≠ 0 then |b| else 1) / (if a ≠ 0 then |a| else 1)) * x ^ (b + 2 * delta - a) := by
  rw [abs_deriv_powerLogGen b hx, abs_deriv_powerLogGen a hx]
  have hrpow : x ^ (2 * delta) * (x ^ (b - 1) / x ^ (a - 1)) = x ^ (b + 2 * delta - a) := by
    rw [← Real.rpow_sub hx, ← Real.rpow_add hx]
    congr 1
    ring
  rw [← hrpow]
  ring

/-- Necessary condition for local comparison of generalized power means with power weights on an
open subinterval `I ⊆ (0, ∞)`: `IsLocallySmaller` implies `mu i = gamma * lam i` and
`beta i = alpha i + delta` for some `gamma > 0` and `delta : ℝ` satisfying `a ≤ b + 2 * delta`. -/
theorem corLCpp_necessary {I : Set ℝ} (hI : Real.IsOpenInterval I)
    (hI_pos : I ⊆ Set.Ioi 0) {n : ℕ} (hn : 2 ≤ n) (a b : ℝ)
    {lam mu : Fin n → ℝ} (hlam : ∀ i, 0 < lam i) (hmu : ∀ i, 0 < mu i)
    (alpha beta : Fin n → ℝ)
    (hloc : IsLocallySmaller I (powerLogGen a) (powerWeight lam alpha)
      (powerLogGen b) (powerWeight mu beta)) :
    ∃ gamma > 0, ∃ delta : ℝ,
      (∀ i : Fin n, mu i = gamma * lam i ∧ beta i = alpha i + delta) ∧ a ≤ b + 2 * delta := by
  have hfc2 : ContDiffOn ℝ 2 (powerLogGen a) I := contDiffOn_powerLogGen a hI_pos
  have hgc2 : ContDiffOn ℝ 2 (powerLogGen b) I := contDiffOn_powerLogGen b hI_pos
  have hf : DifferentiableOn ℝ (powerLogGen a) I := hfc2.differentiableOn (by norm_num)
  have hg : DifferentiableOn ℝ (powerLogGen b) I := hgc2.differentiableOn (by norm_num)
  have hf' : ∀ x ∈ I, deriv (powerLogGen a) x ≠ 0 :=
    fun x hx ↦ deriv_powerLogGen_ne_zero a (hI_pos hx)
  have hg' : ∀ x ∈ I, deriv (powerLogGen b) x ≠ 0 :=
    fun x hx ↦ deriv_powerLogGen_ne_zero b (hI_pos hx)
  have hf'' : ∀ x ∈ I, DifferentiableAt ℝ (deriv (powerLogGen a)) x :=
    fun x hx ↦ differentiableAt_deriv_of_contDiffOn_two hI hfc2 hx
  have hg'' : ∀ x ∈ I, DifferentiableAt ℝ (deriv (powerLogGen b)) x :=
    fun x hx ↦ differentiableAt_deriv_of_contDiffOn_two hI hgc2 hx
  obtain ⟨gamma, hgamma, delta, hrel⟩ :=
    corLCp_necessary_params hI hI_pos hn hlam hmu alpha beta hf hf' hg hg' hloc
  have hmono := corLCp_necessary_monotone hI hI_pos hn hlam hmu alpha beta
    hf hf' hf'' hg hg' hg'' hgamma hrel hloc
  obtain ⟨x₁, x₂, hx₁, hx₂, hx₁₂⟩ := exists_lt_mem_isOpenInterval hI
  have hx₁_pos : 0 < x₁ := hI_pos hx₁
  have hx₂_pos : 0 < x₂ := hI_pos hx₂
  have hle := hmono hx₁ hx₂ hx₁₂.le
  dsimp only at hle
  rw [powerLogGen_ratio_eq a b delta hx₁_pos, powerLogGen_ratio_eq a b delta hx₂_pos] at hle
  have hc_pos : 0 < (if b ≠ 0 then |b| else 1) / (if a ≠ 0 then |a| else 1) := by
    refine div_pos ?_ ?_ <;> split_ifs with h
    · exact abs_pos.mpr h
    · exact zero_lt_one
    · exact abs_pos.mpr h
    · exact zero_lt_one
  have hrpow_le : x₁ ^ (b + 2 * delta - a) ≤ x₂ ^ (b + 2 * delta - a) :=
    le_of_mul_le_mul_left hle hc_pos
  have hlog_le := Real.log_le_log (Real.rpow_pos_of_pos hx₁_pos _) hrpow_le
  rw [Real.log_rpow hx₁_pos, Real.log_rpow hx₂_pos] at hlog_le
  have hlog_lt : Real.log x₁ < Real.log x₂ := Real.log_lt_log hx₁_pos hx₁₂
  have hexp_nonneg : 0 ≤ b + 2 * delta - a := by nlinarith
  exact ⟨gamma, hgamma, delta, hrel, by linarith⟩

/-- Sufficient condition for local comparison of generalized power means with power weights on an
open subinterval `I ⊆ (0, ∞)`: `mu i = gamma * lam i` (`gamma > 0`), `beta i = alpha i + delta`,
and `a < b + 2 * delta` imply `IsLocallySmaller`. -/
theorem corLCpp_sufficient {I : Set ℝ} (hI : Real.IsOpenInterval I)
    (hI_pos : I ⊆ Set.Ioi 0) {n : ℕ} (hn : 2 ≤ n) (a b : ℝ)
    {lam mu : Fin n → ℝ} (hlam : ∀ i, 0 < lam i) (hmu : ∀ i, 0 < mu i)
    (alpha beta : Fin n → ℝ) {gamma delta : ℝ} (hgamma : 0 < gamma)
    (hrel : ∀ i : Fin n, mu i = gamma * lam i ∧ beta i = alpha i + delta)
    (hab : a < b + 2 * delta) :
    IsLocallySmaller I (powerLogGen a) (powerWeight lam alpha)
      (powerLogGen b) (powerWeight mu beta) := by
  have hfc2 : ContDiffOn ℝ 2 (powerLogGen a) I := contDiffOn_powerLogGen a hI_pos
  have hgc2 : ContDiffOn ℝ 2 (powerLogGen b) I := contDiffOn_powerLogGen b hI_pos
  have hf' : ∀ x ∈ I, deriv (powerLogGen a) x ≠ 0 :=
    fun x hx ↦ deriv_powerLogGen_ne_zero a (hI_pos hx)
  have hg' : ∀ x ∈ I, deriv (powerLogGen b) x ≠ 0 :=
    fun x hx ↦ deriv_powerLogGen_ne_zero b (hI_pos hx)
  let c : ℝ := (if b ≠ 0 then |b| else 1) / (if a ≠ 0 then |a| else 1)
  have hc_pos : 0 < c := by
    refine div_pos ?_ ?_ <;> split_ifs with h
    · exact abs_pos.mpr h
    · exact zero_lt_one
    · exact abs_pos.mpr h
    · exact zero_lt_one
  have hderiv_pos : ∀ x ∈ I,
      0 < deriv (fun t ↦ t ^ (2 * delta) *
        (|deriv (powerLogGen b) t| / |deriv (powerLogGen a) t|)) x := by
    intro x hx
    have hx_pos : 0 < x := hI_pos hx
    have hd : HasDerivAt (fun t : ℝ ↦ c * t ^ (b + 2 * delta - a))
        (c * ((b + 2 * delta - a) * x ^ (b + 2 * delta - a - 1))) x :=
      (Real.hasDerivAt_rpow_const (Or.inl hx_pos.ne')).const_mul c
    have hev : (fun t ↦ t ^ (2 * delta) *
        (|deriv (powerLogGen b) t| / |deriv (powerLogGen a) t|)) =ᶠ[𝓝 x]
        fun t : ℝ ↦ c * t ^ (b + 2 * delta - a) :=
      eventually_of_mem (hI.isOpen.mem_nhds hx) fun t ht ↦
        powerLogGen_ratio_eq a b delta (hI_pos ht)
    rw [(hd.congr_of_eventuallyEq hev).deriv]
    exact mul_pos hc_pos (mul_pos (sub_pos.mpr hab) (Real.rpow_pos_of_pos hx_pos _))
  exact corLCp_sufficient hI hI_pos hn hlam hmu alpha beta hfc2 hf' hgc2 hg' hgamma hrel hderiv_pos

/-- Repaired local comparison theorem for generalized power means with power weights on an open
subinterval `I ⊆ (0, ∞)`. -/
theorem corLCpp {I : Set ℝ} (hI : Real.IsOpenInterval I) (hI_pos : I ⊆ Set.Ioi 0)
    {n : ℕ} (hn : 2 ≤ n) (a b : ℝ) {lam mu : Fin n → ℝ}
    (hlam : ∀ i, 0 < lam i) (hmu : ∀ i, 0 < mu i) (alpha beta : Fin n → ℝ) :
    (IsLocallySmaller I (powerLogGen a) (powerWeight lam alpha)
      (powerLogGen b) (powerWeight mu beta) →
      ∃ gamma > 0, ∃ delta : ℝ,
        (∀ i : Fin n, mu i = gamma * lam i ∧ beta i = alpha i + delta) ∧ a ≤ b + 2 * delta) ∧
    ((∃ gamma > 0, ∃ delta : ℝ,
      (∀ i : Fin n, mu i = gamma * lam i ∧ beta i = alpha i + delta) ∧ a < b + 2 * delta) →
      IsLocallySmaller I (powerLogGen a) (powerWeight lam alpha)
        (powerLogGen b) (powerWeight mu beta)) :=
  ⟨corLCpp_necessary hI hI_pos hn a b hlam hmu alpha beta,
   fun ⟨_, hgamma, _, hrel, hab⟩ ↦
    corLCpp_sufficient hI hI_pos hn a b hlam hmu alpha beta hgamma hrel hab⟩

/-- Counterexample refuting the literal misprint in the source statement where the second mean
is `A_{f,p}` rather than `A_{g,q}`: on `I = Set.Ioo 1 2` with `n = 2`, `a = 2`, `b = 0`,
`lam = mu = fun _ ↦ 1`, and `alpha = beta = fun _ ↦ 0`, `A_{f,p}` is locally smaller than itself
by reflexivity while `delta = 0` yields `2 ≤ 0`. -/
theorem corLCpp_literal_counterexample :
    ¬ (∀ (I : Set ℝ), Real.IsOpenInterval I → I ⊆ Set.Ioi 0 →
      ∀ (n : ℕ), 2 ≤ n → ∀ (a b : ℝ) (lam mu : Fin n → ℝ),
      (∀ i, 0 < lam i) → (∀ i, 0 < mu i) → ∀ (alpha beta : Fin n → ℝ),
      IsLocallySmaller I (powerLogGen a) (powerWeight lam alpha)
        (powerLogGen a) (powerWeight lam alpha) →
      ∃ gamma > 0, ∃ delta : ℝ,
        (∀ i, mu i = gamma * lam i ∧ beta i = alpha i + delta) ∧ a ≤ b + 2 * delta) := by
  intro h
  have hI : Real.IsOpenInterval (Set.Ioo (1 : ℝ) 2) := Real.isOpenInterval_Ioo (by norm_num)
  have hI_pos : Set.Ioo (1 : ℝ) 2 ⊆ Set.Ioi 0 := fun _ hx ↦ lt_trans zero_lt_one hx.1
  have hloc : IsLocallySmaller (Set.Ioo (1 : ℝ) 2)
      (powerLogGen 2) (powerWeight (fun _ : Fin 2 ↦ 1) (fun _ : Fin 2 ↦ 0))
      (powerLogGen 2) (powerWeight (fun _ : Fin 2 ↦ 1) (fun _ : Fin 2 ↦ 0)) :=
    Real.LocallySmallerOn.refl isOpen_Ioo _
  obtain ⟨_, _, delta, hrel, hab⟩ := h (Set.Ioo 1 2) hI hI_pos 2 le_rfl 2 0
    (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ zero_lt_one) (fun _ ↦ zero_lt_one)
    (fun _ ↦ 0) (fun _ ↦ 0) hloc
  have hdelta : (0 : ℝ) = 0 + delta := (hrel ⟨0, by decide⟩).2
  linarith

/-- Stronger counterexample refuting the literal misprint in the source statement even when
`(mu, beta) = (lam, alpha)`: taking `b < a` (e.g., `a = 2`, `b = 0`), `A_{f,p}` is locally
smaller than `A_{f,p}` by reflexivity while `beta = alpha + delta` forces `delta = 0`,
contradicting `a ≤ b + 2 * delta`. -/
theorem corLCpp_literal_counterexample_identical :
    ¬ (∀ (I : Set ℝ), Real.IsOpenInterval I → I ⊆ Set.Ioi 0 →
      ∀ (n : ℕ), 2 ≤ n → ∀ (a b : ℝ) (lam : Fin n → ℝ),
      (∀ i, 0 < lam i) → ∀ (alpha : Fin n → ℝ),
      IsLocallySmaller I (powerLogGen a) (powerWeight lam alpha)
        (powerLogGen a) (powerWeight lam alpha) →
      ∃ gamma > 0, ∃ delta : ℝ,
        (∀ i, lam i = gamma * lam i ∧ alpha i = alpha i + delta) ∧ a ≤ b + 2 * delta) := by
  intro h
  have hI : Real.IsOpenInterval (Set.Ioo (1 : ℝ) 2) := Real.isOpenInterval_Ioo (by norm_num)
  have hI_pos : Set.Ioo (1 : ℝ) 2 ⊆ Set.Ioi 0 := fun _ hx ↦ lt_trans zero_lt_one hx.1
  have hloc : IsLocallySmaller (Set.Ioo (1 : ℝ) 2)
      (powerLogGen 2) (powerWeight (fun _ : Fin 2 ↦ 1) (fun _ : Fin 2 ↦ 0))
      (powerLogGen 2) (powerWeight (fun _ : Fin 2 ↦ 1) (fun _ : Fin 2 ↦ 0)) :=
    Real.LocallySmallerOn.refl isOpen_Ioo _
  obtain ⟨_, _, delta, hrel, hab⟩ := h (Set.Ioo 1 2) hI hI_pos 2 le_rfl 2 0
    (fun _ ↦ 1) (fun _ ↦ zero_lt_one) (fun _ ↦ 0) hloc
  have hdelta : (0 : ℝ) = 0 + delta := (hrel ⟨0, by decide⟩).2
  linarith

/-- Non-degenerate 3-variable witness on `(0, ∞)` with distinct weights `lam = ![1, 2, 3]` and
exponents `alpha = ![0, 1, 2]`, `beta = ![-1 / 2, 1 / 2, 3 / 2]` (`gamma = 1`, `delta = -1 / 2`,
`a = -3`, `b = -1`) showing that `IsLocallySmaller` holds (`-3 < -1 + 2 * (-1 / 2) = -2`) while
`IsGloballySmaller` fails (witnessed at `(1 / 100, 1, 1)`). -/
theorem localComparison_not_globalComparison_witness :
    let lam : Fin 3 → ℝ := ![1, 2, 3]
    let mu : Fin 3 → ℝ := ![1, 2, 3]
    let alpha : Fin 3 → ℝ := ![0, 1, 2]
    let beta : Fin 3 → ℝ := ![-1 / 2, 1 / 2, 3 / 2]
    IsLocallySmaller (Set.Ioi 0) (powerLogGen (-3)) (powerWeight lam alpha)
      (powerLogGen (-1)) (powerWeight mu beta) ∧
    ¬ IsGloballySmaller (Set.Ioi 0) (powerLogGen (-3)) (powerWeight lam alpha)
      (powerLogGen (-1)) (powerWeight mu beta) := by
  intro lam mu alpha beta
  have hI : Real.IsOpenInterval (Set.Ioi (0 : ℝ)) := Real.isOpenInterval_Ioi 0
  have hlam : ∀ i : Fin 3, 0 < lam i := fun i ↦ by fin_cases i <;> norm_num [lam]
  have hmu : ∀ i : Fin 3, 0 < mu i := fun i ↦ by fin_cases i <;> norm_num [mu]
  have hrel : ∀ i : Fin 3, mu i = 1 * lam i ∧ beta i = alpha i + (-1 / 2) := fun i ↦ by
    fin_cases i <;> norm_num [lam, mu, alpha, beta]
  refine ⟨corLCpp_sufficient hI Subset.rfl (by decide) (-3) (-1) hlam hmu alpha beta
    one_pos hrel (by norm_num), ?_⟩
  intro hglob
  let x : Fin 3 → ℝ := ![1 / 100, 1, 1]
  have hx : ∀ i : Fin 3, x i ∈ Set.Ioi (0 : ℝ) := fun i ↦ by
    fin_cases i <;> norm_num [x]
  have hle : genBajraktarevicMean (Set.Ioi 0) (powerLogGen (-3)) (powerWeight lam alpha) x ≤
      genBajraktarevicMean (Set.Ioi 0) (powerLogGen (-1)) (powerWeight mu beta) x :=
    hglob x hx
  have hf_cont : ContinuousOn (powerLogGen (-3)) (Set.Ioi (0 : ℝ)) :=
    (contDiffOn_powerLogGen (-3) Subset.rfl (ℓ := 0)).continuousOn
  have hg_cont : ContinuousOn (powerLogGen (-1)) (Set.Ioi (0 : ℝ)) :=
    (contDiffOn_powerLogGen (-1) Subset.rfl (ℓ := 0)).continuousOn
  have hf_anti : StrictAntiOn (powerLogGen (-3)) (Set.Ioi (0 : ℝ)) := by
    refine hI.strictAntiOn_of_deriv_neg
      ((contDiffOn_powerLogGen (-3) Subset.rfl (ℓ := 1)).differentiableOn one_ne_zero) ?_
    intro t ht
    rw [deriv_powerLogGen (-3) ht]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, ↓reduceIte, neg_ne_zero]
    exact mul_neg_of_neg_of_pos (by norm_num) (Real.rpow_pos_of_pos ht _)
  have hg_anti : StrictAntiOn (powerLogGen (-1)) (Set.Ioi (0 : ℝ)) := by
    refine hI.strictAntiOn_of_deriv_neg
      ((contDiffOn_powerLogGen (-1) Subset.rfl (ℓ := 1)).differentiableOn one_ne_zero) ?_
    intro t ht
    rw [deriv_powerLogGen (-1) ht]
    simp only [ne_eq, one_ne_zero, not_false_eq_true, ↓reduceIte, neg_ne_zero]
    exact mul_neg_of_neg_of_pos (by norm_num) (Real.rpow_pos_of_pos ht _)
  have hp_nonneg : ∀ i : Fin 3, 0 ≤ powerWeight lam alpha i (x i) :=
    fun i ↦ (powerWeight_pos lam alpha i (hlam i) (hx i)).le
  have hp_pos : 0 < ∑ i : Fin 3, powerWeight lam alpha i (x i) :=
    Finset.sum_pos (fun i _ ↦ powerWeight_pos lam alpha i (hlam i) (hx i))
      ⟨0, Finset.mem_univ 0⟩
  have hq_nonneg : ∀ i : Fin 3, 0 ≤ powerWeight mu beta i (x i) :=
    fun i ↦ (powerWeight_pos mu beta i (hmu i) (hx i)).le
  have hq_pos : 0 < ∑ i : Fin 3, powerWeight mu beta i (x i) :=
    Finset.sum_pos (fun i _ ↦ powerWeight_pos mu beta i (hmu i) (hx i))
      ⟨0, Finset.mem_univ 0⟩
  have h100_half : ((1 / 100 : ℝ)) ^ (-1 / 2 : ℝ) = 10 := by
    have h10 : ((1 / 100 : ℝ)) = (10 : ℝ) ^ (-2 : ℝ) := by norm_num
    rw [h10, ← Real.rpow_mul (by norm_num)]
    norm_num
  have h100_neg1 : ((1 / 100 : ℝ)) ^ (-1 : ℝ) = 100 := by norm_num
  have h100_neg3 : ((1 / 100 : ℝ)) ^ (-3 : ℝ) = 1000000 := by norm_num
  have hq_val : genBajraktarevicMean (Set.Ioi 0) (powerLogGen (-1)) (powerWeight mu beta) x =
      1 / 67 := by
    have havg : ((∑ i : Fin 3, powerWeight mu beta i (x i) * powerLogGen (-1) (x i)) /
        ∑ i : Fin 3, powerWeight mu beta i (x i)) = powerLogGen (-1) (1 / 67) := by
      simp only [Fin.sum_univ_three, powerWeight_apply, powerLogGen_apply,
        ne_eq, one_ne_zero, not_false_eq_true, ↓reduceIte, neg_ne_zero]
      simp only [x, mu, beta, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        h100_half, h100_neg1]
      norm_num
    rw [genBajraktarevicMean_apply, Real.bajraktarevicMean_apply, havg]
    exact Real.intervalInv_apply_eq hg_anti.injOn (by norm_num : (1 / 67 : ℝ) ∈ Set.Ioi 0)
  have hp_mem : genBajraktarevicMean (Set.Ioi 0) (powerLogGen (-3)) (powerWeight lam alpha) x ∈
      Set.Ioi (0 : ℝ) :=
    Real.bajraktarevicMean_mem hI hf_cont hx hp_nonneg hp_pos
  have hp_app : powerLogGen (-3)
      (genBajraktarevicMean (Set.Ioi 0) (powerLogGen (-3)) (powerWeight lam alpha) x) =
      333335 / 2 := by
    rw [genBajraktarevicMean_apply,
      Real.apply_bajraktarevicMean hI hf_cont hx hp_nonneg hp_pos]
    simp only [Fin.sum_univ_three, powerWeight_apply, powerLogGen_apply,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, ↓reduceIte, neg_ne_zero]
    simp only [x, lam, alpha, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      h100_neg3]
    norm_num
  rw [hq_val] at hle
  have hf_le := (hf_anti.le_iff_ge (by norm_num : (1 / 67 : ℝ) ∈ Set.Ioi 0) hp_mem).mpr hle
  rw [hp_app] at hf_le
  have hf_67 : powerLogGen (-3) (1 / 67) = 300763 := by
    simp only [powerLogGen_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, ↓reduceIte,
      neg_ne_zero]
    norm_num
  rw [hf_67] at hf_le
  norm_num at hf_le

end Papers.arxiv_2112_11871
