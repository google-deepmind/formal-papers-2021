module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yoël Perreau, "On the embeddability of
   countably branching bundle graphs into dual spaces", arXiv:2104.10494,
   https://arxiv.org/abs/2104.10494. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_10494.Defs

import Papers.arxiv_2104_10494.AsymptoticLp
import Papers.arxiv_2104_10494.AsymptoticTrees
import Papers.arxiv_2104_10494.SzlenkTrees

/-!
# Sections 2.2–2.3: Szlenk Index, Property `(*)`, and Asymptotic `ℓ_∞^n` / `ℓ_1^n`

Formalizes Sections 2.2 and 2.3 of Yoël Perreau, *On the embeddability of countably branching
bundle graphs into dual spaces* (`arXiv:2104.10494v1`), proved under standard Lean axioms (using
James and Krivine–Rosenthal finite block nondistortability proved in `PaperLib` via
`AsymptoticLp.lean` for Theorems 2.5–2.7):

1. **Theorem 2.5** (`inWeakStarAsymptoticStructureExact_ellInfty_of_omega_lt_szlenkIndex`): for
   separable `X` with `Sz(X) > ω` and a weak$^*$ unconditional asymptotic structure on
   `StrongDual ℝ X`, `ℓ_∞^n` belongs to the exact `n`-th weak$^*$ asymptotic structure of
   `StrongDual ℝ X` for every `n ≥ 1`.
2. **Remark on property `(*)`** (`omega_lt_szlenkIndex_of_hasPropertyStar`,
   `hasPropertyStar_iff_omega_lt_szlenkIndex_of_uncond`): for separable `X`, property `(*)` implies
   `Sz(X) > ω`, and the converse holds when `StrongDual ℝ X` has a weak$^*$ unconditional
   asymptotic structure.
3. **Theorem 2.6** (`inWeakStarAsymptoticStructureExact_ellInfty_of_hasPropertyStar`): for
   separable `X` with property `(*)`, `ℓ_∞^n` belongs to the exact `n`-th weak$^*$ asymptotic
   structure of `StrongDual ℝ X` for every `n ≥ 1`.
4. **Theorem 2.7** (`inWeakAsymptoticStructureExact_ellOne_of_omega_lt_szlenkIndex`): for `X`
   with separable dual `StrongDual ℝ X`, an unconditional asymptotic structure, and `Sz(X) > ω`,
   `ℓ_1^n` belongs to the exact `n`-th asymptotic structure of `X` for every `n ≥ 1`.

## Source correspondence

* `cbbg_in_dual_spaces.tex`:
  - Section 2.2, Theorem 2.5 (`L368–397`):
    `inWeakStarAsymptoticStructureExact_ellInfty_of_omega_lt_szlenkIndex`.
  - Section 2.2, Remark on property `(*)` (`L400–402`):
    `omega_lt_szlenkIndex_of_hasPropertyStar`,
    `hasPropertyStar_iff_omega_lt_szlenkIndex_of_uncond`.
  - Section 2.2, Theorem 2.6 (`L403–408`):
    `inWeakStarAsymptoticStructureExact_ellInfty_of_hasPropertyStar`.
  - Section 2.3, Theorem 2.7 (`L419–446`):
    `inWeakAsymptoticStructureExact_ellOne_of_omega_lt_szlenkIndex`.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter Metric Set Topology TopologicalSpace
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2104_10494

universe u

open NormedSpace

/-! ### Auxiliary Norm, Convexity, and Tree Lemmas -/

section Helpers

private lemma norm_lpBasis (p : ℝ≥0∞) [Fact (1 ≤ p)] {n : ℕ} (i : Fin n) :
    ‖lpBasis p n i‖ = 1 := by
  rw [lpBasis_apply, PiLp.toLp_single, PiLp.norm_single]
  simp

private lemma linearIndependent_lpBasis (p : ℝ≥0∞) (n : ℕ) :
    LinearIndependent ℝ (lpBasis p n) := by
  rw [Fintype.linearIndependent_iff]
  intro a ha i
  rw [sum_smul_lpBasis] at ha
  simpa using congrArg (fun v : WithLp p (Fin n → ℝ) ↦ v.ofLp i) ha

private lemma areEquivTuples_mono {n : ℕ} {E F : Type*}
    [SeminormedAddCommGroup E] [Module ℝ E] [SeminormedAddCommGroup F] [Module ℝ F]
    {K K' : ℝ} {x : Fin n → E} {e : Fin n → F} (hKK' : K ≤ K') (hEq : AreEquivTuples K x e) :
    AreEquivTuples K' x e := by
  rw [areEquivTuples_iff] at hEq ⊢
  obtain ⟨A, B, hA, hB, hAB, hbounds⟩ := hEq
  exact ⟨A, B, hA, hB, hAB.trans hKK', hbounds⟩

private lemma norm_add_sum_smul_le_of_sign_le {ι E : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] (S : Finset ι) :
    ∀ (w : E) (v : ι → E) (c : ι → ℝ) (M : ℝ),
      (∀ i ∈ S, |c i| ≤ 1) →
      (∀ ε : ι → ℝ, (∀ i ∈ S, |ε i| = 1) → ‖w + ∑ i ∈ S, ε i • v i‖ ≤ M) →
      ‖w + ∑ i ∈ S, c i • v i‖ ≤ M := by
  classical
  induction S using Finset.induction with
  | empty =>
    intro w v c M _ hsign
    simpa using hsign (fun _ ↦ 1) (fun _ h ↦ absurd h (Finset.notMem_empty _))
  | @insert a S ha ih =>
    intro w v c M hc hsign
    have hca : |c a| ≤ 1 := hc a (Finset.mem_insert_self a S)
    have hc_lo : -1 ≤ c a := (abs_le.mp hca).1
    have hc_hi : c a ≤ 1 := (abs_le.mp hca).2
    let t : ℝ := (1 + c a) / 2
    have ht0 : 0 ≤ t := by dsimp only [t]; linarith
    have ht1 : 0 ≤ 1 - t := by dsimp only [t]; linarith
    have hsplit : w + ∑ i ∈ insert a S, c i • v i =
        t • ((w + (1 : ℝ) • v a) + ∑ i ∈ S, c i • v i) +
        (1 - t) • ((w + (-1 : ℝ) • v a) + ∑ i ∈ S, c i • v i) := by
      rw [Finset.sum_insert ha, smul_add, smul_add, smul_add, smul_add, smul_smul, smul_smul]
      have hcoef : t * 1 + (1 - t) * (-1) = c a := by dsimp only [t]; ring
      calc w + (c a • v a + ∑ i ∈ S, c i • v i)
          = (t + (1 - t)) • w + (t * 1 + (1 - t) * (-1)) • v a +
              (t + (1 - t)) • ∑ i ∈ S, c i • v i := by rw [hcoef]; simp [add_assoc]
        _ = (t • w + (t * 1) • v a + t • ∑ i ∈ S, c i • v i) +
              ((1 - t) • w + ((1 - t) * (-1)) • v a + (1 - t) • ∑ i ∈ S, c i • v i) := by
            rw [add_smul, add_smul, add_smul]; abel
    have hpos : ‖(w + (1 : ℝ) • v a) + ∑ i ∈ S, c i • v i‖ ≤ M := by
      refine ih (w + (1 : ℝ) • v a) v c M (fun i hi ↦ hc i (Finset.mem_insert_of_mem hi)) ?_
      intro ε hε
      let ε' : ι → ℝ := Function.update ε a 1
      have hε' : ∀ i ∈ insert a S, |ε' i| = 1 := fun i hi ↦ by
        rcases Finset.mem_insert.mp hi with rfl | hiS
        · simp [ε']
        · have hne : i ≠ a := fun h ↦ ha (h ▸ hiS)
          simpa [ε', hne] using hε i hiS
      have hsum : w + ∑ i ∈ insert a S, ε' i • v i =
          (w + (1 : ℝ) • v a) + ∑ i ∈ S, ε i • v i := by
        rw [Finset.sum_insert ha, show ε' a = 1 by simp [ε'], ← add_assoc]
        congr 1
        refine Finset.sum_congr rfl fun i hiS ↦ ?_
        have hne : i ≠ a := fun h ↦ ha (h ▸ hiS)
        simp [ε', hne]
      rw [← hsum]
      exact hsign ε' hε'
    have hneg : ‖(w + (-1 : ℝ) • v a) + ∑ i ∈ S, c i • v i‖ ≤ M := by
      refine ih (w + (-1 : ℝ) • v a) v c M (fun i hi ↦ hc i (Finset.mem_insert_of_mem hi)) ?_
      intro ε hε
      let ε' : ι → ℝ := Function.update ε a (-1)
      have hε' : ∀ i ∈ insert a S, |ε' i| = 1 := fun i hi ↦ by
        rcases Finset.mem_insert.mp hi with rfl | hiS
        · simp [ε']
        · have hne : i ≠ a := fun h ↦ ha (h ▸ hiS)
          simpa [ε', hne] using hε i hiS
      have hsum : w + ∑ i ∈ insert a S, ε' i • v i =
          (w + (-1 : ℝ) • v a) + ∑ i ∈ S, ε i • v i := by
        rw [Finset.sum_insert ha, show ε' a = -1 by simp [ε'], ← add_assoc]
        congr 1
        refine Finset.sum_congr rfl fun i hiS ↦ ?_
        have hne : i ≠ a := fun h ↦ ha (h ▸ hiS)
        simp [ε', hne]
      rw [← hsum]
      exact hsign ε' hε'
    rw [hsplit]
    calc ‖t • ((w + (1 : ℝ) • v a) + ∑ i ∈ S, c i • v i) +
            (1 - t) • ((w + (-1 : ℝ) • v a) + ∑ i ∈ S, c i • v i)‖
        ≤ ‖t • ((w + (1 : ℝ) • v a) + ∑ i ∈ S, c i • v i)‖ +
            ‖(1 - t) • ((w + (-1 : ℝ) • v a) + ∑ i ∈ S, c i • v i)‖ := norm_add_le _ _
      _ = t * ‖(w + (1 : ℝ) • v a) + ∑ i ∈ S, c i • v i‖ +
            (1 - t) * ‖(w + (-1 : ℝ) • v a) + ∑ i ∈ S, c i • v i‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ht0,
            abs_of_nonneg ht1]
      _ ≤ t * M + (1 - t) * M :=
          add_le_add (mul_le_mul_of_nonneg_left hpos ht0) (mul_le_mul_of_nonneg_left hneg ht1)
      _ = M := by ring

private lemma norm_sum_smul_le_of_sign_le {n : ℕ} {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {v : Fin n → E} {c : Fin n → ℝ} {M : ℝ}
    (hc : ∀ i : Fin n, |c i| ≤ 1)
    (hsign : ∀ ε : Fin n → ℝ, (∀ i : Fin n, |ε i| = 1) → ‖∑ i : Fin n, ε i • v i‖ ≤ M) :
    ‖∑ i : Fin n, c i • v i‖ ≤ M := by
  simpa only [zero_add] using
    norm_add_sum_smul_le_of_sign_le Finset.univ (0 : E) v c M
      (fun i _ ↦ hc i)
      (fun ε hε ↦ by simpa only [zero_add] using hsign ε (fun i ↦ hε i (Finset.mem_univ i)))

private lemma isUnconditionalTuple_smul {n : ℕ} {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {C : ℝ} {u : Fin n → E} (hunc : IsUnconditionalTuple C u) (r : Fin n → ℝ) :
    IsUnconditionalTuple C (fun i ↦ r i • u i) := by
  rw [isUnconditionalTuple_iff] at hunc ⊢
  intro a ε hε
  have h1 : (∑ i : Fin n, (ε i * a i) • (r i • u i)) =
      ∑ i : Fin n, (ε i * (a i * r i)) • u i :=
    Finset.sum_congr rfl fun i _ ↦ by rw [smul_smul, mul_assoc]
  have h2 : (∑ i : Fin n, a i • (r i • u i)) = ∑ i : Fin n, (a i * r i) • u i :=
    Finset.sum_congr rfl fun i _ ↦ by rw [smul_smul]
  rw [h1, h2]
  exact hunc (fun i ↦ a i * r i) ε hε

private lemma exists_max_coord_lpInfty {n : ℕ} (hn : 1 ≤ n) (a : Fin n → ℝ) :
    ∃ j : Fin n, |a j| = ‖WithLp.toLp ⊤ a‖ ∧ ∀ i : Fin n, |a i| ≤ |a j| := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨j, _, hj⟩ := Finset.exists_max_image Finset.univ (fun i : Fin n ↦ |a i|) hne
  refine ⟨j, le_antisymm ?_ ?_, fun i ↦ hj i (Finset.mem_univ i)⟩
  · simpa only [WithLp.ofLp_toLp, Real.norm_eq_abs] using
      PiLp.norm_apply_le (WithLp.toLp ⊤ a) j
  · rw [PiLp.norm_eq_ciSup]
    have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    refine ciSup_le fun i ↦ ?_
    simpa only [WithLp.ofLp_toLp, Real.norm_eq_abs] using hj i (Finset.mem_univ i)

private lemma norm_lpOne_eq_sum {n : ℕ} (a : Fin n → ℝ) :
    ‖WithLp.toLp 1 a‖ = ∑ i : Fin n, |a i| := by
  rw [PiLp.norm_eq_sum (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal)]
  simp [Real.norm_eq_abs]

private lemma norm_nonroot_branch_sum_le_six {n : ℕ} {E : Type*} [SeminormedAddCommGroup E]
    {xStar : CountableTreeSeq n → E}
    (hsum : ∀ s : CountableTreeSeq n,
      ‖∑ i : Fin (s.1.length + 1), xStar (truncTreeSeq s i.1)‖ ≤ 3)
    {s : CountableTreeSeq n} (hs : s.1.length = n) :
    ‖∑ i : Fin n, xStar (truncTreeSeq s (i.1 + 1))‖ ≤ 6 := by
  have hroot : ‖xStar (rootTreeSeq n)‖ ≤ 3 := by
    have h0 := hsum (rootTreeSeq n)
    have heq : (∑ i : Fin ((rootTreeSeq n).1.length + 1),
        xStar (truncTreeSeq (rootTreeSeq n) i.1)) = xStar (rootTreeSeq n) := by
      have hlen : (rootTreeSeq n).1.length = 0 := by simp
      rw [Fintype.sum_equiv (finCongr (by omega : (rootTreeSeq n).1.length + 1 = 1)) _
        (fun _ : Fin 1 ↦ xStar (rootTreeSeq n))]
      · simp
      · intro i; congr 1; apply Subtype.ext; simp
    rwa [heq] at h0
  have hfull : ‖xStar (rootTreeSeq n) + ∑ i : Fin n, xStar (truncTreeSeq s (i.1 + 1))‖ ≤ 3 := by
    have h1 := hsum s
    have heq : (∑ i : Fin (s.1.length + 1), xStar (truncTreeSeq s i.1)) =
        xStar (rootTreeSeq n) + ∑ i : Fin n, xStar (truncTreeSeq s (i.1 + 1)) := by
      rw [Fintype.sum_equiv (finCongr (by omega : s.1.length + 1 = n + 1))
        (fun i : Fin (s.1.length + 1) ↦ xStar (truncTreeSeq s i.1))
        (fun i : Fin (n + 1) ↦ xStar (truncTreeSeq s i.1)) (fun _ ↦ rfl), Fin.sum_univ_succ]
      congr 2; apply Subtype.ext; simp
    rwa [heq] at h1
  have hdiff : (∑ i : Fin n, xStar (truncTreeSeq s (i.1 + 1))) =
      (xStar (rootTreeSeq n) + ∑ i : Fin n, xStar (truncTreeSeq s (i.1 + 1))) -
        xStar (rootTreeSeq n) := by abel
  rw [hdiff]
  linarith [norm_sub_le (xStar (rootTreeSeq n) + ∑ i : Fin n, xStar (truncTreeSeq s (i.1 + 1)))
    (xStar (rootTreeSeq n))]

private lemma isWeakStarNullUnrootedTree_normalize {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {n : ℕ} {xStar : CountableTreeSeq n → StrongDual ℝ X} {ε : ℝ} (hε : 0 < ε)
    (hnull : IsWeakStarNullTree xStar)
    (hsep : ∀ s : CountableTreeSeq n, s ≠ rootTreeSeq n → ε ≤ ‖xStar s‖) :
    IsWeakStarNullUnrootedTree (fun s : NonRootTreeSeq n ↦ ‖xStar s.1‖⁻¹ • xStar s.1) := by
  rw [isWeakStarNullUnrootedTree_iff]
  intro t ht y
  have hlim : Tendsto (fun k : ℕ ↦ ε⁻¹ * ‖xStar (childTreeSeq t k ht) y‖) atTop (𝓝 0) := by
    simpa only [norm_zero, mul_zero] using
      ((isWeakStarNullTree_iff.mp hnull t ht y).norm).const_mul ε⁻¹
  refine squeeze_zero_norm (fun k ↦ ?_) hlim
  have hk_ge : ε ≤ ‖xStar (childTreeSeq t k ht)‖ := hsep _ (childTreeSeq_ne_root t k ht)
  have hk_pos : 0 < ‖xStar (childTreeSeq t k ht)‖ := lt_of_lt_of_le hε hk_ge
  have hinv : ‖xStar (childTreeSeq t k ht)‖⁻¹ ≤ ε⁻¹ := (inv_le_inv₀ hk_pos hε).mpr hk_ge
  change ‖‖xStar (childTreeSeq t k ht)‖⁻¹ * xStar (childTreeSeq t k ht) y‖ ≤ _
  rw [norm_mul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hk_pos)]
  exact mul_le_mul_of_nonneg_right hinv (norm_nonneg _)

/-- Shared `ℓ_∞^n`-equivalence estimate for normalized branches of an almost-biorthogonal
weak$^*$-null tree whose signed sums are uniformly bounded by `M`. -/
private lemma areEquivTuples_lpInfty_of_almostBiorthogonal {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {n : ℕ} (hn : 1 ≤ n) {M δ : ℝ} (hM : 0 < M) (hδ_pos : 0 < δ)
    (hδ_le : (n : ℝ) * δ ≤ 1 / 6) {f : Fin n → StrongDual ℝ X} {x : Fin n → X}
    (hf_norm : ∀ i : Fin n, 1 ≤ ‖f i‖) (hx_norm : ∀ i : Fin n, ‖x i‖ = 1)
    (hdiag : ∀ i : Fin n, (1 / 3) * ‖f i‖ ≤ f i (x i))
    (hoff : ∀ i j : Fin n, i ≠ j → |f i (x j)| ≤ δ)
    (hsign : ∀ ε : Fin n → ℝ, (∀ i : Fin n, |ε i| = 1) → ‖∑ i : Fin n, ε i • f i‖ ≤ M) :
    AreEquivTuples (6 * M) (fun i : Fin n ↦ ‖f i‖⁻¹ • f i) (lpBasis ⊤ n) := by
  let y : Fin n → StrongDual ℝ X := fun i ↦ ‖f i‖⁻¹ • f i
  rw [areEquivTuples_iff]
  refine ⟨6, M, by norm_num, hM, le_rfl, fun a ↦ ?_⟩
  rw [sum_smul_lpBasis]
  set R : ℝ := ‖WithLp.toLp ⊤ a‖
  have hR_nonneg : 0 ≤ R := norm_nonneg _
  constructor
  · by_cases hR0 : R = 0
    · rw [hR0, mul_zero]; exact norm_nonneg _
    · have hR_pos : 0 < R := lt_of_le_of_ne hR_nonneg (Ne.symm hR0)
      obtain ⟨j, hj_eq, hj_max⟩ := exists_max_coord_lpInfty hn a
      let σ : ℝ := if 0 ≤ a j then 1 else -1
      have hσ_abs : |σ| = 1 := by dsimp only [σ]; split_ifs <;> norm_num
      have hσ_mul : σ * a j = |a j| := by
        dsimp only [σ]; split_ifs with h
        · rw [one_mul, abs_of_nonneg h]
        · rw [neg_one_mul, abs_of_neg (not_le.mp h)]
      have hunit : ‖σ • x j‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, hσ_abs, hx_norm j, one_mul]
      have heval_le : (∑ i : Fin n, a i • y i) (σ • x j) ≤ ‖∑ i : Fin n, a i • y i‖ := by
        calc (∑ i : Fin n, a i • y i) (σ • x j)
            ≤ |(∑ i : Fin n, a i • y i) (σ • x j)| := le_abs_self _
          _ ≤ ‖∑ i : Fin n, a i • y i‖ * ‖σ • x j‖ := (∑ i : Fin n, a i • y i).le_opNorm _
          _ = ‖∑ i : Fin n, a i • y i‖ := by rw [hunit, mul_one]
      have heval_eq : (∑ i : Fin n, a i • y i) (σ • x j) =
          (σ * a j) * y j (x j) +
            ∑ i ∈ Finset.univ.erase j, (σ * a i) * y i (x j) := by
        rw [FunLike.coe_sum, Finset.sum_apply]
        have hterm : ∀ i : Fin n, (a i • y i) (σ • x j) = (σ * a i) * y i (x j) := fun i ↦ by
          simp only [smul_apply, map_smul, smul_eq_mul]; ring
        simp_rw [hterm]
        exact (Finset.add_sum_erase Finset.univ (fun i ↦ (σ * a i) * y i (x j))
          (Finset.mem_univ j)).symm
      have hdiag_j : (1 / 3) * R ≤ (σ * a j) * y j (x j) := by
        have hfj_pos : 0 < ‖f j‖ := lt_of_lt_of_le zero_lt_one (hf_norm j)
        have hyj : (1 / 3 : ℝ) ≤ y j (x j) := by
          change 1 / 3 ≤ ‖f j‖⁻¹ * f j (x j)
          rw [le_inv_mul_iff₀ hfj_pos]; linarith [hdiag j]
        rw [hσ_mul, hj_eq]
        nlinarith
      have hoff_sum : -(n : ℝ) * δ * R ≤ ∑ i ∈ Finset.univ.erase j, (σ * a i) * y i (x j) := by
        have hterm_ge : ∀ i ∈ Finset.univ.erase j, -(R * δ) ≤ (σ * a i) * y i (x j) := by
          intro i hi
          have hij : i ≠ j := (Finset.mem_erase.mp hi).1
          have hfi_pos : 0 < ‖f i‖ := lt_of_lt_of_le zero_lt_one (hf_norm i)
          have hinv_le : ‖f i‖⁻¹ ≤ 1 := by
            rw [inv_le_one_iff₀]; exact Or.inr (hf_norm i)
          have hyi_abs : |y i (x j)| ≤ δ := by
            change |‖f i‖⁻¹ * f i (x j)| ≤ δ
            rw [abs_mul, abs_of_pos (inv_pos.mpr hfi_pos)]
            calc ‖f i‖⁻¹ * |f i (x j)| ≤ 1 * δ :=
                  mul_le_mul hinv_le (hoff i j hij) (abs_nonneg _) zero_le_one
              _ = δ := one_mul δ
          have hprod : |(σ * a i) * y i (x j)| ≤ R * δ := by
            rw [abs_mul, abs_mul, hσ_abs, one_mul]
            exact mul_le_mul ((hj_max i).trans_eq hj_eq) hyi_abs (abs_nonneg _) hR_nonneg
          exact neg_le_of_abs_le hprod
        have hsum_ge := Finset.sum_le_sum hterm_ge
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ j),
          Finset.card_univ, Fintype.card_fin] at hsum_ge
        have hcard : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (Nat.sub_le n 1)
        have hRδ : 0 ≤ R * δ := mul_nonneg hR_nonneg hδ_pos.le
        nlinarith
      have hcomb : (1 / 6 : ℝ) * R ≤ (∑ i : Fin n, a i • y i) (σ • x j) := by
        rw [heval_eq]
        nlinarith [mul_le_mul_of_nonneg_right hδ_le hR_nonneg]
      linarith [show (6 : ℝ)⁻¹ = 1 / 6 by norm_num]
  · by_cases hR0 : R = 0
    · have ha0 : ∀ i : Fin n, a i = 0 := fun i ↦ by
        have hle : |a i| ≤ R := by
          simpa only [WithLp.ofLp_toLp, Real.norm_eq_abs] using
            PiLp.norm_apply_le (WithLp.toLp ⊤ a) i
        rw [hR0] at hle
        exact abs_nonpos_iff.mp hle
      simp [ha0, hR0]
    · have hR_pos : 0 < R := lt_of_le_of_ne hR_nonneg (Ne.symm hR0)
      let c : Fin n → ℝ := fun i ↦ (a i / R) * ‖f i‖⁻¹
      have hc : ∀ i : Fin n, |c i| ≤ 1 := fun i ↦ by
        have hfi_pos : 0 < ‖f i‖ := lt_of_lt_of_le zero_lt_one (hf_norm i)
        have hinv : ‖f i‖⁻¹ ≤ 1 := by rw [inv_le_one_iff₀]; exact Or.inr (hf_norm i)
        have hai : |a i| ≤ R := by
          simpa only [WithLp.ofLp_toLp, Real.norm_eq_abs] using
            PiLp.norm_apply_le (WithLp.toLp ⊤ a) i
        have hdiv : |a i / R| ≤ 1 := by
          rw [abs_div, abs_of_pos hR_pos, div_le_one hR_pos]; exact hai
        dsimp only [c]
        rw [abs_mul, abs_of_pos (inv_pos.mpr hfi_pos)]
        calc |a i / R| * ‖f i‖⁻¹ ≤ 1 * 1 :=
              mul_le_mul hdiv hinv (inv_nonneg.mpr hfi_pos.le) zero_le_one
          _ = 1 := one_mul 1
      have hrewrite : (∑ i : Fin n, a i • y i) = R • ∑ i : Fin n, c i • f i := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        dsimp only [y, c]
        rw [smul_smul, smul_smul]
        congr 1
        field_simp [hR_pos.ne']
      rw [hrewrite, norm_smul, Real.norm_eq_abs, abs_of_pos hR_pos]
      have hbound : ‖∑ i : Fin n, c i • f i‖ ≤ M := norm_sum_smul_le_of_sign_le hc hsign
      calc R * ‖∑ i : Fin n, c i • f i‖ ≤ R * M := mul_le_mul_of_nonneg_left hbound hR_pos.le
        _ = M * R := mul_comm R M

private lemma exists_small_delta {n : ℕ} (hn : 1 ≤ n) :
    ∃ δ : ℝ, 0 < δ ∧ (n : ℝ) * δ ≤ 1 / 6 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  refine ⟨1 / (6 * (n : ℝ)), by positivity, ?_⟩
  field_simp [hn_pos.ne']
  linarith

end Helpers

/-! ### Section 2.2: Theorem 2.5 -/

section Theorem25

/-- **Theorem 2.5**: if `X` is a separable normed space with `Sz(X) > ω` and `StrongDual ℝ X` has
a weak$^*$ unconditional asymptotic structure, then `ℓ_∞^n` belongs to the exact `n`-th weak$^*$
asymptotic structure of `StrongDual ℝ X` for every `n ≥ 1`. -/
theorem inWeakStarAsymptoticStructureExact_ellInfty_of_omega_lt_szlenkIndex
    {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [SeparableSpace X]
    (hSz : (Ordinal.omega0 : WithTop Ordinal.{u}) < szlenkIndex ℝ X)
    (hUAS : HasWeakStarUncondAsymptoticStructure X) :
    ∀ n : ℕ, 1 ≤ n → InWeakStarAsymptoticStructureExact (X := X) (lpBasis ⊤ n) := by
  obtain ⟨C₀, hC₀⟩ := hasWeakStarUncondAsymptoticStructure_iff.mp hUAS
  have hFTP : HasWeakStarUncondFiniteTreePropertyWith X (C₀ + 1) :=
    hasWeakStarUncondFiniteTreePropertyWith_of_asymptoticStructureWith hC₀ one_pos
  set C : ℝ := C₀ + 1
  have hC1 : 1 ≤ C := (hasWeakStarUncondFiniteTreePropertyWith_iff.mp hFTP).1
  have hD1 : 1 ≤ 36 * C := by linarith
  refine inWeakStarAsymptoticStructureExact_lp_of_bounded (X := X) (p := ⊤) hD1 fun n hn ↦ ?_
  refine inWeakStarAsymptoticStructure_of_exists_tree hD1 (linearIndependent_lpBasis ⊤ n)
    (fun i ↦ norm_lpBasis ⊤ i) fun ε hε ↦ ?_
  obtain ⟨δ, hδ_pos, hδ_le⟩ := exists_small_delta hn
  obtain ⟨xStar, x, hx_null, _, hx_norm, hx_sep, hx_sum, hx_diag, hx_off⟩ :=
    exists_almostBiorthogonal_tree_of_omega_lt_szlenkIndex hSz hn hδ_pos
  let u : NonRootTreeSeq n → StrongDual ℝ X := fun s ↦ ‖xStar s.1‖⁻¹ • xStar s.1
  have hu_null : IsWeakStarNullUnrootedTree u :=
    isWeakStarNullUnrootedTree_normalize one_pos hx_null hx_sep
  have hu_norm : ∀ s : NonRootTreeSeq n, ‖u s‖ = 1 := fun s ↦ by
    have hpos : 0 < ‖xStar s.1‖ := lt_of_lt_of_le zero_lt_one (hx_sep s.1 s.2)
    simp [u, norm_smul, norm_inv, inv_mul_cancel₀ hpos.ne']
  obtain ⟨T, _hT, φ, hφ_unc⟩ := exists_fullSubtreeEmb_uncond_weakStar hFTP hn hu_null hu_norm
  let y : NonRootTreeSeq n → StrongDual ℝ X :=
    fun s ↦ u ⟨φ.toFun s.1, fun h ↦ s.2 (φ.injective (h.trans φ.map_root.symm))⟩
  refine ⟨y, φ.isWeakStarNullUnrootedTree_comp hu_null, fun s ↦ hu_norm _, fun s hs ↦ ?_⟩
  let f : Fin n → StrongDual ℝ X := fun i ↦ xStar (truncTreeSeq (φ.toFun s) (i.1 + 1))
  let xv : Fin n → X := fun i ↦ x (truncTreeSeq (φ.toFun s) (i.1 + 1))
  have hf_norm : ∀ i : Fin n, 1 ≤ ‖f i‖ := fun i ↦
    hx_sep _ (truncTreeSeq_succ_ne_root (by rw [φ.length_eq]; omega))
  have hf_unc : IsUnconditionalTuple C f := by
    have h1 := isUnconditionalTuple_smul (hφ_unc s hs) (fun i ↦ ‖f i‖)
    convert h1 using 1
    funext i
    have hpos : 0 < ‖f i‖ := lt_of_lt_of_le zero_lt_one (hf_norm i)
    dsimp only [u, f]
    rw [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
  have hf_sign : ∀ sign : Fin n → ℝ, (∀ i : Fin n, |sign i| = 1) →
      ‖∑ i : Fin n, sign i • f i‖ ≤ 6 * C := fun sign hsign ↦ by
    have hunc := (isUnconditionalTuple_iff.mp hf_unc) (fun _ ↦ 1) sign hsign
    simp only [mul_one, one_smul] at hunc
    have h6 : ‖∑ i : Fin n, f i‖ ≤ 6 :=
      norm_nonroot_branch_sum_le_six hx_sum (by rw [φ.length_eq]; exact hs)
    linarith [mul_le_mul_of_nonneg_left h6 (by linarith : (0 : ℝ) ≤ C)]
  have hbranch_eq : (fun i : Fin n ↦ y ⟨truncTreeSeq s (i.1 + 1),
      truncTreeSeq_succ_ne_root (by omega)⟩) = fun i : Fin n ↦ ‖f i‖⁻¹ • f i := by
    funext i
    dsimp only [y, u, f]
    rw [φ.map_trunc s (i.1 + 1)]
  rw [hbranch_eq]
  have hEq := areEquivTuples_lpInfty_of_almostBiorthogonal hn (by linarith : 0 < 6 * C) hδ_pos
    hδ_le hf_norm (fun i ↦ hx_norm _) (fun i ↦ hx_diag _)
    (fun i j hij ↦ hx_off _ _ fun heq ↦ hij <| Fin.ext <| by
      have hlen := congrArg (fun t : CountableTreeSeq n ↦ t.1.length) heq
      simp only [val_truncTreeSeq, List.length_take, φ.length_eq, hs] at hlen
      omega)
    hf_sign
  refine areEquivTuples_mono ?_ hEq
  nlinarith

end Theorem25

/-! ### Section 2.2: Remark on Property `(*)` -/

section PropertyStarRemark

/-- Remark on property `(*)`: for a separable normed space `X`, property `(*)` implies
`Sz(X) > ω`. -/
theorem omega_lt_szlenkIndex_of_hasPropertyStar
    {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [SeparableSpace X]
    (hStar : HasPropertyStar X) :
    (Ordinal.omega0 : WithTop Ordinal.{u}) < szlenkIndex ℝ X := by
  rw [omega_lt_szlenkIndex_iff_exists_weakStarNull_tree]
  obtain ⟨ε, hε, htrees⟩ := hasPropertyStar_iff.mp hStar
  refine ⟨ε, hε, fun n hn ↦ ?_⟩
  obtain ⟨xStar, hnull, hroot, hsep, hsign⟩ := htrees n hn
  refine ⟨xStar, hnull, hroot, hsep, fun s hs ↦ ?_⟩
  simpa only [one_smul] using hsign s hs (fun _ ↦ 1) (fun _ ↦ by norm_num)

/-- Remark on property `(*)`: for a separable normed space `X` whose dual has a weak$^*$
unconditional asymptotic structure, property `(*)` is equivalent to `Sz(X) > ω`. -/
theorem hasPropertyStar_iff_omega_lt_szlenkIndex_of_uncond
    {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [SeparableSpace X]
    (hUAS : HasWeakStarUncondAsymptoticStructure X) :
    HasPropertyStar X ↔ (Ordinal.omega0 : WithTop Ordinal.{u}) < szlenkIndex ℝ X := by
  refine ⟨omega_lt_szlenkIndex_of_hasPropertyStar, fun hSz ↦ ?_⟩
  obtain ⟨C₀, hC₀⟩ := hasWeakStarUncondAsymptoticStructure_iff.mp hUAS
  have hFTP : HasWeakStarUncondFiniteTreePropertyWith X (C₀ + 1) :=
    hasWeakStarUncondFiniteTreePropertyWith_of_asymptoticStructureWith hC₀ one_pos
  set C : ℝ := C₀ + 1
  have hC1 : 1 ≤ C := (hasWeakStarUncondFiniteTreePropertyWith_iff.mp hFTP).1
  have h2C_pos : 0 < 2 * C := by linarith
  obtain ⟨ε₀, hε₀, htrees⟩ := omega_lt_szlenkIndex_iff_exists_weakStarNull_tree.mp hSz
  rw [hasPropertyStar_iff]
  refine ⟨ε₀ / (2 * C), div_pos hε₀ h2C_pos, fun n hn ↦ ?_⟩
  obtain ⟨xStar, hx_null, hx_root, hx_sep, hx_sum⟩ := htrees n hn
  let u : NonRootTreeSeq n → StrongDual ℝ X := fun s ↦ ‖xStar s.1‖⁻¹ • xStar s.1
  have hu_null : IsWeakStarNullUnrootedTree u :=
    isWeakStarNullUnrootedTree_normalize hε₀ hx_null hx_sep
  have hu_norm : ∀ s : NonRootTreeSeq n, ‖u s‖ = 1 := fun s ↦ by
    have hpos : 0 < ‖xStar s.1‖ := lt_of_lt_of_le hε₀ (hx_sep s.1 s.2)
    simp [u, norm_smul, norm_inv, inv_mul_cancel₀ hpos.ne']
  obtain ⟨T, _hT, φ, hφ_unc⟩ := exists_fullSubtreeEmb_uncond_weakStar hFTP hn hu_null hu_norm
  classical
  let yStar : CountableTreeSeq n → StrongDual ℝ X :=
    fun s ↦ if s = rootTreeSeq n then 0 else (2 * C)⁻¹ • xStar (φ.toFun s)
  refine ⟨yStar, ?_, ?_, ?_, ?_⟩
  · rw [isWeakStarNullTree_iff]
    intro t ht z
    have hfun : (fun k : ℕ ↦ yStar (childTreeSeq t k ht) z) =
        fun k : ℕ ↦ (2 * C)⁻¹ * xStar (φ.toFun (childTreeSeq t k ht)) z := by
      ext k
      simp [yStar, childTreeSeq_ne_root t k ht]
    rw [hfun]
    simpa only [mul_zero] using
      ((isWeakStarNullTree_iff.mp (φ.isWeakStarNullTree_comp hx_null)) t ht z).const_mul (2 * C)⁻¹
  · simp [yStar]
  · intro s hs
    have hφ_ne : φ.toFun s ≠ rootTreeSeq n :=
      fun h ↦ hs (φ.injective (h.trans φ.map_root.symm))
    simp only [yStar, ite_eq_right_iff.mpr (fun h ↦ absurd h hs), norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr h2C_pos)]
    rw [div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (hx_sep _ hφ_ne) (inv_nonneg.mpr h2C_pos.le)
  · intro s hs sign hsign
    have hy0 : yStar (rootTreeSeq n) = 0 := by simp [yStar]
    have hsum_eq : yStar (rootTreeSeq n) + ∑ i : Fin n, sign i • yStar (truncTreeSeq s (i.1 + 1)) =
        (2 * C)⁻¹ • ∑ i : Fin n, sign i • xStar (truncTreeSeq (φ.toFun s) (i.1 + 1)) := by
      rw [hy0, zero_add, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hne : truncTreeSeq s (i.1 + 1) ≠ rootTreeSeq n :=
        truncTreeSeq_succ_ne_root (by omega)
      simp only [yStar, ite_eq_right_iff.mpr (fun h ↦ absurd h hne), φ.map_trunc]
      rw [smul_comm]
    rw [hsum_eq, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr h2C_pos)]
    let f : Fin n → StrongDual ℝ X := fun i ↦ xStar (truncTreeSeq (φ.toFun s) (i.1 + 1))
    have hf_unc : IsUnconditionalTuple C f := by
      have h1 := isUnconditionalTuple_smul (hφ_unc s hs) (fun i ↦ ‖f i‖)
      convert h1 using 1
      funext i
      have hpos : 0 < ‖f i‖ := lt_of_lt_of_le hε₀
        (hx_sep _ (truncTreeSeq_succ_ne_root (by rw [φ.length_eq]; omega)))
      dsimp only [u, f]
      rw [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
    have hunc := (isUnconditionalTuple_iff.mp hf_unc) (fun _ ↦ 1) sign hsign
    simp only [mul_one, one_smul] at hunc
    have hsum_le2 : ‖∑ i : Fin n, f i‖ ≤ 2 := by
      have h1 := hx_sum (φ.toFun s) (by rw [φ.length_eq]; exact hs)
      have hdiff : (∑ i : Fin n, f i) =
          (xStar (rootTreeSeq n) + ∑ i : Fin n, f i) - xStar (rootTreeSeq n) := by abel
      rw [hdiff]
      linarith [norm_sub_le (xStar (rootTreeSeq n) + ∑ i : Fin n, f i) (xStar (rootTreeSeq n))]
    have hle : ‖∑ i : Fin n, sign i • f i‖ ≤ 2 * C := by
      calc ‖∑ i : Fin n, sign i • f i‖ ≤ C * ‖∑ i : Fin n, f i‖ := hunc
        _ ≤ C * 2 := mul_le_mul_of_nonneg_left hsum_le2 (by linarith)
        _ = 2 * C := mul_comm C 2
    rw [inv_mul_le_iff₀ h2C_pos, mul_one]
    exact hle

end PropertyStarRemark

/-! ### Section 2.2: Theorem 2.6 -/

section Theorem26

private def treeListCode (W : ℕ) : List ℕ → ℕ
  | [] => 0
  | a :: r => a + 1 + (W + 2) * treeListCode W r

private lemma treeListCode_lt (W : ℕ) : ∀ l : List ℕ, (∀ a ∈ l, a ≤ W) →
    treeListCode W l < (W + 2) ^ l.length
  | [], _ => by simp [treeListCode]
  | a :: r, h => by
    have ha : a ≤ W := h a List.mem_cons_self
    have hr := treeListCode_lt W r fun b hb ↦ h b (List.mem_cons_of_mem a hb)
    simp only [treeListCode, List.length_cons, pow_succ']
    have h2 : (W + 2) * (treeListCode W r + 1) ≤ (W + 2) * (W + 2) ^ r.length :=
      Nat.mul_le_mul_left (W + 2) hr
    nlinarith

private lemma treeListCode_inj (W : ℕ) : ∀ {l₁ l₂ : List ℕ},
    (∀ a ∈ l₁, a ≤ W) → (∀ a ∈ l₂, a ≤ W) → treeListCode W l₁ = treeListCode W l₂ → l₁ = l₂
  | [], [], _, _, _ => rfl
  | [], a :: r, _, _, h => by simp [treeListCode] at h; omega
  | a :: r, [], _, _, h => by simp [treeListCode] at h
  | a :: r, b :: s, h₁, h₂, h => by
    have ha : a ≤ W := h₁ a List.mem_cons_self
    have hb : b ≤ W := h₂ b List.mem_cons_self
    simp only [treeListCode] at h
    have hmod := congrArg (fun m ↦ m % (W + 2)) h
    rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (by omega : a + 1 < W + 2),
      Nat.mod_eq_of_lt (by omega : b + 1 < W + 2)] at hmod
    have hab : a = b := by omega
    subst hab
    have hq : treeListCode W r = treeListCode W s :=
      Nat.eq_of_mul_eq_mul_left (by omega : 0 < W + 2) (by omega)
    rw [treeListCode_inj W (fun x hx ↦ h₁ x (List.mem_cons_of_mem _ hx))
      (fun x hx ↦ h₂ x (List.mem_cons_of_mem _ hx)) hq]

private lemma exists_siblingMonotone_compatibleOrder {n : ℕ} (hn : 1 ≤ n) :
    ∃ σ : ℕ ≃ CountableTreeSeq n,
      σ 0 = rootTreeSeq n ∧
      IsCompatibleTreeOrder σ ∧
      ∀ (p : CountableTreeSeq n) (hp : p.1.length < n) {m₁ m₂ : ℕ}, m₁ < m₂ →
        σ.symm (childTreeSeq p m₁ hp) < σ.symm (childTreeSeq p m₂ hp) := by
  let w : CountableTreeSeq n → ℕ := fun s ↦ s.1.length + s.1.sum
  let code : CountableTreeSeq n → ℕ := fun s ↦
    (∑ k ∈ Finset.range (w s), (k + 2) ^ n) + treeListCode (w s) s.1
  have hmem_le : ∀ (s : CountableTreeSeq n) (a : ℕ), a ∈ s.1 → a ≤ w s := fun s a ha ↦ by
    have : a ≤ s.1.sum := List.le_sum_of_mem ha; dsimp only [w]; omega
  have hcode_lt : ∀ {a b : CountableTreeSeq n}, w a < w b → code a < code b := by
    intro a b hab
    have hlc : treeListCode (w a) a.1 < (w a + 2) ^ n :=
      lt_of_lt_of_le (treeListCode_lt (w a) a.1 (hmem_le a)) (Nat.pow_le_pow_right (by omega) a.2)
    have hsum_le : ∑ k ∈ Finset.range (w a + 1), (k + 2) ^ n ≤
        ∑ k ∈ Finset.range (w b), (k + 2) ^ n :=
      Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.succ_le_of_lt hab))
    have hsum_succ : ∑ k ∈ Finset.range (w a + 1), (k + 2) ^ n =
        (∑ k ∈ Finset.range (w a), (k + 2) ^ n) + (w a + 2) ^ n := Finset.sum_range_succ _ _
    dsimp only [code]; omega
  have hcode_inj : Function.Injective code := fun a b hab ↦ by
    rcases lt_trichotomy (w a) (w b) with hlt | heq | hgt
    · exact absurd hab (ne_of_lt (hcode_lt hlt))
    · dsimp only [code] at hab; rw [heq] at hab
      exact Subtype.ext (treeListCode_inj (w b) (fun x hx ↦ heq ▸ hmem_le a x hx) (hmem_le b)
        (Nat.add_left_cancel hab))
    · exact absurd hab (ne_of_gt (hcode_lt hgt))
  have hinf : Infinite (CountableTreeSeq n) :=
    Infinite.of_injective (fun k : ℕ ↦ (⟨[k], by simpa using hn⟩ : CountableTreeSeq n))
      fun _ _ h ↦ by simpa using congrArg Subtype.val h
  have : Infinite (Set.range code) := (Set.infinite_range_of_injective hcode_inj).to_subtype
  let isoNat : ℕ ≃o Set.range code := Nat.Subtype.orderIsoOfNat (Set.range code)
  let eqvRange : CountableTreeSeq n ≃ Set.range code := Equiv.ofInjective code hcode_inj
  let σ : ℕ ≃ CountableTreeSeq n := isoNat.toEquiv.trans eqvRange.symm
  have hσ_lt : ∀ {a b : CountableTreeSeq n}, w a < w b → σ.symm a < σ.symm b := fun {a b} hab ↦
    isoNat.symm.strictMono (show (eqvRange a : ℕ) < (eqvRange b : ℕ) from hcode_lt hab)
  have hσ0 : σ 0 = rootTreeSeq n := by
    have hsymm0 : σ.symm (rootTreeSeq n) = 0 := by
      by_contra hne
      have hne_root : σ 0 ≠ rootTreeSeq n := fun h ↦ hne (by simp [← h])
      have hlen_pos : 1 ≤ (σ 0).1.length :=
        List.length_pos_of_ne_nil fun h ↦ hne_root (Subtype.ext (by simp [h]))
      have hw_lt : w (rootTreeSeq n) < w (σ 0) := by
        dsimp only [w]; simp only [val_rootTreeSeq, List.length_nil, List.sum_nil, add_zero]; omega
      have hlt := hσ_lt hw_lt; simp at hlt
    rw [← hsymm0, σ.apply_symm_apply]
  refine ⟨σ, hσ0, isCompatibleTreeOrder_iff_symm_lt.mpr fun s t hst ↦ ?_, fun p hp m₁ m₂ hm ↦ ?_⟩
  · rcases isTreeStrictAncestor_iff_prefix_and_length_lt.mp hst with ⟨⟨u, hu⟩, hlt⟩
    have hsum : s.1.sum ≤ t.1.sum := by rw [← hu, List.sum_append]; exact Nat.le_add_right _ _
    exact hσ_lt (by dsimp only [w]; omega)
  · exact hσ_lt (by simp [w, val_childTreeSeq]; omega)

private structure BiorthState (n : ℕ) (X : Type u) [NormedAddCommGroup X]
    (σ : ℕ ≃ CountableTreeSeq n) (i : ℕ) where
  node : CountableTreeSeq n
  vec : X
  length_eq : node.1.length = (σ i).1.length
  norm_eq : 0 < i → ‖vec‖ = 1

/-- Compatible-ordering Mazur selection along a full subtree of any weak$^*$-null tree with
non-root norms `≥ 1`. -/
private lemma exists_almostBiorthogonal_fullSubtree {X : Type u} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {n : ℕ} (hn : 1 ≤ n) {δ : ℝ} (hδ : 0 < δ)
    {zStar : CountableTreeSeq n → StrongDual ℝ X}
    (hz_null : IsWeakStarNullTree zStar)
    (hz_sep : ∀ s : CountableTreeSeq n, s ≠ rootTreeSeq n → 1 ≤ ‖zStar s‖) :
    ∃ (φ : FullSubtreeEmb n Set.univ) (x : CountableTreeSeq n → X),
      (∀ s : CountableTreeSeq n, s ≠ rootTreeSeq n → ‖x s‖ = 1) ∧
      (∀ s : CountableTreeSeq n, s ≠ rootTreeSeq n →
        (1 / 3) * ‖zStar (φ.toFun s)‖ ≤ zStar (φ.toFun s) (x s)) ∧
      (∀ s t : CountableTreeSeq n, s ≠ t → |zStar (φ.toFun s) (x t)| ≤ δ) := by
  classical
  obtain ⟨σ, hσ0, hσ_compat, hσ_sib⟩ := exists_siblingMonotone_compatibleOrder hn
  have hσ_pos_len : ∀ {i : ℕ}, 0 < i → 0 < (σ i).1.length := fun {i} hi ↦
    List.length_pos_of_ne_nil fun h ↦ by
      have hne : σ i ≠ rootTreeSeq n := fun hr ↦ by
        have := σ.injective (hr.trans hσ0.symm); omega
      exact hne (Subtype.ext (by simp [h]))
  have hσ_ne_root_pos : ∀ {s : CountableTreeSeq n}, s ≠ rootTreeSeq n → 0 < σ.symm s :=
    fun {s} hs ↦ Nat.pos_of_ne_zero fun h0 ↦
      hs (by simpa [h0, hσ0] using (σ.apply_symm_apply s).symm)
  have hparent_lt : ∀ i : ℕ, 0 < i →
      σ.symm (truncTreeSeq (σ i) ((σ i).1.length - 1)) < i := fun i hi ↦ by
    have hlen_pos := hσ_pos_len hi
    have hanc : IsTreeStrictAncestor (truncTreeSeq (σ i) ((σ i).1.length - 1)) (σ i) := by
      rw [isTreeStrictAncestor_iff_prefix_and_length_lt]
      refine ⟨by rw [val_truncTreeSeq]; exact List.take_prefix _ _, ?_⟩
      simp only [val_truncTreeSeq, List.length_take]; omega
    simpa using (isCompatibleTreeOrder_iff_symm_lt.mp hσ_compat) hanc
  let StepPred (i : ℕ) (prev : ∀ j < i, BiorthState n X σ j) (st : BiorthState n X σ i) : Prop :=
    (0 < i → (1 / 3) * ‖zStar st.node‖ ≤ zStar st.node st.vec) ∧
    (i = 0 → st.node = rootTreeSeq n) ∧
    (∀ hi : 0 < i,
      let p := truncTreeSeq (σ i) ((σ i).1.length - 1)
      let i₀ := σ.symm p
      have hi₀ : i₀ < i := hparent_lt i hi
      have hlen_lt : (prev i₀ hi₀).node.1.length < n := by
        rw [(prev i₀ hi₀).length_eq, σ.apply_symm_apply]
        have := hσ_pos_len hi; have := (σ i).2
        simp only [p, val_truncTreeSeq, List.length_take]; omega
      ∃ m' : ℕ,
        st.node = childTreeSeq (prev i₀ hi₀).node m' hlen_lt ∧
        (∀ (j : ℕ) (hj : j < i), (prev j hj).node.1.getLastD 0 < m') ∧
        (∀ (j : ℕ) (hj : j < i), |zStar st.node (prev j hj).vec| ≤ δ) ∧
        (∀ (j : ℕ) (hj : j < i), zStar (prev j hj).node st.vec = 0))
  have hstep_ex : ∀ (i : ℕ) (prev : ∀ j < i, BiorthState n X σ j), ∃ st, StepPred i prev st := by
    intro i prev
    by_cases hi : i = 0
    · exact ⟨⟨rootTreeSeq n, 0, by rw [hi, hσ0], fun h ↦ absurd hi (ne_of_gt h)⟩,
        fun h ↦ absurd hi (ne_of_gt h), fun _ ↦ rfl, fun h ↦ absurd hi (ne_of_gt h)⟩
    · have hi_pos : 0 < i := Nat.pos_of_ne_zero hi
      let p := truncTreeSeq (σ i) ((σ i).1.length - 1)
      let i₀ := σ.symm p
      have hi₀ : i₀ < i := hparent_lt i hi_pos
      have hlen_pos : 0 < (σ i).1.length := hσ_pos_len hi_pos
      have hp_len : p.1.length = (σ i).1.length - 1 := by
        simp only [p, val_truncTreeSeq, List.length_take]; omega
      have hlen_lt : (prev i₀ hi₀).node.1.length < n := by
        rw [(prev i₀ hi₀).length_eq, σ.apply_symm_apply, hp_len]
        have := (σ i).2; omega
      let parentNode := (prev i₀ hi₀).node
      let seqStar : ℕ → StrongDual ℝ X := fun k ↦ zStar (childTreeSeq parentNode k hlen_lt)
      have hseq_null : ∀ y : X, Tendsto (fun k ↦ seqStar k y) atTop (𝓝 0) :=
        (isWeakStarNullTree_iff.mp hz_null) parentNode hlen_lt
      have hseq_norm : ∀ k : ℕ, 1 ≤ ‖seqStar k‖ := fun k ↦
        hz_sep _ (childTreeSeq_ne_root parentNode k hlen_lt)
      let F : Finset (StrongDual ℝ X) :=
        Finset.univ.image (fun j : Fin i ↦ zStar (prev j.1 j.2).node)
      obtain ⟨w, hw_norm, hw_ker, hw_eps, _⟩ :=
        mazur_weakStarNull_kernel_lemma hseq_null hseq_norm F
      have hev_eval : ∀ᶠ k in atTop, (1 / 3) * ‖seqStar k‖ ≤ seqStar k (w k) :=
        (hw_eps (1 / 6) (by norm_num)).mono fun k hk ↦ by linarith
      let M₀ : ℕ := Finset.univ.sup (fun j : Fin i ↦ (prev j.1 j.2).node.1.getLastD 0)
      have hev_small : ∀ᶠ k in atTop, ∀ j : Fin i, |seqStar k (prev j.1 j.2).vec| ≤ δ := by
        refine Filter.eventually_all.mpr fun j ↦ ?_
        obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp (hseq_null (prev j.1 j.2).vec) δ hδ
        exact eventually_atTop.mpr ⟨K, fun k hk ↦ by
          have := hK k hk; rw [Real.dist_eq, sub_zero] at this; exact this.le⟩
      obtain ⟨m', hm'_eval, hm'_gt, hm'_small⟩ :=
        (hev_eval.and ((eventually_gt_atTop M₀).and hev_small)).exists
      let node' : CountableTreeSeq n := childTreeSeq parentNode m' hlen_lt
      have hnode'_len : node'.1.length = (σ i).1.length := by
        calc node'.1.length = parentNode.1.length + 1 := by simp [node']
          _ = (σ i₀).1.length + 1 := by rw [(prev i₀ hi₀).length_eq]
          _ = p.1.length + 1 := by rw [σ.apply_symm_apply]
          _ = (σ i).1.length := by omega
      refine ⟨⟨node', w m', hnode'_len, fun _ ↦ hw_norm m'⟩, fun _ ↦ hm'_eval,
        fun h0 ↦ absurd h0 hi, fun _ ↦ ?_⟩
      refine ⟨m', rfl, fun j hj ↦ lt_of_le_of_lt
          (Finset.le_sup (f := fun t : Fin i ↦ (prev t.1 t.2).node.1.getLastD 0)
            (Finset.mem_univ ⟨j, hj⟩)) hm'_gt,
        fun j hj ↦ hm'_small ⟨j, hj⟩,
        fun j hj ↦ hw_ker m' (zStar (prev j hj).node)
          (Finset.mem_image.mpr ⟨⟨j, hj⟩, Finset.mem_univ _, rfl⟩)⟩
  let build : ∀ i : ℕ, BiorthState n X σ i :=
    Nat.strongRec fun i prev ↦ (hstep_ex i prev).choose
  have hbuild_spec : ∀ i : ℕ, StepPred i (fun j _ ↦ build j) (build i) := fun i ↦ by
    have heq : build i = (hstep_ex i fun j _ ↦ build j).choose := Nat.strongRec_eq _ i
    rw [heq]; exact (hstep_ex i fun j _ ↦ build j).choose_spec
  let φ : FullSubtreeEmb n Set.univ :=
    { toFun := fun s ↦ (build (σ.symm s)).node
      mem_range' := fun _ ↦ trivial
      length_eq := fun s ↦ by rw [(build (σ.symm s)).length_eq, σ.apply_symm_apply]
      map_root := by
        have h0 : σ.symm (rootTreeSeq n) = 0 := σ.injective (by simp [hσ0])
        rw [h0]; exact (hbuild_spec 0).2.1 rfl
      childIdx := fun s hs k ↦ (build (σ.symm (childTreeSeq s k hs))).node.1.getLastD 0
      strictMono_childIdx := fun s hs k₁ k₂ hk ↦ by
        let j := σ.symm (childTreeSeq s k₁ hs)
        let i := σ.symm (childTreeSeq s k₂ hs)
        have hji : j < i := hσ_sib s hs hk
        obtain ⟨m', hm'_eq, hm'_gt, _, _⟩ :=
          (hbuild_spec i).2.2 (lt_of_le_of_lt (Nat.zero_le _) hji)
        have hlast : (build i).node.1.getLastD 0 = m' := by
          rw [hm'_eq, val_childTreeSeq, List.getLastD_concat]
        dsimp only
        rw [show (build (σ.symm (childTreeSeq s k₂ hs))).node.1.getLastD 0 = m' from hlast]
        exact hm'_gt j hji
      map_child := fun s hs k ↦ by
        let i := σ.symm (childTreeSeq s k hs)
        obtain ⟨m', hm'_eq, _, _, _⟩ :=
          (hbuild_spec i).2.2 (hσ_ne_root_pos (childTreeSeq_ne_root s k hs))
        have hlast : (build i).node.1.getLastD 0 = m' := by
          rw [hm'_eq, val_childTreeSeq, List.getLastD_concat]
        have hp_eq : truncTreeSeq (σ i) ((σ i).1.length - 1) = s := by
          rw [show σ i = childTreeSeq s k hs from σ.apply_symm_apply _]
          ext; simp [val_childTreeSeq]
        apply Subtype.ext
        have hnode := congrArg Subtype.val hm'_eq
        dsimp only at hnode
        rw [val_childTreeSeq, hp_eq] at hnode
        rw [val_childTreeSeq,
          show (build (σ.symm (childTreeSeq s k hs))).node.1.getLastD 0 = m' from hlast]
        exact hnode }
  let xTree : CountableTreeSeq n → X := fun s ↦ (build (σ.symm s)).vec
  refine ⟨φ, xTree, fun s hs ↦ (build (σ.symm s)).norm_eq (hσ_ne_root_pos hs),
    fun s hs ↦ (hbuild_spec (σ.symm s)).1 (hσ_ne_root_pos hs), fun s t hst ↦ ?_⟩
  have hne : σ.symm s ≠ σ.symm t := fun h ↦ hst (σ.symm.injective h)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · obtain ⟨_, _, _, _, hzero⟩ :=
      (hbuild_spec (σ.symm t)).2.2 (lt_of_le_of_lt (Nat.zero_le _) hlt)
    have h0 : zStar (φ.toFun s) (xTree t) = 0 := hzero (σ.symm s) hlt
    rw [h0, abs_zero]; exact hδ.le
  · obtain ⟨_, _, _, hsmall, _⟩ :=
      (hbuild_spec (σ.symm s)).2.2 (lt_of_le_of_lt (Nat.zero_le _) hgt)
    exact hsmall (σ.symm t) hgt

/-- **Theorem 2.6**: if `X` is a separable normed space whose dual satisfies property `(*)`, then
`ℓ_∞^n` belongs to the exact `n`-th weak$^*$ asymptotic structure of `StrongDual ℝ X` for every
`n ≥ 1`. -/
theorem inWeakStarAsymptoticStructureExact_ellInfty_of_hasPropertyStar
    {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [SeparableSpace X]
    (hStar : HasPropertyStar X) :
    ∀ n : ℕ, 1 ≤ n → InWeakStarAsymptoticStructureExact (X := X) (lpBasis ⊤ n) := by
  obtain ⟨ε₀, hε₀, htrees⟩ := hasPropertyStar_iff.mp hStar
  let M : ℝ := max 1 (2 / ε₀)
  have hM1 : 1 ≤ M := le_max_left 1 (2 / ε₀)
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM1
  have hD1 : 1 ≤ 6 * M := by linarith
  refine inWeakStarAsymptoticStructureExact_lp_of_bounded (X := X) (p := ⊤) hD1 fun n hn ↦ ?_
  refine inWeakStarAsymptoticStructure_of_exists_tree hD1 (linearIndependent_lpBasis ⊤ n)
    (fun i ↦ norm_lpBasis ⊤ i) fun ε hε ↦ ?_
  obtain ⟨δ, hδ_pos, hδ_le⟩ := exists_small_delta hn
  obtain ⟨wStar, hw_null, hw_root, hw_sep, hw_sign⟩ := htrees n hn
  let zStar : CountableTreeSeq n → StrongDual ℝ X := fun s ↦ ε₀⁻¹ • wStar s
  have hz_null : IsWeakStarNullTree zStar := by
    rw [isWeakStarNullTree_iff]
    intro t ht y
    simpa only [zStar, smul_apply, smul_eq_mul, mul_zero] using
      ((isWeakStarNullTree_iff.mp hw_null) t ht y).const_mul ε₀⁻¹
  have hz_sep : ∀ s : CountableTreeSeq n, s ≠ rootTreeSeq n → 1 ≤ ‖zStar s‖ := fun s hs ↦ by
    dsimp only [zStar]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hε₀), le_inv_mul_iff₀ hε₀, mul_one]
    exact hw_sep s hs
  have hz_sign : ∀ (s : CountableTreeSeq n) (_hs : s.1.length = n) (sign : Fin n → ℝ),
      (∀ i : Fin n, |sign i| = 1) →
        ‖∑ i : Fin n, sign i • zStar (truncTreeSeq s (i.1 + 1))‖ ≤ M := fun s hs sign hsign ↦ by
    have hw_branch : ‖∑ i : Fin n, sign i • wStar (truncTreeSeq s (i.1 + 1))‖ ≤ 2 := by
      have h1 := hw_sign s hs sign hsign
      have hdiff : (∑ i : Fin n, sign i • wStar (truncTreeSeq s (i.1 + 1))) =
          (wStar (rootTreeSeq n) + ∑ i : Fin n, sign i • wStar (truncTreeSeq s (i.1 + 1))) -
            wStar (rootTreeSeq n) := by abel
      rw [hdiff]
      linarith [norm_sub_le
        (wStar (rootTreeSeq n) + ∑ i : Fin n, sign i • wStar (truncTreeSeq s (i.1 + 1)))
        (wStar (rootTreeSeq n))]
    have hfactor : (∑ i : Fin n, sign i • zStar (truncTreeSeq s (i.1 + 1))) =
        ε₀⁻¹ • ∑ i : Fin n, sign i • wStar (truncTreeSeq s (i.1 + 1)) := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [zStar]; rw [smul_comm]
    rw [hfactor, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hε₀)]
    calc ε₀⁻¹ * ‖∑ i : Fin n, sign i • wStar (truncTreeSeq s (i.1 + 1))‖
        ≤ ε₀⁻¹ * 2 := mul_le_mul_of_nonneg_left hw_branch (inv_nonneg.mpr hε₀.le)
      _ = 2 / ε₀ := by ring
      _ ≤ M := le_max_right 1 (2 / ε₀)
  obtain ⟨φ, x, hx_norm, hx_diag, hx_off⟩ :=
    exists_almostBiorthogonal_fullSubtree hn hδ_pos hz_null hz_sep
  let xStar : CountableTreeSeq n → StrongDual ℝ X := fun s ↦ zStar (φ.toFun s)
  have hxStar_null : IsWeakStarNullTree xStar := φ.isWeakStarNullTree_comp hz_null
  have hxStar_sep : ∀ s : CountableTreeSeq n, s ≠ rootTreeSeq n → 1 ≤ ‖xStar s‖ := fun s hs ↦
    hz_sep (φ.toFun s) fun h ↦ hs (φ.injective (h.trans φ.map_root.symm))
  let y : NonRootTreeSeq n → StrongDual ℝ X := fun s ↦ ‖xStar s.1‖⁻¹ • xStar s.1
  have hy_null : IsWeakStarNullUnrootedTree y :=
    isWeakStarNullUnrootedTree_normalize one_pos hxStar_null hxStar_sep
  have hy_norm : ∀ s : NonRootTreeSeq n, ‖y s‖ = 1 := fun s ↦ by
    have hpos : 0 < ‖xStar s.1‖ := lt_of_lt_of_le zero_lt_one (hxStar_sep s.1 s.2)
    simp [y, norm_smul, norm_inv, inv_mul_cancel₀ hpos.ne']
  refine ⟨y, hy_null, hy_norm, fun s hs ↦ ?_⟩
  let f : Fin n → StrongDual ℝ X := fun i ↦ xStar (truncTreeSeq s (i.1 + 1))
  let xv : Fin n → X := fun i ↦ x (truncTreeSeq s (i.1 + 1))
  have hf_sign : ∀ sign : Fin n → ℝ, (∀ i : Fin n, |sign i| = 1) →
      ‖∑ i : Fin n, sign i • f i‖ ≤ M := fun sign hsign ↦ by
    have hsum : (∑ i : Fin n, sign i • f i) =
        ∑ i : Fin n, sign i • zStar (truncTreeSeq (φ.toFun s) (i.1 + 1)) :=
      Finset.sum_congr rfl fun i _ ↦ by dsimp only [f, xStar]; rw [φ.map_trunc]
    rw [hsum]
    exact hz_sign (φ.toFun s) (by rw [φ.length_eq]; exact hs) sign hsign
  have hEq := areEquivTuples_lpInfty_of_almostBiorthogonal hn hM_pos hδ_pos hδ_le
    (fun i ↦ hxStar_sep _ (truncTreeSeq_succ_ne_root (by omega)))
    (fun i ↦ hx_norm _ (truncTreeSeq_succ_ne_root (by omega)))
    (fun i ↦ hx_diag _ (truncTreeSeq_succ_ne_root (by omega)))
    (fun i j hij ↦ hx_off _ _ fun heq ↦ hij <| Fin.ext <| by
      have hlen := congrArg (fun t : CountableTreeSeq n ↦ t.1.length) heq
      simp only [val_truncTreeSeq, List.length_take, hs] at hlen
      omega)
    hf_sign
  refine areEquivTuples_mono ?_ hEq
  nlinarith

end Theorem26

/-! ### Section 2.3: Theorem 2.7 -/

section Theorem27

/-- **Theorem 2.7**: if `X` is a normed space with separable dual `StrongDual ℝ X`, an
unconditional asymptotic structure, and `Sz(X) > ω`, then `ℓ_1^n` belongs to the exact `n`-th
asymptotic structure of `X` for every `n ≥ 1`. -/
theorem inWeakAsymptoticStructureExact_ellOne_of_omega_lt_szlenkIndex
    {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [SeparableSpace (StrongDual ℝ X)]
    (hUAS : HasWeakUncondAsymptoticStructure X)
    (hSz : (Ordinal.omega0 : WithTop Ordinal.{u}) < szlenkIndex ℝ X) :
    ∀ n : ℕ, 1 ≤ n → InWeakAsymptoticStructureExact (X := X) (lpBasis 1 n) := by
  obtain ⟨C₀, hC₀⟩ := hasWeakUncondAsymptoticStructure_iff.mp hUAS
  have hFTP : HasWeakUncondFiniteTreePropertyWith X (C₀ + 1) :=
    hasWeakUncondFiniteTreePropertyWith_of_asymptoticStructureWith hC₀ one_pos
  set C : ℝ := C₀ + 1
  have hC1 : 1 ≤ C := (hasWeakUncondFiniteTreePropertyWith_iff.mp hFTP).1
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one hC1
  have hD1 : 1 ≤ 36 * C := by linarith
  refine inWeakAsymptoticStructureExact_lp_of_bounded (X := X) (p := 1) hD1 fun n hn ↦ ?_
  refine inWeakAsymptoticStructure_of_exists_tree hD1 (linearIndependent_lpBasis 1 n)
    (fun i ↦ norm_lpBasis 1 i) fun ε hε ↦ ?_
  obtain ⟨δ, hδ_pos, hδ_le⟩ := exists_small_delta hn
  obtain ⟨xStar, x, _, _, hx_null, hx_norm, hx_sep, hx_sum, hx_diag, hx_off⟩ :=
    exists_almostBiorthogonal_weakNull_tree_of_omega_lt_szlenkIndex hSz hn hδ_pos
  let u : NonRootTreeSeq n → X := fun s ↦ x s.1
  have hu_null : IsWeakNullUnrootedTree u := by
    rw [isWeakNullUnrootedTree_iff]
    intro t ht f
    exact (isWeakNullTree_iff.mp hx_null) t ht f
  have hu_norm : ∀ s : NonRootTreeSeq n, ‖u s‖ = 1 := fun s ↦ hx_norm s.1
  obtain ⟨T, _hT, φ, hφ_unc⟩ := exists_fullSubtreeEmb_uncond_weak hFTP hn hu_null hu_norm
  let y : NonRootTreeSeq n → X :=
    fun s ↦ u ⟨φ.toFun s.1, fun h ↦ s.2 (φ.injective (h.trans φ.map_root.symm))⟩
  refine ⟨y, φ.isWeakNullUnrootedTree_comp hu_null, fun s ↦ hu_norm _, fun s hs ↦ ?_⟩
  let b : Fin n → X := fun i ↦ x (truncTreeSeq (φ.toFun s) (i.1 + 1))
  let f : Fin n → StrongDual ℝ X := fun i ↦ xStar (truncTreeSeq (φ.toFun s) (i.1 + 1))
  have hbranch_eq : (fun i : Fin n ↦ y ⟨truncTreeSeq s (i.1 + 1),
      truncTreeSeq_succ_ne_root (by omega)⟩) = b := by
    funext i; dsimp only [y, u, b]; rw [φ.map_trunc]
  rw [hbranch_eq]
  have hb_unc : IsUnconditionalTuple C b := hφ_unc s hs
  have hf_sum : ‖∑ j : Fin n, f j‖ ≤ 6 :=
    norm_nonroot_branch_sum_le_six hx_sum (by rw [φ.length_eq]; exact hs)
  have hEq : AreEquivTuples (36 * C) b (lpBasis 1 n) := by
    rw [areEquivTuples_iff]
    refine ⟨36 * C, 1, by linarith, one_pos, by linarith, fun a ↦ ?_⟩
    rw [sum_smul_lpBasis, norm_lpOne_eq_sum]
    constructor
    · let sign : Fin n → ℝ := fun i ↦ if 0 ≤ a i then 1 else -1
      have hsign_abs : ∀ i : Fin n, |sign i| = 1 := fun i ↦ by
        dsimp only [sign]; split_ifs <;> norm_num
      have hsign_mul : ∀ i : Fin n, sign i * a i = |a i| := fun i ↦ by
        dsimp only [sign]; split_ifs with h
        · rw [one_mul, abs_of_nonneg h]
        · rw [neg_one_mul, abs_of_neg (not_le.mp h)]
      have hunc_a : ‖∑ i : Fin n, |a i| • b i‖ ≤ C * ‖∑ i : Fin n, a i • b i‖ := by
        have h1 := (isUnconditionalTuple_iff.mp hb_unc) a sign hsign_abs
        simpa only [hsign_mul] using h1
      let F : StrongDual ℝ X := ∑ j : Fin n, f j
      let v : X := ∑ i : Fin n, |a i| • b i
      have hFv_le : F v ≤ 6 * ‖v‖ := by
        calc F v ≤ |F v| := le_abs_self _
          _ ≤ ‖F‖ * ‖v‖ := F.le_opNorm v
          _ ≤ 6 * ‖v‖ := mul_le_mul_of_nonneg_right hf_sum (norm_nonneg v)
      have hFv_ge : (1 / 6 : ℝ) * ∑ i : Fin n, |a i| ≤ F v := by
        have hFv_eq : F v = ∑ i : Fin n, |a i| * (∑ j : Fin n, f j (b i)) := by
          simp only [v, map_sum, map_smul, smul_eq_mul, F, FunLike.coe_sum, Finset.sum_apply]
        rw [hFv_eq, Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hdiag_i : (1 / 3 : ℝ) ≤ f i (b i) := by
          have hsep_i : 1 ≤ ‖f i‖ :=
            hx_sep _ (truncTreeSeq_succ_ne_root (by rw [φ.length_eq]; omega))
          linarith [hx_diag (truncTreeSeq (φ.toFun s) (i.1 + 1))]
        have hoff_i : -(n : ℝ) * δ ≤ ∑ j ∈ Finset.univ.erase i, f j (b i) := by
          have hterm : ∀ j ∈ Finset.univ.erase i, -δ ≤ f j (b i) := fun j hj ↦ by
            have hji : j ≠ i := (Finset.mem_erase.mp hj).1
            have hne : truncTreeSeq (φ.toFun s) (j.1 + 1) ≠
                truncTreeSeq (φ.toFun s) (i.1 + 1) := fun heq ↦ hji <| Fin.ext <| by
              have hlen := congrArg (fun t : CountableTreeSeq n ↦ t.1.length) heq
              simp only [val_truncTreeSeq, List.length_take, φ.length_eq, hs] at hlen
              omega
            exact neg_le_of_abs_le (hx_off _ _ hne)
          have hsum_ge := Finset.sum_le_sum hterm
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ i),
            Finset.card_univ, Fintype.card_fin] at hsum_ge
          have hcard : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (Nat.sub_le n 1)
          nlinarith
        have hinner : (1 / 6 : ℝ) ≤ ∑ j : Fin n, f j (b i) := by
          rw [← Finset.add_sum_erase Finset.univ (fun j ↦ f j (b i)) (Finset.mem_univ i)]
          linarith
        calc (1 / 6 : ℝ) * |a i| = |a i| * (1 / 6 : ℝ) := mul_comm _ _
          _ ≤ |a i| * ∑ j : Fin n, f j (b i) := mul_le_mul_of_nonneg_left hinner (abs_nonneg _)
      have h36 : (1 / 36 : ℝ) * ∑ i : Fin n, |a i| ≤ C * ‖∑ i : Fin n, a i • b i‖ := by
        dsimp only [v] at hFv_le hFv_ge
        linarith
      rw [inv_mul_le_iff₀ (by linarith : (0 : ℝ) < 36 * C)]
      linarith
    · rw [one_mul]
      calc ‖∑ i : Fin n, a i • b i‖ ≤ ∑ i : Fin n, ‖a i • b i‖ := norm_sum_le _ _
        _ = ∑ i : Fin n, |a i| := Finset.sum_congr rfl fun i _ ↦ by
            rw [norm_smul, Real.norm_eq_abs, hx_norm _, mul_one]
  refine areEquivTuples_mono ?_ hEq
  nlinarith

end Theorem27

end Papers.arxiv_2104_10494

end
