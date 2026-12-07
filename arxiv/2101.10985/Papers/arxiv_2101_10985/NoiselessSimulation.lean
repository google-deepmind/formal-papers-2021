module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Péter E. Frenkel, "Classical simulations of
   communication channels", arXiv:2101.10985 (v4), https://arxiv.org/abs/2101.10985, DOI:
   https://doi.org/10.22331/q-2022-06-29-751. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2101_10985.Defs
public import Papers.arxiv_2101_10985.NoisyQuantum

import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Convex.Majorization

/-!
# Noiseless Classical Simulation of Noisy Channels

Formalizes Section 3 (``, ``) in Péter E. Frenkel,
*Classical simulations of communication channels* (`arXiv:2101.10985v4`), including the equivalence
of noiseless quantum and classical channels (`[FW, Theorem 3]`), Theorem 3.1 characterizing when a
`K`-noisy channel can be simulated by a noiseless `d`-state classical or `d`-level quantum channel,
and Corollary 3.2 computing the signalling dimension of `δ`-noisy channels.

## Main declarations
- `Papers.arxiv_2101_10985.canSimulate_iff_of_channelEquiv_left`,
  `Papers.arxiv_2101_10985.canSimulate_iff_of_channelEquiv_right`,
  `Papers.arxiv_2101_10985.signDim_eq_of_channelEquiv`:
  simulation and signalling-dimension invariance under channel equivalence.
- `Papers.arxiv_2101_10985.channelEquiv_quantum_classical`:
  equivalence of `quantumChannel d` and `classicalChannel d` (`[FW, Theorem 3]`).
- `Papers.arxiv_2101_10985.monotone_prefixSum_le_sum`:
  prefix-sum minimum inequality for monotone vectors.
- `Papers.arxiv_2101_10985.canSimulate_kNoisyClassical_classical_iff`,
  `Papers.arxiv_2101_10985.canSimulate_kNoisyQuantum_classical_iff`,
  `Papers.arxiv_2101_10985.canSimulate_kNoisyClassical_quantum_iff`,
  `Papers.arxiv_2101_10985.canSimulate_kNoisyQuantum_quantum_iff`:
  Theorem 3.1 (``), characterization of noiseless `d`-state / level-`d` simulation.
- `Papers.arxiv_2101_10985.signDim_deltaClassicalChannel`,
  `Papers.arxiv_2101_10985.signDim_deltaQuantumChannel`:
  Corollary 3.2 (``), `sign.dim = ⌈(1 - δ) n + δ⌉`.

## Source correspondence
- `channelEquiv_quantum_classical`: `main.tex`,
  Introduction (line 106) and Section 3 (line 374, citing `[FW, Theorem 3]`).
- `canSimulate_kNoisyClassical_classical_iff` and quantum variants:
  `main.tex`, Section 3, Theorem 3.1 (``,
  lines 374–381).
- `signDim_deltaClassicalChannel`, `signDim_deltaQuantumChannel`:
  `main.tex`, Section 3, Corollary 3.2 (``,
  lines 385–391).

## Formalization Notes
None.
-/

namespace Papers.arxiv_2101_10985

open scoped BigOperators Matrix ComplexOrder

public section

/-! ### Basic Channel Equivalence Transfers and `[FW, Theorem 3]` -/

/-- Equivalent channels can simulate the same target channels. -/
theorem canSimulate_iff_of_channelEquiv_left {Q₁ Q₂ C : Channel} (h : ChannelEquiv Q₁ Q₂) :
    CanSimulate Q₁ C ↔ CanSimulate Q₂ C :=
  ⟨fun h₁ ↦ h.2.trans h₁, fun h₂ ↦ h.1.trans h₂⟩

/-- Being simulated by a channel is invariant under channel equivalence on the right. -/
theorem canSimulate_iff_of_channelEquiv_right {Q C₁ C₂ : Channel} (h : ChannelEquiv C₁ C₂) :
    CanSimulate Q C₁ ↔ CanSimulate Q C₂ :=
  ⟨fun h₁ ↦ h₁.trans h.1, fun h₂ ↦ h₂.trans h.2⟩

/-- Equivalent channels have the same signalling dimension. -/
theorem signDim_eq_of_channelEquiv {Q₁ Q₂ : Channel} (h : ChannelEquiv Q₁ Q₂) :
    signDim Q₁ = signDim Q₂ := by
  simp only [signDim_def, canSimulate_iff_of_channelEquiv_left h]

private lemma kNoisyClassical_subset_convexHull_classical {n k l : ℕ}
    {K : Set (Fin n → ℝ)} (hK : K ⊆ simplex n) :
    kNoisyClassicalChannel K k l ⊆ convexHull ℝ (classicalChannel n k l) := by
  classical
  rintro A ⟨E, X, hE01, hX, rfl⟩
  have hEX : E * X =
      ∑ f : Fin l → Fin n, (∏ j : Fin l, X (f j) j) •
        (E * Matrix.of fun r j ↦ if r = f j then (1 : ℝ) else 0) := by
    have hX_eq : X = ∑ f : Fin l → Fin n, (∏ j : Fin l, X (f j) j) •
        Matrix.of fun r j ↦ if r = f j then (1 : ℝ) else 0 := by
      ext r j
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply]
      let g : Fin l → Fin n → ℝ := fun j' m ↦
        if j' = j then (if m = r then X r j else 0) else X m j'
      have hprod := (Finset.prod_univ_sum
        (t := fun _ : Fin l ↦ (Finset.univ : Finset (Fin n))) g).symm
      have huniv :
          Fintype.piFinset (fun _ : Fin l ↦ (Finset.univ : Finset (Fin n))) = Finset.univ := by
        ext f; simp
      rw [huniv] at hprod
      have hlhs : ∀ f : Fin l → Fin n, (∏ j' : Fin l, g j' (f j')) =
          (∏ j' : Fin l, X (f j') j') * if r = f j then (1 : ℝ) else 0 := fun f ↦ by
        rw [← Finset.mul_prod_erase Finset.univ (fun j' ↦ g j' (f j')) (Finset.mem_univ j)]
        have her : (∏ j' ∈ Finset.univ.erase j, g j' (f j')) =
            ∏ j' ∈ Finset.univ.erase j, X (f j') j' :=
          Finset.prod_congr rfl fun j' hj' ↦ by simp [g, (Finset.mem_erase.mp hj').1]
        have hgj : g j (f j) = X r j * if r = f j then 1 else 0 := by
          by_cases hr : f j = r
          · simp [g, hr, eq_comm]
          · simp [g, hr, Ne.symm hr]
        rw [hgj, her]
        by_cases hr : r = f j
        · subst hr
          have hw := Finset.mul_prod_erase Finset.univ (fun j' ↦ X (f j') j') (Finset.mem_univ j)
          simpa using hw
        · simp [hr]
      have hrhs : (∏ j' : Fin l, ∑ m : Fin n, g j' m) = X r j := by
        rw [← Finset.prod_erase_mul Finset.univ (fun j' ↦ ∑ m : Fin n, g j' m) (Finset.mem_univ j)]
        have her : (∏ j' ∈ Finset.univ.erase j, ∑ m : Fin n, g j' m) = 1 :=
          Finset.prod_eq_one fun j' hj' ↦ by
            simp [g, (Finset.mem_erase.mp hj').1, (hK (hX j')).2]
        rw [her, one_mul]
        simp [g]
      simp_rw [hlhs] at hprod
      rw [hprod, hrhs]
    conv_lhs => rw [hX_eq]
    rw [Matrix.mul_sum]
    exact Finset.sum_congr rfl fun f _ ↦ Matrix.mul_smul E (∏ j : Fin l, X (f j) j) _
  have hw_nn : ∀ f : Fin l → Fin n, 0 ≤ ∏ j : Fin l, X (f j) j := fun f ↦
    Finset.prod_nonneg fun j _ ↦ (hK (hX j)).1 (f j)
  have hw_sum : ∑ f : Fin l → Fin n, ∏ j : Fin l, X (f j) j = 1 := by
    have hprod := (Finset.prod_univ_sum
      (t := fun _ : Fin l ↦ (Finset.univ : Finset (Fin n))) (fun j m ↦ X m j)).symm
    have huniv :
        Fintype.piFinset (fun _ : Fin l ↦ (Finset.univ : Finset (Fin n))) = Finset.univ := by
      ext f; simp
    rw [huniv] at hprod
    rw [hprod]
    exact Finset.prod_eq_one fun j _ ↦ (hK (hX j)).2
  have hB_mem : ∀ f : Fin l → Fin n,
      (E * Matrix.of fun r j ↦ if r = f j then (1 : ℝ) else 0) ∈ classicalChannel n k l := by
    intro f
    let Ef : Matrix (Fin n) (Fin l) ℝ := Matrix.of fun r j ↦ if r = f j then 1 else 0
    have hEf_col : IsColStochastic Ef := ⟨fun r j ↦ by simp [Ef]; split_ifs <;> norm_num,
      fun j ↦ by simp [Ef]⟩
    have hmul_eq : ∀ i j, (E * Ef) i j = E i (f j) := fun i j ↦ by
      simp [Matrix.mul_apply, Ef]
    have hE_col_one : ∀ r : Fin n, ∃ i : Fin k, E i r = 1 := fun r ↦ by
      by_contra hall
      push Not at hall
      have h0 : ∀ i : Fin k, E i r = 0 := fun i ↦ (hE01.2 i r).resolve_right (hall i)
      have hsum := hE01.1.2 r
      simp [h0] at hsum
    let rowOf : Fin n → Fin k := fun r ↦ (hE_col_one r).choose
    refine ⟨⟨hE01.1.mul hEf_col, fun i j ↦ ?_⟩,
      Finset.univ.image rowOf, Finset.card_image_le.trans (by simp), fun i hi j ↦ ?_⟩
    · rw [hmul_eq]; exact hE01.2 i (f j)
    · rw [hmul_eq]
      by_contra hne
      have h1 : E i (f j) = 1 := (hE01.2 i (f j)).resolve_left hne
      have hch := (hE_col_one (f j)).choose_spec
      have heq : rowOf (f j) = i := by
        by_contra hdiff
        have hsum := hE01.1.2 (f j)
        have hge : E i (f j) + E (rowOf (f j)) (f j) ≤ ∑ i', E i' (f j) :=
          Finset.add_le_sum (fun i' _ ↦ hE01.1.1 i' (f j))
            (Finset.mem_univ _) (Finset.mem_univ _) (Ne.symm hdiff)
        linarith
      exact hi (Finset.mem_image.mpr ⟨f j, Finset.mem_univ _, heq⟩)
  rw [hEX]
  exact (convex_convexHull ℝ (classicalChannel n k l)).sum_mem
    (fun f _ ↦ hw_nn f) hw_sum (fun f _ ↦ subset_convexHull ℝ _ (hB_mem f))

/-- **Frenkel–Weiner (`[FW, Theorem 3]`)**: the level-`d` quantum channel and the `d`-state
classical channel are equivalent for every `d : ℕ`. -/
theorem channelEquiv_quantum_classical (d : ℕ) :
    ChannelEquiv (quantumChannel d) (classicalChannel d) := by
  refine ⟨?_, canSimulate_classical_quantum d⟩
  intro k l hk hl A hA
  rcases hA with ⟨E, ρ, hE, hρ, rfl⟩
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact absurd (hρ ⟨0, hl⟩).nonempty (by simp)
  · have hmem : (Matrix.of fun i j ↦ Complex.re (Matrix.trace (E i * ρ j))) ∈
        kNoisyQuantumChannel (simplex d) k l := by
      refine ⟨E, ρ, hE, fun j ↦ ?_, rfl⟩
      rw [isKNoisyDensityMatrix_iff_of_isPermInvariant (isPermInvariant_simplex d)]
      refine ⟨hρ j, fun m ↦ (hρ j).posSemidef.eigenvaluesInc_nonneg _, ?_⟩
      simp only [Function.comp_apply]
      have htr : Complex.re (ρ j).trace = 1 := (hρ j).re_trace
      rw [← htr, (hρ j).isHermitian.trace_eq_sum_eigenvalues, Complex.re_sum]
      let e : Fin d ≃ Fin (Fintype.card (Fin d)) :=
        (finCongr (Fintype.card_fin d).symm).trans Fin.revPerm
      refine (Finset.sum_congr rfl fun m _ ↦ ?_).trans
        (Equiv.sum_comp (e.trans (Fintype.equivOfCardEq (by simp)))
          fun r ↦ (hρ j).isHermitian.eigenvalues r)
      simp only [Matrix.IsHermitian.eigenvaluesInc_def, Matrix.IsHermitian.eigenvalues, e,
        Equiv.trans_apply, Equiv.symm_apply_apply, Fin.revPerm_apply, finCongr_apply]
    have hsim := canSimulate_kNoisyQuantum_kNoisyClassical
      (convex_simplex d) (isPermInvariant_simplex d) (subset_refl _) k l hk hl hmem
    exact convexHull_min
      (fun B hB ↦ kNoisyClassical_subset_convexHull_classical (subset_refl _) hB)
      (convex_convexHull ℝ (classicalChannel d k l)) hsim

/-! ### Combinatorial Identities and Subset-Sum Bounds for Theorem 3.1 -/

private lemma card_powersetCard_subset_eq {n d r : ℕ} {S₁ : Finset (Fin n)}
    (hS₁ : S₁.card = d) (hdr : d ≤ r) (hrn : r ≤ n) :
    ((Finset.univ.powersetCard r : Finset (Finset (Fin n))).filter (S₁ ⊆ ·)).card =
      (n - d).choose (n - r) := by
  let Rc := Finset.univ \ S₁
  have hRc_card : Rc.card = n - d := by
    have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S₁)
    simp only [Finset.card_univ, Fintype.card_fin] at h
    dsimp only [Rc]
    omega
  have hbij : ((Finset.univ.powersetCard r : Finset (Finset (Fin n))).filter (S₁ ⊆ ·)).card =
      (Rc.powersetCard (r - d)).card := by
    refine Finset.card_bij (fun S _ ↦ S \ S₁) (fun S hS ↦ ?_) (fun S hS T hT hst ↦ ?_)
      (fun U hU ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_powersetCard] at hS
      rw [Finset.mem_powersetCard]
      refine ⟨fun x hx ↦ ?_, ?_⟩
      · have hx' := Finset.mem_sdiff.mp hx
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx'.2⟩
      · have hsdiff := Finset.card_sdiff_add_card_eq_card hS.2
        omega
    · simp only [Finset.mem_filter, Finset.mem_powersetCard] at hS hT
      have hS_eq : (S \ S₁) ∪ S₁ = S := Finset.sdiff_union_of_subset hS.2
      have hT_eq : (T \ S₁) ∪ S₁ = T := Finset.sdiff_union_of_subset hT.2
      rw [← hS_eq, ← hT_eq, hst]
    · rw [Finset.mem_powersetCard] at hU
      refine ⟨U ∪ S₁, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_powersetCard]
        have hdisj : Disjoint U S₁ := Finset.disjoint_left.mpr fun x hx ↦
          (Finset.mem_sdiff.mp (hU.1 hx)).2
        refine ⟨⟨Finset.subset_univ _, ?_⟩, Finset.subset_union_right⟩
        rw [Finset.card_union_of_disjoint hdisj, hU.2, hS₁]
        omega
      · have hdisj : Disjoint U S₁ := Finset.disjoint_left.mpr fun x hx ↦
          (Finset.mem_sdiff.mp (hU.1 hx)).2
        rw [Finset.union_sdiff_cancel_right hdisj]
  have hsym := Nat.choose_symm (by omega : r - d ≤ n - d)
  have hsub : n - d - (r - d) = n - r := by omega
  rw [hbij, Finset.card_powersetCard, hRc_card, ← hsym, hsub]

private lemma choose_mul_choose_sub_eq {n d r : ℕ} (hdr : d ≤ r) (hrn : r ≤ n) :
    n.choose d * (n - d).choose (n - r) = r.choose d * n.choose r := by
  have h1 : r.choose d * n.choose r = n.choose d * (n - d).choose (r - d) := by
    calc r.choose d * n.choose r
        = n.choose r * r.choose d := Nat.mul_comm _ _
      _ = n.choose d * (n - d).choose (r - d) :=
          Nat.choose_mul (n := n) (k := r) (s := d) hdr
  have h2 : (n - d).choose (n - r) = (n - d).choose (r - d) := by
    have hsym := Nat.choose_symm (by omega : r - d ≤ n - d)
    have hsub : n - d - (r - d) = n - r := by omega
    rwa [hsub] at hsym
  rw [h1, h2]

/-- For a monotone vector `μ : Fin n → ℝ` and any `S : Finset (Fin n)`, the sum of the `|S|`
smallest coordinates of `μ` is at most `∑ m ∈ S, μ m`. -/
theorem monotone_prefixSum_le_sum {n : ℕ} {μ : Fin n → ℝ} (hμ : Monotone μ)
    (S : Finset (Fin n)) :
    (∑ m : Fin n with m.1 < S.card, μ m) ≤ ∑ m ∈ S, μ m := by
  let f : Fin S.card ↪o Fin n :=
    { toFun := fun i ↦ ⟨i.1, lt_of_lt_of_le i.isLt (by simpa using S.card_le_univ)⟩
      inj' := fun a b h ↦ Fin.ext (Fin.mk.inj h)
      map_rel_iff' := Iff.rfl }
  let g := S.orderIsoOfFin rfl
  have hfg : ∀ m (hm : m < S.card), f ⟨m, hm⟩ ≤ g ⟨m, hm⟩ := by
    intro m
    induction m with
    | zero => intro _; exact Nat.zero_le _
    | succ k ih =>
      intro hsucc
      have hk : k < S.card := Nat.lt_of_succ_lt hsucc
      have hlt : (g ⟨k, hk⟩ : Fin n) < (g ⟨k + 1, hsucc⟩ : Fin n) :=
        g.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k))
      change k + 1 ≤ (g ⟨k + 1, hsucc⟩ : Fin n).1
      exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih hk) hlt)
  have hR_sum : (∑ m : Fin n with m.1 < S.card, μ m) = ∑ i : Fin S.card, μ (f i) := by
    refine Finset.sum_bij (fun m hm ↦ ⟨m.1, (Finset.mem_filter.mp hm).2⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
      (fun i _ ↦ ⟨f i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩, Fin.ext rfl⟩)
      (fun _ _ ↦ rfl)
  have hS_sum : (∑ m ∈ S, μ m) = ∑ i : Fin S.card, μ (g i : Fin n) := by
    refine Finset.sum_bij (fun m hm ↦ g.symm ⟨m, hm⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun a ha b hb h ↦ by
        have := congrArg (fun x ↦ (g x : Fin n)) h
        simpa using this)
      (fun i _ ↦ ⟨(g i : Fin n), (g i).2, by simp⟩)
      (fun m hm ↦ by simp)
  rw [hR_sum, hS_sum]
  exact Finset.sum_le_sum fun i _ ↦ hμ (hfg i.1 i.isLt)

private lemma exists_subset_of_card_le {n d : ℕ} (hdn : d ≤ n) {S₀ : Finset (Fin n)}
    (hS₀ : S₀.card ≤ d) : ∃ S₁ : Finset (Fin n), S₀ ⊆ S₁ ∧ S₁.card = d := by
  have hcompl : d - S₀.card ≤ (Finset.univ \ S₀).card := by
    have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S₀)
    simp only [Finset.card_univ, Fintype.card_fin] at h
    omega
  obtain ⟨T, hT_sub, hT_card⟩ := Finset.exists_subset_card_eq hcompl
  have hdisj : Disjoint S₀ T := Finset.disjoint_left.mpr fun x hx hxt ↦
    (Finset.mem_sdiff.mp (hT_sub hxt)).2 hx
  refine ⟨S₀ ∪ T, Finset.subset_union_left, ?_⟩
  rw [Finset.card_union_of_disjoint hdisj, hT_card]
  omega

private lemma subsetSum_lower_bound_classical {n d l r : ℕ} (hl : 0 < l)
    (hdr : d ≤ r) (hrn : r ≤ n) {A : Matrix (Fin n) (Fin l) ℝ}
    (hA : A ∈ convexHull ℝ (classicalChannel d n l)) :
    ((n - d).choose (n - r) : ℝ) ≤
      ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard r,
        Finset.univ.inf' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hl))
          fun j ↦ ∑ i ∈ S, A i j := by
  classical
  have : Nonempty (Fin l) := Fin.pos_iff_nonempty.mp hl
  let f : Matrix (Fin n) (Fin l) ℝ → ℝ := fun M ↦
    ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard r,
      Finset.univ.inf' Finset.univ_nonempty fun j ↦ ∑ i ∈ S, M i j
  let Q : Set (Matrix (Fin n) (Fin l) ℝ) := {M | ((n - d).choose (n - r) : ℝ) ≤ f M}
  have hQ_conv : Convex ℝ Q := by
    intro M₁ hM₁ M₂ hM₂ a b ha hb hab
    change ((n - d).choose (n - r) : ℝ) ≤ f (a • M₁ + b • M₂)
    have hf_conc : a * f M₁ + b * f M₂ ≤ f (a • M₁ + b • M₂) := by
      calc a * f M₁ + b * f M₂
          = ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard r,
              (a * Finset.univ.inf' Finset.univ_nonempty (fun j ↦ ∑ i ∈ S, M₁ i j) +
                b * Finset.univ.inf' Finset.univ_nonempty (fun j ↦ ∑ i ∈ S, M₂ i j)) := by
            simp only [f, Finset.mul_sum, Finset.sum_add_distrib]
        _ ≤ ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard r,
              Finset.univ.inf' Finset.univ_nonempty (fun j ↦ ∑ i ∈ S, (a • M₁ + b • M₂) i j) := by
            refine Finset.sum_le_sum fun S _ ↦ ?_
            rw [Finset.le_inf'_iff]
            intro j _
            have h1 := Finset.inf'_le (fun j' ↦ ∑ i ∈ S, M₁ i j') (Finset.mem_univ j)
            have h2 := Finset.inf'_le (fun j' ↦ ∑ i ∈ S, M₂ i j') (Finset.mem_univ j)
            simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
              ← Finset.mul_sum]
            exact add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)
    calc ((n - d).choose (n - r) : ℝ)
        = (a + b) * ((n - d).choose (n - r) : ℝ) := by rw [hab, one_mul]
      _ = a * ((n - d).choose (n - r) : ℝ) + b * ((n - d).choose (n - r) : ℝ) := by ring
      _ ≤ a * f M₁ + b * f M₂ :=
          add_le_add (mul_le_mul_of_nonneg_left hM₁ ha) (mul_le_mul_of_nonneg_left hM₂ hb)
      _ ≤ f (a • M₁ + b • M₂) := hf_conc
  have hsub : classicalChannel d n l ⊆ Q := by
    rintro B ⟨hB01, S₀, hS₀_card, hS₀_zero⟩
    change ((n - d).choose (n - r) : ℝ) ≤ f B
    obtain ⟨S₁, hS₀S₁, hS₁_card⟩ := exists_subset_of_card_le (hdr.trans hrn) hS₀_card
    let good := ((Finset.univ : Finset (Fin n)).powersetCard r).filter (S₁ ⊆ ·)
    have hgood_card : good.card = (n - d).choose (n - r) :=
      card_powersetCard_subset_eq hS₁_card hdr hrn
    have hterm_nn : ∀ S ∈ (Finset.univ : Finset (Fin n)).powersetCard r,
        0 ≤ Finset.univ.inf' Finset.univ_nonempty fun j ↦ ∑ i ∈ S, B i j := by
      intro S _
      rw [Finset.le_inf'_iff]
      exact fun j _ ↦ Finset.sum_nonneg fun i _ ↦ hB01.1.1 i j
    have hterm_one : ∀ S ∈ good,
        1 ≤ Finset.univ.inf' Finset.univ_nonempty fun j ↦ ∑ i ∈ S, B i j := by
      intro S hS
      have hS₁S : S₁ ⊆ S := (Finset.mem_filter.mp hS).2
      rw [Finset.le_inf'_iff]
      intro j _
      have hsum_eq : ∑ i ∈ S, B i j = ∑ i : Fin n, B i j :=
        Finset.sum_subset (Finset.subset_univ S) fun i _ hi ↦
          hS₀_zero i (fun hi0 ↦ hi (hS₁S (hS₀S₁ hi0))) j
      rw [hsum_eq, hB01.1.2 j]
    calc ((n - d).choose (n - r) : ℝ)
        = (good.card : ℝ) := by exact_mod_cast hgood_card.symm
      _ = ∑ _ ∈ good, (1 : ℝ) := by simp
      _ ≤ ∑ S ∈ good, Finset.univ.inf' Finset.univ_nonempty fun j ↦ ∑ i ∈ S, B i j :=
          Finset.sum_le_sum hterm_one
      _ ≤ f B := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun S hS _ ↦ hterm_nn S hS
  exact convexHull_min hsub hQ_conv hA

/-! ### Probabilistic Construction for the Converse of Theorem 3.1 -/

private lemma card_powersetCard_max_eq {n d : ℕ} (hd : 0 < d) (r : Fin n) :
    ((Finset.univ.powersetCard d : Finset (Finset (Fin n))).filter
        (fun T ↦ if hT : T.Nonempty then T.max' hT = r else False)).card =
      r.1.choose (d - 1) := by
  let below : Finset (Fin n) := Finset.univ.filter (· < r)
  have hbelow_card : below.card = r.1 := by
    have hbij := Finset.card_bij (s := below) (t := Finset.range r.1) (fun x _ ↦ x.1)
      (fun x hx ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hx).2)
      (fun _ _ _ _ h ↦ Fin.ext h)
      (fun k hk ↦ ⟨⟨k, lt_trans (Finset.mem_range.mp hk) r.isLt⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hk⟩, rfl⟩)
    simpa using hbij
  have hbij :
      ((Finset.univ.powersetCard d : Finset (Finset (Fin n))).filter
        (fun T ↦ if hT : T.Nonempty then T.max' hT = r else False)).card =
      (below.powersetCard (d - 1)).card := by
    refine Finset.card_bij (fun T _ ↦ T.erase r) (fun T hT ↦ ?_) (fun T₁ hT₁ T₂ hT₂ heq ↦ ?_)
      (fun U hU ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_powersetCard] at hT
      have hTne : T.Nonempty := Finset.card_pos.mp (by rw [hT.1.2]; exact hd)
      simp only [hTne, ↓reduceDIte] at hT
      have hrT : r ∈ T := hT.2 ▸ Finset.max'_mem T hTne
      rw [Finset.mem_powersetCard]
      refine ⟨fun x hx ↦ ?_, by rw [Finset.card_erase_of_mem hrT, hT.1.2]⟩
      rw [Finset.mem_erase] at hx
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, lt_of_le_of_ne (hT.2 ▸ Finset.le_max' T x hx.2) hx.1⟩
    · simp only [Finset.mem_filter, Finset.mem_powersetCard] at hT₁ hT₂
      have h1ne : T₁.Nonempty := Finset.card_pos.mp (by rw [hT₁.1.2]; exact hd)
      have h2ne : T₂.Nonempty := Finset.card_pos.mp (by rw [hT₂.1.2]; exact hd)
      simp only [h1ne, ↓reduceDIte] at hT₁
      simp only [h2ne, ↓reduceDIte] at hT₂
      have hr1 : r ∈ T₁ := hT₁.2 ▸ Finset.max'_mem T₁ h1ne
      have hr2 : r ∈ T₂ := hT₂.2 ▸ Finset.max'_mem T₂ h2ne
      rw [← Finset.insert_erase hr1, ← Finset.insert_erase hr2, heq]
    · rw [Finset.mem_powersetCard] at hU
      have hrU : r ∉ U := fun hr ↦ (lt_irrefl r) (Finset.mem_filter.mp (hU.1 hr)).2
      refine ⟨insert r U, ?_, Finset.erase_insert hrU⟩
      have hne : (insert r U).Nonempty := Finset.insert_nonempty r U
      simp only [Finset.mem_filter, Finset.mem_powersetCard, hne, ↓reduceDIte]
      refine ⟨⟨Finset.subset_univ _, ?_⟩,
        (Finset.max'_eq_iff (insert r U) hne r).mpr ⟨Finset.mem_insert_self r U, ?_⟩⟩
      · rw [Finset.card_insert_of_notMem hrU, hU.2]; omega
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hxU
        · exact le_rfl
        · exact (Finset.mem_filter.mp (hU.1 hxU)).2.le
  rw [hbij, Finset.card_powersetCard, hbelow_card]

private lemma sum_choose_pred_eq_choose {n d r : ℕ} (hd : 0 < d) (hrn : r ≤ n) :
    (∑ m : Fin n with m.1 < r, m.1.choose (d - 1)) = r.choose d := by
  have hsum : (∑ m : Fin n with m.1 < r, m.1.choose (d - 1)) =
      ∑ k ∈ Finset.range r, k.choose (d - 1) :=
    Finset.sum_bij (fun m _ ↦ m.1)
      (fun m hm ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hm).2)
      (fun _ _ _ _ h ↦ Fin.ext h)
      (fun k hk ↦ ⟨⟨k, lt_of_lt_of_le (Finset.mem_range.mp hk) hrn⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hk⟩, rfl⟩)
      (fun _ _ ↦ rfl)
  rw [hsum]
  clear hsum hrn
  induction r with
  | zero =>
    cases d with
    | zero => exact absurd rfl hd.ne'
    | succ d' => simp
  | succ r' ih =>
    rw [Finset.sum_range_succ, ih]
    cases d with
    | zero => exact absurd rfl hd.ne'
    | succ d' => simp [Nat.choose_succ_succ, add_comm]

private lemma mem_convexHull_perm_weight {n : ℕ} (ν : Fin n → ℝ) {x : Fin n → ℝ}
    (hx : x ∈ convexHull ℝ (Set.range fun π : Equiv.Perm (Fin n) ↦ ν ∘ π)) :
    ∃ w : Equiv.Perm (Fin n) → ℝ, (∀ π, 0 ≤ w π) ∧ ∑ π, w π = 1 ∧
      x = ∑ π : Equiv.Perm (Fin n), w π • (ν ∘ π.symm) := by
  classical
  let S_w : Set (Fin n → ℝ) :=
    {y | ∃ w : Equiv.Perm (Fin n) → ℝ, (∀ π, 0 ≤ w π) ∧ ∑ π, w π = 1 ∧
      y = ∑ π : Equiv.Perm (Fin n), w π • (ν ∘ π.symm)}
  have hS_conv : Convex ℝ S_w := by
    rintro _ ⟨w₁, h1, hs1, rfl⟩ _ ⟨w₂, h2, hs2, rfl⟩ a b ha hb hab
    refine ⟨fun π ↦ a * w₁ π + b * w₂ π,
      fun π ↦ add_nonneg (mul_nonneg ha (h1 π)) (mul_nonneg hb (h2 π)), ?_, ?_⟩
    · simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hs1, hs2]; linarith
    · ext i; simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      simp_rw [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
  have hS_sub : Set.range (fun π : Equiv.Perm (Fin n) ↦ ν ∘ π) ⊆ S_w := by
    rintro _ ⟨π, rfl⟩
    refine ⟨fun σ ↦ if σ = π.symm then 1 else 0, fun σ ↦ by dsimp only; split_ifs <;> norm_num,
      by simp, ?_⟩
    ext i; simp [Finset.sum_apply, apply_ite (fun f : Fin n → ℝ ↦ f i)]
  exact convexHull_min hS_sub hS_conv hx

private lemma maxElem_dist_eq_perm_nu {n d : ℕ} (hd : 0 < d) (x₀ : Fin n)
    (π : Equiv.Perm (Fin n)) (r : Fin n) :
    let univD := (Finset.univ : Finset (Fin n)).powersetCard d
    let ν : Fin n → ℝ := fun m ↦ (m.1.choose (d - 1) : ℝ) / (n.choose d : ℝ)
    let pick : Finset (Fin n) → Fin n := fun T ↦
      if hT : (T.image π).Nonempty then π.symm ((T.image π).max' hT) else x₀
    ((univD.filter (fun T ↦ pick T = r)).card : ℝ) / (n.choose d : ℝ) = ν (π r) := by
  intro univD ν pick
  have hbij : (univD.filter (fun T ↦ pick T = r)).card =
      (univD.filter (fun U ↦ if hU : U.Nonempty then U.max' hU = π r else False)).card := by
    refine Finset.card_bij (fun T _ ↦ T.image π) (fun T hT ↦ ?_)
      (fun T₁ _ T₂ _ h ↦ Finset.image_injective π.injective h)
      (fun U hU ↦ ⟨U.image π.symm, ?_, by ext x; simp⟩)
    · simp only [Finset.mem_filter, univD, Finset.mem_powersetCard] at hT ⊢
      have hne : (T.image π).Nonempty :=
        Finset.Nonempty.image (Finset.card_pos.mp (by rw [hT.1.2]; exact hd)) _
      have hpick : π.symm ((T.image π).max' hne) = r := by
        simpa only [pick, hne, ↓reduceDIte] using hT.2
      refine ⟨⟨Finset.subset_univ _, ?_⟩, ?_⟩
      · rw [Finset.card_image_of_injective T π.injective, hT.1.2]
      · simp only [hne, ↓reduceDIte]
        exact (Equiv.symm_apply_eq π).mp hpick
    · simp only [Finset.mem_filter, univD, Finset.mem_powersetCard] at hU ⊢
      have hUne : U.Nonempty := Finset.card_pos.mp (by rw [hU.1.2]; exact hd)
      have hUmax : U.max' hUne = π r := by simpa only [hUne, ↓reduceDIte] using hU.2
      have himg : (U.image π.symm).image π = U := by ext x; simp
      have hne' : ((U.image π.symm).image π).Nonempty := himg.symm ▸ hUne
      refine ⟨⟨Finset.subset_univ _, ?_⟩, ?_⟩
      · rw [Finset.card_image_of_injective U π.symm.injective, hU.1.2]
      · dsimp only [pick]
        simp only [hne', ↓reduceDIte]
        have hmax_eq : ((U.image π.symm).image π).max' hne' = U.max' hUne := by
          congr 1
        rw [hmax_eq, hUmax, Equiv.symm_apply_apply]
  rw [hbij, card_powersetCard_max_eq hd (π r)]

/-! ### Theorem 3.1 (``) -/

/-- **Theorem 3.1** (``, classical-to-classical form): when `K ⊆ Δ_n` is
convex and permutation-invariant, the `K`-noisy classical channel can be simulated by the noiseless
`d`-state classical channel (`0 < n`, `0 < d`) iff `μ₁ + ... + μᵣ ≥ C(r, d) / C(n, d)` for all
monotone `μ ∈ K` and all `d ≤ r ≤ n`. -/
theorem canSimulate_kNoisyClassical_classical_iff {n d : ℕ} (hn : 0 < n) (hd : 0 < d)
    {K : Set (Fin n → ℝ)} (_hK_conv : Convex ℝ K)
    (hK_perm : IsPermInvariant K) (hK_sub : K ⊆ simplex n) :
    CanSimulate (kNoisyClassicalChannel K) (classicalChannel d) ↔
      ∀ μ ∈ K, Monotone μ → ∀ r : ℕ, d ≤ r → r ≤ n →
        ((r.choose d : ℝ) / (n.choose d : ℝ)) ≤ ∑ m : Fin n with m.1 < r, μ m := by
  classical
  constructor
  · intro hsim μ hμ_mem _hμ_mono r hdr hrn
    let l := Fintype.card (Equiv.Perm (Fin n))
    have hl : 0 < l := Fintype.card_pos
    have hne_l : (Finset.univ : Finset (Fin l)).Nonempty :=
      Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hl)
    let ePerm : Fin l ≃ Equiv.Perm (Fin n) := (Fintype.equivFin (Equiv.Perm (Fin n))).symm
    let X : Matrix (Fin n) (Fin l) ℝ := Matrix.of fun i j ↦ μ (ePerm j i)
    let A : Matrix (Fin n) (Fin l) ℝ := (1 : Matrix (Fin n) (Fin n) ℝ) * X
    have h1_nonneg : ∀ i j, 0 ≤ (1 : Matrix (Fin n) (Fin n) ℝ) i j := fun i j ↦ by
      by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
    have h1_sum : ∀ j, ∑ i, (1 : Matrix (Fin n) (Fin n) ℝ) i j = 1 := fun j ↦ by
      simp [Matrix.one_apply]
    have h1_01 : ∀ i j, (1 : Matrix (Fin n) (Fin n) ℝ) i j = 0 ∨
        (1 : Matrix (Fin n) (Fin n) ℝ) i j = 1 := fun i j ↦ by
      by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
    have hE1 : IsZeroOneStochastic (1 : Matrix (Fin n) (Fin n) ℝ) := ⟨⟨h1_nonneg, h1_sum⟩, h1_01⟩
    have hA_mem : A ∈ kNoisyClassicalChannel K n l :=
      ⟨1, X, hE1, fun j ↦ hK_perm (ePerm j) μ hμ_mem, rfl⟩
    have hA_hull : A ∈ convexHull ℝ (classicalChannel d n l) := hsim n l hn hl hA_mem
    have hbound := subsetSum_lower_bound_classical hl hdr hrn hA_hull
    have hA_eq : A = X := Matrix.one_mul X
    have hS_inf : ∀ S ∈ (Finset.univ : Finset (Fin n)).powersetCard r,
        Finset.univ.inf' hne_l (fun j ↦ ∑ i ∈ S, A i j) ≤
          ∑ m : Fin n with m.1 < r, μ m := by
      intro S hS
      have hSr : S.card = r := (Finset.mem_powersetCard.mp hS).2
      let R : Finset (Fin n) := Finset.univ.filter fun m : Fin n ↦ m.1 < r
      have hR_card : R.card = r := by
        have hbij := Finset.card_bij (s := R) (t := Finset.range r) (fun m _ ↦ m.1)
          (fun m hm ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hm).2)
          (fun _ _ _ _ h ↦ Fin.ext h)
          (fun x hx ↦ ⟨⟨x, lt_of_lt_of_le (Finset.mem_range.mp hx) hrn⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hx⟩, rfl⟩)
        simpa using hbij
      have hbijS : ∃ σ : Equiv.Perm (Fin n), ∀ i ∈ S, σ i ∈ R := by
        let eSR : S ≃ R := Fintype.equivOfCardEq (by simp [hSr, hR_card])
        let eC : (↥(Finset.univ \ S)) ≃ ↥(Finset.univ \ R) :=
          Fintype.equivOfCardEq (by
            have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
            have h2 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ R)
            simp only [Fintype.card_coe]; omega)
        let σ : Equiv.Perm (Fin n) :=
          { toFun := fun i ↦ if hi : i ∈ S then (eSR ⟨i, hi⟩).1 else
              (eC ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩⟩).1
            invFun := fun y ↦ if hy : y ∈ R then (eSR.symm ⟨y, hy⟩).1 else
              (eC.symm ⟨y, Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hy⟩⟩).1
            left_inv := fun i ↦ by
              by_cases hi : i ∈ S
              · simp only [hi, ↓reduceDIte, (eSR ⟨i, hi⟩).2, Subtype.coe_eta,
                  Equiv.symm_apply_apply]
              · have hnot : (eC ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩⟩).1 ∉ R :=
                  (Finset.mem_sdiff.mp (eC ⟨i, _⟩).2).2
                simp only [hi, ↓reduceDIte, hnot, Subtype.coe_eta, Equiv.symm_apply_apply]
            right_inv := fun y ↦ by
              by_cases hy : y ∈ R
              · simp only [hy, ↓reduceDIte, (eSR.symm ⟨y, hy⟩).2, Subtype.coe_eta,
                  Equiv.apply_symm_apply]
              · have hnot : (eC.symm ⟨y, Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hy⟩⟩).1 ∉ S :=
                  (Finset.mem_sdiff.mp (eC.symm ⟨y, _⟩).2).2
                simp only [hy, ↓reduceDIte, hnot, Subtype.coe_eta, Equiv.apply_symm_apply] }
        exact ⟨σ, fun i hi ↦ by simp [σ, hi]⟩
      obtain ⟨σ, hσ⟩ := hbijS
      let j₀ : Fin l := ePerm.symm σ
      refine (Finset.inf'_le (fun j ↦ ∑ i ∈ S, A i j) (Finset.mem_univ j₀)).trans ?_
      have hj₀ : (∑ i ∈ S, A i j₀) = ∑ m ∈ R, μ m := by
        have hSimg : S.image σ = R := Finset.eq_of_subset_of_card_le
          (fun x hx ↦ by rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩; exact hσ i hi)
          (by rw [Finset.card_image_of_injective S σ.injective, hSr, hR_card])
        rw [← hSimg, Finset.sum_image (fun a _ b _ h ↦ σ.injective h)]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [hA_eq, X, j₀]
      rw [hj₀]
    have hsum_le :
        (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard r,
          Finset.univ.inf' hne_l fun j ↦ ∑ i ∈ S, A i j) ≤
          (n.choose r : ℝ) * ∑ m : Fin n with m.1 < r, μ m := by
      calc (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard r,
              Finset.univ.inf' hne_l fun j ↦ ∑ i ∈ S, A i j)
          ≤ ∑ _ ∈ (Finset.univ : Finset (Fin n)).powersetCard r,
              ∑ m : Fin n with m.1 < r, μ m := Finset.sum_le_sum hS_inf
        _ = ((n.choose r : ℝ) * ∑ m : Fin n with m.1 < r, μ m) := by
            simp [Finset.card_powersetCard]
    have hcomb : (n.choose d : ℝ) * ((n - d).choose (n - r) : ℝ) =
        (r.choose d : ℝ) * (n.choose r : ℝ) := by
      exact_mod_cast choose_mul_choose_sub_eq hdr hrn
    have hnd_pos : (0 : ℝ) < n.choose d := by exact_mod_cast Nat.choose_pos (hdr.trans hrn)
    have hnr_pos : (0 : ℝ) < n.choose r := by exact_mod_cast Nat.choose_pos hrn
    have hmul : (r.choose d : ℝ) * (n.choose r : ℝ) ≤
        (n.choose d : ℝ) * ((n.choose r : ℝ) * ∑ m : Fin n with m.1 < r, μ m) := by
      calc (r.choose d : ℝ) * (n.choose r : ℝ)
          = (n.choose d : ℝ) * ((n - d).choose (n - r) : ℝ) := hcomb.symm
        _ ≤ (n.choose d : ℝ) * ((n.choose r : ℝ) * ∑ m : Fin n with m.1 < r, μ m) :=
            mul_le_mul_of_nonneg_left (hbound.trans hsum_le) hnd_pos.le
    rw [div_le_iff₀ hnd_pos, mul_comm _ (n.choose d : ℝ)]
    exact le_of_mul_le_mul_right (by linarith) hnr_pos
  · intro hcond k l hk hl A hA
    by_cases hdn : d ≤ n
    · let univD := (Finset.univ : Finset (Fin n)).powersetCard d
      have hnd_pos : (0 : ℝ) < (n.choose d : ℝ) := by exact_mod_cast Nat.choose_pos hdn
      let ν : Fin n → ℝ := fun m ↦ (m.1.choose (d - 1) : ℝ) / (n.choose d : ℝ)
      let K_nu : Set (Fin n → ℝ) := convexHull ℝ (Set.range fun π : Equiv.Perm (Fin n) ↦ ν ∘ π)
      have hK_nu_conv : Convex ℝ K_nu := convex_convexHull ℝ _
      have hK_nu_perm : IsPermInvariant K_nu := by
        intro σ ξ hξ
        let L : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
          { toFun := fun f ↦ f ∘ σ
            map_add' := fun _ _ ↦ rfl
            map_smul' := fun _ _ ↦ rfl }
        change L ξ ∈ K_nu
        have himg : L ξ ∈ L '' K_nu := ⟨ξ, hξ, rfl⟩
        rw [L.image_convexHull] at himg
        refine convexHull_min ?_ hK_nu_conv himg
        rintro _ ⟨_, ⟨π, rfl⟩, rfl⟩
        exact subset_convexHull ℝ _ ⟨π * σ, rfl⟩
      have hnu_mem : ν ∈ K_nu := subset_convexHull ℝ _ ⟨Equiv.refl _, rfl⟩
      have hnu_sum : ∑ m : Fin n, ν m = 1 := by
        have hsum_eq : (∑ m : Fin n, (m.1.choose (d - 1) : ℝ)) = (n.choose d : ℝ) := by
          have h := sum_choose_pred_eq_choose (n := n) (r := n) hd le_rfl
          have hfilt : (Finset.univ.filter fun m : Fin n ↦ m.1 < n) = Finset.univ := by
            ext m; simp
          rw [hfilt] at h
          exact_mod_cast h
        rw [← Finset.sum_div, hsum_eq, div_self hnd_pos.ne']
      have hnu_pref : ∀ r : ℕ, r ≤ n →
          TauCeti.prefixSum r ν = (r.choose d : ℝ) / (n.choose d : ℝ) := fun r hrn ↦ by
        rw [TauCeti.prefixSum_def, ← Finset.sum_div]
        congr 1
        exact_mod_cast sum_choose_pred_eq_choose hd hrn
      rcases hA with ⟨E, X, hE01, hX_mem, rfl⟩
      have hX_col_mem : ∀ j : Fin l, (fun i ↦ X i j) ∈ K_nu := by
        intro j
        let x : Fin n → ℝ := fun i ↦ X i j
        let μ : Fin n → ℝ := x ∘ Tuple.sort x
        have hμ_mem_K : μ ∈ K := hK_perm (Tuple.sort x) x (hX_mem j)
        have hμ_mono : Monotone μ := Tuple.monotone_sort x
        have hx_sum : ∑ m : Fin n, x m = ∑ m : Fin n, ν m := by
          rw [(hK_sub (hX_mem j)).2, hnu_sum]
        have hx_pref : ∀ r : ℕ, r ≤ n →
            TauCeti.prefixSum r ν ≤ TauCeti.prefixSum r (x ∘ Tuple.sort x) := by
          intro r hrn
          rw [hnu_pref r hrn]
          by_cases hdr : d ≤ r
          · rw [TauCeti.prefixSum_def]
            exact hcond μ hμ_mem_K hμ_mono r hdr hrn
          · have hlt : r < d := lt_of_not_ge hdr
            rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, zero_div, TauCeti.prefixSum_def]
            exact Finset.sum_nonneg fun m _ ↦ (hK_sub hμ_mem_K).1 m
        exact mem_of_sorted_prefixSum_ge_of_sum_eq hK_nu_conv hK_nu_perm hnu_mem hx_sum hx_pref
      have hcol_hull : ∀ j : Fin l, ∃ w : Equiv.Perm (Fin n) → ℝ,
          (∀ π, 0 ≤ w π) ∧ ∑ π, w π = 1 ∧
            (fun i ↦ X i j) = ∑ π : Equiv.Perm (Fin n), w π • (ν ∘ π.symm) := fun j ↦
        mem_convexHull_perm_weight ν (hX_col_mem j)
      choose w hw_nn hw_sum hw_eq using hcol_hull
      let pick : Equiv.Perm (Fin n) → Finset (Fin n) → Fin n := fun π T ↦
        if hT : (T.image π.symm).Nonempty then π ((T.image π.symm).max' hT) else ⟨0, hn⟩
      have hpick_mem : ∀ π (T : Finset (Fin n)), T ∈ univD → pick π T ∈ T := by
        intro π T hT
        have hTne : T.Nonempty :=
          Finset.card_pos.mp (by rw [(Finset.mem_powersetCard.mp hT).2]; exact hd)
        have hne : (T.image π.symm).Nonempty := Finset.Nonempty.image hTne _
        simp only [pick, hne, ↓reduceDIte]
        have hmem := Finset.max'_mem (T.image π.symm) hne
        rcases Finset.mem_image.mp hmem with ⟨t, ht, hteq⟩
        rw [← hteq, Equiv.apply_symm_apply]
        exact ht
      have hpick_rep : ∀ π : Equiv.Perm (Fin n), ∀ r : Fin n,
          (n.choose d : ℝ)⁻¹ * ∑ T ∈ univD, (if r = pick π T then (1 : ℝ) else 0) =
            ν (π.symm r) := by
        intro π r
        have hsum_filt : ∑ T ∈ univD, (if r = pick π T then (1 : ℝ) else 0) =
            ((univD.filter fun T ↦ pick π T = r).card : ℝ) := by
          rw [← Finset.sum_filter (fun T ↦ r = pick π T) (fun _ ↦ (1 : ℝ))]
          simp [eq_comm]
        rw [hsum_filt, inv_mul_eq_div]
        exact maxElem_dist_eq_perm_nu hd ⟨0, hn⟩ π.symm r
      let coef : (Fin l → Equiv.Perm (Fin n)) → Finset (Fin n) → ℝ := fun f T ↦
        (n.choose d : ℝ)⁻¹ * ∏ j : Fin l, w j (f j)
      let Bmat : (Fin l → Equiv.Perm (Fin n)) → Finset (Fin n) → Matrix (Fin k) (Fin l) ℝ :=
        fun f T ↦ E * Matrix.of fun m j ↦ if m = pick (f j) T then (1 : ℝ) else 0
      have hcoef_nn : ∀ f T, 0 ≤ coef f T := fun f T ↦
        mul_nonneg (inv_nonneg.mpr hnd_pos.le) (Finset.prod_nonneg fun j _ ↦ hw_nn j (f j))
      have hcoef_sum : ∑ p : (Fin l → Equiv.Perm (Fin n)) × univD, coef p.1 p.2.1 = 1 := by
        have hprod_w : ∑ f : Fin l → Equiv.Perm (Fin n), ∏ j : Fin l, w j (f j) = 1 := by
          have hp := (Finset.prod_univ_sum
            (t := fun _ : Fin l ↦ (Finset.univ : Finset (Equiv.Perm (Fin n))))
            (fun j π ↦ w j π)).symm
          have huniv :
              Fintype.piFinset (fun _ : Fin l ↦ (Finset.univ : Finset (Equiv.Perm (Fin n)))) =
                Finset.univ := by
            ext f; simp
          rw [huniv] at hp
          rw [hp]
          exact Finset.prod_eq_one fun j _ ↦ hw_sum j
        rw [Fintype.sum_prod_type]
        have hinner : ∀ f : Fin l → Equiv.Perm (Fin n),
            (∑ y : univD, coef f y.1) = ∏ j : Fin l, w j (f j) := fun f ↦ by
          rw [Finset.sum_coe_sort univD (fun T ↦ coef f T)]
          simp only [coef, ← Finset.mul_sum, Finset.sum_const, univD, Finset.card_powersetCard,
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          rw [← mul_assoc, inv_mul_cancel₀ hnd_pos.ne', one_mul]
        simp_rw [hinner]
        exact hprod_w
      have hB_mem : ∀ f, ∀ T ∈ univD, Bmat f T ∈ classicalChannel d k l := by
        intro f T hT
        let M : Matrix (Fin n) (Fin l) ℝ := Matrix.of fun m j ↦ if m = pick (f j) T then 1 else 0
        have hM_col : IsColStochastic M := ⟨fun m j ↦ by simp [M]; split_ifs <;> norm_num,
          fun j ↦ by simp [M]⟩
        have hmul_eq : ∀ i j, (E * M) i j = E i (pick (f j) T) := fun i j ↦ by
          simp [Matrix.mul_apply, M]
        have hE_col_one : ∀ r : Fin n, ∃ i : Fin k, E i r = 1 := fun r ↦ by
          by_contra hall
          push Not at hall
          have h0 : ∀ i : Fin k, E i r = 0 := fun i ↦ (hE01.2 i r).resolve_right (hall i)
          have hsum := hE01.1.2 r
          simp [h0] at hsum
        let rowOf : Fin n → Fin k := fun r ↦ (hE_col_one r).choose
        refine ⟨⟨hE01.1.mul hM_col, fun i j ↦ ?_⟩, T.image rowOf, ?_, fun i hi j ↦ ?_⟩
        · dsimp only [Bmat]; rw [hmul_eq]; exact hE01.2 i (pick (f j) T)
        · exact Finset.card_image_le.trans (le_of_eq (Finset.mem_powersetCard.mp hT).2)
        · dsimp only [Bmat]; rw [hmul_eq]
          by_contra hne
          have h1 : E i (pick (f j) T) = 1 := (hE01.2 i (pick (f j) T)).resolve_left hne
          have hch := (hE_col_one (pick (f j) T)).choose_spec
          have heq : rowOf (pick (f j) T) = i := by
            by_contra hdiff
            have hsum := hE01.1.2 (pick (f j) T)
            have hge : E i (pick (f j) T) + E (rowOf (pick (f j) T)) (pick (f j) T) ≤
                ∑ i', E i' (pick (f j) T) :=
              Finset.add_le_sum (fun i' _ ↦ hE01.1.1 i' (pick (f j) T))
                (Finset.mem_univ _) (Finset.mem_univ _) (Ne.symm hdiff)
            linarith
          exact hi (Finset.mem_image.mpr ⟨pick (f j) T, hpick_mem (f j) T hT, heq⟩)
      have hEX_eq : E * X =
          ∑ p : (Fin l → Equiv.Perm (Fin n)) × univD, coef p.1 p.2.1 • Bmat p.1 p.2.1 := by
        have hX_eq : X = ∑ f : Fin l → Equiv.Perm (Fin n), ∑ T ∈ univD,
            coef f T • Matrix.of fun r j ↦ if r = pick (f j) T then (1 : ℝ) else 0 := by
          ext r j
          simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, coef]
          have hswap :
              (∑ f : Fin l → Equiv.Perm (Fin n), ∑ T ∈ univD,
                  ((n.choose d : ℝ)⁻¹ * ∏ j' : Fin l, w j' (f j')) *
                    if r = pick (f j) T then (1 : ℝ) else 0) =
                ∑ f : Fin l → Equiv.Perm (Fin n),
                  (∏ j' : Fin l, w j' (f j')) *
                    ((n.choose d : ℝ)⁻¹ *
                      ∑ T ∈ univD, if r = pick (f j) T then (1 : ℝ) else 0) := by
            refine Finset.sum_congr rfl fun f _ ↦ ?_
            simp_rw [mul_assoc, ← Finset.mul_sum, mul_left_comm (n.choose d : ℝ)⁻¹]
          rw [hswap]
          simp_rw [hpick_rep]
          let g : Fin l → Equiv.Perm (Fin n) → ℝ := fun j' π ↦
            if j' = j then w j' π * ν (π.symm r) else w j' π
          have hprod := (Finset.prod_univ_sum
            (t := fun _ : Fin l ↦ (Finset.univ : Finset (Equiv.Perm (Fin n)))) g).symm
          have huniv :
              Fintype.piFinset (fun _ : Fin l ↦ (Finset.univ : Finset (Equiv.Perm (Fin n)))) =
                Finset.univ := by
            ext f; simp
          rw [huniv] at hprod
          have hlhs : ∀ f : Fin l → Equiv.Perm (Fin n),
              (∏ j' : Fin l, g j' (f j')) = (∏ j' : Fin l, w j' (f j')) * ν ((f j).symm r) :=
            fun f ↦ by
              rw [← Finset.mul_prod_erase Finset.univ (fun j' ↦ g j' (f j')) (Finset.mem_univ j)]
              have her : (∏ j' ∈ Finset.univ.erase j, g j' (f j')) =
                  ∏ j' ∈ Finset.univ.erase j, w j' (f j') :=
                Finset.prod_congr rfl fun j' hj' ↦ by simp [g, (Finset.mem_erase.mp hj').1]
              have hw_er := (Finset.mul_prod_erase Finset.univ (fun j' ↦ w j' (f j'))
                (Finset.mem_univ j)).symm
              rw [show g j (f j) = w j (f j) * ν ((f j).symm r) by simp [g], her]
              calc w j (f j) * ν ((f j).symm r) * ∏ j' ∈ Finset.univ.erase j, w j' (f j')
                  = (w j (f j) * ∏ j' ∈ Finset.univ.erase j, w j' (f j')) * ν ((f j).symm r) := by
                    ring
                _ = (∏ j' : Fin l, w j' (f j')) * ν ((f j).symm r) := by rw [← hw_er]
          have hrhs : (∏ j' : Fin l, ∑ π : Equiv.Perm (Fin n), g j' π) = X r j := by
            rw [← Finset.prod_erase_mul Finset.univ
              (fun j' ↦ ∑ π : Equiv.Perm (Fin n), g j' π) (Finset.mem_univ j)]
            have her : (∏ j' ∈ Finset.univ.erase j, ∑ π : Equiv.Perm (Fin n), g j' π) = 1 :=
              Finset.prod_eq_one fun j' hj' ↦ by
                simp [g, (Finset.mem_erase.mp hj').1, hw_sum j']
            rw [her, one_mul]
            have hcolr := congrFun (hw_eq j) r
            simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply] at hcolr
            simpa [g] using hcolr.symm
          simp_rw [hlhs] at hprod
          rw [hprod, hrhs]
        rw [hX_eq, Matrix.mul_sum, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun f _ ↦ ?_
        rw [Matrix.mul_sum, ← Finset.sum_coe_sort univD (fun a ↦
          E * coef f a • Matrix.of fun r j ↦ if r = pick (f j) a then (1 : ℝ) else 0)]
        exact Finset.sum_congr rfl fun T _ ↦ Matrix.mul_smul E _ _
      rw [hEX_eq]
      exact (convex_convexHull ℝ (classicalChannel d k l)).sum_mem
        (fun p _ ↦ hcoef_nn p.1 p.2.1) hcoef_sum
        fun p _ ↦ subset_convexHull ℝ _ (hB_mem p.1 p.2.1 p.2.2)
    · have hnd : n ≤ d := le_of_not_ge hdn
      have hsim_n : CanSimulate (kNoisyClassicalChannel K) (classicalChannel n) := fun k' l' _ hl' ↦
        kNoisyClassical_subset_convexHull_classical hK_sub
      exact (hsim_n.mono_right fun k' l' _ _ ↦ classicalChannel_mono hnd k' l') k l hk hl hA

/-- **Theorem 3.1** (``, quantum-to-classical form): when `K ⊆ Δ_n` is
convex and permutation-invariant, the `K`-noisy quantum channel can be simulated by the noiseless
`d`-state classical channel (`0 < n`, `0 < d`) iff `μ₁ + ... + μᵣ ≥ C(r, d) / C(n, d)` for all
monotone `μ ∈ K` and all `d ≤ r ≤ n`. -/
theorem canSimulate_kNoisyQuantum_classical_iff {n d : ℕ} (hn : 0 < n) (hd : 0 < d)
    {K : Set (Fin n → ℝ)} (hK_conv : Convex ℝ K)
    (hK_perm : IsPermInvariant K) (hK_sub : K ⊆ simplex n) :
    CanSimulate (kNoisyQuantumChannel K) (classicalChannel d) ↔
      ∀ μ ∈ K, Monotone μ → ∀ r : ℕ, d ≤ r → r ≤ n →
        ((r.choose d : ℝ) / (n.choose d : ℝ)) ≤ ∑ m : Fin n with m.1 < r, μ m := by
  rw [canSimulate_iff_of_channelEquiv_left
    (channelEquiv_kNoisyQuantum_kNoisyClassical hK_conv hK_perm hK_sub)]
  exact canSimulate_kNoisyClassical_classical_iff hn hd hK_conv hK_perm hK_sub

/-- **Theorem 3.1** (``, classical-to-quantum form). -/
theorem canSimulate_kNoisyClassical_quantum_iff {n d : ℕ} (hn : 0 < n) (hd : 0 < d)
    {K : Set (Fin n → ℝ)} (hK_conv : Convex ℝ K)
    (hK_perm : IsPermInvariant K) (hK_sub : K ⊆ simplex n) :
    CanSimulate (kNoisyClassicalChannel K) (quantumChannel d) ↔
      ∀ μ ∈ K, Monotone μ → ∀ r : ℕ, d ≤ r → r ≤ n →
        ((r.choose d : ℝ) / (n.choose d : ℝ)) ≤ ∑ m : Fin n with m.1 < r, μ m := by
  rw [canSimulate_iff_of_channelEquiv_right (channelEquiv_quantum_classical d)]
  exact canSimulate_kNoisyClassical_classical_iff hn hd hK_conv hK_perm hK_sub

/-- **Theorem 3.1** (``, quantum-to-quantum form). -/
theorem canSimulate_kNoisyQuantum_quantum_iff {n d : ℕ} (hn : 0 < n) (hd : 0 < d)
    {K : Set (Fin n → ℝ)} (hK_conv : Convex ℝ K)
    (hK_perm : IsPermInvariant K) (hK_sub : K ⊆ simplex n) :
    CanSimulate (kNoisyQuantumChannel K) (quantumChannel d) ↔
      ∀ μ ∈ K, Monotone μ → ∀ r : ℕ, d ≤ r → r ≤ n →
        ((r.choose d : ℝ) / (n.choose d : ℝ)) ≤ ∑ m : Fin n with m.1 < r, μ m := by
  rw [canSimulate_iff_of_channelEquiv_left
    (channelEquiv_kNoisyQuantum_kNoisyClassical hK_conv hK_perm hK_sub),
    canSimulate_iff_of_channelEquiv_right (channelEquiv_quantum_classical d)]
  exact canSimulate_kNoisyClassical_classical_iff hn hd hK_conv hK_perm hK_sub

/-! ### Corollary 3.2 (``) -/

private lemma choose_div_le_self_div_sub {n d r : ℕ} (hd : 0 < d) (hdr : d ≤ r) (hrn : r ≤ n - 1) :
    (r.choose d : ℝ) / (r : ℝ) ≤ ((n - 1).choose d : ℝ) / ((n - 1 : ℕ) : ℝ) := by
  have hstep : ∀ k : ℕ, d ≤ k → 0 < k →
      (k.choose d : ℝ) / (k : ℝ) ≤ ((k + 1).choose d : ℝ) / ((k + 1 : ℕ) : ℝ) := by
    intro k hdk hk
    have hnat : (k + 1) * k.choose d = (k + 1 - d) * (k + 1).choose d := by
      have h2 : d * (k + 1).choose d = (k + 1) * k.choose (d - 1) := by
        cases d with
        | zero => exact absurd rfl hd.ne'
        | succ d' =>
          have hcm := Nat.choose_mul (n := k + 1) (k := d' + 1) (s := 1) (by omega)
          simp only [Nat.add_sub_cancel, Nat.choose_one_right] at hcm ⊢
          linarith
      have h3 : (k + 1).choose d = k.choose d + k.choose (d - 1) := by
        cases d with
        | zero => exact absurd rfl hd.ne'
        | succ d' => simp [Nat.choose_succ_succ, add_comm]
      have htot : d * (k + 1).choose d + (k + 1 - d) * (k + 1).choose d =
          (k + 1) * k.choose d + (k + 1) * k.choose (d - 1) := by
        rw [← add_mul, Nat.add_sub_of_le (Nat.le_succ_of_le hdk), h3, mul_add]
      omega
    have hle : (k + 1 - d) * (k + 1).choose d ≤ k * (k + 1).choose d :=
      Nat.mul_le_mul_right _ (by omega)
    have hr_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    have hr1_pos : (0 : ℝ) < (k + 1 : ℕ) := by positivity
    rw [div_le_div_iff₀ hr_pos hr1_pos]
    exact_mod_cast (by linarith [hnat, hle] : k.choose d * (k + 1) ≤ (k + 1).choose d * k)
  have hind : ∀ t : ℕ, r + t ≤ n - 1 →
      (r.choose d : ℝ) / (r : ℝ) ≤ ((r + t).choose d : ℝ) / ((r + t : ℕ) : ℝ) := by
    intro t
    induction t with
    | zero => intro _; simp
    | succ t' ih =>
      intro hrt
      have hr_pos : 0 < r + t' := by omega
      have hdk : d ≤ r + t' := by omega
      exact (ih (by omega)).trans (hstep (r + t') hdk hr_pos)
  have h := hind (n - 1 - r) (by omega)
  rwa [show r + (n - 1 - r) = n - 1 by omega] at h

private lemma choose_div_le_linear_delta {n d r : ℕ} {δ : ℝ} (hn : 0 < n) (hd : 0 < d)
    (hdr : d ≤ r) (hrn : r ≤ n - 1)
    (hce : ((1 - δ) * (n : ℝ) + δ) ≤ (d : ℝ)) :
    (r.choose d : ℝ) / (n.choose d : ℝ) ≤ (r : ℝ) * δ / (n : ℝ) := by
  have hdn : d ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 1)
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hnd_pos : (0 : ℝ) < (n.choose d : ℝ) := by exact_mod_cast Nat.choose_pos hdn
  have hratio : ((n - 1).choose d : ℝ) / (n.choose d : ℝ) = ((n - d : ℕ) : ℝ) / (n : ℝ) := by
    have hnat : (n - 1).choose d * n = (n - d) * n.choose d := by
      have h1 : d * n.choose d = n * (n - 1).choose (d - 1) := by
        cases d with
        | zero => exact absurd rfl hd.ne'
        | succ d' =>
          have hcm := Nat.choose_mul (n := n) (k := d' + 1) (s := 1) (by omega)
          simp only [Nat.choose_one_right] at hcm
          linarith
      have h2 : n.choose d = (n - 1).choose d + (n - 1).choose (d - 1) := by
        have hn' : n = (n - 1) + 1 := by omega
        conv_lhs => rw [hn']
        cases d with
        | zero => exact absurd rfl hd.ne'
        | succ d' =>
          rw [Nat.choose_succ_succ, Nat.add_sub_cancel, add_comm]
      have htot : d * n.choose d + (n - d) * n.choose d =
          n * (n - 1).choose d + n * (n - 1).choose (d - 1) := by
        rw [← add_mul, Nat.add_sub_of_le hdn, h2, mul_add]
      linarith [h1, htot]
    rw [div_eq_div_iff hnd_pos.ne' hn_pos.ne']
    exact_mod_cast hnat
  have h1 : (r.choose d : ℝ) / (n.choose d : ℝ) ≤
      ((r : ℝ) / ((n - 1 : ℕ) : ℝ)) * (((n - 1).choose d : ℝ) / (n.choose d : ℝ)) := by
    have hstep := choose_div_le_self_div_sub hd hdr hrn
    calc (r.choose d : ℝ) / (n.choose d : ℝ)
        = ((r : ℝ) * ((r.choose d : ℝ) / (r : ℝ))) / (n.choose d : ℝ) := by
          rw [mul_div_cancel₀ _ hr_pos.ne']
      _ ≤ ((r : ℝ) * (((n - 1).choose d : ℝ) / ((n - 1 : ℕ) : ℝ))) / (n.choose d : ℝ) := by
          gcongr
      _ = ((r : ℝ) / ((n - 1 : ℕ) : ℝ)) * (((n - 1).choose d : ℝ) / (n.choose d : ℝ)) := by ring
  have h2 : ((n - d : ℕ) : ℝ) / (n : ℝ) ≤ ((n - 1 : ℕ) : ℝ) * δ / (n : ℝ) := by
    have hsub : ((n - d : ℕ) : ℝ) = (n : ℝ) - (d : ℝ) := Nat.cast_sub hdn
    have hn1sub : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by exact_mod_cast Nat.cast_sub hn
    rw [hsub, hn1sub]
    have hnum : (n : ℝ) - (d : ℝ) ≤ ((n : ℝ) - 1) * δ := by linarith
    exact div_le_div_of_nonneg_right hnum hn_pos.le
  calc (r.choose d : ℝ) / (n.choose d : ℝ)
      ≤ ((r : ℝ) / ((n - 1 : ℕ) : ℝ)) * (((n - d : ℕ) : ℝ) / (n : ℝ)) := by
        rwa [hratio] at h1
    _ ≤ ((r : ℝ) / ((n - 1 : ℕ) : ℝ)) * (((n - 1 : ℕ) : ℝ) * δ / (n : ℝ)) := by
        gcongr
    _ = (r : ℝ) * δ / (n : ℝ) := by
        field_simp [hn1_pos.ne', hn_pos.ne']

/-- **Corollary 3.2** (``, classical form): for `0 < n` and `0 ≤ δ ≤ 1`,
`signDim (deltaClassicalChannel n δ) = ⌈(1 - δ) n + δ⌉`. -/
theorem signDim_deltaClassicalChannel {n : ℕ} {δ : ℝ}
    (hn : 0 < n) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    signDim (deltaClassicalChannel n δ) = Nat.ceil ((1 - δ) * (n : ℝ) + δ) := by
  let d := Nat.ceil ((1 - δ) * (n : ℝ) + δ)
  have hd_pos : 0 < d := by
    rw [Nat.lt_ceil, Nat.cast_zero]
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith
  have hd_le_n : d ≤ n := by
    rw [Nat.ceil_le]
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith
  have hK_eq := channelEquiv_kNoisyQuantum_kNoisyClassical
    (convex_deltaSimplex n δ) (isPermInvariant_deltaSimplex n δ) (fun _ h ↦ h.1)
  have hdc_eq : ChannelEquiv (kNoisyClassicalChannel (deltaSimplex n δ))
      (deltaClassicalChannel n δ) := by
    have hq_eq := channelEquiv_deltaQuantum_deltaClassical hn hδ0 hδ1
    exact hK_eq.symm.trans hq_eq
  rw [← signDim_eq_of_channelEquiv hdc_eq]
  have hsim_iff : ∀ d' : ℕ, 0 < d' →
      (CanSimulate (kNoisyClassicalChannel (deltaSimplex n δ)) (classicalChannel d') ↔ d ≤ d') := by
    intro d' hd'
    rw [canSimulate_kNoisyClassical_classical_iff hn hd' (convex_deltaSimplex n δ)
      (isPermInvariant_deltaSimplex n δ) (fun _ h ↦ h.1)]
    constructor
    · intro hcond
      by_cases hd'n : d' ≤ n - 1
      · let μ₀ : Fin n → ℝ := fun m ↦
          if m.1 = n - 1 then 1 - ((n : ℝ) - 1) * (δ / (n : ℝ)) else δ / (n : ℝ)
        have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
        have hμ₀_ge : ∀ m, δ / (n : ℝ) ≤ μ₀ m := fun m ↦ by
          dsimp only [μ₀]; split_ifs
          · have h1 : (n : ℝ) * (δ / (n : ℝ)) ≤ 1 := by
              rw [mul_div_cancel₀ _ hn0]; exact hδ1
            linarith
          · exact le_rfl
        have hμ₀_mem : μ₀ ∈ deltaSimplex n δ := by
          refine ⟨⟨fun m ↦ le_trans (by positivity) (hμ₀_ge m), ?_⟩, hμ₀_ge⟩
          let last : Fin n := ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
          rw [← Finset.add_sum_erase Finset.univ μ₀ (Finset.mem_univ last)]
          have hlast : μ₀ last = 1 - ((n : ℝ) - 1) * (δ / (n : ℝ)) := by simp [μ₀, last]
          have hother : ∑ m ∈ Finset.univ.erase last, μ₀ m = ((n : ℝ) - 1) * (δ / (n : ℝ)) := by
            have hcon : ∑ m ∈ Finset.univ.erase last, μ₀ m =
                ∑ _ ∈ Finset.univ.erase last, (δ / (n : ℝ)) :=
              Finset.sum_congr rfl fun m hm ↦ by
                have hmne : m.1 ≠ n - 1 := fun h ↦
                  (Finset.mem_erase.mp hm).1 (Fin.ext h)
                simp [μ₀, hmne]
            rw [hcon, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ last),
              Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub hn, Nat.cast_one]
          linarith
        have hμ₀_mono : Monotone μ₀ := fun a b hab ↦ by
          dsimp only [μ₀]
          split_ifs with ha hb1 hb2
          · exact le_rfl
          · have := a.isLt; have := b.isLt; have : a.1 ≤ b.1 := hab; omega
          · have hge := hμ₀_ge b
            simp only [μ₀, hb2] at hge
            exact hge
          · exact le_rfl
        have hbd := hcond μ₀ hμ₀_mem hμ₀_mono (n - 1) hd'n (Nat.sub_le n 1)
        have hsum_eq :
            (∑ m : Fin n with m.1 < n - 1, μ₀ m) = ((n - 1 : ℕ) : ℝ) * (δ / (n : ℝ)) := by
          have hcon : (∑ m : Fin n with m.1 < n - 1, μ₀ m) =
              ∑ _ ∈ Finset.univ.filter (fun m : Fin n ↦ m.1 < n - 1), (δ / (n : ℝ)) :=
            Finset.sum_congr rfl fun m hm ↦ by
              have hm_lt : m.1 < n - 1 := (Finset.mem_filter.mp hm).2
              simp [μ₀, hm_lt.ne]
          have hcard : (Finset.univ.filter fun m : Fin n ↦ m.1 < n - 1).card = n - 1 := by
            have hbij := Finset.card_bij (s := Finset.univ.filter fun m : Fin n ↦ m.1 < n - 1)
              (t := Finset.range (n - 1)) (fun m _ ↦ m.1)
              (fun m hm ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hm).2)
              (fun _ _ _ _ h ↦ Fin.ext h)
              (fun k hk ↦ ⟨⟨k, lt_of_lt_of_le (Finset.mem_range.mp hk) (Nat.sub_le n 1)⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hk⟩, rfl⟩)
            simpa using hbij
          rw [hcon, Finset.sum_const, hcard, nsmul_eq_mul]
        have hch_ratio : ((n - 1).choose d' : ℝ) / (n.choose d' : ℝ) =
            ((n - d' : ℕ) : ℝ) / (n : ℝ) := by
          have hd'n_le : d' ≤ n := hd'n.trans (Nat.sub_le n 1)
          have hnd'_pos : (0 : ℝ) < n.choose d' := by exact_mod_cast Nat.choose_pos hd'n_le
          have hnat : (n - 1).choose d' * n = (n - d') * n.choose d' := by
            have h1 : d' * n.choose d' = n * (n - 1).choose (d' - 1) := by
              cases d' with
              | zero => exact absurd rfl hd'.ne'
              | succ d₀ =>
                have hcm := Nat.choose_mul (n := n) (k := d₀ + 1) (s := 1) (by omega)
                simp only [Nat.choose_one_right] at hcm
                linarith
            have h2 : n.choose d' = (n - 1).choose d' + (n - 1).choose (d' - 1) := by
              have hn' : n = (n - 1) + 1 := by omega
              conv_lhs => rw [hn']
              cases d' with
              | zero => exact absurd rfl hd'.ne'
              | succ d₀ =>
                rw [Nat.choose_succ_succ, Nat.add_sub_cancel, add_comm]
            have htot : d' * n.choose d' + (n - d') * n.choose d' =
                n * (n - 1).choose d' + n * (n - 1).choose (d' - 1) := by
              rw [← add_mul, Nat.add_sub_of_le hd'n_le, h2, mul_add]
            linarith [h1, htot]
          rw [div_eq_div_iff hnd'_pos.ne' hn0]
          exact_mod_cast hnat
        rw [hsum_eq, hch_ratio] at hbd
        have hsub : ((n - d' : ℕ) : ℝ) = (n : ℝ) - (d' : ℝ) := by
          exact_mod_cast Nat.cast_sub (hd'n.trans (Nat.sub_le n 1))
        have hn1sub : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by exact_mod_cast Nat.cast_sub hn
        rw [hsub, hn1sub] at hbd
        have hmul : (n : ℝ) - (d' : ℝ) ≤ ((n : ℝ) - 1) * δ := by
          have := mul_le_mul_of_nonneg_right hbd (Nat.cast_pos.mpr hn).le
          field_simp [hn0] at this
          linarith
        exact Nat.ceil_le.mpr (by linarith)
      · have hnd' : n ≤ d' := by omega
        exact hd_le_n.trans hnd'
    · intro hdd' μ hμ_mem _hμ_mono r hdr hrn
      by_cases hr_eq : r = n
      · subst r
        have hnd'_pos : (0 : ℝ) < (Nat.choose n d' : ℝ) := by
          exact_mod_cast Nat.choose_pos (hdr.trans hrn)
        rw [div_self hnd'_pos.ne']
        have hfilt : (Finset.univ.filter fun m : Fin n ↦ m.1 < n) = Finset.univ := by
          ext m; simp
        rw [hfilt, hμ_mem.1.2]
      · have hrn1 : r ≤ n - 1 := by omega
        have hce : (1 - δ) * (n : ℝ) + δ ≤ (d' : ℝ) := (Nat.ceil_le.mp hdd').trans le_rfl
        have h1 := choose_div_le_linear_delta hn hd' hdr hrn1 hce
        have hsum_ge : (r : ℝ) * δ / (n : ℝ) ≤ ∑ m : Fin n with m.1 < r, μ m := by
          have hcard : (Finset.univ.filter fun m : Fin n ↦ m.1 < r).card = r := by
            have hbij := Finset.card_bij (s := Finset.univ.filter fun m : Fin n ↦ m.1 < r)
              (t := Finset.range r) (fun m _ ↦ m.1)
              (fun m hm ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hm).2)
              (fun _ _ _ _ h ↦ Fin.ext h)
              (fun k hk ↦ ⟨⟨k, lt_of_lt_of_le (Finset.mem_range.mp hk) hrn⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hk⟩, rfl⟩)
            simpa using hbij
          calc (r : ℝ) * δ / (n : ℝ)
              = ∑ _ ∈ Finset.univ.filter (fun m : Fin n ↦ m.1 < r), (δ / (n : ℝ)) := by
                rw [Finset.sum_const, hcard, nsmul_eq_mul, mul_div_assoc']
            _ ≤ ∑ m : Fin n with m.1 < r, μ m :=
                Finset.sum_le_sum fun m _ ↦ hμ_mem.2 m
        exact h1.trans hsum_ge
  refine le_antisymm ?_ ?_
  · exact signDim_le hd_pos ((hsim_iff d hd_pos).mpr le_rfl)
  · exact le_signDim ⟨d, hd_pos, (hsim_iff d hd_pos).mpr le_rfl⟩ fun d' hd' hd'lt hsim ↦
      absurd ((hsim_iff d' hd').mp hsim) (not_le_of_gt hd'lt)

/-- **Corollary 3.2** (``, quantum form): for `0 < n` and `0 ≤ δ ≤ 1`,
`signDim (deltaQuantumChannel n δ) = ⌈(1 - δ) n + δ⌉`. -/
theorem signDim_deltaQuantumChannel {n : ℕ} {δ : ℝ}
    (hn : 0 < n) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    signDim (deltaQuantumChannel n δ) = Nat.ceil ((1 - δ) * (n : ℝ) + δ) := by
  rw [signDim_eq_of_channelEquiv (channelEquiv_deltaQuantum_deltaClassical hn hδ0 hδ1)]
  exact signDim_deltaClassicalChannel hn hδ0 hδ1

end

end Papers.arxiv_2101_10985
