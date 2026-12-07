module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gaoyang Pang, Kang Huang, Daniel E.
   Quevedo, Branka Vucetic, Yonghui Li, Wanchun Liu, "Deep Reinforcement Learning for Wireless
   Scheduling in Distributed Networked Control", arXiv:2109.12562 (v5),
   https://arxiv.org/abs/2109.12562. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Control.CountableBellman
public import Papers.arxiv_2109_12562.ClosedLoop
public import Papers.arxiv_2109_12562.CostExpansions
public import Papers.arxiv_2109_12562.CostProposition
public import Papers.arxiv_2109_12562.MdpDefs
public import Papers.arxiv_2109_12562.MdpLaw
public import Papers.arxiv_2109_12562.MdpOpenLoop
public import Papers.arxiv_2109_12562.StabilitySufficiency

import Papers.arxiv_2109_12562.StabilitySufficiencyAux

/-!
# Exact Closed-Loop ETDC / MDP Equivalence (Section IV, Eqs. (14) and (25))

Establishes the exact post-warm-up equivalence between the continuous-state closed-loop WNCS
Expected Total Discounted Cost (Section IV, Eq. (14)) and the countable pre-decision AoI MDP
discounted cost (Section IV-C, Eq. (25)) under any stationary MDP policy embedded via
`mdpCausalPolicy k₀ a₀ ext₀ π_mdp`.

## Main declarations

- `Papers.«arxiv-2109.12562».clStageCost_cond_eq_mdpStageCost`.
- `Papers.«arxiv-2109.12562».wncsEtdc_cond_eq_mdpDiscountedCost`.
- `Papers.«arxiv-2109.12562».summable_clStageCost_cond_of_cesaro`,
  `Papers.«arxiv-2109.12562».summable_wncsEtdc_of_cesaro`,
  `Papers.«arxiv-2109.12562».summable_mdpStageCost_of_coord_bound`.

## Source correspondence

- `Manuscript.tex` (`arXiv:2109.12562v5`):
  - Section IV (Eq. (14), lines 444–448): closed-loop quadratic cost.
  - Section IV-C (Eq. (25), lines 630–656): `clStageCost_cond_eq_mdpStageCost`,
    `wncsEtdc_cond_eq_mdpDiscountedCost`.

## Formalization notes

See `README.md` (`## Formalization Notes`): pre-decision AoI state requires
`(ext, \gamma_k)` via `ExtendedAoiState` and a finite warm-up cylinder `E₀` realizing
`ValidPreHistory` at `k₀`.
-/

public section

open Filter Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2109_12562

/-! ### Exact conditional post-warm-up stage-cost and ETDC MDP equivalence -/

section ConditionalMdpEquivalence

private lemma validPreHistory_runState {net : WncsNetwork} (k₀ : ℕ)
    (β₀ γ₀ : Fin net.N → ℕ → Bool)
    (t₀ : (i : Fin net.N) → Fin ((net.plants i).v + 3) → ℕ)
    (s₀ : (i : Fin net.N) → Fin ((net.plants i).v + 2) → ℕ)
    (ext₀ : WncsMdpState net)
    (hPre₀ : ∀ i, ValidPreHistory (net.plants i).v (β₀ i) (γ₀ i) k₀ (t₀ i) (s₀ i) (ext₀ i))
    (r : ℕ) (bg : Fin r → Fin net.N → Bool × Bool) (γr : Fin net.N → Bool)
    (i : Fin net.N) :
    let βDet : ℕ → Bool := fun t ↦
      if t < k₀ then β₀ i t
      else if h : t - k₀ < r then (bg ⟨t - k₀, h⟩ i).1
      else false
    let γDet : ℕ → Bool := fun t ↦
      if t < k₀ then γ₀ i t
      else if h : t - k₀ < r then (bg ⟨t - k₀, h⟩ i).2
      else if t = k₀ + r then γr i
      else false
    ∃ t s, ValidPreHistory (net.plants i).v βDet γDet (k₀ + r) t s (mdpRunState ext₀ r bg i) := by
  intro βDet γDet
  have hrec : ∀ (q : ℕ) (hq : q ≤ r), ∃ t s,
      ValidPreHistory (net.plants i).v βDet γDet (k₀ + q) t s
        (mdpRunState ext₀ q (fun t' ↦ bg ⟨t'.1, lt_of_lt_of_le t'.isLt hq⟩) i) := by
    intro q hq
    induction q with
    | zero =>
      rw [add_zero, mdpRunState_zero]
      refine ⟨t₀ i, s₀ i, ?_⟩
      have h0 := (hPre₀ i).toTimestamps
      refine ValidPreHistory.ofTimestamps
        ⟨h0.ht0, h0.ht_strict, h0.hs_lt, fun j ↦ ?_, fun j x hx1 hx2 ↦ ?_,
          fun j ↦ ?_, fun j x hx1 hx2 ↦ ?_, h0.htau, h0.heta⟩
      · have hs : s₀ i j < t₀ i 0 :=
          (h0.hs_lt j).trans_le (h0.t_anti (Nat.zero_le _) j.castSucc.isLt)
        rw [h0.ht0] at hs
        simpa [βDet, hs] using h0.hβ_true j
      · have hxk : t₀ i j.castSucc ≤ t₀ i 0 :=
          h0.t_anti (Nat.zero_le _) j.castSucc.isLt
        rw [h0.ht0] at hxk
        have hxlt : x < k₀ := hx2.trans_le hxk
        simpa [βDet, hxlt] using h0.hβ_none j x hx1 hx2
      · have ht : t₀ i j.succ < t₀ i 0 :=
          h0.t_strictMono_rev (Fin.succ_pos j) j.succ.isLt
        rw [h0.ht0] at ht
        simpa [γDet, ht] using h0.hγ_true j
      · have hxk : t₀ i j.castSucc ≤ t₀ i 0 :=
          h0.t_anti (Nat.zero_le _) j.castSucc.isLt
        rw [h0.ht0] at hxk
        have hxlt : x < k₀ := hx2.trans_le hxk
        simpa [γDet, hxlt] using h0.hγ_none j x hx1 hx2
    | succ q ih =>
      obtain ⟨t, s, hPre⟩ := ih (by omega)
      obtain ⟨t', s', hPre'⟩ := validPreHistory_preExtStateStep hPre
      have hβ_val : βDet (k₀ + q) = (bg ⟨q, by omega⟩ i).1 := by
        dsimp only [βDet]
        split_ifs with h1 h2
        · omega
        · congr 2; ext; dsimp only; omega
        · omega
      have hγ_val : γDet (k₀ + q) = (bg ⟨q, by omega⟩ i).2 := by
        dsimp only [γDet]
        split_ifs with h1 h2 h3
        · omega
        · congr 2; ext; dsimp only; omega
        · omega
        · omega
      have hstep : preExtStateStep (mdpRunState ext₀ q
            (fun t' ↦ bg ⟨t'.1, lt_of_lt_of_le t'.isLt (Nat.le_of_succ_le hq)⟩) i)
          (βDet (k₀ + q)) (γDet (k₀ + q)) =
          mdpRunState ext₀ (q + 1) (fun t' ↦ bg ⟨t'.1, lt_of_lt_of_le t'.isLt hq⟩) i := by
        rw [hβ_val, hγ_val, mdpRunState_succ]
        rfl
      rw [add_assoc, hstep] at hPre'
      exact ⟨t', s', hPre'⟩
  simpa using hrec r le_rfl

private lemma memLp_quadratic_integrable {Ω d : Type*} [MeasurableSpace Ω] [Fintype d]
    {P : Measure Ω} {X : Ω → d → ℝ} (hX : ∀ j, MemLp (fun ω ↦ X ω j) 2 P) (S : Matrix d d ℝ) :
    Integrable (fun ω ↦ X ω ⬝ᵥ (S *ᵥ X ω)) P := by
  have hpt : (fun ω ↦ X ω ⬝ᵥ (S *ᵥ X ω)) =
      fun ω ↦ ∑ a, ∑ b, S a b * (X ω b * X ω a) := by
    ext ω; simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
  rw [hpt]
  exact integrable_finsetSum Finset.univ fun a _ ↦ integrable_finsetSum Finset.univ fun b _ ↦
    ((hX b).integrable_mul (hX a)).const_mul (S a b)

private lemma setIntegral_partition_finite {Ω α : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (S : Finset α) (E₀ : Set Ω) (hE₀ : NullMeasurableSet E₀ P)
    (T : α → Set Ω) (hT : ∀ a ∈ S, NullMeasurableSet (T a) P)
    (hdisj : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → Disjoint (T a) (T b))
    (hcov : E₀ ⊆ ⋃ a ∈ S, T a) {f : Ω → ℝ} (hf : Integrable f P) :
    ∫ ω in E₀, f ω ∂P = ∑ a ∈ S, ∫ ω in E₀ ∩ T a, f ω ∂P := by
  classical
  have hind : E₀.indicator f = ∑ a ∈ S, (E₀ ∩ T a).indicator f := by
    ext ω; rw [Finset.sum_apply]
    by_cases hω : ω ∈ E₀
    · obtain ⟨a₀, ha₀, hTa₀⟩ := Set.mem_iUnion₂.mp (hcov hω)
      rw [Set.indicator_of_mem hω, Finset.sum_eq_single a₀]
      · rw [Set.indicator_of_mem (s := E₀ ∩ T a₀) ⟨hω, hTa₀⟩]
      · intro b hb hne
        exact Set.indicator_of_notMem (s := E₀ ∩ T b) (fun h ↦
          Set.disjoint_left.mp (hdisj a₀ ha₀ b hb hne.symm) hTa₀ h.2) _
      · intro h; exact absurd ha₀ h
    · rw [Set.indicator_of_notMem hω]
      exact (Finset.sum_eq_zero fun a _ ↦
        Set.indicator_of_notMem (s := E₀ ∩ T a) (fun h ↦ hω h.1) _).symm
  rw [← integral_indicator₀ hE₀, hind]
  change ∫ ω, (∑ a ∈ S, (E₀ ∩ T a).indicator f) ω ∂P = _
  simp_rw [Finset.sum_apply]
  rw [integral_finsetSum S fun a ha ↦ hf.indicator₀ (hE₀.inter (hT a ha))]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  exact integral_indicator₀ (hE₀.inter (hT a ha))

private lemma sum_prod_gamma_eq_one {N : ℕ} (p : Fin N → Bool → ℝ)
    (hp : ∀ i, ∑ b : Bool, p i b = 1) :
    ∑ γ : Fin N → Bool, (∏ i : Fin N, p i (γ i)) = 1 := by
  rw [← Fintype.prod_sum (fun i b ↦ p i b)]
  simp_rw [hp, Finset.prod_const_one]

private lemma sum_prod_gamma_mul_eval {N : ℕ} (p : Fin N → Bool → ℝ)
    (hp : ∀ i, ∑ b : Bool, p i b = 1) (i₀ : Fin N) (g : Bool → ℝ) :
    (∑ γ : Fin N → Bool, (∏ i : Fin N, p i (γ i)) * g (γ i₀)) =
      ∑ b : Bool, p i₀ b * g b := by
  classical
  let J := Finset.univ.erase i₀
  let e : (Fin N → Bool) ≃ Bool × (J → Bool) :=
    { toFun := fun γ ↦ (γ i₀, fun j ↦ γ j.1)
      invFun := fun (b, ψ) j ↦
        if hj : j = i₀ then b else ψ ⟨j, Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩⟩
      left_inv := fun γ ↦ funext fun j ↦ by by_cases hj : j = i₀ <;> simp [hj]
      right_inv := fun ⟨b, ψ⟩ ↦ Prod.ext (by simp)
        (funext fun ⟨j, hj⟩ ↦ by simp [(Finset.mem_erase.mp hj).1]) }
  rw [← Equiv.sum_comp e.symm (fun γ : Fin N → Bool ↦ (∏ i : Fin N, p i (γ i)) * g (γ i₀)),
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  have hterm : ∀ ψ : J → Bool,
      (∏ i : Fin N, p i (e.symm (b, ψ) i)) * g (e.symm (b, ψ) i₀) =
        (p i₀ b * g b) * ∏ j : J, p j.1 (ψ j) := fun ψ ↦ by
    have he0 : e.symm (b, ψ) i₀ = b := by simp [e]
    have hprod : (∏ i : Fin N, p i (e.symm (b, ψ) i)) =
        p i₀ b * ∏ j : J, p j.1 (ψ j) := by
      rw [← Finset.mul_prod_erase Finset.univ (fun i ↦ p i (e.symm (b, ψ) i))
        (Finset.mem_univ i₀)]
      congr 1
      · simp [he0]
      · rw [← Finset.prod_coe_sort J]
        refine Finset.prod_congr rfl fun ⟨j, hj⟩ _ ↦ ?_
        simp [e, (Finset.mem_erase.mp hj).1]
    rw [hprod, he0]; ring
  simp_rw [hterm, ← Finset.mul_sum]
  have hrest : ∑ ψ : J → Bool, ∏ j : J, p j.1 (ψ j) = 1 := by
    rw [← Fintype.prod_sum (fun (j : J) b' ↦ p j.1 b')]
    exact Finset.prod_eq_one fun j _ ↦ hp j.1
  rw [hrest, mul_one]

/-- **Exact Closed-Loop Stage-Cost Equivalence (`sec:MDP`, `quadratic cost`)**:
conditional on any channel-factored warm-up cylinder `E₀` realizing deterministic receptions
`(β₀, γ₀)` and valid pre-decision AoI histories `ext₀` at slot `k₀`, the post-warm-up closed-loop
quadratic stage cost at slot `k₀ + r` under `mdpCausalPolicy k₀ a₀ ext₀ π_mdp` equals
`P.real E₀ * countableMdpStageCost (PMF.pure ext₀) (wncsMdpKernel net) (wncsMdpCost net Sx Su)
(.ofStationary π_mdp) r`. -/
theorem clStageCost_cond_eq_mdpStageCost {net : WncsNetwork} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (R : WncsRealization net Ω P) (hInit : HasBoundedInitEnergy R)
    (Sx : ∀ i : Fin net.N, Matrix (Fin (net.plants i).n) (Fin (net.plants i).n) ℝ)
    (Su : ∀ i : Fin net.N, Matrix (Fin (net.plants i).m) (Fin (net.plants i).m) ℝ)
    (xhat0 : (i : Fin net.N) → Fin (net.plants i).n → ℝ)
    (buf0 : (i : Fin net.N) → Fin (net.plants i).v → Fin (net.plants i).m → ℝ)
    (k₀ : ℕ) (a₀ : ℕ → SchedAction net.N net.M) (β₀ γ₀ : Fin net.N → ℕ → Bool)
    (t₀ : (i : Fin net.N) → Fin ((net.plants i).v + 3) → ℕ)
    (s₀ : (i : Fin net.N) → Fin ((net.plants i).v + 2) → ℕ)
    (ext₀ : WncsMdpState net)
    (hPre₀ : ∀ i, ValidPreHistory (net.plants i).v (β₀ i) (γ₀ i) k₀ (t₀ i) (s₀ i) (ext₀ i))
    (E₀ : Set Ω)
    (hE₀_fac : ∃ A₀ : Set ((idx : chanTimeRangeIndices net 0 k₀) → WncsShockType net idx.1),
      MeasurableSet A₀ ∧
      E₀ = (fun ω (idx : chanTimeRangeIndices net 0 k₀) ↦ localShockFun R idx.1 ω) ⁻¹' A₀)
    (hE₀_match : ∀ ω ∈ E₀, ∀ i : Fin net.N, ∀ t < k₀,
      schedBeta R (a₀ t) t i ω = β₀ i t ∧ schedGamma R (a₀ t) t i ω = γ₀ i t)
    (π_mdp : WncsMdpState net → SchedAction net.N net.M) (r : ℕ) :
    let π := mdpCausalPolicy k₀ a₀ ext₀ π_mdp
    ∑ i : Fin net.N, ∫ ω in E₀,
        (clPlant π R xhat0 buf0 i (k₀ + r) ω ⬝ᵥ
          (Sx i *ᵥ clPlant π R xhat0 buf0 i (k₀ + r) ω) +
         clControl π R xhat0 buf0 i (k₀ + r) ω ⬝ᵥ
          (Su i *ᵥ clControl π R xhat0 buf0 i (k₀ + r) ω)) ∂P =
      P.real E₀ * countableMdpStageCost (PMF.pure ext₀) (wncsMdpKernel net)
        (wncsMdpCost net Sx Su) (RandCausalMdpStrategy.ofStationary π_mdp) r := by
  classical
  have := R.hProb
  intro π
  let H := (Fin r → Fin net.N → Bool × Bool) × (Fin net.N → Bool)
  let actSeq (bg : Fin r → Fin net.N → Bool × Bool) : Fin (r + 1) → SchedAction net.N net.M :=
    fun q ↦ π_mdp (mdpRunState ext₀ q.1 fun t ↦ bg ⟨t.1, by omega⟩)
  let Epost : H → Set Ω := fun p ↦ {ω |
    (∀ q : Fin r, ∀ i : Fin net.N,
      schedBeta R (actSeq p.1 q.castSucc) (k₀ + q.1) i ω = (p.1 q i).1 ∧
      schedGamma R (actSeq p.1 q.castSucc) (k₀ + q.1) i ω = (p.1 q i).2) ∧
    (∀ i : Fin net.N, schedGamma R (actSeq p.1 (Fin.last r)) (k₀ + r) i ω = p.2 i)}
  let Ecl : H → Set Ω := fun p ↦ {ω |
    (∀ q : Fin r, ∀ i : Fin net.N,
      clBeta π R xhat0 buf0 i (k₀ + q.1) ω = (p.1 q i).1 ∧
      clGamma π R xhat0 buf0 i (k₀ + q.1) ω = (p.1 q i).2) ∧
    (∀ i : Fin net.N, clGamma π R xhat0 buf0 i (k₀ + r) ω = p.2 i)}
  have hcl_eq_post : ∀ p : H, E₀ ∩ Ecl p = E₀ ∩ Epost p := fun p ↦ by
    ext ω
    simp only [Set.mem_inter_iff, Ecl, Epost, Set.mem_ofPred_eq]
    refine and_congr_right fun _ ↦ ?_
    constructor
    · rintro ⟨hbg, hγ⟩
      have hq : ∀ q ≤ r, ∀ (hqr : q < r),
          clAction π R xhat0 buf0 (k₀ + q) ω = actSeq p.1 ⟨q, by omega⟩ := fun q hle hqr ↦ by
        rw [clAction_mdpCausalPolicy_add]
        dsimp only [actSeq]
        congr 2; ext t j
        · exact (hbg ⟨t.1, by omega⟩ j).1
        · exact (hbg ⟨t.1, by omega⟩ j).2
      have hactr : clAction π R xhat0 buf0 (k₀ + r) ω = actSeq p.1 (Fin.last r) := by
        rw [clAction_mdpCausalPolicy_add]
        dsimp only [actSeq, Fin.val_last]
        congr 2; ext t j
        · exact (hbg ⟨t.1, t.isLt⟩ j).1
        · exact (hbg ⟨t.1, t.isLt⟩ j).2
      refine ⟨fun q i ↦ ?_, fun i ↦ ?_⟩
      · have hactq := hq q.1 q.isLt.le q.isLt
        have hqi := hbg q i
        rw [clBeta_def, clGamma_def, hactq] at hqi
        rw [schedBeta_def, schedGamma_def]
        exact hqi
      · have hγi := hγ i
        rw [clGamma_def, hactr] at hγi
        rw [schedGamma_def]
        exact hγi
    · rintro ⟨hbg, hγ⟩
      have hq : ∀ q ≤ r, ∀ (hqr : q < r),
          clAction π R xhat0 buf0 (k₀ + q) ω = actSeq p.1 ⟨q, by omega⟩ ∧
          ∀ i, clBeta π R xhat0 buf0 i (k₀ + q) ω = (p.1 ⟨q, hqr⟩ i).1 ∧
            clGamma π R xhat0 buf0 i (k₀ + q) ω = (p.1 ⟨q, hqr⟩ i).2 := by
        intro q hle hqr
        induction q using Nat.strong_induction_on with
        | ind q ihq =>
          have hact : clAction π R xhat0 buf0 (k₀ + q) ω = actSeq p.1 ⟨q, by omega⟩ := by
            rw [clAction_mdpCausalPolicy_add]
            dsimp only [actSeq]
            congr 2; ext t j
            · exact (ihq t.1 t.isLt (by omega) (by omega)).2 j |>.1
            · exact (ihq t.1 t.isLt (by omega) (by omega)).2 j |>.2
          refine ⟨hact, fun i ↦ ?_⟩
          rw [clBeta_def, clGamma_def, hact]
          have hbi := hbg ⟨q, hqr⟩ i
          rw [schedBeta_def, schedGamma_def] at hbi
          exact hbi
      have hactr : clAction π R xhat0 buf0 (k₀ + r) ω = actSeq p.1 (Fin.last r) := by
        rw [clAction_mdpCausalPolicy_add]
        dsimp only [actSeq, Fin.val_last]
        congr 2; ext t j
        · exact (hq t.1 t.isLt.le t.isLt).2 j |>.1
        · exact (hq t.1 t.isLt.le t.isLt).2 j |>.2
      refine ⟨fun q i ↦ (hq q.1 q.isLt.le q.isLt).2 i, fun i ↦ ?_⟩
      rw [clGamma_def, hactr]
      have hγi := hγ i
      rw [schedGamma_def] at hγi
      exact hγi
  have hE₀_null : NullMeasurableSet E₀ P := nullMeasurableSet_chan hE₀_fac
  have hEcl_null : ∀ p : H, NullMeasurableSet (E₀ ∩ Ecl p) P := fun p ↦ by
    rw [hcl_eq_post p]
    exact hE₀_null.inter (nullMeasurableSet_chan (chanSeqEvent_factors_and_prob R k₀ r
      (actSeq p.1) p.1 p.2).1)
  have hcov : E₀ ⊆ ⋃ p ∈ (Finset.univ : Finset H), (E₀ ∩ Ecl p) := fun ω hω₀ ↦ by
    let p : H :=
      (fun q i ↦ (clBeta π R xhat0 buf0 i (k₀ + q.1) ω,
          clGamma π R xhat0 buf0 i (k₀ + q.1) ω),
       fun i ↦ clGamma π R xhat0 buf0 i (k₀ + r) ω)
    exact Set.mem_iUnion₂.mpr ⟨p, Finset.mem_univ p, hω₀, fun q i ↦ ⟨rfl, rfl⟩, fun i ↦ rfl⟩
  have hdisj : ∀ p₁ ∈ (Finset.univ : Finset H), ∀ p₂ ∈ (Finset.univ : Finset H),
      p₁ ≠ p₂ → Disjoint (E₀ ∩ Ecl p₁) (E₀ ∩ Ecl p₂) := fun p₁ _ p₂ _ hne ↦ by
    rw [Set.disjoint_left]
    rintro ω ⟨_, h1⟩ ⟨_, h2⟩
    apply hne; ext q i
    · exact ((h1.1 q i).1.symm.trans (h2.1 q i).1)
    · exact ((h1.1 q i).2.symm.trans (h2.1 q i).2)
    · exact (h1.2 q).symm.trans (h2.2 q)
  have hterm_eq : ∀ (p : H) (i : Fin net.N),
      ∫ ω in E₀ ∩ Epost p,
          (clPlant π R xhat0 buf0 i (k₀ + r) ω ⬝ᵥ
            (Sx i *ᵥ clPlant π R xhat0 buf0 i (k₀ + r) ω) +
           clControl π R xhat0 buf0 i (k₀ + r) ω ⬝ᵥ
            (Su i *ᵥ clControl π R xhat0 buf0 i (k₀ + r) ω)) ∂P =
        P.real (E₀ ∩ Epost p) *
          (stateCost (net.plants i) (Sx i) (mdpRunState ext₀ r p.1 i).toAoiState +
           repairedCtrlCost (net.plants i) (Su i) (mdpRunState ext₀ r p.1 i) (p.2 i)) := by
    intro p i
    let Pl := net.plants i
    let βDet : ℕ → Bool := fun t ↦
      if t < k₀ then β₀ i t else if h : t - k₀ < r then (p.1 ⟨t - k₀, h⟩ i).1 else false
    let γDet : ℕ → Bool := fun t ↦
      if t < k₀ then γ₀ i t
      else if h : t - k₀ < r then (p.1 ⟨t - k₀, h⟩ i).2
      else if t = k₀ + r then p.2 i else false
    let detX := fun ω m ↦ (detLoopTuple Pl (R.x0 i ω) (R.x0 i ω - R.es0 i ω) (xhat0 i) (buf0 i)
      (fun q ↦ R.w i q ω) (fun q ↦ R.v i q ω) βDet γDet m).1
    let detXhat := fun ω m ↦ (detLoopTuple Pl (R.x0 i ω) (R.x0 i ω - R.es0 i ω) (xhat0 i)
      (buf0 i) (fun q ↦ R.w i q ω) (fun q ↦ R.v i q ω) βDet γDet m).2.2.1
    let detU := fun ω m ↦ (detLoopTuple Pl (R.x0 i ω) (R.x0 i ω - R.es0 i ω) (xhat0 i) (buf0 i)
      (fun q ↦ R.w i q ω) (fun q ↦ R.v i q ω) βDet γDet m).2.2.2 ⟨0, Pl.hv⟩
    have hEpost_fac0 := set_factors_chan_mono R (Nat.zero_le k₀) (le_refl (k₀ + r + 1))
      (chanSeqEvent_factors_and_prob R k₀ r (actSeq p.1) p.1 p.2).1
    have hE₀_fac1 := set_factors_chan_mono R (le_refl 0) (by omega : k₀ ≤ k₀ + r + 1) hE₀_fac
    obtain ⟨A₀, hA₀, hA₀_eq⟩ := hE₀_fac1
    obtain ⟨Ap, hAp, hAp_eq⟩ := hEpost_fac0
    have hEp_fac : ∃ A : Set ((idx : chanTimeRangeIndices net 0 (k₀ + r + 1)) →
          WncsShockType net idx.1),
        MeasurableSet A ∧ E₀ ∩ Epost p =
          (fun ω (idx : chanTimeRangeIndices net 0 (k₀ + r + 1)) ↦
            localShockFun R idx.1 ω) ⁻¹' A :=
      ⟨A₀ ∩ Ap, hA₀.inter hAp, by dsimp only [Epost]; rw [hA₀_eq, hAp_eq]; rfl⟩
    have hagree : ∀ ω ∈ E₀ ∩ Epost p,
        clPlant π R xhat0 buf0 i (k₀ + r) ω = detX ω (k₀ + r) ∧
        clControl π R xhat0 buf0 i (k₀ + r) ω = detU ω (k₀ + r) := by
      intro ω hω
      have hω_cl : ω ∈ E₀ ∩ Ecl p := (hcl_eq_post p).symm ▸ hω
      have hβ_ag : ∀ t < k₀ + r, clBeta π R xhat0 buf0 i t ω = βDet t := fun t ht ↦ by
        by_cases htk₀ : t < k₀
        · rw [clBeta_def, clAction_mdpCausalPolicy_lt R xhat0 buf0 k₀ a₀ ext₀ π_mdp htk₀]
          have hm := (hE₀_match ω hω.1 i t htk₀).1
          rw [schedBeta_def] at hm
          simp only [βDet, htk₀, ↓reduceIte]
          exact hm
        · have hsub : t - k₀ < r := by omega
          have heq := (hω_cl.2.1 ⟨t - k₀, hsub⟩ i).1
          rw [show k₀ + (t - k₀) = t by omega] at heq
          simp only [βDet, htk₀, ↓reduceIte, hsub, ↓reduceDIte, heq]
      have hγ_ag : ∀ t ≤ k₀ + r, clGamma π R xhat0 buf0 i t ω = γDet t := fun t ht ↦ by
        by_cases htk₀ : t < k₀
        · rw [clGamma_def, clAction_mdpCausalPolicy_lt R xhat0 buf0 k₀ a₀ ext₀ π_mdp htk₀]
          have hm := (hE₀_match ω hω.1 i t htk₀).2
          rw [schedGamma_def] at hm
          simp only [γDet, htk₀, ↓reduceIte]
          exact hm
        · by_cases hlt : t - k₀ < r
          · have heq := (hω_cl.2.1 ⟨t - k₀, hlt⟩ i).2
            rw [show k₀ + (t - k₀) = t by omega] at heq
            simp only [γDet, htk₀, ↓reduceIte, hlt, ↓reduceDIte, heq]
          · have htr : t = k₀ + r := by omega
            subst htr
            simp only [γDet, show ¬ (k₀ + r < k₀) by omega, ↓reduceIte,
              show ¬ (k₀ + r - k₀ < r) by omega, ↓reduceDIte, hω_cl.2.2 i]
      have hcl := cl_eq_detLoop_of_agree π R xhat0 buf0 i ω βDet γDet (k₀ + r) hβ_ag hγ_ag
        (k₀ + r) le_rfl
      refine ⟨hcl.1, ?_⟩
      rw [clControl_eq_appliedControl, appliedControl_apply, ← clBuf_eq_controlBuffer, hcl.2.2.2]
    have hset_congr :
        ∫ ω in E₀ ∩ Epost p,
            (clPlant π R xhat0 buf0 i (k₀ + r) ω ⬝ᵥ
              (Sx i *ᵥ clPlant π R xhat0 buf0 i (k₀ + r) ω) +
             clControl π R xhat0 buf0 i (k₀ + r) ω ⬝ᵥ
              (Su i *ᵥ clControl π R xhat0 buf0 i (k₀ + r) ω)) ∂P =
          ∫ ω in E₀ ∩ Epost p,
            (detX ω (k₀ + r) ⬝ᵥ (Sx i *ᵥ detX ω (k₀ + r)) +
             detU ω (k₀ + r) ⬝ᵥ (Su i *ᵥ detU ω (k₀ + r))) ∂P :=
      setIntegral_congr_ae₀ (nullMeasurableSet_chan hEp_fac)
        (Eventually.of_forall fun ω hω ↦ by rw [(hagree ω hω).1, (hagree ω hω).2])
    obtain ⟨fD, hfD, hfD_eq⟩ := detLoopTuple_data_factors R i (xhat0 i) (buf0 i) βDet γDet
      (k₀ + r + 1) (k₀ + r) (Nat.le_succ _)
    have hG_fac : ∃ f : ((idx : dataShockIndices net (k₀ + r + 1)) → WncsShockType net idx.1) → ℝ,
        Measurable f ∧ ∀ ω,
          (detX ω (k₀ + r) ⬝ᵥ (Sx i *ᵥ detX ω (k₀ + r)) +
           detU ω (k₀ + r) ⬝ᵥ (Su i *ᵥ detU ω (k₀ + r))) =
            f (fun idx ↦ localShockFun R idx.1 ω) := by
      let fx := fun q ↦ (fD q).1
      let fu := fun q ↦ (fD q).2.2.2 ⟨0, Pl.hv⟩
      have hfx : Measurable fx := measurable_fst.comp hfD
      have hbuf : Measurable fun q ↦ (fD q).2.2.2 :=
        (measurable_snd.comp (measurable_snd.comp measurable_snd)).comp hfD
      have hfu : Measurable fu :=
        (measurable_pi_apply (⟨0, Pl.hv⟩ : Fin (net.plants i).v)).comp hbuf
      have hquad : ∀ {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ)
          (g : ((idx : dataShockIndices net (k₀ + r + 1)) → WncsShockType net idx.1) →
            Fin d → ℝ),
          Measurable g → Measurable fun q ↦ g q ⬝ᵥ (S *ᵥ g q) := fun S g hg ↦ by
        simp only [dotProduct]
        exact Finset.measurable_sum Finset.univ fun j _ ↦
          ((measurable_pi_apply j).comp hg).mul
            ((measurable_pi_apply j).comp (measurable_mulVec S hg))
      refine ⟨fun q ↦ fx q ⬝ᵥ (Sx i *ᵥ fx q) + fu q ⬝ᵥ (Su i *ᵥ fu q),
        (hquad (Sx i) fx hfx).add (hquad (Su i) fu hfu), fun ω ↦ ?_⟩
      dsimp only [detX, detU, Pl, fx, fu]
      rw [hfD_eq ω]
    rw [hset_congr, setIntegral_eq_measureReal_mul_chan_data R (k₀ + r + 1) hEp_fac hG_fac]
    congr 1
    obtain ⟨t, s, hPre⟩ := validPreHistory_runState k₀ β₀ γ₀ t₀ s₀ ext₀ hPre₀ r p.1 p.2 i
    have h1 := proposition_one_repaired R i (Sx i) (xhat0 i) (buf0 i) βDet γDet detX detXhat detU
      (fun ω m ↦ (detLoop_eq Pl _ _ _ _ _ _ βDet γDet).1 m)
      (fun ω m ↦ (detLoop_eq Pl _ _ _ _ _ _ βDet γDet).2.2.1 m)
      (fun ω m ↦ (detLoop_eq Pl _ _ _ _ _ _ βDet γDet).2.2.2 m)
      (ValidCovHistory.to_truncate hPre)
    have h2 := proposition_two_repaired R i (Su i) (xhat0 i) (buf0 i) βDet γDet detXhat detU
      (fun ω m ↦ (detLoop_eq Pl _ _ _ _ _ _ βDet γDet).2.2.1 m)
      (fun ω m ↦ (detLoop_eq Pl _ _ _ _ _ _ βDet γDet).2.2.2 m)
      hPre
    have hγr_eq : γDet (k₀ + r) = p.2 i := by
      simp only [γDet, show ¬ (k₀ + r < k₀) by omega, ↓reduceIte,
        show ¬ (k₀ + r - k₀ < r) by omega, ↓reduceDIte]
    rw [integral_add h1.1 h2.1, h1.2, h2.2, hγr_eq]
  have hint_cl : ∀ i : Fin net.N, Integrable (fun ω ↦
      clPlant π R xhat0 buf0 i (k₀ + r) ω ⬝ᵥ (Sx i *ᵥ clPlant π R xhat0 buf0 i (k₀ + r) ω) +
      clControl π R xhat0 buf0 i (k₀ + r) ω ⬝ᵥ (Su i *ᵥ clControl π R xhat0 buf0 i (k₀ + r) ω))
      P := fun i ↦
    (memLp_quadratic_integrable (memLp_closedLoop_all π R hInit xhat0 buf0 (k₀ + r) i).1 (Sx i)).add
      (memLp_quadratic_integrable (memLp_closedLoop_all π R hInit xhat0 buf0 (k₀ + r) i).2.2.2.2
        (Su i))
  have hsum_left :
      ∑ i : Fin net.N, ∫ ω in E₀,
          (clPlant π R xhat0 buf0 i (k₀ + r) ω ⬝ᵥ
            (Sx i *ᵥ clPlant π R xhat0 buf0 i (k₀ + r) ω) +
           clControl π R xhat0 buf0 i (k₀ + r) ω ⬝ᵥ
            (Su i *ᵥ clControl π R xhat0 buf0 i (k₀ + r) ω)) ∂P =
        ∑ p : H, P.real (E₀ ∩ Epost p) *
          ∑ i : Fin net.N,
            (stateCost (net.plants i) (Sx i) (mdpRunState ext₀ r p.1 i).toAoiState +
             repairedCtrlCost (net.plants i) (Su i) (mdpRunState ext₀ r p.1 i) (p.2 i)) := by
    have hpart : ∀ i : Fin net.N, ∫ ω in E₀,
          (clPlant π R xhat0 buf0 i (k₀ + r) ω ⬝ᵥ
            (Sx i *ᵥ clPlant π R xhat0 buf0 i (k₀ + r) ω) +
           clControl π R xhat0 buf0 i (k₀ + r) ω ⬝ᵥ
            (Su i *ᵥ clControl π R xhat0 buf0 i (k₀ + r) ω)) ∂P =
        ∑ p : H, P.real (E₀ ∩ Epost p) *
          (stateCost (net.plants i) (Sx i) (mdpRunState ext₀ r p.1 i).toAoiState +
           repairedCtrlCost (net.plants i) (Su i) (mdpRunState ext₀ r p.1 i) (p.2 i)) := fun i ↦ by
      rw [setIntegral_partition_finite Finset.univ E₀ hE₀_null (fun p ↦ E₀ ∩ Ecl p)
        (fun p _ ↦ hEcl_null p) hdisj hcov (hint_cl i)]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [show E₀ ∩ (E₀ ∩ Ecl p) = E₀ ∩ Epost p by rw [← Set.inter_assoc, Set.inter_self,
        hcl_eq_post p]]
      exact hterm_eq p i
    simp_rw [hpart]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ ↦ by rw [← Finset.mul_sum]
  rw [hsum_left]
  have hprob_p : ∀ p : H, P.real (E₀ ∩ Epost p) =
      P.real E₀ * (mdpBgLaw ext₀ π_mdp r p.1).toReal *
        ∏ i : Fin net.N, (plantGammaPMF net (π_mdp (mdpRunState ext₀ r p.1)) i (p.2 i)).toReal :=
    fun p ↦ by
      have hfac := (chanSeqEvent_factors_and_prob R k₀ r (actSeq p.1) p.1 p.2)
      rw [measureReal_inter_chan R (le_refl k₀) hE₀_fac hfac.1, hfac.2,
        mdpBgLaw_toReal ext₀ π_mdp r p.1, mul_assoc]
      rfl
  simp_rw [hprob_p]
  have hsum_bg :
      (∑ p : H, (P.real E₀ * (mdpBgLaw ext₀ π_mdp r p.1).toReal *
          ∏ i : Fin net.N, (plantGammaPMF net (π_mdp (mdpRunState ext₀ r p.1)) i (p.2 i)).toReal) *
          ∑ i : Fin net.N,
            (stateCost (net.plants i) (Sx i) (mdpRunState ext₀ r p.1 i).toAoiState +
             repairedCtrlCost (net.plants i) (Su i) (mdpRunState ext₀ r p.1 i) (p.2 i))) =
        P.real E₀ * ∑ bg : Fin r → Fin net.N → Bool × Bool,
          (mdpBgLaw ext₀ π_mdp r bg).toReal *
            wncsMdpCost net Sx Su (mdpRunState ext₀ r bg) (π_mdp (mdpRunState ext₀ r bg)) := by
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun bg _ ↦ ?_
    have hpγ : ∀ i : Fin net.N,
        ∑ b : Bool, (plantGammaPMF net (π_mdp (mdpRunState ext₀ r bg)) i b).toReal = 1 := fun i ↦ by
      have hsum : (∑ b : Bool, plantGammaPMF net (π_mdp (mdpRunState ext₀ r bg)) i b) =
          ∑' b : Bool, plantGammaPMF net (π_mdp (mdpRunState ext₀ r bg)) i b :=
        (tsum_fintype _).symm
      rw [Fintype.sum_bool, ← ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _),
        ← Fintype.sum_bool, hsum, PMF.tsum_coe, ENNReal.toReal_one]
    have hinner :
        (∑ γr : Fin net.N → Bool,
          (P.real E₀ * (mdpBgLaw ext₀ π_mdp r bg).toReal *
            ∏ i : Fin net.N, (plantGammaPMF net (π_mdp (mdpRunState ext₀ r bg)) i (γr i)).toReal) *
            ∑ i : Fin net.N,
              (stateCost (net.plants i) (Sx i) (mdpRunState ext₀ r bg i).toAoiState +
               repairedCtrlCost (net.plants i) (Su i) (mdpRunState ext₀ r bg i) (γr i))) =
          P.real E₀ * ((mdpBgLaw ext₀ π_mdp r bg).toReal *
            wncsMdpCost net Sx Su (mdpRunState ext₀ r bg) (π_mdp (mdpRunState ext₀ r bg))) := by
      have hrw : ∀ γr : Fin net.N → Bool,
          (P.real E₀ * (mdpBgLaw ext₀ π_mdp r bg).toReal *
            ∏ i : Fin net.N, (plantGammaPMF net (π_mdp (mdpRunState ext₀ r bg)) i (γr i)).toReal) *
            ∑ i : Fin net.N,
              (stateCost (net.plants i) (Sx i) (mdpRunState ext₀ r bg i).toAoiState +
               repairedCtrlCost (net.plants i) (Su i) (mdpRunState ext₀ r bg i) (γr i)) =
          (P.real E₀ * (mdpBgLaw ext₀ π_mdp r bg).toReal) *
            ((∏ i : Fin net.N,
                (plantGammaPMF net (π_mdp (mdpRunState ext₀ r bg)) i (γr i)).toReal) *
              ∑ i : Fin net.N,
                (stateCost (net.plants i) (Sx i) (mdpRunState ext₀ r bg i).toAoiState +
                 repairedCtrlCost (net.plants i) (Su i) (mdpRunState ext₀ r bg i) (γr i))) :=
        fun γr ↦ by ring
      simp_rw [hrw, ← Finset.mul_sum, mul_assoc]
      congr 2
      have hcomm : (∑ γr : Fin net.N → Bool,
          (∏ i : Fin net.N, (plantGammaPMF net (π_mdp (mdpRunState ext₀ r bg)) i (γr i)).toReal) *
            ∑ i : Fin net.N,
              (stateCost (net.plants i) (Sx i) (mdpRunState ext₀ r bg i).toAoiState +
               repairedCtrlCost (net.plants i) (Su i) (mdpRunState ext₀ r bg i) (γr i))) =
          ∑ i : Fin net.N, ∑ γr : Fin net.N → Bool,
            ((∏ j : Fin net.N,
                (plantGammaPMF net (π_mdp (mdpRunState ext₀ r bg)) j (γr j)).toReal) *
              stateCost (net.plants i) (Sx i) (mdpRunState ext₀ r bg i).toAoiState +
             (∏ j : Fin net.N,
                (plantGammaPMF net (π_mdp (mdpRunState ext₀ r bg)) j (γr j)).toReal) *
              repairedCtrlCost (net.plants i) (Su i) (mdpRunState ext₀ r bg i) (γr i)) := by
        simp_rw [Finset.mul_sum, mul_add]
        exact Finset.sum_comm
      rw [hcomm, wncsMdpCost_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, sum_prod_gamma_eq_one _ hpγ, one_mul,
        sum_prod_gamma_mul_eval _ hpγ i, Fintype.sum_bool]
    exact hinner
  rw [hsum_bg]
  congr 1
  rw [countableMdpStageCost_apply, ← mdpBgLaw_map_traj ext₀ π_mdp r]
  let V_h : (Fin (r + 1) → WncsMdpState net) → ℝ := fun h ↦
    ∑ a : SchedAction net.N net.M,
      (RandCausalMdpStrategy.ofStationary π_mdp r h a).toReal *
        wncsMdpCost net Sx Su (h (Fin.last r)) a
  have hV_val : ∀ h : Fin (r + 1) → WncsMdpState net,
      V_h h = wncsMdpCost net Sx Su (h (Fin.last r)) (π_mdp (h (Fin.last r))) := fun h ↦ by
    dsimp only [V_h]
    rw [Finset.sum_eq_single (π_mdp (h (Fin.last r)))]
    · simp
    · intro a _ hne
      simp [PMF.pure_apply, hne]
    · intro habs; exact absurd (Finset.mem_univ _) habs
  have htsum_eq : ∑' h : Fin (r + 1) → WncsMdpState net,
        ((mdpBgLaw ext₀ π_mdp r).map (mdpTrajOfBg ext₀ r) h).toReal * V_h h =
      ∑ bg : Fin r → Fin net.N → Bool × Bool, (mdpBgLaw ext₀ π_mdp r bg).toReal *
        V_h (mdpTrajOfBg ext₀ r bg) := by
    let p := mdpBgLaw ext₀ π_mdp r
    let φ := mdpTrajOfBg ext₀ r
    have h1 : ∀ h : Fin (r + 1) → WncsMdpState net,
        ((p.map φ) h).toReal * V_h h =
          ∑ bg ∈ Finset.univ.filter (fun bg ↦ φ bg = h), (p bg).toReal * V_h (φ bg) := fun h ↦ by
      have hrhs : ∑ bg ∈ Finset.univ.filter (fun bg ↦ φ bg = h), (p bg).toReal * V_h (φ bg) =
          (∑ bg ∈ Finset.univ.filter (fun bg ↦ φ bg = h), p bg).toReal * V_h h := by
        rw [ENNReal.toReal_sum (fun _ _ ↦ p.apply_ne_top _), Finset.sum_mul]
        exact Finset.sum_congr rfl fun bg hbg ↦ by rw [(Finset.mem_filter.mp hbg).2]
      rw [PMF.map_apply, tsum_fintype, hrhs]
      congr 2
      rw [Finset.sum_filter]
      refine Finset.sum_congr (by ext x; simp) fun bg _ ↦ ?_
      by_cases hbg : h = φ bg
      · simp [hbg]
      · simp [hbg, Ne.symm hbg]
    have hsup : ∑' h : Fin (r + 1) → WncsMdpState net, ((p.map φ) h).toReal * V_h h =
        ∑ h ∈ Finset.univ.image φ, ((p.map φ) h).toReal * V_h h := by
      refine tsum_eq_sum fun h hh ↦ ?_
      have hz : (p.map φ) h = 0 := by
        rw [PMF.map_apply, tsum_fintype]
        refine Finset.sum_eq_zero fun bg _ ↦ ?_
        have hne : h ≠ φ bg := fun heq ↦
          hh (Finset.mem_image.mpr ⟨bg, Finset.mem_univ bg, heq.symm⟩)
        simp [hne]
      simp [hz]
    rw [hsup]
    simp_rw [h1]
    exact Finset.sum_fiberwise_of_maps_to (fun bg _ ↦
      Finset.mem_image_of_mem φ (Finset.mem_univ bg)) _
  refine (Finset.sum_congr rfl fun bg _ ↦ by
    rw [hV_val (mdpTrajOfBg ext₀ r bg), mdpTrajOfBg_last]).trans htsum_eq.symm

/-- **Exact Post-Warm-Up ETDC / MDP Discounted-Cost Equivalence (`sec:MDP`, `eq:problem`)**:
under any channel-factored warm-up cylinder `E₀` with `0 < P.real E₀` realizing deterministic
receptions `(β₀, γ₀)` and valid pre-decision AoI histories `ext₀` at `k₀`, and any discount factor
`ϑ ∈ (0, 1)`, the post-warm-up closed-loop ETDC series conditioned on `E₀` is summable iff the MDP
discounted-cost series is summable, and its sum equals
`P.real E₀ * countableMdpDiscountedCost (PMF.pure ext₀) (wncsMdpKernel net)
(wncsMdpCost net Sx Su) ϑ (.ofStationary π_mdp)`. -/
theorem wncsEtdc_cond_eq_mdpDiscountedCost {net : WncsNetwork} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (R : WncsRealization net Ω P) (hInit : HasBoundedInitEnergy R)
    (Sx : ∀ i : Fin net.N, Matrix (Fin (net.plants i).n) (Fin (net.plants i).n) ℝ)
    (Su : ∀ i : Fin net.N, Matrix (Fin (net.plants i).m) (Fin (net.plants i).m) ℝ)
    (xhat0 : (i : Fin net.N) → Fin (net.plants i).n → ℝ)
    (buf0 : (i : Fin net.N) → Fin (net.plants i).v → Fin (net.plants i).m → ℝ)
    (k₀ : ℕ) (a₀ : ℕ → SchedAction net.N net.M) (β₀ γ₀ : Fin net.N → ℕ → Bool)
    (t₀ : (i : Fin net.N) → Fin ((net.plants i).v + 3) → ℕ)
    (s₀ : (i : Fin net.N) → Fin ((net.plants i).v + 2) → ℕ)
    (ext₀ : WncsMdpState net)
    (hPre₀ : ∀ i, ValidPreHistory (net.plants i).v (β₀ i) (γ₀ i) k₀ (t₀ i) (s₀ i) (ext₀ i))
    (E₀ : Set Ω)
    (hE₀_fac : ∃ A₀ : Set ((idx : chanTimeRangeIndices net 0 k₀) → WncsShockType net idx.1),
      MeasurableSet A₀ ∧
      E₀ = (fun ω (idx : chanTimeRangeIndices net 0 k₀) ↦ localShockFun R idx.1 ω) ⁻¹' A₀)
    (hE₀_match : ∀ ω ∈ E₀, ∀ i : Fin net.N, ∀ t < k₀,
      schedBeta R (a₀ t) t i ω = β₀ i t ∧ schedGamma R (a₀ t) t i ω = γ₀ i t)
    (π_mdp : WncsMdpState net → SchedAction net.N net.M) (ϑ : ℝ)
    (_hϑ₀ : 0 < ϑ) (_hϑ₁ : ϑ < 1) (hE₀_pos : 0 < P.real E₀) :
    let π := mdpCausalPolicy k₀ a₀ ext₀ π_mdp
    (Summable (fun r : ℕ ↦ ϑ ^ r * ∑ i : Fin net.N, ∫ ω in E₀,
        (clPlant π R xhat0 buf0 i (k₀ + r) ω ⬝ᵥ
          (Sx i *ᵥ clPlant π R xhat0 buf0 i (k₀ + r) ω) +
         clControl π R xhat0 buf0 i (k₀ + r) ω ⬝ᵥ
          (Su i *ᵥ clControl π R xhat0 buf0 i (k₀ + r) ω)) ∂P) ↔
      Summable (fun r : ℕ ↦ ϑ ^ r * countableMdpStageCost (PMF.pure ext₀) (wncsMdpKernel net)
        (wncsMdpCost net Sx Su) (RandCausalMdpStrategy.ofStationary π_mdp) r)) ∧
    ∑' r : ℕ, ϑ ^ r * ∑ i : Fin net.N, ∫ ω in E₀,
        (clPlant π R xhat0 buf0 i (k₀ + r) ω ⬝ᵥ
          (Sx i *ᵥ clPlant π R xhat0 buf0 i (k₀ + r) ω) +
         clControl π R xhat0 buf0 i (k₀ + r) ω ⬝ᵥ
          (Su i *ᵥ clControl π R xhat0 buf0 i (k₀ + r) ω)) ∂P =
      P.real E₀ * countableMdpDiscountedCost (PMF.pure ext₀) (wncsMdpKernel net)
        (wncsMdpCost net Sx Su) ϑ (RandCausalMdpStrategy.ofStationary π_mdp) := by
  intro π
  have hr : ∀ r : ℕ, ϑ ^ r * ∑ i : Fin net.N, ∫ ω in E₀,
      (clPlant π R xhat0 buf0 i (k₀ + r) ω ⬝ᵥ
        (Sx i *ᵥ clPlant π R xhat0 buf0 i (k₀ + r) ω) +
       clControl π R xhat0 buf0 i (k₀ + r) ω ⬝ᵥ
        (Su i *ᵥ clControl π R xhat0 buf0 i (k₀ + r) ω)) ∂P =
      P.real E₀ * (ϑ ^ r * countableMdpStageCost (PMF.pure ext₀) (wncsMdpKernel net)
        (wncsMdpCost net Sx Su) (RandCausalMdpStrategy.ofStationary π_mdp) r) := fun r ↦ by
    rw [clStageCost_cond_eq_mdpStageCost R hInit Sx Su xhat0 buf0 k₀ a₀ β₀ γ₀ t₀ s₀ ext₀
      hPre₀ E₀ hE₀_fac hE₀_match π_mdp r]
    ring
  refine ⟨?_, ?_⟩
  · simp_rw [hr]
    exact summable_mul_left_iff hE₀_pos.ne'
  · rw [tsum_congr hr, tsum_mul_left, countableMdpDiscountedCost_apply]

private lemma abs_dotProduct_mulVec_le {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) (v : Fin d → ℝ) :
    |v ⬝ᵥ (S *ᵥ v)| ≤ (∑ a : Fin d, ∑ b : Fin d, |S a b|) * (v ⬝ᵥ v) := by
  have hpt : v ⬝ᵥ (S *ᵥ v) = ∑ a : Fin d, ∑ b : Fin d, S a b * (v b * v a) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
  rw [hpt]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun a _ ↦ ?_
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun b _ ↦ ?_
  rw [abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have ha : v a * v a ≤ v ⬝ᵥ v :=
    Finset.single_le_sum (fun j _ ↦ mul_self_nonneg (v j)) (Finset.mem_univ a)
  have hb : v b * v b ≤ v ⬝ᵥ v :=
    Finset.single_le_sum (fun j _ ↦ mul_self_nonneg (v j)) (Finset.mem_univ b)
  have hsq : 0 ≤ (|v b| - |v a|) ^ 2 := sq_nonneg _
  have h1 : |v b * v a| = |v b| * |v a| := abs_mul _ _
  have h2 : |v b| ^ 2 = v b * v b := by rw [sq_abs, sq]
  have h3 : |v a| ^ 2 = v a * v a := by rw [sq_abs, sq]
  nlinarith

private lemma cesaro_single_term_le {N : ℕ} (n : Fin N → ℕ) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {x : (i : Fin N) → ℕ → Ω → Fin (n i) → ℝ}
    (hx : IsMeanSquareStable n P x) (i : Fin N) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ, ∫ ω, x i m ω ⬝ᵥ x i m ω ∂P ≤ C * ((m : ℝ) + 1) := by
  rw [isMeanSquareStable_iff_exists_bound] at hx
  obtain ⟨_, C₀, hC₀⟩ := hx i
  let C₁ : ℝ := max (max C₀ 0) (∫ ω, x i 0 ω ⬝ᵥ x i 0 ω ∂P)
  have hC1_nn : 0 ≤ C₁ := (le_max_right C₀ 0).trans (le_max_left _ _)
  refine ⟨C₁, hC1_nn, fun m ↦ ?_⟩
  rcases m with _ | m
  · simp only [Nat.cast_zero, zero_add, mul_one]
    exact le_max_right _ _
  · have hle := hC₀ (m + 1) (by omega)
    have hpos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos m)
    rw [inv_mul_le_iff₀ hpos] at hle
    have hsing : ∫ ω, x i (m + 1) ω ⬝ᵥ x i (m + 1) ω ∂P ≤
        ∑ k ∈ Finset.Icc 1 (m + 1), ∫ ω, x i k ω ⬝ᵥ x i k ω ∂P :=
      Finset.single_le_sum (f := fun k ↦ ∫ ω, x i k ω ⬝ᵥ x i k ω ∂P)
        (fun k _ ↦ integral_nonneg fun _ ↦ dotProduct_self_star_nonneg _)
        (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
    have hC0_le : C₀ ≤ C₁ := (le_max_left C₀ 0).trans (le_max_left _ _)
    calc ∫ ω, x i (m + 1) ω ⬝ᵥ x i (m + 1) ω ∂P
        ≤ C₀ * ((m + 1 : ℕ) : ℝ) := hsing.trans (hle.trans_eq (mul_comm _ _))
      _ ≤ C₁ * ((m + 1 : ℕ) : ℝ) := mul_le_mul_of_nonneg_right hC0_le (Nat.cast_nonneg _)
      _ ≤ C₁ * (((m + 1 : ℕ) : ℝ) + 1) := mul_le_mul_of_nonneg_left (by linarith) hC1_nn

/-- **Cesàro Summability of Conditioned Post-Warm-Up ETDC (`quadratic cost`)**:
if a causal policy is `IsMeanSquareStable` for both `clPlant` and `clControl`, then for every
`ϑ ∈ [0, 1)`, event `E`, and shift `k₀`, the discounted stage-cost series conditioned on `E` is
`Summable`. -/
theorem summable_clStageCost_cond_of_cesaro {net : WncsNetwork} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (R : WncsRealization net Ω P) (hInit : HasBoundedInitEnergy R)
    (π : CausalPolicy net)
    (Sx : ∀ i : Fin net.N, Matrix (Fin (net.plants i).n) (Fin (net.plants i).n) ℝ)
    (Su : ∀ i : Fin net.N, Matrix (Fin (net.plants i).m) (Fin (net.plants i).m) ℝ)
    (xhat0 : (i : Fin net.N) → Fin (net.plants i).n → ℝ)
    (buf0 : (i : Fin net.N) → Fin (net.plants i).v → Fin (net.plants i).m → ℝ)
    (hx : IsMeanSquareStable (fun i ↦ (net.plants i).n) P
      (fun i k ω ↦ clPlant π R xhat0 buf0 i k ω))
    (hu : IsMeanSquareStable (fun i ↦ (net.plants i).m) P
      (fun i k ω ↦ clControl π R xhat0 buf0 i k ω))
    (E : Set Ω) (k₀ : ℕ) {ϑ : ℝ} (hϑ₀ : 0 ≤ ϑ) (hϑ₁ : ϑ < 1) :
    Summable fun r : ℕ ↦ ϑ ^ r * ∑ i : Fin net.N, ∫ ω in E,
      (clPlant π R xhat0 buf0 i (k₀ + r) ω ⬝ᵥ
        (Sx i *ᵥ clPlant π R xhat0 buf0 i (k₀ + r) ω) +
       clControl π R xhat0 buf0 i (k₀ + r) ω ⬝ᵥ
        (Su i *ᵥ clControl π R xhat0 buf0 i (k₀ + r) ω)) ∂P := by
  have := R.hProb
  let normS : ∀ {d : ℕ}, Matrix (Fin d) (Fin d) ℝ → ℝ := fun {d} S ↦
    ∑ a : Fin d, ∑ b : Fin d, |S a b|
  have hnormS_nn : ∀ {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ), 0 ≤ normS S := fun S ↦
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hCx : ∀ i : Fin net.N, ∃ Cx : ℝ, 0 ≤ Cx ∧
      ∀ m : ℕ, ∫ ω, clPlant π R xhat0 buf0 i m ω ⬝ᵥ clPlant π R xhat0 buf0 i m ω ∂P ≤
        Cx * ((m : ℝ) + 1) :=
    fun i ↦ cesaro_single_term_le _ hx i
  have hCu : ∀ i : Fin net.N, ∃ Cu : ℝ, 0 ≤ Cu ∧
      ∀ m : ℕ, ∫ ω, clControl π R xhat0 buf0 i m ω ⬝ᵥ clControl π R xhat0 buf0 i m ω ∂P ≤
        Cu * ((m : ℝ) + 1) :=
    fun i ↦ cesaro_single_term_le _ hu i
  choose Cx hCx_nn hCx_le using hCx
  choose Cu hCu_nn hCu_le using hCu
  let K : ℝ := ∑ i : Fin net.N, (normS (Sx i) * Cx i + normS (Su i) * Cu i)
  have hK_nn : 0 ≤ K := Finset.sum_nonneg fun i _ ↦
    add_nonneg (mul_nonneg (hnormS_nn _) (hCx_nn i)) (mul_nonneg (hnormS_nn _) (hCu_nn i))
  have hMaj : Summable fun r : ℕ ↦ (K * ((k₀ : ℝ) + 1)) * ϑ ^ r + K * ((r : ℝ) ^ 1 * ϑ ^ r) :=
    ((summable_geometric_of_lt_one hϑ₀ hϑ₁).mul_left _).add
      ((summable_pow_mul_geometric_of_norm_lt_one 1
        (by simpa [Real.norm_of_nonneg hϑ₀] using hϑ₁)).mul_left K)
  refine Summable.of_norm_bounded hMaj fun r ↦ ?_
  have hstage :
      |∑ i : Fin net.N, ∫ ω in E,
          (clPlant π R xhat0 buf0 i (k₀ + r) ω ⬝ᵥ
            (Sx i *ᵥ clPlant π R xhat0 buf0 i (k₀ + r) ω) +
           clControl π R xhat0 buf0 i (k₀ + r) ω ⬝ᵥ
            (Su i *ᵥ clControl π R xhat0 buf0 i (k₀ + r) ω)) ∂P| ≤
        K * ((k₀ : ℝ) + 1 + (r : ℝ)) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ i : Fin net.N, |∫ ω in E,
            (clPlant π R xhat0 buf0 i (k₀ + r) ω ⬝ᵥ
              (Sx i *ᵥ clPlant π R xhat0 buf0 i (k₀ + r) ω) +
             clControl π R xhat0 buf0 i (k₀ + r) ω ⬝ᵥ
              (Su i *ᵥ clControl π R xhat0 buf0 i (k₀ + r) ω)) ∂P|
        ≤ ∑ i : Fin net.N, (normS (Sx i) * Cx i + normS (Su i) * Cu i) *
            ((k₀ : ℝ) + 1 + (r : ℝ)) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          let m := k₀ + r
          have hmLp := memLp_closedLoop_all π R hInit xhat0 buf0 m i
          have hint_x := memLp_quadratic_integrable hmLp.1 (Sx i)
          have hint_u := memLp_quadratic_integrable hmLp.2.2.2.2 (Su i)
          have hint_x2 : Integrable
              (fun ω ↦ clPlant π R xhat0 buf0 i m ω ⬝ᵥ clPlant π R xhat0 buf0 i m ω) P :=
            ((isMeanSquareStable_iff_exists_bound _ P _).mp hx i).1 m
          have hint_u2 : Integrable
              (fun ω ↦ clControl π R xhat0 buf0 i m ω ⬝ᵥ clControl π R xhat0 buf0 i m ω) P :=
            ((isMeanSquareStable_iff_exists_bound _ P _).mp hu i).1 m
          have hint_maj : Integrable (fun ω ↦
              normS (Sx i) * (clPlant π R xhat0 buf0 i m ω ⬝ᵥ clPlant π R xhat0 buf0 i m ω) +
              normS (Su i) * (clControl π R xhat0 buf0 i m ω ⬝ᵥ clControl π R xhat0 buf0 i m ω))
              P :=
            (hint_x2.const_mul _).add (hint_u2.const_mul _)
          have hle_pt : ∀ ω,
              ‖clPlant π R xhat0 buf0 i m ω ⬝ᵥ (Sx i *ᵥ clPlant π R xhat0 buf0 i m ω) +
                clControl π R xhat0 buf0 i m ω ⬝ᵥ (Su i *ᵥ clControl π R xhat0 buf0 i m ω)‖ ≤
              normS (Sx i) * (clPlant π R xhat0 buf0 i m ω ⬝ᵥ clPlant π R xhat0 buf0 i m ω) +
                normS (Su i) * (clControl π R xhat0 buf0 i m ω ⬝ᵥ clControl π R xhat0 buf0 i m ω) :=
            fun ω ↦ by
              rw [Real.norm_eq_abs]
              exact (abs_add_le _ _).trans
                (add_le_add (abs_dotProduct_mulVec_le _ _) (abs_dotProduct_mulVec_le _ _))
          have hnorm_le : |∫ ω in E,
              (clPlant π R xhat0 buf0 i m ω ⬝ᵥ (Sx i *ᵥ clPlant π R xhat0 buf0 i m ω) +
               clControl π R xhat0 buf0 i m ω ⬝ᵥ (Su i *ᵥ clControl π R xhat0 buf0 i m ω)) ∂P| ≤
              ∫ ω in E, (normS (Sx i) *
                (clPlant π R xhat0 buf0 i m ω ⬝ᵥ clPlant π R xhat0 buf0 i m ω) +
                normS (Su i) *
                (clControl π R xhat0 buf0 i m ω ⬝ᵥ clControl π R xhat0 buf0 i m ω)) ∂P := by
            rw [← Real.norm_eq_abs]
            refine (norm_integral_le_integral_norm _).trans ?_
            exact integral_mono ((hint_x.add hint_u).restrict.norm) hint_maj.restrict hle_pt
          have hset_le :
              ∫ ω in E, (normS (Sx i) *
                (clPlant π R xhat0 buf0 i m ω ⬝ᵥ clPlant π R xhat0 buf0 i m ω) +
                normS (Su i) *
                (clControl π R xhat0 buf0 i m ω ⬝ᵥ clControl π R xhat0 buf0 i m ω)) ∂P ≤
              ∫ ω, (normS (Sx i) *
                (clPlant π R xhat0 buf0 i m ω ⬝ᵥ clPlant π R xhat0 buf0 i m ω) +
                normS (Su i) *
                (clControl π R xhat0 buf0 i m ω ⬝ᵥ clControl π R xhat0 buf0 i m ω)) ∂P :=
            setIntegral_le_integral hint_maj (Eventually.of_forall fun ω ↦ add_nonneg
              (mul_nonneg (hnormS_nn _) (dotProduct_self_star_nonneg _))
              (mul_nonneg (hnormS_nn _) (dotProduct_self_star_nonneg _)))
          have hint_eq :
              ∫ ω, (normS (Sx i) *
                (clPlant π R xhat0 buf0 i m ω ⬝ᵥ clPlant π R xhat0 buf0 i m ω) +
                normS (Su i) *
                (clControl π R xhat0 buf0 i m ω ⬝ᵥ clControl π R xhat0 buf0 i m ω)) ∂P =
              normS (Sx i) * ∫ ω, clPlant π R xhat0 buf0 i m ω ⬝ᵥ
                clPlant π R xhat0 buf0 i m ω ∂P +
              normS (Su i) * ∫ ω, clControl π R xhat0 buf0 i m ω ⬝ᵥ
                clControl π R xhat0 buf0 i m ω ∂P := by
            rw [integral_add (hint_x2.const_mul _) (hint_u2.const_mul _),
              integral_const_mul, integral_const_mul]
          have hbound : normS (Sx i) * ∫ ω, clPlant π R xhat0 buf0 i m ω ⬝ᵥ
                clPlant π R xhat0 buf0 i m ω ∂P +
              normS (Su i) * ∫ ω, clControl π R xhat0 buf0 i m ω ⬝ᵥ
                clControl π R xhat0 buf0 i m ω ∂P ≤
              (normS (Sx i) * Cx i + normS (Su i) * Cu i) * ((k₀ : ℝ) + 1 + (r : ℝ)) := by
            have hcast : ((m : ℕ) : ℝ) + 1 = (k₀ : ℝ) + 1 + (r : ℝ) := by
              dsimp only [m]; push_cast; ring
            calc normS (Sx i) * ∫ ω, clPlant π R xhat0 buf0 i m ω ⬝ᵥ
                    clPlant π R xhat0 buf0 i m ω ∂P +
                  normS (Su i) * ∫ ω, clControl π R xhat0 buf0 i m ω ⬝ᵥ
                    clControl π R xhat0 buf0 i m ω ∂P
                ≤ normS (Sx i) * (Cx i * ((m : ℝ) + 1)) +
                    normS (Su i) * (Cu i * ((m : ℝ) + 1)) :=
                  add_le_add (mul_le_mul_of_nonneg_left (hCx_le i m) (hnormS_nn _))
                    (mul_le_mul_of_nonneg_left (hCu_le i m) (hnormS_nn _))
              _ = (normS (Sx i) * Cx i + normS (Su i) * Cu i) * ((k₀ : ℝ) + 1 + (r : ℝ)) := by
                  rw [hcast]; ring
          exact hnorm_le.trans (hset_le.trans (hint_eq ▸ hbound))
      _ = K * ((k₀ : ℝ) + 1 + (r : ℝ)) := by rw [← Finset.sum_mul]
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hϑ₀ r)]
  calc ϑ ^ r * |∑ i : Fin net.N, ∫ ω in E,
          (clPlant π R xhat0 buf0 i (k₀ + r) ω ⬝ᵥ
            (Sx i *ᵥ clPlant π R xhat0 buf0 i (k₀ + r) ω) +
           clControl π R xhat0 buf0 i (k₀ + r) ω ⬝ᵥ
            (Su i *ᵥ clControl π R xhat0 buf0 i (k₀ + r) ω)) ∂P|
      ≤ ϑ ^ r * (K * ((k₀ : ℝ) + 1 + (r : ℝ))) :=
        mul_le_mul_of_nonneg_left hstage (pow_nonneg hϑ₀ r)
    _ = (K * ((k₀ : ℝ) + 1)) * ϑ ^ r + K * ((r : ℝ) ^ 1 * ϑ ^ r) := by ring

/-- **Cesàro Summability of Closed-Loop ETDC (`quadratic cost`)**:
under `0 ≤ ϑ < 1` and mean-square stability of both `clPlant` and `clControl`, the full
unconditioned ETDC series `∑' k, ϑ ^ k * clStageCost π R Sx Su xhat0 buf0 k` is `Summable`. -/
theorem summable_wncsEtdc_of_cesaro {net : WncsNetwork} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (R : WncsRealization net Ω P) (hInit : HasBoundedInitEnergy R)
    (π : CausalPolicy net)
    (Sx : ∀ i : Fin net.N, Matrix (Fin (net.plants i).n) (Fin (net.plants i).n) ℝ)
    (Su : ∀ i : Fin net.N, Matrix (Fin (net.plants i).m) (Fin (net.plants i).m) ℝ)
    (xhat0 : (i : Fin net.N) → Fin (net.plants i).n → ℝ)
    (buf0 : (i : Fin net.N) → Fin (net.plants i).v → Fin (net.plants i).m → ℝ)
    (hx : IsMeanSquareStable (fun i ↦ (net.plants i).n) P
      (fun i k ω ↦ clPlant π R xhat0 buf0 i k ω))
    (hu : IsMeanSquareStable (fun i ↦ (net.plants i).m) P
      (fun i k ω ↦ clControl π R xhat0 buf0 i k ω))
    {ϑ : ℝ} (hϑ₀ : 0 ≤ ϑ) (hϑ₁ : ϑ < 1) :
    Summable fun k : ℕ ↦ ϑ ^ k * clStageCost π R Sx Su xhat0 buf0 k := by
  simpa [clStageCost_def, Measure.restrict_univ] using
    summable_clStageCost_cond_of_cesaro R hInit π Sx Su xhat0 buf0 hx hu Set.univ 0 hϑ₀ hϑ₁

/-- **Coordinate-Growth Summability of Countable Pre-Decision MDP Discounted Cost**:
if initial state `s₀` has entries in `[1, M₀]`, the stage cost `wncsMdpCost` grows at most as
`C * B ^ M` on states with entries in `[1, M]`, and `0 ≤ ϑ`, `0 ≤ B`, `ϑ * B < 1`, then every
stage cost at step `r` is bounded by `C * B ^ (M₀ + r)` and the discounted series is `Summable`
under every causal MDP strategy `σ`. -/
theorem summable_mdpStageCost_of_coord_bound {net : WncsNetwork}
    (Sx : ∀ i : Fin net.N, Matrix (Fin (net.plants i).n) (Fin (net.plants i).n) ℝ)
    (Su : ∀ i : Fin net.N, Matrix (Fin (net.plants i).m) (Fin (net.plants i).m) ℝ)
    {M₀ : ℕ} (hM₀ : 1 ≤ M₀) {s₀ : WncsMdpState net}
    (hs1 : ∀ i, (∀ j, 1 ≤ (s₀ i).tau j) ∧ (∀ j, 1 ≤ (s₀ i).eta j))
    (hsM : ∀ i, (∀ j, (s₀ i).tau j ≤ M₀) ∧ (∀ j, (s₀ i).eta j ≤ M₀))
    {C B ϑ : ℝ} (hB : 0 ≤ B) (hϑ₀ : 0 ≤ ϑ) (hϑB : ϑ * B < 1)
    (hcost : ∀ (M : ℕ), 1 ≤ M → ∀ (s : WncsMdpState net) (a : SchedAction net.N net.M),
      (∀ i, (∀ j, 1 ≤ (s i).tau j) ∧ (∀ j, 1 ≤ (s i).eta j)) →
      (∀ i, (∀ j, (s i).tau j ≤ M) ∧ (∀ j, (s i).eta j ≤ M)) →
      |wncsMdpCost net Sx Su s a| ≤ C * B ^ M)
    (σ : RandCausalMdpStrategy (WncsMdpState net) (SchedAction net.N net.M)) :
    (∀ r : ℕ, |countableMdpStageCost (PMF.pure s₀) (wncsMdpKernel net)
        (wncsMdpCost net Sx Su) σ r| ≤ C * B ^ (M₀ + r)) ∧
      Summable fun r : ℕ ↦ ϑ ^ r * countableMdpStageCost (PMF.pure s₀) (wncsMdpKernel net)
        (wncsMdpCost net Sx Su) σ r := by
  have hstage : ∀ r : ℕ, |countableMdpStageCost (PMF.pure s₀) (wncsMdpKernel net)
      (wncsMdpCost net Sx Su) σ r| ≤ C * B ^ (M₀ + r) := fun r ↦ by
    let ν := countableMdpTrajLaw (PMF.pure s₀) (wncsMdpKernel net) σ r
    let F : (Fin (r + 1) → WncsMdpState net) → ℝ := fun h ↦
      ∑ a : SchedAction net.N net.M, (σ r h a).toReal * wncsMdpCost net Sx Su (h (Fin.last r)) a
    have hMaj_ν : Summable fun h ↦ (ν h).toReal * (C * B ^ (M₀ + r)) :=
      (ENNReal.summable_toReal ν.tsum_coe_ne_top).mul_right (C * B ^ (M₀ + r))
    have hbound_h : ∀ h, ‖(ν h).toReal * F h‖ ≤ (ν h).toReal * (C * B ^ (M₀ + r)) := fun h ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
      by_cases hh : h ∈ ν.support
      · refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
        have hb := wncsMdpTrajLaw_support_bounds hM₀ hs1 hsM σ r hh (Fin.last r)
        have hcost_h : ∀ a, |wncsMdpCost net Sx Su (h (Fin.last r)) a| ≤ C * B ^ (M₀ + r) :=
          fun a ↦ hcost (M₀ + r) (by omega) (h (Fin.last r)) a hb.1 (by simpa using hb.2)
        have hsum_σ : ∑ a : SchedAction net.N net.M, (σ r h a).toReal = 1 := by
          have hfin := tsum_fintype (L := SummationFilter.unconditional _)
            fun a : SchedAction net.N net.M ↦ (σ r h a).toReal
          rw [← hfin, ← ENNReal.tsum_toReal_eq (σ r h).apply_ne_top,
            (σ r h).tsum_coe, ENNReal.toReal_one]
        calc |F h|
            ≤ ∑ a : SchedAction net.N net.M,
                |(σ r h a).toReal * wncsMdpCost net Sx Su (h (Fin.last r)) a| :=
              Finset.abs_sum_le_sum_abs _ _
          _ = ∑ a : SchedAction net.N net.M,
                (σ r h a).toReal * |wncsMdpCost net Sx Su (h (Fin.last r)) a| :=
              Finset.sum_congr rfl fun a _ ↦ by
                rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
          _ ≤ ∑ a : SchedAction net.N net.M, (σ r h a).toReal * (C * B ^ (M₀ + r)) :=
              Finset.sum_le_sum fun a _ ↦
                mul_le_mul_of_nonneg_left (hcost_h a) ENNReal.toReal_nonneg
          _ = C * B ^ (M₀ + r) := by rw [← Finset.sum_mul, hsum_σ, one_mul]
      · have h0 : ν h = 0 := not_not.mp (mt (PMF.mem_support_iff _ _).mpr hh)
        simp [h0]
    have hsum_norm : Summable fun h ↦ ‖(ν h).toReal * F h‖ :=
      Summable.of_norm_bounded hMaj_ν fun h ↦ by
        simpa [Real.norm_eq_abs] using hbound_h h
    have htsum_ν : ∑' h, (ν h).toReal = 1 := by
      rw [← ENNReal.tsum_toReal_eq ν.apply_ne_top, ν.tsum_coe, ENNReal.toReal_one]
    rw [countableMdpStageCost_apply]
    change |∑' h, (ν h).toReal * F h| ≤ C * B ^ (M₀ + r)
    calc |∑' h, (ν h).toReal * F h|
        ≤ ∑' h, ‖(ν h).toReal * F h‖ := norm_tsum_le_tsum_norm hsum_norm
      _ ≤ ∑' h, (ν h).toReal * (C * B ^ (M₀ + r)) :=
          Summable.tsum_le_tsum hbound_h hsum_norm hMaj_ν
      _ = C * B ^ (M₀ + r) := by rw [tsum_mul_right, htsum_ν, one_mul]
  refine ⟨hstage, ?_⟩
  have hgeom : Summable fun r : ℕ ↦ (C * B ^ M₀) * (ϑ * B) ^ r :=
    (summable_geometric_of_lt_one (mul_nonneg hϑ₀ hB) hϑB).mul_left (C * B ^ M₀)
  refine Summable.of_norm_bounded hgeom fun r ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hϑ₀ r)]
  calc ϑ ^ r * |countableMdpStageCost (PMF.pure s₀) (wncsMdpKernel net)
          (wncsMdpCost net Sx Su) σ r|
      ≤ ϑ ^ r * (C * B ^ (M₀ + r)) :=
        mul_le_mul_of_nonneg_left (hstage r) (pow_nonneg hϑ₀ r)
    _ = (C * B ^ M₀) * (ϑ * B) ^ r := by rw [pow_add, mul_pow]; ring

end ConditionalMdpEquivalence

end Papers.arxiv_2109_12562
