module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Milad Sefidgaran and Aslan Tchamkerten,
   "Zero-Error Sum Modulo Two with a Common Observation", arXiv:2102.00697 (v2),
   https://arxiv.org/abs/2102.00697. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2102_00697.GeneralBound

/-!
# Tightness of Theorem 2 for Constant $X$ and Identical Sources $X = Y = Z$ (`main.tex:340`)

Formalizes the remaining two tightness regimes of Theorem 2 (``,
`main.tex:340`) of Milad Sefidgaran and Aslan Tchamkerten,
*"Zero-Error Sum Modulo Two with a Common Observation"* (`arXiv:2102.00697v2`):

- **Tightness Case 2 (`main.tex:340`)**: `generalMainResult_tight_constX` (constant $X$,
  optimal sum-rate $H_2(Y)$).
- **Tightness Case 3 (`main.tex:340`)**: `generalMainResult_tight_identical` ($X = Y = Z$,
  optimal sum-rate $0$).

## Main declarations

- `Papers.arxiv_2102_00697.generalMainResult_tight_constX`
- `Papers.arxiv_2102_00697.generalMainResult_tight_identical`

## Source correspondence

- `main.tex:340` (constant $X$ and $X = Y = Z$): `generalMainResult_tight_constX`,
  `generalMainResult_tight_identical`

## Formalization notes

None (uses `generalInnerObj` with `2 * w` as documented in `GeneralBound.lean` and `README.md`
`## Formalization Notes`).
-/

public section

noncomputable section

namespace Papers.arxiv_2102_00697

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Set InformationTheory

section GeneralTightness

private lemma perspectiveBinEntropy_add_mul_log2 {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    perspectiveBinEntropy (x + y) x * Real.log 2 =
      Real.negMulLog x + Real.negMulLog y - Real.negMulLog (x + y) := by
  have hlog2 : Real.log (2 : ℝ) ≠ 0 := (Real.log_pos (by norm_num)).ne'
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · simp [perspectiveBinEntropy_zero_right]
  · rcases eq_or_lt_of_le hy with rfl | hy_pos
    · simp [perspectiveBinEntropy_self]
    · have hxy : 0 < x + y := add_pos hx_pos hy_pos
      have hdiv_pos : 0 < x / (x + y) := div_pos hx_pos hxy
      have hsub_eq : 1 - x / (x + y) = y / (x + y) := by
        field_simp [hxy.ne']; ring
      have hsub_pos : 0 < y / (x + y) := div_pos hy_pos hxy
      rw [perspectiveBinEntropy_def, realBinaryEntropyBits_eq_binEntropy, mul_assoc,
        div_mul_cancel₀ _ hlog2, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, hsub_eq]
      simp only [Real.negMulLog]
      rw [Real.log_div hx_pos.ne' hxy.ne', Real.log_div hy_pos.ne' hxy.ne']
      field_simp [hxy.ne']
      ring

private lemma negMulLog_sq_div_add_two_mul_div {a₀ a₁ : ℝ} (ha₀ : 0 ≤ a₀) (ha₁ : 0 ≤ a₁) :
    Real.negMulLog (a₀ * a₀ / (a₀ + a₁)) +
      2 * Real.negMulLog (a₀ * a₁ / (a₀ + a₁)) +
      Real.negMulLog (a₁ * a₁ / (a₀ + a₁)) =
      2 * Real.negMulLog a₀ + 2 * Real.negMulLog a₁ - Real.negMulLog (a₀ + a₁) := by
  rcases eq_or_lt_of_le ha₀ with rfl | ha₀_pos
  · simp; ring
  · rcases eq_or_lt_of_le ha₁ with rfl | ha₁_pos
    · simp; ring
    · have hs : 0 < a₀ + a₁ := add_pos ha₀_pos ha₁_pos
      simp only [Real.negMulLog]
      rw [Real.log_div (mul_ne_zero ha₀_pos.ne' ha₀_pos.ne') hs.ne',
        Real.log_div (mul_ne_zero ha₀_pos.ne' ha₁_pos.ne') hs.ne',
        Real.log_div (mul_ne_zero ha₁_pos.ne' ha₁_pos.ne') hs.ne',
        Real.log_mul ha₀_pos.ne' ha₀_pos.ne',
        Real.log_mul ha₀_pos.ne' ha₁_pos.ne',
        Real.log_mul ha₁_pos.ne' ha₁_pos.ne']
      field_simp [hs.ne']
      ring

private lemma perspectiveBinEntropy_constX_sum {a₀ a₁ b₀ b₁ : ℝ}
    (ha₀ : 0 ≤ a₀) (ha₁ : 0 ≤ a₁) (hb₀ : 0 ≤ b₀) (hb₁ : 0 ≤ b₁) :
    let d' := a₀ * a₁ / (a₀ + a₁) + b₀ * b₁ / (b₀ + b₁)
    let v₁ := a₀ * a₀ / (a₀ + a₁)
    let v₂ := a₀ * a₁ / (a₀ + a₁)
    let v₄ := a₁ * a₁ / (a₀ + a₁)
    perspectiveBinEntropy (a₀ + b₀) d' + perspectiveBinEntropy (a₁ + b₁) d' +
      (perspectiveBinEntropy (a₀ + b₀ - d') v₁ +
        perspectiveBinEntropy (a₁ + b₁ - d') v₄ +
        2 * perspectiveBinEntropy d' v₂) =
      (2 * (Real.negMulLog a₀ + Real.negMulLog a₁ + Real.negMulLog b₀ + Real.negMulLog b₁) -
        (Real.negMulLog (a₀ + b₀) + Real.negMulLog (a₁ + b₁)) -
        (Real.negMulLog (a₀ + a₁) + Real.negMulLog (b₀ + b₁))) / Real.log 2 := by
  intro d' v₁ v₂ v₄
  have hlog2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  let w₁ := b₀ * b₀ / (b₀ + b₁)
  let w₂ := b₀ * b₁ / (b₀ + b₁)
  let w₄ := b₁ * b₁ / (b₀ + b₁)
  have hv₁_nn : 0 ≤ v₁ := div_nonneg (mul_nonneg ha₀ ha₀) (add_nonneg ha₀ ha₁)
  have hv₂_nn : 0 ≤ v₂ := div_nonneg (mul_nonneg ha₀ ha₁) (add_nonneg ha₀ ha₁)
  have hv₄_nn : 0 ≤ v₄ := div_nonneg (mul_nonneg ha₁ ha₁) (add_nonneg ha₀ ha₁)
  have hw₁_nn : 0 ≤ w₁ := div_nonneg (mul_nonneg hb₀ hb₀) (add_nonneg hb₀ hb₁)
  have hw₂_nn : 0 ≤ w₂ := div_nonneg (mul_nonneg hb₀ hb₁) (add_nonneg hb₀ hb₁)
  have hw₄_nn : 0 ≤ w₄ := div_nonneg (mul_nonneg hb₁ hb₁) (add_nonneg hb₀ hb₁)
  have ha0_eq : v₁ + v₂ = a₀ := by
    rcases eq_or_lt_of_le (add_nonneg ha₀ ha₁) with hs0 | hs_pos
    · have ha00 : a₀ = 0 := by linarith
      simp [v₁, v₂, ha00]
    · dsimp only [v₁, v₂]; field_simp [hs_pos.ne']
  have ha1_eq : v₂ + v₄ = a₁ := by
    rcases eq_or_lt_of_le (add_nonneg ha₀ ha₁) with hs0 | hs_pos
    · have ha10 : a₁ = 0 := by linarith
      simp [v₂, v₄, ha10]
    · dsimp only [v₂, v₄]; field_simp [hs_pos.ne']
  have hb0_eq : w₁ + w₂ = b₀ := by
    rcases eq_or_lt_of_le (add_nonneg hb₀ hb₁) with hs0 | hs_pos
    · have hb00 : b₀ = 0 := by linarith
      simp [w₁, w₂, hb00]
    · dsimp only [w₁, w₂]; field_simp [hs_pos.ne']
  have hb1_eq : w₂ + w₄ = b₁ := by
    rcases eq_or_lt_of_le (add_nonneg hb₀ hb₁) with hs0 | hs_pos
    · have hb10 : b₁ = 0 := by linarith
      simp [w₂, w₄, hb10]
    · dsimp only [w₂, w₄]; field_simp [hs_pos.ne']
  have hd'_eq : d' = v₂ + w₂ := rfl
  have hp_sub_d' : a₀ + b₀ - d' = v₁ + w₁ := by linarith [ha0_eq, hb0_eq]
  have hpb_sub_d' : a₁ + b₁ - d' = v₄ + w₄ := by linarith [ha1_eq, hb1_eq]
  have hp_eq : a₀ + b₀ = d' + (a₀ + b₀ - d') := by ring
  have hpb_eq : a₁ + b₁ = d' + (a₁ + b₁ - d') := by ring
  have hd'_nn : 0 ≤ d' := add_nonneg hv₂_nn hw₂_nn
  have h1 := perspectiveBinEntropy_add_mul_log2 hd'_nn
    (show 0 ≤ a₀ + b₀ - d' by linarith [hp_sub_d', hv₁_nn, hw₁_nn])
  rw [← hp_eq] at h1
  have h2 := perspectiveBinEntropy_add_mul_log2 hd'_nn
    (show 0 ≤ a₁ + b₁ - d' by linarith [hpb_sub_d', hv₄_nn, hw₄_nn])
  rw [← hpb_eq] at h2
  have h3 := perspectiveBinEntropy_add_mul_log2 hv₁_nn hw₁_nn
  rw [← hp_sub_d'] at h3
  have h4 := perspectiveBinEntropy_add_mul_log2 hv₄_nn hw₄_nn
  rw [← hpb_sub_d'] at h4
  have h5 := perspectiveBinEntropy_add_mul_log2 hv₂_nn hw₂_nn
  rw [← hd'_eq] at h5
  have hA := negMulLog_sq_div_add_two_mul_div ha₀ ha₁
  have hB := negMulLog_sq_div_add_two_mul_div hb₀ hb₁
  have hmul_log : (perspectiveBinEntropy (a₀ + b₀) d' + perspectiveBinEntropy (a₁ + b₁) d' +
      (perspectiveBinEntropy (a₀ + b₀ - d') v₁ +
        perspectiveBinEntropy (a₁ + b₁ - d') v₄ +
        2 * perspectiveBinEntropy d' v₂)) * Real.log 2 =
      2 * (Real.negMulLog a₀ + Real.negMulLog a₁ + Real.negMulLog b₀ + Real.negMulLog b₁) -
        (Real.negMulLog (a₀ + b₀) + Real.negMulLog (a₁ + b₁)) -
        (Real.negMulLog (a₀ + a₁) + Real.negMulLog (b₀ + b₁)) := by
    calc
      _ = perspectiveBinEntropy (a₀ + b₀) d' * Real.log 2 +
            perspectiveBinEntropy (a₁ + b₁) d' * Real.log 2 +
            perspectiveBinEntropy (a₀ + b₀ - d') v₁ * Real.log 2 +
            perspectiveBinEntropy (a₁ + b₁ - d') v₄ * Real.log 2 +
            2 * (perspectiveBinEntropy d' v₂ * Real.log 2) := by ring
      _ = (Real.negMulLog v₁ + 2 * Real.negMulLog v₂ + Real.negMulLog v₄) +
            (Real.negMulLog w₁ + 2 * Real.negMulLog w₂ + Real.negMulLog w₄) -
            (Real.negMulLog (a₀ + b₀) + Real.negMulLog (a₁ + b₁)) := by
          rw [h1, h2, h3, h4, h5]; ring
      _ = _ := by rw [hA, hB]; ring
  exact (eq_div_iff hlog2_pos.ne').2 hmul_log

private lemma isUniquelyDecodableCode_const_false {α : Type*} [Subsingleton α] [Nonempty α] :
    IsUniquelyDecodableCode (fun _ : α ↦ [false]) := by
  refine ⟨fun a b _ ↦ Subsingleton.elim a b, ?_⟩
  have hrng : Set.range (fun _ : α ↦ [false]) = {[false]} := by
    ext w; simp
  rw [hrng]
  exact IsPrefixFree.isUniquelyDecodable (fun _ hx _ hy _ ↦ by simp_all) (by simp)

private lemma pmfEntropyBase2_map_of_injective {α β : Type*} [Fintype α] [Fintype β]
    (q : PMF α) {f : α → β} (hf : Function.Injective f) :
    pmfEntropyBase 2 (q.map f) = pmfEntropyBase 2 q := by
  have h1 : pmfEntropyBase 2 (q.map f) = entropyRVBits q (f ∘ id) := by
    rw [entropyRVBits_eq_pmfEntropyBase_two]; rfl
  have h2 : entropyRVBits q (f ∘ id) = entropyRVBits q id :=
    entropyRVBits_comp_of_injective q id hf
  have h3 : entropyRVBits q id = pmfEntropyBase 2 q := by
    rw [entropyRVBits_eq_pmfEntropyBase_two, PMF.map_id]
  exact h1.trans (h2.trans h3)

private theorem constX_pmf_apply (x₀ : Bool) (pZY : PMF (Bool × Bool)) (x z y : Bool) :
    (pZY.map fun zy ↦ (x₀, zy.1, zy.2)) (x, z, y) = if x = x₀ then pZY (z, y) else 0 := by
  rw [PMF.map_apply, tsum_eq_single (z, y)]
  · by_cases hx : x = x₀ <;> simp [hx]
  · rintro ⟨z', y'⟩ hne
    have hne' : (x, z, y) ≠ (x₀, z', y') := fun h ↦ hne (by
      simp only [Prod.mk.injEq] at h; exact Prod.ext h.2.1.symm h.2.2.symm)
    simp [hne']

private theorem constX_isMarkovChainSource (x₀ : Bool) (μ : PMF (Bool × Bool × Bool))
    (hX_const : ∀ ω ∈ μ.support, sourceX ω = x₀) :
    IsMarkovChainSource μ := by
  rw [isMarkovChainSource_iff, condMutualInfoRVBits_eq_zero_iff]
  intro x y z
  by_cases hx : x = x₀
  · subst hx
    have h2 : μ.map (fun ω ↦ (sourceX ω, sourceZ ω)) (x, z) = μ.map sourceZ z := by
      rw [PMF.map_apply, PMF.map_apply]
      refine tsum_congr fun ω ↦ ?_
      by_cases h0 : μ ω = 0
      · simp [h0]
      · have hxω : ω.1 = x := hX_const ω ((μ.mem_support_iff ω).2 h0)
        simp [hxω]; congr
    have h3 : μ.map (fun ω ↦ (sourceX ω, sourceY ω, sourceZ ω)) (x, y, z) =
        μ.map (fun ω ↦ (sourceY ω, sourceZ ω)) (y, z) := by
      rw [PMF.map_apply, PMF.map_apply]
      refine tsum_congr fun ω ↦ ?_
      by_cases h0 : μ ω = 0
      · simp [h0]
      · have hxω : ω.1 = x := hX_const ω ((μ.mem_support_iff ω).2 h0)
        by_cases hyz : (y, z) = (sourceY ω, sourceZ ω)
        · have hy : y = sourceY ω := congrArg Prod.fst hyz
          simp [hxω, hy]
        · have hne : (x, y, z) ≠ (sourceX ω, sourceY ω, sourceZ ω) := fun h ↦ hyz
            (Prod.ext (congrArg (fun t ↦ t.2.1) h) (congrArg (fun t ↦ t.2.2) h))
          simp only [hyz, hne, ↓reduceIte]
    rw [h3, h2]
    ring
  · have h0 : μ.map (fun ω ↦ (sourceX ω, sourceY ω, sourceZ ω)) (x, y, z) = 0 := by
      rw [PMF.map_apply, tsum_eq_zero_iff.2]
      intro ω
      by_cases hμ0 : μ ω = 0
      · simp [hμ0]
      · have hxω : sourceX ω = x₀ := hX_const ω ((μ.mem_support_iff ω).2 hμ0)
        have hne : (x, y, z) ≠ (sourceX ω, sourceY ω, sourceZ ω) := fun h ↦ hx
          ((congrArg Prod.fst h).trans hxω)
        simp only [hne, ↓reduceIte]
    have h2 : μ.map (fun ω ↦ (sourceX ω, sourceZ ω)) (x, z) = 0 := by
      rw [PMF.map_apply, tsum_eq_zero_iff.2]
      intro ω
      by_cases hμ0 : μ ω = 0
      · simp [hμ0]
      · have hxω : sourceX ω = x₀ := hX_const ω ((μ.mem_support_iff ω).2 hμ0)
        have hne : (x, z) ≠ (sourceX ω, sourceZ ω) := fun h ↦ hx
          ((congrArg Prod.fst h).trans hxω)
        simp only [hne, ↓reduceIte]
    rw [h0, h2]
    simp

private theorem constX_isAchievableXorSumRate (x₀ : Bool) (μ : PMF (Bool × Bool × Bool))
    (hX_const : ∀ ω ∈ μ.support, sourceX ω = x₀) :
    IsAchievableXorSumRate μ (entropyRVBits μ sourceY) := by
  classical
  rw [isAchievableXorSumRate_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / ε)
  refine ⟨max N 1, fun n hn ↦ ?_⟩
  have hN_lt : 2 / ε < n := lt_of_lt_of_le hN (by exact_mod_cast le_trans (le_max_left N 1) hn)
  have h2_lt : (2 : ℝ) < (n : ℝ) * ε := (div_lt_iff₀ hε).1 hN_lt
  let pYn := PMF.pi fun _ : Fin n ↦ μ.map sourceY
  obtain ⟨cY, hpfY, _, _, hhiY⟩ :=
    exists_isPrefixFreeCode_restrictSupport_shannon_bounds (A := Bool) (by simp) pYn
  let eY : pYn.support ≃ Fin (Fintype.card pYn.support) := Fintype.equivFin _
  have hL₂_pos : 0 < Fintype.card pYn.support :=
    Fintype.card_pos_iff.2 (Nonempty.coe_sort pYn.support_nonempty)
  obtain ⟨y₀, hy₀⟩ := pYn.support_nonempty
  let codeY : Fin (Fintype.card pYn.support) → List Bool := cY ∘ eY.symm
  have hpf_codeY : IsPrefixFreeCode codeY := hpfY.comp_equiv eY.symm
  let c₀Y : Fin (Fintype.card pYn.support) → List Bool :=
    if h : Nontrivial (Fin (Fintype.card pYn.support)) then codeY else fun _ ↦ [false]
  have hudY : IsUniquelyDecodableCode c₀Y := by
    by_cases hnt : Nontrivial (Fin (Fintype.card pYn.support))
    · simp only [c₀Y, hnt, ↓reduceDIte]; exact hpf_codeY.isUniquelyDecodableCode
    · simp only [c₀Y, hnt, ↓reduceDIte]
      have : Subsingleton (Fin (Fintype.card pYn.support)) :=
        not_nontrivial_iff_subsingleton.1 hnt
      have : Nonempty (Fin (Fintype.card pYn.support)) := ⟨⟨0, hL₂_pos⟩⟩
      exact isUniquelyDecodableCode_const_false
  have hudX : IsUniquelyDecodableCode (fun _ : Fin 1 ↦ [false]) :=
    isUniquelyDecodableCode_const_false
  let m₂ : (Fin n → Bool) → (Fin n → Bool) → Fin (Fintype.card pYn.support) :=
    fun y _ ↦ if hy : y ∈ pYn.support then eY ⟨y, hy⟩ else eY ⟨y₀, hy₀⟩
  let S : XorCodingScheme Bool n :=
    { L₁ := 1
      hL₁ := one_pos
      L₂ := Fintype.card pYn.support
      hL₂ := hL₂_pos
      msg₁ := fun _ _ ↦ 0
      msg₂ := m₂
      code₁ := fun _ ↦ [false]
      hcode₁ := hudX
      code₂ := c₀Y
      hcode₂ := hudY
      dec := fun _ b ↦ vecXor (fun _ ↦ x₀) (eY.symm b).1 }
  refine ⟨S, ?_, ?_⟩
  · rw [isZeroErrorXorScheme_iff]
    intro ω hω
    have hy_mem : blockY ω ∈ pYn.support := by
      rw [support_blockSourcePMF] at hω
      dsimp only [pYn]
      rw [PMF.support_pi]
      intro i _
      rw [PMF.mem_support_map_iff]
      exact ⟨ω i, hω i (Set.mem_univ i), rfl⟩
    have hx_eq : blockX ω = fun _ ↦ x₀ := by
      ext i
      rw [support_blockSourcePMF] at hω
      exact hX_const (ω i) (hω i (Set.mem_univ i))
    simp only [S, XorCodingScheme.rv₂_apply, m₂, hy_mem, ↓reduceDIte, Equiv.symm_apply_apply]
    rw [blockXor_def, hx_eq]
  · have hlen1 : expectedCodeLength ((blockSourcePMF μ n).map S.rv₁)
        (fun m ↦ (S.code₁ m).length) = 1 := by
      have hconst : (fun m : Fin 1 ↦ (S.code₁ m).length) = fun _ ↦ 1 := rfl
      rw [hconst, expectedCodeLength_const]; simp
    have hmapY : (blockSourcePMF μ n).map S.rv₂ = pYn.restrictSupport.map eY := by
      ext b
      have hby : (blockSourcePMF μ n).map blockY = pYn := by
        change (blockSourcePMF μ n).map (fun ω (i : Fin n) ↦ sourceY (ω i)) = _
        rw [blockSourcePMF_map_pi]
      have hcomp : (blockSourcePMF μ n).map S.rv₂ =
          pYn.map (fun y ↦ if hy : y ∈ pYn.support then eY ⟨y, hy⟩ else eY ⟨y₀, hy₀⟩) := by
        have h1 : (blockSourcePMF μ n).map S.rv₂ =
            ((blockSourcePMF μ n).map blockY).map
              (fun y ↦ if hy : y ∈ pYn.support then eY ⟨y, hy⟩ else eY ⟨y₀, hy₀⟩) := by
          rw [PMF.map_comp]; rfl
        rw [h1, hby]
      rw [hcomp, PMF.map_apply, PMF.map_apply, tsum_fintype, tsum_fintype]
      let s : Finset (Fin n → Bool) := pYn.support.toFinset
      have hs_zero : ∀ y ∈ (Finset.univ : Finset (Fin n → Bool)), y ∉ s →
          (if b = (if hy : y ∈ pYn.support then eY ⟨y, hy⟩ else eY ⟨y₀, hy₀⟩) then
            pYn y else 0) = 0 := fun y _ hns ↦ by
        have hy0 : pYn y = 0 := by simpa [s] using hns
        simp [hy0]
      convert (Finset.sum_subset (Finset.subset_univ s) hs_zero).symm.trans ?_
      rw [← Finset.sum_coe_sort s]
      let es : pYn.support ≃ ↥s :=
        { toFun := fun y ↦ ⟨y.1, Set.mem_toFinset.2 y.2⟩
          invFun := fun y ↦ ⟨y.1, Set.mem_toFinset.1 y.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      rw [← es.sum_comp]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      simp [es, y.2]
    have hexpY : expectedCodeLength ((blockSourcePMF μ n).map S.rv₂)
        (fun m ↦ (S.code₂ m).length) ≤ (n : ℝ) * entropyRVBits μ sourceY + 1 := by
      rw [hmapY]
      change expectedCodeLength (pYn.restrictSupport.map eY) (fun m ↦ (c₀Y m).length) ≤ _
      by_cases hnt : Nontrivial (Fin (Fintype.card pYn.support))
      · have hc : c₀Y = codeY := by simp only [c₀Y, hnt, ↓reduceDIte]
        rw [hc]
        have heq_len : expectedCodeLength (pYn.restrictSupport.map eY)
            (fun m ↦ (codeY m).length) =
            expectedCodeLength pYn.restrictSupport (fun y ↦ (cY y).length) := by
          rw [expectedCodeLength_def, expectedCodeLength_def, ← eY.sum_comp]
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          have hp : (pYn.restrictSupport.map eY) (eY y) = pYn.restrictSupport y := by
            rw [PMF.map_apply, tsum_eq_single y]
            · simp
            · intro y' hy'; simp [eY.injective.ne hy'.symm]
          simp only [hp, codeY, Function.comp_apply, Equiv.symm_apply_apply]
        rw [heq_len]
        have hpi : pmfEntropyBase 2 pYn = (n : ℝ) * entropyRVBits μ sourceY := by
          rw [entropyRVBits_eq_pmfEntropyBase_two, pmfEntropyBase_pi_const 2 n (μ.map sourceY)]
        have hhi' := hhiY
        simp only [Fintype.card_bool] at hhi'
        linarith
      · have hc : c₀Y = fun _ ↦ [false] := by simp only [c₀Y, hnt, ↓reduceDIte]
        rw [hc]
        have hconst : (fun m : Fin (Fintype.card pYn.support) ↦ ([false] : List Bool).length) =
            fun _ ↦ 1 := rfl
        rw [hconst, expectedCodeLength_const, Nat.cast_one]
        have hnn : 0 ≤ (n : ℝ) * entropyRVBits μ sourceY :=
          mul_nonneg (Nat.cast_nonneg n) (entropyRVBits_nonneg μ sourceY)
        linarith
    rw [expectedSchemeLength_def, hlen1]
    linarith

private theorem constX_marginals (x₀ : Bool) (pZY : PMF (Bool × Bool))
    (μ : PMF (Bool × Bool × Bool))
    (hμ_val : ∀ x z y : Bool, μ (x, z, y) = if x = x₀ then pZY (z, y) else 0) :
    let a₀ : ℝ := (pZY (false, false)).toReal
    let a₁ : ℝ := (pZY (true, false)).toReal
    let b₀ : ℝ := (pZY (false, true)).toReal
    let b₁ : ℝ := (pZY (true, true)).toReal
    a₀ + a₁ + b₀ + b₁ = 1 ∧
      (μ.map sourceZ false).toReal = a₀ + b₀ ∧
      (μ.map sourceY false).toReal = a₀ + a₁ ∧
      (μ.map (fun ω ↦ (sourceY ω, sourceZ ω)) (false, false)).toReal = a₀ ∧
      (μ.map (fun ω ↦ (sourceY ω, sourceZ ω)) (false, true)).toReal = a₁ ∧
      (μ.map (fun ω ↦ (sourceX ω, sourceZ ω)) (false, false)).toReal =
        (if x₀ = false then a₀ + b₀ else 0) ∧
      (μ.map (fun ω ↦ (sourceX ω, sourceZ ω)) (false, true)).toReal =
        (if x₀ = false then a₁ + b₁ else 0) ∧
      pmfEntropyBase 2 μ =
        (Real.negMulLog a₀ + Real.negMulLog a₁ + Real.negMulLog b₀ + Real.negMulLog b₁) /
          Real.log 2 ∧
      condEntropyRVBits μ sourceY sourceZ + entropyRVBits μ sourceZ =
        pmfEntropyBase 2 μ := by
  dsimp only
  set a₀ : ℝ := (pZY (false, false)).toReal
  set a₁ : ℝ := (pZY (true, false)).toReal
  set b₀ : ℝ := (pZY (false, true)).toReal
  set b₁ : ℝ := (pZY (true, true)).toReal
  have hsum_all : a₀ + a₁ + b₀ + b₁ = 1 := by
    have h1 : pZY (false, false) + pZY (true, false) +
        pZY (false, true) + pZY (true, true) = 1 := by
      have ht := (tsum_fintype pZY).symm.trans pZY.tsum_coe
      rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool] at ht
      simpa [add_assoc, add_left_comm, add_comm] using ht
    have h2 := congrArg ENNReal.toReal h1
    rw [ENNReal.toReal_add (ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2
        ⟨pZY.apply_ne_top _, pZY.apply_ne_top _⟩, pZY.apply_ne_top _⟩) (pZY.apply_ne_top _),
      ENNReal.toReal_add (ENNReal.add_ne_top.2 ⟨pZY.apply_ne_top _, pZY.apply_ne_top _⟩)
        (pZY.apply_ne_top _),
      ENNReal.toReal_add (pZY.apply_ne_top _) (pZY.apply_ne_top _), ENNReal.toReal_one] at h2
    exact h2
  have hZ0 : (μ.map sourceZ false).toReal = a₀ + b₀ := by
    have hm : μ.map sourceZ false = pZY (false, false) + pZY (false, true) := by
      rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type, Fintype.sum_bool]
      simp_rw [Fintype.sum_prod_type, Fintype.sum_bool, hμ_val]
      cases x₀ <;> simp [add_comm]
    rw [hm, ENNReal.toReal_add (pZY.apply_ne_top _) (pZY.apply_ne_top _)]
  have hY0 : (μ.map sourceY false).toReal = a₀ + a₁ := by
    have hm : μ.map sourceY false = pZY (false, false) + pZY (true, false) := by
      rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type, Fintype.sum_bool]
      simp_rw [Fintype.sum_prod_type, Fintype.sum_bool, hμ_val]
      cases x₀ <;> simp [add_comm]
    rw [hm, ENNReal.toReal_add (pZY.apply_ne_top _) (pZY.apply_ne_top _)]
  have hYZ0 : (μ.map (fun ω ↦ (sourceY ω, sourceZ ω)) (false, false)).toReal = a₀ := by
    have hm : μ.map (fun ω ↦ (sourceY ω, sourceZ ω)) (false, false) = pZY (false, false) := by
      rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type, Fintype.sum_bool]
      simp_rw [Fintype.sum_prod_type, Fintype.sum_bool, hμ_val]
      cases x₀ <;> simp
    rw [hm]
  have hYZ1 : (μ.map (fun ω ↦ (sourceY ω, sourceZ ω)) (false, true)).toReal = a₁ := by
    have hm : μ.map (fun ω ↦ (sourceY ω, sourceZ ω)) (false, true) = pZY (true, false) := by
      rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type, Fintype.sum_bool]
      simp_rw [Fintype.sum_prod_type, Fintype.sum_bool, hμ_val]
      cases x₀ <;> simp
    rw [hm]
  have hXZ0 : (μ.map (fun ω ↦ (sourceX ω, sourceZ ω)) (false, false)).toReal =
      if x₀ = false then a₀ + b₀ else 0 := by
    have hm : μ.map (fun ω ↦ (sourceX ω, sourceZ ω)) (false, false) =
        if x₀ = false then pZY (false, false) + pZY (false, true) else 0 := by
      rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type, Fintype.sum_bool]
      simp_rw [Fintype.sum_prod_type, Fintype.sum_bool, hμ_val]
      cases x₀ <;> simp [add_comm]
    rw [hm]
    cases x₀ <;>
      simp [ENNReal.toReal_add (pZY.apply_ne_top _) (pZY.apply_ne_top _), a₀, b₀]
  have hXZ1 : (μ.map (fun ω ↦ (sourceX ω, sourceZ ω)) (false, true)).toReal =
      if x₀ = false then a₁ + b₁ else 0 := by
    have hm : μ.map (fun ω ↦ (sourceX ω, sourceZ ω)) (false, true) =
        if x₀ = false then pZY (true, false) + pZY (true, true) else 0 := by
      rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type, Fintype.sum_bool]
      simp_rw [Fintype.sum_prod_type, Fintype.sum_bool, hμ_val]
      cases x₀ <;> simp [add_comm]
    rw [hm]
    cases x₀ <;>
      simp [ENNReal.toReal_add (pZY.apply_ne_top _) (pZY.apply_ne_top _), a₁, b₁]
  have hH_mu : pmfEntropyBase 2 μ =
      (Real.negMulLog a₀ + Real.negMulLog a₁ + Real.negMulLog b₀ + Real.negMulLog b₁) /
        Real.log 2 := by
    rw [pmfEntropyBase_def]
    simp_rw [Fintype.sum_prod_type, Fintype.sum_bool, hμ_val]
    cases x₀ <;> simp [a₀, a₁, b₀, b₁, add_assoc, add_left_comm, add_comm]
  have hHY_cond : condEntropyRVBits μ sourceY sourceZ + entropyRVBits μ sourceZ =
      pmfEntropyBase 2 μ := by
    have hμ_eq : μ = pZY.map fun zy ↦ (x₀, zy.1, zy.2) := by
      ext ⟨x, z, y⟩
      rw [hμ_val, constX_pmf_apply]
    have hbi : pmfEntropyBase 2 μ = entropyRVBits μ (fun ω ↦ (sourceY ω, sourceZ ω)) := by
      have h1 : pmfEntropyBase 2 μ = pmfEntropyBase 2 pZY := by
        rw [hμ_eq]
        exact pmfEntropyBase2_map_of_injective pZY
          (fun _ _ h ↦ Prod.ext (congrArg (fun t ↦ t.2.1) h) (congrArg (fun t ↦ t.2.2) h))
      have h2 : pmfEntropyBase 2 (pZY.map Prod.swap) = pmfEntropyBase 2 pZY :=
        pmfEntropyBase2_map_of_injective pZY
          (fun _ _ h ↦ Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
      have h3 : entropyRVBits μ (fun ω ↦ (sourceY ω, sourceZ ω)) =
          pmfEntropyBase 2 (pZY.map Prod.swap) := by
        rw [hμ_eq, entropyRVBits_eq_pmfEntropyBase_two, PMF.map_comp]
        rfl
      rw [h1, ← h2, ← h3]
    rw [hbi, condEntropyRVBits_eq_sub]
    ring
  exact ⟨hsum_all, hZ0, hY0, hYZ0, hYZ1, hXZ0, hXZ1, hH_mu, hHY_cond⟩

private theorem constX_generalLStar_le (x₀ : Bool) (μ : PMF (Bool × Bool × Bool))
    {a₀ a₁ b₀ b₁ : ℝ}
    (ha₀_nn : 0 ≤ a₀) (ha₁_nn : 0 ≤ a₁) (hb₀_nn : 0 ≤ b₀) (hb₁_nn : 0 ≤ b₁)
    (hsum_all : a₀ + a₁ + b₀ + b₁ = 1)
    (hZ0 : (μ.map sourceZ false).toReal = a₀ + b₀)
    (hY0 : (μ.map sourceY false).toReal = a₀ + a₁)
    (hYZ0 : (μ.map (fun ω ↦ (sourceY ω, sourceZ ω)) (false, false)).toReal = a₀)
    (hYZ1 : (μ.map (fun ω ↦ (sourceY ω, sourceZ ω)) (false, true)).toReal = a₁)
    (hXZ0 : (μ.map (fun ω ↦ (sourceX ω, sourceZ ω)) (false, false)).toReal =
      if x₀ = false then a₀ + b₀ else 0)
    (hXZ1 : (μ.map (fun ω ↦ (sourceX ω, sourceZ ω)) (false, true)).toReal =
      if x₀ = false then a₁ + b₁ else 0)
    (hH_mu : pmfEntropyBase 2 μ =
      (Real.negMulLog a₀ + Real.negMulLog a₁ + Real.negMulLog b₀ + Real.negMulLog b₁) /
        Real.log 2)
    (hHY_cond : condEntropyRVBits μ sourceY sourceZ + entropyRVBits μ sourceZ =
      pmfEntropyBase 2 μ) :
    generalLStar μ ≤ entropyRVBits μ sourceY - condEntropyRVBits μ sourceY sourceZ := by
  let d' : ℝ := a₀ * a₁ / (a₀ + a₁) + b₀ * b₁ / (b₀ + b₁)
  let d : ℝ := 2 * d'
  let v₁ : ℝ := a₀ * a₀ / (a₀ + a₁)
  let v₂ : ℝ := a₀ * a₁ / (a₀ + a₁)
  let v₄ : ℝ := a₁ * a₁ / (a₀ + a₁)
  let w₁ : ℝ := b₀ * b₀ / (b₀ + b₁)
  let w₂ : ℝ := b₀ * b₁ / (b₀ + b₁)
  let w₄ : ℝ := b₁ * b₁ / (b₀ + b₁)
  have hv₁_nn : 0 ≤ v₁ := div_nonneg (mul_nonneg ha₀_nn ha₀_nn) (add_nonneg ha₀_nn ha₁_nn)
  have hv₂_nn : 0 ≤ v₂ := div_nonneg (mul_nonneg ha₀_nn ha₁_nn) (add_nonneg ha₀_nn ha₁_nn)
  have hv₄_nn : 0 ≤ v₄ := div_nonneg (mul_nonneg ha₁_nn ha₁_nn) (add_nonneg ha₀_nn ha₁_nn)
  have hw₁_nn : 0 ≤ w₁ := div_nonneg (mul_nonneg hb₀_nn hb₀_nn) (add_nonneg hb₀_nn hb₁_nn)
  have hw₂_nn : 0 ≤ w₂ := div_nonneg (mul_nonneg hb₀_nn hb₁_nn) (add_nonneg hb₀_nn hb₁_nn)
  have hw₄_nn : 0 ≤ w₄ := div_nonneg (mul_nonneg hb₁_nn hb₁_nn) (add_nonneg hb₀_nn hb₁_nn)
  have ha0_eq : v₁ + v₂ = a₀ := by
    rcases eq_or_lt_of_le (add_nonneg ha₀_nn ha₁_nn) with hs0 | hs_pos
    · have h0 : a₀ = 0 := by linarith
      simp [v₁, v₂, h0]
    · dsimp only [v₁, v₂]; field_simp [hs_pos.ne']
  have ha1_eq : v₂ + v₄ = a₁ := by
    rcases eq_or_lt_of_le (add_nonneg ha₀_nn ha₁_nn) with hs0 | hs_pos
    · have h0 : a₁ = 0 := by linarith
      simp [v₂, v₄, h0]
    · dsimp only [v₂, v₄]; field_simp [hs_pos.ne']
  have hb0_eq : w₁ + w₂ = b₀ := by
    rcases eq_or_lt_of_le (add_nonneg hb₀_nn hb₁_nn) with hs0 | hs_pos
    · have h0 : b₀ = 0 := by linarith
      simp [w₁, w₂, h0]
    · dsimp only [w₁, w₂]; field_simp [hs_pos.ne']
  have hb1_eq : w₂ + w₄ = b₁ := by
    rcases eq_or_lt_of_le (add_nonneg hb₀_nn hb₁_nn) with hs0 | hs_pos
    · have h0 : b₁ = 0 := by linarith
      simp [w₂, w₄, h0]
    · dsimp only [w₂, w₄]; field_simp [hs_pos.ne']
  have hd'_nn : 0 ≤ d' := add_nonneg hv₂_nn hw₂_nn
  have hd_nn : 0 ≤ d := mul_nonneg (by norm_num) hd'_nn
  have hd_le : d ≤ 2 * (μ.map sourceZ false).toReal * (1 - (μ.map sourceZ false).toReal) := by
    rw [hZ0, show 1 - (a₀ + b₀) = a₁ + b₁ by linarith]
    have hv_det : v₁ * v₄ = v₂ * v₂ := by
      rcases eq_or_lt_of_le (add_nonneg ha₀_nn ha₁_nn) with hs0 | hs_pos
      · have h0 : a₀ = 0 := by linarith
        simp [v₁, v₂, v₄, h0]
      · dsimp only [v₁, v₂, v₄]; field_simp [hs_pos.ne']
    have hw_det : w₁ * w₄ = w₂ * w₂ := by
      rcases eq_or_lt_of_le (add_nonneg hb₀_nn hb₁_nn) with hs0 | hs_pos
      · have h0 : b₀ = 0 := by linarith
        simp [w₁, w₂, w₄, h0]
      · dsimp only [w₁, w₂, w₄]; field_simp [hs_pos.ne']
    have hd'_mul : d' = (v₂ + w₂) * ((v₁ + 2 * v₂ + v₄) + (w₁ + 2 * w₂ + w₄)) := by
      have h1 : (v₁ + 2 * v₂ + v₄) + (w₁ + 2 * w₂ + w₄) = 1 := by
        linarith [ha0_eq, ha1_eq, hb0_eq, hb1_eq, hsum_all]
      dsimp only [d']; rw [h1, mul_one]
    have hdiff : (a₀ + b₀) * (a₁ + b₁) - d' = v₁ * w₄ + v₄ * w₁ - 2 * (v₂ * w₂) := by
      rw [← ha0_eq, ← ha1_eq, ← hb0_eq, ← hb1_eq, hd'_mul]
      linear_combination hv_det + hw_det
    have hsq : 0 ≤ (a₀ * b₁ - a₁ * b₀) ^ 2 / ((a₀ + a₁) * (b₀ + b₁)) :=
      div_nonneg (sq_nonneg _) (mul_nonneg (add_nonneg ha₀_nn ha₁_nn) (add_nonneg hb₀_nn hb₁_nn))
    have hid : v₁ * w₄ + v₄ * w₁ - 2 * (v₂ * w₂) =
        (a₀ * b₁ - a₁ * b₀) ^ 2 / ((a₀ + a₁) * (b₀ + b₁)) := by
      dsimp only [v₁, v₂, v₄, w₁, w₂, w₄]
      rcases eq_or_lt_of_le (add_nonneg ha₀_nn ha₁_nn) with hsA | hsA_pos
      · have ha00 : a₀ = 0 := by linarith
        have ha10 : a₁ = 0 := by linarith
        simp [ha00, ha10]
      · rcases eq_or_lt_of_le (add_nonneg hb₀_nn hb₁_nn) with hsB | hsB_pos
        · have hb00 : b₀ = 0 := by linarith
          have hb10 : b₁ = 0 := by linarith
          simp [hb00, hb10]
        · field_simp [hsA_pos.ne', hsB_pos.ne']
          ring
    dsimp only [d]
    linarith
  have hd_half : d / 2 = d' := by dsimp only [d]; ring
  have hp_sub : (μ.map sourceZ false).toReal - d / 2 = v₁ + w₁ := by
    rw [hZ0, hd_half]; dsimp only [d']; linarith [ha0_eq, hb0_eq]
  have hpb_sub : 1 - (μ.map sourceZ false).toReal - d / 2 = v₄ + w₄ := by
    rw [hZ0, hd_half]; dsimp only [d']; linarith [ha1_eq, hb1_eq, hsum_all]
  let Pconst : GeneralFeasibleParams μ d :=
    { w := d'
      u₁ := if x₀ = false then v₁ + w₁ else 0
      u₂ := if x₀ = false then d' else 0
      u₃ := 0
      u₄ := if x₀ = false then v₄ + w₄ else 0
      v₁ := v₁
      v₂ := v₂
      v₃ := 0
      v₄ := v₄
      hw0 := hd'_nn
      hwd := by rw [hd_half]
      hu₁0 := by split_ifs <;> linarith
      hu₂0 := by split_ifs <;> linarith
      hu₃0 := le_rfl
      hu₄0 := by split_ifs <;> linarith
      hv₁0 := hv₁_nn
      hv₂0 := hv₂_nn
      hv₃0 := le_rfl
      hv₄0 := hv₄_nn
      hu₁_le := by rw [hp_sub]; split_ifs <;> linarith
      hu₂_le := by split_ifs <;> linarith
      hu₃_le := by rw [hd_half, sub_self]
      hu₄_le := by rw [hpb_sub]; split_ifs <;> linarith
      hv₁_le := by rw [hp_sub]; linarith
      hv₂_le := by dsimp only [d']; linarith
      hv₃_le := by rw [hd_half, sub_self]
      hv₄_le := by rw [hpb_sub]; linarith
      hu_sum0 := by
        rw [hXZ0]; cases x₀ <;> simp; linarith [ha0_eq, hb0_eq]
      hu_sum1 := by
        rw [hXZ1, hd_half]; cases x₀ <;> simp; linarith [ha1_eq, hb1_eq]
      hv_sum0 := by rw [hYZ0]; linarith [ha0_eq]
      hv_sum1 := by rw [hYZ1, hd_half]; linarith [ha1_eq] }
  have hPconst_val : generalInnerObj μ d Pconst =
      perspectiveBinEntropy (a₀ + b₀ - d') v₁ +
        perspectiveBinEntropy (a₁ + b₁ - d') v₄ +
        2 * perspectiveBinEntropy d' v₂ := by
    rw [generalInnerObj_def]
    dsimp only [Pconst]
    rw [hp_sub, hpb_sub, hd_half, sub_self, perspectiveBinEntropy_zero_right, mul_zero, add_zero]
    have hu_zero : perspectiveBinEntropy (v₁ + w₁) (if x₀ = false then v₁ + w₁ else 0) +
        perspectiveBinEntropy (v₄ + w₄) (if x₀ = false then v₄ + w₄ else 0) +
        2 * perspectiveBinEntropy d' (if x₀ = false then d' else 0) = 0 := by
      cases x₀ <;> simp [perspectiveBinEntropy_self, perspectiveBinEntropy_zero_right]
    have hv_eq1 : v₁ + w₁ = a₀ + b₀ - d' := hp_sub.symm.trans (by rw [hZ0, hd_half])
    have hv_eq4 : v₄ + w₄ = a₁ + b₁ - d' :=
      hpb_sub.symm.trans (by rw [hZ0, hd_half]; linarith [hsum_all])
    rw [hu_zero, zero_add, add_zero, hv_eq1, hv_eq4]
  have hmax_ge := hPconst_val ▸ generalInnerObj_le_generalMaxTerm μ d Pconst
  have hd_star : generalLStar μ ≤ generalL μ d := generalLStar_le μ hd_nn hd_le ⟨Pconst⟩
  have hL_val : generalL μ d =
      pmfEntropyBase 2 μ -
        (perspectiveBinEntropy (a₀ + b₀) d' + perspectiveBinEntropy (a₁ + b₁) d' +
          generalMaxTerm μ d) := by
    rw [generalL_def, hZ0, hd_half, show 1 - (a₀ + b₀) = a₁ + b₁ by linarith [hsum_all]]
    ring
  have hHZ : entropyRVBits μ sourceZ =
      (Real.negMulLog (a₀ + b₀) + Real.negMulLog (a₁ + b₁)) / Real.log 2 := by
    rw [entropyRVBits_bool, hZ0, realBinaryEntropyBits_eq_binEntropy,
      Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub,
      show 1 - (a₀ + b₀) = a₁ + b₁ by linarith]
  have hHY : entropyRVBits μ sourceY =
      (Real.negMulLog (a₀ + a₁) + Real.negMulLog (b₀ + b₁)) / Real.log 2 := by
    rw [entropyRVBits_bool, hY0, realBinaryEntropyBits_eq_binEntropy,
      Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub,
      show 1 - (a₀ + a₁) = b₀ + b₁ by linarith]
  have hpersp := perspectiveBinEntropy_constX_sum ha₀_nn ha₁_nn hb₀_nn hb₁_nn
  dsimp only at hpersp
  have hlog2 : Real.log (2 : ℝ) ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have halg : pmfEntropyBase 2 μ -
      (perspectiveBinEntropy (a₀ + b₀) d' + perspectiveBinEntropy (a₁ + b₁) d' +
        (perspectiveBinEntropy (a₀ + b₀ - d') v₁ +
          perspectiveBinEntropy (a₁ + b₁ - d') v₄ +
          2 * perspectiveBinEntropy d' v₂)) =
      entropyRVBits μ sourceY - condEntropyRVBits μ sourceY sourceZ := by
    have hcondY : condEntropyRVBits μ sourceY sourceZ =
        pmfEntropyBase 2 μ - entropyRVBits μ sourceZ := by linarith [hHY_cond]
    rw [hcondY, hH_mu, hpersp, hHY, hHZ]
    field_simp [hlog2]
    ring
  have hL_le :
      generalL μ d ≤ entropyRVBits μ sourceY - condEntropyRVBits μ sourceY sourceZ := by
    calc
      generalL μ d = pmfEntropyBase 2 μ -
          (perspectiveBinEntropy (a₀ + b₀) d' + perspectiveBinEntropy (a₁ + b₁) d' +
            generalMaxTerm μ d) := hL_val
      _ ≤ pmfEntropyBase 2 μ -
          (perspectiveBinEntropy (a₀ + b₀) d' + perspectiveBinEntropy (a₁ + b₁) d' +
            (perspectiveBinEntropy (a₀ + b₀ - d') v₁ +
              perspectiveBinEntropy (a₁ + b₁ - d') v₄ +
              2 * perspectiveBinEntropy d' v₂)) := by linarith [hmax_ge]
      _ = entropyRVBits μ sourceY - condEntropyRVBits μ sourceY sourceZ := halg
  exact hd_star.trans hL_le

private theorem constX_generalInnerObj_bound (x₀ : Bool) (μ : PMF (Bool × Bool × Bool))
    {a₀ a₁ b₀ b₁ d₂ : ℝ}
    (ha₀_nn : 0 ≤ a₀) (ha₁_nn : 0 ≤ a₁) (hb₀_nn : 0 ≤ b₀) (hb₁_nn : 0 ≤ b₁)
    (hsum_all : a₀ + a₁ + b₀ + b₁ = 1)
    (hZ0 : (μ.map sourceZ false).toReal = a₀ + b₀)
    (hYZ0 : (μ.map (fun ω ↦ (sourceY ω, sourceZ ω)) (false, false)).toReal = a₀)
    (hYZ1 : (μ.map (fun ω ↦ (sourceY ω, sourceZ ω)) (false, true)).toReal = a₁)
    (hXZ0 : (μ.map (fun ω ↦ (sourceX ω, sourceZ ω)) (false, false)).toReal =
      if x₀ = false then a₀ + b₀ else 0)
    (hXZ1 : (μ.map (fun ω ↦ (sourceX ω, sourceZ ω)) (false, true)).toReal =
      if x₀ = false then a₁ + b₁ else 0)
    (hd₂0 : 0 ≤ d₂)
    (hd₂_le : d₂ ≤ 2 * (μ.map sourceZ false).toReal * (1 - (μ.map sourceZ false).toReal))
    (P : GeneralFeasibleParams μ d₂) :
    perspectiveBinEntropy (a₀ + b₀) (d₂ / 2) + perspectiveBinEntropy (a₁ + b₁) (d₂ / 2) +
      generalInnerObj μ d₂ P ≤
    (2 * (Real.negMulLog a₀ + Real.negMulLog a₁ + Real.negMulLog b₀ + Real.negMulLog b₁) -
      (Real.negMulLog (a₀ + b₀) + Real.negMulLog (a₁ + b₁)) -
      (Real.negMulLog (a₀ + a₁) + Real.negMulLog (b₀ + b₁))) / Real.log 2 := by
  have hlog2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  set d₂' := d₂ / 2
  have hd₂'_nn : 0 ≤ d₂' := div_nonneg hd₂0 (by norm_num)
  have hd₂'_p : d₂' ≤ a₀ + b₀ := by
    rw [hZ0, show 1 - (a₀ + b₀) = a₁ + b₁ by linarith] at hd₂_le
    have := mul_le_mul_of_nonneg_left (show a₁ + b₁ ≤ 1 by linarith) (add_nonneg ha₀_nn hb₀_nn)
    change d₂ ≤ 2 * (a₀ + b₀) * (a₁ + b₁) at hd₂_le
    dsimp only [d₂']; linarith
  have hd₂'_1p : d₂' ≤ a₁ + b₁ := by
    rw [hZ0, show 1 - (a₀ + b₀) = a₁ + b₁ by linarith] at hd₂_le
    have := mul_le_mul_of_nonneg_right (show a₀ + b₀ ≤ 1 by linarith) (add_nonneg ha₁_nn hb₁_nn)
    change d₂ ≤ 2 * (a₀ + b₀) * (a₁ + b₁) at hd₂_le
    dsimp only [d₂']; linarith
  have hw_eq : P.w = d₂' := by
    cases x₀
    · have hu2 : P.u₂ = P.w := le_antisymm P.hu₂_le (by
        have := P.hu_sum0; rw [hXZ0] at this; simp only [↓reduceIte] at this
        have := P.hu₁_le; rw [hZ0] at this
        have := P.hu₃_le; dsimp only [d₂'] at *; linarith)
      have hu3 : P.u₃ = d₂' - P.w := le_antisymm P.hu₃_le (by
        have := P.hu_sum0; rw [hXZ0] at this; simp only [↓reduceIte] at this
        have := P.hu₁_le; rw [hZ0] at this
        dsimp only [d₂'] at *; linarith)
      have hu4 : P.u₄ = a₁ + b₁ - P.w := by
        have := P.hu_sum1; rw [hXZ1] at this; simp only [↓reduceIte] at this
        dsimp only [d₂'] at *; linarith
      have hu4_le := P.hu₄_le
      rw [hZ0, show 1 - (a₀ + b₀) = a₁ + b₁ by linarith] at hu4_le
      have hwd := P.hwd
      dsimp only [d₂'] at *; linarith
    · have hu2 : P.u₂ = 0 := by
        have := P.hu_sum0; rw [hXZ0] at this; simp at this
        linarith [P.hu₁0, P.hu₂0, P.hu₃0]
      have hu3 : P.u₃ = 0 := by
        have := P.hu_sum0; rw [hXZ0] at this; simp at this
        linarith [P.hu₁0, P.hu₂0, P.hu₃0]
      have hu4 : P.u₄ = P.w - d₂' := by
        have := P.hu_sum1; rw [hXZ1] at this; simp at this
        dsimp only [d₂'] at *; linarith
      have hwd := P.hwd
      dsimp only [d₂'] at *; linarith [P.hu₄0]
  have hu₃_eq : P.u₃ = 0 := by
    have := P.hu₃_le; dsimp only [d₂'] at hw_eq; linarith [P.hu₃0]
  have hv₃_eq : P.v₃ = 0 := by
    have := P.hv₃_le; dsimp only [d₂'] at hw_eq; linarith [P.hv₃0]
  have hu_zero : perspectiveBinEntropy ((μ.map sourceZ false).toReal - d₂ / 2) P.u₁ +
      perspectiveBinEntropy (1 - (μ.map sourceZ false).toReal - d₂ / 2) P.u₄ +
      2 * perspectiveBinEntropy P.w P.u₂ +
      2 * perspectiveBinEntropy (d₂ / 2 - P.w) P.u₃ = 0 := by
    change perspectiveBinEntropy ((μ.map sourceZ false).toReal - d₂') P.u₁ +
        perspectiveBinEntropy (1 - (μ.map sourceZ false).toReal - d₂') P.u₄ +
        2 * perspectiveBinEntropy P.w P.u₂ +
        2 * perspectiveBinEntropy (d₂' - P.w) P.u₃ = 0
    rw [hw_eq, sub_self, hu₃_eq, perspectiveBinEntropy_zero_right, mul_zero, add_zero]
    cases x₀
    · have hu2 : P.u₂ = d₂' := le_antisymm (hw_eq ▸ P.hu₂_le) (by
        have := P.hu_sum0; rw [hXZ0] at this; simp only [↓reduceIte] at this
        have := P.hu₁_le; rw [hZ0] at this; dsimp only [d₂'] at *; linarith)
      have hu1 : P.u₁ = a₀ + b₀ - d₂' := by
        have := P.hu_sum0; rw [hXZ0] at this; simp only [↓reduceIte] at this; linarith
      have hu4 : P.u₄ = a₁ + b₁ - d₂' := by
        have := P.hu_sum1; rw [hXZ1] at this; simp only [↓reduceIte] at this
        dsimp only [d₂'] at *; linarith
      rw [hZ0, show 1 - (a₀ + b₀) = a₁ + b₁ by linarith, hu1, hu2, hu4]
      simp [perspectiveBinEntropy_self]
    · have hu1 : P.u₁ = 0 := by
        have := P.hu_sum0; rw [hXZ0] at this; simp at this; linarith [P.hu₁0, P.hu₂0]
      have hu2 : P.u₂ = 0 := by
        have := P.hu_sum0; rw [hXZ0] at this; simp at this; linarith [P.hu₁0, P.hu₂0]
      have hu4 : P.u₄ = 0 := by
        have := P.hu_sum1; rw [hXZ1] at this; simp at this
        dsimp only [d₂'] at *; linarith [P.hu₄0]
      rw [hu1, hu2, hu4]
      simp [perspectiveBinEntropy_zero_right]
  have hv12 : P.v₁ + P.v₂ = a₀ := by
    have := P.hv_sum0; rw [hYZ0, hv₃_eq] at this; linarith
  have hv24 : P.v₂ + P.v₄ = a₁ := by
    have := P.hv_sum1; rw [hYZ1, hv₃_eq] at this; dsimp only [d₂'] at hw_eq; linarith
  set u₁' := a₀ + b₀ - d₂' - P.v₁
  set u₂' := d₂' - P.v₂
  set u₄' := a₁ + b₁ - d₂' - P.v₄
  have hu1'_nn : 0 ≤ u₁' := by
    have := P.hv₁_le; rw [hZ0] at this; dsimp only [u₁', d₂'] at *; linarith
  have hu2'_nn : 0 ≤ u₂' := by
    have := P.hv₂_le; dsimp only [u₂', d₂'] at *; linarith [hw_eq]
  have hu4'_nn : 0 ≤ u₄' := by
    have := P.hv₄_le; rw [hZ0, show 1 - (a₀ + b₀) = a₁ + b₁ by linarith] at this
    dsimp only [u₄', d₂'] at *; linarith
  have hu12' : u₁' + u₂' = b₀ := by dsimp only [u₁', u₂']; linarith
  have hu24' : u₂' + u₄' = b₁ := by dsimp only [u₂', u₄']; linarith
  have hobj_eq : generalInnerObj μ d₂ P =
      perspectiveBinEntropy (a₀ + b₀ - d₂') P.v₁ +
        perspectiveBinEntropy (a₁ + b₁ - d₂') P.v₄ +
        2 * perspectiveBinEntropy d₂' P.v₂ := by
    rw [generalInnerObj_def]
    have hu' : perspectiveBinEntropy ((μ.map sourceZ false).toReal - d₂ / 2) P.u₁ +
        perspectiveBinEntropy (1 - (μ.map sourceZ false).toReal - d₂ / 2) P.u₄ +
        2 * perspectiveBinEntropy P.w P.u₂ +
        2 * perspectiveBinEntropy (d₂ / 2 - P.w) P.u₃ = 0 := hu_zero
    change perspectiveBinEntropy ((μ.map sourceZ false).toReal - d₂') P.u₁ +
        perspectiveBinEntropy (1 - (μ.map sourceZ false).toReal - d₂') P.u₄ +
        2 * perspectiveBinEntropy P.w P.u₂ +
        2 * perspectiveBinEntropy (d₂' - P.w) P.u₃ +
        (perspectiveBinEntropy ((μ.map sourceZ false).toReal - d₂') P.v₁ +
          perspectiveBinEntropy (1 - (μ.map sourceZ false).toReal - d₂') P.v₄ +
          2 * perspectiveBinEntropy P.w P.v₂ +
          2 * perspectiveBinEntropy (d₂' - P.w) P.v₃) = _
    rw [hu', zero_add, hZ0, show 1 - (a₀ + b₀) = a₁ + b₁ by linarith, hw_eq, sub_self,
      hv₃_eq, perspectiveBinEntropy_zero_right, mul_zero, add_zero]
  have hterm1 : perspectiveBinEntropy (a₀ + b₀) d₂' * Real.log 2 =
      Real.negMulLog d₂' + Real.negMulLog (a₀ + b₀ - d₂') - Real.negMulLog (a₀ + b₀) := by
    have h := perspectiveBinEntropy_add_mul_log2 hd₂'_nn (sub_nonneg.2 hd₂'_p)
    simpa [add_sub_cancel] using h
  have hterm2 : perspectiveBinEntropy (a₁ + b₁) d₂' * Real.log 2 =
      Real.negMulLog d₂' + Real.negMulLog (a₁ + b₁ - d₂') - Real.negMulLog (a₁ + b₁) := by
    have h := perspectiveBinEntropy_add_mul_log2 hd₂'_nn (sub_nonneg.2 hd₂'_1p)
    simpa [add_sub_cancel] using h
  have hterm3 : perspectiveBinEntropy (a₀ + b₀ - d₂') P.v₁ * Real.log 2 =
      Real.negMulLog P.v₁ + Real.negMulLog u₁' - Real.negMulLog (a₀ + b₀ - d₂') := by
    have h := perspectiveBinEntropy_add_mul_log2 P.hv₁0 hu1'_nn
    simpa [u₁', add_sub_cancel] using h
  have hterm4 : perspectiveBinEntropy (a₁ + b₁ - d₂') P.v₄ * Real.log 2 =
      Real.negMulLog P.v₄ + Real.negMulLog u₄' - Real.negMulLog (a₁ + b₁ - d₂') := by
    have h := perspectiveBinEntropy_add_mul_log2 P.hv₄0 hu4'_nn
    simpa [u₄', add_sub_cancel] using h
  have hterm5 : perspectiveBinEntropy d₂' P.v₂ * Real.log 2 =
      Real.negMulLog P.v₂ + Real.negMulLog u₂' - Real.negMulLog d₂' := by
    have h := perspectiveBinEntropy_add_mul_log2 P.hv₂0 hu2'_nn
    simpa [u₂', add_sub_cancel] using h
  have ha_v1 : perspectiveBinEntropy a₀ P.v₂ * Real.log 2 =
      Real.negMulLog P.v₂ + Real.negMulLog P.v₁ - Real.negMulLog a₀ := by
    have h := perspectiveBinEntropy_add_mul_log2 P.hv₂0 P.hv₁0
    simpa [add_comm P.v₂ P.v₁, hv12] using h
  have ha_v4 : perspectiveBinEntropy a₁ P.v₂ * Real.log 2 =
      Real.negMulLog P.v₂ + Real.negMulLog P.v₄ - Real.negMulLog a₁ := by
    have h := perspectiveBinEntropy_add_mul_log2 P.hv₂0 P.hv₄0
    rw [hv24] at h
    exact h
  have hb_u1 : perspectiveBinEntropy b₀ u₂' * Real.log 2 =
      Real.negMulLog u₂' + Real.negMulLog u₁' - Real.negMulLog b₀ := by
    have h := perspectiveBinEntropy_add_mul_log2 hu2'_nn hu1'_nn
    simpa [add_comm u₂' u₁', hu12'] using h
  have hb_u4 : perspectiveBinEntropy b₁ u₂' * Real.log 2 =
      Real.negMulLog u₂' + Real.negMulLog u₄' - Real.negMulLog b₁ := by
    have h := perspectiveBinEntropy_add_mul_log2 hu2'_nn hu4'_nn
    rw [hu24'] at h
    exact h
  have hsupA : perspectiveBinEntropy a₀ P.v₂ + perspectiveBinEntropy a₁ P.v₂ ≤
      perspectiveBinEntropy (a₀ + a₁) a₀ := by
    have h := perspectiveBinEntropy_add_le P.hv₂0 (show P.v₂ ≤ a₀ by linarith [P.hv₁0])
      (show 0 ≤ a₁ - P.v₂ by linarith [P.hv₄0]) (sub_le_self a₁ P.hv₂0)
    rw [perspectiveBinEntropy_sub_self a₁ P.v₂, add_sub_cancel,
      ← perspectiveBinEntropy_sub_self (a₀ + a₁) a₁, add_sub_cancel_right] at h
    exact h
  have hsupB : perspectiveBinEntropy b₀ u₂' + perspectiveBinEntropy b₁ u₂' ≤
      perspectiveBinEntropy (b₀ + b₁) b₀ := by
    have h := perspectiveBinEntropy_add_le hu2'_nn (show u₂' ≤ b₀ by linarith [hu1'_nn])
      (show 0 ≤ b₁ - u₂' by linarith [hu4'_nn]) (sub_le_self b₁ hu2'_nn)
    rw [perspectiveBinEntropy_sub_self b₁ u₂', add_sub_cancel,
      ← perspectiveBinEntropy_sub_self (b₀ + b₁) b₁, add_sub_cancel_right] at h
    exact h
  have hZY_a : perspectiveBinEntropy (a₀ + a₁) a₀ * Real.log 2 =
      Real.negMulLog a₀ + Real.negMulLog a₁ - Real.negMulLog (a₀ + a₁) :=
    perspectiveBinEntropy_add_mul_log2 ha₀_nn ha₁_nn
  have hZY_b : perspectiveBinEntropy (b₀ + b₁) b₀ * Real.log 2 =
      Real.negMulLog b₀ + Real.negMulLog b₁ - Real.negMulLog (b₀ + b₁) :=
    perspectiveBinEntropy_add_mul_log2 hb₀_nn hb₁_nn
  have hbound_log :
      (perspectiveBinEntropy (a₀ + b₀) d₂' + perspectiveBinEntropy (a₁ + b₁) d₂' +
        generalInnerObj μ d₂ P) * Real.log 2 ≤
      2 * (Real.negMulLog a₀ + Real.negMulLog a₁ + Real.negMulLog b₀ + Real.negMulLog b₁) -
        (Real.negMulLog (a₀ + b₀) + Real.negMulLog (a₁ + b₁)) -
        (Real.negMulLog (a₀ + a₁) + Real.negMulLog (b₀ + b₁)) := by
    rw [hobj_eq]
    have h1 := mul_le_mul_of_nonneg_right hsupA hlog2_pos.le
    have h2 := mul_le_mul_of_nonneg_right hsupB hlog2_pos.le
    linarith
  exact (le_div_iff₀ hlog2_pos).2 hbound_log

private theorem constX_generalLStar_ge (x₀ : Bool) (μ : PMF (Bool × Bool × Bool))
    {a₀ a₁ b₀ b₁ : ℝ}
    (ha₀_nn : 0 ≤ a₀) (ha₁_nn : 0 ≤ a₁) (hb₀_nn : 0 ≤ b₀) (hb₁_nn : 0 ≤ b₁)
    (hsum_all : a₀ + a₁ + b₀ + b₁ = 1)
    (hZ0 : (μ.map sourceZ false).toReal = a₀ + b₀)
    (hY0 : (μ.map sourceY false).toReal = a₀ + a₁)
    (hYZ0 : (μ.map (fun ω ↦ (sourceY ω, sourceZ ω)) (false, false)).toReal = a₀)
    (hYZ1 : (μ.map (fun ω ↦ (sourceY ω, sourceZ ω)) (false, true)).toReal = a₁)
    (hXZ0 : (μ.map (fun ω ↦ (sourceX ω, sourceZ ω)) (false, false)).toReal =
      if x₀ = false then a₀ + b₀ else 0)
    (hXZ1 : (μ.map (fun ω ↦ (sourceX ω, sourceZ ω)) (false, true)).toReal =
      if x₀ = false then a₁ + b₁ else 0)
    (hH_mu : pmfEntropyBase 2 μ =
      (Real.negMulLog a₀ + Real.negMulLog a₁ + Real.negMulLog b₀ + Real.negMulLog b₁) /
        Real.log 2)
    (hHY_cond : condEntropyRVBits μ sourceY sourceZ + entropyRVBits μ sourceZ =
      pmfEntropyBase 2 μ) :
    entropyRVBits μ sourceY - condEntropyRVBits μ sourceY sourceZ ≤ generalLStar μ := by
  have hlog2 : Real.log (2 : ℝ) ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have hHZ : entropyRVBits μ sourceZ =
      (Real.negMulLog (a₀ + b₀) + Real.negMulLog (a₁ + b₁)) / Real.log 2 := by
    rw [entropyRVBits_bool, hZ0, realBinaryEntropyBits_eq_binEntropy,
      Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub,
      show 1 - (a₀ + b₀) = a₁ + b₁ by linarith]
  have hHY : entropyRVBits μ sourceY =
      (Real.negMulLog (a₀ + a₁) + Real.negMulLog (b₀ + b₁)) / Real.log 2 := by
    rw [entropyRVBits_bool, hY0, realBinaryEntropyBits_eq_binEntropy,
      Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub,
      show 1 - (a₀ + a₁) = b₀ + b₁ by linarith]
  have hcondY : condEntropyRVBits μ sourceY sourceZ =
      pmfEntropyBase 2 μ - entropyRVBits μ sourceZ := by linarith [hHY_cond]
  have hdiv :
      (2 * (Real.negMulLog a₀ + Real.negMulLog a₁ + Real.negMulLog b₀ + Real.negMulLog b₁) -
        (Real.negMulLog (a₀ + b₀) + Real.negMulLog (a₁ + b₁)) -
        (Real.negMulLog (a₀ + a₁) + Real.negMulLog (b₀ + b₁))) / Real.log 2 =
      (Real.negMulLog a₀ + Real.negMulLog a₁ + Real.negMulLog b₀ + Real.negMulLog b₁) /
          Real.log 2 -
        ((Real.negMulLog (a₀ + b₀) + Real.negMulLog (a₁ + b₁)) / Real.log 2) +
        ((Real.negMulLog a₀ + Real.negMulLog a₁ + Real.negMulLog b₀ + Real.negMulLog b₁) /
          Real.log 2 -
          (Real.negMulLog (a₀ + a₁) + Real.negMulLog (b₀ + b₁)) / Real.log 2) := by
    field_simp [hlog2]
    ring
  rw [generalLStar_def]
  refine le_csInf ⟨generalL μ 0, 0, le_rfl,
    mul_nonneg (mul_nonneg (by norm_num) ENNReal.toReal_nonneg)
      (sub_nonneg.2 (map_sourceZ_false_le_one μ)),
    nonempty_generalFeasibleParams_zero μ, rfl⟩ ?_
  rintro r ⟨d₂, hd₂0, hd₂_le, ⟨P₀⟩, rfl⟩
  have hsup : generalMaxTerm μ d₂ ≤
      (2 * (Real.negMulLog a₀ + Real.negMulLog a₁ + Real.negMulLog b₀ + Real.negMulLog b₁) -
        (Real.negMulLog (a₀ + b₀) + Real.negMulLog (a₁ + b₁)) -
        (Real.negMulLog (a₀ + a₁) + Real.negMulLog (b₀ + b₁))) / Real.log 2 -
      (perspectiveBinEntropy (a₀ + b₀) (d₂ / 2) + perspectiveBinEntropy (a₁ + b₁) (d₂ / 2)) := by
    rw [generalMaxTerm_def]
    refine csSup_le ⟨generalInnerObj μ d₂ P₀, ⟨P₀, rfl⟩⟩ ?_
    rintro y ⟨P, rfl⟩
    have hb := constX_generalInnerObj_bound x₀ μ ha₀_nn ha₁_nn hb₀_nn hb₁_nn
      hsum_all hZ0 hYZ0 hYZ1 hXZ0 hXZ1 hd₂0 hd₂_le P
    linarith only [hb]
  rw [hdiv] at hsup
  rw [generalL_def, hZ0, show 1 - (a₀ + b₀) = a₁ + b₁ by linarith, hcondY, hH_mu, hHY, hHZ]
  linarith only [hsup]

/-- **Tightness Case 2 (`main.tex:340`)**: for constant $X = x_0$ ($X - Z - Y$ automatically),
the optimal zero-error sum-rate equals $H_2(Y)$, and Theorem 2 is tight:
$H_2(X \mid Z) + H_2(Y \mid Z) + L^*(p) = H_2(Y)$. -/
theorem generalMainResult_tight_constX (x₀ : Bool) (pZY : PMF (Bool × Bool)) :
    let μ : PMF (Bool × Bool × Bool) := pZY.map fun zy ↦ (x₀, zy.1, zy.2)
    IsMarkovChainSource μ ∧
      IsAchievableXorSumRate μ (entropyRVBits μ sourceY) ∧
      condEntropyRVBits μ sourceX sourceZ + condEntropyRVBits μ sourceY sourceZ +
          generalLStar μ =
        entropyRVBits μ sourceY := by
  intro μ
  have hX_const : ∀ ω ∈ μ.support, sourceX ω = x₀ := by
    intro ω hω
    obtain ⟨zy, _, hEq⟩ := (PMF.mem_support_map_iff _ pZY ω).1 hω
    simp [← hEq]
  have hμ := constX_isMarkovChainSource x₀ μ hX_const
  have hach := constX_isAchievableXorSumRate x₀ μ hX_const
  have hlb := generalMainResult_lower_bound hμ hach
  have hHX_cond : condEntropyRVBits μ sourceX sourceZ = 0 := by
    rw [condEntropyRVBits_eq_zero_iff]
    intro ω₁ h₁ ω₂ h₂ _
    exact (hX_const ω₁ h₁).trans (hX_const ω₂ h₂).symm
  have hμ_val : ∀ x z y : Bool, μ (x, z, y) = if x = x₀ then pZY (z, y) else 0 :=
    constX_pmf_apply x₀ pZY
  obtain ⟨hsum_all, hZ0, hY0, hYZ0, hYZ1, hXZ0, hXZ1, hH_mu, hHY_cond⟩ :=
    constX_marginals x₀ pZY μ hμ_val
  have hLStar_le := constX_generalLStar_le x₀ μ ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    ENNReal.toReal_nonneg ENNReal.toReal_nonneg hsum_all hZ0 hY0 hYZ0 hYZ1 hXZ0 hXZ1 hH_mu hHY_cond
  have hLStar_ge := constX_generalLStar_ge x₀ μ ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    ENNReal.toReal_nonneg ENNReal.toReal_nonneg hsum_all hZ0 hY0 hYZ0 hYZ1 hXZ0 hXZ1 hH_mu hHY_cond
  have hub : entropyRVBits μ sourceY ≤
      condEntropyRVBits μ sourceX sourceZ + condEntropyRVBits μ sourceY sourceZ +
        generalLStar μ := by
    rw [hHX_cond, zero_add]
    linarith
  exact ⟨hμ, hach, le_antisymm hlb hub⟩

/-- **Tightness Case 3 (`main.tex:340`)**: for identical sources $X = Y = Z$, the optimal zero-error
sum-rate equals $0$, and Theorem 2 is tight:
$H_2(X \mid Z) + H_2(Y \mid Z) + L^*(p) = 0$. -/
theorem generalMainResult_tight_identical (pZ : PMF Bool) :
    let μ : PMF (Bool × Bool × Bool) := pZ.map fun z ↦ (z, z, z)
    IsMarkovChainSource μ ∧
      IsAchievableXorSumRate μ 0 ∧
      condEntropyRVBits μ sourceX sourceZ + condEntropyRVBits μ sourceY sourceZ +
          generalLStar μ = 0 := by
  intro μ
  have hdiag : ∀ ω ∈ μ.support, sourceX ω = sourceZ ω ∧ sourceY ω = sourceZ ω := by
    intro ω hω
    obtain ⟨z, _, hEq⟩ := (PMF.mem_support_map_iff _ pZ ω).1 hω
    simp [← hEq]
  have hμ : IsMarkovChainSource μ := by
    rw [isMarkovChainSource_iff, condMutualInfoRVBits_eq_zero_iff]
    intro x y z
    by_cases hxz : x = z
    · subst hxz
      have h2 : μ.map (fun ω ↦ (sourceX ω, sourceZ ω)) (x, x) = μ.map sourceZ x := by
        rw [PMF.map_apply, PMF.map_apply]
        refine tsum_congr fun ω ↦ ?_
        by_cases h0 : μ ω = 0
        · simp [h0]
        · have hxω : ω.1 = ω.2.1 := (hdiag ω ((μ.mem_support_iff ω).2 h0)).1
          by_cases hz : x = ω.2.1
          · simp [hxω, hz]
          · simp [hz]
      have h3 : μ.map (fun ω ↦ (sourceX ω, sourceY ω, sourceZ ω)) (x, y, x) =
          μ.map (fun ω ↦ (sourceY ω, sourceZ ω)) (y, x) := by
        rw [PMF.map_apply, PMF.map_apply]
        refine tsum_congr fun ω ↦ ?_
        by_cases h0 : μ ω = 0
        · simp [h0]
        · have hxω : ω.1 = ω.2.1 := (hdiag ω ((μ.mem_support_iff ω).2 h0)).1
          by_cases hyz : (y, x) = (sourceY ω, sourceZ ω)
          · have hy : y = ω.2.2 := congrArg Prod.fst hyz
            have hz : x = ω.2.1 := congrArg Prod.snd hyz
            simp [hxω, hy, hz]
          · have hne : (x, y, x) ≠ (sourceX ω, sourceY ω, sourceZ ω) := fun h ↦ hyz
              (Prod.ext (congrArg (fun t ↦ t.2.1) h) (congrArg (fun t ↦ t.2.2) h))
            simp only [hyz, hne, ↓reduceIte]
      rw [h3, h2]
      ring
    · have h0 : μ.map (fun ω ↦ (sourceX ω, sourceY ω, sourceZ ω)) (x, y, z) = 0 := by
        rw [PMF.map_apply, tsum_eq_zero_iff.2]
        intro ω
        by_cases hμ0 : μ ω = 0
        · simp [hμ0]
        · have hxω := (hdiag ω ((μ.mem_support_iff ω).2 hμ0)).1
          have hne : (x, y, z) ≠ (sourceX ω, sourceY ω, sourceZ ω) := fun h ↦ hxz
            ((congrArg Prod.fst h).trans (hxω.trans (congrArg (fun t ↦ t.2.2) h).symm))
          simp only [hne, ↓reduceIte]
      have h2 : μ.map (fun ω ↦ (sourceX ω, sourceZ ω)) (x, z) = 0 := by
        rw [PMF.map_apply, tsum_eq_zero_iff.2]
        intro ω
        by_cases hμ0 : μ ω = 0
        · simp [hμ0]
        · have hxω := (hdiag ω ((μ.mem_support_iff ω).2 hμ0)).1
          have hne : (x, z) ≠ (sourceX ω, sourceZ ω) := fun h ↦ hxz
            ((congrArg Prod.fst h).trans (hxω.trans (congrArg Prod.snd h).symm))
          simp only [hne, ↓reduceIte]
      rw [h0, h2]
      simp
  have hach : IsAchievableXorSumRate μ 0 := by
    rw [isAchievableXorSumRate_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (2 / ε)
    refine ⟨max N 1, fun n hn ↦ ?_⟩
    have hN_lt : 2 / ε < n := lt_of_lt_of_le hN (by exact_mod_cast le_trans (le_max_left N 1) hn)
    have h2_lt : (2 : ℝ) < (n : ℝ) * ε := (div_lt_iff₀ hε).1 hN_lt
    have hud : IsUniquelyDecodableCode (fun _ : Fin 1 ↦ [false]) :=
      isUniquelyDecodableCode_const_false
    let S : XorCodingScheme Bool n :=
      { L₁ := 1
        hL₁ := one_pos
        L₂ := 1
        hL₂ := one_pos
        msg₁ := fun _ _ ↦ 0
        msg₂ := fun _ _ ↦ 0
        code₁ := fun _ ↦ [false]
        hcode₁ := hud
        code₂ := fun _ ↦ [false]
        hcode₂ := hud
        dec := fun _ _ _ ↦ false }
    refine ⟨S, ?_, ?_⟩
    · rw [isZeroErrorXorScheme_iff]
      intro ω hω
      ext i
      rw [support_blockSourcePMF] at hω
      have hd := hdiag (ω i) (hω i (Set.mem_univ i))
      simp only [S, blockXor_apply, sourceX_apply, sourceY_apply, sourceZ_apply] at hd ⊢
      simp [hd.1, hd.2]
    · have hlen1 : expectedCodeLength ((blockSourcePMF μ n).map S.rv₁)
          (fun m ↦ (S.code₁ m).length) = 1 := by
        have hconst : (fun m : Fin 1 ↦ (S.code₁ m).length) = fun _ ↦ 1 := rfl
        rw [hconst, expectedCodeLength_const]; simp
      have hlen2 : expectedCodeLength ((blockSourcePMF μ n).map S.rv₂)
          (fun m ↦ (S.code₂ m).length) = 1 := by
        have hconst : (fun m : Fin 1 ↦ (S.code₂ m).length) = fun _ ↦ 1 := rfl
        rw [hconst, expectedCodeLength_const]; simp
      rw [expectedSchemeLength_def, hlen1, hlen2]
      linarith
  have hlb := generalMainResult_lower_bound hμ hach
  have hHX_cond : condEntropyRVBits μ sourceX sourceZ = 0 := by
    rw [condEntropyRVBits_eq_zero_iff]
    intro ω₁ h₁ ω₂ h₂ hz
    exact (hdiag ω₁ h₁).1.trans (hz.trans (hdiag ω₂ h₂).1.symm)
  have hHY_cond : condEntropyRVBits μ sourceY sourceZ = 0 := by
    rw [condEntropyRVBits_eq_zero_iff]
    intro ω₁ h₁ ω₂ h₂ hz
    exact (hdiag ω₁ h₁).2.trans (hz.trans (hdiag ω₂ h₂).2.symm)
  have hub : 0 ≤ generalLStar μ := by
    let p : ℝ := (μ.map sourceZ false).toReal
    have hp0 : 0 ≤ p := ENNReal.toReal_nonneg
    have hp1 : p ≤ 1 := map_sourceZ_false_le_one μ
    have hXZ0 : (μ.map (fun ω ↦ (sourceX ω, sourceZ ω)) (false, false)).toReal = p := by
      have hm : μ.map (fun ω ↦ (sourceX ω, sourceZ ω)) (false, false) = μ.map sourceZ false := by
        rw [PMF.map_apply, PMF.map_apply]
        refine tsum_congr fun ω ↦ ?_
        by_cases h0 : μ ω = 0
        · simp [h0]
        · have hxω : ω.1 = ω.2.1 := (hdiag ω ((μ.mem_support_iff ω).2 h0)).1
          by_cases hz : false = ω.2.1
          · simp [hxω, hz]
          · simp [hz]
      rw [hm]
    have hXZ1 : (μ.map (fun ω ↦ (sourceX ω, sourceZ ω)) (false, true)).toReal = 0 := by
      have hm : μ.map (fun ω ↦ (sourceX ω, sourceZ ω)) (false, true) = 0 := by
        rw [PMF.map_apply, tsum_eq_zero_iff.2]
        intro ω
        by_cases h0 : μ ω = 0
        · simp [h0]
        · have hxω : ω.1 = ω.2.1 := (hdiag ω ((μ.mem_support_iff ω).2 h0)).1
          by_cases hz : true = ω.2.1
          · simp [hxω, hz]
          · simp [hz]
      rw [hm, ENNReal.toReal_zero]
    have hYZ0 : (μ.map (fun ω ↦ (sourceY ω, sourceZ ω)) (false, false)).toReal = p := by
      have hm : μ.map (fun ω ↦ (sourceY ω, sourceZ ω)) (false, false) = μ.map sourceZ false := by
        rw [PMF.map_apply, PMF.map_apply]
        refine tsum_congr fun ω ↦ ?_
        by_cases h0 : μ ω = 0
        · simp [h0]
        · have hyω : ω.2.2 = ω.2.1 := (hdiag ω ((μ.mem_support_iff ω).2 h0)).2
          by_cases hz : false = ω.2.1
          · simp [hyω, hz]
          · simp [hz]
      rw [hm]
    have hYZ1 : (μ.map (fun ω ↦ (sourceY ω, sourceZ ω)) (false, true)).toReal = 0 := by
      have hm : μ.map (fun ω ↦ (sourceY ω, sourceZ ω)) (false, true) = 0 := by
        rw [PMF.map_apply, tsum_eq_zero_iff.2]
        intro ω
        by_cases h0 : μ ω = 0
        · simp [h0]
        · have hyω : ω.2.2 = ω.2.1 := (hdiag ω ((μ.mem_support_iff ω).2 h0)).2
          by_cases hz : true = ω.2.1
          · simp [hyω, hz]
          · simp [hz]
      rw [hm, ENNReal.toReal_zero]
    have hH_mu : pmfEntropyBase 2 μ = realBinaryEntropyBits p := by
      have hmapZ : μ.map sourceZ = pZ := by
        dsimp only [μ]; rw [PMF.map_comp]; exact PMF.map_id pZ
      have h1 : pmfEntropyBase 2 μ = pmfEntropyBase 2 pZ :=
        pmfEntropyBase2_map_of_injective pZ (fun _ _ h ↦ congrArg Prod.fst h)
      rw [h1, ← hmapZ, pmfEntropyBase_two_bool]
    rw [generalLStar_def]
    refine le_csInf ⟨generalL μ 0, 0, le_rfl, mul_nonneg (mul_nonneg (by norm_num) hp0)
      (sub_nonneg.2 hp1), nonempty_generalFeasibleParams_zero μ, rfl⟩ ?_
    rintro r ⟨d, hd0, hd_le, _, rfl⟩
    have hd_p : d / 2 ≤ p := by
      have := mul_le_mul_of_nonneg_left (show 1 - p ≤ 1 by linarith) hp0
      change d ≤ 2 * p * (1 - p) at hd_le
      linarith
    have hd_1p : d / 2 ≤ 1 - p := by
      have := mul_le_mul_of_nonneg_right hp1 (sub_nonneg.2 hp1)
      change d ≤ 2 * p * (1 - p) at hd_le
      linarith
    have hmax0 : generalMaxTerm μ d = 0 := by
      let P0 : GeneralFeasibleParams μ d :=
        { w := 0
          u₁ := p - d / 2
          u₂ := 0
          u₃ := d / 2
          u₄ := 0
          v₁ := p - d / 2
          v₂ := 0
          v₃ := d / 2
          v₄ := 0
          hw0 := le_rfl
          hwd := div_nonneg hd0 (by norm_num)
          hu₁0 := sub_nonneg.2 hd_p
          hu₂0 := le_rfl
          hu₃0 := div_nonneg hd0 (by norm_num)
          hu₄0 := le_rfl
          hv₁0 := sub_nonneg.2 hd_p
          hv₂0 := le_rfl
          hv₃0 := div_nonneg hd0 (by norm_num)
          hv₄0 := le_rfl
          hu₁_le := le_rfl
          hu₂_le := le_rfl
          hu₃_le := by rw [sub_zero]
          hu₄_le := sub_nonneg.2 hd_1p
          hv₁_le := le_rfl
          hv₂_le := le_rfl
          hv₃_le := by rw [sub_zero]
          hv₄_le := sub_nonneg.2 hd_1p
          hu_sum0 := by rw [hXZ0]; ring
          hu_sum1 := by rw [hXZ1]; ring
          hv_sum0 := by rw [hYZ0]; ring
          hv_sum1 := by rw [hYZ1]; ring }
      have hP0_val : generalInnerObj μ d P0 = 0 := by
        rw [generalInnerObj_def]
        change perspectiveBinEntropy (p - d / 2) (p - d / 2) +
            perspectiveBinEntropy (1 - p - d / 2) 0 +
            2 * perspectiveBinEntropy 0 0 + 2 * perspectiveBinEntropy (d / 2 - 0) (d / 2) +
            (perspectiveBinEntropy (p - d / 2) (p - d / 2) +
              perspectiveBinEntropy (1 - p - d / 2) 0 +
              2 * perspectiveBinEntropy 0 0 + 2 * perspectiveBinEntropy (d / 2 - 0) (d / 2)) = 0
        simp [perspectiveBinEntropy_self, perspectiveBinEntropy_zero_right]
      refine le_antisymm ?_
        (by linarith [generalInnerObj_le_generalMaxTerm μ d P0, hP0_val])
      rw [generalMaxTerm_def]
      refine csSup_le ⟨0, ⟨P0, hP0_val.symm⟩⟩ ?_
      rintro y ⟨P, rfl⟩
      have hu1_eq : P.u₁ = p - d / 2 := le_antisymm P.hu₁_le (by
        linarith [P.hu_sum0, hXZ0, P.hu₂_le, P.hu₃_le])
      have hu2_eq : P.u₂ = P.w := le_antisymm P.hu₂_le (by
        linarith [P.hu_sum0, hXZ0, P.hu₁_le, P.hu₃_le])
      have hu3_eq : P.u₃ = d / 2 - P.w := le_antisymm P.hu₃_le (by
        linarith [P.hu_sum0, hXZ0, P.hu₁_le, P.hu₂_le])
      have hw_eq : P.w = 0 := by
        linarith [P.hu_sum1, hXZ1, hu2_eq, hu3_eq, P.hu₄0, P.hw0]
      have hu4_eq : P.u₄ = 0 := by
        linarith [P.hu_sum1, hXZ1, hu2_eq, hu3_eq, hw_eq, P.hu₄0]
      have hv1_eq : P.v₁ = p - d / 2 := le_antisymm P.hv₁_le (by
        linarith [P.hv_sum0, hYZ0, P.hv₂_le, P.hv₃_le])
      have hv2_eq : P.v₂ = P.w := le_antisymm P.hv₂_le (by
        linarith [P.hv_sum0, hYZ0, P.hv₁_le, P.hv₃_le])
      have hv3_eq : P.v₃ = d / 2 - P.w := le_antisymm P.hv₃_le (by
        linarith [P.hv_sum0, hYZ0, P.hv₁_le, P.hv₂_le])
      have hv4_eq : P.v₄ = 0 := by
        linarith [P.hv_sum1, hYZ1, hv2_eq, hv3_eq, hw_eq, P.hv₄0]
      rw [generalInnerObj_def, hu1_eq, hu2_eq, hu3_eq, hu4_eq, hv1_eq, hv2_eq, hv3_eq, hv4_eq,
        hw_eq]
      change perspectiveBinEntropy (p - d / 2) (p - d / 2) +
          perspectiveBinEntropy (1 - p - d / 2) 0 +
          2 * perspectiveBinEntropy 0 0 + 2 * perspectiveBinEntropy (d / 2 - 0) (d / 2 - 0) +
          (perspectiveBinEntropy (p - d / 2) (p - d / 2) +
            perspectiveBinEntropy (1 - p - d / 2) 0 +
            2 * perspectiveBinEntropy 0 0 + 2 * perspectiveBinEntropy (d / 2 - 0) (d / 2 - 0)) ≤ 0
      simp [perspectiveBinEntropy_self, perspectiveBinEntropy_zero_right]
    have hconc := mul_realBinaryEntropyBits_div_add_le (div_nonneg hd0 (by norm_num)) hd_p hd_1p
    have h1 : d / 2 / p = d / (2 * p) := by rw [div_div, mul_comm 2 _]
    have h2 : d / 2 / (1 - p) = d / (2 * (1 - p)) := by rw [div_div, mul_comm 2 _]
    rw [h1, h2] at hconc
    rw [generalL_def, hH_mu, hmax0, sub_zero, perspectiveBinEntropy_def, perspectiveBinEntropy_def,
      h1, h2]
    change 0 ≤ realBinaryEntropyBits p -
      (p * realBinaryEntropyBits (d / (2 * p)) +
        (1 - p) * realBinaryEntropyBits (d / (2 * (1 - p))))
    linarith
  exact ⟨hμ, hach, by linarith⟩

end GeneralTightness

end Papers.arxiv_2102_00697

end
