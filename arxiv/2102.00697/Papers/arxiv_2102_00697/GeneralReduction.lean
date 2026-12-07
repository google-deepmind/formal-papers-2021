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
# Reduction of Theorem 2 to Theorem 1 (`main.tex:338`) and Independent-Source Tightness

Formalizes the specialization of Theorem 2 (``) to the extreme
source `\eqref{eq:probDist}` (`main.tex:338`) and the first tightness regime (`main.tex:340`,
independent $(X, Y, Z)$) of Milad Sefidgaran and Aslan Tchamkerten,
*"Zero-Error Sum Modulo Two with a Common Observation"* (`arXiv:2102.00697v2`):

- **Reduction (`main.tex:338`)**: `generalL_eq_mainResultL_of_isExtremeSource` and
  `generalLStar_eq_mainResultLStar_of_isExtremeSource`.
- **Tightness Case 1 (`main.tex:340`)**: `generalMainResult_tight_independent` (independent
  $(X, Y, Z)$, optimal sum-rate $H_2(X, Y)$).

## Main declarations

- `Papers.arxiv_2102_00697.generalL_eq_mainResultL_of_isExtremeSource`
- `Papers.arxiv_2102_00697.generalLStar_eq_mainResultLStar_of_isExtremeSource`
- `Papers.arxiv_2102_00697.generalMainResult_tight_independent`

## Source correspondence

- `main.tex:338`: `generalL_eq_mainResultL_of_isExtremeSource`,
  `generalLStar_eq_mainResultLStar_of_isExtremeSource`
- `main.tex:340` (independent $(X, Y, Z)$): `generalMainResult_tight_independent`

## Formalization notes

None (uses `generalInnerObj` with `2 * w` as documented in `GeneralBound.lean` and `README.md`
`## Formalization Notes`).
-/

public section

noncomputable section

namespace Papers.arxiv_2102_00697

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Set InformationTheory

section GeneralReduction

private def extremeFeasibleParams {μ : PMF (Bool × Bool × Bool)} {p d : ℝ}
    (hExt : IsExtremeSource μ p) (hd0 : 0 ≤ d) (hd1 : d ≤ 2 * p * (1 - p)) :
    GeneralFeasibleParams μ d :=
  have ⟨_, hpZ, hXZ0, hXZ1, hYZ0, hYZ1⟩ := (isExtremeSource_iff μ p).1 hExt
  have hp01 := hExt.param_bounds
  have hp0 := hp01.1
  have hp1 := hp01.2
  have hdp : d / 2 ≤ p := by
    have : 2 * p * (1 - p) ≤ 2 * p :=
      mul_le_of_le_one_right (mul_nonneg (by norm_num) hp0) (by linarith)
    linarith
  have hdp' : d / 2 ≤ 1 - p := by
    have : 2 * p * (1 - p) ≤ 2 * (1 - p) := by nlinarith [sub_nonneg.2 hp1]
    linarith
  { w := d / 4
    u₁ := (p - d / 2) / 2
    u₂ := 0
    u₃ := d / 4
    u₄ := 0
    v₁ := 0
    v₂ := 0
    v₃ := 0
    v₄ := (1 - p - d / 2) / 2
    hw0 := div_nonneg hd0 (by norm_num)
    hwd := by linarith
    hu₁0 := div_nonneg (sub_nonneg.2 hdp) (by norm_num)
    hu₂0 := le_rfl
    hu₃0 := div_nonneg hd0 (by norm_num)
    hu₄0 := le_rfl
    hv₁0 := le_rfl
    hv₂0 := le_rfl
    hv₃0 := le_rfl
    hv₄0 := div_nonneg (sub_nonneg.2 hdp') (by norm_num)
    hu₁_le := by rw [hpZ]; linarith
    hu₂_le := div_nonneg hd0 (by norm_num)
    hu₃_le := by linarith
    hu₄_le := by rw [hpZ]; linarith
    hv₁_le := by rw [hpZ]; linarith
    hv₂_le := div_nonneg hd0 (by norm_num)
    hv₃_le := by linarith
    hv₄_le := by rw [hpZ]; linarith
    hu_sum0 := by rw [hXZ0]; ring
    hu_sum1 := by rw [hXZ1]; ring
    hv_sum0 := by rw [hYZ0]; ring
    hv_sum1 := by rw [hYZ1]; ring }

/-- **Reduction (`main.tex:338`)**: for any source $\mu$ satisfying `\eqref{eq:probDist}` with
$P(Z = 0) = p$, the general objective `generalL μ d` reduces to `mainResultL p d` for all
$d \in [0, 2p(1-p)]$. -/
theorem generalL_eq_mainResultL_of_isExtremeSource {μ : PMF (Bool × Bool × Bool)} {p d : ℝ}
    (hExt : IsExtremeSource μ p) (hd0 : 0 ≤ d) (hd1 : d ≤ 2 * p * (1 - p)) :
    generalL μ d = mainResultL p d := by
  obtain ⟨_, hpZ, _, hXZ1, hYZ0, _⟩ := (isExtremeSource_iff μ p).1 hExt
  have hp01 := hExt.param_bounds
  have hp0 := hp01.1
  have hp1 := hp01.2
  have hspec := hExt.support_spec
  let P₀ : GeneralFeasibleParams μ d := extremeFeasibleParams hExt hd0 hd1
  have hP₀_val : generalInnerObj μ d P₀ = 1 - d := by
    rw [generalInnerObj_def, hpZ]
    dsimp only [P₀, extremeFeasibleParams]
    have hd_sub : d / 2 - d / 4 = d / 4 := by ring
    rw [hd_sub]
    simp only [perspectiveBinEntropy_zero_right, perspectiveBinEntropy_self, mul_zero, add_zero,
      zero_add]
    have ha : perspectiveBinEntropy (p - d / 2) ((p - d / 2) / 2) = p - d / 2 := by
      by_cases h : p - d / 2 = 0
      · simp [h]
      · rw [perspectiveBinEntropy_def, div_div, mul_comm (2 : ℝ), ← div_div, div_self h, one_div,
          realBinaryEntropyBits_two_inv, mul_one]
    have hb : perspectiveBinEntropy (1 - p - d / 2) ((1 - p - d / 2) / 2) = 1 - p - d / 2 := by
      by_cases h : 1 - p - d / 2 = 0
      · simp [h]
      · rw [perspectiveBinEntropy_def, div_div, mul_comm (2 : ℝ), ← div_div, div_self h, one_div,
          realBinaryEntropyBits_two_inv, mul_one]
    rw [ha, hb]
    ring
  have h_le : ∀ P : GeneralFeasibleParams μ d, generalInnerObj μ d P ≤ 1 - d := fun P ↦ by
    have hu4_0 : P.u₄ = 0 := by
      have hsum := P.hu_sum1
      rw [hXZ1, zero_add] at hsum
      have h1 : P.u₃ ≤ d / 2 - P.w := P.hu₃_le
      have h2 : 0 ≤ P.u₂ := P.hu₂0
      have h3 : 0 ≤ P.u₄ := P.hu₄0
      linarith
    have hv1_0 : P.v₁ = 0 := by
      have hsum := P.hv_sum0
      rw [hYZ0] at hsum
      have h1 : 0 ≤ P.v₁ := P.hv₁0
      have h2 : 0 ≤ P.v₂ := P.hv₂0
      have h3 : 0 ≤ P.v₃ := P.hv₃0
      linarith
    have hv2_0 : P.v₂ = 0 := by
      have hsum := P.hv_sum0
      rw [hYZ0] at hsum
      have h1 : 0 ≤ P.v₁ := P.hv₁0
      have h2 : 0 ≤ P.v₂ := P.hv₂0
      have h3 : 0 ≤ P.v₃ := P.hv₃0
      linarith
    have hv3_0 : P.v₃ = 0 := by
      have hsum := P.hv_sum0
      rw [hYZ0] at hsum
      have h1 : 0 ≤ P.v₁ := P.hv₁0
      have h2 : 0 ≤ P.v₂ := P.hv₂0
      have h3 : 0 ≤ P.v₃ := P.hv₃0
      linarith
    have hu2_0 : P.u₂ = 0 := by
      have hsum := P.hu_sum1
      rw [hXZ1, zero_add] at hsum
      have h1 : P.u₃ ≤ d / 2 - P.w := P.hu₃_le
      have h2 : 0 ≤ P.u₂ := P.hu₂0
      linarith
    have hu3_eq : P.u₃ = d / 2 - P.w := by
      have hsum := P.hu_sum1
      rw [hXZ1, zero_add, hu2_0] at hsum
      linarith
    have h1 : perspectiveBinEntropy (p - d / 2) P.u₁ ≤ p - d / 2 := by
      rw [← hpZ]
      exact perspectiveBinEntropy_le_fst (P.hu₁0.trans P.hu₁_le) P.u₁
    have h4v : perspectiveBinEntropy (1 - p - d / 2) P.v₄ ≤ 1 - p - d / 2 := by
      rw [← hpZ]
      exact perspectiveBinEntropy_le_fst (P.hv₄0.trans P.hv₄_le) P.v₄
    rw [generalInnerObj_def, hpZ, hu2_0, hu3_eq, hu4_0, hv1_0, hv2_0, hv3_0]
    simp only [perspectiveBinEntropy_zero_right, perspectiveBinEntropy_self, mul_zero, add_zero,
      zero_add]
    linarith [h1, h4v]
  have hmax : generalMaxTerm μ d = 1 - d := by
    refine le_antisymm ?_ (hP₀_val ▸ generalInnerObj_le_generalMaxTerm μ d P₀)
    rw [generalMaxTerm_def]
    refine csSup_le ⟨generalInnerObj μ d P₀, ⟨P₀, rfl⟩⟩ ?_
    rintro r ⟨P, rfl⟩
    exact h_le P
  rw [generalL_def, mainResultL_def, hspec.2.2.2, hpZ, hmax]
  have h1 : perspectiveBinEntropy p (d / 2) = p * realBinaryEntropyBits (d / (2 * p)) := by
    rw [perspectiveBinEntropy_def, div_div, mul_comm 2 p]
  have h2 : perspectiveBinEntropy (1 - p) (d / 2) =
      (1 - p) * realBinaryEntropyBits (d / (2 * (1 - p))) := by
    rw [perspectiveBinEntropy_def, div_div, mul_comm 2 (1 - p)]
  rw [h1, h2]
  ring

/-- **Reduction on `L^*` (`main.tex:338`)**: for any source $\mu$ satisfying `\eqref{eq:probDist}`
with $P(Z = 0) = p$, `generalLStar μ = mainResultLStar p`. -/
theorem generalLStar_eq_mainResultLStar_of_isExtremeSource {μ : PMF (Bool × Bool × Bool)} {p : ℝ}
    (hExt : IsExtremeSource μ p) :
    generalLStar μ = mainResultLStar p := by
  have hpZ : (μ.map sourceZ false).toReal = p := ((isExtremeSource_iff μ p).1 hExt).2.1
  rw [generalLStar_def, mainResultLStar_def, hpZ]
  congr 1
  ext r
  constructor
  · rintro ⟨d, hd0, hd1, _, rfl⟩
    exact ⟨d, hd0, hd1, generalL_eq_mainResultL_of_isExtremeSource hExt hd0 hd1⟩
  · rintro ⟨d, hd0, hd1, rfl⟩
    exact ⟨d, hd0, hd1, ⟨extremeFeasibleParams hExt hd0 hd1⟩,
      (generalL_eq_mainResultL_of_isExtremeSource hExt hd0 hd1).symm⟩

private lemma pmfEntropyBase_prod_bool (pX pY : PMF Bool) :
    pmfEntropyBase 2 (PMF.prod pX pY) = pmfEntropyBase 2 pX + pmfEntropyBase 2 pY := by
  have hx1 : (pX true).toReal + (pX false).toReal = 1 := by
    have h1 : pX true + pX false = 1 := by
      simpa [Fintype.sum_bool] using (tsum_fintype pX).symm.trans pX.tsum_coe
    rw [← ENNReal.toReal_add (pX.apply_ne_top _) (pX.apply_ne_top _), h1, ENNReal.toReal_one]
  have hy1 : (pY true).toReal + (pY false).toReal = 1 := by
    have h1 : pY true + pY false = 1 := by
      simpa [Fintype.sum_bool] using (tsum_fintype pY).symm.trans pY.tsum_coe
    rw [← ENNReal.toReal_add (pY.apply_ne_top _) (pY.apply_ne_top _), h1, ENNReal.toReal_one]
  rw [pmfEntropyBase_def, pmfEntropyBase_def, pmfEntropyBase_def, ← add_div]
  congr 1
  rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool,
    Fintype.sum_bool, Fintype.sum_bool]
  simp only [PMF.prod_apply, ENNReal.toReal_mul, Real.negMulLog_mul]
  linear_combination (Real.negMulLog (pX true).toReal + Real.negMulLog (pX false).toReal) * hy1 +
    (Real.negMulLog (pY true).toReal + Real.negMulLog (pY false).toReal) * hx1

/-- **Tightness Case 1 (`main.tex:340`)**: for independent $(X, Y, Z)$
($P(x, z, y) = P_X(x) P_Z(z) P_Y(y)$), the Theorem 2 lower bound reduces to $H_2(X, Y)$
($= H_2(X) + H_2(Y)$), and is tight when $(X, Y)$ are uniform or whenever individual rates
achieve $H_2(X) + H_2(Y)$ (in general, block Shannon prefix-free codes for $\mathbf{X}$ and
$\mathbf{Y}$ separately achieve sum-rate $H_2(X) + H_2(Y) = H_2(X, Y)$). -/
theorem generalMainResult_tight_independent (pX pZ pY : PMF Bool) :
    let μ := mkMarkovSource pZ (fun _ ↦ pX) (fun _ ↦ pY)
    IsAchievableXorSumRate μ (entropyRVBits μ (fun ω ↦ (sourceX ω, sourceY ω))) ∧
      condEntropyRVBits μ sourceX sourceZ + condEntropyRVBits μ sourceY sourceZ +
          generalLStar μ =
        entropyRVBits μ (fun ω ↦ (sourceX ω, sourceY ω)) := by
  intro μ
  have hμ : IsMarkovChainSource μ := isMarkovChainSource_mkMarkovSource pZ _ _
  have hX_map : μ.map sourceX = pX := by
    ext x
    have hcomp : μ.map sourceX = (μ.map (fun ω ↦ (sourceX ω, sourceZ ω))).map Prod.fst := by
      rw [PMF.map_comp]; rfl
    rw [hcomp, PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single x]
    · simp_rw [Fintype.sum_bool, μ, mkMarkovSource_map_sourceX_sourceZ]
      have h1 : pZ true * pX x + pZ false * pX x = (pZ true + pZ false) * pX x := by ring
      have hZ1 : pZ true + pZ false = 1 := by
        simpa [Fintype.sum_bool] using (tsum_fintype pZ).symm.trans pZ.tsum_coe
      simp only [↓reduceIte]
      rw [h1, hZ1, one_mul]
    · intro x' _ hx'
      refine Finset.sum_eq_zero fun z _ ↦ ?_
      simp [hx'.symm]
    · intro hx; exact False.elim (hx (Finset.mem_univ _))
  have hY_map : μ.map sourceY = pY := by
    ext y
    have hcomp : μ.map sourceY = (μ.map (fun ω ↦ (sourceY ω, sourceZ ω))).map Prod.fst := by
      rw [PMF.map_comp]; rfl
    rw [hcomp, PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single y]
    · simp_rw [Fintype.sum_bool, μ, mkMarkovSource_map_sourceY_sourceZ]
      have h1 : pZ true * pY y + pZ false * pY y = (pZ true + pZ false) * pY y := by ring
      have hZ1 : pZ true + pZ false = 1 := by
        simpa [Fintype.sum_bool] using (tsum_fintype pZ).symm.trans pZ.tsum_coe
      simp only [↓reduceIte]
      rw [h1, hZ1, one_mul]
    · intro y' _ hy'
      refine Finset.sum_eq_zero fun z _ ↦ ?_
      simp [hy'.symm]
    · intro hy; exact False.elim (hy (Finset.mem_univ _))
  have hXY_map : μ.map (fun ω ↦ (sourceX ω, sourceY ω)) = PMF.prod pX pY := by
    ext ⟨x, y⟩
    rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
    have h1 : ∀ x' : Bool, (∑ zy : Bool × Bool,
        if (x, y) = (sourceX (x', zy), sourceY (x', zy)) then μ (x', zy) else 0) =
        if x = x' then (pZ false * pX x' * pY y + pZ true * pX x' * pY y) else 0 := fun x' ↦ by
      rw [Fintype.sum_prod_type]
      by_cases hx : x = x'
      · subst hx
        rw [Fintype.sum_bool]
        have hs : ∀ z : Bool, (∑ b : Bool, if (x, y) = (sourceX (x, z, b), sourceY (x, z, b))
            then μ (x, z, b) else 0) = pZ z * pX x * pY y := fun z ↦ by
          rw [Finset.sum_eq_single y]
          · simp [μ, mkMarkovSource_apply]
          · intro b _ hb; simp [hb.symm]
          · intro hb; exact False.elim (hb (Finset.mem_univ _))
        rw [hs false, hs true]
        simp only [↓reduceIte]
        ring
      · simp only [hx, ↓reduceIte]
        refine Finset.sum_eq_zero fun z _ ↦ Finset.sum_eq_zero fun b _ ↦ ?_
        simp [hx]
    have h2 : ∑ x' : Bool, (if x = x' then (pZ false * pX x' * pY y + pZ true * pX x' * pY y)
        else 0) = pZ false * pX x * pY y + pZ true * pX x * pY y := by
      rw [Finset.sum_eq_single x]
      · simp
      · intro x' _ hx'; simp [hx'.symm]
      · intro hx; exact False.elim (hx (Finset.mem_univ _))
    have hZ1 : pZ false + pZ true = 1 := by
      simpa [Fintype.sum_bool, add_comm] using (tsum_fintype pZ).symm.trans pZ.tsum_coe
    trans pZ false * pX x * pY y + pZ true * pX x * pY y
    · convert (Finset.sum_congr rfl fun x' _ ↦ h1 x').trans h2
    · rw [show pZ false * pX x * pY y + pZ true * pX x * pY y =
          (pZ false + pZ true) * (pX x * pY y) by ring, hZ1, one_mul]
      simp [PMF.prod_apply]
  have hHXY_eq : entropyRVBits μ (fun ω ↦ (sourceX ω, sourceY ω)) =
      pmfEntropyBase 2 pX + pmfEntropyBase 2 pY := by
    rw [entropyRVBits_eq_pmfEntropyBase_two, hXY_map]
    exact pmfEntropyBase_prod_bool pX pY
  have hHX_cond : condEntropyRVBits μ sourceX sourceZ = pmfEntropyBase 2 pX := by
    have hXZ_map : μ.map (fun ω ↦ (sourceX ω, sourceZ ω)) = PMF.prod pX pZ := by
      ext ⟨x, z⟩
      dsimp only [μ]
      rw [mkMarkovSource_map_sourceX_sourceZ, PMF.prod_apply, mul_comm]
    have hprod := pmfEntropyBase_prod_bool pX pZ
    rw [condEntropyRVBits_eq_sub, entropyRVBits_eq_pmfEntropyBase_two,
      entropyRVBits_eq_pmfEntropyBase_two, hXZ_map]
    have hZ_eq : μ.map sourceZ = pZ := by dsimp only [μ]; rw [mkMarkovSource_map_sourceZ]
    rw [hZ_eq]
    exact (congrArg (· - pmfEntropyBase 2 pZ) hprod).trans (add_sub_cancel_right _ _)
  have hHY_cond : condEntropyRVBits μ sourceY sourceZ = pmfEntropyBase 2 pY := by
    have hYZ_map : μ.map (fun ω ↦ (sourceY ω, sourceZ ω)) = PMF.prod pY pZ := by
      ext ⟨y, z⟩
      dsimp only [μ]
      rw [mkMarkovSource_map_sourceY_sourceZ, PMF.prod_apply, mul_comm]
    have hprod := pmfEntropyBase_prod_bool pY pZ
    rw [condEntropyRVBits_eq_sub, entropyRVBits_eq_pmfEntropyBase_two,
      entropyRVBits_eq_pmfEntropyBase_two, hYZ_map]
    have hZ_eq : μ.map sourceZ = pZ := by dsimp only [μ]; rw [mkMarkovSource_map_sourceZ]
    rw [hZ_eq]
    exact (congrArg (· - pmfEntropyBase 2 pZ) hprod).trans (add_sub_cancel_right _ _)
  have hud_singleton : ∀ {k : ℕ} (hk : 0 < k), Subsingleton (Fin k) →
      IsUniquelyDecodableCode (fun _ : Fin k ↦ [false]) := by
    intro k hk hsub
    refine ⟨fun a b _ ↦ Subsingleton.elim a b, ?_⟩
    have hrng : Set.range (fun _ : Fin k ↦ [false]) = {[false]} := by
      ext w
      simp only [Set.mem_range, Set.mem_singleton_iff]
      exact ⟨fun ⟨_, h⟩ ↦ h.symm, fun h ↦ ⟨⟨0, hk⟩, h.symm⟩⟩
    rw [hrng]
    have hpref : IsPrefixFree ({[false]} : Set (List Bool)) := by
      rintro _ rfl _ rfl ⟨t, ht⟩
      have hl := congrArg List.length ht
      simp only [List.length_singleton, List.length_append] at hl
      have ht0 : t = [] := List.length_eq_zero_iff.1 (by omega)
      subst ht0
      simp
    exact hpref.isUniquelyDecodable (by simp)
  have hach : IsAchievableXorSumRate μ (entropyRVBits μ (fun ω ↦ (sourceX ω, sourceY ω))) := by
    classical
    rw [isAchievableXorSumRate_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (2 / ε)
    refine ⟨max N 1, fun n hn ↦ ?_⟩
    have hn_pos : 1 ≤ n := le_trans (le_max_right N 1) hn
    have hn_real : (0 : ℝ) < n := Nat.cast_pos.2 hn_pos
    have hN_lt : 2 / ε < n := lt_of_lt_of_le hN (by exact_mod_cast le_trans (le_max_left N 1) hn)
    have h2_lt : (2 : ℝ) < (n : ℝ) * ε := (div_lt_iff₀ hε).1 hN_lt
    let pXn := PMF.pi fun _ : Fin n ↦ pX
    let pYn := PMF.pi fun _ : Fin n ↦ pY
    obtain ⟨cX, hpfX, _, _, hhiX⟩ :=
      exists_isPrefixFreeCode_restrictSupport_shannon_bounds (A := Bool) (by simp) pXn
    obtain ⟨cY, hpfY, _, _, hhiY⟩ :=
      exists_isPrefixFreeCode_restrictSupport_shannon_bounds (A := Bool) (by simp) pYn
    let eX : pXn.support ≃ Fin (Fintype.card pXn.support) := Fintype.equivFin _
    let eY : pYn.support ≃ Fin (Fintype.card pYn.support) := Fintype.equivFin _
    have hL₁_pos : 0 < Fintype.card pXn.support :=
      Fintype.card_pos_iff.2 (Nonempty.coe_sort pXn.support_nonempty)
    have hL₂_pos : 0 < Fintype.card pYn.support :=
      Fintype.card_pos_iff.2 (Nonempty.coe_sort pYn.support_nonempty)
    obtain ⟨x₀, hx₀⟩ := pXn.support_nonempty
    obtain ⟨y₀, hy₀⟩ := pYn.support_nonempty
    let codeX : Fin (Fintype.card pXn.support) → List Bool := cX ∘ eX.symm
    let codeY : Fin (Fintype.card pYn.support) → List Bool := cY ∘ eY.symm
    have hpf_codeX : IsPrefixFreeCode codeX := hpfX.comp_equiv eX.symm
    have hpf_codeY : IsPrefixFreeCode codeY := hpfY.comp_equiv eY.symm
    let c₀X : Fin (Fintype.card pXn.support) → List Bool :=
      if h : Nontrivial (Fin (Fintype.card pXn.support)) then codeX else fun _ ↦ [false]
    let c₀Y : Fin (Fintype.card pYn.support) → List Bool :=
      if h : Nontrivial (Fin (Fintype.card pYn.support)) then codeY else fun _ ↦ [false]
    have hudX : IsUniquelyDecodableCode c₀X := by
      by_cases hnt : Nontrivial (Fin (Fintype.card pXn.support))
      · simp only [c₀X, hnt, ↓reduceDIte]; exact hpf_codeX.isUniquelyDecodableCode
      · simp only [c₀X, hnt, ↓reduceDIte]
        exact hud_singleton hL₁_pos (not_nontrivial_iff_subsingleton.1 hnt)
    have hudY : IsUniquelyDecodableCode c₀Y := by
      by_cases hnt : Nontrivial (Fin (Fintype.card pYn.support))
      · simp only [c₀Y, hnt, ↓reduceDIte]; exact hpf_codeY.isUniquelyDecodableCode
      · simp only [c₀Y, hnt, ↓reduceDIte]
        exact hud_singleton hL₂_pos (not_nontrivial_iff_subsingleton.1 hnt)
    let m₁ : (Fin n → Bool) → (Fin n → Bool) → Fin (Fintype.card pXn.support) :=
      fun x _ ↦ if hx : x ∈ pXn.support then eX ⟨x, hx⟩ else eX ⟨x₀, hx₀⟩
    let m₂ : (Fin n → Bool) → (Fin n → Bool) → Fin (Fintype.card pYn.support) :=
      fun y _ ↦ if hy : y ∈ pYn.support then eY ⟨y, hy⟩ else eY ⟨y₀, hy₀⟩
    let S : XorCodingScheme Bool n :=
      { L₁ := Fintype.card pXn.support
        hL₁ := hL₁_pos
        L₂ := Fintype.card pYn.support
        hL₂ := hL₂_pos
        msg₁ := m₁
        msg₂ := m₂
        code₁ := c₀X
        hcode₁ := hudX
        code₂ := c₀Y
        hcode₂ := hudY
        dec := fun a b ↦ vecXor (eX.symm a).1 (eY.symm b).1 }
    refine ⟨S, ?_, ?_⟩
    · rw [isZeroErrorXorScheme_iff]
      intro ω hω
      have hx_mem : blockX ω ∈ pXn.support := by
        rw [support_blockSourcePMF] at hω
        dsimp only [pXn]
        rw [PMF.support_pi]
        intro i _
        rw [← hX_map, PMF.mem_support_map_iff]
        exact ⟨ω i, hω i (Set.mem_univ i), rfl⟩
      have hy_mem : blockY ω ∈ pYn.support := by
        rw [support_blockSourcePMF] at hω
        dsimp only [pYn]
        rw [PMF.support_pi]
        intro i _
        rw [← hY_map, PMF.mem_support_map_iff]
        exact ⟨ω i, hω i (Set.mem_univ i), rfl⟩
      simp only [S, XorCodingScheme.rv₁_apply, XorCodingScheme.rv₂_apply, m₁, m₂,
        hx_mem, hy_mem, ↓reduceDIte, Equiv.symm_apply_apply]
      rfl
    · have hmapX : (blockSourcePMF μ n).map S.rv₁ =
          pXn.restrictSupport.map eX := by
        ext a
        have hbx : (blockSourcePMF μ n).map blockX = pXn := by
          change (blockSourcePMF μ n).map (fun ω (i : Fin n) ↦ sourceX (ω i)) = _
          rw [blockSourcePMF_map_pi, hX_map]
        have hcomp : (blockSourcePMF μ n).map S.rv₁ =
            ((blockSourcePMF μ n).map blockX).map
              (fun x ↦ if hx : x ∈ pXn.support then eX ⟨x, hx⟩ else eX ⟨x₀, hx₀⟩) := by
          rw [PMF.map_comp]
          rfl
        rw [hcomp, hbx, PMF.map_apply, PMF.map_apply, tsum_fintype, tsum_fintype]
        let s : Finset (Fin n → Bool) := pXn.support.toFinset
        symm
        calc
          _ = ∑ x ∈ s, if a = (if hx : x ∈ pXn.support then eX ⟨x, hx⟩ else eX ⟨x₀, hx₀⟩) then
                pXn x else 0 := by
              rw [← Finset.sum_coe_sort s]
              let es : pXn.support ≃ ↥s :=
                { toFun := fun x ↦ ⟨x.1, Set.mem_toFinset.2 x.2⟩
                  invFun := fun x ↦ ⟨x.1, Set.mem_toFinset.1 x.2⟩
                  left_inv := fun _ ↦ rfl
                  right_inv := fun _ ↦ rfl }
              rw [← es.sum_comp]
              refine Finset.sum_congr rfl fun x _ ↦ ?_
              simp [es, x.2]
          _ = ∑ x ∈ @Finset.univ (Fin n → Bool) Pi.instFintype,
                if a = (if hx : x ∈ pXn.support then eX ⟨x, hx⟩ else eX ⟨x₀, hx₀⟩) then
                  pXn x else 0 := by
              refine Finset.sum_subset (Finset.subset_univ s) fun x _ hns ↦ ?_
              have hx0 : pXn x = 0 := by simpa [s] using hns
              simp [hx0]
          _ = _ := by
              congr 1
              funext x
              split_ifs <;> rfl
      have hmapY : (blockSourcePMF μ n).map S.rv₂ =
          pYn.restrictSupport.map eY := by
        ext b
        have hby : (blockSourcePMF μ n).map blockY = pYn := by
          change (blockSourcePMF μ n).map (fun ω (i : Fin n) ↦ sourceY (ω i)) = _
          rw [blockSourcePMF_map_pi, hY_map]
        have hcomp : (blockSourcePMF μ n).map S.rv₂ =
            ((blockSourcePMF μ n).map blockY).map
              (fun y ↦ if hy : y ∈ pYn.support then eY ⟨y, hy⟩ else eY ⟨y₀, hy₀⟩) := by
          rw [PMF.map_comp]
          rfl
        rw [hcomp, hby, PMF.map_apply, PMF.map_apply, tsum_fintype, tsum_fintype]
        let s : Finset (Fin n → Bool) := pYn.support.toFinset
        symm
        calc
          _ = ∑ y ∈ s, if b = (if hy : y ∈ pYn.support then eY ⟨y, hy⟩ else eY ⟨y₀, hy₀⟩) then
                pYn y else 0 := by
              rw [← Finset.sum_coe_sort s]
              let es : pYn.support ≃ ↥s :=
                { toFun := fun y ↦ ⟨y.1, Set.mem_toFinset.2 y.2⟩
                  invFun := fun y ↦ ⟨y.1, Set.mem_toFinset.1 y.2⟩
                  left_inv := fun _ ↦ rfl
                  right_inv := fun _ ↦ rfl }
              rw [← es.sum_comp]
              refine Finset.sum_congr rfl fun y _ ↦ ?_
              simp [es, y.2]
          _ = ∑ y ∈ @Finset.univ (Fin n → Bool) Pi.instFintype,
                if b = (if hy : y ∈ pYn.support then eY ⟨y, hy⟩ else eY ⟨y₀, hy₀⟩) then
                  pYn y else 0 := by
              refine Finset.sum_subset (Finset.subset_univ s) fun y _ hns ↦ ?_
              have hy0 : pYn y = 0 := by simpa [s] using hns
              simp [hy0]
          _ = _ := by
              congr 1
              funext y
              split_ifs <;> rfl
      have hexpX : expectedCodeLength ((blockSourcePMF μ n).map S.rv₁)
          (fun m ↦ (S.code₁ m).length) ≤ (n : ℝ) * pmfEntropyBase 2 pX + 1 := by
        rw [hmapX]
        change expectedCodeLength (pXn.restrictSupport.map eX) (fun m ↦ (c₀X m).length) ≤ _
        by_cases hnt : Nontrivial (Fin (Fintype.card pXn.support))
        · have hc : c₀X = codeX := by simp only [c₀X, hnt, ↓reduceDIte]
          rw [hc]
          have heq_len : expectedCodeLength (pXn.restrictSupport.map eX)
              (fun m ↦ (codeX m).length) =
              expectedCodeLength pXn.restrictSupport (fun x ↦ (cX x).length) := by
            rw [expectedCodeLength_def, expectedCodeLength_def]
            rw [← eX.sum_comp]
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            have hp : (pXn.restrictSupport.map eX) (eX x) = pXn.restrictSupport x := by
              rw [PMF.map_apply, tsum_eq_single x]
              · simp
              · intro x' hx'; simp [eX.injective.ne hx'.symm]
            simp only [hp, codeX, Function.comp_apply, Equiv.symm_apply_apply]
          rw [heq_len]
          have hpi : pmfEntropyBase 2 pXn = (n : ℝ) * pmfEntropyBase 2 pX :=
            pmfEntropyBase_pi_const 2 n pX
          have hhi' := hhiX
          simp only [Fintype.card_bool] at hhi'
          linarith
        · have hc : c₀X = fun _ ↦ [false] := by simp only [c₀X, hnt, ↓reduceDIte]
          rw [hc]
          have hconst : (fun m : Fin (Fintype.card pXn.support) ↦ ([false] : List Bool).length) =
              fun _ ↦ 1 := rfl
          rw [hconst, expectedCodeLength_const]
          have hnn : 0 ≤ (n : ℝ) * pmfEntropyBase 2 pX :=
            mul_nonneg (Nat.cast_nonneg n) (pmfEntropyBase_nonneg 2 pX)
          push_cast
          linarith
      have hexpY : expectedCodeLength ((blockSourcePMF μ n).map S.rv₂)
          (fun m ↦ (S.code₂ m).length) ≤ (n : ℝ) * pmfEntropyBase 2 pY + 1 := by
        rw [hmapY]
        change expectedCodeLength (pYn.restrictSupport.map eY) (fun m ↦ (c₀Y m).length) ≤ _
        by_cases hnt : Nontrivial (Fin (Fintype.card pYn.support))
        · have hc : c₀Y = codeY := by simp only [c₀Y, hnt, ↓reduceDIte]
          rw [hc]
          have heq_len : expectedCodeLength (pYn.restrictSupport.map eY)
              (fun m ↦ (codeY m).length) =
              expectedCodeLength pYn.restrictSupport (fun y ↦ (cY y).length) := by
            rw [expectedCodeLength_def, expectedCodeLength_def]
            rw [← eY.sum_comp]
            refine Finset.sum_congr rfl fun y _ ↦ ?_
            have hp : (pYn.restrictSupport.map eY) (eY y) = pYn.restrictSupport y := by
              rw [PMF.map_apply, tsum_eq_single y]
              · simp
              · intro y' hy'; simp [eY.injective.ne hy'.symm]
            simp only [hp, codeY, Function.comp_apply, Equiv.symm_apply_apply]
          rw [heq_len]
          have hpi : pmfEntropyBase 2 pYn = (n : ℝ) * pmfEntropyBase 2 pY :=
            pmfEntropyBase_pi_const 2 n pY
          have hhi' := hhiY
          simp only [Fintype.card_bool] at hhi'
          linarith
        · have hc : c₀Y = fun _ ↦ [false] := by simp only [c₀Y, hnt, ↓reduceDIte]
          rw [hc]
          have hconst : (fun m : Fin (Fintype.card pYn.support) ↦ ([false] : List Bool).length) =
              fun _ ↦ 1 := rfl
          rw [hconst, expectedCodeLength_const]
          have hnn : 0 ≤ (n : ℝ) * pmfEntropyBase 2 pY :=
            mul_nonneg (Nat.cast_nonneg n) (pmfEntropyBase_nonneg 2 pY)
          push_cast
          linarith
      rw [expectedSchemeLength_def, hHXY_eq]
      change expectedCodeLength ((blockSourcePMF μ n).map S.rv₁) (fun m ↦ (S.code₁ m).length) +
          expectedCodeLength ((blockSourcePMF μ n).map S.rv₂) (fun m ↦ (S.code₂ m).length) ≤ _
      linarith
  have hlb := generalMainResult_lower_bound hμ hach
  have hub : entropyRVBits μ (fun ω ↦ (sourceX ω, sourceY ω)) ≤
      condEntropyRVBits μ sourceX sourceZ + condEntropyRVBits μ sourceY sourceZ +
        generalLStar μ := by
    have hp0 : 0 ≤ (μ.map sourceZ false).toReal := ENNReal.toReal_nonneg
    have hp1 : (μ.map sourceZ false).toReal ≤ 1 := map_sourceZ_false_le_one μ
    let d := 2 * (μ.map sourceZ false).toReal * (1 - (μ.map sourceZ false).toReal)
    have hd' : d / 2 = (μ.map sourceZ false).toReal * (1 - (μ.map sourceZ false).toReal) := by
      dsimp only [d]; ring
    let p := (μ.map sourceZ false).toReal
    let pX0 := (pX false).toReal
    let pY0 := (pY false).toReal
    have hpX0_nn : 0 ≤ pX0 := ENNReal.toReal_nonneg
    have hpX0_le : pX0 ≤ 1 := by
      have h1 : pX false + pX true = 1 := by
        simpa [Fintype.sum_bool, add_comm] using (tsum_fintype pX).symm.trans pX.tsum_coe
      have hsum : (pX false).toReal + (pX true).toReal = 1 := by
        rw [← ENNReal.toReal_add (pX.apply_ne_top _) (pX.apply_ne_top _), h1, ENNReal.toReal_one]
      change (pX false).toReal ≤ 1
      linarith [ENNReal.toReal_nonneg (a := pX true)]
    have hpY0_nn : 0 ≤ pY0 := ENNReal.toReal_nonneg
    have hpY0_le : pY0 ≤ 1 := by
      have h1 : pY false + pY true = 1 := by
        simpa [Fintype.sum_bool, add_comm] using (tsum_fintype pY).symm.trans pY.tsum_coe
      have hsum : (pY false).toReal + (pY true).toReal = 1 := by
        rw [← ENNReal.toReal_add (pY.apply_ne_top _) (pY.apply_ne_top _), h1, ENNReal.toReal_one]
      change (pY false).toReal ≤ 1
      linarith [ENNReal.toReal_nonneg (a := pY true)]
    have hZ_val : p = (pZ false).toReal := by
      dsimp only [p, μ]; rw [mkMarkovSource_map_sourceZ]
    have hXZ0 : (μ.map (fun ω ↦ (sourceX ω, sourceZ ω)) (false, false)).toReal = p * pX0 := by
      dsimp only [μ]; rw [mkMarkovSource_map_sourceX_sourceZ, ENNReal.toReal_mul, hZ_val]
    have hXZ1 : (μ.map (fun ω ↦ (sourceX ω, sourceZ ω)) (false, true)).toReal =
        (1 - p) * pX0 := by
      have hz1 : (pZ true).toReal = 1 - p := by
        rw [← mkMarkovSource_map_sourceZ pZ (fun _ ↦ pX) (fun _ ↦ pY)]
        exact map_sourceZ_true_eq μ
      dsimp only [μ]; rw [mkMarkovSource_map_sourceX_sourceZ, ENNReal.toReal_mul, hz1]
    have hYZ0 : (μ.map (fun ω ↦ (sourceY ω, sourceZ ω)) (false, false)).toReal = p * pY0 := by
      dsimp only [μ]; rw [mkMarkovSource_map_sourceY_sourceZ, ENNReal.toReal_mul, hZ_val]
    have hYZ1 : (μ.map (fun ω ↦ (sourceY ω, sourceZ ω)) (false, true)).toReal =
        (1 - p) * pY0 := by
      have hz1 : (pZ true).toReal = 1 - p := by
        rw [← mkMarkovSource_map_sourceZ pZ (fun _ ↦ pX) (fun _ ↦ pY)]
        exact map_sourceZ_true_eq μ
      dsimp only [μ]; rw [mkMarkovSource_map_sourceY_sourceZ, ENNReal.toReal_mul, hz1]
    let Pind : GeneralFeasibleParams μ d :=
      { w := p * (1 - p)
        u₁ := p * p * pX0
        u₂ := p * (1 - p) * pX0
        u₃ := 0
        u₄ := (1 - p) * (1 - p) * pX0
        v₁ := p * p * pY0
        v₂ := p * (1 - p) * pY0
        v₃ := 0
        v₄ := (1 - p) * (1 - p) * pY0
        hw0 := mul_nonneg hp0 (sub_nonneg.2 hp1)
        hwd := by rw [hd']
        hu₁0 := mul_nonneg (mul_nonneg hp0 hp0) hpX0_nn
        hu₂0 := mul_nonneg (mul_nonneg hp0 (sub_nonneg.2 hp1)) hpX0_nn
        hu₃0 := le_rfl
        hu₄0 := mul_nonneg (mul_nonneg (sub_nonneg.2 hp1) (sub_nonneg.2 hp1)) hpX0_nn
        hv₁0 := mul_nonneg (mul_nonneg hp0 hp0) hpY0_nn
        hv₂0 := mul_nonneg (mul_nonneg hp0 (sub_nonneg.2 hp1)) hpY0_nn
        hv₃0 := le_rfl
        hv₄0 := mul_nonneg (mul_nonneg (sub_nonneg.2 hp1) (sub_nonneg.2 hp1)) hpY0_nn
        hu₁_le := by
          change p * p * pX0 ≤ p - d / 2
          rw [hd']
          have h : p - p * (1 - p) = p * p := by ring
          rw [h]
          exact mul_le_of_le_one_right (mul_nonneg hp0 hp0) hpX0_le
        hu₂_le := mul_le_of_le_one_right (mul_nonneg hp0 (sub_nonneg.2 hp1)) hpX0_le
        hu₃_le := by rw [hd', sub_self]
        hu₄_le := by
          change (1 - p) * (1 - p) * pX0 ≤ 1 - p - d / 2
          rw [hd']
          have h : 1 - p - p * (1 - p) = (1 - p) * (1 - p) := by ring
          rw [h]
          exact mul_le_of_le_one_right (mul_nonneg (sub_nonneg.2 hp1) (sub_nonneg.2 hp1)) hpX0_le
        hv₁_le := by
          change p * p * pY0 ≤ p - d / 2
          rw [hd']
          have h : p - p * (1 - p) = p * p := by ring
          rw [h]
          exact mul_le_of_le_one_right (mul_nonneg hp0 hp0) hpY0_le
        hv₂_le := mul_le_of_le_one_right (mul_nonneg hp0 (sub_nonneg.2 hp1)) hpY0_le
        hv₃_le := by rw [hd', sub_self]
        hv₄_le := by
          change (1 - p) * (1 - p) * pY0 ≤ 1 - p - d / 2
          rw [hd']
          have h : 1 - p - p * (1 - p) = (1 - p) * (1 - p) := by ring
          rw [h]
          exact mul_le_of_le_one_right (mul_nonneg (sub_nonneg.2 hp1) (sub_nonneg.2 hp1)) hpY0_le
        hu_sum0 := by rw [hXZ0]; ring
        hu_sum1 := by rw [hXZ1, hd']; ring
        hv_sum0 := by rw [hYZ0]; ring
        hv_sum1 := by rw [hYZ1, hd']; ring }
    have hd_max : generalLStar μ ≤ generalL μ d :=
      generalLStar_le μ (mul_nonneg (mul_nonneg (by norm_num) hp0) (sub_nonneg.2 hp1)) le_rfl ⟨Pind⟩
    have hPind_val : generalInnerObj μ d Pind =
        pmfEntropyBase 2 pX + pmfEntropyBase 2 pY := by
      rw [generalInnerObj_def]
      dsimp only [Pind]
      change perspectiveBinEntropy (p - d / 2) (p * p * pX0) +
          perspectiveBinEntropy (1 - p - d / 2) ((1 - p) * (1 - p) * pX0) +
          2 * perspectiveBinEntropy (p * (1 - p)) (p * (1 - p) * pX0) +
          2 * perspectiveBinEntropy (d / 2 - p * (1 - p)) 0 +
          (perspectiveBinEntropy (p - d / 2) (p * p * pY0) +
            perspectiveBinEntropy (1 - p - d / 2) ((1 - p) * (1 - p) * pY0) +
            2 * perspectiveBinEntropy (p * (1 - p)) (p * (1 - p) * pY0) +
            2 * perspectiveBinEntropy (d / 2 - p * (1 - p)) 0) = _
      rw [hd', show p - p * (1 - p) = p * p by ring,
        show 1 - p - p * (1 - p) = (1 - p) * (1 - p) by ring, sub_self,
        perspectiveBinEntropy_zero_right, mul_zero, add_zero]
      have hX_ent : pmfEntropyBase 2 pX = realBinaryEntropyBits pX0 := pmfEntropyBase_two_bool pX
      have hY_ent : pmfEntropyBase 2 pY = realBinaryEntropyBits pY0 := pmfEntropyBase_two_bool pY
      have hp_sum : p * p + (1 - p) * (1 - p) + 2 * (p * (1 - p)) = 1 := by ring
      have hmul_pX : perspectiveBinEntropy (p * p) (p * p * pX0) +
          perspectiveBinEntropy ((1 - p) * (1 - p)) ((1 - p) * (1 - p) * pX0) +
          2 * perspectiveBinEntropy (p * (1 - p)) (p * (1 - p) * pX0) =
          realBinaryEntropyBits pX0 := by
        rw [perspectiveBinEntropy_def, perspectiveBinEntropy_def, perspectiveBinEntropy_def]
        by_cases hp0' : p = 0
        · simp [hp0']
        · by_cases hp1' : 1 - p = 0
          · have : p = 1 := by linarith
            simp [this]
          · rw [mul_div_cancel_left₀ pX0 (mul_ne_zero hp0' hp0'),
              mul_div_cancel_left₀ pX0 (mul_ne_zero hp1' hp1'),
              mul_div_cancel_left₀ pX0 (mul_ne_zero hp0' hp1')]
            linear_combination (realBinaryEntropyBits pX0) * hp_sum
      have hmul_pY : perspectiveBinEntropy (p * p) (p * p * pY0) +
          perspectiveBinEntropy ((1 - p) * (1 - p)) ((1 - p) * (1 - p) * pY0) +
          2 * perspectiveBinEntropy (p * (1 - p)) (p * (1 - p) * pY0) =
          realBinaryEntropyBits pY0 := by
        rw [perspectiveBinEntropy_def, perspectiveBinEntropy_def, perspectiveBinEntropy_def]
        by_cases hp0' : p = 0
        · simp [hp0']
        · by_cases hp1' : 1 - p = 0
          · have : p = 1 := by linarith
            simp [this]
          · rw [mul_div_cancel_left₀ pY0 (mul_ne_zero hp0' hp0'),
              mul_div_cancel_left₀ pY0 (mul_ne_zero hp1' hp1'),
              mul_div_cancel_left₀ pY0 (mul_ne_zero hp0' hp1')]
            linear_combination (realBinaryEntropyBits pY0) * hp_sum
      rw [hX_ent, hY_ent]
      linarith
    have hmax_ge := hPind_val ▸ generalInnerObj_le_generalMaxTerm μ d Pind
    have hZ_ent : entropyRVBits μ sourceZ = realBinaryEntropyBits p := by
      rw [entropyRVBits_bool]
    have h_ent_all : pmfEntropyBase 2 μ =
        pmfEntropyBase 2 pX + pmfEntropyBase 2 pY + realBinaryEntropyBits p := by
      have h := hμ.entropy_triple_eq
      rw [hHX_cond, hHY_cond, hZ_ent] at h
      exact h
    have hpersp : perspectiveBinEntropy p (d / 2) + perspectiveBinEntropy (1 - p) (d / 2) =
        realBinaryEntropyBits p := by
      rw [hd', perspectiveBinEntropy_def, perspectiveBinEntropy_def]
      have h := mul_realBinaryEntropyBits_div_add_eq_self p
      convert h using 2
    have hL_le : generalL μ d ≤ 0 := by
      rw [generalL_def]
      change pmfEntropyBase 2 μ -
          (perspectiveBinEntropy p (d / 2) + perspectiveBinEntropy (1 - p) (d / 2)) -
          generalMaxTerm μ d ≤ 0
      rw [h_ent_all, hpersp]
      linarith
    have hLStar_le : generalLStar μ ≤ 0 := hd_max.trans hL_le
    have hLStar_ge : 0 ≤ generalLStar μ := by
      rw [generalLStar_def]
      refine le_csInf ⟨generalL μ d, d,
        mul_nonneg (mul_nonneg (by norm_num) hp0) (sub_nonneg.2 hp1), le_rfl, ⟨Pind⟩, rfl⟩ ?_
      rintro r ⟨d₀, hd₀_nn, hd₀_le, ⟨P⟩, rfl⟩
      have hd₀'_nn : 0 ≤ d₀ / 2 := div_nonneg hd₀_nn (by norm_num)
      have hd₀'_le_p : d₀ / 2 ≤ p := by
        have h : d₀ / 2 ≤ p * (1 - p) := by linarith
        exact h.trans (mul_le_of_le_one_right hp0 (sub_le_self 1 hp0))
      have hd₀'_le_pbar : d₀ / 2 ≤ 1 - p := by
        have h : d₀ / 2 ≤ p * (1 - p) := by linarith
        exact h.trans (mul_le_of_le_one_left (sub_nonneg.2 hp1) hp1)
      have hpersp_le : perspectiveBinEntropy p (d₀ / 2) +
          perspectiveBinEntropy (1 - p) (d₀ / 2) ≤ realBinaryEntropyBits p := by
        rw [perspectiveBinEntropy_def, perspectiveBinEntropy_def]
        exact mul_realBinaryEntropyBits_div_add_le hd₀'_nn hd₀'_le_p hd₀'_le_pbar
      have hmax_le : generalMaxTerm μ d₀ ≤ pmfEntropyBase 2 pX + pmfEntropyBase 2 pY := by
        rw [generalMaxTerm_def]
        refine csSup_le ⟨generalInnerObj μ d₀ P, P, rfl⟩ ?_
        rintro q ⟨Q, rfl⟩
        have hdw_nn : 0 ≤ d₀ / 2 - Q.w := sub_nonneg.2 Q.hwd
        have hu12 : perspectiveBinEntropy (p - d₀ / 2) Q.u₁ + perspectiveBinEntropy Q.w Q.u₂ ≤
            perspectiveBinEntropy (p - d₀ / 2 + Q.w) (Q.u₁ + Q.u₂) :=
          perspectiveBinEntropy_add_le Q.hu₁0 Q.hu₁_le Q.hu₂0 Q.hu₂_le
        have hu123 : perspectiveBinEntropy (p - d₀ / 2 + Q.w) (Q.u₁ + Q.u₂) +
            perspectiveBinEntropy (d₀ / 2 - Q.w) Q.u₃ ≤
            perspectiveBinEntropy p (Q.u₁ + Q.u₂ + Q.u₃) := by
          have h := perspectiveBinEntropy_add_le (add_nonneg Q.hu₁0 Q.hu₂0)
            (add_le_add Q.hu₁_le Q.hu₂_le) Q.hu₃0 Q.hu₃_le
          rwa [show p - d₀ / 2 + Q.w + (d₀ / 2 - Q.w) = p by ring] at h
        have hu23' : perspectiveBinEntropy Q.w Q.u₂ +
            perspectiveBinEntropy (d₀ / 2 - Q.w) Q.u₃ ≤
            perspectiveBinEntropy (d₀ / 2) (Q.u₂ + (d₀ / 2 - Q.w - Q.u₃)) := by
          rw [← perspectiveBinEntropy_sub_self (d₀ / 2 - Q.w) Q.u₃]
          have h := perspectiveBinEntropy_add_le Q.hu₂0 Q.hu₂_le (sub_nonneg.2 Q.hu₃_le)
            (sub_le_self _ Q.hu₃0)
          rwa [show Q.w + (d₀ / 2 - Q.w) = d₀ / 2 by ring] at h
        have hu234 : perspectiveBinEntropy (d₀ / 2) (Q.u₂ + (d₀ / 2 - Q.w - Q.u₃)) +
            perspectiveBinEntropy (1 - p - d₀ / 2) Q.u₄ ≤
            perspectiveBinEntropy (1 - p) (Q.u₂ + (d₀ / 2 - Q.w - Q.u₃) + Q.u₄) := by
          have hu23_le : Q.u₂ + (d₀ / 2 - Q.w - Q.u₃) ≤ d₀ / 2 := by
            have := add_le_add Q.hu₂_le (sub_le_self (d₀ / 2 - Q.w) Q.hu₃0)
            linarith
          have h := perspectiveBinEntropy_add_le
            (add_nonneg Q.hu₂0 (sub_nonneg.2 Q.hu₃_le)) hu23_le Q.hu₄0 Q.hu₄_le
          rwa [show d₀ / 2 + (1 - p - d₀ / 2) = 1 - p by ring] at h
        have hu_all : perspectiveBinEntropy (p - d₀ / 2) Q.u₁ +
            perspectiveBinEntropy (1 - p - d₀ / 2) Q.u₄ +
            2 * perspectiveBinEntropy Q.w Q.u₂ +
            2 * perspectiveBinEntropy (d₀ / 2 - Q.w) Q.u₃ ≤ pmfEntropyBase 2 pX := by
          have hu123_le : Q.u₁ + Q.u₂ + Q.u₃ ≤ p := by
            have := add_le_add (add_le_add Q.hu₁_le Q.hu₂_le) Q.hu₃_le
            linarith
          have hu234_le : Q.u₂ + (d₀ / 2 - Q.w - Q.u₃) + Q.u₄ ≤ 1 - p := by
            have := add_le_add (add_le_add Q.hu₂_le (sub_le_self (d₀ / 2 - Q.w) Q.hu₃0)) Q.hu₄_le
            linarith
          have hsum := perspectiveBinEntropy_add_le
            (add_nonneg (add_nonneg Q.hu₁0 Q.hu₂0) Q.hu₃0) hu123_le
            (add_nonneg (add_nonneg Q.hu₂0 (sub_nonneg.2 Q.hu₃_le)) Q.hu₄0) hu234_le
          have hpa : p + (1 - p) = 1 := by ring
          have hnum : Q.u₁ + Q.u₂ + Q.u₃ + (Q.u₂ + (d₀ / 2 - Q.w - Q.u₃) + Q.u₄) = pX0 := by
            linarith [Q.hu_sum0, Q.hu_sum1, hXZ0, hXZ1]
          rw [hpa, hnum, perspectiveBinEntropy_one_left, ← pmfEntropyBase_two_bool pX] at hsum
          linarith
        have hv12 : perspectiveBinEntropy (p - d₀ / 2) Q.v₁ + perspectiveBinEntropy Q.w Q.v₂ ≤
            perspectiveBinEntropy (p - d₀ / 2 + Q.w) (Q.v₁ + Q.v₂) :=
          perspectiveBinEntropy_add_le Q.hv₁0 Q.hv₁_le Q.hv₂0 Q.hv₂_le
        have hv123 : perspectiveBinEntropy (p - d₀ / 2 + Q.w) (Q.v₁ + Q.v₂) +
            perspectiveBinEntropy (d₀ / 2 - Q.w) Q.v₃ ≤
            perspectiveBinEntropy p (Q.v₁ + Q.v₂ + Q.v₃) := by
          have h := perspectiveBinEntropy_add_le (add_nonneg Q.hv₁0 Q.hv₂0)
            (add_le_add Q.hv₁_le Q.hv₂_le) Q.hv₃0 Q.hv₃_le
          rwa [show p - d₀ / 2 + Q.w + (d₀ / 2 - Q.w) = p by ring] at h
        have hv23' : perspectiveBinEntropy Q.w Q.v₂ +
            perspectiveBinEntropy (d₀ / 2 - Q.w) Q.v₃ ≤
            perspectiveBinEntropy (d₀ / 2) (Q.v₂ + (d₀ / 2 - Q.w - Q.v₃)) := by
          rw [← perspectiveBinEntropy_sub_self (d₀ / 2 - Q.w) Q.v₃]
          have h := perspectiveBinEntropy_add_le Q.hv₂0 Q.hv₂_le (sub_nonneg.2 Q.hv₃_le)
            (sub_le_self _ Q.hv₃0)
          rwa [show Q.w + (d₀ / 2 - Q.w) = d₀ / 2 by ring] at h
        have hv234 : perspectiveBinEntropy (d₀ / 2) (Q.v₂ + (d₀ / 2 - Q.w - Q.v₃)) +
            perspectiveBinEntropy (1 - p - d₀ / 2) Q.v₄ ≤
            perspectiveBinEntropy (1 - p) (Q.v₂ + (d₀ / 2 - Q.w - Q.v₃) + Q.v₄) := by
          have hv23_le : Q.v₂ + (d₀ / 2 - Q.w - Q.v₃) ≤ d₀ / 2 := by
            have := add_le_add Q.hv₂_le (sub_le_self (d₀ / 2 - Q.w) Q.hv₃0)
            linarith
          have h := perspectiveBinEntropy_add_le
            (add_nonneg Q.hv₂0 (sub_nonneg.2 Q.hv₃_le)) hv23_le Q.hv₄0 Q.hv₄_le
          rwa [show d₀ / 2 + (1 - p - d₀ / 2) = 1 - p by ring] at h
        have hv_all : perspectiveBinEntropy (p - d₀ / 2) Q.v₁ +
            perspectiveBinEntropy (1 - p - d₀ / 2) Q.v₄ +
            2 * perspectiveBinEntropy Q.w Q.v₂ +
            2 * perspectiveBinEntropy (d₀ / 2 - Q.w) Q.v₃ ≤ pmfEntropyBase 2 pY := by
          have hv123_le : Q.v₁ + Q.v₂ + Q.v₃ ≤ p := by
            have := add_le_add (add_le_add Q.hv₁_le Q.hv₂_le) Q.hv₃_le
            linarith
          have hv234_le : Q.v₂ + (d₀ / 2 - Q.w - Q.v₃) + Q.v₄ ≤ 1 - p := by
            have := add_le_add (add_le_add Q.hv₂_le (sub_le_self (d₀ / 2 - Q.w) Q.hv₃0)) Q.hv₄_le
            linarith
          have hsum := perspectiveBinEntropy_add_le
            (add_nonneg (add_nonneg Q.hv₁0 Q.hv₂0) Q.hv₃0) hv123_le
            (add_nonneg (add_nonneg Q.hv₂0 (sub_nonneg.2 Q.hv₃_le)) Q.hv₄0) hv234_le
          have hpa : p + (1 - p) = 1 := by ring
          have hnum : Q.v₁ + Q.v₂ + Q.v₃ + (Q.v₂ + (d₀ / 2 - Q.w - Q.v₃) + Q.v₄) = pY0 := by
            linarith [Q.hv_sum0, Q.hv_sum1, hYZ0, hYZ1]
          rw [hpa, hnum, perspectiveBinEntropy_one_left, ← pmfEntropyBase_two_bool pY] at hsum
          linarith
        rw [generalInnerObj_def]
        linarith
      rw [generalL_def]
      change pmfEntropyBase 2 μ -
          (perspectiveBinEntropy p (d₀ / 2) + perspectiveBinEntropy (1 - p) (d₀ / 2)) -
          generalMaxTerm μ d₀ ≥ 0
      rw [h_ent_all]
      linarith
    rw [hHX_cond, hHY_cond, hHXY_eq, le_antisymm hLStar_le hLStar_ge, add_zero]
  exact ⟨hach, le_antisymm hlb hub⟩

end GeneralReduction

end Papers.arxiv_2102_00697

end
