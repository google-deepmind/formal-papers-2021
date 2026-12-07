module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Andrews, Michael A. Forbes, "Ideals,
   Determinants, and Straightening: Proving and Using Lower Bounds for Polynomial Ideals",
   arXiv:2112.00792, https://arxiv.org/abs/2112.00792, DOI:
   https://doi.org/10.1145/3519935.3520025. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Arithmetic.Border
public import CslibFrontier.Computability.Circuit.Arithmetic.CircuitLowerBound
public import Mathlib.RingTheory.HahnSeries.PowerSeries
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.RingTheory.PowerSeries.Basic

import Papers.arxiv_2112_00792.Border
import Papers.arxiv_2112_00792.MatrixRank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Robust (Border) Low-Depth Circuit Lower Bounds for `IMM`

This module formalizes Section 6.1 (*Making [LST21a] Robust*) of Andrews and Forbes
(`arXiv:2112.00792`), lifting the constant-depth algebraic formula and circuit lower bounds of
Limaye–Srinivasan–Tavenas (`CslibFrontier.Computability.Circuit.Arithmetic.CircuitLowerBound`,
with Forbes's characteristic-free set-multilinearization) to the border setting `Approximates`.

## Main results

* `Papers.arxiv_2112_00792.matrix_rank_le_of_approximates` and
  `Papers.arxiv_2112_00792.relRank_le_of_approximates`: lower semicontinuity of matrix rank and
  relative rank under border approximation.
* `Papers.arxiv_2112_00792.relrk_ub` (`lem:relrk ub`): upper bound on relative rank of
  set-multilinear formulas.
* `Papers.arxiv_2112_00792.proj_to_Pw_border` (`lem:proj to P_w`): border projection from
  `IMM_{n,d}` to `wordPoly` preserving relative rank lower bound `2^{-b/2}`.
* `Papers.arxiv_2112_00792.robust_sm_imm_lb` (`lem:robust sm imm lb`): border lower bound for
  set-multilinear formulas computing `IMM_{n,d}`.
* `Papers.arxiv_2112_00792.set_multilinearization_border` (`lem:set-multilinearization`):
  border set-multilinearization via `SPFormula.smPart` (over any field `F`).
* `Papers.arxiv_2112_00792.lst_border_lb_formula` and
  `Papers.arxiv_2112_00792.lst_border_lb_circuit` (`cor:LST border lb`): border lower bounds for
  general low-depth formulas and simple circuits computing `IMM_{n,d}`.
-/

public section

namespace Papers.arxiv_2112_00792

open MvPolynomial Cslib.Circuits Cslib.Circuits.Arithmetic
open scoped LaurentSeries

section BorderLift

variable {F : Type*} [Field F]

/-- Extract the formal power series of nonnegative-order terms of a Laurent series `s : F⸨X⸩`. -/
private noncomputable def toPowerSeries (s : F⸨X⸩) : PowerSeries F :=
  PowerSeries.mk fun n => s.coeff (n : ℤ)

private theorem ofPowerSeries_coeff_of_neg (p : PowerSeries F) {k : ℤ} (hk : k < 0) :
    (HahnSeries.ofPowerSeries ℤ F p).coeff k = 0 := by
  rw [HahnSeries.ofPowerSeries_apply]
  exact HahnSeries.embDomain_of_notMem_range fun ⟨n, hn⟩ => by
    change (n : ℤ) = k at hn
    omega

private theorem ofPowerSeries_toPowerSeries {s : F⸨X⸩} (hs : ∀ k : ℤ, k < 0 → s.coeff k = 0) :
    HahnSeries.ofPowerSeries ℤ F (toPowerSeries s) = s := by
  ext k
  by_cases hk : 0 ≤ k
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hk
    rw [HahnSeries.ofPowerSeries_apply_coeff]
    simp [toPowerSeries]
  · have hlt : k < 0 := lt_of_not_ge hk
    rw [hs k hlt, ofPowerSeries_coeff_of_neg _ hlt]

private theorem constantCoeff_toPowerSeries (s : F⸨X⸩) :
    PowerSeries.constantCoeff (toPowerSeries s) = s.coeff 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff]
  simp [toPowerSeries]

/-- A polynomial `Q ∈ F⸨X⸩[σ]` satisfies `Approximates Q P` if and only if `Q` lifts to a
polynomial `Q₀ ∈ F⟦ε⟧[σ]` whose `ε = 0` specialization is `P`. -/
theorem approximates_iff_exists_powerSeries {σ : Type*} {Q : MvPolynomial σ F⸨X⸩}
    {P : MvPolynomial σ F} :
    Approximates Q P ↔
      ∃ Q₀ : MvPolynomial σ (PowerSeries F),
        MvPolynomial.map (HahnSeries.ofPowerSeries ℤ F) Q₀ = Q ∧
          MvPolynomial.map PowerSeries.constantCoeff Q₀ = P := by
  classical
  constructor
  · intro h
    let Q₀ : MvPolynomial σ (PowerSeries F) :=
      ∑ d ∈ Q.support, MvPolynomial.monomial d (toPowerSeries (Q.coeff d))
    refine ⟨Q₀, ?_, ?_⟩
    · apply MvPolynomial.ext
      intro d
      rw [MvPolynomial.coeff_map]
      simp only [Q₀, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
      rw [Finset.sum_ite_eq']
      split_ifs with hd
      · exact ofPowerSeries_toPowerSeries fun k hk => by
          simpa [ne_of_lt hk] using h d k (le_of_lt hk)
      · rw [map_zero]
        exact (MvPolynomial.notMem_support_iff.1 hd).symm
    · apply MvPolynomial.ext
      intro d
      rw [MvPolynomial.coeff_map]
      simp only [Q₀, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
      rw [Finset.sum_ite_eq']
      split_ifs with hd
      · rw [constantCoeff_toPowerSeries]
        simpa using h d 0 le_rfl
      · rw [map_zero]
        have h0 := h d 0 le_rfl
        simp only [↓reduceIte] at h0
        rw [MvPolynomial.notMem_support_iff.1 hd] at h0
        simpa using h0
  · rintro ⟨Q₀, rfl, rfl⟩ d i hi
    rw [MvPolynomial.coeff_map, MvPolynomial.coeff_map]
    by_cases hi0 : i = 0
    · subst hi0
      simpa [PowerSeries.coeff_zero_eq_constantCoeff] using
        HahnSeries.ofPowerSeries_apply_coeff (Γ := ℤ) (R := F) (Q₀.coeff d) 0
    · have hlt : i < 0 := lt_of_le_of_ne hi hi0
      simp [hi0, ofPowerSeries_coeff_of_neg _ hlt]

/-- Border approximation is preserved by variable renaming. -/
theorem approximates_rename {σ τ : Type*} (e : σ → τ) {Q : MvPolynomial σ F⸨X⸩}
    {P : MvPolynomial σ F} (h : Approximates Q P) :
    Approximates (rename e Q) (rename e P) := by
  obtain ⟨Q₀, rfl, rfl⟩ := approximates_iff_exists_powerSeries.1 h
  refine approximates_iff_exists_powerSeries.2 ⟨rename e Q₀, ?_, ?_⟩
  · exact MvPolynomial.map_rename (HahnSeries.ofPowerSeries ℤ F) e Q₀
  · exact MvPolynomial.map_rename PowerSeries.constantCoeff e Q₀

/-- Border approximation is preserved by substituting variables or `0`. -/
theorem approximates_aeval_option {σ τ : Type*} (ρ : σ → Option τ) {Q : MvPolynomial σ F⸨X⸩}
    {P : MvPolynomial σ F} (h : Approximates Q P) :
    Approximates (aeval (fun i => (ρ i).elim (0 : MvPolynomial τ F⸨X⸩) X) Q)
      (aeval (fun i => (ρ i).elim (0 : MvPolynomial τ F) X) P) := by
  obtain ⟨Q₀, rfl, rfl⟩ := approximates_iff_exists_powerSeries.1 h
  refine approximates_iff_exists_powerSeries.2
    ⟨aeval (fun i => (ρ i).elim (0 : MvPolynomial τ (PowerSeries F)) X) Q₀, ?_, ?_⟩
  · have hcomp : (MvPolynomial.map (HahnSeries.ofPowerSeries ℤ F)).comp
        (aeval (fun i => (ρ i).elim (0 : MvPolynomial τ (PowerSeries F)) X)).toRingHom =
        (aeval (fun i => (ρ i).elim (0 : MvPolynomial τ F⸨X⸩) X)).toRingHom.comp
          (MvPolynomial.map (HahnSeries.ofPowerSeries ℤ F)) := by
      apply MvPolynomial.ringHom_ext
      · intro c
        simp [MvPolynomial.algebraMap_eq]
      · intro i
        cases hρ : ρ i <;> simp [hρ]
    exact congrArg (fun φ => φ Q₀) hcomp
  · have hcomp : (MvPolynomial.map (PowerSeries.constantCoeff (R := F))).comp
        (aeval (fun i => (ρ i).elim (0 : MvPolynomial τ (PowerSeries F)) X)).toRingHom =
        (aeval (fun i => (ρ i).elim (0 : MvPolynomial τ F) X)).toRingHom.comp
          (MvPolynomial.map (PowerSeries.constantCoeff (R := F))) := by
      apply MvPolynomial.ringHom_ext
      · intro c
        simp [MvPolynomial.algebraMap_eq]
      · intro i
        cases hρ : ρ i <;> simp [hρ]
    exact congrArg (fun φ => φ Q₀) hcomp

/-- Border approximation is preserved by set-multilinear projection `smProj`. -/
theorem approximates_smProj {σ : Type*} {d : ℕ} (blk : σ → Fin d) (S : Finset (Fin d))
    {Q : MvPolynomial σ F⸨X⸩} {P : MvPolynomial σ F} (h : Approximates Q P) :
    Approximates (smProj blk S Q) (smProj blk S P) := by
  classical
  intro m i hi
  by_cases hm : m ∈ Set.range (blockMonomial blk S)
  · rw [coeff_smProj_of_mem hm, coeff_smProj_of_mem hm]
    exact h m i hi
  · rw [coeff_smProj_of_notMem hm, coeff_smProj_of_notMem hm]
    simp

/-- Lower semicontinuity of matrix rank under border approximation `M_eps = M + O(ε)`:
`M.rank ≤ M_eps.rank`. -/
theorem matrix_rank_le_of_approximates {ι κ : Type*} [Finite ι] [Fintype κ]
    (M_eps : Matrix ι κ F⸨X⸩) (M : Matrix ι κ F)
    (h : ∀ i j, ∀ k : ℤ, k ≤ 0 → (M_eps i j).coeff k = if k = 0 then M i j else 0) :
    M.rank ≤ M_eps.rank := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  let eι : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let eκ : κ ≃ Fin (Fintype.card κ) := Fintype.equivFin κ
  let M' : Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card κ)) F :=
    M.submatrix eι.symm eκ.symm
  let M_eps' : Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card κ)) F⸨X⸩ :=
    M_eps.submatrix eι.symm eκ.symm
  have hrankM : M'.rank = M.rank := by simp [M']
  have hrankMeps : M_eps'.rank = M_eps.rank := by simp [M_eps']
  rw [← hrankM, ← hrankMeps]
  obtain ⟨row, col, hdet⟩ := (rank_ge_iff_exists_minor_ne_zero M' M'.rank).1 le_rfl
  rw [rank_ge_iff_exists_minor_ne_zero]
  refine ⟨row, col, ?_⟩
  let Pmat : Matrix (Fin M'.rank) (Fin M'.rank) (PowerSeries F) :=
    Matrix.of fun a b => toPowerSeries (M_eps' (row a) (col b))
  have hmap_eps : (HahnSeries.ofPowerSeries ℤ F).mapMatrix Pmat = M_eps'.submatrix row col := by
    refine Matrix.ext fun a b => ?_
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Pmat, Matrix.of_apply,
      Matrix.submatrix_apply, M_eps']
    exact ofPowerSeries_toPowerSeries fun k hk => by
      simpa [ne_of_lt hk] using h (eι.symm (row a)) (eκ.symm (col b)) k (le_of_lt hk)
  have hmap_M : (PowerSeries.constantCoeff (R := F)).mapMatrix Pmat = M'.submatrix row col := by
    refine Matrix.ext fun a b => ?_
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Pmat, Matrix.of_apply,
      Matrix.submatrix_apply, constantCoeff_toPowerSeries, M', M_eps']
    simpa using h (eι.symm (row a)) (eκ.symm (col b)) 0 le_rfl
  intro hdet_eps
  apply hdet
  rw [← hmap_M, ← RingHom.map_det]
  have hdetP_zero : Pmat.det = 0 := by
    have h0 : HahnSeries.ofPowerSeries ℤ F Pmat.det = 0 := by
      rw [RingHom.map_det, hmap_eps, hdet_eps]
    ext n
    have hc := congrArg (fun s : F⸨X⸩ => s.coeff (n : ℤ)) h0
    rw [HahnSeries.ofPowerSeries_apply_coeff] at hc
    simpa using hc
  rw [hdetP_zero, map_zero]

/-- Lower semicontinuity of relative rank under border approximation:
if `Approximates Q P`, then `relRank blk A B P ≤ relRank blk A B Q`. -/
theorem relRank_le_of_approximates {σ : Type*} [Fintype σ] {d : ℕ}
    (blk : σ → Fin d) (A B : Finset (Fin d))
    {Q : MvPolynomial σ F⸨X⸩} {P : MvPolynomial σ F} (h : Approximates Q P) :
    relRank blk A B P ≤ relRank blk A B Q := by
  unfold relRank
  refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _)
  exact_mod_cast matrix_rank_le_of_approximates (relMatrix blk A B Q) (relMatrix blk A B P)
    fun r c k hk => h (blockMonomial blk A r + blockMonomial blk B c) k hk

end BorderLift

/-! ### Section 6.1: Border Lower Bounds for Low-Depth Formulas and Circuits -/

section RobustLST

variable {F : Type*} [Field F]

/-- **Lemma `lem:relrk ub`** (Andrews–Forbes §6.1 / LST Claim 16):
for `k ≥ 10 d`, `Δ ≥ 1`, and any word `w` over `{⌊k / √2⌋, -k}`, every syntactically
set-multilinear formula `Φ` of product-depth `≤ Δ` satisfies
`relrk_w(Φ) ≤ Φ.nodeCount * 2 ^ (-(k * d ^ (1 / (2 ^ Δ - 1)) / 20))`. -/
theorem relrk_ub {K : Type*} [Field K] {n d k Δ : ℕ} {w : Fin d → ℤ} {blk : Fin n → Fin d}
    (hblk : ∀ i, Fintype.card {x // blk x = i} = 2 ^ (w i).natAbs)
    (hk : 10 * d ≤ k) (hw : ∀ i, w i = ⌊(k : ℝ) / √2⌋ ∨ w i = -k) (hΔ : 1 ≤ Δ)
    {Φ : SPFormula K n} (hΦ : Φ.IsSetMultilinear blk Finset.univ)
    (hΦΔ : Φ.productDepth ≤ Δ) :
    relRank blk (wordPos w) (wordNeg w) Φ.polynomial ≤
      Φ.nodeCount * (2 : ℝ) ^ (-((k : ℝ) * (d : ℝ) ^ (1 / (2 ^ Δ - 1 : ℝ)) / 20)) :=
  hΦ.relRank_polynomial_le_univ hblk hk hw hΔ hΦΔ

/-- Substitution induced by `wordSubst` for border formulas over `F⸨X⸩`. -/
private noncomputable def borderImmSubst {d n N : ℕ} (w : Fin d → ℤ)
    (e : Fin N → Fin d × Fin n × Fin n)
    (f : WordVar w ≃ Fin (Fintype.card (WordVar w))) (v : Fin N) :
    Option (Fin (Fintype.card (WordVar w))) :=
  (wordSubst w 0 n F (e v)).elim (fun x => some (f x)) fun _ => none

/-- **Lemma `lem:proj to P_w`** (Andrews–Forbes §6.1, cf. LST Lemma 8):
if a syntactically set-multilinear formula `Φ` over `F⸨X⸩` of product-depth `≤ Δ` border-computes
`IMM_{n,d}` (with `2 ^ b ≤ n`) and `w` is `b`-unbiased, then substituting `wordSubst` yields a
syntactically set-multilinear formula `Ψ` of the same size and product-depth that border-computes
`P_w` (with sink `0`, renamed by `f`) and satisfies `relrk_w(Ψ) ≥ 2 ^ (-b / 2)`. -/
theorem proj_to_Pw_border {d n N b : ℕ} [NeZero n] {w : Fin d → ℤ}
    (hw : IsUnbiased w b) (hn : 2 ^ b ≤ n)
    (e : Fin N → Fin d × Fin n × Fin n)
    (f : WordVar w ≃ Fin (Fintype.card (WordVar w)))
    {Φ : SPFormula F⸨X⸩ N}
    (hΦ : Φ.IsSetMultilinear (fun v => (e v).1) Finset.univ)
    (hΦ_approx : Approximates (rename e Φ.polynomial) (imm F n d)) :
    ∃ Ψ : SPFormula F⸨X⸩ (Fintype.card (WordVar w)),
      Ψ.nodeCount = Φ.nodeCount ∧
      Ψ.productDepth = Φ.productDepth ∧
      Ψ.IsSetMultilinear (fun j => (f.symm j).1) Finset.univ ∧
      Approximates Ψ.polynomial (rename f (wordPoly F w 0)) ∧
      (2 : ℝ) ^ (-(b : ℝ) / 2) ≤
        relRank (fun j => (f.symm j).1) (wordPos w) (wordNeg w) Ψ.polynomial := by
  classical
  let ρ := borderImmSubst (F := F) w e f
  let blk' : Fin (Fintype.card (WordVar w)) → Fin d := fun j => (f.symm j).1
  let Ψ := SPFormula.subst ρ Φ
  have hρ : ∀ v j, ρ v = some j → blk' j = (e v).1 := by
    intro v j hv
    simp only [ρ, borderImmSubst] at hv
    rcases h : wordSubst w 0 n F (e v) with x | a <;>
      simp only [h, Sum.elim_inl, Sum.elim_inr, Option.some.injEq, reduceCtorEq] at hv
    · subst hv
      simpa only [blk', Equiv.symm_apply_apply] using wordSubst_eq_inl h
  have hΨ_sm : Ψ.IsSetMultilinear blk' Finset.univ := hΦ.subst hρ
  have hΨ_approx : Approximates Ψ.polynomial (rename f (wordPoly F w 0)) := by
    have hτ : 0 < 2 ^ (∑ i, w i).natAbs := Nat.two_pow_pos _
    have hsub_imm :
        aeval (fun v => (wordSubst w 0 n F v).elim
          (fun x => (X (f x) : MvPolynomial (Fin (Fintype.card (WordVar w))) F))
          (fun _ => 0)) (imm F n d) = rename f (wordPoly F w 0) := by
      rw [← projection_wordSubst_imm hw hn hτ]
      change _ = ((rename f).comp (projection (wordSubst w 0 n F))) (imm F n d)
      congr 1
      refine algHom_ext fun v => ?_
      simp only [aeval_X, AlgHom.comp_apply, projection_X]
      rcases h : wordSubst w 0 n F v with x | a
      · simp
      · simp [wordSubst_eq_inr h]
    have hsub_eq :
        Ψ.polynomial =
          aeval (fun v => (wordSubst w 0 n F v).elim
            (fun x => (X (f x) : MvPolynomial (Fin (Fintype.card (WordVar w))) F⸨X⸩))
            (fun _ => 0)) (rename e Φ.polynomial) := by
      rw [SPFormula.polynomial_subst]
      change aeval (fun i => (ρ i).elim 0 X) Φ.polynomial =
        ((aeval _).comp (rename e)) Φ.polynomial
      congr 1
      refine algHom_ext fun v => ?_
      simp only [aeval_X, AlgHom.comp_apply, rename_X, ρ, borderImmSubst]
      rcases wordSubst w 0 n F (e v) with x | a <;> simp
    rw [hsub_eq, ← hsub_imm]
    let ρ' : Fin d × Fin n × Fin n → Option (Fin (Fintype.card (WordVar w))) :=
      fun v => (wordSubst w 0 n F v).elim (fun x => some (f x)) fun _ => none
    have h1 : (fun v => (wordSubst w 0 n F v).elim
        (fun x => (X (f x) : MvPolynomial (Fin (Fintype.card (WordVar w))) F⸨X⸩))
        (fun _ => 0)) = fun v => (ρ' v).elim 0 X := by
      funext v; dsimp only [ρ']; cases wordSubst w 0 n F v <;> rfl
    have h2 : (fun v => (wordSubst w 0 n F v).elim
        (fun x => (X (f x) : MvPolynomial (Fin (Fintype.card (WordVar w))) F))
        (fun _ => 0)) = fun v => (ρ' v).elim 0 X := by
      funext v; dsimp only [ρ']; cases wordSubst w 0 n F v <;> rfl
    rw [h1, h2]
    exact approximates_aeval_option ρ' hΦ_approx
  have hrel : (2 : ℝ) ^ (-(b : ℝ) / 2) ≤
      relRank blk' (wordPos w) (wordNeg w) Ψ.polynomial := by
    have hle := relRank_le_of_approximates blk' (wordPos w) (wordNeg w) hΨ_approx
    rw [relRank_rename (blk := Sigma.fst) f (fun _ => by simp [blk']),
      relRank_wordPoly (Nat.two_pow_pos _)] at hle
    have hsum : (∑ i, w i).natAbs ≤ b := by
      simpa using hw d le_rfl
    have hpow : (2 : ℝ) ^ (-(b : ℝ) / 2) ≤ 2 ^ (-((∑ i, w i).natAbs : ℝ) / 2) := by
      refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
      have hsumR : ((∑ i, w i).natAbs : ℝ) ≤ (b : ℝ) := by exact_mod_cast hsum
      linarith
    exact hpow.trans hle
  exact ⟨Ψ, SPFormula.nodeCount_subst ρ Φ, SPFormula.productDepth_subst ρ Φ,
    hΨ_sm, hΨ_approx, hrel⟩

/-- **Lemma `lem:robust sm imm lb`** (Andrews–Forbes §6.1, cf. LST Lemma 15):
let `10 * d ≤ k`, `2 ^ k ≤ n`, `1 ≤ Δ`. Any syntactically set-multilinear formula `Φ` over `F⸨X⸩`
of product-depth `≤ Δ` that border-computes `IMM_{n,d}` (renamed by `e`) satisfies
`2 ^ (k * (d ^ (1 / (2 ^ Δ - 1)) / 20 - 1 / 2)) ≤ Φ.nodeCount`. -/
theorem robust_sm_imm_lb {d n N k Δ : ℕ} [NeZero n]
    (e : Fin N → Fin d × Fin n × Fin n)
    (hk : 10 * d ≤ k) (hn : 2 ^ k ≤ n) (hΔ : 1 ≤ Δ)
    {Φ : SPFormula F⸨X⸩ N}
    (hΦ : Φ.IsSetMultilinear (fun v => (e v).1) Finset.univ)
    (hΦΔ : Φ.productDepth ≤ Δ)
    (hΦ_approx : Approximates (rename e Φ.polynomial) (imm F n d)) :
    (2 : ℝ) ^ ((k : ℝ) * ((d : ℝ) ^ (1 / (2 ^ Δ - 1 : ℝ)) / 20 - 1 / 2)) ≤ Φ.nodeCount := by
  classical
  let w := sqrtTwoWord k d
  let f := Fintype.equivFin (WordVar w)
  obtain ⟨Ψ, hΨ_size, hΨ_depth, hΨ_sm, _, hΨ_rel⟩ :=
    proj_to_Pw_border (isUnbiased_sqrtTwoWord k d) hn e f hΦ hΦ_approx
  have hblk : ∀ i, Fintype.card {x // (f.symm x).1 = i} = 2 ^ (w i).natAbs := by
    intro i
    rw [Fintype.card_congr ((f.symm.subtypeEquiv fun _ => Iff.rfl).trans (Equiv.sigmaSubtype i)),
      Fintype.card_fin]
  have hup := relrk_ub hblk hk (sqrtTwoWord_eq_or k) hΔ hΨ_sm (hΨ_depth.le.trans hΦΔ)
  rw [hΨ_size] at hup
  set D := (d : ℝ) ^ (1 / (2 ^ Δ - 1 : ℝ))
  have hsplit : (2 : ℝ) ^ ((k : ℝ) * (D / 20 - 1 / 2)) * 2 ^ (-(k * D / 20)) =
      2 ^ (-(k : ℝ) / 2) := by
    rw [← Real.rpow_add two_pos]
    ring_nf
  have hx : (0 : ℝ) < 2 ^ (-(k * D / 20)) := Real.rpow_pos_of_pos two_pos _
  exact le_of_mul_le_mul_right (hsplit.trans_le (hΨ_rel.trans hup)) hx

/-- **Lemma `lem:set-multilinearization`** (Andrews–Forbes §6.1, over any field `F` via Forbes's
gate-simulation set-multilinearization `SPFormula.smPart`):
if a formula `Φ` over `F⸨X⸩` of product-depth `≤ Δ` border-computes a set-multilinear polynomial
`P`, then `SPFormula.smPart blk Finset.univ Φ` is syntactically set-multilinear, has product-depth
`≤ 2 * Δ`, node count `≤ smCost d ^ Δ * Φ.nodeCount`, and also border-computes `P`. -/
theorem set_multilinearization_border {N d Δ : ℕ} (blk : Fin N → Fin d)
    {P : MvPolynomial (Fin N) F} (hP : IsSetMultilinear blk Finset.univ P)
    {Φ : SPFormula F⸨X⸩ N} (hΦΔ : Φ.productDepth ≤ Δ)
    (hΦ_approx : Approximates Φ.polynomial P) :
    ∃ Ψ : SPFormula F⸨X⸩ N,
      Ψ.IsSetMultilinear blk Finset.univ ∧
      Ψ.productDepth ≤ 2 * Δ ∧
      Ψ.nodeCount ≤ SPFormula.smCost d ^ Δ * Φ.nodeCount ∧
      Approximates Ψ.polynomial P := by
  classical
  let Ψ := SPFormula.smPart blk Finset.univ Φ
  refine ⟨Ψ, SPFormula.isSetMultilinear_smPart Finset.univ Φ,
    (SPFormula.productDepth_smPart_le Finset.univ Φ).trans (Nat.mul_le_mul_left 2 hΦΔ),
    (SPFormula.nodeCount_smPart_le Finset.univ Φ).trans
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (SPFormula.one_le_smCost d) hΦΔ)), ?_⟩
  rw [SPFormula.polynomial_smPart, ← hP.smProj_eq_self]
  exact approximates_smProj blk Finset.univ hΦ_approx

/-- **Corollary `cor:LST border lb` (formula form)** (Andrews–Forbes §6.1, over any field `F`):
let `10 * d ≤ k`, `2 ^ k ≤ n`, `1 ≤ Δ`. Any formula `Φ` over `F⸨X⸩` of product-depth `≤ Δ`
border-computing `IMM_{n,d}` (with variables renamed by `e`) satisfies
`2 ^ (k * (d ^ (1 / (4 ^ Δ - 1)) / 20 - 1 / 2)) ≤ smCost d ^ Δ * Φ.nodeCount`. -/
theorem lst_border_lb_formula {n d N k Δ : ℕ} [NeZero n]
    (e : Fin N → Fin d × Fin n × Fin n)
    (hk : 10 * d ≤ k) (hn : 2 ^ k ≤ n) (hΔ : 1 ≤ Δ)
    {Φ : SPFormula F⸨X⸩ N} (hΦΔ : Φ.productDepth ≤ Δ)
    (hΦ_approx : Approximates (rename e Φ.polynomial) (imm F n d)) :
    (2 : ℝ) ^ ((k : ℝ) * ((d : ℝ) ^ (1 / (4 ^ Δ - 1 : ℝ)) / 20 - 1 / 2)) ≤
      SPFormula.smCost d ^ Δ * Φ.nodeCount := by
  classical
  let blk : Fin N → Fin d := fun v => (e v).1
  let Ψ := SPFormula.smPart blk Finset.univ Φ
  have hΨ_sm : Ψ.IsSetMultilinear blk Finset.univ :=
    SPFormula.isSetMultilinear_smPart Finset.univ Φ
  have hΨΔ : Ψ.productDepth ≤ 2 * Δ :=
    (SPFormula.productDepth_smPart_le Finset.univ Φ).trans (Nat.mul_le_mul_left 2 hΦΔ)
  have hΨ_approx : Approximates (rename e Ψ.polynomial) (imm F n d) := by
    rw [SPFormula.polynomial_smPart, rename_smProj (blk' := Prod.fst) e fun _ => rfl,
      ← smProj_imm (K := F) (n := n) (d := d)]
    exact approximates_smProj Prod.fst Finset.univ hΦ_approx
  have hlb := robust_sm_imm_lb e hk hn (by omega : 1 ≤ 2 * Δ) hΨ_sm hΨΔ hΨ_approx
  have h4 : (2 : ℝ) ^ (2 * Δ) = 4 ^ Δ := by norm_num [pow_mul]
  refine (h4 ▸ hlb).trans ?_
  exact_mod_cast (SPFormula.nodeCount_smPart_le Finset.univ Φ).trans
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (SPFormula.one_le_smCost d) hΦΔ))

/-- **Corollary `cor:LST border lb` (simple circuit form)** (Andrews–Forbes §6.1, over any field
`F`): let `10 * d ≤ k`, `2 ^ k ≤ n`, `1 ≤ Δ`. Any simple circuit `C` over `F⸨X⸩` of product-depth
`≤ Δ` border-computing `IMM_{n,d}` (with variables renamed by `e`) satisfies
`2 ^ (k * (d ^ (1 / (4 ^ Δ - 1)) / 20 - 1 / 2)) ≤ smCost d ^ Δ * (C.size + N + 1) ^ (2 * Δ + 1)`. -/
theorem lst_border_lb_circuit {n d N k Δ : ℕ} [NeZero n]
    (e : Fin N → Fin d × Fin n × Fin n)
    (hk : 10 * d ≤ k) (hn : 2 ^ k ≤ n) (hΔ : 1 ≤ Δ)
    {C : SPCircuit F⸨X⸩ N} (hC : C.IsSimple) (hCΔ : C.productDepth ≤ Δ)
    (hC_approx : Approximates (rename e C.polynomial) (imm F n d)) :
    (2 : ℝ) ^ ((k : ℝ) * ((d : ℝ) ^ (1 / (4 ^ Δ - 1 : ℝ)) / 20 - 1 / 2)) ≤
      SPFormula.smCost d ^ Δ * (C.size + N + 1) ^ (2 * Δ + 1) := by
  have hΦ := lst_border_lb_formula e hk hn hΔ
    ((SPCircuit.productDepth_toSPFormula_le C).trans hCΔ)
    (by simpa [SPCircuit.polynomial_toSPFormula] using hC_approx)
  refine hΦ.trans ?_
  exact_mod_cast Nat.mul_le_mul_left (SPFormula.smCost d ^ Δ)
    ((SPCircuit.nodeCount_toSPFormula_le hC).trans
      (Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)))

end RobustLST

end Papers.arxiv_2112_00792
