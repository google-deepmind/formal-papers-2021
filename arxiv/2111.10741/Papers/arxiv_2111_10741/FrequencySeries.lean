module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Salman Ashraf, Qaiser Jahan, "Dilation
   Operators in Besov Spaces over Local Fields", arXiv:2111.10741,
   https://arxiv.org/abs/2111.10741. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_10741.CosetGeometry

import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.PiSystem
import Papers.arxiv_2111_10741.LittlewoodPaley

/-!
# Frequency-Localized Series, Translation Covariance, and $p$-adic Counterexamples

This module establishes the translation covariance of Littlewood--Paley projections and Besov
norms, proves Proposition 4.1 of Ashraf and Jahan (`arXiv:2111.10741`) on Besov
quasi-norm bounds for frequency-localized series in $S'(K)$, and provides concrete $2$-adic
counterexamples documenting three printed discrepancies in the source paper, all proved under
standard Lean axioms:

* Translation covariance $(\Delta_j (\tau_h u))(x) = (\Delta_j u)(x - h)$ and Besov translation
  isometry $\|\tau_h u\|_{B_{rt}^s(K)} = \|u\|_{B_{rt}^s(K)}$.
* Frequency-annulus selection $\Delta_k u_j = 0$ for $j \ne k$ and $\Delta_k u_k = u_k$ when
  $\mathrm{supp}\,\mathcal{F}u_0 \subseteq \Gamma^0$ and
  $\mathrm{supp}\,\mathcal{F}u_j \subseteq \Gamma^j \setminus \Gamma^{j-1}$ ($j \ge 1$), together
  with almost-everywhere identification of $\Delta_k u$ and the Besov series inequality
  (`Proposition 4.1`, with sharp constant $c = 1$).
* Three concrete $\mathbb{Q}_2$ counterexamples refuting the printed exponent $-j + js$ in
  `Section 2.4` (`Definition 2.8`, lines 420 and 442), the Sobolev bound `Eq. (4.5)` at line 722,
  and the unlocalized series statement `Eq. (4.2)` at line 689.

## Main declarations

* `Papers.arxiv_2111_10741.lpProjFn_translateDist`,
  `Papers.arxiv_2111_10741.besovENorm_translateDist`: translation covariance of $\Delta_j$ and
  Besov translation isometry.
* `Papers.arxiv_2111_10741.lpProjDist_eq_zero_of_frequency_localized`,
  `Papers.arxiv_2111_10741.lpProjDist_eq_self_of_frequency_localized`,
  `Papers.arxiv_2111_10741.ae_eq_of_ofLocallyIntegrable_eq`,
  `Papers.arxiv_2111_10741.lpProjFn_ae_eq_of_frequency_localized_tsum`,
  `Papers.arxiv_2111_10741.besov_tsum_bound_of_frequency_localized`: frequency-annulus
  orthogonality and `Proposition 4.1`.
* `Papers.arxiv_2111_10741.errata_canonicalDyadic_pTypeDeriv_counterexample`,
  `Papers.arxiv_2111_10741.errata_canonicalDyadic_sobolevH2_counterexample`,
  `Papers.arxiv_2111_10741.errata_unlocalized_dilation_series_counterexample`: concrete
  $\mathbb{Q}_2$ counterexamples to printed claims in `arXiv:2111.10741`.

## Source correspondence

* `main.tex` (`arXiv:2111.10741`):
  - `Section 2.4` (`Definition 2.8`, lines 420 and 442):
    `errata_canonicalDyadic_pTypeDeriv_counterexample`.
  - `Section 4` (`Eq. (4.2)`, line 689):
    `errata_unlocalized_dilation_series_counterexample`.
  - `Section 4` (`Proposition 4.1`, lines 696--734):
    `lpProjDist_eq_zero_of_frequency_localized`, `lpProjDist_eq_self_of_frequency_localized`,
    `lpProjFn_ae_eq_of_frequency_localized_tsum`, `besov_tsum_bound_of_frequency_localized`,
    `errata_canonicalDyadic_sobolevH2_counterexample`.
  - `Section 4` (`Proof of Theorem 4.1`, line 739):
    `lpProjFn_translateDist`, `besovENorm_translateDist`.

## Formalization Notes

* In `Section 2.4` (`Definition 2.8`, lines 420 and 442), the upper bound on
  $|(\widecheck{\phi}_j)^{\langle s \rangle}(x)|$ has exponent $-j + js$ instead of $j + js$;
  `errata_canonicalDyadic_pTypeDeriv_counterexample` exhibits an explicit violation on
  $\mathbb{Q}_2$ for $s = 1$, $x = 0$, and every $j \ge 2$.
* In `Section 4` (`Eq. (4.5)`, line 722), the proof of `Proposition 4.1` states
  $\|\phi_k \mid H^\lambda_2\| \le c\,q^{-(k-1)(\lambda - 1/2)}$;
  `errata_canonicalDyadic_sobolevH2_counterexample` refutes this bound on $\mathbb{Q}_2$ for
  $\lambda = 1$ and every $k \ge 2$ (where the true growth is $q^{(k-1)/2}$).
* In `Section 4` (`Eq. (4.2)`, line 689), the localization inequality is stated without
  restricting $f$ to each coset $\mathfrak{P}^{k,i}$ before translating and dilating;
  `errata_unlocalized_dilation_series_counterexample` proves that for
  $u_0 = \mathbf{1}_{\mathfrak{P}^0}$ on $\mathbb{Q}_2$, the $\ell^2$ sum of Besov norms of
  unlocalized translate-dilates diverges to $\infty$.
-/

public section

open Filter MeasureTheory Measure Set Topology ValuativeRel
open scoped ENNReal NNReal Pointwise

namespace Papers.arxiv_2111_10741

/-! ### Translation Covariance and Besov Translation Isometry -/

section TranslationCovariance

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [MeasurableSpace K] [BorelSpace K]

/-- Translation covariance of the Littlewood--Paley function representative:
$(\Delta_j(\tau_h u))(x) = (\Delta_j u)(x - h)$. -/
theorem lpProjFn_translateDist (fc : FundamentalChar K) (j : ℕ) (h : K)
    (u : DistributionSpace K) (x : K) :
    lpProjFn fc j (translateDist h u) x = lpProjFn fc j u (x - h) := by
  rw [lpProjFn_def fc, translateDist_apply, lpProjFn_def fc]
  congr 1
  ext t
  simp only [translateTest_apply]
  abel

/-- Translation invariance of the extended Besov quasi-norm:
$\|\tau_h u\|_{B_{rt}^s(K)} = \|u\|_{B_{rt}^s(K)}$ for all $s \in \mathbb{R}$,
$r, t \in [0, \infty]$, $h \in K$, and $u \in S'(K)$. -/
theorem besovENorm_translateDist (fc : FundamentalChar K) (s : ℝ) (r t : ℝ≥0∞) (h : K)
    (u : DistributionSpace K) :
    besovENorm fc s r t (translateDist h u) = besovENorm fc s r t u := by
  rw [besovENorm_def, besovENorm_def]
  congr 1
  ext j
  have hfn : lpProjFn fc j (translateDist h u) = fun x ↦ lpProjFn fc j u (x - h) := by
    ext x
    exact lpProjFn_translateDist fc j h u x
  rw [hfn, eLpNorm_translateFn]

/-- Translation invariance of the real-valued Besov quasi-norm. -/
theorem besovNorm_translateDist (fc : FundamentalChar K) (s : ℝ) (r t : ℝ≥0∞) (h : K)
    (u : DistributionSpace K) :
    besovNorm fc s r t (translateDist h u) = besovNorm fc s r t u := by
  rw [besovNorm_def, besovNorm_def, besovENorm_translateDist fc]

end TranslationCovariance

/-! ### Frequency-Localized Series and `Proposition 4.1` -/

section FrequencyLocalizedSeries

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [MeasurableSpace K] [BorelSpace K]

omit [MeasurableSpace K] [BorelSpace K] in
private lemma valuationBall_antitone' : Antitone (TauCeti.valuationBall K) :=
  fun _ _ hmn _ hx ↦ hx.elim Or.inl fun h ↦ Or.inr ((WithZero.exp_le_exp.mpr hmn).trans h)

omit [MeasurableSpace K] [BorelSpace K] in
private lemma isOpen_valuationSphere (m : ℤ) : IsOpen (TauCeti.valuationSphere K m) := by
  rw [TauCeti.valuationSphere_eq_sdiff]
  exact (isOpen_valuationBall m).sdiff (isCompact_valuationBall (m + 1)).isClosed

omit [Field K] [ValuativeRel K] [IsNonarchimedeanLocalField K]
  [MeasurableSpace K] [BorelSpace K] in
/-- If a distribution $v \in S'(K)$ is supported in an open set $\Omega$ and a locally constant
multiplier $\psi$ vanishes identically on $\Omega$, then $\psi v = 0$ in $S'(K)$. -/
theorem mulDist_eq_zero_of_hasDistSupportIn {v : DistributionSpace K} {Ω : Set K}
    (hΩ : IsOpen Ω) (hv : HasDistSupportIn v Ω) {ψ : K → ℂ} (hψ : IsLocallyConstant ψ)
    (hvanish : ∀ ξ ∈ Ω, ψ ξ = 0) :
    mulDist hψ v = 0 := by
  ext φ
  rw [mulDist_apply, LinearMap.zero_apply]
  refine hv (mulLocallyConstantTest hψ φ) ?_
  rw [Set.disjoint_left]
  intro ξ hξ_supp hξ_Ω
  have hsub : tsupport (mulLocallyConstantTest hψ φ).1 ⊆ Ωᶜ := by
    refine closure_minimal (fun η hη ↦ ?_) hΩ.isClosed_compl
    intro hη_Ω
    rw [Function.mem_support, mulLocallyConstantTest_apply, hvanish η hη_Ω, zero_mul] at hη
    exact hη rfl
  exact hsub hξ_supp hξ_Ω

omit [Field K] [ValuativeRel K] [IsNonarchimedeanLocalField K]
  [MeasurableSpace K] [BorelSpace K] in
/-- If a distribution $v \in S'(K)$ is supported in an open set $\Omega$ and a locally constant
multiplier $\psi$ equals $1$ on $\Omega$, then $\psi v = v$ in $S'(K)$. -/
theorem mulDist_eq_self_of_hasDistSupportIn {v : DistributionSpace K} {Ω : Set K}
    (hΩ : IsOpen Ω) (hv : HasDistSupportIn v Ω) {ψ : K → ℂ} (hψ : IsLocallyConstant ψ)
    (hone : ∀ ξ ∈ Ω, ψ ξ = 1) :
    mulDist hψ v = v := by
  ext φ
  rw [mulDist_apply, ← sub_eq_zero, ← map_sub]
  refine hv (mulLocallyConstantTest hψ φ - φ) ?_
  rw [Set.disjoint_left]
  intro ξ hξ_supp hξ_Ω
  have hsub : tsupport (mulLocallyConstantTest hψ φ - φ).1 ⊆ Ωᶜ := by
    refine closure_minimal (fun η hη ↦ ?_) hΩ.isClosed_compl
    intro hη_Ω
    rw [Function.mem_support, Submodule.coe_sub, Pi.sub_apply, mulLocallyConstantTest_apply,
      hone η hη_Ω, one_mul, sub_self] at hη
    exact hη rfl
  exact hsub hξ_supp hξ_Ω

omit [MeasurableSpace K] [BorelSpace K] in
private lemma canonicalDyadic_eq_zero_of_ne {j k : ℕ} (hjk : j ≠ k) :
    (j = 0 → ∀ ξ ∈ TauCeti.valuationBall K 0, canonicalDyadic K k ξ = 0) ∧
    (1 ≤ j → ∀ ξ ∈ TauCeti.valuationSphere K (-(j : ℤ)), canonicalDyadic K k ξ = 0) := by
  refine ⟨fun hj0 ξ hξ ↦ ?_, fun hj1 ξ hξ ↦ ?_⟩
  · subst hj0
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hjk.symm
    rw [canonicalDyadic_succ, Set.indicator_of_notMem]
    rw [TauCeti.valuationSphere_eq_sdiff, Set.mem_sdiff, not_and_or]
    right; push Not
    exact valuationBall_antitone' (by push_cast; omega) hξ
  · cases k with
    | zero =>
      rw [canonicalDyadic_zero, Set.indicator_of_notMem]
      intro hξ0
      rw [TauCeti.valuationSphere_eq_sdiff, Set.mem_sdiff] at hξ
      exact hξ.2 (valuationBall_antitone' (by omega) hξ0)
    | succ n =>
      rw [canonicalDyadic_succ, Set.indicator_of_notMem]
      intro hξk
      rw [TauCeti.mem_valuationSphere_iff] at hξ hξk
      have heq := hξ.symm.trans hξk
      rw [WithZero.exp_inj] at heq
      apply hjk
      omega

omit [MeasurableSpace K] [BorelSpace K] in
private lemma canonicalDyadic_eq_one_on_annulus (k : ℕ) :
    (k = 0 → ∀ ξ ∈ TauCeti.valuationBall K 0, canonicalDyadic K k ξ = 1) ∧
    (1 ≤ k → ∀ ξ ∈ TauCeti.valuationSphere K (-(k : ℤ)), canonicalDyadic K k ξ = 1) := by
  refine ⟨fun hk0 ξ hξ ↦ ?_, fun hk1 ξ hξ ↦ ?_⟩
  · subst hk0
    rw [canonicalDyadic_zero, Set.indicator_of_mem hξ, Pi.one_apply]
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    rw [canonicalDyadic_succ, Set.indicator_of_mem hξ, Pi.one_apply]

/-- Annihilation $\Delta_k w = 0$ when $j \ne k$ and $\mathcal{F}w$ is supported in the $j$-th
dyadic shell ($\Gamma^0$ for $j = 0$, or $\Gamma^j \setminus \Gamma^{j-1}$ for $j \ge 1$). -/
theorem lpProjDist_eq_zero_of_frequency_localized (fc : FundamentalChar K)
    {j k : ℕ} (hjk : j ≠ k) (w : DistributionSpace K)
    (hw0 : j = 0 → HasDistSupportIn (fourierDist fc w) (TauCeti.valuationBall K 0))
    (hwj : 1 ≤ j → HasDistSupportIn (fourierDist fc w) (TauCeti.valuationSphere K (-(j : ℤ)))) :
    lpProjDist fc k w = 0 := by
  have hmul :
      mulDist (TauCeti.mem_localSchwartz_iff.mp (canonicalDyadic_mem_testSpace K k)).1
        (fourierDist fc w) = 0 := by
    cases j with
    | zero =>
      exact mulDist_eq_zero_of_hasDistSupportIn (isOpen_valuationBall 0) (hw0 rfl) _
        ((canonicalDyadic_eq_zero_of_ne (K := K) hjk).1 rfl)
    | succ n =>
      exact mulDist_eq_zero_of_hasDistSupportIn
        (isOpen_valuationSphere (-((n + 1 : ℕ) : ℤ))) (hwj (by omega)) _
        ((canonicalDyadic_eq_zero_of_ne (K := K) hjk).2 (by omega))
  ext ψ
  rw [lpProjDist_apply, ← fourierDist_apply, ← mulDist_apply, hmul]
  simp

/-- Reproducing property $\Delta_k w = w$ when $\mathcal{F}w$ is supported in the $k$-th dyadic
shell ($\Gamma^0$ for $k = 0$, or $\Gamma^k \setminus \Gamma^{k-1}$ for $k \ge 1$). -/
theorem lpProjDist_eq_self_of_frequency_localized (fc : FundamentalChar K)
    (k : ℕ) (w : DistributionSpace K)
    (hw0 : k = 0 → HasDistSupportIn (fourierDist fc w) (TauCeti.valuationBall K 0))
    (hwk : 1 ≤ k → HasDistSupportIn (fourierDist fc w) (TauCeti.valuationSphere K (-(k : ℤ)))) :
    lpProjDist fc k w = w := by
  have hmul :
      mulDist (TauCeti.mem_localSchwartz_iff.mp (canonicalDyadic_mem_testSpace K k)).1
        (fourierDist fc w) = fourierDist fc w := by
    cases k with
    | zero =>
      exact mulDist_eq_self_of_hasDistSupportIn (isOpen_valuationBall 0) (hw0 rfl) _
        ((canonicalDyadic_eq_one_on_annulus (K := K) 0).1 rfl)
    | succ n =>
      exact mulDist_eq_self_of_hasDistSupportIn
        (isOpen_valuationSphere (-((n + 1 : ℕ) : ℤ))) (hwk (by omega)) _
        ((canonicalDyadic_eq_one_on_annulus (K := K) (n + 1)).2 (by omega))
  ext ψ
  rw [lpProjDist_apply, ← fourierDist_apply, ← mulDist_apply, hmul,
    fourierDist_apply, fourierTestElem_invFourierTestElem]

omit [MeasurableSpace K] [BorelSpace K] in
private lemma exists_valuationBall_subset_of_mem_nhds_zero {U : Set K} (hU : U ∈ 𝓝 (0 : K)) :
    ∃ m : ℤ, TauCeti.valuationBall K m ⊆ U := by
  let e : K ≃ₜ (Fin 1 → K) := (Homeomorph.funUnique (Fin 1) K).symm
  have hU1 : e.symm ⁻¹' U ∈ 𝓝 (0 : Fin 1 → K) := by
    refine e.symm.continuous.continuousAt.preimage_mem_nhds ?_
    simpa [e] using hU
  obtain ⟨m, hm⟩ := TauCeti.exists_localLatticeBox_subset_of_mem_nhds_zero hU1
  refine ⟨m, fun x hx ↦ ?_⟩
  have hx1 : e x ∈ TauCeti.localLatticeBox K 1 m :=
    TauCeti.mem_localLatticeBox_iff.mpr fun _ ↦ hx
  simpa [e] using hm hx1

private lemma borel_eq_generateFrom_compact_open :
    (‹MeasurableSpace K›) =
      MeasurableSpace.generateFrom {S : Set K | IsCompact S ∧ IsOpen S} := by
  rw [BorelSpace.measurable_eq (α := K), borel]
  refine le_antisymm (MeasurableSpace.generateFrom_le fun U hU ↦ ?_)
    (MeasurableSpace.generateFrom_le fun S hS ↦ MeasurableSpace.measurableSet_generateFrom hS.2)
  obtain ⟨ϖ, hϖ⟩ := TauCeti.normalizedValuation_surjective (K := K) (.ofAdd 1)
  let B : ℤ × ℕ → Set K := fun p ↦ cosetReps ϖ hϖ p.1 p.2 +ᵥ TauCeti.valuationBall K p.1
  let I := {p : ℤ × ℕ // B p ⊆ U}
  have hU_eq : U = ⋃ q : I, B q.1 := by
    ext x
    simp only [mem_iUnion]
    refine ⟨fun hx ↦ ?_, fun ⟨q, hxq⟩ ↦ q.2 hxq⟩
    have hnhds : {u : K | x + u ∈ U} ∈ 𝓝 (0 : K) := by
      have hcont : ContinuousAt (fun u : K ↦ x + u) 0 :=
        (continuous_const.add continuous_id).continuousAt
      exact hcont.preimage_mem_nhds (by simpa using hU.mem_nhds hx)
    obtain ⟨i, hi⟩ := exists_valuationBall_subset_of_mem_nhds_zero hnhds
    have hx_univ : x ∈ ⋃ k : ℕ, cosetReps ϖ hϖ i k +ᵥ TauCeti.valuationBall K i := by
      rw [cosetReps_iUnion_eq ϖ hϖ i]
      exact mem_univ x
    rcases mem_iUnion.mp hx_univ with ⟨k, hxk⟩
    have hcoset_sub : cosetReps ϖ hϖ i k +ᵥ TauCeti.valuationBall K i ⊆ U := by
      rcases hxk with ⟨v, hv, hxv⟩
      intro y hy
      rcases hy with ⟨w, hw, rfl⟩
      have hy_eq : cosetReps ϖ hϖ i k + w = x + (w - v) := by
        dsimp only at hxv; rw [vadd_eq_add] at hxv
        calc cosetReps ϖ hϖ i k + w
          _ = (cosetReps ϖ hϖ i k + v) + (w - v) := by abel
          _ = x + (w - v) := by rw [hxv]
      dsimp only; rw [vadd_eq_add, hy_eq]
      refine hi ?_
      rw [sub_eq_add_neg]
      exact TauCeti.add_mem_valuationBall hw (TauCeti.neg_mem_valuationBall hv)
    exact ⟨⟨(i, k), hcoset_sub⟩, hxk⟩
  rw [hU_eq]
  refine MeasurableSet.iUnion fun q ↦ MeasurableSpace.measurableSet_generateFrom ?_
  exact ⟨(isCompact_valuationBall q.1.1).vadd _, (isOpen_valuationBall q.1.1).vadd _⟩

/-- Uniqueness of locally integrable representatives in $S'(K)$: if
`ofLocallyIntegrable f hf = ofLocallyIntegrable g hg`, then $f = g$ almost everywhere with
respect to `TauCeti.localAddHaar K`. -/
theorem ae_eq_of_ofLocallyIntegrable_eq {f g : K → ℂ}
    (hf : LocallyIntegrable f (TauCeti.localAddHaar K))
    (hg : LocallyIntegrable g (TauCeti.localAddHaar K))
    (h : ofLocallyIntegrable f hf = ofLocallyIntegrable g hg) :
    f =ᵐ[TauCeti.localAddHaar K] g := by
  let μ := TauCeti.localAddHaar K
  let B : ℕ → Set K := fun n ↦ TauCeti.valuationBall K (-(n : ℤ))
  have huniv : (⋃ n : ℕ, B n) = Set.univ := by
    ext x
    simp only [mem_iUnion, mem_univ, iff_true]
    rcases eq_or_ne x 0 with rfl | hx
    · exact ⟨0, TauCeti.zero_mem_valuationBall 0⟩
    · set k : ℤ := (TauCeti.normalizedValuation K (Units.mk0 x hx)).toAdd
      refine ⟨(-k).toNat, Or.inr ?_⟩
      have hc := TauCeti.normalizedValuationWithZero_coe (Units.mk0 x hx)
      rw [Units.val_mk0] at hc
      rw [hc, ← ofAdd_toAdd (TauCeti.normalizedValuation K (Units.mk0 x hx)),
        ← WithZero.exp_eq_coe_ofAdd]
      exact WithZero.exp_le_exp.mpr (by omega)
  change f =ᵐ[μ] g
  rw [← Measure.restrict_univ (μ := μ), ← huniv, EventuallyEq, ae_iff,
    Measure.restrict_apply' (MeasurableSet.iUnion fun n ↦ (isOpen_valuationBall _).measurableSet),
    Set.inter_iUnion, measure_iUnion_null_iff]
  intro n
  rw [← Measure.restrict_apply' (isOpen_valuationBall _).measurableSet]
  change f =ᵐ[μ.restrict (B n)] g
  let μn : Measure K := μ.restrict (B n)
  have hfin_Bn : μ (B n) < ⊤ := (isCompact_valuationBall (-(n : ℤ))).measure_lt_top
  have hfin_μn : IsFiniteMeasure μn := ⟨by simpa [μn] using hfin_Bn⟩
  have hint_f : Integrable f μn :=
    hf.integrableOn_isCompact (isCompact_valuationBall (-(n : ℤ)))
  have hint_g : Integrable g μn :=
    hg.integrableOn_isCompact (isCompact_valuationBall (-(n : ℤ)))
  have hset_int_co : ∀ S : Set K, IsCompact S → IsOpen S →
      ∫ x in S, (f x - g x) ∂μn = 0 := by
    intro S hS_comp hS_open
    have hSB_comp : IsCompact (S ∩ B n) :=
      hS_comp.inter_right (isCompact_valuationBall (-(n : ℤ))).isClosed
    have hSB_open : IsOpen (S ∩ B n) :=
      hS_open.inter (isOpen_valuationBall (-(n : ℤ)))
    let φ : TestSpace K :=
      ⟨(S ∩ B n).indicator 1,
        TauCeti.localSchwartz_indicator_isCompact_isOpen hSB_comp hSB_open 1⟩
    have heval := congrArg (fun u : DistributionSpace K ↦ u φ) h
    rw [ofLocallyIntegrable_apply, ofLocallyIntegrable_apply] at heval
    have hrew (u : K → ℂ) :
        (∫ x, u x * φ.1 x ∂μ) = ∫ x in S ∩ B n, u x ∂μ := by
      have hind (x : K) :
          u x * (S ∩ B n).indicator (1 : K → ℂ) x =
            (S ∩ B n).indicator u x := by
        by_cases hx : x ∈ S ∩ B n <;> simp [hx]
      change (∫ x, u x * (S ∩ B n).indicator (1 : K → ℂ) x ∂μ) = _
      simp_rw [hind]
      rw [integral_indicator hSB_open.measurableSet]
    rw [hrew f, hrew g] at heval
    have hrestr : (∫ x in S, (f - g) x ∂μn) =
        ∫ x in S ∩ B n, (f x - g x) ∂μ := by
      rw [Measure.restrict_restrict hS_open.measurableSet]
      rfl
    change ∫ x in S, (f - g) x ∂μn = 0
    rw [hrestr, integral_sub
      (hf.integrableOn_isCompact hSB_comp) (hg.integrableOn_isCompact hSB_comp), heval, sub_self]
  have huniv_zero : ∫ x, (f - g) x ∂μn = 0 := by
    rw [← setIntegral_univ]
    have huniv_eq : (∫ x in (Set.univ : Set K), (f - g) x ∂μn) =
        ∫ x in B n, (f - g) x ∂μn := by
      dsimp only [μn]
      rw [Measure.restrict_restrict MeasurableSet.univ, Set.univ_inter,
        Measure.restrict_restrict (isOpen_valuationBall _).measurableSet, Set.inter_self]
    rw [huniv_eq]
    exact hset_int_co (B n) (isCompact_valuationBall _) (isOpen_valuationBall _)
  have hpi : IsPiSystem {S : Set K | IsCompact S ∧ IsOpen S} := by
    rintro S₁ ⟨h1c, h1o⟩ S₂ ⟨h2c, h2o⟩ _
    exact ⟨h1c.inter_right h2c.isClosed, h1o.inter h2o⟩
  have hset_int_all : ∀ S : Set K, MeasurableSet S → ∫ x in S, f x ∂μn = ∫ x in S, g x ∂μn := by
    intro S hS
    have hzero : ∫ x in S, (f - g) x ∂μn = 0 := by
      refine MeasurableSpace.induction_on_inter
        (C := fun T _ ↦ ∫ x in T, (f - g) x ∂μn = 0)
        borel_eq_generateFrom_compact_open hpi
        (by simp)
        (fun T hT ↦ hset_int_co T hT.1 hT.2)
        (fun T hTm ih ↦ ?_)
        (fun T_seq hdisj hTm ih ↦ ?_) S hS
      · have hcompl := integral_add_compl hTm (hint_f.sub hint_g)
        rw [ih, zero_add, huniv_zero] at hcompl
        exact hcompl
      · rw [integral_iUnion hTm hdisj (hint_f.sub hint_g).integrableOn]
        simp_rw [ih]
        exact tsum_zero
    rw [← sub_eq_zero, ← integral_sub hint_f.integrableOn hint_g.integrableOn]
    exact hzero
  exact MeasureTheory.ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
    (fun S _ _ ↦ hint_f.integrableOn)
    (fun S _ _ ↦ hint_g.integrableOn)
    (fun S hS _ ↦ hset_int_all S hS)

/-- Almost-everywhere identification $\Delta_k u = f_k$ for the weak-$*$ limit $u$ of a
frequency-localized sequence $u_j = \Lambda_{f_j}$. -/
theorem lpProjFn_ae_eq_of_frequency_localized_tsum (fc : FundamentalChar K)
    (u_j : ℕ → DistributionSpace K) (f_j : ℕ → K → ℂ)
    (hf_j : ∀ j : ℕ, LocallyIntegrable (f_j j) (TauCeti.localAddHaar K))
    (hu_rep : ∀ j : ℕ, u_j j = ofLocallyIntegrable (f_j j) (hf_j j))
    (hu0_supp : HasDistSupportIn (fourierDist fc (u_j 0)) (TauCeti.valuationBall K 0))
    (huj_supp : ∀ j : ℕ, 1 ≤ j →
      HasDistSupportIn (fourierDist fc (u_j j)) (TauCeti.valuationSphere K (-(j : ℤ))))
    (u : DistributionSpace K)
    (hu_lim : ∀ ψ : TestSpace K,
      Tendsto (fun N : ℕ ↦ ∑ j ∈ Finset.range (N + 1), u_j j ψ) atTop (𝓝 (u ψ)))
    (k : ℕ) :
    lpProjFn fc k u =ᵐ[TauCeti.localAddHaar K] f_j k := by
  have hproj_u : lpProjDist fc k u = u_j k := by
    ext ψ
    let η : TestSpace K :=
      fourierTestElem fc
        (mulLocallyConstantTest
          (TauCeti.mem_localSchwartz_iff.mp (canonicalDyadic_mem_testSpace K k)).1
          (invFourierTestElem fc ψ))
    have hconst : ∀ N : ℕ, k ≤ N → (∑ j ∈ Finset.range (N + 1), u_j j η) = u_j k ψ := by
      intro N hkN
      rw [Finset.sum_eq_single k]
      · have hself := lpProjDist_eq_self_of_frequency_localized fc k (u_j k)
          (fun hk0 ↦ hk0 ▸ hu0_supp) (fun hk1 ↦ huj_supp k hk1)
        exact congrArg (fun w : DistributionSpace K ↦ w ψ) hself
      · intro j _ hjk
        have hzero := lpProjDist_eq_zero_of_frequency_localized fc hjk (u_j j)
          (fun hj0 ↦ hj0 ▸ hu0_supp) (fun hj1 ↦ huj_supp j hj1)
        exact congrArg (fun w : DistributionSpace K ↦ w ψ) hzero
      · intro hk_not
        exfalso
        exact hk_not (Finset.mem_range.mpr (by omega))
    exact tendsto_nhds_unique (hu_lim η)
      (tendsto_atTop_of_eventually_const (i₀ := k) hconst)
  have hrep_eq :
      ofLocallyIntegrable (lpProjFn fc k u) (locallyIntegrable_lpProjFn fc k u) =
        ofLocallyIntegrable (f_j k) (hf_j k) := by
    rw [lpProjFn_represents_lpProjDist, hproj_u, hu_rep k]
  exact ae_eq_of_ofLocallyIntegrable_eq (locallyIntegrable_lpProjFn fc k u) (hf_j k) hrep_eq

/-- `Proposition 4.1`: for any frequency-localized sequence $\{u_j\}_{j=0}^\infty$
in $S'(K)$ converging weak-$*$ to $u$ with $u_j = \Lambda_{f_j}$,
$$\|u\|_{B_{rt}^s(K)} \le \|\{q^{sj} \|f_j\|_{L^r(K)}\}_{j \ge 0}\|_{\ell^t}$$
(with sharp constant $c = 1$). -/
theorem besov_tsum_bound_of_frequency_localized (fc : FundamentalChar K)
    (s : ℝ) (r t : ℝ≥0∞)
    (u_j : ℕ → DistributionSpace K) (f_j : ℕ → K → ℂ)
    (hf_j : ∀ j : ℕ, LocallyIntegrable (f_j j) (TauCeti.localAddHaar K))
    (hu_rep : ∀ j : ℕ, u_j j = ofLocallyIntegrable (f_j j) (hf_j j))
    (hu0_supp : HasDistSupportIn (fourierDist fc (u_j 0)) (TauCeti.valuationBall K 0))
    (huj_supp : ∀ j : ℕ, 1 ≤ j →
      HasDistSupportIn (fourierDist fc (u_j j)) (TauCeti.valuationSphere K (-(j : ℤ))))
    (u : DistributionSpace K)
    (hu_lim : ∀ ψ : TestSpace K,
      Tendsto (fun N : ℕ ↦ ∑ j ∈ Finset.range (N + 1), u_j j ψ) atTop (𝓝 (u ψ))) :
    besovENorm fc s r t u ≤
      MeasureTheory.eLpNorm
        (fun j : ℕ ↦ ENNReal.ofReal (residueCard K ^ (s * (j : ℝ))) *
          MeasureTheory.eLpNorm (f_j j) r (TauCeti.localAddHaar K))
        t Measure.count := by
  refine le_of_eq ?_
  rw [besovENorm_def]
  congr 1
  ext k
  have hae := lpProjFn_ae_eq_of_frequency_localized_tsum fc u_j f_j hf_j hu_rep
    hu0_supp huj_supp u hu_lim k
  rw [MeasureTheory.eLpNorm_congr_ae hae]

end FrequencyLocalizedSeries

/-! ### Concrete $2$-adic Errata Counterexamples -/

section PadicErrataCounterexamples

noncomputable section

/-- Local Borel measurable space instance on $\mathbb{Q}_2$. -/
local instance instMeasurableSpacePadicTwo : MeasurableSpace ℚ_[2] := borel ℚ_[2]

/-- Local Borel space compatibility instance on $\mathbb{Q}_2$. -/
local instance instBorelSpacePadicTwo : BorelSpace ℚ_[2] := ⟨rfl⟩

private lemma residueCard_padic_two : residueCard ℚ_[2] = 2 := by
  rw [residueCard_def, Padic.natCard_residueField 2]
  norm_num

private lemma localAddHaar_real_valuationSphere_padic_two (j : ℕ) :
    (TauCeti.localAddHaar ℚ_[2]).real (TauCeti.valuationSphere ℚ_[2] (-(j : ℤ))) =
      (2 : ℝ) ^ ((j : ℝ) - 1) := by
  have hsphere : TauCeti.valuationSphere ℚ_[2] (-(j : ℤ)) =
      TauCeti.valuationBall ℚ_[2] (-(j : ℤ)) \
        TauCeti.valuationBall ℚ_[2] (-(j : ℤ) + 1) :=
    TauCeti.valuationSphere_eq_sdiff _
  have hsub : TauCeti.valuationBall ℚ_[2] (-(j : ℤ) + 1) ⊆
      TauCeti.valuationBall ℚ_[2] (-(j : ℤ)) :=
    valuationBall_antitone' (by omega)
  rw [hsphere, measureReal_sdiff (μ := TauCeti.localAddHaar ℚ_[2]) hsub
    (isOpen_valuationBall (K := ℚ_[2]) _).measurableSet
    (isCompact_valuationBall (K := ℚ_[2]) _).measure_ne_top,
    localAddHaar_real_valuationBall, localAddHaar_real_valuationBall, residueCard_padic_two]
  have h1 : (2 : ℝ) ^ (-(-(j : ℤ))) = (2 : ℝ) ^ (j : ℝ) := by
    rw [neg_neg, zpow_natCast, Real.rpow_natCast]
  have h2 : (2 : ℝ) ^ (-(-(j : ℤ) + 1)) = (2 : ℝ) ^ ((j : ℝ) - 1) := by
    have hexp : -(-(j : ℤ) + 1) = (j : ℤ) - 1 := by ring
    rw [hexp, ← Real.rpow_intCast, Int.cast_sub, Int.cast_natCast, Int.cast_one]
  rw [h1, h2]
  have hsplit : (2 : ℝ) ^ (j : ℝ) = (2 : ℝ) ^ ((j : ℝ) - 1) * 2 := by
    have h2 : (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
    conv_rhs => rhs; rw [h2]
    rw [← Real.rpow_add (by norm_num)]
    congr 1
    ring
  linarith

/-- Erratum counterexample 1 (`Section 2.4`, lines 420 and 442): on $\mathbb{Q}_2$
with $s = 1$, $x = 0$, and any $j \ge 2$, the $1$-order $p$-type derivative of
$\widecheck{\phi}_j$ at $0$ satisfies
$|(\widecheck{\phi}_j)^{\langle 1 \rangle}(0)| = 2^{2j - 1} > 1 = q^{-j + j \cdot 1}$,
refuting the printed exponent $-j + js$ (the true exponent is $j + js$). -/
theorem errata_canonicalDyadic_pTypeDeriv_counterexample {j : ℕ} (hj : 2 ≤ j) :
    residueCard ℚ_[2] ^ (-(j : ℝ) + (j : ℝ) * 1) <
      ‖pTypeDeriv (fundamentalCharPadic 2) 1
        (invFourierTest (fundamentalCharPadic 2) (canonicalDyadic ℚ_[2] j)) 0‖ := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  let fc := fundamentalCharPadic 2
  let μ := TauCeti.localAddHaar ℚ_[2]
  let S := TauCeti.valuationSphere ℚ_[2] (-((n + 1 : ℕ) : ℤ))
  have hS_meas : MeasurableSet S :=
    (isOpen_valuationSphere (-((n + 1 : ℕ) : ℤ))).measurableSet
  have hderiv :
      pTypeDeriv fc 1 (invFourierTest fc (canonicalDyadic ℚ_[2] (n + 1))) 0 =
        ∫ ξ, ((japaneseBracket ℚ_[2] ξ ^ (1 : ℝ) : ℝ) : ℂ) * fc.χ (0 * ξ) *
          canonicalDyadic ℚ_[2] (n + 1) ξ ∂μ := by
    rw [pTypeDeriv_def]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
    dsimp only
    have hinner :
        (∫ t, ((japaneseBracket ℚ_[2] ξ ^ (1 : ℝ) : ℝ) : ℂ) *
          invFourierTest fc (canonicalDyadic ℚ_[2] (n + 1)) t *
          star (fc.χ (ξ * (t - 0))) ∂μ) =
          ((japaneseBracket ℚ_[2] ξ ^ (1 : ℝ) : ℝ) : ℂ) *
            fourierTest fc (invFourierTest fc (canonicalDyadic ℚ_[2] (n + 1))) ξ := by
      rw [fourierTest_def, ← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
      simp only [sub_zero, mul_assoc]
    rw [hinner,
      congrFun (fourierTest_invFourierTest fc (canonicalDyadic_mem_testSpace ℚ_[2] (n + 1))) ξ,
      zero_mul, AddChar.map_zero_eq_one, mul_one]
  have hint_eq :
      (∫ ξ, ((japaneseBracket ℚ_[2] ξ ^ (1 : ℝ) : ℝ) : ℂ) * fc.χ (0 * ξ) *
        canonicalDyadic ℚ_[2] (n + 1) ξ ∂μ) =
        ∫ ξ, S.indicator
          (fun _ ↦ (((2 : ℝ) ^ (((n + 1 : ℕ) : ℝ)) : ℝ) : ℂ)) ξ ∂μ := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
    simp only [canonicalDyadic_succ, zero_mul, AddChar.map_zero_eq_one, mul_one, Real.rpow_one]
    by_cases hξ : ξ ∈ S
    · rw [Set.indicator_of_mem hξ, Set.indicator_of_mem hξ, Pi.one_apply, mul_one]
      have habs := TauCeti.mem_valuationSphere_iff_normalizedAbsoluteValue_eq.mp hξ
      rw [neg_neg] at habs
      have habs_real : localAbs ℚ_[2] ξ = (2 : ℝ) ^ (((n + 1 : ℕ) : ℝ)) := by
        rw [localAbs_def, habs, NNRat.cast_zpow, NNRat.cast_natCast,
          Padic.natCard_residueField 2, zpow_natCast, Real.rpow_natCast]
        norm_num
      have hjb : japaneseBracket ℚ_[2] ξ = (2 : ℝ) ^ (((n + 1 : ℕ) : ℝ)) := by
        rw [japaneseBracket_def, habs_real, max_eq_right]
        exact Real.one_le_rpow (by norm_num) (Nat.cast_nonneg _)
      rw [hjb]
    · rw [Set.indicator_of_notMem hξ, Set.indicator_of_notMem hξ, mul_zero]
  rw [hderiv, hint_eq, integral_indicator_const _ hS_meas, Complex.real_smul,
    ← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg measureReal_nonneg (Real.rpow_nonneg (by norm_num) _)),
    localAddHaar_real_valuationSphere_padic_two (n + 1),
    ← Real.rpow_add (by norm_num), residueCard_padic_two]
  have hlhs : (2 : ℝ) ^ (-(((n + 1 : ℕ) : ℝ)) + (((n + 1 : ℕ) : ℝ)) * 1) = 1 := by
    have hexp : -(((n + 1 : ℕ) : ℝ)) + (((n + 1 : ℕ) : ℝ)) * 1 = 0 := by ring
    rw [hexp, Real.rpow_zero]
  rw [hlhs]
  refine Real.one_lt_rpow (by norm_num) ?_
  have hn1 : (2 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast hj
  linarith

/-- Erratum counterexample 2 (`Section 4`, line 722): on $\mathbb{Q}_2$ with
$\lambda = 1$ and any $k \ge 2$,
$\|\phi_k \mid H^1_2(\mathbb{Q}_2)\| \ge 2^{(k-2)/2} > 2^{-(k-1)/2} = q^{-(k-1)(1 - 1/2)}$,
refuting inequality `Eq. (4.5)` in the proof of `Proposition 4.1`. -/
theorem errata_canonicalDyadic_sobolevH2_counterexample {k : ℕ} (hk : 2 ≤ k) :
    residueCard ℚ_[2] ^ (-((k : ℝ) - 1) * (1 - 1 / 2)) <
      sobolevH2Norm 1 (fourierTest (fundamentalCharPadic 2) (canonicalDyadic ℚ_[2] k)) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  let fc := fundamentalCharPadic 2
  let μ := TauCeti.localAddHaar ℚ_[2]
  let B := TauCeti.valuationBall ℚ_[2] ((n + 1 : ℕ) : ℤ)
  have hB_meas : MeasurableSet B := (isOpen_valuationBall (K := ℚ_[2]) _).measurableSet
  have hft_on_B : ∀ ξ ∈ B,
      fourierTest fc (canonicalDyadic ℚ_[2] (n + 1)) ξ =
        (((2 : ℝ) ^ (n : ℝ) : ℝ) : ℂ) := by
    intro ξ hξ
    have hsphere : canonicalDyadic ℚ_[2] (n + 1) =
        (TauCeti.valuationBall ℚ_[2] (-((n + 1 : ℕ) : ℤ))).indicator 1 -
          (TauCeti.valuationBall ℚ_[2] (-(n : ℤ))).indicator 1 := by
      ext η
      rw [canonicalDyadic_succ, Pi.sub_apply, TauCeti.valuationSphere_eq_sdiff]
      have hball_eq :
          TauCeti.valuationBall ℚ_[2] (-((n + 1 : ℕ) : ℤ) + 1) =
            TauCeti.valuationBall ℚ_[2] (-(n : ℤ)) := by
        congr 1; push_cast; ring
      rw [hball_eq]
      by_cases h1 : η ∈ TauCeti.valuationBall ℚ_[2] (-((n + 1 : ℕ) : ℤ))
      · by_cases h2 : η ∈ TauCeti.valuationBall ℚ_[2] (-(n : ℤ))
        · rw [Set.indicator_of_notMem (fun h : η ∈ _ ∧ η ∉ _ ↦ h.2 h2),
            Set.indicator_of_mem h1, Set.indicator_of_mem h2, Pi.one_apply, sub_self]
        · rw [Set.indicator_of_mem (show η ∈ _ ∧ η ∉ _ from ⟨h1, h2⟩),
            Set.indicator_of_mem h1, Set.indicator_of_notMem h2, sub_zero]
      · have h2 : η ∉ TauCeti.valuationBall ℚ_[2] (-(n : ℤ)) := fun h ↦
          h1 (valuationBall_antitone' (by push_cast; omega) h)
        rw [Set.indicator_of_notMem (fun h : η ∈ _ ∧ η ∉ _ ↦ h1 h.1),
          Set.indicator_of_notMem h1, Set.indicator_of_notMem h2, sub_zero]
    have hlin : fourierTest fc (canonicalDyadic ℚ_[2] (n + 1)) ξ =
        fourierTest fc ((TauCeti.valuationBall ℚ_[2] (-((n + 1 : ℕ) : ℤ))).indicator 1) ξ -
          fourierTest fc ((TauCeti.valuationBall ℚ_[2] (-(n : ℤ))).indicator 1) ξ := by
      rw [hsphere, fourierTest_def, fourierTest_def, fourierTest_def]
      simp_rw [Pi.sub_apply, sub_mul]
      have hc : Continuous (fun η : ℚ_[2] ↦ star (fc.χ (ξ * η))) :=
        continuous_star.comp (fc.isSmoothUnitary.1.comp (continuous_const.mul continuous_id))
      have hi (m : ℤ) : Integrable
          (fun η ↦ (TauCeti.valuationBall ℚ_[2] m).indicator (1 : ℚ_[2] → ℂ) η *
            star (fc.χ (ξ * η))) μ := by
        have hmem := TauCeti.mem_localSchwartz_iff.mp
          (TauCeti.localSchwartz_indicator_isCompact_isOpen
            (isCompact_valuationBall (K := ℚ_[2]) m)
            (isOpen_valuationBall (K := ℚ_[2]) m) (1 : ℂ))
        exact (hmem.1.continuous.mul hc).integrable_of_hasCompactSupport hmem.2.mul_right
      exact integral_sub (hi (-((n + 1 : ℕ) : ℤ))) (hi (-(n : ℤ)))
    have hξ_prev : ξ ∈ TauCeti.valuationBall ℚ_[2] (n : ℤ) :=
      valuationBall_antitone' (by push_cast; omega) hξ
    rw [hlin, fourierTest_indicator_valuationBall, fourierTest_indicator_valuationBall]
    simp only [Pi.smul_apply, smul_eq_mul, neg_neg,
      Set.indicator_of_mem hξ_prev, Pi.one_apply, mul_one, residueCard_padic_two,
      zpow_natCast, Real.rpow_natCast]
    push_cast
    have hξ' : ξ ∈ TauCeti.valuationBall ℚ_[2] ((n : ℤ) + 1) := by
      convert hξ using 2
      push_cast
      ring
    rw [Set.indicator_of_mem hξ', Pi.one_apply, mul_one, pow_succ]
    ring
  have hjb_on_B : ∀ ξ ∈ B, japaneseBracket ℚ_[2] ξ = 1 := by
    intro ξ hξ
    rw [japaneseBracket_def, max_eq_left]
    have hle := TauCeti.mem_valuationBall_iff_normalizedAbsoluteValue_le.mp hξ
    rw [Padic.natCard_residueField 2] at hle
    rw [localAbs_def]
    have hle' : (TauCeti.normalizedAbsoluteValue ℚ_[2] ξ : ℝ) ≤
        ((2 : ℚ≥0) ^ (-((n + 1 : ℕ) : ℤ)) : ℚ≥0) := by
      exact_mod_cast hle
    refine hle'.trans ?_
    push_cast
    exact zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
  let c : ℝ := (2 : ℝ) ^ (((n : ℝ) - 1) / 2)
  have hc_pos : 0 < c := Real.rpow_pos_of_pos (by norm_num) _
  have hlower_enorm :
      ENNReal.ofReal c ≤
        sobolevH2ENorm 1 (fourierTest fc (canonicalDyadic ℚ_[2] (n + 1))) := by
    have hpt : ∀ ξ : ℚ_[2],
        ‖B.indicator (fun _ ↦ (((2 : ℝ) ^ (n : ℝ) : ℝ) : ℂ)) ξ‖ₑ ≤
          ‖((japaneseBracket ℚ_[2] ξ ^ (1 : ℝ) : ℝ) : ℂ) *
            fourierTest fc (canonicalDyadic ℚ_[2] (n + 1)) ξ‖ₑ := by
      intro ξ
      by_cases hξ : ξ ∈ B
      · rw [Set.indicator_of_mem hξ, hjb_on_B ξ hξ, Real.rpow_one, Complex.ofReal_one, one_mul,
          hft_on_B ξ hξ]
      · rw [Set.indicator_of_notMem hξ, eNorm_zero]
        exact bot_le
    have hmono := MeasureTheory.eLpNorm_mono_eNorm (p := 2) (μ := μ)
      (aestronglyMeasurable_const.indicator hB_meas) hpt
    rw [MeasureTheory.eLpNorm_indicator_const hB_meas.nullMeasurableSet
      (by norm_num : (2 : ℝ≥0∞) ≠ 0) ENNReal.ofNat_ne_top] at hmono
    have hind_norm :
        ‖(((2 : ℝ) ^ (n : ℝ) : ℝ) : ℂ)‖ₑ * μ B ^ (1 / (2 : ℝ≥0∞).toReal) =
          ENNReal.ofReal c := by
      rw [← ofReal_norm, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg (by norm_num) _),
        TauCeti.localAddHaar_valuationBall, Padic.natCard_residueField 2, ENNReal.toReal_ofNat]
      have hμB : ((2 : ℕ) : ℝ≥0∞) ^ (-((n + 1 : ℕ) : ℤ)) =
          ENNReal.ofReal ((2 : ℝ) ^ (-((n + 1 : ℕ) : ℝ))) := by
        rw [ENNReal.zpow_neg, zpow_natCast, Nat.cast_ofNat, ← ENNReal.ofReal_ofNat 2,
          ← ENNReal.ofReal_pow (by norm_num),
          ← ENNReal.ofReal_inv_of_pos (by positivity),
          ← Real.rpow_natCast, ← Real.rpow_neg (by norm_num)]
      have hrpow :
          ENNReal.ofReal ((2 : ℝ) ^ (-((n + 1 : ℕ) : ℝ))) ^ (1 / (2 : ℝ)) =
            ENNReal.ofReal (((2 : ℝ) ^ (-((n + 1 : ℕ) : ℝ))) ^ (1 / (2 : ℝ))) :=
        ENNReal.ofReal_rpow_of_pos (by positivity)
      rw [hμB, hrpow,
        ← ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num) _),
        ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num)]
      congr 2
      push_cast
      ring
    rw [hind_norm] at hmono
    exact hmono
  have hlt_top :
      sobolevH2ENorm 1 (fourierTest fc (canonicalDyadic ℚ_[2] (n + 1))) < ⊤ := by
    have hft_mem := fourierTest_mem fc (canonicalDyadic_mem_testSpace ℚ_[2] (n + 1))
    have hft_cont := (TauCeti.mem_localSchwartz_iff.mp hft_mem).1.continuous
    have hft_supp := (TauCeti.mem_localSchwartz_iff.mp hft_mem).2
    have hjb_cont : Continuous (fun ξ : ℚ_[2] ↦ ((japaneseBracket ℚ_[2] ξ ^ (1 : ℝ) : ℝ) : ℂ)) := by
      simp_rw [Real.rpow_one]
      refine Complex.continuous_ofReal.comp (continuous_const.max ?_)
      rw [continuous_iff_continuousAt]
      intro ξ₀
      rcases eq_or_ne ξ₀ 0 with rfl | hξ₀
      · rw [ContinuousAt, localAbs_zero, Metric.tendsto_nhds]
        intro ε hε
        obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (2 : ℝ)⁻¹ < 1)
        filter_upwards [(isOpen_valuationBall (K := ℚ_[2]) (N : ℤ)).mem_nhds
          (TauCeti.zero_mem_valuationBall _)] with ξ hξ
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (localAbs_nonneg ℚ_[2] ξ)]
        have hle := TauCeti.mem_valuationBall_iff_normalizedAbsoluteValue_le.mp hξ
        rw [Padic.natCard_residueField 2] at hle
        rw [localAbs_def]
        have hle' : (TauCeti.normalizedAbsoluteValue ℚ_[2] ξ : ℝ) ≤ (2 : ℝ)⁻¹ ^ N := by
          have h1 : (TauCeti.normalizedAbsoluteValue ℚ_[2] ξ : ℝ) ≤
              ((2 : ℚ≥0) ^ (-(N : ℤ)) : ℚ≥0) := by exact_mod_cast hle
          refine h1.trans ?_
          push_cast
          rw [zpow_neg, zpow_natCast, inv_pow]
        exact lt_of_le_of_lt hle' hN
      · have hnorm_cont : Continuous (fun ξ : ℚ_[2] ↦ ‖ξ‖) := continuous_norm
        have habs_eq : localAbs ℚ_[2] = fun ξ : ℚ_[2] ↦ ‖ξ‖ := by
          ext ξ
          rw [localAbs_def]
          exact congrArg ((↑) : ℝ≥0 → ℝ) (Padic.normalizedAbsoluteValue_eq_nnnorm 2 ξ)
        rw [habs_eq]
        exact hnorm_cont.continuousAt
    exact ((hjb_cont.mul hft_cont).memLp_of_hasCompactSupport (μ := μ)
      hft_supp.mul_left).eLpNorm_lt_top
  rw [residueCard_padic_two]
  have hreal_le : c ≤
      sobolevH2Norm 1 (fourierTest fc (canonicalDyadic ℚ_[2] (n + 1))) := by
    change c ≤ (sobolevH2ENorm 1 (fourierTest fc (canonicalDyadic ℚ_[2] (n + 1)))).toReal
    rw [← ENNReal.toReal_ofReal hc_pos.le]
    exact (ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top hlt_top.ne).mpr hlower_enorm
  refine lt_of_lt_of_le ?_ hreal_le
  refine Real.rpow_lt_rpow_of_exponent_lt (by norm_num) ?_
  have hn1 : (2 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast hk
  push_cast at hn1 ⊢
  linarith

private lemma le_eLpNorm_two_count (g : ℕ → ℝ≥0∞) (j : ℕ) :
    g j ≤ MeasureTheory.eLpNorm g 2 Measure.count := by
  have h1 : g j = ((g j) ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := by
    rw [← ENNReal.rpow_mul, mul_one_div_cancel (by norm_num : (2 : ℝ) ≠ 0), ENNReal.rpow_one]
  rw [h1, MeasureTheory.eLpNorm_eq_eLpNorm' (by norm_num) ENNReal.ofNat_ne_top
    Measurable.of_discrete.aestronglyMeasurable, MeasureTheory.eLpNorm'_eq_lintegral_eNorm,
    ENNReal.toReal_ofNat, lintegral_count]
  simp only [eNorm_eq_self]
  exact ENNReal.rpow_le_rpow (le_tsum (fun a ↦ (g a) ^ (2 : ℝ)) j) (by norm_num)

/-- Erratum counterexample 3 (`Section 4`, line 689): on $\mathbb{Q}_2$ with
$r = t = 2$, $s = 1$, $j = 1$, and $u_0 = \Lambda_{\mathbf{1}_{\mathfrak{P}^0}}$,
$u_0$ is supported in $\mathfrak{P}^0$ with $0 < \|u_0\|_{B_{22}^1(\mathbb{Q}_2)} < \infty$,
yet every translate-dilate $\tau_{z^{k,0}} (T_1 u_0)$ ($k \in \mathbb{N}_0$) has the same
strictly positive $B_{22}^1(\mathbb{Q}_2)$ quasi-norm, so the $\ell^2$ sum over $k \in \mathbb{N}_0$
diverges to $\infty$. -/
theorem errata_unlocalized_dilation_series_counterexample :
    ∃ (u₀ : DistributionSpace ℚ_[2]),
      HasDistSupportIn u₀ (TauCeti.valuationBall ℚ_[2] 0) ∧
      0 < besovENorm (fundamentalCharPadic 2) 1 2 2 u₀ ∧
      besovENorm (fundamentalCharPadic 2) 1 2 2 u₀ < ⊤ ∧
      (∀ k : ℕ,
        besovENorm (fundamentalCharPadic 2) 1 2 2
          (translateDist
            (cosetReps (padicUniformizer 2) (normalizedValuation_padicUniformizer 2) 0 k)
            (dilateDist (padicUniformizer 2) 1 u₀)) =
        besovENorm (fundamentalCharPadic 2) 1 2 2
          (dilateDist (padicUniformizer 2) 1 u₀)) ∧
      MeasureTheory.eLpNorm
        (fun k : ℕ ↦ besovENorm (fundamentalCharPadic 2) 1 2 2
          (translateDist
            (cosetReps (padicUniformizer 2) (normalizedValuation_padicUniformizer 2) 0 k)
            (dilateDist (padicUniformizer 2) 1 u₀)))
        2 Measure.count = ⊤ := by
  let fc := fundamentalCharPadic 2
  let ϖ := padicUniformizer 2
  let hϖ := normalizedValuation_padicUniformizer 2
  let μ := TauCeti.localAddHaar ℚ_[2]
  let f₀ : ℚ_[2] → ℂ := (TauCeti.valuationBall ℚ_[2] 0).indicator 1
  have hf₀_mem : f₀ ∈ TestSpace ℚ_[2] := canonicalDyadic_mem_testSpace ℚ_[2] 0
  have hf₀_loc : LocallyIntegrable f₀ μ :=
    (TauCeti.mem_localSchwartz_iff.mp hf₀_mem).1.continuous.locallyIntegrable
  let u₀ : DistributionSpace ℚ_[2] := ofLocallyIntegrable f₀ hf₀_loc
  have hsupp_u₀ : HasDistSupportIn u₀ (TauCeti.valuationBall ℚ_[2] 0) := by
    intro φ hdisj
    dsimp only [u₀]
    rw [ofLocallyIntegrable_apply]
    have hzero : (fun x ↦ f₀ x * φ.1 x) = 0 := by
      ext x
      rw [Pi.zero_apply]
      by_cases hx : x ∈ TauCeti.valuationBall ℚ_[2] 0
      · have hnot : x ∉ tsupport φ.1 := Set.disjoint_right.mp hdisj hx
        rw [image_eq_zero_of_notMem_tsupport hnot, mul_zero]
      · dsimp only [f₀]
        rw [Set.indicator_of_notMem hx, zero_mul]
    simp [hzero]
  have hft_u₀ : fourierDist fc u₀ = u₀ := by
    ext ψ
    dsimp only [u₀]
    rw [fourierDist_apply, ofLocallyIntegrable_apply, ofLocallyIntegrable_apply,
      coe_fourierTestElem, ← fourierTest_adjoint fc hf₀_mem ψ.2]
    dsimp only [f₀]
    rw [fourierTest_indicator_valuationBall]
    simp [residueCard_padic_two]
  have hlp0 : lpProjFn fc 0 u₀ =ᵐ[μ] f₀ := by
    have hp0 : lpProjDist fc 0 u₀ = u₀ :=
      lpProjDist_eq_self_of_frequency_localized fc 0 u₀
        (fun _ ↦ by rw [hft_u₀]; exact hsupp_u₀) (fun h ↦ by omega)
    refine ae_eq_of_ofLocallyIntegrable_eq
      (hf := locallyIntegrable_lpProjFn fc 0 u₀) (hg := hf₀_loc) ?_
    rw [lpProjFn_represents_lpProjDist, hp0]
  have hμ0 : μ (TauCeti.valuationBall ℚ_[2] 0) = 1 := by
    rw [← ENNReal.ofReal_toReal (isCompact_valuationBall (K := ℚ_[2]) 0).measure_ne_top,
      ← measureReal_def, localAddHaar_real_valuationBall, residueCard_padic_two]
    simp
  refine ⟨u₀, hsupp_u₀, ?_, ?_, ?_, ?_⟩
  · have hnorm0 : MeasureTheory.eLpNorm (lpProjFn fc 0 u₀) 2 μ = 1 := by
      rw [MeasureTheory.eLpNorm_congr_ae hlp0]
      change MeasureTheory.eLpNorm
        ((TauCeti.valuationBall ℚ_[2] 0).indicator fun _ ↦ (1 : ℂ)) 2 μ = 1
      rw [MeasureTheory.eLpNorm_indicator_const
        (isOpen_valuationBall (K := ℚ_[2]) 0).nullMeasurableSet
        (by norm_num : (2 : ℝ≥0∞) ≠ 0) ENNReal.ofNat_ne_top, hμ0]
      simp
    have hle :
        ENNReal.ofReal (residueCard ℚ_[2] ^ ((1 : ℝ) * ((0 : ℕ) : ℝ))) *
          MeasureTheory.eLpNorm (lpProjFn fc 0 u₀) 2 μ ≤
          besovENorm fc 1 2 2 u₀ := by
      rw [besovENorm_def]
      exact le_eLpNorm_two_count
        (fun j : ℕ ↦ ENNReal.ofReal (residueCard ℚ_[2] ^ ((1 : ℝ) * (j : ℝ))) *
          MeasureTheory.eLpNorm (lpProjFn fc j u₀) 2 μ) 0
    rw [hnorm0, residueCard_padic_two] at hle
    simp only [Nat.cast_zero, mul_zero, Real.rpow_zero, ENNReal.ofReal_one, mul_one] at hle
    exact lt_of_lt_of_le zero_lt_one hle
  · have hlp_succ (m : ℕ) : lpProjFn fc (m + 1) u₀ =ᵐ[μ] 0 := by
      have hp : lpProjDist fc (m + 1) u₀ = 0 :=
        lpProjDist_eq_zero_of_frequency_localized fc (by omega : 0 ≠ m + 1) u₀
          (fun _ ↦ by rw [hft_u₀]; exact hsupp_u₀) (fun h ↦ by omega)
      refine ae_eq_of_ofLocallyIntegrable_eq
        (hf := locallyIntegrable_lpProjFn fc (m + 1) u₀) (hg := locallyIntegrable_zero) ?_
      rw [lpProjFn_represents_lpProjDist, hp]
      ext ψ
      rw [LinearMap.zero_apply, ofLocallyIntegrable_apply]
      simp
    have hseq_eq :
        (fun j : ℕ ↦ ENNReal.ofReal (residueCard ℚ_[2] ^ ((1 : ℝ) * (j : ℝ))) *
          MeasureTheory.eLpNorm (lpProjFn fc j u₀) 2 μ) =
          fun j : ℕ ↦ if j = 0 then (1 : ℝ≥0∞) else 0 := by
      ext j
      cases j with
      | zero =>
        simp only [↓reduceIte, MeasureTheory.eLpNorm_congr_ae hlp0]
        change ENNReal.ofReal (residueCard ℚ_[2] ^ ((1 : ℝ) * ((0 : ℕ) : ℝ))) *
          MeasureTheory.eLpNorm
            ((TauCeti.valuationBall ℚ_[2] 0).indicator fun _ ↦ (1 : ℂ)) 2 μ = 1
        rw [MeasureTheory.eLpNorm_indicator_const
          (isOpen_valuationBall (K := ℚ_[2]) 0).nullMeasurableSet
          (by norm_num : (2 : ℝ≥0∞) ≠ 0) ENNReal.ofNat_ne_top, hμ0]
        simp [residueCard_padic_two]
      | succ m =>
        simp [MeasureTheory.eLpNorm_congr_ae (hlp_succ m)]
    rw [besovENorm_def, hseq_eq,
      MeasureTheory.eLpNorm_eq_eLpNorm' (by norm_num) ENNReal.ofNat_ne_top
        Measurable.of_discrete.aestronglyMeasurable,
      MeasureTheory.eLpNorm'_eq_lintegral_eNorm, ENNReal.toReal_ofNat, lintegral_count]
    simp only [eNorm_eq_self]
    rw [tsum_eq_single 0 (fun j hj ↦ by simp [hj])]
    simp
  · intro k
    exact besovENorm_translateDist fc 1 2 2 (cosetReps ϖ hϖ 0 k) (dilateDist ϖ 1 u₀)
  · have hconst :
        (fun k : ℕ ↦ besovENorm fc 1 2 2
          (translateDist (cosetReps ϖ hϖ 0 k) (dilateDist ϖ 1 u₀))) =
          fun _ : ℕ ↦ besovENorm fc 1 2 2 (dilateDist ϖ 1 u₀) := by
      ext k
      exact besovENorm_translateDist fc 1 2 2 (cosetReps ϖ hϖ 0 k) (dilateDist ϖ 1 u₀)
    have hcount_ne : (Measure.count : Measure ℕ) ≠ 0 := by
      intro h0
      have := congrArg (fun ν : Measure ℕ ↦ ν Set.univ) h0
      simp at this
    rw [hconst, MeasureTheory.eLpNorm_const _ (by norm_num : (2 : ℝ≥0∞) ≠ 0) hcount_ne,
      Measure.count_univ, ENat.card_eq_top_of_infinite, ENat.toENNReal_top,
      ENNReal.top_rpow_of_pos (by norm_num), ENNReal.mul_top]
    intro hzero
    have hw_zero : dilateDist ϖ 1 u₀ = 0 := by
      ext ψ
      have hlim := tendsto_partialSum_lpProjDist fc (dilateDist ϖ 1 u₀) ψ
      have hterm_zero : ∀ j : ℕ, lpProjDist fc j (dilateDist ϖ 1 u₀) = 0 := by
        intro j
        have hj_enorm :
            ENNReal.ofReal (residueCard ℚ_[2] ^ ((1 : ℝ) * (j : ℝ))) *
              MeasureTheory.eLpNorm (lpProjFn fc j (dilateDist ϖ 1 u₀)) 2 μ = 0 := by
          have hle := le_eLpNorm_two_count
            (fun m : ℕ ↦ ENNReal.ofReal (residueCard ℚ_[2] ^ ((1 : ℝ) * (m : ℝ))) *
              MeasureTheory.eLpNorm (lpProjFn fc m (dilateDist ϖ 1 u₀)) 2 μ) j
          rw [← besovENorm_def, eNorm_eq_zero.mp hzero] at hle
          exact le_antisymm hle bot_le
        have hcoeff_ne :
            ENNReal.ofReal (residueCard ℚ_[2] ^ ((1 : ℝ) * (j : ℝ))) ≠ 0 :=
          (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (residueCard_pos ℚ_[2]) _)).ne'
        have hlp_enorm_zero :
            MeasureTheory.eLpNorm (lpProjFn fc j (dilateDist ϖ 1 u₀)) 2 μ = 0 :=
          (mul_eq_zero.mp hj_enorm).resolve_left hcoeff_ne
        have hlp_ae : lpProjFn fc j (dilateDist ϖ 1 u₀) =ᵐ[μ] 0 :=
          (MeasureTheory.eLpNorm_eq_zero_iff (by norm_num : (2 : ℝ≥0∞) ≠ 0)).mp hlp_enorm_zero
        rw [← lpProjFn_represents_lpProjDist]
        ext φ
        rw [ofLocallyIntegrable_apply, LinearMap.zero_apply]
        have hcongr :
            (fun x ↦ lpProjFn fc j (dilateDist ϖ 1 u₀) x * φ.1 x) =ᵐ[μ] 0 := by
          filter_upwards [hlp_ae] with x hx
          simp [hx]
        rw [integral_congr_ae hcongr]
        simp
      have hsum_zero : ∀ N : ℕ,
          (∑ j ∈ Finset.range (N + 1), lpProjDist fc j (dilateDist ϖ 1 u₀)) ψ = 0 := by
        intro N
        rw [LinearMap.sum_apply]
        exact Finset.sum_eq_zero fun j _ ↦ by rw [hterm_zero j, LinearMap.zero_apply]
      exact tendsto_nhds_unique hlim (by simp [hsum_zero])
    let φ₁ : TestSpace ℚ_[2] :=
      ⟨(TauCeti.valuationBall ℚ_[2] 1).indicator 1,
        TauCeti.localSchwartz_indicator_isCompact_isOpen
          (isCompact_valuationBall 1) (isOpen_valuationBall 1) 1⟩
    have heval := congrArg (fun w : DistributionSpace ℚ_[2] ↦ w φ₁) hw_zero
    dsimp only [u₀] at heval
    rw [dilateDist_apply, LinearMap.zero_apply, ofLocallyIntegrable_apply] at heval
    have hprod_eq :
        (fun x ↦ f₀ x * (dilateTest ϖ 1 φ₁).1 x) = f₀ := by
      ext x
      rw [dilateTest_apply]
      dsimp only [f₀, φ₁]
      by_cases hx : x ∈ TauCeti.valuationBall ℚ_[2] 0
      · have hϖx : ((ϖ ^ (1 : ℤ) : ℚ_[2]ˣ) : ℚ_[2]) * x ∈ TauCeti.valuationBall ℚ_[2] 1 := by
          rw [TauCeti.mem_valuationBall_iff] at hx ⊢
          rw [zpow_one, map_mul, TauCeti.normalizedValuationWithZero_coe, hϖ,
            ← WithZero.exp_eq_coe_ofAdd]
          rcases hx with rfl | hx
          · left; simp
          · right
            calc WithZero.exp (1 : ℤ)
              _ = WithZero.exp 1 * WithZero.exp 0 := by rw [← WithZero.exp_add, add_zero]
              _ ≤ WithZero.exp 1 * TauCeti.normalizedValuationWithZero ℚ_[2] x :=
                mul_le_mul_of_nonneg_left hx zero_le
        rw [Set.indicator_of_mem hx, Set.indicator_of_mem hϖx]
        simp only [Pi.one_apply, mul_one]
      · rw [Set.indicator_of_notMem hx, zero_mul]
    rw [hprod_eq] at heval
    dsimp only [f₀] at heval
    change ↑(residueCard ℚ_[2] ^ (-1 : ℤ)) *
      (∫ x, (TauCeti.valuationBall ℚ_[2] 0).indicator (fun _ ↦ (1 : ℂ)) x ∂μ) = 0 at heval
    rw [integral_indicator_const _ (isOpen_valuationBall (K := ℚ_[2]) 0).measurableSet,
      localAddHaar_real_valuationBall, residueCard_padic_two] at heval
    norm_num at heval

end

end PadicErrataCounterexamples

end Papers.arxiv_2111_10741
