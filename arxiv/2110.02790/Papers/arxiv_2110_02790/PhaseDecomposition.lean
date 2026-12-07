module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Boldizsár Kalmár,
"Some approximate solutions to the spread of influenza A virus infection",
arXiv:2110.02790 (v2), https://arxiv.org/abs/2110.02790. Original paper copyright (c) 2021
Boldizsár Kalmár, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import Papers.arxiv_2110_02790.Eigenvectors
public import Papers.arxiv_2110_02790.IntegralSurfaces
public import Papers.arxiv_2110_02790.SpectralClassification

import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-!
# Phase-Space Decomposition and Regime Non-Vacuity Witnesses

This file formalizes the Section 3.1 phase-space decomposition
$\mathbb{R} \oplus \mathbb{R}^{n_I + 2} = \mathbb{V} \oplus \mathbb{V}^-_T \oplus
\mathbb{V}^+_T \oplus \mathbb{V}^0_T$ (`arXiv:2110.02790v2`, lines 879–933), the disappearance
and emergence of the one-dimensional unstable subspace $\mathbb{V}^+_T$ across the threshold
$T = \frac{c}{\tau_I p \beta}$, and concrete intended-domain inhabitation checks for both even
and odd infectious compartment counts across the definite, threshold, and indefinite regimes.

## Main declarations

* `consZeroLin`: linear embedding $\mathbb{R}^{n_I + 2} \toₗ[\mathbb{R}] \mathbb{R}^{n_I + 3}$
  inserting $0$ in the target-cell coordinate $T$.
* `targetSubspace`, `negEigenspaceSubspace`, `posEigenspaceSubspace`, `zeroGenEigenspaceSubspace`:
  the four phase-space summands $\mathbb{V}$, $\mathbb{V}^-_T$, $\mathbb{V}^+_T$, and
  $\mathbb{V}^{0'}_T$ inside $\mathbb{R}^{n_I + 3}$.
* `pairwise_disjoint_phaseSubspaces`: mutual independence (pairwise disjointness) of
  $\mathbb{V}$, $\mathbb{V}^-_T$, $\mathbb{V}^+_T$, and $\mathbb{V}^{0'}_T$.
* `posEigenspaceSubspace_eq_bot_of_isDefinite`,
  `finrank_posEigenspaceSubspace_eq_one_of_isIndefinite`,
  `finrank_zeroGenEigenspaceSubspace_eq_two_at_threshold`: exact dimensional behavior of
  $\mathbb{V}^+_T$ and $\mathbb{V}^{0'}_T$ across the subcritical, threshold, and supercritical
  regimes.
* `nonvacuity_definite_regime`, `nonvacuity_threshold_regime`, `nonvacuity_indefinite_regime`:
  concrete intended-domain parameter witnesses for $n_I = 2$ and $n_I = 3$.

## Source correspondence

* `virus2.tex` (`arXiv:2110.02790v2`), Section 3.1 (lines 879–915)
  and Figure 1 (lines 919–933): `consZeroLin`, `targetSubspace`,
  `negEigenspaceSubspace`, `posEigenspaceSubspace`, `zeroGenEigenspaceSubspace`,
  `pairwise_disjoint_phaseSubspaces`, `posEigenspaceSubspace_eq_bot_of_isDefinite`,
  `finrank_posEigenspaceSubspace_eq_one_of_isIndefinite`, and
  `finrank_zeroGenEigenspaceSubspace_eq_two_at_threshold`.
-/

@[expose] public section

namespace Papers.arxiv_2110_02790

/-! ### Phase-space summands $\mathbb{V}$, $\mathbb{V}^-_T$, $\mathbb{V}^+_T$,
$\mathbb{V}^{0'}_T$ -/

/-- Linear embedding $\mathbb{R}^{n_I + 2} \toₗ[\mathbb{R}] \mathbb{R}^{n_I + 3}$ sending
$(I_1, \dots, I_{n_I}, V, W)$ to $(0, I_1, \dots, I_{n_I}, V, W)$. -/
def consZeroLin (n_I : ℕ) : (Fin (n_I + 2) → ℝ) →ₗ[ℝ] (Fin (n_I + 3) → ℝ) where
  toFun y := Fin.cons 0 y
  map_add' y₁ y₂ := by ext k; refine Fin.cases (by simp) (fun _ ↦ rfl) k
  map_smul' r y := by ext k; refine Fin.cases (by simp) (fun _ ↦ rfl) k

lemma consZeroLin_injective (n_I : ℕ) : Function.Injective (consZeroLin n_I) := by
  intro y₁ y₂ h
  ext j
  simpa [consZeroLin] using congrFun h j.succ

@[simp, grind =] lemma consZeroLin_apply_zero (n_I : ℕ) (y : Fin (n_I + 2) → ℝ) :
    consZeroLin n_I y 0 = 0 := rfl

@[simp, grind =] lemma consZeroLin_apply_succ (n_I : ℕ) (y : Fin (n_I + 2) → ℝ)
    (j : Fin (n_I + 2)) : consZeroLin n_I y j.succ = y j := rfl

/-- The target-cell coordinate line $\mathbb{V} = \mathbb{R} \oplus 0 \subset
\mathbb{R}^{n_I + 3}$ (`virus2.tex`, Section 3.1, line 883). -/
def targetSubspace (n_I : ℕ) : Submodule ℝ (Fin (n_I + 3) → ℝ) :=
  Submodule.span ℝ {Pi.single (0 : Fin (n_I + 3)) (1 : ℝ)}

/-- The negative-eigenvalue subspace $\mathbb{V}^-_T \subset \mathbb{R}^{n_I + 3}$ spanned by all
eigenspaces of $\varphi$ with $\mu < 0$ (`virus2.tex`, Section 3.1, line 885). -/
noncomputable def negEigenspaceSubspace (n_I : ℕ) (β T c_I p c v_a : ℝ) :
    Submodule ℝ (Fin (n_I + 3) → ℝ) :=
  (⨆ (μ : ℝ) (_ : μ < 0),
      Module.End.eigenspace (noEclipseEndo n_I β T c_I p c v_a) μ).map (consZeroLin n_I)

/-- The positive-eigenvalue subspace $\mathbb{V}^+_T \subset \mathbb{R}^{n_I + 3}$ spanned by all
eigenspaces of $\varphi$ with $\mu > 0$ (`virus2.tex`, Section 3.1, line 886). -/
noncomputable def posEigenspaceSubspace (n_I : ℕ) (β T c_I p c v_a : ℝ) :
    Submodule ℝ (Fin (n_I + 3) → ℝ) :=
  (⨆ (μ : ℝ) (_ : 0 < μ),
      Module.End.eigenspace (noEclipseEndo n_I β T c_I p c v_a) μ).map (consZeroLin n_I)

/-- The generalized $0$-eigenspace component $\mathbb{V}^{0'}_T \subset \mathbb{R}^{n_I + 3}$
(`virus2.tex`, Section 3.1, line 888 and Figure 1). -/
noncomputable def zeroGenEigenspaceSubspace (n_I : ℕ) (β T c_I p c v_a : ℝ) :
    Submodule ℝ (Fin (n_I + 3) → ℝ) :=
  (Module.End.genEigenspace (noEclipseEndo n_I β T c_I p c v_a) 0 (2 : ℕ)).map (consZeroLin n_I)

private lemma disjoint_targetSubspace_range_consZeroLin (n_I : ℕ) :
    Disjoint (targetSubspace n_I) (LinearMap.range (consZeroLin n_I)) := by
  rw [Submodule.disjoint_def]
  intro u huV huR
  rw [targetSubspace, Submodule.mem_span_singleton] at huV
  rcases huV with ⟨r, rfl⟩
  rcases huR with ⟨y, hy⟩
  have h0 := congrFun hy 0
  simp only [consZeroLin_apply_zero, Pi.smul_apply, smul_eq_mul,
    Pi.single_eq_same, mul_one] at h0
  rw [← h0, zero_smul]

private lemma eigenspace_le_genEigenspace_two {V : Type*} [AddCommGroup V] [Module ℝ V]
    (f : Module.End ℝ V) (μ : ℝ) :
    f.eigenspace μ ≤ f.genEigenspace μ (2 : ℕ) := by
  intro x hx
  rw [Module.End.eigenspace, Module.End.mem_genEigenspace_one] at hx
  rw [Module.End.mem_genEigenspace]
  refine ⟨1, by norm_num, ?_⟩
  rw [pow_one, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
    one_apply_eq_self, hx, sub_self]

private lemma disjoint_eigenspaces_lt_gt_zero {V : Type*} [AddCommGroup V] [Module ℝ V]
    (f : Module.End ℝ V) :
    Disjoint (⨆ (μ : ℝ) (_ : μ < 0), Module.End.eigenspace f μ)
      (⨆ (μ : ℝ) (_ : 0 < μ), Module.End.eigenspace f μ) := by
  have hdisj : Disjoint (Set.Iio (0 : ℝ)) (Set.Ioi (0 : ℝ)) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt.mpr h1.le h2
  have h := (Module.End.eigenspaces_iSupIndep f).disjoint_biSup_biSup hdisj
  simpa only [Set.mem_Iio, Set.mem_Ioi] using h

private lemma disjoint_iSup_eigenspace_genEigenspace_zero {V : Type*} [AddCommGroup V]
    [Module ℝ V] (f : Module.End ℝ V) {s : Set ℝ} (h0 : (0 : ℝ) ∉ s) :
    Disjoint (⨆ (μ : ℝ) (_ : μ ∈ s), Module.End.eigenspace f μ)
      (Module.End.genEigenspace f 0 (2 : ℕ)) := by
  refine Disjoint.mono_left (iSup₂_mono fun μ _ ↦ eigenspace_le_genEigenspace_two f μ) ?_
  exact ((Module.End.independent_genEigenspace f (2 : ℕ)).disjoint_biSup h0).symm

/-- The four phase-space summands $\mathbb{V}$, $\mathbb{V}^-_T$, $\mathbb{V}^+_T$, and
$\mathbb{V}^{0'}_T$ in $\mathbb{R}^{n_I + 3}$ are pairwise disjoint (`virus2.tex`, Section 3.1,
line 883). -/
theorem pairwise_disjoint_phaseSubspaces (n_I : ℕ) (β T c_I p c v_a : ℝ) :
    Disjoint (targetSubspace n_I)
        (negEigenspaceSubspace n_I β T c_I p c v_a ⊔
          posEigenspaceSubspace n_I β T c_I p c v_a ⊔
          zeroGenEigenspaceSubspace n_I β T c_I p c v_a) ∧
      Disjoint (negEigenspaceSubspace n_I β T c_I p c v_a)
        (posEigenspaceSubspace n_I β T c_I p c v_a) ∧
      Disjoint (negEigenspaceSubspace n_I β T c_I p c v_a)
        (zeroGenEigenspaceSubspace n_I β T c_I p c v_a) ∧
      Disjoint (posEigenspaceSubspace n_I β T c_I p c v_a)
        (zeroGenEigenspaceSubspace n_I β T c_I p c v_a) := by
  let φ := noEclipseEndo n_I β T c_I p c v_a
  have hinj := consZeroLin_injective n_I
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine Disjoint.mono_right ?_ (disjoint_targetSubspace_range_consZeroLin n_I)
    simp only [negEigenspaceSubspace, posEigenspaceSubspace, zeroGenEigenspaceSubspace,
      sup_le_iff, Submodule.map_le_iff_le_comap]
    exact ⟨⟨fun _ _ ↦ ⟨_, rfl⟩, fun _ _ ↦ ⟨_, rfl⟩⟩, fun _ _ ↦ ⟨_, rfl⟩⟩
  · exact Submodule.disjoint_map hinj (disjoint_eigenspaces_lt_gt_zero φ)
  · exact Submodule.disjoint_map hinj
      (disjoint_iSup_eigenspace_genEigenspace_zero φ (s := Set.Iio 0) (by simp))
  · exact Submodule.disjoint_map hinj
      (disjoint_iSup_eigenspace_genEigenspace_zero φ (s := Set.Ioi 0) (by simp))

/-- In the definite regime ($c > \tau_I p \beta T$, i.e. $T < \frac{c}{\tau_I p \beta}$), the
unstable subspace $\mathbb{V}^+_T$ vanishes (`virus2.tex`, Section 3.1, lines 907–911). -/
theorem posEigenspaceSubspace_eq_bot_of_isDefinite {n_I : ℕ} {β T τ_I p c v_a : ℝ} (hn : 1 ≤ n_I)
    (hβ : 0 < β) (hT : 0 < T) (hp : 0 < p) (hc : 0 < c) (hτ : 0 < τ_I)
    (hdef : IsDefinite τ_I p β T c) :
    posEigenspaceSubspace n_I β T (infectiousRate n_I τ_I) p c v_a = ⊥ := by
  have hneg := (eigenvalues_neg_of_isDefinite (v_a := v_a) hn hβ hT hp hc hτ hdef).2
  have hsup :
      (⨆ (μ : ℝ) (_ : 0 < μ),
        Module.End.eigenspace (noEclipseEndo n_I β T (infectiousRate n_I τ_I) p c v_a) μ) = ⊥ := by
    rw [iSup_eq_bot]; intro μ
    rw [iSup_eq_bot]; intro hμ
    by_contra hne
    have heig : Module.End.HasEigenvalue
        (noEclipseEndo n_I β T (infectiousRate n_I τ_I) p c v_a) μ :=
      (Module.End.hasEigenvalue_iff).mpr hne
    exact not_lt.mpr hμ.le (hneg μ hμ.ne' heig)
  simp [posEigenspaceSubspace, hsup]

/-- In the indefinite regime ($c < \tau_I p \beta T$, i.e. $T > \frac{c}{\tau_I p \beta}$), the
unstable subspace $\mathbb{V}^+_T$ is one-dimensional (`virus2.tex`, Section 3.1, lines 907–911). -/
theorem finrank_posEigenspaceSubspace_eq_one_of_isIndefinite {n_I : ℕ} {β T τ_I p c v_a : ℝ}
    (hn : 1 ≤ n_I) (hβ : 0 < β) (hT : 0 < T) (hp : 0 < p) (hc : 0 < c) (hτ : 0 < τ_I)
    (hv : v_a ≠ 0) (hindef : IsIndefinite τ_I p β T c) :
    Module.finrank ℝ (posEigenspaceSubspace n_I β T (infectiousRate n_I τ_I) p c v_a) = 1 := by
  let c_I := infectiousRate n_I τ_I
  let φ := noEclipseEndo n_I β T c_I p c v_a
  obtain ⟨μ_pos, ⟨hpos, heig⟩, huniq⟩ :=
    (exists_unique_pos_eigenvalue_of_isIndefinite (v_a := v_a) hn hβ hT hp hc hτ hindef).2
  have hsup :
      (⨆ (μ : ℝ) (_ : 0 < μ), Module.End.eigenspace φ μ) = Module.End.eigenspace φ μ_pos := by
    apply le_antisymm
    · refine iSup₂_le fun μ hμ ↦ ?_
      by_cases hbot : Module.End.eigenspace φ μ = ⊥
      · rw [hbot]; exact bot_le
      · have heig' : Module.End.HasEigenvalue φ μ := (Module.End.hasEigenvalue_iff).mpr hbot
        rw [huniq μ ⟨hμ, heig'⟩]
    · exact le_iSup₂ (f := fun (μ : ℝ) (_ : 0 < μ) ↦ Module.End.eigenspace φ μ) μ_pos hpos
  rw [posEigenspaceSubspace, hsup,
    ← (Submodule.equivMapOfInjective (consZeroLin n_I) (consZeroLin_injective n_I) _).finrank_eq]
  exact finrank_eigenspace_noEclipseEndo_eq_one hn hβ hT hp hτ hv heig

/-- At the bifurcation threshold $c = \beta T p \tau_I$ ($T = \frac{c}{\tau_I p \beta}$), the
generalized $0$-eigenspace summand $\mathbb{V}^{0'}_T$ has dimension $2$ (`virus2.tex`, Section 3.1,
Figure 1). -/
theorem finrank_zeroGenEigenspaceSubspace_eq_two_at_threshold {n_I : ℕ} {β T τ_I p c v_a : ℝ}
    (hn : 1 ≤ n_I) (hτ : 0 < τ_I) (hv : v_a ≠ 0) (hc : c = β * T * p * τ_I) :
    Module.finrank ℝ (zeroGenEigenspaceSubspace n_I β T (infectiousRate n_I τ_I) p c v_a) = 2 := by
  rw [zeroGenEigenspaceSubspace,
    ← (Submodule.equivMapOfInjective (consZeroLin n_I) (consZeroLin_injective n_I) _).finrank_eq]
  exact finrank_genEigenspace_noEclipseEndo_zero_two hn hτ hv hc

/-! ### Intended-domain non-vacuity checks across parameter regimes -/

/-- Concrete intended-domain witness in the definite regime ($n_I = 2$ even and $n_I = 3$ odd,
$\beta = 1, p = 2, \tau_I = 1, c = 1, v_a = 1, T = 1/4$). -/
theorem nonvacuity_definite_regime :
    IsDefinite 1 2 1 (1 / 4) 1 ∧
      posEigenspaceSubspace 2 1 (1 / 4) (infectiousRate 2 1) 2 1 1 = ⊥ ∧
      posEigenspaceSubspace 3 1 (1 / 4) (infectiousRate 3 1) 2 1 1 = ⊥ := by
  have hdef : IsDefinite 1 2 1 (1 / 4) 1 := by rw [isDefinite_iff]; norm_num
  exact ⟨hdef,
    posEigenspaceSubspace_eq_bot_of_isDefinite (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) hdef,
    posEigenspaceSubspace_eq_bot_of_isDefinite (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) hdef⟩

/-- Concrete intended-domain witness at the threshold ($n_I = 2$ even and $n_I = 3$ odd,
$\beta = 1, p = 2, \tau_I = 1, c = 1, v_a = 1, T = 1/2$). -/
theorem nonvacuity_threshold_regime :
    Module.finrank ℝ (zeroGenEigenspaceSubspace 2 1 (1 / 2) (infectiousRate 2 1) 2 1 1) = 2 ∧
      Module.finrank ℝ (zeroGenEigenspaceSubspace 3 1 (1 / 2) (infectiousRate 3 1) 2 1 1) = 2 ∧
      Polynomial.rootMultiplicity 0
        (noEclipseEndo 2 1 (1 / 2) (infectiousRate 2 1) 2 1 1).charpoly = 2 := by
  have hthresh : (1 : ℝ) = 1 * (1 / 2) * 2 * 1 := by norm_num
  exact ⟨finrank_zeroGenEigenspaceSubspace_eq_two_at_threshold (by norm_num) (by norm_num)
      one_ne_zero hthresh,
    finrank_zeroGenEigenspaceSubspace_eq_two_at_threshold (by norm_num) (by norm_num)
      one_ne_zero hthresh,
    rootMultiplicity_charpoly_zero_eq_two (by norm_num) (by norm_num) (by norm_num) hthresh⟩

/-- Concrete intended-domain witness in the indefinite regime ($n_I = 2$ even and $n_I = 3$ odd,
$\beta = 1, p = 2, \tau_I = 1, c = 1, v_a = 1, T = 1$). -/
theorem nonvacuity_indefinite_regime :
    IsIndefinite 1 2 1 1 1 ∧
      Module.finrank ℝ (posEigenspaceSubspace 2 1 1 (infectiousRate 2 1) 2 1 1) = 1 ∧
      Module.finrank ℝ (posEigenspaceSubspace 3 1 1 (infectiousRate 3 1) 2 1 1) = 1 := by
  have hindef : IsIndefinite 1 2 1 1 1 := by rw [isIndefinite_iff]; norm_num
  exact ⟨hindef,
    finrank_posEigenspaceSubspace_eq_one_of_isIndefinite (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) one_ne_zero hindef,
    finrank_posEigenspaceSubspace_eq_one_of_isIndefinite (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) one_ne_zero hindef⟩

end Papers.arxiv_2110_02790
