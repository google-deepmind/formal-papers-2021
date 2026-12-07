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

public import Papers.arxiv_2110_02790.CompartmentMatrix

/-!
# Eigenvectors, Geometric Multiplicity, and Threshold Jordan Structure

This file formalizes the eigenspace linear system, explicit eigenvector parameterizations,
geometric multiplicity one for all real eigenvalues, sharpness of the advection condition
$v_a \neq 0$ at the threshold $c = \beta T p \tau_I$, and the rank-two generalized
zero-eigenspace at $c = \beta T p \tau_I$ for the eclipse-free ($n_E = 0$) constant-$T$
hyperplane endomorphism $\varphi$ studied by Boldizsár Kalmár (`arXiv:2110.02790v2`).

In the eclipse-free regime $n_E = 0$, the state space $\mathbb{R}^{n_I + 2}$ carries coordinates
$(I_1, \dots, I_{n_I}, V, W)$ and the linear map
$\varphi = \mathrm{noEclipseEndo}\,n_I\,\beta\,T\,c_I\,p\,c\,v_a$. Solving $(A - \mu I) x = 0$
yields explicit one-parameter eigenvector families parameterized by the viral coordinate
$V \in \mathbb{R}$ both for $\mu \neq 0$ (where $W = 0$ and $c_I + \mu \neq 0$) and for $\mu = 0$
(where $v_a \neq 0$ pins $W = \frac{\beta T p \tau_I - c}{-v_a} V$). Consequently, every real
eigenvalue of $\varphi$ has geometric multiplicity $1$. At the bifurcation threshold
$c = \beta T p \tau_I$ ($T = \frac{c}{\tau_I p \beta}$), the positive/negative real eigenvalue
coalesces with $0$, creating a two-dimensional generalized $0$-eigenspace spanned by the genuine
$0$-eigenvector and an explicit Jordan generalized $0$-eigenvector of order $2$.

## Main declarations

* `nonzeroEigenvector`: explicit eigenvector profile on `Fin (n_I + 2)` associated with a nonzero
  eigenvalue $\mu \neq 0$, parameterized by viral load $V \in \mathbb{R}$.
* `zeroEigenvector`: explicit $0$-eigenvector profile on `Fin (n_I + 2)` when $v_a \neq 0$,
  parameterized by viral load $V \in \mathbb{R}$.
* `mem_eigenspace_noEclipseEndo_iff`: exact coordinate linear system characterizing
  $x \in \mathrm{eigenspace}\,\varphi\,\mu$.
* `add_ne_zero_of_hasEigenvalue_noEclipseEndo`: when $n_I \ge 1$, $c_I > 0$, and $\beta T p > 0$,
  every eigenvalue $\mu$ satisfies $c_I + \mu \neq 0$.
* `mem_eigenspace_noEclipseEndo_of_ne_zero`, `eigenspace_noEclipseEndo_eq_span_of_ne_zero`:
  characterization and one-dimensional span of $\mathrm{eigenspace}\,\varphi\,\mu$ for $\mu \neq 0$.
* `mem_eigenspace_noEclipseEndo_zero`, `eigenspace_noEclipseEndo_zero_eq_span`: characterization
  and one-dimensional span of $\mathrm{eigenspace}\,\varphi\,0$ when $v_a \neq 0$.
* `finrank_eigenspace_noEclipseEndo_eq_one`,
  `finrank_eigenspace_influenzaSliceEndo_zero_eq_one_of_hasEigenvalue`: geometric multiplicity
  equals $1$ for every real eigenvalue $\mu$ when $n_I \ge 1$, $\beta, T, p, \tau_I > 0$, and
  $v_a \neq 0$.
* `finrank_eigenspace_noEclipseEndo_zero_eq_two_of_va_eq_zero`: sharpness witness showing
  $\dim \ker \varphi = 2$ when $v_a = 0$ and $c = \beta T p \tau_I$.
* `thresholdGenZeroVec`, `noEclipseEndo_thresholdGenZeroVec`,
  `thresholdGenZeroVec_notMem_eigenspace_zero`, `thresholdGenZeroVec_mem_genEigenspace_two`,
  `linearIndependent_zeroEigenvector_thresholdGenZeroVec`,
  `genEigenspace_noEclipseEndo_zero_two_eq_span`, `finrank_genEigenspace_noEclipseEndo_zero_two`:
  explicit Jordan generalized $0$-eigenvector and rank-two generalized $0$-eigenspace decomposition
  at the threshold $c = \beta T p \tau_I$.

## Source correspondence

* `virus2.tex` (`arXiv:2110.02790v2`), Section 3.1, Proposition 3.4
  (lines 827–863): `mem_eigenspace_noEclipseEndo_iff`,
  `finrank_eigenspace_noEclipseEndo_eq_one_of_ne_zero`,
  `finrank_eigenspace_noEclipseEndo_zero_eq_one`, `finrank_eigenspace_noEclipseEndo_eq_one`,
  `finrank_eigenspace_influenzaSliceEndo_zero_eq_one_of_hasEigenvalue`, and sharpness check
  `finrank_eigenspace_noEclipseEndo_zero_eq_two_of_va_eq_zero`.
* `virus2.tex`, Section 3.1, Corollary 3.5 (lines 865–875):
  `nonzeroEigenvector`, `zeroEigenvector`, `mem_eigenspace_noEclipseEndo_of_ne_zero`,
  `eigenspace_noEclipseEndo_eq_span_of_ne_zero`, `mem_eigenspace_noEclipseEndo_zero`, and
  `eigenspace_noEclipseEndo_zero_eq_span`.
* `virus2.tex`, Section 3.1, Figure 1 (`\label{kuszob}`,
  lines 879–933): `thresholdGenZeroVec`, `noEclipseEndo_thresholdGenZeroVec`,
  `thresholdGenZeroVec_notMem_eigenspace_zero`, `thresholdGenZeroVec_mem_genEigenspace_two`,
  `linearIndependent_zeroEigenvector_thresholdGenZeroVec`,
  `genEigenspace_noEclipseEndo_zero_two_eq_span`,
  `finrank_genEigenspace_noEclipseEndo_zero_two`, and
  `genEigenspace_noEclipseEndo_zero_two_eq_eigenspace_of_ne`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2110_02790

/-! ### Coordinate partition and action helpers on `Fin (n_I + 2)` -/

section CoordHelpers

private lemma eq_noEclipseIdx_of_fin {n_I : ℕ} (k : Fin (n_I + 2)) :
    (∃ j : Fin n_I, k = noEclipseInfIdx j) ∨
      k = noEclipseViralIdx n_I ∨ k = noEclipseGradIdx n_I := by
  by_cases hk : k.1 < n_I
  · exact Or.inl ⟨⟨k.1, hk⟩, Fin.ext (val_noEclipseInfIdx ⟨k.1, hk⟩).symm⟩
  · by_cases hkv : k.1 = n_I
    · exact Or.inr (Or.inl (Fin.ext (hkv.trans (val_noEclipseViralIdx n_I).symm)))
    · refine Or.inr (Or.inr (Fin.ext ?_))
      have hk2 := k.2
      rw [val_noEclipseGradIdx]
      omega

private lemma ext_noEclipse {n_I : ℕ} {α : Type*} {x y : Fin (n_I + 2) → α}
    (hinf : ∀ j : Fin n_I, x (noEclipseInfIdx j) = y (noEclipseInfIdx j))
    (hviral : x (noEclipseViralIdx n_I) = y (noEclipseViralIdx n_I))
    (hgrad : x (noEclipseGradIdx n_I) = y (noEclipseGradIdx n_I)) : x = y := by
  ext k
  rcases eq_noEclipseIdx_of_fin k with ⟨j, rfl⟩ | rfl | rfl
  · exact hinf j
  · exact hviral
  · exact hgrad

private lemma noEclipseInfIdx_eq_mk {n_I : ℕ} (j : Fin n_I) (h : j.1 < n_I + 2) :
    noEclipseInfIdx j = ⟨j.1, h⟩ :=
  Fin.ext (val_noEclipseInfIdx j)

private lemma noEclipseEndo_apply_infIdx_zero {n_I : ℕ} (hI : 0 < n_I) (β T c_I p c v_a : ℝ)
    (x : Fin (n_I + 2) → ℝ) :
    noEclipseEndo n_I β T c_I p c v_a x (noEclipseInfIdx ⟨0, hI⟩) =
      β * T * x (noEclipseViralIdx n_I) - c_I * x (noEclipseInfIdx ⟨0, hI⟩) := by
  rw [noEclipseInfIdx_eq_mk ⟨0, hI⟩ (by omega), noEclipseEndo_apply_zero hI]

private lemma noEclipseEndo_apply_infIdx_succ {n_I : ℕ} (j : ℕ) (hj : j + 1 < n_I)
    (β T c_I p c v_a : ℝ) (x : Fin (n_I + 2) → ℝ) :
    noEclipseEndo n_I β T c_I p c v_a x (noEclipseInfIdx ⟨j + 1, hj⟩) =
      c_I * x (noEclipseInfIdx ⟨j, by omega⟩) - c_I * x (noEclipseInfIdx ⟨j + 1, hj⟩) := by
  rw [noEclipseInfIdx_eq_mk ⟨j + 1, hj⟩ (by omega),
    noEclipseInfIdx_eq_mk ⟨j, by omega⟩ (by omega), noEclipseEndo_apply_succ j hj]

private lemma linearIndependent_pair_of_apply_eq_one_zero {ι : Type*} {u w : ι → ℝ} (i₀ : ι)
    (hu : u i₀ = 1) (hw0 : w i₀ = 0) (hw : w ≠ 0) :
    LinearIndependent ℝ ![u, w] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hsum : g 0 • u + g 1 • w = 0 := by
    simpa [Fin.sum_univ_two] using hg
  have hg0 : g 0 = 0 := by
    have hi₀ := congrFun hsum i₀
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, hu, hw0, mul_one,
      mul_zero, add_zero] at hi₀
    exact hi₀
  have hg1 : g 1 = 0 := by
    rw [hg0, zero_smul, zero_add] at hsum
    exact (smul_eq_zero.mp hsum).resolve_right hw
  intro k
  rcases k with ⟨_ | _ | _, hk⟩
  · exact hg0
  · exact hg1
  · omega

end CoordHelpers

/-! ### Explicit eigenvector constructors -/

/-- Explicit eigenvector profile on `Fin (n_I + 2)` associated with a nonzero eigenvalue $\mu$ of
`noEclipseEndo n_I`:
$$\left[\frac{\beta T V}{c_I + \mu}, \frac{c_I \beta T V}{(c_I + \mu)^2}, \dots,
  \frac{c_I^{n_I - 1} \beta T V}{(c_I + \mu)^{n_I}}, V, 0\right].$$ -/
noncomputable def nonzeroEigenvector (n_I : ℕ) (β T c_I μ V_val : ℝ) : Fin (n_I + 2) → ℝ :=
  fun k ↦
    if k.1 < n_I then (c_I ^ k.1 / (c_I + μ) ^ (k.1 + 1)) * (β * T * V_val)
    else if k.1 = n_I then V_val
    else 0

lemma nonzeroEigenvector_def (n_I : ℕ) (β T c_I μ V_val : ℝ) :
    nonzeroEigenvector n_I β T c_I μ V_val =
      fun k ↦
        if k.1 < n_I then (c_I ^ k.1 / (c_I + μ) ^ (k.1 + 1)) * (β * T * V_val)
        else if k.1 = n_I then V_val
        else 0 := rfl

@[simp, grind =]
lemma nonzeroEigenvector_infIdx {n_I : ℕ} (j : Fin n_I) (β T c_I μ V_val : ℝ) :
    nonzeroEigenvector n_I β T c_I μ V_val (noEclipseInfIdx j) =
      (c_I ^ j.1 / (c_I + μ) ^ (j.1 + 1)) * (β * T * V_val) := by
  simp [nonzeroEigenvector, j.2]

@[simp, grind =]
lemma nonzeroEigenvector_viralIdx (n_I : ℕ) (β T c_I μ V_val : ℝ) :
    nonzeroEigenvector n_I β T c_I μ V_val (noEclipseViralIdx n_I) = V_val := by
  simp [nonzeroEigenvector]

@[simp, grind =]
lemma nonzeroEigenvector_gradIdx (n_I : ℕ) (β T c_I μ V_val : ℝ) :
    nonzeroEigenvector n_I β T c_I μ V_val (noEclipseGradIdx n_I) = 0 := by
  have hlt : ¬ (n_I + 1 < n_I) := by omega
  simp [nonzeroEigenvector, hlt]

/-- `nonzeroEigenvector` is homogeneous of degree $1$ in the viral coordinate $V_{\mathrm{val}}$. -/
theorem nonzeroEigenvector_eq_smul (n_I : ℕ) (β T c_I μ V_val : ℝ) :
    nonzeroEigenvector n_I β T c_I μ V_val = V_val • nonzeroEigenvector n_I β T c_I μ 1 := by
  refine ext_noEclipse (fun j ↦ ?_) (by simp) (by simp)
  simp only [nonzeroEigenvector_infIdx, Pi.smul_apply, smul_eq_mul, mul_one]
  ring

/-- Scalar multiplication scales the viral parameter of `nonzeroEigenvector`. -/
theorem smul_nonzeroEigenvector (n_I : ℕ) (β T c_I μ r V_val : ℝ) :
    r • nonzeroEigenvector n_I β T c_I μ V_val =
      nonzeroEigenvector n_I β T c_I μ (r * V_val) := by
  refine ext_noEclipse (fun j ↦ ?_) (by simp) (by simp)
  simp only [Pi.smul_apply, smul_eq_mul, nonzeroEigenvector_infIdx]
  ring

@[simp, grind =]
lemma nonzeroEigenvector_zero (n_I : ℕ) (β T c_I μ : ℝ) :
    nonzeroEigenvector n_I β T c_I μ 0 = 0 := by
  rw [nonzeroEigenvector_eq_smul, zero_smul]

@[simp, grind =]
lemma nonzeroEigenvector_eq_zero_iff (n_I : ℕ) (β T c_I μ V_val : ℝ) :
    nonzeroEigenvector n_I β T c_I μ V_val = 0 ↔ V_val = 0 := by
  constructor
  · intro h
    simpa using congrFun h (noEclipseViralIdx n_I)
  · rintro rfl
    exact nonzeroEigenvector_zero n_I β T c_I μ

/-- For any nonzero viral load $V_{\mathrm{val}} \neq 0$, `nonzeroEigenvector` is nonzero. -/
theorem nonzeroEigenvector_ne_zero {n_I : ℕ} {β T c_I μ V_val : ℝ} (hV : V_val ≠ 0) :
    nonzeroEigenvector n_I β T c_I μ V_val ≠ 0 :=
  (nonzeroEigenvector_eq_zero_iff n_I β T c_I μ V_val).not.mpr hV

/-- Explicit $0$-eigenvector profile on `Fin (n_I + 2)` for `noEclipseEndo n_I`:
$$\left[\frac{\beta T V}{c_I}, \frac{\beta T V}{c_I}, \dots, \frac{\beta T V}{c_I}, V,
  \frac{\beta T p \tau_I - c}{-v_a} V\right].$$ -/
noncomputable def zeroEigenvector (n_I : ℕ) (β T τ_I c_I p c v_a V_val : ℝ) : Fin (n_I + 2) → ℝ :=
  fun k ↦
    if k.1 < n_I then (1 / c_I) * (β * T * V_val)
    else if k.1 = n_I then V_val
    else ((β * T * p * τ_I - c) / (-v_a)) * V_val

lemma zeroEigenvector_def (n_I : ℕ) (β T τ_I c_I p c v_a V_val : ℝ) :
    zeroEigenvector n_I β T τ_I c_I p c v_a V_val =
      fun k ↦
        if k.1 < n_I then (1 / c_I) * (β * T * V_val)
        else if k.1 = n_I then V_val
        else ((β * T * p * τ_I - c) / (-v_a)) * V_val := rfl

@[simp, grind =]
lemma zeroEigenvector_infIdx {n_I : ℕ} (j : Fin n_I) (β T τ_I c_I p c v_a V_val : ℝ) :
    zeroEigenvector n_I β T τ_I c_I p c v_a V_val (noEclipseInfIdx j) =
      (1 / c_I) * (β * T * V_val) := by
  simp [zeroEigenvector, j.2]

@[simp, grind =]
lemma zeroEigenvector_viralIdx (n_I : ℕ) (β T τ_I c_I p c v_a V_val : ℝ) :
    zeroEigenvector n_I β T τ_I c_I p c v_a V_val (noEclipseViralIdx n_I) = V_val := by
  simp [zeroEigenvector]

@[simp, grind =]
lemma zeroEigenvector_gradIdx (n_I : ℕ) (β T τ_I c_I p c v_a V_val : ℝ) :
    zeroEigenvector n_I β T τ_I c_I p c v_a V_val (noEclipseGradIdx n_I) =
      ((β * T * p * τ_I - c) / (-v_a)) * V_val := by
  have hlt : ¬ (n_I + 1 < n_I) := by omega
  simp [zeroEigenvector, hlt]

/-- `zeroEigenvector` is homogeneous of degree $1$ in the viral coordinate $V_{\mathrm{val}}$. -/
theorem zeroEigenvector_eq_smul (n_I : ℕ) (β T τ_I c_I p c v_a V_val : ℝ) :
    zeroEigenvector n_I β T τ_I c_I p c v_a V_val =
      V_val • zeroEigenvector n_I β T τ_I c_I p c v_a 1 := by
  refine ext_noEclipse (fun j ↦ ?_) (by simp) ?_
  · simp only [zeroEigenvector_infIdx, Pi.smul_apply, smul_eq_mul, mul_one]; ring
  · simp only [zeroEigenvector_gradIdx, Pi.smul_apply, smul_eq_mul, mul_one]; ring

/-- Scalar multiplication scales the viral parameter of `zeroEigenvector`. -/
theorem smul_zeroEigenvector (n_I : ℕ) (β T τ_I c_I p c v_a r V_val : ℝ) :
    r • zeroEigenvector n_I β T τ_I c_I p c v_a V_val =
      zeroEigenvector n_I β T τ_I c_I p c v_a (r * V_val) := by
  refine ext_noEclipse (fun j ↦ ?_) (by simp) ?_
  · simp only [Pi.smul_apply, smul_eq_mul, zeroEigenvector_infIdx]; ring
  · simp only [Pi.smul_apply, smul_eq_mul, zeroEigenvector_gradIdx]; ring

@[simp, grind =]
lemma zeroEigenvector_zero (n_I : ℕ) (β T τ_I c_I p c v_a : ℝ) :
    zeroEigenvector n_I β T τ_I c_I p c v_a 0 = 0 := by
  rw [zeroEigenvector_eq_smul, zero_smul]

@[simp, grind =]
lemma zeroEigenvector_eq_zero_iff (n_I : ℕ) (β T τ_I c_I p c v_a V_val : ℝ) :
    zeroEigenvector n_I β T τ_I c_I p c v_a V_val = 0 ↔ V_val = 0 := by
  constructor
  · intro h
    simpa using congrFun h (noEclipseViralIdx n_I)
  · rintro rfl
    exact zeroEigenvector_zero n_I β T τ_I c_I p c v_a

/-- For any nonzero viral load $V_{\mathrm{val}} \neq 0$, `zeroEigenvector` is nonzero. -/
theorem zeroEigenvector_ne_zero {n_I : ℕ} {β T τ_I c_I p c v_a V_val : ℝ} (hV : V_val ≠ 0) :
    zeroEigenvector n_I β T τ_I c_I p c v_a V_val ≠ 0 :=
  (zeroEigenvector_eq_zero_iff n_I β T τ_I c_I p c v_a V_val).not.mpr hV

/-! ### Eigenspace linear system and explicit eigenspace parameterizations -/

/-- Exact coordinate linear system characterizing membership in the $\mu$-eigenspace of
`noEclipseEndo n_I β T c_I p c v_a`, corresponding to $(A - \mu I) x = 0$:
* $(-c_I - \mu) I_1 + \beta T V = 0$ (when $n_I > 0$),
* $c_I I_{j+1} + (-c_I - \mu) I_{j+2} = 0$ for $j + 1 < n_I$,
* $p \sum_{j=1}^{n_I} I_j + (-c - \mu) V + v_a W = 0$, and
* $-\mu W = 0$. -/
theorem mem_eigenspace_noEclipseEndo_iff {n_I : ℕ} {β T c_I p c v_a μ : ℝ}
    {x : Fin (n_I + 2) → ℝ} :
    x ∈ Module.End.eigenspace (noEclipseEndo n_I β T c_I p c v_a) μ ↔
      (∀ hI : 0 < n_I,
        (-c_I - μ) * x (noEclipseInfIdx ⟨0, hI⟩) + β * T * x (noEclipseViralIdx n_I) = 0) ∧
      (∀ (j : ℕ) (hj : j + 1 < n_I),
        c_I * x (noEclipseInfIdx ⟨j, by omega⟩) +
          (-c_I - μ) * x (noEclipseInfIdx ⟨j + 1, hj⟩) = 0) ∧
      (p * (∑ j : Fin n_I, x (noEclipseInfIdx j)) +
          (-c - μ) * x (noEclipseViralIdx n_I) + v_a * x (noEclipseGradIdx n_I) = 0) ∧
      (-μ * x (noEclipseGradIdx n_I) = 0) := by
  rw [Module.End.mem_eigenspace_iff]
  constructor
  · intro hx
    refine ⟨fun hI ↦ ?_, fun j hj ↦ ?_, ?_, ?_⟩
    · have h0 := congrFun hx (noEclipseInfIdx ⟨0, hI⟩)
      rw [noEclipseEndo_apply_infIdx_zero hI, Pi.smul_apply, smul_eq_mul] at h0
      linarith
    · have hj' := congrFun hx (noEclipseInfIdx ⟨j + 1, hj⟩)
      rw [noEclipseEndo_apply_infIdx_succ j hj, Pi.smul_apply, smul_eq_mul] at hj'
      linarith
    · have hv := congrFun hx (noEclipseViralIdx n_I)
      rw [noEclipseEndo_apply_viral, Pi.smul_apply, smul_eq_mul] at hv
      linarith
    · have hg := congrFun hx (noEclipseGradIdx n_I)
      rw [noEclipseEndo_apply_grad, Pi.smul_apply, smul_eq_mul] at hg
      linarith
  · rintro ⟨h0, hsucc, hviral, hgrad⟩
    refine ext_noEclipse (fun j ↦ ?_) ?_ ?_
    · rcases j with ⟨_ | k, hk⟩
      · have h0' := h0 hk
        rw [noEclipseEndo_apply_infIdx_zero hk, Pi.smul_apply, smul_eq_mul]
        linarith
      · have hk' := hsucc k hk
        rw [noEclipseEndo_apply_infIdx_succ k hk, Pi.smul_apply, smul_eq_mul]
        linarith
    · rw [noEclipseEndo_apply_viral, Pi.smul_apply, smul_eq_mul]
      linarith
    · rw [noEclipseEndo_apply_grad, Pi.smul_apply, smul_eq_mul]
      linarith

/-- When $n_I \ge 1$, $c_I > 0$, and $\beta T p > 0$, no eigenvalue $\mu$ of
`noEclipseEndo n_I β T c_I p c v_a` satisfies $c_I + \mu = 0$ (evaluating the characteristic
polynomial at $\mu = -c_I$ yields $\beta T p c_I^{n_I} > 0$). -/
theorem add_ne_zero_of_hasEigenvalue_noEclipseEndo {n_I : ℕ} {β T c_I p c v_a μ : ℝ}
    (hn : 1 ≤ n_I) (hcI : 0 < c_I) (hβTp : 0 < β * T * p)
    (heig : Module.End.HasEigenvalue (noEclipseEndo n_I β T c_I p c v_a) μ) :
    c_I + μ ≠ 0 := by
  intro hzero
  rw [hasEigenvalue_noEclipseEndo_iff] at heig
  have hpow : (c_I + μ) ^ n_I = 0 := by
    rw [hzero]
    exact zero_pow (by omega)
  rw [hpow, zero_mul, zero_mul, zero_add, sub_zero] at heig
  have hpos : 0 < β * T * p * c_I ^ n_I := mul_pos hβTp (pow_pos hcI n_I)
  exact hpos.ne' heig

private lemma mul_sum_nonzeroEigenvector_inf (n_I : ℕ) {c_I μ : ℝ} (hcI_add : c_I + μ ≠ 0) :
    (c_I + μ) ^ n_I * (-μ) * (∑ j : Fin n_I, c_I ^ j.1 / (c_I + μ) ^ (j.1 + 1)) =
      c_I ^ n_I - (c_I + μ) ^ n_I := by
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ c_I ^ k / (c_I + μ) ^ (k + 1)) n_I]
  have hclear : (c_I + μ) ^ n_I * (∑ k ∈ Finset.range n_I, c_I ^ k / (c_I + μ) ^ (k + 1)) =
      ∑ k ∈ Finset.range n_I, c_I ^ k * (c_I + μ) ^ (n_I - 1 - k) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_lt : k < n_I := Finset.mem_range.mp hk
    have hpow_eq : (c_I + μ) ^ n_I = (c_I + μ) ^ (n_I - 1 - k) * (c_I + μ) ^ (k + 1) := by
      rw [← pow_add]; congr 1; omega
    have hpow_ne : (c_I + μ) ^ (k + 1) ≠ 0 := pow_ne_zero (k + 1) hcI_add
    calc (c_I + μ) ^ n_I * (c_I ^ k / (c_I + μ) ^ (k + 1))
        = (c_I + μ) ^ (n_I - 1 - k) * ((c_I + μ) ^ (k + 1) * (c_I ^ k / (c_I + μ) ^ (k + 1))) := by
            rw [hpow_eq, mul_assoc]
      _ = c_I ^ k * (c_I + μ) ^ (n_I - 1 - k) := by
            rw [mul_div_cancel₀ _ hpow_ne, mul_comm]
  calc (c_I + μ) ^ n_I * (-μ) * (∑ k ∈ Finset.range n_I, c_I ^ k / (c_I + μ) ^ (k + 1))
      = (-μ) * ((c_I + μ) ^ n_I * ∑ k ∈ Finset.range n_I, c_I ^ k / (c_I + μ) ^ (k + 1)) := by ring
    _ = (-μ) * ∑ k ∈ Finset.range n_I, c_I ^ k * (c_I + μ) ^ (n_I - 1 - k) := by rw [hclear]
    _ = c_I ^ n_I - (c_I + μ) ^ n_I := by
        rw [show -μ = c_I - (c_I + μ) by ring]
        exact (Commute.all c_I (c_I + μ)).mul_geom_sum₂ n_I

private lemma inf_coord_eq_of_mem_eigenspace {n_I : ℕ} {c_I μ β T : ℝ} {x : Fin (n_I + 2) → ℝ}
    (hcI_add : c_I + μ ≠ 0)
    (h0 : ∀ hI : 0 < n_I,
      (-c_I - μ) * x (noEclipseInfIdx ⟨0, hI⟩) + β * T * x (noEclipseViralIdx n_I) = 0)
    (hsucc : ∀ (j : ℕ) (hj : j + 1 < n_I),
      c_I * x (noEclipseInfIdx ⟨j, by omega⟩) +
        (-c_I - μ) * x (noEclipseInfIdx ⟨j + 1, hj⟩) = 0) :
    ∀ (k : ℕ) (hk : k < n_I),
      x (noEclipseInfIdx ⟨k, hk⟩) =
        (c_I ^ k / (c_I + μ) ^ (k + 1)) * (β * T * x (noEclipseViralIdx n_I)) := by
  intro k
  induction k with
  | zero =>
    intro hk
    have h0' := h0 hk
    have heq : (c_I + μ) * x (noEclipseInfIdx ⟨0, hk⟩) = β * T * x (noEclipseViralIdx n_I) := by
      linarith
    rw [pow_zero, zero_add, pow_one, one_div_mul_eq_div, eq_div_iff hcI_add, mul_comm]
    exact heq
  | succ k ih =>
    intro hk
    have hk_prev : k < n_I := by omega
    have hstep := hsucc k hk
    have heq : (c_I + μ) * x (noEclipseInfIdx ⟨k + 1, hk⟩) =
        c_I * x (noEclipseInfIdx ⟨k, hk_prev⟩) := by linarith
    have hpow_ne : (c_I + μ) ^ (k + 1 + 1) ≠ 0 := pow_ne_zero _ hcI_add
    rw [ih hk_prev] at heq
    rw [div_mul_eq_mul_div, eq_div_iff hpow_ne]
    calc x (noEclipseInfIdx ⟨k + 1, hk⟩) * (c_I + μ) ^ (k + 1 + 1)
        = ((c_I + μ) * x (noEclipseInfIdx ⟨k + 1, hk⟩)) * (c_I + μ) ^ (k + 1) := by
            rw [pow_succ]; ring
      _ = (c_I * ((c_I ^ k / (c_I + μ) ^ (k + 1)) * (β * T * x (noEclipseViralIdx n_I)))) *
            (c_I + μ) ^ (k + 1) := by rw [heq]
      _ = c_I ^ (k + 1) * (β * T * x (noEclipseViralIdx n_I)) := by
            have hpow_ne' : (c_I + μ) ^ (k + 1) ≠ 0 := pow_ne_zero _ hcI_add
            rw [pow_succ']
            field_simp [hpow_ne']
            ring

/-- For $c_I > 0$, $\beta T p > 0$, and any nonzero eigenvalue $\mu \neq 0$ of
`noEclipseEndo n_I β T c_I p c v_a`, a vector $x$ belongs to the $\mu$-eigenspace if and only if
$x = \mathrm{nonzeroEigenvector}\,n_I\,\beta\,T\,c_I\,\mu\,V_{\mathrm{val}}$ for some
$V_{\mathrm{val}} \in \mathbb{R}$ (with no condition required on $v_a$). -/
theorem mem_eigenspace_noEclipseEndo_of_ne_zero {n_I : ℕ} {β T c_I p c v_a μ : ℝ}
    (hcI : 0 < c_I) (hβTp : 0 < β * T * p) (hμ : μ ≠ 0)
    (heig : Module.End.HasEigenvalue (noEclipseEndo n_I β T c_I p c v_a) μ)
    {x : Fin (n_I + 2) → ℝ} :
    x ∈ Module.End.eigenspace (noEclipseEndo n_I β T c_I p c v_a) μ ↔
      ∃ V_val : ℝ, x = nonzeroEigenvector n_I β T c_I μ V_val := by
  constructor
  · intro hx
    rw [mem_eigenspace_noEclipseEndo_iff] at hx
    rcases hx with ⟨h0, hsucc, _, hgrad⟩
    have hw : x (noEclipseGradIdx n_I) = 0 := by
      have hμ' : -μ ≠ 0 := neg_ne_zero.mpr hμ
      exact (mul_eq_zero.mp hgrad).resolve_left hμ'
    refine ⟨x (noEclipseViralIdx n_I), ext_noEclipse (fun j ↦ ?_) ?_ ?_⟩
    · have hj := j.2
      have hcI_add : c_I + μ ≠ 0 :=
        add_ne_zero_of_hasEigenvalue_noEclipseEndo (by omega) hcI hβTp heig
      rw [nonzeroEigenvector_infIdx]
      exact inf_coord_eq_of_mem_eigenspace hcI_add h0 hsucc j.1 hj
    · simp
    · simp [hw]
  · rintro ⟨V_val, rfl⟩
    rw [mem_eigenspace_noEclipseEndo_iff]
    rcases Nat.eq_zero_or_pos n_I with rfl | hn
    · rw [hasEigenvalue_noEclipseEndo_iff] at heig
      simp only [pow_zero, one_mul, sub_self, mul_zero, add_zero] at heig
      have hcμ : c + μ = 0 := (mul_eq_zero.mp heig).resolve_right hμ
      refine ⟨fun hI ↦ (Nat.not_lt_zero 0 hI).elim, fun j hj ↦ (Nat.not_lt_zero _ hj).elim,
        ?_, ?_⟩
      · simp only [Finset.univ_eq_empty, Finset.sum_empty, mul_zero, zero_add,
          nonzeroEigenvector_viralIdx, nonzeroEigenvector_gradIdx, add_zero]
        have : -c - μ = -(c + μ) := by ring
        rw [this, hcμ, neg_zero, zero_mul]
      · simp
    · have hcI_add : c_I + μ ≠ 0 :=
        add_ne_zero_of_hasEigenvalue_noEclipseEndo hn hcI hβTp heig
      refine ⟨fun hI ↦ ?_, fun j hj ↦ ?_, ?_, ?_⟩
      · simp only [nonzeroEigenvector_infIdx, pow_zero, zero_add, pow_one,
          nonzeroEigenvector_viralIdx]
        field_simp [hcI_add]
        ring
      · simp only [nonzeroEigenvector_infIdx]
        have hpow1 : (c_I + μ) ^ (j + 1) ≠ 0 := pow_ne_zero _ hcI_add
        have hpow2 : (c_I + μ) ^ (j + 1 + 1) ≠ 0 := pow_ne_zero _ hcI_add
        field_simp [hpow1, hpow2]
        ring
      · simp only [nonzeroEigenvector_infIdx, nonzeroEigenvector_viralIdx,
          nonzeroEigenvector_gradIdx, mul_zero, add_zero, ← Finset.sum_mul]
        have hfac_ne : (c_I + μ) ^ n_I * (-μ) ≠ 0 :=
          mul_ne_zero (pow_ne_zero n_I hcI_add) (neg_ne_zero.mpr hμ)
        apply (mul_eq_zero_iff_left hfac_ne).mp
        let S := ∑ j : Fin n_I, c_I ^ j.1 / (c_I + μ) ^ (j.1 + 1)
        calc (c_I + μ) ^ n_I * (-μ) * (p * (S * (β * T * V_val)) + (-c - μ) * V_val)
            = V_val * ((c_I + μ) ^ n_I * (c + μ) * μ +
                β * T * p * ((c_I + μ) ^ n_I * (-μ) * S)) := by ring
          _ = V_val * ((c_I + μ) ^ n_I * (c + μ) * μ +
                β * T * p * (c_I ^ n_I - (c_I + μ) ^ n_I)) := by
              rw [mul_sum_nonzeroEigenvector_inf n_I hcI_add]
          _ = 0 := by rw [(hasEigenvalue_noEclipseEndo_iff _ _ _ _ _ _ _ _).mp heig, mul_zero]
      · simp

/-- For $c_I > 0$, $\beta T p > 0$, and any nonzero eigenvalue $\mu \neq 0$ of
`noEclipseEndo n_I β T c_I p c v_a`, the $\mu$-eigenspace is the one-dimensional line spanned by
`nonzeroEigenvector n_I β T c_I μ 1`. -/
theorem eigenspace_noEclipseEndo_eq_span_of_ne_zero {n_I : ℕ} {β T c_I p c v_a μ : ℝ}
    (hcI : 0 < c_I) (hβTp : 0 < β * T * p) (hμ : μ ≠ 0)
    (heig : Module.End.HasEigenvalue (noEclipseEndo n_I β T c_I p c v_a) μ) :
    Module.End.eigenspace (noEclipseEndo n_I β T c_I p c v_a) μ =
      Submodule.span ℝ {nonzeroEigenvector n_I β T c_I μ 1} := by
  ext x
  rw [mem_eigenspace_noEclipseEndo_of_ne_zero hcI hβTp hμ heig, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨V_val, rfl⟩
    exact ⟨V_val, (nonzeroEigenvector_eq_smul n_I β T c_I μ V_val).symm⟩
  · rintro ⟨V_val, rfl⟩
    exact ⟨V_val, (nonzeroEigenvector_eq_smul n_I β T c_I μ V_val).symm⟩

private lemma mem_eigenspace_noEclipseEndo_zero_iff_coords {n_I : ℕ} {β T τ_I p c v_a : ℝ}
    (hn : 1 ≤ n_I) (hτ : 0 < τ_I) {x : Fin (n_I + 2) → ℝ} :
    x ∈ Module.End.eigenspace (noEclipseEndo n_I β T (infectiousRate n_I τ_I) p c v_a) 0 ↔
      (∀ j : Fin n_I,
        x (noEclipseInfIdx j) =
          (1 / infectiousRate n_I τ_I) * (β * T * x (noEclipseViralIdx n_I))) ∧
      (β * T * p * τ_I - c) * x (noEclipseViralIdx n_I) + v_a * x (noEclipseGradIdx n_I) = 0 := by
  have hcI_ne : infectiousRate n_I τ_I ≠ 0 := infectiousRate_ne_zero (by omega) hτ.ne'
  have hdiv : (n_I : ℝ) / infectiousRate n_I τ_I = τ_I :=
    natCast_div_infectiousRate (by omega) hτ.ne'
  rw [mem_eigenspace_noEclipseEndo_iff]
  constructor
  · rintro ⟨h0, hsucc, hviral, _⟩
    have hinf : ∀ j : Fin n_I,
        x (noEclipseInfIdx j) =
          (1 / infectiousRate n_I τ_I) * (β * T * x (noEclipseViralIdx n_I)) := by
      intro j
      have hgen := inf_coord_eq_of_mem_eigenspace (μ := 0) (by simpa using hcI_ne) h0 hsucc
        j.1 j.2
      rw [add_zero] at hgen
      have hpow : infectiousRate n_I τ_I ^ j.1 / infectiousRate n_I τ_I ^ (j.1 + 1) =
          1 / infectiousRate n_I τ_I := by
        have hpow_ne : infectiousRate n_I τ_I ^ j.1 ≠ 0 := pow_ne_zero j.1 hcI_ne
        rw [pow_succ, ← div_div, div_self hpow_ne]
      simpa [hpow] using hgen
    refine ⟨hinf, ?_⟩
    have hsum : (∑ j : Fin n_I, x (noEclipseInfIdx j)) =
        τ_I * (β * T * x (noEclipseViralIdx n_I)) := by
      simp_rw [hinf, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      calc (n_I : ℝ) * ((1 / infectiousRate n_I τ_I) * (β * T * x (noEclipseViralIdx n_I)))
          = ((n_I : ℝ) / infectiousRate n_I τ_I) * (β * T * x (noEclipseViralIdx n_I)) := by ring
        _ = τ_I * (β * T * x (noEclipseViralIdx n_I)) := by rw [hdiv]
    rw [hsum] at hviral
    linarith
  · rintro ⟨hinf, hrel⟩
    refine ⟨fun hI ↦ ?_, fun j hj ↦ ?_, ?_, by simp⟩
    · rw [hinf ⟨0, hI⟩, sub_zero]
      field_simp [hcI_ne]
      ring
    · rw [hinf ⟨j, by omega⟩, hinf ⟨j + 1, hj⟩]
      ring
    · have hsum : (∑ j : Fin n_I, x (noEclipseInfIdx j)) =
          τ_I * (β * T * x (noEclipseViralIdx n_I)) := by
        simp_rw [hinf, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        calc (n_I : ℝ) * ((1 / infectiousRate n_I τ_I) * (β * T * x (noEclipseViralIdx n_I)))
            = ((n_I : ℝ) / infectiousRate n_I τ_I) * (β * T * x (noEclipseViralIdx n_I)) := by ring
          _ = τ_I * (β * T * x (noEclipseViralIdx n_I)) := by rw [hdiv]
      rw [hsum]
      linarith

/-- When $n_I \ge 1$, $\tau_I > 0$, and $v_a \neq 0$, a vector $x$ belongs to the $0$-eigenspace of
`noEclipseEndo n_I β T (infectiousRate n_I τ_I) p c v_a` if and only if $x$ equals
`zeroEigenvector n_I β T τ_I (infectiousRate n_I τ_I) p c v_a V_val` for some
$V_{\mathrm{val}} \in \mathbb{R}$. -/
theorem mem_eigenspace_noEclipseEndo_zero {n_I : ℕ} {β T τ_I p c v_a : ℝ}
    (hn : 1 ≤ n_I) (hτ : 0 < τ_I) (hv : v_a ≠ 0) {x : Fin (n_I + 2) → ℝ} :
    x ∈ Module.End.eigenspace (noEclipseEndo n_I β T (infectiousRate n_I τ_I) p c v_a) 0 ↔
      ∃ V_val : ℝ,
        x = zeroEigenvector n_I β T τ_I (infectiousRate n_I τ_I) p c v_a V_val := by
  rw [mem_eigenspace_noEclipseEndo_zero_iff_coords hn hτ]
  have hnv : -v_a ≠ 0 := neg_ne_zero.mpr hv
  constructor
  · rintro ⟨hinf, hrel⟩
    refine ⟨x (noEclipseViralIdx n_I), ext_noEclipse (fun j ↦ ?_) ?_ ?_⟩
    · rw [zeroEigenvector_infIdx, hinf j]
    · simp
    · rw [zeroEigenvector_gradIdx, div_mul_eq_mul_div, eq_div_iff hnv]
      linarith
  · rintro ⟨V_val, rfl⟩
    refine ⟨fun j ↦ by simp, ?_⟩
    simp only [zeroEigenvector_viralIdx, zeroEigenvector_gradIdx]
    field_simp [hv]
    ring

/-- When $n_I \ge 1$, $\tau_I > 0$, and $v_a \neq 0$, the $0$-eigenspace of
`noEclipseEndo n_I β T (infectiousRate n_I τ_I) p c v_a` is the one-dimensional line spanned by
`zeroEigenvector n_I β T τ_I (infectiousRate n_I τ_I) p c v_a 1`. -/
theorem eigenspace_noEclipseEndo_zero_eq_span {n_I : ℕ} {β T τ_I p c v_a : ℝ}
    (hn : 1 ≤ n_I) (hτ : 0 < τ_I) (hv : v_a ≠ 0) :
    Module.End.eigenspace (noEclipseEndo n_I β T (infectiousRate n_I τ_I) p c v_a) 0 =
      Submodule.span ℝ {zeroEigenvector n_I β T τ_I (infectiousRate n_I τ_I) p c v_a 1} := by
  ext x
  rw [mem_eigenspace_noEclipseEndo_zero hn hτ hv, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨V_val, rfl⟩
    exact ⟨V_val,
      (zeroEigenvector_eq_smul n_I β T τ_I (infectiousRate n_I τ_I) p c v_a V_val).symm⟩
  · rintro ⟨V_val, rfl⟩
    exact ⟨V_val,
      (zeroEigenvector_eq_smul n_I β T τ_I (infectiousRate n_I τ_I) p c v_a V_val).symm⟩

/-! ### Geometric multiplicity of real eigenvalues and sharpness at $v_a = 0$ -/

/-- For $c_I > 0$, $\beta T p > 0$, and any nonzero eigenvalue $\mu \neq 0$ of
`noEclipseEndo n_I β T c_I p c v_a`, the geometric multiplicity
$\dim_{\mathbb{R}} \mathrm{eigenspace}\,\varphi\,\mu$ equals $1$. -/
theorem finrank_eigenspace_noEclipseEndo_eq_one_of_ne_zero {n_I : ℕ} {β T c_I p c v_a μ : ℝ}
    (hcI : 0 < c_I) (hβTp : 0 < β * T * p) (hμ : μ ≠ 0)
    (heig : Module.End.HasEigenvalue (noEclipseEndo n_I β T c_I p c v_a) μ) :
    Module.finrank ℝ (Module.End.eigenspace (noEclipseEndo n_I β T c_I p c v_a) μ) = 1 := by
  rw [eigenspace_noEclipseEndo_eq_span_of_ne_zero hcI hβTp hμ heig]
  exact finrank_span_singleton (nonzeroEigenvector_ne_zero one_ne_zero)

/-- When $n_I \ge 1$, $\tau_I > 0$, and either $v_a \neq 0$ or $c \neq \beta T p \tau_I$, the
geometric multiplicity of the eigenvalue $0$ of
`noEclipseEndo n_I β T (infectiousRate n_I τ_I) p c v_a` equals $1$. -/
theorem finrank_eigenspace_noEclipseEndo_zero_eq_one {n_I : ℕ} {β T τ_I p c v_a : ℝ}
    (hn : 1 ≤ n_I) (hτ : 0 < τ_I) (hv : v_a ≠ 0 ∨ c ≠ β * T * p * τ_I) :
    Module.finrank ℝ
      (Module.End.eigenspace (noEclipseEndo n_I β T (infectiousRate n_I τ_I) p c v_a) 0) = 1 := by
  by_cases hva : v_a ≠ 0
  · rw [eigenspace_noEclipseEndo_zero_eq_span hn hτ hva]
    exact finrank_span_singleton (zeroEigenvector_ne_zero one_ne_zero)
  · have hc_ne : c ≠ β * T * p * τ_I := hv.resolve_left hva
    push Not at hva
    subst hva
    have hspan :
        Module.End.eigenspace (noEclipseEndo n_I β T (infectiousRate n_I τ_I) p c 0) 0 =
          Submodule.span ℝ {Pi.single (noEclipseGradIdx n_I) (1 : ℝ)} := by
      ext x
      rw [mem_eigenspace_noEclipseEndo_zero_iff_coords hn hτ, Submodule.mem_span_singleton]
      constructor
      · rintro ⟨hinf, hrel⟩
        rw [zero_mul, add_zero] at hrel
        have hsub_ne : β * T * p * τ_I - c ≠ 0 := sub_ne_zero.mpr hc_ne.symm
        have hV0 : x (noEclipseViralIdx n_I) = 0 := (mul_eq_zero.mp hrel).resolve_left hsub_ne
        refine ⟨x (noEclipseGradIdx n_I), (ext_noEclipse (fun j ↦ ?_) ?_ ?_).symm⟩
        · rw [hinf j, hV0, mul_zero, mul_zero, Pi.smul_apply,
            Pi.single_eq_of_ne (noEclipseInfIdx_ne_gradIdx j), smul_zero]
        · rw [hV0, Pi.smul_apply,
            Pi.single_eq_of_ne (noEclipseViralIdx_ne_gradIdx n_I), smul_zero]
        · simp
      · rintro ⟨w, rfl⟩
        refine ⟨fun j ↦ ?_, ?_⟩
        · simp
        · simp
    rw [hspan]
    refine finrank_span_singleton ?_
    intro h0
    have h1 := congrFun h0 (noEclipseGradIdx n_I)
    simp at h1

/-- Every real eigenvalue $\mu$ of `noEclipseEndo n_I β T (infectiousRate n_I τ_I) p c v_a` has
geometric multiplicity $1$ when $n_I \ge 1$, $\beta > 0$, $T > 0$, $p > 0$, $\tau_I > 0$, and
$v_a \neq 0$. -/
theorem finrank_eigenspace_noEclipseEndo_eq_one {n_I : ℕ} {β T τ_I p c v_a μ : ℝ}
    (hn : 1 ≤ n_I) (hβ : 0 < β) (hT : 0 < T) (hp : 0 < p) (hτ : 0 < τ_I) (hv : v_a ≠ 0)
    (heig : Module.End.HasEigenvalue
      (noEclipseEndo n_I β T (infectiousRate n_I τ_I) p c v_a) μ) :
    Module.finrank ℝ
      (Module.End.eigenspace (noEclipseEndo n_I β T (infectiousRate n_I τ_I) p c v_a) μ) = 1 := by
  rcases eq_or_ne μ 0 with rfl | hμ
  · exact finrank_eigenspace_noEclipseEndo_zero_eq_one hn hτ (Or.inl hv)
  · exact finrank_eigenspace_noEclipseEndo_eq_one_of_ne_zero
      (infectiousRate_pos (by omega) hτ) (mul_pos (mul_pos hβ hT) hp) hμ heig

/-- Every real eigenvalue $\mu$ of the eclipse-free hyperplane endomorphism
`influenzaSliceEndo 0 n_I β T c_E (infectiousRate n_I τ_I) p c v_a` has geometric multiplicity $1$
when $n_I \ge 1$, $\beta > 0$, $T > 0$, $p > 0$, $\tau_I > 0$, and $v_a \neq 0$. -/
theorem finrank_eigenspace_influenzaSliceEndo_zero_eq_one_of_hasEigenvalue
    {n_I : ℕ} {β T c_E τ_I p c v_a μ : ℝ}
    (hn : 1 ≤ n_I) (hβ : 0 < β) (hT : 0 < T) (hp : 0 < p) (hτ : 0 < τ_I) (hv : v_a ≠ 0)
    (heig : Module.End.HasEigenvalue
      (influenzaSliceEndo 0 n_I β T c_E (infectiousRate n_I τ_I) p c v_a) μ) :
    Module.finrank ℝ
      (Module.End.eigenspace
        (influenzaSliceEndo 0 n_I β T c_E (infectiousRate n_I τ_I) p c v_a) μ) = 1 := by
  rw [finrank_eigenspace_influenzaSliceEndo_zero_eq]
  rw [hasEigenvalue_influenzaSliceEndo_zero_iff] at heig
  exact finrank_eigenspace_noEclipseEndo_eq_one hn hβ hT hp hτ hv heig

/-- Sharpness of the condition $v_a \neq 0 \vee c \neq \beta T p \tau_I$: when $n_I \ge 1$,
$\tau_I > 0$, $v_a = 0$, and $c = \beta T p \tau_I$, the $0$-eigenspace of
`noEclipseEndo n_I β T (infectiousRate n_I τ_I) p c 0` has dimension $2$. -/
theorem finrank_eigenspace_noEclipseEndo_zero_eq_two_of_va_eq_zero
    {n_I : ℕ} {β T τ_I p c : ℝ} (hn : 1 ≤ n_I) (hτ : 0 < τ_I) (hc : c = β * T * p * τ_I) :
    Module.finrank ℝ
      (Module.End.eigenspace (noEclipseEndo n_I β T (infectiousRate n_I τ_I) p c 0) 0) = 2 := by
  let c_I := infectiousRate n_I τ_I
  let e₁ : Fin (n_I + 2) → ℝ := zeroEigenvector n_I β T τ_I c_I p c 0 1
  let e₂ : Fin (n_I + 2) → ℝ := Pi.single (noEclipseGradIdx n_I) (1 : ℝ)
  have he₂_ne : e₂ ≠ 0 := by
    intro h0
    have h1 := congrFun h0 (noEclipseGradIdx n_I)
    simp [e₂] at h1
  have hlin : LinearIndependent ℝ ![e₁, e₂] :=
    linearIndependent_pair_of_apply_eq_one_zero (noEclipseViralIdx n_I)
      (by simp [e₁])
      (by simp [e₂])
      he₂_ne
  have hspan :
      Module.End.eigenspace (noEclipseEndo n_I β T c_I p c 0) 0 =
        Submodule.span ℝ (Set.range ![e₁, e₂]) := by
    ext x
    rw [mem_eigenspace_noEclipseEndo_zero_iff_coords hn hτ, Submodule.mem_span_range_iff_exists_fun]
    constructor
    · rintro ⟨hinf, _⟩
      refine ⟨![x (noEclipseViralIdx n_I), x (noEclipseGradIdx n_I)], ?_⟩
      rw [Fin.sum_univ_two]
      refine ext_noEclipse (fun j ↦ ?_) ?_ ?_
      · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Pi.add_apply, Pi.smul_apply,
          smul_eq_mul, e₁, e₂, c_I, zeroEigenvector_infIdx,
          Pi.single_eq_of_ne (noEclipseInfIdx_ne_gradIdx j), hinf j]
        ring
      · simp [e₁, e₂]
      · simp [e₁, e₂]
    · rintro ⟨g, rfl⟩
      rw [Fin.sum_univ_two]
      refine ⟨fun j ↦ ?_, ?_⟩
      · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Pi.add_apply, Pi.smul_apply,
          smul_eq_mul, e₁, e₂, zeroEigenvector_infIdx, zeroEigenvector_viralIdx,
          Pi.single_eq_of_ne (noEclipseInfIdx_ne_gradIdx j),
          Pi.single_eq_of_ne (noEclipseViralIdx_ne_gradIdx n_I)]
        ring
      · rw [hc, sub_self, zero_mul, zero_mul, add_zero]
  rw [hspan, finrank_span_eq_card hlin, Fintype.card_fin]

/-! ### Threshold Jordan generalized $0$-eigenvector ($c = \beta T p \tau_I$) -/

/-- Explicit Jordan generalized $0$-eigenvector of order $2$ on `Fin (n_I + 2)` at the threshold
$c = \beta T p \tau_I$:
$$\left[-\frac{\beta T}{c_I^2}, -\frac{2 \beta T}{c_I^2}, \dots, -\frac{n_I \beta T}{c_I^2}, 0,
  \frac{1 + p \sum_{j=1}^{n_I} j \beta T / c_I^2}{v_a}\right].$$ -/
noncomputable def thresholdGenZeroVec (n_I : ℕ) (β T c_I p v_a : ℝ) : Fin (n_I + 2) → ℝ :=
  fun k ↦
    if k.1 < n_I then -((k.1 + 1 : ℝ) * β * T / c_I ^ 2)
    else if k.1 = n_I then 0
    else (1 + p * (∑ j : Fin n_I, (j.1 + 1 : ℝ) * β * T / c_I ^ 2)) / v_a

lemma thresholdGenZeroVec_def (n_I : ℕ) (β T c_I p v_a : ℝ) :
    thresholdGenZeroVec n_I β T c_I p v_a =
      fun k ↦
        if k.1 < n_I then -((k.1 + 1 : ℝ) * β * T / c_I ^ 2)
        else if k.1 = n_I then 0
        else (1 + p * (∑ j : Fin n_I, (j.1 + 1 : ℝ) * β * T / c_I ^ 2)) / v_a := rfl

@[simp, grind =]
lemma thresholdGenZeroVec_infIdx {n_I : ℕ} (j : Fin n_I) (β T c_I p v_a : ℝ) :
    thresholdGenZeroVec n_I β T c_I p v_a (noEclipseInfIdx j) =
      -((j.1 + 1 : ℝ) * β * T / c_I ^ 2) := by
  simp [thresholdGenZeroVec, j.2]

@[simp, grind =]
lemma thresholdGenZeroVec_viralIdx (n_I : ℕ) (β T c_I p v_a : ℝ) :
    thresholdGenZeroVec n_I β T c_I p v_a (noEclipseViralIdx n_I) = 0 := by
  simp [thresholdGenZeroVec]

@[simp, grind =]
lemma thresholdGenZeroVec_gradIdx (n_I : ℕ) (β T c_I p v_a : ℝ) :
    thresholdGenZeroVec n_I β T c_I p v_a (noEclipseGradIdx n_I) =
      (1 + p * (∑ j : Fin n_I, (j.1 + 1 : ℝ) * β * T / c_I ^ 2)) / v_a := by
  have hlt : ¬ (n_I + 1 < n_I) := by omega
  simp [thresholdGenZeroVec, hlt]

/-- Whenever $v_a \neq 0$, `thresholdGenZeroVec` is nonzero. -/
theorem thresholdGenZeroVec_ne_zero {n_I : ℕ} {β T c_I p v_a : ℝ} (hv : v_a ≠ 0) :
    thresholdGenZeroVec n_I β T c_I p v_a ≠ 0 := by
  intro h0
  have hinf : ∀ j : Fin n_I, (j.1 + 1 : ℝ) * β * T / c_I ^ 2 = 0 := by
    intro j
    have hj := congrFun h0 (noEclipseInfIdx j)
    simp only [thresholdGenZeroVec_infIdx, Pi.zero_apply, neg_eq_zero] at hj
    exact hj
  have hsum : (∑ j : Fin n_I, (j.1 + 1 : ℝ) * β * T / c_I ^ 2) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ hinf j
  have hgrad := congrFun h0 (noEclipseGradIdx n_I)
  simp only [thresholdGenZeroVec_gradIdx, hsum, mul_zero, add_zero, Pi.zero_apply] at hgrad
  exact div_ne_zero one_ne_zero hv hgrad

/-- At the threshold $c = \beta T p \tau_I$ with $n_I \ge 1$, $\tau_I > 0$, and $v_a \neq 0$,
applying `noEclipseEndo n_I β T (infectiousRate n_I τ_I) p c v_a` to `thresholdGenZeroVec` yields
the normalized $0$-eigenvector
`zeroEigenvector n_I β T τ_I (infectiousRate n_I τ_I) p c v_a 1`. -/
theorem noEclipseEndo_thresholdGenZeroVec {n_I : ℕ} {β T τ_I p c v_a : ℝ}
    (hn : 1 ≤ n_I) (hτ : 0 < τ_I) (hv : v_a ≠ 0) (hc : c = β * T * p * τ_I) :
    noEclipseEndo n_I β T (infectiousRate n_I τ_I) p c v_a
        (thresholdGenZeroVec n_I β T (infectiousRate n_I τ_I) p v_a) =
      zeroEigenvector n_I β T τ_I (infectiousRate n_I τ_I) p c v_a 1 := by
  let c_I := infectiousRate n_I τ_I
  have hcI : c_I ≠ 0 := infectiousRate_ne_zero (by omega) hτ.ne'
  refine ext_noEclipse (fun j ↦ ?_) ?_ ?_
  · rcases j with ⟨_ | k, hk⟩
    · rw [noEclipseEndo_apply_infIdx_zero hk]
      simp only [thresholdGenZeroVec_viralIdx, thresholdGenZeroVec_infIdx,
        Nat.cast_zero, zero_add, zeroEigenvector_infIdx, mul_zero, zero_sub]
      field_simp [hcI]
    · rw [noEclipseEndo_apply_infIdx_succ k hk]
      simp only [thresholdGenZeroVec_infIdx, zeroEigenvector_infIdx, Nat.cast_add, Nat.cast_one]
      field_simp [hcI]
      ring
  · rw [noEclipseEndo_apply_viral]
    simp only [thresholdGenZeroVec_infIdx, thresholdGenZeroVec_viralIdx,
      thresholdGenZeroVec_gradIdx, zeroEigenvector_viralIdx, Finset.sum_neg_distrib, mul_neg,
      mul_zero, sub_zero]
    rw [mul_div_cancel₀ _ hv]
    ring
  · rw [noEclipseEndo_apply_grad, zeroEigenvector_gradIdx, hc, sub_self, zero_div, zero_mul]

/-- Whenever $v_a \neq 0$, `thresholdGenZeroVec n_I β T c_I p v_a` does not lie in the
$0$-eigenspace of `noEclipseEndo n_I β T c_I p c v_a` (its image has viral coordinate $1$). -/
theorem thresholdGenZeroVec_notMem_eigenspace_zero {n_I : ℕ} {β T c_I p c v_a : ℝ}
    (hv : v_a ≠ 0) :
    thresholdGenZeroVec n_I β T c_I p v_a ∉
      Module.End.eigenspace (noEclipseEndo n_I β T c_I p c v_a) 0 := by
  intro hmem
  rw [Module.End.mem_eigenspace_iff, zero_smul] at hmem
  have hviral := congrFun hmem (noEclipseViralIdx n_I)
  rw [noEclipseEndo_apply_viral, Pi.zero_apply] at hviral
  simp only [thresholdGenZeroVec_infIdx, thresholdGenZeroVec_viralIdx,
    thresholdGenZeroVec_gradIdx, Finset.sum_neg_distrib, mul_neg, mul_zero, sub_zero] at hviral
  rw [mul_div_cancel₀ _ hv] at hviral
  have h1 : (1 : ℝ) = 0 := by linarith
  exact one_ne_zero h1

/-- At the threshold $c = \beta T p \tau_I$ with $n_I \ge 1$, $\tau_I > 0$, and $v_a \neq 0$,
`thresholdGenZeroVec` belongs to the order-$2$ generalized $0$-eigenspace
$\ker(\varphi^2) = \mathrm{genEigenspace}\,\varphi\,0\,2$. -/
theorem thresholdGenZeroVec_mem_genEigenspace_two {n_I : ℕ} {β T τ_I p c v_a : ℝ}
    (hn : 1 ≤ n_I) (hτ : 0 < τ_I) (hv : v_a ≠ 0) (hc : c = β * T * p * τ_I) :
    thresholdGenZeroVec n_I β T (infectiousRate n_I τ_I) p v_a ∈
      Module.End.genEigenspace
        (noEclipseEndo n_I β T (infectiousRate n_I τ_I) p c v_a) 0 (2 : ℕ) := by
  rw [Module.End.mem_genEigenspace_nat]
  simp only [zero_smul, sub_zero, LinearMap.mem_ker, sq, mul_apply_eq_comp]
  rw [noEclipseEndo_thresholdGenZeroVec hn hτ hv hc]
  have hu :
      zeroEigenvector n_I β T τ_I (infectiousRate n_I τ_I) p c v_a 1 ∈
        Module.End.eigenspace (noEclipseEndo n_I β T (infectiousRate n_I τ_I) p c v_a) 0 :=
    (mem_eigenspace_noEclipseEndo_zero hn hτ hv).mpr ⟨1, rfl⟩
  rw [Module.End.mem_eigenspace_iff, zero_smul] at hu
  exact hu

/-- Whenever $v_a \neq 0$, the normalized $0$-eigenvector `zeroEigenvector ... 1` and the
generalized $0$-eigenvector `thresholdGenZeroVec` are linearly independent over $\mathbb{R}$. -/
theorem linearIndependent_zeroEigenvector_thresholdGenZeroVec
    {n_I : ℕ} {β T τ_I c_I p c v_a : ℝ} (hv : v_a ≠ 0) :
    LinearIndependent ℝ
      ![zeroEigenvector n_I β T τ_I c_I p c v_a 1,
        thresholdGenZeroVec n_I β T c_I p v_a] :=
  linearIndependent_pair_of_apply_eq_one_zero (noEclipseViralIdx n_I)
    (by simp) (by simp) (thresholdGenZeroVec_ne_zero hv)

/-- At the threshold $c = \beta T p \tau_I$ with $n_I \ge 1$, $\tau_I > 0$, and $v_a \neq 0$, the
order-$2$ generalized $0$-eigenspace of `noEclipseEndo n_I β T (infectiousRate n_I τ_I) p c v_a` is
spanned by `zeroEigenvector ... 1` and `thresholdGenZeroVec`. -/
theorem genEigenspace_noEclipseEndo_zero_two_eq_span {n_I : ℕ} {β T τ_I p c v_a : ℝ}
    (hn : 1 ≤ n_I) (hτ : 0 < τ_I) (hv : v_a ≠ 0) (hc : c = β * T * p * τ_I) :
    Module.End.genEigenspace
        (noEclipseEndo n_I β T (infectiousRate n_I τ_I) p c v_a) 0 (2 : ℕ) =
      Submodule.span ℝ
        (Set.range
          ![zeroEigenvector n_I β T τ_I (infectiousRate n_I τ_I) p c v_a 1,
            thresholdGenZeroVec n_I β T (infectiousRate n_I τ_I) p v_a]) := by
  let c_I := infectiousRate n_I τ_I
  let φ := noEclipseEndo n_I β T c_I p c v_a
  let u := zeroEigenvector n_I β T τ_I c_I p c v_a 1
  let w := thresholdGenZeroVec n_I β T c_I p v_a
  have hφw : φ w = u := noEclipseEndo_thresholdGenZeroVec hn hτ hv hc
  have hu_mem : u ∈ Module.End.eigenspace φ 0 :=
    (mem_eigenspace_noEclipseEndo_zero hn hτ hv).mpr ⟨1, rfl⟩
  have hφu : φ u = 0 := by
    rw [Module.End.mem_eigenspace_iff, zero_smul] at hu_mem
    exact hu_mem
  apply le_antisymm
  · intro x hx
    rw [Module.End.mem_genEigenspace_nat] at hx
    simp only [zero_smul, sub_zero, LinearMap.mem_ker, sq, mul_apply_eq_comp] at hx
    have hφx_mem : φ x ∈ Module.End.eigenspace φ 0 := by
      rw [Module.End.mem_eigenspace_iff, zero_smul]
      exact hx
    obtain ⟨a, ha⟩ := (mem_eigenspace_noEclipseEndo_zero hn hτ hv).mp hφx_mem
    rw [zeroEigenvector_eq_smul] at ha
    have hdiff_mem : x - a • w ∈ Module.End.eigenspace φ 0 := by
      rw [Module.End.mem_eigenspace_iff, zero_smul, map_sub, map_smul, hφw, ha, sub_self]
    obtain ⟨b, hb⟩ := (mem_eigenspace_noEclipseEndo_zero hn hτ hv).mp hdiff_mem
    rw [zeroEigenvector_eq_smul] at hb
    rw [Submodule.mem_span_range_iff_exists_fun]
    refine ⟨![b, a], ?_⟩
    rw [Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    calc b • u + a • w = (x - a • w) + a • w := by rw [← hb]
      _ = x := sub_add_cancel x (a • w)
  · rw [Submodule.span_le]
    rintro y ⟨k, rfl⟩
    rcases k with ⟨_ | _ | _, hk⟩
    · have hle : Module.End.genEigenspace φ 0 (1 : ℕ) ≤ Module.End.genEigenspace φ 0 (2 : ℕ) :=
        (Module.End.genEigenspace φ 0).monotone (by norm_num)
      apply hle
      rw [Nat.cast_one, Module.End.mem_genEigenspace_one, zero_smul]
      exact hφu
    · exact thresholdGenZeroVec_mem_genEigenspace_two hn hτ hv hc
    · omega

/-- At the threshold $c = \beta T p \tau_I$ with $n_I \ge 1$, $\tau_I > 0$, and $v_a \neq 0$, the
order-$2$ generalized $0$-eigenspace of `noEclipseEndo n_I β T (infectiousRate n_I τ_I) p c v_a`
has dimension $2$. -/
theorem finrank_genEigenspace_noEclipseEndo_zero_two {n_I : ℕ} {β T τ_I p c v_a : ℝ}
    (hn : 1 ≤ n_I) (hτ : 0 < τ_I) (hv : v_a ≠ 0) (hc : c = β * T * p * τ_I) :
    Module.finrank ℝ
      (Module.End.genEigenspace
        (noEclipseEndo n_I β T (infectiousRate n_I τ_I) p c v_a) 0 (2 : ℕ)) = 2 := by
  rw [genEigenspace_noEclipseEndo_zero_two_eq_span hn hτ hv hc,
    finrank_span_eq_card (linearIndependent_zeroEigenvector_thresholdGenZeroVec hv),
    Fintype.card_fin]

/-- Away from the threshold ($c \neq \beta T p \tau_I$), with $n_I \ge 1$, $\tau_I > 0$, and
$v_a \neq 0$, no Jordan generalized $0$-eigenvectors of order $2$ exist: the order-$2$ generalized
$0$-eigenspace coincides with the $1$-dimensional $0$-eigenspace. -/
theorem genEigenspace_noEclipseEndo_zero_two_eq_eigenspace_of_ne
    {n_I : ℕ} {β T τ_I p c v_a : ℝ}
    (hn : 1 ≤ n_I) (hτ : 0 < τ_I) (hv : v_a ≠ 0) (hc : c ≠ β * T * p * τ_I) :
    Module.End.genEigenspace
        (noEclipseEndo n_I β T (infectiousRate n_I τ_I) p c v_a) 0 (2 : ℕ) =
      Module.End.eigenspace (noEclipseEndo n_I β T (infectiousRate n_I τ_I) p c v_a) 0 := by
  let c_I := infectiousRate n_I τ_I
  let φ := noEclipseEndo n_I β T c_I p c v_a
  apply le_antisymm
  · intro x hx
    rw [Module.End.mem_genEigenspace_nat] at hx
    simp only [zero_smul, sub_zero, LinearMap.mem_ker, sq, mul_apply_eq_comp] at hx
    have hφx_mem : φ x ∈ Module.End.eigenspace φ 0 := by
      rw [Module.End.mem_eigenspace_iff, zero_smul]
      exact hx
    obtain ⟨V_val, hV⟩ := (mem_eigenspace_noEclipseEndo_zero hn hτ hv).mp hφx_mem
    have hgrad := congrFun hV (noEclipseGradIdx n_I)
    rw [noEclipseEndo_apply_grad, zeroEigenvector_gradIdx] at hgrad
    have hfrac_ne : (β * T * p * τ_I - c) / (-v_a) ≠ 0 :=
      div_ne_zero (sub_ne_zero.mpr hc.symm) (neg_ne_zero.mpr hv)
    have hV0 : V_val = 0 := (mul_eq_zero.mp hgrad.symm).resolve_left hfrac_ne
    rw [hV0, zeroEigenvector_zero] at hV
    rw [Module.End.mem_eigenspace_iff, zero_smul]
    exact hV
  · intro x hx
    have hle : Module.End.genEigenspace φ 0 (1 : ℕ) ≤ Module.End.genEigenspace φ 0 (2 : ℕ) :=
      (Module.End.genEigenspace φ 0).monotone (by norm_num)
    apply hle
    rw [Nat.cast_one, Module.End.mem_genEigenspace_one]
    exact Module.End.mem_eigenspace_iff.mp hx

end Papers.arxiv_2110_02790
