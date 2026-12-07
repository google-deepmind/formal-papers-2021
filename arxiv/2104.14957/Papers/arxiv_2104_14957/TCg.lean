module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lena Sembach, Jan Pablo Burgard, Volker H.
   Schulz, "A Riemannian Newton Trust-Region Method for Fitting Gaussian Mixture Models",
   arXiv:2104.14957 (v2), https://arxiv.org/abs/2104.14957, DOI:
   https://doi.org/10.1007/s11222-021-10071-1. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2104_14957.Defs

/-!
# Truncated Conjugate Gradient Subproblem Solver (Algorithm 2)

This module formalizes the properties of the preconditioned truncated Conjugate Gradient (tCG)
method (`Algorithm 2`, `Chapters/Appendix/tCG.tex`) used to approximately solve the Riemannian
Newton trust-region subproblem in `Papers.arxiv_2104_14957`.

## Main Results

* `trBoundaryStep_nonneg` and `norm_add_trBoundaryStep_smul`: the trust-region boundary step
  $\tau^{\mathrm{tCG}} \ge 0$ places $s + \tau^{\mathrm{tCG}} p$ onto the sphere
  $\|s + \tau p\| = \Delta$.
* `tcgRun_norm_le`: every iterate produced by `tcgRun` satisfies $\|s_n\| \le \Delta$.
* `tcgRun_cauchy_decrease`: for any symmetric continuous linear Hessian operator $H$, `tcgRun`
  decreases the quadratic subproblem model monotonically and satisfies a Cauchy-type decrease bound
  after $n \ge 1$ steps.
* `tcgRun_residual_le_of_not_truncated`: whenever `tcgRun` halts without trust-region boundary or
  nonpositive-curvature truncation, the final Newton residual satisfies
  $\|g + H s_n\| \le \|g\| \min(\|g\|^{\delta_{\mathrm{tCG}}}, \kappa)$.
-/

@[expose] public section

namespace Papers.arxiv_2104_14957

/-! ### Trust-Region Boundary Step -/

section BoundaryStep

/-- The trust-region boundary step `trBoundaryStep s p delta` is nonnegative whenever `‖s‖ ≤ delta`,
`0 ≤ delta`, and `p ≠ 0`. -/
theorem trBoundaryStep_nonneg {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {s p : V} {delta : ℝ} (hs : ‖s‖ ≤ delta) (hdelta : 0 ≤ delta) (hp : p ≠ 0) :
    0 ≤ trBoundaryStep s p delta := by
  simp only [trBoundaryStep_def]
  set sp := @inner ℝ V _ s p
  set pp := @inner ℝ V _ p p
  set ss := @inner ℝ V _ s s
  have hpp : 0 < pp := real_inner_self_pos.mpr hp
  have hss : ss = ‖s‖ ^ 2 := real_inner_self_eq_norm_sq s
  have hdiff : 0 ≤ delta ^ 2 - ss := by
    rw [hss]
    nlinarith [norm_nonneg s]
  have hdisc : sp ^ 2 ≤ sp ^ 2 + pp * (delta ^ 2 - ss) :=
    le_add_of_nonneg_right (mul_nonneg hpp.le hdiff)
  have habs : sp ≤ Real.sqrt (sp ^ 2 + pp * (delta ^ 2 - ss)) := by
    have hsqrt : |sp| ≤ Real.sqrt (sp ^ 2 + pp * (delta ^ 2 - ss)) := by
      rw [← Real.sqrt_sq_eq_abs sp]
      exact Real.sqrt_le_sqrt hdisc
    exact le_trans (le_abs_self sp) hsqrt
  rw [neg_add_eq_sub]
  exact div_nonneg (sub_nonneg.mpr habs) hpp.le

/-- Adding `trBoundaryStep s p delta • p` to `s` lands on the trust-region sphere of radius
`delta` whenever `‖s‖ ≤ delta`, `0 ≤ delta`, and `p ≠ 0`. -/
theorem norm_add_trBoundaryStep_smul {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {s p : V} {delta : ℝ} (hs : ‖s‖ ≤ delta) (hdelta : 0 ≤ delta) (hp : p ≠ 0) :
    ‖s + trBoundaryStep s p delta • p‖ = delta := by
  simp only [trBoundaryStep_def]
  set sp := @inner ℝ V _ s p
  set pp := @inner ℝ V _ p p
  set ss := @inner ℝ V _ s s
  set disc := Real.sqrt (sp ^ 2 + pp * (delta ^ 2 - ss))
  set tau := (-sp + disc) / pp
  have hpp : 0 < pp := real_inner_self_pos.mpr hp
  have hss : ss = ‖s‖ ^ 2 := real_inner_self_eq_norm_sq s
  have hdiff : 0 ≤ delta ^ 2 - ss := by
    rw [hss]
    nlinarith [norm_nonneg s]
  have harg_nonneg : 0 ≤ sp ^ 2 + pp * (delta ^ 2 - ss) := by
    nlinarith [sq_nonneg sp]
  have hdisc_sq : disc ^ 2 = sp ^ 2 + pp * (delta ^ 2 - ss) := Real.sq_sqrt harg_nonneg
  have hnorm_sq : ‖s + tau • p‖ ^ 2 = delta ^ 2 := by
    simp only [← real_inner_self_eq_norm_sq, real_inner_add_add_self, inner_smul_left,
      inner_smul_right, RCLike.conj_to_real]
    change ss + 2 * (tau * sp) + tau * (tau * pp) = delta ^ 2
    have hpp_ne : pp ≠ 0 := hpp.ne'
    have htau_eq : pp * tau = -sp + disc := mul_div_cancel₀ _ hpp_ne
    calc ss + 2 * (tau * sp) + tau * (tau * pp)
        = ss + 2 * tau * sp + tau * (pp * tau) := by ring
      _ = ss + 2 * tau * sp + tau * (-sp + disc) := by rw [htau_eq]
      _ = ss + tau * (sp + disc) := by ring
      _ = ss + ((-sp + disc) / pp) * (sp + disc) := rfl
      _ = ss + (disc ^ 2 - sp ^ 2) / pp := by ring
      _ = ss + (pp * (delta ^ 2 - ss)) / pp := by rw [hdisc_sq]; ring
      _ = ss + (delta ^ 2 - ss) := by rw [mul_div_cancel_left₀ _ hpp_ne]
      _ = delta ^ 2 := by ring
  exact (sq_eq_sq₀ (norm_nonneg _) hdelta).mp hnorm_sq

end BoundaryStep

/-! ### Quadratic Model and Conjugate Gradient Invariants -/

section TCgAnalysis

/-- Abstract quadratic trust-region subproblem model
$m(s) = \langle g, s \rangle + \frac{1}{2} \langle s, H s \rangle$ in a real inner product
space `V`. -/
noncomputable def tcgQuadModel {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (g : V) (H : V →ₗ[ℝ] V) (s : V) : ℝ :=
  @inner ℝ V _ g s + (1 / 2 : ℝ) * @inner ℝ V _ s (H s)

/-- Unfolding lemma for `tcgQuadModel`. -/
theorem tcgQuadModel_def {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (g : V) (H : V →ₗ[ℝ] V) (s : V) :
    tcgQuadModel g H s = @inner ℝ V _ g s + (1 / 2 : ℝ) * @inner ℝ V _ s (H s) := rfl

/-- Line-search expansion of `tcgQuadModel` along `s + t • p` when `H` is symmetric. -/
theorem tcgQuadModel_add_smul {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (g : V) {H : V →ₗ[ℝ] V} (hH : ∀ u v : V, @inner ℝ V _ (H u) v = @inner ℝ V _ u (H v))
    (s p : V) (t : ℝ) :
    tcgQuadModel g H (s + t • p) =
      tcgQuadModel g H s + t * @inner ℝ V _ (g + H s) p +
        (1 / 2 : ℝ) * t ^ 2 * @inner ℝ V _ p (H p) := by
  simp only [tcgQuadModel, map_add, map_smul, inner_add_left, inner_add_right,
    inner_smul_left, inner_smul_right, RCLike.conj_to_real]
  rw [← hH s p, real_inner_comm (H s) p]
  ring

private structure TCgInv {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (prm : TCgParams) (H M : V →ₗ[ℝ] V) (g : V) (st : TCgState V) : Prop where
  norm_s_le : ‖st.s‖ ≤ prm.delta
  res_eq : st.halted = false → st.r = g + H st.s
  z_eq : st.z = M st.r
  inner_rp : @inner ℝ V _ st.r st.p = -@inner ℝ V _ st.r st.z
  r_ne_of_not_halted : st.halted = false → st.r ≠ 0
  res_le_of_stop : st.halted = true → st.truncated = false →
    ‖g + H st.s‖ ≤ ‖g‖ * min (‖g‖ ^ prm.exponent) prm.kappa

private lemma tcgInv_init {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (prm : TCgParams) (H M : V →ₗ[ℝ] V) (g : V) :
    TCgInv prm H M g
      { s := 0, r := g, z := M g, p := -(M g),
        halted := decide (‖g‖ = 0), truncated := false } where
  norm_s_le := by simp [prm.hdelta.le]
  res_eq _ := by simp
  z_eq := rfl
  inner_rp := by simp [inner_neg_right]
  r_ne_of_not_halted h := by
    simp only [decide_eq_false_iff_not, norm_eq_zero] at h
    exact h
  res_le_of_stop h _ := by
    simp only [decide_eq_true_eq, norm_eq_zero] at h
    simp [h]

private lemma tcgInv_step {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (prm : TCgParams) {H M : V →ₗ[ℝ] V}
    (hM_pos : ∀ u : V, u ≠ 0 → 0 < @inner ℝ V _ u (M u))
    (g : V) {st : TCgState V} (hinv : TCgInv prm H M g st) :
    TCgInv prm H M g (tcgStep prm H M ‖g‖ st) := by
  rw [tcgStep_def]
  by_cases hhalt : st.halted = true
  · simp only [hhalt, ↓reduceIte]; exact hinv
  · have hhalt_f : st.halted = false := Bool.eq_false_iff.mpr hhalt
    have hr_ne : st.r ≠ 0 := hinv.r_ne_of_not_halted hhalt_f
    have hrz_pos : 0 < @inner ℝ V _ st.r st.z := by
      rw [hinv.z_eq]; exact hM_pos st.r hr_ne
    have hp_ne : st.p ≠ 0 := by
      intro hp0
      have h0 : @inner ℝ V _ st.r st.p = 0 := by rw [hp0, inner_zero_right]
      linarith [hinv.inner_rp]
    simp only [hhalt_f, Bool.false_eq_true, ↓reduceIte]
    set curv := @inner ℝ V _ st.p (H st.p)
    by_cases hcurv : curv ≤ 0
    · simp only [hcurv, ↓reduceIte]
      refine
        { norm_s_le := le_of_eq (norm_add_trBoundaryStep_smul hinv.norm_s_le prm.hdelta.le hp_ne)
          res_eq := by simp
          z_eq := by dsimp only; exact hinv.z_eq
          inner_rp := by dsimp only; exact hinv.inner_rp
          r_ne_of_not_halted := by simp
          res_le_of_stop := by simp }
    · simp only [hcurv, ↓reduceIte]
      set rz := @inner ℝ V _ st.r st.z
      set alpha := rz / curv
      set sNext := st.s + alpha • st.p
      by_cases hbound : prm.delta < ‖sNext‖
      · simp only [hbound, ↓reduceIte]
        refine
          { norm_s_le := le_of_eq (norm_add_trBoundaryStep_smul hinv.norm_s_le prm.hdelta.le hp_ne)
            res_eq := by simp
            z_eq := by dsimp only; exact hinv.z_eq
            inner_rp := by dsimp only; exact hinv.inner_rp
            r_ne_of_not_halted := by simp
            res_le_of_stop := by simp }
      · simp only [hbound, ↓reduceIte]
        set rNext := st.r + alpha • H st.p
        set zNext := M rNext
        set rzNext := @inner ℝ V _ rNext zNext
        set beta := rzNext / rz
        set pNext := -zNext + beta • st.p
        have hcurv_ne : curv ≠ 0 := ne_of_gt (not_le.mp hcurv)
        have horth : @inner ℝ V _ rNext st.p = 0 := by
          simp only [rNext, inner_add_left, inner_smul_left, RCLike.conj_to_real]
          rw [hinv.inner_rp, real_inner_comm st.p (H st.p)]
          change -rz + alpha * curv = 0
          simp only [alpha, div_mul_cancel₀ _ hcurv_ne]
          ring
        have hrNext_eq : rNext = g + H sNext := by
          simp only [rNext, sNext, map_add, map_smul, hinv.res_eq hhalt_f]
          abel
        refine
          { norm_s_le := not_lt.mp hbound
            res_eq := fun _ ↦ hrNext_eq
            z_eq := rfl
            inner_rp := by
              dsimp only
              simp only [pNext, inner_add_right, inner_neg_right, inner_smul_right,
                horth, mul_zero, add_zero]
            r_ne_of_not_halted := fun hstop ↦ by
              dsimp only at hstop ⊢
              simp only [decide_eq_false_iff_not] at hstop
              intro hr0
              apply hstop
              rw [hr0, norm_zero]
              exact mul_nonneg (norm_nonneg g) (le_min (Real.rpow_nonneg (norm_nonneg g) _)
                prm.hkappa.le)
            res_le_of_stop := fun hstop _ ↦ by
              dsimp only at hstop ⊢
              simp only [decide_eq_true_eq] at hstop
              rwa [← hrNext_eq] }

private lemma tcgInv_run {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (prm : TCgParams) {H M : V →ₗ[ℝ] V}
    (hM_pos : ∀ u : V, u ≠ 0 → 0 < @inner ℝ V _ u (M u))
    (g : V) (n : ℕ) :
    TCgInv prm H M g (tcgRun prm H M g n) := by
  rw [tcgRun_def]
  induction n with
  | zero => exact tcgInv_init prm H M g
  | succ k ih => exact tcgInv_step prm hM_pos g ih

/-- Every iterate generated by `tcgRun` lies inside the trust-region ball `‖s‖ ≤ prm.delta`. -/
theorem tcgRun_norm_le {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (prm : TCgParams) {H M : V →ₗ[ℝ] V}
    (hM_pos : ∀ u : V, u ≠ 0 → 0 < @inner ℝ V _ u (M u))
    (g : V) (n : ℕ) :
    ‖(tcgRun prm H M g n).s‖ ≤ prm.delta :=
  (tcgInv_run prm (H := H) hM_pos g n).norm_s_le

/-- Whenever `tcgRun` halts without trust-region boundary or nonpositive-curvature truncation,
the final Newton residual satisfies `‖g + H s_n‖ ≤ ‖g‖ * min (‖g‖ ^ prm.exponent) prm.kappa`. -/
theorem tcgRun_residual_le_of_not_truncated {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (prm : TCgParams) {H M : V →ₗ[ℝ] V}
    (hM_pos : ∀ u : V, u ≠ 0 → 0 < @inner ℝ V _ u (M u))
    (g : V) (n : ℕ)
    (hhalted : (tcgRun prm H M g n).halted = true)
    (htrunc : (tcgRun prm H M g n).truncated = false) :
    ‖g + H (tcgRun prm H M g n).s‖ ≤ ‖g‖ * min (‖g‖ ^ prm.exponent) prm.kappa :=
  (tcgInv_run prm (H := H) hM_pos g n).res_le_of_stop hhalted htrunc

private lemma tcgStep_quadModel_le {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (prm : TCgParams) {H M : V →ₗ[ℝ] V}
    (hH_symm : ∀ u v : V, @inner ℝ V _ (H u) v = @inner ℝ V _ u (H v))
    (hM_pos : ∀ u : V, u ≠ 0 → 0 < @inner ℝ V _ u (M u))
    (g : V) {st : TCgState V} (hinv : TCgInv prm H M g st) :
    tcgQuadModel g H (tcgStep prm H M ‖g‖ st).s ≤ tcgQuadModel g H st.s := by
  rw [tcgStep_def]
  by_cases hhalt : st.halted = true
  · simp only [hhalt, ↓reduceIte]; exact le_rfl
  · have hhalt_f : st.halted = false := Bool.eq_false_iff.mpr hhalt
    have hr_ne : st.r ≠ 0 := hinv.r_ne_of_not_halted hhalt_f
    have hrz_pos : 0 < @inner ℝ V _ st.r st.z := by
      rw [hinv.z_eq]; exact hM_pos st.r hr_ne
    have hp_ne : st.p ≠ 0 := by
      intro hp0
      have h0 : @inner ℝ V _ st.r st.p = 0 := by rw [hp0, inner_zero_right]
      linarith [hinv.inner_rp]
    simp only [hhalt_f, Bool.false_eq_true, ↓reduceIte]
    set curv := @inner ℝ V _ st.p (H st.p)
    by_cases hcurv : curv ≤ 0
    · simp only [hcurv, ↓reduceIte]
      set tau := trBoundaryStep st.s st.p prm.delta
      have htau : 0 ≤ tau := trBoundaryStep_nonneg hinv.norm_s_le prm.hdelta.le hp_ne
      rw [tcgQuadModel_add_smul g hH_symm, ← hinv.res_eq hhalt_f, hinv.inner_rp]
      have h1 : tau * -@inner ℝ V _ st.r st.z ≤ 0 := by nlinarith
      have h2 : (1 / 2 : ℝ) * tau ^ 2 * curv ≤ 0 := by nlinarith [sq_nonneg tau]
      linarith
    · simp only [hcurv, ↓reduceIte]
      have hcurv_pos : 0 < curv := not_le.mp hcurv
      set rz := @inner ℝ V _ st.r st.z
      set alpha := rz / curv
      set sNext := st.s + alpha • st.p
      have halpha_pos : 0 < alpha := div_pos hrz_pos hcurv_pos
      by_cases hbound : prm.delta < ‖sNext‖
      · simp only [hbound, ↓reduceIte]
        set tau := trBoundaryStep st.s st.p prm.delta
        have htau_nonneg : 0 ≤ tau := trBoundaryStep_nonneg hinv.norm_s_le prm.hdelta.le hp_ne
        have htau_le_alpha : tau ≤ alpha := by
          by_contra hlt
          have hlt' : alpha < tau := not_le.mp hlt
          have hnorm_tau : ‖st.s + tau • st.p‖ = prm.delta :=
            norm_add_trBoundaryStep_smul hinv.norm_s_le prm.hdelta.le hp_ne
          have hsq_lt : ‖st.s + tau • st.p‖ ^ 2 < ‖sNext‖ ^ 2 := by
            rw [hnorm_tau]
            nlinarith [prm.hdelta]
          have hq : ∀ t : ℝ, ‖st.s + t • st.p‖ ^ 2 =
              @inner ℝ V _ st.s st.s +
                t * (2 * @inner ℝ V _ st.s st.p + t * @inner ℝ V _ st.p st.p) := by
            intro t
            simp only [← real_inner_self_eq_norm_sq, real_inner_add_add_self, inner_smul_left,
              inner_smul_right, RCLike.conj_to_real]
            ring
          have hpp : 0 < @inner ℝ V _ st.p st.p := real_inner_self_pos.mpr hp_ne
          have hq_alpha : prm.delta ^ 2 < ‖sNext‖ ^ 2 := by nlinarith [prm.hdelta]
          have hq_s0 := hq 0
          rw [zero_smul, add_zero, zero_mul, add_zero] at hq_s0
          have hq0 : @inner ℝ V _ st.s st.s ≤ prm.delta ^ 2 := by
            rw [← hq_s0]; nlinarith [norm_nonneg st.s, hinv.norm_s_le]
          have hlin_pos :
              0 < 2 * @inner ℝ V _ st.s st.p + alpha * @inner ℝ V _ st.p st.p := by
            have hqa := hq alpha
            change ‖sNext‖ ^ 2 = _ at hqa
            have h1 :
                0 < alpha * (2 * @inner ℝ V _ st.s st.p + alpha * @inner ℝ V _ st.p st.p) := by
              linarith
            nlinarith
          have hq_tau := hq tau
          have hq_a := hq alpha
          change ‖sNext‖ ^ 2 = _ at hq_a
          have hpos_prod :
              0 < (tau - alpha) *
                (2 * @inner ℝ V _ st.s st.p + alpha * @inner ℝ V _ st.p st.p +
                  tau * @inner ℝ V _ st.p st.p) := by
            have hsum_pos :
                0 < 2 * @inner ℝ V _ st.s st.p + alpha * @inner ℝ V _ st.p st.p +
                  tau * @inner ℝ V _ st.p st.p := by nlinarith
            exact mul_pos (sub_pos.mpr hlt') hsum_pos
          linarith
        rw [tcgQuadModel_add_smul g hH_symm, ← hinv.res_eq hhalt_f, hinv.inner_rp]
        have hrz_eq : rz = alpha * curv := (div_mul_cancel₀ _ hcurv_pos.ne').symm
        change tcgQuadModel g H st.s + tau * -rz + (1 / 2 : ℝ) * tau ^ 2 * curv ≤
          tcgQuadModel g H st.s
        rw [hrz_eq]
        have hquad_nonneg : 0 ≤ (1 / 2 : ℝ) * tau * curv * (2 * alpha - tau) := by
          have h2a : 0 ≤ 2 * alpha - tau := by linarith
          positivity
        have hquad_id : tau * -(alpha * curv) + (1 / 2 : ℝ) * tau ^ 2 * curv =
            -((1 / 2 : ℝ) * tau * curv * (2 * alpha - tau)) := by ring
        linarith
      · simp only [hbound, ↓reduceIte]
        rw [tcgQuadModel_add_smul g hH_symm, ← hinv.res_eq hhalt_f, hinv.inner_rp]
        have hrz_eq : rz = alpha * curv := (div_mul_cancel₀ _ hcurv_pos.ne').symm
        change tcgQuadModel g H st.s + alpha * -rz + (1 / 2 : ℝ) * alpha ^ 2 * curv ≤
          tcgQuadModel g H st.s
        rw [hrz_eq]
        have hstep_quad : alpha * -(alpha * curv) + (1 / 2 : ℝ) * alpha ^ 2 * curv ≤ 0 := by
          nlinarith
        linarith

/-- Monotone decrease of `tcgQuadModel` across `n` steps of `tcgRun`. -/
theorem tcgRun_quadModel_antitone {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (prm : TCgParams) {H M : V →ₗ[ℝ] V}
    (hH_symm : ∀ u v : V, @inner ℝ V _ (H u) v = @inner ℝ V _ u (H v))
    (hM_pos : ∀ u : V, u ≠ 0 → 0 < @inner ℝ V _ u (M u))
    (g : V) {m n : ℕ} (hmn : m ≤ n) :
    tcgQuadModel g H (tcgRun prm H M g n).s ≤ tcgQuadModel g H (tcgRun prm H M g m).s := by
  induction hmn with
  | refl => exact le_rfl
  | step _ ih =>
    rename_i k _
    have hstep := tcgStep_quadModel_le prm hH_symm hM_pos g
      (tcgInv_run prm (H := H) hM_pos g k)
    exact le_trans hstep ih

/-- Cauchy-type decrease of `tcgRun` for any `n ≥ 1` when `M = LinearMap.id`:
$$m(0) - m(s_n) \ge \frac{1}{2} \|g\| \min\!\left(\Delta, \frac{\|g\|}{\|H\| + 1}\right).$$ -/
theorem tcgRun_cauchy_decrease {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (prm : TCgParams) (H : V →L[ℝ] V)
    (hH_symm : ∀ u v : V, @inner ℝ V _ (H u) v = @inner ℝ V _ u (H v))
    (g : V) {n : ℕ} (hn : 1 ≤ n) :
    (1 / 2 : ℝ) * ‖g‖ * min prm.delta (‖g‖ / (‖H‖ + 1)) ≤
      tcgQuadModel g H.toLinearMap 0 -
        tcgQuadModel g H.toLinearMap (tcgRun prm H.toLinearMap LinearMap.id g n).s := by
  have hM_pos : ∀ u : V, u ≠ 0 → 0 < @inner ℝ V _ u ((LinearMap.id (R := ℝ) (M := V)) u) :=
    fun u hu ↦ real_inner_self_pos.mpr hu
  have hanti := tcgRun_quadModel_antitone prm hH_symm hM_pos g hn
  have hm0 : tcgQuadModel g H.toLinearMap 0 = 0 := by simp [tcgQuadModel]
  rw [hm0, zero_sub]
  suffices h1 : tcgQuadModel g H.toLinearMap (tcgRun prm H.toLinearMap LinearMap.id g 1).s ≤
      -((1 / 2 : ℝ) * ‖g‖ * min prm.delta (‖g‖ / (‖H‖ + 1))) by linarith
  by_cases hg : g = 0
  · subst hg
    simp [tcgRun_def, Nat.repeat, tcgStep_def, tcgQuadModel]
  · have hg_pos : 0 < ‖g‖ := norm_pos_iff.mpr hg
    have hH_nonneg : 0 ≤ ‖H‖ := norm_nonneg H
    have hH1_pos : 0 < ‖H‖ + 1 := by linarith
    have hdec : decide (‖g‖ = 0) = false := decide_eq_false hg_pos.ne'
    simp only [tcgRun_def, Nat.repeat, tcgStep_def, hdec, Bool.false_eq_true,
      ↓reduceIte, LinearMap.id_coe, id_eq, ContinuousLinearMap.coe_coe]
    set p0 := -g
    have hp0_norm : ‖p0‖ = ‖g‖ := norm_neg g
    have hgg : @inner ℝ V _ g g = ‖g‖ ^ 2 := real_inner_self_eq_norm_sq g
    have hgp0 : @inner ℝ V _ g p0 = -‖g‖ ^ 2 := by
      simp only [p0, inner_neg_right, hgg]
    set curv := @inner ℝ V _ p0 (H p0)
    change tcgQuadModel g H.toLinearMap (TCgState.s (if curv ≤ 0 then _ else _)) ≤ _
    by_cases hcurv : curv ≤ 0
    · simp only [hcurv, ↓reduceIte]
      set tau := trBoundaryStep 0 p0 prm.delta
      have htau_eq : tau = prm.delta / ‖g‖ := by
        simp only [tau, trBoundaryStep_def, inner_zero_left, neg_zero, zero_add,
          zero_pow two_ne_zero, sub_zero, real_inner_self_eq_norm_sq, hp0_norm]
        have hsqrt : Real.sqrt (‖g‖ ^ 2 * prm.delta ^ 2) = ‖g‖ * prm.delta := by
          rw [← mul_pow, Real.sqrt_sq (mul_nonneg hg_pos.le prm.hdelta.le)]
        rw [hsqrt]
        field_simp [hg_pos.ne']
      rw [zero_add, tcgQuadModel, inner_smul_right, inner_smul_left, map_smul, inner_smul_right,
        RCLike.conj_to_real, hgp0, htau_eq]
      dsimp only [ContinuousLinearMap.coe_coe]
      have hmin_le : min prm.delta (‖g‖ / (‖H‖ + 1)) ≤ prm.delta := min_le_left _ _
      have hprod : (prm.delta / ‖g‖) * -‖g‖ ^ 2 = -(prm.delta * ‖g‖) := by
        field_simp [hg_pos.ne']
      have hcurv_term :
          (1 / 2 : ℝ) * ((prm.delta / ‖g‖) * ((prm.delta / ‖g‖) * inner ℝ p0 (H p0))) ≤ 0 := by
        change (1 / 2 : ℝ) * ((prm.delta / ‖g‖) * ((prm.delta / ‖g‖) * curv)) ≤ 0
        have hq_nonneg : 0 ≤ (prm.delta / ‖g‖) * (prm.delta / ‖g‖) :=
          mul_self_nonneg (prm.delta / ‖g‖)
        nlinarith
      have hhalf :
          (1 / 2 : ℝ) * ‖g‖ * min prm.delta (‖g‖ / (‖H‖ + 1)) ≤ prm.delta * ‖g‖ := by
        nlinarith [prm.hdelta]
      linarith
    · simp only [hcurv, ↓reduceIte]
      have hcurv_pos : 0 < curv := not_le.mp hcurv
      have hcurv_le : curv ≤ (‖H‖ + 1) * ‖g‖ ^ 2 := by
        have hb1 : @inner ℝ V _ p0 (H p0) ≤ ‖p0‖ * ‖H p0‖ := real_inner_le_norm p0 (H p0)
        have hb2 : ‖H p0‖ ≤ ‖H‖ * ‖p0‖ := H.le_opNorm p0
        rw [hp0_norm] at hb1 hb2
        nlinarith [norm_nonneg (H p0), sq_nonneg ‖g‖]
      set alpha := @inner ℝ V _ g g / curv
      have halpha_pos : 0 < alpha := by
        dsimp only [alpha]; rw [hgg]; exact div_pos (sq_pos_of_pos hg_pos) hcurv_pos
      have halpha_ge : 1 / (‖H‖ + 1) ≤ alpha := by
        dsimp only [alpha]; rw [hgg, div_le_div_iff₀ hH1_pos hcurv_pos]
        linarith
      change tcgQuadModel g H.toLinearMap
        (TCgState.s (if prm.delta < ‖(0 : V) + alpha • p0‖ then _ else _)) ≤ _
      by_cases hbound : prm.delta < ‖(0 : V) + alpha • p0‖
      · simp only [hbound, ↓reduceIte]
        set tau := trBoundaryStep 0 p0 prm.delta
        have htau_eq : tau = prm.delta / ‖g‖ := by
          simp only [tau, trBoundaryStep_def, inner_zero_left, neg_zero, zero_add,
            zero_pow two_ne_zero, sub_zero, real_inner_self_eq_norm_sq, hp0_norm]
          have hsqrt : Real.sqrt (‖g‖ ^ 2 * prm.delta ^ 2) = ‖g‖ * prm.delta := by
            rw [← mul_pow, Real.sqrt_sq (mul_nonneg hg_pos.le prm.hdelta.le)]
          rw [hsqrt]
          field_simp [hg_pos.ne']
        have htau_lt_alpha : tau < alpha := by
          rw [zero_add, norm_smul, Real.norm_of_nonneg halpha_pos.le, hp0_norm] at hbound
          rw [htau_eq, div_lt_iff₀ hg_pos]
          linarith
        rw [zero_add, tcgQuadModel, inner_smul_right, inner_smul_left, map_smul, inner_smul_right,
          RCLike.conj_to_real, hgp0]
        dsimp only [ContinuousLinearMap.coe_coe]
        have hgg_eq : ‖g‖ ^ 2 = alpha * curv := by
          dsimp only [alpha] at *; rw [← hgg]; exact (div_mul_cancel₀ _ hcurv_pos.ne').symm
        have hmin_le : min prm.delta (‖g‖ / (‖H‖ + 1)) ≤ prm.delta := min_le_left _ _
        have htau_nonneg : 0 ≤ tau := by
          rw [htau_eq]; exact div_nonneg prm.hdelta.le hg_pos.le
        have htau_prod : tau * ‖g‖ ^ 2 = prm.delta * ‖g‖ := by
          rw [htau_eq]; field_simp [hg_pos.ne']
        have hrem_nonneg : 0 ≤ (1 / 2 : ℝ) * tau * curv * (alpha - tau) := by
          have hat : 0 ≤ alpha - tau := by linarith
          positivity
        have hquad_id :
            tau * -‖g‖ ^ 2 + (1 / 2 : ℝ) * (tau * (tau * inner ℝ p0 (H p0))) =
              -((1 / 2 : ℝ) * (tau * ‖g‖ ^ 2)) - (1 / 2 : ℝ) * tau * curv * (alpha - tau) := by
          change tau * -‖g‖ ^ 2 + (1 / 2 : ℝ) * (tau * (tau * curv)) = _
          rw [hgg_eq]
          ring
        have hhalf_le :
            -((1 / 2 : ℝ) * (tau * ‖g‖ ^ 2)) ≤
              -((1 / 2 : ℝ) * ‖g‖ * min prm.delta (‖g‖ / (‖H‖ + 1))) := by
          rw [htau_prod]
          nlinarith
        linarith
      · simp only [hbound, ↓reduceIte]
        rw [zero_add, tcgQuadModel, inner_smul_right, inner_smul_left, map_smul, inner_smul_right,
          RCLike.conj_to_real, hgp0]
        dsimp only [ContinuousLinearMap.coe_coe]
        have hgg_eq : ‖g‖ ^ 2 = alpha * curv := by
          dsimp only [alpha] at *; rw [← hgg]; exact (div_mul_cancel₀ _ hcurv_pos.ne').symm
        have hmin_le : min prm.delta (‖g‖ / (‖H‖ + 1)) ≤ ‖g‖ / (‖H‖ + 1) := min_le_right _ _
        have hprod : (‖g‖ / (‖H‖ + 1)) * ‖g‖ = (1 / (‖H‖ + 1)) * ‖g‖ ^ 2 := by ring
        have hquad_eq :
            alpha * -‖g‖ ^ 2 + (1 / 2 : ℝ) * (alpha * (alpha * inner ℝ p0 (H p0))) =
              -((1 / 2 : ℝ) * (alpha * ‖g‖ ^ 2)) := by
          change alpha * -‖g‖ ^ 2 + (1 / 2 : ℝ) * (alpha * (alpha * curv)) = _
          rw [hgg_eq]
          ring
        have hhalf_le :
            -((1 / 2 : ℝ) * (alpha * ‖g‖ ^ 2)) ≤
              -((1 / 2 : ℝ) * ‖g‖ * min prm.delta (‖g‖ / (‖H‖ + 1))) := by
          have h1 : (1 / (‖H‖ + 1)) * ‖g‖ ^ 2 ≤ alpha * ‖g‖ ^ 2 :=
            mul_le_mul_of_nonneg_right halpha_ge (sq_nonneg ‖g‖)
          have h2 : (1 / 2 : ℝ) * ‖g‖ * min prm.delta (‖g‖ / (‖H‖ + 1)) ≤
              (1 / 2 : ℝ) * ((‖g‖ / (‖H‖ + 1)) * ‖g‖) := by
            nlinarith
          linarith
        linarith

end TCgAnalysis

end Papers.arxiv_2104_14957
