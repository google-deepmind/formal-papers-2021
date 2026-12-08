module

public import Mathlib.Topology.MetricSpace.Contracting
public import Papers.arxiv_2112_12806.MeanFieldChar

import TauCeti.Analysis.ODE.Gronwall

/-!
# Global Well-Posedness of the Mean-Field System

Grönwall stability of the characteristic pushforward $Z[\rho]\#\mu_0$ with respect to the law
$\rho$, local contraction on the initial-datum fiber `ICFiber`, and global-in-time existence and
uniqueness of measure solutions $\rho = Z[\rho]\#\rho^0$ in `WT s T d`.

## Main declarations

* `zGronwallBarRate`, `zGronwallRate`: explicit continuous rate functions $\bar{r}(t)$ and
  $r(T) = (1 + T) T \bar{r}(T)$ with positivity, nonnegativity, monotonicity, and $r(T) \to 0$ as
  $T \to 0$.
* `dist_charPush_left_le_integral`, `dist_charPush_left_le`,
  `dist_charPush_left_le_of_restrPush_eq`: 1-Wasserstein Grönwall estimates for
  `charPush hψ hsc hT · μ₀`, including the anchored estimate when two
  laws coincide on $(-\infty, t_0]$.
* `exists_local_contraction_time`, `charPush_mapsTo_icFiber`,
  `contractingWith_charPush_on_icFiber`: short-time contraction of `charPush` on `ICFiber`.
* `IsMeanFieldSol`, `isMeanFieldSol_restrPush`, `existsUnique_meanFieldSol`, `meanFieldSol`,
  `restrPush_meanFieldSol`: global existence and uniqueness of measure solutions by inductive
  extension along contraction steps of length $\delta > 0$.

## Source correspondence (`arXiv:2112.12806`, compiled `main.tex`)

* Section 2.3: `\label{thm:MF}` (`existsUnique_meanFieldSol`).
* Section 5.1: `\label{lem:Zgronwall}` (`zGronwallBarRate`, `zGronwallRate`,
  `dist_charPush_left_le_integral`, `dist_charPush_left_le`).
* Section 5.2: `exists_local_contraction_time`,
  `contractingWith_charPush_on_icFiber`, `IsMeanFieldSol`, `existsUnique_meanFieldSol`.

## Source note

* `\label{barr}` (`main.tex` L1759): the displayed formula omits the outer factor $t$ inside the
  exponential of $\bar{r}(t)$; `zGronwallBarRate` uses the sound Grönwall exponent
  $(2\mathfrak{s}(\mathfrak{c}-\mathfrak{s})^{-1}(\mathfrak{c}L_\psi + 1) t + 1) t$ obtained from
  integrating the constant-in-time rate over $[0, t]$.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2112_12806

section RateFunctions

/-- Exponential velocity-stability factor `\bar{r}(t)`. -/
noncomputable def zGronwallBarRate (c s Lψ t : ℝ) : ℝ :=
  max 1 (2 * s / (c - s) * (c * Lψ + 1)) *
    Real.exp ((2 * s / (c - s) * (c * Lψ + 1) * t + 1) * t)

/-- Definitional unfolding of `zGronwallBarRate`. -/
lemma zGronwallBarRate_def (c s Lψ t : ℝ) :
    zGronwallBarRate c s Lψ t = max 1 (2 * s / (c - s) * (c * Lψ + 1)) *
      Real.exp ((2 * s / (c - s) * (c * Lψ + 1) * t + 1) * t) := by rfl

/-- Contraction rate function `r(T) = (1 + T) T \bar{r}(T)` for `charPush · μ₀`. -/
noncomputable def zGronwallRate (c s Lψ T : ℝ) : ℝ :=
  (1 + T) * T * zGronwallBarRate c s Lψ T

/-- Definitional unfolding of `zGronwallRate`. -/
lemma zGronwallRate_def (c s Lψ T : ℝ) :
    zGronwallRate c s Lψ T = (1 + T) * T * zGronwallBarRate c s Lψ T := by rfl

/-- Strict positivity of `zGronwallBarRate`. -/
lemma zGronwallBarRate_pos (c s Lψ t : ℝ) : 0 < zGronwallBarRate c s Lψ t := by
  rw [zGronwallBarRate_def]
  exact mul_pos (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) (Real.exp_pos _)

/-- Value of `zGronwallRate` at `T = 0`. -/
@[simp]
lemma zGronwallRate_zero (c s Lψ : ℝ) : zGronwallRate c s Lψ 0 = 0 := by
  rw [zGronwallRate_def]; simp

/-- Nonnegativity of `zGronwallRate` for `0 ≤ T`. -/
lemma zGronwallRate_nonneg {c s Lψ T : ℝ} (hT : 0 ≤ T) : 0 ≤ zGronwallRate c s Lψ T := by
  rw [zGronwallRate_def]
  exact mul_nonneg (mul_nonneg (by linarith) hT) (zGronwallBarRate_pos c s Lψ T).le

/-- Strict positivity of `zGronwallRate` for `0 < T`. -/
lemma zGronwallRate_pos {c s Lψ T : ℝ} (hT : 0 < T) : 0 < zGronwallRate c s Lψ T := by
  rw [zGronwallRate_def]
  exact mul_pos (mul_pos (by linarith) hT) (zGronwallBarRate_pos c s Lψ T)

/-- Continuity of `t ↦ zGronwallBarRate c s Lψ t`. -/
lemma continuous_zGronwallBarRate (c s Lψ : ℝ) : Continuous (zGronwallBarRate c s Lψ) := by
  have hfun : zGronwallBarRate c s Lψ = fun t ↦ max 1 (2 * s / (c - s) * (c * Lψ + 1)) *
      Real.exp ((2 * s / (c - s) * (c * Lψ + 1) * t + 1) * t) :=
    funext (zGronwallBarRate_def c s Lψ)
  rw [hfun]; fun_prop

/-- Continuity of `T ↦ zGronwallRate c s Lψ T`. -/
lemma continuous_zGronwallRate (c s Lψ : ℝ) : Continuous (zGronwallRate c s Lψ) := by
  have hfun : zGronwallRate c s Lψ = fun T ↦ (1 + T) * T * zGronwallBarRate c s Lψ T :=
    funext (zGronwallRate_def c s Lψ)
  rw [hfun]
  exact ((continuous_const.add continuous_id).mul continuous_id).mul
    (continuous_zGronwallBarRate c s Lψ)

/-- Vanishing limit `zGronwallRate c s Lψ T → 0` as `T → 0`. -/
lemma tendsto_zGronwallRate_zero (c s Lψ : ℝ) : Tendsto (zGronwallRate c s Lψ) (𝓝 0) (𝓝 0) := by
  simpa only [zGronwallRate_zero] using (continuous_zGronwallRate c s Lψ).tendsto 0

/-- Monotonicity of `zGronwallBarRate c s Lψ` on `[0, ∞)` when `0 ≤ s < c` and `0 ≤ Lψ`. -/
lemma zGronwallBarRate_mono {c s Lψ t₁ t₂ : ℝ} (hs : 0 ≤ s) (hsc : s < c) (hL : 0 ≤ Lψ)
    (ht₁ : 0 ≤ t₁) (ht : t₁ ≤ t₂) :
    zGronwallBarRate c s Lψ t₁ ≤ zGronwallBarRate c s Lψ t₂ := by
  have hc : 0 < c := hs.trans_lt hsc
  have hcs : 0 < c - s := sub_pos.mpr hsc
  have hA : 0 ≤ 2 * s / (c - s) * (c * Lψ + 1) := by positivity
  rw [zGronwallBarRate_def, zGronwallBarRate_def]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (zero_le_one.trans (le_max_left _ _))
  exact mul_le_mul (by nlinarith) ht ht₁ (by nlinarith)

/-- Monotonicity of `zGronwallRate c s Lψ` on `[0, ∞)` when `0 ≤ s < c` and `0 ≤ Lψ`. -/
lemma zGronwallRate_mono {c s Lψ T₁ T₂ : ℝ} (hs : 0 ≤ s) (hsc : s < c) (hL : 0 ≤ Lψ)
    (hT₁ : 0 ≤ T₁) (hT : T₁ ≤ T₂) :
    zGronwallRate c s Lψ T₁ ≤ zGronwallRate c s Lψ T₂ := by
  rw [zGronwallRate_def, zGronwallRate_def]
  exact mul_le_mul (mul_le_mul (by linarith) hT hT₁ (by linarith))
    (zGronwallBarRate_mono hs hsc hL hT₁ hT) (zGronwallBarRate_pos c s Lψ T₁).le
    (mul_nonneg (by linarith) (hT₁.trans hT))

end RateFunctions

section GronwallEstimates

private lemma continuousOn_mfForce_along {ψ : ℝ → ℝ} {Lψ s T c : ℝ} {d : ℕ}
    (hψ : IsInfluenceFn ψ Lψ) (hsc : s < c) (ρ : WT s T d) (γ : RepPathSpace s T d) :
    ContinuousOn (fun t ↦ mfForce ψ c t ρ (γ.pos t) (γ.vel t)) (Icc 0 T) := by
  let F : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin d) := fun p ↦ mfForce ψ c p.1 ρ p.2.1 p.2.2
  let g : ℝ → ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
    fun t ↦ (t, (γ.pos t, γ.vel t))
  have hg : Continuous g := continuous_id.prodMk (γ.continuous_pos.prodMk γ.continuous_vel)
  exact (continuousOn_mfForce hψ hsc ρ).comp (g := F) (f := g) hg.continuousOn
    fun _ ht ↦ ⟨ht.2, mem_univ _⟩

private lemma intervalIntegrable_mfForce_along {ψ : ℝ → ℝ} {Lψ s T c a b : ℝ} {d : ℕ}
    (hψ : IsInfluenceFn ψ Lψ) (hsc : s < c) (ρ : WT s T d) (γ : RepPathSpace s T d)
    (ha : a ∈ Icc 0 T) (hb : b ∈ Icc 0 T) (hab : a ≤ b) :
    IntervalIntegrable (fun t ↦ mfForce ψ c t ρ (γ.pos t) (γ.vel t)) volume a b :=
  ((continuousOn_mfForce_along hψ hsc ρ γ).mono
    (by rw [uIcc_of_le hab]; exact Icc_subset_Icc ha.1 hb.2)).intervalIntegrable

private lemma dist_restrPush_le_min {s u T : ℝ} {d : ℕ} (huT : u ≤ T) (ρ ν : WT s T d) :
    dist (WT.restrPush huT ρ) (WT.restrPush huT ν) ≤
      dist (WT.restrPush (min_le_right u T) ρ) (WT.restrPush (min_le_right u T) ν) := by
  have hle : u ≤ min u T := le_min le_rfl huT
  rw [← WT.restrPush_comp hle (min_le_right u T) ρ,
    ← WT.restrPush_comp hle (min_le_right u T) ν]
  exact WT.dist_restrPush_le hle _ _

private lemma dist_restrPush_min_mono {s T : ℝ} {d : ℕ} (ρ ν : WT s T d) :
    Monotone (fun u ↦
      dist (WT.restrPush (min_le_right u T) ρ) (WT.restrPush (min_le_right u T) ν)) := by
  intro u₁ u₂ hu
  have h₁₂ : min u₁ T ≤ min u₂ T := min_le_min_right T hu
  dsimp only
  rw [← WT.restrPush_comp h₁₂ (min_le_right u₂ T) ρ,
    ← WT.restrPush_comp h₁₂ (min_le_right u₂ T) ν]
  exact WT.dist_restrPush_le h₁₂ _ _

private lemma vel_sub_norm_le_on_Icc {ψ : ℝ → ℝ} {Lψ s T c a b : ℝ} {d : ℕ}
    (hψ : IsInfluenceFn ψ Lψ) (hsc : s < c) (hT : 0 ≤ T)
    (ha0 : 0 ≤ a) (hab : a ≤ b) (hbT : b ≤ T)
    (ρ ν : WT s T d) (γ₀ : RepPathSpace s 0 d)
    (hagree : ∀ u ≤ a,
      (charMap hψ hsc hT ρ γ₀).pos u = (charMap hψ hsc hT ν γ₀).pos u ∧
        (charMap hψ hsc hT ρ γ₀).vel u = (charMap hψ hsc hT ν γ₀).vel u)
    {w : ℝ → ℝ} (hw_mono : MonotoneOn w (Icc a b)) (hw_nn : ∀ u, 0 ≤ w u)
    (hw_bd : ∀ u, ∀ huT : u ≤ T, u ∈ Icc a b →
      dist (WT.restrPush huT ρ) (WT.restrPush huT ν) ≤ w u) :
    ∀ t ∈ Icc a b,
      ‖(charMap hψ hsc hT ρ γ₀).vel t - (charMap hψ hsc hT ν γ₀).vel t‖ ≤
        zGronwallBarRate c s Lψ (b - a) * ∫ u in a..b, w u := by
  let γ := charMap hψ hsc hT ρ γ₀
  let ξ := charMap hψ hsc hT ν γ₀
  have hγ := isMeanFieldChar_charMap hψ hsc hT ρ γ₀
  have hξ := isMeanFieldChar_charMap hψ hsc hT ν γ₀
  have hs0 : 0 ≤ s := γ₀.nonneg_speed
  have hc0 : 0 < c := hs0.trans_lt hsc
  have hcs : 0 < c - s := sub_pos.mpr hsc
  have hL : 0 ≤ Lψ := hψ.nonneg_lip
  let A : ℝ := 2 * s / (c - s) * (c * Lψ + 1)
  have hA : 0 ≤ A := by positivity
  let B : ℝ := max 1 A
  have hB1 : 1 ≤ B := le_max_left _ _
  have hBA : A ≤ B := le_max_right _ _
  have hB0 : 0 ≤ B := zero_le_one.trans hB1
  let vSub : ℝ → ℝ := fun t ↦ ‖γ.vel t - ξ.vel t‖
  have hv_cont : ContinuousOn vSub (Icc a b) :=
    (γ.continuous_vel.sub ξ.continuous_vel).norm.continuousOn
  have hw_int : IntervalIntegrable w volume a b :=
    (hw_mono.mono (by rw [uIcc_of_le hab])).intervalIntegrable
  have hpos_int : ∀ u ∈ Icc a b, ‖γ.pos u - ξ.pos u‖ ≤ ∫ r in a..u, vSub r := fun u hu ↦ by
    have hpa : γ.pos a = ξ.pos a := (hagree a le_rfl).1
    have hgp := γ.pos_sub_eq_integral (hab.trans hbT) (hu.2.trans hbT)
    have hxp := ξ.pos_sub_eq_integral (hab.trans hbT) (hu.2.trans hbT)
    have hsub : γ.pos u - ξ.pos u = ∫ r in a..u, (γ.vel r - ξ.vel r) := by
      rw [intervalIntegral.integral_sub (γ.continuous_vel.intervalIntegrable a u)
        (ξ.continuous_vel.intervalIntegrable a u), ← hgp, ← hxp, hpa]
      abel
    rw [hsub]
    exact intervalIntegral.norm_integral_le_integral_norm hu.1
  have hgron_hyp : ∀ t ∈ Icc a b,
      vSub t ≤ B * (∫ u in a..b, w u) + (A * (b - a) + 1) * ∫ r in a..t, vSub r := by
    intro t ht
    have h0_mem : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT⟩
    have ht_mem : t ∈ Icc 0 T := ⟨ha0.trans ht.1, ht.2.trans hbT⟩
    have ha_mem : a ∈ Icc 0 T := ⟨ha0, hab.trans hbT⟩
    let F₁ : ℝ → EuclideanSpace ℝ (Fin d) := fun u ↦ mfForce ψ c u ρ (γ.pos u) (γ.vel u)
    let F₂ : ℝ → EuclideanSpace ℝ (Fin d) := fun u ↦ mfForce ψ c u ν (ξ.pos u) (ξ.vel u)
    have hF1_0t := intervalIntegrable_mfForce_along hψ hsc ρ γ h0_mem ht_mem ht_mem.1
    have hF1_0a := intervalIntegrable_mfForce_along hψ hsc ρ γ h0_mem ha_mem ha0
    have hF2_0t := intervalIntegrable_mfForce_along hψ hsc ν ξ h0_mem ht_mem ht_mem.1
    have hF2_0a := intervalIntegrable_mfForce_along hψ hsc ν ξ h0_mem ha_mem ha0
    have hF1_at := intervalIntegrable_mfForce_along hψ hsc ρ γ ha_mem ht_mem ht.1
    have hF2_at := intervalIntegrable_mfForce_along hψ hsc ν ξ ha_mem ht_mem ht.1
    have hv_at : IntervalIntegrable vSub volume a t :=
      (hv_cont.mono (by rw [uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht.2)).intervalIntegrable
    have hw_at : IntervalIntegrable w volume a t := hw_int.mono_set (by
      rw [uIcc_of_le hab, uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht.2)
    have hva : γ.vel a = ξ.vel a := (hagree a le_rfl).2
    have hvel_eq : γ.vel t - ξ.vel t = ∫ u in a..t, (F₁ u - F₂ u) := by
      have hgt : γ.vel t = γ₀.vel 0 + ∫ u in (0 : ℝ)..t, F₁ u := hγ.vel_eq ht_mem
      have hga : γ.vel a = γ₀.vel 0 + ∫ u in (0 : ℝ)..a, F₁ u := hγ.vel_eq ha_mem
      have hxt : ξ.vel t = γ₀.vel 0 + ∫ u in (0 : ℝ)..t, F₂ u := hξ.vel_eq ht_mem
      have hxa : ξ.vel a = γ₀.vel 0 + ∫ u in (0 : ℝ)..a, F₂ u := hξ.vel_eq ha_mem
      have hg_sub : γ.vel t - γ.vel a = ∫ u in a..t, F₁ u := by
        rw [hgt, hga, add_sub_add_left_eq_sub]
        exact intervalIntegral.integral_interval_sub_left hF1_0t hF1_0a
      have hx_sub : ξ.vel t - ξ.vel a = ∫ u in a..t, F₂ u := by
        rw [hxt, hxa, add_sub_add_left_eq_sub]
        exact intervalIntegral.integral_interval_sub_left hF2_0t hF2_0a
      rw [intervalIntegral.integral_sub hF1_at hF2_at, ← hg_sub, ← hx_sub, hva]
      abel
    have hbd1 : vSub t ≤ ∫ u in a..t, ‖F₁ u - F₂ u‖ := by
      change ‖γ.vel t - ξ.vel t‖ ≤ _
      rw [hvel_eq]
      exact intervalIntegral.norm_integral_le_integral_norm ht.1
    have hbd2 : ∫ u in a..t, ‖F₁ u - F₂ u‖ ≤
        ∫ u in a..t, (A * (∫ r in a..t, vSub r) + vSub u + B * w u) := by
      refine intervalIntegral.integral_mono_on ht.1 (hF1_at.sub hF2_at).norm
        ((intervalIntegrable_const.add hv_at).add (hw_at.const_mul B)) fun u hu ↦ ?_
      have huT : u ≤ T := hu.2.trans (ht.2.trans hbT)
      have hu_ab : u ∈ Icc a b := ⟨hu.1, hu.2.trans ht.2⟩
      have hsp := norm_mfForce_sub_dist_le hψ huT hsc ρ ν (γ.pos u) (ξ.pos u) (γ.vel u) (ξ.vel u)
      have hcoeff : Lψ * (c / (c - s)) * (s + ‖γ.vel u‖) + 2 * s / (c - s) ≤ A := by
        have hmul : Lψ * (c / (c - s)) * (s + ‖γ.vel u‖) ≤ Lψ * (c / (c - s)) * (s + s) :=
          mul_le_mul_of_nonneg_left (add_le_add le_rfl (γ.norm_vel_le u))
            (mul_nonneg hL (div_nonneg hc0.le hcs.le))
        exact (add_le_add hmul le_rfl).trans_eq (by dsimp only [A]; field_simp [hcs.ne']; ring)
      have hmax : max (Lψ * (c / (c - s)) * (s + ‖γ.vel u‖) + 2 * s / (c - s)) 1 ≤ B :=
        max_le (hcoeff.trans hBA) hB1
      have hpu : ‖γ.pos u - ξ.pos u‖ ≤ ∫ r in a..t, vSub r :=
        (hpos_int u hu_ab).trans (intervalIntegral.integral_mono_interval le_rfl hu.1 hu.2
          (.of_forall fun _ ↦ norm_nonneg _) hv_at)
      have hd_le : dist (WT.restrPush huT ρ) (WT.restrPush huT ν) ≤ w u := hw_bd u huT hu_ab
      exact hsp.trans (add_le_add
        (add_le_add ((mul_le_mul_of_nonneg_right hcoeff (norm_nonneg _)).trans
          (mul_le_mul_of_nonneg_left hpu hA)) le_rfl)
        (mul_le_mul hmax hd_le dist_nonneg hB0))
    have hconst : ∫ u in a..t, (A * (∫ r in a..t, vSub r) + vSub u + B * w u) =
        (t - a) * (A * ∫ r in a..t, vSub r) + (∫ u in a..t, vSub u) +
          B * ∫ u in a..t, w u := by
      rw [intervalIntegral.integral_add (intervalIntegrable_const.add hv_at) (hw_at.const_mul B),
        intervalIntegral.integral_add intervalIntegrable_const hv_at,
        intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul]
    have hta_le : (t - a) * (A * ∫ r in a..t, vSub r) ≤
        (b - a) * (A * ∫ r in a..t, vSub r) :=
      mul_le_mul_of_nonneg_right (sub_le_sub_right ht.2 a)
        (mul_nonneg hA (intervalIntegral.integral_nonneg ht.1 fun _ _ ↦ norm_nonneg _))
    have hw_mono_int : ∫ u in a..t, w u ≤ ∫ u in a..b, w u :=
      intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2 (.of_forall hw_nn) hw_int
    calc
      vSub t ≤ (t - a) * (A * ∫ r in a..t, vSub r) + (∫ u in a..t, vSub u) +
            B * ∫ u in a..t, w u := hbd1.trans (hbd2.trans_eq hconst)
      _ ≤ (b - a) * (A * ∫ r in a..t, vSub r) + (∫ u in a..t, vSub u) +
            B * ∫ u in a..b, w u :=
          add_le_add (add_le_add hta_le le_rfl) (mul_le_mul_of_nonneg_left hw_mono_int hB0)
      _ = B * (∫ u in a..b, w u) + (A * (b - a) + 1) * ∫ r in a..t, vSub r := by ring
  have hgron := TauCeti.le_mul_exp_of_le_add_mul_integral hv_cont
    (add_nonneg (mul_nonneg hA (sub_nonneg.mpr hab)) zero_le_one) hgron_hyp
  have hw_nn_int : 0 ≤ ∫ u in a..b, w u := intervalIntegral.integral_nonneg hab fun u _ ↦ hw_nn u
  intro t ht
  have hexp : Real.exp ((A * (b - a) + 1) * (t - a)) ≤ Real.exp ((A * (b - a) + 1) * (b - a)) :=
    Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (sub_le_sub_right ht.2 a) (by positivity))
  refine (hgron t ht).trans ((mul_le_mul_of_nonneg_left hexp
    (mul_nonneg hB0 hw_nn_int)).trans_eq ?_)
  rw [zGronwallBarRate_def]
  dsimp only [A, B]
  ring

private lemma dist_charMap_le_of_vel_bound {ψ : ℝ → ℝ} {Lψ s T c a : ℝ} {d : ℕ}
    (hψ : IsInfluenceFn ψ Lψ) (hsc : s < c) (hT : 0 ≤ T)
    (haT : a ≤ T) (ρ ν : WT s T d) (γ₀ : RepPathSpace s 0 d)
    (hagree : ∀ u ≤ a,
      (charMap hψ hsc hT ρ γ₀).pos u = (charMap hψ hsc hT ν γ₀).pos u ∧
        (charMap hψ hsc hT ρ γ₀).vel u = (charMap hψ hsc hT ν γ₀).vel u)
    {M : ℝ} (hM : 0 ≤ M)
    (hvel : ∀ t ∈ Icc a T,
      ‖(charMap hψ hsc hT ρ γ₀).vel t - (charMap hψ hsc hT ν γ₀).vel t‖ ≤ M) :
    dist (charMap hψ hsc hT ρ γ₀) (charMap hψ hsc hT ν γ₀) ≤ (1 + (T - a)) * M := by
  let γ := charMap hψ hsc hT ρ γ₀
  let ξ := charMap hψ hsc hT ν γ₀
  refine (RepPathSpace.dist_le_add_of_bounds (mul_nonneg (sub_nonneg.mpr haT) hM) hM
    (M₁ := (T - a) * M) (M₂ := M) ?_ ?_).trans_eq (by ring)
  · intro t ht
    rcases le_or_gt t a with hta | hgt
    · rw [(hagree t hta).1, sub_self, norm_zero]
      exact mul_nonneg (sub_nonneg.mpr haT) hM
    · have hpa : γ.pos a = ξ.pos a := (hagree a le_rfl).1
      have hgp := γ.pos_sub_eq_integral haT ht
      have hxp := ξ.pos_sub_eq_integral haT ht
      have hsub : γ.pos t - ξ.pos t = ∫ u in a..t, (γ.vel u - ξ.vel u) := by
        rw [intervalIntegral.integral_sub (γ.continuous_vel.intervalIntegrable a t)
          (ξ.continuous_vel.intervalIntegrable a t), ← hgp, ← hxp, hpa]
        abel
      have hint := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := t)
        (f := fun u ↦ γ.vel u - ξ.vel u) fun u hu ↦ hvel u
          (Icc_subset_Icc_right ht (Ioc_subset_Icc_self (by rwa [uIoc_of_le hgt.le] at hu)))
      rw [abs_of_nonneg (sub_nonneg.mpr hgt.le)] at hint
      rw [hsub]
      exact hint.trans ((mul_le_mul_of_nonneg_left (sub_le_sub_right ht a) hM).trans_eq
        (mul_comm M (T - a)))
  · intro t ht
    rcases le_or_gt t a with hta | hgt
    · rw [(hagree t hta).2, sub_self, norm_zero]; exact hM
    · exact hvel t ⟨hgt.le, ht⟩

/-- Integral Grönwall stability of `charPush · μ₀`:
the distance between `charPush hψ hsc hT ρ μ₀` and `charPush hψ hsc hT ν μ₀` is bounded by
`(1 + T) * zGronwallBarRate c s Lψ T * ∫ u in 0..T, dist (WT.restrPush _ ρ) (WT.restrPush _ ν)`.
-/
theorem dist_charPush_left_le_integral {ψ : ℝ → ℝ} {Lψ s T c : ℝ} {d : ℕ}
    (hψ : IsInfluenceFn ψ Lψ) (hsc : s < c) (hT : 0 ≤ T)
    (ρ ν : WT s T d) (μ₀ : WT s 0 d) :
    dist (charPush hψ hsc hT ρ μ₀) (charPush hψ hsc hT ν μ₀) ≤
      (1 + T) * zGronwallBarRate c s Lψ T *
        ∫ u in (0 : ℝ)..T, dist (WT.restrPush (min_le_right u T) ρ)
          (WT.restrPush (min_le_right u T) ν) := by
  let φ : ℝ → ℝ := fun u ↦
    dist (WT.restrPush (min_le_right u T) ρ) (WT.restrPush (min_le_right u T) ν)
  have φ_mono : Monotone φ := dist_restrPush_min_mono ρ ν
  have φ_int : IntervalIntegrable φ volume 0 T := φ_mono.intervalIntegrable
  rw [charPush_def, charPush_def]
  refine WT.dist_map_le_sup_of_lipschitz
    (measurable_charMap hψ hsc hT ρ) (lipschitzWith_charMap hψ hsc hT ρ)
    (measurable_charMap hψ hsc hT ν) (lipschitzWith_charMap hψ hsc hT ν) μ₀ fun γ₀ ↦ ?_
  have hs0 : 0 ≤ s := γ₀.nonneg_speed
  have hagree : ∀ u ≤ (0 : ℝ),
      (charMap hψ hsc hT ρ γ₀).pos u = (charMap hψ hsc hT ν γ₀).pos u ∧
        (charMap hψ hsc hT ρ γ₀).vel u = (charMap hψ hsc hT ν γ₀).vel u := fun u hu ↦ by
    constructor
    · rw [← RepPathSpace.initRestr_pos hT (charMap hψ hsc hT ρ γ₀) hu,
        ← RepPathSpace.initRestr_pos hT (charMap hψ hsc hT ν γ₀) hu,
        initRestr_charMap, initRestr_charMap]
    · rw [← RepPathSpace.initRestr_vel hT (charMap hψ hsc hT ρ γ₀) hu,
        ← RepPathSpace.initRestr_vel hT (charMap hψ hsc hT ν γ₀) hu,
        initRestr_charMap, initRestr_charMap]
  have hvel : ∀ t ∈ Icc 0 T,
      ‖(charMap hψ hsc hT ρ γ₀).vel t - (charMap hψ hsc hT ν γ₀).vel t‖ ≤
        zGronwallBarRate c s Lψ T * ∫ u in (0 : ℝ)..T, φ u := fun t ht ↦ by
    have hv := vel_sub_norm_le_on_Icc hψ hsc hT le_rfl ht.1 ht.2 ρ ν γ₀ hagree
      (φ_mono.monotoneOn _) (fun _ ↦ dist_nonneg)
      (fun u huT _ ↦ dist_restrPush_le_min huT ρ ν) t ⟨ht.1, le_rfl⟩
    rw [sub_zero] at hv
    have hr := zGronwallBarRate_mono hs0 hsc hψ.nonneg_lip ht.1 ht.2
    have hi : ∫ u in (0 : ℝ)..t, φ u ≤ ∫ u in (0 : ℝ)..T, φ u :=
      intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
        (.of_forall fun _ ↦ dist_nonneg) φ_int
    have hi_nn : 0 ≤ ∫ u in (0 : ℝ)..t, φ u :=
      intervalIntegral.integral_nonneg ht.1 fun _ _ ↦ dist_nonneg
    exact hv.trans (mul_le_mul hr hi hi_nn (zGronwallBarRate_pos c s Lψ T).le)
  have hM : 0 ≤ zGronwallBarRate c s Lψ T * ∫ u in (0 : ℝ)..T, φ u :=
    mul_nonneg (zGronwallBarRate_pos c s Lψ T).le
      (intervalIntegral.integral_nonneg hT fun _ _ ↦ dist_nonneg)
  have hdist := dist_charMap_le_of_vel_bound hψ hsc hT hT ρ ν γ₀ hagree hM hvel
  rwa [sub_zero, ← mul_assoc] at hdist

/-- Global 1-Wasserstein Grönwall bound for `charPush · μ₀`. -/
theorem dist_charPush_left_le {ψ : ℝ → ℝ} {Lψ s T c : ℝ} {d : ℕ}
    (hψ : IsInfluenceFn ψ Lψ) (hsc : s < c) (hT : 0 ≤ T)
    (ρ ν : WT s T d) (μ₀ : WT s 0 d) :
    dist (charPush hψ hsc hT ρ μ₀) (charPush hψ hsc hT ν μ₀) ≤
      zGronwallRate c s Lψ T * dist ρ ν := by
  have hint_le : ∫ u in (0 : ℝ)..T,
      dist (WT.restrPush (min_le_right u T) ρ) (WT.restrPush (min_le_right u T) ν) ≤
        T * dist ρ ν := by
    have hc : ∫ _ in (0 : ℝ)..T, dist ρ ν = T * dist ρ ν := by
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    refine (intervalIntegral.integral_mono_on hT (dist_restrPush_min_mono ρ ν).intervalIntegrable
      intervalIntegrable_const fun u _ ↦ ?_).trans_eq hc
    exact WT.dist_restrPush_le (min_le_right u T) ρ ν
  have hfac : 0 ≤ (1 + T) * zGronwallBarRate c s Lψ T :=
    mul_nonneg (by linarith) (zGronwallBarRate_pos c s Lψ T).le
  refine (dist_charPush_left_le_integral hψ hsc hT ρ ν μ₀).trans ?_
  rw [zGronwallRate_def]
  exact (mul_le_mul_of_nonneg_left hint_le hfac).trans_eq (by ring)

/-- Time-restriction compatibility of `charPush`: restricting `Z[ρ]#μ₀` from `[0, T]` to `[0, t]`
coincides with `Z[WT.restrPush ht ρ]#μ₀`. -/
lemma restrPush_charPush_eq {ψ : ℝ → ℝ} {Lψ s T c t : ℝ} {d : ℕ}
    (hψ : IsInfluenceFn ψ Lψ) (hsc : s < c) (hT : 0 ≤ T)
    (ht0 : 0 ≤ t) (ht : t ≤ T) (ρ : WT s T d) (μ₀ : WT s 0 d) :
    WT.restrPush ht (charPush hψ hsc hT ρ μ₀) =
      charPush hψ hsc ht0 (WT.restrPush ht ρ) μ₀ := by
  refine WT.ext (ProbabilityMeasure.toMeasure_injective ?_)
  change (WT.map (RepPathSpace.restr ht) (RepPathSpace.measurable_restr ht)
    (RepPathSpace.lipschitzWith_restr ht) (charPush hψ hsc hT ρ μ₀)).toMeasure =
    (charPush hψ hsc ht0 (WT.restrPush ht ρ) μ₀).toMeasure
  rw [charPush_def, charPush_def, WT.toMeasure_map, WT.toMeasure_map, WT.toMeasure_map,
    Measure.map_map (RepPathSpace.measurable_restr ht) (measurable_charMap hψ hsc hT ρ),
    show RepPathSpace.restr ht ∘ charMap hψ hsc hT ρ =
      charMap hψ hsc ht0 (WT.restrPush ht ρ) from
      funext (restr_charMap_eq hψ hsc hT ht0 ht ρ)]

/-- Anchored 1-Wasserstein Grönwall bound: if `ρ` and `ν` agree on `(-∞, t₀]` for `0 ≤ t₀ ≤ T`,
then the contraction factor improves from `zGronwallRate c s Lψ T` to
`zGronwallRate c s Lψ (T - t₀)`. -/
theorem dist_charPush_left_le_of_restrPush_eq {ψ : ℝ → ℝ} {Lψ s T c t₀ : ℝ} {d : ℕ}
    (hψ : IsInfluenceFn ψ Lψ) (hsc : s < c) (hT : 0 ≤ T)
    (ht₀ : 0 ≤ t₀) (ht₀T : t₀ ≤ T) (ρ ν : WT s T d)
    (heq : WT.restrPush ht₀T ρ = WT.restrPush ht₀T ν) (μ₀ : WT s 0 d) :
    dist (charPush hψ hsc hT ρ μ₀) (charPush hψ hsc hT ν μ₀) ≤
      zGronwallRate c s Lψ (T - t₀) * dist ρ ν := by
  rw [charPush_def, charPush_def]
  refine WT.dist_map_le_sup_of_lipschitz
    (measurable_charMap hψ hsc hT ρ) (lipschitzWith_charMap hψ hsc hT ρ)
    (measurable_charMap hψ hsc hT ν) (lipschitzWith_charMap hψ hsc hT ν) μ₀ fun γ₀ ↦ ?_
  have hagree : ∀ u ≤ t₀,
      (charMap hψ hsc hT ρ γ₀).pos u = (charMap hψ hsc hT ν γ₀).pos u ∧
        (charMap hψ hsc hT ρ γ₀).vel u = (charMap hψ hsc hT ν γ₀).vel u := by
    have hrestr : (charMap hψ hsc hT ρ γ₀).restr ht₀T = (charMap hψ hsc hT ν γ₀).restr ht₀T := by
      rw [restr_charMap_eq hψ hsc hT ht₀ ht₀T ρ γ₀,
        restr_charMap_eq hψ hsc hT ht₀ ht₀T ν γ₀, heq]
    intro u hu
    constructor
    · rw [← RepPathSpace.restr_pos ht₀T (charMap hψ hsc hT ρ γ₀) hu,
        ← RepPathSpace.restr_pos ht₀T (charMap hψ hsc hT ν γ₀) hu, hrestr]
    · rw [← RepPathSpace.restr_vel ht₀T (charMap hψ hsc hT ρ γ₀) hu,
        ← RepPathSpace.restr_vel ht₀T (charMap hψ hsc hT ν γ₀) hu, hrestr]
  have hvel := vel_sub_norm_le_on_Icc hψ hsc hT ht₀ ht₀T le_rfl ρ ν γ₀ hagree
    (fun _ _ _ _ _ ↦ le_rfl) (fun _ ↦ dist_nonneg)
    (fun u huT _ ↦ WT.dist_restrPush_le huT ρ ν)
  have hconst : ∫ _ in t₀..T, dist ρ ν = (T - t₀) * dist ρ ν := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
  have hvel' : ∀ t ∈ Icc t₀ T,
      ‖(charMap hψ hsc hT ρ γ₀).vel t - (charMap hψ hsc hT ν γ₀).vel t‖ ≤
        zGronwallBarRate c s Lψ (T - t₀) * ((T - t₀) * dist ρ ν) := fun t ht ↦ by
    simpa only [hconst] using hvel t ht
  have hM : 0 ≤ zGronwallBarRate c s Lψ (T - t₀) * ((T - t₀) * dist ρ ν) :=
    mul_nonneg (zGronwallBarRate_pos c s Lψ (T - t₀)).le
      (mul_nonneg (sub_nonneg.mpr ht₀T) dist_nonneg)
  refine (dist_charMap_le_of_vel_bound hψ hsc hT ht₀T ρ ν γ₀ hagree hM hvel').trans_eq ?_
  rw [zGronwallRate_def]; ring

end GronwallEstimates

section LocalContraction

/-- Existence of a local contraction horizon `δ > 0` with `zGronwallRate c s Lψ δ ≤ 1 / 2`. -/
theorem exists_local_contraction_time (c s Lψ : ℝ) :
    ∃ δ > 0, zGronwallRate c s Lψ δ ≤ 1 / 2 := by
  obtain ⟨ε, hε, hmem⟩ :=
    Metric.tendsto_nhds_nhds.mp (tendsto_zGronwallRate_zero c s Lψ) (1 / 2) (by norm_num)
  refine ⟨ε / 2, half_pos hε, ?_⟩
  have hlt := hmem (by rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]; linarith)
  rw [Real.dist_eq, sub_zero] at hlt
  exact (le_abs_self _).trans hlt.le

/-- `charPush hψ hsc hT · ρ₀` maps the initial-datum fiber `ICFiber hT ρ₀` into itself. -/
lemma charPush_mapsTo_icFiber {ψ : ℝ → ℝ} {Lψ s T c : ℝ} {d : ℕ}
    (hψ : IsInfluenceFn ψ Lψ) (hsc : s < c) (hT : 0 ≤ T) (ρ₀ : WT s 0 d) :
    MapsTo (fun ρ ↦ charPush hψ hsc hT ρ ρ₀) (ICFiber hT ρ₀) (ICFiber hT ρ₀) :=
  fun ρ _ ↦ mem_icFiber_iff.mpr (restrPush_charPush hψ hsc hT ρ ρ₀)

/-- Short-time contraction of `charPush` on `ICFiber hT.le ρ₀`. -/
theorem contractingWith_charPush_on_icFiber {ψ : ℝ → ℝ} {Lψ s T c : ℝ} {d : ℕ}
    (hψ : IsInfluenceFn ψ Lψ) (hsc : s < c) (hT : 0 < T)
    (hcontr : zGronwallRate c s Lψ T < 1) (ρ₀ : WT s 0 d) :
    ContractingWith (zGronwallRate c s Lψ T).toNNReal
      ((charPush_mapsTo_icFiber hψ hsc hT.le ρ₀).restrict
        (fun ρ ↦ charPush hψ hsc hT.le ρ ρ₀) (ICFiber hT.le ρ₀) (ICFiber hT.le ρ₀)) := by
  refine ⟨Real.toNNReal_lt_one.mpr hcontr, LipschitzWith.of_dist_le_mul fun ρ ν ↦ ?_⟩
  change dist (charPush hψ hsc hT.le ρ.1 ρ₀) (charPush hψ hsc hT.le ν.1 ρ₀) ≤
    ((zGronwallRate c s Lψ T).toNNReal : ℝ) * dist ρ.1 ν.1
  rw [Real.coe_toNNReal _ (zGronwallRate_nonneg hT.le)]
  exact dist_charPush_left_le hψ hsc hT.le ρ.1 ν.1 ρ₀

end LocalContraction

section GlobalWellPosedness

/-- Mean-field measure solution predicate on `[0, T]` with initial datum `ρ₀ : WT s 0 d`:
`ρ` lies in `ICFiber hT ρ₀` and satisfies the fixed-point law `Z[ρ]#ρ₀ = ρ`. -/
def IsMeanFieldSol {ψ : ℝ → ℝ} {Lψ s T c : ℝ} {d : ℕ}
    (hψ : IsInfluenceFn ψ Lψ) (hsc : s < c) (hT : 0 ≤ T)
    (ρ₀ : WT s 0 d) (ρ : WT s T d) : Prop :=
  ρ ∈ ICFiber hT ρ₀ ∧ charPush hψ hsc hT ρ ρ₀ = ρ

/-- Definitional unfolding of `IsMeanFieldSol`. -/
lemma isMeanFieldSol_def {ψ : ℝ → ℝ} {Lψ s T c : ℝ} {d : ℕ}
    (hψ : IsInfluenceFn ψ Lψ) (hsc : s < c) (hT : 0 ≤ T)
    (ρ₀ : WT s 0 d) (ρ : WT s T d) :
    IsMeanFieldSol hψ hsc hT ρ₀ ρ =
      (ρ ∈ ICFiber hT ρ₀ ∧ charPush hψ hsc hT ρ ρ₀ = ρ) := by rfl

/-- Characterization of `IsMeanFieldSol` in simp-normal form. -/
@[grind =]
lemma isMeanFieldSol_iff {ψ : ℝ → ℝ} {Lψ s T c : ℝ} {d : ℕ}
    (hψ : IsInfluenceFn ψ Lψ) (hsc : s < c) (hT : 0 ≤ T)
    (ρ₀ : WT s 0 d) (ρ : WT s T d) :
    IsMeanFieldSol hψ hsc hT ρ₀ ρ ↔
      WT.restrPush hT ρ = ρ₀ ∧ charPush hψ hsc hT ρ ρ₀ = ρ := by rfl

/-- Any mean-field solution belongs to the initial-datum fiber `ICFiber hT ρ₀`. -/
lemma IsMeanFieldSol.mem_icFiber {ψ : ℝ → ℝ} {Lψ s T c : ℝ} {d : ℕ}
    {hψ : IsInfluenceFn ψ Lψ} {hsc : s < c} {hT : 0 ≤ T} {ρ₀ : WT s 0 d} {ρ : WT s T d}
    (hρ : IsMeanFieldSol hψ hsc hT ρ₀ ρ) : ρ ∈ ICFiber hT ρ₀ := hρ.1

/-- Time restriction of a mean-field solution to `(-∞, 0]` recovers `ρ₀`. -/
lemma IsMeanFieldSol.restrPush_eq {ψ : ℝ → ℝ} {Lψ s T c : ℝ} {d : ℕ}
    {hψ : IsInfluenceFn ψ Lψ} {hsc : s < c} {hT : 0 ≤ T} {ρ₀ : WT s 0 d} {ρ : WT s T d}
    (hρ : IsMeanFieldSol hψ hsc hT ρ₀ ρ) : WT.restrPush hT ρ = ρ₀ := hρ.1

/-- Fixed-point characterization `charPush hψ hsc hT ρ ρ₀ = ρ` of a mean-field solution. -/
lemma IsMeanFieldSol.charPush_eq {ψ : ℝ → ℝ} {Lψ s T c : ℝ} {d : ℕ}
    {hψ : IsInfluenceFn ψ Lψ} {hsc : s < c} {hT : 0 ≤ T} {ρ₀ : WT s 0 d} {ρ : WT s T d}
    (hρ : IsMeanFieldSol hψ hsc hT ρ₀ ρ) : charPush hψ hsc hT ρ ρ₀ = ρ := hρ.2

/-- Time restriction preserves mean-field measure solutions. -/
theorem isMeanFieldSol_restrPush {ψ : ℝ → ℝ} {Lψ s T c t : ℝ} {d : ℕ}
    {hψ : IsInfluenceFn ψ Lψ} {hsc : s < c} {hT : 0 ≤ T} {ρ₀ : WT s 0 d} {ρ : WT s T d}
    (ht0 : 0 ≤ t) (ht : t ≤ T) (hρ : IsMeanFieldSol hψ hsc hT ρ₀ ρ) :
    IsMeanFieldSol hψ hsc ht0 ρ₀ (WT.restrPush ht ρ) := by
  refine ⟨?_, ?_⟩
  · rw [mem_icFiber_iff, WT.restrPush_comp ht0 ht ρ]; exact hρ.restrPush_eq
  · rw [← restrPush_charPush_eq hψ hsc hT ht0 ht ρ ρ₀, hρ.charPush_eq]

private lemma isMeanFieldSol_zero {ψ : ℝ → ℝ} {Lψ s c : ℝ} {d : ℕ}
    (hψ : IsInfluenceFn ψ Lψ) (hsc : s < c) (ρ₀ : WT s 0 d) :
    IsMeanFieldSol hψ hsc le_rfl ρ₀ ρ₀ := by
  refine ⟨mem_icFiber_iff.mpr (WT.restrPush_refl ρ₀), ?_⟩
  refine WT.ext (ProbabilityMeasure.toMeasure_injective ?_)
  change (charPush hψ hsc le_rfl ρ₀ ρ₀).toMeasure = ρ₀.toMeasure
  rw [charPush_def, WT.toMeasure_map]
  have hid : charMap hψ hsc le_rfl ρ₀ = id := funext fun γ₀ ↦ by
    rw [← RepPathSpace.restr_refl (charMap hψ hsc le_rfl ρ₀ γ₀)]
    exact initRestr_charMap hψ hsc le_rfl ρ₀ γ₀
  rw [hid, Measure.map_id]

private lemma exists_meanFieldSol_of_eq_zero {ψ : ℝ → ℝ} {Lψ s T c : ℝ} {d : ℕ}
    (hψ : IsInfluenceFn ψ Lψ) (hsc : s < c) (hT : 0 ≤ T) (hT0 : T = 0) (ρ₀ : WT s 0 d) :
    ∃ ρ : WT s T d, IsMeanFieldSol hψ hsc hT ρ₀ ρ := by
  subst hT0; exact ⟨ρ₀, isMeanFieldSol_zero hψ hsc ρ₀⟩

private lemma exists_meanFieldSol_on_nat_mul {ψ : ℝ → ℝ} {Lψ s c δ : ℝ} {d : ℕ}
    (hψ : IsInfluenceFn ψ Lψ) (hsc : s < c) (hδ : 0 < δ)
    (hcontr : zGronwallRate c s Lψ δ ≤ 1 / 2) (ρ₀ : WT s 0 d) :
    ∀ k : ℕ, ∃ ρ : WT s ((k : ℝ) * δ) d, IsMeanFieldSol hψ hsc (by positivity) ρ₀ ρ := by
  intro k
  induction k with
  | zero => exact exists_meanFieldSol_of_eq_zero hψ hsc _ (by simp) ρ₀
  | succ k ih =>
      obtain ⟨ρ₁, hρ₁⟩ := ih
      let t₁ : ℝ := (k : ℝ) * δ
      let t₂ : ℝ := ((k + 1 : ℕ) : ℝ) * δ
      have ht₁ : 0 ≤ t₁ := by positivity
      have ht₁₂ : t₁ ≤ t₂ := by dsimp only [t₁, t₂]; push_cast; linarith [hδ.le]
      have ht₂ : 0 ≤ t₂ := ht₁.trans ht₁₂
      have ht_sub : t₂ - t₁ = δ := by dsimp only [t₁, t₂]; push_cast; ring
      let S : Set (WT s t₂ d) := { ρ | WT.restrPush ht₁₂ ρ = ρ₁ }
      have hS_closed : IsClosed S :=
        isClosed_singleton.preimage (WT.lipschitzWith_restrPush ht₁₂).continuous
      have hLip_ext := RepPathSpace.lipschitzWith_extendConstVelFrom (s := s) (d := d) ht₁₂
      let ρ_seed : WT s t₂ d :=
        WT.map (RepPathSpace.extendConstVelFrom ht₁₂) hLip_ext.continuous.measurable hLip_ext ρ₁
      have hseed_mem : ρ_seed ∈ S := by
        refine WT.ext (ProbabilityMeasure.toMeasure_injective ?_)
        change (WT.map (RepPathSpace.restr ht₁₂) (RepPathSpace.measurable_restr ht₁₂)
          (RepPathSpace.lipschitzWith_restr ht₁₂) ρ_seed).toMeasure = ρ₁.toMeasure
        rw [WT.toMeasure_map, WT.toMeasure_map,
          Measure.map_map (RepPathSpace.measurable_restr ht₁₂) hLip_ext.continuous.measurable,
          show RepPathSpace.restr ht₁₂ ∘ RepPathSpace.extendConstVelFrom ht₁₂ = id from
            funext (RepPathSpace.restr_extendConstVelFrom ht₁₂), Measure.map_id]
      let F : WT s t₂ d → WT s t₂ d := fun ρ ↦ charPush hψ hsc ht₂ ρ ρ₀
      have hmaps : MapsTo F S S := fun ρ hρ ↦ by
        change WT.restrPush ht₁₂ (charPush hψ hsc ht₂ ρ ρ₀) = ρ₁
        rw [restrPush_charPush_eq hψ hsc ht₂ ht₁ ht₁₂ ρ ρ₀, hρ, hρ₁.charPush_eq]
      let K : ℝ≥0 := (zGronwallRate c s Lψ δ).toNNReal
      have hK_lt : K < 1 := Real.toNNReal_lt_one.mpr (by linarith)
      have hK_coe : (K : ℝ) = zGronwallRate c s Lψ δ :=
        Real.coe_toNNReal _ (zGronwallRate_nonneg hδ.le)
      have hF_contr : ContractingWith K (hmaps.restrict F S S) := by
        refine ⟨hK_lt, LipschitzWith.of_dist_le_mul fun ρ ν ↦ ?_⟩
        change dist (charPush hψ hsc ht₂ ρ.1 ρ₀) (charPush hψ hsc ht₂ ν.1 ρ₀) ≤
          (K : ℝ) * dist ρ.1 ν.1
        rw [hK_coe]
        have heq : WT.restrPush ht₁₂ ρ.1 = WT.restrPush ht₁₂ ν.1 := ρ.2.trans ν.2.symm
        simpa only [← ht_sub] using
          dist_charPush_left_le_of_restrPush_eq hψ hsc ht₂ ht₁ ht₁₂ ρ.1 ν.1 heq ρ₀
      obtain ⟨ρ₂, _, hfix, _⟩ :=
        hF_contr.exists_fixedPoint' hS_closed.isComplete hmaps hseed_mem (edist_ne_top _ _)
      refine ⟨ρ₂, mem_icFiber_iff.mpr ?_, hfix⟩
      rw [← hfix, restrPush_charPush]

private lemma restrPush_eq_of_eq {s T t₁ t₂ : ℝ} {d : ℕ}
    (ht₁ : t₁ ≤ T) (ht₂ : t₂ ≤ T) (h : t₁ = t₂) (ρ ν : WT s T d)
    (hres : WT.restrPush ht₁ ρ = WT.restrPush ht₁ ν) :
    WT.restrPush ht₂ ρ = WT.restrPush ht₂ ν := by
  have hle : t₂ ≤ t₁ := le_of_eq h.symm
  rw [← WT.restrPush_comp hle ht₁ ρ, ← WT.restrPush_comp hle ht₁ ν, hres]

/-- Global existence and uniqueness of measure solutions: for every `T ≥ 0`,
`s < c`, influence function `ψ`, and initial law `ρ₀ : WT s 0 d`, there exists a unique
`ρ : WT s T d` satisfying `IsMeanFieldSol hψ hsc hT ρ₀ ρ`. -/
theorem existsUnique_meanFieldSol {ψ : ℝ → ℝ} {Lψ s T c : ℝ} {d : ℕ}
    (hψ : IsInfluenceFn ψ Lψ) (hsc : s < c) (hT : 0 ≤ T) (ρ₀ : WT s 0 d) :
    ∃! ρ : WT s T d, IsMeanFieldSol hψ hsc hT ρ₀ ρ := by
  have hs0 : 0 ≤ s := by
    obtain ⟨γ₀⟩ : Nonempty (RepPathSpace s 0 d) := Measure.nonempty_of_neZero ρ₀.toMeasure
    exact γ₀.nonneg_speed
  obtain ⟨δ, hδ, hcontr⟩ := exists_local_contraction_time c s Lψ
  obtain ⟨N, hN⟩ := exists_nat_gt (T / δ)
  have hTN : T ≤ (N : ℝ) * δ := by have hlt := (div_lt_iff₀ hδ).mp hN; linarith
  obtain ⟨ρ_big, hρ_big⟩ := exists_meanFieldSol_on_nat_mul hψ hsc hδ hcontr ρ₀ N
  refine ⟨WT.restrPush hTN ρ_big, isMeanFieldSol_restrPush hT hTN hρ_big, fun ρ₁ hρ₁ ↦ ?_⟩
  let ρ₂ := WT.restrPush hTN ρ_big
  have hρ₂ : IsMeanFieldSol hψ hsc hT ρ₀ ρ₂ := isMeanFieldSol_restrPush hT hTN hρ_big
  let tk : ℕ → ℝ := fun k ↦ min ((k : ℝ) * δ) T
  have hstep : ∀ k : ℕ, WT.restrPush (min_le_right ((k : ℝ) * δ) T) ρ₁ =
      WT.restrPush (min_le_right ((k : ℝ) * δ) T) ρ₂ := by
    intro k
    induction k with
    | zero =>
        have ht0 : min ((0 : ℕ) * δ) T = 0 := by simp [hT]
        exact restrPush_eq_of_eq hT (min_le_right _ _) ht0.symm ρ₁ ρ₂
          (hρ₁.restrPush_eq.trans hρ₂.restrPush_eq.symm)
    | succ k ih =>
        have hkk : tk k ≤ tk (k + 1) := min_le_min_right T (by push_cast; linarith [hδ.le])
        have htk0 : 0 ≤ tk k := le_min (by positivity) hT
        have htk1_0 : 0 ≤ tk (k + 1) := le_min (by positivity) hT
        have htk1_T : tk (k + 1) ≤ T := min_le_right _ _
        let σ₁ : WT s (tk (k + 1)) d := WT.restrPush htk1_T ρ₁
        let σ₂ : WT s (tk (k + 1)) d := WT.restrPush htk1_T ρ₂
        have hσ₁ := isMeanFieldSol_restrPush htk1_0 htk1_T hρ₁
        have hσ₂ := isMeanFieldSol_restrPush htk1_0 htk1_T hρ₂
        have heq_prev : WT.restrPush hkk σ₁ = WT.restrPush hkk σ₂ := by
          simpa only [σ₁, σ₂, WT.restrPush_comp hkk htk1_T] using ih
        have hdist_le : dist σ₁ σ₂ ≤ zGronwallRate c s Lψ (tk (k + 1) - tk k) * dist σ₁ σ₂ := by
          have hc :=
            dist_charPush_left_le_of_restrPush_eq hψ hsc htk1_0 htk0 hkk σ₁ σ₂ heq_prev ρ₀
          rwa [hσ₁.charPush_eq, hσ₂.charPush_eq] at hc
        have hdiff_le : tk (k + 1) - tk k ≤ δ := by
          dsimp only [tk]
          rcases le_total ((k : ℝ) * δ) T with hle1 | hle1
          · rw [min_eq_left hle1]
            have hle2 : min (((k + 1 : ℕ) : ℝ) * δ) T ≤ ((k + 1 : ℕ) : ℝ) * δ := min_le_left _ _
            simp only [Nat.cast_add, Nat.cast_one] at hle2 ⊢; linarith
          · have hle2 : T ≤ ((k + 1 : ℕ) : ℝ) * δ :=
              hle1.trans (by push_cast; linarith [hδ.le])
            rw [min_eq_right hle1, min_eq_right hle2, sub_self]; exact hδ.le
        have hrate_le : zGronwallRate c s Lψ (tk (k + 1) - tk k) ≤ 1 / 2 :=
          (zGronwallRate_mono hs0 hsc hψ.nonneg_lip (sub_nonneg.mpr hkk) hdiff_le).trans hcontr
        have hhalf : dist σ₁ σ₂ ≤ (1 / 2) * dist σ₁ σ₂ :=
          hdist_le.trans (mul_le_mul_of_nonneg_right hrate_le dist_nonneg)
        exact eq_of_dist_eq_zero (le_antisymm (by linarith [dist_nonneg (x := σ₁) (y := σ₂)])
          dist_nonneg)
  have hN_eq : min ((N : ℝ) * δ) T = T := min_eq_right hTN
  have hres := restrPush_eq_of_eq (min_le_right ((N : ℝ) * δ) T) le_rfl hN_eq ρ₁ ρ₂ (hstep N)
  simpa only [WT.restrPush_refl] using hres

/-- Canonical global mean-field measure solution `meanFieldSol hψ hsc hT ρ₀ : WT s T d`. -/
noncomputable def meanFieldSol {ψ : ℝ → ℝ} {Lψ s T c : ℝ} {d : ℕ}
    (hψ : IsInfluenceFn ψ Lψ) (hsc : s < c) (hT : 0 ≤ T) (ρ₀ : WT s 0 d) : WT s T d :=
  (existsUnique_meanFieldSol hψ hsc hT ρ₀).exists.choose

/-- `meanFieldSol hψ hsc hT ρ₀` satisfies `IsMeanFieldSol hψ hsc hT ρ₀`. -/
lemma isMeanFieldSol_meanFieldSol {ψ : ℝ → ℝ} {Lψ s T c : ℝ} {d : ℕ}
    (hψ : IsInfluenceFn ψ Lψ) (hsc : s < c) (hT : 0 ≤ T) (ρ₀ : WT s 0 d) :
    IsMeanFieldSol hψ hsc hT ρ₀ (meanFieldSol hψ hsc hT ρ₀) :=
  (existsUnique_meanFieldSol hψ hsc hT ρ₀).exists.choose_spec

/-- Initial-datum restriction of `meanFieldSol hψ hsc hT ρ₀` recovers `ρ₀`. -/
@[simp]
lemma restrPush_meanFieldSol_init {ψ : ℝ → ℝ} {Lψ s T c : ℝ} {d : ℕ}
    (hψ : IsInfluenceFn ψ Lψ) (hsc : s < c) (hT : 0 ≤ T) (ρ₀ : WT s 0 d) :
    WT.restrPush hT (meanFieldSol hψ hsc hT ρ₀) = ρ₀ :=
  (isMeanFieldSol_meanFieldSol hψ hsc hT ρ₀).restrPush_eq

/-- Fixed-point property `charPush hψ hsc hT (meanFieldSol ...) ρ₀ = meanFieldSol ...`. -/
@[simp]
lemma charPush_meanFieldSol {ψ : ℝ → ℝ} {Lψ s T c : ℝ} {d : ℕ}
    (hψ : IsInfluenceFn ψ Lψ) (hsc : s < c) (hT : 0 ≤ T) (ρ₀ : WT s 0 d) :
    charPush hψ hsc hT (meanFieldSol hψ hsc hT ρ₀) ρ₀ = meanFieldSol hψ hsc hT ρ₀ :=
  (isMeanFieldSol_meanFieldSol hψ hsc hT ρ₀).charPush_eq

/-- Uniqueness characterization of `meanFieldSol`. -/
lemma eq_meanFieldSol_of_isMeanFieldSol {ψ : ℝ → ℝ} {Lψ s T c : ℝ} {d : ℕ}
    (hψ : IsInfluenceFn ψ Lψ) (hsc : s < c) (hT : 0 ≤ T) (ρ₀ : WT s 0 d)
    {ρ : WT s T d} (hρ : IsMeanFieldSol hψ hsc hT ρ₀ ρ) :
    ρ = meanFieldSol hψ hsc hT ρ₀ :=
  (existsUnique_meanFieldSol hψ hsc hT ρ₀).unique hρ
    (isMeanFieldSol_meanFieldSol hψ hsc hT ρ₀)

/-- Time-consistency of `meanFieldSol`: restricting the solution on `[0, T]` to `[0, t]` yields
the solution on `[0, t]`. -/
theorem restrPush_meanFieldSol {ψ : ℝ → ℝ} {Lψ s T c t : ℝ} {d : ℕ}
    (hψ : IsInfluenceFn ψ Lψ) (hsc : s < c) (hT : 0 ≤ T)
    (ht0 : 0 ≤ t) (ht : t ≤ T) (ρ₀ : WT s 0 d) :
    WT.restrPush ht (meanFieldSol hψ hsc hT ρ₀) = meanFieldSol hψ hsc ht0 ρ₀ :=
  eq_meanFieldSol_of_isMeanFieldSol hψ hsc ht0 ρ₀
    (isMeanFieldSol_restrPush ht0 ht (isMeanFieldSol_meanFieldSol hψ hsc hT ρ₀))

end GlobalWellPosedness

end Papers.arxiv_2112_12806
