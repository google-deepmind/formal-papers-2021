module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianxiong Wang, Mihai-Alin Badiu, Gaojie
   Chen, Justin P. Coon, "Performance Analysis of IOS-Assisted NOMA System with Channel
   Correlation and Phase Errors", arXiv:2112.11512 (v2), https://arxiv.org/abs/2112.11512.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_11512.ChannelHardening
public import Papers.arxiv_2112_11512.LargeArrayRates

/-!
# Large-Array Asymptotic Equivalence Analysis for NOMA and OMA Rates

Formalization under standard Lean axioms of the asymptotic equivalence theory for IOS-assisted
NOMA and OMA achievable rates, Jensen upper bounds, and deterministic channel-hardening
approximations of Wang, Badiu, Chen, and Coon (`arXiv:2112.11512v2`).

## Source correspondence & errata
* `irs.tex`: Section IV-B Remark 5 (`\label{remm55}`, Eq. (52));
  Section IV-C Propositions 4–6 (`\label{prop4}`,
  Eq. (59)–(62)) and Remarks 6–8; Appendix E–F (Eq. (E.1)–(E.3), (F.1)–(F.3)).
* Source discrepancies: See `UniformPhaseRateEquivalence.lean` and `README.md` (`##
  Formalization Notes`)
  for Remark 6 ($\epsilon_t = 0$).
-/

public section
noncomputable section

open MeasureTheory ProbabilityTheory Real Filter Set
open scoped Topology Matrix ENNReal

namespace Papers.arxiv_2112_11512

/-! ### Asymptotic Equivalence Relations and Logarithmic Stability -/

/-- Filter-general ratio asymptotic equivalence $f \sim_F g$: $\lim_F f(k) / g(k) = 1$. -/
def AsymptoticallyEquivalentAlong {ι : Type*} (F : Filter ι) (f g : ι → ℝ) : Prop :=
  Tendsto (fun k ↦ f k / g k) F (nhds 1)
/-- Unfolds `AsymptoticallyEquivalentAlong`. -/
@[grind =] theorem AsymptoticallyEquivalentAlong_def {ι : Type*} (F : Filter ι) (f g : ι → ℝ) :
  AsymptoticallyEquivalentAlong F f g ↔ Tendsto (fun k ↦ f k / g k) F (nhds 1) := Iff.rfl
/-- Simp characterization of `AsymptoticallyEquivalentAlong` as ratio convergence to $1$. -/
@[simp] theorem AsymptoticallyEquivalentAlong_iff {ι : Type*} (F : Filter ι) (f g : ι → ℝ) :
  AsymptoticallyEquivalentAlong F f g ↔ Tendsto (fun k ↦ f k / g k) F (nhds 1) := Iff.rfl
/-- Sequential asymptotic equivalence $f(N) \sim g(N)$: $\lim_{N \to \infty} f(N) / g(N) = 1$. -/
def AsymptoticallyEquivalent (f g : ℕ → ℝ) : Prop :=
  Tendsto (fun N : ℕ ↦ f N / g N) atTop (nhds 1)
/-- Unfolds `AsymptoticallyEquivalent`. -/
@[grind =] theorem AsymptoticallyEquivalent_def (f g : ℕ → ℝ) : AsymptoticallyEquivalent f g ↔
  Tendsto (fun N : ℕ ↦ f N / g N) atTop (nhds 1) := Iff.rfl
/-- Equivalence between `AsymptoticallyEquivalent` and `AsymptoticallyEquivalentAlong atTop`. -/
theorem AsymptoticallyEquivalent_eq_along (f g : ℕ → ℝ) : AsymptoticallyEquivalent f g ↔
  AsymptoticallyEquivalentAlong atTop f g := Iff.rfl
/-- Simp characterization of `AsymptoticallyEquivalent` as ratio convergence to $1$. -/
@[simp] theorem AsymptoticallyEquivalent_iff (f g : ℕ → ℝ) : AsymptoticallyEquivalent f g ↔
  Tendsto (fun N : ℕ ↦ f N / g N) atTop (nhds 1) := Iff.rfl
/-- Reflexivity of `AsymptoticallyEquivalentAlong` for eventually nonzero functions. -/
theorem AsymptoticallyEquivalentAlong.refl {ι : Type*} {F : Filter ι} {f : ι → ℝ} (hf : ∀ᶠ k in F,
  f k ≠ 0) : AsymptoticallyEquivalentAlong F f f :=
  tendsto_const_nhds.congr' (hf.mono fun _ hk ↦ (div_self hk).symm)
/-- Symmetry of `AsymptoticallyEquivalentAlong`. -/
theorem AsymptoticallyEquivalentAlong.symm {ι : Type*} {F : Filter ι} {f g : ι → ℝ} (h :
  AsymptoticallyEquivalentAlong F f g) : AsymptoticallyEquivalentAlong F g f := by
  have hi := h.inv₀ one_ne_zero; rw [inv_one] at hi; exact hi.congr fun k ↦ inv_div (f k) (g k)
/-- Transitivity of `AsymptoticallyEquivalentAlong`. -/
theorem AsymptoticallyEquivalentAlong.trans {ι : Type*} {F : Filter ι} {f g h : ι → ℝ} (hfg :
  AsymptoticallyEquivalentAlong F f g) (hgh : AsymptoticallyEquivalentAlong F g h) :
  AsymptoticallyEquivalentAlong F f h := by
  have hm := hfg.mul hgh; rw [mul_one] at hm
  exact hm.congr' (hfg.eventually (eventually_ne_nhds one_ne_zero) |>.mono fun k hk ↦
    div_mul_div_cancel₀ fun h0 ↦ by simp [h0] at hk)
/-- Two functions converging along $F$ to a common nonzero limit $L \ne 0$ satisfy `~_F`. -/
theorem AsymptoticallyEquivalentAlong.of_tendsto_ne_zero {ι : Type*} {F : Filter ι} {f g : ι → ℝ}
  {L : ℝ} (hL : L ≠ 0) (hf : Tendsto f F (nhds L)) (hg : Tendsto g F (nhds L)) :
  AsymptoticallyEquivalentAlong F f g := by
  have h := hf.div hg hL; rwa [div_self hL] at h
/-- Pointwise congruence for `AsymptoticallyEquivalentAlong`. -/
theorem AsymptoticallyEquivalentAlong.congr {ι : Type*} {F : Filter ι} {f₁ f₂ g₁ g₂ : ι → ℝ} (h :
  AsymptoticallyEquivalentAlong F f₁ g₁) (hf : ∀ k, f₁ k = f₂ k) (hg : ∀ k, g₁ k = g₂ k) :
  AsymptoticallyEquivalentAlong F f₂ g₂ := Tendsto.congr (fun k ↦ by rw [hf k, hg k]) h
/-- Eventual congruence for `AsymptoticallyEquivalentAlong`. -/
theorem AsymptoticallyEquivalentAlong.congr' {ι : Type*} {F : Filter ι} {f₁ f₂ g₁ g₂ : ι → ℝ} (h :
  AsymptoticallyEquivalentAlong F f₁ g₁) (hf : f₁ =ᶠ[F] f₂) (hg : g₁ =ᶠ[F] g₂) :
  AsymptoticallyEquivalentAlong F f₂ g₂ :=
  Tendsto.congr' (by filter_upwards [hf, hg] with k hfk hgk; rw [hfk, hgk]) h
/-- Nonzero scalar multiplication preserves `AsymptoticallyEquivalentAlong`. -/
theorem AsymptoticallyEquivalentAlong.const_mul {ι : Type*} {F : Filter ι} {f g : ι → ℝ} {c : ℝ}
  (hc : c ≠ 0) (h : AsymptoticallyEquivalentAlong F f g) : AsymptoticallyEquivalentAlong F (fun k
  ↦ c * f k) (fun k ↦ c * g k) :=
  Tendsto.congr (fun k ↦ (mul_div_mul_left (f k) (g k) hc).symm) h
/-- Bridge from `AsymptoticallyEquivalentAlong` to `Asymptotics.IsEquivalent`. -/
theorem AsymptoticallyEquivalentAlong.isEquivalent {ι : Type*} {F : Filter ι} {f g : ι → ℝ} (h :
  AsymptoticallyEquivalentAlong F f g) : Asymptotics.IsEquivalent F f g :=
  Asymptotics.isEquivalent_of_tendsto_one h
/-- Reflexivity of `AsymptoticallyEquivalent` for eventually nonzero sequences. -/
theorem AsymptoticallyEquivalent.refl {f : ℕ → ℝ} (hf : ∀ᶠ N in atTop, f N ≠ 0) :
  AsymptoticallyEquivalent f f := AsymptoticallyEquivalentAlong.refl hf
/-- Symmetry of `AsymptoticallyEquivalent`. -/
theorem AsymptoticallyEquivalent.symm {f g : ℕ → ℝ} (h : AsymptoticallyEquivalent f g) :
  AsymptoticallyEquivalent g f := AsymptoticallyEquivalentAlong.symm h
/-- Transitivity of `AsymptoticallyEquivalent`. -/
theorem AsymptoticallyEquivalent.trans {f g h : ℕ → ℝ} (hfg : AsymptoticallyEquivalent f g) (hgh :
  AsymptoticallyEquivalent g h) : AsymptoticallyEquivalent f h :=
  AsymptoticallyEquivalentAlong.trans hfg hgh
/-- Two sequences converging to a common nonzero limit $L \ne 0$ are asymptotically equivalent. -/
theorem AsymptoticallyEquivalent.of_tendsto_ne_zero {f g : ℕ → ℝ} {L : ℝ} (hL : L ≠ 0) (hf :
  Tendsto f atTop (nhds L)) (hg : Tendsto g atTop (nhds L)) : AsymptoticallyEquivalent f g :=
  AsymptoticallyEquivalentAlong.of_tendsto_ne_zero hL hf hg
/-- Pointwise congruence for `AsymptoticallyEquivalent`. -/
theorem AsymptoticallyEquivalent.congr {f₁ f₂ g₁ g₂ : ℕ → ℝ} (h : AsymptoticallyEquivalent f₁ g₁)
  (hf : ∀ N, f₁ N = f₂ N) (hg : ∀ N, g₁ N = g₂ N) : AsymptoticallyEquivalent f₂ g₂ :=
  AsymptoticallyEquivalentAlong.congr h hf hg
/-- Eventual congruence for `AsymptoticallyEquivalent`. -/
theorem AsymptoticallyEquivalent.congr' {f₁ f₂ g₁ g₂ : ℕ → ℝ} (h : AsymptoticallyEquivalent f₁ g₁)
  (hf : f₁ =ᶠ[atTop] f₂) (hg : g₁ =ᶠ[atTop] g₂) : AsymptoticallyEquivalent f₂ g₂ :=
  AsymptoticallyEquivalentAlong.congr' h hf hg
/-- Nonzero scalar multiplication preserves `AsymptoticallyEquivalent`. -/
theorem AsymptoticallyEquivalent.const_mul {f g : ℕ → ℝ} {c : ℝ} (hc : c ≠ 0) (h :
  AsymptoticallyEquivalent f g) : AsymptoticallyEquivalent (fun N ↦ c * f N) (fun N ↦ c * g N) :=
  AsymptoticallyEquivalentAlong.const_mul hc h
/-- Bridge from `AsymptoticallyEquivalent` to `Asymptotics.IsEquivalent`. -/
theorem AsymptoticallyEquivalent.isEquivalent {f g : ℕ → ℝ} (h : AsymptoticallyEquivalent f g) :
  Asymptotics.IsEquivalent atTop f g := AsymptoticallyEquivalentAlong.isEquivalent h
/-- If $B_k \to \infty$ and $A_k / B_k \to c > 0$ along $F$, $\log_2 A_k \sim_F \log_2 B_k$. -/
theorem asymp_logb_of_tendsto_div_pos_along {ι : Type*} {F : Filter ι} {A B : ι → ℝ} {c : ℝ} (hc :
  0 < c) (hB : Tendsto B F atTop) (hAB : Tendsto (fun k ↦ A k / B k) F (nhds c)) :
  AsymptoticallyEquivalentAlong F (fun k ↦ Real.logb 2 (A k)) (fun k ↦ Real.logb 2 (B k)) := by
  have hl := (tendsto_const_nhds (x := (1 : ℝ))).add (((Real.continuousAt_log
    hc.ne').tendsto.comp hAB).mul ((tendsto_inv_atTop_zero (𝕜 := ℝ)).comp
    (Real.tendsto_log_atTop.comp hB)))
  rw [mul_zero, add_zero] at hl
  refine hl.congr' ((hB.eventually_gt_atTop 1).and (hAB.eventually (eventually_gt_nhds hc))
    |>.mono fun k ⟨hb, ha⟩ ↦ ?_)
  have hB0 : 0 < B k := zero_lt_one.trans hb
  have hA0 : 0 < A k := by have := mul_pos ha hB0; rwa [div_mul_cancel₀ _ hB0.ne'] at this
  have _ := (Real.log_pos hb).ne'; have _ := (Real.log_pos one_lt_two).ne'
  dsimp only [Function.comp_apply]; simp only [Real.logb]; rw [Real.log_div hA0.ne' hB0.ne']
  field_simp; ring
/-- If $B_N \to \infty$ and $A_N / B_N \to c > 0$, then $\log_2(A_N) \sim \log_2(B_N)$. -/
theorem asymp_logb_of_tendsto_div_pos {A B : ℕ → ℝ} {c : ℝ} (hc : 0 < c) (hB : Tendsto B atTop
  atTop) (hAB : Tendsto (fun N : ℕ ↦ A N / B N) atTop (nhds c)) : AsymptoticallyEquivalent (fun N
  ↦ Real.logb 2 (A N)) (fun N ↦ Real.logb 2 (B N)) :=
  asymp_logb_of_tendsto_div_pos_along hc hB hAB
/-- If $B_k \to \infty$ and $A_k \sim_F B_k$, then $\log_2(1 + A_k) \sim_F \log_2(1 + B_k)$. -/
theorem asymp_logb_one_add_of_asymp_along {ι : Type*} {F : Filter ι} {A B : ι → ℝ} (hB : Tendsto B
  F atTop) (hAB : AsymptoticallyEquivalentAlong F A B) : AsymptoticallyEquivalentAlong F (fun k ↦
  Real.logb 2 (1 + A k)) (fun k ↦ Real.logb 2 (1 + B k)) := by
  have hi : Tendsto (fun k ↦ (B k)⁻¹) F (nhds 0) := (tendsto_inv_atTop_zero (𝕜 := ℝ)).comp hB
  have hl := (hi.add hAB).div (hi.add (tendsto_const_nhds (x := (1 : ℝ)))) (by norm_num)
  rw [zero_add, div_one] at hl
  refine asymp_logb_of_tendsto_div_pos_along zero_lt_one (tendsto_atTop_add_const_left _ 1 hB)
    (hl.congr' (hB.eventually_gt_atTop 0 |>.mono fun k hBk ↦ by
      have : B k ≠ 0 := hBk.ne'; dsimp only [Pi.div_apply]; field_simp))
/-- If $B_N \to \infty$ and $A_N \sim B_N$, then $\log_2(1 + A_N) \sim \log_2(1 + B_N)$. -/
theorem asymp_logb_one_add_of_asymp {A B : ℕ → ℝ} (hB : Tendsto B atTop atTop) (hAB :
  AsymptoticallyEquivalent A B) : AsymptoticallyEquivalent (fun N ↦ Real.logb 2 (1 + A N)) (fun N
  ↦ Real.logb 2 (1 + B N)) := asymp_logb_one_add_of_asymp_along hB hAB
/-- Bit-gain asymptotic equivalence $R_b(N) \sim f(b)$ as $N \to \infty$ for $b > 0$. -/
theorem remark5_quantBitGain_asymp_limit {gamma_0 q_t eta_t α b : ℝ} (hg0 : 0 < gamma_0) (hqt :
  q_t ≠ 0) (het : 0 < eta_t) (hα : α ≠ 0) (hb : 0 < b) : AsymptoticallyEquivalent (fun N ↦
  quantBitGain N gamma_0 q_t eta_t α b) (fun _ ↦ quantBitLimitF b) :=
  tendsto_quantBitGain_div_quantBitLimitF hg0 hqt het hα hb

/-! ### Second-Moment Decomposition and Upper-Bound vs Large-Array Equivalence -/

/-- Second-moment identity $\mathbb{E}[A^2+B^2] = \mathbb{E}[A]^2+\mathrm{Var}[A] +
  \mathbb{E}[B]^2+\mathrm{Var}[B]$. -/
theorem appendixE_second_moment_add_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {A B : Ω → ℝ} (hA : Integrable A μ) (hA2 : Integrable (fun ω ↦ A ω ^ 2)
  μ) (hB : Integrable B μ) (hB2 : Integrable (fun ω ↦ B ω ^ 2) μ) : ∫ ω, (A ω ^ 2 + B ω ^ 2) ∂μ =
  (∫ ω, A ω ∂μ) ^ 2 + (∫ ω, (A ω - ∫ ω', A ω' ∂μ) ^ 2 ∂μ) + (∫ ω, B ω ∂μ) ^ 2 + (∫ ω, (B ω - ∫ ω',
  B ω' ∂μ) ^ 2 ∂μ) := by
  have hv (X : Ω → ℝ) (hX : Integrable X μ) (hX2 : Integrable (fun ω ↦ X ω ^ 2) μ) :
      ∫ ω, X ω ^ 2 ∂μ = (∫ ω, X ω ∂μ) ^ 2 + ∫ ω, (X ω - ∫ ω', X ω' ∂μ) ^ 2 ∂μ := by
    set m := ∫ ω', X ω' ∂μ
    have h1 := integral_add (hX2.sub (hX.const_mul (2 * m))) (integrable_const (m ^ 2))
    have h2 := integral_sub hX2 (hX.const_mul (2 * m))
    rw [show (fun ω ↦ (X ω - m) ^ 2) = fun ω ↦ (X ω ^ 2 - 2 * m * X ω) + m ^ 2 by ext; ring]
    dsimp only [Pi.add_apply, Pi.sub_apply] at h1 h2
    linarith [integral_const_mul (μ := μ) (2 * m) X,
      (by simp [Measure.real_def] : ∫ _ : Ω, m ^ 2 ∂μ = m ^ 2)]
  rw [integral_add hA2 hB2, hv A hA hA2, hv B hB hB2]; ring
/-- Filter equivalence $\mathbb{E}[H_u] \sim_F \frac{\pi^2}{16} N(k)^2 \epsilon_u^2$. -/
theorem appendixE_expectedCompositeGain_asymp_hardenedGain_along {ι : Type*} {F : Filter ι} {N : ι
  → ℕ} (hN : Tendsto N F atTop) {R_bar : ∀ k, Matrix (Fin (N k)) (Fin (N k)) ℝ} (htrace : Tendsto
  (fun k ↦ (1 / (N k : ℝ) ^ 2) * (R_bar k * R_bar k).trace) F (nhds (Real.pi ^ 2 / 16))) {ε_u : ℝ}
  (hε : ε_u ≠ 0) : AsymptoticallyEquivalentAlong F (fun k ↦ expectedCompositeGain (R_bar k) ε_u)
  (fun k ↦ hardenedGain (N k) ε_u) := by
  have h2 := (prop3_expectedCompositeGain_div_sq_tendsto_filter hN htrace ε_u).div_const
    ((Real.pi ^ 2 / 16) * ε_u ^ 2)
  rw [div_self (by positivity)] at h2
  refine h2.congr' (hN.eventually_gt_atTop 0 |>.mono fun k hk ↦ ?_)
  have : (N k : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr hk.ne')
  dsimp only; rw [hardenedGain_def]; field_simp
/-- Sequential equivalence $\mathbb{E}[H_u] \sim \frac{\pi^2}{16} N^2 \epsilon_u^2$. -/
theorem appendixE_expectedCompositeGain_asymp_hardenedGain {R_bar : ∀ N : ℕ, Matrix (Fin N) (Fin
  N) ℝ} (htrace : Tendsto (fun N : ℕ ↦ (1 / (N : ℝ) ^ 2) * (R_bar N * R_bar N).trace) atTop (nhds
  (Real.pi ^ 2 / 16))) {ε_u : ℝ} (hε : ε_u ≠ 0) : AsymptoticallyEquivalent (fun N ↦
  expectedCompositeGain (R_bar N) ε_u) (fun N ↦ hardenedGain N ε_u) :=
  appendixE_expectedCompositeGain_asymp_hardenedGain_along tendsto_id htrace hε
/-- Planar equivalence $\mathbb{E}[H_u] \sim_F \frac{\pi^2}{16} N(k)^2 \epsilon_u^2$. -/
theorem appendixE_planar_expectedCompositeGain_asymp_hardenedGain {ι : Type*} {F : Filter ι} {N_h
  N : ι → ℕ} {l w l_0 lam : ℝ} (hl : 0 < l) (hw : 0 < w) (hlam : 0 < lam) (hN : Tendsto N F atTop)
  {ε_u : ℝ} (hε : ε_u ≠ 0) : AsymptoticallyEquivalentAlong F (fun k ↦ expectedCompositeGain
  (envelopeCorrMatrix (spatialCorrMatrix (N_h k) l w l_0 lam (N k))) ε_u) (fun k ↦ hardenedGain (N
  k) ε_u) :=
  appendixE_expectedCompositeGain_asymp_hardenedGain_along hN
    (tendsto_trace_sq_envelopeCorrMatrix_planar hl hw hlam hN) hε
/-- Filter-general equivalence $R_t^*(N(k)) \sim_F R_t^+(N(k))$ for $\epsilon_t \ne 0$. -/
theorem prop4_rateTUpperBound_asymp_rateTLargeArray_along {ι : Type*} {F : Filter ι} {N : ι → ℕ}
  (hN : Tendsto N F atTop) {R_bar : ∀ k, Matrix (Fin (N k)) (Fin (N k)) ℝ} (htrace : Tendsto (fun
  k ↦ (1 / (N k : ℝ) ^ 2) * (R_bar k * R_bar k).trace) F (nhds (Real.pi ^ 2 / 16))) {gamma_0 q_t
  eta_t α ε_t : ℝ} (hg0 : 0 < gamma_0) (hqt : q_t ≠ 0) (het : 0 < eta_t) (hα : α ≠ 0) (hεt : ε_t ≠
  0) : AsymptoticallyEquivalentAlong F (fun k ↦ rateTUpperBound gamma_0 q_t eta_t α ε_t (R_bar k))
  (fun k ↦ rateTLargeArray (N k) gamma_0 q_t eta_t α ε_t) := by
  set c := gamma_0 * q_t ^ 2 * eta_t * α ^ 2
  have hB : Tendsto (fun k ↦ c * hardenedGain (N k) ε_t) F atTop := (Tendsto.const_mul_atTop
    (by dsimp [c]; positivity : 0 < c * ((Real.pi ^ 2 / 16) * ε_t ^ 2))
    ((tendsto_pow_atTop two_ne_zero).comp (tendsto_natCast_atTop_atTop.comp hN))).congr
    fun k ↦ by dsimp only [Function.comp_apply]; rw [hardenedGain_def]; ring
  refine (asymp_logb_one_add_of_asymp_along hB
    ((appendixE_expectedCompositeGain_asymp_hardenedGain_along hN htrace hεt).const_mul (by
      dsimp [c]; positivity))).congr (fun k ↦ by rw [rateTUpperBound_def]) fun k ↦ by
    rw [rateTLargeArray_def, hardenedGain_def]; congr 2; dsimp [c]; ring
/-- Sequential asymptotic equivalence $R_t^*(N) \sim R_t^+(N)$ for $\epsilon_t \ne 0$. -/
theorem prop4_rateTUpperBound_asymp_rateTLargeArray {R_bar : ∀ N : ℕ, Matrix (Fin N) (Fin N) ℝ}
  (htrace : Tendsto (fun N : ℕ ↦ (1 / (N : ℝ) ^ 2) * (R_bar N * R_bar N).trace) atTop (nhds
  (Real.pi ^ 2 / 16))) {gamma_0 q_t eta_t α ε_t : ℝ} (hg0 : 0 < gamma_0) (hqt : q_t ≠ 0) (het : 0
  < eta_t) (hα : α ≠ 0) (hεt : ε_t ≠ 0) : AsymptoticallyEquivalent (fun N ↦ rateTUpperBound
  gamma_0 q_t eta_t α ε_t (R_bar N)) (fun N ↦ rateTLargeArray N gamma_0 q_t eta_t α ε_t) :=
  prop4_rateTUpperBound_asymp_rateTLargeArray_along tendsto_id htrace hg0 hqt het hα hεt
/-- Planar IOS equivalence $R_t^*(N(k)) \sim_F R_t^+(N(k))$ as $N(k) \to \infty$. -/
theorem prop4_planar_rateTUpperBound_asymp_rateTLargeArray {ι : Type*} {F : Filter ι} {N_h N : ι →
  ℕ} {l w l_0 lam gamma_0 q_t eta_t α ε_t : ℝ} (hl : 0 < l) (hw : 0 < w) (hlam : 0 < lam) (hN :
  Tendsto N F atTop) (hg0 : 0 < gamma_0) (hqt : q_t ≠ 0) (het : 0 < eta_t) (hα : α ≠ 0) (hεt : ε_t
  ≠ 0) : AsymptoticallyEquivalentAlong F (fun k ↦ rateTUpperBound gamma_0 q_t eta_t α ε_t
  (envelopeCorrMatrix (spatialCorrMatrix (N_h k) l w l_0 lam (N k)))) (fun k ↦ rateTLargeArray (N
  k) gamma_0 q_t eta_t α ε_t) :=
  prop4_rateTUpperBound_asymp_rateTLargeArray_along hN
    (tendsto_trace_sq_envelopeCorrMatrix_planar hl hw hlam hN) hg0 hqt het hα hεt
/-- Fixed-width spatial IOS equivalence $R_t^*(N) \sim R_t^+(N)$ as $N \to \infty$. -/
theorem prop4_spatial_rateTUpperBound_asymp_rateTLargeArray {N_h : ℕ} {l w l_0 lam gamma_0 q_t
  eta_t α ε_t : ℝ} (hl : 0 < l) (hw : 0 < w) (hlam : 0 < lam) (hg0 : 0 < gamma_0) (hqt : q_t ≠ 0)
  (het : 0 < eta_t) (hα : α ≠ 0) (hεt : ε_t ≠ 0) : AsymptoticallyEquivalent (fun N ↦
  rateTUpperBound gamma_0 q_t eta_t α ε_t (envelopeCorrMatrix (spatialCorrMatrix N_h l w l_0 lam
  N))) (fun N ↦ rateTLargeArray N gamma_0 q_t eta_t α ε_t) :=
  prop4_planar_rateTUpperBound_asymp_rateTLargeArray (N_h := fun _ ↦ N_h) hl hw hlam tendsto_id
    hg0 hqt het hα hεt

private theorem tendsto_logb_one_add_div_add_zero {ι : Type*} {F : Filter ι} {d : ι → ℝ} {q_t q_r
  : ℝ} (hqt : q_t ≠ 0) (hd : Tendsto d F (nhds 0)) : Tendsto (fun k ↦ Real.logb 2 (1 + q_r ^ 2 /
  (q_t ^ 2 + d k))) F (nhds (Real.logb 2 (1 + q_r ^ 2 / q_t ^ 2))) :=
  ((((Real.continuousAt_log (by positivity : 1 + q_r ^ 2 / q_t ^ 2 ≠ 0)).tendsto.comp
    ((tendsto_const_nhds (x := (1 : ℝ))).add ((tendsto_const_nhds (x := q_r ^ 2)).div
      (by simpa using (tendsto_const_nhds (x := q_t ^ 2)).add hd)
      (pow_ne_zero 2 hqt)))).div_const (Real.log 2))).congr fun _ ↦ rfl

/-- Filter-general limit $R_r^*(N(k)) \to \log_2(1 + q_r^2 / q_t^2)$ as $N(k) \to \infty$. -/
theorem remark7_rateRUpperBound_tendsto_along {ι : Type*} {F : Filter ι} {N : ι → ℕ} (hN : Tendsto
  N F atTop) {R_bar : ∀ k, Matrix (Fin (N k)) (Fin (N k)) ℝ} (htrace : Tendsto (fun k ↦ (1 / (N k
  : ℝ) ^ 2) * (R_bar k * R_bar k).trace) F (nhds (Real.pi ^ 2 / 16))) {gamma_0 q_t q_r eta_t eta_r
  α β ε_t ε_r : ℝ} (hg0 : 0 < gamma_0) (hqt : q_t ≠ 0) (het : 0 < eta_t) (her : 0 < eta_r) (hα : α
  ≠ 0) (hβ : β ≠ 0) (hεt : ε_t ≠ 0) (hεr : ε_r ≠ 0) : Tendsto (fun k ↦ rateRUpperBound gamma_0 q_t
  q_r eta_t eta_r α β ε_t ε_r (R_bar k)) F (nhds (Real.logb 2 (1 + q_r ^ 2 / q_t ^ 2))) := by
  have hb (eta_u coeff_u ε_u : ℝ) (heu : 0 < eta_u) (hcu : coeff_u ≠ 0) (hεu : ε_u ≠ 0) :
      Tendsto (fun k ↦ Real.logb 2 (1 + q_r ^ 2 / (q_t ^ 2 + (rateREffGain gamma_0 eta_u coeff_u
        ε_u (R_bar k))⁻¹))) F (nhds (Real.logb 2 (1 + q_r ^ 2 / q_t ^ 2))) := by
    have h1 := ((((tendsto_inv_atTop_zero (𝕜 := ℝ)).comp (tendsto_natCast_atTop_atTop.comp
      hN)).pow 2).const_mul (gamma_0 * eta_u * coeff_u ^ 2)⁻¹).mul
      ((prop3_expectedCompositeGain_div_sq_tendsto_filter hN htrace ε_u).inv₀ (by positivity))
    rw [zero_pow two_ne_zero, mul_zero, zero_mul] at h1
    refine tendsto_logb_one_add_div_add_zero hqt (h1.congr' (hN.eventually_gt_atTop 0 |>.mono fun
      k hk ↦ by
        have : (N k : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr hk.ne')
        dsimp only [Function.comp_apply, Pi.mul_apply, Pi.pow_apply]
        rw [rateREffGain_def, inv_pow]; field_simp))
  simpa only [min_self] using ((hb eta_t α ε_t het hα hεt).min
    (hb eta_r β ε_r her hβ hεr)).congr fun k ↦ by
      rw [rateRUpperBound_def, rateRUpperBoundFromGains_def]
/-- Limit $R_r^*(N) \to \log_2(1 + q_r^2 / q_t^2)$ as $N \to \infty$. -/
theorem remark7_rateRUpperBound_tendsto {R_bar : ∀ N : ℕ, Matrix (Fin N) (Fin N) ℝ} (htrace :
  Tendsto (fun N : ℕ ↦ (1 / (N : ℝ) ^ 2) * (R_bar N * R_bar N).trace) atTop (nhds (Real.pi ^ 2 /
  16))) {gamma_0 q_t q_r eta_t eta_r α β ε_t ε_r : ℝ} (hg0 : 0 < gamma_0) (hqt : q_t ≠ 0) (het : 0
  < eta_t) (her : 0 < eta_r) (hα : α ≠ 0) (hβ : β ≠ 0) (hεt : ε_t ≠ 0) (hεr : ε_r ≠ 0) : Tendsto
  (fun N : ℕ ↦ rateRUpperBound gamma_0 q_t q_r eta_t eta_r α β ε_t ε_r (R_bar N)) atTop (nhds
  (Real.logb 2 (1 + q_r ^ 2 / q_t ^ 2))) :=
  remark7_rateRUpperBound_tendsto_along tendsto_id htrace hg0 hqt het her hα hβ hεt hεr
/-- Filter-general limit $R_r^+(N(k)) \to \log_2(1 + q_r^2 / q_t^2)$ as $N(k) \to \infty$. -/
theorem remark7_rateRLargeArray_tendsto_along {ι : Type*} {F : Filter ι} {N : ι → ℕ} (hN : Tendsto
  N F atTop) {gamma_0 q_t q_r eta_t eta_r α β ε_t ε_r : ℝ} (hg0 : 0 < gamma_0) (hqt : q_t ≠ 0)
  (het : 0 < eta_t) (her : 0 < eta_r) (hα : α ≠ 0) (hβ : β ≠ 0) (hεt : ε_t ≠ 0) (hεr : ε_r ≠ 0) :
  Tendsto (fun k ↦ rateRLargeArray (N k) gamma_0 q_t q_r eta_t eta_r α β ε_t ε_r) F (nhds
  (Real.logb 2 (1 + q_r ^ 2 / q_t ^ 2))) := by
  have hb (c : ℝ) (hc : 0 < c) : Tendsto (fun k ↦ Real.logb 2 (1 + q_r ^ 2 / (q_t ^ 2 + 16 * (c *
      (N k : ℝ) ^ 2)⁻¹))) F (nhds (Real.logb 2 (1 + q_r ^ 2 / q_t ^ 2))) := by
    have _ := hc.ne'; have h1 := (((tendsto_inv_atTop_zero (𝕜 := ℝ)).comp
      (tendsto_natCast_atTop_atTop.comp hN)).pow 2).const_mul (16 * c⁻¹)
    rw [zero_pow two_ne_zero, mul_zero] at h1
    refine tendsto_logb_one_add_div_add_zero hqt (h1.congr fun k ↦ by
      dsimp only [Function.comp_apply, Pi.pow_apply]; rw [inv_pow, mul_inv]; ring)
  by_cases hlt : ε_t ^ 2 * eta_t * α ^ 2 < ε_r ^ 2 * eta_r * β ^ 2
  · exact (hb (Real.pi ^ 2 * gamma_0 * ε_t ^ 2 * eta_t * α ^ 2) (by positivity)).congr fun k ↦ by
      rw [rateRLargeArray_def, ite_eq_left_iff.mpr fun h ↦ (h hlt).elim]; congr 4; ring
  · exact (hb (Real.pi ^ 2 * gamma_0 * ε_r ^ 2 * eta_r * β ^ 2) (by positivity)).congr fun k ↦ by
      rw [rateRLargeArray_def, ite_eq_right_iff.mpr fun h ↦ (hlt h).elim]; congr 4; ring
/-- Limit $R_r^+(N) \to \log_2(1 + q_r^2 / q_t^2)$ as $N \to \infty$. -/
theorem remark7_rateRLargeArray_tendsto {gamma_0 q_t q_r eta_t eta_r α β ε_t ε_r : ℝ} (hg0 : 0 <
  gamma_0) (hqt : q_t ≠ 0) (het : 0 < eta_t) (her : 0 < eta_r) (hα : α ≠ 0) (hβ : β ≠ 0) (hεt :
  ε_t ≠ 0) (hεr : ε_r ≠ 0) : Tendsto (fun N : ℕ ↦ rateRLargeArray N gamma_0 q_t q_r eta_t eta_r α
  β ε_t ε_r) atTop (nhds (Real.logb 2 (1 + q_r ^ 2 / q_t ^ 2))) :=
  remark7_rateRLargeArray_tendsto_along tendsto_id hg0 hqt het her hα hβ hεt hεr
/-- Filter-general equivalence $R_r^*(N(k)) \sim_F R_r^+(N(k))$ for $\epsilon_u, q_r \ne 0$. -/
theorem prop4_rateRUpperBound_asymp_rateRLargeArray_along {ι : Type*} {F : Filter ι} {N : ι → ℕ}
  (hN : Tendsto N F atTop) {R_bar : ∀ k, Matrix (Fin (N k)) (Fin (N k)) ℝ} (htrace : Tendsto (fun
  k ↦ (1 / (N k : ℝ) ^ 2) * (R_bar k * R_bar k).trace) F (nhds (Real.pi ^ 2 / 16))) {gamma_0 q_t
  q_r eta_t eta_r α β ε_t ε_r : ℝ} (hg0 : 0 < gamma_0) (hqt : q_t ≠ 0) (hqr : q_r ≠ 0) (het : 0 <
  eta_t) (her : 0 < eta_r) (hα : α ≠ 0) (hβ : β ≠ 0) (hεt : ε_t ≠ 0) (hεr : ε_r ≠ 0) :
  AsymptoticallyEquivalentAlong F (fun k ↦ rateRUpperBound gamma_0 q_t q_r eta_t eta_r α β ε_t ε_r
  (R_bar k)) (fun k ↦ rateRLargeArray (N k) gamma_0 q_t q_r eta_t eta_r α β ε_t ε_r) :=
  AsymptoticallyEquivalentAlong.of_tendsto_ne_zero
    (Real.logb_pos one_lt_two (lt_add_of_pos_right 1 (by positivity))).ne'
    (remark7_rateRUpperBound_tendsto_along hN htrace hg0 hqt het her hα hβ hεt hεr)
    (remark7_rateRLargeArray_tendsto_along hN hg0 hqt het her hα hβ hεt hεr)
/-- Sequential equivalence $R_r^*(N) \sim R_r^+(N)$ for $\epsilon_t, \epsilon_r, q_r \ne 0$. -/
theorem prop4_rateRUpperBound_asymp_rateRLargeArray {R_bar : ∀ N : ℕ, Matrix (Fin N) (Fin N) ℝ}
  (htrace : Tendsto (fun N : ℕ ↦ (1 / (N : ℝ) ^ 2) * (R_bar N * R_bar N).trace) atTop (nhds
  (Real.pi ^ 2 / 16))) {gamma_0 q_t q_r eta_t eta_r α β ε_t ε_r : ℝ} (hg0 : 0 < gamma_0) (hqt :
  q_t ≠ 0) (hqr : q_r ≠ 0) (het : 0 < eta_t) (her : 0 < eta_r) (hα : α ≠ 0) (hβ : β ≠ 0) (hεt :
  ε_t ≠ 0) (hεr : ε_r ≠ 0) : AsymptoticallyEquivalent (fun N ↦ rateRUpperBound gamma_0 q_t q_r
  eta_t eta_r α β ε_t ε_r (R_bar N)) (fun N ↦ rateRLargeArray N gamma_0 q_t q_r eta_t eta_r α β
  ε_t ε_r) :=
  prop4_rateRUpperBound_asymp_rateRLargeArray_along tendsto_id htrace hg0 hqt hqr het her hα hβ
    hεt hεr
/-- Planar IOS equivalence $R_r^*(N(k)) \sim_F R_r^+(N(k))$ as $N(k) \to \infty$. -/
theorem prop4_planar_rateRUpperBound_asymp_rateRLargeArray {ι : Type*} {F : Filter ι} {N_h N : ι →
  ℕ} {l w l_0 lam gamma_0 q_t q_r eta_t eta_r α β ε_t ε_r : ℝ} (hl : 0 < l) (hw : 0 < w) (hlam : 0
  < lam) (hN : Tendsto N F atTop) (hg0 : 0 < gamma_0) (hqt : q_t ≠ 0) (hqr : q_r ≠ 0) (het : 0 <
  eta_t) (her : 0 < eta_r) (hα : α ≠ 0) (hβ : β ≠ 0) (hεt : ε_t ≠ 0) (hεr : ε_r ≠ 0) :
  AsymptoticallyEquivalentAlong F (fun k ↦ rateRUpperBound gamma_0 q_t q_r eta_t eta_r α β ε_t ε_r
  (envelopeCorrMatrix (spatialCorrMatrix (N_h k) l w l_0 lam (N k)))) (fun k ↦ rateRLargeArray (N
  k) gamma_0 q_t q_r eta_t eta_r α β ε_t ε_r) :=
  prop4_rateRUpperBound_asymp_rateRLargeArray_along hN
    (tendsto_trace_sq_envelopeCorrMatrix_planar hl hw hlam hN) hg0 hqt hqr het her hα hβ hεt hεr
/-- Fixed-width spatial IOS equivalence $R_r^*(N) \sim R_r^+(N)$ as $N \to \infty$. -/
theorem prop4_spatial_rateRUpperBound_asymp_rateRLargeArray {N_h : ℕ} {l w l_0 lam gamma_0 q_t q_r
  eta_t eta_r α β ε_t ε_r : ℝ} (hl : 0 < l) (hw : 0 < w) (hlam : 0 < lam) (hg0 : 0 < gamma_0) (hqt
  : q_t ≠ 0) (hqr : q_r ≠ 0) (het : 0 < eta_t) (her : 0 < eta_r) (hα : α ≠ 0) (hβ : β ≠ 0) (hεt :
  ε_t ≠ 0) (hεr : ε_r ≠ 0) : AsymptoticallyEquivalent (fun N ↦ rateRUpperBound gamma_0 q_t q_r
  eta_t eta_r α β ε_t ε_r (envelopeCorrMatrix (spatialCorrMatrix N_h l w l_0 lam N))) (fun N ↦
  rateRLargeArray N gamma_0 q_t q_r eta_t eta_r α β ε_t ε_r) :=
  prop4_planar_rateRUpperBound_asymp_rateRLargeArray (N_h := fun _ ↦ N_h) hl hw hlam tendsto_id
    hg0 hqt hqr het her hα hβ hεt hεr

/-! ### Relative Variance Vanishing, Logarithmic Expectation Equivalence, and Exact User-T Rate -/

/-- Family relative variance vanishing $\mathrm{Var}[H_k] / (\mathbb{E}[H_k])^2 \to 0$. -/
theorem appendixF_variance_div_sq_mean_tendsto_zero_family {ι : Type*} {F : Filter ι} {N : ι → ℕ}
  (hN : Tendsto N F atTop) {Ω : ι → Type*} [∀ k, MeasurableSpace (Ω k)] {μ : ∀ k, Measure (Ω k)}
  {H : ∀ k, Ω k → ℝ} {ε_t : ℝ} (hε : ε_t ≠ 0) (hmean : Tendsto (fun k ↦ (1 / (N k : ℝ) ^ 2) * ∫ ω,
  H k ω ∂(μ k)) F (nhds ((Real.pi ^ 2 / 16) * ε_t ^ 2))) (hvar_scaled : Tendsto (fun k ↦ (1 / (N k
  : ℝ) ^ 4) * ∫ ω, (H k ω - ∫ ω', H k ω' ∂(μ k)) ^ 2 ∂(μ k)) F (nhds 0)) : Tendsto (fun k ↦ (∫ ω,
  (H k ω - ∫ ω', H k ω' ∂(μ k)) ^ 2 ∂(μ k)) / (∫ ω, H k ω ∂(μ k)) ^ 2) F (nhds 0) := by
  have hl := hvar_scaled.div (hmean.pow 2) (by positivity)
  rw [zero_div] at hl
  refine hl.congr' (hN.eventually_gt_atTop 0 |>.mono fun k hk ↦ ?_)
  have : (N k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'; dsimp only [Pi.div_apply]; field_simp
/-- Sequential relative variance vanishing $\mathrm{Var}[H_N] / (\mathbb{E}[H_N])^2 \to 0$. -/
theorem appendixF_variance_div_sq_mean_tendsto_zero {Ω : Type*} [MeasurableSpace Ω] {μ : Measure
  Ω} {H : ℕ → Ω → ℝ} {ε_t : ℝ} (hε : ε_t ≠ 0) (hmean : Tendsto (fun N : ℕ ↦ (1 / (N : ℝ) ^ 2) * ∫
  ω, H N ω ∂μ) atTop (nhds ((Real.pi ^ 2 / 16) * ε_t ^ 2))) (hvar_scaled : Tendsto (fun N : ℕ ↦ (1
  / (N : ℝ) ^ 4) * ∫ ω, (H N ω - ∫ ω', H N ω' ∂μ) ^ 2 ∂μ) atTop (nhds 0)) : Tendsto (fun N : ℕ ↦
  (∫ ω, (H N ω - ∫ ω', H N ω' ∂μ) ^ 2 ∂μ) / (∫ ω, H N ω ∂μ) ^ 2) atTop (nhds 0) :=
  appendixF_variance_div_sq_mean_tendsto_zero_family tendsto_id hε hmean hvar_scaled
/-- Pointwise tangent upper bound for $\log_2(1 + c x)$ at $m \ge 0$ for $c, x \ge 0$. -/
theorem logb_one_add_le_tangent {c m x : ℝ} (hc : 0 ≤ c) (hm : 0 ≤ m) (hx : 0 ≤ x) : Real.logb 2
  (1 + c * x) ≤ Real.logb 2 (1 + c * m) + (c / ((1 + c * m) * Real.log 2)) * (x - m) := by
  have h1x : 0 < 1 + c * x := by positivity
  have h1m : 0 < 1 + c * m := by positivity
  have hl := Real.log_le_sub_one_of_pos (div_pos h1x h1m)
  rw [Real.log_div h1x.ne' h1m.ne', show (1 + c * x) / (1 + c * m) - 1 = (c / (1 + c * m)) * (x -
    m) by field_simp; ring] at hl
  have _ := (Real.log_pos one_lt_two).ne'; have _ := h1m.ne'; simp only [Real.logb]
  refine (div_le_div_of_nonneg_right (sub_le_iff_le_add'.mp hl)
    (Real.log_pos one_lt_two).le).trans_eq ?_; field_simp
/-- Integrability of $\log_2(1 + c H(\omega))$ for integrable a.e.-nonnegative $H$, $c \ge 0$. -/
theorem integrable_logb_one_add {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure
  μ] {H : Ω → ℝ} {c : ℝ} (hc : 0 ≤ c) (hH_int : Integrable H μ) (hH_nn : ∀ᵐ ω ∂μ, 0 ≤ H ω) :
  Integrable (fun ω ↦ Real.logb 2 (1 + c * H ω)) μ := by
  refine ((integrable_const (Real.logb 2 1)).add (hH_int.const_mul (c / ((1 + c * 0) * Real.log
    2)))).mono' (((Real.measurable_log.comp_aemeasurable (aemeasurable_const.add
      (hH_int.aemeasurable.const_mul c))).div_const (Real.log 2)).aestronglyMeasurable)
    (hH_nn.mono fun ω hω ↦ ?_)
  rw [Real.norm_of_nonneg (Real.logb_nonneg one_lt_two (by linarith [mul_nonneg hc hω]))]
  simpa using logb_one_add_le_tangent hc le_rfl hω
/-- Jensen inequality $\mathbb{E}[\log_2(1 + c H)] \le \log_2(1 + c \mathbb{E}[H])$. -/
theorem jensen_logb_one_add_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {H : Ω → ℝ} {c : ℝ} (hc : 0 ≤ c) (hH_int : Integrable H μ) (hH_nn : ∀ᵐ
  ω ∂μ, 0 ≤ H ω) : ∫ ω, Real.logb 2 (1 + c * H ω) ∂μ ≤ Real.logb 2 (1 + c * ∫ ω, H ω ∂μ) := by
  set m := ∫ ω, H ω ∂μ
  have hm := (hH_int.sub (integrable_const m)).const_mul (c / ((1 + c * m) * Real.log 2))
  refine (integral_mono_ae (integrable_logb_one_add hc hH_int hH_nn) ((integrable_const _).add hm)
    (hH_nn.mono fun _ hω ↦ logb_one_add_le_tangent hc (integral_nonneg_of_ae hH_nn)
      hω)).trans_eq ?_
  dsimp only [Pi.add_apply]; rw [integral_add (integrable_const _) hm, integral_const_mul]
  dsimp only [Pi.sub_apply]
  rw [integral_sub hH_int (integrable_const m), integral_const, integral_const, probReal_univ,
    one_smul]; dsimp [m]; ring
/-- Log-expectation equivalence $\mathbb{E}[\log_2(1+cH_k)] \sim_F \log_2(1+c\mathbb{E}[H_k])$. -/
theorem sanayei_nosratinia_log_asymp_family {ι : Type*} {F : Filter ι} {Ω : ι → Type*} [∀ k,
  MeasurableSpace (Ω k)] {μ : ∀ k, Measure (Ω k)} [∀ k, IsProbabilityMeasure (μ k)] {H : ∀ k, Ω k
  → ℝ} {c : ℝ} (hc : 0 < c) (hH_int : ∀ k, Integrable (H k) (μ k)) (hH_var_int : ∀ k, Integrable
  (fun ω ↦ (H k ω - ∫ ω', H k ω' ∂(μ k)) ^ 2) (μ k)) (hH_nn : ∀ k, ∀ᵐ ω ∂(μ k), 0 ≤ H k ω)
  (hmean_top : Tendsto (fun k ↦ ∫ ω, H k ω ∂(μ k)) F atTop) (hvar_ratio : Tendsto (fun k ↦ (∫ ω,
  (H k ω - ∫ ω', H k ω' ∂(μ k)) ^ 2 ∂(μ k)) / (∫ ω, H k ω ∂(μ k)) ^ 2) F (nhds 0)) :
  AsymptoticallyEquivalentAlong F (fun k ↦ ∫ ω, Real.logb 2 (1 + c * H k ω) ∂(μ k)) (fun k ↦
  Real.logb 2 (1 + c * ∫ ω, H k ω ∂(μ k))) := by
  let m : ι → ℝ := fun k ↦ ∫ ω, H k ω ∂(μ k)
  have hlh : AsymptoticallyEquivalentAlong F (fun k ↦ Real.logb 2 (1 + (c / 2) * m k)) (fun k ↦
      Real.logb 2 (1 + c * m k)) := by
    have hi : Tendsto (fun k ↦ (m k)⁻¹) F (nhds 0) :=
      (tendsto_inv_atTop_zero (𝕜 := ℝ)).comp hmean_top
    have hl := (hi.add (tendsto_const_nhds (x := c / 2))).div (hi.add (tendsto_const_nhds (x := c)))
      (by positivity : (0 : ℝ) + c ≠ 0)
    rw [zero_add, zero_add, show (c / 2) / c = (1 / 2 : ℝ) by field_simp] at hl
    refine asymp_logb_of_tendsto_div_pos_along one_half_pos (tendsto_atTop_add_const_left _ 1
      (Tendsto.const_mul_atTop hc hmean_top)) (hl.congr' (hmean_top.eventually_gt_atTop 0 |>.mono
      fun k hmk ↦ by have : m k ≠ 0 := hmk.ne'; dsimp only [Pi.div_apply]; field_simp))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using
    ((tendsto_const_nhds (x := (1 : ℝ))).sub (hvar_ratio.const_mul 4)).mul hlh)
    tendsto_const_nhds (hmean_top.eventually_gt_atTop 0 |>.mono fun k hmk ↦ ?_)
    (hmean_top.eventually_gt_atTop 0 |>.mono fun k hmk ↦ (div_le_one (Real.logb_pos one_lt_two
      (by linarith [mul_pos hc hmk]))).mpr (jensen_logb_one_add_le hc.le (hH_int k) (hH_nn k)))
  have hlp := Real.logb_pos one_lt_two (by linarith [mul_pos hc hmk] : 1 < 1 + c * m k)
  have hhn := (Real.logb_pos one_lt_two (by linarith [mul_pos (half_pos hc) hmk] : 1 < 1 + (c / 2)
    * m k)).le
  rw [← mul_div_assoc]; refine div_le_div_of_nonneg_right ?_ hlp.le
  have hs := ((hH_var_int k).const_mul 4).div_const (m k ^ 2)
  refine (le_of_eq ?_).trans (integral_mono_ae (((integrable_const (1 : ℝ)).sub hs).const_mul
    (Real.logb 2 (1 + (c / 2) * m k))) (integrable_logb_one_add hc.le (hH_int k) (hH_nn k)) ?_)
  · rw [integral_const_mul]; dsimp only [Pi.sub_apply]
    rw [integral_sub (integrable_const _) hs, integral_const, probReal_univ, one_smul,
      integral_div, integral_const_mul]; ring
  · filter_upwards [hH_nn k] with ω hω; by_cases hge : m k / 2 ≤ H k ω
    · exact (mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) hhn).trans ((mul_one
        _).le.trans (Real.logb_le_logb_of_le one_lt_two (by positivity) (by nlinarith)))
    · push Not at hge; dsimp only [Pi.sub_apply]
      have : 1 ≤ 4 * (H k ω - m k) ^ 2 / m k ^ 2 :=
        (one_le_div (sq_pos_of_pos hmk)).mpr (by nlinarith : m k ^ 2 ≤ 4 * (H k ω - m k) ^ 2)
      exact (mul_nonpos_of_nonneg_of_nonpos hhn (by linarith)).trans (Real.logb_nonneg one_lt_two
        (by linarith [mul_nonneg hc.le hω]))
/-- Sequential equivalence $\mathbb{E}[\log_2(1+cH_N)] \sim \log_2(1+c\mathbb{E}[H_N])$. -/
theorem sanayei_nosratinia_log_asymp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {H : ℕ → Ω → ℝ} {c : ℝ} (hc : 0 < c) (hH_int : ∀ N, Integrable (H N) μ)
  (hH_var_int : ∀ N, Integrable (fun ω ↦ (H N ω - ∫ ω', H N ω' ∂μ) ^ 2) μ) (hH_nn : ∀ N, ∀ᵐ ω ∂μ,
  0 ≤ H N ω) (hmean_top : Tendsto (fun N : ℕ ↦ ∫ ω, H N ω ∂μ) atTop atTop) (hvar_ratio : Tendsto
  (fun N : ℕ ↦ (∫ ω, (H N ω - ∫ ω', H N ω' ∂μ) ^ 2 ∂μ) / (∫ ω, H N ω ∂μ) ^ 2) atTop (nhds 0)) :
  AsymptoticallyEquivalent (fun N ↦ ∫ ω, Real.logb 2 (1 + c * H N ω) ∂μ) (fun N ↦ Real.logb 2 (1 +
  c * ∫ ω, H N ω ∂μ)) :=
  sanayei_nosratinia_log_asymp_family hc hH_int hH_var_int hH_nn hmean_top hvar_ratio
/-- Vanishing Jensen gap $\log_2(1 + c \mathbb{E}[H_k]) - \mathbb{E}[\log_2(1 + c H_k)] \to 0$. -/
theorem tendsto_sub_logb_one_add_zero_family {ι : Type*} {F : Filter ι} {Ω : ι → Type*} [∀ k,
  MeasurableSpace (Ω k)] {μ : ∀ k, Measure (Ω k)} [∀ k, IsProbabilityMeasure (μ k)] {H : ∀ k, Ω k
  → ℝ} {c : ℝ} (hc : 0 < c) (hH_int : ∀ k, Integrable (H k) (μ k)) (hH_var_int : ∀ k, Integrable
  (fun ω ↦ (H k ω - ∫ ω', H k ω' ∂(μ k)) ^ 2) (μ k)) (hH_nn : ∀ k, ∀ᵐ ω ∂(μ k), 0 ≤ H k ω)
  (hvar_log : Tendsto (fun k ↦ Real.logb 2 (1 + c * ∫ ω, H k ω ∂(μ k)) * ((∫ ω, (H k ω - ∫ ω', H k
  ω' ∂(μ k)) ^ 2 ∂(μ k)) / (∫ ω, H k ω ∂(μ k)) ^ 2)) F (nhds 0)) : Tendsto (fun k ↦ Real.logb 2 (1
  + c * ∫ ω, H k ω ∂(μ k)) - ∫ ω, Real.logb 2 (1 + c * H k ω) ∂(μ k)) F (nhds 0) := by
  let m : ι → ℝ := fun k ↦ ∫ ω, H k ω ∂(μ k); rw [Metric.tendsto_nhds]; intro ε hε
  let δ := min 1 (ε * Real.log 2 / 2); let η := δ / (1 + δ)
  have hδ : 0 < δ := lt_min zero_lt_one (by have := Real.log_pos one_lt_two; positivity)
  have hη : 0 < η := div_pos hδ (by positivity)
  have h1η_eq : 1 - η = (1 + δ)⁻¹ := by
    dsimp [η]; have : 1 + δ ≠ 0 := by positivity
    field_simp; ring
  have h1η : 0 < 1 - η := by rw [h1η_eq]; positivity
  have hneg : -Real.logb 2 (1 - η) ≤ ε / 2 := by
    rw [h1η_eq, Real.logb_inv, neg_neg, Real.logb, div_le_iff₀ (Real.log_pos one_lt_two)]
    linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + δ),
      min_le_right 1 (ε * Real.log 2 / 2)]
  have htl := hvar_log.const_mul (1 / η ^ 2); rw [mul_zero] at htl
  filter_upwards [htl.eventually (Iio_mem_nhds (half_pos hε))] with k hkt
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (sub_nonneg.mpr (jensen_logb_one_add_le hc.le (hH_int
    k) (hH_nn k)))]
  rcases (integral_nonneg_of_ae (hH_nn k) : 0 ≤ m k).eq_or_lt with hmk0 | hmk_pos
  · linarith [show Real.logb 2 (1 + c * m k) = 0 by dsimp [m]; rw [← hmk0]; simp,
      integral_nonneg_of_ae ((hH_nn k).mono fun ω hω ↦ Real.logb_nonneg one_lt_two
        (by linarith [mul_nonneg hc.le hω] : 1 ≤ 1 + c * H k ω))]
  · have hlp := Real.logb_pos one_lt_two (by linarith [mul_pos hc hmk_pos] : 1 < 1 + c * m k)
    have hs := ((hH_var_int k).div_const (η ^ 2 * m k ^ 2)).const_mul (Real.logb 2 (1 + c * m k))
    have hli := integrable_logb_one_add hc.le (hH_int k) (hH_nn k)
    have hle := integral_mono_ae ((integrable_const (Real.logb 2 (1 + c * m k))).sub hli)
      ((integrable_const (-Real.logb 2 (1 - η))).add hs) ((hH_nn k).mono fun ω hω ↦ by
        dsimp only [Pi.sub_apply, Pi.add_apply, m]; by_cases hge : (1 - η) * m k ≤ H k ω
        · have hle := Real.logb_le_logb_of_le (b := 2) one_lt_two (mul_pos h1η (by positivity))
            (by nlinarith : (1 - η) * (1 + c * m k) ≤ 1 + c * H k ω)
          rw [Real.logb_mul h1η.ne' (by positivity)] at hle; dsimp only [m] at hle
          linarith [show 0 ≤ Real.logb 2 (1 + c * m k) * ((H k ω - m k) ^ 2 / (η ^ 2 * m k ^ 2))
            from by positivity]
        · push Not at hge
          have h1_le : 1 ≤ (H k ω - m k) ^ 2 / (η ^ 2 * m k ^ 2) := (one_le_div (by
            positivity)).mpr (by have := pow_le_pow_left₀ (by positivity : 0 ≤ η * m k) (by
            linarith : η * m k ≤ m k - H k ω) 2; nlinarith)
          dsimp only [m] at h1_le hlp
          linarith [Real.logb_nonpos one_lt_two h1η.le (by linarith : 1 - η ≤ 1),
            le_mul_of_one_le_right hlp.le h1_le,
            Real.logb_nonneg one_lt_two (by linarith [mul_nonneg hc.le hω] : 1 ≤ 1 + c * H k ω)])
    dsimp only [Pi.sub_apply, Pi.add_apply] at hle
    rw [integral_sub (integrable_const _) hli, integral_add (integrable_const _) hs,
      integral_const, integral_const, integral_const_mul, integral_div] at hle
    simp only [probReal_univ, one_smul] at hle
    linarith [show Real.logb 2 (1 + c * m k) * ((∫ ω, (H k ω - m k) ^ 2 ∂(μ k)) / (η ^ 2 * m k ^
      2)) = (1 / η ^ 2) * (Real.logb 2 (1 + c * m k) * ((∫ ω, (H k ω - m k) ^ 2 ∂(μ k)) / m k ^
      2)) by ring]
/-- Sequential vanishing additive Jensen gap on a fixed probability space $(\Omega, \mu)$. -/
theorem tendsto_sub_logb_one_add_zero {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {H : ℕ → Ω → ℝ} {c : ℝ} (hc : 0 < c) (hH_int : ∀ N, Integrable (H N) μ)
  (hH_var_int : ∀ N, Integrable (fun ω ↦ (H N ω - ∫ ω', H N ω' ∂μ) ^ 2) μ) (hH_nn : ∀ N, ∀ᵐ ω ∂μ,
  0 ≤ H N ω) (hvar_log : Tendsto (fun N : ℕ ↦ Real.logb 2 (1 + c * ∫ ω, H N ω ∂μ) * ((∫ ω, (H N ω
  - ∫ ω', H N ω' ∂μ) ^ 2 ∂μ) / (∫ ω, H N ω ∂μ) ^ 2)) atTop (nhds 0)) : Tendsto (fun N : ℕ ↦
  Real.logb 2 (1 + c * ∫ ω, H N ω ∂μ) - ∫ ω, Real.logb 2 (1 + c * H N ω) ∂μ) atTop (nhds 0) :=
  tendsto_sub_logb_one_add_zero_family hc hH_int hH_var_int hH_nn hvar_log
/-- Varying-measure equivalence $R_t(N(k)) \sim_F R_t^*(N(k))$ for $\epsilon_t \ne 0$. -/
theorem prop5_rateT_asymp_rateTUpperBound_family {ι : Type*} {F : Filter ι} {N : ι → ℕ} (hN :
  Tendsto N F atTop) {Ω : ι → Type*} [∀ k, MeasurableSpace (Ω k)] {μ : ∀ k, Measure (Ω k)} [∀ k,
  IsProbabilityMeasure (μ k)] {R_bar : ∀ k, Matrix (Fin (N k)) (Fin (N k)) ℝ} (htrace : Tendsto
  (fun k ↦ (1 / (N k : ℝ) ^ 2) * (R_bar k * R_bar k).trace) F (nhds (Real.pi ^ 2 / 16))) {H_t : ∀
  k, Ω k → ℝ} {gamma_0 q_t eta_t α ε_t : ℝ} (hg0 : 0 < gamma_0) (hqt : q_t ≠ 0) (het : 0 < eta_t)
  (hα : α ≠ 0) (hεt : ε_t ≠ 0) (hH_int : ∀ k, Integrable (H_t k) (μ k)) (hH_var_int : ∀ k,
  Integrable (fun ω ↦ (H_t k ω - ∫ ω', H_t k ω' ∂(μ k)) ^ 2) (μ k)) (hH_nn : ∀ k, ∀ᵐ ω ∂(μ k), 0 ≤
  H_t k ω) (hH_mean : ∀ k, ∫ ω, H_t k ω ∂(μ k) = expectedCompositeGain (R_bar k) ε_t) (hvar_scaled
  : Tendsto (fun k ↦ (1 / (N k : ℝ) ^ 4) * ∫ ω, (H_t k ω - ∫ ω', H_t k ω' ∂(μ k)) ^ 2 ∂(μ k)) F
  (nhds 0)) : AsymptoticallyEquivalentAlong F (fun k ↦ rateT (μ k) gamma_0 q_t eta_t α (H_t k))
  (fun k ↦ rateTUpperBound gamma_0 q_t eta_t α ε_t (R_bar k)) := by
  have hm : Tendsto (fun k ↦ (1 / (N k : ℝ) ^ 2) * ∫ ω, H_t k ω ∂(μ k)) F (nhds ((Real.pi ^ 2 /
      16) * ε_t ^ 2)) := by
    simpa only [hH_mean] using prop3_expectedCompositeGain_div_sq_tendsto_filter hN htrace ε_t
  have hmt : Tendsto (fun k ↦ ∫ ω, H_t k ω ∂(μ k)) F atTop := (hm.pos_mul_atTop (by positivity)
    ((tendsto_pow_atTop two_ne_zero).comp (tendsto_natCast_atTop_atTop.comp hN))).congr'
    (hN.eventually_gt_atTop 0 |>.mono fun k hk ↦ by
      have : (N k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
      dsimp only [Function.comp_apply]; field_simp)
  exact (sanayei_nosratinia_log_asymp_family (by positivity : 0 < gamma_0 * q_t ^ 2 * eta_t * α ^
    2) hH_int hH_var_int hH_nn hmt (appendixF_variance_div_sq_mean_tendsto_zero_family hN hεt hm
      hvar_scaled)).congr (fun _ ↦ by simp only [rateT_def, postSNR_T_def])
    (fun k ↦ by simp only [rateTUpperBound_def, hH_mean k])
/-- Sequential asymptotic equivalence $R_t(N) \sim R_t^*(N)$ for $\epsilon_t \ne 0$. -/
theorem prop5_rateT_asymp_rateTUpperBound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {R_bar : ∀ N : ℕ, Matrix (Fin N) (Fin N) ℝ} (htrace : Tendsto (fun N :
  ℕ ↦ (1 / (N : ℝ) ^ 2) * (R_bar N * R_bar N).trace) atTop (nhds (Real.pi ^ 2 / 16))) {H_t : ℕ → Ω
  → ℝ} {gamma_0 q_t eta_t α ε_t : ℝ} (hg0 : 0 < gamma_0) (hqt : q_t ≠ 0) (het : 0 < eta_t) (hα : α
  ≠ 0) (hεt : ε_t ≠ 0) (hH_int : ∀ N, Integrable (H_t N) μ) (hH_var_int : ∀ N, Integrable (fun ω ↦
  (H_t N ω - ∫ ω', H_t N ω' ∂μ) ^ 2) μ) (hH_nn : ∀ N, ∀ᵐ ω ∂μ, 0 ≤ H_t N ω) (hH_mean : ∀ N, ∫ ω,
  H_t N ω ∂μ = expectedCompositeGain (R_bar N) ε_t) (hvar_scaled : Tendsto (fun N : ℕ ↦ (1 / (N :
  ℝ) ^ 4) * ∫ ω, (H_t N ω - ∫ ω', H_t N ω' ∂μ) ^ 2 ∂μ) atTop (nhds 0)) : AsymptoticallyEquivalent
  (fun N ↦ rateT μ gamma_0 q_t eta_t α (H_t N)) (fun N ↦ rateTUpperBound gamma_0 q_t eta_t α ε_t
  (R_bar N)) :=
  prop5_rateT_asymp_rateTUpperBound_family tendsto_id htrace hg0 hqt het hα hεt hH_int
    hH_var_int hH_nn hH_mean hvar_scaled
/-- Varying-measure equivalence $R_t(N(k)) \sim_F R_t^+(N(k))$ for $\epsilon_t \ne 0$. -/
theorem prop5_rateT_asymp_rateTLargeArray_family {ι : Type*} {F : Filter ι} {N : ι → ℕ} (hN :
  Tendsto N F atTop) {Ω : ι → Type*} [∀ k, MeasurableSpace (Ω k)] {μ : ∀ k, Measure (Ω k)} [∀ k,
  IsProbabilityMeasure (μ k)] {R_bar : ∀ k, Matrix (Fin (N k)) (Fin (N k)) ℝ} (htrace : Tendsto
  (fun k ↦ (1 / (N k : ℝ) ^ 2) * (R_bar k * R_bar k).trace) F (nhds (Real.pi ^ 2 / 16))) {H_t : ∀
  k, Ω k → ℝ} {gamma_0 q_t eta_t α ε_t : ℝ} (hg0 : 0 < gamma_0) (hqt : q_t ≠ 0) (het : 0 < eta_t)
  (hα : α ≠ 0) (hεt : ε_t ≠ 0) (hH_int : ∀ k, Integrable (H_t k) (μ k)) (hH_var_int : ∀ k,
  Integrable (fun ω ↦ (H_t k ω - ∫ ω', H_t k ω' ∂(μ k)) ^ 2) (μ k)) (hH_nn : ∀ k, ∀ᵐ ω ∂(μ k), 0 ≤
  H_t k ω) (hH_mean : ∀ k, ∫ ω, H_t k ω ∂(μ k) = expectedCompositeGain (R_bar k) ε_t) (hvar_scaled
  : Tendsto (fun k ↦ (1 / (N k : ℝ) ^ 4) * ∫ ω, (H_t k ω - ∫ ω', H_t k ω' ∂(μ k)) ^ 2 ∂(μ k)) F
  (nhds 0)) : AsymptoticallyEquivalentAlong F (fun k ↦ rateT (μ k) gamma_0 q_t eta_t α (H_t k))
  (fun k ↦ rateTLargeArray (N k) gamma_0 q_t eta_t α ε_t) :=
  (prop5_rateT_asymp_rateTUpperBound_family hN htrace hg0 hqt het hα hεt hH_int hH_var_int hH_nn
    hH_mean hvar_scaled).trans
    (prop4_rateTUpperBound_asymp_rateTLargeArray_along hN htrace hg0 hqt het hα hεt)
/-- Sequential asymptotic equivalence $R_t(N) \sim R_t^+(N)$ for $\epsilon_t \ne 0$. -/
theorem prop5_rateT_asymp_rateTLargeArray {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {R_bar : ∀ N : ℕ, Matrix (Fin N) (Fin N) ℝ} (htrace : Tendsto (fun N :
  ℕ ↦ (1 / (N : ℝ) ^ 2) * (R_bar N * R_bar N).trace) atTop (nhds (Real.pi ^ 2 / 16))) {H_t : ℕ → Ω
  → ℝ} {gamma_0 q_t eta_t α ε_t : ℝ} (hg0 : 0 < gamma_0) (hqt : q_t ≠ 0) (het : 0 < eta_t) (hα : α
  ≠ 0) (hεt : ε_t ≠ 0) (hH_int : ∀ N, Integrable (H_t N) μ) (hH_var_int : ∀ N, Integrable (fun ω ↦
  (H_t N ω - ∫ ω', H_t N ω' ∂μ) ^ 2) μ) (hH_nn : ∀ N, ∀ᵐ ω ∂μ, 0 ≤ H_t N ω) (hH_mean : ∀ N, ∫ ω,
  H_t N ω ∂μ = expectedCompositeGain (R_bar N) ε_t) (hvar_scaled : Tendsto (fun N : ℕ ↦ (1 / (N :
  ℝ) ^ 4) * ∫ ω, (H_t N ω - ∫ ω', H_t N ω' ∂μ) ^ 2 ∂μ) atTop (nhds 0)) : AsymptoticallyEquivalent
  (fun N ↦ rateT μ gamma_0 q_t eta_t α (H_t N)) (fun N ↦ rateTLargeArray N gamma_0 q_t eta_t α
  ε_t) :=
  prop5_rateT_asymp_rateTLargeArray_family tendsto_id htrace hg0 hqt het hα hεt hH_int
    hH_var_int hH_nn hH_mean hvar_scaled

/-! ### Uniform Phase Boundary, Exact User-R Limit, Correlation Invariance, and OMA Asymptotics -/

/-- For $\epsilon_t = 0$, the scaled mean gain $\frac{1}{N^2}\mathbb{E}[H_t]$ converges to $0$. -/
theorem remark6_uniformPhase_scaledMean_tendsto_zero (R_bar : ∀ N : ℕ, Matrix (Fin N) (Fin N) ℝ) :
  Tendsto (fun N : ℕ ↦ (1 / (N : ℝ) ^ 2) * expectedCompositeGain (R_bar N) 0) atTop (nhds 0) := by
  simpa using (prop3_expectedCompositeGain_div_sq_tendsto
    tendsto_trace_sq_uncorrEnvelopeCorrMatrix 0).congr fun _ ↦ by
    simp [expectedCompositeGain_zero]
/-- Unconditional Jensen bound $R_t \le R_t^*$ for every $\epsilon_t \in \mathbb{R}$. -/
theorem remark6_rateT_le_rateTUpperBound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {N : ℕ} {R_bar : Matrix (Fin N) (Fin N) ℝ} {H_t : Ω → ℝ} {gamma_0 q_t
  eta_t α ε_t : ℝ} (hg0 : 0 ≤ gamma_0) (het : 0 ≤ eta_t) (hH_int : Integrable H_t μ) (hH_nn : ∀ᵐ ω
  ∂μ, 0 ≤ H_t ω) (hH_mean : ∫ ω, H_t ω ∂μ = expectedCompositeGain R_bar ε_t) : rateT μ gamma_0 q_t
  eta_t α H_t ≤ rateTUpperBound gamma_0 q_t eta_t α ε_t R_bar := by
  simp only [rateT_def, postSNR_T_def, rateTUpperBound_def, ← hH_mean]
  exact jensen_logb_one_add_le (by positivity) hH_int hH_nn
/-- At $\epsilon_t = 0$, the large-array rate approximation $R_t^+(N)$ vanishes identically. -/
@[grind =] theorem remark6_rateTLargeArray_zero (N : ℕ) (gamma_0 q_t eta_t α : ℝ) :
  rateTLargeArray N gamma_0 q_t eta_t α 0 = 0 := by simp [rateTLargeArray_def]

private theorem logb_one_add_frac_le {a b σ x y : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hσ : 0 < σ) (hx :
  0 ≤ x) (hxy : x ≤ y) : Real.logb 2 (1 + a * x / (b * x + σ)) ≤ Real.logb 2 (1 + a * y / (b * y +
  σ)) := by
  have h1 : (a * x) / (b * x + σ) ≤ (a * y) / (b * y + σ) := by
    rw [div_le_div_iff₀ (by positivity) (by linarith [mul_nonneg hb (hx.trans hxy)])]
    nlinarith [mul_nonneg (mul_nonneg ha hσ.le) (sub_nonneg.mpr hxy)]
  exact Real.logb_le_logb_of_le one_lt_two (by positivity) (by linarith)

private theorem tendsto_logb_frac_atTop {a q_t q_r σ : ℝ} (ha : 0 < a) (hqt : q_t ≠ 0) (hσ : 0 <
  σ) : Tendsto (fun M : ℝ ↦ Real.logb 2 (1 + (a * q_r ^ 2 * M) / (a * q_t ^ 2 * M + σ))) atTop
  (nhds (Real.logb 2 (1 + q_r ^ 2 / q_t ^ 2))) := by
  refine (tendsto_logb_one_add_div_add_zero hqt (by simpa using
    ((tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul (σ / a)).congr fun _ ↦ by ring :
    Tendsto (fun M : ℝ ↦ σ / (a * M)) atTop (nhds 0))).congr' (eventually_gt_atTop (0 : ℝ)
      |>.mono fun M hM ↦ by
        have _ := hM.ne'; have _ := ha.ne'; have : a * q_t ^ 2 * M + σ ≠ 0 := by positivity
        have : q_t ^ 2 + σ / (a * M) ≠ 0 := by positivity
        congr 2; field_simp)

/-- Exact user-$R$ limit $R_r \to \log_2(1 + q_r^2 / q_t^2)$ when $H_t, H_r \to_P +\infty$. -/
theorem remark7_rateR_tendsto_of_prob_atTop {ι : Type*} {F : Filter ι} {Ω : ι → Type*} [∀ k,
  MeasurableSpace (Ω k)] {μ : ∀ k, Measure (Ω k)} [∀ k, IsProbabilityMeasure (μ k)] {H_t H_r : ∀
  k, Ω k → ℝ} (hHt_meas : ∀ k, AEStronglyMeasurable (H_t k) (μ k)) (hHr_meas : ∀ k,
  AEStronglyMeasurable (H_r k) (μ k)) (hHt_nn : ∀ k, ∀ᵐ ω ∂(μ k), 0 ≤ H_t k ω) (hHr_nn : ∀ k, ∀ᵐ ω
  ∂(μ k), 0 ≤ H_r k ω) (hHt_prob : ∀ M : ℝ, Tendsto (fun k ↦ (μ k) {ω | H_t k ω < M}) F (nhds 0))
  (hHr_prob : ∀ M : ℝ, Tendsto (fun k ↦ (μ k) {ω | H_r k ω < M}) F (nhds 0)) {P q_t q_r eta_t
  eta_r α β sigma_0_sq : ℝ} (hP : 0 < P) (hqt : q_t ≠ 0) (het : 0 < eta_t) (her : 0 < eta_r) (hα :
  α ≠ 0) (hβ : β ≠ 0) (hσ : 0 < sigma_0_sq) : Tendsto (fun k ↦ rateR (μ k) P q_t q_r eta_t eta_r α
  β sigma_0_sq (H_t k) (H_r k)) F (nhds (Real.logb 2 (1 + q_r ^ 2 / q_t ^ 2))) := by
  let L := Real.logb 2 (1 + q_r ^ 2 / q_t ^ 2)
  let f₁ : ℝ → ℝ := fun x ↦ Real.logb 2 (1 + postSINR_TtoR P q_t q_r eta_t α sigma_0_sq x)
  let f₂ : ℝ → ℝ := fun x ↦ Real.logb 2 (1 + postSINR_R P q_t q_r eta_r β sigma_0_sq x)
  have hbd {xt xr : ℝ} (hxt : 0 ≤ xt) (hxr : 0 ≤ xr) :
      0 ≤ min (f₁ xt) (f₂ xr) ∧ min (f₁ xt) (f₂ xr) ≤ L := by
    have h1 : postSINR_TtoR P q_t q_r eta_t α sigma_0_sq xt ≤ q_r ^ 2 / q_t ^ 2 := by
      rw [postSINR_TtoR_def, div_le_div_iff₀ (by positivity) (sq_pos_of_ne_zero hqt)]
      nlinarith [sq_nonneg q_r]
    have hp1 : 0 ≤ postSINR_TtoR P q_t q_r eta_t α sigma_0_sq xt := by
      rw [postSINR_TtoR_def]; positivity
    have hp2 : 0 ≤ postSINR_R P q_t q_r eta_r β sigma_0_sq xr := by
      rw [postSINR_R_def]; positivity
    exact ⟨le_min (Real.logb_nonneg one_lt_two (by linarith)) (Real.logb_nonneg one_lt_two (by
      linarith)), (min_le_left _ _).trans (Real.logb_le_logb_of_le one_lt_two (by linarith) (by
      linarith))⟩
  have h1t : Tendsto f₁ atTop (nhds L) := (tendsto_logb_frac_atTop (a := P * eta_t * α ^ 2)
    (by positivity) hqt hσ).congr fun _ ↦ by simp only [f₁, postSINR_TtoR_def]; congr 2; ring
  have h2t : Tendsto f₂ atTop (nhds L) := (tendsto_logb_frac_atTop (a := P * eta_r * β ^ 2)
    (by positivity) hqt hσ).congr fun _ ↦ by simp only [f₂, postSINR_R_def]; congr 2; ring
  have hfl : Tendsto (fun M : ℝ ↦ min (f₁ M) (f₂ M)) atTop (nhds L) := by
    simpa only [min_self] using h1t.min h2t
  have hgi (k : ι) : Integrable (fun ω ↦ min (f₁ (H_t k ω)) (f₂ (H_r k ω))) (μ k) :=
    (integrable_const L).mono' ((((by simp only [f₁, postSINR_TtoR_def, Real.logb]; fun_prop :
      Measurable f₁).comp_aemeasurable (hHt_meas k).aemeasurable).aestronglyMeasurable).inf
      (((by simp only [f₂, postSINR_R_def, Real.logb]; fun_prop : Measurable f₂).comp_aemeasurable
        (hHr_meas k).aemeasurable).aestronglyMeasurable)) ((hHt_nn k).mp ((hHr_nn k).mono fun _ hr
      ht ↦ by rw [Real.norm_of_nonneg (hbd ht hr).1]; exact (hbd ht hr).2))
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨M, hM0, hMg⟩ := ((eventually_ge_atTop (0 : ℝ)).and (hfl.eventually
    (eventually_gt_nhds (by linarith : L - ε / 2 < L)))).exists
  have htl : Tendsto (fun k ↦ L * ((μ k).real {ω | H_t k ω < M} + (μ k).real {ω | H_r k ω < M}))
      F (nhds 0) := by simpa [Measure.real_def] using (((ENNReal.continuousAt_toReal
    ENNReal.zero_ne_top).tendsto.comp (hHt_prob M)).add ((ENNReal.continuousAt_toReal
    ENNReal.zero_ne_top).tendsto.comp (hHr_prob M))).const_mul L
  filter_upwards [htl.eventually (Iio_mem_nhds (half_pos hε))] with k hkt
  let B : Set (Ω k) := {ω | (hHt_meas k).aemeasurable.mk (H_t k) ω < M} ∪
    {ω | (hHr_meas k).aemeasurable.mk (H_r k) ω < M}
  have hBm : MeasurableSet B := ((hHt_meas k).aemeasurable.measurable_mk measurableSet_Iio).union
    ((hHr_meas k).aemeasurable.measurable_mk measurableSet_Iio)
  have hpt : ∀ᵐ ω ∂(μ k), min (f₁ (H_t k ω)) (f₂ (H_r k ω)) ≤ L ∧ L - min (f₁ (H_t k ω))
      (f₂ (H_r k ω)) ≤ ε / 2 + B.indicator (fun _ ↦ L) ω := by
    filter_upwards [hHt_nn k, hHr_nn k, (hHt_meas k).aemeasurable.ae_eq_mk,
      (hHr_meas k).aemeasurable.ae_eq_mk] with ω ht hr et er
    refine ⟨(hbd ht hr).2, ?_⟩; by_cases hm : ω ∈ B
    · rw [Set.indicator_of_mem hm]; linarith [(hbd ht hr).1]
    · rw [Set.indicator_of_notMem hm, add_zero]
      have hm1 : f₁ M ≤ f₁ (H_t k ω) := by
        dsimp only [f₁]; rw [postSINR_TtoR_def, postSINR_TtoR_def]; exact logb_one_add_frac_le (by
          positivity) (by positivity) hσ hM0 (by rw [et]; exact not_lt.mp fun h ↦ hm (.inl h))
      have hm2 : f₂ M ≤ f₂ (H_r k ω) := by
        dsimp only [f₂]; rw [postSINR_R_def, postSINR_R_def]; exact logb_one_add_frac_le (by
          positivity) (by positivity) hσ hM0 (by rw [er]; exact not_lt.mp fun h ↦ hm (.inr h))
      linarith [le_min ((min_le_left _ _).trans hm1) ((min_le_right _ _).trans hm2)]
  have hme {H : Ω k → ℝ} (hm : AEStronglyMeasurable H (μ k)) : (μ k).real {ω |
      hm.aemeasurable.mk H ω < M} = (μ k).real {ω | H ω < M} := congrArg ENNReal.toReal
    (measure_congr (hm.aemeasurable.ae_eq_mk.symm.mono fun _ h ↦ by simp [h]))
  have hmn := integral_mono_ae ((integrable_const L).sub (hgi k)) ((integrable_const (ε / 2)).add
    ((integrable_const L).indicator hBm)) (hpt.mono fun _ h ↦ h.2)
  dsimp only [Pi.sub_apply, Pi.add_apply] at hmn
  rw [integral_sub (integrable_const L) (hgi k), integral_add (integrable_const _)
    ((integrable_const L).indicator hBm), integral_const, integral_const, integral_indicator hBm,
    setIntegral_const] at hmn
  simp only [probReal_univ, smul_eq_mul, one_mul] at hmn; rw [mul_comm _ L] at hmn
  rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (show rateR (μ k) P q_t q_r eta_t
      eta_r α β sigma_0_sq (H_t k) (H_r k) ≤ L by rw [rateR_def]; exact (integral_mono_ae (hgi k)
      (integrable_const L) (hpt.mono fun _ h ↦ h.1)).trans_eq (by simp [Measure.real_def]))),
    rateR_def]
  linarith [mul_le_mul_of_nonneg_left (hme (hHt_meas k) ▸ hme (hHr_meas k) ▸
    measureReal_union_le _ _ : (μ k).real B ≤ (μ k).real {ω | H_t k ω < M} + (μ k).real {ω | H_r k
      ω < M}) (Real.logb_nonneg one_lt_two (le_add_of_nonneg_right (by positivity)) : 0 ≤ L)]
/-- Exact user-$R$ limit $R_r \to \log_2(1 + q_r^2 / q_t^2)$ from hardening in probability. -/
theorem remark7_rateR_tendsto_of_hardening_prob {ι : Type*} {F : Filter ι} {N : ι → ℕ} (hN :
  Tendsto N F atTop) {Ω : ι → Type*} [∀ k, MeasurableSpace (Ω k)] {μ : ∀ k, Measure (Ω k)} [∀ k,
  IsProbabilityMeasure (μ k)] {H_t H_r : ∀ k, Ω k → ℝ} {c_t c_r : ℝ} (hct : 0 < c_t) (hcr : 0 <
  c_r) (hHt_meas : ∀ k, AEStronglyMeasurable (H_t k) (μ k)) (hHr_meas : ∀ k, AEStronglyMeasurable
  (H_r k) (μ k)) (hHt_nn : ∀ k, ∀ᵐ ω ∂(μ k), 0 ≤ H_t k ω) (hHr_nn : ∀ k, ∀ᵐ ω ∂(μ k), 0 ≤ H_r k ω)
  (hHt_hard : ∀ δ > 0, Tendsto (fun k ↦ (μ k) {ω | δ ≤ |(1 / (N k : ℝ) ^ 2) * H_t k ω - c_t|}) F
  (nhds 0)) (hHr_hard : ∀ δ > 0, Tendsto (fun k ↦ (μ k) {ω | δ ≤ |(1 / (N k : ℝ) ^ 2) * H_r k ω -
  c_r|}) F (nhds 0)) {P q_t q_r eta_t eta_r α β sigma_0_sq : ℝ} (hP : 0 < P) (hqt : q_t ≠ 0) (het
  : 0 < eta_t) (her : 0 < eta_r) (hα : α ≠ 0) (hβ : β ≠ 0) (hσ : 0 < sigma_0_sq) : Tendsto (fun k
  ↦ rateR (μ k) P q_t q_r eta_t eta_r α β sigma_0_sq (H_t k) (H_r k)) F (nhds (Real.logb 2 (1 +
  q_r ^ 2 / q_t ^ 2))) := by
  have hp {H : ∀ k, Ω k → ℝ} {c : ℝ} (hc : 0 < c) (hh : ∀ δ > 0, Tendsto (fun k ↦ (μ k) {ω | δ ≤
      |(1 / (N k : ℝ) ^ 2) * H k ω - c|}) F (nhds 0)) (M : ℝ) : Tendsto (fun k ↦ (μ k) {ω | H k ω
      < M}) F (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hh (c / 2)
      (half_pos hc)) (Filter.Eventually.of_forall fun _ ↦ by positivity) ?_
    filter_upwards [hN.eventually_gt_atTop 0, (Tendsto.const_mul_atTop (half_pos hc)
      ((tendsto_pow_atTop two_ne_zero).comp (tendsto_natCast_atTop_atTop.comp
        hN))).eventually_ge_atTop M] with k hk hge
    refine measure_mono fun ω hω ↦ ?_; simp only [Set.mem_ofPred_eq] at hω ⊢
    have h2 := mul_lt_mul_of_pos_left (hω.trans_le hge) (one_div_pos.mpr (sq_pos_of_pos
      (Nat.cast_pos.mpr hk)))
    have hN0 : (N k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
    dsimp only [Function.comp_apply] at h2
    rw [show 1 / (N k : ℝ) ^ 2 * (c / 2 * (N k : ℝ) ^ 2) = c / 2 by field_simp] at h2
    linarith [abs_sub_comm ((1 / (N k : ℝ) ^ 2) * H k ω) c ▸ le_abs_self (c - (1 / (N k : ℝ) ^ 2)
      * H k ω)]
  exact remark7_rateR_tendsto_of_prob_atTop hHt_meas hHr_meas hHt_nn hHr_nn (hp hct hHt_hard)
    (hp hcr hHr_hard) hP hqt het her hα hβ hσ
/-- Filter-general equivalence $R_t^*(N(k)) \sim_F R_{t, u}^*(N(k))$ for $\epsilon_t \ne 0$. -/
theorem prop6_rateTUpperBound_asymp_uncorrelated_along {ι : Type*} {F : Filter ι} {N : ι → ℕ} (hN
  : Tendsto N F atTop) {R_bar : ∀ k, Matrix (Fin (N k)) (Fin (N k)) ℝ} (htrace : Tendsto (fun k ↦
  (1 / (N k : ℝ) ^ 2) * (R_bar k * R_bar k).trace) F (nhds (Real.pi ^ 2 / 16))) {gamma_0 q_t eta_t
  α ε_t : ℝ} (hg0 : 0 < gamma_0) (hqt : q_t ≠ 0) (het : 0 < eta_t) (hα : α ≠ 0) (hεt : ε_t ≠ 0) :
  AsymptoticallyEquivalentAlong F (fun k ↦ rateTUpperBound gamma_0 q_t eta_t α ε_t (R_bar k)) (fun
  k ↦ rateTUpperBound gamma_0 q_t eta_t α ε_t (uncorrEnvelopeCorrMatrix (N k))) :=
  (prop4_rateTUpperBound_asymp_rateTLargeArray_along hN htrace hg0 hqt het hα hεt).trans
    (prop4_rateTUpperBound_asymp_rateTLargeArray_along hN
      (tendsto_trace_sq_uncorrEnvelopeCorrMatrix.comp hN) hg0 hqt het hα hεt).symm
/-- Sequential asymptotic equivalence $R_t^*(N) \sim R_{t, u}^*(N)$ as $N \to \infty$. -/
theorem prop6_rateTUpperBound_asymp_uncorrelated {R_bar : ∀ N : ℕ, Matrix (Fin N) (Fin N) ℝ}
  (htrace : Tendsto (fun N : ℕ ↦ (1 / (N : ℝ) ^ 2) * (R_bar N * R_bar N).trace) atTop (nhds
  (Real.pi ^ 2 / 16))) {gamma_0 q_t eta_t α ε_t : ℝ} (hg0 : 0 < gamma_0) (hqt : q_t ≠ 0) (het : 0
  < eta_t) (hα : α ≠ 0) (hεt : ε_t ≠ 0) : AsymptoticallyEquivalent (fun N ↦ rateTUpperBound
  gamma_0 q_t eta_t α ε_t (R_bar N)) (fun N ↦ rateTUpperBound gamma_0 q_t eta_t α ε_t
  (uncorrEnvelopeCorrMatrix N)) :=
  prop6_rateTUpperBound_asymp_uncorrelated_along tendsto_id htrace hg0 hqt het hα hεt
/-- Two-measure equivalence $R_t(k) \sim_F R_{t, u}(k)$ for correlated/uncorrelated laws. -/
theorem prop6_rateT_asymp_uncorrelated_family {ι : Type*} {F : Filter ι} {N : ι → ℕ} (hN : Tendsto
  N F atTop) {Ω₁ Ω₂ : ι → Type*} [∀ k, MeasurableSpace (Ω₁ k)] [∀ k, MeasurableSpace (Ω₂ k)]
  {μ_corr : ∀ k, Measure (Ω₁ k)} {μ_uncorr : ∀ k, Measure (Ω₂ k)} [∀ k, IsProbabilityMeasure
  (μ_corr k)] [∀ k, IsProbabilityMeasure (μ_uncorr k)] {R_bar : ∀ k, Matrix (Fin (N k)) (Fin (N
  k)) ℝ} (htrace : Tendsto (fun k ↦ (1 / (N k : ℝ) ^ 2) * (R_bar k * R_bar k).trace) F (nhds
  (Real.pi ^ 2 / 16))) {H_t : ∀ k, Ω₁ k → ℝ} {H_tu : ∀ k, Ω₂ k → ℝ} {gamma_0 q_t eta_t α ε_t : ℝ}
  (hg0 : 0 < gamma_0) (hqt : q_t ≠ 0) (het : 0 < eta_t) (hα : α ≠ 0) (hεt : ε_t ≠ 0) (hH_int : ∀
  k, Integrable (H_t k) (μ_corr k)) (hH_var_int : ∀ k, Integrable (fun ω ↦ (H_t k ω - ∫ ω', H_t k
  ω' ∂(μ_corr k)) ^ 2) (μ_corr k)) (hH_nn : ∀ k, ∀ᵐ ω ∂(μ_corr k), 0 ≤ H_t k ω) (hH_mean : ∀ k, ∫
  ω, H_t k ω ∂(μ_corr k) = expectedCompositeGain (R_bar k) ε_t) (hvar_scaled : Tendsto (fun k ↦ (1
  / (N k : ℝ) ^ 4) * ∫ ω, (H_t k ω - ∫ ω', H_t k ω' ∂(μ_corr k)) ^ 2 ∂(μ_corr k)) F (nhds 0))
  (hHu_int : ∀ k, Integrable (H_tu k) (μ_uncorr k)) (hHu_var_int : ∀ k, Integrable (fun ω ↦ (H_tu
  k ω - ∫ ω', H_tu k ω' ∂(μ_uncorr k)) ^ 2) (μ_uncorr k)) (hHu_nn : ∀ k, ∀ᵐ ω ∂(μ_uncorr k), 0 ≤
  H_tu k ω) (hHu_mean : ∀ k, ∫ ω, H_tu k ω ∂(μ_uncorr k) = expectedCompositeGain
  (uncorrEnvelopeCorrMatrix (N k)) ε_t) (hvar_u_scaled : Tendsto (fun k ↦ (1 / (N k : ℝ) ^ 4) * ∫
  ω, (H_tu k ω - ∫ ω', H_tu k ω' ∂(μ_uncorr k)) ^ 2 ∂(μ_uncorr k)) F (nhds 0)) :
  AsymptoticallyEquivalentAlong F (fun k ↦ rateT (μ_corr k) gamma_0 q_t eta_t α (H_t k)) (fun k ↦
  rateT (μ_uncorr k) gamma_0 q_t eta_t α (H_tu k)) :=
  (prop5_rateT_asymp_rateTLargeArray_family hN htrace hg0 hqt het hα hεt hH_int hH_var_int hH_nn
    hH_mean hvar_scaled).trans (prop5_rateT_asymp_rateTLargeArray_family hN
      (tendsto_trace_sq_uncorrEnvelopeCorrMatrix.comp hN) hg0 hqt het hα hεt hHu_int hHu_var_int
      hHu_nn hHu_mean hvar_u_scaled).symm
/-- Sequential equivalence $R_t(N) \sim R_{t, u}(N)$ for $\epsilon_t \ne 0$. -/
theorem prop6_rateT_asymp_uncorrelated {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {R_bar : ∀ N : ℕ, Matrix (Fin N) (Fin N) ℝ} (htrace : Tendsto (fun N :
  ℕ ↦ (1 / (N : ℝ) ^ 2) * (R_bar N * R_bar N).trace) atTop (nhds (Real.pi ^ 2 / 16))) {H_t H_tu :
  ℕ → Ω → ℝ} {gamma_0 q_t eta_t α ε_t : ℝ} (hg0 : 0 < gamma_0) (hqt : q_t ≠ 0) (het : 0 < eta_t)
  (hα : α ≠ 0) (hεt : ε_t ≠ 0) (hH_int : ∀ N, Integrable (H_t N) μ) (hH_var_int : ∀ N, Integrable
  (fun ω ↦ (H_t N ω - ∫ ω', H_t N ω' ∂μ) ^ 2) μ) (hH_nn : ∀ N, ∀ᵐ ω ∂μ, 0 ≤ H_t N ω) (hH_mean : ∀
  N, ∫ ω, H_t N ω ∂μ = expectedCompositeGain (R_bar N) ε_t) (hvar_scaled : Tendsto (fun N : ℕ ↦ (1
  / (N : ℝ) ^ 4) * ∫ ω, (H_t N ω - ∫ ω', H_t N ω' ∂μ) ^ 2 ∂μ) atTop (nhds 0)) (hHu_int : ∀ N,
  Integrable (H_tu N) μ) (hHu_var_int : ∀ N, Integrable (fun ω ↦ (H_tu N ω - ∫ ω', H_tu N ω' ∂μ) ^
  2) μ) (hHu_nn : ∀ N, ∀ᵐ ω ∂μ, 0 ≤ H_tu N ω) (hHu_mean : ∀ N, ∫ ω, H_tu N ω ∂μ =
  expectedCompositeGain (uncorrEnvelopeCorrMatrix N) ε_t) (hvar_u_scaled : Tendsto (fun N : ℕ ↦ (1
  / (N : ℝ) ^ 4) * ∫ ω, (H_tu N ω - ∫ ω', H_tu N ω' ∂μ) ^ 2 ∂μ) atTop (nhds 0)) :
  AsymptoticallyEquivalent (fun N ↦ rateT μ gamma_0 q_t eta_t α (H_t N)) (fun N ↦ rateT μ gamma_0
  q_t eta_t α (H_tu N)) :=
  prop6_rateT_asymp_uncorrelated_family tendsto_id htrace hg0 hqt het hα hεt hH_int hH_var_int
    hH_nn hH_mean hvar_scaled hHu_int hHu_var_int hHu_nn hHu_mean hvar_u_scaled
/-- Filter-general OMA equivalence $\tilde{R}_u^*(N(k)) \sim_F \tilde{R}_u^+(N(k))$. -/
theorem remark8_omaRateUpperBound_asymp_omaRateLargeArray_along {ι : Type*} {F : Filter ι} {N : ι
  → ℕ} (hN : Tendsto N F atTop) {R_bar : ∀ k, Matrix (Fin (N k)) (Fin (N k)) ℝ} (htrace : Tendsto
  (fun k ↦ (1 / (N k : ℝ) ^ 2) * (R_bar k * R_bar k).trace) F (nhds (Real.pi ^ 2 / 16))) {gamma_0
  eta_u ε_u : ℝ} (hg0 : 0 < gamma_0) (heu : 0 < eta_u) (hεu : ε_u ≠ 0) :
  AsymptoticallyEquivalentAlong F (fun k ↦ omaRateUpperBound gamma_0 eta_u ε_u (R_bar k)) (fun k ↦
  omaRateLargeArray (N k) gamma_0 eta_u ε_u) :=
  ((prop4_rateTUpperBound_asymp_rateTLargeArray_along hN htrace hg0 one_ne_zero heu one_ne_zero
    hεu).const_mul (by norm_num : (1 / 2 : ℝ) ≠ 0)).congr (fun _ ↦ by simp only
    [omaRateUpperBound_def, rateTUpperBound_def, one_pow, mul_one]) (fun _ ↦ by simp only
    [omaRateLargeArray_def, rateTLargeArray_def, one_pow, mul_one])
/-- Sequential OMA equivalence $\tilde{R}_u^*(N) \sim \tilde{R}_u^+(N)$ as $N \to \infty$. -/
theorem remark8_omaRateUpperBound_asymp_omaRateLargeArray {R_bar : ∀ N : ℕ, Matrix (Fin N) (Fin N)
  ℝ} (htrace : Tendsto (fun N : ℕ ↦ (1 / (N : ℝ) ^ 2) * (R_bar N * R_bar N).trace) atTop (nhds
  (Real.pi ^ 2 / 16))) {gamma_0 eta_u ε_u : ℝ} (hg0 : 0 < gamma_0) (heu : 0 < eta_u) (hεu : ε_u ≠
  0) : AsymptoticallyEquivalent (fun N ↦ omaRateUpperBound gamma_0 eta_u ε_u (R_bar N)) (fun N ↦
  omaRateLargeArray N gamma_0 eta_u ε_u) :=
  remark8_omaRateUpperBound_asymp_omaRateLargeArray_along tendsto_id htrace hg0 heu hεu
/-- Varying-measure OMA equivalence $\tilde{R}_u(k) \sim_F \tilde{R}_u^*(k)$, $\epsilon_u\ne0$. -/
theorem remark8_omaRate_asymp_omaRateUpperBound_family {ι : Type*} {F : Filter ι} {N : ι → ℕ} (hN
  : Tendsto N F atTop) {Ω : ι → Type*} [∀ k, MeasurableSpace (Ω k)] {μ : ∀ k, Measure (Ω k)} [∀ k,
  IsProbabilityMeasure (μ k)] {R_bar : ∀ k, Matrix (Fin (N k)) (Fin (N k)) ℝ} (htrace : Tendsto
  (fun k ↦ (1 / (N k : ℝ) ^ 2) * (R_bar k * R_bar k).trace) F (nhds (Real.pi ^ 2 / 16))) {H_u : ∀
  k, Ω k → ℝ} {gamma_0 eta_u ε_u : ℝ} (hg0 : 0 < gamma_0) (heu : 0 < eta_u) (hεu : ε_u ≠ 0)
  (hH_int : ∀ k, Integrable (H_u k) (μ k)) (hH_var_int : ∀ k, Integrable (fun ω ↦ (H_u k ω - ∫ ω',
  H_u k ω' ∂(μ k)) ^ 2) (μ k)) (hH_nn : ∀ k, ∀ᵐ ω ∂(μ k), 0 ≤ H_u k ω) (hH_mean : ∀ k, ∫ ω, H_u k
  ω ∂(μ k) = expectedCompositeGain (R_bar k) ε_u) (hvar_scaled : Tendsto (fun k ↦ (1 / (N k : ℝ) ^
  4) * ∫ ω, (H_u k ω - ∫ ω', H_u k ω' ∂(μ k)) ^ 2 ∂(μ k)) F (nhds 0)) :
  AsymptoticallyEquivalentAlong F (fun k ↦ omaRate (μ k) gamma_0 eta_u (H_u k)) (fun k ↦
  omaRateUpperBound gamma_0 eta_u ε_u (R_bar k)) :=
  ((prop5_rateT_asymp_rateTUpperBound_family hN htrace hg0 one_ne_zero heu one_ne_zero hεu
    hH_int hH_var_int hH_nn hH_mean hvar_scaled).const_mul (by norm_num : (1 / 2 : ℝ) ≠ 0)).congr
    (fun _ ↦ by simp only [omaRate_def, omaSNR_def, rateT_def, postSNR_T_def, one_pow, mul_one])
    (fun _ ↦ by simp only [omaRateUpperBound_def, rateTUpperBound_def, one_pow, mul_one])
/-- Sequential OMA equivalence $\tilde{R}_u(N) \sim \tilde{R}_u^*(N)$ as $N \to \infty$. -/
theorem remark8_omaRate_asymp_omaRateUpperBound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {R_bar : ∀ N : ℕ, Matrix (Fin N) (Fin N) ℝ} (htrace : Tendsto (fun N :
  ℕ ↦ (1 / (N : ℝ) ^ 2) * (R_bar N * R_bar N).trace) atTop (nhds (Real.pi ^ 2 / 16))) {H_u : ℕ → Ω
  → ℝ} {gamma_0 eta_u ε_u : ℝ} (hg0 : 0 < gamma_0) (heu : 0 < eta_u) (hεu : ε_u ≠ 0) (hH_int : ∀
  N, Integrable (H_u N) μ) (hH_var_int : ∀ N, Integrable (fun ω ↦ (H_u N ω - ∫ ω', H_u N ω' ∂μ) ^
  2) μ) (hH_nn : ∀ N, ∀ᵐ ω ∂μ, 0 ≤ H_u N ω) (hH_mean : ∀ N, ∫ ω, H_u N ω ∂μ =
  expectedCompositeGain (R_bar N) ε_u) (hvar_scaled : Tendsto (fun N : ℕ ↦ (1 / (N : ℝ) ^ 4) * ∫
  ω, (H_u N ω - ∫ ω', H_u N ω' ∂μ) ^ 2 ∂μ) atTop (nhds 0)) : AsymptoticallyEquivalent (fun N ↦
  omaRate μ gamma_0 eta_u (H_u N)) (fun N ↦ omaRateUpperBound gamma_0 eta_u ε_u (R_bar N)) :=
  remark8_omaRate_asymp_omaRateUpperBound_family tendsto_id htrace hg0 heu hεu hH_int
  hH_var_int hH_nn hH_mean hvar_scaled
/-- Varying-measure OMA equivalence $\tilde{R}_u(k) \sim_F \tilde{R}_u^+(N(k))$. -/
theorem remark8_omaRate_asymp_omaRateLargeArray_family {ι : Type*} {F : Filter ι} {N : ι → ℕ} (hN
  : Tendsto N F atTop) {Ω : ι → Type*} [∀ k, MeasurableSpace (Ω k)] {μ : ∀ k, Measure (Ω k)} [∀ k,
  IsProbabilityMeasure (μ k)] {R_bar : ∀ k, Matrix (Fin (N k)) (Fin (N k)) ℝ} (htrace : Tendsto
  (fun k ↦ (1 / (N k : ℝ) ^ 2) * (R_bar k * R_bar k).trace) F (nhds (Real.pi ^ 2 / 16))) {H_u : ∀
  k, Ω k → ℝ} {gamma_0 eta_u ε_u : ℝ} (hg0 : 0 < gamma_0) (heu : 0 < eta_u) (hεu : ε_u ≠ 0)
  (hH_int : ∀ k, Integrable (H_u k) (μ k)) (hH_var_int : ∀ k, Integrable (fun ω ↦ (H_u k ω - ∫ ω',
  H_u k ω' ∂(μ k)) ^ 2) (μ k)) (hH_nn : ∀ k, ∀ᵐ ω ∂(μ k), 0 ≤ H_u k ω) (hH_mean : ∀ k, ∫ ω, H_u k
  ω ∂(μ k) = expectedCompositeGain (R_bar k) ε_u) (hvar_scaled : Tendsto (fun k ↦ (1 / (N k : ℝ) ^
  4) * ∫ ω, (H_u k ω - ∫ ω', H_u k ω' ∂(μ k)) ^ 2 ∂(μ k)) F (nhds 0)) :
  AsymptoticallyEquivalentAlong F (fun k ↦ omaRate (μ k) gamma_0 eta_u (H_u k)) (fun k ↦
  omaRateLargeArray (N k) gamma_0 eta_u ε_u) :=
  (remark8_omaRate_asymp_omaRateUpperBound_family hN htrace hg0 heu hεu hH_int hH_var_int hH_nn
    hH_mean hvar_scaled).trans
    (remark8_omaRateUpperBound_asymp_omaRateLargeArray_along hN htrace hg0 heu hεu)
/-- Sequential OMA equivalence $\tilde{R}_u(N) \sim \tilde{R}_u^+(N)$ as $N \to \infty$. -/
theorem remark8_omaRate_asymp_omaRateLargeArray {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {R_bar : ∀ N : ℕ, Matrix (Fin N) (Fin N) ℝ} (htrace : Tendsto (fun N :
  ℕ ↦ (1 / (N : ℝ) ^ 2) * (R_bar N * R_bar N).trace) atTop (nhds (Real.pi ^ 2 / 16))) {H_u : ℕ → Ω
  → ℝ} {gamma_0 eta_u ε_u : ℝ} (hg0 : 0 < gamma_0) (heu : 0 < eta_u) (hεu : ε_u ≠ 0) (hH_int : ∀
  N, Integrable (H_u N) μ) (hH_var_int : ∀ N, Integrable (fun ω ↦ (H_u N ω - ∫ ω', H_u N ω' ∂μ) ^
  2) μ) (hH_nn : ∀ N, ∀ᵐ ω ∂μ, 0 ≤ H_u N ω) (hH_mean : ∀ N, ∫ ω, H_u N ω ∂μ =
  expectedCompositeGain (R_bar N) ε_u) (hvar_scaled : Tendsto (fun N : ℕ ↦ (1 / (N : ℝ) ^ 4) * ∫
  ω, (H_u N ω - ∫ ω', H_u N ω' ∂μ) ^ 2 ∂μ) atTop (nhds 0)) : AsymptoticallyEquivalent (fun N ↦
  omaRate μ gamma_0 eta_u (H_u N)) (fun N ↦ omaRateLargeArray N gamma_0 eta_u ε_u) :=
  remark8_omaRate_asymp_omaRateLargeArray_family tendsto_id htrace hg0 heu hεu hH_int hH_var_int
    hH_nn hH_mean hvar_scaled
/-- Two-measure OMA equivalence $\tilde{R}_u(k) \sim_F \tilde{R}_{u, \mathrm{uncorr}}(k)$. -/
theorem remark8_omaRate_asymp_uncorrelated_family {ι : Type*} {F : Filter ι} {N : ι → ℕ} (hN :
  Tendsto N F atTop) {Ω₁ Ω₂ : ι → Type*} [∀ k, MeasurableSpace (Ω₁ k)] [∀ k, MeasurableSpace (Ω₂
  k)] {μ_corr : ∀ k, Measure (Ω₁ k)} {μ_uncorr : ∀ k, Measure (Ω₂ k)} [∀ k, IsProbabilityMeasure
  (μ_corr k)] [∀ k, IsProbabilityMeasure (μ_uncorr k)] {R_bar : ∀ k, Matrix (Fin (N k)) (Fin (N
  k)) ℝ} (htrace : Tendsto (fun k ↦ (1 / (N k : ℝ) ^ 2) * (R_bar k * R_bar k).trace) F (nhds
  (Real.pi ^ 2 / 16))) {H_u : ∀ k, Ω₁ k → ℝ} {H_uu : ∀ k, Ω₂ k → ℝ} {gamma_0 eta_u ε_u : ℝ} (hg0 :
  0 < gamma_0) (heu : 0 < eta_u) (hεu : ε_u ≠ 0) (hH_int : ∀ k, Integrable (H_u k) (μ_corr k))
  (hH_var_int : ∀ k, Integrable (fun ω ↦ (H_u k ω - ∫ ω', H_u k ω' ∂(μ_corr k)) ^ 2) (μ_corr k))
  (hH_nn : ∀ k, ∀ᵐ ω ∂(μ_corr k), 0 ≤ H_u k ω) (hH_mean : ∀ k, ∫ ω, H_u k ω ∂(μ_corr k) =
  expectedCompositeGain (R_bar k) ε_u) (hvar_scaled : Tendsto (fun k ↦ (1 / (N k : ℝ) ^ 4) * ∫ ω,
  (H_u k ω - ∫ ω', H_u k ω' ∂(μ_corr k)) ^ 2 ∂(μ_corr k)) F (nhds 0)) (hHu_int : ∀ k, Integrable
  (H_uu k) (μ_uncorr k)) (hHu_var_int : ∀ k, Integrable (fun ω ↦ (H_uu k ω - ∫ ω', H_uu k ω'
  ∂(μ_uncorr k)) ^ 2) (μ_uncorr k)) (hHu_nn : ∀ k, ∀ᵐ ω ∂(μ_uncorr k), 0 ≤ H_uu k ω) (hHu_mean : ∀
  k, ∫ ω, H_uu k ω ∂(μ_uncorr k) = expectedCompositeGain (uncorrEnvelopeCorrMatrix (N k)) ε_u)
  (hvar_u_scaled : Tendsto (fun k ↦ (1 / (N k : ℝ) ^ 4) * ∫ ω, (H_uu k ω - ∫ ω', H_uu k ω'
  ∂(μ_uncorr k)) ^ 2 ∂(μ_uncorr k)) F (nhds 0)) : AsymptoticallyEquivalentAlong F (fun k ↦ omaRate
  (μ_corr k) gamma_0 eta_u (H_u k)) (fun k ↦ omaRate (μ_uncorr k) gamma_0 eta_u (H_uu k)) :=
  (remark8_omaRate_asymp_omaRateLargeArray_family hN htrace hg0 heu hεu hH_int hH_var_int hH_nn
    hH_mean hvar_scaled).trans (remark8_omaRate_asymp_omaRateLargeArray_family hN
      (tendsto_trace_sq_uncorrEnvelopeCorrMatrix.comp hN) hg0 heu hεu hHu_int hHu_var_int hHu_nn
      hHu_mean hvar_u_scaled).symm
/-- Sequential OMA equivalence $\tilde{R}_u(N) \sim \tilde{R}_{u, \mathrm{uncorr}}(N)$. -/
theorem remark8_omaRate_asymp_uncorrelated {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {R_bar : ∀ N : ℕ, Matrix (Fin N) (Fin N) ℝ} (htrace : Tendsto (fun N :
  ℕ ↦ (1 / (N : ℝ) ^ 2) * (R_bar N * R_bar N).trace) atTop (nhds (Real.pi ^ 2 / 16))) {H_u H_uu :
  ℕ → Ω → ℝ} {gamma_0 eta_u ε_u : ℝ} (hg0 : 0 < gamma_0) (heu : 0 < eta_u) (hεu : ε_u ≠ 0) (hH_int
  : ∀ N, Integrable (H_u N) μ) (hH_var_int : ∀ N, Integrable (fun ω ↦ (H_u N ω - ∫ ω', H_u N ω'
  ∂μ) ^ 2) μ) (hH_nn : ∀ N, ∀ᵐ ω ∂μ, 0 ≤ H_u N ω) (hH_mean : ∀ N, ∫ ω, H_u N ω ∂μ =
  expectedCompositeGain (R_bar N) ε_u) (hvar_scaled : Tendsto (fun N : ℕ ↦ (1 / (N : ℝ) ^ 4) * ∫
  ω, (H_u N ω - ∫ ω', H_u N ω' ∂μ) ^ 2 ∂μ) atTop (nhds 0)) (hHu_int : ∀ N, Integrable (H_uu N) μ)
  (hHu_var_int : ∀ N, Integrable (fun ω ↦ (H_uu N ω - ∫ ω', H_uu N ω' ∂μ) ^ 2) μ) (hHu_nn : ∀ N,
  ∀ᵐ ω ∂μ, 0 ≤ H_uu N ω) (hHu_mean : ∀ N, ∫ ω, H_uu N ω ∂μ = expectedCompositeGain
  (uncorrEnvelopeCorrMatrix N) ε_u) (hvar_u_scaled : Tendsto (fun N : ℕ ↦ (1 / (N : ℝ) ^ 4) * ∫ ω,
  (H_uu N ω - ∫ ω', H_uu N ω' ∂μ) ^ 2 ∂μ) atTop (nhds 0)) : AsymptoticallyEquivalent (fun N ↦
  omaRate μ gamma_0 eta_u (H_u N)) (fun N ↦ omaRate μ gamma_0 eta_u (H_uu N)) :=
  remark8_omaRate_asymp_uncorrelated_family tendsto_id htrace hg0 heu hεu hH_int hH_var_int hH_nn
    hH_mean hvar_scaled hHu_int hHu_var_int hHu_nn hHu_mean hvar_u_scaled

end Papers.arxiv_2112_11512
