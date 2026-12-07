module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yun Kuen Cheung, Stefanos Leonardos,
   Georgios Piliouras, "Learning in Markets: Greed Leads to Chaos but Following the Price is
   Right", arXiv:2103.08529 (v2), https://arxiv.org/abs/2103.08529. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2103_08529.Defs
import PaperLib.Dynamics.Interval.Covering
import PaperLib.Dynamics.Interval.Horseshoe.LiYorke
import PaperLib.Dynamics.IntervalMap.Sharkovskii
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Symmetric Gradient Ascent, Invariant Intervals, Period-Three Points, and Li-Yorke Chaos

Formalization of the gradient ascent chaos results in `arXiv:2103.08529v2` under standard Lean
axioms: symmetric Cournot reduction (`eq:grad_ascent`), normal-form conjugacy (`gaNormMap`),
equivalence with `Dynamics.IsLiYorkeChaoticOn` (`def:liyorke`), Lemma 13 (`lem:invariant`),
Proposition 14 (`lem:periodic_3`), and Theorem 6 (`thm:liyorke`).
-/

public section
namespace Papers.arxiv_2103_08529
open Set Filter Topology BigOperators

/-! ### Symmetric Gradient Ascent Reduction and Normal-Form Rescaling -/
private lemma deriv_oneGoodUtility_const {n : ℕ} (α : ℝ) {x : ℝ} (hx : x ≠ 0) (i : Fin n) :
    deriv (fun z ↦ oneGoodUtility α i (Function.update (fun _ : Fin n ↦ x) i z)) x =
      ((n : ℝ) - 1) / ((n : ℝ) ^ 2 * x) - α := by
  have hn_pos : 0 < n := Nat.pos_of_ne_zero fun h0 ↦ Fin.elim0 (h0 ▸ i)
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
  let S : ℝ := ((n : ℝ) - 1) * x; have hden : x + S = (n : ℝ) * x := (by dsimp only [S]; ring)
  have hd : HasDerivAt (fun z ↦ z / (z + S) - α * z)
      ((1 * (x + S) - x * 1) / (x + S) ^ 2 - α * 1) x := ((hasDerivAt_id x).div
    ((hasDerivAt_id x).add_const S) (hden ▸ mul_ne_zero hn_ne hx)).sub
    ((hasDerivAt_id x).const_mul α)
  rw [show (fun z ↦ oneGoodUtility α i (Function.update (fun _ : Fin n ↦ x) i z)) =
      fun z ↦ z / (z + S) - α * z by
    funext z; rw [oneGoodUtility_apply, Function.update_self, Finset.sum_update_of_mem
      (Finset.mem_univ i), ← Finset.erase_eq, Finset.sum_const, Finset.card_erase_of_mem
      (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub hn_pos,
      Nat.cast_one], hd.deriv, hden]; field_simp [hn_ne, hx]
/-- On positive symmetric profiles $x_i = x$ ($x > 0$), `gaMultiStep` reduces to `gaSymmStep`. -/
theorem gaMultiStep_const_eq {n : ℕ} (α η : ℝ) {x : ℝ} (hx : 0 < x) :
    gaMultiStep (n := n) α η (fun _ : Fin n ↦ x) = fun _ ↦ gaSymmStep n α η x := by
  funext i; rw [gaMultiStep_apply, deriv_oneGoodUtility_const α hx.ne' i, gaSymmStep_apply]
/-- Along positive symmetric trajectories, `gaMultiStep` iterates agree with `gaSymmStep`. -/
theorem gaMultiStep_iter_const_eq {n : ℕ} (α η : ℝ) {x₀ : ℝ} (t : ℕ)
    (hpos : ∀ s < t, 0 < (gaSymmStep n α η)^[s] x₀) :
    (gaMultiStep (n := n) α η)^[t] (fun _ : Fin n ↦ x₀) = fun _ ↦ (gaSymmStep n α η)^[t] x₀ := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih fun s hs ↦
      hpos s (Nat.lt_succ_of_lt hs), gaMultiStep_const_eq α η (hpos t (Nat.lt_succ_self t))]
/-- Dimensionless normal-form map $g_c(y) = y + c / y - c$ conjugate to `gaSymmStep n α η`. -/
noncomputable def gaNormMap (c y : ℝ) : ℝ := y + c / y - c
/-- Definitional characterization of `gaNormMap`. -/
theorem gaNormMap_def (c : ℝ) : gaNormMap c = fun y ↦ y + c / y - c := by rfl
/-- Pointwise evaluation of `gaNormMap`. -/
@[simp, grind =] theorem gaNormMap_apply (c y : ℝ) : gaNormMap c y = y + c / y - c := by rfl
private lemma gaNormMap_div {c a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    gaNormMap c (a / b) = (a ^ 2 - c * a * b + c * b ^ 2) / (a * b) := by
  rw [gaNormMap_apply, eq_div_iff (mul_ne_zero ha hb)]; field_simp [ha, hb]; ring
private lemma continuousOn_gaNormMap {c : ℝ} {X : Set ℝ} (hX : X ⊆ Ioi 0) :
    ContinuousOn (gaNormMap c) X := by
  rw [gaNormMap_def]; exact (continuousOn_id.add (continuousOn_const.div continuousOn_id
    fun _ hy ↦ (hX hy).ne')).sub continuousOn_const
private noncomputable def gaClamp (c m y : ℝ) : ℝ := gaNormMap c (max y m)
private lemma continuous_gaClamp (c : ℝ) {m : ℝ} (hm : 0 < m) : Continuous (gaClamp c m) :=
  ((continuous_id.max continuous_const).add (continuous_const.div
    (continuous_id.max continuous_const) fun y ↦ (hm.trans_le (le_max_right y m)).ne')).sub
    continuous_const
private lemma gaClamp_eq {c m y : ℝ} (hy : m ≤ y) : gaClamp c m y = gaNormMap c y := by
  dsimp only [gaClamp]; rw [max_eq_left hy]
/-- Linear conjugacy relating `gaSymmStep n α η` ($n \ge 2$, $\alpha > 0$) to `gaNormMap c`. -/
theorem gaSymmStep_scale_eq {n : ℕ} (hn : 2 ≤ n) {α : ℝ} (hα : 0 < α) (η : ℝ) {y : ℝ} (hy : y ≠ 0) :
    gaSymmStep n α η ((((n : ℝ) - 1) / ((n : ℝ) ^ 2 * α)) * y) = (((n : ℝ) - 1) /
      ((n : ℝ) ^ 2 * α)) * gaNormMap (((n : ℝ) ^ 2 * α ^ 2 / ((n : ℝ) - 1)) * η) y := by
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have hn0 : (n : ℝ) ≠ 0 := (by linarith); have hn1 : (n : ℝ) - 1 ≠ 0 := (by linarith)
  rw [gaSymmStep_apply, gaNormMap_apply]
  field_simp [hn0, hn1, hα.ne', hy]; ring
/-- Two-firm ($n = 2$) linear conjugacy between `gaTwoStep α η` and `gaNormMap (4 * α^2 * η)`. -/
theorem gaTwoStep_scale_eq {α : ℝ} (hα : 0 < α) (η : ℝ) {y : ℝ} (hy : y ≠ 0) :
    gaTwoStep α η (y / (4 * α)) = gaNormMap (4 * α ^ 2 * η) y / (4 * α) := by
  rw [gaTwoStep_apply, gaNormMap_apply]
  field_simp [hα.ne', hy]; ring
private lemma gaTwoStep_iter_scale_eq {α : ℝ} (hα : 0 < α) (η : ℝ) (t : ℕ) {y : ℝ}
    (hy : ∀ k < t, (gaNormMap (4 * α ^ 2 * η))^[k] y ≠ 0) :
    (gaTwoStep α η)^[t] (y / (4 * α)) = (gaNormMap (4 * α ^ 2 * η))^[t] y / (4 * α) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      ih fun k hk ↦ hy k (Nat.lt_succ_of_lt hk),
      gaTwoStep_scale_eq hα η (hy t (Nat.lt_succ_self t))]

/-! ### Equivalence Between Paper Li-Yorke Chaos and `Dynamics.IsLiYorkeChaoticOn` -/
private lemma liminf_limsup_iff_pair {f : ℝ → ℝ} {X : Set ℝ} (hX : IsCompact X)
    (hmaps : MapsTo f X X) {x x' : ℝ} (hx : x ∈ X) (hx' : x' ∈ X) :
    (liminf (fun t : ℕ ↦ |f^[t] x - f^[t] x'|) atTop = 0 ∧
      0 < limsup (fun t : ℕ ↦ |f^[t] x - f^[t] x'|) atTop) ↔
      Dynamics.IsMetricLiYorkePair f x x' := by
  let u (t : ℕ) : ℝ := |f^[t] x - f^[t] x'|; have hu0 : ∀ t, 0 ≤ u t := fun _ ↦ abs_nonneg _
  have huD : ∀ t, u t ≤ Metric.diam X := fun t ↦ by
    simpa only [u, ← Real.dist_eq] using
      Metric.dist_le_diam_of_mem hX.isBounded ((hmaps.iterate t) hx) ((hmaps.iterate t) hx')
  have hge : atTop.IsBoundedUnder (· ≥ ·) u := ⟨0, eventually_map.mpr (Eventually.of_forall hu0)⟩
  have hle : atTop.IsBoundedUnder (· ≤ ·) u := ⟨_, eventually_map.mpr (Eventually.of_forall huD)⟩
  rw [Dynamics.isMetricLiYorkePair_iff]
  refine ⟨fun ⟨hinf, hsup⟩ ↦ ⟨fun ε hε N ↦ ?_, limsup u atTop / 2, half_pos hsup, fun N ↦ ?_⟩,
    fun ⟨hprox, δ, hδ, hsep⟩ ↦ ⟨?_, ?_⟩⟩
  · obtain ⟨n, hn, h⟩ := frequently_atTop.mp (frequently_lt_of_liminf_lt hle.isCobounded_ge
      (by linarith)) N; exact ⟨n, hn, Real.dist_eq _ _ ▸ h⟩
  · obtain ⟨n, hn, h⟩ := frequently_atTop.mp (frequently_lt_of_lt_limsup hge.isCobounded_le
      (half_lt_self hsup)) N; exact ⟨n, hn, Real.dist_eq _ _ ▸ h.le⟩
  · refine le_antisymm ?_ (le_liminf_of_le hle.isCobounded_ge (Eventually.of_forall hu0))
    by_contra! hpos; obtain ⟨N, hN⟩ := eventually_atTop.mp
      (eventually_lt_of_lt_liminf (half_lt_self hpos) hge)
    obtain ⟨n, hn, h⟩ := hprox (liminf u atTop / 2) (half_pos hpos) N
    exact (hN n hn).not_gt (Real.dist_eq _ _ ▸ h)
  · refine hδ.trans_le (le_limsup_of_frequently_le (frequently_atTop.mpr fun N ↦ ?_) hle)
    obtain ⟨n, hn, h⟩ := hsep N; exact ⟨n, hn, Real.dist_eq _ _ ▸ h⟩
/-- Characterization of `IsPaperLiYorkeChaoticOn` (`def:liyorke`) via
`Dynamics.IsLiYorkeChaoticOn` and realization of all positive minimal periods. -/
theorem isPaperLiYorkeChaoticOn_iff {f : ℝ → ℝ} {X : Set ℝ} :
    IsPaperLiYorkeChaoticOn f X ↔ X.Nonempty ∧ IsCompact X ∧ MapsTo f X X ∧ ContinuousOn f X ∧
      (∀ k : ℕ, 1 ≤ k → ∃ x ∈ X, Function.minimalPeriod f x = k) ∧
      Dynamics.IsLiYorkeChaoticOn f X := by
  rw [isPaperLiYorkeChaoticOn_def, Dynamics.isLiYorkeChaoticOn_iff]
  refine ⟨fun ⟨hne, hK, hm, hc, hp, S, hSX, hcnt, hscr⟩ ↦ ⟨hne, hK, hm, hc, hp, S, hSX, hcnt,
      Dynamics.isScrambledSet_iff.mpr fun x hx y hy hxy ↦
        (liminf_limsup_iff_pair hK hm (hSX hx) (hSX hy)).mp (hscr hx hy hxy)⟩,
    fun ⟨hne, hK, hm, hc, hp, S, hSX, hcnt, hscr⟩ ↦ ⟨hne, hK, hm, hc, hp, S, hSX, hcnt,
      fun x hx y hy hxy ↦ (liminf_limsup_iff_pair hK hm (hSX hx) (hSX hy)).mpr
        ((Dynamics.isScrambledSet_iff.mp hscr) hx hy hxy)⟩⟩
private lemma minPer_of_iter_eq {f g : ℝ → ℝ} {x y : ℝ}
    (hiff : ∀ t : ℕ, f^[t] x = x ↔ g^[t] y = y) {k : ℕ} (hk : 1 ≤ k)
    (hy : Function.minimalPeriod g y = k) : Function.minimalPeriod f x = k := by
  have hpf : Function.IsPeriodicPt f k x :=
    (hiff k).mpr (hy ▸ Function.isPeriodicPt_minimalPeriod g y)
  have hpg : Function.IsPeriodicPt g (Function.minimalPeriod f x) y :=
    (hiff (Function.minimalPeriod f x)).mp (Function.isPeriodicPt_minimalPeriod f x)
  exact le_antisymm (hpf.minimalPeriod_le hk)
    (hy ▸ hpg.minimalPeriod_le (hpf.minimalPeriod_pos hk))
/-- Positive linear-scaling transport for `IsPaperLiYorkeChaoticOn`. -/
theorem IsPaperLiYorkeChaoticOn.scale_image {f g : ℝ → ℝ} {Y : Set ℝ} {s : ℝ} (hs : 0 < s)
    (hconj : ∀ y ∈ Y, f (s * y) = s * g y) (hY : IsPaperLiYorkeChaoticOn g Y) :
    IsPaperLiYorkeChaoticOn f ((fun y ↦ s * y) '' Y) := by
  obtain ⟨hne, hK, hm, hc, hp, hly⟩ := isPaperLiYorkeChaoticOn_iff.mp hY; have hs0 := hs.ne'
  let mulS (y : ℝ) : ℝ := s * y; let mulInv (x : ℝ) : ℝ := s⁻¹ * x
  have hmulS : Continuous mulS := continuous_const.mul continuous_id
  have hmulI : Continuous mulInv := continuous_const.mul continuous_id
  have hiter : ∀ t : ℕ, ∀ y ∈ Y, f^[t] (s * y) = s * g^[t] y := fun t ↦ by
    induction t with
    | zero => intro _ _; rfl
    | succ t ih => intro y hy; rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        ih y hy, hconj (g^[t] y) ((hm.iterate t) hy)]
  refine isPaperLiYorkeChaoticOn_iff.mpr ⟨hne.image _, hK.image hmulS, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨y, hy, rfl⟩; exact ⟨g y, hm hy, (hconj y hy).symm⟩
  · have hmi : MapsTo mulInv (mulS '' Y) Y := by
      rintro _ ⟨y, hy, rfl⟩; dsimp only [mulInv, mulS]; simpa [hs0] using hy
    refine (hmulS.continuousOn.comp (hc.comp hmulI.continuousOn hmi) (mapsTo_univ _ _)).congr ?_
    rintro _ ⟨y, hy, rfl⟩; dsimp only [Function.comp_apply, mulS, mulInv]
    rw [inv_mul_cancel_left₀ hs0 y, hconj y hy]
  · intro k hk; obtain ⟨y, hyY, hp'⟩ := hp k hk; exact ⟨s * y, mem_image_of_mem _ hyY,
      minPer_of_iter_eq (fun t ↦ by rw [hiter t y hyY, mul_right_inj' hs0]) hk hp'⟩
  · obtain ⟨S, hSY, hcnt, hscr⟩ := Dynamics.isLiYorkeChaoticOn_iff.mp hly
    have hsub : S ⊆ mulInv '' (mulS '' S) := fun y hy ↦
      ⟨mulS y, mem_image_of_mem mulS hy, inv_mul_cancel_left₀ hs0 y⟩
    refine Dynamics.isLiYorkeChaoticOn_iff.mpr ⟨mulS '' S, image_mono hSY, fun hcnt' ↦
      hcnt (Set.Countable.mono hsub (hcnt'.image mulInv)), Dynamics.isScrambledSet_iff.mpr ?_⟩
    rintro _ ⟨y₁, hy₁, rfl⟩ _ ⟨y₂, hy₂, rfl⟩ hne_mul
    obtain ⟨hprox, δ, hδ, hsep⟩ := Dynamics.isMetricLiYorkePair_iff.mp
      ((Dynamics.isScrambledSet_iff.mp hscr) hy₁ hy₂ fun hEq ↦ hne_mul (congrArg mulS hEq))
    have hdist n : dist (f^[n] (s * y₁)) (f^[n] (s * y₂)) = s * dist (g^[n] y₁) (g^[n] y₂) := by
      rw [hiter n y₁ (hSY hy₁), hiter n y₂ (hSY hy₂), Real.dist_eq, Real.dist_eq, ← mul_sub,
        abs_mul, abs_of_pos hs]
    refine Dynamics.isMetricLiYorkePair_iff.mpr
      ⟨fun ε hε N ↦ ?_, s * δ, mul_pos hs hδ, fun N ↦ ?_⟩
    · obtain ⟨n, hn, h⟩ := hprox (ε / s) (div_pos hε hs) N
      exact ⟨n, hn, (hdist n).symm ▸ (lt_div_iff₀' hs).mp h⟩
    · obtain ⟨n, hn, h⟩ := hsep N
      exact ⟨n, hn, (hdist n).symm ▸ mul_le_mul_of_nonneg_left h hs.le⟩

/-! ### Lemma 13: Invariant Interval of Two-Firm Gradient Ascent -/
private noncomputable def nL (s : ℝ) : ℝ := s * (2 - s)
private noncomputable def nU (s : ℝ) : ℝ := s * (2 * s ^ 2 - 6 * s + 5) / (2 - s)
private lemma norm_bds {s : ℝ} (hs_pos : 0 < s) (hs_sq : 3 ≤ s ^ 2) (hs_lt : s < 2) :
    1 < s ∧ 0 < nL s ∧ nL s < 1 ∧ s < s ^ 2 ∧ s ^ 2 < nU s := by
  have hs1 : 1 < s := by nlinarith
  refine ⟨hs1, mul_pos hs_pos (sub_pos.mpr hs_lt),
    by dsimp only [nL]; nlinarith [sq_pos_of_pos (sub_pos.mpr hs1)], by nlinarith, ?_⟩
  dsimp only [nU]; rw [lt_div_iff₀ (sub_pos.mpr hs_lt)]
  linarith [mul_pos (mul_pos hs_pos (sub_pos.mpr hs1)) (show 0 < 3 * s - 5 by nlinarith),
    show s * (2 * s ^ 2 - 6 * s + 5) - s ^ 2 * (2 - s) = s * (s - 1) * (3 * s - 5) by ring]
private lemma gaNormMap_ge_nL {s y : ℝ} (hy : 0 < y) :
    nL s ≤ gaNormMap (s ^ 2) y ∧ (gaNormMap (s ^ 2) y = nL s → y = s) := by
  rw [gaNormMap_apply]; dsimp only [nL]
  have hd : y + s ^ 2 / y - s ^ 2 - s * (2 - s) = (y - s) ^ 2 / y := by field_simp [hy.ne']; ring
  exact ⟨by linarith [div_nonneg (sq_nonneg (y - s)) hy.le], fun hEq ↦ sub_eq_zero.mp
    (sq_eq_zero_iff.mp ((div_eq_zero_iff.mp (by linarith)).resolve_right hy.ne'))⟩
private lemma gaNormMap_nL_eq {s : ℝ} (hs : 0 < s) (hs_lt : s < 2) :
    gaNormMap (s ^ 2) (nL s) = nU s := by
  rw [gaNormMap_apply]; dsimp only [nL, nU]; field_simp [hs.ne', (sub_pos.mpr hs_lt).ne']; ring
private lemma mapsTo_gaNormMap_Icc {s : ℝ} (hs1 : 1 < s) (hs_lt : s < 2) :
    MapsTo (gaNormMap (s ^ 2)) (Icc (nL s) (nU s)) (Icc (nL s) (nU s)) ∧
      ∀ y ∈ Icc (nL s) (nU s), gaNormMap (s ^ 2) y = nU s → y = nL s := by
  have hs_pos : 0 < s := zero_lt_one.trans hs1
  have hL_pos : 0 < nL s := mul_pos hs_pos (sub_pos.mpr hs_lt)
  have hstep : ∀ y ∈ Icc (nL s) (nU s), 0 < y ∧ gaNormMap (s ^ 2) y ≤ nU s ∧
      (gaNormMap (s ^ 2) y = nU s → y = nL s) := fun y hy ↦ by
    have hy_pos : 0 < y := hL_pos.trans_le hy.1
    rw [← gaNormMap_nL_eq hs_pos hs_lt, gaNormMap_apply, gaNormMap_apply]
    have hdiff : nL s + s ^ 2 / nL s - s ^ 2 - (y + s ^ 2 / y - s ^ 2) =
        (y - nL s) * (s ^ 2 - y * nL s) / (y * nL s) := by
      field_simp [hy_pos.ne', hL_pos.ne']; ring
    have hprod_lt : y * nL s < s ^ 2 := by
      have hle := mul_le_mul_of_nonneg_right hy.2 hL_pos.le
      rw [show nU s * nL s = s ^ 2 * (2 * s ^ 2 - 6 * s + 5) by
        dsimp only [nU, nL]; field_simp [(sub_pos.mpr hs_lt).ne']] at hle
      linarith [mul_pos (sq_pos_of_pos hs_pos) (mul_pos (sub_pos.mpr hs1) (sub_pos.mpr hs_lt)),
        show s ^ 2 - s ^ 2 * (2 * s ^ 2 - 6 * s + 5) = 2 * s ^ 2 * (s - 1) * (2 - s) by ring]
    refine ⟨hy_pos, by linarith [hdiff, div_nonneg (mul_nonneg (sub_nonneg.mpr hy.1)
      (sub_pos.mpr hprod_lt).le) (mul_pos hy_pos hL_pos).le], fun hEq ↦ sub_eq_zero.mp
      ((mul_eq_zero.mp ((div_eq_zero_iff.mp (by linarith)).resolve_right
        (mul_pos hy_pos hL_pos).ne')).resolve_right (sub_pos.mpr hprod_lt).ne')⟩
  exact ⟨fun y hy ↦ ⟨(gaNormMap_ge_nL (hstep y hy).1).1, (hstep y hy).2.1⟩,
    fun y hy ↦ (hstep y hy).2.2⟩
private lemma step_gen {α η : ℝ} (hα : 0 < α) (hη : 0 < η) (hη_lt : η < 1 / α ^ 2) :
    let s := 2 * α * Real.sqrt η
    0 < s ∧ s < 2 ∧ s ^ 2 = 4 * α ^ 2 * η ∧ Real.sqrt η / 2 = s / (4 * α) ∧
      invIntervalLower α η = nL s / (4 * α) ∧ invIntervalUpper α η = nU s / (4 * α) := by
  intro s; have h4α : 4 * α ≠ 0 := (by positivity : 0 < 4 * α).ne'
  have hs_sq : s ^ 2 = 4 * α ^ 2 * η := by dsimp only [s]; rw [mul_pow, Real.sq_sqrt hη.le]; ring
  have hs_lt2 : s < 2 := by nlinarith [hs_sq, (lt_div_iff₀ (pow_pos hα 2)).mp hη_lt]
  have h1m : 1 - α * Real.sqrt η ≠ 0 := by
    linarith [show 2 * (1 - α * Real.sqrt η) = 2 - s by dsimp only [s]; ring]
  refine ⟨mul_pos (mul_pos two_pos hα) (Real.sqrt_pos.mpr hη), hs_lt2, hs_sq,
    by dsimp only [s]; rw [div_eq_div_iff two_ne_zero h4α]; ring,
    by rw [invIntervalLower_def]; dsimp only [nL, s]; rw [eq_div_iff h4α]; ring, ?_⟩
  rw [invIntervalUpper_def]; dsimp only [nU, s]; rw [div_mul_eq_mul_div, div_div, div_eq_div_iff
    (mul_ne_zero four_ne_zero h1m) (mul_ne_zero (sub_pos.mpr hs_lt2).ne' h4α),
    show 8 * α ^ 2 * η = 8 * α ^ 2 * Real.sqrt η ^ 2 by rw [Real.sq_sqrt hη.le]]; ring
private lemma step_ge3 {α η : ℝ} (hα : 0 < α) (hη : 3 / (4 * α ^ 2) ≤ η) :
    0 < η ∧ 3 ≤ (2 * α * Real.sqrt η) ^ 2 := by
  have h0 : 0 < η := lt_of_lt_of_le (by positivity) hη; refine ⟨h0, ?_⟩
  rw [mul_pow, Real.sq_sqrt h0.le]; linarith [(div_le_iff₀ (by positivity : 0 < 4 * α ^ 2)).mp hη]
/-- Ordering $0 < L(\eta) < 1 / (4\alpha) < \sqrt{\eta} / 2 < U(\eta)$ (`lem:invariant`). -/
theorem invInterval_bounds {α η : ℝ} (hα : 0 < α) (hη : η ∈ Ico (3 / (4 * α ^ 2)) (1 / α ^ 2)) :
    0 < invIntervalLower α η ∧ invIntervalLower α η < 1 / (4 * α) ∧
      1 / (4 * α) < Real.sqrt η / 2 ∧ Real.sqrt η / 2 < invIntervalUpper α η := by
  obtain ⟨hη_pos, hs_sq⟩ := step_ge3 hα hη.1
  obtain ⟨hs_pos, hs_lt2, _, hrt_eq, hL_eq, hU_eq⟩ := step_gen hα hη_pos hη.2
  obtain ⟨hs1, hL_pos, hL_lt1, hs_lt_sq, hU_gt_sq⟩ := norm_bds hs_pos hs_sq hs_lt2
  have h4α : 0 < 4 * α := (by positivity); rw [hL_eq, hU_eq, hrt_eq]
  exact ⟨div_pos hL_pos h4α, (div_lt_div_iff_of_pos_right h4α).mpr hL_lt1,
    (div_lt_div_iff_of_pos_right h4α).mpr hs1,
    (div_lt_div_iff_of_pos_right h4α).mpr (hs_lt_sq.trans hU_gt_sq)⟩
private lemma gaTwoStep_fixedPt_iff {α η x : ℝ} (hα : 0 < α) (hη : η ≠ 0) (hx : x ≠ 0) :
    gaTwoStep α η x = x ↔ x = 1 / (4 * α) := by
  rw [gaTwoStep_apply]; refine ⟨fun h ↦ ?_, fun h ↦ by subst h; field_simp [hα.ne']; ring⟩
  have h1 : 1 / (4 * x) = α := sub_eq_zero.mp ((mul_eq_zero.mp (by linarith)).resolve_left hη)
  exact (eq_div_iff (mul_ne_zero four_ne_zero hα.ne')).mpr
    (by linarith [(div_eq_iff (mul_ne_zero four_ne_zero hx)).mp h1])
/-- Unique positive fixed point $1 / (4\alpha) \in \mathrm{invInterval}\;\alpha\;\eta$. -/
theorem gaTwoStep_fixedPt_mem_invInterval {α η : ℝ} (hα : 0 < α)
    (hη : η ∈ Ico (3 / (4 * α ^ 2)) (1 / α ^ 2)) :
    1 / (4 * α) ∈ invInterval α η ∧ gaTwoStep α η (1 / (4 * α)) = 1 / (4 * α) ∧
      ∀ x > 0, gaTwoStep α η x = x ↔ x = 1 / (4 * α) := by
  obtain ⟨_, hlt1, hlt2, hlt3⟩ := invInterval_bounds hα hη
  obtain ⟨hη_pos, _⟩ := step_ge3 hα hη.1; rw [invInterval_def]
  exact ⟨⟨hlt1.le, (hlt2.trans hlt3).le⟩,
    (gaTwoStep_fixedPt_iff hα hη_pos.ne' (by positivity : (0 : ℝ) < 1 / (4 * α)).ne').mpr rfl,
    fun _ hx ↦ gaTwoStep_fixedPt_iff hα hη_pos.ne' hx.ne'⟩
/-- **Lemma 13 (`lem:invariant`)**: forward-invariance of `invInterval α η` under `gaTwoStep`. -/
theorem gaTwoStep_mapsTo_invInterval {α η : ℝ} (hα : 0 < α)
    (hη : η ∈ Ico (3 / (4 * α ^ 2)) (1 / α ^ 2)) :
    MapsTo (gaTwoStep α η) (invInterval α η) (invInterval α η) := by
  obtain ⟨hη_pos, hs_sq⟩ := step_ge3 hα hη.1
  obtain ⟨hs_pos, hs_lt2, hs_sq_eq, _, hL_eq, hU_eq⟩ := step_gen hα hη_pos hη.2
  have h4α : 0 < 4 * α := (by positivity); rw [invInterval_def, hL_eq, hU_eq]; intro x hx
  have himg := (mapsTo_gaNormMap_Icc (norm_bds hs_pos hs_sq hs_lt2).1 hs_lt2).1
    (show 4 * α * x ∈ Icc _ _ from
      ⟨by linarith [(div_le_iff₀ h4α).mp hx.1], by linarith [(le_div_iff₀ h4α).mp hx.2]⟩)
  have hx_pos : 0 < x := (div_pos (norm_bds hs_pos hs_sq hs_lt2).2.1 h4α).trans_le hx.1
  rw [show x = (4 * α * x) / (4 * α) from (mul_div_cancel_left₀ x h4α.ne').symm,
    gaTwoStep_scale_eq hα η (mul_pos h4α hx_pos).ne', ← hs_sq_eq]
  exact ⟨(div_le_div_iff_of_pos_right h4α).mpr himg.1,
    (div_le_div_iff_of_pos_right h4α).mpr himg.2⟩

/-! ### Proposition 14: Period-Three Points, Repaired Inequalities, and Counterexample -/
/-- Continuity of `(gaTwoStep α η)^[3]` on $(0, \infty)$ (`lem:periodic_3`). -/
theorem continuousOn_gaTwoStep_iter_three {α η : ℝ} (hα : 0 < α)
    (hη : η ∈ Ico (3 / (4 * α ^ 2)) (1 / α ^ 2)) :
    ContinuousOn ((gaTwoStep α η)^[3]) (Ioi 0) := by
  obtain ⟨hη_pos, hs_sq⟩ := step_ge3 hα hη.1
  obtain ⟨hs_pos, hs_lt2, hs_sq_eq, _, _, _⟩ := step_gen hα hη_pos hη.2
  have h4α : 0 < 4 * α := by positivity
  have hmaps : MapsTo (gaTwoStep α η) (Ioi 0) (Ioi 0) := fun x hx ↦ by
    rw [show x = (4 * α * x) / (4 * α) from (mul_div_cancel_left₀ x h4α.ne').symm,
      gaTwoStep_scale_eq hα η (mul_pos h4α hx).ne', ← hs_sq_eq]
    exact div_pos ((norm_bds hs_pos hs_sq hs_lt2).2.1.trans_le
      (gaNormMap_ge_nL (mul_pos h4α hx)).1) h4α
  have hcont1 : ContinuousOn (gaTwoStep α η) (Ioi 0) := by
    rw [gaTwoStep_def]; exact continuousOn_id.add (continuousOn_const.mul ((continuousOn_const.div
      (continuousOn_const.mul continuousOn_id) fun x hx ↦
        mul_ne_zero four_ne_zero (mem_Ioi.mp hx).ne').sub continuousOn_const))
  rw [show (3 : ℕ) = 2 + 1 from rfl, Function.iterate_succ']
  exact hcont1.comp (hcont1.comp hcont1 hmaps) (hmaps.iterate 2)
private lemma gaNormMap_iter3_fac {c y : ℝ} (hy : y ≠ 0) (hgy : gaNormMap c y ≠ 0)
    (hg2y : (gaNormMap c)^[2] y ≠ 0) :
    ((gaNormMap c)^[3] y - y) * (y ^ 4 * (gaNormMap c y) ^ 2 * (gaNormMap c)^[2] y) =
      -(y - 1) * ((c * y ^ 3 - c * (c + 3) * y ^ 2 + 3 * c ^ 2 * y - c ^ 2) ^ 2 -
        c * (c - 3) * (y ^ 2 * (y - c)) ^ 2) := by
  set g1 := gaNormMap c y; set g2 := (gaNormMap c)^[2] y
  have h2 : g2 * g1 * y ^ 2 = (g1 * y) ^ 2 - c * y * (g1 * y) + c * y ^ 2 := by
    rw [show g2 = gaNormMap c g1 from rfl, gaNormMap_apply]
    linear_combination y ^ 2 * div_mul_cancel₀ c hgy
  have h1 : g1 * y = y ^ 2 - c * y + c := by
    dsimp only [g1]; rw [gaNormMap_apply]; linear_combination div_mul_cancel₀ c hy
  calc ((gaNormMap c)^[3] y - y) * (y ^ 4 * g1 ^ 2 * g2)
      = y ^ 4 * g1 ^ 2 * (((gaNormMap c)^[3] y - y) * g2) := by ring
    _ = (g2 * g1 * y ^ 2) ^ 2 - (c + y) * y * (g1 * y) * (g2 * g1 * y ^ 2) +
          c * y ^ 2 * (g1 * y) ^ 2 := by
        rw [show ((gaNormMap c)^[3] y - y) * g2 = g2 ^ 2 - (c + y) * g2 + c by
          rw [show (gaNormMap c)^[3] y = gaNormMap c g2 from rfl, gaNormMap_apply]
          linear_combination div_mul_cancel₀ c hg2y]; ring
    _ = -(y - 1) * ((c * y ^ 3 - c * (c + 3) * y ^ 2 + 3 * c ^ 2 * y - c ^ 2) ^ 2 -
          c * (c - 3) * (y ^ 2 * (y - c)) ^ 2) := by rw [h2, h1]; ring
private lemma cubic_pos_nU {s : ℝ} (hs_pos : 0 < s) (hs_sq : 3 ≤ s ^ 2) (hs_lt2 : s < 2) :
    0 < s ^ 2 * (nU s) ^ 3 - s ^ 2 * (s ^ 2 + 3) * (nU s) ^ 2 + 3 * s ^ 4 * nU s - s ^ 4 := by
  set t : ℝ := s - 45 / 26; have ht : 0 < t := sub_pos.mpr (by nlinarith)
  have h2s : 0 < 2 - s := sub_pos.mpr hs_lt2
  refine pos_of_mul_pos_right ?_ (pow_nonneg h2s.le 3)
  rw [show (2 - s) ^ 3 * (s ^ 2 * (nU s) ^ 3 - s ^ 2 * (s ^ 2 + 3) * (nU s) ^ 2 +
      3 * s ^ 4 * nU s - s ^ 4) = s ^ 4 * (2237633 / 2007952544 + (80509343 / 77228944) * t +
      (26165759 / 2970344) * t ^ 2 + (3689201 / 114244) * t ^ 3 + (275491 / 4394) * t ^ 4 +
      (12317 / 169) * t ^ 5 + (538 / 13) * t ^ 6 + 12 * t ^ 7) by
    dsimp only [nU]; field_simp [h2s.ne']
    rw [show s = 45 / 26 + t by dsimp only [t]; ring]; ring]
  positivity
private lemma exists_per3_gaNormMap {s : ℝ} (hs_pos : 0 < s) (hs_sq : 3 ≤ s ^ 2)
    (hs_lt2 : s < 2) : ∃ y ∈ Icc s (nU s), y ≠ 1 ∧ (gaNormMap (s ^ 2))^[3] y = y ∧
      Function.minimalPeriod (gaNormMap (s ^ 2)) y = 3 := by
  obtain ⟨_, hL_pos, _, hs_lt_c, hc_lt_U⟩ := norm_bds hs_pos hs_sq hs_lt2
  set c : ℝ := s ^ 2; set d : ℝ := Real.sqrt (c * (c - 3)); have hc : 0 < c := by positivity
  let H y := c * y ^ 3 - c * (c + 3) * y ^ 2 + 3 * c ^ 2 * y - c ^ 2 + d * (y ^ 2 * (y - c))
  have hHc : H c ≤ 0 := by linarith [sq_pos_of_pos hc, show H c = -c ^ 2 by dsimp only [H]; ring]
  have hHU : 0 ≤ H (nU s) := by
    have h1 := cubic_pos_nU hs_pos hs_sq hs_lt2; dsimp only [H, d, c]
    linarith [mul_nonneg (Real.sqrt_nonneg (s ^ 2 * (s ^ 2 - 3)))
      (mul_nonneg (sq_nonneg (nU s)) (sub_nonneg.mpr hc_lt_U.le))]
  obtain ⟨y, hy_mem, hHy⟩ :=
    intermediate_value_Icc hc_lt_U.le (by fun_prop : Continuous H).continuousOn ⟨hHc, hHU⟩
  have hy_pos : 0 < y := by linarith [hy_mem.1, hs_sq]
  have hgy_pos : 0 < gaNormMap c y := hL_pos.trans_le (gaNormMap_ge_nL hy_pos).1
  have hg2y_pos : 0 < (gaNormMap c)^[2] y := hL_pos.trans_le (gaNormMap_ge_nL hgy_pos).1
  have hper3 : (gaNormMap c)^[3] y = y := by
    set A : ℝ := c * y ^ 3 - c * (c + 3) * y ^ 2 + 3 * c ^ 2 * y - c ^ 2
    set B : ℝ := y ^ 2 * (y - c); have hAB : A + d * B = 0 := hHy
    have hquad : A ^ 2 - c * (c - 3) * B ^ 2 = 0 := by
      rw [← Real.sq_sqrt (mul_nonneg hc.le (sub_nonneg.mpr hs_sq)),
        show A ^ 2 - d ^ 2 * B ^ 2 = (A + d * B) * (A - d * B) by ring, hAB, zero_mul]
    have hfac := gaNormMap_iter3_fac hy_pos.ne' hgy_pos.ne' hg2y_pos.ne'
    exact sub_eq_zero.mp ((mul_eq_zero.mp (by rw [hfac, hquad, mul_zero])).resolve_right
      (by positivity : 0 < y ^ 4 * (gaNormMap c y) ^ 2 * (gaNormMap c)^[2] y).ne')
  refine ⟨y, ⟨hs_lt_c.le.trans hy_mem.1, hy_mem.2⟩, by linarith [hy_mem.1, hs_sq], hper3,
    (Nat.Prime.eq_one_or_self_of_dvd (by decide : Nat.Prime 3) _
      (Function.IsPeriodicPt.minimalPeriod_dvd hper3)).resolve_left ?_⟩
  rw [Function.minimalPeriod_eq_one_iff_isFixedPt, Function.IsFixedPt, gaNormMap_apply]
  intro hfix; nlinarith [hy_mem.1, hs_sq, (div_eq_iff hy_pos.ne').mp (show c / y = c by linarith)]
/-- **Proposition 14 (`lem:periodic_3`)**: for all $\alpha > 0$ and
$\eta \in [3 / (4\alpha^2), 1 / \alpha^2)$, `gaTwoStep α η` admits a period-3 point in
$[\sqrt{\eta}/2, U(\eta)]$. -/
theorem exists_periodic_three_gaTwoStep {α η : ℝ} (hα : 0 < α)
    (hη : η ∈ Ico (3 / (4 * α ^ 2)) (1 / α ^ 2)) :
    ∃ p ∈ Icc (Real.sqrt η / 2) (invIntervalUpper α η), p ≠ 1 / (4 * α) ∧
      (gaTwoStep α η)^[3] p = p ∧ Function.minimalPeriod (gaTwoStep α η) p = 3 := by
  obtain ⟨hη_pos, hs_sq⟩ := step_ge3 hα hη.1
  set s : ℝ := 2 * α * Real.sqrt η
  obtain ⟨hs_pos, hs_lt2, hs_sq_eq, hrt_eq, _, hU_eq⟩ := step_gen hα hη_pos hη.2
  obtain ⟨y, hy_mem, hy_ne1, hy_per3, hy_min⟩ := exists_per3_gaNormMap hs_pos hs_sq hs_lt2
  have hbd := norm_bds hs_pos hs_sq hs_lt2
  have hy_mem_Icc : y ∈ Icc (nL s) (nU s) :=
    ⟨hbd.2.2.1.le.trans (hbd.1.le.trans hy_mem.1), hy_mem.2⟩
  have hy_iter_ne : ∀ k : ℕ, (gaNormMap (4 * α ^ 2 * η))^[k] y ≠ 0 := fun k ↦ by
    rw [← hs_sq_eq]
    exact (hbd.2.1.trans_le
      (((mapsTo_gaNormMap_Icc hbd.1 hs_lt2).1.iterate k) hy_mem_Icc).1).ne'
  have h4α : 0 < 4 * α := by positivity
  refine ⟨y / (4 * α), ?_, fun hEq ↦ hy_ne1 ((div_left_inj₀ h4α.ne').mp hEq),
    by rw [gaTwoStep_iter_scale_eq hα η 3 fun k _ ↦ hy_iter_ne k, ← hs_sq_eq, hy_per3],
    minPer_of_iter_eq (fun t ↦ by
      rw [gaTwoStep_iter_scale_eq hα η t fun k _ ↦ hy_iter_ne k, ← hs_sq_eq,
        div_left_inj₀ h4α.ne']) (by decide) hy_min⟩
  rw [hrt_eq, hU_eq]; exact ⟨(div_le_div_iff_of_pos_right h4α).mpr hy_mem.1,
    (div_le_div_iff_of_pos_right h4α).mpr hy_mem.2⟩
private lemma gaNormMap_s_iter_ne {s : ℝ} (hs_pos : 0 < s) (hs_lt2 : s < 2) :
    ∀ k < 3, (gaNormMap (s ^ 2))^[k] s ≠ 0 := by
  have h2s : 0 < 2 - s := sub_pos.mpr hs_lt2
  have hq_pos : 0 < 2 * s ^ 2 - 6 * s + 5 := by linarith [sq_nonneg (s - 3 / 2),
    show 2 * s ^ 2 - 6 * s + 5 = 2 * (s - 3 / 2) ^ 2 + 1 / 2 by ring]
  have hs1 : gaNormMap (s ^ 2) s = nL s := by
    rw [gaNormMap_apply]; dsimp only [nL]; field_simp [hs_pos.ne']; ring
  intro k hk
  rcases k with _ | _ | _ | k
  · exact hs_pos.ne'
  · rw [Function.iterate_one, hs1]; exact (mul_pos hs_pos h2s).ne'
  · change gaNormMap (s ^ 2) (gaNormMap (s ^ 2) s) ≠ 0
    rw [hs1, gaNormMap_nL_eq hs_pos hs_lt2]
    exact (div_pos (mul_pos hs_pos hq_pos) h2s).ne'
  · omega
/-- Closed-form rational expression (`appendix_liyorke.tex:72`) for
`(gaTwoStep α η)^[3] (√η / 2) - √η / 2` in terms of $s = 2 \alpha \sqrt{\eta}$. -/
theorem gaTwoStep_iter_three_argmin_sub_eq {α η : ℝ} (hα : 0 < α) (hη_pos : 0 < η)
    (hη_lt : η < 1 / α ^ 2) :
    let s := 2 * α * Real.sqrt η
    (gaTwoStep α η)^[3] (Real.sqrt η / 2) - Real.sqrt η / 2 =
      (1 / (2 * α)) * ((6 * s ^ 5 - 32 * s ^ 4 + 64 * s ^ 3 - 57 * s ^ 2 + 19 * s) /
        (-4 * s ^ 3 + 20 * s ^ 2 - 34 * s + 20)) := by
  intro s; obtain ⟨hs_pos, hs_lt2, hs_sq_eq, hrt_eq, _, _⟩ := step_gen hα hη_pos hη_lt
  have h2s : 0 < 2 - s := sub_pos.mpr hs_lt2
  have hq_pos : 0 < 2 * s ^ 2 - 6 * s + 5 := by linarith [sq_nonneg (s - 3 / 2),
    show 2 * s ^ 2 - 6 * s + 5 = 2 * (s - 3 / 2) ^ 2 + 1 / 2 by ring]
  have hden_pos : 0 < -4 * s ^ 3 + 20 * s ^ 2 - 34 * s + 20 := by linarith [mul_pos h2s hq_pos,
    show -4 * s ^ 3 + 20 * s ^ 2 - 34 * s + 20 = 2 * (2 - s) * (2 * s ^ 2 - 6 * s + 5) by ring]
  rw [hrt_eq, gaTwoStep_iter_scale_eq hα η 3 fun k hk ↦ by
      rw [← hs_sq_eq]; exact gaNormMap_s_iter_ne hs_pos hs_lt2 k hk, ← hs_sq_eq]
  change gaNormMap (s ^ 2) (gaNormMap (s ^ 2) (gaNormMap (s ^ 2) s)) / (4 * α) - s / (4 * α) = _
  rw [show gaNormMap (s ^ 2) s = nL s by
    rw [gaNormMap_apply]; dsimp only [nL]; field_simp [hs_pos.ne']; ring,
    gaNormMap_nL_eq hs_pos hs_lt2]; dsimp only [nU]
  rw [gaNormMap_div (by positivity : 0 < s * (2 * s ^ 2 - 6 * s + 5)).ne' h2s.ne', ← sub_div,
    div_sub' (by positivity : 0 < s * (2 * s ^ 2 - 6 * s + 5) * (2 - s)).ne', div_div,
    one_div_mul_eq_div, div_div, div_eq_div_iff
      (by positivity : 0 < s * (2 * s ^ 2 - 6 * s + 5) * (2 - s) * (4 * α)).ne'
      (mul_ne_zero hden_pos.ne' (by positivity : 0 < 2 * α).ne')]; ring
/-- **Repaired intermediate inequality of Proposition 14 (`lem:periodic_3`)**: when
$6 s^3 - 26 s^2 + 38 s - 19 > 0$ ($s = 2 \alpha \sqrt{\eta}$, $\eta < 1 / \alpha^2$), both
`(gaTwoStep α η)^[3] (√η / 2) - √η / 2 > 0` and `(gaTwoStep α η)^[3] (U(η)) - U(η) < 0` hold. -/
theorem gaTwoStep_iter_three_ineq_repaired {α η : ℝ} (hα : 0 < α) (hη_lt : η < 1 / α ^ 2)
    (hcubic : 0 < 6 * (2 * α * Real.sqrt η) ^ 3 - 26 * (2 * α * Real.sqrt η) ^ 2 +
      38 * (2 * α * Real.sqrt η) - 19) :
    0 < (gaTwoStep α η)^[3] (Real.sqrt η / 2) - Real.sqrt η / 2 ∧
      (gaTwoStep α η)^[3] (invIntervalUpper α η) - invIntervalUpper α η < 0 := by
  set s : ℝ := 2 * α * Real.sqrt η
  have hs1 : 1 < s := by
    by_contra! hle; nlinarith [pow_nonneg (sub_nonneg.mpr hle) 3, sq_nonneg (1 - s)]
  have hs_pos : 0 < s := zero_lt_one.trans hs1
  have hη_pos : 0 < η := by
    by_contra! hle; exact lt_irrefl 0 (Real.sqrt_eq_zero_of_nonpos hle ▸
      pos_of_mul_pos_right hs_pos (by positivity : (0 : ℝ) ≤ 2 * α))
  obtain ⟨_, hs_lt2, hs_sq_eq, hrt_eq, _, hU_eq⟩ := step_gen hα hη_pos hη_lt
  have h2s : 0 < 2 - s := sub_pos.mpr hs_lt2; have hs1' : 0 < s - 1 := sub_pos.mpr hs1
  have hq_pos : 0 < 2 * s ^ 2 - 6 * s + 5 := by linarith [sq_nonneg (s - 3 / 2),
    show 2 * s ^ 2 - 6 * s + 5 = 2 * (s - 3 / 2) ^ 2 + 1 / 2 by ring]
  have harg : 0 < (gaTwoStep α η)^[3] (Real.sqrt η / 2) - Real.sqrt η / 2 := by
    rw [gaTwoStep_iter_three_argmin_sub_eq hα hη_pos hη_lt,
      show 6 * s ^ 5 - 32 * s ^ 4 + 64 * s ^ 3 - 57 * s ^ 2 + 19 * s =
        s * (s - 1) * (6 * s ^ 3 - 26 * s ^ 2 + 38 * s - 19) by ring,
      show -4 * s ^ 3 + 20 * s ^ 2 - 34 * s + 20 =
        2 * (2 - s) * (2 * s ^ 2 - 6 * s + 5) by ring]; positivity
  refine ⟨harg, ?_⟩; obtain ⟨hmaps, heq_nU⟩ := mapsTo_gaNormMap_Icc hs1 hs_lt2
  have hL_pos : 0 < nL s := mul_pos hs_pos h2s
  have hnU_mem : nU s ∈ Icc (nL s) (nU s) :=
    ⟨gaNormMap_nL_eq hs_pos hs_lt2 ▸ (gaNormMap_ge_nL hL_pos).1, le_rfl⟩
  have hg3_ne : (gaNormMap (s ^ 2))^[3] (nU s) ≠ nU s := fun hEq ↦ by
    have hg2_eq : (gaNormMap (s ^ 2))^[2] (nU s) = nL s := heq_nU _ ((hmaps.iterate 2) hnU_mem)
      ((Function.iterate_succ_apply' (gaNormMap (s ^ 2)) 2 (nU s)).symm.trans hEq)
    have hg1_eq : gaNormMap (s ^ 2) (nU s) = s := (gaNormMap_ge_nL
      (hL_pos.trans_le (hmaps hnU_mem).1)).2
      ((Function.iterate_succ_apply' (gaNormMap (s ^ 2)) 1 (nU s)).symm.trans hg2_eq)
    have hg3s : (gaNormMap (s ^ 2))^[3] s = s := by
      change gaNormMap (s ^ 2) (gaNormMap (s ^ 2) (gaNormMap (s ^ 2) s)) = s
      rw [show gaNormMap (s ^ 2) s = nL s by
        rw [gaNormMap_apply]; dsimp only [nL]; field_simp [hs_pos.ne']; ring,
        gaNormMap_nL_eq hs_pos hs_lt2, hg1_eq]
    rw [hrt_eq, gaTwoStep_iter_scale_eq hα η 3 fun k hk ↦ by
        rw [← hs_sq_eq]; exact gaNormMap_s_iter_ne hs_pos hs_lt2 k hk,
      ← hs_sq_eq, hg3s, sub_self] at harg
    exact lt_irrefl 0 harg
  have hnU_iter_ne : ∀ k < 3, (gaNormMap (4 * α ^ 2 * η))^[k] (nU s) ≠ 0 := fun k _ ↦ by
    rw [← hs_sq_eq]; exact (hL_pos.trans_le (((hmaps.iterate k) hnU_mem).1)).ne'
  rw [hU_eq, gaTwoStep_iter_scale_eq hα η 3 hnU_iter_ne, ← hs_sq_eq, ← sub_div]
  exact div_neg_of_neg_of_pos
    (sub_neg.mpr (lt_of_le_of_ne ((hmaps.iterate 3) hnU_mem).2 hg3_ne)) (by positivity)
/-- Concrete counterexample at $(\alpha, \eta) = (1, 3/4)$ (`appendix_liyorke.tex:56-59`,
`README.md` (`## Formalization Notes`)):
`(gaTwoStep 1 (3 / 4))^[3] (√(3/4) / 2) - √(3/4) / 2 < 0`. -/
theorem counterexample_lem_periodic_3_endpoint :
    1 ≤ (1 : ℝ) ∧ (3 / 4 : ℝ) ∈ Ico (3 / (4 * (1 : ℝ) ^ 2)) (1 / (1 : ℝ) ^ 2) ∧
      (gaTwoStep 1 (3 / 4))^[3] (Real.sqrt (3 / 4) / 2) - Real.sqrt (3 / 4) / 2 =
        (265 * Real.sqrt 3 - 459) / (2 * (80 - 46 * Real.sqrt 3)) ∧
      (gaTwoStep 1 (3 / 4))^[3] (Real.sqrt (3 / 4) / 2) - Real.sqrt (3 / 4) / 2 < 0 := by
  set r := Real.sqrt 3; have hr_pos : 0 < r := Real.sqrt_pos.mpr (by norm_num)
  have hr_sq : r ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hden_pos : 0 < 80 - 46 * r := by nlinarith [hr_pos, hr_sq]
  have hval : (gaTwoStep 1 (3 / 4))^[3] (Real.sqrt (3 / 4) / 2) - Real.sqrt (3 / 4) / 2 =
      (265 * r - 459) / (2 * (80 - 46 * r)) := by
    rw [gaTwoStep_iter_three_argmin_sub_eq one_pos (by norm_num) (by norm_num),
      show 2 * (1 : ℝ) * Real.sqrt (3 / 4) = r by
        dsimp only [r]; rw [Real.sqrt_div (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)]; ring,
      show 6 * r ^ 5 - 32 * r ^ 4 + 64 * r ^ 3 - 57 * r ^ 2 + 19 * r = 265 * r - 459 by
        linear_combination (6 * r ^ 3 - 32 * r ^ 2 + 82 * r - 153) * hr_sq,
      show -4 * r ^ 3 + 20 * r ^ 2 - 34 * r + 20 = 80 - 46 * r by
        linear_combination (-4 * r + 20) * hr_sq,
      mul_one, one_div_mul_eq_div, div_div, mul_comm (80 - 46 * r) 2]
  exact ⟨le_rfl, by rw [mem_Ico]; norm_num, hval,
    hval ▸ div_neg_of_neg_of_pos (by nlinarith [hr_pos, hr_sq]) (by positivity)⟩

/-! ### Theorem 6: Li-Yorke Chaos in $n$-Player Cournot Competition and Tullock Contests -/
private lemma gaNormMap_ly_lt4 {c : ℝ} (hc3 : 3 ≤ c) (hc4 : c < 4) :
    IsPaperLiYorkeChaoticOn (gaNormMap c) (Icc (nL (Real.sqrt c)) (nU (Real.sqrt c))) ∧
      Icc (nL (Real.sqrt c)) (nU (Real.sqrt c)) ⊆ Ioi 0 ∧
      0 < nL (Real.sqrt c) ∧ nL (Real.sqrt c) < nU (Real.sqrt c) := by
  set s := Real.sqrt c; have hs_pos : 0 < s := Real.sqrt_pos.mpr (by linarith)
  have hs_sq_eq : s ^ 2 = c := Real.sq_sqrt (by linarith)
  have hs_sq : 3 ≤ s ^ 2 := hs_sq_eq ▸ hc3; have hs_lt2 : s < 2 := by nlinarith [hs_sq_eq]
  obtain ⟨hs1, hL_pos, hL_lt1, hs_lt_c, hc_lt_U⟩ := norm_bds hs_pos hs_sq hs_lt2
  set yL := nL s; set yU := nU s
  have hyLU : yL < yU := hL_lt1.trans (hs1.trans (hs_lt_c.trans hc_lt_U))
  have hsub_pos : Icc yL yU ⊆ Ioi 0 := fun _ hy ↦ hL_pos.trans_le hy.1
  have hmaps : MapsTo (gaNormMap c) (Icc yL yU) (Icc yL yU) :=
    hs_sq_eq ▸ (mapsTo_gaNormMap_Icc hs1 hs_lt2).1
  have hcont := continuousOn_gaNormMap (c := c) hsub_pos
  obtain ⟨p, hp_sub, _, _, hp_per⟩ := exists_per3_gaNormMap hs_pos hs_sq hs_lt2
  rw [hs_sq_eq] at hp_per
  have hp_mem : p ∈ Icc yL yU := ⟨(hL_lt1.trans hs1).le.trans hp_sub.1, hp_sub.2⟩
  have hg_iter_eq : ∀ t : ℕ, ∀ y ∈ Icc yL yU, (gaClamp c yL)^[t] y = (gaNormMap c)^[t] y :=
    fun t ↦ by
      induction t with
      | zero => intro _ _; rfl
      | succ t ih => intro y hy; rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
          ih y hy, gaClamp_eq ((hmaps.iterate t) hy).1]
  refine ⟨isPaperLiYorkeChaoticOn_iff.mpr ⟨nonempty_Icc.mpr hyLU.le, isCompact_Icc, hmaps, hcont,
    fun k hk ↦ ?_,
    (Dynamics.le_coverEntropy_and_isLiYorkeChaoticOn_of_minimalPeriod_three_of_mapsTo
      hcont hmaps hp_mem hp_per).2.2⟩, hsub_pos, hL_pos, hyLU⟩
  obtain ⟨z, hz_hull, hz_per⟩ := Dynamics.exists_mem_Icc_minimalPeriod_of_minimalPeriod_three
    (continuous_gaClamp c hL_pos)
    (minPer_of_iter_eq (fun t ↦ by rw [hg_iter_eq t p hp_mem]) (by decide) hp_per) hk
  have hp1 : gaClamp c yL p ∈ Icc yL yU := (gaClamp_eq hp_mem.1).symm ▸ hmaps hp_mem
  have hp2 : (gaClamp c yL)^[2] p ∈ Icc yL yU := hg_iter_eq 2 p hp_mem ▸ (hmaps.iterate 2) hp_mem
  have hz_mem : z ∈ Icc yL yU := ⟨(le_min hp_mem.1 (le_min hp1.1 hp2.1)).trans hz_hull.1,
    hz_hull.2.trans (max_le hp_mem.2 (max_le hp1.2 hp2.2))⟩
  exact ⟨z, hz_mem, minPer_of_iter_eq (fun t ↦ by rw [hg_iter_eq t z hz_mem]) hk hz_per⟩
private lemma gaNormMap_ly_ge4 {c : ℝ} (hc : 4 ≤ c) :
    ∃ X : Set ℝ, X ⊆ Ioi 0 ∧ IsPaperLiYorkeChaoticOn (gaNormMap c) X := by
  set a₀ : ℝ := 1 / (c - 1); set b₀ : ℝ := c / (c - 1)
  set a₁ : ℝ := c - 1; set b₁ : ℝ := c * (c - 2)
  have hc1 : 0 < c - 1 := (by linarith); have ha₀_pos : 0 < a₀ := div_pos one_pos hc1
  have ha₀_lt1 : a₀ < 1 := (div_lt_one hc1).mpr (by linarith)
  have h1_lt_b₀ : 1 < b₀ := (one_lt_div hc1).mpr (by linarith)
  have hb₀_lt2 : b₀ < 2 := (div_lt_iff₀ hc1).mpr (by linarith)
  have ha₀b₀ : a₀ ≤ b₀ := (ha₀_lt1.trans h1_lt_b₀).le
  have hb₀_lt_a₁ : b₀ < a₁ := hb₀_lt2.trans_le (by dsimp only [a₁]; linarith)
  have ha₁_lt_b₁ : a₁ < b₁ := (by dsimp only [a₁, b₁]; nlinarith)
  let g_ext := gaClamp c a₀; have hg_cont : Continuous g_ext := continuous_gaClamp c ha₀_pos
  have hg_eq : ∀ {y : ℝ}, a₀ ≤ y → g_ext y = gaNormMap c y := fun hy ↦ gaClamp_eq hy
  have hga₀ : g_ext a₀ = b₁ + a₀ := by
    rw [hg_eq le_rfl, gaNormMap_apply]; dsimp only [a₀, b₁]; field_simp [hc1.ne']; ring
  have hgb₀ : g_ext b₀ = a₀ := by
    rw [hg_eq ha₀b₀, gaNormMap_apply]; dsimp only [a₀, b₀]
    field_simp [hc1.ne', (show c ≠ 0 by linarith)]; ring
  have hcov00 := Dynamics.intervalCovers_of_ge_of_ge ha₀b₀ ha₀b₀ hg_cont.continuousOn hgb₀.le
    (by linarith [hga₀, hb₀_lt_a₁, ha₁_lt_b₁, ha₀_pos])
  have hcov01 := Dynamics.intervalCovers_of_ge_of_ge ha₀b₀ ha₁_lt_b₁.le hg_cont.continuousOn
    (hgb₀ ▸ ha₀b₀.trans hb₀_lt_a₁.le) (by linarith [hga₀, ha₀_pos])
  have hcov10 := Dynamics.intervalCovers_of_le_of_le ha₁_lt_b₁.le ha₀b₀ hg_cont.continuousOn
    (by rw [hg_eq (ha₀b₀.trans hb₀_lt_a₁.le), gaNormMap_apply]; dsimp only [a₀, a₁]
        field_simp [hc1.ne']; linarith)
    (by rw [hg_eq (ha₀b₀.trans (hb₀_lt_a₁.trans ha₁_lt_b₁).le), gaNormMap_apply]
        have hval : b₁ + c / b₁ - c = c * (c - 3) + 1 / (c - 2) := by
          dsimp only [b₁]
          field_simp [(show c ≠ 0 by linarith), (show c - 2 ≠ 0 by linarith)]; ring
        linarith [hb₀_lt2, hval, show 4 ≤ c * (c - 3) by nlinarith,
          show 0 ≤ 1 / (c - 2) from div_nonneg zero_le_one (by linarith)])
  let J : Set ℝ := Icc a₀ b₀ ∪ Icc a₁ b₁; let X : Set ℝ := {y : ℝ | ∀ t : ℕ, g_ext^[t] y ∈ J}
  have hJ_ge : ∀ {y : ℝ}, y ∈ J → a₀ ≤ y := by
    rintro y (hy | hy); exacts [hy.1, ha₀b₀.trans (hb₀_lt_a₁.le.trans hy.1)]
  have hiter_agree : ∀ {y : ℝ}, y ∈ X → ∀ t, (gaNormMap c)^[t] y = g_ext^[t] y := fun hy t ↦ by
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, hg_eq (hJ_ge (hy t))]
  have hX_sub_pos : X ⊆ Ioi 0 := fun _ hy ↦ ha₀_pos.trans_le (hJ_ge (hy 0))
  have hX_cl : IsClosed X := (show X = ⋂ t : ℕ, (g_ext^[t]) ⁻¹' J by ext y; simp [X]) ▸
    isClosed_iInter fun t ↦ (isClosed_Icc.union isClosed_Icc).preimage (hg_cont.iterate t)
  have hX_compact : IsCompact X := isCompact_Icc.of_isClosed_subset hX_cl fun _ hy ↦
    ⟨hJ_ge (hy 0), (hy 0).elim (fun h ↦ h.2.trans (hb₀_lt_a₁.trans ha₁_lt_b₁).le) And.right⟩
  have h1_fix_ext : Function.IsFixedPt g_ext 1 := by
    rw [Function.IsFixedPt, hg_eq ha₀_lt1.le, gaNormMap_apply]; ring
  have h1_mem_X : (1 : ℝ) ∈ X := fun t ↦ by
    rw [(h1_fix_ext.iterate t).eq]; exact Or.inl ⟨ha₀_lt1.le, h1_lt_b₀.le⟩
  have hX_maps : MapsTo (gaNormMap c) X X := fun y hy t ↦ by
    rw [← hg_eq (hJ_ge (y := y) (hy 0)), ← Function.iterate_succ_apply]; exact hy (t + 1)
  have hall_periods : ∀ k : ℕ, 1 ≤ k →
      ∃ y ∈ X, Function.minimalPeriod (gaNormMap c) y = k := fun k hk ↦ by
    rcases eq_or_lt_of_le hk with rfl | hk2
    · exact ⟨1, h1_mem_X, Function.minimalPeriod_eq_one_iff_isFixedPt.mpr
        (by rw [Function.IsFixedPt, gaNormMap_apply]; ring)⟩
    · let seqA (m : ℕ) : ℝ := if m = 0 ∨ m = k then a₁ else a₀
      let seqB (m : ℕ) : ℝ := if m = 0 ∨ m = k then b₁ else b₀
      have hcov_cyc : ∀ m < k, Dynamics.IntervalCovers g_ext
          (seqA m) (seqB m) (seqA (m + 1)) (seqB (m + 1)) := fun m hm ↦ by
        rcases eq_or_ne m 0 with rfl | hm0
        · have hk1 : 1 ≠ k := by omega
          simpa [seqA, seqB, hk1] using hcov10
        · by_cases h1 : m + 1 = k <;> [simpa [seqA, seqB, hm0, hm.ne, h1] using hcov01;
            simpa [seqA, seqB, hm0, hm.ne, h1] using hcov00]
      obtain ⟨y, hy0, hper, horb⟩ := Dynamics.exists_periodic_orbit_of_cycle_intervalCovers hk
        (fun _ _ ↦ hg_cont.continuousOn) hcov_cyc (by simp [seqA]) (by simp [seqB])
      have hyX : y ∈ X := fun t ↦ by
        rw [show g_ext^[t] y = g_ext^[t % k] y by
          conv_lhs => rw [← Nat.mod_add_div t k]
          rw [Function.iterate_add_apply, (hper.mul_const (t / k)).eq]]
        have hm := horb (t % k) (Nat.mod_lt t (by omega))
        dsimp only [seqA, seqB] at hm; split_ifs at hm; exacts [Or.inr hm, Or.inl hm]
      refine ⟨y, hyX, minPer_of_iter_eq (fun t ↦ by rw [hiter_agree hyX t]) hk
        (le_antisymm (hper.minimalPeriod_le hk) ?_)⟩
      by_contra! hlt; set p := Function.minimalPeriod g_ext y
      have hp_f : ¬ (p = 0 ∨ p = k) := by have := hper.minimalPeriod_pos hk; omega
      have hp_in0 : g_ext^[p] y ∈ Icc a₀ b₀ := by simpa [seqA, seqB, hp_f] using horb p hlt
      rw [(Function.isPeriodicPt_minimalPeriod g_ext y).eq] at hp_in0
      linarith [hp_in0.2, (show y ∈ Icc a₁ b₁ by simpa [seqA, seqB] using hy0).1, hb₀_lt_a₁]
  classical
  let isSq4 (n : ℕ) : Bool := decide (4 ≤ n ∧ (Nat.sqrt n) ^ 2 = n)
  let bit (A : Set ℕ) (n : ℕ) : Bool := isSq4 n && decide ((Nat.unpair (Nat.sqrt n - 2)).1 ∈ A)
  let seqL (A : Set ℕ) (n : ℕ) : ℝ := if bit A n then a₁ else a₀
  let seqR (A : Set ℕ) (n : ℕ) : ℝ := if bit A n then b₁ else b₀
  have hnot_sq : ∀ {q m : ℕ}, q ^ 2 < m → m < (q + 1) ^ 2 → isSq4 m = false :=
    fun {q m} h1 h2 ↦ by
      simp only [isSq4, decide_eq_false_iff_not, not_and]; intro _ hsq
      rcases le_or_gt (Nat.sqrt m) q with hle | hgt
      · have := Nat.pow_le_pow_left hle 2; omega
      · have hk1 : q + 1 ≤ Nat.sqrt m := hgt; have := Nat.pow_le_pow_left hk1 2; omega
  have hcov_inf : ∀ (A : Set ℕ) (n : ℕ), Dynamics.IntervalCovers g_ext
      (seqL A n) (seqR A n) (seqL A (n + 1)) (seqR A (n + 1)) := fun A n ↦ by
    dsimp only [seqL, seqR]; cases hb0 : bit A n
    · cases hb1 : bit A (n + 1) <;> simp only [Bool.false_eq_true, ↓reduceIte]
      exacts [hcov00, hcov01]
    · have hsq := decide_eq_true_eq.mp ((Bool.and_eq_true _ _).mp hb0).1
      have hrt : 1 ≤ n.sqrt := by by_contra! h; simp [Nat.lt_one_iff.mp h] at hsq; omega
      have hb1 : bit A (n + 1) = false := by
        dsimp only [bit]; rw [hnot_sq (q := n.sqrt) (by omega)
          (by linarith [hsq.2, show (n.sqrt + 1) ^ 2 = n.sqrt ^ 2 + 2 * n.sqrt + 1 by ring])]; rfl
      simpa only [hb1, Bool.false_eq_true, ↓reduceIte] using hcov10
  choose xφ _ hxφ_in using fun A : Set ℕ ↦ Dynamics.exists_infinite_itinerary_of_intervalCovers
    (fun _ ↦ hg_cont.continuousOn) (hcov_inf A)
  have hxφ_X : ∀ A : Set ℕ, xφ A ∈ X := fun A t ↦ by
    have hm := hxφ_in A t; dsimp only [seqL, seqR] at hm
    cases hb : bit A t <;> simp only [hb, Bool.false_eq_true, ↓reduceIte] at hm
    exacts [Or.inl hm, Or.inr hm]
  have hmem_false : ∀ (A : Set ℕ) {m r : ℕ}, r ≤ m →
      g_ext^[(m + 2) ^ 2 + 1 + r] (xφ A) ∈ Icc a₀ b₀ := fun A {m r} hr ↦ by
    have hbf : bit A ((m + 2) ^ 2 + 1 + r) = false := by
      dsimp only [bit]; rw [hnot_sq (q := m + 2) (by omega)
        (by linarith [show (m + 2 + 1) ^ 2 = (m + 2) ^ 2 + 2 * m + 5 by ring])]; rfl
    have hm := hxφ_in A ((m + 2) ^ 2 + 1 + r); dsimp only [seqL, seqR] at hm
    simpa only [hbf, Bool.false_eq_true, ↓reduceIte] using hm
  have hexp_J0 : ∀ {u v : ℝ}, u ∈ Icc a₀ b₀ → v ∈ Icc a₀ b₀ →
      (5 / 4 : ℝ) * |u - v| ≤ |g_ext u - g_ext v| := fun {u v} hu hv ↦ by
    have hu_pos := ha₀_pos.trans_le hu.1; have hv_pos := ha₀_pos.trans_le hv.1
    have huv_pos : 0 < u * v := mul_pos hu_pos hv_pos
    rw [hg_eq hu.1, hg_eq hv.1, gaNormMap_apply, gaNormMap_apply]
    have hdiff : (u + c / u - c - (v + c / v - c)) * (u * v) = (v - u) * (c - u * v) := by
      field_simp [hu_pos.ne', hv_pos.ne']; ring
    have hc_uv : (9 / 4 : ℝ) * (u * v) ≤ c := by
      have huv_le : u * v ≤ b₀ ^ 2 := by
        simpa only [sq] using mul_le_mul hu.2 hv.2 hv_pos.le (ha₀_pos.le.trans ha₀b₀)
      have hb₀_bd : (9 / 4 : ℝ) * b₀ ^ 2 ≤ c := by
        dsimp only [b₀]; rw [div_pow, mul_div_assoc', div_le_iff₀ (sq_pos_of_pos hc1)]
        nlinarith [show c * (c - 1) ^ 2 - 9 * c ^ 2 / 4 = c * (c - 4) * (4 * c - 1) / 4 by ring]
      linarith
    have hc0 : 0 ≤ c - u * v := by linarith [hc_uv, huv_pos]
    have habs : |u + c / u - c - (v + c / v - c)| * (u * v) = |u - v| * (c - u * v) := by
      calc |u + c / u - c - (v + c / v - c)| * (u * v)
          = |(u + c / u - c - (v + c / v - c)) * (u * v)| := by rw [abs_mul, abs_of_pos huv_pos]
        _ = |u - v| * (c - u * v) := by rw [hdiff, abs_mul, abs_sub_comm v u, abs_of_nonneg hc0]
    exact le_of_mul_le_mul_right (by rw [habs]; nlinarith [abs_nonneg (u - v), hc_uv]) huv_pos
  have hpair : ∀ A B : Set ℕ, A ≠ B →
      Dynamics.IsMetricLiYorkePair (gaNormMap c) (xφ A) (xφ B) := fun A B hne ↦ by
    have hdist_eq : ∀ n, dist ((gaNormMap c)^[n] (xφ A)) ((gaNormMap c)^[n] (xφ B)) =
        |g_ext^[n] (xφ A) - g_ext^[n] (xφ B)| := fun n ↦ by
      rw [hiter_agree (hxφ_X A) n, hiter_agree (hxφ_X B) n, Real.dist_eq]
    refine Dynamics.isMetricLiYorkePair_iff.mpr
      ⟨fun ε hε N ↦ ?_, a₁ - b₀, sub_pos.mpr hb₀_lt_a₁, fun N ↦ ?_⟩
    · by_contra! hfar
      obtain ⟨k, hk_gt⟩ := exists_nat_gt (max (N : ℝ) (4 * (b₀ - a₀) / ε))
      let m₀ : ℕ := (k + 2) ^ 2 + 1; have hNk : N ≤ k := by
        exact_mod_cast ((le_max_left _ _).trans_lt hk_gt).le
      have hlin : ∀ r ≤ k, (r : ℝ) * (ε / 4) ≤
          |g_ext^[m₀ + r] (xφ A) - g_ext^[m₀ + r] (xφ B)| := fun r hr ↦ by
        induction r with
        | zero => simp
        | succ r ihr =>
          have hr_lt : r < k := Nat.lt_of_succ_le hr
          have hge_ε : ε ≤ |g_ext^[m₀ + r] (xφ A) - g_ext^[m₀ + r] (xφ B)| := by
            rw [← hdist_eq]; exact hfar (m₀ + r) (by dsimp only [m₀]; nlinarith)
          have hexp := hexp_J0 (hmem_false A hr_lt.le) (hmem_false B hr_lt.le)
          rw [show m₀ + (r + 1) = (m₀ + r) + 1 by omega, Function.iterate_succ_apply' g_ext,
            Function.iterate_succ_apply' g_ext, Nat.cast_add, Nat.cast_one]
          linarith [ihr hr_lt.le]
      have htop_A := hmem_false A (m := k) le_rfl; have htop_B := hmem_false B (m := k) le_rfl
      have htop_le : |g_ext^[m₀ + k] (xφ A) - g_ext^[m₀ + k] (xφ B)| ≤ b₀ - a₀ :=
        abs_le.mpr ⟨by linarith [htop_A.1, htop_B.2], by linarith [htop_A.2, htop_B.1]⟩
      linarith [hlin k le_rfl, (div_lt_iff₀ hε).mp ((le_max_right _ _).trans_lt hk_gt)]
    · obtain ⟨j, hj⟩ : ∃ j : ℕ, (j ∈ A ∧ j ∉ B) ∨ (j ∈ B ∧ j ∉ A) := by
        by_contra! hall; exact hne (Set.ext fun j ↦ ⟨(hall j).1, (hall j).2⟩)
      let m := (Nat.pair j N + 2) ^ 2; have hA := hxφ_in A m; have hB := hxφ_in B m
      have hsq : isSq4 m = true := by
        simp only [m, isSq4, sq, Nat.sqrt_eq, decide_eq_true_eq, and_true]; nlinarith
      have hunp : (Nat.unpair (Nat.sqrt m - 2)).1 = j := by simp [m, sq, Nat.sqrt_eq]
      simp only [seqL, seqR, bit, hsq, hunp, Bool.true_and] at hA hB
      refine ⟨m, by dsimp only [m]; nlinarith [Nat.right_le_pair j N], ?_⟩; rw [hdist_eq]
      rcases hj with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        simp only [h1, h2, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte] at hA hB
      · rw [abs_of_nonneg (by linarith [hA.1, hB.2, hb₀_lt_a₁])]; linarith [hA.1, hB.2]
      · rw [abs_sub_comm, abs_of_nonneg (by linarith [hB.1, hA.2, hb₀_lt_a₁])]
        linarith [hB.1, hA.2]
  have hinj : Function.Injective xφ := fun A B hEq ↦ by by_contra h; exact (hpair A B h).ne hEq
  have hnot_cnt : ¬ (range xφ).Countable := fun hcnt ↦ by
    have : Countable (range xφ) := hcnt.to_subtype
    have : Countable (Set ℕ) := (rangeFactorization_injective.mpr hinj).countable
    obtain ⟨g, hg⟩ := exists_surjective_nat (Set ℕ); exact Function.cantor_surjective g hg
  refine ⟨X, hX_sub_pos, isPaperLiYorkeChaoticOn_iff.mpr ⟨⟨1, h1_mem_X⟩, hX_compact, hX_maps,
    continuousOn_gaNormMap hX_sub_pos, hall_periods, Dynamics.isLiYorkeChaoticOn_iff.mpr
      ⟨range xφ, by rintro _ ⟨A, rfl⟩; exact hxφ_X A, hnot_cnt,
        Dynamics.isScrambledSet_iff.mpr ?_⟩⟩⟩
  rintro _ ⟨A, rfl⟩ _ ⟨B, rfl⟩ hne; exact hpair A B fun hEq ↦ hne (congrArg xφ hEq)
private lemma image_mul_Icc {s a b : ℝ} (hs : 0 < s) :
    (fun y ↦ s * y) '' Icc a b = Icc (s * a) (s * b) := by
  ext x; simp only [mem_image, mem_Icc]; exact ⟨fun ⟨y, ⟨h1, h2⟩, hxy⟩ ↦ hxy ▸
    ⟨mul_le_mul_of_nonneg_left h1 hs.le, mul_le_mul_of_nonneg_left h2 hs.le⟩, fun ⟨h1, h2⟩ ↦
    ⟨s⁻¹ * x, ⟨(le_inv_mul_iff₀ hs).mpr h1, (inv_mul_le_iff₀ hs).mpr h2⟩,
      mul_inv_cancel_left₀ hs.ne' x⟩⟩
private lemma symm_scale_param {n : ℕ} (hn : 2 ≤ n) {α η : ℝ} (hα : 0 < α)
    (hη : 3 * ((n : ℝ) - 1) / ((n : ℝ) ^ 2 * α ^ 2) ≤ η) :
    0 < ((n : ℝ) - 1) / ((n : ℝ) ^ 2 * α) ∧ 3 ≤ ((n : ℝ) ^ 2 * α ^ 2 / ((n : ℝ) - 1)) * η := by
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have hn_pos : (0 : ℝ) < n := (by linarith); have hn1_pos : 0 < (n : ℝ) - 1 := by linarith
  refine ⟨by positivity, ?_⟩; rw [div_mul_eq_mul_div, le_div_iff₀ hn1_pos]
  linarith [(div_le_iff₀ (show 0 < (n : ℝ) ^ 2 * α ^ 2 by positivity)).mp hη]
/-- Explicit compact-interval specialization of Theorem 6 for
$\eta \in [3(n - 1) / (n^2 \alpha^2), 4(n - 1) / (n^2 \alpha^2))$. -/
theorem gaSymmStep_liYorkeChaotic_on_interval {n : ℕ} (hn : 2 ≤ n) {α η : ℝ} (hα : 0 < α)
    (hη : η ∈ Ico (3 * ((n : ℝ) - 1) / ((n : ℝ) ^ 2 * α ^ 2))
      (4 * ((n : ℝ) - 1) / ((n : ℝ) ^ 2 * α ^ 2))) :
    ∃ a b : ℝ, 0 < a ∧ a < b ∧ IsPaperLiYorkeChaoticOn (gaSymmStep n α η) (Icc a b) := by
  obtain ⟨hscale_pos, hc3⟩ := symm_scale_param hn hα hη.1
  have hn1_pos : 0 < (n : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ n from Nat.ofNat_le_cast.mpr hn]
  set c : ℝ := ((n : ℝ) ^ 2 * α ^ 2 / ((n : ℝ) - 1)) * η
  have hc4 : c < 4 := by
    dsimp only [c]; rw [div_mul_eq_mul_div, div_lt_iff₀ hn1_pos]
    linarith [(lt_div_iff₀ (show 0 < (n : ℝ) ^ 2 * α ^ 2 by positivity)).mp hη.2]
  obtain ⟨hly, hY_pos, hL_pos, hLU⟩ := gaNormMap_ly_lt4 hc3 hc4
  have himg := hly.scale_image hscale_pos fun y hy ↦ gaSymmStep_scale_eq hn hα η (hY_pos hy).ne'
  rw [image_mul_Icc hscale_pos] at himg
  exact ⟨_, _, mul_pos hscale_pos hL_pos, mul_lt_mul_of_pos_left hLU hscale_pos, himg⟩
/-- **Theorem 6 (`thm:liyorke`, Li-Yorke Chaos in $n$-Player CC/TC)**: for every $n \ge 2$,
$\alpha > 0$, and $\eta \ge 3(n - 1) / (n^2 \alpha^2)$, `gaSymmStep n α η` is Li-Yorke chaotic on
a compact forward-invariant subset $X \subseteq (0, \infty)$. -/
theorem gaSymmStep_liYorkeChaotic {n : ℕ} (hn : 2 ≤ n) {α η : ℝ} (hα : 0 < α)
    (hη : 3 * ((n : ℝ) - 1) / ((n : ℝ) ^ 2 * α ^ 2) ≤ η) :
    ∃ X : Set ℝ, X ⊆ Ioi 0 ∧ IsPaperLiYorkeChaoticOn (gaSymmStep n α η) X := by
  obtain ⟨hscale_pos, hc3⟩ := symm_scale_param hn hα hη
  set c : ℝ := ((n : ℝ) ^ 2 * α ^ 2 / ((n : ℝ) - 1)) * η
  obtain ⟨Y, hY_pos, hY_ly⟩ : ∃ Y : Set ℝ, Y ⊆ Ioi 0 ∧ IsPaperLiYorkeChaoticOn (gaNormMap c) Y :=
    (lt_or_ge c 4).elim (fun hc4 ↦ ⟨_, (gaNormMap_ly_lt4 hc3 hc4).2.1,
      (gaNormMap_ly_lt4 hc3 hc4).1⟩) gaNormMap_ly_ge4
  refine ⟨(fun y ↦ (((n : ℝ) - 1) / ((n : ℝ) ^ 2 * α)) * y) '' Y, ?_,
    hY_ly.scale_image hscale_pos fun y hy ↦ gaSymmStep_scale_eq hn hα η (hY_pos hy).ne'⟩
  rintro _ ⟨y, hy, rfl⟩; exact mul_pos hscale_pos (hY_pos hy)
/-- Concrete non-vacuity witness for Theorem 6 at $(n, \alpha, \eta) = (2, 1, 3/4)$ ($c = 3$). -/
theorem gaSymmStep_liYorkeChaotic_witness_three_fourths :
    ∃ X : Set ℝ, X ⊆ Ioi 0 ∧ IsPaperLiYorkeChaoticOn (gaSymmStep 2 1 (3 / 4)) X :=
  gaSymmStep_liYorkeChaotic le_rfl one_pos (by norm_num)
/-- Concrete non-vacuity witness for Theorem 6 at $(n, \alpha, \eta) = (2, 1, 1)$ ($c = 4$). -/
theorem gaSymmStep_liYorkeChaotic_witness_one :
    ∃ X : Set ℝ, X ⊆ Ioi 0 ∧ IsPaperLiYorkeChaoticOn (gaSymmStep 2 1 1) X :=
  gaSymmStep_liYorkeChaotic le_rfl one_pos (by norm_num)

end Papers.arxiv_2103_08529
