module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bálint Farkas, Béla Nagy, Szilárd Gy.
   Révész, "On the weighted Bojanov-Chebyshev Problem and the sum of translates method of
   Fenton", arXiv:2112.10169, https://arxiv.org/abs/2112.10169, DOI:
   https://doi.org/10.4213/sm9714e. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Order.WithTop

import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Extended Real Arithmetic and Semicontinuity on `WithBot ℝ`

Extended real analysis on `WithBot ℝ` ($\underline{\mathbb{R}} = \mathbb{R} \cup \{-\infty\}$),
positive scalar multiplication, joint continuity of addition in the order topology, upper
semicontinuity of finite sums, embedding into `EReal`, and compact supremum comparison lemmas for
sum-of-translates extremal problems (`arXiv:2112.10169v3`, Lemma 3.2).

## Main declarations

- **Extended real arithmetic & semicontinuity on `WithBot ℝ`**:
  `Papers.arxiv_2112_10169.realVal`, `Papers.arxiv_2112_10169.posMulWithBot`,
  `Papers.arxiv_2112_10169.continuous_posMulWithBot`,
  `Papers.arxiv_2112_10169.upperSemicontinuous_posMulWithBot`,
  `Papers.arxiv_2112_10169.instContinuousAddWithBotReal`,
  `Papers.arxiv_2112_10169.UpperSemicontinuous.add_withBot`,
  `Papers.arxiv_2112_10169.UpperSemicontinuousOn.add_withBot`,
  `Papers.arxiv_2112_10169.upperSemicontinuousOn_finset_sum_withBot`,
  `Papers.arxiv_2112_10169.withBotToEReal`,
  `Papers.arxiv_2112_10169.continuous_withBotToEReal`.
- **Compact supremum comparison**:
  `Papers.arxiv_2112_10169.exists_isMaxOn_lt_of_lt_on_compact`,
  `Papers.arxiv_2112_10169.sSup_lt_sSup_of_lt_on_compact_ereal`,
  `Papers.arxiv_2112_10169.sSup_lt_sSup_of_lt_on_compact`,
  `Papers.arxiv_2112_10169.sSup_lt_sSup_of_lt_on_compact_of_isCompact`.

## Source correspondence

Corresponds to `vegtelen-revision-arxiv.tex` (`arXiv:2112.10169v3`):
Section 2 ($\underline{\mathbb{R}} = \mathbb{R} \cup \{-\infty\}$ conventions, lines 302–316) and
Section 3 (`\label{lem:trivi}`, lines 572–587 and 754–783).

## Formalization Notes

None.
-/

@[expose] public section

open Set Filter
open scoped Topology

namespace Papers.arxiv_2112_10169

/-! ### Extended real arithmetic, topology, and semicontinuity on `WithBot ℝ` -/

/-- Extracts the underlying real value of `x : WithBot ℝ`, defaulting to `0` at `⊥`. -/
def realVal (x : WithBot ℝ) : ℝ := x.unbotD 0

theorem realVal_def (x : WithBot ℝ) : realVal x = x.unbotD 0 := rfl

@[simp, grind =] theorem realVal_coe (r : ℝ) : realVal (r : WithBot ℝ) = r := rfl

@[simp, grind =] theorem realVal_bot : realVal (⊥ : WithBot ℝ) = 0 := rfl

/-- Coercing `realVal x` back to `WithBot ℝ` recovers `x` whenever `x ≠ ⊥`. -/
theorem coe_realVal_of_ne_bot {x : WithBot ℝ} (hx : x ≠ ⊥) : (realVal x : WithBot ℝ) = x := by
  cases x with | bot => exact absurd rfl hx | coe _ => rfl

/-- Every `x : WithBot ℝ` is bounded above by the coercion of `realVal x`. -/
theorem le_coe_realVal (x : WithBot ℝ) : x ≤ (realVal x : WithBot ℝ) := by
  cases x with | bot => exact bot_le | coe _ => exact le_rfl

/-- Scales `x : WithBot ℝ` by `r : ℝ`, mapping `⊥` to `⊥` and `(s : WithBot ℝ)` to `r * s`. -/
def posMulWithBot (r : ℝ) (x : WithBot ℝ) : WithBot ℝ := x.map (r * ·)

theorem posMulWithBot_def (r : ℝ) (x : WithBot ℝ) : posMulWithBot r x = x.map (r * ·) := rfl

@[simp, grind =] theorem posMulWithBot_bot (r : ℝ) : posMulWithBot r ⊥ = ⊥ := rfl

@[simp, grind =] theorem posMulWithBot_coe (r s : ℝ) :
    posMulWithBot r (s : WithBot ℝ) = ((r * s : ℝ) : WithBot ℝ) := rfl

@[simp] theorem posMulWithBot_one (x : WithBot ℝ) : posMulWithBot 1 x = x := by
  cases x <;> simp [posMulWithBot]

/-- Scaling in `WithBot ℝ` is associative with real multiplication. -/
theorem posMulWithBot_mul (p q : ℝ) (x : WithBot ℝ) :
    posMulWithBot (p * q) x = posMulWithBot p (posMulWithBot q x) := by
  cases x with | bot => rfl | coe _ => simp only [posMulWithBot_coe, mul_assoc]

/-- Scaling in `WithBot ℝ` distributes over addition in `WithBot ℝ`. -/
theorem posMulWithBot_add_right (r : ℝ) (x y : WithBot ℝ) :
    posMulWithBot r (x + y) = posMulWithBot r x + posMulWithBot r y := by
  cases x with
  | bot => rfl
  | coe a =>
    cases y with | bot => rfl | coe b => simp only [← WithBot.coe_add, posMulWithBot_coe, mul_add]

/-- Addition of real weights distributes over `posMulWithBot`. -/
theorem posMulWithBot_add_left (p q : ℝ) (x : WithBot ℝ) :
    posMulWithBot (p + q) x = posMulWithBot p x + posMulWithBot q x := by
  cases x with | bot => rfl | coe _ => simp only [posMulWithBot_coe, ← WithBot.coe_add, add_mul]

@[simp] theorem posMulWithBot_eq_bot_iff {r : ℝ} {x : WithBot ℝ} :
    posMulWithBot r x = ⊥ ↔ x = ⊥ := WithBot.map_eq_bot_iff

/-- `posMulWithBot r x` is non-`⊥` if and only if `x ≠ ⊥`. -/
theorem posMulWithBot_ne_bot_iff {r : ℝ} {x : WithBot ℝ} :
    posMulWithBot r x ≠ ⊥ ↔ x ≠ ⊥ := not_congr posMulWithBot_eq_bot_iff

/-- Scaling by a nonnegative real number is monotone on `WithBot ℝ`. -/
theorem posMulWithBot_mono {r : ℝ} (hr : 0 ≤ r) : Monotone (posMulWithBot r) := fun x y hxy ↦ by
  cases x with
  | bot => exact bot_le
  | coe a =>
    cases y with
    | bot => exact absurd hxy (by simp)
    | coe b =>
      exact WithBot.coe_le_coe.mpr (mul_le_mul_of_nonneg_left (WithBot.coe_le_coe.mp hxy) hr)

/-- Scaling by a strictly positive real number is strictly monotone on `WithBot ℝ`. -/
theorem posMulWithBot_strictMono {r : ℝ} (hr : 0 < r) :
    StrictMono (posMulWithBot r) := fun x y hxy ↦ by
  cases x with
  | bot =>
    cases y with | bot => exact absurd hxy (lt_irrefl ⊥) | coe _ => exact WithBot.bot_lt_coe _
  | coe a =>
    cases y with
    | bot => exact absurd hxy not_lt_bot
    | coe b => exact WithBot.coe_lt_coe.mpr (mul_lt_mul_of_pos_left (WithBot.coe_lt_coe.mp hxy) hr)

/-- Order-preserving equivalence for `posMulWithBot r` when $r > 0$. -/
theorem posMulWithBot_le_iff {r : ℝ} (hr : 0 < r) {x y : WithBot ℝ} :
    posMulWithBot r x ≤ posMulWithBot r y ↔ x ≤ y := (posMulWithBot_strictMono hr).le_iff_le

/-- Strict-order-preserving equivalence for `posMulWithBot r` when $r > 0$. -/
theorem posMulWithBot_lt_iff {r : ℝ} (hr : 0 < r) {x y : WithBot ℝ} :
    posMulWithBot r x < posMulWithBot r y ↔ x < y := (posMulWithBot_strictMono hr).lt_iff_lt

private noncomputable def posMulWithBotOrderIso {r : ℝ} (hr : 0 < r) :
    WithBot ℝ ≃o WithBot ℝ where
  toFun := posMulWithBot r
  invFun := posMulWithBot r⁻¹
  left_inv x := by rw [← posMulWithBot_mul, inv_mul_cancel₀ hr.ne', posMulWithBot_one]
  right_inv x := by rw [← posMulWithBot_mul, mul_inv_cancel₀ hr.ne', posMulWithBot_one]
  map_rel_iff' := posMulWithBot_le_iff hr

/-- Scaling by a strictly positive real number is continuous on `WithBot ℝ`. -/
theorem continuous_posMulWithBot {r : ℝ} (hr : 0 < r) : Continuous (posMulWithBot r) :=
  (posMulWithBotOrderIso hr).toHomeomorph.continuous

/-- Scaling by a strictly positive real number is upper semicontinuous on `WithBot ℝ`. -/
theorem upperSemicontinuous_posMulWithBot {r : ℝ} (hr : 0 < r) :
    UpperSemicontinuous (posMulWithBot r) := (continuous_posMulWithBot hr).upperSemicontinuous

private lemma continuousAt_add_bot_left (b : WithBot ℝ) :
    ContinuousAt (fun q : WithBot ℝ × WithBot ℝ ↦ q.1 + q.2) (⊥, b) := by
  change Tendsto (fun q : WithBot ℝ × WithBot ℝ ↦ q.1 + q.2) (𝓝 (⊥, b)) (𝓝 ⊥)
  rw [WithBot.tendsto_nhds_bot_iff]; intro m
  have hb : b < ((realVal b + 1 : ℝ) : WithBot ℝ) := by
    cases b with
    | bot => exact WithBot.bot_lt_coe _
    | coe s => exact WithBot.coe_lt_coe.mpr (by linarith [realVal_coe s])
  filter_upwards [prod_mem_nhds (Iio_mem_nhds (WithBot.bot_lt_coe (m - (realVal b + 1))))
    (Iio_mem_nhds hb)] with ⟨x, y⟩ ⟨hx, hy⟩
  cases x with
  | bot => exact WithBot.bot_lt_coe m
  | coe u =>
    cases y with
    | bot => exact WithBot.bot_lt_coe m
    | coe v =>
      rw [← WithBot.coe_add, WithBot.coe_lt_coe]
      linarith [WithBot.coe_lt_coe.mp hx, WithBot.coe_lt_coe.mp hy]

/-- Addition on `WithBot ℝ` is jointly continuous in the order topology. -/
scoped instance instContinuousAddWithBotReal : ContinuousAdd (WithBot ℝ) where
  continuous_add := by
    rw [continuous_iff_continuousAt]; rintro ⟨a, b⟩
    cases a with
    | bot => exact continuousAt_add_bot_left b
    | coe r =>
      cases b with
      | bot =>
        have hcomp : ContinuousAt ((fun q : WithBot ℝ × WithBot ℝ ↦ q.1 + q.2) ∘ Prod.swap)
            ((r : WithBot ℝ), (⊥ : WithBot ℝ)) :=
          ContinuousAt.comp (continuousAt_add_bot_left (r : WithBot ℝ))
            (continuous_swap.continuousAt (x := ((r : WithBot ℝ), (⊥ : WithBot ℝ))))
        exact hcomp.congr (Eventually.of_forall fun q : WithBot ℝ × WithBot ℝ ↦ add_comm q.2 q.1)
      | coe s =>
        change Tendsto (fun q : WithBot ℝ × WithBot ℝ ↦ q.1 + q.2)
          (𝓝 ((r : WithBot ℝ), (s : WithBot ℝ))) (𝓝 ((r : WithBot ℝ) + (s : WithBot ℝ)))
        rw [← WithBot.coe_add]
        have hr : Tendsto (fun q : WithBot ℝ × WithBot ℝ ↦ realVal q.1) (𝓝 (↑r, ↑s)) (𝓝 r) :=
          (WithBot.tendsto_unbotD 0 WithBot.coe_ne_bot).comp continuous_fst.continuousAt
        have hs : Tendsto (fun q : WithBot ℝ × WithBot ℝ ↦ realVal q.2) (𝓝 (↑r, ↑s)) (𝓝 s) :=
          (WithBot.tendsto_unbotD 0 WithBot.coe_ne_bot).comp continuous_snd.continuousAt
        refine ((WithBot.continuous_coe.tendsto (r + s)).comp (hr.add hs)).congr' ?_
        filter_upwards [prod_mem_nhds (Ioi_mem_nhds (WithBot.bot_lt_coe r))
          (Ioi_mem_nhds (WithBot.bot_lt_coe s))] with ⟨x, y⟩ ⟨hx, hy⟩
        dsimp only [Function.comp_apply]
        rw [WithBot.coe_add, coe_realVal_of_ne_bot hx.ne', coe_realVal_of_ne_bot hy.ne']

/-- The sum of two upper semicontinuous `WithBot ℝ`-valued functions is upper semicontinuous. -/
theorem UpperSemicontinuous.add_withBot {α : Type*} [TopologicalSpace α] {f g : α → WithBot ℝ}
    (hf : UpperSemicontinuous f) (hg : UpperSemicontinuous g) :
    UpperSemicontinuous (fun x ↦ f x + g x) := hf.add hg

/-- The sum of two `WithBot ℝ`-valued functions USC on `s` is USC on `s`. -/
theorem UpperSemicontinuousOn.add_withBot {α : Type*} [TopologicalSpace α] {s : Set α}
    {f g : α → WithBot ℝ} (hf : UpperSemicontinuousOn f s) (hg : UpperSemicontinuousOn g s) :
    UpperSemicontinuousOn (fun x ↦ f x + g x) s := hf.add hg

/-- A finite sum of `WithBot ℝ`-valued functions USC on `s` is USC on `s`. -/
theorem upperSemicontinuousOn_finset_sum_withBot {α ι : Type*} [TopologicalSpace α] {s : Set α}
    {I : Finset ι} {f : ι → α → WithBot ℝ} (hf : ∀ i ∈ I, UpperSemicontinuousOn (f i) s) :
    UpperSemicontinuousOn (fun x ↦ ∑ i ∈ I, f i x) s := upperSemicontinuousOn_sum hf

/-- Canonical embedding of `WithBot ℝ` into `EReal`, mapping `⊥` to `⊥` and `↑r` to `↑r`. -/
noncomputable def withBotToEReal (x : WithBot ℝ) : EReal :=
  WithBot.recBotCoe ⊥ (fun r : ℝ ↦ (r : EReal)) x

theorem withBotToEReal_def (x : WithBot ℝ) :
    withBotToEReal x = WithBot.recBotCoe ⊥ (fun r : ℝ ↦ (r : EReal)) x := rfl

@[simp, grind =] theorem withBotToEReal_bot : withBotToEReal ⊥ = ⊥ := rfl

@[simp, grind =] theorem withBotToEReal_coe (r : ℝ) :
    withBotToEReal (r : WithBot ℝ) = (r : EReal) := rfl

/-- Values in the image of `withBotToEReal` are never `⊤`. -/
theorem withBotToEReal_ne_top (x : WithBot ℝ) : withBotToEReal x ≠ ⊤ := by cases x <;> simp

/-- `withBotToEReal` is strictly monotone. -/
theorem withBotToEReal_strictMono : StrictMono withBotToEReal := fun x y hxy ↦ by
  cases x <;> cases y <;> simp_all

@[simp] theorem withBotToEReal_le_iff {x y : WithBot ℝ} :
    withBotToEReal x ≤ withBotToEReal y ↔ x ≤ y := withBotToEReal_strictMono.le_iff_le

@[simp] theorem withBotToEReal_lt_iff {x y : WithBot ℝ} :
    withBotToEReal x < withBotToEReal y ↔ x < y := withBotToEReal_strictMono.lt_iff_lt

@[simp] theorem withBotToEReal_eq_bot_iff {x : WithBot ℝ} :
    withBotToEReal x = ⊥ ↔ x = ⊥ := by cases x <;> simp

/-- `withBotToEReal` preserves addition. -/
theorem withBotToEReal_add (x y : WithBot ℝ) :
    withBotToEReal (x + y) = withBotToEReal x + withBotToEReal y := by
  cases x with
  | bot => simp
  | coe _ =>
    cases y with
    | bot => simp
    | coe _ => simp only [← WithBot.coe_add, withBotToEReal_coe, EReal.coe_add]

/-- `withBotToEReal` is continuous with respect to the order topologies. -/
theorem continuous_withBotToEReal : Continuous withBotToEReal := by
  refine (withBotToEReal_strictMono.isEmbedding_of_ordConnected ?_).continuous
  have hrange : range withBotToEReal = Iio (⊤ : EReal) := by
    ext z; simp only [mem_range, mem_Iio]
    refine ⟨fun ⟨x, hx⟩ ↦ hx ▸ (withBotToEReal_ne_top x).lt_top, fun hz ↦ ?_⟩
    cases z with
    | bot => exact ⟨⊥, rfl⟩
    | coe r => exact ⟨(r : WithBot ℝ), rfl⟩
    | top => exact absurd hz (lt_irrefl ⊤)
  exact hrange ▸ ordConnected_Iio


/-! ### Compact supremum comparison for upper semicontinuous sums -/

/-- If `f` and `h` are upper semicontinuous on a nonempty compact set `A ⊆ B`, `f t < g t` on `A`,
and `h` is not identically `⊥` on `A`, then `f + h` attains a maximum on `A` strictly below `g + h`
at some point of `B`. -/
theorem exists_isMaxOn_lt_of_lt_on_compact {D : Type*} [TopologicalSpace D]
    {f g h : D → WithBot ℝ} {A B : Set D}
    (hf : UpperSemicontinuousOn f A) (hh : UpperSemicontinuousOn h A)
    (hA : IsCompact A) (hAne : A.Nonempty) (hAB : A ⊆ B)
    (hfg : ∀ t ∈ A, f t < g t) (hh_ne : ∃ t ∈ A, h t ≠ ⊥) :
    ∃ a ∈ A, IsMaxOn (fun t ↦ f t + h t) A a ∧ ∃ b ∈ B, f a + h a < g b + h b := by
  rcases (UpperSemicontinuousOn.add_withBot hf hh).exists_isMaxOn hAne hA with ⟨a, haA, haMax⟩
  refine ⟨a, haA, haMax, ?_⟩
  cases hha : h a with
  | bot =>
    rcases hh_ne with ⟨t₀, ht₀A, ht₀_ne⟩
    have hg_ne : g t₀ ≠ ⊥ := ne_bot_of_gt (hfg t₀ ht₀A)
    refine ⟨t₀, hAB ht₀A, ?_⟩
    rw [WithBot.add_bot, ← coe_realVal_of_ne_bot hg_ne, ← coe_realVal_of_ne_bot ht₀_ne,
      ← WithBot.coe_add]; exact WithBot.bot_lt_coe _
  | coe r =>
    refine ⟨a, hAB haA, ?_⟩; rw [hha]; have hlt := hfg a haA
    cases hga : g a with
    | bot => rw [hga] at hlt; exact absurd hlt not_lt_bot
    | coe u =>
      cases hfa : f a with
      | bot => rw [WithBot.bot_add, ← WithBot.coe_add]; exact WithBot.bot_lt_coe _
      | coe s =>
        rw [hfa, hga] at hlt; rw [← WithBot.coe_add, ← WithBot.coe_add, WithBot.coe_lt_coe]
        linarith [WithBot.coe_lt_coe.mp hlt]

/-- `EReal` supremum version of the compact upper semicontinuous perturbation comparison. -/
theorem sSup_lt_sSup_of_lt_on_compact_ereal {D : Type*} [TopologicalSpace D]
    {f g h : D → WithBot ℝ} {A B : Set D}
    (hf : UpperSemicontinuousOn f A) (hh : UpperSemicontinuousOn h A) (hA : IsCompact A)
    (hAne : A.Nonempty) (hAB : A ⊆ B) (hfg : ∀ t ∈ A, f t < g t) (hh_ne : ∃ t ∈ A, h t ≠ ⊥) :
    sSup ((fun t ↦ withBotToEReal (f t + h t)) '' A) <
      sSup ((fun t ↦ withBotToEReal (g t + h t)) '' B) := by
  rcases exists_isMaxOn_lt_of_lt_on_compact hf hh hA hAne hAB hfg hh_ne with
    ⟨a, _, haMax, b, hbB, hab_lt⟩
  refine (sSup_le ?_).trans_lt ((withBotToEReal_lt_iff.mpr hab_lt).trans_le
    (le_sSup (mem_image_of_mem _ hbB)))
  rintro _ ⟨t, htA, rfl⟩; exact withBotToEReal_le_iff.mpr (haMax htA)

/-- `WithBot ℝ` supremum version of the compact upper semicontinuous perturbation comparison. -/
theorem sSup_lt_sSup_of_lt_on_compact {D : Type*} [TopologicalSpace D]
    {f g h : D → WithBot ℝ} {A B : Set D}
    (hf : UpperSemicontinuousOn f A) (hh : UpperSemicontinuousOn h A) (hA : IsCompact A)
    (hAne : A.Nonempty) (hAB : A ⊆ B) (hfg : ∀ t ∈ A, f t < g t) (hh_ne : ∃ t ∈ A, h t ≠ ⊥)
    (hbdd : BddAbove ((fun t ↦ g t + h t) '' B)) :
    sSup ((fun t ↦ f t + h t) '' A) < sSup ((fun t ↦ g t + h t) '' B) := by
  rcases exists_isMaxOn_lt_of_lt_on_compact hf hh hA hAne hAB hfg hh_ne with
    ⟨a, _, haMax, b, hbB, hab_lt⟩
  refine (csSup_le (hAne.image _) ?_).trans_lt
    (hab_lt.trans_le (le_csSup hbdd (mem_image_of_mem _ hbB)))
  rintro _ ⟨t, htA, rfl⟩; exact haMax htA

/-- `WithBot ℝ` supremum comparison when `B` is compact and `g`, `h` are USC on `B`. -/
theorem sSup_lt_sSup_of_lt_on_compact_of_isCompact {D : Type*} [TopologicalSpace D]
    {f g h : D → WithBot ℝ} {A B : Set D}
    (hf : UpperSemicontinuousOn f A) (hg : UpperSemicontinuousOn g B)
    (hh : UpperSemicontinuousOn h B) (hA : IsCompact A) (hB : IsCompact B)
    (hAne : A.Nonempty) (hAB : A ⊆ B) (hfg : ∀ t ∈ A, f t < g t) (hh_ne : ∃ t ∈ A, h t ≠ ⊥) :
    sSup ((fun t ↦ f t + h t) '' A) < sSup ((fun t ↦ g t + h t) '' B) :=
  sSup_lt_sSup_of_lt_on_compact hf (hh.mono hAB) hA hAne hAB hfg hh_ne
    ((UpperSemicontinuousOn.add_withBot hg hh).bddAbove_of_isCompact hB)


end Papers.arxiv_2112_10169
