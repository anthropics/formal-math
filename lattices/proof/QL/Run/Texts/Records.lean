/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Run.Short.Basic
public import QL.Text.Alg.Cost.Spaced
import QL.Data.Basic.Compare

/-! # The records of a text with finitely many rounds between two calls

A program that carries out such a text comes to every record of the text, so the room that it has for a record bounds
the values that the text records. -/

public section

open scoped ENNReal

namespace QL

open Alg Tape Filter

variable {S : Interface} {α : Type} {ans : AllowedAnswers S} {t : Alg S α} {M : ℕ} {x : ℝ≥0∞}

/-- The state says whether a value was recorded that costs more than `M`. -/
@[instance_reducible] private noncomputable def seen (M : ℕ) : Marking (Bool → ℝ≥0∞) where
  mark v f := if noteCost v ≤ M then f else fun _ => f true
  le v f g c h := by
    split
    exacts [h, fun _ => h true]
  add_le v f c := by split <;> rfl

/-- The best answers are given until such a value is recorded; what follows the next call is not counted. -/
private noncomputable def leading (ans : AllowedAnswers S) : FnT S Bool := fun q f μ =>
  bif μ then 0 else ⨅ (a) (_ : ans q a), f a false

/-- The worst answers are given; what follows the call number `n + 1` is not counted. -/
private noncomputable def limited (ans : AllowedAnswers S) : FnT S ℕ := fun q g n =>
  n.casesOn 0 fun n => ⨆ (a) (_ : ans q a), g a n

private theorem le_limited {q a g n} (ha : ans q a) : g a n ≤ limited ans q g (n + 1) :=
  le_iSup₂_of_le (f := fun a (_ : ans q a) => g a n) a ha le_rfl

private theorem good_leading : (leading ans).Good ans := .of_apply fun q f g c e μ => by
  cases μ
  · simp only [leading, Bool.cond_false, ENNReal.add_iInf]
    exact iInf₂_mono fun a ha => e a ha false
  · exact zero_le

private theorem good_limited : (limited ans).Good ans := .of_apply fun q f g c e n => by
  cases n
  exacts [zero_le, iSup₂_le fun a ha => (e a ha _).trans (add_le_add_right (le_limited ha) c)]

section
variable {f : α → Bool → ℝ≥0∞} {g : α → ℕ → ℝ≥0∞}

local notation "value" => @Alg.wp _ _ _ _ (seen M) (Fn.price (leading ans) x) x _
local notation "cost" => Alg.wp (Fn.price (limited ans) x) x

/-- After a long record at most the rounds up to the next call are counted. -/
private theorem after (le : ∀ a n, f a true ≤ g a n) (n) : value t f true ≤ cost t g n := by
  -- after the record (`μ = true`) the least of the costs `y n` is a bound; before it nothing is claimed
  let φ (y : ℕ → ℝ≥0∞) (μ : Bool) : ℝ≥0∞ := bif μ then ⨅ n, y n else ⊤
  have after {u y} (h : u true ≤ ⨅ n, y n) : u ≤ φ y := fun | true => h | false => le_top
  refine (wp_le_map_marked (φ := φ) (ans := ⊤) (good_limited.price x).top (mono := fun _ _ le => after (iInf_mono le))
    (hτ := fun _ => after ENNReal.add_iInf.le) (marks := fun v _ _ le => after ?_)
    (hq := fun _ _ _ _ _ => after (le_iInf fun _ => add_le_add_right zero_le x))
    (h := fun a _ => after (le_iInf (le a))) true).trans (iInf_le _ n)
  by_cases short : noteCost v ≤ M <;> simpa [Marking.mark, short, φ] using le true

/-- The oracle leads the execution to a long record, or to an output of small value. -/
private theorem before (le : ∀ a n, f a true ≤ g a n)
    (h : (∃ a, t.Out ans a ∧ ∀ᶠ n in atTop, f a false ≤ g a n) ∨ ∃ v, t.Noted ans v ∧ M < noteCost v) :
    ∀ᶠ n in atTop, value t f false ≤ cost t g n := by
  induction t with
  | pure a =>
    obtain ⟨_, rfl, small⟩ | ⟨_, ⟨⟩, -⟩ := h
    exact small
  | note v =>
    by_cases short : noteCost v ≤ M
    · obtain ⟨_, rfl, small⟩ | ⟨_, rfl, long⟩ := h
      exacts [by simpa [wp, Marking.mark, short] using small, (long.not_ge short).elim]
    · exact .of_forall fun n => by simpa [wp, Marking.mark, short] using le () n
  | ask q =>
    obtain ⟨a, ha, small⟩ | ⟨_, ⟨⟩, -⟩ := h
    obtain ⟨m, small⟩ := eventually_atTop.1 small
    refine eventually_atTop.2 ⟨m + 1, ?_⟩
    rintro (_ | n) late
    · omega
    · exact add_le_add_right (((iInf₂_le a ha).trans (small n (by omega))).trans (le_limited ha)) x
  | bind t k ih ih' =>
    refine ih (fun a => after le) ?_
    obtain ⟨y, ⟨a, out, out'⟩, small⟩ | ⟨v, noted | ⟨a, out, noted⟩, long⟩ := h
    exacts [.inl ⟨a, out, ih' a le (.inl ⟨y, out', small⟩)⟩, .inr ⟨v, noted, long⟩,
      .inl ⟨a, out, ih' a le (.inr ⟨v, noted, long⟩)⟩]
  | loop b s ih =>
    have round s (h : (∃ y, (b s).Out ans y ∧ ∀ᶠ n in atTop, Sum.elim (fun s => value (.loop b s) f) f y false ≤
        Sum.elim (fun s => cost (.loop b s) g) g y n) ∨ ∃ v, (b s).Noted ans v ∧ M < noteCost v) :
        ∀ᶠ n in atTop, value (.loop b s) f false ≤ cost (.loop b s) g n := by
      refine (ih s ?_ h).mono fun n body => (wp_loop_eq_apply (good_leading.price x) b f s false).trans_le
        ((add_le_add_right body x).trans (le_wp_loop_apply (good_limited.price x) b g s n))
      rintro (s' | a)
      exacts [after le, le a]
    have back s' (r : Reach ans b s s') (last : ∀ᶠ n in atTop, value (.loop b s') f false ≤ cost (.loop b s') g n) :
        ∀ᶠ n in atTop, value (.loop b s) f false ≤ cost (.loop b s) g n :=
      r.head_induction_on last fun out _ rest => round _ (.inl ⟨_, out, rest⟩)
    obtain ⟨a, ⟨s', r, out⟩, small⟩ | ⟨v, ⟨s', r, noted⟩, long⟩ := h
    exacts [back s' r (round s' (.inl ⟨_, out, small⟩)), back s' r (round s' (.inr ⟨v, noted, long⟩))]

end

/-- Up to the call number `n + 1` there are finitely many events. -/
private theorem cost_le {cnt} {R : ℕ} (h : Spaced ans cnt R t) (n : ℕ) :
    t.wp ((limited ans).price x) x (fun _ n => R * x * n) n ≤ R * x + R * x * n := by
  let Φ (n : ℕ) : ℝ≥0∞ := R * x * n
  have good := (good_limited (ans := ans)).price x
  have gain q : (limited ans).price x q (fun _ => (R * x + 0 : ℝ≥0∞) + Φ) ≤ x + Φ := by
    rintro (_ | n)
    · exact add_le_add_right zero_le x
    · refine add_le_add_right (iSup₂_le fun _ _ => le_of_eq ?_) x
      simp only [Payoff.add_apply, Φ]
      push_cast
      ring
  have cost q : (limited ans).price x q (fun _ => Φ) ≤ x + Φ :=
    (good.le_of_le q fun _ _ _ => le_add_self).trans (gain q)
  exact h.wp_le (Φ := Φ) (c := 0) le_rfl ⟨good, cost, fun q _ => gain q⟩ (fun _ _ => (Payoff.zero_add _).ge)
    (fun _ _ => le_rfl) n

/-- The steps are counted until a value is recorded that costs more than `M`. -/
@[reducible] private noncomputable def counting (M : ℕ) : Tape.World Bool where
  T m _ _ _ μ := bif μ then 0 else m
  τ := 1
  most := M
  marking := seen M
  zero _ _ _ μ := by cases μ <;> simp
  mono _ _ _ _ μ := by cases μ <;> simp
  step _ _ _ _ _ μ _ _ _ := by cases μ <;> simp [add_comm]
  note m v _ _ μ _ cheap := by
    have one_le : (1 : ℝ≥0∞) ≤ noteCost v := Nat.one_le_cast.2 (by simp [noteCost])
    rw [Marking.mark, seen]
    cases μ <;> simp [Nat.cast_le.1 cheap, add_comm, one_le]

private theorem answers_leading {space : Space} [InterfaceCode S] : (counting M).Answers .nil (leading ans) 0 := by
  rintro q m k σ (_ | _) -
  exacts [le_iInf₂ fun _ _ => le_rfl, zero_le]

/-- If a longer value were recorded, the number of steps of a machine that never stops would be bounded. -/
theorem SimY.notes {space : Space} [InterfaceCode S] [Enc α] {c y : BinaryTree} {K L Z R : ℕ} {cnt}
    (h : SimY ans c y t K L Z) (spaced : Spaced ans cnt R t) : t.Notes ans (·.size ≤ Z) := by
  intro v noted
  by_contra! long
  have dear : 16 * Z < noteCost v := by
    have length := BinaryTree.length_prefixCode v
    simp only [noteCost]
    omega
  obtain ⟨n, led⟩ := (before (x := L) (f := fun _ μ => bif μ then 0 else ⊤) (g := fun _ n => R * L * n)
    (fun _ _ => zero_le) (.inr ⟨v, noted, dear⟩)).exists
  let B := K + (R * L + R * L * n)
  have bounded (m : ℕ) : (m : ℝ≥0∞) ≤ B := by
    have run := h.run (W := counting (16 * Z)) good_leading le_rfl answers_leading m .nil .nil false
      ⟨le_top, le_rfl, fun _ => rfl⟩
    simp only [mul_one] at run
    simp only [B, Nat.cast_add, Nat.cast_mul]
    refine run.trans (add_le_add_right (le_trans ?_ (led.trans (cost_le spaced n))) _)
    refine wp_mono_apply (good_leading.price _) ?_ false
    rintro _ - (_ | _)
    exacts [le_top, le_rfl]
  exact Nat.not_succ_le_self B (Nat.cast_le.1 (bounded (B + 1)))

variable {space : Space} {Γ : Ctx} {S : Γ.ι → Interface} [∀ i, InterfaceCode (S i)] {β : Γ.ι → Type} [∀ i, Enc (β i)]
  {ans : ∀ i, AllowedAnswers (S i)} {t : ∀ i, Alg (S i) (β i)} {c : BinaryTree} {K L Z m n : Γ.ι → ℕ} (hK : PBd Γ K)
  (hL : PBd Γ L) (hZ : PBd Γ Z) (h : ∀ i, SimY (ans i) c (Γ.inp i) (t i) (K i) (L i) (Z i))
  (hs : Small Γ β fun i => (t i).Out (ans i)) (hm : PBd Γ m)
  (hq : ∀ i, (t i).Asks (ans i) fun q => (InterfaceCode.q q).size ≤ m i)
include hK hL hZ h hs hm hq

/-- A program for a text with finitely many rounds between two calls. -/
theorem Feas.of_spaced (spaced : ∀ i, Spaced (ans i) ⊤ (n i) (t i)) : Feas Γ ans t :=
  intro hK hL hZ h hs hm hq ⟨_, hZ, fun i => (h i).notes (spaced i)⟩

/-- A program for a text with finitely many events. -/
theorem Feas.of_events (few : ∀ i, (t i).events (.on (ans i)) ≤ n i) : Feas Γ ans t :=
  of_spaced hK hL hZ h hs hm hq fun i => .of_events (few i)

end QL
