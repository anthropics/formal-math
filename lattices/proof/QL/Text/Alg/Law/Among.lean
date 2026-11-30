/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.Num.Series.Basic
public import QL.Text.Alg.Law.Basic
public import QL.Text.Alg.Cost.Events
import QL.Num.Series.Extended

/-! # Texts among the oracles: the output is no worse than a sample from a law in a set -/

public section

open scoped ENNReal

namespace QL.Alg

variable {S : Interface} {α β : Type}

/-- The text `t` is one of the oracles whose answer has a law in `M`. -/
@[expose] def Among (t : Alg S α) (L : Laws S) (M : Set (PMF α)) : Prop :=
  ∀ f, t.wp (L.fn 0) 0 f ≤ ⨆ μ ∈ M, ∑' a, μ a * f a

variable {L : Laws S} {ans : AllowedAnswers S} {t : Alg S α} {μ : PMF α} {M M' : Set (PMF α)}
  {P : α → Prop}

namespace Among

variable {ε : ℝ}

theorem mono (h : Among t L M) (e : M ⊆ M') : Among t L M' := fun f => (h f).trans (biSup_mono e)

theorem of_dist (h : t.Dist L μ) (e : μ ∈ M) : Among t L M := fun f => (h f).trans_le (le_iSup₂_of_le μ e le_rfl)

theorem le_fn {S' : Interface} {L' : Laws S'} {q} {t : Alg S (S'.Answer q)} (h : Among t L (L' q)) (f) :
    t.wp (L.fn 0) 0 f ≤ L'.fn 0 q f := (h f).trans le_add_self

theorem sure (h : Among t L M) : t.Sure L.ans fun a => ∃ μ ∈ M, μ a ≠ 0 := fun a o => by
  classical
  by_contra! e
  refine o.wp_ne_zero (p := 0) (τ := 0) (f := fun b => if b = a then 1 else 0) (by simp)
    (nonpos_iff_eq_zero.1 ((h _).trans (iSup₂_le fun μ hμ => ?_)))
  simp [tsum_ite_eq, e μ hμ]

theorem map (h : Among t L M) (g : α → β) : Among (t.bind fun a => .pure (g a)) L ((·.map g) '' M) := fun f => by
  refine (h _).trans (iSup₂_le fun μ hμ => le_iSup₂_of_le _ ⟨μ, hμ, rfl⟩ (PMF.tsum_map_mul ..).ge)

/-- A coin that shows `a` with probability `ε`, and otherwise the good answer `b`. -/
private theorem mix_le {Ok Good : α → Prop} (h₀ : 0 ≤ ε) (h₁ : ε ≤ 1) {a b} (ha : Ok a) (hb : Ok b ∧ Good b)
    (f : α → ℝ≥0∞) : .ofReal ε * f a + (1 - .ofReal ε) * f b ≤
      ⨆ μ ∈ {μ : PMF α | (∀ a, μ a ≠ 0 → Ok a) ∧ μ.prob {a | ¬Good a} ≤ ε}, ∑' a, μ a * f a := by
  let coin : PMF Bool := .ofFintype (cond · (.ofReal ε) (1 - .ofReal ε)) (by simp [h₁])
  refine le_iSup₂_of_le (coin.map (cond · a b)) ⟨fun c hc => ?_, ?_⟩ (by rw [PMF.tsum_map_mul]; simp [coin])
  · obtain ⟨_ | _, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hc
    exacts [hb.1, ha]
  · rw [PMF.pr_map]
    refine (coin.pr_mono (B := {true}) ?_).trans (by simp [coin, PMF.real, h₀])
    rintro (_ | _) bad
    exacts [(bad hb.2).elim, rfl]

/-- A text whose outputs are in `Ok`, and in `Good` but for the probability `ε`, is among the laws with these
properties, if some answer is good; nothing is asked of termination. -/
theorem of_good {Ok Good : α → Prop} (h₀ : 0 ≤ ε) (h₁ : ε ≤ 1) (some : ∃ a, Ok a ∧ Good a) (sure : t.Sure L.ans Ok)
    (h : t.prob L (¬Good ·) ≤ .ofReal ε) : Among t L {μ | (∀ a, μ a ≠ 0 → Ok a) ∧ μ.prob {a | ¬Good a} ≤ ε} := by
  intro f
  obtain ⟨a₀, ha₀⟩ := some
  have : Nonempty {a // Ok a ∧ Good a} := ⟨⟨a₀, ha₀⟩⟩
  have : Nonempty {a // Ok a} := ⟨⟨a₀, ha₀.1⟩⟩
  obtain ⟨y, hy⟩ : ∃ y, y = ⨆ a : {a // Ok a ∧ Good a}, f a := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z, z = ⨆ a : {a // Ok a}, f a := ⟨_, rfl⟩
  have le_y a (ok : Ok a) (good : Good a) : f a ≤ y := hy ▸ le_iSup_of_le ⟨a, ok, good⟩ le_rfl
  have le_z a (ok : Ok a) : f a ≤ z := hz ▸ le_iSup_of_le ⟨a, ok⟩ le_rfl
  have le : y ≤ z := hy.trans_le (iSup_le fun a => le_z a a.2.1)
  have split : t.wp (L.fn 0) 0 f ≤ t.prob L (¬Good ·) * (z - y) + y :=
    wp_le_prob (fun a o _ => (le_z a (sure a o)).trans_eq (tsub_add_cancel_of_le le).symm)
      fun a o good => le_y a (sure a o) (not_not.1 good)
  have mix : .ofReal ε * (z - y) + y = .ofReal ε * z + (1 - .ofReal ε) * y :=
    calc _ = .ofReal ε * (z - y) + (.ofReal ε + (1 - .ofReal ε)) * y := by
          rw [add_tsub_cancel_of_le (ENNReal.ofReal_le_one.2 h₁), one_mul]
      _ = _ := by rw [add_mul, ← add_assoc, ← mul_add, tsub_add_cancel_of_le le]
  grw [split, h, mix, hy, hz, ENNReal.mul_iSup, ENNReal.mul_iSup]
  exact ENNReal.iSup_add_iSup_le fun a b => mix_le h₀ h₁ a.2 b.2 f

/-- The text has a possible law, and it is among the oracles with its possible laws. -/
private structure Attains (t : Alg S α) (L : Laws S) : Prop where
  exists_below : ∃ μ, Below t L μ
  among : Among t L {μ | Below t L μ}

private theorem Attains.pure (a : α) : Attains (.pure a : Alg S α) L := ⟨⟨_, .pure a⟩, of_dist (.pure a) (Below.pure a)⟩

private theorem Attains.bind {k : α → Alg S β} (h : Attains t L) (hk : ∀ a, t.Out L.ans a → Attains (k a) L) :
    Attains (t.bind k) L := by
  obtain ⟨μ₀, h₀⟩ := h.exists_below
  obtain ⟨ν, -⟩ := (hk _ (h₀.out μ₀.support_nonempty.some_mem)).exists_below
  let Next (a : α) := {κ : PMF β // t.Out L.ans a → Below (k a) L κ}
  have nonempty (a) : Nonempty (Next a) := by
    by_cases o : t.Out L.ans a
    · exact have ⟨κ, below⟩ := (hk a o).exists_below; ⟨κ, fun _ => below⟩
    · exact ⟨ν, fun o' => (o o').elim⟩
  have below {μ} (hμ : Below t L μ) (κ : ∀ a, Next a) : Below (t.bind k) L (μ.bind fun a => (κ a).1) :=
    hμ.bind fun a possible => (κ a).2 (hμ.out possible)
  have rest f a (o : t.Out L.ans a) : (k a).wp (L.fn 0) 0 f ≤ ⨆ κ : Next a, ∑' b, κ.1 b * f b :=
    ((hk a o).among f).trans (iSup₂_le fun κ hκ => le_iSup_of_le ⟨κ, fun _ => hκ⟩ le_rfl)
  refine ⟨⟨_, below h₀ fun a => (nonempty a).some⟩, fun f => (h.among _).trans (iSup₂_le fun μ hμ => ?_)⟩
  calc ∑' a, μ a * (k a).wp (L.fn 0) 0 f ≤ ∑' a, μ a * ⨆ κ : Next a, ∑' b, κ.1 b * f b :=
        PMF.tsum_mul_mono fun a possible => rest f a (Below.out hμ possible)
    _ ≤ ⨆ κ : ∀ a, Next a, ∑' a, μ a * ∑' b, (κ a).1 b * f b := by
        simp only [ENNReal.mul_iSup]
        exact ENNReal.tsum_iSup_le _
    _ ≤ _ := iSup_le fun κ => le_iSup₂_of_le _ (below hμ κ) (PMF.tsum_bind_mul ..).ge

private theorem attains (ne : ∀ q, t.Asked L.ans q → (L q).Nonempty) (fin : t.events (.on L.ans) ≠ ⊤) :
    Attains t L := by
  refine events_induction (P := fun t => Attains t L) .pure
    (fun _ => ⟨⟨_, Law.note.below⟩, of_dist .note Law.note.below⟩)
    (fun q ne => ⟨ne.imp fun _ => .ask, fun f => (zero_add _).le.trans (biSup_mono fun _ => Below.ask)⟩) .bind
    (fun unrolled => ⟨?_, ?_⟩) ne fin
  · simpa only [Below, wp_round (L.good 0), zero_add] using unrolled.exists_below
  · simpa only [Among, Below, wp_round (L.good 0), zero_add] using unrolled.among

/-- A text that ends after boundedly many events is among the oracles whose laws are its possible laws. -/
theorem below (ne : ∀ q, t.Asked L.ans q → (L q).Nonempty) (fin : t.events (.on L.ans) ≠ ⊤) :
    Among t L {μ | Below t L μ} := (attains ne fin).among

theorem of_below (ne : ∀ q, t.Asked L.ans q → (L q).Nonempty) (hL : ∀ q a, L.ans q a → ans q a) {E : ℕ}
    (fin : t.events (.on ans) ≤ E) (h : ∀ μ, Below t L μ → μ ∈ M) : Among t L M := by
  have bounded : t.events (.on L.ans) ≤ E := (events_mono fun q a o => hL q a (Laws.ans_on.1 o)).trans fin
  exact (below ne (ne_top_of_le_ne_top (ENNReal.natCast_ne_top E) bounded)).mono h

end Among

end QL.Alg
