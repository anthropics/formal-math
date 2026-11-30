/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Text.Alg.Memory.Array.Queue
public import QL.Run.Memory.Realized
import QL.Data.Index.List

/-! # A priority queue in an array: the time of its operations -/

public section

namespace QL.Queue

variable {Γ : Ctx} {S : Γ.ι → Interface} [∀ i, InterfaceCode (S i)] {κ : Γ.ι → Type} [∀ i, Enc (κ i)]
  {ans : ∀ i, AllowedAnswers (S i)} {okK : ∀ i, κ i → Prop} {k j : Γ.ι → ℕ} {pace : Pace}

@[poly] theorem poly_push {key : ∀ i, κ i} (h : Poly Γ j) (h' : Poly Γ key) :
    Poly Γ fun i => QueueQ.push (j i) (key i) :=
  (h.mk h').some

@[poly] theorem poly_pop : Poly Γ fun i => (.pop : QueueQ (κ i)) := Poly.none (α := fun i => ℕ × κ i)

theorem small_cell (hK : Small Γ κ okK) (hk : PolyU Γ k) :
    Small Γ (fun i => Cell (κ i)) fun i => Cell.Ok (okK i) (k i) := by
  obtain ⟨_, keys, hK⟩ := hK
  obtain ⟨_, numbers, le⟩ := Small.nat_le (n := fun i => 2 ^ k i) (by poly)
  refine .of_le ((keys.add numbers).add (.const 2)) ?_
  rintro i (_ | ⟨key, j⟩) h
  · exact Nat.le_add_left ..
  · have := And.intro (hK i key (h _ rfl).1) (le i j (h _ rfl).2.le)
    change 2 + (leafCount key + leafCount j) ≤ _
    omega

variable [∀ i, LinearOrder (κ i)] (hK : Small Γ κ okK) (hk : PolyU Γ k)
  (less : ∀ {Δ : Ctx} {φ : Δ.ι → Γ.ι} {x y : ∀ j, κ (φ j)}, Δ.Le Γ φ → Poly Δ x → Poly Δ y → Poly Δ fun j => x j < y j)
include hK hk

omit [∀ i, LinearOrder (κ i)] in
private theorem feas_entry (hj : Poly Γ j) :
    Feas Γ (fun i => (ans i).add (arrAns (Cell.Ok (okK i) (k i)))) fun i => entry (j i) :=
  .bind (feas_get hj (small_cell hK hk))
    (.pure ((Poly.var.option_elim .none .var).congr fun p => by cases p.2.1 <;> rfl))

include less

omit hK hk in
private theorem poly_best {Δ : Ctx} {φ : Δ.ι → Γ.ι} {a b : ∀ j, Cell (κ (φ j))} (hφ : Δ.Le Γ φ) (ha : Poly Δ a)
    (hb : Poly Δ b) : Poly Δ fun j => best (a j) (b j) := by poly [best]

private theorem feas_update {o : ∀ i, Cell (κ i)} (hj : Poly Γ j) (ho : Poly Γ o) :
    Feas Γ (fun i => (ans i).add (arrAns (Cell.Ok (okK i) (k i)))) fun i => update (k i) (j i) (o i) := by
  refine .bind (feas_set (by poly) ho) (.bind (.forEach (fun p _ x => x ≤ 2 ^ k p.1 + j p.1) (fun _ => le_rfl)
    (fun _ _ _ _ x _ le y o => (sure_climb y o).trans_le ((Nat.div_le_self ..).trans le))
    ((Small.nat_le (by poly)).mono fun _ _ ⟨_, _, _, h⟩ => h) (by poly) (by poly) ?_) (.pure .unit))
  refine .bind (feas_entry hK.weaken⁺ hk.weaken⁺ (by poly)) (.bind (feas_entry hK.weaken⁺ hk.weaken⁺ (by poly))
      (.bind (feas_set (by poly) ?_) (by poly)))
  poly [poly_best]

private theorem feas_push {q : ∀ i, QueueQ (κ i)} {key : ∀ i, κ i} (hq : Poly Γ q)
    (e : ∀ i, q i = .push (j i) (key i)) :
    Feas Γ (fun i => (ans i).add (arrAns (Cell.Ok (okK i) (k i)))) fun i => ops (k i) (q i) := by
  obtain rfl : q = fun i => .push (j i) (key i) := funext e
  have parts : Poly Γ fun i => (true, j i, key i) := hq.of_enc fun _ => rfl
  exact feas_update hK hk less parts.snd.fst (parts.snd.snd.mk parts.snd.fst).some

private theorem feas_pop {q : ∀ i, QueueQ (κ i)} (e : ∀ i, q i = .pop) :
    Feas Γ (fun i => (ans i).add (arrAns (Cell.Ok (okK i) (k i)))) fun i => ops (k i) (q i) := by
  obtain rfl : q = fun _ => .pop := funext e
  exact .bind (feas_entry hK hk (.const 1)) (.option_elim .var (.pure .none) (.bind (feas_update hK.weaken.weaken
    hk.weaken.weaken (fun hφ => less (hφ.trans Ctx.Le.refl.ext.ext)) Poly.var.snd .none) (by poly)))

/-- One program carries out the operations in polynomial time, whatever short entries the cells hold. -/
theorem feas_ops {q : ∀ i, QueueQ (κ i)} (hq : Poly Γ q) :
    Feas Γ (fun i => (ans i).add (arrAns (Cell.Ok (okK i) (k i)))) fun i => ops (k i) (q i) := by
  refine .cond (R := fun i => ∃ j key, q i = .push j key) (R' := fun i => q i = .pop) (Poly.val_hd hq).1 (fun i => ?_)
    ?_ (feas_pop hK.weakenSub hk.weakenSub (fun hφ => less (hφ.trans Ctx.Le.refl.sub)) (·.2))
  · beta_reduce
    cases q i
    exacts [.inl ⟨⟨_, _, rfl⟩, nofun⟩, .inr ⟨rfl, rfl⟩]
  · choose j key e using fun p : (Γ.sub fun i => ∃ j key, q i = .push j key).ι => p.2
    exact feas_push hK.weakenSub hk.weakenSub (fun hφ => less (hφ.trans Ctx.Le.refl.sub)) hq.weakenSub e

end QL.Queue

namespace QL.Realized

open Alg

variable {Γ : Ctx} {S : Γ.ι → Interface} [∀ i, InterfaceCode (S i)] {ans : ∀ i, AllowedAnswers (S i)}

/-- A priority queue for the indices below `2 ^ k`. -/
def queue {κ : Γ.ι → Type} [∀ i, Enc (κ i)] [∀ i, Enc.Injective (κ i)] [∀ i, LinearOrder (κ i)] {okK : ∀ i, κ i → Prop}
    {k : Γ.ι → ℕ} (hK : Small Γ κ okK) (hk : PolyU Γ k)
    (less : ∀ {Δ : Ctx} {φ : Δ.ι → Γ.ι} {x y : ∀ j, κ (φ j)}, Δ.Le Γ φ → Poly Δ x → Poly Δ y →
      Poly Δ fun j => x j < y j) :
    Realized Γ ans (fun _ => QL.queue) (fun _ => ∅) (fun i q _ => Queue.Allowed (okK i) (k i) q)
      (fun i => Queue.Allowed (okK i) (k i)) (fun i => Queue.answers (k i)) fun i => 2 ^ (k i + 1) where
  Cell i := Queue.Cell (κ i)
  ok i := Queue.Cell.Ok (okK i) (k i)
  cells := Queue.small_cell hK hk
  size := by poly
  ops i := Queue.ops (k i)
  rel i := Queue.Stores (okK i) (k i)
  steps i := 4 * k i + 3
  start _ := Queue.stores_empty
  used i := 2 ^ (k i + 1)
  fewer _ := le_rfl
  carried _ := Queue.carried
  brisk := Queue.feas_ops hK.weaken hk.weaken (fun hφ => less (hφ.trans Ctx.Le.refl.ext)) .var
  abides _ _ := Queue.abides_ops
  answers := have ⟨_, numbers, le⟩ := Small.nat_le (n := fun i => 2 ^ k i) (by poly)
    ⟨_, numbers.add (.const 2), by
      rintro i (_ | _) a - h
      · exact le_add_left one_le_two
      · cases a
        exacts [Nat.le_add_left .., (Nat.add_comm ..).trans_le (Nat.add_le_add_right (le i _ (h _ rfl).le) 2)]⟩
  short _ _ := ⟨rfl, fun _ => rfl⟩
  plain _ := Queue.unmarked_ops

end QL.Realized
