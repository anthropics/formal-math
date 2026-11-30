/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.Comb.Fun
import QL.Quantum.Stages.Rules.Family
public import QL.Quantum.Stages.Rules.Hom
public import QL.Quantum.Stream.Rules.Sem

/-! # Lists of steps on other cells -/

public section

namespace QL

open Function Matrix QL.BinaryTree
open scoped Kronecker

/-- The local tapes lie `s` places further up, the work cell `c` lies at `f c`, and `k` cells lie below on the trash. -/
@[expose] def Cell.shift (s : ℕ) (f : ℕ → ℕ) (k : ℕ) : Cell → Cell
  | (.loc, t) => (.loc, t + s)
  | (.work, c) => (.work, f c)
  | (.trash, c) => (.trash, k + c)

@[inherit_doc Cell.shift] abbrev Site.shift (s : ℕ) (f : ℕ → ℕ) (k : ℕ) : Site → Site := Prod.map (Cell.shift s f k) id

/-- Room for `o` work cells at the place `a`. -/
@[expose] def makeRoom (a o c : ℕ) : ℕ := if c < a then c else c + o

theorem makeRoom_injective (a o : ℕ) : (makeRoom a o).Injective := fun _ _ => by simp only [makeRoom]; grind

section
variable {s k : ℕ} {f : ℕ → ℕ} (hf : f.Injective)

theorem Site.not_mem_range_shift {w : Site} : w ∉ Set.range (shift s f k) ↔
    w.1.1 = .loc ∧ w.1.2 < s ∨ w.1.1 = .work ∧ w.1.2 ∉ Set.range f ∨ w.1.1 = .trash ∧ w.1.2 < k := by
  have above {s c : ℕ} : (∀ t, ¬t + s = c) ↔ c < s := ⟨fun h => not_le.1 fun le => h _ (Nat.sub_add_cancel le),
      by omega⟩
  have all {p : Zone → Prop} : (∀ z, p z) ↔ p .loc ∧ p .work ∧ p .trash :=
    ⟨fun h => ⟨h _, h _, h _⟩, fun h z => by cases z <;> simp [h]⟩
  obtain ⟨⟨_ | _ | _, c⟩, i⟩ := w <;> simp [Cell.shift, all, above, Nat.add_comm k]

include hf

theorem Cell.shift_injective : (shift s f k).Injective := by
  rintro ⟨_ | _ | _, _⟩ ⟨_ | _ | _, _⟩ <;> simp [shift, hf.eq_iff]

/-- The basis state `z` is `u` on the shifted cells and `y` on the others. -/
theorem Site.extend_shift {u y z : Site → Bool} (moved : ∀ w, z (shift s f k w) = u w)
    (loc : ∀ t < s, ∀ i, z ((.loc, t), i) = y ((.loc, t), i))
    (work : ∀ c ∉ Set.range f, ∀ i, z ((.work, c), i) = y ((.work, c), i))
    (trash : ∀ c < k, ∀ i, z ((.trash, c), i) = y ((.trash, c), i)) : extend (shift s f k) u y = z :=
  ((Cell.shift_injective hf).prodMap injective_id).extend_eq moved fun ⟨⟨_, c⟩, i⟩ off => by
    obtain ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ := (not_mem_range_shift (s := s) (f := f) (k := k)).1 (not_exists.2 off)
    exacts [loc c h i, work c h i, trash c h i]

variable [Extra]

omit hf in
/-- The operations are moved along an injection of the cells that keeps the trash. -/
theorem Op.moved {ρ : Cell → Cell} (inj : ρ.Injective) (trash : ∀ c, (ρ c).1 = .trash → c.1 = .trash) {defers watch} :
    (ops defers watch).Moved (ops defers watch) (onto ρ) (Prod.map ρ id) := by
  have wires : (Prod.map ρ (id : ℕ → ℕ)).Injective := inj.prodMap injective_id
  refine { inj := wires, rows := fun r row => ⟨fun i s hs => ?_, row.2.map (.of fun _ _ _ e => ⟨congrArg ρ e.1, e.2⟩)⟩
           act := ?_, inv := ?_, plain := ?_, observes := ?_, defers := id, writes := ?_ }
  · obtain ⟨s, hs', rfl⟩ := Option.map_eq_some_iff.1 hs
    exact mt (trash _) (row.1 i s hs')
  · rintro (C | ⟨c, c'⟩ | _) y ψ
    · exact Circ.act_on_push wires C y ψ
    · refine Acts.map_push (part := (· ∘ Prod.map ρ id)) (extend_comp wires) (extend_comp_self _) wires.extend_twice
        (fun ψ u z => congrArg ψ (funext fun s => ?_)) y ψ
      by_cases hs : ∃ i, Prod.map ρ id i = s
      · obtain ⟨i, rfl⟩ := hs
        rw [wires.extend_apply]
        simp only [Function.comp_apply]
        rw [← wires.extend_apply u z]
        exact congrArg _ (Prod.ext (inj.swap_apply ..) rfl)
      · have off (c) : s.1 ≠ ρ c := fun e => hs ⟨(c, s.2), Prod.ext e.symm rfl⟩
        rw [extend_apply' _ _ _ hs]
        simp only [Function.comp_apply]
        rw [show Prod.map _ id s = s from Prod.ext (Equiv.swap_apply_of_ne_of_ne (off _) (off _)) rfl]
        exact extend_apply' _ _ _ hs
    · rfl
  · rintro (_ | _ | _) <;> simp [ops, onto, Circ.adj_on]
    rfl
  · rintro (_ | _ | _) plain
    exacts [nofun, nofun, (plain _ rfl).elim]
  · rintro _ _ ⟨c, rfl, rfl⟩
    exact ⟨_, rfl, rfl⟩
  · cases watch <;> rintro _ ⟨⟩
    refine ⟨_, rfl, ?_⟩
    rintro (C | ⟨c, c'⟩ | _) w hit
    · obtain ⟨_, mem, hw⟩ := hit
      obtain ⟨γ, hγ, rfl⟩ := List.mem_map.1 mem
      exact ⟨γ, hγ, (List.mem_map_of_injective wires).1 (γ.targets_map _ ▸ hw)⟩
    exacts [hit.imp (inj ·) (inj ·), hit]

variable [Sockets] {l : List Ins} {e x : ℕ}

/-- The steps on other cells are the operations on these cells. -/
theorem Ins.Keeps.moved (hl : Keeps e l x) (s k : ℕ) {defers watch} : ∃ m,
    (Op.ops defers watch).Moved (Op.ops defers watch) m (Site.shift s f k) ∧
      trace (l.map (Ins.onto s f)) (k + x) = (trace l x).map m := by
  refine ⟨_, Op.moved (Cell.shift_injective hf) (by rintro ⟨_ | _ | _, _⟩ <;> simp [Cell.shift]), ?_⟩
  induction l generalizing x with
  | nil => rfl
  | cons i l ih =>
    rw [List.map_cons, trace, trace, hl.1.next_onto, ih hl.2, List.map_cons]
    rcases i with _ | ⟨_ | _, _⟩ | _ | _ <;> simp [op, Ins.onto, Op.onto, Circ.on_on, cell, Cell.shift] <;> rfl

theorem Ins.Keeps.run_onto (hl : Keeps e l x) {B : Type} [Fintype B] {u} {c : B → ℂ} {z : B → Site → Bool}
    (h : run l x (.ket u) = ∑ b, c b • .ket (z b)) (y) : run (l.map (Ins.onto s f)) (k + x)
      (.ket (extend (Site.shift s f k) u y)) = ∑ b, c b • .ket (extend (Site.shift s f k) (z b) y) := by
  obtain ⟨m, M, moved⟩ := hl.moved hf s k
  have along (q : List Op) ψ : Op.ops.run (q.map m) (Acts.push (extend (Site.shift s f k) · y) ψ) =
      Acts.push (extend (Site.shift s f k) · y) (Op.ops.run q ψ) := by
    induction q generalizing ψ with
    | nil => rfl
    | cons o q ih => exact (congrArg (Op.ops.run (q.map m)) (M.act o y ψ)).trans (ih _)
  simp only [← Acts.push_ket (extend_injective M.inj y), run, moved, along, h, map_sum, map_smul]

end

/-! ## Registers side by side -/

namespace Lay
variable {A B C : Type} {α : Lay A} {γ : Lay C} {e o : ℕ} {T : ℕ → BinaryTree}

/-- `γ` lies to the left, and below on the trash. -/
theorem seat_right (a c) :
    extend (Site.shift 0 (γ.w + ·) γ.g) (α.seat T a) (γ.seat T c) = (γ.prod α).seat T (c, a) := by
  refine Site.extend_shift (add_right_injective _) ?_ nofun (fun n off i => ?_) fun n low i => ?_
  · rintro ⟨⟨_ | _ | _, _⟩, _⟩ <;> simp [Cell.shift, seat, prod]
  · have low : n < γ.w := not_le.1 fun le => off ⟨_, Nat.add_sub_cancel' le⟩
    simp [seat, prod, low, low.trans_le (Nat.le_add_right ..)]
  · simp [seat, prod, low, low.trans_le (Nat.le_add_right ..)]

/-- The register `γ`, `e` cells further to the right. -/
@[expose] def beyond (γ : Lay C) (e : ℕ) : Lay C := { γ with w := e + γ.w, work c k := γ.work c (k - e) }

/-- `γ` lies to the right of the window; it may lie below on the trash if `α` has nothing there. -/
theorem seat_left (hα : α.w ≤ e) (hγ : γ.w ≤ o) (fills : α.w = e ∨ γ.w = 0) (below : γ.g = 0 ∨ α.g = 0) (a c) :
    extend (Site.shift 0 (makeRoom e o) γ.g) (α.seat T a) ((γ.beyond e).seat T c) = (α.prod γ).seat T (a, c) := by
  refine Site.extend_shift (makeRoom_injective ..) ?_ nofun (fun n off i => ?_) fun n low i => ?_
  · rintro ⟨⟨_ | _ | _, _⟩, _⟩ <;> simp only [Cell.shift, seat, prod, makeRoom, Prod.map, id_eq] <;> grind
  · have : e ≤ n := not_lt.1 fun lt => off ⟨n, by simp [makeRoom, lt]⟩
    simp only [seat, prod, beyond]
    grind
  · simp only [seat, prod, beyond]
    grind

/-- Two further local tapes lie below. -/
theorem seat_up (u v x : BinaryTree) (a) : extend (Site.shift 2 (0 + ·) 0) (α.seat (tapes [x]) a)
    (unit.seat (tapes [u, v]) ()) = α.seat (tapes [u, v, x]) a := by
  refine Site.extend_shift (add_right_injective _) ?_ ?_ (fun n off => (off ⟨n, n.zero_add⟩).elim) nofun
  · rintro ⟨⟨_ | _ | _, _⟩, _⟩ <;> simp [Cell.shift, seat]
    rfl
  · rintro (_ | _ | _) h i <;> first | rfl | omega

theorem agree_pi_succ (n : ℕ) : (α.pi (n + 1)).Agree (α.prod (α.pi n)) fun a => (a 0, Fin.tail a) := by
  have key {X : Type} (a : Fin (n + 1) → A) (w k : ℕ) (f : A → ℕ → X) (d : X) (hk : k < (n + 1) * w) :
      (if h : k / w < n + 1 then f (a ⟨_, h⟩) (k % w) else d) = if k < w then f (a 0) k else
        if h : (k - w) / w < n then f (Fin.tail a ⟨_, h⟩) ((k - w) % w) else d := by
    have hw : 0 < w := Nat.pos_of_ne_zero (by rintro rfl; simp at hk)
    split_ifs with h₁ h₂ h₃ h₂ h₃
    · simp [Nat.div_eq_of_lt h₂, Nat.mod_eq_of_lt h₂]
    · have : k / w = (k - w) / w + 1 := Nat.div_eq_sub_div hw (by omega)
      rw [← Nat.mod_eq_sub_mod (by omega)]
      congr 2
      exact Fin.ext this
    · have : k / w = (k - w) / w + 1 := Nat.div_eq_sub_div hw (by omega)
      omega
    · exact (h₁ ((Nat.div_lt_iff_lt_mul hw).2 hk)).elim
    · exact (h₁ ((Nat.div_lt_iff_lt_mul hw).2 hk)).elim
    · rfl
  have size (w : ℕ) : w + n * w = (n + 1) * w := by ring
  refine ⟨(size _).symm, fun a k i => ?_, fun a k hk => key a _ _ _ _ hk⟩
  by_cases hk : k < (n + 1) * α.w <;> simp only [pi, prod, size, hk, decide_true, decide_false, Bool.false_and]
  rw [key a _ _ _ _ hk]

end Lay

namespace LImpl
variable [Extra] [Sockets] {A B C : Type} [Fintype B] [Fintype C] [DecidableEq C] {α : Lay A} {β : Lay B} {γ : Lay C}
  {l x e e' o S} {U : Matrix B A ℂ}

/-- A further register lies to the right. -/
theorem first (h : LImpl l x e S α β U) (hα : α.w = e) (hβ : β.w = e) (hγ : γ.g = 0) (le : e + γ.w ≤ e') :
    LImpl l x e' S (α.prod γ) (β.prod γ) (U ⊗ₖ (1 : Matrix C C ℂ)) := by
  refine ⟨⟨(hα ▸ le :), (hβ ▸ le :), ?_, ?_, ?_⟩, fun ⟨a, c⟩ => ?_⟩ <;> simp only [Lay.prod, hγ, Nat.add_zero]
  exacts [h.keeps.mono (le_of_add_le_left le), h.last, h.forward, by
    have := h.keeps.run_onto (s := 0) (k := γ.g) (makeRoom_injective e γ.w) (h.act a) ((γ.beyond e).seat (tapes [x]) c)
    simp only [Lay.seat_left hα.le le_rfl (.inl hα) (.inl hγ), Lay.seat_left hβ.le le_rfl (.inl hβ) (.inl hγ),
      h.keeps.map_onto (f := makeRoom e γ.w) fun _ h => ite_eq_left h] at this
    simpa [Fintype.sum_prod_type, one_apply, Lay.prod, hγ] using this]

/-- A further register lies to the left, and below on the trash. -/
theorem second (h : LImpl l x e S α β U) (hγ : γ.w = o) :
    LImpl (l.map (.lift 0 o)) x (o + e) S (γ.prod α) (γ.prod β) ((1 : Matrix C C ℂ) ⊗ₖ U) := by
  subst hγ
  refine ⟨h.box.onto 0 γ.g (fun _ => (Nat.add_lt_add_left · _)) (Nat.add_le_add_left h.src _)
    (Nat.add_le_add_left h.tgt _), fun ⟨c, a⟩ => ?_⟩
  have := h.keeps.run_onto (s := 0) (k := γ.g) (add_right_injective γ.w) (h.act a) (γ.seat (tapes [x]) c)
  simp only [Lay.seat_right] at this
  exact this.trans (by simp [Fintype.sum_prod_type, one_apply])

end LImpl

end QL
