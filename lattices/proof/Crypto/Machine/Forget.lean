/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Crypto.Machine.Cut
public import Crypto.Machine.Gauge
import Crypto.Machine.Moves
import Crypto.Machine.Runs
import Crypto.Words.WriteAt
import Mathlib.Data.List.GetD
import Crypto.Util.Finsum

/-! # The record of the input

`Store.input` enters the footprint only: forgetting it changes neither effects nor steps, and the space by at most the
cells of the input. A guest has no such record, so it pays for its input. -/

namespace Crypto.Prog

open ITree Crypto.Comp

variable {Ω Ξ : Type}

/-- The store without the record of its input. -/
public abbrev Store.forget (C : Store) : Store := { C with input := fun _ => 0 }

/-- The state without the records of the inputs. -/
@[expose] public def Control.forget (c : Control Ω Ξ Unit) : Control Ω Ξ Unit :=
  { c with stores := c.stores.map Store.forget }

namespace Control

variable (c : Control Ω Ξ Unit) {Θ : QSig Ω Ξ} (base : ℕ)

public theorem final_forget : c.forget.Final ↔ c.Final := .rfl

public theorem forget_C : c.forget.C = c.C.forget := List.getD_map c.stores {} Store.forget

theorem forget_advance (C : Store) (t : ℕ) : (c.advance C t).forget = c.forget.advance C.forget t :=
  congrArg (mk _ _ · _) List.map_set

theorem forget_push (h : Act Ω Ξ) (dst bits : ℕ) (new : List Store) (k m : ℕ) :
    (c.push h dst bits new k m).forget = c.forget.push h dst bits (new.map Store.forget) k m := by
  simp [forget, push]

theorem forget_write (i buf : ℕ) (ws : List Word) : (c.write i buf ws).forget = c.forget.write i buf ws :=
  Control.ext rfl rfl (List.ext_getElem? fun j => by simp [forget, List.getElem?_modify]; split <;> rfl) rfl

theorem forget_pop (f : StackFrame Ω Ξ) : (c.pop f).forget = c.forget.pop f := by
  refine Control.ext rfl rfl ?_ rfl
  rw [pop_stores, forget_C]
  simp only [forget, pop_stores, List.map_set, List.length_map, ← List.map_take]
  exact congrArg (fun C : Store => List.set _ _ (C.write _ _)) (List.getD_map _ {} Store.forget).symm

public theorem next_forget : c.forget.next Θ base = (c.next Θ base).map fun r => (r.1.forget, r.2) := by
  have a : c.forget.a = c.a := rfl
  cases hi : c.a.prog.at? c.a.pc with
  | none =>
    rw [next_of_none hi, next_of_none (c := c.forget) hi]
    rcases e : c.stack with _ | ⟨f, st⟩ <;> simp only [nextRet, e, show c.forget.stack = _ from e]
    exacts [rfl, by simp only [map_map, forget_pop]]
  | some i =>
  rw [next_of_some hi, next_of_some (c := c.forget) hi]
  rcases i with u | _ | ⟨o | _, r⟩ | _ | _ | ⟨o, r⟩ | _ | _ <;> dsimp only [nextInstr]
  case atom => cases u <;> simp only [map_done, forget_advance, forget_C] <;> rfl
  case name =>
    change nextCall Θ _ _ (c.a.names o) = _
    cases c.a.names o <;>
      simp only [nextCall, map_ask, map_done, forget_advance, forget_write, forget_push, forget_C] <;> rfl
  case text =>
    simp only [map_map, forget_push, forget_C, show c.forget.stores.length = _ from List.length_map _]; rfl
  case qcall =>
    change nextQCall Θ _ _ (c.a.qnames o) = _
    cases c.a.qnames o <;> simp only [nextQCall, forget_C, a] <;> split <;>
      simp only [map_ask, map_done, forget_advance, forget_push, List.map_nil]
  all_goals simp only [forget_C, a, apply_ite (map _), map_ask, map_done, forget_advance]

end Control

/-- The cells of the input other than zero. -/
@[expose] public noncomputable def Store.inputs (C : Store) : ℕ∞ := {a | C.input a ≠ 0}.encard

/-- The same for all stores. -/
public noncomputable abbrev Control.inputs (c : Control Ω Ξ Unit) : ℕ∞ := c.pot Store.inputs 0

/-- Two amounts of space differ by at most `d`. -/
public abbrev DiffLe (d : ℕ∞) (a b : ℕ) : Prop := (a : ℕ∞) ≤ b + d ∧ (b : ℕ∞) ≤ a + d

theorem DiffLe.add {d d' : ℕ∞} {a b a' b' : ℕ} (h : DiffLe d a b) (h' : DiffLe d' a' b') :
    DiffLe (d + d') (a + a') (b + b') := by
  simp only [DiffLe, Nat.cast_add]
  exact ⟨(add_le_add h.1 h'.1).trans_eq (add_add_add_comm ..), (add_le_add h.2 h'.2).trans_eq (add_add_add_comm ..)⟩

theorem DiffLe.max {d d' : ℕ∞} {a b a' b' : ℕ} (h : DiffLe d a b) (h' : DiffLe d' a' b') (le : d' ≤ d) :
    DiffLe d (max a a') (max b b') := by
  simp only [DiffLe, Nat.mono_cast.map_max]
  exact ⟨max_le (h.1.trans (by gcongr; simp)) (h'.1.trans (by gcongr; simp)),
    max_le (h.2.trans (by gcongr; simp)) (h'.2.trans (by gcongr; simp))⟩

theorem Store.fp_forget (C : Store) : DiffLe C.inputs C.forget.fp C.fp := by
  rcases eq_or_ne C.inputs ⊤ with e | e
  · simp [DiffLe, e]
  have fin : {a | C.input a ≠ 0}.Finite := Set.encard_ne_top_iff.1 e
  have beyond (a) (ha : a ∉ fin.toFinset) : C.mem a ≠ 0 ↔ C.mem a ≠ C.input a := by
    rw [show C.input a = 0 by simpa using ha]
  have fewer := ncard_changes_le _ beyond
  have more := ncard_changes_le _ fun a ha => (beyond a ha).symm
  rw [DiffLe, inputs, ← fin.cast_ncard_eq, Set.ncard_eq_toFinset_card _ fin]
  norm_cast
  simp only [fp] at *; omega

theorem gauge_inputs : Gauge Store.inputs 0 where
  atom u _ := by cases u <;> exact le_self_add
  write _ _ _ := le_self_add
  bit _ _ _ := le_self_add
  guest _ _ _ _ := by simp [Store.inputs, Store.guest]

public theorem Store.inputs_start (ps : List ℕ) (l : List Word) : (Store.start ps l).inputs ≤ l.length := by
  refine (Set.encard_le_encard (t := Finset.range l.length) fun a ha => ?_).trans_eq
    ((Set.encard_coe_eq_coe_finsetCard _).trans (by simp))
  by_contra out
  exact ha (writeAt_outside (fun _ => (0 : Word)) 0 l (.inr (by simpa using out)))

namespace Control

variable (c : Control Ω Ξ Unit) {Θ : QSig Ω Ξ} (base : ℕ)

theorem fp_forget : DiffLe c.inputs c.forget.fp c.fp := by
  have stores (l : List Store) :
      DiffLe (l.map Store.inputs).sum ((l.map Store.forget).map Store.fp).sum (l.map Store.fp).sum := by
    induction l with
    | nil => exact ⟨le_rfl, le_rfl⟩
    | cons C _ ih => exact C.fp_forget.add ih
  have all := (stores c.stores).add (d' := 0) (a' := c.held) ⟨le_self_add, le_self_add⟩
  rwa [inputs, pot, Nat.cast_zero, zero_mul]

variable {c} in
/-- Clearing inputs of at most `B` words costs at most `B` words. -/
public theorem fp_forget_le {B : ℕ} (h : c.inputs ≤ B) : c.forget.fp ≤ c.fp + B := by
  exact_mod_cast c.fp_forget.1.trans (add_le_add_right h _)

public theorem inputs_next : (c.next Θ base).All fun _ r => r.1.inputs ≤ c.inputs :=
  (gauge_inputs.next c).mono fun _ _ le => by simpa using le

variable {c} in
/-- Without the records, the run has the same effects, states and steps. -/
public theorem cut_forget (n : ℕ) :
    Rel (fun l l' => l.1 = l'.1.forget ∧ l.2.steps = l'.2.steps ∧ DiffLe c.inputs l.2.space l'.2.space)
      (c.forget.cut Θ base n) (c.cut Θ base n) := by
  have space {d : Control Ω Ξ Unit} (fewer : d.inputs ≤ c.inputs) : DiffLe c.inputs d.forget.fp d.fp :=
    d.fp_forget.imp (·.trans (add_le_add_right fewer _)) (·.trans (add_le_add_right fewer _))
  refine (rel_cut (φ := id) (R := fun d' d => d' = d.forget ∧ d.inputs ≤ c.inputs)
    (S := fun κ κ' => κ.steps = κ'.steps ∧ DiffLe c.inputs κ.space κ'.space) (fun _ => rfl) (fun _ _ => rfl)
    (fun h h' => ⟨congrArg₂ _ h.1 h'.1, h.2.max h'.2 le_rfl⟩) ?_ ?_ ⟨rfl, le_rfl⟩ n).mono fun _ _ h => ⟨h.1.1, h.2⟩ <;>
    rintro _ d ⟨rfl, fewer⟩
  · exact ⟨.rfl, rfl, space fewer⟩
  · exact fun _ => d.next_forget base ▸ rel_map_left.2 ((rel_eq.2 rfl).of_path fun _ _ _ p _ e =>
      e ▸ ⟨⟨rfl, ((d.inputs_next base).path p).trans fewer⟩, rfl, space fewer⟩)

variable {c} in
theorem tree_forget (fuel : ℕ) :
    Rel (fun l l' => l.1 = l'.1.forget ∧ l.2.steps = l'.2.steps ∧ DiffLe c.inputs l.2.space l'.2.space)
      (c.forget.tree Θ base fuel) (c.tree Θ base fuel) :=
  tree_eq_cut (c := c) fuel ▸ rel_tree_of_cut ((cut_forget base fuel).mono fun _ l h => h.1 ▸ ⟨.rfl, l.1.forget_C, h.2⟩)

end Control

variable {α : Type} {P : Prog Ω Ξ} {Θ : QSig Ω Ξ} {w pc : ℕ} {C : Store}

/-- Without the record, the run has the same effects, stores and steps. -/
theorem tree_forget (f : ℕ) :
    Rel (fun r r' => r.1 = r'.1.forget ∧ r.2.steps = r'.2.steps ∧ DiffLe C.inputs r.2.space r'.2.space)
      (P.tree Θ w pc C.forget f) (P.tree Θ w pc C f) := by
  simpa only [Control.pot_root] using! Control.tree_forget (c := .root P pc id w C) w f

/-- A guest takes at most the length of its input more space. -/
public theorem tree_guest (ps : List ℕ) (l : List Word) (f : ℕ) :
    Rel (fun r r' => r.1 = r'.1.forget ∧ r.2.steps = r'.2.steps ∧ r.2.space ≤ r'.2.space + l.length)
      (P.tree Θ w pc (Store.start ps l).forget f) (P.tree Θ w pc (.start ps l) f) :=
  (tree_forget f).mono fun _ _ e =>
    ⟨e.1, e.2.1, by exact_mod_cast e.2.2.1.trans (add_le_add_right (Store.inputs_start ps l) _)⟩

@[inherit_doc tree_forget]
public theorem Runs.forget {t : Comp Θ α} {R : α → Store → Cost → Prop} {tot} (h : P.Runs Θ w pc C t R tot) :
    P.Runs Θ w pc C.forget t (fun a D κ => ∃ D' κ', R a D' κ' ∧ D = D'.forget ∧ κ.steps = κ'.steps ∧
      (κ.space : ℕ∞) ≤ κ'.space + C.inputs) tot :=
  ⟨h.1, fun _ _ p =>
    have ⟨f, l, q, κ, hκ, post⟩ := h.path p
    have ⟨l', q', store, steps, space, _⟩ := (tree_forget f).flip.path q
    ⟨f, l', q', ⟨κ.steps, l'.2.space⟩, ⟨steps.trans_le hκ.1, le_rfl⟩, l.1, κ, post, store, rfl,
      space.trans (add_le_add_left (Nat.cast_le.2 hκ.2) _)⟩⟩

/-- A program that halts on `l` runs as a guest, in the same steps and `l.length` more space. -/
public theorem runs_guest {ps : List ℕ} {l : List Word} {f : ℕ} (h : (P.tree Θ w 0 (.start ps l) f).Total) :
    P.Runs Θ w 0 (Store.start ps l).forget (P.tree Θ w 0 (.start ps l) f) fun r D κ =>
      D = r.1.forget ∧ κ.steps = r.2.steps ∧ κ.space ≤ r.2.space + l.length :=
  (runs_tree h).forget.mono <| by
    rintro _ _ _ ⟨_, _, rfl, store, steps, space⟩
    exact ⟨store, steps, by exact_mod_cast space.trans (add_le_add_right (Store.inputs_start ..) _)⟩

/-- The runs from two stores that differ in the record of the input only. -/
public theorem tree_of_forget_eq {D : Store} (same : D.forget = C.forget) (f : ℕ) :
    Rel (fun d c => d.1.forget = c.1.forget ∧ d.2.steps = c.2.steps ∧
      (d.2.space : ℕ∞) ≤ c.2.space + C.inputs + D.inputs) (P.tree Θ w pc D f) (P.tree Θ w pc C f) := by
  refine ((tree_forget f).flip.trans (same ▸ tree_forget (C := C) f)).mono ?_
  rintro d c ⟨_, ⟨store, steps, -, space⟩, store', steps', space', -⟩
  exact ⟨store.symm.trans store', steps.symm.trans steps', space.trans (add_le_add_left space' _)⟩

/-- The same effects, stores and steps. -/
public theorem Runs.of_forget_eq {t : Comp Θ α} {R : α → Store → Cost → Prop} (h : P.Runs Θ w pc C t R) {D : Store}
    (same : D.forget = C.forget) :
    P.Runs Θ w pc D t fun a E κ => ∃ E' κ', R a E' κ' ∧ E.forget = E'.forget ∧ κ.steps ≤ κ'.steps :=
  (h.along (φ := id) h.total id (tree_of_forget_eq same)).mono fun _ _ _ ⟨l, κ, ⟨store, steps, _⟩, le, result⟩ =>
    ⟨l.1, κ, result, store, steps.trans_le le.1⟩

end Crypto.Prog
