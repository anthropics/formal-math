/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.Quantum.Uniform.Runs
public import QL.Quantum.Stream.Rules.Op
import QL.Quantum.Stages.Rules.Family
import QL.Comb.Fun

/-! # Lists of steps: composition, inverse, the cells visited -/

public section

namespace QL

open Crypto Matrix QL.BinaryTree

namespace Ins

variable {i : Ins} {l l' : List Ins} {x : ℕ} {S S' : ℕ∞}

@[simp] theorem last_nil : last [] x = x := rfl
@[simp] theorem last_cons : last (i :: l) x = last l (i.next x) := rfl
@[simp] theorem last_append : last (l ++ l') x = last l' (last l x) := List.foldl_append

theorem adj_cons : adj (i :: l) = adj l ++ [i.inv] := by simp [adj]
@[simp] theorem next_gates (C : Circ Wire) : (gates C).next x = x := rfl
@[simp] theorem next_swap (z t) : (swap z t).next x = x := rfl

theorem trace_append : trace (l ++ l') x = trace l x ++ trace l' (last l x) := by
  induction l generalizing x <;> simp [trace, *]

/-! ## How far the head on the trash goes back -/

section
variable {s lo top lo' top' : ℕ}

private theorem floor_of_ne (hi : i ≠ observe) : i.floor lo x = lo := by cases i <;> first | rfl | exact (hi rfl).elim

private theorem floor_mono (h : lo' ≤ lo) (low : lo ≤ x) : i.floor lo' x ≤ i.floor lo x ∧ lo ≤ i.floor lo x := by
  cases i <;> simp only [floor] <;> omega

theorem Above.now (h : Above s l x lo top) : lo ≤ x ∧ top ≤ x + s := by cases l; exacts [h, h.1]

theorem Above.mono (h : Above s l x lo top) (low : lo' ≤ lo) (high : top' ≤ max top (lo + s)) :
    Above s l x lo' top' := by
  have := h.now
  induction l generalizing x lo top lo' top' with
  | nil => exact ⟨by omega, by omega⟩
  | cons i l ih =>
    have := floor_mono (i := i) low this.1
    exact ⟨by omega, ih h.2 this.1 (by omega) h.2.now⟩

private theorem Above.append (h : Above s l x lo top) (h' : Above s l' (last l x) (last l x) (last l x)) :
    Above s (l ++ l') x lo top := by
  induction l generalizing x lo top with
  | nil => exact h'.mono h.1 (le_max_of_le_right h.2)
  | cons i l ih => exact ⟨h.1, ih h.2 h'⟩

/-- The places of the head on the way. -/
theorem Above.le_last (h : Above s l x lo top) {u} (early : u <+: l) :
    lo ≤ last u x ∧ max top (last u x) ≤ (last l x) + s := by
  induction l generalizing x lo top u with
  | nil =>
    obtain rfl := List.prefix_nil.1 early
    exact ⟨h.1, max_le h.2 (Nat.le_add_right ..)⟩
  | cons i l ih =>
    obtain rfl | ⟨u, rfl, rest⟩ := List.prefix_cons_iff.1 early
    · exact ⟨h.1.1, le_of_max_le_left (ih h.2 List.nil_prefix).2⟩
    · exact (ih h.2 rest).imp (floor_mono le_rfl h.1.1).2.trans (max_le_max_right _ (le_max_left ..)).trans

/-- If nothing is measured, these bounds on all prefixes give `Above`. -/
private theorem Above.of_le_last (plain : observe ∉ l)
    (h : ∀ u v, u ++ v <+: l → lo ≤ last u x ∧ max top (last u x) ≤ last (u ++ v) x + s) :
    Above s l x lo top := by
  have now : lo ≤ x ∧ top ≤ x + s := (h [] [] List.nil_prefix).imp_right le_of_max_le_left
  induction l generalizing x top with
  | nil => exact now
  | cons i l ih =>
    have later u v (early : u ++ v <+: l) : lo ≤ last u (i.next x) ∧
        max (max top x) (last u (i.next x)) ≤ last (u ++ v) (i.next x) + s :=
      have whole := List.cons_prefix_cons.2 ⟨rfl, early⟩
      (h (i :: u) v whole).imp_right fun back => max_le (h [] (i :: (u ++ v)) whole).2 (le_of_max_le_right back)
    exact ⟨now, floor_of_ne (List.ne_of_not_mem_cons plain).symm ▸ ih (List.not_mem_of_not_mem_cons plain) later
      ((later [] [] List.nil_prefix).imp_right le_of_max_le_left)⟩

end

theorem observe_not_mem_adj : observe ∉ adj l := fun h => by
  obtain ⟨i, -, e⟩ := List.mem_map.1 h
  cases i <;> cases e

theorem forward_top : Forward ⊤ l x := fun _ h => (ENat.natCast_ne_top _ (top_unique h)).elim

theorem Forward.mono (hl : Forward S l x) (h : S ≤ S') : Forward S' l x := fun s hs => hl s (h.trans hs)

theorem Forward.append (hl : Forward S l x) (hl' : Forward S l' (last l x)) : Forward S (l ++ l') x :=
  fun s hs => (hl s hs).append (hl' s hs)

theorem Forward.cons (hi : i ≠ move false) (hl : Forward S l (i.next x)) : Forward S (i :: l) x := fun s hs => by
  have up : i.floor x x ≤ i.next x ∧ x ≤ i.next x := by
    rcases i with _ | _ | ⟨_ | _⟩ | _ <;> simp [next, floor] at *
  exact ⟨⟨le_rfl, Nat.le_add_right ..⟩, (hl s hs).mono up.1 (by omega)⟩

/-- No step moves the head on the trash back. -/
theorem Forward.of_forall (hl : ∀ i ∈ l, i ≠ move false) : Forward S l x := by
  induction l generalizing x with
  | nil => exact fun _ _ => ⟨le_rfl, Nat.le_add_right ..⟩
  | cons i l ih => exact .cons (hl i (by simp)) (ih fun j hj => hl j (by simp [hj]))

theorem le_last_add : x ≤ (last l x) + l.length := by
  induction l generalizing x with
  | nil => simp
  | cons i l ih =>
    have := @ih (i.next x)
    have : x ≤ i.next x + 1 := by rcases i with _ | _ | ⟨_ | _⟩ | _ <;> simp [next] <;> omega
    simp only [last_cons, List.length_cons]; omega

/-- A short list whose head on the trash stays above its start. -/
theorem Forward.of_le_last (above : ∀ u, u <+: l → x ≤ last u x) (hS : (l.length : ℕ∞) ≤ S)
    (plain : observe ∉ l) : Forward S l x := fun s hs => .of_le_last plain fun u v early => by
  have := le_last_add (l := v) (x := last u x)
  have := above u ((List.prefix_append u v).trans early)
  have := early.length_le
  have : l.length ≤ s := Nat.cast_le.1 (hS.trans hs)
  simp only [last_append, List.length_append] at *
  omega

theorem last_map {f : Ins → Ins} (same : ∀ i, (f i).next = i.next) : last (l.map f) x = last l x := by
  simp [last, List.foldl_map, same]

/-- Other steps with the same moves and no further measurement. -/
theorem Forward.map (hl : Forward S l x) {f : Ins → Ins} (same : ∀ i, (f i).next = i.next)
    (plain : ∀ i, f i = observe → i = observe) : Forward S (l.map f) x := fun s hs => by
  suffices ∀ {lo top}, Above s l x lo top → Above s (l.map f) x lo top from this (hl s hs)
  clear hl
  induction l generalizing x with
  | nil => exact id
  | cons i l ih =>
    refine fun h => ⟨h.1, same i ▸ (ih h.2).mono ?_ (le_max_left ..)⟩
    by_cases seen : f i = observe
    · rw [seen, plain i seen]
    · exact (floor_of_ne seen).trans_le (floor_mono le_rfl h.1.1).2

theorem next_mute (i : Ins) : i.mute.next = i.next := by rcases i with _ | _ | ⟨_ | _⟩ | _ <;> rfl

theorem observe_not_mem_mute : observe ∉ l.map mute := adj_adj ▸ observe_not_mem_adj

theorem observe_mem_onto {s f} : observe ∈ l.map (onto s f) ↔ observe ∈ l :=
  List.mem_map.trans ⟨fun ⟨i, hi, e⟩ => by cases i <;> cases e; exact hi, fun h => ⟨_, h, rfl⟩⟩

/-! ## Moves of the head; lists side by side -/

/-- `k` moves of the head. -/
@[expose] def moves (k : ℕ) (fwd : Bool) : List Ins := .replicate k (move fwd)

@[simp] theorem last_moves (k fwd g) : last (moves k fwd) g = bif fwd then g + k else g - k := by
  induction k generalizing g <;> cases fwd <;> simp_all [moves, List.replicate_succ, next] <;> omega

/-- The lists one after the other, each `o` cells further to the right. -/
@[expose] def stagger (o : ℕ) : List (List Ins) → List Ins
  | [] => []
  | l :: L => l ++ (stagger o L).map (lift 0 o)

@[simp] theorem onto_gates (f C) : (gates C).onto 0 f = gates C := onto_zero nofun

theorem stagger_ofFn {n : ℕ} (o : ℕ) (l : Fin n → List Ins) :
    stagger o (.ofFn l) = (List.ofFn fun k => (l k).map (lift 0 (k * o))).flatten := by
  induction n with
  | zero => rfl
  | succ n ih => simp [stagger, ih, List.map_flatten, List.map_ofFn, Function.comp_def, lift_lift, Nat.succ_mul,
      add_comm]

@[simp] theorem stagger_zero (L : List (List Ins)) : stagger 0 L = L.flatten := by induction L <;> simp_all [stagger]

@[simp] theorem observe_mem_stagger {o L} : observe ∈ stagger o L ↔ ∃ l ∈ L, observe ∈ l := by
  induction L <;> simp_all [stagger, -List.mem_map, observe_mem_onto]

theorem stagger_concat (o : ℕ) (L : List (List Ins)) (l) :
    stagger o (L ++ [l]) = stagger o L ++ l.map (lift 0 (L.length * o)) := by
  induction L <;> simp_all [stagger, Function.comp_def, lift_lift, Nat.succ_mul, add_comm]

theorem stagger_append (o : ℕ) (L L' : List (List Ins)) :
    stagger o (L ++ L') = stagger o L ++ (stagger o L').map (lift 0 (L.length * o)) := by
  induction L <;> simp_all [stagger, Function.comp_def, lift_lift, Nat.succ_mul, add_comm]

end Ins

/-- The term `s`, and then the terms of a list. -/
@[expose] def Tm.seqs (s : Tm) (l : List Tm) : Tm := l.foldl .seq s

theorem Poly.tm_seqs {Γ : Ctx} {s : Γ.ι → Tm} {l : Γ.ι → List Tm} (hs : Poly Γ s) (hl : Poly Γ l) :
    Poly Γ fun i => (s i).seqs (l i) :=
  foldl_inv (fun i u x => QL.leafCount x ≤ QL.leafCount (s i) + 5 * QL.leafCount u) hl hs (by simp)
    (fun i u y v x _ hx => by
      have := leafCount_append u [y]
      have := (QL.enc y).size_pos
      have : QL.leafCount (x.seq y) = 4 + (QL.leafCount x + QL.leafCount y) := rfl
      simp [QL.leafCount] at *; omega)
    (.of_le (hs.leafCount.add ((PBd.const 5).mul hl.leafCount)) fun i x ⟨u, ⟨v, hu⟩, hx⟩ => by
      have := leafCount_append u v
      have := (QL.enc v).size_pos
      rw [← hu]; unfold QL.leafCount at *; omega)
    (tm_seq var.fst var.snd)

theorem _root_.QL.Amp.ket_injective {ι : Type} : Function.Injective (Amp.ket (Λ := ι)) := fun u v e => by
  classical simpa [Amp.ket, Pi.single_apply] using congrFun e u

/-! ## The local tapes -/

section
variable {A : Type} {α : Lay A} {y : Site → Bool}

/-- The basis state `y` with the local tapes holding `T`. -/
@[expose] def setLoc (T : ℕ → BinaryTree) (y : Site → Bool) : Site → Bool
  | ((.loc, t), i) => lay T ⟨t, i⟩
  | s => y s

theorem setLoc_eq_extend (T : ℕ → BinaryTree) : setLoc T y = Function.extend Wire.loc (lay T) y := by
  funext ⟨⟨z, c⟩, i⟩
  cases z
  · exact (Wire.loc_injective.extend_apply (lay T) y ⟨c, i⟩).symm
  all_goals exact (Function.extend_apply' _ _ _ (by simp [Wire.loc])).symm

@[simp] theorem setLoc_seat (T T' : ℕ → BinaryTree) (a) : setLoc T (α.seat T' a) = α.seat T a := by
  funext ⟨⟨z, k⟩, i⟩; cases z <;> rfl

theorem Lay.code_nil : Lay.code nil = fun _ => false := funext getD_prefixCode_nil

end

/-! ## What the steps do -/

variable [Extra]

namespace Ins

variable {i : Ins} {l l' : List Ins} {x e e' : ℕ} {S : ℕ∞}

@[simp] theorem run_nil (ψ : Amp Site) : run [] x ψ = ψ := rfl
@[simp] theorem run_append (ψ : Amp Site) : run (l ++ l') x ψ = run l' (last l x) (run l x ψ) := by
  rw [run, trace_append, Acts.run_append]
@[simp] theorem run_gates (C : Circ Wire) (ψ : Amp Site) :
    run (gates C :: l) x ψ = run l x ((C.on Wire.loc).act ψ) := rfl
@[simp] theorem run_move (f) (ψ : Amp Site) : run (move f :: l) x ψ = run l ((move f).next x) ψ := rfl

/-- The exchange of two cells on a basis state. -/
theorem _root_.QL.Op.act_swap_ket {defers watch} (c c' : Cell) (y : Site → Bool) :
    (Op.ops defers watch).act (.swap c c') (Amp.ket y) = Amp.ket (y ∘ Prod.map (Equiv.swap c c') id) := by
  classical
  funext u
  have inv (u : Site → Bool) : (u ∘ Prod.map (Equiv.swap c c') id) ∘ Prod.map (Equiv.swap c c') id = u :=
    funext fun s => by simp [Prod.map]
  simp only [Op.ops, LinearMap.funLeft_apply, Amp.ket, Pi.single_apply]
  exact if_congr ⟨fun e => by rw [← e, inv], fun e => by rw [e, inv]⟩ rfl rfl

theorem run_swap_ket (z t) (y : Site → Bool) : run (swap z t :: l) x (.ket y) =
    run l x (.ket (y ∘ Prod.map (Equiv.swap (.loc, t) (cell x z)) id)) := congrArg (run l x) (Op.act_swap_ket ..)

theorem plain_trace {defers watch} : (∀ o ∈ trace l x, (Op.ops defers watch).plain o) ↔ observe ∉ l := by
  induction l generalizing x with
  | nil => simp [trace]
  | cons i l ih => rw [trace, List.forall_mem_cons, ih]; cases i <;> simp [op, Op.ops]

section
variable [Sockets]

@[simp] theorem keeps_nil : Keeps e [] x := trivial
@[simp] theorem keeps_cons : Keeps e (i :: l) x ↔ i.Inside e x ∧ Keeps e l (i.next x) := .rfl
@[simp] theorem keeps_append : Keeps e (l ++ l') x ↔ Keeps e l x ∧ Keeps e l' (last l x) := by
  induction l generalizing x <;> simp [*, and_assoc]

theorem Keeps.mono (hl : Keeps e l x) (he : e ≤ e') : Keeps e' l x := by
  induction l generalizing x with
  | nil => trivial
  | cons i l ih =>
    refine ⟨?_, ih hl.2⟩
    cases i
    exacts [hl.1, fun c hc => (hl.1 c hc).trans_le he, hl.1, hl.1]

/-- Sockets need not be used. -/
theorem Keeps.opened (hl : Keeps (so := .none) e l x) : Keeps e l x := by
  induction l generalizing x with
  | nil => trivial
  | cons i l ih =>
    refine ⟨?_, ih hl.2⟩
    cases i
    exacts [Circ.WF.ok hl.1, hl.1, hl.1, hl.1]

theorem Inside.next_inv (hi : i.Inside e x) : i.inv.next (i.next x) = x := by
  rcases i with _ | _ | ⟨_ | _⟩ | _ <;> simp [Inside, next, inv] at *
  omega

theorem Keeps.last_adj (hl : Keeps e l x) : last (adj l) (last l x) = x := by
  induction l generalizing x with
  | nil => rfl
  | cons i l ih => simp [adj_cons, ih hl.2, hl.1.next_inv]

theorem Keeps.adj_trace {defers watch} (hl : Keeps e l x) :
    (Op.ops defers watch).adj (trace l x) = trace (Ins.adj l) (last l x) := by
  induction l generalizing x with
  | nil => rfl
  | cons i l ih =>
    rw [adj_cons, trace_append, last_cons, hl.2.last_adj, ← ih hl.2, trace, ← List.singleton_append, Acts.adj_append]
    cases i <;> simp [op, inv, trace, Acts.adj, Op.ops, Circ.adj_on]

theorem Keeps.run_adj_run (hl : Keeps e l x) (ψ : Amp Site) : run (Ins.adj l) (last l x) (run l x ψ) = ψ := by
  induction l generalizing x ψ with
  | nil => rfl
  | cons i l ih =>
    rw [adj_cons, run_append, last_cons, hl.2.last_adj, show i :: l = [i] ++ l from rfl, run_append, last_cons,
      last_nil, ih hl.2]
    obtain C | _ | _ | _ := i
    · exact (congrArg (Circ.act · _) (Circ.adj_on ..).symm).trans ((Circ.WF.on hl.1 Wire.loc_injective).act_adj_act ψ)
    · exact funext fun y => congrArg ψ (funext fun s => by simp [Prod.map])
    all_goals rfl

end

theorem Keeps.adj (hl : Keeps e l x) : Keeps e (adj l) (last l x) := by
  induction l generalizing x with
  | nil => trivial
  | cons i l ih =>
    simp only [adj_cons, keeps_append, last_cons, ih hl.2, hl.2.last_adj, keeps_cons, keeps_nil, true_and, and_true]
    rcases i with _ | _ | ⟨_ | _⟩ | _
    exacts [Circ.WF.adj hl.1, hl.1, nofun, fun _ => x.succ_pos, fun _ => x.succ_pos]

/-- A part of the way back leads to where the head stood before as many last steps. -/
theorem Keeps.last_prefix_adj [Sockets] {w} (hk : Keeps e l x) (early : w <+: Ins.adj l) :
    last w (last l x) = last (l.take (l.length - w.length)) x := by
  have start := List.prefix_iff_eq_take.1 early
  rw [Ins.adj, ← List.map_take, List.take_reverse] at start
  have parts := List.take_append_drop (l.length - w.length) l
  have back := (keeps_append.1 (parts ▸ hk)).2.last_adj
  rwa [← last_append (l := l.take _), parts, Ins.adj, ← start] at back

/-- The inverse of a list that ends at the height at which it starts. -/
theorem Forward.adj [Sockets] (hl : Forward S l x) (hk : Keeps e l x) (eq : (last l x) = x) :
    Forward S (Ins.adj l) (last l x) := fun s hs => .of_le_last observe_not_mem_adj fun u v early => by
  rw [hk.last_prefix_adj early, hk.last_prefix_adj ((List.prefix_append u v).trans early)]
  have first := (hl s hs).le_last (List.take_prefix (l.length - u.length) l)
  have second := (hl s hs).le_last (List.take_prefix (l.length - (u ++ v).length) l)
  omega

/-! ## The measurements are omitted -/

theorem trace_mute {defers watch} :
    trace (l.map mute) x = (Op.ops defers watch).adj ((Op.ops defers watch).adj (trace l x)) := by
  induction l generalizing x with
  | nil => rfl
  | cons i l ih =>
    rw [List.map_cons, trace, trace, next_mute, ih, ← List.singleton_append (l := trace l _), Acts.adj_append,
      Acts.adj_append]
    cases i <;> simp [op, mute, inv, Acts.adj, Op.ops, Circ.adj_on]

theorem _root_.QL.Op.run_adj_adj {defers watch} (l : List Op) :
    (Op.ops defers watch).run ((Op.ops defers watch).adj ((Op.ops defers watch).adj l)) =
        (Op.ops defers watch).run l := by
  refine Acts.run_adj_adj ?_ l
  rintro (C | _ | _) ψ
  · exact congrArg (· ψ) C.act_adj_adj
  all_goals rfl

theorem _root_.QL.Op.plain_adj {defers watch} (q : List Op) :
    ∀ o ∈ (Op.ops defers watch).adj q, (Op.ops defers watch).plain o := fun _ ho => by
  obtain ⟨_ | _ | _, -, mem⟩ := List.mem_flatMap.1 ho <;> simp_all [Op.ops]

theorem run_mute : run (l.map mute) x = run l x := by rw [run, trace_mute, Op.run_adj_adj]

theorem Keeps.mute [Sockets] (hl : Keeps e l x) : Keeps e (l.map mute) x := by
  induction l generalizing x with
  | nil => trivial
  | cons i l ih =>
    refine ⟨?_, next_mute i ▸ ih hl.2⟩
    rcases i with _ | _ | ⟨_ | _⟩ | _
    exacts [Circ.WF.adj_adj hl.1, hl.1, hl.1, hl.1, nofun]

/-! ## Other tapes and cells, and `k` cells below on the trash -/

section
variable [Sockets] {s k : ℕ} {f : ℕ → ℕ}

theorem Inside.next_onto (hi : i.Inside e x) : (i.onto s f).next (k + x) = k + i.next x := by
  rcases i with _ | _ | ⟨_ | _⟩ | _ <;> simp [Inside, next, onto] at * <;> omega

theorem Keeps.last_onto (hl : Keeps e l x) : last (l.map (onto s f)) (k + x) = k + last l x := by
  induction l generalizing x with
  | nil => rfl
  | cons i l ih => rw [List.map_cons, last_cons, hl.1.next_onto, ih hl.2, last_cons]

theorem Keeps.onto (hl : Keeps e l x) (hf : ∀ c < e, f c < e') : Keeps e' (l.map (onto s f)) (k + x) := by
  induction l generalizing x with
  | nil => trivial
  | cons i l ih =>
    refine ⟨?_, hl.1.next_onto ▸ ih hl.2⟩
    cases i
    exacts [Circ.WF.on hl.1 (Wire.tapes_injective (add_left_injective s)),
      Option.forall_mem_map.2 fun c hc => hf c (hl.1 c hc), fun back => (hl.1 back).trans_le (x.le_add_left k), trivial]

theorem Forward.onto (hl : Forward S l x) (hk : Keeps e l x) : Forward S (l.map (onto s f)) (k + x) := fun n hn => by
  suffices ∀ {lo top}, Above n l x lo top → Above n (l.map (Ins.onto s f)) (k + x) (k + lo) (k + top) from
    this (hl n hn)
  clear hl
  induction l generalizing x with
  | nil => exact fun h => h.imp (by omega) (by omega)
  | cons i l ih =>
    refine fun {lo top} h => ⟨h.1.imp (by omega) (by omega), ?_⟩
    rw [hk.1.next_onto, Nat.add_max_add_left, show (i.onto s f).floor (k + lo) (k + x) = k + i.floor lo x by
      cases i <;> rfl]
    exact ih hk.2 h.2

/-- Cells that the steps do not name may be moved. -/
theorem Keeps.map_onto (hl : Keeps e l x) (same : ∀ c < e, f c = c) : l.map (Ins.onto 0 f) = l := by
  induction l generalizing x with
  | nil => rfl
  | cons i l ih => rw [List.map_cons, ih hl.2, onto_zero fun c _ eq => same c ((eq ▸ hl.1) c rfl)]

end

end Ins

/-! ## Lists of steps that apply a matrix -/

variable {A B C : Type} {α : Lay A} {β : Lay B} {γ : Lay C} {x : BinaryTree} {e e' : ℕ} {y : Site → Bool}

/-- A short circuit that changes the contents of the local tapes. -/
theorem Lay.act_seat_sum [Fintype B] {D : Circ Wire} {T : ℕ → BinaryTree} {T' : B → ℕ → BinaryTree} {c : B → ℂ}
    (hD : D.act (.ket (lay T)) = ∑ b, c b • .ket (lay (T' b))) (a) :
    (D.on Wire.loc).act (.ket (α.seat T a)) = ∑ b, c b • .ket (α.seat (T' b) a) := by
  simpa only [← setLoc_eq_extend, setLoc_seat] using Circ.act_on_ket Wire.loc_injective hD (α.seat T a)

theorem Circ.act_setLoc {D : Circ Wire} {T T' : ℕ → BinaryTree} (hD : D.act (.ket (lay T)) = .ket (lay T')) (y) :
    (D.on Wire.loc).act (.ket (setLoc T y)) = .ket (setLoc T' y) := by
  simpa [setLoc_eq_extend] using
    Circ.act_on_ket (B := Unit) (c := fun _ => 1) (v := fun _ => lay T') Wire.loc_injective (by simpa using hD) y

/-- A short circuit changes the local tapes only. -/
theorem Circ.act_loc_ket {C : Circ Wire} {y y' : Site → Bool} (h : C.act (.ket (y ∘ Wire.loc)) = .ket (y' ∘ Wire.loc))
    (off : ∀ z c i, z ≠ .loc → y' ((z, c), i) = y ((z, c), i)) : (C.on Wire.loc).act (.ket y) = .ket y' := by
  have := act_on_ket (B := Unit) (c := fun _ => 1) (v := fun _ => y' ∘ Wire.loc) Wire.loc_injective (by simpa using h) y
  rw [Wire.loc_injective.extend_eq (u := y ∘ Wire.loc) (z := y) (fun _ => rfl) fun _ _ => rfl,
    Wire.loc_injective.extend_eq (u := y' ∘ Wire.loc) (z := y') (fun _ => rfl) fun ⟨⟨z, c⟩, i⟩ out =>
    off z c i (by rintro rfl; exact out ⟨c, i⟩ rfl)] at this
  simpa using this

theorem Lay.act_seat {D : Circ Wire} {T T' : ℕ → BinaryTree} (hD : D.act (.ket (lay T)) = .ket (lay T')) (a) :
    (D.on Wire.loc).act (.ket (α.seat T a)) = .ket (α.seat T' a) := by
  simpa using Circ.act_setLoc hD (α.seat T a)

/-- The content of the only cell is exchanged with that of the tape after the input. -/
theorem Ins.run_swap_one [Enc C] {l g} (c : C) :
    run (swap (some 0) 1 :: l) g (.ket (Lay.cell.seat (tapes [x]) c)) =
      run l g (.ket (Lay.unit.seat (tapes [x, enc c]) ())) ∧
    run (swap (some 0) 1 :: l) g (.ket (Lay.unit.seat (tapes [x, enc c]) ())) =
      run l g (.ket (Lay.cell.seat (tapes [x]) c)) := by
  have blank := getD_prefixCode_nil
  simp only [run_swap_ket]
  constructor <;> refine congrArg (run l g <| .ket ·) (funext fun ⟨⟨z, k⟩, i⟩ => ?_) <;> cases z <;>
    simp only [Function.comp_apply, Prod.map_apply, cell, Equiv.swap_apply_def, id_eq] <;>
    split_ifs <;> simp_all [Lay.seat, Lay.unit, Lay.cell, Lay.code, lay, tapes] <;>
    rcases k with _ | _ | _ | k <;> simp_all

namespace Ins

/-- Two work cells are exchanged by way of two blank local tapes. -/
@[expose] def exchange (a b : ℕ) : List Ins := [swap (some a) 1, swap (some b) 2, swap (some a) 2, swap (some b) 1]

theorem run_exchange (a b g : ℕ) {u : Site → Bool} (blank : ∀ i, u ((.loc, 1), i) = u ((.loc, 2), i)) :
    run (exchange a b) g (.ket u) = .ket (u ∘ Prod.map (Equiv.swap (.work, a) (.work, b)) id) := by
  simp only [exchange, run_swap_ket, run_nil]
  refine congrArg _ (funext fun ⟨c, i⟩ => ?_)
  simp only [Function.comp, Prod.map, Equiv.swap_apply_def, cell, id_eq]
  grind

@[simp] theorem run_moves (k fwd g ψ) : run (moves k fwd) g ψ = ψ := by
  induction k generalizing g <;> simp_all [moves, List.replicate_succ]

theorem keeps_moves_fwd [Sockets] {k g} : Keeps e (moves k true) g := by
  induction k generalizing g <;> simp_all [moves, List.replicate_succ, Inside]

theorem keeps_moves_back [Sockets] {k g} (le : k ≤ g) : Keeps e (moves k false) g := by
  induction k generalizing g with
  | zero => trivial
  | succ k ih => exact ⟨fun _ => by omega, ih (by simp [next]; omega)⟩

end Ins

namespace LBox

open Ins

variable {l l' : List Ins} {e e' w g w' g' w'' g'' : ℕ} {S S' : ℕ∞}

theorem adj (H : LBox l e S w g w' g') (hS : S' = ⊤ ∨ S' = S ∧ g = g') : LBox (Ins.adj l) e S' w' g' w g where
  src := H.tgt
  tgt := H.src
  keeps := H.last ▸ H.keeps.adj
  last := H.last ▸ H.keeps.last_adj
  forward := by
    obtain rfl | ⟨rfl, eq⟩ := hS
    exacts [forward_top, H.last ▸ H.forward.adj H.keeps (H.last.trans eq.symm)]

variable [Sockets] (H : LBox l e S w g w' g')
include H

omit H in
theorem opened (H : LBox (so := .none) l e S w g w' g') : LBox l e S w g w' g' := by
  obtain ⟨src, tgt, keeps, last, forward⟩ := H
  exact ⟨src, tgt, keeps.opened, last, forward⟩

theorem mono (le : S ≤ S') : LBox l e S' w g w' g' := { H with forward := H.forward.mono le }

theorem widen (le : e ≤ e') : LBox l e' S w g w' g' :=
  ⟨H.src.trans le, H.tgt.trans le, H.keeps.mono le, H.last, H.forward⟩

theorem append (H' : LBox l' e S w' g' w'' g'') : LBox (l ++ l') e S w g w'' g'' :=
  ⟨H.src, H'.tgt, keeps_append.2 ⟨H.keeps, H.last ▸ H'.keeps⟩, by rw [last_append, H.last, H'.last],
    H.forward.append (H.last ▸ H'.forward)⟩

/-- On other tapes and cells, with `k` cells below on the trash. -/
theorem onto {f v v'} (s k : ℕ) (hf : ∀ c < e, f c < e') (src : v ≤ e') (tgt : v' ≤ e') :
    LBox (l.map (onto s f)) e' S v (k + g) v' (k + g') :=
  ⟨src, tgt, H.keeps.onto hf, H.last ▸ H.keeps.last_onto, H.forward.onto H.keeps⟩

/-- The same without measurements. -/
theorem mute : LBox (l.map Ins.mute) e S w g w' g' :=
  ⟨H.src, H.tgt, H.keeps.mute, (last_map next_mute).trans H.last,
    H.forward.map next_mute fun i e => (observe_not_mem_mute (l := [i]) (e ▸ .head _)).elim⟩

/-- Without trash at the start, the head on the trash goes back by at most the number of steps. -/
theorem close (hg : g = 0) (hS : (l.length : ℕ∞) ≤ S') (plain : observe ∉ l) : LBox l e S' w g w' g' :=
  { H with forward := .of_le_last (by simp [hg]) hS plain }

omit H in
/-- Steps that do not move the head. -/
theorem still (ok : ∀ i ∈ l, i.Inside e 0 ∧ i ≠ observe ∧ ∀ f, i ≠ move f) (src : w ≤ e) (tgt : w' ≤ e) :
    LBox l e S w g w' g := by
  refine ⟨src, tgt, ?_, ?_, .of_forall fun i hi => (ok i hi).2.2 _⟩ <;> induction l <;> try trivial
  all_goals
    rename_i i _ ih
    obtain ⟨now, later⟩ := List.forall_mem_cons.1 ok
    cases i <;> simp_all [Inside]

end LBox

namespace LImpl

open Ins

variable [Fintype B] {l l' : List Ins} {S S' : ℕ∞} {U : Matrix B A ℂ}

theorem adj [Fintype A] [DecidableEq B] (H : LImpl l x e S α β U) (hU : U * Uᴴ = 1) (hS : S' = ⊤ ∨ S' = S ∧ α.g = β.g) :
    LImpl (Ins.adj l) x e S' β α Uᴴ where
  box := H.box.adj hS
  act b := by
    rw [← H.last, ← H.keeps.run_adj_run (∑ a, _)]
    congr 1
    simp only [map_sum, map_smul, H.act, Finset.smul_sum, smul_smul, mul_comm (Uᴴ _ _)]
    rw [Finset.sum_comm]
    simp [← Finset.sum_smul, ← mul_apply, hU, one_apply, -conjTranspose_apply]

variable [Sockets]

/-- The cells are moved. -/
theorem moved [DecidableEq B] {β' : Lay B} (box : LBox l e S β.w β.g β'.w β'.g)
    (run : ∀ b, run l β.g (.ket (β.seat (tapes [x]) b)) = .ket (β'.seat (tapes [x]) b)) : LImpl l x e S β β' 1 :=
  ⟨box, fun b => by simp [one_apply, run b]⟩

/-- A short circuit on one cell. -/
theorem small [Enc A] [Enc B] {D : Circ Wire} (wf : D.WF) (hD : Impl D x U) :
    LImpl [.swap (some 0) 1, .gates D, .swap (some 0) 1] x 1 S .cell .cell U :=
  ⟨.still (by simp [Inside, wf.ok]) le_rfl le_rfl, fun a => by
    simp only [run_swap_one, run_gates, Lay.act_seat_sum (hD a), map_sum, map_smul, run_nil]⟩

/-- A pair in one cell is put into two cells. -/
theorem split [Enc B] [Enc C] [Fintype C] [DecidableEq B] [DecidableEq C] {D : Circ Wire} (wf : D.WF)
    (hD : ∀ a : B × C, D.act (.ket (lay (tapes [x, enc a]))) = .ket (lay (tapes [x, nil, enc a.1, enc a.2]))) :
    LImpl [.swap (some 0) 1, .gates D, .swap (some 0) 2, .swap (some 1) 3] x 2 S .cell (.prod .cell .cell)
      (1 : Matrix (B × C) (B × C) ℂ) :=
  moved (.still (by simp [Inside, wf.ok]) one_le_two le_rfl) fun a => by
    rw [(run_swap_one a).1, run_gates, Lay.act_seat (hD a)]
    simp only [run_swap_ket, run_nil]
    refine congrArg _ (funext fun ⟨⟨w, c⟩, i⟩ => ?_)
    have := congrFun Lay.code_nil i
    cases w <;> rcases c with _ | _ | _ | _ | c <;>
      simp_all [Prod.map, Equiv.swap_apply_def, cell, Lay.seat, Lay.prod, Lay.cell, Lay.unit, lay, tapes, Lay.code]

/-- The steps that put the first work cell on the trash. -/
@[expose] def dropOne : List Ins := [.swap (some 0) 1, .swap none 1, .move true]

private theorem drops {k g : ℕ} {u : Site → Bool} (h₁ : ∀ i, u ((.loc, 1), i) = false)
    (h₂ : ∀ c i, g ≤ c → u ((.trash, c), i) = false) :
    last (stagger 1 (.replicate k dropOne)) g = g + k ∧ Keeps k (stagger 1 (.replicate k dropOne)) g ∧
    run (stagger 1 (.replicate k dropOne)) g (.ket u) = .ket fun
      | z@((.loc, _), _) => u z
      | z@((.work, c), _) => if c < k then false else u z
      | z@((.trash, c), i) => if g ≤ c ∧ c < g + k then u ((.work, c - g), i) else u z := by
  induction k with
  | zero => exact ⟨rfl, trivial, congrArg Amp.ket (funext fun ⟨⟨w, c⟩, i⟩ => by cases w <;> grind)⟩
  | succ k ih =>
    obtain ⟨last, keeps, run⟩ := ih
    simp only [List.replicate_succ', stagger_concat, last_append, keeps_append, run_append, last, run]
    simp only [dropOne, List.map, onto, run_swap_ket, run_move, run_nil, List.length_replicate]
    refine ⟨rfl, ⟨keeps.mono k.le_succ, by simp [Inside]⟩, congrArg _ (funext fun ⟨⟨w, c⟩, i⟩ => ?_)⟩
    have := h₂ (g + k) i
    cases w <;> simp only [Function.comp, Prod.map, Equiv.swap_apply_def, cell, Option.map, _root_.id] <;> grind

theorem drop [DecidableEq B] : LImpl (stagger 1 (.replicate β.w dropOne)) x β.w S β β.dropped 1 := by
  have d (u) := drops (k := β.w) (g := β.g) (u := β.seat (tapes [x]) u) (congrFun Lay.code_nil)
    fun c i hc => by simp [Lay.seat, hc.not_gt]
  have none := drops (k := β.w) (g := β.g) (u := fun _ => false) (fun _ => rfl) fun _ _ _ => rfl
  refine moved ⟨le_rfl, Nat.zero_le _, none.2.1, none.1, .of_forall ?_⟩ fun b => (d b).2.2.trans
    (congrArg _ (funext fun ⟨⟨z, c⟩, i⟩ => by cases z <;> simp only [Lay.seat, Lay.dropped] <;> grind))
  rw [← List.ofFn_const, stagger_ofFn]
  simp +contextual [dropOne, onto, or_imp]

omit [Sockets] in
private theorem rotate {k g : ℕ} (u : Site → Bool) :
    run (stagger 1 (.replicate k [.swap (some 0) 1])) g (.ket u) = .ket fun s =>
      if s.1 = (.loc, 1) ∧ 0 < k then u ((.work, k - 1), s.2) else if s.1 = (.work, 0) ∧ 0 < k then u ((.loc, 1), s.2)
      else if s.1.1 = .work ∧ s.1.2 < k then u ((.work, s.1.2 - 1), s.2) else u s := by
  induction k with
  | zero => simp [stagger]
  | succ k ih =>
    simp only [List.replicate_succ', stagger_concat, run_append, ih, List.map, onto, run_swap_ket, run_nil]
    refine congrArg _ (funext fun ⟨⟨w, c⟩, i⟩ => ?_)
    simp only [Function.comp, Prod.map, Equiv.swap_apply_def, cell, Option.map, _root_.id, List.length_replicate]
    grind

/-- The last cell is carried to the front. -/
theorem carry [DecidableEq B] [Enc C] [Fintype C] [DecidableEq C] :
    LImpl (.swap (some β.w) 1 :: .gates [] :: stagger 1 (.replicate (β.w + 1) [.swap (some 0) 1])) x (β.w + 1) S
      ((β.prod .cell).comap Prod.swap) ((Lay.cell (A := C)).prod β) (1 : Matrix (C × B) (C × B) ℂ) := by
  refine moved (Nat.zero_add β.g ▸ .still ?_ le_rfl (add_comm ..).le) fun a => ?_
  · rw [← List.ofFn_const, stagger_ofFn]
    simp [onto, Inside]
  · rw [run_swap_ket, run_gates]
    erw [rotate]
    refine congrArg _ (funext fun ⟨⟨w, c⟩, i⟩ => ?_)
    have := congrFun Lay.code_nil i
    cases w <;> simp only [Function.comp, Prod.map, Equiv.swap_apply_def, cell, _root_.id, Lay.seat, Lay.prod,
      Lay.comap, Lay.cell, Prod.swap] <;> grind [Lay.seat, lay, tapes, Lay.code]

theorem mul [Fintype C] {V : Matrix C B ℂ} (H' : LImpl l' x e S β γ V) (H : LImpl l x e S α β U) :
    LImpl (l ++ l') x e S α γ (V * U) where
  box := H.box.append H'.box
  act a := by
    simp only [run_append, H.last, H.act, map_sum, map_smul, H'.act, mul_apply, Finset.smul_sum, Finset.sum_smul,
      smul_smul, mul_comm (U _ _)]
    exact Finset.sum_comm

theorem src_comp (H : LImpl l x e S α β U) {f : C → A} (hf : γ.Agree α f) (le : γ.w ≤ e) :
    LImpl l x e S γ β (U.submatrix id f) :=
  ⟨{ hf.g ▸ H.box with src := le }, fun c => by rw [hf.g, hf.seat_eq, H.act]; rfl⟩

theorem tgt_comp [Fintype C] (H : LImpl l x e S α β U) {f : C → B} (hf : γ.Agree β f) (le : γ.w ≤ e)
    (inj : f.Injective) (supp : ∀ b a, U b a ≠ 0 → b ∈ Set.range f) : LImpl l x e S α γ (U.submatrix f id) :=
  ⟨⟨H.src, le, H.keeps, hf.g ▸ H.last, H.forward⟩, fun a => (H.act a).trans
    (Fintype.sum_of_injective _ inj _ _ (fun b hb => by rw [not_not.1 (mt (supp _ _) hb), zero_smul])
      fun c => by rw [hf.seat_eq]; rfl).symm⟩

theorem tgt_map [Fintype C] [DecidableEq C] (H : LImpl l x e S α β U) {f : B → C} (hf : β.Agree γ f) (le : γ.w ≤ e) :
    LImpl l x e S α γ (funMatrix f * U) :=
  ⟨⟨H.src, le, H.keeps, hf.g ▸ H.last, H.forward⟩, fun a => by
    simp only [H.act, hf.seat_eq, mul_apply, Finset.sum_smul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ => by simp [funMatrix_apply]⟩

/-- An empty step is put in front. -/
theorem skipping (H : LImpl l x e S α β U) : LImpl (.gates [] :: l) x e S α β U :=
  ⟨(LBox.still (l := [.gates []]) (by simp [Inside]) H.src H.src).append H.box, H.act⟩

/-- The same without measurements. -/
theorem mute (H : LImpl l x e S α β U) : LImpl (l.map Ins.mute) x e S α β U := ⟨H.box.mute, run_mute.symm ▸ H.act⟩

end LImpl

end QL
