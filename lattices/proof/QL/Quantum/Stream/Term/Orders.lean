/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.Stream.Term.Emit
public import QL.Quantum.Player.Text
public import QL.Quantum.Listing.Reversible.Pieces
import QL.Comb.List.Blocks

/-! # The steps of a term as orders for the player

The local tapes, the ancillas of the classical gates (P01 Fact A.10 (a)) and the work cells stay in place, each on every
third wire; the trash cells lie on the ring. A step of the stream computes one order: the circuit of a classical gate is
never written out. -/

public section

namespace QL

open Crypto QL.BinaryTree

/-- The wire of a site, on cells of `b` qubits. -/
@[expose] def Site.address (b : ℕ) : Site → Spot
  | ((.loc, t), k) => (false, 3 * (t * b + k))
  | ((.work, c), k) => (false, 3 * (c * b + k) + 2)
  | ((.trash, h), k) => (true, h * b + k)

theorem Slot.address_injective {b : ℕ} : (fun s : Slot b => s.site.address b).Injective := by
  have cell {c c'} {k k' : Fin b} (e : c * b + k = c' * b + k') : c = c' ∧ k = k' := by
    have h := congrArg (· % b) e
    simp only [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt k.2, Nat.mod_eq_of_lt k'.2] at h
    exact ⟨Nat.eq_of_mul_eq_mul_right k.pos (by omega), Fin.ext h⟩
  rintro ⟨⟨_ | _ | _, t⟩, k⟩ ⟨⟨_ | _ | _, t'⟩, k'⟩ e <;>
    simp only [Site.address, site, Prod.mk.injEq, true_and, reduceCtorEq, false_and] at e ⊢ <;>
    first | exact cell (by omega) | omega

/-- The first `k` ancillas. -/
@[expose] def Spot.ancillas (k : ℕ) : List Spot := (List.range k).map fun i => (false, 3 * i + 1)

/-- An elementary gate as an order. -/
@[expose] def Order.of : Gate Spot → Order
  | .h w => .gate .h [w]
  | .t w => .gate .t [w]
  | .ccx cs w => .gate (if cs.length = 0 then .x else if cs.length = 1 then .cnot else .ccx) (cs ++ [w])
  | _ => .idle

theorem Order.of_spec {γ : Gate Spot} (wf : γ.WF) (elem : γ.Elem) : (of γ).gates = [γ] ∧ (of γ).wires = γ.wires ∧
    ∃ g, of γ = .gate g γ.wires ∧ γ.wires.length = g.numQubits ∧ γ.wires.Nodup := by
  cases γ
  case ext => cases wf.1
  case xor => cases elem
  case ccx cs _ => rcases cs with _ | ⟨_, _ | ⟨_, _ | _⟩⟩ <;>
    simp_all [of, gates, wires, Gate.wires, Gate.WF, Crypto.Gate.numQubits, eq_comm]
  all_goals simp [of, gates, wires, Gate.wires, Crypto.Gate.numQubits]

/-- The gates, lowered. -/
@[expose] def Circ.lowered (C : Circ Spot) : Circ Spot := C.flatMap (·.lower (Spot.ancillas C.anc))

/-- The orders for the gates of a step: a cell that is visited for the first time is taken into use. -/
abbrev Writing.orders : Writing.Step Order := fun b u => (.idle,
  (if u.2.1 = u.2.2 then (List.range b).map fun i => .fresh (u.2.1 * b + i) else []) ++
    (Circ.lowered (u.1.on (Site.address b))).map .of)

/-- An order that is not idle. -/
private def Order.busy : Order → Bool
  | .idle => false
  | _ => true

/-- The lists differ by idle orders. -/
private abbrev Order.Alike (l l' : List Order) : Prop := l.filter busy = l'.filter busy

private theorem Order.Alike.gates {l l'} (h : Alike l l') : l.flatMap Order.gates = l'.flatMap Order.gates := by
  have kept (l : List Order) : l.flatMap Order.gates = (l.filter busy).flatMap Order.gates := by
    induction l with
    | nil => rfl
    | cons o l ih => cases o <;> exact congrArg (Order.gates _ ++ ·) ih
  rw [kept l, h, ← kept]

private theorem Order.Alike.tidy {l l' L top} (h : Alike l l') : (Tidy L l top ↔ Tidy L l' top) ∧
    l.foldl (fun t o => o.taken t) top = l'.foldl (fun t o => o.taken t) top := by
  have kept (l : List Order) (top) : (Tidy L l top ↔ Tidy L (l.filter busy) top) ∧
      l.foldl (fun t o => o.taken t) top = (l.filter busy).foldl (fun t o => o.taken t) top := by
    induction l generalizing top with
    | nil => exact ⟨.rfl, rfl⟩
    | cons o l ih =>
      cases o
      case idle => exact ⟨⟨fun h => (ih _).1.1 h.2, fun h => ⟨nofun, (ih _).1.2 h⟩⟩, (ih _).2⟩
      all_goals exact ⟨and_congr_right' (ih _).1, (ih _).2⟩
  exact ⟨(kept l top).1.trans (h ▸ (kept l' top).1.symm), (kept l top).2.trans (h ▸ (kept l' top).2.symm)⟩

private theorem Order.Alike.mem {l l' o} (h : Alike l l') (ho : o ∈ l) : o = .idle ∨ o ∈ l' := by
  cases o
  case idle => exact .inl rfl
  all_goals exact .inr (List.mem_of_mem_filter (h ▸ List.mem_filter.2 ⟨ho, rfl⟩))

/-- An order, or a classical gate that is still to be lowered. -/
abbrev Token : Type := Order ⊕ BinaryTree × UnaryNumber × List Spot × List Spot

namespace Token

/-- The token for a gate. -/
@[expose] def of : Gate Spot → Token
  | .xor c fuel ins outs => .inr (c, ⟨fuel⟩, ins, outs)
  | γ => .inl (.of γ)

/-- The number of NAND gates. -/
@[expose] def nands (x : BinaryTree × UnaryNumber × List Spot × List Spot) : ℕ :=
  ((2 * leafCount x.1 + 1 + x.2.2.1.length + x.2.1.n + x.2.2.2.length) * 79) ^ 3 * 3

/-- The number of orders: three for each piece. -/
@[expose] def count (t : Token) : ℕ := t.elim (fun _ => 1) fun x => 3 * (nands x + x.2.2.2.length + nands x)

/-- Order number `k`. -/
@[expose] def order (t : Token) (k : ℕ) : Order := t.elim id fun x =>
  (Toff.piece x.1 x.2.1.n x.2.2.1 x.2.2.2 (fun i => (false, 3 * i + 1)) (nands x) (k / 3))[k % 3]?.elim .idle
    fun g => .of (.ccx g.1 g.2)

/-- All of them. -/
@[expose] def orders (t : Token) : List Order := (List.range t.count).map t.order

private theorem count_pos (t : Token) : 0 < t.count := by
  cases t
  exacts [one_pos, Nat.mul_pos three_pos (Nat.add_pos_right _ (by unfold nands; positivity))]

private theorem count_le (t : Token) : t.count ≤ 2 ^ 27 * leafCount t ^ 3 := by
  obtain o | ⟨c, ⟨fuel⟩, ins, outs⟩ := t
  · exact Nat.mul_pos (Nat.two_pow_pos _) (Nat.pow_pos (enc _).size_pos)
  have parts : leafCount c + (leafCount (UnaryNumber.mk fuel) + (leafCount ins + leafCount outs)) ≤
      leafCount (.inr (c, ⟨fuel⟩, ins, outs) : Token) := Nat.le_add_left ..
  have time : fuel + 1 ≤ leafCount (UnaryNumber.mk fuel) := (size_ofUnary _).ge
  have inputs := length_lt_leafCount ins
  have outputs := length_lt_leafCount outs
  generalize leafCount (Sum.inr _ : Token) = s at *
  have cube : outs.length ≤ s ^ 3 := le_trans (by omega) (Nat.le_self_pow three_ne_zero s)
  have gates : nands (c, ⟨fuel⟩, ins, outs) ≤ (2 * s * 79) ^ 3 * 3 := by
    unfold nands
    gcongr
    dsimp only
    omega
  simp only [count, Sum.elim_inr, mul_pow] at gates ⊢
  omega

private theorem length_orders_le (l : List Token) : (l.flatMap orders).length ≤ 2 ^ 27 * leafCount l ^ 3 := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons t l ih =>
    have cubes : leafCount t ^ 3 + leafCount l ^ 3 ≤ (leafCount t + leafCount l) ^ 3 :=
      pow_add_pow_le (Nat.zero_le _) (Nat.zero_le _) three_ne_zero
    rw [List.flatMap_cons, List.length_append, orders, List.length_map, List.length_range]
    exact (Nat.add_le_add t.count_le ih).trans ((mul_add ..).ge.trans (Nat.mul_le_mul_left _ cubes))

private theorem anc_le (γ : Gate Spot) : γ.anc ≤ (of γ).count := by
  cases γ
  case xor c fuel ins outs =>
    have number : (Gate.xor c fuel ins outs).anc = 2 * nands (c, ⟨fuel⟩, ins, outs) :=
      Toff.room_eq.trans (congrArg (2 * ·) (card_compile ..))
    simp only [number, of, count, Sum.elim_inr]
    omega
  all_goals exact Nat.zero_le _

private theorem alike {γ : Gate Spot} {k} (room : γ.anc ≤ k) :
    Order.Alike (of γ).orders ((γ.lower (Spot.ancillas k)).map .of) := by
  cases γ
  case xor c fuel ins outs =>
    have number : (compile c fuel ins.length outs.length).card = nands (c, ⟨fuel⟩, ins, outs) := card_compile ..
    have found (g : ℕ → Option (RGate Spot)) (l : List ℕ) :
        Order.Alike (l.map fun k => (g k).elim .idle fun g => .of (.ccx g.1 g.2))
          ((l.filterMap g).map fun g => .of (.ccx g.1 g.2)) := by
      induction l with
      | nil => rfl
      | cons k l ih =>
        rw [List.map_cons, List.filterMap_cons]
        cases g k
        exacts [ih, congrArg (_ :: ·) ih]
    rw [Spot.ancillas, Gate.lower, Toff.program_eq,
      Toff.circuit_eq_pieces c fuel number (number ▸ Toff.room_eq.ge.trans room),
      ← filterMap_range_three fun _ => Toff.length_piece_le, Toff.gates, List.map_map]
    exact found ..
  all_goals rfl

end Token

private theorem Poly.order_of {Γ : Ctx} {γ : Γ.ι → Gate Spot} (h : Poly Γ γ) : Poly Γ fun i => Order.of (γ i) := by
  have view (γ : Gate Spot) : γ.view.elim (fun w => .gate .h [w]) (Sum.elim (fun w => .gate .t [w])
      (Sum.elim (fun _ => .idle) (Sum.elim (fun _ => .idle) fun x => .gate
        (if x.1.length = 0 then .x else if x.1.length = 1 then .cnot else .ccx) (x.1 ++ [x.2])))) = Order.of γ := by
    cases γ <;> rfl
  exact Poly.congr (by poly) fun i => view (γ i)

derive_poly Token.nands Token.count

private theorem Poly.token_order {Γ : Ctx} {t : Γ.ι → Token} {k : Γ.ι → ℕ} (ht : Poly Γ t) (hk : Poly Γ k) :
    Poly Γ fun i => (t i).order (k i) := by
  refine ht.sum_elim .var (Poly.option_elim (Poly.list_getElem? ?_ (by poly)) (.const _) (Poly.order_of (by poly)))
  exact Poly.toff_piece Poly.var.fst Poly.var.snd.fst Poly.var.snd.snd.fst Poly.var.snd.snd.snd (by poly) (by poly)
    (by poly)

/-- The tokens for a step. -/
abbrev Writing.tokens : Writing.Step Token := fun b u => (.inl .idle,
  (if u.2.1 = u.2.2 then (List.range b).map fun i => .inl (.fresh (u.2.1 * b + i)) else []) ++
    (u.1.on (Site.address b)).map .of)

private theorem quick_tokens : Writing.tokens.Quick := fun {Γ b u} hb hu => by
  have placed : Poly Γ fun i => (u i).1.on (Site.address (b i)) := hu.fst.circ_on <| by
    have e (b) (s : Site) : s.address b = if s.1.1 = .trash then (true, s.1.2 * b + s.2) else
        (false, 3 * (s.1.2 * b + s.2) + if s.1.1 = .work then 2 else 0) := by rcases s with ⟨⟨_ | _ | _, _⟩, _⟩ <;> rfl
    simp only [e]
    have := hb.toPoly
    poly
  have one {Γ : Ctx} {γ : Γ.ι → Gate Spot} (h : Poly Γ γ) : Poly Γ fun i => Token.of (γ i) := by
    have view (γ : Gate Spot) : ((γ.view.getRight?.bind Sum.getRight?).bind Sum.getLeft?).elim (.inl (.of γ)) .inr =
        Token.of γ := by cases γ <;> rfl
    have := h.order_of
    exact Poly.congr (by poly) fun i => view (γ i)
  have fresh : Poly Γ fun i =>
      (List.range (b i)).map fun k => (.inl (.fresh ((u i).2.1 * b i + k)) : Token) := by
    have := hb.toPoly
    exact Poly.list_map (by poly) (Poly.inl (Poly.order_fresh (by poly)))
  exact (Poly.const _).mk (((hu.snd.fst.eq hu.snd.snd).ite' fresh .nil).list_append (placed.list_map (one .var)))

namespace Ins

/-- The orders for a step. -/
@[expose] def At.orders (b : ℕ) (a : At) : List Order := (a.written Writing.tokens b).flatMap Token.orders

/-- The orders for steps with their places. -/
abbrev orders (b : ℕ) (l : List At) : List Order := l.flatMap (At.orders b)

private theorem At.alike (b : ℕ) (a : At) : Order.Alike (a.orders b) (a.written Writing.orders b) := by
  have gates {C : Circ Spot} {k} (room : ∀ γ ∈ C, γ.anc ≤ k) : Order.Alike (C.flatMap fun γ => (Token.of γ).orders)
      (C.flatMap fun γ => (γ.lower (Spot.ancillas k)).map .of) := by
    simp only [Order.Alike, List.filter_flatMap]
    exact List.flatMap_congr fun γ hγ => Token.alike (room γ hγ)
  have := gates (Circ.anc_le_iff.1 (le_refl ((spelt b a.1 a.2.1).on (Site.address b)).anc))
  simp only [Order.Alike, At.orders, At.written, List.flatMap_cons, List.flatMap_append, List.flatMap_map,
    Circ.lowered, List.map_flatMap, List.filter_append, List.filter_cons, this]
  split <;> simp [Token.orders, Token.count, Token.order, List.flatMap_map, Order.busy,
    ← List.map_eq_flatMap]

variable {b : ℕ} [NeZero b] {a : At}

omit [NeZero b] in
private theorem apart {C : Circ Site} {γ} (h : γ ∈ C.on (Site.address b)) (k) : γ.wires.Disjoint (Spot.ancillas k) := by
  obtain ⟨γ, -, rfl⟩ := List.mem_map.1 h
  refine Gate.disjoint_wires_map fun s mem => ?_
  obtain ⟨i, -, e⟩ := List.mem_map.1 mem
  rcases s with ⟨⟨_ | _ | _, _⟩, _⟩ <;> simp [Site.address] at e <;> omega

omit [NeZero b] in
private theorem nodup_ancillas (k) : (Spot.ancillas k).Nodup :=
  List.nodup_range.map fun _ _ e => by simpa using e

section
variable (wf : (a.circ b).WF) (same : (a.circ b).on Slot.site = .probe [] :: spelt b a.1 a.2.1)
include wf same

private theorem wf_placed : Circ.WF ((spelt b a.1 a.2.1).on (Site.address b)) := by
  have := wf.on Slot.address_injective
  rw [← Circ.on_on _ Slot.site (Site.address b), same] at this
  exact fun γ hγ => this γ (.tail _ hγ)

private theorem mem_lowered {γ} (h : γ ∈ Circ.lowered ((spelt b a.1 a.2.1).on (Site.address b))) : γ.WF ∧ γ.Elem ∧
    ∀ w ∈ γ.wires, (∃ s ∈ (spelt b a.1 a.2.1).wires, s.address b = w) ∨ w ∈ Spot.ancillas (spelt b a.1 a.2.1).anc := by
  obtain ⟨γ₀, h₀, h⟩ := List.mem_flatMap.1 h
  refine ⟨(wf_placed wf same γ₀ h₀).lower (nodup_ancillas _) (apart h₀ _) γ h, Gate.elem_lower h, fun w hw =>
    (Gate.wires_lower h w hw).imp (fun mem => ?_) fun mem => by simpa [Circ.anc, Circ.on, Function.comp_def] using mem⟩
  have : w ∈ Circ.wires _ := List.mem_flatMap.2 ⟨γ₀, h₀, mem⟩
  exact List.mem_map.1 (Circ.wires_on .. ▸ this)

/-- The orders for a step do what its gates do. -/
theorem At.act_orders (ψ : Amp (Slot b)) :
    Circ.act ((a.orders b).flatMap Order.gates) (.ext (·.site.address b) ψ) =
      .ext (·.site.address b) ((a.circ b).act ψ) := by
  rw [(At.alike b a).gates]
  have gates : (a.written Writing.orders b).flatMap Order.gates =
      Circ.lowered ((spelt b a.1 a.2.1).on (Site.address b)) := by
    simp only [At.written, List.flatMap_cons, List.flatMap_append, List.flatMap_map]
    rw [List.flatMap_congr fun γ hγ => (Order.of_spec (mem_lowered wf same hγ).1 (mem_lowered wf same hγ).2.1).1]
    split <;> simp [Order.gates, List.flatMap_map]
  have placed : (a.circ b).on (·.site.address b) = .probe [] :: (spelt b a.1 a.2.1).on (Site.address b) := by
    rw [← Circ.on_on _ Slot.site (Site.address b), same]; rfl
  rw [gates, Amp.ext, ← Circ.act_on_push Slot.address_injective, placed, Circ.act_cons, Gate.act_probe, Circ.lowered]
  have all := wf_placed wf same
  have room := Circ.anc_le_iff.1 (le_refl ((spelt b a.1 a.2.1).on (Site.address b)).anc)
  have off := fun γ => apart (b := b) (C := spelt b a.1 a.2.1) (γ := γ)
  have blank : ∀ y, Acts.push (Function.extend (·.site.address b) · fun _ => false) ψ y ≠ 0 →
      ∀ i ∈ Spot.ancillas ((spelt b a.1 a.2.1).on (Site.address b)).anc, y i = false := fun y ne i hi => by
    obtain ⟨u, rfl⟩ : ∃ u, _ = y := by_contra fun none => ne (Function.extend_apply' _ _ _ none)
    refine Function.extend_apply' _ _ _ fun ⟨s, e⟩ => ?_
    obtain ⟨k, -, rfl⟩ := List.mem_map.1 hi
    rcases s with ⟨⟨_ | _ | _, _⟩, _⟩ <;> simp [Site.address, Slot.site] at e <;> omega
  generalize Acts.push _ ψ = φ at blank
  generalize Circ.anc _ = k at room blank
  generalize Circ.on _ _ = C at all room off
  induction C generalizing φ with
  | nil => rfl
  | cons γ C ih =>
    rw [List.flatMap_cons, Circ.act_append, Circ.act_cons, (all γ (.head _)).act_lower_of_blank (nodup_ancillas k)
      (off γ (.head _) k) (by simpa [Spot.ancillas] using room γ (.head _)) blank]
    refine ih _ (fun y ne i hi => ?_) (fun γ h => all γ (.tail _ h)) (fun γ h => room γ (.tail _ h))
      fun γ h => off γ (.tail _ h)
    exact Circ.act_blank (C := [γ]) (by simpa [Circ.wires] using fun h => off γ (.head _) k h hi)
      (fun y ne => blank y ne i hi) y ne

private theorem valid_orders : ∀ o ∈ a.orders b,
    (∀ g ws, o = .gate g ws → ws.length = g.numQubits ∧ ws.Nodup) ∧ o.reads = false := fun o ho => by
  obtain rfl | ho := (At.alike b a).mem ho
  · exact ⟨nofun, rfl⟩
  simp only [At.written, List.mem_cons, List.mem_append, List.mem_map, List.mem_ite_nil_right] at ho
  obtain rfl | ⟨-, _, -, rfl⟩ | ⟨γ, hγ, rfl⟩ := ho
  exacts [⟨nofun, rfl⟩, ⟨nofun, rfl⟩, by
    obtain ⟨-, -, g, e, valid⟩ := Order.of_spec (mem_lowered wf same hγ).1 (mem_lowered wf same hγ).2.1
    exact ⟨fun _ _ e' => by cases e.symm.trans e'; exact valid, e ▸ rfl⟩]

/-- The orders for a step name wires that are in use. -/
private theorem tidy_written {L W u e : ℕ} (near : a.2.1 ≤ a.2.2 ∧ max a.2.2 (a.2.1 + 1) ≤ a.2.1 + W)
    (wires : ∀ w ∈ (spelt b a.1 a.2.1).wires, w.2 < b ∧
      (w.1.1 = .loc ∧ w.1.2 < u ∨ w.1.1 = .work ∧ w.1.2 < e ∨ w.1 = (.trash, a.2.1)))
    (room : 3 * (u * b) ≤ L ∧ 3 * (e * b) ≤ L ∧ W * b ≤ L ∧ 3 * (spelt b a.1 a.2.1).anc ≤ L) :
    Order.Tidy L (a.orders b) (a.2.2 * b) ∧
      (a.orders b).foldl (fun t o => o.taken t) (a.2.2 * b) = max a.2.2 (a.2.1 + 1) * b := by
  rw [(At.alike b a).tidy.1, ((At.alike b a).tidy (L := 0)).2]
  obtain ⟨o, x, top⟩ := a
  dsimp only at *
  have fresh t k : Order.Tidy L ((List.range k).map fun i => .fresh (t + i)) t ∧
      ((List.range k).map fun i => Order.fresh (t + i)).foldl (fun t o => o.taken t) t = t + k := by
    induction k with
    | zero => exact ⟨trivial, rfl⟩
    | succ k ih =>
      rw [List.range_succ, List.map_append, Order.tidy_append, List.foldl_append, ih.2]
      exact ⟨⟨ih.1, rfl, trivial⟩, rfl⟩
  have gates {l : Circ Spot} (sub : l ⊆ Circ.lowered ((spelt b o x).on (Site.address b))) :
      Order.Tidy L (l.map .of) (max top (x + 1) * b) ∧
        (l.map Order.of).foldl (fun t o => o.taken t) (max top (x + 1) * b) = max top (x + 1) * b := by
    induction l with
    | nil => exact ⟨trivial, rfl⟩
    | cons γ l ih =>
      obtain ⟨ok, elem, own⟩ := mem_lowered wf same (sub (.head _))
      obtain ⟨-, -, g, e, -⟩ := Order.of_spec ok elem
      rw [List.map_cons, e]
      refine (ih fun _ h => sub (.tail _ h)).imp_left (⟨fun w hw => ?_, ·⟩)
      obtain ⟨⟨⟨z, c⟩, k⟩, hs, rfl⟩ | mem := own w hw
      · obtain ⟨lt, ⟨rfl, low⟩ | ⟨rfl, low⟩ | ⟨⟨⟩⟩⟩ := wires _ hs <;>
          dsimp only [Site.address, Spot.Live, _root_.cond] at *
        exacts [by nlinarith [Nat.mul_le_mul_right b low], by nlinarith [Nat.mul_le_mul_right b low],
          ⟨by nlinarith [Nat.mul_le_mul_right b (le_max_right top (x + 1))], by
            nlinarith [Nat.mul_le_mul_right b near.2]⟩]
      · obtain ⟨k, hk, rfl⟩ := List.mem_map.1 mem
        have : k < (spelt b o x).anc := List.mem_range.1 hk
        exact show 3 * k + 1 < L by omega
  simp only [At.written, Order.Tidy, show ∀ t, Order.idle.taken t = t from fun _ => rfl, List.foldl_cons,
    Order.tidy_append, List.foldl_append]
  split
  · subst top
    rw [(fresh ..).2, ← Nat.succ_mul, ← max_eq_right x.le_succ]
    exact ⟨⟨nofun, (fresh ..).1, (gates fun _ => id).1⟩, (gates fun _ => id).2⟩
  · rw [show max top (x + 1) = top by omega] at gates ⊢
    exact ⟨⟨nofun, trivial, (gates fun _ => id).1⟩, (gates fun _ => id).2⟩

end

private theorem Spelled.tidy_orders {l o L W u e x top} (h : Spelled b l o) (keeps : Keeps e l x)
    (tidy : Tidy W o x top)
    (low : ∀ i ∈ o, UsesTapes u i) (room : 3 * (u * b) ≤ L ∧ 3 * (e * b) ≤ L ∧ W * b ≤ L)
    (anc : ∀ a ∈ track o x top, 3 * (spelt b a.1 a.2.1).anc ≤ L) :
      Order.Tidy L (orders b (track o x top)) (top * b) := by
  have wf := (h.unroll keeps top).1
  have wires := h.wires keeps low top
  clear h keeps low
  induction o generalizing x top with
  | nil => trivial
  | cons i o ih =>
    obtain ⟨first, next⟩ := tidy_written (wf _ (.head _)).1 (wf _ (.head _)).2 tidy.1 (wires _ (.head _))
      ⟨room.1, room.2.1, room.2.2, anc _ (.head _)⟩
    exact Order.tidy_append.2 ⟨first, next ▸ ih tidy.2 (fun a ha => anc a (.tail _ ha)) (fun a ha => wf a (.tail _ ha))
      fun a ha => wires a (.tail _ ha)⟩

end Ins

/-! ## The stream -/

/-- The orders of `J` spell the steps `w`, then `τ` remains, and the further orders spell `l`, on cells of `b`
qubits. -/
@[expose] def Stream.SpellsAfter (J : Stream) (b : ℕ) (w l : List Ins) (τ : Stream.Rest) : Prop :=
  b ≠ 0 ∧ 2 * b ≤ J.b ∧ ∃ o o', Ins.Spelled b w o ∧ Ins.Spelled b l o' ∧ J.Begins (Ins.orders b (Ins.track o 0 0)) τ ∧
    J.Lists (Ins.orders b (Ins.track (o ++ o') 0 0))

/-- The orders of `J` spell the steps `l`. -/
@[expose] def Stream.Spells (J : Stream) (b : ℕ) (l : List Ins) : Prop :=
  b ≠ 0 ∧ 2 * b ≤ J.b ∧ ∃ o, Ins.Spelled b l o ∧ J.Lists (Ins.orders b (Ins.track o 0 0))

/-- The token whose orders are being given with the number of the next one, and the memory that gives the tokens. -/
private abbrev Token.Mem : Type := Option (Token × ℕ) × BinaryTree

/-- Order number `k` of the token `a` and the memory after it. -/
private def Token.Mem.give (a : Token) (k : ℕ) (v : BinaryTree) : Order × Token.Mem :=
  (a.order k, if k + 1 < a.count then some (a, k + 1) else none, v)

/-- The program `c'` gives the orders of the tokens of at most `s` bits that `c` gives, and stops where `c` stops. -/
private structure Token.Spreads (c : BinaryTree) (t s : ℕ) (c' : BinaryTree) (p : ℕ) : Prop where
  gives : ∀ {m m' : Unfolder.Mem Token} {l}, Unfolder.Mem.Gives c t m l m' → (∀ a ∈ l, leafCount a ≤ s) →
    Unfolder.Mem.Gives (μ := Token.Mem) c' p (none, enc m) (l.flatMap Token.orders) (none, enc m')
  stops : ∀ {v}, v.size ≤ t → Eval c v nil t →
    (enc ((none, v) : Token.Mem)).size ≤ p ∧ Eval c' (enc ((none, v) : Token.Mem)) nil p

private theorem exists_paced (c : BinaryTree) {Γ : Ctx} {t s : Γ.ι → ℕ} (ht : PBd Γ t) (hs : PBd Γ s) :
    ∃ᵈ c', ∃ p, PBd Γ p ∧ ∀ i, Token.Spreads c (t i) (s i) c' (p i) := by
  let out (r : Option (Token × BinaryTree)) : BinaryTree := r.elim nil enc
  let step (m : Token.Mem) (r : Option (Token × BinaryTree)) : BinaryTree :=
    m.1.elim (r.elim nil fun x => enc (Token.Mem.give x.1 0 x.2)) fun x => enc (Token.Mem.give x.1 x.2 m.2)
  let Ok i (m : Token.Mem) r := m.2.size ≤ t i ∧ (∀ x ∈ m.1, leafCount x.1 ≤ s i ∧ x.2 < x.1.count) ∧
    (m.1 = none → Eval c m.2 (out r) (t i) ∧ (out r).size ≤ t i) ∧ ∀ x ∈ r, leafCount x.1 ≤ s i
  let Δ := Γ.pull (κ := {k : Γ.ι × Token.Mem × Option (Token × BinaryTree) // Ok k.1 k.2.1 k.2.2}) (·.1.1)
    fun k => enc k.1.2.1
  have bound : PBd Δ fun k => t k.1.1 := ht.pull _
  have tokens : PBd Δ fun k => s k.1.1 := hs.pull _
  have digits := ((PBd.const 2).mul ((PBd.const (2 ^ 27)).mul (tokens.pow 3)).lg).add (.const 1)
  have number {x : Token × ℕ} {n} (h : leafCount x.1 ≤ n ∧ x.2 < x.1.count) := leafCount_le_of_size_le (Nat.size_le_size
    (h.2.le.trans (x.1.count_le.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h.1 3)))))
  have inp : Poly Δ fun k => k.1.2.1 := ⟨.inp, (((PBd.const 2).add (tokens.add digits)).add bound).of_le fun k => by
    obtain ⟨⟨i, ⟨_ | x, v⟩, r⟩, short, held, -⟩ := k
    · exact Nat.add_le_add (Nat.le_add_right ..) short
    exact Nat.add_le_add (Nat.add_le_add_left (Nat.add_le_add (held x rfl).1 (number (held x rfl))) 2) short⟩
  have give {Γ : Ctx} {a k v} (ha : Poly Γ a) (hk : Poly Γ k) (hv : Poly Γ v) :
      Poly Γ fun i => enc (Token.Mem.give (a i) (k i) (v i)) := by
    have := ha.token_order hk
    exact Poly.enc (by poly [Token.Mem.give])
  have next : Poly (Δ.sub fun k => k.1.2.1.1 = none) fun k => out k.1.1.2.2 :=
    Poly.apply ((Poly.const c).mk inp.snd.weakenSub) bound.weakenSub (fun k => (k.1.2.2.2.1 k.2).1)
      (bound.weakenSub.of_le fun k => (k.1.2.2.2.1 k.2).2)
  have found : Poly (Δ.sub fun k => k.1.2.1.1 = none) fun k => k.1.1.2.2 := next.share fun next =>
    (next.val_eq_nil.ite' (.const (nil ⫶ nil)) (Poly.val_cons (.const (nil ⫶ nil)) next)).of_enc fun k => by
      rcases k.1.1.1.2.2 with _ | x <;> rfl
  have whole : Poly Δ fun k => step k.1.2.1 k.1.2.2 := inp.fst.option_elim
    (found.option_elim (.const nil) (give
      (Poly.var.fst.resize (tokens.weakenSub.weaken.of_le fun k => k.1.1.2.2.2.2 _ k.2.2)) (.const 0) Poly.var.snd))
    (give (Poly.var.fst.resize (tokens.weaken.of_le fun k => (k.1.2.2.1 _ k.2.2).1))
      (Poly.var.snd.resize (digits.weaken.of_le fun k => number (k.1.2.2.1 _ k.2.2))) inp.snd.weaken)
  obtain ⟨⟨c', _, time, ev⟩, size⟩ := whole
  obtain ⟨p, hp, le⟩ := ((time.max size).max inp.2).of_pull
  refine ⟨c', p, hp, fun i => ?_⟩
  have runs m r (ok : Ok i m r) : (enc m).size ≤ p i ∧ Eval c' (enc m) (step m r) (p i) ∧ (step m r).size ≤ p i := by
    have := le ⟨(i, m, r), ok⟩
    simp only [max_le_iff] at this
    exact ⟨this.2, (ev ⟨(i, m, r), ok⟩).mono this.1.1, this.1.2⟩
  have rest {a v l m'} (token : leafCount a ≤ s i) (short : v.size ≤ t i)
      (h : Unfolder.Mem.Gives (μ := Token.Mem) c' (p i) (none, v) l m') (n k) (e : k + n = a.count) :
      Unfolder.Mem.Gives (μ := Token.Mem) c' (p i) (if k < a.count then some (a, k) else none, v)
        ((List.range' k n).map a.order ++ l) m' := by
    induction n generalizing k with
    | zero => rwa [ite_eq_right (by omega)]
    | succ n ih =>
      have := runs (some (a, k), v) none ⟨short, fun _ e => by cases e; exact ⟨token, show k < a.count by omega⟩,
        nofun, nofun⟩
      rw [ite_eq_left (by omega)]
      exact .next this.1 this.2.1 this.2.2 (ih _ (by omega))
  refine ⟨fun gives small => ?_, fun short stop => (runs (none, _) none
    ⟨short, nofun, fun _ => ⟨stop, (BinaryTree.size_pos _).trans_le short⟩, nofun⟩).imp_right (·.1)⟩
  induction gives with
  | refl => exact .refl
  | @next m a m' _ _ short run short' _ ih =>
    have := runs (none, enc m) (some (a, enc m'))
      ⟨short, nofun, fun _ => ⟨run, short'⟩, fun _ e => by cases e; exact small _ (.head _)⟩
    have pos := a.count_pos
    rw [List.flatMap_cons, Token.orders, List.range_eq_range', show a.count = a.count - 1 + 1 by omega]
    exact .next this.1 this.2.1 this.2.2 (rest (small _ (.head _)) ((Nat.le_add_left ..).trans short')
      (ih fun _ h => small _ (.tail _ h)) _ _ (show 0 + 1 + (a.count - 1) = a.count by omega))

/-- A memory as bits. -/
private abbrev word (m : Unfolder.Mem Token) : List Bool := (enc ((none, enc m) : Token.Mem)).prefixCode

/-- The program `c'` does on bits what `c` does on trees, and rests where `c` stops. -/
private def Bitwise (c : BinaryTree) (t : ℕ) (c' : BinaryTree) (p : ℕ) : Prop :=
  ∀ v y, v.size ≤ t → y.size ≤ t → Eval c v y t → v.prefixCode.length ≤ p ∧ Eval c' (BinaryTree.bits v.prefixCode)
    (if y = nil then enc Order.idle ⫶ .bits v.prefixCode else y.hd ⫶ .bits y.tl.prefixCode) p

private theorem exists_bitwise (c : BinaryTree) {Γ : Ctx} {t : Γ.ι → ℕ} (ht : PBd Γ t) :
    ∃ᵈ c', ∃ p, PBd Γ p ∧ ∀ i, Bitwise c (t i) c' (p i) := by
  let Δ := Γ.pull (κ := {k : Γ.ι × BinaryTree × BinaryTree //
    k.2.1.size ≤ t k.1 ∧ k.2.2.size ≤ t k.1 ∧ Eval c k.2.1 k.2.2 (t k.1)}) (·.1.1) fun k => enc k.1.2.1.prefixCode
  have bound : PBd Δ fun k => t k.1.1 := ht.pull _
  have len : PBd Δ fun k => k.1.2.1.prefixCode.length :=
    ((PBd.const 2).mul bound).of_le fun k =>
      (Nat.le_succ _).trans ((length_prefixCode _).le.trans (by have := k.2.1; omega))
  have inp : Poly Δ fun k => k.1.2.1.prefixCode :=
    ⟨.inp, ((len.mul (.const 2)).add (.const 1)).of_le fun k => leafCount_le_mul fun x _ => by cases x <;> decide⟩
  have out : Poly Δ fun k => k.1.2.2 :=
    Poly.apply ((Poly.const c).mk (inp.val_parse.congr fun _ => parse_prefixCode _)) bound
    (·.2.2.2) (bound.of_le (·.2.2.1))
  have both : Poly Δ fun k => if k.1.2.2 = nil then (enc Order.idle, k.1.2.1.prefixCode) else
      (k.1.2.2.hd, k.1.2.2.tl.prefixCode) := out.share fun out =>
    out.val_eq_nil.ite' ((Poly.const Order.idle).enc.mk inp.weaken) (out.val_hd.mk out.val_tl.val_prefixCode)
  obtain ⟨c', _, time, ev⟩ := both.1
  obtain ⟨p, hp, le⟩ := (time.max len).of_pull
  refine ⟨c', p, hp, fun i v y hv hy run => ?_⟩
  have := max_le_iff.1 (le ⟨(i, v, y), hv, hy, run⟩)
  refine ⟨this.2, ?_⟩
  have := (ev ⟨(i, v, y), hv, hy, run⟩).mono this.1
  by_cases stop : y = nil <;> simpa only [Δ, stop, ite_true, ite_false, enc_bits, enc_mk] using! this

private theorem Unfolder.Mem.Gives.leads {c t c' p} (h : Bitwise c t c' p) (le : t ≤ p) {m m' : Token.Mem}
    {l : List Order} (gives : Gives c t m l m')
    (valid : ∀ o ∈ l, (∀ g ws, o = .gate g ws → ws.length = g.numQubits ∧ ws.Nodup) ∧ o.reads = false) :
    Stream.Leads p c' (enc m).prefixCode l (enc m').prefixCode := by
  induction gives with
  | refl => exact .nil
  | @next _ o _ _ _ short ev short' _ ih =>
    have part : leafCount o.wires ≤ leafCount o := by
      iterate 4 refine le_trans ?_ (Nat.le_add_left ..)
      exact le_rfl
    have small w (hw : w ∈ o.wires) : w.2 < 2 ^ p :=
      Nat.size_le.1 ((size_lt_leafCount _).le.trans ((Nat.le_add_left ..).trans ((leafCount_le_of_mem hw).trans
        (part.trans ((Nat.le_add_right ..).trans (short'.trans le))))))
    exact .next (h _ _ short short' ev).1 (h _ _ short short' ev).2 ⟨(valid _ (.head _)).1, small⟩ (valid _ (.head _)).2
      (ih fun o ho => valid o (.tail _ ho))

/-- One program unfolds the terms `t i` on cells of `b i` qubits; `p` bounds a step of the stream, `s` the orders and
the ancillas for a step of the term. -/
private theorem exists_unfolder {Γ : Ctx} {t : Γ.ι → Tm} {τ m v d x u n b : Γ.ι → ℕ} {l : Γ.ι → List Ins}
    (ht : Poly Γ t) (hτ : PBd Γ τ) (hm : PBd Γ m) (hd : PBd Γ d) (hx : PBd Γ x) (hu : PBd Γ u)
    (unf : ∀ i, Tm.Unf (τ i) (m i) (v i) (d i) (x i) (u i) (t i) (l i) (n i)) (un : Γ.Unary) (hb : PolyU Γ b)
    (wide : ∀ i, v i < b i) : ∃ (c : BinaryTree) (J : Γ.ι → Stream) (p s : Γ.ι → ℕ), PolyT Γ (fun i => (J i).raw) ∧
      PBd Γ p ∧ PBd Γ s ∧ ∀ i (e D : ℕ), Ins.Keeps e (l i) 0 → Ins.Forward D (l i) 0 →
        (J i).Fits (p i) (n i * s i) (max e D + 2 + s i) ∧ (J i).Spells (b i) (l i) ∧ ∀ C r w l',
          t i = .seq (.gates C) r → l i = w :: l' →
            (J i).SpellsAfter (b i) [w] l' (c, word ([], ⟨b i⟩, [(r, (false, false), ⟨0⟩, 0)], 0, 1)) := by
  replace hm := hm.max ht.leafCount
  let lim i : Tm.Limits := ⟨τ i, max (m i) (leafCount (t i)), b i, max (m i) (leafCount (t i)) + x i, u i,
    ((d i + 1) * max (m i) (leafCount (t i))).size + b i, (max (m i) (leafCount (t i)) + 1).size * (d i + 1)⟩
  have limits : Tm.Limits.Bd Γ lim :=
    ⟨hτ, hm, hb.bd, hm.add hx, hu, ((hd.add (.const 1)).mul hm).lg.add hb.bd,
      (hm.add (.const 1)).lg.mul (hd.add (.const 1))⟩
  obtain ⟨c₀, T₀, T, hT₀, hT, writes⟩ := Unfolder.Mem.exists_writes quick_tokens limits
  obtain ⟨c₁, T₁, hT₁, paced⟩ := exists_paced c₀ hT₀ hT
  obtain ⟨c, p₀, hp₀, bitwise⟩ := exists_bitwise c₁ hT₁
  obtain ⟨p, hp, big⟩ := un _ ((hp₀.max hT₁).max ((((PBd.const 2).mul hu).add (.const 2)).mul hb.bd))
  simp only [max_le_iff] at big
  refine ⟨c, fun i => ⟨p i, c, word ([], ⟨b i⟩, [(t i, (false, false), ⟨0⟩, 0)], 0, 0), false⟩, p, _,
    Stream.polyT_raw hp (by poly) .., hp.bd, (PBd.const (2 ^ 27)).mul (hT.pow 3), fun i e D keeps fwd => ?_⟩
  obtain ⟨⟨time, size⟩, tapes⟩ := big i
  have : NeZero (b i) := ⟨(Nat.zero_lt_of_lt (wide i)).ne'⟩
  obtain ⟨o, walk, spell, len, len'⟩ := ((unf i).mono le_rfl (le_max_left _ (leafCount (t i))) (wide i).le le_rfl le_rfl
    le_rfl le_rfl).walk (le_max_right ..)
  have short : max 0 0 + o.length ≤ 2 ^ (lim i).digits := by dsimp only [lim]; omega
  have low := (Ins.reached_le o (0, 0)).imp (·.trans short) (·.trans short)
  have bits : Bitwise c₁ (T₁ i) c (p i) := fun v y hv hy run =>
    (bitwise i v y hv hy run).imp (·.trans time) (·.mono time)
  obtain ⟨sizes, gives⟩ := (writes i).gives (s := (0, 0)) walk short ⟨_, .nil low⟩
  have wf := (spell.unroll keeps 0).1
  have valid := List.forall_mem_flatMap.2 fun a ha => Ins.valid_orders (wf a ha).1 (wf a ha).2
  have few a ha x (hx : x ∈ Ins.At.written Writing.tokens (b i) a) : x.count ≤ 2 ^ 27 * T i ^ 3 :=
    x.count_le.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ((leafCount_le_of_mem hx).trans (sizes a ha)) 3))
  have brief := List.forall_mem_flatMap.2 fun a ha x hx => (leafCount_le_of_mem hx).trans (sizes a ha)
  have rests := (writes i).stops _ low
  have stop := (paced i).stops rests.1 rests.2
  have lists : Stream.Lists ⟨p i, c, _, false⟩ (Ins.orders (b i) (Ins.track o 0 0)) :=
    ⟨rfl, _, (List.flatMap_assoc ▸ (paced i).gives gives brief :).leads bits size valid,
      bits _ nil stop.1 ((enc _).size_pos.trans_le stop.1) stop.2⟩
  have double : 2 * b i ≤ p i := le_trans (by nlinarith) tapes
  generalize hs : 2 ^ 27 * T i ^ 3 = s at few
  have room {k} (le : k ≤ max e D + 2) : 3 * (k * b i) ≤ (max e D + 2 + s) * (p i * 3) := by
    nlinarith [Nat.mul_le_mul (le.trans (Nat.le_add_right _ s)) (show b i ≤ p i by omega)]
  have spread : 3 * p i ≤ (max e D + 2 + s) * (p i * 3) :=
    (mul_comm ..).trans_le (Nat.le_mul_of_pos_left _ (by omega))
  have tidy := spell.tidy_orders (L := (max e D + 2 + s) * (p i * 3)) keeps
    (spell.tidy (fwd D le_rfl) ⟨le_rfl, zero_le⟩)
    walk.few_tapes ⟨(Nat.mul_le_mul_left 3 tapes).trans spread, room (by omega),
      (Nat.le_mul_of_pos_left _ three_pos).trans (room (by omega))⟩ fun a ha => ?_
  rw [Nat.zero_mul] at tidy
  refine ⟨⟨le_rfl, .inl ⟨_, lists, ?_, tidy⟩⟩, ⟨this.ne, double, o, spell, lists⟩, ?_⟩
  rotate_left 2
  · have spare : (Ins.spelt (b i) a.1 a.2.1).anc ≤ s := Circ.anc_le_iff.2 fun γ hγ =>
      (Gate.anc_map (Site.address (b i))).ge.trans ((Token.anc_le _).trans (few a ha _
        (.tail _ (List.mem_append_right _ (List.mem_map_of_mem (List.mem_map_of_mem hγ))))))
    have := this.pos
    exact (mul_comm ..).trans_le (Nat.mul_le_mul (by omega) (by omega))
  · refine (List.length_flatMap_le_mul (k := s) fun a ha => ?_).trans ?_
    · exact (Token.length_orders_le _).trans (hs ▸ Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (sizes a ha) 3))
    rw [Ins.length_track]
    exact Nat.mul_le_mul_right _ len
  rintro C r w l' term steps
  dsimp only
  replace walk : (lim i).Walk _ o [] := walk
  rw [term] at walk gives lists ⊢
  rw [steps] at spell
  obtain _ | ⟨stack, narrow, ev, small, _ | ⟨stack', narrow', ev', small', rest⟩⟩ := walk
  obtain _ | (_ | _ | ⟨like, within, spell⟩) := spell
  have opening : (lim i).Walk _ _ _ := .step stack narrow ev small (.step stack' narrow' ev' small' .refl)
  have first := (writes i).gives (s := (0, 0)) opening (le_trans (by simp) short)
    (Tm.Walk.ok (s := (0, 1)) rest (by simp at short ⊢; omega) ⟨_, .nil low⟩)
  replace first := (paced i).gives first.2
    (List.forall_mem_flatMap.2 fun a ha x hx => (leafCount_le_of_mem hx).trans (first.1 a ha))
  exact ⟨this.ne, double, _, _, .skip (.cons like within .nil), spell,
    ⟨rfl, (List.flatMap_assoc ▸ first :).leads bits size fun a ha => valid a ((List.Sublist.flatMap
      (.cons_cons _ (.cons_cons _ (List.nil_sublist _))) _).subset ha)⟩, lists⟩

/-- One program unfolds all terms. If `l i` starts at the first trash cell and keeps to `e` work cells, the stream
fits and spells `l i`, on cells of at least `b₀ i` qubits. -/
theorem Unfolds.exists_spells {Γ : Ctx} {N q b₀ : Γ.ι → ℕ} {l : Γ.ι → List Ins}
    (h : Unfolds Γ (fun _ => 0) (fun _ => 0) N q l) (un : Γ.Unary) (hb₀ : PBd Γ b₀) :
    ∃ (J : Γ.ι → Stream) (b p s : Γ.ι → ℕ), PolyT Γ (fun i => (J i).raw) ∧ PolyU Γ b ∧ PBd Γ p ∧ PBd Γ s ∧
      ∀ i, b₀ i ≤ b i ∧ ∀ e D : ℕ, Ins.Keeps e (l i) 0 → Ins.Forward D (l i) 0 →
        (J i).Fits (p i) ((N i + 1) * q i * s i) (max e D + 2 + s i) ∧ (J i).Spells (b i) (l i) := by
  obtain ⟨t, m, ht, hm, unf⟩ := h.elim
  obtain ⟨b, hb, wide⟩ := un _ ((hm.width.max hb₀).add (.const 1))
  obtain ⟨c, J, p, s, hJ, hp, hs, H⟩ := exists_unfolder ht hm.time hm.size hm.depth hm.stack hm.tapes unf un hb
    fun i => by have := wide i; omega
  exact ⟨J, b, p, s, hJ, hb, hp, hs, fun i => ⟨by have := wide i; omega, fun e D keeps fwd =>
    (H i e D keeps fwd).imp_right (·.1)⟩⟩

open scoped Function in
/-- The same for gates that depend on all data, followed by steps that depend on the parameters: what remains after the
gates depends on the parameters. -/
theorem Unfolds.exists_spellsAfter {Q : QCtx} (ok : Q.Ok) {C : Q.all.ι → Circ Wire} (hC : Wired Q.all C)
    {N q : Q.par.ι → ℕ} {l : Q.par.ι → List Ins} (h : Unfolds Q.par (fun _ => 0) (fun _ => 0) N q l)
    {b₀ : Q.all.ι → ℕ} (hb₀ : PBd Q.all b₀) : ∃ (J : Q.all.ι → Stream) (b p s : Q.all.ι → ℕ)
      (τ : Q.par.ι → Stream.Rest), PolyT Q.all (fun j => (J j).raw) ∧ PolyU Q.all b ∧ PBd Q.all p ∧ PBd Q.all s ∧
      Indifferent (Eq on Q.par.inp) τ ∧ ∀ j, b₀ j ≤ b j ∧
      ∀ e D : ℕ, Ins.Keeps e (.gates (C j) :: l (Q.π j)) 0 → Ins.Forward D (.gates (C j) :: l (Q.π j)) 0 →
        (J j).Fits (p j) ((N (Q.π j) + 1) * (q (Q.π j) + 2) * s j) (max e D + 2 + s j) ∧
          (J j).SpellsAfter (b j) [.gates (C j)] (l (Q.π j)) (τ (Q.π j)) := by
  obtain ⟨t, m, ht, hm, unf⟩ := h.elim
  obtain ⟨tapes, places, _, hT, hL, -, box⟩ := hC.box
  obtain ⟨b, hb, wide⟩ := ok.exists_le (((hL.max (ok.pbd hm.width)).max hb₀).add (.const 1))
  obtain ⟨c, J, p, s, hJ, hp, hs, H⟩ := exists_unfolder (hC.poly.tm_gates.tm_seq (ok.poly ht)) (ok.pbd hm.time)
    (ok.pbd hm.size) (ok.pbd hm.depth) (ok.pbd hm.stack) (hT.max (ok.pbd hm.tapes))
    (v := fun j => max (places j) (m (Q.π j)).width)
    (n := fun j => (N (Q.π j) + 1) * (q (Q.π j) + 2)) (l := fun j => .gates (C j) :: l (Q.π j))
    (fun j => (((Tm.Unf.gates (n := 0) (box j).1).mono (Nat.zero_le _) (Nat.zero_le _) (le_max_left ..) (Nat.zero_le _)
      (Nat.zero_le _) (le_max_left ..) le_rfl).seq ((unf _).mono le_rfl le_rfl (le_max_right ..) le_rfl le_rfl
        (le_max_right ..) le_rfl)).steps (by nlinarith))
    (fun _ hn => have ⟨_, hm, le⟩ := ok.exists_le hn; ⟨_, ok.poly hm, le⟩) (ok.poly hb)
    fun j => by have := wide j; omega
  have state : Poly Q.par fun i => word ([], ⟨b i⟩, [(t i, (false, false), ⟨0⟩, 0)], 0, 1) := by poly
  exact ⟨J, _, p, s, _, hJ, ok.poly hb, hp, hs, state.indifferent.comp (c, ·),
    fun j => ⟨by have := wide j; omega, fun e D keeps fwd =>
      (H j e D keeps fwd).imp_right fun spelled => spelled.2 _ _ _ _ rfl rfl⟩⟩

end QL
