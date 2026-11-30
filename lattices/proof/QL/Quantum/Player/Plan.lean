/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.Player.Stream
public import QL.Quantum.Player.Branches.Comps
import QL.Quantum.GateSets.Spelling
import QL.Comb.Fun
import Batteries.Data.BitVec.Lemmas

/-! # Orders are played on qubits, which are used again

A new wire of the ring takes the qubit of the wire that came `L` places before it: the qubit is measured and set to
zero.
The branches of the machine are the slices of the state of all wires. -/

public section

namespace QL

open Crypto Crypto.Comp Crypto.Quantum Matrix ITree Banks Function
open scoped ENNReal

variable {Θ : QSig Empty Empty} {F : Θ.QOracle} {L N b top : ℕ}

/-! ## The computation and its branches -/

/-- The qubit of a wire: the ring follows the `L` qubits that stay in place. -/
@[expose] def Spot.place (L : ℕ) (w : Spot) : ℕ := (bif w.1 then L else 0) + w.2 % L

theorem Spot.place_lt (pos : 0 < L) (room : 2 * L ≤ N) (w : Spot) : w.place L < N := by
  have := Nat.mod_lt w.2 pos
  obtain ⟨_ | _, k⟩ := w <;> simp only [place, cond] at * <;> omega

namespace Order

variable (Θ L) in
/-- The order is carried out; the result is what a measurement finds. -/
@[expose] def play : Order → Comp Θ Bool
  | idle => .done false
  | gate g ws => .ask (.gate g) (fun j => (ws.getD j default).place L) fun _ => .done false
  | read w => .ask .measure (w.place L) .done
  | fresh k => .ask .measure (Spot.place L (true, k)) fun z =>
    bif z then .ask (.gate .x) (fun _ => Spot.place L (true, k)) fun _ => .done z else .done z

/-- A qubit is measured. -/
@[expose] def measures : Order → Bool
  | read _ | fresh _ => true
  | _ => false

variable (L) in
/-- The acts if `z` is found. -/
@[expose] def acts : Order → Bool → List QAct
  | idle, _ => []
  | gate g ws, _ => [.gate g fun j => (ws.getD j default).place L]
  | read w, z => [.read (w.place L) z]
  | fresh k, z => QAct.group [(Spot.place L (true, k), z)] true

variable (L N) in
/-- Their operator; where nothing is measured, nothing is found. -/
@[expose] noncomputable def kraus : Order → Bool → Crypto.QState N
  | idle, z => bif z then 0 else 1
  | gate g ws, z => bif z then 0 else onWires g.mat (fun j => (ws.getD j default).place L) N
  | read w, z => measP (w.place L) z
  | fresh k, z =>
    (bif z then onWires Crypto.Gate.x.mat (fun _ => Spot.place L (true, k)) N else 1) * measP (Spot.place L (true, k)) z

variable (L) in
/-- The entry of the plan. -/
@[expose] def plan : Order → List (QAct ⊕ List ℕ)
  | fresh k => [.inr [Spot.place L (true, k)]]
  | o => (o.acts L false).map .inl

end Order

/-- An order with what is found. -/
abbrev Obeyed : Type := Order × Bool

/-- Only measurements find something. -/
abbrev Obeyed.Real (m : Obeyed) : Prop := m.2 → m.1.measures

/-- The operator of moves. -/
@[expose] noncomputable def Obeyed.kraus (L N : ℕ) (l : List Obeyed) : Crypto.QState N :=
  l.foldr (fun m K => K * m.1.kraus L N m.2) 1

/-- Their acts. -/
abbrev Obeyed.acts (L : ℕ) (l : List Obeyed) : List QAct := l.flatMap fun m => m.1.acts L m.2

namespace Plot

variable (Θ L) in
/-- The orders are carried out. -/
@[expose] def play : Plot → Comp Θ (List Bool)
  | done s => .done s
  | next o t => (o.play Θ L).bind fun z => (t (o.reads && z)).play

/-- The ways through the plot. -/
@[expose] def Way : Plot → Type
  | done _ => Unit
  | next o t => Σ z : Bool, (t (o.reads && z)).Way

instance fintypeWay : (t : Plot) → Fintype t.Way
  | done _ => inferInstanceAs (Fintype Unit)
  | next _ t => have := fun z => fintypeWay (t z); inferInstanceAs (Fintype (Σ _, _))

/-- The moves on a way. -/
@[expose] def moves : (t : Plot) → t.Way → List Obeyed
  | done _, _ => []
  | next o _, w => (o, w.1) :: moves _ w.2

/-- The state at its end. -/
@[expose] def last : (t : Plot) → t.Way → List Bool
  | done s, _ => s
  | next _ _, w => last _ w.2

end Plot

/-! ## The wire of a qubit -/

/-- The wire that lies on the qubit `q` when `top` wires of the ring have been taken. -/
@[expose] def Spot.seat (L : ℕ) : (top : ℕ) → ℕ → Spot
  | 0 => (false, ·)
  | t + 1 => update (seat L t) (place L (true, t)) (true, t)

namespace Spot

theorem seat_cases (q) : seat L top q = (false, q) ∨ ∃ k < top, seat L top q = (true, k) ∧ place L (true, k) = q := by
  induction top with
  | zero => exact .inl rfl
  | succ t ih =>
    rw [seat, update_apply]
    split
    · exact .inr ⟨t, t.lt_succ_self, rfl, Eq.symm ‹_›⟩
    · exact ih.imp_right fun ⟨k, lt, h⟩ => ⟨k, lt.trans t.lt_succ_self, h⟩

theorem seat_injective : (seat L top).Injective := fun q q' e => by
  obtain h | ⟨k, -, h, p⟩ := seat_cases (L := L) (top := top) q <;>
    obtain h' | ⟨k', -, h', p'⟩ := seat_cases (L := L) (top := top) q' <;> simp_all

theorem seat_of_lt {q} (lt : q < L) : seat L top q = (false, q) :=
  (seat_cases q).resolve_right fun ⟨k, _, _, p⟩ => by simp only [place, cond] at p; omega

theorem Live.seat {w : Spot} (h : w.Live L top) : seat L top (w.place L) = w := by
  obtain ⟨_ | _, k⟩ := w
  · rw [show place L (false, k) = k from (zero_add _).trans (Nat.mod_eq_of_lt h), seat_of_lt h]
  induction top with
  | zero => exact (Nat.not_lt_zero _ h.1).elim
  | succ t ih =>
    obtain ⟨lt, near⟩ := h
    obtain rfl | ne := eq_or_ne k t
    · exact update_self ..
    refine (update_of_ne (fun e => ne ?_) ..).trans (ih ⟨by dsimp only at *; omega, by dsimp only at *; omega⟩)
    exact Nat.ModEq.eq_of_abs_lt (Nat.add_left_cancel e) (abs_lt.2 (by dsimp only at *; omega))

/-- The wires on `N` qubits. -/
abbrev seats (L N top : ℕ) (q : Fin N) : Spot := seat L top q

theorem seats_injective : (seats L N top).Injective := seat_injective.comp Fin.val_injective

end Spot

open Spot

/-- The wires that have not been used are blank. -/
@[expose] def Spot.Used (L top : ℕ) (y : Spot → Bool) : Prop := ∀ w, y w → w.2 < bif w.1 then top else L

/-- What the qubits hold. -/
@[expose] def Spot.held (L N top : ℕ) (y : Spot → Bool) : BitVec N := .ofFnLE (y ∘ seats L N top)

/-- The qubits hold `x`, the other wires `j`. -/
@[expose] noncomputable def Spot.fill (L N top : ℕ) (x : BitVec N) (j : Spot → Bool) : Spot → Bool :=
  extend (seats L N top) (x[·]) j

/-- What the wires hold that have left. -/
@[expose] noncomputable def Spot.left (L N top : ℕ) (y : Spot → Bool) : Spot → Bool :=
  extend (seats L N top) (fun _ => false) y

/-- The part of the state in which the wires without a qubit hold `j`. -/
@[expose] noncomputable def Spot.slice (L N top : ℕ) (Ψ : Amp Spot) (j : Spot → Bool) : Ket N :=
  fun x => Ψ (fill L N top x j)

theorem Spot.getLsbD_held {y q} : (held L N top y).getLsbD q = (decide (q < N) && y (seat L top q)) := by
  rw [held, BitVec.getLsbD_ofFnLE]; split <;> simp [*]

private theorem fill_seats {x : BitVec N} {j} (q) : fill L N top x j (seats L N top q) = x[q] :=
  seats_injective.extend_apply ..

private theorem fill_off {x : BitVec N} {j w} (off : ∀ q, seats L N top q ≠ w) : fill L N top x j w = j w :=
  extend_apply' _ _ _ (not_exists.2 off)

theorem Spot.fill_eq_iff {x : BitVec N} {j y} (rest : ∀ q, j (seats L N top q) = false) :
    fill L N top x j = y ↔ held L N top y = x ∧ left L N top y = j := by
  constructor
  · rintro rfl
    refine ⟨BitVec.eq_of_getElem_eq fun i hi => ?_, seats_injective.extend_eq rest fun k off => ?_⟩
    · simp [held, fill_seats]
    · exact (fill_off off).symm
  · rintro ⟨rfl, rfl⟩
    exact seats_injective.extend_eq (fun q => by simp [held]) fun k off => (extend_apply' _ _ _ (not_exists.2 off)).symm

theorem Spot.left_seats (y q) : left L N top y (seats L N top q) = false := seats_injective.extend_apply ..

open Classical in
theorem Spot.slice_ket {j} (rest : ∀ q, j (seats L N top q) = false) (y) :
    slice L N top (.ket y) j = if left L N top y = j then Pi.single (held L N top y) 1 else 0 := by
  funext x
  simp only [slice, Amp.ket_apply, fill_eq_iff rest, ite_apply, Pi.single_apply, Pi.zero_apply, ← ite_and]
  exact if_congr (by rw [and_comm, eq_comm (a := x)]) rfl rfl

private theorem used_blank : ∀ y, Amp.ket (fun _ => false) y ≠ 0 → Used L top y := fun y ne w set => by
  obtain rfl : y = fun _ => false := by_contra fun other => ne (by simp [Amp.ket, other])
  cases set

private theorem slice_blank : slice L N top (.ket fun _ => false) (fun _ => false) = Pi.single 0 1 := by
  rw [slice_ket fun _ => rfl, ite_eq_left (show left L N top _ = _ from extend_const ..)]
  congr; ext; simp [held]

/-- A gate of the machine acts on words as its gates act on wires. -/
private theorem onQubits_mulVec (p : Placed N) (ψ : Amp (Fin N)) (x : BitVec N) :
    (onQubits p.gate.mat p.qubit *ᵥ fun z : BitVec N => ψ (z[·])) x = (Elem.gatesOf p).act ψ (x[·]) :=
  (Spelling.Sound.gates p ψ x).symm

/-! ## One order -/

/-- What a move does to the wires. -/
@[expose] noncomputable def Obeyed.act : Obeyed → Amp Spot → Amp Spot
  | (.read w, z), ψ => Ket.sift (· w) z ψ
  | (o, _), ψ => o.gates.act ψ

/-- The wires that lose their qubits. -/
@[expose] def Order.lost (L : ℕ) : List Order → (top : ℕ) → List Spot
  | [], _ => []
  | .fresh k :: l, top => seat L top (place L (true, k)) :: lost L l (top + 1)
  | _ :: l, top => lost L l top

/-- What has left after a move. -/
@[expose] def Obeyed.gone (L top : ℕ) : Obeyed → (Spot → Bool) → Spot → Bool
  | (.fresh k, z), j => update j (seat L top (place L (true, k))) z
  | _, j => j

/-- The state lies on the wires that have been used. -/
abbrev Amp.Used (L top : ℕ) (Ψ : Amp Spot) : Prop := ∀ y, Ψ y ≠ 0 → Spot.Used L top y

/-- `j` is blank on the wires that have qubits and on those that are still to come. -/
structure Spot.Aside (L N top : ℕ) (j : Spot → Bool) : Prop where
  seats : ∀ q, j (seats L N top q) = false
  later : ∀ k ≥ top, j (true, k) = false

section
variable (pos : 0 < L) (room : 2 * L ≤ N) {o : Order} (fits : o.Fits b) (near : o.Near L top)
include pos room

private theorem onWires_slice {g : Crypto.Gate} {ws} (fits : (Order.gate g ws).Fits b) (live : ∀ w ∈ ws, w.Live L top)
    (Ψ j) : ((fun i : Fin g.numQubits => (ws.getD i default).place L).Injective) ∧
      onWires g.mat (fun i => (ws.getD i default).place L) N *ᵥ slice L N top Ψ j =
        slice L N top ((Order.gate g ws).gates.act Ψ) j := by
  obtain ⟨len, distinct⟩ := fits.valid g ws rfl
  have get (i : Fin g.numQubits) : ws.getD i default = ws[i.1]'(i.2.trans_eq len.symm) := List.getD_eq_getElem ..
  have back (i : Fin g.numQubits) : seat L top ((ws.getD i default).place L) = ws.getD i default :=
    (live _ (by rw [get]; exact List.getElem_mem _)).seat
  have inj : (fun i : Fin g.numQubits => (ws.getD i default).place L).Injective := fun i i' e =>
    Fin.ext (distinct.getElem_inj_iff.1 (by rw [← get, ← get, ← back, ← back i']; exact congrArg _ e))
  let p : Placed N Crypto.Gate := ⟨g, fun i => ⟨_, place_lt pos room _⟩, fun _ _ e => inj (congrArg Fin.val e)⟩
  have gates : (Order.gate g ws).gates = (Elem.gatesOf p).on (seats L N top) := by
    have first := fun h => back ⟨0, h⟩
    have second := fun h => back ⟨1, h⟩
    have third := fun h => back ⟨2, h⟩
    cases g <;> simp_all [p, Order.gates, Elem.gatesOf, Circ.on, Gate.map]
  refine ⟨inj, funext fun x => ?_⟩
  rw [slice, fill, gates, Circ.act_on_extend seats_injective, onWires_eq _ (fun _ => place_lt pos room _) inj]
  exact onQubits_mulVec p (fun v => Ψ (extend (seats L N top) v j)) x

omit pos room in
theorem Order.kraus_fresh {k} {q : Fin N} (hq : place L (true, k) = q) (z) (φ : Ket N) (x : BitVec N) :
    ((fresh k).kraus L N z *ᵥ φ) x = if x[q] then 0 else φ (.ofFnLE (update (x[·]) q z)) := by
  have word (x : BitVec N) : BitVec.ofFnLE (fun i : Fin N => x[i]) = x := by ext; simp
  have flip (φ : Ket N) (x) :
      (onWires Crypto.Gate.x.mat (fun _ => q.1) N *ᵥ φ) x = φ (.ofFnLE (update (x[·]) q (!x[q]))) := by
    have := onQubits_mulVec ⟨.x, fun _ => q, fun _ _ _ => Subsingleton.elim (α := Fin 1) ..⟩ (fun u => φ (.ofFnLE u)) x
    simp only [word] at this
    rw [onWires_eq _ (fun _ => q.2) fun _ _ _ => Subsingleton.elim ..]
    exact this.trans (by simp [Elem.gatesOf, Gate.act_ccx])
  have bit (x : BitVec N) : x.getLsbD q = x[q] := BitVec.getLsbD_eq_getElem q.2
  have same : update (x[·]) q x[q] = (x[·]) := update_eq_self q _
  cases z <;> cases h : x[q] <;> rw [h] at same <;>
    simp only [kraus, hq, ← mulVec_mulVec, measP_mulVec, cond, one_mulVec, bit, flip _ x, h, same, word] <;> simp

include fits near

theorem Order.scoped_play : (o.play Θ L).Scoped N ∧ (o.play Θ L).Total := by
  have lt := place_lt pos room
  cases o with
  | idle => exact ⟨rfl, .done trivial⟩
  | gate g ws => exact ⟨⟨fun _ => lt _, (onWires_slice pos room fits near 0 fun _ => false).1, rfl⟩,
    .ask ⟨()⟩ fun _ => .done trivial⟩
  | read w => exact ⟨⟨lt _, fun _ => rfl⟩, .ask ⟨true⟩ fun _ => .done trivial⟩
  | fresh k =>
    refine ⟨⟨lt _, ?_⟩, .ask ⟨true⟩ ?_⟩ <;> rintro (_ | _)
    exacts [rfl, ⟨fun _ => lt _, fun _ _ _ => Subsingleton.elim .., rfl⟩, .done trivial, .ask ⟨()⟩ fun _ =>
      .done trivial]

theorem Order.acts_play : Comp.Acts N (close F (o.play Θ L)) (o.kraus L N) id := by
  have lt := place_lt pos room
  have quiet {t K} (h : Applies N t K false) : Comp.Acts N t (fun z => bif z then 0 else K) id := fun top ρ hρ k ψ => by
    have zero : onWires (0 : Crypto.QState N) (fun j => ρ j) top = 0 := by
      ext; simp [onWires_placement hρ, Lens.lift_apply]
    simpa [zero] using h top ρ hρ k ψ
  cases o with
  | idle => exact quiet (.done _)
  | gate g ws => exact quiet (.gate g (fun _ => lt _) (onWires_slice pos room fits near 0 fun _ => false).1 _)
  | read w => exact .measure (lt _) id
  | fresh k =>
    intro top ρ hρ k ψ
    simp [play, close, kraus, val, renameQuery, onWires_mul, onWires_measP hρ (lt _),
      onWires_onWires (fun _ => lt _) (fun _ _ _ => Subsingleton.elim (α := Fin 1) ..) hρ]

theorem Order.apply_acts {z} (real : Obeyed.Real (o, z)) : QAct.Apply N (o.acts L z) (o.kraus L N z) := fun σ => by
  have lt := place_lt pos room
  cases o <;> cases z <;> simp_all [-Prod.forall, acts, kraus, measures, QAct.apply_eq, QAct.lin, QState.conj,
    Matrix.mul_assoc]

/-- A branch of the order takes a slice to a slice. -/
private theorem kraus_slice {z} (real : Obeyed.Real (o, z)) {Ψ j} (used : Amp.Used L top Ψ) (aside : Aside L N top j) :
    o.kraus L N z *ᵥ slice L N top Ψ j =
      slice L N (o.taken top) (Obeyed.act (o, z) Ψ) (Obeyed.gone L top (o, z) j) := by
  cases o with
  | idle => cases z; exacts [one_mulVec _, nomatch real rfl]
  | gate g ws => cases z; exacts [(onWires_slice pos room fits near Ψ j).2, nomatch real rfl]
  | read w =>
    funext x
    have := fill_seats (L := L) (top := top) (x := x) (j := j) ⟨_, place_lt pos room w⟩
    rw [seats, (near w (.head _)).seat, Fin.getElem_fin, ← BitVec.getLsbD_eq_getElem] at this
    simp [Order.kraus, measP_mulVec, slice, Obeyed.act, Obeyed.gone, Ket.sift, Order.taken, this]
  | fresh k =>
    obtain rfl : k = top := near
    let q : Fin N := ⟨_, place_lt pos room (true, k)⟩
    have new : seats L N (k + 1) = update (seats L N k) q (true, k) := funext fun p => by
      simp only [seats, seat, update_apply, Fin.ext_iff, q]
    funext x
    rw [Order.kraus_fresh (q := q) rfl]
    change _ = Ψ (fill L N (k + 1) x (update j (seats L N k q) z))
    have here : fill L N (k + 1) x (update j (seats L N k q) z) (true, k) = x[q] := by
      rw [← fill_seats (top := k + 1) q, new, update_self]
    have old (p) : seats L N k p ≠ (true, k) := fun e => by
      obtain h | ⟨_, lt, h, -⟩ := seat_cases (L := L) (top := k) p <;> simp_all
    split
    · exact .symm (not_not.1 fun ne => (used _ ne _ (here.trans ‹_›)).false)
    refine congrArg Ψ (seats_injective.extend_eq (fun p => ?_) fun w off => ?_)
    · by_cases same : p = q
      · rw [same, fill_off fun p' eq => ?_, update_self]
        · simp
        · rw [new, update_apply] at eq
          split at eq
          exacts [old q eq.symm, ‹¬_› (seats_injective eq)]
      · rw [← update_of_ne same (true, k) (seats L N k), ← new, fill_seats]
        simp [same]
    · by_cases same : w = (true, k)
      · simp_all [aside.later k le_rfl]
      · rw [fill_off fun p eq => by rw [new, update_apply] at eq; split at eq; exacts [same eq.symm, off p eq],
          update_of_ne (off q).symm]

omit pos room in
theorem Amp.Used.act {z Ψ} (used : Amp.Used L top Ψ) : Amp.Used L (o.taken top) (Obeyed.act (o, z) Ψ) := by
  intro y ne w set
  have gates (h : o.gates.act Ψ y ≠ 0) (near : ∀ w ∈ o.wires, w.Live L top) : w.2 < bif w.1 then top else L := by
    by_contra out
    refine Bool.false_ne_true ((Circ.act_blank (fun mem => out ?_) (fun y hy => ?_) y h).symm.trans set)
    · have := near w (fits.wf.2 mem)
      obtain ⟨_ | _, k⟩ := w
      exacts [this, this.1]
    · exact Bool.eq_false_iff.2 fun set => out (used y hy w set)
  cases o with
  | idle | gate => exact gates ne near
  | read => exact used y (fun zero => ne (by simp [Obeyed.act, Ket.sift, zero])) w set
  | fresh => exact (used y ne w set).trans_le (by obtain ⟨_ | _, _⟩ := w <;> simp [Order.taken])

omit pos room fits in
private theorem aside_gone {z j} (aside : Aside L N top j) : Aside L N (o.taken top) (Obeyed.gone L top (o, z) j) := by
  cases o with
  | idle | gate | read => exact aside
  | fresh k =>
    obtain rfl : k = top := near
    have old {p} : ∀ k' ≥ k, seat L k p ≠ (true, k') := fun k' le e => by
      obtain h | ⟨_, lt, h, -⟩ := seat_cases (L := L) (top := k) p <;> simp_all; omega
    refine ⟨fun q => ?_, fun k' le => (update_of_ne (old k' (k.le_succ.trans le)).symm ..).trans
      (aside.later k' (k.le_succ.trans le))⟩
    simp only [seats, Order.taken, seat, update_apply, Obeyed.gone]
    split
    · rw [ite_eq_right (old k le_rfl).symm, aside.later k le_rfl]
    · rw [ite_eq_right fun e => ‹¬_› (seat_injective e), aside.seats]

end

/-! ## Plots -/

section
variable (pos : 0 < L) (room : 2 * L ≤ N) {t : Plot} (tidy : t.Tidy b L top)
include pos room tidy

theorem Plot.scoped_play : (t.play Θ L).Scoped N ∧ (t.play Θ L).Total := by
  induction t generalizing top with
  | done => exact ⟨rfl, .done trivial⟩
  | next o t ih =>
    have first := Order.scoped_play (Θ := Θ) pos room tidy.1.1 tidy.1.2
    exact ⟨first.1.bind fun _ => (ih _ (tidy.2 _)).1, all_bind.2 (first.2.mono fun _ _ _ => (ih _ (tidy.2 _)).2)⟩

theorem Plot.acts_play : Comp.Acts N (close F (t.play Θ L)) (fun w => Obeyed.kraus L N (t.moves w)) t.last := by
  induction t generalizing top with
  | done => exact .done _
  | next o t ih =>
    rw [play, close_bind]
    exact (Order.acts_play pos room tidy.1.1 tidy.1.2).bind (f := fun z => close F ((t _).play Θ L))
      fun z => ih (o.reads && z) (tidy.2 _)

omit pos room tidy in
/-- A path follows a way. -/
theorem Plot.exists_way {p s} (path : (t.play Θ L).Path p s) (base : ℕ) : ∃ w, s = t.last w ∧
    (∀ m ∈ t.moves w, m.Real) ∧
    ∀ p', QAct.along base (p ++ p') = Obeyed.acts L (t.moves w) ++ QAct.along base p' := by
  induction t generalizing p with
  | done => cases path; exact ⟨(), rfl, nofun, fun _ => rfl⟩
  | next o t ih =>
    obtain ⟨p₁, z, p₂, first, second, rfl⟩ := path_bind.1 path
    obtain ⟨w, rfl, real, along⟩ := ih _ second
    have one : Obeyed.Real (o, z) ∧ ∀ p', QAct.along base (p₁ ++ p') = o.acts L z ++ QAct.along base p' := by
      cases o <;> simp only [Order.play, path_ask, path_done] at first
      case idle => simp [first, Order.acts]
      case fresh =>
        obtain ⟨_ | _, _, rfl, rest⟩ := first <;> simp only [cond, path_ask, path_done] at rest
        · simp [rest, Order.acts, QAct.along]
        · obtain ⟨_, _, rfl, rfl, rfl⟩ := rest
          simp [Order.acts, Order.measures, QAct.along]
      all_goals
        obtain ⟨_, _, rfl, rfl, rfl⟩ := first
        simp [Order.acts, Order.measures, QAct.along, Obeyed.Real]
    exact ⟨⟨z, w⟩, rfl, List.forall_mem_cons.2 ⟨one.1, real⟩, fun p' => by
      rw [List.append_assoc, one.2, along, ← List.append_assoc]; rfl⟩

theorem Plot.apply_acts (w) (real : ∀ m ∈ t.moves w, m.Real) :
    QAct.Apply N (Obeyed.acts L (t.moves w)) (Obeyed.kraus L N (t.moves w)) := by
  induction t generalizing top with
  | done => exact fun _ => by simp [moves, Obeyed.kraus, QState.conj]
  | next o t ih =>
    intro σ
    have first := Order.apply_acts pos room tidy.1.1 tidy.1.2 (real _ (.head _)) σ
    have rest := ih _ (tidy.2 _) w.2 fun m hm => real m (.tail _ hm)
    simp only [moves, List.flatMap_cons, List.foldl_append, first, rest _]
    simp [Obeyed.kraus, QState.conj, Matrix.mul_assoc]

/-- A branch takes a slice to a slice. -/
theorem Plot.kraus_moves (w) (real : ∀ m ∈ t.moves w, m.Real) {Ψ j} (used : Amp.Used L top Ψ)
    (aside : Aside L N top j) :
    let r := (t.moves w).foldl (fun (r : ℕ × (Spot → Bool)) m => (m.1.taken r.1, m.gone L r.1 r.2)) (top, j)
    Aside L N r.1 r.2 ∧
      Obeyed.kraus L N (t.moves w) *ᵥ slice L N top Ψ j =
        slice L N r.1 ((t.moves w).foldl (fun ψ m => m.act ψ) Ψ) r.2 := by
  induction t generalizing top Ψ j with
  | done => exact ⟨aside, one_mulVec _⟩
  | next o t ih =>
    refine (ih _ (tidy.2 _) w.2 (fun m hm => real m (.tail _ hm)) (used.act tidy.1.1 tidy.1.2)
      (aside_gone tidy.1.2 aside)).imp_right (.trans ?_)
    rw [← kraus_slice pos room tidy.1.1 tidy.1.2 (real _ (.head _)) used aside, mulVec_mulVec]
    rfl

private theorem sum_slices (f : List Bool → (ℕ → Bool) → ℝ≥0∞) {Ψ} (used : Amp.Used L top Ψ) :
    ∑' j : {j // Aside L N top j}, ∑ w, ∑ x, .ofReal (‖(Obeyed.kraus L N (t.moves w) *ᵥ slice L N top Ψ j) x‖ ^ 2) *
      f (t.last w) (fun q => decide (q < L) && x.getLsbD q) =
      t.mean (fun s y => f s fun q => decide (q < L) && y (false, q)) Ψ := by
  induction t generalizing top Ψ with
  | done s =>
    let join (p : {j // Aside L N top j} × BitVec N) := fill L N top p.2 p.1
    have inj : join.Injective := fun p p' e => by
      have := ((fill_eq_iff p.1.2.seats).1 e).imp (·.symm.trans ((fill_eq_iff p'.1.2.seats).1 rfl).1)
        (·.symm.trans ((fill_eq_iff p'.1.2.seats).1 rfl).2)
      exact Prod.ext (Subtype.ext this.2) this.1
    rw [Plot.mean, ← inj.tsum_eq, ENNReal.tsum_prod']
    · refine tsum_congr fun j => (Fintype.sum_unique (ι := Unit) _).trans ((tsum_fintype _).trans ?_).symm
      refine Finset.sum_congr rfl fun x _ => congrArg₂ _ (by simp [Plot.moves, Obeyed.kraus, slice, join])
        (congrArg _ (funext fun q => ?_))
      by_cases lt : q < L
      · rw [← seat_of_lt (top := top) lt, BitVec.getLsbD_eq_getElem (by omega)]
        exact congrArg _ (fill_seats ⟨q, by omega⟩)
      · simp [lt]
    · intro y ne
      have low := used y fun zero => ne (by simp [zero])
      refine ⟨(⟨left L N top y, left_seats y, fun k le => ?_⟩, held L N top y),
        (fill_eq_iff (left_seats y)).2 ⟨rfl, rfl⟩⟩
      by_cases seated : ∃ q, seats L N top q = (true, k)
      · exact seated.choose_spec ▸ left_seats ..
      · exact (extend_apply' _ _ _ seated).trans (Bool.eq_false_iff.2 fun set => (low _ set).not_ge le)
  | next o t ih =>
    obtain ⟨⟨fits, near⟩, later⟩ := tidy
    let G z (φ : Ket N) := ∑ w, ∑ x, ENNReal.ofReal (‖(Obeyed.kraus L N ((t z).moves w) *ᵥ φ) x‖ ^ 2) *
      f ((t z).last w) (fun q => decide (q < L) && x.getLsbD q)
    have zero z : G z 0 = 0 := by simp [G]
    have step (j : {j // Aside L N top j}) z (real : Obeyed.Real (o, z)) := kraus_slice pos room fits near real used j.2
    have rest z z' := ih z (later z) (used.act (z := z') fits near)
    change ∑' j : {j // Aside L N top j}, ∑ w : Σ z, _, _ = _
    simp only [Fintype.sum_sigma, Plot.moves, Plot.last, Obeyed.kraus, List.foldr_cons, ← mulVec_mulVec]
    change ∑' j : {j // Aside L N top j}, ∑ z, G (o.reads && z) (o.kraus L N z *ᵥ slice L N top Ψ j) = _
    cases o with
    | idle | gate =>
      refine .trans (tsum_congr fun j => ?_) (rest false false)
      rw [Fintype.sum_bool, step j false nofun]
      simp [Order.kraus, Order.reads, Obeyed.gone, G]
    | read w =>
      simp only [step _ _ fun _ => rfl, Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
      exact Finset.sum_congr rfl fun z _ => rest z z
    | fresh k =>
      obtain rfl : k = top := near
      simp only [step _ _ fun _ => rfl, ← tsum_fintype (L := .unconditional _), ← ENNReal.tsum_prod]
      let u := seat L k (place L (true, k))
      have blank (j : {j // Aside L N k j}) : j.1 u = false := j.2.seats ⟨_, place_lt pos room _⟩
      let onward (p : {j // Aside L N k j} × Bool) : {j // Aside L N (k + 1) j} :=
        ⟨update p.1.1 u p.2, aside_gone (o := .fresh k) rfl p.1.2⟩
      have inj : onward.Injective := fun p p' e => by
        have same : update p.1.1 u p.2 = update p'.1.1 u p'.2 := congrArg Subtype.val e
        refine Prod.ext (Subtype.ext ?_) (by simpa using congrFun same u)
        rw [← update_eq_self u p.1.1, ← update_eq_self u p'.1.1, blank, blank]
        simpa using congrArg (update · u false) same
      refine (inj.tsum_eq (f := fun j => G false (slice L N (k + 1) Ψ j)) fun j ne => ?_).trans (rest false false)
      refine ⟨(⟨update j u false, fun q => ?_, fun k' le => ?_⟩, j.1 u), Subtype.ext (by simp [onward])⟩
      · by_cases same : q.1 = place L (true, k)
        · simp [u, seats, same]
        · rw [update_of_ne fun e => same (seat_injective e), ← j.2.seats q]
          simp [seats, seat, same]
      · rw [update_apply]
        split
        · rfl
        obtain rfl | lt := le.eq_or_lt
        · simpa [seats, seat] using j.2.seats ⟨_, place_lt pos room (true, k)⟩
        · exact j.2.later k' lt

/-- The machine with its resets has the law of the plot on all wires. -/
theorem Plot.sum_kraus (h : top = 0) (f : List Bool → (ℕ → Bool) → ℝ≥0∞) :
    ∑ w, ∑ x, .ofReal (‖Obeyed.kraus L N (t.moves w) x 0‖ ^ 2) * f (t.last w) (fun q => decide (q < L) && x.getLsbD q) =
      t.mean (fun s y => f s fun q => decide (q < L) && y (false, q)) (.ket fun _ => false) := by
  subst h
  rw [← sum_slices pos room tidy f used_blank,
    tsum_eq_single ⟨fun _ => false, fun _ => rfl, fun _ _ => rfl⟩ fun j ne => ?_]
  · simp [slice_blank]
  · rw [slice_ket j.2.seats, ite_eq_right fun e => ne (Subtype.ext (by simpa [left] using e.symm))]
    simp

end

end QL
