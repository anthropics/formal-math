/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.Player.Plan
public import QL.Quantum.Stages.Rules.OnInput
public import QL.Quantum.Stages.Trial
import Batteries.Data.BitVec.Lemmas

/-! # Orders carry out staged circuits: on the wires, and on the qubits of the machine -/

public section

namespace QL

open Crypto Crypto.Comp Crypto.Quantum Matrix ITree Banks Function Spot Machine
open scoped ENNReal

/-! ## On the wires -/

/-- The orders as operations; values are read off wires that stay in place. -/
@[expose] noncomputable def Order.ops : Ops Order Spot where
  act o := o.gates.act
  inv _ := []
  row r := (∀ i, ∀ w ∈ r i, w.1 = false) ∧ Lined.Straight r

instance : Order.ops.Plain := ⟨fun _ => trivial⟩
instance : Order.ops.Defers := ⟨trivial⟩

theorem Order.run_ops (l : List Order) : ops.run l = Circ.act (l.flatMap gates) := by
  induction l with
  | nil => rfl
  | cons o l ih => exact LinearMap.ext fun ψ => (LinearMap.congr_fun ih _).trans (Circ.act_append _).symm

/-- Every third wire that stays in place holds a bit of `l`; all other wires are blank. -/
@[expose] noncomputable def Spot.word (l : List Bool) (w : Spot) : Bool := !w.1 && strided 0 3 l w.2

@[simp] theorem Spot.word_nil : word [] = fun _ => false := funext fun _ => by simp [word]

/-- The content of the ring. -/
abbrev Spot.ring (y : Ops.Place Unit Spot) (k : ℕ) : Bool := y.2 (true, k)

/-- The orders `write` write the input, and the orders `l` carry out the circuit, for every input, and erase what is not
kept; `out` reads the output off the wires `outs b`. -/
@[expose] def Order.Run {Y : Type} (write l : List Order) (b : ℕ) (out : List Bool → Y) (F : InputTrial Y) : Prop :=
  F.FitsIn 0 1 b ∧
    ops.Applies (Θ := Unit) write (fun _ : Unit => (1 : Matrix Unit Unit ℂ))
      (fun _ => some ((), fun _ => false)) (fun _ => some ((), word (F.bits F.input))) ∧
    ∃ lay, Compiles (ops.hardware Unit False) l (fun x => (F.R x).circuit) (fun s => some ((), word (F.bits s.1))) lay ∧
    (F.Erased (·.2) ring lay ∧ F.Stays (fun y k => y.2 (false, 3 * k)) lay) ∧
    ∀ t, ∀ y ∈ lay ⟨F.input, t⟩, out ((Stream.outs b).map y.2) = (F.R F.input).out t

section
variable {Y Z : Type} {J : Stream} {τ : Stream.Rest} {out : List Bool → Y} {F : InputTrial Y}

theorem Order.Run.map {write l b} (h : Run write l b out F) (f : Y → Z) :
    Run write l b (fun l => f (out l)) (F.map f) :=
  have ⟨fits, written, lay, compiles, erased, reads⟩ := h
  ⟨fits, written, lay, compiles, erased, fun t y hy => congrArg f (reads t y hy)⟩

variable (J out F) in
/-- The orders of the stream write the input and carry out the circuit `F`; `out` reads the output off the answer. -/
@[expose] def Stream.RunsOn : Prop := ∃ write l, J.Lists (write ++ l) ∧ Order.Run write l J.b out F

variable (J τ out F) in
/-- `Stream.RunsOn`, where `τ` remains of the stream when the input has been written. -/
@[expose] def Stream.RunsAfter : Prop :=
  ∃ write l, J.Begins write τ ∧ J.Lists (write ++ l) ∧ Order.Run write l J.b out F

theorem Stream.RunsAfter.runsOn (h : J.RunsAfter τ out F) : J.RunsOn out F :=
  have ⟨write, l, _, run⟩ := h; ⟨write, l, run⟩

theorem Stream.RunsAfter.map (h : J.RunsAfter τ out F) (f : Y → Z) : J.RunsAfter τ (fun l => f (out l)) (F.map f) :=
  have ⟨write, l, begins, lists, run⟩ := h; ⟨write, l, begins, lists, run.map f⟩

/-- What remains is found under the set of all contents of the input register. -/
abbrev Stream.RunsUnder (J : Stream) (τ : Set (List Bool) → Stream.Rest) (out : List Bool → Y) (F : InputTrial Y) :
    Prop := J.RunsAfter (τ (.range F.bits)) out F

/-- The orders of the stream carry out a circuit without input. -/
abbrev Stream.Runs (J : Stream) (out : List Bool → Y) (R : Trial Y) : Prop := J.RunsOn out R.closed

/-- All orders together carry out the circuit for the input at hand, from `|0⟩`. -/
private theorem Order.Run.whole {write l b} (h : Run write l b out F) :
    Run [] (write ++ l) b out (F.R F.input).closed := by
  obtain ⟨-, written, lay, compiles, ⟨⟨-, gone⟩, -⟩, reads⟩ := h
  have all : Compiles (ops.hardware Unit False) (write ++ l) _ (fun _ => some ((), fun _ => false)) _ :=
    .before ⟨by convert written, nofun⟩ (compiles.pull (φ := fun _ : Unit => F.input) fun _ _ _ => rfl)
  exact ⟨⟨one_pos, nofun⟩, word_nil ▸ Acts.applies_nil _, _, by rwa [← word_nil] at all, ⟨⟨nofun, fun s =>
    (gone s).imp (.imp fun _ held t => held ⟨_, t.2⟩) fun const t t' => const ⟨_, t.2⟩ ⟨_, t'.2⟩⟩, fun _ _ _ => nofun⟩,
    reads⟩

/-- The answer of a stream has the distribution of the output of the circuit that it carries out. -/
theorem Stream.RunsOn.hasLaw (h : J.RunsOn out F) : (F.R F.input).HasLaw (J.law.map out) := .of_tsum fun f => by
  obtain ⟨_, _, lists, run⟩ := h
  obtain ⟨-, -, lay, compiles, -, reads⟩ := run.whole
  have all := Acts.fuse_forward compiles
  obtain ⟨G, z, supp, places, run⟩ := all.run () () _ rfl
  rw [Order.run_ops, show Prod.snd _ = _ from word_nil] at run
  rw [PMF.tsum_map_mul, lists.law_eq, lists.yields.wf.tsum_read, run]
  exact Amp.tsum_sum_ket (all.apart.injOn places) supp fun t ht => congrArg f (reads t _ (places t ht))

end

/-! ## The wires that leave -/

variable {Θ : QSig Empty Empty} {F : Θ.QOracle} {L N b top : ℕ} {l l' : List Order} {j j' : Spot → Bool}

/-- The number of wires of the ring that have been taken after the orders. -/
private abbrev after (l : List Order) (top : ℕ) : ℕ := l.foldl (fun t o => o.taken t) top

/-- The wire has a qubit or is still to come. -/
private def Ahead (L N top : ℕ) (w : Spot) : Prop := (∃ q, seats L N top q = w) ∨ w.1 ∧ top ≤ w.2

private theorem Ahead.pred {w} (h : Ahead L N (top + 1) w) :
    Ahead L N top w ∧ w ≠ seat L top (place L (true, top)) := by
  have old {k} (le : top ≤ k) (p) : (true, k) ≠ seat L top p := fun e => by
    obtain h | ⟨_, lt, h, -⟩ := seat_cases (L := L) (top := top) p <;> simp_all; omega
  obtain ⟨q, rfl⟩ | ⟨ring, le⟩ := h
  · rw [seats, seat, update_apply]
    split
    exacts [⟨.inr ⟨rfl, le_rfl⟩, old le_rfl _⟩, ⟨.inl ⟨q, rfl⟩, fun e => ‹¬_› (seat_injective e)⟩]
  · obtain ⟨_, k⟩ := w
    cases ring
    exact ⟨.inr ⟨rfl, top.le_succ.trans le⟩, old (top.le_succ.trans le) _⟩

private theorem Ahead.blank {w} (h : Ahead L N top w) (aside : Aside L N top j) : j w = false := by
  obtain ⟨q, rfl⟩ | ⟨ring, le⟩ := h
  · exact aside.seats q
  · obtain ⟨_, k⟩ := w
    cases ring
    exact aside.later k le

private theorem aside_left {y} (used : Used L top y) : Aside L N top (left L N top y) := by
  refine ⟨left_seats y, fun k le => ?_⟩
  by_cases seated : ∃ q, seats L N top q = (true, k)
  · exact seated.choose_spec ▸ left_seats ..
  · exact (extend_apply' _ _ _ seated).trans (Bool.eq_false_iff.2 fun set => (used _ set).not_ge le)

/-- The way on which the resets find what `j` holds. -/
private def wayOf (L : ℕ) (j : Spot → Bool) : (l : List Order) → (top : ℕ) → (Plot.ofList l []).Way
  | [], _ => ()
  | o :: l, top => ⟨(Order.lost L [o] top).any j, wayOf L j l (o.taken top)⟩

open Classical in
/-- What had left before the orders. -/
private noncomputable def before (L : ℕ) (l : List Order) (top : ℕ) (j : Spot → Bool) (w : Spot) : Bool :=
  if w ∈ Order.lost L l top then false else j w

private theorem lost_cons (o : Order) : Order.lost L (o :: l) top =
    Order.lost L [o] top ++ Order.lost L l (o.taken top) := by
  cases o <;> rfl

private theorem eq_of_wayOf (h : wayOf L j l top = wayOf L j' l top) : ∀ w ∈ Order.lost L l top, j w = j' w := by
  induction l generalizing top with
  | nil => nofun
  | cons o l ih =>
    obtain ⟨first, rest⟩ := Sigma.mk.inj h
    refine lost_cons o ▸ List.forall_mem_append.2 ⟨?_, ih (eq_of_heq rest)⟩
    cases o <;> simp_all [Order.lost]

private theorem real_wayOf : ∀ m ∈ (Plot.ofList l []).moves (wayOf L j l top), m.Real := by
  induction l generalizing top with
  | nil => nofun
  | cons o l ih =>
    exact List.forall_mem_cons.2 ⟨by cases o <;> simp [Obeyed.Real, wayOf, Order.lost, Order.measures], ih⟩

private theorem kraus_eq_zero {ms : List Obeyed} (h : ¬∀ m ∈ ms, m.Real) : Obeyed.kraus L N ms = 0 := by
  induction ms with
  | nil => exact (h nofun).elim
  | cons m ms ih =>
    rw [List.forall_mem_cons, not_and_or] at h
    obtain h | h := h
    · obtain ⟨_ | _ | _ | _, _ | _⟩ := m <;> simp [Obeyed.kraus, Order.kraus, Order.measures] at h ⊢
    · exact (congrArg (· * _) (ih h)).trans (Matrix.zero_mul _)

/-- What has left at the end of a way. -/
private abbrev gone (L : ℕ) (l : List Order) (top : ℕ) (w : (Plot.ofList l []).Way) (j : Spot → Bool) :=
  ((Plot.ofList l []).moves w).foldl (fun (r : ℕ × (Spot → Bool)) m => (m.1.taken r.1, m.gone L r.1 r.2)) (top, j)

section
variable (pos : 0 < L) (room : 2 * L ≤ N) (fits : ∀ o ∈ l, o.Fits b ∧ o.reads = false) (tidy : Order.Tidy L l top)

include pos room tidy in
private theorem ahead_of_lost : (∀ w ∈ Order.lost L l top, Ahead L N top w) ∧
    (∀ w, Ahead L N (after l top) w → Ahead L N top w) ∧
      ∀ q, (∃ q', seats L N (after l top) q' = seats L N top q) ∨ seats L N top q ∈ Order.lost L l top := by
  induction l generalizing top with
  | nil => exact ⟨nofun, fun _ => id, fun q => .inl ⟨q, rfl⟩⟩
  | cons o l ih =>
    obtain ⟨lost, back, stays⟩ := ih tidy.2
    cases o
    case fresh k =>
      obtain rfl : k = top := tidy.1
      refine ⟨List.forall_mem_cons.2 ⟨.inl ⟨⟨_, place_lt pos room _⟩, rfl⟩, fun w hw => (lost w hw).pred.1⟩,
        fun w hw => (back w hw).pred.1, fun q => ?_⟩
      by_cases same : q.1 = place L (true, k)
      · exact .inr (by simp [Order.lost, seats, same])
      · rw [show seats L N k q = seats L N (k + 1) q from (update_of_ne same ..).symm]
        exact (stays q).imp_right (.tail _)
    all_goals exact ⟨lost, back, stays⟩

include pos room fits tidy

private theorem gone_spec (w) (real : ∀ m ∈ (Plot.ofList l []).moves w, m.Real) (j) :
    let r := gone L l top w j
    r.1 = after l top ∧ (∀ u ∉ Order.lost L l top, r.2 u = j u) ∧ wayOf L r.2 l top = w ∧
      (Obeyed.acts L ((Plot.ofList l []).moves w)).filterMap QAct.outcome = (Order.lost L l top).map r.2 ∧
      ∀ ψ, ((Plot.ofList l []).moves w).foldl (fun ψ m => m.act ψ) ψ = Order.ops.run l ψ := by
  induction l generalizing top j with
  | nil => exact ⟨rfl, fun _ _ => rfl, rfl, rfl, fun _ => rfl⟩
  | cons o l ih =>
    obtain ⟨z, w⟩ := w
    obtain ⟨top', kept, way, found, run⟩ := ih (fun o ho => fits o (.tail _ ho)) tidy.2 w
      (fun m hm => real m (.tail _ hm)) (Obeyed.gone L top (o, z) j)
    have first := real _ (.head _)
    have silent := (fits _ (.head _)).2
    cases o
    case read => cases silent
    case fresh k =>
      obtain rfl : k = top := tidy.1
      have here := (kept _ fun mem => ((ahead_of_lost pos room tidy.2).1 _ mem).pred.2 rfl).trans (update_self ..)
      refine ⟨top', fun u off => ?_, Sigma.ext (by simpa [wayOf, Order.lost] using! here) (heq_of_eq way), ?_, run⟩
      · rw [Order.lost, List.mem_cons, not_or] at off
        exact (kept u off.2).trans (update_of_ne off.1 ..)
      · refine .trans ?_ (congrArg₂ List.cons here.symm found)
        cases z <;> rfl
    all_goals
      obtain rfl : z = false := Bool.eq_false_iff.2 fun e => nomatch first e
      exact ⟨top', kept, Sigma.ext rfl (heq_of_eq way), found, fun _ => run _⟩

/-- A basis state that is reached agrees with the first one on the wires that had left. -/
private theorem reached {y z} (used : Used L top y) (ne : Order.ops.run l (Amp.ket y) z ≠ 0) :
    Used L (after l top) z ∧ before L l top (left L N (after l top) z) = left L N top y := by
  obtain ⟨lost, back, stays⟩ := ahead_of_lost pos room tidy
  have steps {l top ψ} (fits : ∀ o ∈ l, o.Fits b ∧ o.reads = false) (tidy : Order.Tidy L l top)
    (used : Amp.Used L top ψ) :
      Amp.Used L (after l top) (Order.ops.run l ψ) ∧ ∀ w ∈ Circ.wires (l.flatMap Order.gates),
        (∃ q', seats L N (after l top) q' = w) ∨ w ∈ Order.lost L l top := by
    induction l generalizing top ψ with
    | nil => exact ⟨used, nofun⟩
    | cons o l ih =>
      obtain ⟨fit, silent⟩ := fits _ (.head _)
      have next := used.act (z := false) fit tidy.1
      obtain ⟨later, wires⟩ := ih (fun o ho => fits o (.tail _ ho)) tidy.2 next
      refine ⟨(by cases o <;> first | exact later | cases silent), fun w hw => ?_⟩
      rw [List.flatMap_cons, Circ.wires, List.flatMap_append, List.mem_append] at hw
      obtain hw | hw := hw
      · obtain _ | _ | _ | _ := o
        case gate => exact (tidy.1 w (fit.wf.2 hw)).seat ▸ (ahead_of_lost pos room tidy).2.2 ⟨_, place_lt pos room w⟩
        all_goals cases hw
      · exact (wires w hw).imp_right fun mem => lost_cons o ▸ List.mem_append_right _ mem
  obtain ⟨later, wires⟩ := steps fits tidy (ψ := .ket y) fun y' ne => by
    rwa [show y' = y from by_contra fun other => ne (by simp [Amp.ket, other])]
  refine ⟨later z ne, funext fun w => ?_⟩
  rw [before]
  split
  · exact ((lost w ‹_›).blank (aside_left used)).symm
  by_cases seated : ∃ q, seats L N (after l top) q = w
  · rw [(back w (.inl seated)).blank (aside_left used), ← seated.choose_spec, left_seats]
  rw [left, left, extend_apply' _ _ _ seated, extend_apply' _ _ _ fun ⟨q, e⟩ => (e ▸ stays q).elim seated ‹_›]
  by_contra other
  refine ne (Order.run_ops l ▸ (Circ.act_local (φ := 0) fun x hx => ?_).trans (by simp))
  have : x ≠ y := fun e => other (e ▸ (hx w fun mem => (wires w mem).elim seated ‹_›).symm)
  simp [Amp.ket, this]

end

/-! ## On the machine -/

open Classical in
variable (L N) in
/-- A basis state on the qubits, when `top` wires of the ring have been taken. -/
private noncomputable def onMachine (top : ℕ) (y : Ops.Place Unit Spot) : Option (BitVec N × (Spot → Bool)) :=
  if Used L top y.2 then some (held L N top y.2, left L N top y.2) else none

private theorem mem_onMachine {s} {o : Option (Ops.Place Unit Spot)} : s ∈ o.bind (onMachine L N top) ↔
    ∃ y, o = some ((), y) ∧ Used L top y ∧ s = (held L N top y, left L N top y) := by
  simp [onMachine, Option.bind_eq_some_iff, eq_comm (a := s), Unique.exists_iff, ← Unit.ext ()]

private theorem apart_onMachine {A : Type} {lay : A → Option (Ops.Place Unit Spot)} (h : Apart lay) :
    Apart fun a => (lay a).bind (onMachine L N top) := fun _ _ _ hb hb' => by
  obtain ⟨y, hy, -, rfl⟩ := mem_onMachine.1 hb
  obtain ⟨y', hy', -, e⟩ := mem_onMachine.1 hb'
  obtain ⟨bits, rest⟩ := Prod.mk.inj e
  exact h _ _ _ hy (((fill_eq_iff (left_seats y)).2 ⟨bits.symm, rest.symm⟩).symm.trans
    ((fill_eq_iff (left_seats y)).2 ⟨rfl, rfl⟩) ▸ hy')

variable (Θ L) in
/-- The orders are carried out. -/
@[expose] def Order.chain (l : List Order) : Comp Θ Unit := ((Plot.ofList l []).play Θ L).map fun _ => ()

theorem Order.chain_cons (o : Order) : chain Θ L (o :: l) = (o.play Θ L).bind fun _ => chain Θ L l := map_bind ..

theorem Order.chain_append : chain Θ L (l ++ l') = (chain Θ L l).bind fun _ => chain Θ L l' := by
  induction l with
  | nil => rfl
  | cons o l ih => rw [List.cons_append, chain_cons, chain_cons, ih, ITree.bind_assoc]

theorem Plot.play_ofList (s) : (ofList l s).play Θ L = (Order.chain Θ L l).map fun _ => s := by
  induction l with
  | nil => rfl
  | cons o l ih => rw [Order.chain_cons, map_bind, ← ih]; rfl

/-- Up to idle orders at the end, a stream that fits plays the list that it computes. -/
theorem Stream.Fits.play_eq {J : Stream} {B T W t} (fits : J.Fits B T W) (grows : Grows J.b J.code T J.state t)
    (lists : J.Lists l) : ∃ s, t.play Θ L = (Order.chain Θ L l).map (fun _ => s) ∧
      (t.Tidy b L top → Order.Tidy L l top) := by
  obtain ⟨l', ⟨-, s, leads, rests⟩, len, -⟩ | ⟨-, μ, reacts⟩ := fits.2
  swap
  · exact (lists.not_reacts ⟨μ, _, reacts⟩).elim
  have all := (leads.trans (rests.leads (T - l'.length))).grows rests
  rw [List.length_append, List.length_replicate, Nat.add_sub_cancel' len] at all
  obtain rfl := grows.unique all
  obtain ⟨k, k', e⟩ := lists.yields.eq_append ⟨s, leads, rests⟩
  have idle l k : Order.chain Θ L (l ++ .replicate k .idle) = Order.chain Θ L l := by
    rw [Order.chain_append, show Order.chain Θ L (.replicate k .idle) = .done () from k.rec rfl fun _ ih => ih]
    exact bind_done _
  have pauses k top : Order.Tidy L (.replicate k .idle) top := k.rec trivial fun _ ih => ⟨nofun, ih⟩
  refine ⟨s, by rw [Plot.play_ofList, idle, ← idle l k, e, idle], fun tidy => ?_⟩
  exact (Order.tidy_append.1 (e ▸ Order.tidy_append.2 ⟨(Order.tidy_append.1 (Plot.tidy_ofList_iff.1 tidy).2).1,
    pauses ..⟩ :)).1

private theorem exists_way {p} (h : p ∈ branchesOf N (Order.chain Θ L l) ⊤) :
    ∃ w, (∀ m ∈ (Plot.ofList l []).moves w, m.Real) ∧ p = Obeyed.acts L ((Plot.ofList l []).moves w) := by
  obtain ⟨p, _, path, -, rfl⟩ := h
  obtain ⟨_, path, -⟩ := path_map.1 path
  obtain ⟨w, -, real, along⟩ := Plot.exists_way path N
  exact ⟨w, real, by simpa [QAct.along] using along []⟩

/-- The branches follow the plan. -/
theorem Order.branches_chain (silent : ∀ o ∈ l, o.reads = false) :
    branchesOf N (chain Θ L l) ⊤ ⊆ .planned (l.flatMap (plan L)) := fun _ h => by
  obtain ⟨w, real, rfl⟩ := exists_way h
  clear h
  induction l with
  | nil => rfl
  | cons o l ih =>
    have rest := ih (fun o ho => silent o (.tail _ ho)) w.2 fun m hm => real m (.tail _ hm)
    obtain ⟨z, w⟩ := w
    have first := real _ (.head _)
    cases o
    case read => cases silent _ (.head _)
    case fresh => exact ⟨_, ⟨[(_, z)], rfl, rfl⟩, _, rest, rfl⟩
    case idle => exact rest
    case gate => exact ⟨_, rfl, _, rest, rfl⟩

section
variable (pos : 0 < L) (room : 2 * L ≤ N) (fits : ∀ o ∈ l, o.Fits b ∧ o.reads = false) (tidy : Order.Tidy L l top)
  {X : Type} {A B : X → Type} {U : ∀ x, Matrix (B x) (A x) ℂ} {lay : Layout (Ops.Place Unit Spot) A} {lay' strict}
include pos room fits tidy

open Classical in
/-- A branch leaves the part of the image of a basis state in which what its resets have found is discarded. -/
private theorem column (H : Order.ops.Applies l U lay lay' strict) {x a y} (hy : lay ⟨x, a⟩ = some ((), y))
    (used : Used L top y) : ∃ (G : Finset (B x)) (z : B x → Spot → Bool), (∀ c, c ∈ G ↔ U x c a ≠ 0) ∧
      (∀ c ∈ G, lay' ⟨x, c⟩ = some ((), z c) ∧ Used L (after l top) (z c) ∧
        before L l top (left L N (after l top) (z c)) = left L N top y) ∧
      ∀ w, (∀ m ∈ (Plot.ofList l []).moves w, m.Real) → Aside L N (after l top) (gone L l top w (left L N top y)).2 ∧
        Obeyed.kraus L N ((Plot.ofList l []).moves w) *ᵥ Pi.single (held L N top y) 1 =
          ∑ c ∈ G with left L N (after l top) (z c) = (gone L l top w (left L N top y)).2,
            U x c a • Pi.single (held L N (after l top) (z c)) 1 := by
  obtain ⟨G, z, all, placed, run⟩ := H.run x a _ hy
  refine ⟨G.filter (U x · a ≠ 0), z, fun c => by simpa using all c, fun c hc => ?_, fun w real => ?_⟩
  · obtain ⟨mem, ne⟩ := Finset.mem_filter.1 hc
    exact ⟨placed c mem, reached pos room fits tidy used (by rwa [run, Amp.sum_ket_apply (H.apart.injOn placed) mem])⟩
  obtain ⟨aside, moved⟩ := Plot.kraus_moves pos room
    (Plot.tidy_ofList_iff (s := []).2 ⟨fun o ho => (fits o ho).1, tidy⟩) w real
    (Ψ := .ket y) (fun y' ne => by rwa [show y' = y from by_contra fun other => ne (by simp [Amp.ket, other])])
    (aside_left used)
  obtain ⟨top', -, -, -, acts⟩ := gone_spec pos room fits tidy w real (left L N top y)
  rw [top'] at aside moved
  rw [slice_ket (left_seats y), ite_eq_left rfl, acts, run] at moved
  refine ⟨aside, moved.trans (funext fun v => ?_)⟩
  have part c := congrFun (slice_ket aside.seats (z c)) v
  simp only [slice, Finset.sum_apply, Pi.smul_apply, Finset.sum_filter, ite_apply] at part ⊢
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [part]
  by_cases U x c a = 0 <;> simp [*]

open Classical in
private theorem column_eq_part (H : Order.ops.Applies l U lay lay' strict) {x a s}
    (hs : s ∈ (lay ⟨x, a⟩).bind (onMachine L N top)) (w) (real : ∀ m ∈ (Plot.ofList l []).moves w, m.Real) :
    Aside L N (after l top) (gone L l top w s.2).2 ∧ (Obeyed.kraus L N ((Plot.ofList l []).moves w) · s.1) =
      Layout.part (fun c => (lay' c).bind (onMachine L N (after l top))) x (U x · a) (gone L l top w s.2).2 := by
  obtain ⟨y, hy, used, rfl⟩ := mem_onMachine.1 hs
  obtain ⟨G, z, mem, placed, moved⟩ := column pos room fits tidy H hy used
  refine (moved w real).imp_right fun eq => funext fun v => ?_
  rw [mulVec_single_one] at eq
  refine (congrFun eq v).trans (.symm ((finsum_eq_sum_of_support_subset _ (s := G) fun c hc => ?_).trans ?_))
  · exact (mem c).2 fun zero => hc (by simp [zero])
  · simp only [Finset.sum_apply, Finset.sum_filter]
    refine Finset.sum_congr rfl fun c hc => ?_
    simp [finsum_eq_if, (placed c hc).1, onMachine, (placed c hc).2.1, Pi.single_apply, ite_and, eq_comm (a := v)]
    split_ifs <;> rfl

private theorem applies_chain (H : Order.ops.Applies l U lay lay' strict) :
    (chains F N (Spot → Bool)).applies (Order.chain Θ L l) U (fun a => (lay a).bind (onMachine L N top))
      fun c => (lay' c).bind (onMachine L N (after l top)) := by
  classical
  have plot := Plot.tidy_ofList_iff (s := []).2 ⟨fun o ho => (fits o ho).1, tidy⟩
  have scope := Plot.scoped_play (Θ := Θ) pos room plot
  refine ⟨scopedFrom_map.2 scope.1, all_map.2 scope.2, fun p hp x a s hs _ => ?_, _, _, _,
    close_map .. ▸ (Plot.acts_play pos room plot).map _, .of_kraus (before L l top) (wayOf L · l top)
      (fun j j' old new => funext fun w => ?_) (apart_onMachine H.apart) fun x a s hs => ?_⟩
  · obtain ⟨w, real, rfl⟩ := exists_way hp
    refine ⟨(gone L l top w s.2).2, ?_⟩
    rw [← (column_eq_part pos room fits tidy H hs w real).2, Branches.channel, finsum_mem_singleton,
      Plot.apply_acts pos room plot w real, traceTo_self]
    ext
    simp [QState.conj, mul_apply, single_apply, ite_and, vecMulVec_apply]
  · by_cases lost : w ∈ Order.lost L l top
    exacts [eq_of_wayOf new w lost, by simpa [before, lost] using congrFun old w]
  obtain ⟨y, hy, used, rfl⟩ := mem_onMachine.1 hs
  obtain ⟨G, z, mem, placed, moved⟩ := column pos room fits tidy H hy used
  refine ⟨G, fun c => (held L N _ (z c), Spot.left L N _ (z c)), fun c => (mem c).2, fun c hc =>
    ⟨mem_onMachine.2 ⟨_, (placed c hc).1, (placed c hc).2.1, rfl⟩, fun _ => (placed c hc).2.2⟩, fun w => ?_⟩
  by_cases real : ∀ m ∈ (Plot.ofList l []).moves w, m.Real
  · obtain ⟨-, kept, way, -⟩ := gone_spec pos room fits tidy w real (Spot.left L N top y)
    refine (moved w real).2.trans (Finset.sum_congr (Finset.filter_congr fun c hc =>
      ⟨fun e => (congrArg (wayOf L · l top) e).trans way, fun e => funext fun u => ?_⟩) fun _ _ => rfl)
    by_cases lost : u ∈ Order.lost L l top
    exacts [eq_of_wayOf (e.trans way.symm) u lost,
      by simpa [before, lost, kept u lost] using congrFun (placed c hc).2.2 u]
  · rw [kraus_eq_zero real, zero_mulVec, Finset.filter_false_of_mem, Finset.sum_empty]
    rintro c - rfl
    exact real real_wayOf

private theorem compiles_chain {C : ∀ x, Staged (A x) (B x)}
    (H : Compiles (Order.ops.hardware Unit False) l C lay lay') :
    Compiles (chains F N (Spot → Bool)) (Order.chain Θ L l) C (fun a => (lay a).bind (onMachine L N top))
      fun c => (lay' c).bind (onMachine L N (after l top)) := by
  refine H.divide (H' := chains F N (Spot → Bool)) (next := after) (see := fun top => (·.bind (onMachine L N top)))
    (R := fun top l t => (∀ o ∈ l, o.Fits b ∧ o.reads = false) ∧ Order.Tidy L l top ∧ t = Order.chain Θ L l)
    (fun _ _ _ => List.foldl_append ..) (fun _ => trivial) ?_ (fun _ _ _ => rfl) (fun _ _ _ _ r => ⟨_, rfl, r⟩)
    ?_ ?_ ?_ ?_ ⟨fits, tidy, rfl⟩
  · constructor <;> exact fun ⟨_, _, _, _, _, _, _, h⟩ x a b ne ha => (h.2.1 x a ha).2 b ne
  · rintro top p q _ ⟨fits, tidy, rfl⟩
    obtain ⟨fits, fits'⟩ := List.forall_mem_append.1 fits
    obtain ⟨tidy, tidy'⟩ := Order.tidy_append.1 tidy
    exact ⟨_, _, Order.chain_append, ⟨fits, tidy, rfl⟩, fits', tidy', rfl⟩
  · rintro top _ _ _ _ _ U lay lay' ⟨fits, tidy, rfl⟩ H
    exact applies_chain pos room fits tidy H.1
  · rintro top _ _ _ v lay ⟨-, -, rfl⟩ ⟨rfl, -, r, way, row, -, H⟩
    have inj : (fun k : Fin L => ((false, k) : Spot)).Injective := fun _ _ e => Fin.ext (congrArg Prod.snd e)
    have closed : Lined.Closed fun k : Fin L => ((false, k) : Spot) := .of fun d ⟨_, k⟩ i ⟨e, (step : i.1 = k + d)⟩ =>
      ⟨⟨k, by omega⟩, Prod.ext e rfl, step⟩
    refine ⟨rfl, rfl, rfl, ((row.1.2.comap inj closed).map (e := Fin.castLE (show L ≤ N by omega))
      (.of fun _ _ _ => id)).holding (way := way) fun a s hs => ?_⟩
    obtain ⟨_, placed, rfl⟩ := Option.map_eq_some_iff.1 hs
    obtain ⟨y, hy, used, rfl⟩ := mem_onMachine.1 placed
    refine (H a _ hy).congr fun i => ?_
    dsimp only
    obtain e | ⟨⟨_, k⟩, e⟩ := (r i).eq_none_or_eq_some
    · simp [e]
    obtain rfl := row.1.1 i _ e
    by_cases low : k < L
    · rw [e, Option.bind_some, partialInv_left inj ⟨k, low⟩]
      simp [held, seat_of_lt low, Order.ops]
    · have off : ¬∃ i : Fin L, ((false, i) : Spot) = (false, k) := fun ⟨i, e⟩ => low ((Prod.mk.inj e).2 ▸ i.2)
      rw [e, Option.bind_some, partialInv, dite_eq_right off]
      exact (Bool.eq_false_iff.2 fun set => low (used (false, k) set)).symm
  · rintro top _ _ _ v alike lay ⟨-, -, rfl⟩ ⟨rfl, -, H⟩
    refine ⟨rfl, rfl, rfl, (H.view (rest' := ⊤) (V := fun y s => s.1 = held L N top y.2) (fun _ _ hs => ?_)
      (fun q => ?_) fun _ _ _ _ _ _ _ => trivial).only⟩
    · obtain ⟨y, hy, -, rfl⟩ := mem_onMachine.1 hs
      exact ⟨_, hy, rfl⟩
    by_cases low : q < N
    · exact .inl ⟨seat L top q, fun y s e => by simp [e, held, low, Order.ops]⟩
    · exact .inr fun _ _ _ _ e e' _ => by simp [e, e', getLsbD_held, low]

/-- Two branches apply the same gates. -/
private theorem twins (w w') (real : ∀ m ∈ (Plot.ofList l []).moves w, m.Real)
    (real' : ∀ m ∈ (Plot.ofList l []).moves w', m.Real) :
    QAct.Twins N (Obeyed.acts L ((Plot.ofList l []).moves w)) (Obeyed.kraus L N ((Plot.ofList l []).moves w))
      (Obeyed.acts L ((Plot.ofList l []).moves w')) (Obeyed.kraus L N ((Plot.ofList l []).moves w')) := by
  induction l generalizing top with
  | nil => exact .nil
  | cons o l ih =>
    have rest := ih (fun o ho => fits o (.tail _ ho)) tidy.2 w.2 w'.2 (fun m hm => real m (.tail _ hm))
      fun m hm => real' m (.tail _ hm)
    obtain ⟨fit, silent⟩ := fits _ (.head _)
    have first {z} := Order.apply_acts (z := z) pos room fit tidy.1
    obtain ⟨z, w⟩ := w
    obtain ⟨z', w'⟩ := w'
    cases o
    case read => cases silent
    case fresh k =>
      have clear z : QAct.Clear N ((Order.fresh k).acts L z) ((Order.fresh k).kraus L N z) := by
        refine ⟨first fun _ => rfl, ⟨[([(Spot.place L (true, k), z)], true)], by simp [Order.acts]⟩, fun u v => ?_⟩
        have entry := Order.kraus_fresh (q := ⟨_, place_lt pos room (true, k)⟩) rfl z (Pi.single v 1) u
        simp only [mulVec_single_one, col_apply, Pi.single_apply] at entry
        rw [entry]
        split_ifs <;> simp
      exact .apart (clear z) (clear z') rest
    all_goals
      obtain rfl : z = false := Bool.eq_false_iff.2 fun e => nomatch real _ (.head _) e
      obtain rfl : z' = false := Bool.eq_false_iff.2 fun e => nomatch real' _ (.head _) e
      exact .common (by simp [Order.acts]) (first nofun) rest

/-- The resets find what lies on the ring, which holds kept bits only. -/
private theorem erasedBy_chain {Y : Type} {R : InputTrial Y} {y : R.X → Spot → Bool} {lay}
    (H : Order.ops.Applies l (fun x => (R.R x).circuit.mat) (fun s => some ((), y s.1)) lay False)
    (erased : R.Erased (·.2) ring lay) {start j}
      (placed : ∀ x, (some ((), y x)).bind (onMachine L N top) = some (start x, j)) :
    R.ErasedBy (branchesOf N (Order.chain Θ L l) ⊤) start fun t => (lay t).bind (onMachine L N (after l top)) := by
  refine ⟨Spot, .refl _, fun k => (Order.lost L l top).getD k (false, 0), erased.view
    (V := fun y s => Used L (after l top) y.2 ∧ s = (held L N (after l top) y.2, left L N (after l top) y.2))
      (fun t s hs => ?_) (fun q => ?_)
      fun w => ?_, ?_⟩
  · obtain ⟨y, hy, h⟩ := mem_onMachine.1 hs
    exact ⟨_, hy, h⟩
  · by_cases low : q < N
    · exact .inl ⟨seat L (after l top) q, by rintro y _ ⟨-, rfl⟩; simp [held, low]⟩
    · exact .inr (by rintro _ _ _ _ ⟨-, rfl⟩ ⟨-, rfl⟩; simp [getLsbD_held, low])
  · by_cases seated : ∃ q, seats L N (after l top) q = w
    · obtain ⟨q, rfl⟩ := seated
      exact .inr (by rintro _ _ _ _ ⟨-, rfl⟩ ⟨-, rfl⟩; simp [left_seats])
    obtain ⟨_ | _, k⟩ := w
    · have off {y} (used : Used L (after l top) y) : y (false, k) = false := Bool.eq_false_iff.2 fun set =>
        seated ⟨⟨k, (used _ set).trans_le (show L ≤ N by omega)⟩, seat_of_lt (used _ set)⟩
      exact .inr (by rintro _ _ _ _ ⟨u, rfl⟩ ⟨u', rfl⟩; simp [left, extend_apply' _ _ _ seated, off u, off u'])
    · exact .inl ⟨k, by rintro y _ ⟨-, rfl⟩; simp [left, extend_apply' _ _ _ seated]⟩
  intro Leaves
  have leaves w real : Leaves (Obeyed.acts L ((Plot.ofList l []).moves w))
    (Obeyed.kraus L N ((Plot.ofList l []).moves w)) :=
    fun x _ => by
      obtain ⟨aside, part⟩ := column_eq_part pos room fits tidy H (x := x) (a := ()) (placed x) w real
      refine ⟨_, part, fun k => ?_⟩
      rw [(gone_spec pos room fits tidy w real j).2.2.2.1]
      exact (List.getD_map ..).symm.trans (congrArg _ (seat_of_lt (top := after l top) pos ▸ aside.seats ⟨0, by omega⟩))
  intro _ hp _ hp'
  obtain ⟨w, real, rfl⟩ := exists_way hp
  obtain ⟨w', real', rfl⟩ := exists_way hp'
  exact ⟨_, _, twins pos room fits tidy w w' real real', leaves w real, leaves w' real'⟩

end

/-! ## The measurement at the end -/

variable (Θ) in
/-- The qubits are measured. -/
@[expose] def measureAll : List ℕ → Comp Θ (List Bool)
  | [] => .done []
  | q :: qs => .ask .measure q fun z => (measureAll qs).map (z :: ·)

section
variable {qs qs' : List ℕ}

theorem measureAll_append : measureAll Θ (qs ++ qs') = (measureAll Θ qs).bind fun x =>
    (measureAll Θ qs').map (x ++ ·) := by
  induction qs <;> simp [measureAll, map_bind, bind_map, *]

theorem all_measureAll : (measureAll Θ qs).All fun p x => x.length = qs.length ∧
    p = (qs.zip x).map fun e => ⟨.measure, e.1, e.2⟩ := by
  induction qs with
  | nil => exact .done ⟨rfl, rfl⟩
  | cons q qs ih => exact .ask ⟨true⟩ fun z => all_map.2 (ih.mono fun _ _ h => by simp [h])

theorem clears_measureAll : (measureAll Θ qs).All fun p _ => Clears p :=
  all_measureAll.mono fun _ x h => ⟨[(qs.zip x, false)], by simp [h.2]⟩

variable (inside : ∀ q ∈ qs, q < N)
include inside

theorem scoped_measureAll : (measureAll Θ qs).Scoped N := by
  induction qs with
  | nil => rfl
  | cons q qs ih => exact ⟨inside q (.head _), fun _ => scopedFrom_map.2 (ih fun q hq => inside q (.tail _ hq))⟩

private theorem acts_lists : Comp.Acts N (close F (measureAll Θ qs))
    (fun x : Fin qs.length → Bool => diagonal fun u => if qs.map u.getLsbD = .ofFn x then 1 else 0) .ofFn := by
  induction qs with
  | nil => intro _ _ _ _ _; simp [measureAll]
  | cons q qs ih =>
    have both := ((Comp.Acts.measure (inside q (.head _)) id).bind
      (f := fun z => (close F (measureAll Θ qs)).map (z :: ·))
      fun z => (ih fun q hq => inside q (.tail _ hq)).map (z :: ·)).reindex
        ((Fin.consEquiv fun _ => Bool).symm.trans (Equiv.sigmaEquivProd ..).symm)
    convert both using 2
    · simp [measureAll, close]
    · next x =>
      simp [measP, ite_and, List.ofFn_succ, show List.ofFn (Fin.tail x) = .ofFn fun i => x i.succ from rfl]
    · simp [List.ofFn_succ]
      rfl

omit inside in
/-- If all qubits are measured, a basis state is found. -/
theorem acts_measureAll (inside : ∀ q, q ∈ qs ↔ q < N) :
    Comp.Acts N (close F (measureAll Θ qs)) (fun u : BitVec N => single u u 1) fun u => qs.map u.getLsbD := by
  have inj {u v : BitVec N} (e : qs.map u.getLsbD = qs.map v.getLsbD) : u = v :=
    BitVec.eq_of_getLsbD_eq fun q lt => List.map_inj_left.1 e q ((inside q).2 lt)
  have found (u : BitVec N) : List.ofFn (fun i : Fin qs.length => u.getLsbD qs[i]) = qs.map u.getLsbD :=
    List.ext_getElem (by simp) (by simp)
  intro top ρ hρ k ψ
  refine (acts_lists (fun q => (inside q).1) top ρ hρ k ψ).trans (Finset.sum_of_injOn
    (fun (u : BitVec N) (i : Fin qs.length) => u.getLsbD qs[i]) (fun u _ v _ e => inj ?_) (by simp) (fun x _ off => ?_)
      fun u _ => ?_).symm
  · exact (found u).symm.trans ((congrArg _ e).trans (found v))
  · have none (u : BitVec N) : qs.map u.getLsbD ≠ List.ofFn x := fun e =>
      off ⟨u, by simp, List.ofFn_injective ((found u).trans e)⟩
    have zero : onWires (0 : Crypto.QState N) (fun j => ρ j) top = 0 := by
      ext; simp [onWires_placement hρ, Lens.lift_apply]
    simp [none, zero]
  · rw [found]
    congr 3
    ext v w
    simp only [diagonal_apply, single_apply, found, ← ite_and]
    exact if_congr ⟨fun h => ⟨h.1.symm.trans h.2, h.1 ▸ rfl⟩, fun h => ⟨(inj h.2).symm, (inj h.2).symm.trans h.1⟩⟩
      rfl rfl

end

variable {α β γ Ω Y : Type} {ar : Arity Ω Empty} {fair : Exchange ar.inLen ar.outLen → Prop}

open Classical in
/-- On new qubits the orders are carried out, all qubits are measured, and the answer is recorded: this is a run of the
circuit by the plan of the orders. -/
theorem Order.Run.traced {write : List Order} {out : List Bool → Y} {R : InputTrial Y} {c} (run : Run write l c out R)
    (pos : 0 < L) (room : 2 * L ≤ N) (low : 3 * c ≤ L) (fits : ∀ o ∈ write ++ l, o.Fits b ∧ o.reads = false)
    (tidy : Tidy L (write ++ l) 0) {qs : List ℕ} (inside : ∀ q, q ∈ qs ↔ q < N) {r : α} {f : α → List Bool → β} {m}
    {bits : β → BitVec m} {read : BitVec m → List Bool} {record : β → Comp (Rec ar) γ} {word : γ → BitVec m}
    (spells : ∀ u : BitVec N, read (bits (f r (qs.map u.getLsbD))) = (List.range c).map fun k => u.getLsbD (3 * k))
    (records : ∀ x p y, (record x).Path p y →
      word y = bits x ∧ ∀ ρ top, eventsOf top (Trace.rename ρ p) = (toWords (bits x)).map .note) (φ : Θ.Hom (Rec ar)) :
    Traced fair 0 ((mapNames φ (withQubits N (((chain Θ L (write ++ l)).map fun _ => r).bind
      fun x => (measureAll Θ qs).map (f x)))).bind record) fun p y =>
        R.following {(N, 0, 3, l.flatMap (plan L))} (fun x => out (read x)) p (some (out (read (word y)))) := by
  have F : Θ.QOracle := nofun
  obtain ⟨short, written, lay, compiles, ⟨erased, stays⟩, reads⟩ := run
  obtain ⟨fits₀, fits₁⟩ := List.forall_mem_append.1 fits
  obtain ⟨tidy₀, tidy₁⟩ := tidy_append.1 tidy
  have placed top (x : List Bool) (hx : ∀ k, strided 0 3 x k → k < L) :
    (some ((), Spot.word x)).bind (onMachine L N top) =
      some (held L N 0 (Spot.word x), fun _ => false) := by
    have off {q} (h : Spot.word x q) : q.1 = false ∧ q.2 < L := by
      simp only [Spot.word, Bool.and_eq_true, Bool.not_eq_true'] at h
      exact ⟨h.1, hx _ h.2⟩
    refine mem_onMachine.2 ⟨_, rfl, fun w set => by
      simpa [(off set).1] using (off set).2, Prod.ext ?_ (funext fun w => ?_)⟩
    · refine BitVec.eq_of_getLsbD_eq fun q _ => ?_
      obtain e | ⟨k, -, e, rfl⟩ := seat_cases (L := L) (top := top) q <;> simp [getLsbD_held, e, seat]
      simpa [Spot.word] using fun _ => Bool.eq_false_iff.2 fun set => by have := hx _ set; simp [Spot.place] at this
    · by_cases seated : ∃ q, seats L N top q = w
      · exact seated.choose_spec ▸ (left_seats ..).symm
      · refine .symm ((extend_apply' (fun _ => false) _ _ seated).trans (Bool.eq_false_iff.2 fun set => seated ?_))
        exact ⟨⟨w.2, by have := off set; omega⟩, (seat_of_lt (off set).2).trans (Prod.ext (off set).1.symm rfl)⟩
  have bound x k (set : strided 0 3 (R.bits x) k) : k < L := by
    obtain ⟨i, rfl, bit⟩ := strided_iff.1 set
    have := short.lt (strided_zero_one.trans bit)
    omega
  have blank : (some ((), fun _ => false)).bind (onMachine L N 0) = some (0, fun _ => false) := by
    simpa [show held L N 0 (fun _ => false) = 0 by ext; simp [held]] using placed 0 [] (by simp)
  have input := applies_chain (F := F) pos room fits₀ tidy₀ written
  have main := compiles_chain (F := F) pos room fits₁ tidy₁ compiles
  simp only [blank, placed _ _ (bound _)] at input main
  have scope := (Plot.scoped_play (Θ := Θ) pos room
    (Plot.tidy_ofList_iff (s := []).2 ⟨fun o ho => (fits o ho).1, tidy⟩)).1
  refine InputTrial.traced (F := F) (R := R) (a := fun u : BitVec N => f r (qs.map u.getLsbD)) (place := 0)
    (read := fun x => out (read x))
    (plans := {(N, 0, 3, l.flatMap (plan L))}) (by omega)
    ⟨scopedFrom_map.2 (scopedFrom_map.2 scope), fun p _ path =>
      have ⟨_, path, e⟩ := path_map.1 path; .inr ⟨e, chain_append ▸ path⟩⟩
    (fun x => ⟨three_pos, fun q => ?_⟩) input main ⟨_, rfl, branches_chain fun o ho => (fits₁ o ho).2⟩
    (erasedBy_chain pos room fits₁ tidy₁ (Acts.fuse_forward compiles) erased fun x => placed _ _ (bound x))
    (fun t s hs k hk => ?_) (fun _ => scopedFrom_map.2 (scoped_measureAll fun q => (inside q).1))
    (all_map.2 (clears_measureAll.mono fun _ _ _ => trivial)) (all_map.2 clears_measureAll)
    (all_map.2 (all_measureAll.mono fun p x h q hq => ?_))
    (close_map .. ▸ (acts_measureAll inside).map _) (fun y t s hs => ?_) records φ
  · simpa [getLsbD_held, seat, Spot.word, strided_iff] using fun k e set =>
      (bound x q (strided_iff.2 ⟨k, by omega, by simpa using set⟩)).trans_le (by omega)
  · obtain ⟨u, hu, -, rfl⟩ := mem_onMachine.1 hs
    have : k < c := by simpa using short.2 t.1 k hk
    rw [← stays t _ hu k hk]
    simp [held, seat_of_lt (show 3 * k < L by omega), show 3 * k < N by omega]
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ((inside q).2 hq)
    obtain ⟨len, rfl⟩ := h
    exact ⟨x[i]'(len ▸ hi), List.mem_map.2
      ⟨(qs[i], x[i]'(len ▸ hi)), List.mem_iff_getElem.2 ⟨i, by simp [len, hi], List.getElem_zip⟩, rfl⟩⟩
  obtain ⟨u, hu, -, rfl⟩ := mem_onMachine.1 hs
  have weight (u v : BitVec N) : (single u u (1 : ℂ) * single v v 1 * (single u u (1 : ℂ))ᴴ).trace =
      if v = u then 1 else 0 := by
    obtain rfl | ne := eq_or_ne v u
    exacts [by simp [single_mul_single_same], by simp [ne, single_mul_single_of_ne _ _ _ _ ne.symm]]
  simp only [weight, Finset.sum_ite_eq, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [spells, ← reads t _ hu, Stream.outs, List.map_map]
  congr 3
  refine List.map_congr_left fun k hk => ?_
  have := List.mem_range.1 hk
  simp [held, seat_of_lt (show 3 * k < L by omega), show 3 * k < N by omega]

section
variable {t : Plot} (pos : 0 < L) (room : 2 * L ≤ N) (tidy : t.Tidy b L 0) {qs : List ℕ} {r : List Bool → α}
  {f : α → List Bool → β}
include pos room tidy

/-- The last state and what is measured have the law of the plot. -/
theorem Plot.acts_run (inside : ∀ q, q ∈ qs ↔ q < N) :
    ∃ (ι : Type) (_ : Fintype ι) (c : ι → ℂ) (s : ι → List Bool) (y : ι → ℕ → Bool),
      Comp.Acts 0 (close F (withQubits N (((t.play Θ L).map r).bind fun x => (measureAll Θ qs).map (f x))))
        (fun i => c i • 1) (fun i => f (r (s i)) (qs.map (y i))) ∧
      ∀ g : List Bool → (ℕ → Bool) → ℝ≥0∞, ∑ i, .ofReal (‖c i‖ ^ 2) * g (s i) (fun q => decide (q < L) && y i q) =
        t.mean (fun s y => g s fun q => decide (q < L) && y (false, q)) (.ket fun _ => false) := by
  have room' : 2 * L ≤ 0 + N := by omega
  have run := ((Plot.acts_play (F := F) pos room' tidy).map r).bind
    (f := fun x => (close F (measureAll Θ qs)).map (f x))
    fun w => (acts_measureAll (N := 0 + N) (by simpa using inside)).map _
  refine ⟨Σ _ : t.Way, BitVec (0 + N), inferInstance, fun i => Obeyed.kraus L (0 + N) (t.moves i.1) i.2 0, fun i =>
    t.last i.1,
    fun i => i.2.getLsbD, ?_, fun g => ?_⟩
  · rw [close_withQubits, close_bind, close_map]
    simp only [close_map]
    refine run.withQubits (z := fun i => i.2.setWidth N) fun i => Matrix.ext fun x y => ?_
    have same : glue y (i.2.setWidth N) = i.2 := BitVec.eq_of_getLsbD_eq fun q lt => by simp [getLsbD_glue]; omega
    have blank : glue y 0#N = 0 := BitVec.eq_of_getLsbD_eq fun q lt => by simp [getLsbD_glue]
    rw [Matrix.mul_smul, Matrix.mul_one, mul_funMatrix_apply, Matrix.smul_apply, funMatrix_apply, same, blank]
    by_cases x = i.2 <;> simp [mul_apply, single_apply, eq_comm (a := i.2), *]
  · rw [← Plot.sum_kraus pos room' tidy rfl g, Fintype.sum_sigma]

/-- A path on new qubits is a way through the plot and the measurement. -/
theorem Plot.exists_events (pos' : 0 < N) (inside : ∀ q ∈ qs, q < N) {φ : Θ.Hom (Rec ar)} {ρ}
    (hρ : IsPlacement 0 top ρ) {p x} (path : (rename ρ (mapNames φ (withQubits N (((t.play Θ L).map r).bind fun x =>
      (measureAll Θ qs).map (f x))))).Path p x) : ∃ w last l, (∀ m ∈ t.moves w, m.Real) ∧ x = f (r (t.last w)) l ∧
        QAct.Cleared top last ∧ eventsOf top p =
          (.fresh top N :: (Obeyed.acts L (t.moves w)).map (QAct.shift top) ++ last ++ [QAct.free N]).map .act := by
  have first : Scoped N ((t.play Θ L).map r) := scopedFrom_map.2 (Plot.scoped_play (Θ := Θ) pos room tidy).1
  have second x : Scoped N ((measureAll Θ qs).map (f x)) := scopedFrom_map.2 (scoped_measureAll inside)
  obtain ⟨_, whole, seen, -⟩ := path_withQubits pos' (first.bind second) hρ path
  obtain ⟨p₁, _, p₂, played, measured, rfl⟩ := path_bind.1 whole
  obtain ⟨_, inner, rfl⟩ := path_map.1 played
  obtain ⟨l, read, rfl⟩ := path_map.1 measured
  obtain ⟨w, rfl, real, along⟩ := Plot.exists_way inner N
  refine ⟨w, _, l, real, rfl, (clears_measureAll.path read).along (top := top + N) top, ?_⟩
  rw [seen, along_shift (first.bind second) whole, along, along_shift (second _) measured]
  simp

end

end QL
