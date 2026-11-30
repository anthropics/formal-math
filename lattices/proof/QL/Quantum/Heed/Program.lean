/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.Heed.Law
public import QL.Quantum.Built.OneCircuit.Branch
public import QL.Quantum.Stream.Term.Timed
public import QLStatement.Base.Tie.Circuit.Clocked
import QL.Quantum.Ops.Placed

/-! # A given program is executed: the interpreter orders the operations and is told the outcomes -/

public section

namespace QL.Deferred

open Crypto ProgramTable Gates

/-! ## The orders -/

section
variable {S : Type} {N k : ℕ} {op : S → Option (Order Crypto.Gate)} {next : S → Bool → S}

/-- The outcomes of the measurements. -/
private def found (l : List (Order Crypto.Gate × Bool)) : List Bool := (l.filter (·.1.isRight)).map (·.2)

/-- The outcomes determine the orders and the state that is reached. -/
private theorem Orders.unique {s l l' t t'} (h : Orders N op next k s l t) (h' : Orders N op next k s l' t')
    (agree : found l <+: found l' ∨ found l' <+: found l) : l = l' ∧ t = t' := by
  induction h generalizing l' with
  | done => cases h'; exact ⟨rfl, rfl⟩
  | idle e _ ih =>
    obtain _ | ⟨_, h'⟩ | ⟨e', _⟩ | ⟨e', _⟩ := h'
    · exact ih h' agree
    all_goals cases e.symm.trans e'
  | gate e _ ih =>
    obtain _ | ⟨e', _⟩ | ⟨e', h'⟩ | ⟨e', _⟩ := h' <;> cases e.symm.trans e'
    exact (ih h' agree).imp_left (congrArg _)
  | read e _ ih =>
    obtain _ | ⟨e', _⟩ | ⟨e', _⟩ | ⟨e', h'⟩ := h' <;> cases e.symm.trans e'
    obtain ⟨rfl, rest⟩ | ⟨rfl, rest⟩ := agree.imp List.cons_prefix_cons.1 List.cons_prefix_cons.1
    exacts [(ih h' (.inl rest)).imp_left (congrArg _), (ih h' (.inr rest)).imp_left (congrArg _)]

/-- An invariant of the steps holds at the end. -/
private theorem Orders.keeps {I : ℕ → S → Prop} {j s l t} (h : Orders N op next k s l t)
    (step : ∀ j' < j + k, ∀ s b, I j' s → I (j' + 1) (next s b)) (first : I j s) : I (j + k) t := by
  induction h generalizing j with
  | done => exact first
  | idle _ _ ih | gate _ _ ih | read _ _ ih =>
    exact Nat.add_right_comm j 1 _ ▸ ih (fun j' lt => step j' (by omega)) (step j (by omega) _ _ first)

variable {σ : Type} {D : Driver Crypto.Gate σ}

/-- The orders on cells are the operations of the acts. -/
private theorem Drives.orders {s top l s'} (h : Drives D k s top l s') {cells : List (Option ℕ)}
    (room : cells.length + 3 * k ≤ N) : ∃ orders t, Orders N D.cellOrder D.cellNext k ⟨s, top, cells⟩ orders t ∧
      orders.map (Prod.map Order.operation id) = operations top cells l ∧ found orders = outcomes l ∧ t.state = s' := by
  induction h generalizing cells with
  | stop => exact ⟨[], _, .done, rfl, rfl, rfl⟩
  | idle act _ ih =>
    obtain ⟨orders, t, run, rest⟩ := ih (cells := cells) (by omega)
    exact ⟨orders, t, .idle (by simp [Driver.cellOrder, Driver.order, act])
      (by simpa [Driver.cellNext, Driver.housed, Driver.order, act] using run), rest⟩
  | beyond act above _ ih =>
    obtain ⟨orders, t, run, rest⟩ := ih (cells := cells) (by omega)
    exact ⟨orders, t, .idle (by simp [Driver.cellOrder, Driver.order, act, above])
      (by simpa [Driver.cellNext, Driver.housed, Driver.order, act, above.not_gt] using run), rest⟩
  | @gate k s top l s' g qs act length distinct below _ ih =>
    obtain ⟨placed, moved⟩ := Driver.cell_gate (cells := cells) act length distinct below
    have left : (house cells qs).length + 3 * k ≤ N := by
      have := length_house (cells := cells) (qs := qs)
      have := arity_gate_le g
      omega
    obtain ⟨orders, t, run, same, rest⟩ := ih left
    have valid := fits_house length distinct (le_of_add_le_left left)
    exact ⟨_, t, .gate ((congrArg _ placed).trans (Option.filter_some_pos (decide_eq_true valid))) (moved ▸ run),
      congrArg (List.cons _) same, rest⟩
  | @read k s top l s' q b act below _ ih =>
    obtain ⟨placed, moved⟩ := Driver.cell_read (cells := cells) act below
    have left : (house cells [q]).length + 3 * k ≤ N := by
      have : (house cells [q]).length ≤ cells.length + 1 := length_house
      omega
    obtain ⟨orders, t, run, same, reads, rest⟩ := ih left
    have valid := (idxOf_house_lt (List.mem_singleton_self q)).trans_le (le_of_add_le_left left)
    exact ⟨_, t, .read ((congrArg _ placed).trans (Option.filter_some_pos (decide_eq_true valid))) (moved b ▸ run),
      congrArg (List.cons _) same, congrArg (List.cons b) reads, rest⟩
  | fresh act _ ih | free act _ ih =>
    refine (ih ?_).imp fun _ => .imp fun _ => .imp_left fun run =>
      .idle (by simp [Driver.cellOrder, Driver.order, act]) (by simpa only [Driver.cellNext, act] using run)
    simpa using le_trans (by omega) room

end

/-- The outcomes determine the answer. -/
private theorem Timed.unique {A : Prog Empty Empty} {ps input T m l l' past past'} {y y' : Option (BitVec m)}
    (h : Timed A ps input T l past y) (h' : Timed A ps input T l' past' y') (begins : l <+: l') : y = y' := by
  obtain ⟨_, _, rfl, drives, rfl⟩ := h.drives
  obtain ⟨_, _, rfl, drives', rfl⟩ := h'.drives
  obtain ⟨orders, t, run, same, -, rfl⟩ := drives.orders (cells := []) (N := 3 * T) (by simp)
  obtain ⟨orders', t', run', same', -, rfl⟩ := drives'.orders (cells := []) (N := 3 * T) (by simp)
  have reads (l : List (Order Crypto.Gate × Bool)) :
      found l = ((l.map (Prod.map Order.operation id)).filter (·.1.isRight)).map (·.2) := by
    rw [found, List.filter_map, List.map_map]
    exact congrArg₂ _ rfl (List.filter_congr fun ⟨o, _⟩ _ => by cases o <;> rfl)
  rw [(run.unique run' (.inl (by rw [reads, reads, same, same']; exact (begins.filter _).map _))).2]

/-- CONSISTENCY of `RunQuery.Takes`: the operations with their outcomes determine the number of steps. -/
theorem _root_.QL.RunQuery.Takes.unique {q : RunQuery} {A ops past past' y y' j j'} (h : q.Takes A ops past y j)
    (h' : q.Takes A ops past' y' j') : j = j' := by
  have le {past past' y y' j j'} (h : q.Takes A ops past y j) (h' : q.Takes A ops past' y' j') : j' ≤ j :=
    not_lt.1 fun lt => have ⟨_, _, begins, cut⟩ := h'.2 j lt; nomatch cut.unique h.1 begins
  exact le_antisymm (le h' h) (le h h')

/-! ## The steps take polynomial time -/

section
variable {Γ : Ctx} {N k : Γ.ι → ℕ}

private theorem poly_given {o : Γ.ι → Order Crypto.Gate} (ho : Poly Γ o) : Poly Γ fun i => (o i).given :=
  (Poly.sum_elim ho (Poly.order_gate Poly.var.fst (Poly.var.snd.list_map ((Poly.const false).mk .var)))
    (Poly.order_read ((Poly.const false).mk .var))).congr fun i => by
    cases o i <;> rfl

private theorem near_steer {S : Type} {N : ℕ} {op next} {x : ℕ × S} : (((steer N op next).step x).1.Fits N ∧
    ((steer N op next).step x).1.Near N 0) ∧ ((steer N op next).step x).1.taken 0 = 0 := by
  have idle : (QL.Order.idle.Fits N ∧ QL.Order.idle.Near N 0) ∧ QL.Order.idle.taken 0 = 0 :=
    ⟨⟨QL.Order.fits_idle, nofun⟩, rfl⟩
  dsimp only [steer]
  split
  · exact idle
  rcases e : (op x.2).filter (·.valid N) with _ | ⟨g, l⟩ | c <;> simp only [e]
  · exact idle
  all_goals have valid := of_decide_eq_true (Option.filter_eq_some_iff.1 e).2
  · refine ⟨⟨⟨?_, List.forall_mem_map.2 fun c hc => (valid.2.2 c hc).trans N.lt_two_pow_self⟩,
      List.forall_mem_map.2 valid.2.2⟩, rfl⟩
    rintro _ _ ⟨⟩
    exact ⟨(List.length_map _).trans valid.1, valid.2.1.map (Prod.mk_right_injective _)⟩
  · exact ⟨⟨⟨nofun, List.forall_mem_singleton.2 (valid.trans N.lt_two_pow_self)⟩, List.forall_mem_singleton.2 valid⟩,
      rfl⟩

private theorem ends_steer {S : Type} {N : ℕ} {op next} (k : ℕ) (s : S) : (steer N op next).Ends k (k, s) := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih => exact fun z => (steer_succ z).2 ▸ ih _

private theorem prefix_padded {b : ℕ} {o : List Bool} (short : o.length ≤ b) : o <+: Stream.padded b o :=
  List.prefix_iff_getElem.2 ⟨by simpa [Stream.padded], fun i lt => by simp [Stream.padded, lt]⟩

variable {S : Type} [Enc S] [Enc.Injective S] {op : Γ.ι → S → Option (Order Crypto.Gate)} {next : Γ.ι → S → Bool → S}
  {out : Γ.ι → S → BinaryTree} {H : Γ.ι → ℕ → S → Prop} {s : Γ.ι → S}

/-- One program carries out the orders of the controls and reports `out` at the end. -/
private theorem exists_drives_steer (un : Γ.Unary) (input : PolyT Γ Γ.inp) (hN : PolyU Γ N) (hk : PolyU Γ k)
    (quick : Driver.Quick Γ k op next H) (hs : Poly Γ s) (start : ∀ i, H i 0 (s i))
    (hout : Poly (Γ.ext (fun _ => S) fun i s => ∃ j ≤ k i, H i j s) fun p => out p.1 p.2.1) :
    ∃ (J : Γ.ι → Stream) (tell : Γ.ι → ℕ × S → List Bool), PolyT Γ (fun i => (J i).raw) ∧ ∀ i, N i ≤ (J i).b ∧
      (∀ l t, Orders (N i) (op i) (next i) (k i) (s i) l t →
        true :: (out i t).prefixCode <+: Stream.padded (J i).b (tell i (0, t))) ∧
      (steer (N i) (op i) (next i)).Drives (J i) (tell i) (k i, s i) (k i + 1) := by
  let I i (x : ℕ × S) : Prop := ∃ j, j + x.1 ≤ k i ∧ H i j x.2
  have reached {i x} (h : I i x) : ∃ j ≤ k i, H i j x.2 := h.imp fun _ => .imp_left fun _ => by omega
  have parts {Δ : Ctx} {φ} (le : Δ.Le Γ φ) {x : Δ.ι → ℕ × S} (hx : Poly Δ x) (inv : ∀ p, I (φ p) (x p)) :
      Poly Δ (fun p => op (φ p) (x p).2) ∧ Poly Δ (fun p => out (φ p) (x p).2) ∧
        ∀ {b}, Poly Δ b → Poly Δ fun p => next (φ p) (x p).2 (b p) :=
    have state := hx.snd.resize_small (quick.small.le le) fun p => reached (inv p)
    ⟨quick.action.feed (f := op) le state fun p => reached (inv p),
      hout.feed (f := out) le state fun p => reached (inv p), fun hb =>
      quick.next.feed (f := fun i (y : S × Bool) => next i y.1 y.2) le (state.mk hb) fun p => reached (inv p)⟩
  refine (Steer.exists_drives (D := fun i => steer (N i) (op i) (next i)) (I := I) (x := fun i => (k i, s i)) (M := k)
    (report := fun i x => if x.1 = 0 then out i x.2 else .nil) un input hN.bd (by poly)
    (((Small.nat_le hk.toPoly).prod quick.small).mono fun i x h => ⟨have ⟨_, le, _⟩ := h; by omega, reached h⟩)
    ?step ?told ?report (fun i => ⟨0, by simp, start i⟩) ?keeps (fun _ _ _ => near_steer)
    fun i => ends_steer (k i) (s i)).imp
    fun J => .imp fun tell => .imp_right fun drives i => ⟨(drives i).1, fun l t run => ?last, (drives i).2.2.2⟩
  case step =>
    obtain ⟨order, -, moved⟩ := parts (Δ := Γ.ext _ I) Ctx.Le.refl.ext Poly.var (·.2.2)
    have skip := moved (.const false)
    have chosen := poly_valid (Γ := Γ.ext _ I) ((polyU_arity fun _ => rfl).call .var) hN.weaken order
    have given := poly_given (Γ := (Γ.ext _ I).ext (fun _ => Order Crypto.Gate) fun p o =>
      (op p.1 p.2.1.2).filter (·.valid (N p.1)) = some o) .var
    poly [steer]
  case told =>
    have moved := (parts (Δ := Γ.ext _ fun i (y : _ × Bool) => I i y.1) Ctx.Le.refl.ext Poly.var.fst (·.2.2)).2.2
      Poly.var.snd
    poly [steer]
  case report =>
    have reported := (parts (Δ := Γ.ext _ I) Ctx.Le.refl.ext Poly.var (·.2.2)).2.1
    poly
  case keeps =>
    rintro i ⟨_ | left, t⟩ ⟨j, le, inv⟩
    · exact ⟨⟨j, le, inv⟩, fun _ => ⟨j, le, inv⟩⟩
    have moved z : I i (left, next i t z) := ⟨j + 1, by dsimp only at *; omega, quick.step i j (by omega) _ z inv⟩
    refine ⟨?_, fun z => (steer_succ z).2 ▸ moved _⟩
    simp only [steer, Nat.succ_ne_zero, ite_false]
    obtain _ | _ | _ := Option.filter _ (op i t)
    exacts [moved _, moved _, ⟨j, show j + left ≤ _ by dsimp only at le; omega, inv⟩]
  case last =>
    have last := run.keeps (I := H i) (j := 0) (by simpa using quick.step i) (start i)
    exact ((drives i).2.1 (0, t)).trans (prefix_padded ((drives i).2.2.1 _ ⟨_, by simp, last⟩))

end

end QL.Deferred

namespace QL.RunQuery

open Crypto Deferred ProgramTable

variable (q : RunQuery) (A : Prog Empty Empty)

/-- The interpreter with the number of steps that are left, and the list of its states. -/
abbrev Log : Type := (Config × ℕ) × List (Config × ℕ)

/-- The interpreter of `A`, which writes its states down. -/
@[expose] noncomputable def control : Driver Crypto.Gate Log :=
  (interpreter (table nofun A).1 (q.ps.sum + q.T * 128)).logged fun _ _ => true

/-- The beginning: the text and what is told are paid for; there are no qubits. -/
@[expose] noncomputable def start : Held Log :=
  let s := (Config.start (table nofun A).2 q.ps q.input, q.T - (A.length + (q.ps.map Prog.wt).sum))
  ⟨(s, [s]), 0, []⟩

/-- The answer, with the number of steps, and the states. -/
@[expose] noncomputable def report (h : Held Log) : Option (BitVec q.m × ℕ) × List Snapshot :=
  ((Deferred.answer (table nofun A).1 (A.length + (q.ps.map Prog.wt).sum) q.T q.m h.state.1.1).map
    (·, q.T - h.state.1.2), h.state.2.map (·.1.snapshot))

/-- The orders on `3 T` cells in `T` steps, and the state that is reached. -/
abbrev Orders : List (Deferred.Order Crypto.Gate × Bool) → Held Log → Prop :=
  Deferred.Orders (3 * q.T) (q.control A).cellOrder (q.control A).cellNext q.T (q.start A)

variable {q A} in
/-- The orders are the operations of a branch of `A`, with its answer, its steps and its states. -/
theorem Orders.timed {l h} (run : q.Orders A l h) : ∃ past,
    Deferred.Timed A q.ps q.input q.T (l.map (Prod.map Order.operation id)) past ((q.report A h).1.map (·.1)) ∧
      (∀ z ∈ (q.report A h).1, q.Takes A (l.map (Prod.map Order.operation id)) past z.1 z.2) ∧
      past (l.map (Prod.map Order.operation id)).length (q.report A h).2 := by
  obtain ⟨acts, past, p, agree, drives, timed, noted, takes⟩ := exists_timed A q.ps q.input q.T q.m (found l)
  obtain ⟨l', h', run', operations, outcomes, rfl⟩ := drives.orders (cells := []) (N := 3 * q.T) (by simp)
  obtain ⟨rfl, rfl⟩ := Deferred.Orders.unique run' run (outcomes ▸ agree)
  rw [operations]
  refine ⟨past, by simpa [report, Function.comp_def] using! timed, fun z reported => ?_, noted⟩
  obtain ⟨y, ended, rfl⟩ := Option.map_eq_some_iff.1 reported
  exact takes y ended

/-- The answer has the law of the output and of the number of steps. -/
theorem isLaw_walk {f : Held Log → Option (BitVec q.m × ℕ)} (answer : ∀ l h, q.Orders A l h → f h = (q.report A h).1) :
    q.IsLaw A ((walkLaw (3 * q.T) (q.control A).cellOrder (q.control A).cellNext q.T (q.start A)).map f) := by
  classical
  intro y j
  have indicator := (walkLaw (3 * q.T) (q.control A).cellOrder (q.control A).cellNext q.T (q.start A)).tsum_map_mul f
    fun o => if ∃ i ≤ j, o = some (y, i) then 1 else 0
  rw [tsum_walkLaw] at indicator
  rw [PMF.toOuterMeasure_apply]
  simp only [Set.indicator_apply, Set.mem_ofPred_eq, mul_boole] at indicator ⊢
  rw [indicator, ← weight_answer_within (M := q.ps.sum + q.T * 128) le_add_self,
    ← Driver.weight_logged (keep := fun _ _ => true) (s := (_, [_])),
    ← Driver.cellWeight_eq (K := 3) (by norm_num) Gates.arity_gate_le]
  refine (congrFun (walk_congr fun l h run => funext fun Φ => ?_) _).trans
    (ofReal_walk fun _ _ => by split <;> simp [Quantum.nsq_nonneg]).2.symm
  simp only [answer l h run, Option.mem_def, exists_eq_right, apply_ite ENNReal.ofReal]
  refine if_congr ⟨?_, fun ⟨ended, timely⟩ => ⟨_, timely, congrArg (Option.map _) ended⟩⟩ rfl ENNReal.ofReal_zero.symm
  rintro ⟨i, timely, reported⟩
  obtain ⟨_, ended, ⟨⟩⟩ := Option.map_eq_some_iff.1 reported
  exact ⟨ended, timely⟩

/-- One program executes `A` for all queries. -/
theorem exists_drives {Γ : Ctx} {q : Γ.ι → RunQuery} (un : Γ.Unary) (input : PolyT Γ Γ.inp) (hq : Poly Γ q) :
    ∃ (J : Γ.ι → Stream) (tell : Γ.ι → ℕ × Held Log → List Bool), PolyT Γ (fun i => (J i).raw) ∧
      ∀ i, 3 * (q i).T ≤ (J i).b ∧ (∀ l h, (q i).Orders A l h →
        true :: bitsOf ((q i).report A h) <+: Stream.padded (J i).b (tell i (0, h))) ∧
      (steer (3 * (q i).T) ((q i).control A).cellOrder ((q i).control A).cellNext).Drives (J i) (tell i)
        ((q i).T, (q i).start A) ((q i).T + 1) := by
  classical
  obtain ⟨L, hL, same⟩ := exists_texts (.const _ A) Γ
  replace hq :
      Poly Γ fun i => ((q i).ps.map UnaryNumber.mk, (q i).input, UnaryNumber.mk (q i).T, UnaryNumber.mk (q i).m) := hq
  have hps : Poly Γ fun i => (q i).ps := (hq.fst.list_map (PolyU.toPoly .var)).congr fun _ => map_n_map_mk _
  have sum : PolyU Γ fun i => (q i).ps.sum :=
    (hq.fst.un_sum (f := fun _ u => u.n) .var).congr fun _ => congrArg (UnaryNumber.mk ·.sum) (map_n_map_mk _)
  have given : Poly Γ fun i => (q i).input := hq.snd.fst
  have hT : PolyU Γ fun i => (q i).T := hq.snd.snd.fst
  have hm : PolyU Γ fun i => (q i).m := hq.snd.snd.snd
  have room : PolyU Γ fun i => (q i).ps.sum + (q i).T * 128 := by poly
  have paid : Poly Γ fun i => (L i).2 + ((q i).ps.map Prog.wt).sum :=
    hL.snd.nat_add (hps.list_map (poly_wt .var)).nat_list_sum
  have begin : Poly Γ fun i => Config.start (L i).1.2 (q i).ps (q i).input := by poly
  have fast := (fast_interpreter hL.fst.fst room.toPoly room.bd hT begin
    fun _ => Nat.add_le_add_right (peak_start ..) _).logged hT (keep := fun _ _ _ => true) (.const true)
  obtain ⟨H, quick, first, -⟩ := fast.cells (.mono (.mem (.const Enumeration.list)) fun _ g _ => Enumeration.complete g)
    ((polyU_arity fun _ => rfl).call .var) (.un_const 3) (by norm_num) (fun _ => Gates.arity_gate_le) hT (.const 0)
  let s i := (Config.start (L i).1.2 (q i).ps (q i).input, (q i).T - ((L i).2 + ((q i).ps.map Prog.wt).sum))
  have hs : Poly Γ s := begin.mk (hT.toPoly.nat_sub paid)
  have opening : Poly Γ fun i => Held.mk (s i, [s i]) 0 [] :=
    hs.share fun hs => Held.poly_of (hs.mk (hs.cons .nil)) (.const 0) .nil
  let out i (h : Held Log) := enc ((Deferred.answer (L i).1.1 ((L i).2 + ((q i).ps.map Prog.wt).sum) (q i).T (q i).m
    h.state.1.1).map (·, (q i).T - h.state.1.2), h.state.2.map (·.1.snapshot))
  have hout : Poly (Γ.ext _ fun i h => ∃ j ≤ (q i).T, H i j h) fun p => out p.1 p.2.1 := by
    refine Poly.enc ?_
    poly [Deferred.answer, Config.snapshot]
  have drives := exists_drives_steer un input ((Poly.un_const 3).un_mul hT) hT quick opening
    (fun i => first i _ ⟨⟨.refl, Nat.sub_le ..⟩, le_rfl, fun _ mem =>
      ⟨0, zero_le, List.mem_singleton.1 mem ▸ ⟨.refl, Nat.sub_le ..⟩⟩⟩) hout
  subst same
  exact drives

end QL.RunQuery
