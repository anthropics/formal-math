/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Host.Oblivious.Decode
public import QL.Quantum.Player.Jobs.Wires
public import QL.Quantum.Player.Jobs.Widen
public import QL.Host.Oblivious.Univ
public import QL.Host.Oblivious.Round

/-! # The host: a job is read from the heap, run on new wires and measured -/

public section

namespace QL.Machine

open Crypto Crypto.Lang Crypto.Comp QL.BinaryTree Matrix

variable {Ω Ξ : Type} {Θ : QSig Ω Ξ} {M n : ℕ}

/-- Statements that apply a gate to the wire marked in a row. -/
abbrev OneWire (Θ : QSig Ω Ξ) (n : ℕ) := Stmt Θ [.nat n, .vec n] [] [.bits n]

/-- Statements that apply a gate `xor`: wires read and written, program, fuel, number of wires read, heap. -/
abbrev XorStmt (Θ : QSig Ω Ξ) (M n : ℕ) := Stmt Θ [Rows n, Rows n, .nat n, .vec M, .vec n, .vec n, .vec M, Rows M,
  Rows M, .nat M, .nat n] [] [.bits n]

section
variable (M n : ℕ) (GH GT : OneWire Θ n) (GX : XorStmt Θ M n)

/-- The gate on one wire whose number `a` points to. -/
@[expose] proc oneGate (G : OneWire Θ n) (size M n) (in a : vec M) (in B : vec M (vec M)) (wire D : vec n) using Θ :=
  var row : vec n
  toHot M n a B row
  G row D

/-- The gate `xor` whose arguments `a` points to. -/
@[expose] proc xorAt (size M n) (in a top : vec M) (in A B : vec M (vec M)) (wire D : vec n) using Θ :=
  var q : vec M
  var c : vec M
  var t : vec M
  var fuel : vec n
  var len : vec n
  var ins : vec n (vec n)
  var outs : vec n (vec n)
  copy a q
  get A q c
  advance M B q
  get A q t
  toMask M n t B fuel
  advance M B q
  get A q t
  toMask M n t B len
  toRows M n t A B ins
  advance M B q
  toRows M n q A B outs
  GX ins outs c fuel len top A B D

/-- The gate that `p` points to. -/
@[expose] proc gateAt (size M n) (in p top : vec M) (in A B : vec M (vec M)) (wire D : vec n) using Θ :=
  var t : vec M
  var a : vec M
  var c : word := 0
  var d : word := 0
  get A p t
  get B p a
  test t c
  advance M B t
  test t d
  if c = 0 then oneGate M n GH a B D else
    if d = 0 then oneGate M n GT a B D else xorAt M n GX a top A B D

/-- The first `n` gates of the list that `p` points to. -/
@[expose] proc gates (size M n) (in p top : vec M) (in A B : vec M (vec M)) (wire D : vec n) using Θ :=
  var q : vec M
  copy p q
  round : for _ in range n do
    var t : vec M
    var c : word := 0
    get A q t
    test q c
    if c ≠ 0 then gateAt M n GH GT GX t top A B D
    advance M B q

/-- The gates on new wires, which are then measured. -/
@[expose]
proc sample (pos : 0 < n) (size M n) (in p top : vec M) (in A B : vec M (vec M)) (var y : vec n) (wire e : vec 0)
    using Θ :=
  fresh D : vec n do
    gates M n GH GT GX p top A B D
    measureBits y D

/-- `out :=` the answer to the job that `s` points to. -/
@[expose]
proc hostWith (pos : 0 < n) (size M n) (in s : vec M) (var out : vec M) (var .. Mem M) (wire e : vec 0) using Θ :=
  var t : vec M
  var y : vec n
  var mask : vec n
  get B s t
  sample M n GH GT GX pos t top A B y e
  get A s t
  toMask M n t B mask
  pushBits M n mask y out

end

/-! ## What the gates do -/

section Laws

variable {F : Θ.QOracle} {g : Heap} {m : Mem.Val M} {p : Fin M → Word} {GH GT G : OneWire Θ n} {GX : XorStmt Θ M n}

/-- The three statements apply their gates, the programs being on the heap `m`. -/
structure Applies (F : Θ.QOracle) (GH GT : OneWire Θ n) (GX : XorStmt Θ M n) (m : Mem.Val M) (g : Heap) : Prop where
  h : ∀ i, AppliesOn F [.bits n] (⟦GH⟧ ((), hot (some i), ()) ()) (onReg (Gate.h i).op) ()
  t : ∀ i, AppliesOn F [.bits n] (⟦GT⟧ ((), hot (some i), ()) ()) (onReg (Gate.t i).op) ()
  xor : ∀ p c fuel ins outs, g.Pts p c → (Gate.xor c fuel ins outs).WF → (Gate.xor c fuel ins outs).Fits n →
    AppliesOn F [.bits n] (⟦GX⟧ (rowsOf ins, rowsOf outs, (), p, mask n fuel, mask n ins.length, m.top, m.A, m.B,
      (), (), ()) ()) (onReg (Gate.xor c fuel ins outs).op) ()

theorem un_list (l : List BinaryTree) : (list l).un = l.length := by induction l <;> simp [un, *]

private theorem hd_iterate_list (l : List BinaryTree) (j : ℕ) : (tl^[j] (list l)).hd = l.getD j .nil := by
  induction l generalizing j with
  | nil =>
    rw [list_nil, Function.iterate_fixed tl_nil]
    rfl
  | cons a l ih =>
    cases j
    · rfl
    · exact ih _

private theorem Good.toRows_list (h : Good m g) {l : List (Fin n)}
    (hp : g.Pts p (list (l.map fun i : Fin n => ofUnary i))) (y) :
    ⟦Machine.toRows (Θ := Θ) M n⟧ { p, A := m.A, B := m.B } { y } = .done { y := rowsOf l } := by
  rw [h.toRows hp]
  congr 2
  funext j i
  simp only [un_list, hd_iterate_list, rowsOf, hot, List.length_map]
  congr 1
  by_cases hj : j < l.length <;> simp [hj, Fin.ext_iff, eq_comm]

theorem Good.oneGate (h : Good m g) {i : Fin n} (hp : g.Pts p (ofUnary i)) {U}
    (hG : AppliesOn F [.bits n] (⟦G⟧ ((), hot (some i), ()) ()) U ()) :
    AppliesOn F [.bits n] (⟦oneGate M n G⟧ { a := p, B := m.B } ()) U () := by
  have row_eq : (fun j : Fin n => (bitW (j = (ofUnary i).un) : Word)) = hot (some i) := by
    funext j
    simp [hot, Fin.ext_iff, eq_comm]
  run_proc [Machine.oneGate, h.toHot hp, row_eq]
  exact hG.map _

theorem Good.xorAt (h : Good m g) (H : Applies F GH GT GX m g) {c fuel} {ins outs : List (Fin n)}
    (hp : g.Pts p (Gate.xor c fuel ins outs).raw.tl) (wf : (Gate.xor c fuel ins outs).WF)
    (fits : (Gate.xor c fuel ins outs).Fits n) : AppliesOn F [.bits n]
      (⟦xorAt M n GX⟧ { a := p, top := m.top, A := m.A, B := m.B } ()) (onReg (Gate.xor c fuel ins outs).op) () := by
  have args_eq : (Gate.xor c fuel ins outs).raw.tl = c ⫶ ofUnary fuel ⫶ list (ins.map fun i : Fin n => ofUnary i) ⫶
      list (outs.map fun i : Fin n => ofUnary i) := by simp [Gate.raw]
  rw [args_eq] at hp
  obtain ⟨_, _, get_code, code, -⟩ := h.get (Θ := Θ) hp
  obtain ⟨_, to_fuel, at_fuel⟩ := h.advance (Θ := Θ) hp
  obtain ⟨_, _, get_fuel, hfuel, -⟩ := h.get (Θ := Θ) at_fuel
  obtain ⟨_, to_ins, at_ins⟩ := h.advance (Θ := Θ) at_fuel
  obtain ⟨_, _, get_ins, hins, -⟩ := h.get (Θ := Θ) at_ins
  obtain ⟨_, to_outs, houts⟩ := h.advance (Θ := Θ) at_ins
  run_proc [Machine.xorAt, (forall_and.1 get_code).1, (forall_and.1 get_fuel).1, (forall_and.1 get_ins).1, to_fuel,
    to_ins, to_outs, h.toMask hfuel, h.toMask hins, h.toRows_list hins, h.toRows_list houts, hd_cons, tl_cons,
      un_ofUnary,
    un_list, List.length_map]
  exact (H.xor _ c fuel ins outs code wf fits).map _

theorem Good.gateAt (h : Good m g) (H : Applies F GH GT GX m g) {γ : Gate (Fin n)} (hp : g.Pts p γ.raw) (wf : γ.WF)
    (fits : γ.Fits n) : AppliesOn F [.bits n]
      (⟦gateAt M n GH GT GX⟧ { p, top := m.top, A := m.A, B := m.B } ()) (onReg γ.op) () := by
  obtain ⟨t, a, gets, kind, args⟩ := h.get (Θ := Θ) hp
  obtain ⟨get_kind, get_args⟩ := forall_and.1 gets
  obtain ⟨_, advances, kind_pred⟩ := h.advance (Θ := Θ) kind
  cases γ <;> run_proc [Machine.gateAt, get_kind, get_args, advances, h.test kind, h.test kind_pred, Gate.raw, hd_cons,
    ofUnary_zero, ofUnary_succ, tl_cons, tl_nil, allOnes_ne_zero, ite_true, ite_false, reduceCtorEq]
  · exact (h.oneGate args (H.h _)).map _
  · exact (h.oneGate args (H.t _)).map _
  · exact (h.xorAt H args wf fits).map _
  · exact (Gate.not_wf_ext wf).elim
  · rw [Gate.op, ← Gate.flip_allCode wf.1]
    exact (h.xorAt H args ⟨List.nodup_singleton _, List.disjoint_singleton.2 wf.2.2⟩
      ⟨fits, wf.1.trans (le_trans (by decide) fits), le_trans (by simp) fits⟩).map _

/-- A loop whose rounds apply operators applies their product. -/
private theorem appliesOn_forM {σ : Type} {Q : List Shape} {f : Fin n → σ → Comp Θ σ} (s : ℕ → σ) (W : ℕ → Operator Q)
    (start : W 0 = 1) (h : ∀ i : Fin n, ∃ U, AppliesOn F Q (f i (s i)) U (s (i + 1)) ∧ W (i + 1) = U * W i) :
    AppliesOn F Q (forM f (s 0)) (W n) (s n) := by
  induction n with
  | zero => exact start ▸ ActsOn.done _
  | succ n ih =>
    obtain ⟨U, hU, product⟩ := h (.last n)
    rw [forM_succ_last, show W (n + 1) = U * W n from product]
    exact (ih fun i => h i.castSucc).bind hU

/-- Round `i` of `gates` applies gate number `i` of the list, if there is one. -/
theorem Good.gates_round (h : Good m g) (H : Applies F GH GT GX m g) {l : List (Gate (Fin n))}
    (wf : ∀ γ ∈ l, γ.WF ∧ γ.Fits n) {i : ℕ} {q q' : Fin M → Word} (hq : g.Pts q (tl^[i] (list (l.map Gate.raw))))
    (advances : ⟦Machine.advance (Θ := Θ) M⟧ { B := m.B } { p := q } = .done { p := q' }) :
    AppliesOn F [.bits n] (⟦gates.round M n GH GT GX⟧ (m.top, m.A, m.B, (), (), ()) (q, ()))
      (onReg (gatesOp l[i]?.toList)) (q', ()) := by
  obtain ⟨t, _, gets, ht, -⟩ := h.get (Θ := Θ) hq
  obtain ⟨gets, -⟩ := forall_and.1 gets
  obtain past | inside := le_or_gt l.length i
  · run_proc [Machine.gates.round, gets, h.test hq, advances, iterate_tl_eq_nil, un_list, List.length_map, past,
      ite_true, not_true, ite_false]
    simpa [past, gatesOp, wordProd] using ActsOn.done _
  · rw [hd_iterate_list, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem inside] at ht
    obtain ⟨gate_wf, gate_fits⟩ := wf _ (List.getElem_mem inside)
    run_proc [Machine.gates.round, gets, h.test hq, advances, iterate_tl_eq_nil, un_list, List.length_map,
      inside.not_ge, ite_false, allOnes_ne_zero, not_false_eq_true, ite_true]
    simpa [inside, gatesOp, wordProd] using (h.gateAt H ht gate_wf gate_fits).map _

theorem Good.gates (h : Good m g) (H : Applies F GH GT GX m g) {l : List (Gate (Fin n))}
    (hp : g.Pts p (list (l.map Gate.raw))) (hl : l.length ≤ n) (wf : ∀ γ ∈ l, γ.WF ∧ γ.Fits n) : AppliesOn F [.bits n]
      (⟦gates M n GH GT GX⟧ { p, top := m.top, A := m.A, B := m.B } ()) (onReg (gatesOp l)) () := by
  obtain ⟨q, rfl, hq⟩ := h.walk (Θ := Θ) hp
  run_proc [Machine.gates]
  rw [← List.take_of_length_le hl]
  refine ActsOn.map (appliesOn_forM (fun i => (q i, ())) (fun i => onReg (gatesOp (l.take i)))
    (by simp [gatesOp, wordProd]) fun i => ?_) _
  have product : gatesOp (l.take (i + 1)) = gatesOp l[i.1]?.toList * gatesOp (l.take i) := by
    simp [List.take_add_one, gatesOp, wordProd]
  have applies := h.gates_round H wf (hq i).1 (hq i).2
  exact ⟨_, applies.map _, by rw [product, onReg, Lens.lift_mul]⟩

end Laws

/-! ## The whole job -/

section Whole

variable {F : Θ.QOracle} {g : Heap} {m : Mem.Val M} {p s : Fin M → Word} {GH GT : OneWire Θ n} {GX : XorStmt Θ M n}
  {pos : 0 < n} {v : BinaryTree}

/-- New wires, an operator on them and the outcome `z`: the amplitude of `z`, nothing else. -/
private theorem measure_alloc (L L' : Lens (Basis [.bits n, .bits 0]) (Basis [.bits n]))
    (get : ∀ q, L.get q = (q.1, ())) (put : ∀ q y, L.put q y = (y.1, q.2)) (get' : ∀ q, L'.get q = (q.1, ()))
    (put' : ∀ q y, L'.put q y = (y.1, q.2)) (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (z : Fin n → Bool) :
    L.lift (onReg (single z z 1)) * L'.lift (onReg U) * (Shape.bits n).alloc [.bits 0] =
      funMatrix (fun q => (z, q)) * ((U *ᵥ Ket.ket fun _ => false) z • (1 : Operator [.bits 0])) := by
  refine ext_of_mulVec_single fun ⟨y, ⟨⟩⟩ => funext fun ⟨a, x, ⟨⟩⟩ => ?_
  simp only [← mulVec_mulVec, funMatrix_mulVec_single, Lens.lift_mulVec, smul_mulVec, one_mulVec, mulVec_smul, get,
    put, get', put', Basis.head_get, Basis.head_put]
  by_cases a = z <;> by_cases x = y <;>
    simp [mulVec, dotProduct, single_apply, Pi.single_apply, Basis.cons_eq_iff, eq_comm (a := z), *]

theorem Good.sample (h : Good m g) (H : Applies F GH GT GX m g) {l : List (Gate (Fin n))}
    (hp : g.Pts p (list (l.map Gate.raw))) (hl : l.length ≤ n) (wf : ∀ γ ∈ l, γ.WF ∧ γ.Fits n) (y) :
    ActsOn F [.bits 0] (⟦sample M n GH GT GX pos⟧ { p, top := m.top, A := m.A, B := m.B } { y })
      (fun z => (gatesOp l *ᵥ Ket.ket fun _ => false) z • 1) fun z : Fin n → Bool => (fun i => bitW (z i), ()) := by
  refine .withFresh (z := fun z => z)
    (AppliesOn.bind (ActsOn.invoke (h.gates H hp hl wf)) (ActsOn.invoke (actsOn_measureBits _ _))) ?_
  exact measure_alloc _ _ (fun _ => rfl) (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl) _

/-- The host is `sample`, then a function `φ` of the words measured. -/
theorem Good.hostWith (h : Good m g) (hs : g.Pts s v) (room : g.top + n ≤ M) (out : Fin M → Word) :
    ∃ p, ∃ φ : (Fin n → Word) × Unit → (Fin M → Word) × Mem.Val M, g.Pts p v.tl ∧
      ⟦hostWith M n GH GT GX pos⟧ { s } (out, m) = (⟦Machine.sample M n GH GT GX pos⟧
        { p, top := m.top, A := m.A, B := m.B } { y := fun _ => (0 : Word) }).map φ ∧
      ∀ y, ∃ g', Good (φ y).2 g' ∧ g.Ext (n + 1) g' ∧
        g'.Pts (φ y).1 (bits ((List.ofFn fun j => decide (y.1 j ≠ 0)).take v.hd.un)) := by
  obtain ⟨a, b, gets, ha, hb⟩ := h.get (Θ := Θ) hs
  obtain ⟨get_wires, get_gates⟩ := forall_and.1 gets
  choose o m' g' pushes rest using fun x => h.pushBits (Θ := Θ) (mask n v.hd.un) x room out
  refine ⟨b, fun y => (o y.1, m' y.1), hb, ?_, fun y => ⟨g' y.1, filter_mask y.1 _ ▸ rest y.1⟩⟩
  have masks (y) : _ = _ := h.toMask (Θ := Θ) (n := n) ha y
  clear rest h
  unpack m
  simp only [Mem.Val.top, Mem.Val.A, Mem.Val.B] at *
  run_proc [Machine.hostWith, get_wires, get_gates, masks, pushes]

end Whole

/-! ## The host with the universal circuit -/

/-- The rows that the host needs free; it takes no more. -/
@[expose] def hostRows (B : ℕ) : ℕ := 72 * B + 75

/-- The circuit for `Gate.xor`. -/
@[expose] def gateX (M n : ℕ) (pos : 0 < n) : XorStmt Θ M n := (xorGate pos (univCirc Θ M n pos)).toStmt

theorem code_gateX (M n M' n' : ℕ) (pos pos') : (gateX (Θ := Θ) M n pos).code = (gateX (Θ := Θ) M' n' pos').code := by
  have univ := funext (code_univCirc Θ Θ M n M' n' pos pos')
  unfold gateX
  generalize univCirc Θ M n _ = U, univCirc Θ M' n' _ = U' at *
  same_code

/-- The handler for jobs that fit `R`. -/
@[expose] proc host (L M R T K : ℕ) (size M L R T K) (var .. Slots M) (wire e : vec 0) :=
  hostWith M (R + 1) applyH.toStmt applyT.toStmt (gateX _ _ R.succ_pos) R.succ_pos query out e

/-- What it does with the pointer `s` to the query. -/
noncomputable abbrev runJob (M R : ℕ) (s : Fin M → Word) (y : Ctx.Val (.vec M :: Mem M)) :
    Comp Θ (Ctx.Val (.vec M :: Mem M)) :=
  ⟦hostWith M (R + 1) applyH.toStmt applyT.toStmt (gateX _ _ R.succ_pos) R.succ_pos⟧ { s } y

variable {g : Heap} {m : Mem.Val M} {s : Fin M → Word} {v : BinaryTree} {L : ℕ}

theorem Good.applies {F : Θ.QOracle} (h : Good m g) (room : g.top + 72 * n + 2 ≤ M) (pos : 0 < n) :
    Applies F applyH.toStmt applyT.toStmt (gateX M n pos) m g where
  h i := op_applyH i ▸ (clean_applyH _).appliesOn
  t i := op_applyT i ▸ (clean_applyT _).appliesOn
  xor p c fuel ins outs hp wf fits := by
    obtain ⟨fuel_le, ins_le, outs_le⟩ := fits
    let f (x : Fin n → Bool) (j : Fin n) : Bool := (answer c fuel ((List.ofFn x).take ins.length)).getD j false
    have hU : (univCirc Θ M n pos).Xors F _ fun q => f q.1 := xors_univCirc h hp room fuel_le pos F
    have hf (x : List Bool) (hx : x.length = ins.length) (j : Fin n) :
        f (fun j => x.getD j false) j = (answer c fuel x).getD j false := by
      have take_eq : (List.ofFn fun j : Fin n => x.getD j false).take ins.length = x :=
        List.ext_getElem (by simp; omega) fun i _ hi => by simp [hi]
      simp only [f, take_eq]
    exact op_xorGate hU hf wf outs_le ▸ (clean_xorGate hU hf wf outs_le).appliesOn

theorem den_host {R T K : ℕ} (w : Slots.Val M) : ⟦host (Θ := Θ) L M R T K⟧ ((), (), (), (), (), ()) w =
    (runJob M R w.query (w.out, heap w)).map fun y => answered w y.1 y.2 := by
  unpack w
  run_proc [host]

/-- Whatever the value is, the host returns at most as many bits as it names wires. -/
theorem host_all (h : Good m g) (hs : g.Pts s v) (room : g.top + hostRows L ≤ M + 1) (out : Fin M → Word) :
    (runJob (Θ := Θ) M L s (out, m)).All fun _ w => ∃ l g', l.length ≤ v.hd.un ∧ Good w.2 g' ∧
      g.Ext (hostRows L) g' ∧ g'.Pts w.1 (bits l) := by
  unfold hostRows at *
  obtain ⟨p, φ, -, host_eq, hφ⟩ := h.hostWith (pos := L.succ_pos) hs (by omega) out
  rw [runJob, host_eq, ITree.all_map]
  refine (Stmt.total ..).mono fun _ y _ => ?_
  obtain ⟨g', good, ext, points⟩ := hφ y
  exact ⟨_, g', List.length_take_le .., good, ext.mono (by omega), points⟩

open scoped ENNReal in
/-- On a job that fits, the answer has the law of the job and the caller's wire is not touched. -/
theorem host_acts {F : Θ.QOracle} {J : Job} (hJ : J.Fits L) (h : Good m g) (hs : g.Pts s J.raw)
    (room : g.top + hostRows L ≤ M + 1) (out : Fin M → Word) :
    ∃ (c : (Fin (L + 1) → Bool) → ℂ) (a : (Fin (L + 1) → Bool) → Ctx.Val (.vec M :: Mem M))
      (o : (Fin (L + 1) → Bool) → List Bool),
      Acts 0 (close F (runJob M L s (out, m))) (fun z => c z • 1) a ∧
      (∀ z, ∃ g', Good (a z).2 g' ∧ g.Ext (hostRows L) g' ∧ g'.Pts (a z).1 (bits (o z))) ∧
      ∀ f : List Bool → ℝ≥0∞, ∑' l, J.law l * f l = ∑ z, .ofReal (‖c z‖ ^ 2) * f (o z) := by
  unfold hostRows at *
  have hw : J.w ≤ L + 1 := hJ.1.trans L.le_succ
  have fits : J.Fits (L + 1) := hJ.mono L.le_succ
  obtain ⟨p, φ, hp, host_eq, hφ⟩ := h.hostWith (pos := L.succ_pos) hs (by omega) out
  have at_gates : g.Pts p (list ((J.wide hw).map Gate.raw)) := J.raw_wide hw ▸ hp
  have few : (J.wide hw).length ≤ L + 1 := by simpa [Job.wide] using fits.2.1
  have applies : Applies F _ _ (gateX M (L + 1) L.succ_pos) m g := h.applies (by omega) L.succ_pos
  refine ⟨J.amp hw, fun z => φ (fun i => bitW (z i), ()), _, ?acts, fun z => ?answer,
    fun f => (J.sum_amp hw (fun γ hγ => (hJ.2.2 γ hγ).1) f).symm⟩
  case acts =>
    have toBits_smul (c : ℂ) : Operator.toBits (c • 1 : Operator [.bits 0]) = c • 1 := by
      rw [← Operator.toBits_one]
      rfl
    have samples : ActsOn F [.bits 0] _ _ _ :=
      (h.sample (pos := L.succ_pos) applies at_gates few (J.fits_wide hw fits) fun _ => 0).map φ
    simp only [ActsOn, toBits_smul] at samples
    rw [runJob, host_eq]
    exact samples
  case answer =>
    obtain ⟨g', good, ext, points⟩ := hφ (fun i => bitW (z i), ())
    exact ⟨g', good, ext.mono (by omega), by simpa only [decide_bitW_ne_zero, Job.raw, hd_cons, un_ofUnary] using
      points⟩

end QL.Machine
