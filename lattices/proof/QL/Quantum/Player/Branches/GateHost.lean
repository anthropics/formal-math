/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.Player.Branches.Comps
import QL.Quantum.Player.Branches.Lossless
import QL.Quantum.Player.Branches.Steady
public import QL.Quantum.Stages.Rules.OnInput
public import QL.Quantum.Player.Jobs.Host
import Batteries.Data.BitVec.Lemmas

/-! # The host for jobs carries out staged circuits, gate by gate -/

public section

namespace QL

open Crypto Crypto.Lang Crypto.Comp Matrix ITree Machine QL.BinaryTree Banks

variable {Θ : QSig Empty Empty} {F : Θ.QOracle} {N n w : ℕ}

/-! ## One computation for each gate -/

/-- The computations `t i, …, t (i + k - 1)`. -/
private def rounds (t : ℕ → Comp Θ Unit) : ℕ → ℕ → Comp Θ Unit
  | _, 0 => .done ()
  | i, k + 1 => (t i).bind fun _ => rounds t (i + 1) k

private theorem rounds_add (t : ℕ → Comp Θ Unit) (i k k' : ℕ) :
    rounds t i (k + k') = (rounds t i k).bind fun _ => rounds t (i + k) k' := by
  induction k generalizing i with
  | zero => simp [rounds]
  | succ k ih => simp only [Nat.succ_add, rounds, ih, ITree.bind_assoc, Nat.add_succ]

private theorem along_forM {σ : Type} {k : ℕ} {f : Fin k → σ → Comp Θ σ} {t : ℕ → Comp Θ Unit} (s : ℕ → σ)
    (scope : ∀ i x, Scoped N (f i x)) (h : ∀ i : Fin k, Along N (f i (s i)) (t i) (s (i + 1))) :
    Along N (forM f (s 0)) (rounds t 0 k) (s k) := by
  induction k with
  | zero => exact .done _
  | succ k ih =>
    rw [forM_succ_last, rounds_add, zero_add, rounds, rounds, bind_done]
    exact (ih (fun _ => scope _) fun i => h i.castSucc).bind (h (.last k)) (scope _)

/-- `t i` applies the gate number `i` of `l`, if there is one. -/
private structure GateByGate (F : Θ.QOracle) (t : ℕ → Comp Θ Unit) (l : Circ (Fin n)) (k : ℕ) : Prop where
  scope : ∀ i, Scoped (numQubits [.bits n]) (t i)
  total : ∀ i, (t i).Total
  planned : ∀ i, Planned (t i)
  applies : ∀ i < k, AppliesOn F [.bits n] (t i) (onReg (gatesOp l[i]?.toList)) ()

private theorem GateByGate.rounds {t : ℕ → Comp Θ Unit} {l : Circ (Fin n)} {k} (h : GateByGate F t l k) (i j : ℕ)
    (hk : i + j ≤ k) : Scoped (numQubits [.bits n]) (rounds t i j) ∧ (rounds t i j).Total ∧
      AppliesOn F [.bits n] (rounds t i j) (onReg (gatesOp ((l.drop i).take j))) () := by
  induction j generalizing i with
  | zero => exact ⟨rfl, .done trivial, by simpa [gatesOp, wordProd, QL.rounds] using ActsOn.done ()⟩
  | succ j ih =>
    obtain ⟨scope, total, applies⟩ := ih (i + 1) (by omega)
    refine ⟨(h.scope i).bind fun _ => scope, all_bind.2 ((h.total i).mono fun _ _ _ => total), ?_⟩
    have product : gatesOp ((l.drop i).take (j + 1)) = gatesOp ((l.drop (i + 1)).take j) * gatesOp l[i]?.toList := by
      obtain past | inside := le_or_gt l.length i
      · simp [List.drop_eq_nil_of_le past, List.drop_eq_nil_of_le (past.trans i.le_succ), past, gatesOp, wordProd]
      · rw [List.drop_eq_getElem_cons inside, List.take_succ_cons, gatesOp_cons]
        simp [inside, gatesOp, wordProd]
    rw [product, onReg, Lens.lift_mul]
    exact (h.applies i (by omega)).bind applies

private theorem planned_rounds {t : ℕ → Comp Θ Unit} (h : ∀ i, Planned (t i)) (i j : ℕ) :
    Planned (rounds t i j) := by
  induction j generalizing i with
  | zero => exact .done _
  | succ j ih => exact (h i).bind fun _ => ih _

/-- The bits of `w ≤ n` wires on a register of `n` qubits. -/
private noncomputable def spot (hw : w ≤ n) (y : Ops.Place Unit (Fin w)) : BitVec (numQubits [.bits n]) × Unit :=
  ((Basis.equiv [.bits n]).symm (Function.extend (Fin.castLE hw) y.2 fun _ => false, ()), ())

private theorem spot_injective (hw : w ≤ n) : (spot hw).Injective := fun y y' e =>
  Prod.ext rfl (funext fun i => by
    simpa [(Fin.castLE_injective hw).extend_apply] using
      congrFun (congrArg Prod.fst ((Equiv.injective _) (congrArg Prod.fst e))) (Fin.castLE hw i))

private theorem getLsbD_spot (hw : w ≤ n) (y : Ops.Place Unit (Fin w)) (i : Fin w) :
    (spot hw y).1.getLsbD i = y.2 i := by
  have lt : i.1 < n := i.2.trans_le hw
  simp only [← (Fin.castLE_injective hw).extend_apply y.2 (fun _ => false) i]
  simp [spot, Basis.equiv, Basis.bit, Shape.flat, lt, Fin.castLE]

private theorem shows_spot (hw : w ≤ n) {A : Type} {v : A → BinaryTree} {lay : A → Option (Ops.Place Unit (Fin w))}
    (h : ∃ r way, RowFor (Gate.ops (Fin w) True ⊥ false).row r way ∧ Apart r ∧
      ∀ a, ∀ y ∈ lay a, (v a).ReadOff (fun i => (r i).elim false y.2) way) :
    (banks _ Unit).shows {[]} v fun a => (lay a).map (spot hw) := by
  obtain ⟨r, path, straight, -, shows⟩ := h
  have le : w ≤ numQubits [.bits n] := hw.trans (by simp [Lang.numQubits])
  refine ⟨rfl, (Lined.Straight.map straight.1 (e := Fin.castLE le) (.of fun _ _ _ => id)).holding (way := path)
    fun a s hs => ?_⟩
  simp only [Option.mem_def, Option.map_eq_some_iff, exists_exists_and_eq_and] at hs
  obtain ⟨y, hy, rfl⟩ := hs
  refine (shows a y hy).congr fun i => ?_
  cases r i
  exacts [rfl, (BitVec.getLsbD_eq_getElem _).symm.trans (getLsbD_spot ..)]

private theorem only_spot (hw : w ≤ n) {A : Type} {rest v alike} {lay : A → Option (Ops.Place Unit (Fin w))}
    (h : Sole (·.2) rest v alike lay) : Only (·.1.getLsbD) v alike fun a => (lay a).map (spot hw) := by
  refine (h.map (rest' := ⊤) (fun j => ?_) fun _ _ _ => trivial).only
  by_cases low : j < w
  · exact .inl ⟨⟨j, low⟩, fun y => getLsbD_spot hw y ⟨j, low⟩⟩
  · have blank y : (spot hw y).1.getLsbD j = false := Bool.eq_false_iff.2 (by
      simp [spot, Basis.equiv, Basis.bit, Shape.flat, extend_blank_iff (Fin.castLE_injective hw), Fin.ext_iff]
      omega)
    exact .inr fun _ _ _ => (blank _).trans (blank _).symm

/-- What the gates make of a basis state, on the register. -/
private theorem mulVec_spot (hw : w ≤ n) {D : Circ (Fin w)} (wf : D.WF) {B : Type} {G : Finset B} {c : B → ℂ}
    {y : Ops.Place Unit (Fin w)} {z : B → Fin w → Bool} (run : D.act (.ket y.2) = ∑ b ∈ G, c b • Amp.ket (z b)) :
    (onReg (gatesOp (D.on (Fin.castLE hw)))).toBits *ᵥ Pi.single (spot hw y).1 1 =
      ∑ b ∈ G, c b • Pi.single (spot hw ((), z b)).1 1 := by
  have inj := Fin.castLE_injective hw
  have place (u : Fin n → Bool) : (Pi.single ((Basis.equiv [.bits n]).symm (u, ())) 1 : _ → ℂ) =
      (fun q : Basis [.bits n] => Amp.ket u q.1) ∘ Basis.equiv _ := funext fun z => by
    simp only [Amp.ket_eq, Pi.single_apply, Equiv.eq_symm_apply, Function.comp]
    exact if_congr ⟨congrArg Prod.fst, fun e => Prod.ext e rfl⟩ rfl rfl
  rw [← Finset.sum_coe_sort] at run
  have wide := Circ.act_on_ket inj run fun _ => false
  rw [← (wf.on inj).gatesOp_mulVec,
    Finset.sum_coe_sort G fun b => c b • Amp.ket (Function.extend _ (z b) _)] at wide
  simp only [spot, place, Operator.toBits_mulVec]
  funext u
  have entry := congrFun wide (Basis.equiv [.bits n] u).1
  simp only [Finset.sum_apply] at entry ⊢
  exact (congrFun (Lens.lift_mulVec ..) _).trans entry

private theorem realizes_gates (hw : w ≤ n) {D : Circ (Fin w)} (wf : D.WF) {X : Type} {A B : X → Type}
    {U : ∀ x, Matrix (B x) (A x) ℂ} {lay lay'}
    (h : (Gate.ops (Fin w) True ⊥ false).Applies (Θ := Unit) D U lay lay') :
    Realizes (fun σ => ∑ _ : Unit, (onReg (gatesOp (D.on (Fin.castLE hw)))).toBits * σ *
      (onReg (gatesOp (D.on (Fin.castLE hw)))).toBitsᴴ) U (fun a => (lay a).map (spot hw)) fun b =>
        (lay' b).map (spot hw) := by
  refine .of_kraus id id (fun _ _ _ _ => rfl) (h.apart.map (spot_injective hw)) fun x a s hs => ?_
  obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 hs
  obtain ⟨G, z, mem, placed, run⟩ := h.run x a y hy
  refine ⟨G, fun b => spot hw ((), z b), mem, fun b hb => ⟨by rw [placed b hb]; rfl, fun _ => rfl⟩, fun _ => ?_⟩
  rw [Gate.run_ops] at run
  simpa only [Finset.filter_true] using mulVec_spot hw wf run

open Classical in
/-- The image of a basis state is the one part: nothing is discarded. -/
private theorem column_eq_part (hw : w ≤ n) {D : Circ (Fin w)} (wf : D.WF) {X : Type} {A B : X → Type}
    {U : ∀ x, Matrix (B x) (A x) ℂ} {lay lay' rev}
    (h : (Gate.ops (Fin w) True ⊥ false).Applies (Θ := Unit) D U lay lay' rev)
    {x a y} (hy : lay ⟨x, a⟩ = some y) : ((onReg (gatesOp (D.on (Fin.castLE hw)))).toBits · (spot hw y).1) =
      Layout.part (fun b => (lay' b).map (spot hw)) x (U x · a) () := funext fun v => by
  obtain ⟨G, z, mem, placed, run⟩ := h.run x a y hy
  rw [Gate.run_ops] at run
  have entry := congrFun (mulVec_spot hw wf run) v
  simp only [mulVec_single_one, col_apply, Finset.sum_apply, Pi.smul_apply, Pi.single_apply] at entry
  refine entry.trans (.symm ?_)
  refine (finsum_eq_sum_of_support_subset _ (s := G) fun b hb => ?_).trans (Finset.sum_congr rfl fun b hb => ?_)
  · exact mem b fun zero => hb (by simp [zero])
  · have lies : lay' ⟨x, b⟩ = some ((), z b) := placed b hb
    simp [finsum_eq_if, lies, Prod.ext_iff, eq_comm]

section
variable (hw : w ≤ n) {t : ℕ → Comp Θ Unit} {D : Circ (Fin w)} (wf : D.WF) {X : Type} {A B : X → Type}
include wf

private theorem applies_rounds (h : GateByGate F t (D.on (Fin.castLE hw)) n) {i p k}
    {U : ∀ x, Matrix (B x) (A x) ℂ} {lay lay'} (part : (D.drop i).take k = p) (hk : i + k ≤ n)
    (hU : (Gate.ops (Fin w) True ⊥ false).Applies (Θ := Unit) p U lay lay') :
    (chains F _ Unit).applies (rounds t i k) U (fun a => (lay a).map (spot hw)) fun b => (lay' b).map (spot hw) := by
  obtain ⟨scope, total, acts⟩ := h.rounds i k hk
  rw [Circ.on, ← List.map_drop, ← List.map_take, part] at acts
  have wf : Circ.WF p := fun g hg => wf g (List.mem_of_mem_drop (List.mem_of_mem_take (part ▸ hg)))
  refine ⟨scope, total, ?_, Unit, _, _, acts, realizes_gates hw wf hU⟩
  rintro _ ⟨_, _, path, -, rfl⟩ x a s hs _ -
  obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 hs
  exact ⟨(), column_eq_part hw wf hU hy ▸ ((planned_rounds h.planned _ _).apply acts scope path).channel_single _⟩

private theorem compiles_rounds (h : GateByGate F t (D.on (Fin.castLE hw)) n) (short : D.length ≤ n)
    {C : ∀ x, Staged (A x) (B x)} {lay lay'}
    (compiles : Compiles ((Gate.ops (Fin w) True ⊥ false).hardware Unit False) D C lay lay') :
    Compiles (chains F _ Unit) (rounds t 0 n) C (fun a => (lay a).map (spot hw)) fun b => (lay' b).map (spot hw) := by
  have halves p q i (e : p ++ q <+: D.drop i) : p <+: D.drop i ∧ q <+: D.drop (i + p.length) := by
    refine ⟨(List.prefix_append p q).trans e, ?_⟩
    obtain ⟨r, e⟩ := e
    simp [← List.drop_drop, ← e]
  have part {i p} (ok : p <+: D.drop i) {X : Type} {A B : X → Type} {U : ∀ x, Matrix (B x) (A x) ℂ} {lay lay'}
      (hU : (Gate.ops (Fin w) True ⊥ false).Applies (Θ := Unit) p U lay lay') :
      (chains F _ Unit).applies (rounds t i p.length) U
        (fun a => (lay a).map (spot hw)) fun b => (lay' b).map (spot hw) := by
    obtain rfl | pos := eq_or_ne p []
    · exact applies_rounds hw wf h (i := 0) (k := 0) rfl n.zero_le hU
    · have := ok.length_le
      have := List.length_pos_iff.2 pos
      exact applies_rounds hw wf h (List.prefix_iff_eq_take.1 ok).symm (by simp at *; omega) hU
  obtain ⟨_, rfl, main⟩ := compiles.cut (H := (Gate.ops (Fin w) True ⊥ false).hardware Unit False)
    (H' := chains F _ Unit)
    (next := fun p i => i + p.length) (R := fun i p c => c = rounds t i p.length) (see := fun _ => .map (spot hw))
    (ok := fun i p => p <+: D.drop i) (fun _ _ _ => by simp [Acts.hardware, Nat.add_assoc]) halves
    (by rintro i p q _ _ rfl rfl; simp [Acts.hardware, chains, rounds_add]) (fun _ _ _ _ => id)
    (.inl fun _ _ => rfl) (fun i p _ _ _ U lay lay' ok hU => ⟨_, rfl, part ok hU.1⟩)
    (by rintro i _ _ v lay - ⟨rfl, -, shows⟩; exact ⟨rfl, _, rfl, rfl, shows_spot hw shows⟩)
    (by rintro i _ _ v alike lay - ⟨rfl, -, h⟩; exact ⟨rfl, _, rfl, rfl, rfl, only_spot hw h⟩)
    0 (List.prefix_refl _) fun _ => trivial
  rw [show rounds t 0 n = _ from Nat.add_sub_cancel' short ▸ rounds_add t 0 D.length (n - D.length)]
  exact main.after (applies_rounds hw wf h (p := []) (by simp) (by omega) (.idle (Acts.fuse_forward compiles).apart))

open Classical in
/-- The gates measure nothing and discard nothing: the one branch leaves the whole final state. -/
private theorem erasedBy_rounds (h : GateByGate F t (D.on (Fin.castLE hw)) n) (short : D.length ≤ n) {Y : Type}
    {R : Trial Y} {y lay}
    (whole : (Gate.ops (Fin w) True ⊥ false).Applies (Θ := Unit) D (fun _ : Unit => R.circuit.mat)
      (fun _ => some y) lay False) :
    R.closed.ErasedBy (branchesOf (numQubits [.bits n]) (rounds t 0 n) ⊤) (fun _ => (spot hw y).1)
      fun b => (lay b).map (spot hw) := by
  refine ⟨Unit, ⟨fun _ _ => false, fun _ _ _ => rfl⟩, fun _ => (), ⟨nofun, fun _ => .inr fun _ _ _ _ _ _ _ => rfl⟩, ?_⟩
  intro Leaves
  obtain ⟨scope, -, applies⟩ := h.rounds 0 n (by omega)
  rw [List.drop_zero, List.take_of_length_le (by simpa [Circ.on] using short)] at applies
  suffices leaves : ∀ p, p.filterMap QAct.outcome = [] → Leaves p (onReg (gatesOp (D.on (Fin.castLE hw)))).toBits by
    rintro _ ⟨p, _, path, -, rfl⟩ _ ⟨p', _, path', -, rfl⟩
    have planned := planned_rounds h.planned 0 n
    obtain rfl := planned.path_unique path path'
    have twins := QAct.Twins.nil.common (planned.read_not_mem path _) (planned.apply applies scope path)
    have found := leaves _ (planned.filterMap_outcome path (numQubits [.bits n]))
    exact ⟨_, _, by simpa using twins, found, found⟩
  exact fun p found _ _ => ⟨(), column_eq_part hw wf whole rfl, fun k => by rw [found]; rfl⟩

end

/-! ## The job -/

variable {M : ℕ} {g : Heap} {m : Mem.Val M} {p : Fin M → Word} {GH GT : OneWire Θ n} {GX : XorStmt Θ M n} {pos : 0 < n}

private theorem den_sample (p top A B y) :
    ⟦Machine.sample M n GH GT GX pos⟧ { p, top, A, B } { y } = withQubits (numQubits [.bits n])
      ((⟦gates M n GH GT GX⟧ { p, top, A, B } ()).bind fun _ => ⟦measureBits (Θ := Θ) (n := n)⟧ ((), ()) (y, ())) := by
  run_proc [Machine.sample]
  rw [withFresh_zero]
  exact congrArg _ (congrArg _ (funext fun _ => ITree.map_id _))

private theorem exists_rounds (h : Good m g) (H : Applies F GH GT GX m g)
    (steady : Steady (gates.round M n GH GT GX)) {l : List (Gate (Fin n))}
    (hp : g.Pts p (list (l.map Gate.raw))) (wf : ∀ γ ∈ l, γ.WF ∧ γ.Fits n) : ∃ t, GateByGate F t l n ∧
      Along (numQubits [.bits n]) (⟦gates M n GH GT GX⟧ { p, top := m.top, A := m.A, B := m.B } ())
        (rounds t 0 n) () := by
  obtain ⟨q, rfl, hq⟩ := h.walk (Θ := Θ) hp
  obtain ⟨round, e⟩ : ∃ round : _ → Comp Θ _,
      ∀ x, ⟦gates.round M n GH GT GX⟧ (m.top, m.A, m.B, (), (), ()) (x, ()) = round x := ⟨_, fun _ => rfl⟩
  have scope (x) : Scoped (numQubits [.bits n]) (round x) := e x ▸ Stmt.isScoped ..
  have total (x) : (round x).Total := e x ▸ Stmt.total ..
  have planned (x) : Planned (round x) := e x ▸ steady ..
  have applies (i) : AppliesOn F [.bits n] (round (q i)) (onReg (gatesOp l[i]?.toList)) (q (i + 1), ()) :=
    e _ ▸ h.gates_round H wf (hq i).1 (hq i).2
  refine ⟨fun i => (round (q i)).map fun _ => (), ⟨fun _ => scopedFrom_map.2 (scope _),
    fun _ => all_map.2 (total _), fun _ => (planned _).map _, fun i _ => (applies i).map _⟩, ?_⟩
  have all := along_forM (f := fun (_ : Fin n) w => (round w.1).map fun x => (x.1, w.2)) (fun i => (q i, ()))
    (t := fun i => (round (q i)).map fun _ => ()) (fun _ _ => scopedFrom_map.2 (scope _))
    fun i => (Along.of_acts (applies i) (scope _)).map fun x => (x.1, ())
  run_proc [Machine.gates, e]
  simp only [Lang.numQubits, Shape.size, mul_one, add_zero] at all
  exact all.map (·.2)

variable {Ω γ : Type} {ar : Arity Ω Empty} {fair : Exchange ar.inLen ar.outLen → Prop}

/-- The answer occurs, and a run of the job is a run of every circuit that its gates carry out. -/
@[expose] def Job.behavior (J : Job) : Behavior (Sight ar) (List Bool) := .once fun s l => J.law s ≠ 0 ∧
  ∀ ⦃Y : Type⦄ ⦃out : List Bool → Y⦄ ⦃R : Trial Y⦄, J.Runs out R →
    R.closed.behavior (fun x : BitVec J.w => out (bitList x)) l (some (out s))

open Classical in
private theorem traced_sample {J : Job} (hJ : J.Fits n) (h : Good m g) (H : Applies F GH GT GX m g)
    (steady : Steady (gates.round M n GH GT GX))
    (hp : g.Pts p (list ((J.wide hJ.1).map Gate.raw))) (pos : 0 < n) (y) {record : Ctx.Val [.vec n] → Comp (Rec ar) γ}
    {bits : (Fin n → Word) × Unit → BitVec J.w} {word : γ → BitVec J.w}
    (hbits : ∀ x (i : Fin J.w), (bits x).getLsbD i = decide (x.1 (i.castLE hJ.1) ≠ 0))
    (records : ∀ x p c, (record x).Path p c →
      word c = bits x ∧ ∀ ρ top, eventsOf top (Trace.rename ρ p) = (toWords (bits x)).map .note)
    (φ : Θ.Hom (Rec ar)) {Y : Type} {out : List Bool → Y} {R : Trial Y} (runs : J.Runs out R) :
    Traced fair 0
      ((mapNames φ (⟦Machine.sample M n GH GT GX pos⟧ { p, top := m.top, A := m.A, B := m.B } { y })).bind record)
      fun l c => R.closed.behavior (fun x : BitVec J.w => out (bitList x)) l (some (out (bitList (word c)))) := by
  obtain ⟨lay, compiles, reads⟩ := runs
  obtain ⟨t, gates, along⟩ := exists_rounds h H steady hp (J.fits_wide hJ.1 hJ)
  have wf : Circ.WF J.gates := fun γ hγ => (hJ.2.2 γ hγ).1
  have input := applies_rounds hJ.1 wf gates (i := 0) (k := 0) rfl n.zero_le (Acts.applies_nil ((), fun _ => false))
  have chain := compiles_rounds hJ.1 wf gates hJ.2.1 compiles
  have erased := erasedBy_rounds hJ.1 wf gates hJ.2.1 (Acts.fuse_forward compiles)
  have start : spot hJ.1 ((), fun _ => false) = (0, ()) :=
    Prod.ext (by ext; simp [spot, Basis.equiv, Basis.bit, Shape.flat]) rfl
  simp only [Option.map_some, start] at input chain erased
  rw [den_sample]
  refine InputTrial.traced (F := F) (R := R.closed) (start := fun _ => 0) (place := 0)
    (by simpa [Lang.numQubits] using pos) along (fun _ => ⟨one_pos, by simp [Trial.closed]⟩) input chain
    (planned_rounds gates.planned _ _).among erased (fun _ _ _ => nofun) (fun _ => Stmt.isScoped ..) (Stmt.total ..)
    (clears_measureBits _) (by simpa [Lang.numQubits] using reads_measureBits _)
    (actsOn_measureBits _ _) (fun a t s hs => ?_) records φ
  obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.1 hs
  let z : Fin n → Bool := Function.extend (Fin.castLE hJ.1) u.2 fun _ => false
  have weight (x : Fin n → Bool) : ((onReg (single x x 1)).toBits * single (spot hJ.1 u).1 (spot hJ.1 u).1 1 *
      (onReg (single x x 1)).toBitsᴴ).trace = if x = z then 1 else 0 := by
    let e (x : Fin n → Bool) := (Basis.equiv [.bits n]).symm (x, ())
    have one : (onReg (single x x 1)).toBits = single (e x) (e x) 1 := by
      ext a b
      simp only [Operator.toBits, submatrix_apply, Lens.lift_apply, single_apply, e, Equiv.symm_apply_eq,
        Basis.head_get, Basis.head_put]
      exact (ite_eq_left rfl).trans (if_congr (and_congr ⟨fun e => Prod.ext e rfl, congrArg Prod.fst⟩
        ⟨fun e => Prod.ext e rfl, congrArg Prod.fst⟩) rfl rfl)
    rw [one, show (spot hJ.1 u).1 = e z from rfl]
    obtain rfl | ne := eq_or_ne x z
    · simp [single_mul_single_same]
    · simp [ne, single_mul_single_of_ne _ _ _ _ fun h : e x = e z => ne (congrArg Prod.fst (Equiv.injective _ h))]
  have read : bitList (bits (fun i => bitW (z i), ())) = .ofFn u.2 := congrArg _ (funext fun i => by
    rw [hbits, ← (Fin.castLE_injective hJ.1).extend_apply u.2 (fun _ => false) i]
    exact decide_bitW_ne_zero _)
  simp only [weight, Finset.sum_ite_eq', Finset.mem_filter, Finset.mem_univ, true_and, read, reads t u hu]
  rfl

/-- The answer: the first `k` of the bits measured. -/
private abbrev answerOf (k : ℕ) (x : (Fin n → Word) × Unit) : List Bool :=
  (List.ofFn fun j => decide (x.1 j ≠ 0)).take k

private theorem traced_answer {J : Job} (hJ : J.Fits n) (h : Good m g) (H : Applies F GH GT GX m g)
    (steady : Steady (gates.round M n GH GT GX))
    (hp : g.Pts p (list ((J.wide hJ.1).map Gate.raw))) (pos : 0 < n) (y) {record : Ctx.Val [.vec n] → Comp (Rec ar) γ}
    (records : ∀ x p c, (record x).Path p c → ∀ ρ top, eventsOf top (Trace.rename ρ p) =
      (toWords (BitVec.ofFnLE fun i : Fin (answerOf J.w x).length => (answerOf J.w x)[i])).map .note)
      (φ : Θ.Hom (Rec ar)) :
    Traced fair 0
      ((mapNames φ (⟦Machine.sample M n GH GT GX pos⟧ { p, top := m.top, A := m.A, B := m.B } { y })).bind record)
      fun l c => ∃ x p, (record x).Path p c ∧ J.behavior l (some (answerOf J.w x)) := by
  have length (x : (Fin n → Word) × Unit) : (answerOf J.w x).length = J.w := by simpa using hJ.1
  let word (x) : BitVec J.w := .ofFnLE fun i => (answerOf J.w x)[i.1]'(i.2.trans_eq (length x).symm)
  have same (x) : bitList (word x) = answerOf J.w x :=
    List.ext_getElem (by simp [bitList, length]) (by simp +contextual [bitList, word])
  have shown {Y out R} (runs : J.Runs out R) := traced_sample (fair := fair) (Y := Y) hJ h H steady hp pos y
    (record := fun x => (record x).map (x, ·)) (bits := word) (word := fun c => word c.1)
    (fun x i => by simp [word, Fin.castLE]) (fun x p _ path => by
      obtain ⟨c, recorded, rfl⟩ := path_map.1 path
      exact ⟨rfl, fun ρ top => (records x p c recorded ρ top).trans (congrArg _ (words_eq (length x)))⟩) φ runs
  have acts : Comp.Acts 0 _ _ _ := h.sample (pos := pos) H hp (by simpa [Job.wide] using hJ.2.1) (J.fits_wide _ hJ) y
  refine (traced_bind_of_acts acts ((Machine.sample M n GH GT GX pos).isScoped ..)
    (X := fun l x => ∀ ⦃Y out R⦄, J.Runs (Y := Y) out R → R.closed.behavior (fun x : BitVec J.w => out (bitList x)) l
      (some (out (answerOf J.w x)))) fun top ρ hρ T hT p c path live Y out R runs => ?_).mono
        fun l c ⟨z, q, amp, recorded, behaves⟩ =>
          ⟨_, q, recorded, .inr ⟨_, ⟨fun zero => amp ?_, behaves⟩, fun _ e => (Option.some.inj e).symm⟩⟩
  · exact same _ ▸ shown runs top ρ hρ T hT p c path live
  simp only [answerOf, decide_bitW_ne_zero] at zero
  have total := J.sum_amp hJ.1 (fun γ hγ => (hJ.2.2 γ hγ).1) fun o => if o = (List.ofFn z).take J.w then 1 else 0
  rw [tsum_eq_single _ fun _ ne => by rw [ite_eq_right ne, mul_zero], zero, zero_mul, Finset.sum_eq_zero_iff] at total
  have none : J.amp hJ.1 z = 0 := by simpa using total z (Finset.mem_univ _)
  rw [Job.amp] at none
  ext
  simp [none, Operator.toBits]

variable {s : Fin M → Word} {L : ℕ}

/-- The host runs a job that fits, and its answer is recorded. -/
theorem traced_runJob {J : Job} (hJ : J.Fits L) (h : Good m g) (hs : g.Pts s J.raw) (room : g.top + hostRows L ≤ M + 1)
    (out : Fin M → Word) (φ : Θ.Hom (Rec ar)) {record : Ctx.Val (.vec M :: Mem M) → Comp (Rec ar) γ}
    (records : ∀ y g' o, Good y.2 g' → g'.Pts y.1 (BinaryTree.bits o) → o.length ≤ L →
      ∀ p c, (record y).Path p c → ∀ ρ top,
      eventsOf top (Trace.rename ρ p) = (toWords (BitVec.ofFnLE fun i : Fin o.length => o[i])).map .note) :
    Traced fair 0 ((mapNames φ (runJob M L s (out, m))).bind record) fun l c => ∃ y g' o p, (record y).Path p c ∧
      Good y.2 g' ∧ g.Ext (hostRows L) g' ∧ g'.Pts y.1 (BinaryTree.bits o) ∧ J.behavior l (some o) := by
  unfold hostRows at *
  have fits : J.Fits (L + 1) := hJ.mono L.le_succ
  obtain ⟨p, ψ, hp, host_eq, hψ⟩ := h.hostWith (Θ := Θ) (pos := L.succ_pos) hs (by omega) out
  have applies : Applies (Θ := Θ) nofun _ _ (gateX M (L + 1) L.succ_pos) m g := h.applies (by omega) _
  simp only [Job.raw, hd_cons, un_ofUnary] at hψ
  rw [runJob, host_eq, mapNames_map, bind_map]
  refine (traced_answer fits h applies (steady_round _) (J.raw_wide fits.1 ▸ hp) _ _
    (fun x p c recorded => ?_) φ).mono ?_
  · obtain ⟨g', good, -, points⟩ := hψ x
    exact records _ g' _ good points ((List.length_take_le ..).trans hJ.1) p c recorded
  · rintro l c ⟨x, p, recorded, shown⟩
    obtain ⟨g', good, ext, points⟩ := hψ x
    exact ⟨_, g', _, p, recorded, good, ext.mono (by omega), points, shown⟩

end QL
