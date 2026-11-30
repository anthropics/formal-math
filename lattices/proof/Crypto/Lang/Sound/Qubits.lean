/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Crypto.Lang.Compile
public import Crypto.Lang.Laws
public import Crypto.Lang.Sound.Realizes
import Crypto.Asm.Alloc
import Crypto.Asm.Lift
import Crypto.Lang.Sound.Expr
import Crypto.Lang.Sound.Slots
import Crypto.Lang.Sound.Variables
import Crypto.Util.List

/-! # The code of gates, coherent calls, measurements and new qubits is correct -/

namespace Crypto.Lang

open Asm ITree
open Prog (Store)
open Bounds (within_upTo le_upTo)

variable {Ω Ξ : Type} {Θ : QSig Ω Ξ} {R W : Ctx} {Q : List Shape} {n : ℕ} {h : ℕ∞} {c : Env → Code Ω Ξ}
  {d : R.Val → W.Val → Comp Θ W.Val} {B B' : Env → Bounds → Prices Ω Ξ → R.Val → W.Val → W.Val → ℕ}

/-- The address of wires, and the machine's qubits they are. -/
theorem Wires.addr {E A C wd s} {r : R.Val} {w : W.Val} (hC : E.Models C n A wd Q r w) (q : Wires R W Q s)
    (pos : 0 < s.size) :
    ∃ v, Evaluates (q.erase E).addr E.nd E.na (A.upTo q.path.demand.peak) q.path.demand.addend false C v ∧
      v + s.size ≤ wd ∧
      ∀ j < s.size, Comp.placement (window C Q E.Q) (numQubits Q) wd (q.first r w + j) = v + j := by
  obtain ⟨valid, b, hb, sites⟩ := q.reaches hC within_upTo le_upTo
  have le := q.first_add_le (r := r) (w := w)
  have e j (hj : j < s.size) :=
    (Comp.placement_of_lt (w := numQubits Q) (top := wd) (by omega)).trans (sites j hj).symm
  have := e _ (Nat.sub_one_lt pos.ne') ▸ hC.placed.lt (q.first r w + (s.size - 1)) (by index_bound)
  exact ⟨_, valid.addr hb, by index_bound, e⟩

namespace Realizes

/-- The addresses of the wires of a gate are loaded; they are the qubits that the wires are placed on. -/
theorem exec_gateSlots {E A C wd m} {r : R.Val} {w : W.Val} (hC : E.Models C n A wd Q r w)
    (q : Fin m → Wires R W Q .one) :
    ∃ D, Exec ((gateSlots E q).block E Slot.setup) (temps E.nd E.na) (A.upTo (gateDemand q).peak) C D
      (gateDemand q).addend ∧
      ∀ j : Fin m, (((gateSlots E q).env E).Q.getD j (.lit 0)).base.eval D.aregs =
        Comp.placement (window C Q E.Q) (numQubits Q) wd ((q j).first r w) := by
  have peak j : (q j).path.demand.peak ≤ A.upTo (gateDemand q).peak := (le_foldr_max (by simp)).trans le_upTo
  obtain ⟨D, x, hat⟩ := Slots.exec_setup (σ := gateSlots E q) (n := 0) (V := fun _ => True)
    (N := ((gateDemand q).addend, 0)) (fun s hs => by
      obtain ⟨j, rfl⟩ := List.mem_ofFn.1 (by simpa [Slots.all, gateSlots] using hs)
      exact ((q j).reaches hC within_upTo (peak j)).1.toPeak.mono (le_foldr_max (by simp)) (Nat.zero_le _))
    Env.temps_subset_writes
  refine ⟨D, x, fun j => ?_⟩
  obtain ⟨-, b, hb, site⟩ := (q j).reaches hC within_upTo le_upTo
  have bound := hat j (.fixed ((q j).erase E)) (by simp [Slots.all, gateSlots]) 0
  simp only [Slots.env, gateSlots, List.getD_eq_getElem?_getD, getElem?_mapSlots, List.getElem?_ofFn, j.2, dite_true,
    Option.map_some, Option.getD_some, Slot.loc, List.length_nil, Nat.add_zero]
  generalize (q j).erase E = a at bound hb site
  obtain ⟨_, _⟩ := a; subst hb
  exact (Loc.base_of_site bound).trans
    ((site 0 Nat.one_pos).trans (Comp.placement_of_lt (q j).first_add_le).symm)

public theorem gate (g : Gate) (q : Fin g.numQubits → Wires R W Q .one) (hq) :
    Realizes Q (Stmt.gate (Θ := Θ) g q hq).code ⟦Stmt.gate (Θ := Θ) g q hq⟧ n h
      fun E A p _ _ _ => (Stmt.gate (Θ := Θ) g q hq).cost p E A := by
  intro E A p wd C r w hC
  obtain ⟨D, x, base⟩ := exec_gateSlots hC q
  exact x.runs temps_le fun m hm => (Code.Runs.gate base (fun j => hC.placed.lt _ (q j).first_add_le)
    (hC.placed.injective.comp (hq r w)) ⟨(hC.temps x.agree).holdsW, Nat.add_le_add_right hm 1⟩).map (f := fun _ => w)

public theorem qcall {s : Shape} (o : Ξ) (q : Wires R W Q s) (hs pos) :
    Realizes Q (Stmt.qcall (Θ := Θ) o q hs pos).code ⟦Stmt.qcall (Θ := Θ) o q hs pos⟧ n h
      fun E A p _ _ _ => (Stmt.qcall (Θ := Θ) o q hs pos).cost p E A := by
  intro E A p wd C r w hC
  obtain ⟨v, val, lt, place⟩ := q.addr hC pos
  obtain ⟨D, x, val, -⟩ := val.exec_addr
  exact x.runs temps_le fun m hm => ((Code.Runs.qcall val (hs ▸ pos) (hs ▸ lt) ⟨(hC.temps x.agree).holdsW,
    Nat.add_le_add_right hm _⟩).map
      (f := fun _ => w)).congr (congrArg (ITree.ask (S := Θ.effects) (.qcall o) · _)
        (funext fun j => (place j (j.2.trans_eq hs.symm)).symm))

/-- The register that receives an outcome, and the code that moves it to the cell `c`. -/
theorem exec_measureInto {E : Env} {a : Access} {S T K hi C D} {c : Cell} (valid : a.Valid S E.nd E.na T K C 1 hi)
    (site : a.site C 0 = .inl c) (out : c ∉ temps E.nd E.na) (hD : Agree (temps E.nd E.na) C D) :
    (.data, (a.measureInto E).1) ∈ insert c (temps E.nd E.na) ∧ ∀ b : Word, ∃ F,
      Exec (a.measureInto E).2 (insert c (temps E.nd E.na)) T (D.setReg (a.measureInto E).1 b) F K ∧
        c.get F = b.toNat := by
  unfold Access.measureInto; split
  · obtain ⟨_, _⟩ := a; rename_i e; cases e; cases site
    exact ⟨.inl rfl, fun b => ⟨_, .nil, by simp [Cell.get]⟩⟩
  · refine ⟨.inr (by simp), fun b => ?_⟩
    have e := valid.congr (hD.trans (Agree.setReg (Nat.le_refl E.nd) b))
    obtain ⟨F, hF, val⟩ := (e.1.raise (Nat.le_succ _) le_rfl).store (fresh := false) (e := .reg E.nd)
      ((e.2 0).trans site) (fun h => out (temps_mono (Nat.le_succ _) le_rfl h))
      (.reg (Nat.lt_succ_self _)) nofun (.inl (BitVec.isLt _))
    exact ⟨F, hF.enlarge (Set.insert_subset_insert (temps_mono (Nat.le_succ _) le_rfl)), val.trans (by simp)⟩

public theorem measure (q : Place R W W .word) (x : Wires R W Q .one) :
    Realizes Q (Stmt.measure (Θ := Θ) q x).code ⟦Stmt.measure (Θ := Θ) q x⟧ n h
      fun E A p _ _ _ => (Stmt.measure (Θ := Θ) q x).cost p E A := by
  intro E A p wd C r w hC
  obtain ⟨v, val, lt, place⟩ := x.addr hC Nat.one_pos
  obtain ⟨D, y, val, -⟩ := val.exec_addr
  obtain ⟨valid, -, sites⟩ := q.reaches hC within_upTo hC.keptW le_upTo
  obtain ⟨c, hc⟩ := hC.exists_cell (j := q.path.offset r w + 0) q.offset_add_le
  have mem := q.site_mem Nat.one_pos hc
  have sub : insert c (temps E.nd E.na) ⊆ E.writes C n W := Set.insert_subset (.inl mem) Env.temps_subset_writes
  obtain ⟨target, move⟩ :=
    exec_measureInto valid ((sites 0 Nat.one_pos).trans hc) (Set.disjoint_left.1 hC.disjointTemps mem) y.agree
  refine y.runs temps_le fun m hm => (Code.Runs.seq
    (k := fun b : Bool => .done (q.put r w w (bitW b))) (.measure val lt (sub target)
      fun b => ?_)).congr (congrArg (ITree.ask (S := Θ.effects) .measure · _) (place 0 Nat.one_pos).symm)
  obtain ⟨F, hF, val⟩ := move (bitW b)
  refine hF.runs ⟨sub, zero_le⟩ fun m' hm' => .skip ⟨hC.put q ?kept fun j hj => ?stored, ?steps⟩
  case kept =>
    exact Agree.mono (((y.agree.mono (Set.subset_insert ..)).trans (Agree.setReg target _)).trans hF.agree)
      (Set.insert_subset (.inl ⟨0, Nat.one_pos, hc⟩) (Env.temps_subset_scratch.trans Set.subset_union_right))
  case stored =>
    obtain rfl := Nat.lt_one_iff.1 hj
    rw [hc]; exact val
  case steps => simp only [Stmt.cost]; omega

theorem valid_freshSlots {E A C wd m} {r : R.Val} {w : W.Val} {z : Sz R W m} (hC : E.Models C n A wd Q r w) :
    ∀ t ∈ (freshSlots E (z.e.erase E)).all,
      t.Valid (E.writes C n W) E.nd E.na ((A.fresh m).upTo z.e.peak) (z.e.addend true, 0) C 0
        fun _ => True := by
  have hA := within_upTo (A := A.fresh m) (n := z.e.peak)
  have hz := z.evaluates hC ⟨hA.mem, le_of_add_le_left hA.wires⟩ le_upTo true
  simp only [Slots.all, freshSlots, List.nil_append, List.append_nil, List.forall_mem_map]
  intro l hl
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hl
  obtain ⟨_, v, rfl⟩ := Var.exists_ix (hC.lengthQ ▸ hi)
  refine ⟨Env.temps_subset_writes, (hC.stableQ _ hl).memBase, ?_, le_rfl⟩
  rintro _ ⟨⟩
  have := hC.boundQ v
  refine ⟨hz.cast hz.eval.symm, le_trans ?_ hA.wires⟩
  rw [hz.eval, List.getElem_eq_getD (.lit 0), ← Var.loc]; dsimp only; omega

theorem loc_fresh {E : Env} {s t : Shape} {z : Arith} (hE : E.Q.length = Q.length) (v : Var Q t) :
    (Var.s (k' := s) v).loc (E.fresh z).Q = ((Access.mk (.mem (v.loc E.Q).base) z).bind (E.na + v.ix) 0 0).2 := by
  simp [Var.loc, Env.fresh, Slots.env, freshSlots, getElem?_mapSlots, hE, v.ix_lt, Slot.loc]

/-- The wires in scope are moved up and the number of new ones is computed. -/
theorem exec_fresh {E A C wd s} {r : R.Val} {w : W.Val} (z : Sz R W s.size) (hC : E.Models C n A wd Q r w) :
    let x := z.e.erase E; let k := x.addr ((freshSlots E x).env E).nd ((freshSlots E x).env E).na
    ∃ D, Exec ((freshSlots E x).block E Slot.setup ++ k.1) (temps E.nd E.na)
      ((A.fresh s.size).upTo z.e.peak) C D (z.e.addend true) ∧ k.2.eval D.aregs = s.size ∧
      ∀ {t} (v : Var Q t), ((Var.s (k' := s) v).loc (E.fresh x).Q).base.eval D.aregs =
        (v.loc E.Q).base.eval C.aregs + s.size := by
  have hA := within_upTo (A := A.fresh s.size) (n := z.e.peak)
  have hz := z.evaluates hC ⟨hA.mem, le_of_add_le_left hA.wires⟩ le_upTo true
  have valid := valid_freshSlots (z := z) hC
  obtain ⟨D₁, x₁, hat⟩ := Slots.exec_setup valid Env.temps_subset_writes
  have tmp : temps ((freshSlots E (z.e.erase E)).env E).nd ((freshSlots E (z.e.erase E)).env E).na ⊆ temps E.nd E.na :=
    temps_mono (Nat.le_add_right ..) (Nat.le_succ_of_le (Nat.le_add_right ..))
  obtain ⟨D, x₂, val, -⟩ := ((hz.weaken.congr x₁.agree).mono (Nat.le_add_right ..)
    (Nat.le_succ_of_le (Nat.le_add_right ..))).exec_addr
  replace hat := Slots.at_congr valid hat (tmp.trans Env.temps_subset_writes) (Set.disjoint_left.2 <| by
    rintro ⟨_ | _ | _, _⟩ <;> simp [slotRegs, Slots.env] <;> index_bound) x₂.agree
  refine ⟨D, x₁.append (x₂.enlarge tmp), val, fun v => ?_⟩
  have := hat v.ix (.fixed ⟨.mem (v.loc E.Q).base, z.e.erase E⟩)
    (by simp [Slots.all, freshSlots, Var.loc, hC.lengthQ, v.ix_lt]) 0
  exact loc_fresh hC.lengthQ v ▸ (Loc.base_of_site this).trans (congrArg _ hz.eval)

section Fresh

variable {E : Env} {A : Bounds} {C D : Store} {wd : ℕ} {s : Shape} {x : Arith} {r : R.Val} {w : W.Val}
  (hC : E.Models C n A wd Q r w) (hD : Agree (temps E.nd E.na) C D)
  (base : ∀ {t} (v : Var Q t), ((Var.s (k' := s) v).loc (E.fresh x).Q).base.eval D.aregs =
    (v.loc E.Q).base.eval C.aregs + s.size)
include hC

include hD in
theorem writes_fresh : (E.fresh x).writes D n W ⊆ E.writes C n W :=
  hC.writes_eq (hD.mono Env.temps_subset_writes) n ▸ Set.union_subset_union_right _
    (Env.scratch_mono (Nat.le_add_right ..) (by simp [Env.fresh, Slots.env]; omega) le_rfl le_rfl)

include base

/-- The new wires are the first qubits; the others have moved up. -/
theorem placement_fresh : Comp.placement (window D (s :: Q) (E.fresh x).Q) (s.size + numQubits Q) (s.size + wd) =
    Comp.liftAbove s.size (Comp.placement (window C Q E.Q) (numQubits Q) wd) := by
  refine Comp.placement_eq_liftAbove (fun j hj => by simp [window, Env.fresh, hj, Loc.base]) fun j hj => ?_
  obtain ⟨_, v, j, hj', rfl⟩ := exists_wire hj
  rw [← Nat.add_assoc, ← Var.first, window_first _ (E.length_fresh hC.lengthQ x) hj', base, Comp.placement_of_lt hj,
    window_first _ hC.lengthQ hj', Nat.add_right_comm]

include hD in
theorem models_fresh : (E.fresh x).Models D n (A.fresh s.size) (s.size + wd) (s :: Q) r w := by
  have len := E.length_fresh (s := s) hC.lengthQ x
  refine ((hC.temps hD).raise (nd := (E.fresh x).nd) (na := (E.fresh x).na) (Nat.le_add_right ..)
    (by simp [Env.fresh, Slots.env]; omega)).wires (L := (E.fresh x).Q) (fun l hl => ?stable) ?bound len
    (placement_fresh hC base ▸ hC.placed.liftAbove _)
  case stable =>
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hl
    obtain ⟨_, v, rfl⟩ := Var.exists_ix (len ▸ hi)
    rw [List.getElem_eq_getD (.lit 0), ← Var.loc]
    cases v with
    | z => exact nofun
    | s v =>
      rw [loc_fresh hC.lengthQ]
      refine Slot.bind_stable ((Loc.Stable.getD hC.stableQ v.ix).memBase.mono (writes_fresh hC hD)) ?_
      have := v.ix_lt; have := hC.na_pos
      exact not_or.2 ⟨Set.disjoint_right.1 (hC.temps hD).disjointTemps (by simp),
        not_or.2 ⟨by simp [Env.fresh, Slots.env, Slots.all, freshSlots, hC.lengthQ]; omega, by omega⟩⟩
  case bound =>
    rintro _ (_ | v)
    · simp [Var.loc, Env.fresh, Loc.base]
    · have := hC.boundQ v
      rw [base]; omega

end Fresh

public theorem fresh (s : Shape) (z : Sz R W s.size) (pos : 0 < s.size)
    (H : Realizes (s :: Q) c d n h B) (hB : ∀ E A p r w w', freshCost E A z +
      B (E.fresh (z.e.erase E)) (A.fresh s.size) p r w w' ≤ B' E A p r w w') :
    Realizes Q (fun E => freshCode E (z.e.erase E) (c (E.fresh (z.e.erase E))))
      (fun r w => withFresh s.size (numQubits Q) (d r w)) n (Code.allocSpace s.size + h) B' := by
  intro E A p wd C r w hC
  obtain ⟨D, x, val, base⟩ := exec_fresh z hC
  refine x.runs temps_le fun m hm => (Code.Runs.alloc pos val (N := ⟨(E.fresh (z.e.erase E)).writes D n W, h⟩)
    (Or.inr (Or.inr rfl)) ⟨writes_fresh hC x.agree, le_add_self⟩ le_rfl
    ((H.runs (models_fresh hC x.agree base) le_rfl).mono fun w' F c ⟨h, _, le⟩ =>
      ⟨(h.scratch (Agree.setAddr (Or.inr rfl) 0)).holdsW,
        le_trans (by simp only [freshCost] at hm ⊢; omega) (hB E A p r w w')⟩)).congr ?_
  simp only [Comp.withFresh, Comp.withQubits, Comp.place, Comp.rename_bind, Comp.rename_alloc, Comp.rename_free,
    Comp.rename_done, Comp.rename_rename]
  exact congrArg (fun ρ => ITree.bind _ fun _ => ITree.bind (Comp.rename ρ _) _)
    (placement_fresh hC base ▸ hC.placed.exchange_comp _)

end Realizes

end Crypto.Lang
