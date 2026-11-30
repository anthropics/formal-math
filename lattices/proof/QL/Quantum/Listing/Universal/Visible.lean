/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.Uniform.Template.Acts
public import QLStatement.Base.Routines.Universal
import QL.Quantum.Uniform.Staged.QForms
import QL.Quantum.Stages.Rules.Forms
import QL.Comb.List.Basic
import QL.Quantum.Listing.Universal.Gate

/-! # A gate on visible wires that is part of the input (proof of P02 Fact 19.2;
P03, proof of Lemma 18.8, first step)

The gates that permute the basis states are computed. For each kind of the other gates a gate of this kind is applied
to a blank register, which is exchanged with the wires of the given gate if it is of this kind, and with spare wires
if not (`Universal.Kind.apply`). -/

public section

namespace QL

open Crypto Matrix Ket
open Gate (read put)

/-! ## What a gate does to the wires -/

namespace HGate

variable {ι ρ : Type} [DecidableEq ι]

/-- The permutation of the basis states, if the gate is classical and names no register. -/
@[expose] def flip : HGate ι ρ → (ι → Bool) → ι → Bool
  | gate (.xor c fuel ins outs), y => Gate.flip c fuel ins outs y
  | ccx cs t, y => Function.update y t (y t ^^ cs.all y)
  | _, y => y

/-- The gate of the kind `s` with the controls `ins` on the wires `outs`. -/
@[expose]
noncomputable def _root_.QL.HSlot.act (E : HEnv) (s : HSlot) (ins outs : List ι) (ψ : (ι → Bool) → ℂ) (y : ι → Bool) :
    ℂ := ∑ u, s.mat E (read _ ins y) (read _ outs y) u * ψ (put outs u y)

/-- The action on the wires; a gate that names a register is taken to do nothing. -/
@[expose] noncomputable def onWires (E : HEnv) (g : HGate ι ρ) (ψ : (ι → Bool) → ℂ) (y : ι → Bool) : ℂ :=
  g.slot.elim (ψ (g.flip y)) fun s => s.1.act E s.2.1 s.2.2 ψ y

theorem act_eq_onWires [DecidableEq ρ] {a o : ℕ} {β : HBox a o} {g : HGate ι ρ} (h : g.regs = []) (ψ p) :
    g.act β ψ p = g.onWires β.env (fun y => ψ (y, p.2)) p.1 := by
  rcases g with (_ | _ | _ | _ | _) | _ | _ | _
  case call | zero | swap => cases h
  case gate.xor | gate.ccx => rfl
  all_goals exact act_slot rfl ..

theorem onWires_of_regs (E : HEnv) {g : HGate ι ρ} (h : g.regs ≠ []) (ψ) : g.onWires E ψ = ψ := by
  rcases g with (_ | _ | _) | _ | _ | _ <;> first | exact (h rfl).elim | rfl

theorem WF.flip_flip [HMode] [Phase] {a o : ℕ} {g : HGate ι ρ} (h : g.WF a o) : g.flip.Involutive := fun y => by
  rcases g with (_ | _ | _ | _ | ⟨cs, t⟩) | _ | _ | _ <;> try rfl
  · exact Gate.flip_flip (al := .both ⊥) h y
  · simp [flip, Gate.all_update h.2.2]

theorem flip_of_slot {g : HGate ι ρ} {s} (h : g.slot = some s) (y) : g.flip y = y := by
  rcases g with (_ | _ | _) | _ | _ | _ <;> first | rfl | cases h

end HGate

section
variable {Γ : Ctx} {n k : Γ.ι → ℕ} {x : ∀ i, Fin (n i) → Bool} {l : ∀ i, List (Fin (n i))}

@[poly] theorem Poly.hgate_read (hk : PolyU Γ k) (hl : Poly Γ l) (hx : Poly Γ x) :
    Poly Γ fun i => Gate.read (k i) (l i) (x i) := by
  refine .lam (.fin hk) ?_
  poly [Gate.read]

@[poly] theorem Poly.hgate_put {u : ∀ i, Fin (k i) → Bool} (hl : Poly Γ l) (hu : Poly Γ u) (hx : Poly Γ x) :
    Poly Γ fun i => Gate.put (l i) (u i) (x i) := by
  refine .lam hx.enum_of_fun ?_
  have := hu.ofFn_fun
  poly [Gate.put]

@[poly] theorem Poly.hgate_flip {ρ : Γ.ι → Type} [∀ i, Enc (ρ i)] {g : ∀ i, HGate (Fin (n i)) (ρ i)} (hg : Poly Γ g)
    (hx : Poly Γ x) : Poly Γ fun i => (g i).flip (x i) := by
  refine HGate.polySplit (F := fun i g => g.flip (x i)) hg ?_ hx.weaken hx.weaken hx.weaken
  have view {i} (g : Gate (Fin (n i))) : g.view.elim (fun _ => x i) (Sum.elim (fun _ => x i) (Sum.elim (fun p =>
      Gate.flip p.1 p.2.1.n p.2.2.1 p.2.2.2 (x i)) (Sum.elim (fun _ => x i) fun p =>
        Function.update (x i) p.2 (x i p.2 ^^ p.1.all (x i))))) = (HGate.gate g : HGate _ (ρ i)).flip (x i) := by
    cases g <;> rfl
  exact Poly.congr (sum_elim (gate_view var) hx.weaken⁺ (sum_elim var hx.weaken⁺ (sum_elim var
    (gate_flip var.fst var.snd.fst var.snd.snd.fst var.snd.snd.snd hx.weaken⁺) (sum_elim var hx.weaken⁺ (by poly)))))
    fun p => view p.2.1

end

/-! ## The spare wires -/

namespace HSlot

/-- The number of spare wires. -/
@[expose] def width (l : List HSlot) : ℕ := (l.map o).sum

theorem Lists.width [HMode] [Phase] {l : List HSlot} (h : Lists l) {Γ : Ctx} : PolyU Γ fun _ => width l :=
  .of_bd (h.poly.list_map (o.poly .var)).nat_list_sum
    (h.bd.of_le fun _ => List.sum_le_sum fun _ _ => Nat.le_add_left ..)

/-- The spare wires for a gate of the kind `s`. -/
@[expose] def spares (m : ℕ) (s : HSlot) : List (Fin m) := (List.finRange m).take s.o

private theorem length_spares {l : List HSlot} {s : HSlot} (h : s ∈ l) : (spares (width l) s).length = s.o := by
  simpa [spares, width] using List.le_sum_of_mem (List.mem_map_of_mem h)

theorem nodup_spares {m : ℕ} {s : HSlot} : (spares m s).Nodup := (List.nodup_finRange _).sublist (List.take_sublist ..)

/-- A gate of the kind `s` on the spare wires, if there are enough. -/
@[expose] noncomputable def spare (E : HEnv) (m : ℕ) (s : HSlot) : Matrix (Fin m → Bool) (Fin m → Bool) ℂ :=
  if h : (spares m s).length = s.o then (Gate.part h nodup_spares).lift (s.mat E fun _ => false) else 1

/-- What the first `k` gates do to the spare wires if the given gate is of the kind `t`. -/
@[expose] noncomputable def spent (E : HEnv) (l : List HSlot) (t : Option HSlot) :
    ℕ → Matrix (Fin (width l) → Bool) (Fin (width l) → Bool) ℂ
  | 0 => 1
  | k + 1 => (if t.map l.idxOf = some k then 1 else spare E _ (l.getD k h)) * spent E l t k

theorem isUnitary_spent (E : HEnv) (l : List HSlot) (t : Option HSlot) : ∀ k, IsUnitary (spent E l t k)
  | 0 => .one
  | k + 1 => by
    refine .mul ?_ (isUnitary_spent E l t k)
    unfold spare
    split_ifs
    exacts [.one, Lens.lift_unitary _ (isUnitary_mat ..), .one]

end HSlot

/-! ## One gate of each kind -/

open Universal Staged
open scoped Kronecker

namespace HSlot

variable {l : List HSlot} {n : ℕ} {O H : Type}

/-- The `k`-th kind of the list. -/
@[expose, reducible] noncomputable def kind (E : HEnv) (l : List HSlot) (k : Fin l.length) : Kind (width l) :=
  ⟨l[k].a, l[k].o, l[k].mat E, Fin.castLE (List.le_sum_of_mem (List.mem_map_of_mem (List.getElem_mem _)))⟩

/-- The kind of a gate, its controls and its other wires. -/
abbrev Placed (n : ℕ) : Type := HSlot × List (Fin n) × List (Fin n)

/-- The gate `c`, if it is of the `k`-th kind. -/
@[expose] def due (l : List HSlot) (c : Option (Placed n)) (k : ℕ) : Option (Placed n) := c.filter (l.idxOf ·.1 = k)

/-- Its wires. -/
@[expose] def wires [NeZero n] (E : HEnv) (l : List HSlot) (c : Option (Placed n)) (k : Fin l.length) :
    (kind E l k).Wires n := (due l c k).map fun x => (fun i => x.2.1.getD i 0, fun i => x.2.2.getD i 0)

/-- The gate is of a kind in `l` and has as many different wires as the kind asks. -/
@[expose] def Fits (l : List HSlot) (x : Placed n) : Prop :=
  x.1 ∈ l ∧ x.2.1.length = x.1.a ∧ x.2.2.length = x.1.o ∧ x.2.2.Nodup ∧ x.2.1.Disjoint x.2.2

/-- The wires on which the gate of the `k`-th kind acts, as a part of the register, and its controls. -/
private theorem exists_lens [NeZero n] {c : Option (Placed n)} (fits : ∀ x ∈ c, Fits l x)
    (k : Fin l.length) : ∃ L : Lens (Visible (width l) n O) (Fin l[k].o → Bool),
      (∀ z, L.get z = (due l c k).elim (Gate.read _ (spares _ l[k]) z.1) fun x => Gate.read _ x.2.2 z.2.1) ∧
      (∀ z u, L.put z u = (due l c k).elim (Gate.put (spares _ l[k]) u z.1, z.2) fun x =>
        (z.1, Gate.put x.2.2 u z.2.1, z.2.2)) ∧
      (∀ E z, (kind E l k).take (wires E l c k) z = (L.put z fun _ => false, L.get z)) ∧
      (∀ E (z : Visible (width l) n O), (wires E l c k).elim (fun _ => false) (z.2.1 ∘ ·.1) =
        (due l c k).elim (fun _ => false) fun x => Gate.read l[k].a x.2.1 z.2.1) ∧
      (∀ z u, ∀ x ∈ due l c k, Gate.read l[k].a x.2.1 (L.put z u).2.1 = Gate.read l[k].a x.2.1 z.2.1) ∧
      ∀ x ∈ due l c k, l[k] = x.1 := by
  have listed {m} (f : Fin m → Fin n) : (fun i : Fin m => (List.ofFn f).getD i 0) = f := funext fun i => by simp
  unfold wires
  rcases e : due l c k with _ | ⟨s, ins, outs⟩
  · have spare E : spares (width l) l[k] = .ofFn (kind E l k).idle :=
      List.ext_getElem (by simpa using length_spares (List.getElem_mem _)) fun _ _ _ => by simp [spares]; rfl
    refine ⟨(Gate.part (length_spares (List.getElem_mem _)) nodup_spares).fst, fun _ => rfl, fun _ _ => rfl,
      fun E z => ?_, fun _ _ => rfl, nofun, nofun⟩
    change _ = ((Gate.put (spares _ l[k]) _ z.1, z.2), Gate.read _ (spares _ l[k]) z.1)
    rw [spare E, Gate.put_ofFn (e := (kind E l k).idle) fun _ _ e => Fin.ext (congrArg Fin.val e :),
      Gate.read_ofFn]
    rfl
  · obtain ⟨mem, turn⟩ := Option.filter_eq_some_iff.1 e
    obtain ⟨-, hi, ho, nodup, apart⟩ := fits _ mem
    obtain rfl : l[k] = s := by simp [← of_decide_eq_true turn]
    dsimp only at hi ho nodup apart
    obtain ⟨ins, rfl⟩ := List.exists_ofFn hi
    obtain ⟨outs, rfl⟩ := List.exists_ofFn ho
    refine ⟨(Gate.part ho nodup).fst.snd, fun _ => rfl, fun _ _ => rfl, fun E z => ?_, fun E z => ?_, ?_, ?_⟩
    · change _ = ((z.1, Gate.put (.ofFn outs) _ z.2.1, z.2.2), Gate.read _ (.ofFn outs) z.2.1)
      rw [Gate.put_ofFn (List.nodup_ofFn.1 nodup), Gate.read_ofFn]
      simp only [Option.map_some, Kind.take, listed, Function.comp_def]
    · simp only [Option.map_some, Option.elim_some, listed, Gate.read_ofFn, Function.comp_def]
    · rintro z u _ ⟨⟩
      exact Gate.read_put_of_disjoint apart u
    · rintro _ ⟨⟩
      rfl

variable [NeZero n] [Fintype O] [Fintype H] (E : HEnv) {c : Option (Placed n)} (fits : ∀ x ∈ c, Fits l x)
include fits

/-- The gate of the `k`-th kind is applied to the wires of `c` if these are of this kind, else to spare wires. -/
private theorem apply_mulVec (k : Fin l.length) (Φ : Visible (width l) n O × H → ℂ) (p) :
    (((kind E l k).apply (wires E l c k)).mat *ᵥ Φ) p = (due l c k).elim
      ((spare E _ l[k] *ᵥ fun z => Φ ((z, p.1.2), p.2)) p.1.1)
      fun x => x.1.act E x.2.1 x.2.2 (fun y => Φ ((p.1.1, y, p.1.2.2), p.2)) p.1.2.1 := by
  classical
  obtain ⟨L, get, put, take, controls, keeps, same⟩ := exists_lens (O := O) fits k
  have taken (z' u z) : (z', u) = (L.put z fun _ => false, L.get z) ↔ L.get z' = (fun _ => false) ∧ z = L.put z' u :=
    ⟨fun e => by cases e; simp, fun e => by rw [e.2, L.put_put, L.get_put, ← e.1, L.put_get]⟩
  have acts : (((kind E l k).apply (wires E l c k)).mat *ᵥ Φ) p = ∑ u, l[k].mat E
      ((due l c k).elim (fun _ => false) fun x => Gate.read l[k].a x.2.1 (L.put p.1 fun _ => false).2.1)
      (L.get p.1) u * Φ (L.put p.1 u, p.2) := by
    simp only [Kind.apply, mat_seq, mat_beside, mat_guided, mat_adj, mat_writes, mat_step, ← mulVec_mulVec,
      funext (take E), controls]
    rw [Ket.kronecker_one_mulVec_apply, conjTranspose_funMatrix_mulVec]
    simp only [Hole.ctl_mulVec_apply]
    simp only [mulVec, dotProduct, of_apply, Fintype.sum_prod_type, kroneckerMap_apply, funMatrix_apply, one_apply,
      taken]
    simp [-Prod.mk.injEq]
    simp only [← Fintype.sum_prod_type', Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [acts]
  rcases e : due l c k with _ | x
  · simp only [get, put, e, Option.elim_none]
    rw [spare, dite_eq_left (length_spares (s := l[k]) (List.getElem_mem _)), Lens.lift_mulVec]
    rfl
  · have kept := keeps p.1 (fun _ => false) x e
    simp only [Option.elim_some, kept]
    simp only [get, put, e, Option.elim_some]
    exact congrArg (HSlot.act E · _ _ (fun y => Φ ((p.1.1, y, p.1.2.2), p.2)) p.1.2.1) (same x e)

/-- The gate acts on its wires; the spare wires are left behind. -/
theorem applyAll_mulVec (Φ : ((Fin n → Bool) × O) × H → ℂ) (p) :
    ((applyAll (kind E l) (wires E l c) l.length).mat *ᵥ Φ) p =
      (spent E l (c.map (·.1)) l.length *ᵥ ket fun _ => false) p.1.1 * c.elim (Φ (p.1.2, p.2)) fun x =>
        x.1.act E x.2.1 x.2.2 (fun y => Φ ((y, p.1.2.2), p.2)) p.1.2.1 := by
  classical
  suffices all : ∀ k ≤ l.length, ∀ p, ((applyAll (kind E l) (wires E l c) k).mat *ᵥ Φ) p =
      (spent E l (c.map (·.1)) k *ᵥ ket fun _ => false) p.1.1 * (c.filter (l.idxOf ·.1 < k)).elim (Φ (p.1.2, p.2))
        fun x => x.1.act E x.2.1 x.2.2 (fun y => Φ ((y, p.1.2.2), p.2)) p.1.2.1 by
    rw [all _ le_rfl]
    rcases c with _ | x
    · rfl
    · simp [Option.filter, List.idxOf_lt_length_of_mem (fits x rfl).1]
  intro k hk
  induction k with
  | zero =>
    intro p
    rw [applyAll, mat_beside, Ket.kronecker_one_mulVec_apply]
    cases c <;> simp [spent, mulVec, dotProduct, funMatrix_apply, Prod.ext_iff (x := p.1), ite_and, one_apply,
      -mul_ite, -ite_mul] <;> split_ifs <;> simp [*]
  | succ k ih =>
    intro p
    have lt : k < l.length := hk
    have kth : l[k]?.getD .h = l[k] := by simp [lt]
    have scaled (M : Matrix (Fin (width l) → Bool) (Fin (width l) → Bool) ℂ) (v : _ → ℂ) (κ : ℂ) :
        (M *ᵥ fun z => v z * κ) p.1.1 = (M *ᵥ v) p.1.1 * κ := by simp [mulVec, dotProduct, Finset.sum_mul, mul_assoc]
    rw [applyAll, dite_eq_left lt, mat_seq, ← mulVec_mulVec, apply_mulVec E fits, funext (ih lt.le)]
    generalize (ket fun _ => false : (Fin (width l) → Bool) → ℂ) = blank
    rcases c with _ | x
    · simp [due, spent, kth, ← mulVec_mulVec, scaled]
    · rcases lt_trichotomy (l.idxOf x.1) k with h | rfl | h
      · simp [due, spent, kth, ← mulVec_mulVec, Option.filter, h, h.ne, h.le, scaled]
      · simp [due, spent, HSlot.act, Option.filter, Finset.mul_sum, mul_left_comm]
      · simp [due, spent, kth, ← mulVec_mulVec, Option.filter, h.ne', h.not_gt, h.not_ge, scaled]

end HSlot

section
variable [HMode] [Phase] {Q : QCtx} {a o r : Q.par.ι → ℕ} {l : List HSlot} {n : Q.all.ι → ℕ} [∀ j, NeZero (n j)]
  {O : Q.all.ι → Type} [∀ j, Enc (O j)] [∀ j, Enc.Injective (O j)] (hQ : Q.Ok) (hr : PolyU Q.par r) (hl : HSlot.Lists l)
  (hn : PolyU Q.all n) (hO : Q.Reg O) {c : ∀ j, Option (HSlot.Placed (n j))} (hc : Poly Q.all c)
  (fits : ∀ j, ∀ x ∈ c j, HSlot.Fits l x)
include hQ hl hn hO

omit [∀ j, NeZero (n j)] [∀ j, Enc.Injective (O j)] in
private theorem reg_visible : Q.Reg fun j => Visible (HSlot.width l) (n j) (O j) :=
  (QCtx.Reg.pi (.fin (hQ.poly hl.width)) .bool).prod ((QCtx.Reg.pi (.fin hn) .bool).prod hO)

include hr hc fits

/-- The exchanges are read from the input; the gate is fixed by the parameters. -/
private theorem HStg.applyKind {k : Q.par.ι → Fin l.length} (hk : PolyU Q.par fun i => k i) :
    HStg Q False a o (fun _ => 4) (fun _ => 0) r (.when (A := fun j => Visible (HSlot.width l) (n j) (O j)) ⊤)
      (.when ⊤) fun 𝓑 j => (HSlot.kind 𝓑.env l (k (Q.π j))).apply (HSlot.wires 𝓑.env l (c j) (k (Q.π j))) := by
  classical
  let s i : HSlot := l[k i]
  have hs : Poly Q.par s := ((hl.poly.list_getElem?_un hk).option_getD (.const .h)).congr fun _ => by simp [s]
  have small i : (s i).a + (s i).o ≤ (l.map fun s => s.a + s.o).sum :=
    List.le_sum_of_mem (List.mem_map_of_mem (List.getElem_mem _))
  have ha : PolyU Q.par fun i => (s i).a :=
    .of_bd (HSlot.a.poly hs) (hl.bd.of_le fun i => (Nat.le_add_right ..).trans (small i))
  have ho : PolyU Q.par fun i => (s i).o :=
    .of_bd (HSlot.o.poly hs) (hl.bd.of_le fun i => (Nat.le_add_left ..).trans (small i))
  let due j := HSlot.due l (c j) (k (Q.π j))
  let spares j := HSlot.spares (HSlot.width l) (s (Q.π j))
  have data : Poly Q.all due ∧ Poly Q.all spares :=
    ⟨hc.option_filter ((Poly.list_idxOf Poly.var.fst hl.poly).eq (PolyU.toPoly (hQ.poly hk)).weaken),
      .list_take_un (hQ.poly ho) (PolyEnum.fin hl.width)⟩
  have controls := hQ.poly ha
  have others := hQ.poly ho
  have hA := reg_visible hQ hl hn hO
  have hS : Q.Reg fun j => Fin (s (Q.π j)).o → Bool := .pi (.fin others) .bool
  choose L get put taken read _ _ using fun j => HSlot.exists_lens (O := O j) (fits j) (k (Q.π j))
  let blank j (z : Visible (HSlot.width l) (n j) (O j)) := (L j).get z = fun _ => false
  have occ : Q.Occ _ fun j (z : Visible _ (n j) (O j) × (Fin (s (Q.π j)).o → Bool)) => blank j z.1 ∧ True :=
    (QCtx.Occ.of_small (hA.prod hS)).mono fun _ _ _ => trivial
  have take := (QStg.map (rev := True) (P := ⊤) hQ (.of_small hA) occ
    (f := fun j z => ((L j).put z fun _ => false, (L j).get z)) (fun j z => (L j).put z.1 z.2)
    (by simp only [get, put]; poly) (by simp only [put]; poly) (fun j z _ => by simp)
    (fun j z _ => ⟨(L j).get_put .., trivial⟩) fun _ j z hz => ⟨(L j).put z.1 z.2, trivial, fun z' =>
      ⟨fun e => by simp [← e], fun e => by rw [e, (L j).put_put, (L j).get_put, ← hz.1, (L j).put_get]⟩⟩).writesCopy
    (v := fun _ => Prod.snd) Poly.var.snd
  have occ' : Q.Occ _ blank := (QCtx.Occ.of_small hA).mono fun _ _ _ => trivial
  have bits : Poly (Q.all.ext _ blank) fun p =>
      (due p.1).elim (fun _ => false) fun x => Gate.read (s (Q.π p.1)).a x.2.1 p.2.1.2.1 := by poly
  have gate := HStg.guided (P := fun _ _ _ => True) (P' := fun _ _ _ => True) (C := fun 𝓑 j z => .step
    ((s (Q.π j)).mat 𝓑.env ((due j).elim (fun _ => false) fun x => Gate.read _ x.2.1 z.2.1) ⊗ₖ 1)) hQ occ'
    (.slot (Q := Q.ext _ blank) (a := a) (o := o) (hQ.ext occ'.small) hs ha ho
      (fun i => (hl.mem _).1 (List.getElem_mem _)) bits hr)
  refine (((HStg.small take.oneWay hr).seq (gate.seq (.small take.adj hr))).steps (.const 1) (by simp)
    (by simp)).congr fun 𝓑 j => ?_
  simp only [Kind.apply, funext (taken j 𝓑.env), read]
  congr 3
  funext z
  congr 1
  ext p q
  simp [one_apply, s, due]

/-- One gate of each kind. -/
theorem HStg.applyAll : HStg Q False a o (fun _ => 1) (fun _ => 0) r
    (.when (A := fun j => (Fin (n j) → Bool) × O j) ⊤) (.when ⊤)
    fun 𝓑 j => applyAll (HSlot.kind 𝓑.env l) (HSlot.wires 𝓑.env l (c j)) l.length := by
  have hA := reg_visible hQ hl hn hO
  have count : PolyU Q.par fun _ => l.length := hl.poly.un_length
  have fresh := QStg.map (rev := False) (P := ⊤) (P' := ⊤) hQ (.of_small ((QCtx.Reg.pi (.fin hn) .bool).prod hO))
    (.of_small hA) (f := fun _ z => (fun _ => false, z)) (fun _ z => z.2)
    (.mk (.lam (.fin hl.width) (.const false)) .var) Poly.var.snd (fun _ _ _ => rfl) (fun _ _ _ => trivial) nofun
  have round := HStg.applyKind (Q := Q.round fun _ => l.length) (a := fun p => a p.1) (o := fun p => o p.1)
    (hQ.round _) hr.weaken hl hn.weaken hO.extPar hc.weaken (fun p => fits p.1) (k := fun p => ⟨p.2.1.n, p.2.2⟩) .var
  have all := HStg.chain (Q := Q) (S := fun _ j _ => Visible (HSlot.width l) (n j) (O j))
    (σ := fun 𝓑 j _ => Codes.when (A := fun j => Visible (HSlot.width l) (n j) (O j)) ⊤ 𝓑 j)
    (a := a) (o := o) (r := r) (M := fun _ _ => 4) (d := fun _ _ => 0)
    (E := fun 𝓑 j => Universal.applyAll (HSlot.kind 𝓑.env l) (HSlot.wires 𝓑.env l (c j))) count (fun _ _ _ => rfl)
    (.small fresh hr) (V := fun 𝓑 j i => if h : i < l.length then
      (HSlot.kind 𝓑.env l ⟨i, h⟩).apply (HSlot.wires 𝓑.env l (c j) ⟨i, h⟩) else beside (.map id))
    (round.congr fun _ p => .symm (dite_eq_left (show p.2.1.n < l.length from p.2.2)))
    fun _ _ _ => Tally.add_sum_mem
  exact all.mono ((PBd.const 1).add (count.bd.mul (.const 5))) (fun _ => by simp) fun _ => by simp

end

end QL
