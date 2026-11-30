/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.Built.Universal.Control
public import QL.Quantum.Listing.Universal.Visible
import QL.Quantum.Uniform.Rules

/-! # A gate or a call that the input names is carried out (proof of P03 Lemma 18.8, first step)

Controlled swaps exchange the register on which a step acts with the last register, and undo this exchange afterward. -/

public section

namespace QL

open Crypto Matrix Ket Hole

namespace HActs

variable [HMode] [Phase] {Q : QCtx} {a o : Q.par.ι → ℕ} {A : Q.all.ι → Type} [∀ j, Enc (A j)]
  [∀ j, Fintype (A j)]
  {R : Q.par.ι → ℕ} [∀ j, DecidableEq (A j)] (hQ : Q.Ok) (hA : Q.Reg A) (allow : HMode.allow)
include hQ hA allow

/-- The register `k`, if any, and the last one are exchanged. -/
@[expose] def _root_.QL.Hole.swapLast {R : ℕ} (k : Option (Fin R)) : Equiv.Perm (Fin (R + 1)) :=
  k.elim (.refl _) fun k => .swap k.castSucc (Fin.last R)

theorem swap [∀ j, Enc.Injective (A j)] (hR : PolyU Q.par R) {k : ∀ j, A j → Option (Fin (R (Q.π j)))}
    (hk : Poly (Q.on A) fun p => k p.1 p.2.1) :
    HActs Q a o (fun i => R i + 1) fun _ j Φ p => Φ (p.1, p.2 ∘ swapLast (k j p.1)) := by
  have ok := hQ.round R
  have one : HActs (Q.round R) (fun p => a p.1) (fun p => o p.1) (fun p => R p.1 + 1) (A := fun _ => Bool)
      fun _ p Φ q => Φ (q.1, bif q.1 then q.2 ∘ Equiv.swap (Fin.castSucc ⟨p.2.1.n, p.2.2⟩) (Fin.last _) else q.2) :=
    ⟨_, .swap ok hR.un_succ.weaken (k := fun p => Fin.castSucc ⟨p.2.1.n, p.2.2⟩) (k' := fun _ => Fin.last _) .var
      hR.weaken (fun _ => (Fin.castSucc_lt_last _).ne) allow, fun _ _ p Φ => by
        classical
        rw [Staged.mat_map]
        refine funMatrix_mulVec ?_ ?_ Φ <;> rintro ⟨_ | _, h⟩ <;> simp [Function.comp_def]⟩
  have step := anc ok hA.extPar .bool hR.un_succ.weaken (f := fun p x => decide ((k p.1 x).map Fin.val = some p.2.1.n))
    ((((hk.feed (f := k) Ctx.Le.refl.ext.ext .var fun _ => trivial).option_map Poly.var.fin_val).eq
      (PolyU.toPoly Poly.var.weaken).some).decide) (one.idle ok hA.extPar) fun _ _ _ h p hp => have := h _ hp; this
  refine (iter hQ hA hR.un_succ hR step
    (M := fun _ j l Φ p => Φ (p.1, p.2 ∘ swapLast ((k j p.1).filter (·.1 < l))))
    (fun 𝓑 j Φ => funext fun p => ?_) fun 𝓑 j l hl Φ => funext fun p => ?_).congr fun 𝓑 j Φ => funext fun p => ?_
  · cases k j p.1 <;> rfl
  · dsimp only
    cases k j p.1 with
    | none => simp [swapLast]
    | some x =>
      rcases lt_trichotomy x.1 l with h | rfl | h
      · simp [swapLast, h, h.ne, h.le, Option.filter]
      · simp [swapLast, Option.filter]
      · simp [swapLast, h.ne', h.not_gt, h.not_ge, Option.filter]
  · cases k j p.1 <;> simp [Option.filter]

open Classical in
/-- The involution `f` is applied if the last register holds zero. -/
theorem zero [∀ j, Enc.Injective (A j)] (hR : PolyU Q.par R) {f : ∀ j, A j → A j}
    (hf : Poly (Q.on A) fun p => f p.1 p.2.1) (inv : ∀ j, (f j).Involutive) : HActs Q a o (fun i => R i + 1)
      fun 𝓑 j Φ p => Φ (if p.2 (Fin.last _) = 𝓑.blank then f j p.1 else p.1, p.2) := by
  have one : HActs Q a o (fun i => R i + 1) (A := fun _ => Bool)
      fun 𝓑 _ Φ q => Φ (q.1 ^^ decide (q.2 (Fin.last _) = 𝓑.blank), q.2) :=
    ⟨_, .test hQ hR.un_succ (k := fun _ => Fin.last _) hR allow fun _ => trivial, fun _ _ _ Φ => by
      rw [Staged.mat_map]
      refine funMatrix_mulVec ?_ ?_ Φ <;> intro q <;> simp⟩
  have mid := perm (a := a) (o := o) hQ (hA.prod .bool) hR.un_succ
    (f := fun j z => (bif z.2 then f j z.1 else z.1, z.2))
    (by poly)
    fun j ⟨x, b⟩ => by cases b <;> simp [inv j x]
  refine (anc hQ hA .bool hR.un_succ (f := fun _ _ => false) (.const _)
    (((one.idle hQ hA).comp mid).comp (one.idle hQ hA))
    fun _ _ _ h p hp => by simpa using h _ hp).congr fun 𝓑 j Φ => funext fun p => ?_
  by_cases h : p.2 (Fin.last _) = 𝓑.blank <;> simp [h]

end HActs

section Data
variable {B o : ℕ} {α : Type} (g : Option (Op B)) (x : Fin (B + 1) → Bool)

/-- By cases on the kind of step; `d` stands for the steps that name no register. -/
@[expose] def Hole.byKind (d : α) (fresh : Fin (B + 1) → α)
    (call : Bool × List (Fin (B + 1)) × List (Fin (B + 1)) × Fin (B + 1) → α) (zero : Fin (B + 1) × Fin (B + 1) → α)
    (swap : Fin (B + 1) × Fin (B + 1) × Fin (B + 1) → α) : α :=
  g.elim d (Sum.elim fresh fun g => g.view.elim (fun _ => d) (Sum.elim call (Sum.elim zero swap)))

/-- The register that is exchanged with the last one first. -/
@[expose] def Hole.firstReg : Option (Fin (B + 1)) :=
  byKind g none some (fun c => some c.2.2.2) (fun c => some c.1) fun c => bif x c.1 then some c.2.1 else none

/-- The register that is exchanged with the last one after the call, the test or the first exchange. -/
@[expose] def Hole.secondReg : Option (Fin (B + 1)) :=
  byKind g none (fun _ => none) (fun c => some c.2.2.2) (fun c => some c.1) fun c => bif x c.1 then some c.2.2 else none

/-- The third of the exchanges with the last register that make up a controlled swap of two registers. -/
@[expose] def Hole.thirdReg : Option (Fin (B + 1)) :=
  byKind g none (fun _ => none) (fun _ => none) (fun _ => none) fun c => bif x c.1 then some c.2.1 else none

/-- The wires after a test for zero has flipped its wire. -/
@[expose] def Hole.flipZero : Fin (B + 1) → Bool :=
  byKind g x (fun _ => x) (fun _ => x) (fun c => Function.update x c.2 (!x c.2)) fun _ => x

/-- The output wires of a call are exchanged with the further wires. -/
@[expose] def Hole.swapOutputs (z : (Fin (B + 1) → Bool) × (Fin o → Bool)) : (Fin (B + 1) → Bool) × (Fin o → Bool) :=
  byKind g z (fun _ => z) (fun c => (Gate.put c.2.2.1 z.2 z.1, Gate.read o c.2.2.1 z.1)) (fun _ => z) fun _ => z

/-- The input of a call. -/
@[expose] def Hole.callInput (a : ℕ) : Fin a → Bool :=
  Gate.read a (byKind g [] (fun _ => []) (fun c => c.2.1) (fun _ => []) fun _ => []) x

/-- The gate, if the step is a gate. -/
@[expose] def Hole.gateOf : Option (HGate (Fin (B + 1)) (Fin (B + 1))) := g.bind (Sum.elim (fun _ => none) some)

end Data

theorem HGate.read_nil {ι : Type} {n : ℕ} {y : ι → Bool} : Gate.read n [] y = fun _ => false := rfl

section
variable {Γ : Ctx} {B a o : Γ.ι → ℕ} {g : ∀ i, Option (Op (B i))} {x : ∀ i, Fin (B i + 1) → Bool}

attribute [local poly] Poly.hgate_view

theorem Poly.firstReg (hg : Poly Γ g) (hx : Poly Γ x) : Poly Γ fun i => firstReg (g i) (x i) := by
  poly [Hole.firstReg, byKind]

theorem Poly.secondReg (hg : Poly Γ g) (hx : Poly Γ x) : Poly Γ fun i => secondReg (g i) (x i) := by
  poly [Hole.secondReg, byKind]

theorem Poly.thirdReg (hg : Poly Γ g) (hx : Poly Γ x) : Poly Γ fun i => thirdReg (g i) (x i) := by
  poly [Hole.thirdReg, byKind]

theorem Poly.flipZero (hg : Poly Γ g) (hx : Poly Γ x) : Poly Γ fun i => flipZero (g i) (x i) := by
  poly [Hole.flipZero, byKind]

theorem Poly.callInput (ha : PolyU Γ a) (hg : Poly Γ g) (hx : Poly Γ x) :
    Poly Γ fun i => callInput (g i) (x i) (a i) := by
  poly [Hole.callInput, byKind]

theorem Poly.swapOutputs (ho : PolyU Γ o) {z : ∀ i, (Fin (B i + 1) → Bool) × (Fin (o i) → Bool)} (hg : Poly Γ g)
    (hz : Poly Γ z) : Poly Γ fun i => swapOutputs (g i) (z i) := by poly [Hole.swapOutputs, byKind]

theorem Poly.gateOf (hg : Poly Γ g) : Poly Γ fun i => gateOf (g i) := by poly [Hole.gateOf]

end

section Parts
variable [HMode] [Phase] {Q : QCtx} {a o B r : Q.par.ι → ℕ} (hQ : Q.Ok)
  (ho : PolyU Q.par o) (hB : PolyU Q.par B) (hr : PolyU Q.par r) {g : ∀ j, Option (Op (B (Q.π j)))} (hg : Poly Q.all g)
  (wf : ∀ j x, g j = some x → x.WF (a (Q.π j)) (o (Q.π j)))

/-- The work wires and the further wires. -/
abbrev Hole.WorkBlock (Q : QCtx) (B o : Q.par.ι → ℕ) (j : Q.all.ι) : Type :=
  (Fin (B (Q.π j) + 1) → Bool) × (Fin (o (Q.π j)) → Bool)

include hQ ho hB hr hg wf

omit [HMode] [Phase] hr hg wf in
theorem Hole.reg_workBlock : Q.Reg (WorkBlock Q B o) :=
  (QCtx.Reg.pi (.fin (hQ.poly hB.un_succ)) .bool).prod (.pi (.fin (hQ.poly ho)) .bool)

theorem Hole.acts_swapOutputs : HActs Q a o r (A := WorkBlock Q B o) fun _ j Φ p => Φ (swapOutputs (g j) p.1, p.2) :=
  .perm hQ (reg_workBlock hQ ho hB) hr (f := fun j => swapOutputs (g j))
    (Poly.swapOutputs (hQ.poly ho).weaken hg.weaken Poly.var) fun j z => by
      have wf := wf j
      rcases e : g j with _ | _ | _ | _ | _ | _ <;> try rfl
      obtain ⟨-, -, h, -, h', -⟩ := wf _ e
      simp [swapOutputs, byKind, HGate.view, Gate.read_put h h', Gate.put_put, Gate.put_read h]

end Parts

/-- What happens to the spare wires if the gate is `g`. -/
@[expose] noncomputable def Hole.spareOp {ι ρ : Type} (E : HEnv) (l : List HSlot) (g : Option (HGate ι ρ)) :
    Matrix (Fin (HSlot.width l) → Bool) (Fin (HSlot.width l) → Bool) ℂ :=
  HSlot.spent E l ((g.bind HGate.slot).map (·.1)) l.length

theorem Hole.isUnitary_spareOp {ι ρ : Type} (E : HEnv) (l : List HSlot) (g : Option (HGate ι ρ)) :
    IsUnitary (spareOp E l g) := HSlot.isUnitary_spent ..

theorem Hole.onWires_mul {ι ρ : Type} [DecidableEq ι] (E : HEnv) (g : Option (HGate ι ρ)) (κ : ℂ) (ψ y) :
    g.elim id (HGate.onWires E) (fun x => κ * ψ x) y = κ * g.elim id (HGate.onWires E) ψ y := by
  cases g with
  | none => rfl
  | some g => cases e : g.slot <;> simp [HGate.onWires, HSlot.act, e, Finset.mul_sum, mul_left_comm]

/-- The spare wires, the work wires and a further register. -/
abbrev Hole.SpareBlock (l : List HSlot) (n : ℕ) (O : Type) : Type := (Fin (HSlot.width l) → Bool) × (Fin n → Bool) × O

end QL
