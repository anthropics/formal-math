/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.Built.Universal.Jobs
import QL.Quantum.Built.Universal.Potential
import QL.Quantum.Uniform.Template.Flat
import QL.Quantum.Ops.Calls.Chain
import QL.Quantum.Uniform.Holes.Fresh
import QL.Quantum.Uniform.Staged.QForms
import QL.Quantum.Built.Universal.Basic
import QL.Quantum.Built.Universal.Gate

/-! # The universal template carries out the universal circuit -/

public section

namespace QL

open Matrix Function Crypto Staged Hole Alg
open Next (Saves memory)

namespace Universal

/-! ## One round -/

/-- What a copy counts in `Tally.weighed`. -/
private def weight (two : Bool) (σ : Option Copy) : ℕ := σ.elim 0 fun k => 2 + (two && k.1).toNat

private theorem weight_eq (two : Bool) (k : Option Copy) : weight two k =
    2 * (k.any fun x => (two && x.1) == false).toNat + 3 * (k.any fun x => (two && x.1) == true).toNat := by
  rcases k with _ | ⟨_ | _, _⟩ <;> cases two <;> rfl

/-- The weight 0, 2 or 3 tells the numbers of calls of the two kinds. -/
private theorem eq_of_weight {two : Bool} {k : Option Copy} {u : Bool → ℕ} (e : weight two k = 2 * u false + 3 * u true)
    (b) : u b = (k.any fun x => (two && x.1) == b).toNat := by
  rcases k with _ | ⟨k, _⟩
  · cases b <;> simp [weight] at e ⊢ <;> omega
  · cases b <;> cases two <;> cases k <;> simp [weight] at e ⊢ <;> omega

section
variable {a o B : ℕ} {W : Type} (g : Option (Hole.Op B))

/-- The wires and the registers of a round. -/
private abbrev Place (o B : ℕ) (W : Type) : Type := ((Fin (B + 1) → Bool) × (Fin o → Bool)) × (Fin (B + 1 + 1) → W)

open Classical in
/-- The basis state from which the operations before the copy come to `p`. -/
private noncomputable def before (z : W) (p : Place o B W) : Place o B W :=
  let q := if p.2 (Fin.last _) = z then (flipZero g (swapOutputs g p.1).1, (swapOutputs g p.1).2) else swapOutputs g p.1
  (q, p.2 ∘ swapLast (firstReg g q.1))

/-- The basis state from which the exchanges after the copy come to `p`. -/
private def behind (p : Place o B W) : Place o B W :=
  (swapOutputs g p.1, (p.2 ∘ swapLast (thirdReg g p.1.1)) ∘ swapLast (secondReg g p.1.1))

/-- The same, with the gate if it is classical. -/
private def back (p : Place o B W) : Place o B W :=
  behind g (((gateOf g).elim p.1.1 (·.flip p.1.1), p.1.2), p.2)

/-- The kind and the wires of the gate, if it is not classical. -/
private def slotOf : Option (HSlot.Placed (B + 1)) := (gateOf g).bind HGate.slot

/-- The operations after the copy. -/
private noncomputable def finish (E : HEnv) (l : List HSlot) (Φ : Place o B W → ℂ)
    (p : SpareBlock l (B + 1) (Fin o → Bool) × (Fin (B + 1 + 1) → W)) : ℂ :=
  (spareOp E l (gateOf g) *ᵥ Ket.ket fun _ => false) p.1.1 *
    (gateOf g).elim id (HGate.onWires E) (fun x => Φ (behind g ((x, p.1.2.2), p.2))) p.1.2.1

/-- If `flipZero g` is the identity, `before` applies `swapOutputs g` to the wires and exchanges the register that
`firstReg g` names with the last one. -/
private theorem before_eq (same : ∀ x, flipZero g x = x) (z : W) : before (o := o) g z =
    fun p => (swapOutputs g p.1, p.2 ∘ swapLast (firstReg g (swapOutputs g p.1).1)) :=
  funext fun p => by simp only [before, same, Prod.mk.eta, ite_self]

open Classical in
/-- For a test for zero, `before` flips the wire `t` if the last register holds `z`, and exchanges that register
with `r`. -/
private theorem before_zero (r t : Fin (B + 1)) (z : W) : before (o := o) (some (.inr (.zero r t))) z = fun p =>
    ((update p.1.1 t (p.1.1 t ^^ decide (p.2 (.last _) = z)), p.1.2), p.2 ∘ Equiv.swap r.castSucc (.last _)) :=
  funext fun p => Prod.ext (by
    by_cases zero : p.2 (.last _) = z <;> simp [before, zero, flipZero, swapOutputs, byKind, HGate.view]) rfl

private theorem update_swap {ι W : Type} [DecidableEq ι] (h : ι → W) (i j : ι) (w : W) :
    update (h ∘ Equiv.swap i j) j w ∘ Equiv.swap i j = update h i w := by
  rw [update_comp_equiv]; simp [comp_def]

private theorem onWires_sum {ι ρ K : Type} [DecidableEq ι] [Fintype K] (E : HEnv) (g : Option (HGate ι ρ))
    (ψ : K → (ι → Bool) → ℂ) (y) :
    g.elim id (HGate.onWires E) (fun x => ∑ k, ψ k x) y = ∑ k, g.elim id (HGate.onWires E) (ψ k) y := by
  rcases g with _ | g
  · rfl
  · cases e : g.slot <;> simp [HGate.onWires, HSlot.act, e, Finset.mul_sum, Finset.sum_comm (γ := K)]

open Classical in
/-- The classical operator before the copy. -/
private noncomputable def pre (z : W) : Matrix (Place o B W) (Place o B W) ℂ :=
  .of fun q p => if before g z q = p then 1 else 0

open Classical in
/-- The classical operator after the copy. -/
private noncomputable def post : Matrix (Place o B W) (Place o B W) ℂ := .of fun q p => if back g q = p then 1 else 0

private theorem blind_pre (𝓢 : Given a o) : Blind 𝓢 (pre (o := o) g 𝓢.zero) := by
  classical
  let wires (q) (zero : Fin (B + 1 + 1) → Prop) :=
    if zero (Fin.last _) then (flipZero g (swapOutputs (o := o) g q).1, (swapOutputs g q).2) else swapOutputs g q
  refine ⟨fun q p zero π => if π = swapLast (firstReg g (wires q zero).1) ∧ p = wires q zero then 1 else 0,
    fun q p => ?_⟩
  rw [Finset.sum_eq_single (swapLast (firstReg g (wires q.1 (q.2 · = 𝓢.zero)).1)) (fun π _ ne => by simp [ne])
    (by simp)]
  simp only [pre, of_apply, before, Prod.ext_iff (y := p), true_and, ← ite_and, wires]
  exact if_congr ⟨fun e => ⟨e.2.symm, e.1.symm⟩, fun e => ⟨e.2.symm, e.1.symm⟩⟩ rfl rfl

private theorem blind_post (𝓢 : Given a o) : Blind 𝓢 (post (o := o) g) := by
  classical
  let flipped (x) := (gateOf g).elim x (·.flip x)
  let moves (x) := (swapLast (secondReg g x)).trans (swapLast (thirdReg g x))
  refine ⟨fun q p _ π => if π = moves (flipped q.1) ∧ p = swapOutputs g (flipped q.1, q.2) then 1 else 0,
    fun q p => ?_⟩
  rw [Finset.sum_eq_single (moves (flipped q.1.1)) (fun π _ ne => by simp [ne]) (by simp)]
  simp only [post, of_apply, back, behind, Prod.ext_iff (y := p), true_and, ← ite_and]
  exact if_congr ⟨fun e => ⟨e.2.symm, e.1.symm⟩, fun e => ⟨e.2.symm, e.1.symm⟩⟩ rfl rfl

/-- Before the copy, the outputs and the register of a call are exchanged with the further ones. -/
private theorem serves [HMode] [Phase] (𝓢 : Given a o) (E) (wf : ∀ x ∈ g, x.WF a o) :
    Serves 𝓢 (callInput g · a) (g.map (Sum.map id (opOf a o E))) (pre (o := o) g 𝓢.zero) := by
  classical
  intro second inv ins outs k call
  have listed {n} (f : Fin n → Fin (B + 1)) : (fun i : Fin n => (List.ofFn f).getD i 0) = f := funext fun i => by simp
  rcases g with _ | _ | _ | ⟨b, ins', outs', r⟩ | _ | _ <;> cases call
  · obtain ⟨-, hi, ho, -, nodup, -⟩ := wf _ rfl
    obtain ⟨ins, rfl⟩ := List.exists_ofFn hi
    obtain ⟨outs, rfl⟩ := List.exists_ofFn ho
    rw [listed, listed]
    refine ⟨funext fun x => Gate.read_ofFn .., fun p q => ?_⟩
    rw [pre, of_apply]
    refine if_congr (eq_comm.trans (Eq.congr_right ?_)) rfl rfl
    rw [before_eq _ fun _ => rfl]
    dsimp only [firstReg, swapOutputs, byKind, HGate.view, Option.elim_some, Sum.elim_inl, Sum.elim_inr]
    simp [swapLast, Gate.read_ofFn, Gate.put_ofFn (List.nodup_ofFn.1 nodup), comp_def]

private theorem fits_slotOf [HMode] [Phase] {l} (hl : HSlot.Lists l) (wf : ∀ x ∈ g, x.WF a o) :
    ∀ x ∈ slotOf g, HSlot.Fits l x := fun x mem => by
  obtain ⟨y, hy, slot⟩ := Option.bind_eq_some_iff.1 mem
  obtain ⟨_ | z, hz, ⟨⟩⟩ := Option.bind_eq_some_iff.1 hy
  exact (HGate.WF.slot (wf _ hz) slot).imp_left (hl.mem _).2

private theorem gates_mulVec [Fintype W] (E) {l} (fits : ∀ x ∈ slotOf g, HSlot.Fits l x) (Φ : Place o B W → ℂ) :
    (applyAll (HSlot.kind E l) (HSlot.wires E l (slotOf g)) l.length).mat *ᵥ (post g *ᵥ Φ) = finish g E l Φ := by
  classical
  have moved : post g *ᵥ Φ = Φ ∘ back g := funext fun q => by simp [post, mulVec, dotProduct]
  funext q
  rw [HSlot.applyAll_mulVec E fits, moved]
  refine congrArg₂ (· * ·) rfl ?_
  unfold slotOf
  rcases e : gateOf g with _ | y
  · simp [back, e]
  · rcases e' : y.slot with _ | x
    · simp [back, e, e', HGate.onWires]
    · simp [back, e, e', HGate.onWires, HGate.flip_of_slot e']

private theorem pre_mulVec [Fintype W] (z) (Φ : Place o B W → ℂ) : pre g z *ᵥ Φ = Φ ∘ before g z := by
  classical exact funext fun q => by simp [pre, mulVec, dotProduct]

private theorem sum_matOf (E) (g : HGate (Fin (B + 1)) (Fin (B + 1))) (ψ y) :
    ∑ x, matOf E g y x * ψ x = g.onWires E ψ y := by
  have spread : ψ = fun y => ∑ x, ψ x * Ket.ket x y := funext fun y => by simp [Pi.single_apply]
  refine .trans (Finset.sum_congr rfl fun x _ => ?_) ((onWires_sum E (some g) ..).symm.trans (by rw [← spread]; rfl))
  exact (mul_comm ..).trans (onWires_mul E (some g) ..).symm

/-- The operations around the copy carry out the step `g`. -/
private theorem finish_copy [HMode] [Phase] (𝓢 : Given a o) [Fintype 𝓢.W] {σ}
    (wf : ∀ x, g = some x → x.flag = σ ∧ x.WF a o) (E l Φ p) :
    finish g E l ((copy 𝓢 (callInput g · a) σ).mat *ᵥ (Φ ∘ before g 𝓢.zero)) p =
      (spareOp E l (gateOf g) *ᵥ Ket.ket fun _ => false) p.1.1 *
        effect 𝓢 σ (g.map (Sum.map id (opOf a o E))) Φ (p.1.2, p.2) := by
  obtain ⟨⟨_, x, y⟩, h⟩ := p
  refine congrArg₂ (· * ·) rfl ?_
  simp only [copy_mulVec]
  rcases g with _ | k | g | ⟨b, ins, outs, r⟩ | ⟨r, t⟩ | ⟨c, r, r'⟩
  all_goals first | rw [before_eq _ fun _ => rfl] | rw [before_zero]
  all_goals dsimp only [Function.comp_apply, behind, firstReg, secondReg, thirdReg, swapOutputs, callInput, byKind,
    HGate.view, Option.elim_none, Option.elim_some, Sum.elim_inl, Sum.elim_inr]
  · cases σ <;> simp [effect, unused, gateOf, swapLast, HGate.read_nil, finsum_eq_sum_of_fintype]
  all_goals
    replace wf := wf _ rfl
    obtain ⟨rfl, wf⟩ := wf
  case gate =>
    simp [effect, opOf, Op.run, sum_matOf, gateOf, swapLast, Hole.Op.flag, HGate.flag]
  · simp [effect, gateOf, swapLast, Hole.Op.flag]
  all_goals rw [gateOf, Option.bind_some, Sum.elim_inr, Option.elim_some,
    HGate.onWires_of_regs _ (by simp [HGate.regs])]
  case call =>
    obtain ⟨-, hi, ho, -, h₂, h₃⟩ := wf
    have read := fun u y => Gate.read_put ho h₂ u (y := y)
    have other := fun (u : Fin o → Bool) y => Gate.read_put_of_disjoint (n := a) (y := y) h₃ u
    obtain ⟨ins, rfl⟩ := List.exists_ofFn hi
    obtain ⟨outs, rfl⟩ := List.exists_ofFn ho
    simp [effect, opOf, Op.run, swapLast, Hole.Op.flag, HGate.flag, HGate.second, read, other, Gate.put_put,
      update_swap, finsum_eq_sum_of_fintype]
    simp only [Gate.read_ofFn, Gate.put_ofFn (List.nodup_ofFn.1 h₂)]
    rfl
  · classical
    simp [effect, opOf, Op.run, swapLast, Hole.Op.flag, HGate.flag, comp_def, Fin.init]
    congr
  · have u : ((h ∘ Equiv.swap r.castSucc (Fin.last _)) ∘ Equiv.swap r'.castSucc (Fin.last _)) ∘
        Equiv.swap r.castSucc (Fin.last _) = Fin.snoc (Fin.init h ∘ Equiv.swap r r') (h (.last _)) := by
      have := (Fin.castSucc_lt_last r).ne
      have := (Fin.castSucc_lt_last r').ne
      have : r.castSucc ≠ r'.castSucc := fun e => wf.2 (Fin.castSucc_injective _ e)
      refine funext (Fin.lastCases ?_ fun k => ?_) <;>
        simp only [Function.comp, Equiv.swap_apply_def, Fin.snoc_last, Fin.snoc_castSucc, Fin.init] <;> grind
    cases hc : x c <;> simp [effect, opOf, Op.run, swapLast, Hole.Op.flag, HGate.flag, hc, u]

end

section
variable [HMode] [Phase] {l : List HSlot} (hl : HSlot.Lists l) {Q : QCtx} {a o B : Q.par.ι → ℕ} (hQ : Q.Ok)
  (ha : PolyU Q.par a) (ho : PolyU Q.par o) (hB : PolyU Q.par B) {σ : Q.par.ι → Option Copy} (hσ : Poly Q.par σ)
  {g : ∀ j, Option (Hole.Op (B (Q.π j)))} (hg : Poly Q.all g)
  (ok : ∀ j x, g j = some x → x.flag = σ (Q.π j) ∧ x.WF (a (Q.π j)) (o (Q.π j))) (allow : HMode.allow)

include hQ ho hB hg ok allow

/-- The exchanges with the further wires and the further register, which are read from the step `g j`. -/
private theorem acts_around :
    HActs Q a o (fun i => B i + 1 + 1) (A := WorkBlock Q B o) (B := WorkBlock Q B o)
      (fun 𝓑 j Φ => Φ ∘ before (g j) 𝓑.blank) ∧
    HActs Q a o (fun i => B i + 1 + 1) (A := WorkBlock Q B o) (B := WorkBlock Q B o)
      fun _ j Φ => Φ ∘ behind (g j) := by
  have hR := hB.un_succ
  have hA := reg_workBlock hQ ho hB
  have g' := hg.weaken (α := WorkBlock Q B o) (P := fun _ _ => True)
  have s₁ := HActs.swap (a := a) (o := o) hQ hA allow hR (k := fun j z => firstReg (g j) z.1) (g'.firstReg Poly.var.fst)
  have s₂ := HActs.swap (a := a) (o := o) hQ hA allow hR (k := fun j z => secondReg (g j) z.1)
    (g'.secondReg Poly.var.fst)
  have s₃ := HActs.swap (a := a) (o := o) hQ hA allow hR (k := fun j z => thirdReg (g j) z.1) (g'.thirdReg Poly.var.fst)
  have z := HActs.zero (a := a) (o := o) hQ hA allow hR (f := fun j z => (flipZero (g j) z.1, z.2))
    ((g'.flipZero Poly.var.fst).mk Poly.var.snd) fun j z => by
      rcases g j with _ | _ | _ | _ | _ | _ <;> try rfl
      dsimp only [flipZero, byKind, HGate.view, Option.elim_some, Sum.elim_inl, Sum.elim_inr]
      simp
  have e := acts_swapOutputs hQ ho hB hR.un_succ hg fun j x e => (ok j x e).2
  refine ⟨((s₁.comp z).comp e).congr fun 𝓑 j Φ => funext fun q => ?_,
    ((e.comp s₂).comp s₃).congr fun _ _ _ => rfl⟩
  by_cases zero : q.2 (Fin.last _) = 𝓑.blank <;> simp only [before, zero, ite_true, ite_false, Function.comp_apply]

omit ho hB hg ok in
/-- The exchange with the fixed register. -/
private theorem exchange_spec {A : Q.all.ι → Type} [∀ j, Enc (A j)] [∀ j, Enc.Injective (A j)] [∀ j, Fintype (A j)]
    (hA : Q.Reg A) {r : Q.par.ι → ℕ} (hr : PolyU Q.par r) {k : ∀ i, Fin (r i)} (hk : Poly Q.par k) :
    HStg Q False a o (fun _ => 1) (fun _ => 0) (fun i => r i + 1) (.when (A := A) ⊤) (.when ⊤)
      fun _ j => Plan.exchange (k (Q.π j)) := by
  classical
  have swaps := HActs.swap (a := a) (o := o) hQ hA allow hr (k := fun j _ => some (k (Q.π j)))
    (hQ.poly hk).some.weaken
  refine swaps.step.congr fun 𝓑 j => congrArg Staged.step (Matrix.ext fun q p => ?_)
  have back (h : Fin (r (Q.π j) + 1) → 𝓑.T) : (h ∘ Equiv.swap (k (Q.π j)).castSucc (.last _)) ∘
      Equiv.swap (k (Q.π j)).castSucc (.last _) = h := funext fun i => congrArg h (Equiv.swap_apply_self ..)
  rw [of_apply, of_apply, Amp.ket_apply]
  congr 1
  exact propext ⟨fun e => e ▸ Prod.ext rfl (back _).symm, fun e => e ▸ Prod.ext rfl (back _)⟩

include ha hσ

omit ok in
/-- The copy that the round has. -/
private theorem copy_spec {two : Bool} (modes : HMode.two ↔ two) :
    HStg Q False a o (fun _ => 9) (fun i => weight two (σ i)) (fun i => B i + 1 + 1) (.when ⊤) (.when ⊤)
      (fun 𝓑 j => copy (given (a (Q.π j)) (o (Q.π j)) 𝓑 two) (callInput (g j) · _) (σ (Q.π j)))
      (.weighed ⊓ .fixed) := by
  have hR := hB.un_succ
  have hX : Q.Reg fun j => Fin (B (Q.π j) + 1) → Bool := .pi (.fin (hQ.poly hR)) .bool
  have call (k : Bool) := (HStg.either (Q := Q.ext _ ⊤) (rev := True) (tight := .only (two && k) ⊓ .fixed)
    (two && k) (fun e => ⟨allow, modes.2 (Bool.and_eq_true_iff.1 e).1⟩) (hQ.ext hX) ha ho
    (x := fun p => callInput (g p.1) p.2.1 _) (Poly.callInput (hQ.poly ha).weaken hg.weaken Poly.var)
    ⟨rfl, rfl⟩).recount (c' := fun _ => 2 + (two && k).toNat) (tight' := .weighed ⊓ .fixed)
    fun _ u ⟨(one : u.1 = _), fixed⟩ le => ⟨by omega, show _ = _ by rw [one]; cases two && k <;> rfl, fixed⟩
  let kind i := (σ i).getD (false, false)
  have hk : Poly (Q.ext (fun j => Fin (B (Q.π j) + 1) → Bool) ⊤).par kind := hσ.option_getD (.const _)
  have named := (call true).cond hk.fst (call false)
  have controlled := HStg.guided (A := fun j => Fin (o (Q.π j)) → Bool) (B := fun j => Fin (o (Q.π j)) → Bool)
    (rev := False) (R := ⊤) (P := ⊤) (P' := ⊤) (r := fun _ => 1) (C := fun 𝓑 j x =>
      let C := ((given _ _ 𝓑 two).callee (kind (Q.π j)).1).call (callInput (g j) x (a (Q.π j)))
      bif (kind (Q.π j)).2 then C.adj else C) hQ (.of_small hX)
    ((named.adj.cond hk.snd named.oneWay).congr fun 𝓑 p => by cases (kind (Q.π p.1)).1 <;> cases two <;> rfl)
  have placed := (controlled.onRegs hR.un_succ
    (e := fun i => ⟨fun _ => .last (B i + 1), fun _ _ _ => Subsingleton.elim ..⟩) hR.weaken
    (.inr fun _ k => (beq_self_eq_true _).trans (Subsingleton.elim 0 k ▸ rfl))).codes
    (α₁ := .when ⊤) (β₁ := .when ⊤) (by simp [Codes.when]) (by simp [Codes.when])
  have idle := (HStg.idle (a := a) (o := o) hQ (QCtx.Occ.of_small (reg_workBlock hQ ho hB)).when hR.un_succ).free
    (rev := False) (tight := .weighed ⊓ .fixed) (loose := fun _ => And.intro rfl rfl)
  refine ((placed.cond hσ.option_isSome idle).congr fun 𝓑 j => by unfold kind; cases σ (Q.π j) <;> rfl).steps
    (.const 1) (by simp) fun i => ?_
  unfold kind
  rcases σ i with _ | ⟨_ | _, _ | _⟩ <;> rfl

include hl in
/-- The step `g j` is read from the input; the template depends on the copy `σ` only. -/
private theorem slot_spec {two : Bool} (modes : HMode.two ↔ two) :
    HStg Q False a o (fun _ => 12) (fun i => weight two (σ i)) (fun i => B i + 1 + 1)
    (.when ⊤) (.when ⊤) (fun 𝓑 j => step (pre (g j) 𝓑.blank) ⨾
      copy (given (a (Q.π j)) (o (Q.π j)) 𝓑 two) (callInput (g j) · _) (σ (Q.π j)) ⨾ step (post (g j)) ⨾
      applyAll (HSlot.kind 𝓑.env l) (HSlot.wires 𝓑.env l (slotOf (g j))) l.length)
      (.weighed ⊓ .fixed) := by
  classical
  have hR := hB.un_succ
  obtain ⟨first, after⟩ := acts_around hQ ho hB hg ok allow
  have flip := HActs.perm (a := a) (o := o) hQ (reg_workBlock hQ ho hB) hR.un_succ
    (f := fun j z => ((gateOf (g j)).elim z.1 (·.flip z.1), z.2)) (by have := hg.gateOf; poly) fun j z => by
      rcases e : gateOf (g j) with _ | x
      · rfl
      · obtain ⟨_ | y, hy, ⟨⟩⟩ := Option.bind_eq_some_iff.1 e
        exact Prod.ext (HGate.WF.flip_flip (ok j _ hy).2 _) rfl
  have classical : HStg Q False a o _ _ (fun i => B i + 1 + 1) _ _ fun 𝓑 j => step (post (W := 𝓑.T) (g j)) :=
    (after.comp flip).step.congr fun 𝓑 j => congrArg step (Matrix.ext fun q p => by
      simp only [post, back, Amp.ket_apply, of_apply, Function.comp_apply]
      congr)
  have gates := HStg.applyAll (a := a) (o := o) hQ hR.un_succ hl (hQ.poly hR) (.pi (.fin (hQ.poly ho)) .bool)
    (c := fun j => slotOf (g j)) (hg.gateOf.option_bind (f := fun _ => HGate.slot) Poly.var.hgate_slot)
    fun j => fits_slotOf _ hl fun x e => (ok j x e).2
  have opening : HStg Q False a o _ _ (fun i => B i + 1 + 1) _ _ fun 𝓑 j => step (pre (g j) 𝓑.blank) :=
    first.step.congr fun 𝓑 j => congrArg step (Matrix.ext fun q p => by
      simp only [pre, Amp.ket_apply, of_apply, Function.comp_apply])
  exact ((opening.free (loose := fun _ => And.intro rfl rfl)).seq ((copy_spec hQ ha ho hB hσ hg allow modes).seq
    ((classical.free (loose := fun _ => And.intro rfl rfl)).seq
      (gates.free (loose := fun _ => And.intro rfl rfl))))).steps (.const 1) (fun _ => le_rfl) fun _ => by simp

end

/-! ## All rounds -/

/-- The further register of a round is the fixed one. -/
private theorem lastRegister_fixed {n m : ℕ} (k : Fin (n + 1)) : lastRegister (Plan.fixed n m k) = lastRegister k := by
  have val : (Plan.fixed n m k).1 = if k.1 < n then k.1 else n + m := rfl
  have := k.2
  simp only [lastRegister, UnaryNumber.IsLast, val]
  split_ifs <;> simp <;> omega

section
variable {a o B : ℕ} {Y Z : Type} {nx : Next holeAns Y} {s : List (Option Copy)} {kept : List (List Bool) → Z}

variable (B nx s) in
/-- The configurations that may occur before the round `l`; they are written together with what is kept. -/
private structure Live (kept : List (List Bool) → Z) (l : ℕ) : Type where
  cfg : Hole.Cfg
  live : Hole.Live B nx cfg
  done : Done B nx (s.drop l) cfg

/-- The answers so far. -/
private abbrev Live.answers {l : ℕ} (c : Live B nx s kept l) : List (List Bool) := c.cfg.1

private theorem Live.seen {l : ℕ} (c : Live B nx s kept l) : nx.Seen c.answers := c.live.1

private instance [Enc Z] (l : ℕ) : Enc (Live B nx s kept l) := ⟨fun c => enc (kept c.answers, c.cfg)⟩

private instance [Enc Z] (l : ℕ) : Enc.Injective (Live B nx s kept l) :=
  ⟨fun ⟨_, _, _⟩ ⟨_, _, _⟩ e => by cases Enc.Injective.inj (α := Hole.Cfg) (BinaryTree.cons.inj e).2; rfl⟩

private theorem Live.halts (c : Live B nx s kept s.length) : (nx c.answers).isLeft := by simpa [Done] using c.done

/-- The value `v j a` is written, held and uncomputed. -/
private theorem stg_held [Phase] {Q : QCtx} {A K : Q.all.ι → Type} [∀ j, Enc (A j)] [∀ j, Enc.Injective (A j)]
    [∀ j, Enc (K j)] [∀ j, Enc.Injective (K j)] (hQ : Q.Ok) (hA : Q.Reg A) {v : ∀ j, A j → K j}
    (hv : Poly (Q.on A) fun p => v p.1 p.2.1) :
    QStg Q False ⊤ ⊤ fun j => writes (fun a => (v j a, a)) (·.1) ⨾ (map fun a => (v j a, a)).adj :=
  have copy := QStg.label hQ (.of_small hA) (.of_small (hA.image hv)) hv fun _ a _ => ⟨a, trivial, rfl⟩
  (copy.oneWay.writes (v := fun _ => Prod.fst) [false] fun _ _ _ => rfl).seq copy.adj

variable [HMode] [Phase]

/-- The configuration after the round `l`, in which the block held `x`. -/
private def Live.move (h : Meek a o B nx) (l : ℕ) (c : Live B nx s kept l) (x : Fin (B + 1) → Bool) :
    Live B nx s kept (l + 1) :=
  ⟨Hole.nxt _ nx (s.getD l none) c.cfg x, h.live_nxt c.live .., c.done.drop x⟩

/-- The parts of the universal circuit. -/
@[reducible] private noncomputable def plan (𝓢 : Given a o) (E : HEnv) (kinds : List HSlot) (h : Meek a o B nx)
    (done : Done B nx s ([], ⟨0⟩)) (m : List (List Bool) → List BinaryTree) (kept : List (List Bool) → Z) :
    Plan 𝓢 Y (B + 1) s.length where
  C := Live B nx s kept
  spare := HSlot.width kinds
  kinds := kinds.length
  kind := HSlot.kind E kinds
  start := ⟨([], ⟨0⟩), ⟨.nil, Nat.zero_le _⟩, done⟩
  read _ c := Hole.rd B nx c.cfg
  move := Live.move h
  out c := (nx c.answers).getLeft c.halts
  marks _ c := m c.answers
  fore l c := before (Hole.go B nx (s.getD l none) c.cfg) 𝓢.zero
  input l c := (callInput (Hole.go B nx (s.getD l none) c.cfg) · a)
  back l c := back (Hole.go B nx (s.getD l none) c.cfg)
  wires l c := HSlot.wires E kinds (slotOf (Hole.go B nx (s.getD l none) c.cfg))

variable {kinds : List HSlot} {h : Meek a o B nx} {done : Done B nx s ([], ⟨0⟩)} {m : List (List Bool) →
  List BinaryTree}

/-- The parts carry out the jobs of `nx`, one step in a round. -/
private theorem obeys (known : HSlot.Lists kinds) (𝓢 : Given a o) [inst : Finite 𝓢.W] (E) :
    (plan 𝓢 E kinds h done m kept).Obeys (nextOf a o B E nx) m (s.getD · none) := by
  cases nonempty_fintype 𝓢.W
  refine ⟨fun _ c => (c.answers, c.cfg.2.n), rfl, fun _ c => (rd_nextOf ..).symm, fun _ c x => (nxt_nextOf ..).symm,
    fun c => congrArg (Sum.map id _) (Sum.inl_getLeft _ c.halts).symm, fun _ _ => ⟨rfl, blind_pre .., blind_post ..⟩,
    fun l _ c => ?_⟩
  rw [go_nextOf]
  refine ⟨serves _ _ _ fun x e => (h.go c.seen e).2, _, (finsum_eq_sum_of_fintype _).trans ?unit, fun Φ p =>
    (finsum_eq_sum_of_fintype _).trans (.trans ?core (finish_copy _ 𝓢 (fun _ => h.go c.seen) ..))⟩
  case unit => exact (Quantum.nsq_mulVec_of_isometry _ (isUnitary_spareOp ..) _).trans (Ket.nsq_ket _)
  case core =>
    rw [← gates_mulVec _ E (fits_slotOf _ known fun x e => (h.go c.seen e).2), ← pre_mulVec, mulVec_mulVec,
      mulVec_mulVec, mulVec_mulVec, Plan.core, mat_seq, mat_seq, mat_seq]
    rfl

variable {β : HBox a o} {C : (Fin a → Bool) → Staged ((Fin o → Bool) × β.W) ((Fin o → Bool) × β.W)}
  {U : Option ((Fin a → Bool) → Staged ((Fin o → Bool) × β.W) ((Fin o → Bool) × β.W))} {k : Bool}
  (hC : ∀ x, (C x).mat = β.V x)
include hC

/-- The expectation of `f` at the output is bounded by a potential of the algorithm. -/
private theorem caller_le (known : HSlot.Lists kinds) (hk : HMode.two ↔ k)
    (second : bif k then Seconds β U true else U = none)
    {μ f G} (hG : nx.Above (·.law β) f G)
    (law : ((plan (sock β C U) β.env kinds h done m kept).caller (s.getD · none)).HasLaw β.adv μ) :
    ∑' y, μ y * f y ≤ G [] := by
  have two (two : HMode.two) : ∀ b x, dir (sock β C U) true b x = β.flip.dir b x := by
    obtain rfl := hk.1 two
    exact dir_second (k := true) hC second
  refine ((obeys known (sock β C U) β.env).tsum_mul_le β.nsq_adv (isUnitary_dir_sock hC second)
    (G := fun u => ⨅ _ : nx.Seen u, G u) (fun u => le_iInf fun seen => le_trans ?_ (hG u seen)) law).trans
    (iInf_le _ .nil)
  unfold nextOf
  rcases asks : nx u with y | J
  · rfl
  obtain ⟨wf, cost⟩ := h.wf u J seen asks
  refine le_trans (Finset.sum_le_sum fun p _ => ?_)
    (sum_final_jobOf hC two wf cost fun l => G (u ++ [l])).le
  exact mul_le_mul_right (iInf_le _ (seen.snoc asks (h.length_take seen asks p.1))) _

end

variable [HMode] [Phase] {Q : QCtx} {a o B : Q.par.ι → ℕ} {Y : Q.all.ι → Type}
  {kinds : List HSlot} (known : HSlot.Lists kinds) {two : Bool} (modes : HMode.two ↔ two) (hQ : Q.Ok)
  (ha : PolyU Q.par a) (ho : PolyU Q.par o) (hB : PolyU Q.par B) {nx : ∀ j, Next holeAns (Y j)}
  (h : ∀ j, Meek (a (Q.π j)) (o (Q.π j)) (B (Q.π j)) (nx j))
  {K : Type} {mk : Q.all.ι → List (List Bool) → List BinaryTree} {save : Q.all.ι → List (List Bool) → K}
  {s : Q.par.ι → List (Option Copy)} (hs : Poly Q.par s) (done : ∀ j, Done (B (Q.π j)) (nx j) (s (Q.π j)) ([], ⟨0⟩))
  (allow : HMode.allow)

variable (B nx mk save s) in
/-- The configuration before the round `l`, with the records, the present job and what is saved. -/
private abbrev Held (j : Q.all.ι) (l : ℕ) : Type :=
  Live (B (Q.π j)) (nx j) (s (Q.π j)) (memory (nx j) (mk j) (save j)) l

variable (B nx mk save s) in
/-- The configuration before the round `l` and the content of the block. -/
private abbrev State (j : Q.all.ι) (l : ℕ) : Type := Held B nx mk save s j l × (Fin (B (Q.π j) + 1) → Bool)

variable (kinds o B nx mk save s) in
/-- What the round `l` leaves behind. -/
private abbrev Leftover (j : Q.all.ι) (l : ℕ) : Type := Held B nx mk save s j l ×
  (Fin (HSlot.width kinds) → Bool) × (Fin (B (Q.π j) + 1) → Bool) × (Fin (o (Q.π j)) → Bool)

omit [HMode] [Phase] in
include hs in
private theorem poly_scheduled {n : Q.par.ι → ℕ} : Poly (Q.round n).par fun p => (s p.1).getD p.2.1.n none :=
  ((hs.weaken.list_getElem?_un .var).option_getD (.const none)).congr fun _ => (List.getD_eq_getElem?_getD ..).symm

variable [∀ j, Enc (Y j)] [Enc K] (once : Saves Q.all nx mk save)

omit [HMode] [Phase] in
private theorem poly_held {Δ : Ctx} {φ : Δ.ι → Q.all.ι} {l : Δ.ι → ℕ} {c : ∀ p, Held B nx mk save s (φ p) (l p)}
    (hc : Poly Δ c) : Poly Δ fun p => (memory (nx (φ p)) (mk (φ p)) (save (φ p)) (c p).answers, (c p).cfg) :=
  hc.of_enc fun _ => rfl

include hQ hB h once

private theorem exists_leafCount_held_le : Q.all.Bdd fun j k => ∀ l (c : Held B nx mk save s j l), leafCount c ≤ k :=
  have ⟨_, hk, live⟩ := Small.hole_live (PolyU.bd (hQ.poly hB)) h
  have ⟨_, hm, held⟩ := once.short.of_ext (.of_le hk fun j u seen =>
    (Nat.le_add_right ..).trans (live j (u, ⟨0⟩) ⟨seen, Nat.zero_le _⟩))
  ⟨_, hm.add hk, fun j _ c => Nat.add_le_add (held j _ c.seen) (live j _ c.live)⟩

private theorem reg_held (l : Q.all.ι → ℕ) : Q.Reg fun j => Held B nx mk save s j (l j) :=
  have ⟨_, hk, short⟩ := exists_leafCount_held_le hQ hB h once
  .of_le hk fun j c _ => short j _ c

private theorem reg_held_round {n : Q.par.ι → ℕ} (i : ℕ) :
    (Q.round n).Reg fun p => Held B nx mk save s p.1 (p.2.1.n + i) :=
  have ⟨_, hk, short⟩ := exists_leafCount_held_le hQ hB h once
  .of_le hk.weaken fun p c _ => short p.1 _ c

private theorem finite_held (j l) : Finite (Held B nx mk save s j l) :=
  have ⟨k, _, short⟩ := exists_leafCount_held_le hQ hB h once
  .of_injective (fun c => (⟨enc c, (short j l c).trans (Nat.le_succ _)⟩ : Trees (k j)))
    fun _ _ e => Enc.Injective.inj (congrArg Subtype.val e)

private theorem reg_state {n : Q.par.ι → ℕ} (i : ℕ) :
    (Q.round n).Reg fun p => State B nx mk save s p.1 (p.2.1.n + i) :=
  (reg_held_round hQ hB h once i).prod (QCtx.Reg.extPar (.pi (.fin (hQ.poly hB.un_succ)) .bool))

include known ho

private theorem reg_left {n : Q.par.ι → ℕ} : (Q.round n).Reg fun p => Leftover o B kinds nx mk save s p.1 p.2.1.n :=
  (reg_held_round hQ hB h once 0).prod (QCtx.Reg.prod (.pi (.fin known.width) .bool) (QCtx.Reg.prod
    (QCtx.Reg.extPar (.pi (.fin (hQ.poly hB.un_succ)) .bool)) (QCtx.Reg.extPar (.pi (.fin (hQ.poly ho)) .bool))))

include hs

/-- What all rounds leave behind is short. -/
private theorem exists_leafCount_junk_le : Q.all.Bdd fun j b => ∀ l ≤ (s (Q.π j)).length,
    ∀ z : Junk (Leftover o B kinds nx mk save s j) l, leafCount z ≤ b := by
  have hm := hQ.pbd hs.un_length.bd
  obtain ⟨_, he, le⟩ := reg_left known hQ ho hB h once (s := s) (n := fun i => (s i).length)
  obtain ⟨m, hm', le'⟩ := he.of_ext (.of_le hm fun _ l hl => (BinaryTree.size_ofUnary l.n).trans_le hl)
  exact ⟨_, (PBd.const 1).add (hm.mul hm'), fun j l hl z =>
    (Junk.leafCount_le (fun l hl e => (le ⟨j, ⟨l⟩, hl⟩ e trivial).trans (le' ..)) _ hl z).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ hl) _)⟩

/-- The last stage of a round: the block is read, and the next configuration is computed. -/
private theorem stg_turn {n : Q.par.ι → ℕ} : QStg (Q.round n) False ⊤ ⊤ fun p =>
    .map (turn (J := Fin (HSlot.width kinds) → Bool) (O := Fin (o (Q.π p.1)) → Bool) (fun _ => false)
      (fun c : Held B nx mk save s p.1 p.2.1.n => Hole.rd (B (Q.π p.1)) (nx p.1) c.cfg)
      (Live.move (h p.1) p.2.1.n)) := by
  have hB' : PolyU Q.all fun j => B (Q.π j) := hQ.poly hB
  have hB₁ : PolyU Q.par fun i => B i + 1 := hB.un_succ
  have hQ' := hQ.round n
  have hσ := poly_scheduled hs (n := n)
  have hE := reg_left known hQ ho hB h once (s := s) (n := n)
  have hS' := reg_state hQ hB h once (s := s) (n := n) 1
  let E := Leftover o B kinds nx mk save s
  let read j l (c : Held B nx mk save s j l) := Hole.rd (B (Q.π j)) (nx j) c.cfg
  have reads {Δ : Ctx} {φ : Δ.ι → Q.all.ι} (le : Δ.Le Q.all φ) {l : Δ.ι → ℕ}
      {c : ∀ p, Held B nx mk save s (φ p) (l p)} (hc : Poly Δ c) : Poly Δ fun p => read (φ p) (l p) (c p) :=
    .hole_rd hB' h le (poly_held hc).snd (fun p => (c p).seen) (poly_held hc).fst.snd.fst
  refine .map hQ' (.of_small hE) (.of_small (hE.prod hS')) (fun p => unturn (read p.1 p.2.1.n)) ?_ ?_
    (fun _ _ _ => unturn_turn ..) (fun _ _ _ => trivial) nofun
  · have c := (Poly.var (Γ := (Q.round n).all) (α := fun p => E p.1 p.2.1.n) (P := ⊤)).fst
    have hr := reads Ctx.Le.refl.ext⁺ c
    have z : Poly ((Q.round n).on fun p => E p.1 p.2.1.n) fun p (_ : Fin (B (Q.π p.1.1) + 1)) => false :=
      .lam (.fin (hQ.poly hB₁).weaken⁺) (.const false)
    have x := hr.cond' Poly.var.snd.snd.fst z
    have next := once.nxt hB' h Ctx.Le.refl.ext⁺ (poly_held c).snd (fun p => p.2.1.1.seen) (poly_held c).fst
      (hQ'.poly hσ).weaken x
    exact (c.mk (Poly.var.snd.fst.mk (x.mk Poly.var.snd.snd.snd))).mk
      (.mk (next.of_enc fun _ => rfl) (hr.cond' z Poly.var.snd.snd.fst))
  · exact Poly.var.fst.fst.mk (Poly.var.fst.snd.fst.mk (.mk
      ((reads Ctx.Le.refl.ext⁺ Poly.var.fst.fst).cond' Poly.var.fst.snd.snd.fst Poly.var.snd.snd)
        Poly.var.fst.snd.snd.snd))

include modes ha allow

/-- One round, on the block and one further register. -/
private theorem stg_round {n : Q.par.ι → ℕ} :
    HStg (Q.round n) False (fun p => a p.1) (fun p => o p.1) (fun _ => 16)
      (fun p => weight two ((s p.1).getD p.2.1.n none)) (fun p => B p.1 + 1 + 1)
      (.when (A := fun p : (Q.round n).all.ι => State B nx mk save s p.1 p.2.1.n) ⊤)
      (.when (A := fun p : (Q.round n).all.ι =>
        Leftover o B kinds nx mk save s p.1 p.2.1.n × State B nx mk save s p.1 (p.2.1.n + 1)) ⊤)
      (fun 𝓑 p => (plan (given _ _ 𝓑 two) 𝓑.env kinds (h p.1) (done p.1) (mk p.1)
        (memory (nx p.1) (mk p.1) (save p.1))).round ((s (Q.π p.1)).getD · none) p.2.1.n) (.weighed ⊓ .fixed) := by
  have hB' : PolyU Q.all fun j => B (Q.π j) := hQ.poly hB
  let C := Held B nx mk save s
  let X j := Fin (B (Q.π j) + 1) → Bool
  let O j := Fin (o (Q.π j)) → Bool
  let J := Fin (HSlot.width kinds) → Bool
  let σ i l := (s i).getD l none
  let P (𝓑 : Plug) j := plan (given _ _ 𝓑 two) 𝓑.env kinds (h j) (done j) (mk j) (memory (nx j) (mk j) (save j))
  have hX : Q.Reg X := .pi (.fin (hQ.poly hB.un_succ)) .bool
  have hO : Q.Reg O := .pi (.fin (hQ.poly ho)) .bool
  have hC := reg_held_round hQ hB h once (s := s) (n := n)
  have hQ' := hQ.round n
  have hσ := poly_scheduled hs (n := n)
  have go := Poly.hole_go hB' h (Δ := ((Q.round n).ext (fun p => C p.1 p.2.1.n) ⊤).all) Ctx.Le.refl.ext⁺
    (poly_held .var).snd (fun p => p.2.1.seen) (poly_held .var).fst.snd.fst (hQ'.poly hσ).weaken
  have slot := slot_spec known (Q := (Q.round n).ext (fun p => C p.1 p.2.1.n) ⊤) (a := fun p => a p.1)
    (o := fun p => o p.1) (B := fun p => B p.1) (hQ'.ext (hC 0)) ha.weaken ho.weaken hB.weaken hσ go
    (fun p _ => (h p.1.1).go p.2.1.seen) allow modes
  have hS := (hC 0).prod hX.extPar
  have hW := (hC 0).prod (hX.extPar.prod hO.extPar)
  have hr : PolyU (Q.round n).par fun p => B p.1 + 1 + 1 := hB.un_succ.un_succ.weaken
  have prepare := QStg.map (rev := False) hQ' (.of_small hS) (.of_small hW)
    (f := fun p q => (q.1, q.2, fun _ => false)) (fun _ q => (q.1, q.2.1))
    (Poly.var.fst.mk (Poly.var.snd.mk (.lam (.fin (hQ.poly ho).weaken⁺) (.const false))))
    (Poly.var.fst.mk Poly.var.snd.fst) (fun _ _ _ => rfl) (fun _ _ _ => trivial) nofun
  have core := (HStg.guided (Q := Q.round n) (K := fun p => C p.1 p.2.1.n) (A := fun p => X p.1 × O p.1)
    (B := fun p => J × X p.1 × O p.1) (R := ⊤) (P := ⊤) (P' := ⊤) (r := fun p => B p.1 + 1 + 1)
    (C := fun 𝓑 p => (P 𝓑 p.1).core (σ (Q.π p.1)) p.2.1.n) hQ' (.of_small (hC 0)) slot).codes
    (α₁ := .when ⊤) (β₁ := .when ⊤) (by simp [Codes.when]) (by simp [Codes.when])
  have shown := stg_held hQ' hS (v := fun p q => (mk p.1 q.1.answers, q.2))
    ((poly_held Poly.var.fst).fst.fst.mk Poly.var.snd)
  have hL := (reg_left known hQ ho hB h once (s := s) (n := n)).prod (hC 1)
  have swept := QStg.cleanBut (rev := False) (v := fun _ q => q.2.2) (rest := fun _ q => (q.1, q.2.1)) hQ'
    (.of_small ((reg_left known hQ ho hB h once).prod (reg_state hQ hB h once 1))) (.of_small hX.extPar) (.of_small hL)
    (fun _ q => (q.1.1, q.1.2, q.2)) ((Poly.var.fst.mk Poly.var.snd.fst).mk Poly.var.snd.snd)
    (Poly.var.fst.fst.mk (Poly.var.fst.snd.mk Poly.var.snd)) (fun _ _ _ => rfl) fun _ _ _ => ⟨trivial, trivial⟩
  have turned := (stg_turn known hQ ho hB h hs once (n := n)).seq swept
  have round := (HStg.small shown hr (tight := .weighed ⊓ .fixed)).seq ((HStg.small prepare hr (tight := _)).seq
    (core.seq (HStg.small turned hr (tight := _))))
  exact round.steps (.const 1) (fun _ => by simp) fun _ => by simp

/-- One round among all registers: its fresh register is exchanged with the fixed one before and after. -/
private theorem stg_moved : HStg (Q.round fun i => (s i).length) False (fun p => a p.1) (fun p => o p.1) (fun _ => 18)
      (fun p => weight two ((s p.1).getD p.2.1.n none)) (fun p => B p.1 + 1 + (s p.1).length + 1)
      (.when (A := fun p : (Q.round _).all.ι => State B nx mk save s p.1 p.2.1.n) ⊤)
      (.when (A := fun p : (Q.round _).all.ι =>
        Leftover o B kinds nx mk save s p.1 p.2.1.n × State B nx mk save s p.1 (p.2.1.n + 1)) ⊤)
      (fun 𝓑 p => Plan.exchange (.natAdd _ ⟨p.2.1.n, p.2.2⟩) ⨾ onRegs (Plan.fixed ..)
        ((plan (given _ _ 𝓑 two) 𝓑.env kinds (h p.1) (done p.1) (mk p.1) (memory (nx p.1) (mk p.1) (save p.1))).round
          ((s (Q.π p.1)).getD · none) p.2.1.n) ⨾ Plan.exchange (.natAdd _ ⟨p.2.1.n, p.2.2⟩))
      (.weighed ⊓ .fixed) := by
  let n i := (s i).length
  have hB₁ : PolyU Q.par fun i => B i + 1 := hB.un_succ
  have hR₀ := hB₁.un_add hs.un_length
  have hR := hR₀.un_succ
  have hQ' := hQ.round n
  have before := reg_state hQ hB h once (s := s) (n := n) 0
  have after := (reg_left known hQ ho hB h once (s := s) (n := n)).prod (reg_state hQ hB h once (s := s) (n := n) 1)
  have fixed : PolyU ((Q.round n).par.ext (fun p => Fin (B p.1 + 1 + 1)) fun _ _ => True) fun p =>
      Plan.fixed (B p.1.1 + 1) (n p.1.1) p.2.1 :=
    .of_bd (.ite' (Poly.var.fin_val.nat_lt hB₁.toPoly.weaken⁺) Poly.var.fin_val hR₀.toPoly.weaken⁺)
      (hR.bd.weaken.weaken.of_le fun p => (Plan.fixed (B p.1.1 + 1) (n p.1.1) p.2.1).2.le)
  have placed := HStg.onRegs (Q := Q.round n) (stg_round known modes hQ ha ho hB h hs done allow once (n := n))
    (r' := fun p => B p.1 + 1 + n p.1 + 1) hR.weaken (e := fun p => Plan.fixed (B p.1 + 1) (n p.1)) fixed
    (.inr fun _ => lastRegister_fixed)
  let _ j l : Fintype (Held B nx mk save s j l) := @Fintype.ofFinite _ (finite_held hQ hB h once j l)
  have fresh : Poly (Q.round n).par fun p => (.natAdd _ ⟨p.2.1.n, p.2.2⟩ : Fin (B p.1 + 1 + n p.1)) :=
    (hB₁.toPoly.weaken.nat_add (PolyU.toPoly Poly.var)).of_enc fun _ => rfl
  have moved := ((exchange_spec hQ' allow before hR₀.weaken fresh).free (loose := fun _ => And.intro rfl rfl)).seq
    (placed.seq ((exchange_spec hQ' allow after hR₀.weaken fresh).free (loose := fun _ => And.intro rfl rfl)))
  exact moved.steps (.const 1) (fun _ => le_rfl) fun _ => by simp

variable {c : Q.par.ι → ℕ}
  (shared : ∀ i k, (s i).reduceOption.countP (fun x => (two && x.1) == k) = (bif k then two.toNat else 1) * c i)
include shared

/-- All rounds. A round has the weight 0, 2 or 3, which names the circuit that it copies; so the sum over the schedule
gives `c i` copies of each circuit. -/
private theorem stg_rounds : HStg Q False a o (fun i => 1 + (s i).length * 24)
      (fun i => (3 * two.toNat + 2) * c i) (fun i => B i + 1 + (s i).length + 1)
      (.when (A := fun _ => Unit) ⊤)
      (.when (A := fun j =>
        Junk (Leftover o B kinds nx mk save s j) (s (Q.π j)).length × State B nx mk save s j (s (Q.π j)).length) ⊤)
      (fun 𝓑 j => (plan (given _ _ 𝓑 two) 𝓑.env kinds (h j) (done j) (mk j) (memory (nx j) (mk j) (save j))).rounds
        ((s (Q.π j)).getD · none) _) (.shared two ⊓ .fixed) := by
  have hB₁ : PolyU Q.par fun i => B i + 1 := hB.un_succ
  let C := Held B nx mk save s
  let X j := Fin (B (Q.π j) + 1) → Bool
  let E := Leftover o B kinds nx mk save s
  let n i := (s i).length
  let σ i l := (s i).getD l none
  let P (𝓑 : Plug) j := plan (given _ _ 𝓑 two) 𝓑.env kinds (h j) (done j) (mk j) (memory (nx j) (mk j) (save j))
  have hm : PolyU Q.par n := hs.un_length
  have hX : Q.Reg X := .pi (.fin (hQ.poly hB₁)) .bool
  have hQ' := hQ.round n
  have hS' := reg_state hQ hB h once (s := s) (n := n) 1
  have hE := reg_left known hQ ho hB h once (s := s) (n := n)
  have hR := (hB₁.un_add hm).un_succ
  obtain ⟨_, hb, short⟩ := exists_leafCount_junk_le known hQ ho hB h hs once
  have junk : (Q.round n).Reg fun p => Junk (E p.1) p.2.1.n := .of_le hb.weaken fun p z _ => short p.1 _ p.2.2.le z
  let fresh (p : (Q.round n).par.ι) : Fin (B p.1 + 1 + n p.1) := .natAdd _ ⟨p.2.1.n, p.2.2⟩
  have moved := stg_moved known modes hQ ha ho hB h hs done allow once
  have kept := (HStg.guided (Q := Q.round n) (K := fun p => Junk (E p.1) p.2.1.n) (A := fun p => C p.1 p.2.1.n × X p.1)
    (B := fun p => E p.1 p.2.1.n × C p.1 (p.2.1.n + 1) × X p.1) (R := ⊤) (P := ⊤) (P' := ⊤)
    (r := fun p => B p.1 + 1 + n p.1 + 1) (C := fun 𝓑 p _ => Plan.exchange (fresh ((Q.round n).π p)) ⨾
      onRegs (Plan.fixed ..) ((P 𝓑 p.1).round (σ (Q.π p.1)) p.2.1.n) ⨾ Plan.exchange (fresh ((Q.round n).π p))) hQ'
    (.of_small junk) (moved.weaken junk)).codes (α₁ := .when ⊤) (β₁ := .when ⊤) (by simp [Codes.when])
    (by simp [Codes.when])
  have assoc := QStg.map (rev := False) hQ' (.of_small (junk.prod (hE.prod hS'))) (.of_small ((junk.prod hE).prod hS'))
    (f := fun _ => (Equiv.prodAssoc ..).symm) (fun _ => Equiv.prodAssoc ..)
    ((Poly.var.fst.mk Poly.var.snd.fst).mk Poly.var.snd.snd) (Poly.var.fst.fst.mk (Poly.var.fst.snd.mk Poly.var.snd))
    (fun _ _ _ => rfl) (fun _ _ _ => trivial) nofun
  have start := QStg.map (rev := False) hQ (.of_small QCtx.Reg.unit)
    (.of_small (QCtx.Reg.unit.prod ((reg_held hQ hB h once fun _ => 0).prod hX)))
    (f := fun j _ => ((), ⟨([], ⟨0⟩), ⟨.nil, Nat.zero_le _⟩, done j⟩, fun _ => false)) (fun _ _ => ())
    (.mk .unit (.mk ((once.first.weaken.mk (.const (([], ⟨0⟩) : Hole.Cfg))).of_enc fun _ => rfl)
      (.lam (.fin (hQ.poly hB₁).weaken) (.const false)))) .unit (fun _ _ _ => rfl) (fun _ _ _ => trivial) nofun
  let V (𝓑 : Plug) j l := if hl : l < n (Q.π j) then guided (fun _ : Junk (E j) l => Plan.exchange (.natAdd _ ⟨l, hl⟩) ⨾
    onRegs (Plan.fixed ..) ((P 𝓑 j).round (σ (Q.π j)) l) ⨾ Plan.exchange (.natAdd _ ⟨l, hl⟩)) ⨾
      beside (map (Equiv.prodAssoc ..).symm) else .step 0
  let codes (𝓑 : Plug) j l := Codes.when (A := fun j => Junk (E j) l × C j l × X j) ⊤ 𝓑 j
  have one : HStg (Q.round n) False (fun p => a p.1) (fun p => o p.1) (fun _ => 23)
      (fun p => weight two (σ p.1 p.2.1.n)) (fun p => B p.1 + 1 + n p.1 + 1) (fun 𝓑 p => codes 𝓑 p.1 p.2.1.n)
      (fun 𝓑 p => codes 𝓑 p.1 (p.2.1.n + 1)) (fun 𝓑 p => V 𝓑 p.1 p.2.1.n) (.weighed ⊓ .fixed) :=
    ((kept.seq (HStg.small assoc hR.weaken (tight := _))).steps (.const 1) (fun _ => by simp)
      fun _ => by simp [σ]).congr fun 𝓑 p => by exact .symm (dite_eq_left (show p.2.1.n < n (Q.π p.1) from p.2.2))
  have total i : ∑ l ∈ Finset.range (n i), weight two (σ i l) = (3 * two.toNat + 2) * c i := by
    simp only [weight_eq, Finset.sum_add_distrib, ← Finset.mul_sum, σ, n, sum_any_getD, shared, cond]
    ring
  have all := HStg.chain (Q := Q) (rev := False) (a := a) (o := o) (r := fun i => B i + 1 + n i + 1)
    (S := fun _ j l => Junk (E j) l × C j l × X j) (E := fun 𝓑 j => (P 𝓑 j).rounds (σ (Q.π j))) (σ := codes) (V := V)
    (M := fun _ _ => 23) (d := fun i l => weight two (σ i l)) (tight'' := .shared two ⊓ .fixed) hm
    (fun _ _ _ => rfl) (HStg.small (a := a) (o := o) start hR (tight := .weighed ⊓ .fixed)) one
    fun i u v none each => by
      have count b : (u + ∑ l ∈ Finset.range (n i), v l).1 b = (bif b then two.toNat else 1) * c i := by
        rw [Prod.fst_add, Pi.add_apply, eq_of_weight (two := two) (k := .none) none.1, Prod.fst_sum,
          Finset.sum_apply, ← shared, ← sum_any_getD]
        exact (zero_add _).trans (Finset.sum_congr rfl fun l hl => eq_of_weight (each l (Finset.mem_range.1 hl)).1 b)
      exact ⟨⟨by simp [count, total], by simp [count]⟩, Tally.add_sum_mem none.2 fun l hl => (each l hl).2⟩
  exact all.steps (.const 1) (fun i => by simp [n]) fun i => (zero_add _).trans (total i)

/-- The universal template for a schedule `s` at whose end the algorithm has halted. The register holds the records, the
present job and what is saved beside the configuration, so that the algorithm is run once. -/
private theorem exists_caller [∀ j, Enc.Injective (Y j)]
    (outputs : Small Q.all Y fun j y => ∃ u, (nx j).Seen u ∧ nx j u = .inl y) :
    HCalls Q a o (fun _ => 1) (fun i => (3 * two.toNat + 2) * c i)
      (fun i => B i + 1 + (s i).length + 1) (fun j y => ∃ u, (nx j).Seen u ∧ nx j u = .inl y)
      (fun 𝓑 j => (plan (given _ _ 𝓑 two) 𝓑.env kinds (h j) (done j) (mk j) (memory (nx j) (mk j) (save j))).caller
        ((s (Q.π j)).getD · none)) (.shared two ⊓ .fixed) := by
  let n i := (s i).length
  let T j := Junk (Leftover o B kinds nx mk save s j) (n (Q.π j)) × State B nx mk save s j (n (Q.π j))
  obtain ⟨size, hsize, held⟩ := exists_leafCount_held_le hQ hB h once (s := s)
  have marked j l (c : Held B nx mk save s j l) : leafCount (mk j c.answers) ≤ size j :=
    ((Nat.le_add_right ..).trans (Nat.le_add_right ..)).trans (held j l c)
  have records : Q.Occ (fun _ => List BinaryTree) fun j y => leafCount y ≤ size j :=
    .of_small (.of_le hsize fun _ _ => id)
  obtain ⟨_, hb, short⟩ := exists_leafCount_junk_le known hQ ho hB h hs once
  have last : Q.Reg T := QCtx.Reg.prod (.of_le hb fun j z _ => short j _ le_rfl z)
    ((reg_held hQ hB h once _).prod (.pi (.fin (hQ.poly hB.un_succ)) .bool))
  let final {j} (x : T j) : Held B nx mk save s j (n (Q.π j)) := x.2.1
  have stored := (poly_held (Δ := Q.on T) (c := fun p => final p.2.1) Poly.var.snd.fst).fst
  have out : Poly (Q.on T) fun p => (nx p.1 (final p.2.1).answers).getLeft (final p.2.1).halts :=
    PolyT.congr (PolyT.tl stored.snd.fst) fun p =>
      congrArg (fun z => (enc z).tl) (Sum.inl_getLeft _ (final p.2.1).halts).symm
  have marks : Poly (Q.on T) fun p => mk p.1 (final p.2.1).answers := stored.fst
  have measured := HCalls.born (X := T) (stg_rounds known modes hQ ha ho hB h hs done allow once shared)
    (.of_small last) (fun _ _ _ => trivial) (fun _ _ _ _ _ => trivial)
    (out := fun j x => (mk j (final x).answers, (nx j (final x).answers).getLeft (final x).halts)) (marks.mk out)
    (records.prod (.of_small outputs)) fun j x _ => ⟨marked j _ _, _, (final x).seen, (Sum.inl_getLeft ..).symm⟩
  have shown := measured.shown (v := fun _ y => enc y.1) [false] fun _ _ _ => rfl
  exact (shown.map (f := fun _ => Prod.snd) Poly.var.snd (.of_small outputs) fun _ _ => And.right).steps
    (((PBd.const 1).add (hs.un_length.bd.mul (.const 24))).add (.const 2)) (fun i => by simp) fun i => by simp

end Universal

theorem HUnit.RunsOn.comp {𝓑 : Plug} {a o a' o' : ℕ} {T : HUnit a' o'} {X X' : Type} {code : X → Fin a' → Bool} {R}
    (h : T.RunsOn 𝓑 a o code R) {φ : X' → X} (inj : Injective φ) : T.RunsOn 𝓑 a o (code ∘ φ) (R ∘ φ) :=
  have ⟨_, carried, reads⟩ := h
  ⟨_, Compiles.pull carried inj, fun x => reads (φ x)⟩

private theorem printed_schedule {two keep : Bool} {p : List Bool} (t) :
    Universal.Schedule two (schedule two keep t p) := by
  cases keep
  · exact ⟨t, .inl ⟨p.length, by simp [schedule, block, List.flatMap_def]⟩⟩
  · exact ⟨t, .inr ⟨p, by simp [schedule, block]⟩⟩

/-- A second subroutine is given exactly if `two` holds. -/
private theorem isSome_second (a o : ℕ) (𝓑 : Plug) (two : Bool) : (Universal.given a o 𝓑 two).second.isSome = two := by
  cases two <;> rfl

/-- For a single box, the given second subroutine is that of the box if `two` holds, and there is none otherwise. -/
private theorem seconds_single {a o : ℕ} (β : HBox a o) (two : Bool) :
    bif two then Universal.Seconds β (Universal.given a o (.single β) two).second true
    else (Universal.given a o (.single β) two).second = none := by
  cases two
  exacts [rfl, ⟨_, rfl, Plug.widen_self β.flip⟩]

variable [HMode] [Phase] {Γ : Ctx} {a o a' : Γ.ι → ℕ} {I : Γ.ι → Type} [∀ i, Enc (I i)]
  {P : ∀ i, I i → Prop} {c : (Γ.ext I P).ι → ℕ} {p : Γ.ι → List Bool} {keep : Bool}

open Universal in
/-- The construction in the proof of P02 Fact 19.2 (P03 Fact 2.2) and of its variant with pairs of applications (P03
Lemma 18.8, first step), stage by stage. For each member of `p` there is a pair of applications, or one in its direction
if `keep` holds, all to one fixed register; the calls of a run find their places in turn. The input is computed from its
code by `back`. -/
theorem HFast.exists_rounds {kinds : List HSlot} (known : HSlot.Lists kinds) {two : Bool}
    (modes : HMode.two ↔ two) {o' : Γ.ι → ℕ} {Y : ∀ i, I i → Type} [∀ i x, Enc (Y i x)] [∀ i x, Enc.Injective (Y i x)]
    {t : ∀ z : (Γ.ext I P).ι, Alg holeSig (Y z.1 z.2.1)}
    (h : HFast (Γ.ext I P) (fun z => a z.1) (fun z => o z.1) (fun _ => 1) c t) (hΓ : (QCtx.of Γ).Ok)
    (small : Small Γ I P) (ha : PolyU Γ a) (ho : PolyU Γ o) (hp : Poly Γ p)
    (H : ∀ z h y, (t z).Shown (.aloud holeAns) h y → ((flagsOf h).map (keep && ·)).Sublist (p z.1)) (ha' : PolyU Γ a')
    (ho' : PolyU Γ o') {code : ∀ i, I i → List Bool}
    {back : ∀ i, {b // ∃ x, P i x ∧ b = padTo (a' i) (code i x)} → Subtype (P i)}
    (decode : (Γ.ext _ fun i b => ∃ x, P i x ∧ b = padTo (a' i) (code i x)).Le (Γ.ext I P) fun z => ⟨z.1, back z.1 z.2⟩)
    (back_code : ∀ i x hx, back i ⟨_, x, hx, rfl⟩ = ⟨x, hx⟩) {read : ∀ i x, List Bool → Y i x}
    {write : ∀ i x, Y i x → Fin (o' i) → Bool}
    (hw : Poly ((Γ.ext I P).ext _ fun z => (t z).Out holeAns) fun z => write z.1.1 z.1.2.1 z.2.1)
    (spelt : ∀ z y, (t z).Out holeAns y → read z.1 z.2.1 (.ofFn (write z.1 z.2.1 y)) = y)
    (allow : HMode.allow := by trivial) (copies : Γ.ι → List Bool → Prop := fun _ => ⊤)
    (listed : ∀ i t, copies i ((schedule two keep t (p i)).reduceOption.map Prod.snd) := by
      exact fun _ _ => trivial) :
    ∃ T : ∀ i, HUnit (a' i) (o' i), Poly Γ T ∧ (PBd Γ fun i => (T i).cost) ∧
      ∀ i, (T i).WF (a i) (o i) ∧ ((T i).Shares two (applications keep (p i)) ∧ (T i).OnFixed) ∧
        (∀ wf (β : HBox (a i) (o i)) x hx, (t ⟨i, x, hx⟩).Dist (holeLaws β)
          ((((T i).box wf β).law (padTo (a' i) (code i x))).map fun y => read i x (.ofFn y))) ∧
        ∀ (A : ∀ x, Universal.Given (a i) (o i) → Script (Y i x) → Prop) (𝓑 : Plug) (_ : 𝓑.Ready (a i) (o i)) any,
          (∀ x hx 𝓡, (given (a i) (o i) 𝓑 two).Admits any 𝓡 → SpellsAt 𝓡 𝓑.env (A x 𝓡) (t ⟨i, x, hx⟩)) →
            ∃ 𝓢 e, (T i).Carries 𝓑 (a i) (o i) 𝓢 e ∧ Implements (fun x : Subtype (P i) => code i x) (fun x => read i x)
              (A ·.1) (given (a i) (o i) 𝓑 two) 𝓢 any (copies i) := by
  have hQ := hΓ.ext small
  obtain ⟨v, save, unrolls, once⟩ := h.brisk.exists_control (Q := HJob) (A := List Bool)
    (fun _ J => ⟨List.replicate J.w false, List.length_replicate⟩) hQ.inp hQ.all.unary
  obtain ⟨B, hB, meek⟩ := h.exists_meek (Q := (QCtx.of Γ).ext I P) hQ unrolls
  have done j := (meek j).done_schedule (unrolls j) modes.1 (H j) le_rfl
  have built := exists_caller known modes hQ ha ho hB meek
    (Poly.hole_schedule two keep ((((Poly.un_const 3).un_mul hB).un_add (.un_const 2)).un_mul hB) hp) done allow once
    (fun _ _ => count_schedule ..) (h.feas.small.mono fun j y ⟨_, met, halts⟩ => (unrolls j).out met halts)
  let σ i l := (schedule two keep ((3 * B i + 2) * B i) (p i)).getD l none
  let parts (𝓑 : Plug) i (x : Subtype (P i)) :=
    plan (given _ _ 𝓑 two) 𝓑.env kinds (meek ⟨i, x⟩) (done ⟨i, x⟩) (v ⟨i, x⟩).marks
      (memory ((v ⟨i, x⟩).control holeAns) (v ⟨i, x⟩).marks (save ⟨i, x⟩))
  let R (𝓑 : Plug) i (x : Subtype (P i)) :
      Caller 𝓑.T (B i + 1 + (schedule two keep ((3 * B i + 2) * B i) (p i)).length + 1) (Fin (o' i) → Bool) :=
    ((parts 𝓑 i x).caller (σ i)).map (write i x)
  have reads (𝓑 : Plug) i x u : read i x.1 (.ofFn (write i x.1 ((parts 𝓑 i x).out u))) = (parts 𝓑 i x).out u :=
    spelt ⟨i, x⟩ _ ((unrolls ⟨i, x⟩).out u.seen (Sum.inl_getLeft _ u.halts).symm)
  have written := built.map (f := fun z => write z.1 z.2.1) (P' := ⊤)
    (Poly.extMono (Γ := Γ.ext I P) hw fun j _ ⟨_, met, halts⟩ =>
      (unrolls j).out met halts)
    (.of_small (QCtx.Reg.pi (.fin ho'.weaken) .bool)) fun _ _ _ => trivial
  have coded : ((QCtx.of Γ).ext _ fun i b => ∃ x, P i x ∧ b = padTo (a' i) (code i x)).Ok :=
    hΓ.ext ((QCtx.Reg.pi (.fin ha') .bool).mono fun _ _ _ => trivial)
  obtain ⟨w, D, poly, ⟨n, hn', cost⟩, spec⟩ := HCalls.unitOn (R := fun 𝓑 i b => R 𝓑 i (back i b))
    (written.via coded (φ₀ := id) (φ := fun z => ⟨z.1, back z.1 z.2⟩) ⟨fun _ => rfl, .refl, decode⟩) hΓ ha' ho'
  choose wf counted tied using spec
  have runs i (𝓑 : Plug) (good : 𝓑.Good (a i) (o i)) : (HUnit.mk (w i) _ (D i)).RunsOn 𝓑 (a i) (o i)
      (fun x : Subtype (P i) => padTo (a' i) (code i x)) (R 𝓑 i) := by
    have pulled := (tied i 𝓑 good).comp (φ := fun x : Subtype (P i) => ⟨padTo _ (code i x), x, x.2, rfl⟩)
      fun x x' same => (back_code i _ x.2).symm.trans ((congrArg (back i) same :).trans (back_code i _ x'.2))
    have same : (fun x : Subtype (P i) => R 𝓑 i (back i ⟨_, x, x.2, rfl⟩)) = R 𝓑 i :=
      funext fun x => congrArg (R 𝓑 i) (back_code i _ x.2)
    exact same ▸ pulled
  refine ⟨_, poly, ((PBd.const 4).mul hn').of_le cost, fun i => ⟨wf i,
    ⟨Tally.of_mem_shared (counted i).2.1, (counted i).2.2⟩, fun wf β x hx => ?_, fun A 𝓑 ready any spells => ?_⟩⟩
  · have law := (runs i (.single β) Plug.good_single).hasLaw wf ⟨x, hx⟩
    let U := (given (a i) (o i) (.single β) two).second
    have second : bif two then Seconds β U true else U = none := seconds_single β two
    refine (unrolls ⟨i, x, hx⟩).dist (fun _ _ => HJob.length_of_law) fun f F above => ?_
    exact caller_le (known := known) (C := (given (a i) (o i) (.single β) two).circuit) (Plug.widen_self β)
      modes second above
      ((congrArg (fun out => Caller.HasLaw ⟨_, _, out⟩ β.adv _)
        (funext fun p => reads (.single β) i ⟨x, hx⟩ _)).mp (law.map fun y => read i x (.ofFn y)))
  · have := ready.finite
    obtain ⟨V, carries, implements⟩ := (runs i 𝓑 ready.good).purify (hT := wf i)
    refine ⟨_, _, carries, B i + 1, _, parts 𝓑 i, fun x => write i x, fun g => (fun _ => false, 𝓑.emb ∘ g),
      ⟨by rw [isSome_second]; exact printed_schedule _, listed i _, fun _ _ => rfl⟩, fun x => ?_, reads 𝓑 i,
      Prod.ext rfl (funext fun _ => 𝓑.emb_blank), by exact implements⟩
    exact ⟨_, _, obeys known (given _ _ 𝓑 two) (inst := .of_injective _ 𝓑.emb.injective) _, fun 𝓡 admitted =>
      plays (unrolls ⟨i, x⟩) (meek ⟨i, x⟩) (spells x x.2 𝓡 admitted)⟩

end QL
