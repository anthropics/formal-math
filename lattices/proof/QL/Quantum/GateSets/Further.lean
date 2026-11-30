/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Machine.Bits
public import PaperDefs.Common.Circuits
public import QLStatement.Base.Model.Lawful
import QL.Quantum.Ops.Placed
public import QL.Quantum.Uniform.Rules
public import QL.Quantum.Ops.Sockets
public import QLStatement.Base.Tie.Circuit.Hadamard
import QL.Quantum.Stages.Rules.Forms
import QL.Data.Index.Words
import Batteries.Data.BitVec.Lemmas

/-! # The gates of a set `𝒢` as foreign gates of our circuits -/

public section

namespace QL

open Crypto Matrix

theorem word_ofFn {k : ℕ} (y : Fin k → Bool) : Common.word k (.ofFn y) = .ofFnLE y := by ext; simp [Common.word]

/-- The name of the gate or of its inverse, where a foreign gate is named by the pair. -/
@[expose] def Foreign.code (f : Foreign) (inv : Bool) : BinaryTree := bif inv then f.name.tl else f.name.hd

theorem Foreign.poly_code {Γ : Ctx} {f : Γ.ι → Foreign} {b : Γ.ι → Bool} (hf : Poly Γ f) (hb : Poly Γ b) :
    Poly Γ fun i => (f i).code (b i) :=
  hb.cond_bool (poly_name hf).val_tl.weakenSub (poly_name hf).val_hd.weakenSub

/-- The foreign gate or its inverse has no controls and the matrix `U`. -/
@[expose] def HEnv.Is (E : HEnv) (f : Foreign) (inv : Bool) {k : ℕ} (U : Matrix (BitVec k) (BitVec k) ℂ) : Prop :=
  f.a = 0 ∧ k = f.o ∧ ∀ x y z, E.dir f inv x y z = U (Common.word _ (.ofFn y)) (Common.word _ (.ofFn z))

namespace GateSet

variable (𝒢 : GateSet)

/-- The gates `γ` and `γ'` are inverse to each other. -/
@[expose] def Inverts (γ γ' : 𝒢.Gate) : Prop :=
  𝒢.arity γ' = 𝒢.arity γ ∧ ∀ y x, 𝒢.mat γ' (Common.word _ y) (Common.word _ x) =
    star (𝒢.mat γ (Common.word _ x) (Common.word _ y))

/-- The gate with the code `g`. -/
noncomputable def named (g : BinaryTree) : Option 𝒢.Gate := Function.partialInv enc g

theorem named_enc (γ : 𝒢.Gate) : 𝒢.named (enc γ) = some γ := Function.partialInv_left Enc.Injective.inj γ

variable {𝒢} in
/-- The gate `γ`, whose inverse is `γ'`. -/
@[expose] def foreign (γ γ' : 𝒢.Gate) : Foreign := ⟨enc γ ⫶ enc γ', 0, 𝒢.arity γ⟩

/-- A gate is named by its code and the code of its inverse. -/
@[expose, reducible] noncomputable def extra : Extra where
  env.V f _ := (𝒢.named f.name.hd).elim 1 fun γ =>
    if 𝒢.arity γ = f.o then .of fun y z => 𝒢.mat γ (Common.word _ (.ofFn y)) (Common.word _ (.ofFn z)) else 1
  env.unitary := by
    rintro ⟨g, a, k⟩ _
    cases 𝒢.named g.hd with
    | none => exact .one
    | some γ =>
      dsimp only [Option.elim]
      split
      · obtain rfl : _ = k := ‹_›
        simp only [word_ofFn]
        exact Ket.IsUnitary.submatrix (𝒢.unitary γ).1 (bitsEquiv _).symm
      · exact .one
  allows f := ∃ γ γ' : 𝒢.Gate, foreign γ γ' = f ∧ 𝒢.Inverts γ γ'

variable {𝒢} {γ γ' : 𝒢.Gate}

theorem is_foreign : 𝒢.extra.env.Is (foreign γ γ') false (𝒢.mat γ) :=
  ⟨rfl, rfl, fun _ y z => by
    change ((𝒢.named (enc γ)).elim 1 fun _ => _ : Matrix _ _ ℂ) y z = _
    rw [named_enc]
    exact congrArg (fun M : Matrix _ _ ℂ => M y z) (ite_eq_left rfl)⟩

theorem Inverts.is (h : 𝒢.Inverts γ γ') : 𝒢.extra.env.Is (foreign γ γ') true (𝒢.mat γ') :=
  ⟨rfl, h.1, fun x y z => (congrArg star (is_foreign.2.2 x z y)).trans (h.2 ..).symm⟩

end GateSet

/-- The foreign gates that may be applied are gates of `𝒢`, under their codes. -/
class Extra.In [Extra] [al : Allowed] (𝒢 : GateSet) : Prop where
  gate {f b} : al.ok f b → ∃ γ : 𝒢.Gate, enc γ = f.code b ∧ Extra.env.Is f b (𝒢.mat γ)

instance Extra.In.none (𝒢 : GateSet) : Extra.In 𝒢 := ⟨nofun⟩

instance Extra.In.extra (𝒢 : GateSet) : @Extra.In 𝒢.extra 𝒢.extra.allowed 𝒢 :=
  @Extra.In.mk 𝒢.extra 𝒢.extra.allowed 𝒢 <| by
    rintro _ (_ | _) ⟨γ, γ', rfl, inverts⟩
    exacts [⟨γ, rfl, GateSet.is_foreign⟩, ⟨γ', rfl, inverts.is⟩]

/-- Each gate of `G` with `good` is carried out exactly by a circuit of our gates, which is computed in polynomial
time. -/
class Gates.Native {G : Type} [Gates G] [Gates.Matrices G] [Enc G] [Extra] [al : Allowed] (good : G → Prop) : Prop where
  gates {Γ : Ctx} {n : Γ.ι → ℕ} (hn : PolyU Γ n) {l : ∀ i, List (Placed (n i) G)} (hl : Poly Γ l) :
    ∃ D : ∀ i, Placed (n i) G → Circ (Fin (n i)), Poly Γ (fun i => (l i).flatMap (D i)) ∧
      ∀ i p, good p.gate → (D i p).WF ∧ gatesOp (D i p) = (circuitOperator [p]).submatrix .ofFnLE .ofFnLE

variable [Extra] {𝒢 : GateSet} {n : ℕ} {g : BinaryTree}

/-- `g` names a gate on two qubits that circuits may contain, with the matrix `U`. -/
structure Extra.Names (g : BinaryTree) (U : Matrix (BitVec 2) (BitVec 2) ℂ) : Prop where
  allows : Extra.allows ⟨g, 0, 2⟩
  is : Extra.env.Is ⟨g, 0, 2⟩ false U

private theorem Extra.Names.op [Phase] {U} (h : Extra.Names g U) {Q : QCtx} (hQ : Q.Ok) : QOp Q fun _ =>
    Matrix.of fun y x : Fin 2 → Bool => U (Common.word 2 [y 0, y 1]) (Common.word 2 [x 0, x 1]) := by
  refine (QOp.gates hQ (n := fun _ => 2) (.const (UnaryNumber.mk 2)) (D := fun _ => [.ext ⟨g, 0, 2⟩ false [] [0, 1]])
    (.const _) fun _ => List.forall_mem_singleton.2 ⟨h.allows, rfl, rfl, .nil, by decide, nofun⟩).congr fun _ => ?_
  ext y x
  simp [gatesOp, wordProd, Gate.op, h.is.2.2, Gate.read]

/-- The gate is applied once, to the bits `u` and `v`. -/
theorem QOp.phase16 [Phase] (h : Extra.Names g GateSet.phase16) {Q : QCtx} (hQ : Q.Ok) {B : Q.all.ι → Type}
    [∀ j, Enc (B j)] [∀ j, Enc.Injective (B j)] [∀ j, Fintype (B j)] [∀ j, DecidableEq (B j)] (hB : Q.Reg B)
      {u v : ∀ j, B j → Bool}
    (hu : Poly (Q.on B) fun p => u p.1 p.2.1) (hv : Poly (Q.on B) fun p => v p.1 p.2.1) : QOp Q fun j =>
      diagonal fun b => if u j b && v j b then Complex.exp (2 * Real.pi * Complex.I / 16) else 1 := by
  have gate : QOp Q fun _ =>
      diagonal fun y : Fin 2 → Bool => if y 0 && y 1 then Complex.exp (2 * Real.pi * Complex.I / 16) else 1 := by
    refine (h.op hQ).congr fun _ => ?_
    ext y x
    obtain ⟨a, b, rfl⟩ : ∃ a b, y = ![a, b] := ⟨y 0, y 1, by decide +revert⟩
    obtain ⟨c, d, rfl⟩ : ∃ a b, x = ![a, b] := ⟨x 0, x 1, by decide +revert⟩
    have word (a b : Bool) : Common.word 2 [a, b] = .ofNat 2 (a.toNat + 2 * b.toNat) := by decide +revert
    cases a <;> cases b <;> cases c <;> cases d <;>
      simp [word, GateSet.phase16, diagonal_apply]
  exact gate.diagonal_comp hB (g := fun j b => ![u j b, v j b]) (hu.vecCons (hv.vecCons .vecEmpty))

omit [Extra] in
/-- PAPER. P01 Definition A.8: the printed step `Staged.controlledHadamard` is the gate of the set. -/
theorem mat_controlledHadamard (y x : Bool × ZMod 2) : Staged.controlledHadamard.mat y x =
    GateSet.controlledHadamard (Common.word 2 [y.1, y.2 = 1]) (Common.word 2 [x.1, x.2 = 1]) := by
  have word (a b : Bool) : Common.word 2 [a, b] = .ofNat 2 (a.toNat + 2 * b.toNat) := by decide +revert
  have two (b : ZMod 2) : b = 0 ∨ b = 1 := by decide +revert
  obtain ⟨a, b⟩ := y
  obtain ⟨c, d⟩ := x
  cases a <;> cases c <;> obtain rfl | rfl := two b <;> obtain rfl | rfl := two d <;>
    simp +decide [Staged.controlledHadamard, Ket.ctl, word, GateSet.controlledHadamard, Crypto.Gate.mat, Ket.had]

theorem Extra.Had.of_op (h : ∀ {Q : QCtx}, Q.Ok → QOp Q fun _ => Matrix.of fun y x : Fin 2 → Bool =>
    GateSet.controlledHadamard (Common.word 2 [y 0, y 1]) (Common.word 2 [x 0, x 1])) : Extra.Had where
  gate {Q} hQ := by
    have wire {P} (i : Fin 2) : Poly (Q.all.ext (fun _ => Fin 2 → Bool) P) fun p => p.2.1 i :=
      have index := Poly.const (Γ := Q.all.ext (fun _ => Fin 2 → Bool) P) i
      (Poly.var.app (j := fun _ => i) index :)
    have place : Poly (Q.on fun _ => Bool × ZMod 2) fun p => ![p.2.1.1, (finTwoEquiv : ZMod 2 ≃ Bool) p.2.1.2] :=
      Poly.var.fst.vecCons (Poly.var.snd.bitEquiv.vecCons .vecEmpty)
    let e : Bool × ZMod 2 ≃ (Fin 2 → Bool) :=
      ((piFinTwoEquiv fun _ => Bool).trans (.prodCongr (.refl _) (finTwoEquiv : ZMod 2 ≃ Bool).symm)).symm
    refine ((h hQ).conj (.prod .bool (.zmod (.const 2))) (e := fun _ => e) place
      ((wire 0).mk (wire 1).bitEquiv_symm :)).congr fun _ => ?_
    ext y x
    refine .trans ?_ ((mat_controlledHadamard y x).symm.trans (congrFun₂ (Staged.mat_tidy _) y x))
    have bit (b : ZMod 2) : decide (b = 1) = finTwoEquiv b := by fin_cases b <;> rfl
    rw [bit, bit]
    rfl

/-- The gate is applied once. -/
theorem Extra.Names.had (h : Extra.Names g GateSet.controlledHadamard) : Extra.Had := .of_op h.op

/-- The foreign gate on the qubits of `p` acts as `p`. -/
theorem Gate.op_ext_placed {p : Placed n 𝒢.Gate} {f b} (same : Extra.env.Is f b (𝒢.mat p.gate)) :
    (ext f b [] (.ofFn p.qubit)).op = p.operator.submatrix .ofFnLE .ofFnLE := by
  obtain ⟨g, a, k⟩ := f
  obtain ⟨-, rfl, same⟩ := same
  have picked (y : Fin n → Bool) :
      Common.word _ (.ofFn (read (𝒢.arity p.gate) (.ofFn p.qubit) y)) = pick p.qubit (.ofFnLE y) := by
    ext j hj
    simp [Common.word, pick, read, show j < 𝒢.arity p.gate from hj]
  ext y x
  simp only [op, of_apply, submatrix_apply, onQubits]
  exact ite_congr (by simp [AgreeOff, List.mem_ofFn]) (fun _ => (same ..).trans (congrArg₂ _ (picked y) (picked x)))
    fun _ => rfl

end QL
