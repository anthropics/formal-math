/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Crypto.Circuit.Sound
public import Crypto.Lang.Lib.BitArray

/-! # Registers: Hadamard gates, measurement, the zero state -/

namespace Crypto.Lang

open Matrix Quantum Crypto.Comp

variable {Ω Ξ : Type} {Θ : QSig Ω Ξ} {F : Θ.QOracle} {R W : Ctx} {Q : List Shape} {s : Shape} {n : ℕ}

/-- Passing the only variable. -/
@[simp] public theorem Args.Distinct.lift_var {r : R.Val} {w : W.Val}
    (h : (Args.cons (Wires.var .z) .nil : Args (Wires R W [s]) [s]).Distinct r w) (U : Operator [s]) :
    h.lens.lift U = U := by
  ext ⟨_, ⟨⟩⟩ ⟨_, ⟨⟩⟩; simp [Lens.lift_apply]

attribute [den] place_var

@[simp] public theorem Actuals.op_var {R' : Ctx} (σ : Args (Src R []) R') (r a) (U : R'.Val → Operator [s]) :
    op ⟨σ, .nil, .cons (.var .z) .nil⟩ r a U = U (σ.val (Src.get (W := []) r () ())) :=
  Args.Distinct.lift_var ..

/-! ## The Hadamard transform -/

/-- A Hadamard gate on each wire. -/
@[expose] public circuit hadamards {n : ℕ} (size n) (wire x : vec n) :=
  for a in x do H a

@[simp] public theorem clean_hadamards (r) : (hadamards (n := n)).Clean F r := fun _ => trivial

public theorem op_hadamards (r) : (hadamards (n := n)).op F r = (Basis.head (.bits n) []).lift (hadamard n) := by
  let h : Matrix Bool Bool ℂ := .of fun u v => (√2 : ℂ)⁻¹ * if u && v then -1 else 1
  rw [hadamard_eq_piKron, ← prodRev_lift_coord, Lens.lift_prodRev]
  refine congrArg prodRev (funext fun i => ?_)
  have : Gate.h.op = (Basis.head .one []).lift h := by
    ext ⟨_ | _, ⟨⟩⟩ ⟨_ | _, ⟨⟩⟩ <;> simp [Gate.op, Lens.lift_apply, h]
  simp only [Actuals.op, Circ.gate₁, Circ.op, this, ← Lens.lift_comp]
  rfl

/-! ## Measuring a register -/

/-- Measure the wires `x` into `m`, one word for each bit. -/
@[expose] public proc measureBits {n : ℕ} (size n) (var m : vec n) (wire x : vec n) :=
  round : for b in m, a in x do b ← measure a

public theorem actsOn_measureBits (r) (m : Fin n → Word) :
    ActsOn F [.bits n] (⟦measureBits⟧ r (m, ())) (fun z => (Basis.head _ []).lift (single z z 1))
      fun z => (fun i => bitW (z i), ()) := by
  refine (ActsOn.each (S := measureBits.round) (K := fun z => (Basis.head _ []).lift (single z z 1))
    (g := fun _ _ z => (bitW z, ())) (fun r w => (ActsOn.measure (F := F) (Q := [.one]) (.var .z) r w
      fun z => (bitW z, ())).congr (fun z => ?_) fun _ => rfl) r _).congr (fun z => ?_) fun z => ?_
  · ext ⟨_ | _, ⟨⟩⟩ ⟨_ | _, ⟨⟩⟩ <;> cases z <;> simp [Lens.lift_apply, Basis.cons_eq_iff]
  · have : single z z 1 = piKron fun i => single (z i) (z i) 1 := by
      ext x y
      simp only [piKron, single_apply, of_apply, Fintype.prod_boole, forall_and]
      congr 1; exact propext (and_congr funext_iff funext_iff)
    simp only [this, ← prodRev_lift_coord, Lens.lift_prodRev, ← Lens.lift_comp]
    rfl
  · run_proc []

/-- Measure the wires `x` into the words of a bit string. -/
@[expose] public proc measureString {n k : ℕ} (h : n ≤ k * 64) (size n k) (var y : vec k) (wire x : vec n) :=
  var m : vec n
  measureBits m x
  packBits h m y

public theorem actsOn_measureString {k : ℕ} (h : n ≤ k * 64) (y : Fin k → Word) :
    ActsOn F [.bits n] (⟦measureString h⟧ {} { y }) (fun z => (Basis.head _ []).lift (single z z 1))
      fun z => (wordsOfBits k (toBV z), ()) := by
  run_proc [measureString]
  exact ((actsOn_measureBits _ _).bind_applies fun z => den_packBits h z y ▸ .done _).congr
    (fun _ => Matrix.one_mul _) fun _ => rfl

/-- Flip the wires whose word in `m` is not zero. -/
@[expose] public circuit flipBits {n : ℕ} (size n) (in m : vec n) (wire x : vec n) :=
  for b in m, a in x do
    if b ≠ 0 then X a

@[simp, den] public theorem perm_flipBits (r q) :
    (flipBits (n := n)).perm F r q = (fun i => q.1 i ^^ decide (r.2.1 i ≠ (0 : Word)), ()) :=
  foldl_entry (·, ()) (fun i b => b ^^ decide (r.2.1 i ≠ (0 : Word))) (fun _ i => by
    run_proc []; split <;> simp_all) q.1

/-! ## The zero state -/

/-- The value on wires in state zero. -/
public theorem ActsOn.val_zero {α ι : Type} [Fintype ι] {t : Comp Θ α} {K : ι → Operator Q} {a : ι → α}
    (h : ActsOn F Q t K a) (f : α → ℝ) {k : ℕ} (hk : numQubits Q = k := by simp) :
    val ((close F t).map f) (Ket.zero k) = ∑ i, f (a i) * nsq (K i *ᵥ Pi.single (Basis.zero Q) 1) := by
  rw [← hk, ← h.val_map]
  congr 1; funext y; simp [Pi.single_apply, ← Basis.equiv_zero]

end Crypto.Lang
