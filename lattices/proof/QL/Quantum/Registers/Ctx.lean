/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.Registers.Raw
public import QL.Data.Sizes.Unary

/-! # Parameters and inputs of uniform circuits (P01 Convention A.9) -/

public section

namespace QL

open QL.BinaryTree

/-- The parameters from which a circuit is constructed, and all the data: parameters and input. -/
structure QCtx : Type 1 where
  /-- the parameters -/
  par : Ctx
  /-- the content of the input register -/
  all : Ctx
  /-- the parameters that belong to an input -/
  π : all.ι → par.ι

namespace QCtx

/-- No input but the parameters. -/
@[expose, reducible] def of (Γ : Ctx) : QCtx := ⟨Γ, Γ, fun i => i⟩

/-- One more input, of which `P` is known. -/
@[expose, reducible] def ext (Q : QCtx) (α : Q.all.ι → Type) [∀ j, Enc (α j)] (P : ∀ j, α j → Prop) : QCtx :=
  ⟨Q.par, Q.all.ext α P, fun p => Q.π p.1⟩

/-- The content of a register is a further input. -/
@[expose, reducible] def reg (Q : QCtx) (α : Q.all.ι → Type) [∀ j, Enc (α j)] : QCtx := Q.ext α fun _ _ => True

/-- The inputs of which `P` holds. -/
@[expose, reducible] def sub (Q : QCtx) (P : Q.all.ι → Prop) : QCtx := ⟨Q.par, Q.all.sub P, fun p => Q.π p.1⟩

/-- One more parameter, of which `P` is known. -/
@[expose, reducible] def extPar (Q : QCtx) (α : Q.par.ι → Type) [∀ i, Enc (α i)] (P : ∀ i, α i → Prop) : QCtx :=
  ⟨Q.par.ext α P, Q.all.ext (fun j => α (Q.π j)) fun j => P (Q.π j), fun p => ⟨Q.π p.1, p.2⟩⟩

/-- The number `l < n` of a round is a further parameter. -/
@[expose, reducible] def round (Q : QCtx) (n : Q.par.ι → ℕ) : QCtx :=
  Q.extPar (fun _ => UnaryNumber) fun i l => l.n < n i

/-- The parameters bound the time and the length of the input, and are part of it. -/
structure Ok (Q : QCtx) : Prop where
  unary : Q.par.Unary
  down : (Q.par.pull Q.π Q.all.inp).Le Q.all fun j => j
  inp : PBd Q.all fun j => (Q.all.inp j).size
  up : Q.all.Le Q.par Q.π
  /-- a bound for the logarithm of the size -/
  lg : Q.par.Bdd fun i l => Q.par.sz i < 2 ^ l

/-- Polynomially many qubits hold every member of `A j` (Convention A.9, Registers). -/
abbrev Reg (Q : QCtx) (A : Q.all.ι → Type) [∀ j, Enc (A j)] : Prop := Small Q.all A fun _ _ => True

/-- All the data and the content of a register. -/
abbrev on (Q : QCtx) (A : Q.all.ι → Type) [∀ j, Enc (A j)] : Ctx := Q.all.ext A fun _ _ => True

variable {Q : QCtx}

theorem Ok.of {Γ : Ctx} (h : PolyU Γ Γ.sz) (h' : PBd Γ fun i => (Γ.inp i).size) : (of Γ).Ok :=
  ⟨fun _ hn => hn.exists_polyU h, .refl, h', .refl, _, .sz, fun _ => Nat.lt_two_pow_self⟩

theorem Ok.ext (h : Q.Ok) {α : Q.all.ι → Type} [∀ j, Enc (α j)] {P : ∀ j, α j → Prop} (hα : Small Q.all α P) :
    (Q.ext α P).Ok :=
  have ⟨_, hm, le⟩ := hα
  have o : ((Q.ext α P).par.pull (Q.ext α P).π (Q.ext α P).all.inp).Le Q.all fun p => p.1 :=
    h.down.pull (Γ := Q.par.pull Q.π Q.all.inp) (π := fun p : (Q.ext α P).all.ι => p.1) Computes.inp.hd
  ⟨h.unary, o.cut ⟨Computes.inp.tl, (hm.le o).of_le fun p => le _ _ p.2.2⟩ fun p => p.2.2,
    h.inp.weaken.add Poly.var.2, h.up.ext, h.lg⟩

theorem Ok.extPar (h : Q.Ok) (α : Q.par.ι → Type) [∀ i, Enc (α i)] (P : ∀ i, α i → Prop) : (Q.extPar α P).Ok :=
  have ⟨_, hl, lt⟩ := h.lg
  ⟨h.unary.ext α P, h.down.under, h.inp.weaken.add Poly.var.2,
    h.up.under, _, (hl.weaken.add .var).add (.const 1), fun p =>
      (Nat.add_lt_add ((lt p.1).trans_le (Nat.pow_le_pow_right two_pos (Nat.le_add_right ..)))
        (Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_right two_pos (Nat.le_add_left ..)))).trans_eq
        ((Nat.mul_two _).symm.trans (pow_succ ..).symm)⟩

/-- A bound for the logarithm of a polynomial. -/
theorem Ok.exists_lg (h : Q.Ok) {n : Q.par.ι → ℕ} (hn : PBd Q.par n) : Q.par.Bdd fun i l => n i < 2 ^ l :=
  have ⟨_, hl, lt⟩ := h.lg; have ⟨d, hn⟩ := hn.exists_lt
  ⟨_, (PBd.const d.1).add (hl.mul (.const d.2)), fun i => (hn i).trans_le (by
    rw [pow_add, pow_mul]; exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (lt i) _))⟩

theorem Ok.round (h : Q.Ok) (n : Q.par.ι → ℕ) : (Q.round n).Ok := h.extPar ..

/-- What is computed from the parameters is computed from all the data. -/
theorem Ok.poly (h : Q.Ok) {β : Q.par.ι → Type} [∀ i, Enc (β i)] {f : ∀ i, β i} (hf : Poly Q.par f) :
    Poly Q.all fun j => f (Q.π j) := hf.le h.up

theorem Ok.pbd (h : Q.Ok) {n : Q.par.ι → ℕ} (hn : PBd Q.par n) : PBd Q.all fun j => n (Q.π j) := hn.le h.up

/-- A bound that is polynomial in all the data is polynomial in the parameters. -/
theorem Ok.exists_bd (h : Q.Ok) {n : Q.all.ι → ℕ} (hn : PBd Q.all n) : ∃ m, PBd Q.par m ∧ ∀ j, n j ≤ m (Q.π j) :=
  (hn.le h.down).of_pull

theorem Ok.exists_le_of (h : Q.Ok) {κ : Type} {φ : κ → Q.all.ι} {v : κ → BinaryTree} {n : κ → ℕ}
    (hn : PBd (Q.all.pull φ v) n) : ∃ m, PolyU Q.par m ∧ ∀ k, n k ≤ m (Q.π (φ k)) :=
  have ⟨_, hm, le⟩ := hn.of_pull; have ⟨_, hm, le'⟩ := h.exists_bd hm
  have ⟨_, hm, le''⟩ := h.unary _ hm
  ⟨_, hm, fun k => (le k).trans ((le' _).trans (le'' _))⟩

theorem Ok.exists_le (h : Q.Ok) {n : Q.all.ι → ℕ} (hn : PBd Q.all n) :
    ∃ m, PolyU Q.par m ∧ ∀ j, n j ≤ m (Q.π j) := h.exists_le_of (φ := fun j => j) hn

/-- The parameters `φ₀ i` and the data `φ j` for `Q'` are computed from those for `Q`. -/
structure Hom (Q Q' : QCtx) (φ₀ : Q.par.ι → Q'.par.ι) (φ : Q.all.ι → Q'.all.ι) : Prop where
  comm : ∀ j, Q'.π (φ j) = φ₀ (Q.π j)
  par : Q.par.Le Q'.par φ₀
  all : Q.all.Le Q'.all φ

/-- The further input is not read. -/
theorem Hom.weaken (Q : QCtx) (α : Q.all.ι → Type) [∀ j, Enc (α j)] (P : ∀ j, α j → Prop) :
    Hom (Q.ext α P) Q (fun i => i) fun p => p.1 := ⟨fun _ => rfl, .refl, Ctx.Le.refl.ext⟩

/-- The further parameter is not read. -/
theorem Hom.weakenPar (Q : QCtx) (α : Q.par.ι → Type) [∀ i, Enc (α i)] (P : ∀ i, α i → Prop) :
    Hom (Q.extPar α P) Q (fun p => p.1) fun p => p.1 :=
  ⟨fun _ => rfl, Ctx.Le.refl.ext, Ctx.Le.refl.ext⟩

/-- The further input is computed. -/
theorem Hom.cut {α : Q.all.ι → Type} [∀ j, Enc (α j)] {P : ∀ j, α j → Prop} {a : ∀ j, α j}
    (ha : Poly Q.all a) (h : ∀ j, P j (a j)) : Hom Q (Q.ext α P) (fun i => i) fun j => ⟨j, a j, h j⟩ :=
  ⟨fun _ => rfl, .refl, Ctx.Le.refl.cut ha h⟩

/-- The further parameter is computed. -/
theorem Hom.cutPar {α : Q.par.ι → Type} [∀ i, Enc (α i)] {P : ∀ i, α i → Prop} {a : ∀ i, α i} (hQ : Q.Ok)
    (ha : Poly Q.par a) (h : ∀ i, P i (a i)) :
    Hom Q (Q.extPar α P) (fun i => ⟨i, a i, h i⟩) fun j => ⟨j, a (Q.π j), h _⟩ :=
  ⟨fun _ => rfl, Ctx.Le.refl.cut ha h, Ctx.Le.refl.cut (hQ.poly ha) fun _ => h _⟩

end QCtx

end QL
