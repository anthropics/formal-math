/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.Built.Prepare.Regev.Bound
public import QL.Quantum.Uniform.Near
public import QL.Data.Read.Decode
public import QL.Quantum.Registers.Binary
import QL.Data.Matrix.Basic
import QL.Quantum.Uniform.Rules
import QL.Num.ZMod.Basic

/-! # The registers of the quantum step, and the circuits before and after the decoder -/

public section

namespace QL

open Real Matrix Crypto Crypto.Quantum QL.Ket

namespace Regev

theorem rep_cast {ι : Type} (M : ℕ) (c : ι → ℚ) : rep M c = rep M fun i => (c i : ℝ) := by
  funext j i
  rw [rep, rep, ← Rat.ceil_cast (α := ℝ)]
  push_cast
  rfl

theorem Words.val_red {m w : ℕ} {y : Fin m → ℤ} (h : ∀ i, |y i| * 2 < 2 ^ w) : Words.val (residueOf (2 ^ w) y) = y :=
  funext fun i => ZMod.valMinAbs_intCast ((mul_comm ..).trans_lt (h i)) le_rfl

theorem Words.abs_val_le {m w : ℕ} (y : Words m w) (i : Fin m) : |y.val i| ≤ 2 ^ w := by
  have := (y i).natAbs_valMinAbs_le.trans (Nat.div_le_self ..)
  rw [Int.abs_eq_natAbs]
  exact_mod_cast this

variable {X A T N : Type}

instance {Y : Type} [DecidableEq X] [DecidableEq A] [DecidableEq T] [DecidableEq N] [DecidableEq Y] :
    DecidableEq (Short X A T N × Y) := inferInstance

instance {Y W : Type} [DecidableEq X] [DecidableEq A] [DecidableEq T] [DecidableEq N] [DecidableEq Y] [DecidableEq W] :
    DecidableEq ((Short X A T N × Y) × W) := inferInstance

variable [Fintype X] [Fintype A] [Fintype T] [Fintype N] [DecidableEq X] [DecidableEq A] [DecidableEq T] [DecidableEq N]

/-- The first register is prepared by `P`, and `τ z` is computed into the second. -/
@[expose] noncomputable def load [Add T] (τ : X → T) (P : Apx (X × A) (X × A) N) : Apx ((X × A) × T) ((X × A) × T) N :=
  (Apx.exact (funMatrix fun s => (s.1, s.2 + τ s.1.1))).mul (P.left T)

/-- The operation `F` on the second register. -/
@[expose]
def onSecond (X A : Type) [DecidableEq X] [DecidableEq A] (F : Apx T T N) : Apx ((X × A) × T) ((X × A) × T) N :=
  .ctl fun _ => F

variable [Zero N] {ε : ℝ}

theorem good_load [AddCommGroup T] (τ : X → T) {P : Apx (X × A) (X × A) N} (h : P.Good ε) : (load τ P).Good ε :=
  ((Apx.Good.exact (funMatrix_isometry fun _ _ e => by grind)).mul h.left).mono (zero_add ε).le

/-- The state is within `ε` of `∑ φ(z, a) |z⟩|a⟩|τ z⟩`, where `φ` is the state that `P` is meant to prepare. -/
theorem knorm_load_sub_le [Zero A] [Zero X] [AddCommGroup T] (τ : X → T) {P : Apx (X × A) (X × A) N} (h : P.Good ε) :
    knorm ((load τ P).op *ᵥ ket 0 - funMatrix (fun p => ((p, τ p.1), 0)) *ᵥ P.ideal *ᵥ ket 0) ≤ ε := by
  have near := (good_load τ h).near (ket 0)
  have ideal : tensorOfTwo ((load τ P).ideal *ᵥ ket 0) (ket (0 : N)) =
      funMatrix (fun p => ((p, τ p.1), 0)) *ᵥ P.ideal *ᵥ ket 0 := by
    rw [load, Apx.mul, Apx.ideal_left, ← mulVec_mulVec, ← Prod.mk_zero_zero (M := X × A), ket, ← tensorOfTwo_single,
      kronecker_mulVec_tensorOfTwo, one_mulVec]
    simp [Apx.exact, tensorOfTwo_ket]
  rwa [tensorOfTwo_single, knorm_eq_sqrt (ket _), nsq_ket, sqrt_one, mul_one, ideal] at near

theorem good_onSecond {F : Apx T T N} (h : F.Good ε) : (onSecond X A F).Good ε := .ctl h.nonneg fun _ => h

theorem knorm_onSecond_sub_le [Zero A] [Zero X] {F : Apx T T N} (h : F.Good ε) (φ : T → ℂ) :
    knorm ((onSecond X A F).op *ᵥ funMatrix (place 0) *ᵥ φ - funMatrix (place 0) *ᵥ F.ideal *ᵥ φ) ≤ ε * knorm φ := by
  have near := (good_onSecond (X := X) (A := A) h).near (tensorOfTwo (ket 0) φ)
  have put (ψ : T → ℂ) : tensorOfTwo (tensorOfTwo (ket (0 : X × A)) ψ) (ket (0 : N)) =
      funMatrix (place 0) *ᵥ ψ := by
    rw [tensorOfTwo_ket, ket_tensorOfTwo, mulVec_mulVec, funMatrix_mul]
    rfl
  rwa [show (onSecond X A F).ideal = ctl fun _ => F.ideal from rfl, ctl_mulVec_tensorOfTwo_ket, put, put,
    knorm_eq_sqrt (tensorOfTwo (ket 0) φ), nsq_tensorOfTwo, nsq_ket, one_mul] at near

end Regev

open Regev

section
variable {Γ : Ctx} {J : Γ.ι → Type} [∀ i, Enc (J i)] [∀ i, Enumeration (J i)] {M m w : Γ.ι → ℕ}

@[poly] theorem Poly.words_val {z : ∀ i, Words (m i) (w i)} (hz : Poly Γ z) : Poly Γ fun i => (z i).val :=
  hz.fun_map (φ := fun _ => ZMod.valMinAbs) Poly.var.zmod_valMinAbs

@[poly] theorem Poly.rep {c : ∀ i, J i → ℚ} {j : ∀ i, J i → ZMod (M i)} (hM : Poly Γ M) (hc : Poly Γ c)
    (hj : Poly Γ j) : Poly Γ fun i => rep (M i) (c i) (j i) :=
  hc.fun_map₂ (φ := fun i c j => (j.val : ℤ) - M i * ⌈((j.val : ℚ) - c) / M i - 1 / 2⌉) hj <|
    Poly.var.snd.zmod_val.int_natCast.int_sub <| hM.weaken.int_natCast.int_mul <|
      ((Poly.var.snd.zmod_val.rat_natCast.rat_sub Poly.var.fst).rat_div hM.weaken.rat_natCast).rat_sub (.const _)
        |>.rat_ceil

@[poly high] theorem Poly.words_add {x y : ∀ i, Words (m i) (w i)} (hx : Poly Γ x) (hy : Poly Γ y) :
    Poly Γ fun i => x i + y i := by poly

@[poly high] theorem Poly.words_sub {x y : ∀ i, Words (m i) (w i)} (hx : Poly Γ x) (hy : Poly Γ y) :
    Poly Γ fun i => x i - y i := by poly

section
variable {A T N : Γ.ι → Type} [∀ i, Enc (A i)] [∀ i, Enc (T i)] [∀ i, Enc (N i)]
  {r : ∀ i, Short (Words (m i) (w i)) (A i) (T i) (N i)} {x : ∀ i, Words (m i) (w i)} (hr : Poly Γ r) (hx : Poly Γ x)
include hr hx

derive_poly Short.minus Short.plus [Short.first] given (X := Words m w)

end

theorem Small.words (hm : PBd Γ m) (hw : PolyU Γ w) : Small Γ (fun i => Words (m i) (w i)) fun _ _ => True :=
  (Small.finPi hm (.residue hw.bd)).mono fun _ _ _ _ => trivial

@[poly high] theorem Poly.words_zero (hm : PolyU Γ m) (hw : PolyU Γ w) : Poly Γ fun i => (0 : Words (m i) (w i)) :=
  (Poly.pi_zero (.fin hm) ((Poly.const 2).nat_pow hw).zmod_zero).resize_small (.words hm.bd hw) fun _ => trivial

theorem PolyDec.words (hm : PolyU Γ m) (hw : PolyU Γ w) : PolyDec Γ fun i => Words (m i) (w i) :=
  Poly.resize_small (PolyDec.pi (.fin hm) (.zmod ((Poly.const 2).nat_pow hw))) (Small.words hm.bd hw).weaken
    fun _ => trivial

end

/-- A function of the input `t` and the qubits `w` of a circuit, at arguments that are computed further in. -/
theorem Poly.at₂ {Q : QCtx} {T W Y S : Q.all.ι → Type} [∀ j, Enc (T j)] [∀ j, Enc (W j)] [∀ j, Enc (Y j)]
    [∀ j, Enc (S j)] {f : ∀ j, T j → W j → Y j} (hf : Poly ((Q.reg T).on fun p => W p.1) fun p => f p.1.1 p.1.2.1 p.2.1)
    {P} {t : ∀ p : (Q.all.ext S P).ι, T p.1} {w : ∀ p : (Q.all.ext S P).ι, W p.1} (ht : Poly _ t) (hw : Poly _ w) :
    Poly (Q.all.ext S P) fun p => f p.1 (t p) (w p) :=
  hf.feed (P := fun _ _ => True) (f := fun p : (Q.reg T).all.ι => f p.1 p.2.1)
    (Ctx.Le.refl.ext.cut ht fun _ => trivial) hw
    fun _ => trivial

end QL
