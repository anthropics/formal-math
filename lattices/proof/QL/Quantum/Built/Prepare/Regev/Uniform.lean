/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.Built.Prepare.Regev.Step
public import QL.Quantum.Uniform.Calls.QTrial
import QL.Quantum.Built.Prepare.KleinOp
import QL.Quantum.Stages.Rules.Forms
import QL.Data.ZModule.Hermite

/-! # The circuit of P01 Construction B.1 is uniform -/

public section

namespace QL.Regev

open Matrix Crypto Crypto.Quantum QL.Ket
open scoped Kronecker

/-- The numbers are computed in polynomial time. -/
structure Size.Polys (Γ : Ctx) (z : Γ.ι → Size) : Prop where
  m : PolyU Γ fun i => (z i).m
  eps : Poly Γ fun i => (z i).ε
  bits : PolyU Γ fun i => (z i).bits
  errWidth : PolyU Γ fun i => (z i).errWidth

theorem polyU_logMod {Γ : Ctx} {β : Γ.ι → ℕ} (h : PolyU Γ β) : PolyU Γ fun i => logMod (β i) := by
  refine .resize_un ?_ (((h.bd.add h.bd.lg).add (.const 3)).of_le fun i => logMod_le_iff.2 ?_)
  · simp only [logMod]
    exact (Poly.const 4).un_clog (((Poly.const 49).nat_mul (h.toPoly.nat_pow (.const (UnaryNumber.mk 2)))).nat_mul
      ((Poly.const 2).nat_pow h))
  · calc 49 * β i ^ 2 * 2 ^ β i ≤ 64 * (2 ^ (β i).size) ^ 2 * (2 ^ β i * 2 ^ β i) := by
          gcongr
          exacts [by norm_num, (β i).lt_size_self.le, Nat.le_mul_self _]
      _ = _ := by ring

namespace Size.Polys

variable {Γ : Ctx} {z : Γ.ι → Size} (h : Polys Γ z)
include h

local_rules [le, weaken] Polys

theorem log : PolyU Γ fun i => (z i).log := polyU_logMod h.bits

theorem outWidth : PolyU Γ fun i => (z i).outWidth := by
  simp only [Size.outWidth]
  exact (h.bits.un_add h.log).un_add (.const (UnaryNumber.mk _))

private theorem aSq : Poly Γ fun i => ((z i).bits + 1 : ℚ) := h.bits.toPoly.rat_natCast.rat_add (.const _)

private theorem pbd_aSq : PBd Γ fun i => ⌈((z i).bits + 1 : ℚ)⌉₊ :=
  h.bits.un_succ.bd.of_le fun _ => Nat.ceil_le.2 (Nat.cast_succ _).ge

private theorem prepError : Poly Γ fun i => (z i).ε / 2 ^ 5 := h.eps.rat_div (.const _)

private theorem prepBits : PolyU Γ fun i => (z i).prepBits := by
  simp only [Size.prepBits]
  have bound := PolyU.resize_un
    ((((Poly.const (UnaryNumber.mk 3)).un_mul h.bits).un_add ((Poly.const (UnaryNumber.mk 4)).un_mul h.log)).un_add
      (.const (UnaryNumber.mk 24)))
    ((((PBd.const 3).mul h.bits.bd).add ((PBd.const 4).mul h.log.bd)).add (.const 24))
  exact bound.un_mul (bound.un_add (.const (UnaryNumber.mk 4)))

theorem width : PolyU Γ fun i => (z i).width := by
  simp only [Size.width]
  exact (h.errWidth.un_max (.kleinReg h.m h.aSq h.pbd_aSq h.prepError h.prepBits)).un_succ

private theorem acc : PolyU Γ fun i => (z i).acc := by
  simp only [Size.acc]
  exact .resize_un ((h.bits.un_add h.log.toPoly.un_size).un_add (.const (UnaryNumber.mk _)))
    ((h.bits.bd.add h.log.bd.lg).add (.const _))

theorem reg_words {w : Γ.ι → ℕ} (hw : PolyU Γ w) : (QCtx.of Γ).Reg fun i => Words (z i).m (w i) := .words h.m.bd hw

theorem target {t : ∀ i, Words (z i).m (z i).log} (ht : Poly Γ t) : Poly Γ fun i => (z i).target (t i) :=
  ht.fun_map (φ := fun i (x : ZMod _) => (x.val : ℚ) / 2 ^ (z i).log)
    (Poly.var.zmod_val.rat_natCast.rat_div ((Poly.const 2).rat_pow h.log).weaken)

theorem scale {x : ∀ i, Fin (z i).m → ℚ} (hx : Poly Γ x) : Poly Γ fun i => (z i).scale (x i) :=
  Poly.resize_small (α := fun i => Words (z i).m (z i).errWidth) (((Poly.const 2).nat_pow h.errWidth).red
    (hx.fun_map (φ := fun i (x : ℚ) => (2 ^ (z i).log * x).num)
      (((Poly.const 2).rat_pow h.log).weaken.rat_mul .var).rat_num)) (.words h.m.bd h.errWidth) fun _ => trivial

theorem regs : (QCtx.of Γ).Reg fun i => (z i).Regs :=
  have point := (h.reg_words h.width).prod (.kleinAnc h.m h.aSq h.pbd_aSq h.prepError h.prepBits.bd)
  have coset := point.prod (h.reg_words h.log)
  (coset.prod (ByBits.reg_anc _)).prod (h.reg_words h.outWidth)

/-- The basis state `|0⟩` of the registers. -/
theorem zero : Poly Γ fun i => (0 : (z i).Regs) :=
  have anc := Poly.kleinAnc_zero h.m h.aSq h.pbd_aSq h.prepError h.prepBits
  have point := (Poly.words_zero h.m h.width).mk anc
  have coset := point.mk (.words_zero h.m h.log)
  (coset.mk ByBits.poly_anc_zero).mk (.words_zero h.m h.outWidth)

end Size.Polys

/-- Steps whose registers are given by the parameters; the Gram matrix and the numbers `⟨c, e_i⟩` may depend on the
input. -/
structure Family (Q : QCtx) where
  size : Q.par.ι → Size
  gram : ∀ j, Matrix (Fin (size (Q.π j)).m) (Fin (size (Q.π j)).m) ℚ
  c : ∀ j, Fin (size (Q.π j)).m → ℚ

namespace Family

/-- The step for the input `j`. -/
@[expose, reducible] def step {Q : QCtx} (F : Family Q) (j : Q.all.ι) : Step := ⟨F.size (Q.π j), F.gram j, F.c j⟩

/-- All data are parameters. -/
@[expose, reducible] def of {Γ : Ctx} (s : Γ.ι → Step) : Family (.of Γ) :=
  ⟨fun i => (s i).toSize, fun i => (s i).gram, fun i => (s i).c⟩

/-- The data are computed in polynomial time. -/
structure Polys {Q : QCtx} (F : Family Q) : Prop extends Size.Polys Q.par F.size where
  gram : Poly Q.all F.gram
  c : Poly Q.all F.c

end Family

/-- The registers for `β₁` and for a circuit `𝒞` that is to return points as in `Step.errBits`. -/
theorem Size.Polys.of_bits {Γ : Ctx} {m β₁ room : Γ.ι → ℕ} {ε : Γ.ι → ℚ} (hm : PolyU Γ m) (hε : Poly Γ ε)
    (hβ : PolyU Γ β₁) (hr : PolyU Γ room) :
    Size.Polys Γ fun i => ⟨m i, ε i, β₁ i, Step.errBits (β₁ i) (room i)⟩ := by
  refine ⟨hm, hε, hβ, ?_⟩
  simp only [Step.errBits]
  exact (polyU_logMod hβ).un_add hr

namespace Step

/-- The data are computed in polynomial time. -/
abbrev Polys (Γ : Ctx) (s : Γ.ι → Step) : Prop := (Family.of s).Polys

variable {s : Step} in
theorem Input.hasLaw_trial {W X : Type} [Fintype W] [DecidableEq W] [Nonempty W] [Enc X] (h : s.Input) {K : s.Kernel}
    {V : X → Words s.m s.log → Staged W W} {z : W} {out} {x : X}
    (run : Dilates K (fun t => (V x t).mat) (ket z) out) :
    ∃ μ, s.IsLaw K μ ∧ (s.trial V z out x).HasLaw (μ.map Words.val) := by
  let : Zero W := ⟨z⟩
  have state : ((Staged.given (B := s.Regs × W) (s.gram, s.c, x)
      fun d => regev ⟨s.toSize, d.1, d.2.1⟩ (V d.2.2) 0 out).mat · ()) = s.op (fun t => (V x t).mat) out *ᵥ ket 0 := by
    simpa only [Staged.mat_given] using s.mat_regev (V x) out
  have unit := (Quantum.nsq_mulVec_of_isometry _ (h.op_unitary (out := out) run.unitary) (ket 0)).trans (nsq_ket _)
  refine ⟨_, Coherent.isLaw run, ?_⟩
  rw [PMF.map_comp]
  exact state ▸ .born (state ▸ unit) _

end Step

/-- The operations of Construction B.1 besides `𝒞°` and its inverse are uniform circuits of polynomial size; `out` reads
the output of `𝒞` off the register `W`. -/
structure Family.Further [Extra] {Q : QCtx} (F : Family Q) {W : Q.all.ι → Type} [∀ j, Enc (W j)] [∀ j, Fintype (W j)]
    [∀ j, DecidableEq (W j)]
    (out : ∀ j, Words (F.step j).m (F.step j).log → W j → Option (Words (F.step j).m (F.step j).errWidth)) : Prop where
  /-- operations 1 and 2 -/
  prepare : QStg Q False ⊤ ⊤ fun j => (F.step j).prepare
  /-- the subtraction in operation 3 -/
  subtract : QOp Q fun j => funMatrix fun p : (F.step j).Regs × W j => (Size.subtract (out j) p.1 p.2, p.2)
  /-- operations 4 and 5 -/
  finish : QStg Q False ⊤ ⊤ fun j => (F.step j).finish

namespace Family.Polys

variable {Q : QCtx} {F : Family Q} (h : F.Polys) (hQ : Q.Ok)
include h hQ

private theorem words {w : Q.par.ι → ℕ} (hw : PolyU Q.par w) : Q.Reg fun j => Words (F.step j).m (w (Q.π j)) :=
  .words (hQ.pbd h.m.bd) (hQ.poly hw)

private theorem anc : Q.Reg fun j => (F.step j).Anc :=
  Small.le (.kleinAnc h.m h.aSq h.pbd_aSq h.prepError h.prepBits.bd) hQ.up

theorem regs : Q.Reg fun j => (F.step j).Regs := Small.le h.toPolys.regs hQ.up

private theorem stg_finish [Extra] {rev : Prop} : QStg Q rev ⊤ ⊤ fun j => (F.step j).finish := by
  have widths := And.intro h.log (And.intro h.width h.outWidth)
  have anc := h.anc hQ
  have replace : QStg Q rev ⊤ ⊤ fun j => .map (F.step j).unfold :=
    .bijection (fun j r =>
      let t := r.1.second + residueOf _ r.2.val
      (((r.1.1.1, t), r.1.2), r.2 - residueOf _ (rep _ (F.c j) t)))
      (fun _ _ => by simp [Step.unfold, Short.second]) (fun _ _ => by simp [Step.unfold, Short.second])
      (by poly [Step.unfold, Short.second]) (by poly [Short.second])
  refine .fromClean (.seq ?_ (replace.writes [] fun _ _ _ => rfl).tidy)
  staged [ByBits.stg_fourierTransform, h.acc]
  exact .bijection fun _ r => ((r.1, r.2.1), r.2.2)

variable {W : Q.all.ι → Type} [∀ j, Enc (W j)] [∀ j, Fintype (W j)] [∀ j, DecidableEq (W j)]
  {out : ∀ j, Words (F.step j).m (F.step j).log → W j → Option (Words (F.step j).m (F.step j).errWidth)}

omit [(j : Q.all.ι) → Fintype (W j)] in
/-- The subtraction, if the output of `𝒞` is read off a register `W` of polynomially many qubits. -/
private theorem qop_subtract [∀ j, Enc.Injective (W j)] [Extra] (hW : Q.Reg W)
    (ho : Poly ((Q.reg fun j => Words (F.step j).m (F.step j).log).on fun p => W p.1) fun p =>
      out p.1.1 p.1.2.1 p.2.1) :
    QOp Q fun j => funMatrix fun p : (F.step j).Regs × W j => (Size.subtract (out j) p.1 p.2, p.2) := by
  have hm := hQ.poly h.m
  have hw := hQ.poly h.width
  have rS := (h.regs hQ).prod hW
  have second {S} : Poly (Q.all.ext (fun j => (F.step j).Regs × W j) S) fun p => p.2.1.1.1.second :=
    Poly.var.fst.fst.fst.snd
  have found {S} : Poly (Q.all.ext (fun j => (F.step j).Regs × W j) S)
      fun p => ((out p.1 p.2.1.1.1.second p.2.1.2).map (F.step p.1).widen).getD 0 :=
    ((Poly.at₂ (f := out) ho second Poly.var.snd).option_map (by poly [Size.widen])).option_getD (by poly)
  exact .funMatrix hQ rS
    rS (fun j p => ((p.1.1.plus (((out j p.1.1.second p.2).map (F.step j).widen).getD 0), p.1.2), p.2))
    (((Short.minus.poly Poly.var.fst.fst found).mk Poly.var.fst.snd).mk Poly.var.snd)
    (((Short.plus.poly Poly.var.fst.fst found).mk Poly.var.fst.snd).mk Poly.var.snd)
    fun _ _ => by simp [Size.subtract, Short.minus, Short.plus, Short.first, Short.second]

private theorem stg_phase [Extra] {rev : Prop} : QStg Q rev ⊤ ⊤ fun j => .onSnd
    fun x : (Words (F.step j).m (F.step j).width × (F.step j).Anc) × Words (F.step j).m (F.step j).log =>
      ByBits.phaseShift (F.step j).acc ((F.step j).angle x.1.1) := by
  staged [ByBits.stg_phaseShift, Step.angle, h.anc hQ, h.log, h.width, h.acc]

private theorem stg_coset [Extra] {rev : Prop} : QStg Q rev ⊤ ⊤ fun j => .writes
    (fun x : (Words (F.step j).m (F.step j).width × (F.step j).Anc) × Words (F.step j).m (F.step j).log =>
      (x.1, x.2 + residueOf _ (Words.val x.1.1))) (·.2) := by
  have widths := And.intro h.log h.width
  have anc := h.anc hQ
  exact .writesCopy (.bijection (fun _ x => (x.1, x.2 - residueOf _ (Words.val x.1.1))) (by simp) (by simp))
    Poly.var.snd

variable (valid : ∀ j, (F.step j).Valid)
include valid

private theorem stg_prepare [Extra] [Extra.Had] {rev : Prop} : QStg Q rev ⊤ ⊤ fun j => (F.step j).prepare := by
  have hl := hQ.poly h.log
  have hG := h.gram
  have superposition := lem_superposition.staged (rev := rev) (G := fun j => (F.step j).fine) hQ h.m h.aSq h.pbd_aSq
    h.prepError h.prepBits h.width (hG.matrix_smul (by poly)) (.const (1 / 4))
    fun j => ((valid j).applies (valid j).pos).superposition
  staged [Step.prepare, h.stg_coset hQ (rev := rev), h.stg_phase hQ (rev := rev), h.log, h.outWidth]

section
variable [Extra] [Extra.Had] (hW : Q.Reg W)
  (ho : Poly ((Q.reg fun j => Words (F.step j).m (F.step j).log).on fun p => W p.1) fun p => out p.1.1 p.1.2.1 p.2.1)
include hW ho

/-- After Construction B.1: if the output register `W` of `𝒞` has polynomially many qubits, there are polynomially many
further operations, computed in polynomial time. A register: its contents are different bit strings (`Enc.Injective`,
which `QOp` asserts of its registers). -/
theorem further [∀ j, Enc.Injective (W j)] : F.Further out :=
  ⟨h.stg_prepare hQ valid, h.qop_subtract hQ hW ho, h.stg_finish hQ⟩

open Staged in
/-- After Construction B.1, last clause: the whole circuit is constructed from `𝒞°`, its inverse and the further
operations, one after the other, in whatever way `J` these are constructed. `J n c C` says this of circuits `C` with `n`
parts and `c` copies of `𝒞°` or its inverse; `beside E` is `E` on the registers of the construction, `S` is the
subtraction. -/
theorem whole [∀ j, Enc.Injective (W j)] {κ : Type*} {φ : κ → Q.all.ι} {T : κ → Type}
    {J : ℕ → ℕ → (∀ k, Staged (T k) (T k)) → Prop}
    (seq : ∀ {n n' c c' C D}, J n c C → J n' c' D → J (n + n') (c + c') fun k => C k ⨾ D k)
    {beside : ∀ k, Staged (F.step (φ k)).Regs (F.step (φ k)).Regs → Staged (T k) (T k)} {l s n : ℕ}
    (front : ∀ {E : ∀ j, Staged (F.step j).Regs (F.step j).Regs},
      QStg Q False ⊤ ⊤ E → J l 0 fun k => beside k (E (φ k))) {S V : ∀ k, Staged (T k) (T k)}
    (subtract : (QOp Q fun j => funMatrix fun p : (F.step j).Regs × W j => (Size.subtract (out j) p.1 p.2, p.2)) →
      J s 0 S) (call : J n 1 V) (inverse : J n 1 fun k => (V k).adj) :
    J (l + (n + (l + (s + (l + (n + l)))))) 2 fun k => beside k (F.step (φ k)).prepare ⨾ V k ⨾ beside k (.clean enc) ⨾
      S k ⨾ beside k (.clean enc) ⨾ (V k).adj ⨾ beside k (F.step (φ k)).finish :=
  have others := h.further hQ valid hW ho
  have erased := front (QStg.clean hQ (.of_small (h.regs hQ)) fun _ _ _ => rfl)
  seq (front others.prepare) (seq call (seq erased (seq (subtract others.subtract)
    (seq erased (seq inverse (front others.finish))))))

end

variable [∀ j, Enc.Injective (W j)] {V : ∀ j, Words (F.step j).m (F.step j).log → Staged (W j) (W j)} (hW : Q.Reg W)
  (ho : Poly ((Q.reg fun j => Words (F.step j).m (F.step j).log).on fun p => W p.1) fun p => out p.1.1 p.1.2.1 p.2.1)
include hW ho

/-- After Construction B.1: the circuit takes the Gram matrix, the numbers `⟨c, e_i⟩` and the further input of `𝒞` as
input, and it is a uniform circuit if `𝒞°` is. -/
theorem stg_circuit [Extra] [Extra.Had]
    (hV : QStg (Q.reg fun j => Words (F.step j).m (F.step j).log) True ⊤ ⊤ fun p => V p.1 p.2.1) :
    QStg Q False ⊤ ⊤ fun j => (F.step j).circuit (V j) (out j) := by
  have regs := h.regs hQ
  have call : QStg Q True ⊤ ⊤ fun j => .onSnd fun r : (F.step j).Regs => V j r.1.second := by staged [Short.second]
  refine h.whole hQ valid hW ho (φ := id) (J := fun _ _ C => QStg Q False ⊤ ⊤ C) (l := 0) (s := 0) (n := 0) .seq
    (beside := fun _ E => .onFst fun _ => E) (·.before_all hW) (fun subtract => ?_) call.oneWay call.adj
  have moved : QStg Q False ⊤ ⊤ fun j =>
      .map fun p : (F.step j).Regs × W j => (Size.subtract (out j) p.1 p.2, p.2) :=
    (QStg.step subtract).congr fun _ => congrArg Staged.step (Staged.mat_map _).symm
  exact moved.writes (v := fun _ p => p.1.1.first) (.replicate 5 false) fun _ _ _ => rfl

omit h in
/-- The circuit of `Step.trial` is uniform; it reads the data that it has computed from its input, all at once. -/
theorem stg_trial (sizes : Size.Polys Q.par F.size) {z : ∀ j, W j} (hz : Poly Q.all z) {X : Q.all.ι → Type}
    [∀ j, Enc (X j)] [∀ j, Enc.Injective (X j)] {x : ∀ j, X j} (data : Poly Q.all fun j => (F.gram j, F.c j, x j))
    {V : ∀ j, X j → Words (F.step j).m (F.step j).log → Staged (W j) (W j)}
    (hV : QStg ((Q.ext X fun j a => a = x j).reg fun p => Words (F.step p.1).m (F.step p.1).log) True ⊤ ⊤
      fun p => V p.1.1 p.1.2.1 p.2.1) : QStg (B := fun j => (F.step j).Regs × W j) Q False ⊤ ⊤ fun j =>
        .given (F.gram j, F.c j, x j) fun d => regev ⟨F.size (Q.π j), d.1, d.2.1⟩ (V j d.2.2) (z j) (out j) := by
  have h : F.Polys := ⟨sizes, data.fst, data.snd.fst⟩
  let Q' := Q.ext _ fun j d => d = (F.gram j, F.c j, x j)
  have ok : Q'.Ok := hQ.ext data.small
  let F' : Family Q' := ⟨F.size, fun p => p.2.1.1, fun p => p.2.1.2.1⟩
  have read : F'.Polys := ⟨h.toPolys, Poly.var.fst, Poly.var.snd.fst⟩
  have cosets := read.words ok h.log
  have further : Q'.all.Le (Q.ext X fun j a => a = x j).all fun p => ⟨p.1, p.2.1.2.2, congrArg (·.2.2) p.2.2⟩ :=
    Ctx.Le.refl.ext.cut Poly.var.snd.snd _
  have circuit := read.stg_circuit ok (by rintro ⟨j, _, rfl⟩; exact valid j)
    (V := fun p => V p.1 p.2.1.2.2) (out := fun p => out p.1) hW.weaken
    (ho.le ((Ctx.Le.refl.ext.ext.ext.cut Poly.var.weaken fun _ => trivial).cut .var fun _ => trivial))
    (hV.via (ok.ext cosets) ⟨fun _ => rfl, .refl, further.ext.cut .var fun _ => trivial⟩)
  have fresh : QStg Q' False ⊤ ⊤ fun p => .map fun _ : Unit => ((0 : (F.step p.1).Regs), z p.1) :=
    .map ok .unit circuit.src (fun _ _ => ()) ((hQ.poly h.zero).mk hz).weaken⁺ .unit (fun _ _ _ => rfl)
      (fun _ _ _ => trivial) False.elim
  exact QStg.given (P := ⊤) (P' := ⊤) hQ .unit (.of_small ((h.regs hQ).prod hW)) data
    (C := fun j d => regev ⟨F.size _, d.1, d.2.1⟩ (V j d.2.2) (z j) (out j)) (fresh.seq circuit)

end Family.Polys

end QL.Regev
