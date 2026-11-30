/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.Uniform.Flat
public import QL.Quantum.Ops.Jobs
import QL.Quantum.Uniform.Rules
public import QL.Quantum.Stages.Trial
import QL.Quantum.Stages.Cut
public import QL.Quantum.Uniform.Staged.QStg
import QL.Quantum.Stages.Rules.Mat
import QL.Quantum.Stages.Rules.Forms

/-! # Uniform circuits with measurements, stage by stage (P01 Definition A.8 and the text after it) -/

public section

namespace QL

open Crypto QL.BinaryTree Staged Contents

/-- The members of `T`, written as `c` says. -/
@[expose] def Coded {T : Type} (_ : T → BinaryTree) : Type := T

instance {T : Type} {c : T → BinaryTree} : Enc (Coded c) := ⟨c⟩

variable {Q : QCtx} {X Y Z : Q.all.ι → Type} [∀ j, Enc (X j)] [∀ j, Enc (Y j)] [∀ j, Enc (Z j)]

section Coded

variable (Q) {A B : Q.all.ι → Type} (c : ∀ j, A j → BinaryTree) (P : ∀ j, A j → Prop) (c' : ∀ j, B j → BinaryTree)
  (P' : ∀ j, B j → Prop)

/-- All the data and the code of a basis state that occurs. -/
abbrev QCtx.coded : Ctx := Q.all.ext (fun j => Coded (c j)) P

/-- `QStg` for registers that are written as `c`, `c'` say. -/
@[expose] def QCoded [Extra] [Phase] (E : ∀ j, Staged (A j) (B j)) : Prop :=
  QStg Q False (A := fun j => Coded (c j)) (B := fun j => Coded (c' j)) P P' E

variable {Q c P c' P'} {c₁ : ∀ j, B j → BinaryTree} {E : ∀ j, Staged (A j) (B j)}

theorem QCtx.poly_code : PolyT (Q.coded c P) fun p => c p.1 p.2.1 := Poly.var (α := fun j => Coded (c j))

variable [Extra] [Phase]

/-- A value is computed and written in front of the code. -/
theorem QCoded.cons (h : QCoded Q c P c' P' E) (hc : PolyT (Q.coded c' P') fun p => c₁ p.1 p.2.1) :
    QCoded Q c P (fun j b => c₁ j b ⫶ c' j b) P' E := by
  let B' j := Coded fun b => c₁ j b ⫶ c' j b
  have both : Poly (β := fun p => B' p.1) (Q.coded c' P') fun p => p.2.1 := hc.cons Q.poly_code
  have small : Small Q.all B' P' := Small.mono (α := B') (Small.image (α := fun j => Coded (c' j)) (β := B')
    (f := fun _ t => t) h.tgt.small both) fun _ t o => ⟨t, o, rfl⟩
  have tgt : Q.Occ B' P' := ⟨small, fun j _ _ o o' e => h.tgt.inj j _ _ o o' (cons.inj e).2⟩
  have back : PolyT ((Q.coded c' P').pull (fun p => p) fun p => Q.all.inp p.1 ⫶ c₁ p.1 p.2.1 ⫶ c' p.1 p.2.1)
      fun p => c' p.1 p.2.1 := ⟨Computes.inp.tl.tl, Q.poly_code.2.pull _⟩
  exact ⟨h.ok, h.src, tgt, h.built.around ⟨_, .nil, fun _ => Circ.wf_nil, fun _ => rfl⟩
    (Runs.symm (Moves.map (A := fun j => Coded (c' j)) (B := B') h.ok h.tgt.small small (f := fun _ t => t)
      both back fun _ _ => id)) h.src.apart h.src.apart h.tgt.apart tgt.apart⟩

/-- Every basis state of nonzero amplitude occurs. -/
theorem QCoded.occurs (h : QCoded Q c P c' P' E) {j a b} (o : P j a) (ne : (E j).mat b a ≠ 0) : P' j b := by
  obtain ⟨_, -, -, run⟩ := h.built.exists_gates
  obtain ⟨F, z, supp, places, -⟩ := (Acts.fuse_forward
    (run _ Unit Unit (fun _ => ⟨j, rfl⟩) id fun _ _ _ => rfl)).run () a ((), lay (tapes [Q.all.inp j, c j a]))
    (congrArg (Option.map _ <| Option.map _ ·) (when_eq_some.2 ⟨o, rfl⟩))
  obtain ⟨_, ht, -⟩ := Option.map_eq_some_iff.1 ((Option.map_map ..).symm.trans (places b (supp b ne)))
  exact (when_eq_some.1 ht).1

end Coded

/-- The basis states with `P` have nonzero amplitudes, and their codes begin with the output. -/
@[expose] def Trial.Written {Y : Type} [Enc Y] (R : Trial Y) (c : R.T → BinaryTree) (P : R.T → Prop) : Prop :=
  ∀ t, P t → R.amp t ≠ 0 ∧ (c t).hd = enc (R.out t)

/-- A uniform circuit carries out `R j`. -/
@[expose] def QTrial [Extra] [Phase] (Q : QCtx) {Y : Q.all.ι → Type} [∀ j, Enc (Y j)] (R : ∀ j, Trial (Y j)) : Prop :=
  ∃ (c : ∀ j, (R j).T → BinaryTree) (P : ∀ j, (R j).T → Prop), (∀ j, (R j).Written (c j) (P j)) ∧
    QCoded Q (fun _ _ => nil) ⊤ c P fun j => (R j).circuit

namespace QTrial

variable [Phase] {R : ∀ j, Trial (Y j)}

/-- The output is written in front of the code. -/
private theorem mark [Extra] {c : ∀ j, (R j).T → BinaryTree} {P : ∀ j, (R j).T → Prop}
    (h : QCoded Q (fun _ _ => nil) ⊤ c P fun j => (R j).circuit)
    (ne : ∀ j t, P j t → (R j).amp t ≠ 0) (ho : Poly (Q.coded c P) fun p => (R p.1).out p.2.1) : QTrial Q R :=
  ⟨fun j t => enc ((R j).out t) ⫶ c j t, P, fun j t o => ⟨ne j t o, rfl⟩, h.cons ho⟩

omit [Phase] in
private theorem poly_out {c : ∀ j, (R j).T → BinaryTree} {P : ∀ j, (R j).T → Prop}
    (w : ∀ j, (R j).Written (c j) (P j)) :
    Poly (Q.coded c P) fun p => (R p.1).out p.2.1 :=
  PolyT.congr Q.poly_code.hd fun p => (w _ _ p.2.2).2

theorem small [Extra] (h : QTrial Q R) : Small Q.all Y fun j y => (R j).Occurs y :=
  have ⟨c, _, w, h⟩ := h
  (Small.image (α := fun j => Coded (c j)) (f := fun j => (R j).out) h.tgt.small (poly_out w)).mono
    fun _ _ ⟨t, ne, e⟩ => ⟨t, h.occurs trivial ne, e.symm⟩

/-- Run a circuit from `|0⟩`, measure, and read the output off the outcome. -/
theorem born [Extra] {P : ∀ j, X j → Prop} {E : ∀ j, Staged Unit (X j)} (h : QStg Q False ⊤ P E) {out : ∀ j, X j → Y j}
    (ho : Poly (Q.all.ext X fun j x => (E j).mat x () ≠ 0) fun p => out p.1 p.2.1) :
    QTrial Q fun j => .born (E j) (out j) :=
  have ne j (x : X j) : (P j x ∧ ∃ a, True ∧ (E j).mat x a ≠ 0) → (E j).mat x () ≠ 0 := fun ⟨_, _, _, ne⟩ => ne
  mark (c := fun j (x : X j) => enc x) h.settled ne (ho.extMono ne)

theorem ok (h : QTrial Q R) : Q.Ok := have ⟨_, _, _, h⟩ := h; h.ok

/-- A classical step on the output. -/
theorem map (h : QTrial Q R) {f : ∀ j, Y j → Z j}
    (hf : Poly (Q.all.ext Y fun j y => (R j).Occurs y) fun p => f p.1 p.2.1) : QTrial Q fun j => (R j).map (f j) :=
  have ⟨c, P, w, h⟩ := h
  mark (R := fun j => (R j).map (f j)) h (fun j t o => (w j t o).1)
    (hf.feed (f := f) (Δ := Q.coded c P) Ctx.Le.refl.ext (poly_out w) fun p => ⟨_, (w _ _ p.2.2).1, rfl⟩)

/-- The input is computed by a larger circuit. -/
theorem via {Q' : QCtx} {Y : Q'.all.ι → Type} [∀ j, Enc (Y j)] {R : ∀ j, Trial (Y j)} (h : QTrial Q' R) (hQ : Q.Ok)
    {φ₀ φ} (H : Q.Hom Q' φ₀ φ) : QTrial Q fun j => R (φ j) :=
  have ⟨_, _, w, h⟩ := h
  ⟨_, _, fun j => w (φ j), QStg.via (A := fun _ => Coded _) (B := fun _ => Coded _) h hQ H⟩

/-- The whole code is put out: it tells the basis state and begins with the output. -/
theorem exists_code (h : QTrial Q R) : ∃ c : ∀ j, (R j).T → BinaryTree, (QTrial Q fun j => { R j with out := c j }) ∧
    ∀ j t, (R j).amp t ≠ 0 → (c j t).hd = enc ((R j).out t) ∧ ∀ t', (R j).amp t' ≠ 0 → c j t' = c j t → t' = t :=
  have ⟨c, _, w, h⟩ := h
  ⟨c, mark (R := fun j => { R j with out := c j }) h (fun j t o => (w j t o).1) Q.poly_code, fun j t ne =>
    ⟨(w j t (h.occurs trivial ne)).2, fun t' ne' => h.tgt.inj j t' t (h.occurs trivial ne') (h.occurs trivial ne)⟩⟩

/-! ## On numbered wires -/

variable {P : ∀ j, (R j).T → Prop}

open Classical in
/-- The gates `D` depend on the parameters only, and `m i x` is the content of the wires to which the register is
added. -/
theorem _root_.QL.QCoded.flat [Extra] {A B : Q.all.ι → Type} {c₀ : ∀ j, A j → BinaryTree}
    {c : ∀ j, B j → BinaryTree} {P} {E : ∀ j, Staged (A j) (B j)} (h : QCoded Q c₀ ⊤ c P E) :
    ∃ (n : Q.par.ι → ℕ) (D : ∀ i, Circ (Fin (n i))) (m : ∀ i, BinaryTree → Fin (n i) → Bool),
      PolyU Q.par n ∧ (Poly Q.par fun i => (D i).on fun k => UnaryNumber.mk k) ∧ (∀ i, (D i).WF) ∧
      (∃ S, InputWires Q.par D S ∧ ∀ i x, List.ofFn (m i x) = (S i).map (lay (tapes [x]))) ∧
      (∀ j a, 2 * (c₀ j a).size ≤ n (Q.π j) + 1) ∧ (∀ j t, P j t → 2 * (c j t).size ≤ n (Q.π j) + 1) ∧
      ∀ i (X Θ : Type) (ψ : X → Q.all.ι) (τ : X → Θ), (∀ x, Q.π (ψ x) = i) → τ.Injective →
        Compiles ((Gate.ops (Fin (n i))).hardware Θ False) (D i) (fun x => E (ψ x))
          (fun a => some (τ a.1, fun k => m i (Q.all.inp (ψ a.1)) k ^^ (c₀ _ a.2).prefixCode.getD k false)) fun b =>
            if P _ b.2 then some (τ b.1, fun k => m i (Q.all.inp (ψ b.1)) k ^^ (c _ b.2).prefixCode.getD k false)
            else none := by
  obtain ⟨C, wired, wf, run⟩ := h.built.exists_gates
  obtain ⟨b₀, hb₀, short₀⟩ := h.src.small
  obtain ⟨b, hb, short⟩ := h.tgt.small
  obtain ⟨n, D, e, hn, hD, wf, hS, on, closed, fit⟩ := h.ok.flat wired wf ((hb.add h.ok.inp).add hb₀)
  choose wide input register using fit
  refine ⟨n, D, fun i x => lay (tapes [x]) ∘ e i, hn, hD, wf, hS,
    fun j a => by have := wide j; have : (c₀ j a).size ≤ _ := short₀ j a trivial; omega,
    fun j t o => by have := wide j; have : (c j t).size ≤ _ := short j t o; omega, fun i X Θ ψ τ hi inj => ?_⟩
  have seen {j θ} (hj : Q.π j = i) (v : BinaryTree) (hv : v.size ≤ b j + b₀ j) :
      Ops.Place.inside (Γ := Θ) (e i) (θ, lay (tapes [Q.all.inp j, v])) =
        some (θ, fun k => lay (tapes [Q.all.inp j]) (e i k) ^^ v.prefixCode.getD k false) := by
    subst hj
    refine (Ops.Place.inside_eq_some (on _).1).2
      (Prod.ext rfl ((register j _ v (by omega)).trans (funext fun w => ?_)))
    by_cases mem : ∃ k, e (Q.π j) k = w
    · obtain ⟨k, rfl⟩ := mem
      simp only [(on _).1.extend_apply]
    · obtain ⟨_ | t, k⟩ := w <;> simp only [Function.extend_apply' _ _ _ mem]
      · have := (Q.all.inp j).length_prefixCode
        have := mt (input j k) mem
        simp [lay, tapes, show (Q.all.inp j).prefixCode.length ≤ k by omega]
      · cases k <;> rfl
  refine (Compiles.inside (on i).1 ((on i).2.symm ▸ run i X Θ (fun x => ⟨ψ x, hi x⟩) τ fun _ _ e => inj (Prod.mk.inj
    e).2)
    (closed i)).defer.places (fun a => ?_) fun b => ?_
  · simp only [Seats.places, QCtx.held, Contents.when]
    rw [ite_eq_left (by trivial)]
    exact seen (hi _) _ (le_add_left (short₀ _ _ trivial))
  · by_cases o : P _ b.2 <;> simp only [Seats.places, QCtx.held, Contents.when, o, ite_true, ite_false]
    exacts [seen (hi _) _ (le_add_right (short _ _ o)), rfl]

/-- The circuit as a job for the machine; `dec` reads every tree as an output. -/
theorem job (h : QTrial Q R) {dec : ∀ j, BinaryTree → Y j} (hd : Poly (Q.on fun _ => BinaryTree) fun p => dec p.1 p.2.1)
    (de : ∀ j y, dec j (enc y) = y) :
    ∃ (J : Q.all.ι → Job) (out : ∀ j, List Bool → Y j), Poly Q.all J ∧ (∀ j, Circ.WF (J j).gates) ∧
      Poly (Q.on fun _ => List Bool) (fun p => out p.1 p.2.1) ∧ ∀ j, (J j).Runs (out j) (R j) := by
  obtain ⟨c, P, w, h⟩ := h
  obtain ⟨n, D, m, hn, hD, wf, ⟨S, hS, hm⟩, -, fit, run⟩ := h.flat
  obtain ⟨G, hJ, hG⟩ := exists_job h.ok hn hD hS.poly (m := fun j => m _ (Q.all.inp j)) fun _ => hm ..
  refine ⟨_, fun j l => dec j (BinaryTree.parse l).hd, hJ, fun j => by simp [hG, wf],
    hd.atExt (PolyT.hd (Poly.val_parse .var)) fun _ => trivial, fun j => ?_⟩
  have act u : (Gate.ops _).run [G j] (Amp.ket u) = Amp.ket fun k => u k ^^ m _ (Q.all.inp j) k := by
    rw [Gate.run_ops, Circ.act_cons, Circ.act_nil, ← Gate.op_mulVec (hG j).1, (hG j).2, Amp.ket_eq, Amp.ket_eq,
      funMatrix_mulVec_single]
  classical
  let last : Layout (Ops.Place Unit _) fun _ : Unit => (R j).T := fun b =>
    if P j b.2 then some ((), fun k : Fin (n (Q.π j)) => (c j b.2).prefixCode.getD k false) else none
  have apart : Apart last := fun b b' y hb hb' => by
    obtain ⟨o, rfl⟩ := Option.ite_none_right_eq_some.1 hb |>.imp_right Option.some.inj
    obtain ⟨o', e⟩ := Option.ite_none_right_eq_some.1 hb'
    exact congrArg (Sigma.mk ()) (h.tgt.inj j _ _ o o' ((parse_ofFn (fit j _ o)).symm.trans
      ((congrArg (fun y => parse (List.ofFn y.2)) (Option.some.inj e)).symm.trans (parse_ofFn (fit j _ o')))))
  have blank (k : Fin (n (Q.π j))) : (m _ (Q.all.inp j) k ^^ nil.prefixCode.getD k false) = m _ (Q.all.inp j) k := by
    obtain ⟨_ | _, _⟩ := k <;> exact Bool.xor_false _
  have body := (run _ Unit Unit (fun _ => j) id (fun _ => rfl) fun _ _ => id).unwatch.places
    (fun a => congrArg (fun u => some (a.1, u)) (funext blank)) fun _ => rfl
  have load [DecidableEq Unit] :
      (Gate.ops _ (watch := false)).Applies (A := fun _ : Unit => Unit) [G j] (fun _ => 1)
      (fun _ => some ((), fun _ => false)) fun a => some (a.1, m _ (Q.all.inp j)) :=
    .move (fun ⟨_, _⟩ ⟨_, _⟩ _ _ _ => rfl) (by
      rintro _ _ _ ⟨⟩
      exact ⟨_, rfl, (act _).trans (by simp)⟩)
  refine ⟨last,
    .before (p := [G j]) ⟨@load (_), nofun⟩ (.after body ⟨.move apart fun _ t y hy => ?_, nofun⟩), fun t y hy => ?_⟩
  all_goals obtain ⟨o, rfl⟩ := Option.ite_none_right_eq_some.1 hy |>.imp_right Option.some.inj
  · exact ⟨_, ite_eq_left o, (act _).trans (by simp [Bool.xor_comm (m _ _ _)])⟩
  · exact (congrArg (fun v => dec j v.hd) (parse_ofFn (fit j t o))).trans ((congrArg _ (w j t o).2).trans (de ..))

end QTrial

/-! ## Coins -/

theorem QTrial.coins [Phase] (hQ : Q.Ok) {n : Q.par.ι → ℕ} (hn : PolyU Q.par n) :
    QTrial Q fun j => .coins (n (Q.π j)) := by
  have zero :=
    QState.ket hQ (.pi (.fin (hQ.poly hn)) .bool) (a := fun _ _ => false) (.lam (.fin (hQ.poly hn)) (.const _))
  have hadamard := QOp.gates hQ hn (D := fun i => (List.finRange (n i)).map .h)
    ((hn.list_ofFn Poly.var.gate_h).congr fun _ => List.ofFn_eq_map) fun _ => wf_coinJob _
  refine .born (.step (QOp.congr (QState.mulVec hadamard zero) fun j => Matrix.ext fun y _ => ?_)) .var
  refine (gatesOp_h (List.nodup_finRange _) (fun y i _ h => Pi.single_eq_of_ne (by rintro rfl; cases h) _) y).trans ?_
  simp

/-- Hadamard gates on fresh qubits. -/
theorem runs_coinJob (n : ℕ) : (coinJob n).Runs (fun l (i : Fin n) => l.getD i false) (.coins n) := by
  have state : Circ.act ((List.finRange n).map .h) (Amp.ket fun _ => false) =
      ∑ y : Fin n → Bool, (√2 : ℂ)⁻¹ ^ n • Amp.ket y := funext fun y => by
    rw [← Circ.WF.gatesOp_mulVec (C := (List.finRange n).map .h) (wf_coinJob n), Amp.ket_eq,
      gatesOp_h (List.nodup_finRange n) fun y i _ h => Pi.single_eq_of_ne (by rintro rfl; cases h) _]
    simp [Amp.ket, Pi.single_apply]
  have read (y : Fin n → Bool) : (fun i : Fin n => (List.ofFn y).getD i false) = y := by simp
  refine ⟨fun p => some ((), p.2),
    .settled id (.step ⟨⟨fun _ _ _ e e' => ?_, fun _ _ _ e => ?_, by unmeasured⟩, False.elim⟩)
    (fun _ => .inl rfl) (fun _ => .inl rfl) fun _ _ _ _ _ => rfl, fun t _ e => Option.some.inj e ▸ read t⟩
  · exact Sigma.ext rfl (heq_of_eq (congrArg Prod.snd (Option.some.inj (e.trans e'.symm))))
  · obtain rfl := Option.some.inj e
    exact ⟨Finset.univ (α := Fin n → Bool), id, fun y _ => Finset.mem_univ (α := Fin n → Bool) y, fun _ _ => rfl,
      (LinearMap.congr_fun (Gate.run_ops _) _).trans state⟩

theorem Trial.HasLaw.coins (n : ℕ) : (Trial.coins n).HasLaw (.uniformOfFintype (Fin n → Bool)) :=
  law_coinJob n ▸ (runs_coinJob n).hasLaw (wf_coinJob n)

/-! ## Values that are computed and uncomputed -/

variable [Phase] [Extra]

/-- A value is written. -/
theorem QCoded.returning (hQ : Q.Ok) {y : ∀ j, Y j} (hy : Poly Q.all y) :
    QCoded Q (fun _ _ => nil) ⊤ (fun j _ => enc (y j) ⫶ nil) ⊤ fun j => (Trial.returning (y j)).circuit := by
  have idle : QCoded Q (fun _ (_ : Unit) => nil) ⊤ (fun _ (_ : Unit) => nil) ⊤ fun _ => .map id :=
    QStg.map hQ .unit .unit (fun _ => id) .var .var (fun _ _ _ => rfl) (fun _ _ _ => trivial) False.elim
  have written := idle.cons (c₁ := fun j _ => enc (y j)) hy.weaken
  have held := QStg.seq written (.holds (v := fun j _ => enc (y j)) hQ written.tgt [false] fun _ _ _ => rfl)
  exact held

omit [∀ j, Enc (Y j)] in
/-- P01 Convention A.9, Classical computations: the value is not a part of the code at the end. -/
theorem QCoded.knowing [∀ j, Enc.Injective (X j)] {v : ∀ j, X j} {R : ∀ j, X j → Trial (Y j)}
    {c : ∀ j k, (R j k).T → BinaryTree} {P : ∀ j k, (R j k).T → Prop} (hQ : Q.Ok) (hv : Poly Q.all v)
    (some : ∀ j, (R j (v j)).T)
    (built : QCoded (Q.ext X fun j k => k = v j) (fun _ _ => nil) ⊤ (fun p => c p.1 p.2.1) (fun p => P p.1 p.2.1)
      fun p => (R p.1 p.2.1).circuit) :
    QCoded Q (fun _ _ => nil) ⊤ (fun j => c j (v j)) (fun j => P j (v j))
      fun j => (Trial.knowing (v j) (R j)).circuit := by
  classical
  have hX : Q.Occ X fun j k => k = v j := .of_small hv.small
  have controlled := QStg.heldBy (A := fun _ _ => Coded fun _ : Unit => nil) (B := fun j k => Coded (c j k))
    (P := fun _ _ => ⊤) (P' := P) (E := fun j k => (R j k).circuit) hQ hX built
  have computed := Ctx.Le.refl.cut (P := fun j k => k = v j) hv fun _ => rfl
  have first : QStg Q False (A := fun _ => Coded fun _ : Unit => nil)
      (B := fun j => Σ _ : X j, Coded fun _ : Unit => nil) ⊤ _ fun j => .map (⟨v j, ·⟩) :=
    .map hQ .unit controlled.src (fun _ _ => ()) ((hv.weaken.mk .var).of_enc fun _ => rfl) (.const ())
      (fun _ _ _ => rfl) (fun _ _ _ => ⟨rfl, trivial⟩) False.elim
  have last : QStg Q True (A := fun j => Coded (c j (v j))) (B := fun j => Σ k, Coded (c j k))
      (fun j => P j (v j)) _ fun j => .map (⟨v j, ·⟩) :=
    .map hQ (built.tgt.le computed) controlled.tgt
      (fun j x => if e : x.1 = v j then cast (congrArg (fun k => (R j k).T) e) x.2 else some j)
      ((hv.weaken.mk .var).of_enc fun _ => rfl) (PolyT.congr (PolyT.tl Poly.var) ?_) (fun _ _ _ => dite_eq_left rfl)
      (fun _ _ o => ⟨rfl, o⟩) ?_
  · exact first.seq ((QStg.holds (v := fun _ x => enc x.1) hQ first.tgt [false] fun _ _ _ => rfl).seq
      (controlled.seq ((QStg.holds (v := fun _ x => enc x.1) hQ last.tgt [false] fun _ _ _ => rfl).seq last.adj)))
  · rintro ⟨j, _, t, -, rfl⟩
    exact congrArg enc (dite_eq_left rfl : (if e : v j = v j then cast _ t else some j) = t).symm
  · rintro - j ⟨_, t⟩ ⟨rfl, o⟩
    exact ⟨t, o, fun _ => by simp⟩

end QL
