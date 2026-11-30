/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.Built.Prepare.Regev.Uniform
import QL.Quantum.Stages.Purifies
public import QL.Quantum.Staged.Unitary
import QL.Quantum.Staged.Long.Registers
import QL.Quantum.Staged.Long.Held
import QL.Quantum.Stages.Rules.Forms

/-! # The long circuit of P01 Construction B.1, stage by stage -/

public section

namespace QL.Regev

open Crypto Matrix Ket

/-- The qubits of a long circuit `𝒞°`: a cell of `b` qubits, which holds the output, and `n` cells on the trash. -/
abbrev Work (n b : ℕ) : Type := Bits b × (Fin n → Bits b)

namespace Size

variable {s : Size} {D : (Fin s.m → ℚ) → Trial (Option (Fin s.m → ℚ))} {t : Words s.m s.log}

theorem amp_onCosets (x) : (s.onCosets D t).amp x = ((D (s.target t)).compute (Option.map s.scale)).amp x :=
  congrFun₂ (Staged.mat_seq_holds ((D (s.target t)).compute (Option.map s.scale)).circuit fun _ => .nil) x ()

theorem hasLaw_onCosets {μ} (h : (D (s.target t)).HasLaw μ) : (s.onCosets D t).HasLaw (μ.map (Option.map s.scale)) :=
  fun y => ((h.map _).shown enc y).trans (tsum_congr fun x => by rw [amp_onCosets (D := D) x]; rfl)

end Size

namespace Step

variable {s : Step} {W : Type} [Fintype W] [DecidableEq W] [Zero W] {V : Words s.m s.log → Staged W W} {out}
  {R : Words s.m s.log → Trial (Option (Words s.m s.errWidth))} {K : s.Kernel}

theorem coherent (h : QL.Purifies V 0 out R) (law : ∀ t, (R t).HasLaw (K t)) : s.Coherent K (fun t => (V t).mat) out :=
  ⟨nsq_ket _, h.isUnitary, fun t => (law t).unique (h.hasLaw t)⟩

theorem mat_regevOn {A : Type} [Enc A] (v : A) :
    ((regevOn s V 0 out v).mat · ()) = s.op (fun t => (V t).mat) out *ᵥ ket 0 := by
  simpa only [regevOn, Staged.mat_given] using s.mat_regev V out

omit [Fintype W] [DecidableEq W] in
open ByBits Staged in
theorem quiet_regevOn {out} (h : ∀ t, (V t).Quiet) {A : Type} [Enc A] (v : A) : (regevOn s V 0 out v).Quiet := by
  have controlled {n} {c : Fin n → Bool} : (each n fun b => .hadamardIf (c b)).Quiet :=
    quiet_each fun _ => by simp [hadamardIf, controlledHadamard, through, tidy, clean, Staged.map]
  have twist W c : (twisted W c).Quiet := by simp [twisted, quiet_writes]
  have rotate q θ : (rotation q θ).Quiet := by simp [rotation, rotateBy, quiet_given, twist]
  have shift e j k c : (shiftBy e j k c).Quiet := by simp [shiftBy, quiet_through, twist]
  have phase q θ : (phaseShift q θ).Quiet := by simp [phaseShift, quiet_given, shift]
  have spread n₀ q ω d σ' c' : (Klein.spread (d := d) n₀ q ω σ' c').Quiet := by
    simp [Klein.spread, qubitByQubit, quiet_given, quiet_tidy, quiet_through, rotate]
  have state {m} aSq ε K w G sSq : (superposition (m := m) aSq ε K w G sSq).Quiet := by
    simp [superposition, Klein.coordinate, Klein.procedure, Klein.superpose, Klein.replace, quiet_given,
      quiet_computing, quiet_through, quiet_tidy, quiet_writes, clean, controlled, spread]
  have fourier q l m : (fourierTransform q l (Fin m)).Quiet := by
    simp [fourierTransform, fourierBy, fourierDigit, shiftByLower, quiet_given, quiet_through, quiet_tidy, quiet_map,
      shift]
  simp [regevOn, regev, circuit, prepare, finish, quiet_given, quiet_through, quiet_tidy, quiet_writes, quiet_map,
    clean, state, phase, fourier, h]

/-- The distribution of the integers in the register of `y`. -/
theorem Input.hasLaw (h : s.Input) (un : ∀ t, IsUnitary (V t).mat) {A : Type} [Enc A] (v : A) :
    (s.trial (fun _ => V) 0 out v).HasLaw
      ((born (s.op (fun t => (V t).mat) out *ᵥ ket 0)).map fun r => r.1.2.val) := by
  have state := mat_regevOn (V := V) (out := out) v
  rw [← state]
  exact .born (state ▸ (Quantum.nsq_mulVec_of_isometry _ (h.op_unitary un) _).trans (nsq_ket _)) _

end Step

/-- `x` is computed from `v` alone. -/
abbrev PartOf {ι : Type} {X A : ι → Type} [∀ i, Enc (X i)] [∀ i, Enc (A i)] (x : ∀ i, X i) (v : ∀ i, A i) : Prop :=
  ∀ {Δ : Ctx} {φ : Δ.ι → ι}, Poly Δ (fun p => v (φ p)) → Poly Δ fun p => x (φ p)

variable [Extra]

/-- The circuit `𝒞` of Construction B.1, if `D` is a uniform circuit. -/
private theorem ctrial_onCosets {Q : QCtx} {N W : Q.par.ι → ℕ} {z : Q.all.ι → Size}
    {D : ∀ j, (Fin (z j).m → ℚ) → Trial (Option (Fin (z j).m → ℚ))} {t : ∀ j, Words (z j).m (z j).log}
    (h : CTrial Q N W fun j => (D j ((z j).target (t j))).compute (Option.map (z j).scale)) :
    CTrial Q N W fun j => (z j).onCosets (D j) (t j) := by
  obtain ⟨small, out, γ, hγ, tidy, h⟩ := h
  have cells := Lay.Tidy.prod (c := fun _ t => t) (w := 1) (g := 0) (.cell out) tidy fun _ _ _ => ⟨rfl, rfl⟩
  exact CTrial.intro (small.mono fun _ _ ⟨t, ne, e⟩ => ⟨t, (Size.amp_onCosets ..).symm.trans_ne ne, e⟩)
    (fun j t => (Size.amp_onCosets ..).congr_left.not.symm) hγ out tidy
    (h.imp fun _ h => LStgX.seq (H' := fun _ => 0) h (LStgX.only (u := fun _ _ => Empty.elim) h.fine h.win
      (fun j => ⟨LJob.tgt_le h j, LJob.tgt_inj h j⟩) (fun _ _ _ _ => rfl)
      (cells.trans (.of_index (fun _ => .inl) fun _ _ _ _ => rfl))))

namespace Family

variable {Q : QCtx} (F : Family Q) (N : Q.par.ι → ℕ) {n b : Q.par.ι → ℕ}
  (V : ∀ j, Words (F.step j).m (F.step j).log → Staged (Work (n (Q.π j)) (b (Q.π j))) (Work (n (Q.π j)) (b (Q.π j))))
  (out : ∀ j, Words (F.step j).m (F.step j).log → Work (n (Q.π j)) (b (Q.π j)) →
    Option (Words (F.step j).m (F.step j).errWidth))

/-- The circuit of Construction B.1 with the unitary circuit `V` is uniform, of size and space `(N + 1) poly`;
it reads the Gram matrix, the numbers `⟨c, e_i⟩` and the input `x` of `V` from qubits. The
registers lie in the first cell, the qubits of `V` in the second and on the trash. -/
@[expose] def Laid {A : Q.all.ι → Type} [∀ j, Enc (A j)] (x : ∀ j, A j) : Prop :=
  PolyU Q.par b ∧ Poly Q.par n ∧ (∀ j t, (V j t).Quiet) ∧ ∃ e p : Q.par.ι → ℕ, PBd Q.par p ∧
    (∀ i, 2 ≤ e i ∧ e i ≤ p i * (N i + 1) ∧ n i ≤ p i * (N i + 1)) ∧
    LStg (Q.ext _ fun j d => d = (F.gram j, F.c j, x j)) False N (fun _ => ⊤) e
      (fun _ => Lay.cell.prod (Lay.cell.prod (.raw _ _))) ⊤ (fun _ => Lay.cell.prod (Lay.cell.prod (.raw _ _))) ⊤
      fun p => (F.step p.1).circuit (V p.1) (out p.1)

variable {X : Q.all.ι → Type} [∀ j, Enc (X j)]

/-- The circuits of Construction B.1 over unitary forms of the decoders `R`, which read `x`, are uniform, of size and
space `N poly`, and each is within `ε` of its Gaussian. -/
structure Samples (R : ∀ j, (F.step j).OnCosets) (x : ∀ j, X j) : Prop where
  polys : F.Polys
  size : Poly Q.par N
  valid : ∀ j, (F.step j).Valid
  laid : ∃ (n b : Q.par.ι → ℕ) (V : ∀ j, _ → Staged (Work (n (Q.π j)) (b (Q.π j))) _) (out : _),
    Q.Purified (W := fun i => Work (n i) (b i)) V out R ∧ F.Laid N V out x ∧
    ∀ j, (F.step j).Within (fun t => (V j t).mat) (out j) (F.step j).ε

variable {F N V out} {x : ∀ j, X j}

namespace Polys

variable (h : F.Polys) (hQ : Q.Fine)
include h hQ

/-- The circuit on fresh qubits, with the further input `v`, of which `x` is a part. -/
theorem exists_regevOn (laid : F.Laid N V out x) {A : Q.all.ι → Type} [∀ j, Enc (A j)] {v : ∀ j, A j}
    (hv : Poly Q.all v) (part : PartOf x v) :
    ∃ e p : Q.par.ι → ℕ, PBd Q.par p ∧ (∀ i, 2 ≤ e i ∧ e i ≤ p i * (N i + 1)) ∧
      LStg Q False N (fun _ => ⊤) e (fun _ => .unit) ⊤ (fun _ => Lay.cell.prod (Lay.cell.prod (.raw _ _))) ⊤
        fun j => regevOn (F.step j) (V j) 0 (out j) (v j) := by
  obtain ⟨hb, hn, -, e, p, hp, bd, op⟩ := laid
  have zero : Poly Q.par fun i => (0 : Bits (b i)) := .pi_zero (.fin hb) (.const 0)
  have alloc := (((LState.alloc (Q := Q) (b := b) hQ hn).absorb (N' := N) hp fun i => (bd i).2.2).mono
    (S' := fun _ => ⊤) (fun _ => le_rfl) (fun _ => le_rfl) fun _ => le_top).widen op.win fun _ => Nat.zero_le _
  have start := LStgX.fresh (g := n) hQ (h.regs hQ.ok) (.bits (hQ.ok.pbd hb.bd)) op.win (fun i => (bd i).1)
    (fun _ => ⟨rfl, rfl, Lay.inj_raw _ _⟩) (hQ.ok.poly (h.zero.mk zero)) alloc
  have data := h.gram.mk (h.c.mk hv)
  refine ⟨e, p, hp, fun i => ⟨(bd i).1, (bd i).2.1⟩, LStgX.given hQ data ?_⟩
  have known : Poly (Q.all.ext _ fun j d => d = (F.gram j, F.c j, v j)) fun p => (F.gram p.1, F.c p.1, v p.1) :=
    Poly.var.congr (·.2.2)
  have read := op.via (hQ.ext data.small) (φ := fun p => ⟨p.1, (F.gram p.1, F.c p.1, x p.1), rfl⟩)
    ⟨fun _ => rfl, .refl, Ctx.Le.refl.ext.cut (known.fst.mk (known.snd.fst.mk (part known.snd.snd))) fun _ => rfl⟩
  exact LStgX.congr (LStgX.seq (start.weaken data.small) read) fun p => by rw [p.2.2]; rfl

/-- At the end the register of `y` is measured. The registers stay. -/
theorem ctrial (laid : F.Laid N V out x) (hN : Poly Q.par N) {A : Q.all.ι → Type}
    [∀ j, Enc (A j)] {v : ∀ j, A j} (hv : Poly Q.all v) (part : PartOf x v) :
    ∃ left : ∀ i, Work (n i) (b i) → _, CTrial Q N N fun j =>
      (Trial.born (regevOn (F.step j) (V j) 0 (out j) (v j)) fun x => x.1.2.val).leaving
        (Size.staying (left (Q.π j))) := by
  obtain ⟨e, p, hp, bd, op⟩ := h.exists_regevOn hQ laid hv part
  refine ⟨fun i => (Lay.cell.prod (.raw (n i) (b i))).dropped.spelt, ?_⟩
  exact LStgX.measure (g := n) hQ (h.regs hQ.ok) op.win (fun i => (bd i).1)
    (fun _ => ⟨rfl, rfl, Lay.inj_raw _ _⟩) op (fun j => Step.quiet_regevOn (laid.2.2.1 j) _) (c := fun _ r => r.2)
    (out := fun _ => Words.val) (.words (hQ.ok.pbd h.m.bd) (hQ.ok.poly h.outWidth))
    (.part (fun _ => [true]) fun _ _ _ => rfl) Poly.var.snd Poly.var.words_val hN (hp.add (.const 1))
    fun i => ⟨Nat.le_mul_of_pos_left _ (Nat.succ_pos _),
      (bd i).2.trans (Nat.mul_le_mul_right _ (Nat.le_succ _))⟩

/-- The circuit around a uniform unitary circuit `V`. -/
private theorem lstg_circuit [Extra.Had] (valid : ∀ j, (F.step j).Valid) (hb : PolyU Q.par b) {e : Q.par.ι → ℕ}
    (pos : ∀ i, 1 ≤ e i)
    {V : ∀ j, Words (F.step j).m (F.step j).log → Staged (Work (n (Q.π j)) (b (Q.π j))) (Work (n (Q.π j)) (b (Q.π j)))}
    {out : ∀ j, Bits (b (Q.π j)) → Option (Words (F.step j).m (F.step j).errWidth)}
    (op : LStg (Q.reg fun j => Words (F.step j).m (F.step j).log) True N (fun _ => ⊤) e
      (fun _ => Lay.cell.prod (.raw _ _)) ⊤ (fun _ => Lay.cell.prod (.raw _ _)) ⊤ fun p => V p.1 p.2.1)
    (ho : Poly (Q.on fun j => Bits (b (Q.π j))) fun p => out p.1 p.2.1) :
    LStg Q False N (fun _ => ⊤) (fun i => e i + 1) (fun _ => Lay.cell.prod (Lay.cell.prod (.raw _ _))) ⊤
      (fun _ => Lay.cell.prod (Lay.cell.prod (.raw _ _))) ⊤ fun j => (F.step j).circuit (V j) fun _ w => out j w.1 := by
  have rR := h.regs hQ.ok
  have rX : Q.Reg fun j => Bits (b (Q.π j)) := .bits (hQ.ok.pbd hb.bd)
  have raw j : (Lay.raw (n (Q.π j)) (b (Q.π j))).w = 0 ∧ (Lay.raw (n (Q.π j)) (b (Q.π j))).g = n (Q.π j) ∧
      (Lay.raw (n (Q.π j)) (b (Q.π j))).Inj := ⟨rfl, rfl, Lay.inj_raw _ _⟩
  have call := LStgX.onSnd (α := fun j => Lay.cell.prod (.raw (n (Q.π j)) (b (Q.π j))))
    (β := fun j => Lay.cell.prod (.raw (n (Q.π j)) (b (Q.π j)))) (C := fun j r => V j r.1.second) hQ rR
    (op.via (hQ.ext rR) ⟨fun _ => rfl, .refl, Ctx.Le.refl.ext.cut Poly.var.fst.fst.snd fun _ => trivial⟩)
  have two i : 2 ≤ e i + 1 := Nat.succ_le_succ (pos i)
  refine h.whole hQ.ok valid (out := fun j _ => out j) rX (ho.feed (f := out) Ctx.Le.refl.ext⁺ .var fun _ => trivial)
    (φ := id) (l := 0) (s := 0) (n := 0) (T := fun j => (F.step j).Regs × Work (n (Q.π j)) (b (Q.π j)))
    (V := fun j => .onSnd fun r => V j r.1.second) (J := fun _ _ C => LStg Q False N (fun _ => ⊤) (fun i => e i + 1)
      (fun _ => Lay.cell.prod (Lay.cell.prod (.raw _ _))) ⊤ (fun _ => Lay.cell.prod (Lay.cell.prod (.raw _ _))) ⊤ C)
    (fun first next => first.seq next) (beside := fun _ E => .onFst fun _ => E) (LStgX.front hQ call.win two raw)
    (fun subtract => ?_) (call.oneWay nofun) (call.adj.oneWay nofun)
  have update := LStgX.update (N := N) hQ rR rX call.win two raw subtract
  exact update.seq (LStgX.holds (rev := False) (Z := fun _ => 0) (H := fun _ => 0) (N := N)
    (S := fun _ => ⊤) (v := fun j p => enc p.1.1.first) hQ call.win (fun _ => 0) _
    (fun j => ⟨Nat.add_pos_left one_pos _, update.tgt_le j, update.tgt_inj j⟩)
    fun _ p _ => ⟨enc p.1, .of_part? (path := .replicate 4 false) rfl, rfl⟩)

/-- After Construction B.1: `𝒞°`, its inverse, and polynomially many further operations, for every uniform circuit `𝒞`,
of size `N poly` and space `W poly` with `W ≤ N`, that reads `x` and the coset from qubits. -/
theorem exists_laid [Extra.Had] (valid : ∀ j, (F.step j).Valid) (hN : Poly Q.par N) (hx : Poly Q.all x)
    {W : Q.par.ι → ℕ} (space : ∀ i, W i ≤ N i) {R : ∀ j, (F.step j).OnCosets}
    (hR : CTrial ((Q.ext X fun j y => y = x j).reg fun p => Words (F.step p.1).m (F.step p.1).log) N W
      fun p => R p.1.1 p.2.1) :
    ∃ (n b : Q.par.ι → ℕ) (V : ∀ j, _ → Staged (Work (n (Q.π j)) (b (Q.π j))) _) (out : _),
      Q.Purified (W := fun i => Work (n i) (b i)) V out R ∧ F.Laid N V out x := by
  have given := hQ.ext hx.small
  obtain ⟨n, b, e, V, out, hn, hb, ⟨p, hp, le⟩, op, ho, pure⟩ := CTrial.unitary (Q := Q.ext X _) (R := fun p => R p.1)
    hR hN (dec := fun _ => dec) (PolyDec.words (given.ok.poly h.m) (given.ok.poly h.errWidth)).option fun _ => dec_enc
  have fine := hQ.ext (h.gram.mk (h.c.mk hx)).small
  let F' : Family (Q.ext _ fun j d => d = (F.gram j, F.c j, x j)) := ⟨F.size, fun p => F.gram p.1, fun p => F.c p.1⟩
  have known : Poly (Q.all.ext _ fun j d => d = (F.gram j, F.c j, x j)) fun p => (F.gram p.1, F.c p.1, x p.1) :=
    Poly.var.congr (·.2.2)
  have read : F'.Polys := ⟨h.toPolys, known.fst, known.snd.fst⟩
  have input := Ctx.Le.refl.ext.cut (P := fun j y => y = x j) known.snd.snd fun _ => rfl
  refine ⟨n, b, fun j => V ⟨j, x j, rfl⟩, fun j _ w => out ⟨j, x j, rfl⟩ w.1,
    fun i => (pure i).comp (φ := fun j : Q.Over i => ⟨⟨j, x j, rfl⟩, j.2⟩)
      fun _ _ e => Subtype.ext (congrArg (·.1.1) e), ⟨hb, hn, fun j => (pure.at ⟨j, x j, rfl⟩).quiet, _,
    fun i => 2 * p i + 1, ((PBd.const 2).mul hp).add (.const 1), fun i => ?_,
    (read.lstg_circuit fine (fun p => valid p.1) hb (fun i => (le i).2.1) (op.via
      (fine.ext (.words (fine.ok.pbd h.m.bd) (fine.ok.poly h.log)))
      ⟨fun _ => rfl, .refl, input.ext.cut .var fun _ => trivial⟩)
      (ho.feed (f := out) input.ext .var fun _ => trivial)).absorb (.const 2) fun i => by have := space i; omega⟩⟩
  have := Nat.mul_le_mul_left (p i) (space i)
  have := le i
  simp only [add_mul (2 * p i), mul_assoc, mul_add (p i)] at *
  omega

/-- The case that `𝒞` is formed from a uniform decoder `D`, which reads `x` and the target from qubits; the laws of its
outputs are `good`. -/
theorem samples [Extra.Had] (valid : ∀ j, (F.step j).Valid) (hN : Poly Q.par N) (hx : Poly Q.all x)
    {W : Q.par.ι → ℕ} (space : ∀ i, W i ≤ N i) {D : ∀ j, (Fin (F.step j).m → ℚ) → Trial (Option (Fin (F.step j).m → ℚ))}
    {good : ∀ j, Words (F.step j).m (F.step j).log → PMF (Option (Fin (F.step j).m → ℚ)) → Prop}
    (uniform : ∀ {P}, let Q' := (Q.ext X P).reg fun p => Words (F.step p.1).m (F.step p.1).log
      Q'.Fine → Poly Q'.all (fun p => x p.1.1) → Poly Q'.all (fun p => (F.step p.1.1).target p.2.1) →
      CTrial Q' N W (fun p => D p.1.1 ((F.step p.1.1).target p.2.1)) ∧
        ∀ p : Q'.all.ι, ∃ μ, (D p.1.1 ((F.step p.1.1).target p.2.1)).HasLaw μ ∧ good p.1.1 p.2.1 μ)
    (near : ∀ j (μ : Words _ _ → PMF _), (∀ t, good j t (μ t)) →
      (F.step j).Samples fun t => (μ t).map (Option.map (F.step j).scale)) :
    F.Samples N (fun j => (F.step j).onCosets (D j)) x := by
  have given := hQ.ext hx.small
  have cosets := given.ext (.words (given.ok.pbd h.m.bd) (given.ok.poly h.log))
  have sizes := h.toPolys.le cosets.ok.up
  have read : Poly (Q.ext X fun j y => y = x j).all fun p => x p.1 := Poly.var.congr (·.2.2)
  have ⟨circuit, laws⟩ := uniform cosets read.weaken (sizes.target .var)
  have decoder := circuit.compute (f := fun p => Option.map (F.step p.1.1).scale)
    (Poly.var.option_map (sizes.weaken.weaken.scale .var))
  obtain ⟨n, b, V, out, pure, laid⟩ := h.exists_laid hQ valid hN hx space (R := fun j => (F.step j).onCosets (D j))
    (ctrial_onCosets decoder)
  refine ⟨h, hN, valid, n, b, V, out, pure, laid, fun j => ?_⟩
  choose μ law good using fun t => laws ⟨⟨j, x j, rfl⟩, t, trivial⟩
  exact near j μ good (Step.coherent (pure.at j) fun t => Size.hasLaw_onCosets (law t))

end Polys

end Family

end QL.Regev
