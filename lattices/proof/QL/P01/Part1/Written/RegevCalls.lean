/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.Part1.RegevLat
import QL.P01.Part1.Written.Qubits
public import QL.Quantum.Built.Prepare.Regev.Calls
public import QL.Close.Long.After
import QL.Close.Memory.Plug
import QL.Quantum.Texts.Gates.Listed
import QL.Run.Long.Rules.Shared
import QL.Run.Long.Rules.Trees
import QL.Quantum.Built.Prepare.Regev.Erasing
import QL.Run.Long.Rules.Cases
import QL.Quantum.Stream.Rules.Op
import QL.Poly.Tactic.Reuse.Unpack
import QL.Data.ZModule.Hermite

/-! # The circuit of Proposition B.2 is written out, with copies of the given circuit -/

public section

namespace QL

open Crypto.Quantum Matrix Common Regev Ket Staged

namespace Regev.StepInput

variable {s : Size} (x : StepInput s)

instance : Enc.Injective (StepInput s) := ⟨fun ⟨G, c, _, _⟩ ⟨G', c', _, _⟩ e => by
  cases Enc.Injective.inj (a₁ := (G, c)) (a₂ := (G', c')) e
  rfl⟩

variable {G : Type} [Gates G] [Gates.Matrices G] {𝒞 : Common.QuantumCircuit G} (further : BitVec 𝒞.otherQubits)

/-- The distribution of the output of `𝒞` on each coset. -/
private noncomputable def kernel : s.Kernel :=
  fun t => (𝒞.lawFrom (holding 𝒞 further) (word t)).map fun y => (reading (.ofFn y)).map (residueOf _)

/-- The first register holds the integers that `o` qubits spell. -/
private theorem val_red_of_reading {m o : ℕ} {y : Fin o → Bool} {k : Fin m → ℤ} (spelt : reading (.ofFn y) = some k) :
    Words.val (residueOf (2 ^ (o + 1)) k) = k := by
  have fits := (prefix_of_reading spelt).length_le
  have short : leafCount k < o := by
    rw [List.length_cons, List.length_ofFn, length_bitsOf] at fits
    linarith [(enc k).size_pos]
  refine Words.val_red fun i => ?_
  calc |k i| * 2 ≤ 2 ^ leafCount k * 2 := by gcongr; exact abs_le_of_leafCount (leafCount_apply_le ..)
    _ < 2 ^ (o + 1) := by
      rw [pow_succ]
      gcongr
      exact one_lt_two

variable {x} in
private theorem Lattice.miss_eq {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (E : x.Lattice F) (width : s.errWidth = 𝒞.outputQubits + 1) : E.miss 𝒞 further = x.step.miss (kernel further) := by
  have spells (y : Fin 𝒞.outputQubits → Bool) : ((reading (.ofFn y)).map (residueOf (2 ^ s.errWidth))).map Words.val =
      (reading (.ofFn y) : Option (Fin s.m → ℤ)) := by
    cases spelt : (reading (.ofFn y) : Option (Fin s.m → ℤ)) with
    | none => rfl
    | some k => exact congrArg some (width ▸ val_red_of_reading spelt)
  simp only [← E.tsum_eq_miss, Regev.success, kernel, PMF.pr_map, Set.preimage_ofPred_eq, spells]
  rfl

/-- A call of `𝒞°` on a coset returns an output with the distribution of the output of `𝒞`. -/
theorem dilates [Gates.Lawful G] (wf : 𝒞.WellFormed) {Y : Type} (out : (Fin 𝒞.outputQubits → Bool) → Y) :
    Dilates (W := (Fin 𝒞.outputQubits → Bool) × (Fin 1 → BitVec 𝒞.otherQubits))
      (fun t : Words s.m s.log => (𝒞.lawFrom (holding 𝒞 further) (word t)).map out)
      (fun t => (𝒞.socket.call (word t)).mat) (ket (fun _ => false, fun _ => further)) fun _ w => out w.1 := by
  let β := 𝒞.box wf (holding 𝒞 further)
  let e : (Fin 𝒞.outputQubits → Bool) × (Fin 1 → BitVec 𝒞.otherQubits) ≃ (Fin 𝒞.outputQubits → Bool) × β.W :=
    (Equiv.refl _).prodCongr (Equiv.funUnique ..)
  have call (y) : (𝒞.socket.call y).mat = (β.V y).submatrix e e := by
    ext
    simp [e, β, Hole.atReg, QuantumCircuit.socket, QuantumCircuit.box, Fin.eq_zero]
    rfl
  have ready : ket (fun _ => false, fun _ => further) = β.ready ∘ e := by
    ext ⟨y, g⟩
    refine .trans ?_ (tensorOfTwo_apply (ket fun _ => false) (ket further) (y, g 0)).symm
    simp [Pi.single_apply, funext_iff, ← ite_and, and_comm]
  have box := β.dilates (word (s := s)) fun _ => out
  have : Nonempty β.W := ⟨β.zero⟩
  refine ⟨nsq_ket _, fun t => call _ ▸ (box.unitary t).submatrix e, fun t => ?_⟩
  rw [call, ready, submatrix_mulVec_equiv, Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id,
    ← QuantumCircuit.lawFrom_box wf]
  exact (box.law t).trans (map_born_comp_equiv e ((nsq_mulVec_of_isometry _ (box.unitary t) _).trans box.unit) _).symm

/-- A call adds one to the counter. -/
theorem call_counter {a o : ℕ} {E : HEnv} (y : Fin a → Bool) (p q)
    (ne : (((Plug.single (.counter a o E)).socket a o).call y).mat p q ≠ 0) : p.2 0 = q.2 0 + 1 :=
  by_contra fun differ => ne (by simp [Hole.atReg, Plug.widen_self, Crypto.funMatrix_apply, differ])

/-- The bits of a coset are computed in polynomial time. -/
theorem poly_word {Γ : Ctx} {s : Γ.ι → Size} {a : Γ.ι → ℕ} {t : ∀ i, Words (s i).m (s i).log}
    (log : PolyU Γ fun i => (s i).log) (ha : PolyU Γ a) (coset : Poly Γ t) :
    Poly Γ fun i => word (s := s i) (a := a i) (t i) :=
  (poly_digits log coset).share fun bits =>
    .lam (.fin ha.weaken) (bits.weaken.list_getD Poly.var.fin_val (.const false))

end Regev.StepInput

/-- The parameters of Construction B.1: the numbers on which the registers depend, and the number of output qubits
of `𝒞`. -/
private structure StepPar : Type where
  s : Size
  o : ℕ
  pos : 1 ≤ s.m
  le : s.m ≤ s.bits
  bits : leafCount s.ε ≤ s.bits
  ε_pos : 0 < s.ε
  ε_le : s.ε ≤ 1 / 2
  width : s.errWidth = o + 1
  data : Nonempty (StepInput s)

/-- What the program is given. -/
private abbrev StepPar.told (i : StepPar) := (UnaryNumber.mk i.s.m, UnaryNumber.mk i.s.bits, i.s.ε, UnaryNumber.mk i.o)

/-- The number of qubits for a coset. -/
private abbrev StepPar.a (i : StepPar) : ℕ := i.s.m * i.s.log

/-- The size. -/
private abbrev StepPar.sz (i : StepPar) : ℕ := i.s.bits + i.o

private theorem StepPar.short {Γ : StepPar → BinaryTree} : PBd ⟨StepPar, Γ, sz⟩ fun i => leafCount i.told :=
  (((PBd.const 6).mul .sz).add (.const 4)).of_le fun i => by
    have := i.le
    have := i.bits
    simp only [leafCount_pair, leafCount_un_mk, sz] at *
    omega

private theorem StepPar.sizes : Size.Polys (Tape.shown told sz) (·.s) ∧ PolyU (Tape.shown told sz) o := by
  have given : Poly (Tape.shown told sz) told := ⟨.inp, short⟩
  unpack given with hm hβ hε ho
  exact ⟨⟨hm, hε, hβ, ho.un_succ.congr fun i => congrArg _ i.width.symm⟩, ho⟩

private theorem StepPar.spelt : Spelt (Tape.shown told sz)
    (fun i (_ : StepInput i.s) (u : i.s.Regs × (Fin i.o → Bool)) => qubits u.1.2 u.2 u.1.1)
    fun i => i.s.m * i.s.outWidth + i.o :=
  spelt_qubits sizes.1.m sizes.1.outWidth sizes.2 sizes.1.zero.fst
    (fun i _ (u : i.s.Regs × (Fin i.o → Bool)) => ((u.1.2, u.2), u.1.1))
    (fun _ _ _ _ same => by grind) (fun _ _ _ => le_add_right (Nat.le_add_right ..))
    (fun h => h.share fun h => (h.fst.snd.mk h.snd).mk h.fst.fst)
    fun h => h.share fun h => (h.snd.mk h.fst.fst).mk h.fst.snd

private theorem StepPar.staged [HMode] [Among] [Extra] [Extra.Had] [Extra.Hosted] :
    let Γ := Tape.shown told sz
    (QCtx.of Γ).Ok ∧ HStg ((QCtx.of Γ).reg fun i => StepInput i.s) False a o (fun _ => 2 * 1 + 17) (fun _ => 2)
      (fun _ => 1) (.when ⊤) (.when ⊤)
      (fun 𝓑 j => j.2.1.step.calling (fun t => (𝓑.socket j.1.a j.1.o).call (StepInput.word t))
        fun _ y => (reading (.ofFn y)).map (residueOf _)) (.only false) := by
  intro Γ
  let Q := (QCtx.of Γ).reg fun i => StepInput i.s
  obtain ⟨sizes, ho⟩ := sizes
  have ha : PolyU Γ a := sizes.m.un_mul sizes.log
  have fine := QCtx.Fine.of (sizes.bits.un_add ho) short
  have ok : Q.Ok := fine.ok.ext (.of_le sizes.bits.bd fun i x _ => by
    have data : leafCount x.gram + (leafCount x.c + leafCount i.s.ε) ≤ i.s.bits := x.bits
    change leafCount x.gram + leafCount x.c ≤ i.s.bits
    omega)
  have input : Poly Q.all fun j => (j.2.1.gram, j.2.1.c) := Poly.var.of_enc fun _ => rfl
  let F : Family Q := ⟨(·.s), fun j => j.2.1.gram, fun j => j.2.1.c⟩
  have data : F.Polys := ⟨sizes, input.fst, input.snd⟩
  have cosets : Q.Reg fun j => Words j.1.s.m j.1.s.log := .words (ok.pbd sizes.m.bd) (ok.poly sizes.log)
  have ok' := ok.ext cosets
  exact ⟨fine.ok, data.hStg_calling ok (fun j => j.2.1.valid j.1.pos j.1.ε_pos j.1.ε_le) (n := 1)
    (.pi (.fin (ok.poly ho)) .bool) (V := fun 𝓑 j t => (𝓑.socket j.1.a j.1.o).call (StepInput.word t))
    (out := fun _ _ y => (reading (.ofFn y)).map (residueOf _))
    (.once ok' ha ho (StepInput.poly_word (ok'.poly sizes.log) (ok'.poly ha) .var) rfl)
    ((Poly.reading (.pi (.fin (ok'.poly sizes.m).weaken) .int) Poly.var.ofFn_fun).option_map
      (((Poly.const 2).nat_pow (ok'.poly sizes.errWidth).weaken⁺).red .var))⟩

/-- The parameters of a step for which there are data. -/
private abbrev StepPar.of {s : Size} (x : StepInput s) {o : ℕ} (pos : 1 ≤ s.m) (ε_pos : 0 < s.ε) (ε_le : s.ε ≤ 1 / 2)
    (width : s.errWidth = o + 1) : StepPar :=
  ⟨s, o, pos, (rows_le_leafCount x.gram).trans ((Nat.le_add_right ..).trans x.bits),
    (Nat.le_add_left ..).trans ((Nat.le_add_left ..).trans x.bits), ε_pos, ε_le, width, ⟨x⟩⟩

private theorem Regev.Size.LaidOut.mono {s : Size} {G G' : Type} [Gates G] [Gates.Matrices G] [Gates G']
    [Gates.Matrices G'] {𝒞 : Common.QuantumCircuit G} {N N' : ℕ} {T : ℕ × Template G'} (h : s.LaidOut 𝒞 N T)
    (le : N ≤ N') :
    s.LaidOut 𝒞 N' T :=
  ⟨h.1.trans le, h.2⟩

/-- The parameters, a circuit `𝒞`, and the input of a program that writes it with its time for one operation. -/
private structure WholePar (𝒢 : GateSet) : Type extends StepPar where
  w : ℕ
  steps : List (Placed (toStepPar.a + o + w) 𝒢.Gate ⊕ Fin (toStepPar.a + o + w))
  p : BinaryTree
  t : ℕ
  wf : Common.QuantumCircuit.WellFormed ⟨_, _, w, steps⟩
  qubits : leafCount (o, w) ≤ t
  operations : ∀ g ∈ steps, leafCount g ≤ t
  few : steps.length ≤ 2 ^ t

namespace WholePar

variable {𝒢 : GateSet}

/-- The circuit `𝒞`. -/
private abbrev circuit (j : WholePar 𝒢) : Common.QuantumCircuit 𝒢.Gate := ⟨_, _, j.w, j.steps⟩

/-- What the program is given. -/
private abbrev input (j : WholePar 𝒢) := ((UnaryNumber.mk j.s.m, UnaryNumber.mk j.s.bits, j.s.ε), j.p)

/-- The size. -/
private abbrev total (j : WholePar 𝒢) : ℕ := j.sz + j.t + leafCount j.p

/-- The time in which `𝒞` is written. -/
private abbrev time (j : WholePar 𝒢) : ℕ := (j.steps.length + 1) * j.t

private theorem sz_le {Γ : WholePar 𝒢 → BinaryTree} : PBd ⟨_, Γ, total⟩ (·.sz) :=
  PBd.sz.of_le fun _ => le_add_right (Nat.le_add_right ..)

private theorem t_le {Γ : WholePar 𝒢 → BinaryTree} : PBd ⟨_, Γ, total⟩ (·.t) :=
  PBd.sz.of_le fun _ => le_add_right (Nat.le_add_left ..)

private theorem short {Γ} : PBd ⟨WholePar 𝒢, Γ, total⟩ fun j => leafCount j.input :=
  (((StepPar.short (Γ := fun _ => .nil)).via (Γ := ⟨_, Γ, total⟩) (·.toStepPar) sz_le).add .sz).of_le fun _ => by
    simp only [leafCount_pair, total]
    omega

private theorem log2_time {Γ} : PBd ⟨WholePar 𝒢, Γ, total⟩ fun j => j.time.log2 :=
  (Fit.scale t_le |>.of_le fun _ => (mul_comm ..).le).log2 (t_le.log2_of_le_two_pow (·.few))

private theorem fits {Γ} : Fit ⟨WholePar 𝒢, Γ, total⟩ (fun j => j.time) fun j => leafCount ((j.o, j.w), j.steps) :=
  Fit.refl.succ.of_le fun j => by
    have list := leafCount_le_mul j.operations
    have qubits := j.qubits
    rw [leafCount_pair, time, Nat.succ_mul]
    omega

end WholePar

variable {𝒢 : GateSet} {table : BinaryTree} (words : 𝒢.Worded table)
include words

private theorem StepPar.exists_laidOut : ∃ T : StepPar → ℕ × Template 𝒢.Gate, Poly (Tape.shown told sz) T ∧
    ∃ᵈ C : ℕ, ∀ (i : StepPar) {G : Type} [Gates G] [Gates.Matrices G] [Gates.Lawful G] (𝒞 : Common.QuantumCircuit G),
      𝒞.WellFormed → 𝒞.inputQubits = i.a → 𝒞.outputQubits = i.o → i.s.LaidOut 𝒞 ((i.sz + 2) ^ C) (T i) := by
  let _ := WithHad.mode
  let _ := Among.only WithHad.env
  let _ := WithHad.extra
  have := WithHad.had
  obtain ⟨T, poly, size, laid⟩ := HStg.exists_template words (.const (2 * 1 + 17))
    (C := fun 𝓑 i (x : StepInput i.s) =>
      x.step.calling (fun t => (𝓑.socket i.a i.o).call (StepInput.word t)) fun _ y =>
        (reading (.ofFn y)).map (residueOf _))
    staged.1 spelt staged.2
  obtain ⟨C, small⟩ := size.exists_le
  refine ⟨T, poly, C, ?_⟩
  rintro i G _ _ _ ⟨_, _, w, steps⟩ wf rfl rfl
  obtain ⟨calls, once, applies⟩ := laid i
  have balanced := once (by decide) (i.data.elim fun x => ⟨x, (0, fun _ => false), fun q =>
    Step.calling_counter (count := fun h : Fin 1 → ZMod 4 => h 0) fun t => StepInput.call_counter _⟩)
  refine ⟨small i, calls, balanced, .along (fun _ => Equiv.prodAssoc ..) (applies G _ wf rfl rfl) fun x => ?_⟩
  set 𝒞 : Common.QuantumCircuit G := ⟨_, i.o, w, steps⟩
  have plugged :=
    congr_arg_heq (fun 𝓢 : Socket 𝒞.inputQubits 𝒞.outputQubits => x.step.calling (fun t => 𝓢.call (StepInput.word t))
    fun _ y => (reading (.ofFn y)).map (residueOf _)) (Plug.socket_single wf 𝒞.blank WithHad.env)
  exact (congrArg (Staged.Along _ _ · _) (eq_of_heq plugged)).mpr (x.step.along_calling ..)

/-- The text after Construction B.1, last clause, for a circuit `𝒞` that a given program writes. The inverse of `𝒞°` is
written from the stored list. The samplers, which issue the gates one after the other, use `Regev.Family.Polys.samples`
and `exists_gates`; both forms are put together by `Regev.Family.Polys.whole`. -/
theorem regev_whole : ∃ᵈ (s : Tape.Source) (C : ℕ), RegevWhole 𝒢 s.detWith C := by
  obtain ⟨T, poly, c, laid⟩ := StepPar.exists_laidOut words
  let Γ := Tape.shown (WholePar.input (𝒢 := 𝒢)) WholePar.total
  have given : Poly Γ WholePar.input := ⟨.inp, WholePar.short⟩
  let Δ := Γ.ext _ fun j x => x = (j.o, j.w)
  have qubits : Poly Δ fun j => (j.1.o, j.1.w) := Poly.var.congr (·.2.2)
  have output : PolyU Δ (·.1.o) := .of_bd qubits.fst (WholePar.sz_le.of_le fun _ => Nat.le_add_left ..).weaken
  have told : Poly Δ (·.1.told) :=
    given.fst.fst.weaken.mk (given.fst.snd.fst.weaken.mk (given.fst.snd.snd.weaken.mk output))
  have template : Poly Δ fun j => T j.1.toStepPar := poly.le (.of_sz told.computes WholePar.sz_le.weaken)
  have layout (j : WholePar 𝒢) := laid j.toStepPar j.circuit j.wf rfl rfl
  have reply : Lng Γ (fun j => [enc ((j.o, j.w), j.steps)]) (·.time) (fun _ => ⊤) fun j => ((j.o, j.w), j.steps) :=
    .var WholePar.fits .top
  let whole (j : WholePar 𝒢) := (T j.toStepPar).2.write (a := j.a) (o := j.o) (j.circuit.gates.map .gate) j.w
  have written := reply.fst.load (WholePar.t_le.of_le (·.qubits))
    (f := fun (j : WholePar 𝒢) _ => ((T j.toStepPar).1, (whole j).zeroQubits, (whole j).out.map (·.1),
      (whole j).circuit)) <|
    Lng.given (.small template) template.leafCount fun held => .mk (.small held.fst) <|
      Lng.template_write_steps (Γ := Δ.ext _ fun j x => x = T j.1.toStepPar) (C := (·.1.1.circuit))
        reply.snd.weaken.weaken (Small.weaken (Small.weaken ⟨_, WholePar.t_le, (·.operations)⟩))
        qubits.snd.weaken held.snd
        (((WholePar.sz_le.add (.const 2)).pow c).of_le fun j => (layout j).1).weaken.weaken
        fun j => (layout j.1.1).2.2.2.1
  obtain ⟨s, k, run⟩ := written.toVal.exists_dtime_after WholePar.short given.snd WholePar.fits.bitSize
    WholePar.log2_time
  refine ⟨s, max (k + 1) c, s.plugged_detWith, ?_⟩
  rintro ⟨a, o, w, steps⟩ m β ε A p t _ pos ε_pos ε_le wf coset ⟨x⟩ _ writes qubits operations few
  obtain rfl : a = m * logMod β := coset
  let j : WholePar 𝒢 := ⟨.of x pos ε_pos ε_le rfl, w, steps, p, t, wf, qubits, operations, few⟩
  have time : (j.time + 1) * (j.total + 2) ^ k ≤ (steps.length + 1) * (j.total + 2) ^ max (k + 1) c :=
    calc _ ≤ (steps.length + 1) * (j.total + 2) * (j.total + 2) ^ k := by
          exact Nat.mul_le_mul_right _ (show (steps.length + 1) * t + 1 ≤ _ by nlinarith)
      _ = (steps.length + 1) * (j.total + 2) ^ (k + 1) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left ..))
  obtain ⟨-, -, -, placed, plain, -⟩ := layout j
  exact (run j A writes).mono (Nat.cast_le.2 time) (Nat.cast_le.2 time) fun _ same => ⟨_, _, fun 𝒟 wf input output =>
    (laid j.toStepPar 𝒟 wf input output).mono (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right ..)),
    Template.writtenAs_write _ placed plain le_rfl, le_rfl, same⟩

/-- Proposition B.2 and the sentence before it; the circuit is written out. -/
theorem regev_circuit : ∃ᵈ (s : Tape.Source) (C : ℕ), RegevCircuit 𝒢 s.det C := by
  obtain ⟨T, poly, c, laid⟩ := StepPar.exists_laidOut words
  obtain ⟨P, k, built⟩ := poly.exists_dtime StepPar.short
  refine ⟨P, 2 * max k c, fun G _ _ _ 𝒞 m β ε pos ε_pos ε_le wf coset =>
    ⟨fun e one few ⟨x⟩ => ?_, fun x _ _ _ _ E => ⟨E.operations ε_pos ε_le, fun further mass miss => ?_⟩⟩⟩
  · have poly {C} (le : C ≤ max k c) : (β + 𝒞.outputQubits + 2) ^ C ≤ (β + 2) ^ (2 * max k c * e) := by
      have self : β + 2 ≤ (β + 2) ^ e := Nat.le_self_pow (by omega) _
      rw [show 2 * max k c * e = e * 2 * max k c by ring, pow_mul, pow_mul]
      exact (Nat.pow_le_pow_right (by omega) le).trans (Nat.pow_le_pow_left (by nlinarith) _)
    have time := Nat.cast_le (α := ℝ).2 (poly (le_max_left ..))
    refine (built (.of x pos ε_pos ε_le rfl)).mono time time ?_
    rintro _ rfl
    exact (laid _ 𝒞 wf coset rfl).mono (poly (le_max_right ..))
  · let : Zero ((Fin 𝒞.outputQubits → Bool) × (Fin 1 → BitVec 𝒞.otherQubits)) := ⟨(fun _ => false, fun _ => further)⟩
    have input := (x.valid pos ε_pos ε_le).toInput
    rw [E.mass_eq, E.miss_eq _ rfl, E.law_eq] at *
    have within := input.prop_regev (StepInput.dilates further wf fun y => (reading (.ofFn y)).map (residueOf _))
      miss mass
    have state : ((Staged.map (fun _ : Unit => 0) ⨾ x.circuit 𝒞).mat · ()) = _ := x.step.mat_regev ..
    exact ⟨x.step.stateNear (state ▸ within.state), _,
      state ▸ .born (state ▸ (nsq_mulVec_of_isometry _ within.unitary _).trans (nsq_ket _)) _, within.law⟩

end QL
