/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.Lemmas.Circuits.Reversible
public import QL.Quantum.Staged.Written.Applied
import QL.Given.Interp.Coin
import QL.Quantum.Built.OneCircuit.Independence
import QL.Quantum.Uniform.Staged.QAll
import QL.Quantum.Stages.Rules.Forms
import QL.Data.Sizes.Rules
import QL.Poly.Tactic.Reuse.Unpack

/-! # Fact A.10 (a) for the programs of the machine: the circuits are written out -/

public section

namespace QL.Common

open Crypto Matrix Bits

section
variable [Extra] {Q : QCtx} {rev : Prop} {n m T : Q.par.ι → ℕ} {d : Q.par.ι → ProgramTable.Table × ℕ} (hQ : Q.Ok)
  (hn : PolyU Q.par n) (hm : PolyU Q.par m)
include hQ hn hm

private theorem stg_swap : QStg Q rev ⊤ ⊤ fun j => .map (Prod.swap : Bits (n (Q.π j)) × Bits (m (Q.π j)) → _) :=
  .bijection fun _ => Prod.swap

/-- The first assertion as a stage of a circuit: the given algorithm is run on the first register. -/
private theorem stg_computeInto {F : ∀ j, Bits (n (Q.π j)) → Bits (m (Q.π j))} (hd : Poly Q.par d) (hT : PolyU Q.par T)
    (computes : ∀ j, Stab.Computes (d (Q.π j)) (T (Q.π j)) string fun t => string (F j t)) :
    QStg Q rev ⊤ ⊤ fun j => computeInto (F j) := by
  have spelt : Poly (Q.on fun j => Bits (n (Q.π j)) × Bits (m (Q.π j))) fun p => string (F p.1 p.2.1.1) :=
    .of_described (hQ.poly hd).weaken (hQ.poly hT).weaken Poly.var.fst.list_of_bits fun p =>
      have ⟨P, S, described, runs⟩ := computes p.1
      ⟨P, S, described, runs _⟩
  have bit (x : ZMod 2) : (if x = 1 then 1 else 0) = x ∧ x + x = 0 := by decide +revert
  have value : Poly (Q.on fun j => Bits (n (Q.π j)) × Bits (m (Q.π j))) fun p => F p.1 p.2.1.1 :=
    (Poly.bits_of_list (hQ.poly hm).weaken spelt).congr fun p => funext fun k => by
      simpa [string, toBools] using (bit _).1
  exact .tidy <| (QStg.involution hQ (by staged) (Poly.var.fst.mk (Poly.var.snd.pi_add value (by poly)))
    fun _ _ => Prod.ext rfl (funext fun k => by simp [add_assoc, (bit _).2])).writes [] fun _ _ _ => rfl

end

private theorem mat_computeInto {n m : ℕ} (F : Bits n → Bits m) (t y p) :
    (computeInto F).mat p (t, y) = if p = (t, y + F t) then 1 else 0 := by
  simp [computeInto, funMatrix_apply]

/-- An algorithm that computes a function on the strings of length `n` in time `T`. -/
private structure Computed : Type where
  d : ProgramTable.Table × ℕ
  (n m T : ℕ)
  F : Bits n → Bits m
  length : n ≤ T
  short : leafCount d ≤ T
  run : Stab.Computes d T string fun t => string (F t)

/-- The data from which the circuit is constructed. -/
private abbrev Computed.told (i : Computed) := (i.d, UnaryNumber.mk i.n, UnaryNumber.mk i.T)

private theorem Computed.short_told : PBd (Tape.bare Computed.T) fun i => leafCount i.told := by
  refine (((PBd.const 3).mul .sz).add (.const 2)).of_le fun i => ?_
  change leafCount i.d + leafCount (UnaryNumber.mk i.n, UnaryNumber.mk i.T) ≤ 3 * i.T + 2
  have unary : leafCount (UnaryNumber.mk i.n, UnaryNumber.mk i.T) ≤ 2 * i.T + 2 := by size [i.length]
  linarith [i.short]

private theorem Computed.poly_told : Poly (Tape.shown told Computed.T) told := ⟨.inp, short_told.via id .sz⟩

/-- The length of the values is read off a run of the algorithm. -/
private theorem Computed.polyU_m : PolyU (Tape.shown told Computed.T) (·.m) :=
  have value : Poly (Tape.shown told Computed.T) fun i => string (i.F 0) :=
    .of_described poly_told.fst poly_told.snd.snd (Poly.list_of_bits (.pi_zero (.fin poly_told.snd.fst) (.const _)))
      fun i => have ⟨P, S, described, runs⟩ := i.run; ⟨P, S, described, runs 0⟩
  value.un_length.congr fun i => by simp [string]

/-- Fact A.10 (a), the first assertion in the form that the proof of Lemma 13.1 uses: the list of gates of
`circ_reversible` is written out. -/
theorem reversible_gates : ∃ᵈ (s : Tape.Source) (C : ℕ), ReversibleGates s.det C := by
  have all := Computed.poly_told
  unpack all with program hn time
  obtain ⟨c, f, hc, hf, answers⟩ := exists_code (QCtx.Fine.of time all.2).ok.unary all.2
    (x := fun i (t : Bits i.n) => string t) (y := fun i t => string (i.F t)) hn.bd (by simp [string])
    fun le input => .of_described (program.le le) (time.le le) input fun k =>
      have ⟨P, S, described, runs⟩ := k.1.run
      ⟨P, S, described, runs k.2⟩
  have bound := ((hc.un_leafCount.un_add hf).un_add hn).un_add Computed.polyU_m
  obtain ⟨D, hD, spec⟩ := Part1.circ_reversible hf hn Computed.polyU_m hc bound.toPoly fun i =>
    ⟨by change _ ≤ (c i).size + _ + _ + _; omega, by omega, by omega, by omega⟩
  obtain ⟨s, C, written⟩ := hD.exists_dtime Computed.short_told
  have cube := (bound.bd.add (.const 1)).pow 3
  obtain ⟨C', small⟩ := (((PBd.const (2 ^ 31)).mul cube).add ((PBd.const (2 ^ 29)).mul cube)).exists_le
  refine ⟨s, C + C', fun d n m T F length short run => ?_⟩
  let i : Computed := ⟨d, n, m, T, F, length, short, run⟩
  have more {a} (le : a ≤ C + C') : (T + 2) ^ a ≤ (T + 2) ^ (C + C') := Nat.pow_le_pow_right T.succ.succ_pos le
  obtain ⟨valid, few, reads, runs⟩ := spec i
  refine ⟨_, D i, (written i).mono (Nat.cast_le.2 (more le_self_add)) (Nat.cast_le.2 (more le_self_add)) fun _ => id,
    ((Nat.add_le_add_right few _).trans (small i)).trans (more le_add_self),
    fun g hg => ⟨(valid g hg).1, (valid g hg).2.1, (valid g hg).2.2, reads g hg⟩, fun t => ?_⟩
  simpa using! runs (t · = 1) (F t · = 1) (answers i t)

/-- Algorithms that compute a bijection and its inverse in time `T`. -/
private structure Inverted : Type where
  (d d' : ProgramTable.Table × ℕ)
  (n T : ℕ)
  F : Equiv.Perm (Bits n)
  length : n ≤ T
  short : leafCount d ≤ T
  short' : leafCount d' ≤ T
  run : Stab.Computes d T string fun t => string (F t)
  back : Stab.Computes d' T string fun t => string (F.symm t)

/-- On `|t⟩|0⟩` the three steps give `|t⟩|F(t)⟩`, `|0⟩|F(t)⟩` and `|F(t)⟩|0⟩`. -/
private theorem mat_inPlace {n : ℕ} (F : Equiv.Perm (Bits n)) (t p) :
    (inPlace F).mat p (t, 0) = if p = (F t, 0) then 1 else 0 := by
  simp [inPlace, computeInto, mul_apply, funMatrix_apply, conjTranspose_apply, apply_ite star, Prod.ext_iff,
    Fintype.sum_prod_type, ite_and]

variable {𝒢 : GateSet} {table : BinaryTree} (words : 𝒢.Worded table)
include words

/-- A program writes a circuit on two registers. -/
private theorem exists_onTwo {ι α : Type} [Enc α] {p : ι → α} {size n m : ι → ℕ}
    (short : PBd (Tape.bare size) fun i => leafCount (p i)) (all : PolyU (Tape.shown p size) size)
    (hn : PolyU (Tape.shown p size) n) (hm : PolyU (Tape.shown p size) m)
    {U : ∀ i, Staged (Bits (n i) × Bits (m i)) (Bits (n i) × Bits (m i))}
    (h : ((QCtx.of (Tape.shown p size)).reg fun _ => Unit).Ok →
      QStg ((QCtx.of (Tape.shown p size)).reg fun _ => Unit) False ⊤ ⊤ fun j => U j.1) :
    ∃ᵈ (s : Tape.Source) (C : ℕ), ∀ i,
      BuildsOn 𝒢 s.det (p i) ((size i + 2) ^ C) (fun _ : Unit => U i) (fun _ => strings) fun _ => strings := by
  have fine := (QCtx.Fine.of all (short.via id .sz)).ext QCtx.Reg.unit
  exact (h fine.ok).exists_buildsOn words short fine (hn.un_add hm) (fun i _ => Fin.appendEquiv (n i) (m i))
    (Poly.var.fst.fin_append Poly.var.snd) (by dsimp [Fin.appendEquiv]; poly) fun _ _ a =>
      by simp [strings, string, List.ofFn_add, Fin.appendEquiv]; rfl

/-- Fact A.10 (a), the first assertion: the circuit is written out. Its classical steps are the gates of
`Toff.reversible_computation`, as in `circ_reversible`. -/
theorem reversible_circuit : ∃ᵈ (s : Tape.Source) (C : ℕ), ReversibleCircuit 𝒢 s.det C := by
  have all := Computed.poly_told
  unpack all with program hn time
  obtain ⟨s, C, builds⟩ := exists_onTwo words Computed.short_told time hn Computed.polyU_m
    (U := fun i => computeInto i.F) fun ok => stg_computeInto ok hn Computed.polyU_m program time fun j => j.1.run
  exact ⟨s, C, fun d n m T F length short run => ⟨builds ⟨d, n, m, T, F, length, short, run⟩, mat_computeInto F⟩⟩

/-- Fact A.10 (a), the second assertion, from the first. -/
theorem inPlace_circuit : ∃ᵈ (s : Tape.Source) (C : ℕ), InPlaceCircuit 𝒢 s.det C := by
  let told (i : Inverted) := (i.d, i.d', UnaryNumber.mk i.n, UnaryNumber.mk i.T)
  have short : PBd (Tape.bare Inverted.T) fun i => leafCount (told i) := by
    refine (((PBd.const 4).mul .sz).add (.const 2)).of_le fun i => ?_
    change leafCount i.d + (leafCount i.d' + leafCount (UnaryNumber.mk i.n, UnaryNumber.mk i.T)) ≤ 4 * i.T + 2
    have unary : leafCount (UnaryNumber.mk i.n, UnaryNumber.mk i.T) ≤ 2 * i.T + 2 := by size [i.length]
    linarith [i.short, i.short']
  have all : Poly (Tape.shown told Inverted.T) told := ⟨.inp, short.via id .sz⟩
  unpack all with program inverse length time
  obtain ⟨s, C, builds⟩ := exists_onTwo words short time length length
    (U := fun i => inPlace i.F) fun ok =>
      have forth := stg_computeInto ok length length program time fun j => j.1.run
      have back := stg_computeInto (rev := True) ok length length inverse time fun j => j.1.back
      have erase := (QStg.through (stg_swap ok length length) back).adj
      forth.seq (erase.seq ((stg_swap ok length length).writes [] fun _ _ _ => rfl))
  exact ⟨s, C, fun d d' n T F length short short' run back =>
    ⟨builds ⟨d, d', n, T, F, length, short, short', run, back⟩, mat_inPlace F⟩⟩

end QL.Common
