/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P03.Side.PaperTwo
import QL.Quantum.Texts.Calls.Obeys
import QL.Prob.Test.Solvers
public import QL.P02.PartThree.ThroughSis
import QL.P03.Composition.Basic
import QL.P03.Composition.NearLinear
public import QL.P03.Linear.Script
import QL.Given.Interp.Coin
import QL.Close.Memory.Plug
import QL.Run.Long.Rules.Trees
import QL.Close.Short.ToPoly

/-! # Paper 2, Section 18.3: the reduction through SIS for an algorithm that is given as a program -/

public section

namespace QL.P02

open Common End Crypto Tape
open P03 (Acted callSig shownWith)

/-- The parameters and the basis. -/
private structure AfterIn (β : Type) : Type where
  a : β
  n : ℕ
  B : RatMatrix n n

/-- The host that computes with its guest by `s.2` and hands the result over to `P` by `s.1`. -/
@[expose] def forwarder (s : Tape.Source × Tape.Source) (C : ℕ) (P : PolyQuantumProgram) : Forwarder :=
  (fun M => s.1.onQ (s.2.detWith M) P, C * (P.timeExponent + P.widthExponent + 1))

theorem plugged_forwarder {s C P} : Plugged (forwarder s C P).1 := by
  simpa only [forwarder] using s.1.plugged_onQ s.2 P

section
variable {G β : Type} [Gates G] [Enc G] [Enc β]

/-- The host `J` runs `M` and hands the circuit `V` over to `P`. -/
@[expose] def Hands (v : β → ℕ) (J : Forwarder) (P : PolyQuantumProgram) (M : Prog Empty Empty) (κ u T : ℕ)
    (V : Common.QuantumCircuit G) :
    Prop :=
  ∀ (a : β) n (B : RatMatrix n n) (good : QVec n → Prop) p,
    let x := (alone G κ u T, a, B)
    let y := ((unary (v a), a, V), B)
    (P.Returns 0 y fun μ => p ≤ μ.prob {o | ∃ y ∈ o, good y}) → QuantumTime (J.1 M) x (J.time M x (v a)) good p ∧
      ∃ room, HandsOver (J.1 M) x P y (QVec n)
        (shownWith M (.ask (S := callSig _ G) (.inr (alone G κ u T, room))) · (some V))

variable [Enc.Injective G] {M : Prog Empty Empty} {c κ u T : ℕ} {V : Common.QuantumCircuit G}
  (run : let N : ℕ := (κ + u + T + 2) ^ c; DeterministicTime M (alone G κ u T) N (· = V))
include run

/-- One program runs `M` and hands the circuit over; it depends on the exponent `c` and on `v` only. -/
private theorem exists_after [Enc.Injective β] {v : β → ℕ} (hv : Poly (.given fun a : β => a) v) :
    ∃ᵈ (s : Tape.Source × Tape.Source) (C : ℕ), ∀ P : PolyQuantumProgram, Hands v (forwarder s C P) P M κ u T V := by
  let start := alone G κ u T
  let x (i : AfterIn β) := (start, i.a, i.B)
  let time := (κ + u + T + 2) ^ c
  let room := 2 * (time + (wordsOf start).length) + 1
  let g : P03.Given G (List Unit × List Unit × List Unit × Unit × List Unit × List Unit × Common.QuantumCircuit G) :=
    { F _ := V, ok q := q = (start, ⟨room⟩), w _ := time }
  have fits : bitSize V < 64 * room := by
    obtain ⟨_, ⟨same, short⟩, -⟩ := DeterministicTime.exists_output (TimeWithOracles.bitSize_le run)
    rw [min_self, same] at short
    have short' : bitSize V ≤ 128 * (time + (wordsOf start).length) := mod_cast short
    omega
  have spec : g.Spec M := by
    rintro _ rfl
    exact run.mono le_rfl le_rfl fun _ e => ⟨e, e ▸ fits⟩
  let Γ := shown x fun i => leafCount (x i) + v i.a
  have input : Poly Γ x := ⟨.inp, PBd.sz.of_le fun _ => le_self_add⟩
  have bound : PolyU Γ fun i => v i.a :=
    .of_bd (hv.le input.snd.fst.le_given) (PBd.sz.of_le fun _ => le_add_self)
  have hκ : PolyU Γ fun _ => κ := .of_unary input.fst.fst
  have hu : PolyU Γ fun _ => u := .of_unary input.fst.snd.fst
  have hT : PolyU Γ fun _ => T := .of_unary input.fst.snd.snd.fst
  have time_poly : PolyU Γ fun _ => time := (((hκ.un_add hu).un_add hT).un_add (.un_const 2)).un_pow c
  have room_poly : PolyU Γ fun _ => room :=
    ((Poly.un_const 2).un_mul (time_poly.un_add input.fst.wordsOf.un_length)).un_succ
  have size : PBd Γ fun _ => leafCount V :=
    ((PBd.const 64).mul room_poly.bd).of_le fun _ => (leafCount_le_length_bitsOf _).trans fits.le
  have called : Acted g Γ (fun _ => []) (fun _ => 0) (α := fun _ => Common.QuantumCircuit G)
      (fun _ => .ask (S := callSig _ G) (.inr (start, ⟨room⟩))) fun _ => V :=
    .call (g := g) (.small (input.fst.mk room_poly)) (fun _ => rfl) (.of_bd size) (.of_bd time_poly.bd)
  obtain ⟨s, C, hands⟩ := called.exists_qtime (δ := fun i => QVec i.n) (PBd.sz.of_le fun _ => le_self_add)
    (input.un_leafCount.un_add bound) spec (z := fun i V => ((unary (v i.a), i.a, V), i.B))
    (fun _ _ _ e => congrArg (·.1.2.2) e) fun size h =>
      ((Poly.unary (.of_le (hv.le h.fst.snd.fst.le_given) size fun _ => le_add_self)).mk
        (h.fst.snd.fst.mk h.snd)).mk h.fst.snd.snd
  refine ⟨s, C, fun P a n B good p returns => ?_⟩
  obtain ⟨time, handsOver⟩ := hands P ⟨a, n, B⟩ good p returns
  simp only [forwarder]
  refine ⟨time.mono (Nat.cast_le.2 ?_) (fun _ => id) le_rfl, _, handsOver⟩
  exact Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.add_le_add_right (leafCount_le_length_bitsOf _) _) 2) _

theorem exists_afterSolver :
    ∃ᵈ (s : Tape.Source × Tape.Source) (C : ℕ), ∀ P : PolyQuantumProgram,
      Hands solverBound (forwarder s C P) P M κ u T V :=
  exists_after run
    ((of_input (u := fun a => a.2.1 + a.2.2.2.1 + ⌈1 / a.2.2.2.2.2⌉₊) fun _ => by poly).congr fun _ => rfl)

theorem exists_afterTest :
    ∃ᵈ (s : Tape.Source × Tape.Source) (C : ℕ), ∀ P : PolyQuantumProgram,
      Hands testBound (forwarder s C P) P M κ u T V :=
  exists_after run ((of_input (u := fun a => a.2.1 + a.2.2.1 + ⌈1 / a.2.2.2.2.2⌉₊) fun _ => by poly).congr fun _ => rfl)

end

/-- CONSISTENCY: a function that is computed in polynomial time is an algorithm as in `ThroughProgram`. -/
theorem exists_answers {kit : Kit} {𝒢 : GateSet} (fits : kit.Fits 𝒢) {I O : Type} [Enc I] [Enc O] [Enc.Injective O]
    [Finite I] {f : I → O} (hf : Poly (told (fun _ => 0) fun x : I => x) f) :
    ∃ A κ, End.Answers 𝒢.Gate A κ 0 0 (fun x => .pure (some (f x)) : RandomFunction I fun _ => O) := by
  obtain ⟨_, equipped⟩ := fits.equipped
  let callsAndGates := HMode.plain.gates 𝒢.Gate
  let withoutT := Phase.none
  have fast := HFast.pure (a := fun _ => 0) (o := fun _ => 0) hf.some
  obtain ⟨s, e, runs⟩ := fast.exists_caller 𝒢.Gate (E := Letters.env 𝒢.Gate)
  obtain ⟨κ, short⟩ := Finite.exists_le fun x : I => (bitsOf x).length
  refine ⟨s.oalg, κ, fun x => ⟨(short x).trans (by omega), ?_⟩⟩
  simpa only [zero_mul] using ((runs x (QuantumCircuit.empty 𝒢.Gate) ⟨nofun, .nil⟩ rfl rfl).1 _ fun μ below =>
    (fast.dist_of_below below).unique (.pure _)).calling

/-- Fact 19.2 without calls. -/
private theorem exists_unfolded {kit : Kit} {𝒢 : GateSet} (fits : kit.Fits 𝒢) {A M M' c e}
    (composition : P03.Composition 𝒢 A M M' c e) : ∃ U : ℕ → ℕ → ℕ → Common.QuantumCircuit 𝒢.Gate, ∀ κ u T,
      let N : ℕ := (κ + u + T + 2) ^ (2 * c)
      DeterministicTime M (alone 𝒢.Gate κ u T) N (· = U κ u T) ∧
        ∀ {I O : Type} [Enc I] [Enc O] [Enc.Injective O] (𝒪 : RandomFunction I fun _ => O),
          End.Answers 𝒢.Gate A κ u T 𝒪 → End.Unfolds A κ u 𝒪 (U κ u T) := by
  obtain ⟨_, equipped⟩ := fits.equipped
  obtain ⟨_, _, -, composition⟩ := composition
  have wf : (QuantumCircuit.empty 𝒢.Gate).WellFormed := ⟨nofun, .nil⟩
  choose U good run using fun κ u T => (composition κ u T 0 0 () _ wf (Nat.zero_le _) trivial).2.2.exists_output
  refine ⟨U, fun κ u T => ⟨?_, fun {I O} _ _ _ 𝒪 answers => ?_⟩⟩
  · have time : (κ + u + T + 2) ^ c * (0 + 1) * (Nat.log2 0 + 2) ^ c ≤ (κ + u + T + 2) ^ (2 * c) := by
      rw [zero_add, mul_one, two_mul, pow_add]
      gcongr
      simp
    exact (run κ u T).mono (Nat.cast_le.2 time) (Nat.cast_le.2 time) fun _ => id
  have calls (x) : P03.CallsTo A u T (QuantumCircuit.empty 𝒢.Gate) x (𝒪 x) := ⟨⊤, _, fun _ _ => rfl, (answers x).2⟩
  obtain ⟨wfU, -, input, -, ⟨_, -, copied⟩, -, ⟨t, fixed, builds, generates⟩, law⟩ := good κ u T
  refine ⟨wfU, ⟨_, _, copied, t, fixed, builds, fun α _ x _ ⟨y, same⟩ => ?_⟩, fun x s => ?_⟩
  · simpa only [P03.Generates, bitsOf_eq, same] using! generates I y (answers y).1 ⟨O, _, _, calls y⟩
  · rw [← law _ _ x (answers x).1 _ (calls x), QuantumCircuit.solver, QuantumCircuit.asOracle,
      ite_eq_left (input ▸ (answers x).1)]
    exact P03.map_reading_apply ..

/-- No assumption. Section 18.3: Fact 19.2 without calls gives a circuit, to which the reduction through SIS applies. -/
theorem exists_throughProgram (kit : Kit) (𝒢 : GateSet) (fits : kit.Fits 𝒢) (A : PolyOracleProgram) :
    ∃ᵈ (M : Tape.Source) (s : MadeTwo) (s' : MadeTwo) (d : ℕ), ∀ J J',
      HostsFor 𝒢.Gate solverBound J s.2.qalg d → HostsFor 𝒢.Gate testBound J' s'.2.qalg d →
        ThroughProgram 𝒢.Gate A M.det J J' s.forms s'.forms s.2.qalg s'.2.qalg cThrough d := by
  obtain ⟨letters, equipped⟩ := fits.equipped
  obtain ⟨M, _, c, _, composition⟩ := P03.exists_composition kit 𝒢 fits A
  obtain ⟨s, s', both⟩ := exists_throughBoth kit 𝒢 fits
  have ⟨_, _, _, _, _, _, _, through⟩ := both
  obtain ⟨U, hU⟩ := exists_unfolded fits composition
  refine ⟨M, s, s', 2 * c, fun J J' solver test => ⟨both.throughSis, solver, test,
    ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, fun n m q _ α2 δ κ u T numbers pos =>
      ⟨fun p 𝒪 answers finds => ?_, fun 𝒪 answers adv => ?_⟩⟩⟩
  all_goals
    refine (hU κ u T).1.mono le_rfl le_rfl ?_
    rintro _ rfl
    have unfolds := (hU κ u T).2 𝒪 answers
  · have solves := (through n m q α2 δ _ numbers pos unfolds.wf).1 p
      (by simpa only [RandomFunction.finds_eq_ex, PMF.real, PMF.bind_apply, unfolds.law] using finds)
    exact ⟨unfolds, solves.1, solves.2, fun large B hB =>
      (solver.2 _ κ u T _ (hU κ u T).1 (n, m, q, p, α2, δ) n B _ _ (solves.2 large B hB).1).1⟩
  · have solves := (through n m q α2 δ _ numbers pos unfolds.wf).2 true
      (by simpa only [Bool.cond_true, RandomFunction.signedAdvantage, RandomFunction.accepts_eq_ex, PMF.real,
        unfolds.law] using adv)
    exact ⟨unfolds, solves.1, solves.2, fun large B hB =>
      (test.2 _ κ u T _ (hU κ u T).1 (n, m, q, true, α2, δ) n B _ _ (solves.2 large B hB).1).1⟩

end QL.P02
