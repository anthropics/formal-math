/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Given.Programs.Basic
public import QL.Close.Long.Hosted
public import QLStatement.Base.Tie.Circuit.Swaps
import QL.Given.Programs.Bridge
import QL.Quantum.Texts.Close.QPT
import QL.Quantum.Built.OneCircuit.Law
import QL.Quantum.Built.OneCircuit.Branch
import QL.Quantum.Texts.Jobs.Close
import QL.Prob.Uniform.Coins
public import QL.Quantum.Texts.Law

/-! # The formats `PolyOracleProgram`, `PolyQuantumProgram` and `QuantumTime` against the classes `FP`, `PPT` and `QPT`

A program that is told `u` and given `x`, and that has no oracle, does what the class does on the input `(1^u, x)`; in
`QuantumTime` there is no `u`. A program that may end without output is compared with a sampler of trees, since nothing
says that the trees that encode an object are recognized in polynomial time. -/

namespace QL

open Common Cryptography Function

/-! ## Outputs as trees -/

section
variable {γ : Type} [Enc γ] [Enc.Injective γ] {K : PMF γ}

/-- A law on trees that are read as objects with the law `K` is carried by the codes. -/
theorem exists_reading {ν : PMF (Option BinaryTree)} (read : ν.map (·.bind (partialInv enc)) = K.map some) :
    ∃ f : Option BinaryTree → γ, ν.map f = K ∧ ∀ o ∈ ν.support, o.getD .nil = enc (f o) := by
  obtain ⟨d, -⟩ := K.support_nonempty
  refine ⟨fun o => (o.bind (partialInv enc)).getD d, ?_, fun o ho => ?_⟩
  · calc _ = (ν.map (·.bind (partialInv enc))).map (·.getD d) := (PMF.map_comp ..).symm
      _ = K := by rw [read, PMF.map_comp]; exact PMF.map_id _
  · have possible : o.bind (partialInv enc) ∈ (K.map some).support := read ▸ (PMF.mem_support_map_iff ..).2 ⟨o, ho, rfl⟩
    obtain ⟨y, -, spelt⟩ := (PMF.mem_support_map_iff ..).1 possible
    obtain ⟨v, rfl, code⟩ := Option.bind_eq_some_iff.1 spelt.symm
    simp [code, decoded_iff.1 code]

/-- The trees of the objects are read as these objects. -/
theorem read_trees : (K.map fun y => some (enc y)).map (·.bind (partialInv enc)) = K.map some :=
  (PMF.map_comp ..).trans (congrArg K.map (funext fun _ => decoded_iff.2 rfl))

/-- A string is read as the tree of `y` iff it begins with a one and the string of `y`. -/
theorem real_reading (μ : PMF (List Bool)) (y : γ) :
    ((μ.map reading).map (·.bind (partialInv enc))).real (some y) = μ.prob {l | true :: bitsOf y <+: l} := by
  rw [PMF.real, map_decoded, ← PMF.real, ← PMF.pr_singleton, PMF.pr_map]
  simp only [Set.preimage, Set.mem_singleton_iff, reading_eq_some, bitsOf_enc]

end

variable {ι : Type} {u : ι → ℕ} {α β : ι → Type} [∀ i, Enc (α i)] [∀ i, Enc (β i)] [∀ i, Enc.Injective (β i)]
  {x : ∀ i, α i} {f : ∀ i, β i} {K : ∀ i, PMF (β i)} {μ : ∀ i, PMF (Option (β i))}

/-- The output is computed from the tree that encodes it. -/
theorem exists_poly_reading {ν : ι → PMF (Option BinaryTree)}
    (read : ∀ i, (ν i).map (·.bind (partialInv enc)) = (K i).map some) : ∃ g : ∀ i, Option BinaryTree → β i,
      Poly ((Ctx.given x).ext (fun _ => Option BinaryTree) fun i o => o ∈ (ν i).support) (fun p => g p.1 p.2.1) ∧
        ∀ i, (ν i).map (g i) = K i := by
  choose g law codes using fun i => exists_reading (read i)
  exact ⟨g, (Poly.var.option_getD (.const _)).of_enc fun p => codes _ _ p.2.2, law⟩

/-! ## Classical programs -/

/-- The interpreter runs the program; no oracle is there to answer. -/
theorem eff_of_returns {P : PolyOracleProgram} (h : ∀ i, P.Returns (u i) (x i) (· = μ i)) :
    ∃ ν : ι → PMF (Option BinaryTree), Eff (told u x) (fun _ => true) ν ∧ ∀ i,
      (ν i).map (·.bind (partialInv enc)) = μ i := by
  let mute : RandomFunction Unit fun _ => Unit := fun _ => .pure none
  have runs i : P.Runs (u i) (x i) mute.spec ⊤ ⊤ (· = μ i) := by
    refine ⟨(h i).halts, inferInstance, fun κ input given 𝒪 _ => ?_,
      (h i).output.mono (fun _ _ _ _ => nofun) fun _ => id⟩
    refine Tape.prob_eq_one_of_imp ((h i).calls κ input given 𝒪 fun _ _ => nofun) ?_
    rintro r ⟨_ | ⟨⟨⟩, _⟩, queries, -⟩
    exact ⟨[], List.forall₂_nil_right_iff.1 queries ▸ .nil, le_top, nofun⟩
  have party :
      Cryptography.Runs (told u x) (fun _ => shortAns fun _ => 0) fun i =>
        P.party BinaryTree (fun _ : Unit => Unit) (u i) (x i) :=
    P.runs_party poly_told.1 poly_told.2 .unit .val (.const 0)
  have trees : Eff (told u x) (fun _ => true) fun i => P.law BinaryTree (u i) (x i) mute :=
    .call (K := fun _ => mute) ⊤ (.of_runs party) (fun _ _ _ => trivial)
      (fun _ _ _ _ possible => PMF.eq_of_mem_support_pure possible ▸ nofun) (.pure .none)
  exact ⟨_, trees, fun i => (runs i).law_tree⟩

/-- A program with a coin, told `u i` and given `x i`, returns the law `μ i` (`none`: no output) iff this is the law of
what is read from a tree that is sampled from `(1^(u i), x i)` in probabilistic polynomial time. -/
public theorem returns_iff_ppt_trees {β : ι → Type} [∀ i, Enc (β i)] [∀ i, Enc.Injective (β i)]
    {μ : ∀ i, PMF (Option (β i))} :
    (∃ P : PolyOracleProgram, ∀ i, P.Returns (u i) (x i) (· = μ i)) ↔
    ∃ ν : ι → PMF (Option BinaryTree), PPT (fun i => (UnaryNumber.mk (u i), x i)) ν ∧
      ∀ i, (ν i).map (·.bind (partialInv enc)) = μ i := by
  refine ⟨fun ⟨_, h⟩ => (eff_of_returns h).imp fun _ h => ⟨h.1.ppt, h.2⟩, fun ⟨ν, sampled, read⟩ => ?_⟩
  obtain ⟨s, returns⟩ := (sampled.eff (ex := fun _ => true)).exists_returns (.un_const 0)
  have trees i : s.oalg.Returns (u i) (x i) (· = ν i) := returns i _ fun _ _ => PMF.eq_of_tv_le_zero
  refine ⟨s.oalg, fun i => { trees i with output κ input given 𝒪 obeys := ⟨_, rfl, fun y => ?_⟩ }⟩
  obtain ⟨_, rfl, prob⟩ := (trees i).output κ input given 𝒪 obeys
  simpa only [← read, map_decoded, Says, bitsOf_enc] using prob (enc y)

/-- If there is always an output: its law is sampled in probabilistic polynomial time. -/
public theorem returns_iff_ppt {β : ι → Type} [∀ i, Enc (β i)] [∀ i, Enc.Injective (β i)] {K : ∀ i, PMF (β i)} :
    (∃ P : PolyOracleProgram, ∀ i, P.Returns (u i) (x i) (· = (K i).map some)) ↔
      PPT (fun i => (UnaryNumber.mk (u i), x i)) K := by
  rw [returns_iff_ppt_trees]
  refine ⟨fun ⟨_, trees, read⟩ => ?_, fun h => ⟨_, (h.eff.map Poly.var.enc.some).ppt, fun _ => read_trees⟩⟩
  obtain ⟨g, computed, law⟩ := exists_poly_reading (x := fun i => (UnaryNumber.mk (u i), x i)) read
  exact ((trees.eff.map computed).congr law).ppt

/-- A program of the format `Runs` that has no oracle, told `u i` and given `x i`, returns an output of law `K i` iff
this law is sampled from `(1^(u i), x i)` in probabilistic polynomial time. -/
public theorem runs_iff_ppt {β : ι → Type} [∀ i, Enc (β i)] [∀ i, Enc.Injective (β i)] {K : ∀ i, PMF (β i)} :
    (∃ P : PolyOracleProgram, ∀ i, P.Runs (I := Empty) (O := fun _ => Unit) (u i) (x i) nofun nofun 0
      (· = (K i).map some)) ↔ PPT (fun i => (UnaryNumber.mk (u i), x i)) K := returns_iff_ppt

/-- A program without coin, told `u i` and given `x i`, returns `f i` iff `f i` is computed from `(1^(u i), x i)` in
polynomial time. -/
public theorem maps_iff_fp {β : ι → Type} [∀ i, Enc (β i)] [∀ i, Enc.Injective (β i)] {f : ∀ i, β i} :
    (∃ P : PolyOracleProgram, ∀ i, P.Maps (u i) (x i) (f i)) ↔ FP (fun i => (UnaryNumber.mk (u i), x i)) f := by
  refine ⟨fun ⟨_, h⟩ => ?_, fun h => ?_⟩
  · have sure : Eff (told u x) (fun _ => true) fun i => .pure (f i) :=
      (returns_iff_ppt.1 ⟨_, fun i => (h i).2.mono fun _ law => law.trans (PMF.pure_map ..).symm⟩).eff
    obtain ⟨ρ, g, tape, computed, law⟩ := sure.exists_tape
    have zeros : Poly (told u x) fun i => List.replicate (ρ i) false := by poly
    refine ((computed.feed .refl zeros fun _ => List.length_replicate.ge).congr fun i => ?_).fp
    have possible : g i (.replicate (ρ i) false) ∈ (PMF.pure (f i)).support :=
      law i _ le_rfl ▸ (PMF.mem_support_map_iff ..).2 ⟨_, mem_support_coins.2 List.length_replicate, rfl⟩
    exact PMF.eq_of_mem_support_pure possible
  · obtain ⟨s, maps⟩ := h.poly.exists_returns
    exact ⟨s.oalg, maps⟩

/-- The same without coin: it returns `f i` iff `f i` is computed from `(1^(u i), x i)` in polynomial time. -/
public theorem runs_iff_fp {β : ι → Type} [∀ i, Enc (β i)] [∀ i, Enc.Injective (β i)] {f : ∀ i, β i} :
    (∃ P : PolyOracleProgram, ∀ i, P.NoCoin (u i) (x i) ∧ P.Runs (I := Empty) (O := fun _ => Unit) (u i) (x i) nofun
      nofun 0 (· = .pure (some (f i)))) ↔ FP (fun i => (UnaryNumber.mk (u i), x i)) f := maps_iff_fp

/-! ## Quantum programs -/

/-- The time of a program that is told `u = 0` is polynomial in the length of the string. -/
public theorem Common.PolyQuantumProgram.time_le_pow {γ : Type} [Enc γ] (P : PolyQuantumProgram) (y : γ) :
    P.time (wordsOf y).length 0 ≤ (bitSize y + 2) ^ (7 * P.timeExponent) := by
  have words := length_wordsOf_le_bitSize y
  have constant : 2 ^ 6 ≤ (bitSize y + 2) ^ 6 := Nat.pow_le_pow_left (by omega) 6
  rw [pow_mul]
  exact Nat.pow_le_pow_left ((Nat.mul_le_mul_right (bitSize y + 2) constant).trans' (by omega)) _

/-- The circuit of Lemma 13.1 of paper 1 for the program is run on the input. Where the program ends in time, the law
is that of its output. -/
public theorem qker_of_haltsOn {Γ : Ctx} {α : Γ.ι → Type} [∀ i, Enc (α i)] {x : ∀ i, α i} {P : Crypto.Prog Empty Empty}
    {T m : Γ.ι → ℕ} (ok : (QCtx.of Γ).Ok) (ps : Γ.ι → List ℕ) (told : Poly Γ fun i => (ps i).map UnaryNumber.mk)
    (hx : Poly Γ x) (hT : PolyU Γ T) (hm : PolyU Γ m) :
    ∃ ν : Γ.ι → PMF (List Bool), QKer (.of Γ) (fun i => (ν i).map (reading (γ := BinaryTree))) ∧
      ∀ i, EndsWithin P (ps i) (wordsOf (x i)) (T i) → ∀ good : List Bool → Prop,
      (ν i).prob {l | good l} = outputWeight P (ps i) (T i) (wordsOf (x i))
        fun r : BitVec (m i) => good (.ofFn fun j : Fin (m i) => r.getLsbD j) := by
  obtain ⟨D, written, -, simulates⟩ := Deferred.oneCircuit (.const _ P)
  let C i := D ((ps i).map .mk, ⟨bitSize (x i)⟩, ⟨T i⟩, ⟨m i⟩)
  let input i : BitVec (bitSize (x i)) := .ofFnLE fun j => (bitsOf (x i))[j]
  have hC : Poly Γ C := written.call (told.mk (Poly.mk hx.bitsOf.un_length (Poly.mk hT hm)))
  have string : Poly Γ input := .bv_ofFnLE hx.bitsOf.un_length (hx.bitsOf.weaken.list_getElem_fin .var)
  have bits : Poly Γ fun i (j : Fin (C i).inputQubits) => (input i).getLsbD j :=
    .lam (.fin hC.circuit_a) (string.weaken.bv_getLsbD (.fin_val .var))
  exact ⟨_, (QKer.law (Q := .of Γ) ok hC (fun i => (simulates ..).1) bits).map (f := fun _ => reading)
    (.reading .val .var), fun i halts good => (PMF.pr_map ..).trans (simulates.pr_law (C := C i) rfl halts good)⟩

theorem qker_of_returns {P : PolyQuantumProgram} (h : ∀ i, P.Returns (u i) (x i) (· = μ i)) :
    ∃ ν : ι → PMF (Option BinaryTree), QKer (.of (told u x)) ν ∧ ∀ i, (ν i).map (·.bind (partialInv enc)) = μ i := by
  let κ i := (wordsOf (x i)).length
  have ⟨hu, hx⟩ := poly_told (u := u) (x := x)
  have hκ : PolyU (told u x) κ := hx.wordsOf.un_length
  have time : PolyU (told u x) fun i => P.time (κ i) (u i) :=
    ((((Poly.un_const 64).un_mul hκ).un_add hu).un_add (.un_const 2)).un_pow P.timeExponent
  have width : PolyU (told u x) fun i => P.width (κ i) (u i) :=
    (Poly.un_const 64).un_mul (((hκ.un_add hu).un_add (.un_const 2)).un_pow P.widthExponent)
  obtain ⟨ν, run, circuit⟩ := qker_of_haltsOn (P := P.prog) .given (fun i => [κ i, u i])
    (Poly.cons hκ (.cons hu .nil) :) hx time width
  refine ⟨_, run, fun i => PMF.ext_real_some fun y => ?_⟩
  obtain ⟨-, halts, _, rfl, law⟩ := h i _ _ (gives_wordsOf _)
  exact (real_reading ..).trans ((circuit i halts.endsWithin (true :: bitsOf y <+: ·)).trans (law y))

/-- A quantum program, told `u i` and given `x i`, returns the law `μ i` iff this is the law of what is read from a tree
that is put out in `QPT`: a circuit over the gates of the machine is written from `(1^(u i), x i)` in polynomial time
and run, and a classical computation follows. -/
public theorem returns_iff_qpt_trees {β : ι → Type} [∀ i, Enc (β i)] [∀ i, Enc.Injective (β i)]
    {μ : ∀ i, PMF (Option (β i))} :
    (∃ P : PolyQuantumProgram, ∀ i, P.Returns (u i) (x i) (· = μ i)) ↔
    ∃ ν : ι → PMF (Option BinaryTree), QPT (fun i => (UnaryNumber.mk (u i), x i)) ν ∧
      ∀ i, (ν i).map (·.bind (partialInv enc)) = μ i := by
  refine ⟨fun ⟨_, h⟩ => (qker_of_returns h).imp fun _ h => ⟨h.1.qpt, h.2⟩, fun ⟨ν, sampled, read⟩ => ?_⟩
  obtain ⟨J, out, hJ, wf, hout, law⟩ := sampled.qker.job PolyDec.val.option fun _ => dec_enc
  obtain ⟨s, runs⟩ := exists_behaves (.of_any (Feas.run hJ hout)) fun i => Job.asks_run (wf i)
  refine ⟨s.qalg, fun i κ input given => ?_⟩
  have trees : s.qalg.Returns (u i) (x i) (· = ν i) :=
    (runs i).1 _ fun _ below => below.eq fun _ => by rw [Job.wp_run, law]; simp
  obtain ⟨qubits, halts, _, rfl, prob⟩ := trees κ input given
  refine ⟨qubits, halts, _, rfl, fun y => ?_⟩
  simpa only [← read, map_decoded, Says, bitsOf_enc] using prob (enc y)

/-- If there is always an output: its law is sampled in this way. -/
public theorem returns_iff_qpt {β : ι → Type} [∀ i, Enc (β i)] [∀ i, Enc.Injective (β i)] {K : ∀ i, PMF (β i)} :
    (∃ P : PolyQuantumProgram, ∀ i, P.Returns (u i) (x i) (· = (K i).map some)) ↔
      QPT (fun i => (UnaryNumber.mk (u i), x i)) K := by
  rw [returns_iff_qpt_trees]
  refine ⟨fun ⟨_, trees, read⟩ => ?_, fun h => ⟨_, (h.qker.map Poly.var.enc.some).qpt, fun _ => read_trees⟩⟩
  obtain ⟨g, computed, law⟩ := exists_poly_reading (x := fun i => (UnaryNumber.mk (u i), x i)) read
  exact ((trees.qker.map computed).congr law).qpt

open Crypto Tape in
/-- What a program says when it halts fits into as many bits as its steps and its input can fill. -/
theorem HaltsOn.says_le {γ : Type} [Enc γ] {P : Prog Empty Empty} {ps input T m M} (halts : HaltsOn P ps input T)
    (wide : 128 * (T + input.length) ≤ M) (good : γ → Prop) :
    (outputWeight P ps T input fun r : BitVec m => ∃ y, good y ∧ Says r y) ≤
      outputWeight P ps T input fun r : BitVec M => ∃ y, good y ∧ Says r y := by
  rw [halts.outputWeight_eq_worth, halts.outputWeight_eq_worth, Prog.output, Prog.output, worth_map, worth_map]
  refine ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top (worth_le fun _ _ _ _ => by split <;> simp))
    (worth_mono fun _ l path _ => ?_)
  split
  next said =>
    obtain ⟨y, hy, spelt⟩ := said
    obtain ⟨cells, covered, few⟩ := Prog.exists_cells path
    have steps := (QL.haltsOn_iff.1 halts).path path
    have shows := shows_of_says spelt
    exact ge_of_eq (ite_eq_left ⟨y, hy, shows.says ((shows.bitSize_lt covered).trans_le (by omega))⟩)
  next => exact zero_le

/-- Quantum programs: a `good` output with probability `p i` within a polynomial bound in `QuantumTime` is the same in
`QPT`, where the tree of the output is sampled. -/
public theorem qtime_iff_qpt {β : ι → Type} [∀ i, Enc (β i)] [∀ i, Enc.Injective (β i)] {good : ∀ i, β i → Prop}
    {p : ι → ℝ} :
    (∃ P c, ∀ i, QuantumTime P (x i) ((bitSize (x i) + 2) ^ c : ℕ) (good i) (p i)) ↔
      ∃ ν : ι → PMF (Option BinaryTree), QPT x ν ∧ ∀ i, p i ≤ (ν i).prob {o | ∃ y, good i y ∧ o = some (enc y)} := by
  refine ⟨fun ⟨P, c, h⟩ => ?_, fun ⟨ν, sampled, success⟩ => ?_⟩
  · let κ i := (wordsOf (x i)).length
    let T i := (bitSize (x i) + 2) ^ c
    have hx := Poly.given (x := x)
    have hκ : PolyU (.given x) κ := hx.wordsOf.un_length
    have time : PolyU (.given x) T := (hx.bitsOf.un_length.un_add (.un_const 2)).un_pow c
    choose m _ N early halts success using h
    replace early i : N i ≤ T i := mod_cast early i
    obtain ⟨ν, run, circuit⟩ := qker_of_haltsOn (P := P) .given (fun i => [κ i])
      (Poly.cons hκ .nil :) hx time ((Poly.un_const 128).un_mul (time.un_add hκ))
    refine ⟨_, run.qpt, fun i => ?_⟩
    calc p i ≤ outputWeight P [κ i] (T i) (wordsOf (x i)) fun r : BitVec (m i) => ∃ y, good i y ∧ Says r y :=
          (halts i).outputWeight_eq (early i) _ ▸ success i
      _ ≤ outputWeight P [κ i] (T i) (wordsOf (x i)) fun r : BitVec (128 * (T i + κ i)) => ∃ y, good i y ∧ Says r y :=
          ((halts i).mono (early i)).says_le le_rfl _
      _ = (ν i).prob {l | ∃ y, good i y ∧ true :: bitsOf y <+: l} :=
          (circuit i ((halts i).mono (early i)).endsWithin fun l => ∃ y, good i y ∧ true :: bitsOf y <+: l).symm
      _ = _ := by simp only [PMF.pr_map, Set.preimage, Set.mem_ofPred_eq, reading_eq_some, bitsOf_enc]
  · have input : Poly (.given fun i => (UnaryNumber.mk 0, x i)) x :=
      Poly.snd (.given (x := fun i => (UnaryNumber.mk 0, x i)))
    obtain ⟨P, returns⟩ := (returns_iff_qpt_trees (β := β)).2
      ⟨ν, (sampled.qker.le .given input.le_given).qpt, fun _ => rfl⟩
    refine ⟨P.prog,
      7 * P.timeExponent,
      fun i => QuantumTime.mono (PolyQuantumProgram.Returns.qtime ((returns i).mono ?_) (gives_wordsOf _))
      (Nat.cast_le.2 (PolyQuantumProgram.time_le_pow P _)) (fun _ => id) le_rfl⟩
    rintro _ rfl
    rw [PMF.pr_map]
    refine (success i).trans (PMF.pr_mono _ ?_)
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨y, decoded_iff.2 rfl, hy⟩

/-- A step in front: a quantum program for the inputs `x' i` yields one for inputs `x i` from which `x' i` and the
number `u i` in the bound for the time are computed. -/
public theorem exists_qtime_front {α' β : ι → Type} [∀ i, Enc (α' i)] [∀ i, Enc (β i)] [∀ i, Enc.Injective (β i)]
    {x' : ∀ i, α' i} (P : Crypto.Prog Empty Empty) (c : ℕ) (front : Poly (told u x) x')
    (computed : Poly (untoldCtx u x) u) : ∃ (P' : Crypto.Prog Empty Empty) (c' : ℕ), ∀ i (good : β i → Prop) p,
      QuantumTime P (x' i) ((bitSize (x' i) + u i + 2) ^ c : ℕ) good p →
        QuantumTime P' (x i) ((bitSize (x i) + u i + 2) ^ c' : ℕ) good p := by
  let κ i := (wordsOf (x' i)).length
  let T i := (bitSize (x' i) + u i + 2) ^ c
  let ι' := {i // HaltsOn P [κ i] (wordsOf (x' i)) (T i)}
  have less : (told (fun j : ι' => u j) fun j => x j).Le (told u x) (·.1) := Poly.le_given .given
  have hκ : PolyU (told u x) κ := front.wordsOf.un_length
  have time : PolyU (told u x) T := ((front.bitsOf.un_length.un_add poly_told.1).un_add (.un_const 2)).un_pow c
  obtain ⟨ν, run, circuit⟩ := qker_of_haltsOn (P := P) .given (fun j : ι' => [κ j]) (Poly.cons (hκ.le less) .nil :)
    (front.le less) (time.le less) (((Poly.un_const 128).un_mul (time.un_add hκ)).le less)
  obtain ⟨Q, returns⟩ := (returns_iff_qpt_trees (β := fun j : ι' => β j)).2 ⟨_, run.qpt, fun _ => rfl⟩
  obtain ⟨g, finds⟩ := (exists_ticker computed).exists
  refine ⟨(Q.after g).prog, 7 * (Q.after g).timeExponent, fun i good p ⟨m, _, N, early, halts, success⟩ => ?_⟩
  replace early : N ≤ T i := mod_cast early
  suffices good_out : Q.Returns (u i) (x i) fun μ : PMF (Option (β i)) => p ≤ μ.prob {o | ∃ y ∈ o, good y} from
    qtime_of_untold (Q.untold_after g) (good_out.after (finds i))
  refine (returns ⟨i, halts.mono early⟩).mono ?_
  rintro _ rfl
  rw [PMF.pr_map, PMF.pr_map]
  calc p ≤ outputWeight P [κ i] (T i) (wordsOf (x' i)) fun r : BitVec m => ∃ y, good y ∧ Says r y :=
        halts.outputWeight_eq early _ ▸ success
    _ ≤ outputWeight P [κ i] (T i) (wordsOf (x' i)) fun r : BitVec (128 * (T i + κ i)) => ∃ y, good y ∧ Says r y :=
        (halts.mono early).says_le le_rfl _
    _ = (ν ⟨i, halts.mono early⟩).prob {l | ∃ y, good y ∧ true :: bitsOf y <+: l} :=
        (circuit ⟨i, halts.mono early⟩ (halts.mono early).endsWithin fun l => ∃ y, good y ∧ true :: bitsOf y <+: l).symm
    _ ≤ _ := PMF.pr_mono _ fun l ⟨y, hy, spelt⟩ => by
      have read : reading l = some (enc y) := reading_eq_some.2 (by rwa [bitsOf_enc])
      exact ⟨y, by rw [read]; exact decoded_iff.2 rfl, hy⟩

/-- CONSISTENCY of the codes: the three ways in which statements write a number in unary give the same tree. -/
public theorem Consistency.unary_spellings (n : ℕ) :
    enc (unary n) = enc (UnaryNumber.mk n) ∧ enc (List.replicate n false) = enc (UnaryNumber.mk n) :=
  ⟨enc_unary n, enc_replicate_false n⟩

end QL
