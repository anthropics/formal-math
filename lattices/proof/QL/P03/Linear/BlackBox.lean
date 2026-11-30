/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.P03.Linear.Notions
import QL.P03.Composition.Basic
import QL.Given.Programs.Stepwise
import QL.Text.Alg.Law.Chance
import QL.Quantum.Built.Universal.Composition.Unit
public import QL.Close.Long.Basic
public import QL.Quantum.Texts.Gates.Kit
public import QLStatement.P03.Solvers
public import QLStatement.P03.Text.Two.Better
public import QLStatement.P03.Text.Two.BlackBox
import QL.Close.Short.ToPoly
public import QL.Given.Interp.Proc
import QL.Num.Logs.Basic
import QL.Algo.Lattice.Data.Size

/-! # Paper 3, the first remark after Definition 21.1, for arbitrary programs

The program is interpreted, and its states are recorded; queries and answers are handled as strings. -/

public section

namespace QL.P03

open QL.Common Alg Real

variable {G : Type} [Gates G] [Gates.Matrices G]

/-! ## Problems and oracles for strings -/

/-- The law `ν` of a string is the law `μ` of the object that it encodes. -/
private def Encodes {γ : Type} [Enc γ] (ν : PMF (Option BinaryTree)) (μ : PMF (Option γ)) : Prop :=
  ∀ y, ν (some (enc y)) = μ (some y)

private theorem Encodes.pr {γ : Type} [Enc γ] [Enc.Injective γ] {μ : PMF (Option γ)} {ν} (h : Encodes ν μ)
    (S : γ → Prop) :
    ν.prob {o | ∃ w ∈ o, ∃ y, S y ∧ enc y = w} = μ.prob {o | ∃ y ∈ o, S y} := by
  obtain rfl : μ = ν.map (·.bind (Function.partialInv enc)) :=
    PMF.ext_some fun y => (h y).symm.trans (map_decoded ..).symm
  rw [PMF.pr_map]
  refine congrArg _ (Set.ext ?_)
  rintro (_ | w) <;> simp [decoded_iff, and_comm, eq_comm (b := enc _)]

private theorem size_enc {α : Type} [Enc α] (x : α) : bitSize (enc x) = bitSize x := by
  simp only [bitSize, bitsOf_eq, enc_val]

section
variable {I : Type} {O : I → Type} [Enc I] [∀ x, Enc (O x)] [∀ x, Enc.Injective (O x)]

private theorem orc_apply (V : QuantumCircuit G) (x : I) (y : O x) :
    (V.solver : RandomFunction I O) x (some y) =
      if bitSize x ≤ V.inputQubits then spells (V.law fun k => (bitsOf x).getD k false) y else 0 := by
  unfold QuantumCircuit.solver QuantumCircuit.asOracle
  split
  exacts [map_reading_apply .., by simp]

variable (O) in
/-- An oracle for strings as an oracle for objects. -/
private noncomputable def cook (𝒪 : RandomFunction BinaryTree fun _ => BinaryTree) : RandomFunction I O := fun x =>
  (𝒪 (enc x)).map (·.bind (Function.partialInv enc))

/-- The problem for strings. -/
private def raw (A : Search I O) : Search BinaryTree fun _ => BinaryTree where
  IsInstance v := ∃ x, A.IsInstance x ∧ enc x = v
  IsSolution v w := ∀ x, enc x = v → ∃ y, A.IsSolution x y ∧ enc y = w

/-- A circuit is run on an object and on the string that encodes it. -/
private theorem encodes_orc (V : QuantumCircuit G) (x : I) :
    Encodes ((V.solver : RandomFunction BinaryTree fun _ => BinaryTree) (enc x))
    ((V.solver : RandomFunction I O) x) := fun y => by
  simp only [orc_apply, spells, bitSize, bitsOf_eq, enc_val]

/-- The problem whose solutions are strings. -/
private def rawOut (A : Search I O) : Search I fun _ => BinaryTree :=
  ⟨A.IsInstance, fun x w => ∃ y, A.IsSolution x y ∧ enc y = w⟩

private theorem ImplementsSolver.of_rawOut {A : Search I O} {V : QuantumCircuit G} {b}
    (h : ImplementsSolver V (rawOut A) b) :
    ImplementsSolver V A b := by
  refine ⟨h.1, h.2.1, fun x hx small => (h.2.2 x hx small).trans_eq (Encodes.pr (fun y => ?_) _)⟩
  simp only [orc_apply, spells, bitSize, bitsOf_eq, enc_val]

omit [Enc I] in
/-- The queries, the answers and the output of a program may be read as strings. -/
private theorem wins_law {α J : Type} {O' : J → Type} [Enc α] [Enc J] [∀ q, Enc (O' q)] [∀ q, Enc.Injective (O' q)]
    {A : Search I O} {R : PolyOracleProgram} {u x} {a : α} {p : ℝ} {𝒪 : RandomFunction BinaryTree fun _ => BinaryTree}
    (h : R.Runs u a (cook O' 𝒪).spec ⊤ ⊤ fun μ => p ≤ A.wins x μ) : p ≤ (rawOut A).wins x (R.law BinaryTree u a 𝒪) :=
  (h.onTrees (L' := 𝒪.spec) (fun _ => enc) (fun _ _ => rfl) fun _ _ e => ⟨_, rfl, e ▸ map_decoded _⟩).law_tree.trans_eq
    (Encodes.pr (fun _ => (map_decoded ..).symm) _).symm

variable [Enc.Injective I] {A : Search I O}

omit [∀ x, Enc.Injective (O x)] in
private theorem raw_sol {x : I} {w} : (raw A).IsSolution (enc x) w ↔ ∃ y, A.IsSolution x y ∧ enc y = w :=
  ⟨fun h => h x rfl, fun h _ e => Enc.Injective.inj e ▸ h⟩

private theorem wins_raw {x : I} {μ ν} (h : Encodes ν μ) : (raw A).wins (enc x) ν = A.wins x μ := by
  simp only [Search.wins, raw_sol, h.pr]

private theorem ImplementsSolver.raw {V : QuantumCircuit G} {b} (h : ImplementsSolver V A b) :
    ImplementsSolver V (raw A) b := by
  refine ⟨h.1, h.2.1, ?_⟩
  rintro _ ⟨x, hx, rfl⟩ small
  rw [wins_raw (encodes_orc V x)]
  exact h.2.2 x hx (size_enc x ▸ small)

end

private theorem Narrow.raw {Γ : Ctx} {I : Γ.ι → Type} {O : ∀ i, I i → Type} [∀ i, Enc (I i)] [∀ i, Enc.Injective (I i)]
    [∀ i x, Enc (O i x)] {A : ∀ i, Search (I i) (O i)} {s o} (h : Narrow Γ A s o) :
    Narrow Γ (fun i => raw (A i)) s o := by
  refine ⟨h.ins, h.outs, ?_⟩
  rintro i _ _ ⟨q, hq, rfl⟩ small hy
  obtain ⟨y, sol, rfl⟩ := raw_sol.1 hy
  rw [size_enc] at small ⊢
  exact h.fit i q y hq small sol

/-! ## The text of a program with an oracle -/

section
open Cryptography ProgramTable Crypto
open scoped ENNReal

/-- The oracle `𝒪`, which notes the queries and the answers as words. -/
private noncomputable def noting (W : ℕ) (𝒪 : RandomFunction BinaryTree fun _ => BinaryTree) (q : BinaryTree)
    (l : Log W) : PMF (Option BinaryTree × Log W) :=
  (𝒪 q).map fun a => (a, (word W (bitsOf q), writeAns W a) :: l)

variable {α : Type} {W n : ℕ} {bd : BinaryTree → ℕ} {u : Process (askSig BinaryTree fun _ => BinaryTree) α}
  (h : u.Fair ⊤ n)

private theorem asked_of_shown {t : Alg (Ask BinaryTree fun _ => BinaryTree) α} {l y}
    (shown : t.Shown (queries bd) l y) :
    ∀ q ∈ l, t.Asked (askAns bd) (.inr q) := by
  refine shown.forall_mem (ans := askAns bd) ?_ ?_ (by rintro _ _ _ rfl; exact nofun)
  · rintro (_ | _) _ _ call
    exacts [trivial, fun v hv => (call.resolve_left (nomatch ·.2)).2 v (congrArg _ hv)]
  · rintro (_ | _) asked _ _ call
    · exact call ▸ nofun
    · obtain ⟨rfl, -⟩ | ⟨rfl, -⟩ := call
      exacts [nofun, List.forall_mem_singleton.2 asked]

include h in
private theorem dist_onWords (𝒪 : RandomFunction BinaryTree fun _ => BinaryTree) : (onWords (writeAns W) u.text).Dist
    (.one (S := Ask BinaryTree fun _ => BinaryTree) (besideBits 𝒪)) ((u.run (noting W 𝒪) []).map some) := by
  unfold onWords
  generalize ([] : Log W) = l
  induction h generalizing l with
  | ret => exact (Law.pure _).congr (PMF.pure_map ..).symm
  | coin _ ih =>
    rw [Process.text_draw, Process.run_draw, ← Process.map_flip, PMF.bind_map, PMF.map_bind]
    exact fun F => ((Law.ask (S := Ask BinaryTree fun _ => BinaryTree) (q := .inl 1) rfl).bind fun ω _ => ih (ω 0) l) F
  | @ask _ q _ _ ih =>
    rw [Process.run_ask, noting, PMF.bind_map, PMF.map_bind]
    exact fun F => ((Law.ask (S := Ask BinaryTree fun _ => BinaryTree) (q := .inr q) rfl).bind fun a _ =>
      ih a trivial ((word W (bitsOf q), writeAns W a) :: l)) F

/-- The text of a program replicates it. -/
private theorem replicates_stepwise [Enc α] {P : PolyOracleProgram} {x : α} {s : ℕ} (halts : P.Halts 0 x)
    (short : ∀ q, (P.stepwise BinaryTree (fun _ => BinaryTree) 0 x).Asked (askAns bd) (.inr q) → bitSize q ≤ s) :
    Replicates P x bd s (P.stepwise BinaryTree (fun _ => BinaryTree) 0 x) := by
  classical
  let W := P.wide 0 x
  obtain ⟨_, fair⟩ : ∃ n, (P.onWords (fun _ : BinaryTree => BinaryTree) 0 x).Fair ⊤ n :=
    exists_fair_withCoin (fun _ => ⟨1, .ask fun _ _ => .ret⟩) _
  have party : (P.party BinaryTree (fun _ => BinaryTree) 0 x).Fair ⊤ _ := fair.bind (m := 0) fun _ _ => .ret
  refine ⟨PolyOracleProgram.runAs_stepwise halts, fun l y shown q hq => short q (asked_of_shown shown q hq), fun 𝒪 =>
    ⟨fun q => (𝒪 (readQuery q)).map (writeAns W), fun _ _ hq => hq.read ▸ rfl, fun E => ?_⟩⟩
  let seen (log : Log W) : Log W := log.map fun e => (word W (bitsOf (readQuery e.1 : BinaryTree)), e.2)
  have answers (t : Transcript (oracleAndCoin W)) (q) :
      (askWord (fun _ : BinaryTree => BinaryTree) q).run (noting W 𝒪) (seen t.base.log) =
      ((𝒪 (readQuery q)).map (writeAns W)).map fun a => (a, seen ((q, a) :: t.base.log)) := by
    same_draws [askWord, Process.run_bind, Process.run_query (S := askSig BinaryTree fun _ => BinaryTree), noting]
  have same {log : Log W} (asked : QueriesIn (I := BinaryTree) ⊤ log) : seen log = log := by
    obtain ⟨l, asked, -⟩ := asked
    induction asked with
    | nil => rfl
    | cons hq _ ih => exact congrArg₂ _ (Prod.ext ((congrArg (word W <| bitsOf ·) hq.read).trans hq.2.symm) rfl) ih
  have plain :=
    PolyOracleProgram.party_journal (γ := BinaryTree) (O := fun _ : BinaryTree => BinaryTree) (P := P) (u := 0)
      (x := x) ▸
    dist_onWords (W := P.width (wordsOf x).length 0) party 𝒪
  have law : (onWords (writeAns _) (P.stepwise BinaryTree (fun _ => BinaryTree) 0 x)).Dist _ _ := fun F =>
    (Process.wp_hosted_noting (Laws.good_top ..) ..).trans (plain F)
  rw [law.chance, PolyOracleProgram.party_journal, PMF.pr_map, PMF.prob]
  refine ENNReal.toReal_mono (PMF.toOuterMeasure_ne_top _ _) ((OracleLaw.mean_mono fun r => ?_).trans
    ((kernel_mean_le (κ := fun _ q => (𝒪 (readQuery q)).map (writeAns W)) (φ := seen) answers
      fun r l => if E l (said r) then 1 else 0).trans ?_))
  · split
    next event => exact ge_of_eq (ite_eq_left ((same event.1).symm ▸ event.2))
    next => exact zero_le
  · rw [PolyOracleProgram.party, Process.run_bind, PMF.toOuterMeasure_bind_apply]
    refine ENNReal.tsum_le_tsum fun ⟨o, l⟩ => mul_le_mul_right ?_ _
    obtain _ | r := o
    · exact zero_le
    · have read : E l (said r) = E l (readOut (bitList r)) := congrArg _ (readOut_eq _).symm
      refine le_of_eq_of_le (if_congr ?_ rfl rfl) (PMF.toOuterMeasure_pure_apply ..).ge
      exact ⟨fun event => ⟨_, rfl, read.mp event⟩, fun ⟨_, rfl, event⟩ => read.mpr event⟩

end

/-! ## The instances on which the solver is needed -/

section
variable {ι : Type} [Enc ι] {I I' : ι → Type} {O : ∀ i, I i → Type} {O' : ∀ i, I' i → Type} [∀ i, Enc (I i)]
  {dom : ι → Prop} {P : ∀ i, Search (I i) (O i)} {P' : ∀ i, Search (I' i) (O' i)}

variable (P P') in
/-- The solver is needed only if there is an instance of size at most `b`. -/
private def needed (z : Sized dom) : Search (I' z.i) (O' z.i) where
  IsInstance q := (∃ x, (P z.i).IsInstance x ∧ bitSize x ≤ z.b) ∧ (P' z.i).IsInstance q
  IsSolution := (P' z.i).IsSolution

private theorem needed_sub {z : Sized dom} : (needed P P' z).Sub (P' z.i) := fun _ h => ⟨h.2, fun _ h => h⟩

private theorem size_pair {z : Sized dom} {x : I z.i} (h : bitSize x ≤ z.b) : bitSize (z.i, x) ≤ 2 * z.b + 1 := by
  have := z.le
  rw [bitSize_pair]
  omega

variable [∀ i, Enc (I' i)] [∀ i x, Enc (O' i x)]

variable (dom P P') in
/-- The instances of `P'` have solutions, and these have polynomial size. -/
structure Tame : Prop where
  total : ∀ i q, dom i → (P' i).IsInstance q → ∃ y, (P' i).IsSolution q y
  short : ∃ d, ShortBy dom P P' d

private theorem ShortBy.narrow {d : ℕ} (short : ShortBy dom P P' d) {s} (hs : PolyU (.of (Sized dom)) s) :
    Narrow (.of (Sized dom)) (needed P P') s fun z => (2 * z.b + 1 + s z + 2) ^ d := by
  refine ⟨hs, by poly [polyU_bound], ?_⟩
  rintro z q y ⟨⟨x, hx, small⟩, hq⟩ small' hy
  calc bitSize y < (bitSize (z.i, x) + bitSize q + 2) ^ d := short _ x q y z.mem hx hq hy
    _ ≤ (2 * z.b + 1 + s z + 2) ^ d := by gcongr; exact size_pair small

end

/-! ## The two kinds of programs -/

/-- Only the code of the input matters. -/
private theorem Generates.of_enc {G : Type} [Gates G] [Enc G] {R : PolyOracleProgram} {α β : Type} [Enc α] [Enc β]
    {x : α} {y : β} {L} {κ u : ℕ} {t : (Fin (64 * κ) → Bool) → _}
    (h : Generates (G := G) L R κ u x (t fun k => (bitsOf x).getD k false)) (same : enc y = enc x) :
    Generates L R κ u y (t fun k => (bitsOf y).getD k false) := by
  simpa only [Generates, bitsOf_eq, same] using h

variable [Gates.Lawful G] [Enc G] [Gates.Kitted G]
  {ι : Type} [Enc ι] {I I' : ι → Type} {O : ∀ i, I i → Type} {O' : ∀ i, I' i → Type} [∀ i, Enc (I i)]
  [∀ i, Enc.Injective (I i)] [∀ i x, Enc (O i x)] [∀ i x, Enc.Injective (O i x)]

/-- On the string `v x`, the circuit `V` writes a solution for `x`. -/
private structure SolvesOnWord {I : Type} {O : I → Type} [Enc I] [∀ x, Enc (O x)] (A : Search I O) (v : I → BinaryTree)
    (a o b : ℕ) (V : QuantumCircuit G) : Prop where
  ins : V.inputQubits = a
  outs : V.outputQubits = o
  wf : V.WellFormed
  wins : ∀ x, A.IsInstance x → bitSize x ≤ b →
    ∃ μ, 2 / 3 ≤ A.wins x μ ∧ Encodes ((V.solver : RandomFunction BinaryTree fun _ => BinaryTree) (v x)) μ

/-- The circuit is run on a string that is computed from the instance. -/
private theorem exists_lin_word {A : ∀ i, Search (I i) (O i)} {a o b : ι → ℕ} {v : ∀ i, I i → BinaryTree}
    (ha : PolyU (.of ι) a) (ho : PolyU (.of ι) o) (hb : PolyU (.of ι) b)
    (hv : Poly ((Ctx.of ι).ext I fun i x => (A i).IsInstance x ∧ bitSize x ≤ b i) fun p => v p.1 p.2.1) :
    ∃ U, Lin (.of ι) (fun i => SolvesOnWord (G := G) (A i) (v i) (a i) (o i) (b i))
      (fun i V => ImplementsSolver V (A i) (b i)) U ∧ ∀ i V, SolvesOnWord (A i) (v i) (a i) (o i) (b i) V →
        (U i V).Made
          (implementation (fun x => .asking (fun _ => V.outputQubits) (query (O := fun _ => BinaryTree) (v i x)))
          fun x => (A i).IsInstance x ∧ bitSize x ≤ b i) V := by
  let A' i := rawOut (A i)
  let Good i (W : RandomFunction (I i) fun _ => BinaryTree) :=
    ∀ x, (A' i).IsInstance x → bitSize x ≤ b i → 2 / 3 ≤ (A' i).wins x (W x)
  obtain ⟨_, lin, made⟩ :=
    exists_made_of_fast (G := G) (A := A') (c := fun _ => 1) (J := fun _ => BinaryTree) (R := fun _ _ => BinaryTree)
    (Goal := Good)
      (Hyp := fun w β => Good w.1 fun x => (β.orc BinaryTree fun _ => BinaryTree).clip (fun _ => o w.1) (v w.1 x))
    (r := fun i x => query (v i x)) (bd := fun i _ _ => o i) ha ho hb
    (fun _ _ h x hx small => ⟨⟨hx, small⟩, h x hx small⟩)
    (.of_brisk (P := ⊤) (feas_query hv ho.bd.weaken) ⟨ho.weaken⁺, .val⟩) (.un_const 1)
    (fun _ _ _ => (total_ask_le _).trans (by simp))
    fun w β hβ W hW x hx small => (hW x ⟨hx, small⟩).unique (dist_query _) ▸ hβ x hx small
  suffices boxed : ∀ i (V : QuantumCircuit G), SolvesOnWord (A i) (v i) (a i) (o i) (b i) V → _ from
    ⟨_, lin.mono boxed fun _ _ => ImplementsSolver.of_rawOut, fun i V h => by
      simpa only [and_assoc, and_self, h.outs] using made i V (boxed i V h)⟩
  refine fun i V h E => ⟨h.ins, h.outs, h.wf, fun x hx small => ?_⟩
  obtain ⟨μ, wins, encodes⟩ := h.wins x hx small
  have short w (hw : some w ∈ ((V.solver : RandomFunction BinaryTree fun _ => BinaryTree) (v i x)).support) :
      leafCount w ≤ o i := by
    refine (leafCount_le_length_bitsOf w).trans (not_lt.1 fun long => hw ?_)
    exact orc_eq_zero (O := fun _ => BinaryTree) (.inr (h.outs.trans_le long.le))
  dsimp only
  rw [QuantumCircuit.orc_box, RandomFunction.clip, map_clip_eq_self short]
  exact wins.trans_eq (encodes.pr _).symm

variable [∀ i, Enc (I' i)] [∀ i x, Enc (O' i x)] [∀ i x, Enc.Injective (O' i x)] {dom : ι → Prop}
  {P : ∀ i, Search (I i) (O i)} {P' : ∀ i, Search (I' i) (O' i)}

private theorem size_unary (n : ℕ) : bitSize (unary n) = 2 * n + 1 := by
  have written : bitSize (unary n) + 1 = 2 * leafCount (unary n) := length_bitsOf _
  rw [leafCount_unary] at written
  omega

private theorem size_triple_le {α : Type} [Enc α] {x : α} {b : ℕ} (h : bitSize x ≤ 2 * b + 1) (s o : ℕ) :
    bitSize (x, unary s, unary o) ≤ 64 * (b + s + o + 1) := by
  rw [bitSize_pair, bitSize_pair, size_unary, size_unary]
  omega

variable {R : PolyOracleProgram} {d e : ℕ}

private theorem CoherentBy.yields (h : CoherentBy G dom P P' R d) (short : ShortBy dom P P' e) :
    Yields G (.of (Sized dom)) (fun z => P z.i) (·.b) (fun z => P' z.i) fun z _ (V : QuantumCircuit G) =>
      ByCalls (fun i => (P i).IsInstance) R d e z.i z.b V := by
  obtain ⟨_, _⟩ := Gates.Kitted.exists_letters (G := G)
  let _ := HMode.all.gates G
  let _ := Phase.none
  let s (z : Sized dom) := (2 * z.b + 1 + 2) ^ d
  have hs : PolyU (.of (Sized dom)) s := by poly [polyU_bound]
  let o (z : Sized dom) := (2 * z.b + 1 + s z + 2) ^ e
  have narrow : Narrow (.of (Sized dom)) (needed P P') s o := short.narrow hs
  have ho := narrow.outs
  let κ (z : Sized dom) := z.b + s z + o z + 1
  have hκ : PolyU (.of (Sized dom)) κ := ((polyU_bound.un_add hs).un_add ho).un_succ
  let input (z : Sized dom) (x : I z.i) := ((z.i, x), unary (s z), unary (o z))
  have input_le z x (small : bitSize x ≤ z.b) : bitSize (input z x) ≤ 64 * κ z := size_triple_le (size_pair small) ..
  have steps : PolyU (.of (Sized dom)) fun z => (64 * κ z + 2) ^ d := by poly
  obtain ⟨U, composes, unit⟩ := exists_interprets (G := G) R hκ (.un_const 0) hs ho steps false
    (.list_replicate steps (.const false)) (Letters.env G) ok_of trivial
  obtain ⟨U', run, made⟩ := exists_lin_word (G := G) (A := fun z : Sized dom => P z.i)
    (v := fun z x => enc (input z x)) ((Poly.un_const 64).un_mul hκ) (R.poly_width hκ (.un_const 0)) polyU_bound
    ((poly_param.weaken.mk .var).mk
      ((Poly.unary hs).mk (.unary ho)).weaken).enc
  have resize := narrow.lin.mono (P' := fun (z : Sized dom) (V : QuantumCircuit G) => ImplementsSolver V (P' z.i) (s z))
    (fun z V h => (h.mono needed_sub le_rfl).2) fun _ _ h => h
  have runs z (V : QuantumCircuit G) (hV : ImplementsSolver V (needed P P' z) (s z) ∧ Neat (s z) (o z) V) x
      (hx : (P z.i).IsInstance x) (small : bitSize x ≤ z.b) :
        ∃ Q, R.Coherent 0 (input z x) V Q ((64 * κ z + 2) ^ d)
        (fun μ => 2 / 3 ≤ (P z.i).wins x μ) G := by
    obtain ⟨⟨-, wfV, solves⟩, neat⟩ := hV
    have asked_le : (bitSize (z.i, x) + 2) ^ d ≤ s z := Nat.pow_le_pow_left (Nat.add_le_add_right (size_pair small) 2) d
    obtain ⟨Q, coherent⟩ := h z.i x V z.mem hx ⟨wfV, fun q hq le => solves q ⟨⟨x, hx, small⟩, hq⟩ (le.trans asked_le)⟩
    rw [neat.ins, neat.outs] at coherent
    exact ⟨Q, coherent.runs, coherent.calls,
      coherent.size.mono (Nat.pow_le_pow_left (Nat.add_le_add_right (input_le z x small) 2) d)⟩
  have solves z (V : QuantumCircuit G) (hV : ImplementsSolver V (needed P P' z) (s z) ∧ Neat (s z) (o z) V) :
      SolvesOnWord (P z.i) (fun x => enc (input z x)) (64 * κ z) (R.width (κ z) 0) z.b ((U z).circuit V.trim) := by
    refine ⟨HUnit.a_circuit, HUnit.o_circuit,
      HUnit.WF.circuit (C := V.trim) (hV.2.ins ▸ hV.2.outs ▸ (unit z).wf :) hV.1.2.1.trim, fun x hx small => ?_⟩
    obtain ⟨Q, coherent⟩ := runs z V hV x hx small
    obtain ⟨μ, wins, law⟩ := (unit z).law hV.1.2.1 hV.2.ins hV.2.outs (input_le z x small) (.of_coherent coherent)
    refine ⟨μ, wins, fun y => ?_⟩
    rw [orc_apply, ← law y, size_enc]
    simp only [spells, bitsOf_eq, enc_val]
    exact ite_eq_left (input_le z x small)
  refine ⟨s, _, hs, resize.comp ((composes.lin (fun _ _ h => ⟨h.2.ins, h.2.outs⟩) solves).comp run), fun z V hV => ?_⟩
  have cut := resize.post z V hV
  have imitates {W : QuantumCircuit G} (wf : W.WellFormed) ins outs := (unit z).imitates wf ins outs
    (ok := fun x => ∃ (γ : Type) (_ : Enc γ) (Q : _) (Φ : PMF (Option γ) → Prop), R.Coherent 0 x W Q _ Φ G)
    fun _ _ _ ⟨γ, _, _, Φ, coherent⟩ => ⟨γ, _, Φ, .of_coherent coherent⟩
  obtain ⟨t, fixed, builds, generates⟩ := imitates cut.1.2.1 rfl rfl
  obtain ⟨_, copied⟩ := exists_copied (Gates.Equipped.own (G := G)) (U z)
  refine ⟨_, _, _, HUnit.a_circuit, HUnit.o_circuit, copied _ (unit z).wf,
    HUnit.implements_circuit cut.1.2.1 (unit z).wf, ⟨t, fixed, builds, ?_⟩, fun _ => imitates,
    fun x _ small γ _ μ Q coherent y => ?_, made z _ (solves z _ cut)⟩
  · rintro α _ y - ⟨x, hx, small, same⟩
    obtain ⟨Q, coherent⟩ := runs z _ cut x hx small
    exact (generates _ (input z x) (input_le z x small) ⟨_, _, Q, _, coherent⟩).of_enc same
  · obtain ⟨_, rfl, law⟩ := (unit z).law cut.1.2.1 rfl rfl ((size_enc _).trans_le (input_le z x small))
      (.of_coherent coherent)
    exact law y

/-- The first remark after Definition 21.1, for a program with coherent calls. -/
theorem CoherentBy.exists_prog (h : CoherentBy G dom P P' R d) (short : ShortBy dom P P' e) :
    ∃ᵈ (s : Tape.Source) (c : ℕ), NearLinearReduction G dom P P' s.det c ∧
      WritesMade G c (fun i b => dom i ∧ bitSize i ≤ b) P' s.det (ByCalls (fun i => (P i).IsInstance) R d e) :=
  exists_prog_written (h.yields short)

variable [∀ i, Enc.Injective (I' i)]

private theorem yields_of_reduces (h : ∀ i, dom i → R.Reduces 0 i (P i) (P' i) (2 / 3))
    (solvable : ∀ i q, dom i → (P' i).IsInstance q → ∃ y, (P' i).IsSolution q y) (short : ShortBy dom P P' e) :
    Yields G (.of (Sized dom)) (fun z => P z.i) (·.b) (fun z => P' z.i) fun z _ (V : QuantumCircuit G) =>
      ByOracle (fun i => (P i).IsInstance) R e z.i z.b V := by
  let g (z : Sized dom) := R.width (2 * z.b + 1) 0
  have hg : PolyU (.of (Sized dom)) g := R.poly_width (by poly [polyU_bound]) (.un_const 0)
  have le_solBd z (y : BinaryTree) : g z ≤ solBd (g z) y := by logs [solBd]
  have total (z : Sized dom) : (raw (needed P P' z)).Total := by
    rintro _ ⟨q, hq, rfl⟩
    obtain ⟨y, hy⟩ := solvable _ q z.mem hq.2
    exact ⟨_, raw_sol.2 ⟨y, hy, rfl⟩⟩
  have halts (z : Sized dom) x (hx : (P z.i).IsInstance x) : R.Halts 0 (z.i, x) :=
    have ⟨⟨_, solves⟩, runs⟩ := h _ z.mem
    (runs _ solves x hx).halts
  refine (((yields_of_fast_of_narrow (A := fun z : Sized dom => rawOut (P z.i)) (A' := fun z => raw (needed P P' z))
    (g := g) (o := fun z s => (2 * z.b + 1 + s + 2) ^ e)
      (t := fun z x => R.stepwise BinaryTree (fun _ => BinaryTree) 0 (z.i, x))
    (R.fast_stepwise (.un_const 0) (poly_param.weaken.mk .var) .val .val ⟨polyU_solBd hg.weaken⁺ .var, .val⟩)
    polyU_bound (fun s hs => (short.narrow hs).raw) total fun z 𝒪 h𝒪 x hx small => ?_).post
    fun _ _ => ImplementsSolver.of_rawOut).pre fun z V s h => (h.mono needed_sub le_rfl).raw).rel
    fun z s _ _ ⟨made, asked⟩ => ⟨s, _, made, fun x hx small =>
      replicates_stepwise (halts z x hx) (asked x · hx small)⟩
  have solves : (cook (O' z.i) 𝒪).Solves (P' z.i) (2 / 3) := fun q hq =>
    (h𝒪 _ ⟨q, ⟨⟨x, hx, small⟩, hq⟩, rfl⟩).trans_eq (wins_raw (A := needed P P' z) fun _ => (map_decoded ..).symm)
  have wins := wins_law ((h _ z.mem).2 _ solves x hx)
  rw [(PolyOracleProgram.dist_stepwise fun y => (R.wide_le 0 (size_pair small)).trans (le_solBd z y)).prob]
  refine ENNReal.ofReal_le_ofReal ((PMF.pr_compl _ _).trans_le ((sub_le_sub_left wins 1).trans_eq ?_))
  norm_num

/-- The same for a classical program with an oracle. -/
theorem exists_prog_of_reduces (h : ∀ i, dom i → R.Reduces 0 i (P i) (P' i) (2 / 3))
    (solvable : ∀ i q, dom i → (P' i).IsInstance q → ∃ y, (P' i).IsSolution q y) (short : ShortBy dom P P' e) :
    ∃ᵈ (s : Tape.Source) (c : ℕ), NearLinearReduction G dom P P' s.det c ∧
      WritesMade G c (fun i b => dom i ∧ bitSize i ≤ b) P' s.det (ByOracle (fun i => (P i).IsInstance) R e) :=
  exists_prog_written (yields_of_reduces h solvable short)

/-- The first remark after Definition 21.1, without the programs. -/
theorem fromBlackBox (tame : Tame dom P P') (given : BlackBox G dom P P') : QuasiLinearReduction G dom P P' := by
  obtain ⟨solvable, _, short⟩ := tame
  obtain ⟨_, _, h⟩ | ⟨_, h⟩ := given
  · obtain ⟨_, c, red, -⟩ := CoherentBy.exists_prog h short
    exact ⟨_, c, red⟩
  · obtain ⟨_, c, red, -⟩ := exists_prog_of_reduces (G := G) h solvable short
    exact ⟨_, c, red⟩

/-! ## The problems of Section 21 -/

private theorem solBd_lt {k n g l S : ℕ} (hg : g ≤ k * n) (hS : n + l + 2 ≤ S) :
    2 * (32 * (l + g) ^ 3) ≤ S ^ (6 + 3 * (k + 1)) := by
  have succ_le : k + 1 ≤ S ^ k := Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left (by omega) _)
  logs [l + g ≤ (k + 1) * S]

/-- Factors up to `2^(K n)`, where `n` is the rank of the instances of `P`. -/
theorem tame_of_fits {ι : Type} [Enc ι] {I' : ι → Type} {O' : ∀ i, I' i → Type} [∀ i, Enc (I' i)]
    [∀ i x, Enc (O' i x)] {dom : ι → Prop} {n g : ι → ℕ} {O : ∀ i, RatMatrix (n i) (n i) → Type}
    {P : ∀ i, Search (RatMatrix (n i) (n i)) (O i)} {P' : ∀ i, Search (I' i) (O' i)} {K : ℝ}
    (basis : ∀ i x, (P i).IsInstance x → HasIndependentColumns x) (le : ∀ i, dom i → g i ≤ K * n i)
    (total : ∀ i, dom i → (P' i).Total) (fits : ∀ i, (P' i).Fits (solBd (g i))) : Tame dom P P' := by
  refine ⟨fun i q hi => total i hi q, 6 + 3 * (⌈K⌉₊ + 1), fun i x q y hi hx hq hy => ?_⟩
  have exp_le : g i ≤ ⌈K⌉₊ * n i := by logs [le i hi]
  have rank_le : n i ≤ bitSize (i, x) :=
    calc n i ≤ leafCount x := (basis i x hx).rank_le_leafCount
      _ ≤ leafCount (i, x) := Nat.le_add_left ..
      _ ≤ bitSize (i, x) := leafCount_le_length_bitsOf _
  have query_le : leafCount q ≤ bitSize q := leafCount_le_length_bitsOf q
  calc bitSize y < 2 * leafCount y := (Nat.lt_succ_self _).trans_eq (length_bitsOf y)
    _ ≤ 2 * (32 * (leafCount q + g i) ^ 3) := Nat.mul_le_mul_left 2 (fits i q y hq hy)
    _ ≤ (bitSize (i, x) + bitSize q + 2) ^ (6 + 3 * (⌈K⌉₊ + 1)) := solBd_lt exp_le (by gcongr)

end QL.P03
