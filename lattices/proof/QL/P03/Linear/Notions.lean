/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P03.Linear.Script
import QL.P03.Composition.NearLinear
import QL.Given.Interp.Coin
import QL.Run.Long.Rules.Shared
import QL.Run.Long.Rules.Trees
import QL.Run.Long.Library.Lists.Tables
public import QLStatement.P03.Solvers
import QL.Close.Memory.Plug
import QL.Num.Logs.Basic

/-! # Paper 3, Definition 21.1: the trusted notions of reduction in terms of transformations of circuits -/

public section

namespace QL.P03

open QL.Common

variable {G : Type} [Gates G] [Enc G]
  {ι : Type} [Enc ι] {I I' I'' : ι → Type} {O : ∀ i, I i → Type} {O' : ∀ i, I' i → Type}
  {O'' : ∀ i, I'' i → Type} [∀ i, Enc (I i)] [∀ i x, Enc (O i x)] [∀ i, Enc (I' i)] [∀ i x, Enc (O' i x)]
  [∀ i, Enc (I'' i)] [∀ i x, Enc (O'' i x)] {dom : ι → Prop} {P : ∀ i, Search (I i) (O i)}
  {P' : ∀ i, Search (I' i) (O' i)} {P'' : ∀ i, Search (I'' i) (O'' i)}

/-! ## The parameter and the bound of a reduction -/

/-- The parameter `ι` and the bound `b` of Definition 21.1. -/
structure Sized (dom : ι → Prop) : Type where
  i : ι
  b : ℕ
  mem : dom i
  le : bitSize i ≤ b

theorem le_sub {Γ : Ctx} {δ : Type} [Enc δ] {R : δ → Prop} {x : Γ.ι → δ} (h : Poly Γ x) (mem : ∀ j, R (x j)) :
    Γ.Le (.of {a // R a}) fun j => ⟨x j, mem j⟩ :=
  .call h

@[fields] instance : Enc (Sized dom) := ⟨fun z => enc (z.i, UnaryNumber.mk z.b)⟩

theorem poly_param : Poly (.of (Sized dom)) (·.i) := Sized.poly_i Poly.self

theorem polyU_bound : PolyU (.of (Sized dom)) (·.b) := by poly

theorem le_sized {Γ : Ctx} {z : Γ.ι → Sized dom} (hi : Poly Γ fun j => (z j).i) (hb : PolyU Γ fun j => (z j).b) :
    Γ.Le (.of (Sized dom)) z :=
  Ctx.Le.call (Sized.poly_of hi hb)

theorem Sized.leafCount_le (z : Sized dom) : leafCount z ≤ 2 * z.b + 1 := by
  have param_le : leafCount z.i ≤ z.b := (leafCount_le_length_bitsOf z.i).trans z.le
  have : leafCount z = leafCount z.i + (z.b + 1) := congrArg (leafCount z.i + ·) (BinaryTree.size_ofUnary z.b)
  omega

/-! ## Parameters with instances -/

section
variable {n : ι → ℕ}

variable (dom n) in
/-- The parameters for which there may be bases of rank `n` and size at most `b`. -/
abbrev Roomy : Ctx := (Ctx.of (Sized dom)).sub fun z => n z.i ≤ z.b

theorem Roomy.poly_param : Poly (Roomy dom n) (·.1.i) := P03.poly_param.weakenSub

theorem Roomy.polyU_bound : PolyU (Roomy dom n) (·.1.b) := P03.polyU_bound.weakenSub

theorem Roomy.polyU_rank (hn : Poly (.of ι) n) : PolyU (Roomy dom n) fun p => n p.1.i :=
  .of_le (hn.call Roomy.poly_param) Roomy.polyU_bound (·.2)

end

/-! ## Programs that transform circuits in the printed time -/

variable {M : Crypto.Prog Empty Empty} {d k : ℕ}

/-- The time in `NearLinearReduction`, for a circuit of size `s`. -/
@[expose] def nearTime (d b s : ℕ) : ℕ := (b + 2) ^ d * (s + 1) * (s.log2 + 2) ^ d

variable (G k) in
/-- Circuits are written with a quasi-linear number of bits. -/
private def Brief : Prop := ∀ V : QuantumCircuit G, leafCount V ≤ 2 ^ k * (V.size + 1) * (V.size.log2 + 2)

private theorem exists_brief [Gates.Matrices G] [Gates.Kitted G] : ∃ᵈ k : ℕ, Brief G k := by
  obtain ⟨c, hc, bits⟩ := QuantumCircuit.exists_leafCount_le (G := G)
  obtain ⟨e, he⟩ := exists_le_three_pow hc
  refine ⟨2 * e, fun V => (bits V).trans ?_⟩
  rw [pow_mul]
  gcongr
  exact he.trans (Nat.pow_le_pow_left (by decide) e)

/-- A bound for the number of words of the input `(ι, 1^b, 𝒱')`. -/
private def inputWords (k b s : ℕ) : ℕ := 8 * b + 8 + 2 ^ k * ((s + 1) * (s.log2 + 2))

/-- A bound for the number of words of the output. -/
private def nearRoom (k d b s : ℕ) : ℕ := 2 * (nearTime d b s + inputWords k b s) + 1

private theorem leafCount_input (i : ι) (b : ℕ) (V : QuantumCircuit G) :
    leafCount (i, unary b, V) = leafCount i + (b + 1) + leafCount V := by
  change leafCount i + ((enc (unary b)).size + leafCount V) = _
  rw [enc_unary, enc_un, BinaryTree.size_ofUnary, add_assoc (leafCount i)]

private theorem leafCount_le_of_size_le {i : ι} {b : ℕ} (h : bitSize i ≤ b) : leafCount i ≤ 2 * b + 2 :=
  ((leafCount_le_length_bitsOf i).trans h).trans (by omega)

private theorem length_wordsOf_le (brief : Brief G k) {i : ι} {b : ℕ} (le : bitSize i ≤ b) (V : QuantumCircuit G) :
    (wordsOf (i, unary b, V)).length ≤ inputWords k b V.size := by
  have bits := length_bitsOf (i, unary b, V)
  have param_le := leafCount_le_of_size_le le
  have circuit_le := (brief V).trans_eq (mul_assoc ..)
  rw [leafCount_input] at bits
  simp only [wordsOf, Crypto.toWords, List.length_map, List.length_range, Crypto.words, Crypto.wordBits, bitSize,
    inputWords]
  omega

private theorem lt_of_dtime {b s w l : ℕ} (words : w ≤ inputWords k b s)
    (h : (l : ℝ) ≤ 128 * (min (nearTime d b s : ℝ) (nearTime d b s) + w)) : l < 64 * nearRoom k d b s := by
  have : l ≤ 128 * (nearTime d b s + w) := by
    rw [min_self] at h
    exact_mod_cast h
  unfold nearRoom
  omega

variable (M d) in
/-- From `ι`, `b` and a circuit `V` with `Pre` the program `M` computes a circuit with `Post` and at most
`φ(b) (1 + |V|)` gates, in time quasi-linear in `φ(b) (1 + b'')`; here `φ(b) = (b + 2)^d`, and `b''` is the size of
`V`. -/
@[expose] def Writes (Pre Post : ι → ℕ → QuantumCircuit G → Prop) : Prop :=
  ∀ i b V, Pre i b V →
    DeterministicTime M (i, unary b, V) (nearTime d b V.size) fun U : QuantumCircuit G =>
    Post i b U ∧ U.gates.length ≤ (b + 2) ^ d * (1 + V.gates.length)

variable {Pre Post : ι → ℕ → QuantumCircuit G → Prop} {R : ι × UnaryNumber → Prop}

private derive_poly nearRoom [nearTime, inputWords] given fixed k d

section
variable {Δ : Ctx} {W : Δ.ι → List BinaryTree} {T b : Δ.ι → ℕ} {V : Δ.ι → QuantumCircuit G} (hb : PolyU Δ b)
  (lg : PBd Δ fun j => (T j).log2) (hV : Lng Δ W T (fun _ => ⊤) V)
include hb lg hV

private theorem fit_nearTime : QL.Fit Δ (fun j => T j) fun j => nearTime d (b j) (V j).size :=
  have size := hV.fit_qcirc
  (size.succ.mul ((hb.bd.add (.const 2)).pow d)).mul_right (((size.log2 lg).add (.const 2)).pow d)

private theorem fit_nearRoom : QL.Fit Δ (fun j => T j) fun j => nearRoom k d (b j) (V j).size := by
  have size := hV.fit_qcirc
  have short : QL.Fit Δ (fun j => T j) fun j => 8 * b j + 8 := .of_bd (by poly)
  have long : QL.Fit Δ (fun j => T j) fun j => 2 ^ k * (((V j).size + 1) * ((V j).size.log2 + 2)) :=
    (size.succ.mul_right ((size.log2 lg).add (.const 2))).mul (.const _)
  exact (((fit_nearTime hb lg hV).add (short.add long)).mul (.const 2)).succ

/-- The room for the output is written in unary, in quasi-linear time. -/
private theorem lng_nearRoom : Lng Δ W T (fun _ => ⊤) fun j => UnaryNumber.mk (nearRoom k d (b j) (V j).size) := by
  have steps := hV.qcirc_steps
  have count : PBd Δ fun j => leafCount (V j).steps.length :=
    (((PBd.const 2).mul ((steps.log2_length lg).add (.const 1))).add (.const 1)).of_le fun _ =>
      leafCount_nat_le_of_lt Nat.lt_log2_self
  refine hV.qcirc_dims lg fun _ ha ho hw =>
    (steps.length (steps.log2_length lg)).weaken.given count.weaken fun hl => ?_
  have size := ((ha.nat_add ho).nat_add hw).weaken.nat_add hl
  exact .un (nearRoom.poly hb.toPoly.weaken⁺ size) (fit_nearRoom hb lg hV).weaken⁺ .top

end

private theorem leafCount_pow_le {i : ι} {b : ℕ} (short : leafCount i ≤ 2 * b + 2) {k e : ℕ} (he : 3 * k ≤ e) :
    (leafCount (i, UnaryNumber.mk b) + 2) ^ k ≤ (b + 2) ^ e := by
  have parts : leafCount (i, UnaryNumber.mk b) = leafCount i + (b + 1) :=
    congrArg (leafCount i + ·) (BinaryTree.size_ofUnary b)
  logs [leafCount (i, UnaryNumber.mk b) + 2 ≤ (b + 2) ^ 3]

variable [Gates.Matrices G] [Gates.Kitted G]

omit [Gates.Kitted G] in
/-- The output as a function of the input; it fits into `nearRoom` words. -/
private theorem NearLinearReduction.exists_value (h : NearLinearReduction G dom P P' M d) (brief : Brief G k) :
    ∃ U : ι → ℕ → QuantumCircuit G → QuantumCircuit G,
      ∀ i b V, dom i ∧ bitSize i ≤ b → ImplementsSolver V (P' i) ((b + 2) ^ d) →
      (ImplementsSolver (U i b V) (P i) b ∧ (U i b V).gates.length ≤ (b + 2) ^ d * (1 + V.gates.length)) ∧
      bitSize (U i b V) < 64 * nearRoom k d b V.size ∧
      DeterministicTime M (i, unary b, V) (nearTime d b V.size) (· = U i b V) := by
  choose! U good run using fun i b V (mem : dom i ∧ bitSize i ≤ b) hV =>
    DeterministicTime.exists_output (TimeWithOracles.bitSize_le (h i b V mem.1 mem.2 hV))
  exact ⟨U, fun i b V mem hV => ⟨(good i b V mem hV).1,
    lt_of_dtime (length_wordsOf_le brief mem.2 V) (good i b V mem hV).2, run i b V mem hV⟩⟩

omit [Gates.Kitted G] in
variable (dom P P' M d) in
/-- The program `M` of Definition 21.1 is the given program `g`; it writes `U i b V` into `room` words, which is
recorded in the line `line`. -/
structure Called (line : List ℕ) (g : Given G (ι × List Unit × QuantumCircuit G)) (room : ℕ → ℕ → ℕ)
    (U : ι → ℕ → QuantumCircuit G → QuantumCircuit G) : Prop where
  spec : g.Spec M
  returns : ∀ i b (V : QuantumCircuit G), dom i ∧ bitSize i ≤ b → ImplementsSolver V (P' i) ((b + 2) ^ d) →
    DeterministicTime M (i, unary b, V) (nearTime d b V.size) fun W : QuantumCircuit G =>
      ImplementsSolver W (P i) b ∧ bitSize W < 64 * room b V.size
  draft : ∀ {X : Type} [Enc X] {g' : Given G X} {e}, Passes g' g e → ∀ {Γ : Ctx} {i : Γ.ι → ι} {b : Γ.ι → ℕ},
    Poly Γ i → PolyU Γ b → (∀ j, dom (i j) ∧ bitSize (i j) ≤ b j) →
      Draft g' Γ (fun j V => ImplementsSolver V (P' (i j)) ((b j + 2) ^ d))
        (fun j V => ImplementsSolver V (P (i j)) (b j)) (fun j V => (Alg.ask (S := callSig X G)
          (.inr (e ((i j, unary (b j), V), ⟨room (b j) V.size⟩)))).bind (Alg.step (α := QuantumCircuit G) line))
        fun j => U (i j) (b j)

/-- OPENING: the program of Definition 21.1 is called. -/
theorem NearLinearReduction.exists_called (h : NearLinearReduction G dom P P' M d) (line : List ℕ := [21, 1, 1]) :
    ∃ g room U, Called (G := G) dom P P' M d line g room U := by
  obtain ⟨k, brief⟩ := exists_brief (G := G)
  obtain ⟨U, hU⟩ := h.exists_value brief
  let query i b (V : QuantumCircuit G) : (ι × List Unit × QuantumCircuit G) × UnaryNumber :=
    ((i, unary b, V), ⟨nearRoom k d b V.size⟩)
  let g : Given G (ι × List Unit × QuantumCircuit G) := ⟨fun q => U q.1.1 q.1.2.1.length q.1.2.2, fun q => ∃ i b V,
    (dom i ∧ bitSize i ≤ b) ∧ ImplementsSolver V (P' i) ((b + 2) ^ d) ∧ q = query i b V,
    fun x => nearTime d x.2.1.length x.2.2.size⟩
  have value i b V : g.F (query i b V) = U i b V := by simp only [g, query, length_unary]
  have time i b V : g.w (query i b V).1 = nearTime d b V.size := by simp only [g, query, length_unary]
  refine ⟨g, nearRoom k d, U, ?_, fun i b V mem hV => ?_, fun passes _ i b hi hb mem => ?_⟩
  · rintro _ ⟨i, b, V, mem, hV, rfl⟩
    rw [value, time]
    exact (hU i b V mem hV).2.2.mono le_rfl le_rfl fun _ e => ⟨e, e ▸ (hU i b V mem hV).2.1⟩
  · obtain ⟨⟨solver, -⟩, fits, run⟩ := hU i b V mem hV
    exact run.mono le_rfl le_rfl fun _ e => e ▸ ⟨solver, fits⟩
  refine ⟨⟨⟨_, (hb.bd.add (.const 2)).pow d, fun j V hV => (hU _ _ V (mem j) hV).1.2⟩,
    fun j V hV => (hU _ _ V (mem j) hV).1.1⟩, fun Δ W T z V hz lg pre hV => ?_⟩
  have input := (Lng.small (hi.le hz)).mk ((Lng.small (Poly.unary (hb.le hz))).mk hV)
  refine .bind (α := fun _ => QuantumCircuit G) (k := fun _ => Alg.step line) ?_ (.step _)
  refine (passes Δ _ T (fun j => query (i (z j)) (b (z j)) (V j)) (input.mk (lng_nearRoom (hb.le hz) lg hV))
    (fun j => ⟨_, _, _, mem _, pre j, rfl⟩)
    (((fit_nearRoom (d := d) (k := k) (hb.le hz) lg hV).mul (.const 64)).of_le fun j => ?_)
    ((fit_nearTime (hb.le hz) lg hV).of_le fun j => (time ..).le)).congr (fun _ => rfl) fun j => value ..
  rw [value]
  exact (leafCount_le_length_bitsOf _).trans (hU _ _ _ (mem _) (pre j)).2.1.le

omit [Gates.Kitted G] in
/-- The call at a computed parameter `i`, for the inputs of size at most `s`; the bound makes room for `i`. -/
theorem Called.rewrite {g room U} (h : Called (G := G) dom P P' M d [21, 1, 1] g room U) {Γ : Ctx} {i : Γ.ι → ι}
    {s : Γ.ι → ℕ} (hi : Poly Γ i) (hs : PolyU Γ s) (mem : ∀ j, dom (i j)) :
    Draft g Γ (fun j V => ImplementsSolver V (P' (i j)) ((s j + bitSize (i j) + 2) ^ d))
      (fun j V => ImplementsSolver V (P (i j)) (s j)) (fun j => rewrite room (i j) (s j + bitSize (i j)))
      fun j => U (i j) (s j + bitSize (i j)) :=
  (h.draft .refl hi (hs.un_add hi.bitsOf.un_length) fun j => ⟨mem j, Nat.le_add_left ..⟩).mono (fun _ _ => id)
    fun _ _ hV => hV.mono (.refl _) (Nat.le_add_right ..)

/-- CLOSING: a program that executes the text and calls the given program `A`. -/
theorem Draft.exists_writes {X : Type} [Enc X] {g : Given G X} {t U} {A : Crypto.Prog Empty Empty}
    (h : Draft g (.of {z // R z}) (fun z => Pre z.1.1 z.1.2.n) (fun z => Post z.1.1 z.1.2.n) t U)
    (short : ∀ z, R z → leafCount z.1 ≤ 2 * z.2.n + 2) (hA : g.Spec A) : ∃ᵈ (s : Tape.Source) (e : ℕ),
      (∀ d, e * (A.length.size + 1) ≤ d → Writes (s.detWith A) d (fun i b V => R (i, ⟨b⟩) ∧ Pre i b V) Post) ∧
      ∀ z V, Pre z.1.1 z.1.2.n V → Enacts (s.detWith A) A (z.1.1, unary z.1.2.n, V) (t z V) := by
  obtain ⟨k, near⟩ := exists_near_time (G := G)
  obtain ⟨_, hm, gates⟩ := h.gates
  obtain ⟨e, he⟩ := hm.exists_le
  let Z := {z : {z // R z} × QuantumCircuit G // Pre z.1.1.1 z.1.1.2.n z.2}
  let x (z : Z) := (z.1.1.1.1, unary z.1.1.1.2.n, z.1.2)
  have input : NearLng x (·.1.1) x := .self
  have head : NearLng x (·.1.1) (·.1.1) :=
    (input.fst.mk input.snd.fst).of_enc fun z => congrArg (BinaryTree.cons _) (enc_unary _)
  let Θ := (Ctx.near x (·.1.1)).ext (fun _ => {z // R z}) fun z y => y = z.1.1
  have seen : Poly Θ (·.1.1.1) := Poly.var.congr fun p => p.2.2
  have acted := Acted.load (t := fun z : Z => t z.1.1 z.1.2) (b := fun z : Z => U z.1.1 z.1.2) head
    (PBd.sz.of_le fun _ => Nat.le_add_right ..)
    (h.acts (Δ := Θ) (.call seen) NearLng.lg.weaken (fun p => p.1.2) input.snd.snd.weaken)
  obtain ⟨s, C, run⟩ := acted.exists_dtime hA
  refine ⟨s, 3 * e + 3 * ((k + 1) * (2 * C + 5)), fun d le i b V ⟨mem, pre⟩ => ?_, fun z V pre => (run ⟨(z, V), pre⟩).2⟩
  have exponent : 3 * e + 3 * ((k + 1) * (2 * (C * (A.length.size + 1)) + 5)) ≤ d := le_trans (by nlinarith) le
  have parts : leafCount (i, unary b, V) ≤ leafCount (i, UnaryNumber.mk b) + (leafCount V + leafCount V) := by
    simp only [leafCount, enc_mk, enc_unary, BinaryTree.size_cons]
    omega
  have printed_time :
      (bitSize (i, unary b, V) + 1) * (leafCount (i, UnaryNumber.mk b) + (bitSize (i, unary b, V)).log2 + 2) ^
      (C * (A.length.size + 1)) ≤ nearTime d b V.size :=
    (near _ V V _ _ _ (BinaryTree.size_pos _) parts le_rfl le_rfl).trans
      (Nat.mul_le_mul (Nat.mul_le_mul_right _ (leafCount_pow_le (short _ mem) (le_add_self.trans exponent)))
        (Nat.pow_le_pow_right (by omega) (by omega)))
  refine (run ⟨(⟨(i, ⟨b⟩), mem⟩, V), pre⟩).1.mono (Nat.cast_le.2 printed_time) (Nat.cast_le.2 printed_time) ?_
  rintro _ rfl
  exact ⟨h.post ⟨_, mem⟩ V pre, (gates ⟨_, mem⟩ V pre).trans
    (Nat.mul_le_mul_right _ ((he _).trans (leafCount_pow_le (short _ mem) (by omega))))⟩

/-! ## Definition 21.1 -/

section
variable {X : Type} [Enc X] {g : Given G X} {A : Crypto.Prog Empty Empty}

/-- CLOSING. A text as a program of Definition 21.1, which calls `A`; only the exponent depends on `A`. -/
theorem Draft.exists_prog {a t U} (h : Draft g (.of (Sized dom)) (fun z V => ImplementsSolver V (P' z.i) (a z))
    (fun z V => ImplementsSolver V (P z.i) z.b) t U) (ha : PolyU (.of (Sized dom)) a) (hA : g.Spec A) :
    ∃ᵈ (s : Tape.Source) (c : ℕ), let d := c * (A.length.size + 1)
      NearLinearReduction G dom P P' (s.detWith A) d ∧ ∀ z V, ImplementsSolver V (P' z.i) ((z.b + 2) ^ d) →
        Enacts (s.detWith A) A (z.i, unary z.b, V) (t z V) ∧ ImplementsSolver V (P' z.i) (a z) := by
  obtain ⟨e, he⟩ := ha.bd.exists_le
  have a_le (z : Sized dom) : a z ≤ (2 * z.b + 3) ^ e :=
    (he z).trans (Nat.pow_le_pow_left (Nat.add_le_add_right z.leafCount_le 2) e)
  have sized : (Ctx.of {z : ι × UnaryNumber // dom z.1 ∧ bitSize z.1 ≤ z.2.n}).Le (.of (Sized dom))
      fun z => ⟨z.1.1, z.1.2.n, z.2.1, z.2.2⟩ := le_sized Poly.self.val.fst Poly.self.val.snd
  obtain ⟨s, c, run, enacts⟩ := Draft.exists_writes (Pre := fun i b V => ImplementsSolver V (P' i) ((2 * b + 3) ^ e))
    (Post := fun i b V => ImplementsSolver V (P i) b)
    (h.le sized (fun _ _ hV => hV.mono (.refl _) (a_le _)) fun _ _ hV => hV)
    (fun _ mem => leafCount_le_of_size_le mem.2) hA
  have more (b : ℕ) : (2 * b + 3) ^ e ≤ (b + 2) ^ ((2 * e + c) * (A.length.size + 1)) := by
    logs [2 * b + 3 ≤ (b + 2) ^ 2]
  exact ⟨s, 2 * e + c, fun i b V mem le hV =>
    run _ (Nat.mul_le_mul_right _ (Nat.le_add_left ..)) i b V ⟨⟨mem, le⟩, hV.mono (.refl _) (more b)⟩,
    fun z V hV => ⟨enacts ⟨(z.i, ⟨z.b⟩), z.mem, z.le⟩ V (hV.mono (.refl _) (more _)),
      hV.mono (.refl _) ((a_le z).trans (more _))⟩⟩

/-- The same for bases of rank `n`; nothing is to be done where there are none of size at most `b`. -/
theorem Draft.exists_prog_roomy {n : ι → ℕ} {O : ∀ i, RatMatrix (n i) (n i) → Type} [∀ i x, Enc (O i x)]
    {P : ∀ i, Search (RatMatrix (n i) (n i)) (O i)} {a t U} (hn : Poly (.of ι) n)
    (h : Draft g (Roomy dom n) (fun p V => ImplementsSolver V (P' p.1.i) (a p))
      (fun p V => ImplementsSolver V (P p.1.i) p.1.b) t U) (ha : PolyU (Roomy dom n) a) (hA : g.Spec A) :
    ∃ᵈ (s : Tape.Source) (c : ℕ), let d := c * (A.length.size + 1)
      NearLinearReduction G dom P P' (s.detWith A) d ∧ ∀ p V, ImplementsSolver V (P' p.1.i) ((p.1.b + 2) ^ d) →
        Enacts (s.detWith A) A (p.1.i, unary p.1.b, V) (t p V) ∧ ImplementsSolver V (P' p.1.i) (a p) := by
  have test : Poly (.of (Sized dom)) fun z => n z.i ≤ z.b := (hn.call poly_param).nat_le polyU_bound.toPoly
  have size : PolyU (.of (Sized dom)) fun z => if e : n z.i ≤ z.b then a ⟨z, e⟩ else 0 :=
    (Poly.dite (f := fun z e => UnaryNumber.mk (a ⟨z, e⟩)) (g := fun _ _ => UnaryNumber.mk 0) test ha (.const _)).congr
      fun _ => (apply_dite UnaryNumber.mk ..).symm
  have empty : Built ((Ctx.of (Sized dom)).sub fun z => ¬n z.i ≤ z.b)
      (fun p (V : QuantumCircuit G) => ImplementsSolver V (P p.1.i) p.1.b) fun _ => ⟨0, 0, 0, []⟩ :=
    .of_poly poly_empty fun p => ⟨nofun, ⟨nofun, .nil⟩, fun B _ le =>
      (p.2 ((dim_le_leafCount B.row).trans ((leafCount_le_length_bitsOf B).trans le))).elim⟩
  obtain ⟨s, d, red, enacts⟩ := (Draft.dite test (h.mono (fun p _ h => by simpa [p.2] using h) fun _ _ h => h)
    (.pure (.const empty))).exists_prog size hA
  exact ⟨s, d, red, fun p V hV => by simpa only [p.2, dite_true] using enacts p.1 V hV⟩

end

/-- One circuit is written. -/
theorem exists_prog_made {n : ι → ℕ} {O : ∀ i, RatMatrix (n i) (n i) → Type} [∀ i x, Enc (O i x)]
    {P : ∀ i, Search (RatMatrix (n i) (n i)) (O i)} {R : ι → ℕ → QuantumCircuit G → QuantumCircuit G → Prop}
    (hn : Poly (.of ι) n)
    (h : Yields G (Roomy dom n) (fun p => P p.1.i) (·.1.b) (fun p => P' p.1.i) fun p _ => R p.1.i p.1.b) :
    ∃ᵈ (s : Tape.Source) (d : ℕ), NearLinearReduction G dom P P' s.det d ∧
      WritesMade G d (fun i b => (dom i ∧ bitSize i ≤ b) ∧ n i ≤ b) P' s.det R := by
  classical
  obtain ⟨_, U, ha, lin, made⟩ := h
  obtain ⟨s, d, red, enacts⟩ := (Draft.step [21, 4, 1] lin).exists_prog_roomy hn ha Given.spec_none
  refine ⟨s, _, red, fun i b => if h : (dom i ∧ bitSize i ≤ b) ∧ n i ≤ b then U ⟨⟨i, b, h.1.1, h.1.2⟩, h.2⟩ else id,
    fun i b V mem hV => ?_⟩
  simp only [mem, and_self, dite_true]
  exact (enacts ⟨⟨i, b, mem.1.1, mem.1.2⟩, mem.2⟩ V hV).imp_right (made _ V)

/-- The same for all parameters. -/
theorem exists_prog_written {R : ι → ℕ → QuantumCircuit G → QuantumCircuit G → Prop}
    (h : Yields G (.of (Sized dom)) (fun z => P z.i) (·.b) (fun z => P' z.i) fun z _ => R z.i z.b) :
    ∃ᵈ (s : Tape.Source) (d : ℕ), NearLinearReduction G dom P P' s.det d ∧
      WritesMade G d (fun i b => dom i ∧ bitSize i ≤ b) P' s.det R := by
  classical
  obtain ⟨_, U, ha, lin, made⟩ := h
  obtain ⟨s, d, red, enacts⟩ := (Draft.step [21, 4, 1] lin).exists_prog ha Given.spec_none
  refine ⟨s, _, red, fun i b => if h : dom i ∧ bitSize i ≤ b then U ⟨i, b, h.1, h.2⟩ else id, fun i b V mem hV => ?_⟩
  simp only [mem, and_self, dite_true]
  exact (enacts ⟨i, b, mem.1, mem.2⟩ V hV).imp_right (made _ V)

/-- «Such reductions can be composed» (after Definition 21.1): a host for the two given programs, which depends on
their length `l` only. -/
theorem NearLinearReduction.exists_comp {M' : Crypto.Prog Empty Empty} {d' l : ℕ}
    (h : NearLinearReduction G dom P P' M d) (h' : NearLinearReduction G dom P' P'' M' d')
    (length : M.length + M'.length = l) : ∃ᵈ (s : Tape.Source) (t : Tape.Source) (c : ℕ),
      let A := t.either (bif · then M' else M)
      let e := c * (A.length.size + 1)
      Plugged s.detWith ∧ NearLinearReduction G dom P P'' (s.detWith A) e ∧
        Composed G e (fun i b => dom i ∧ bitSize i ≤ b) P'' (s.detWith A) t.either (bif · then M' else M) d := by
  obtain ⟨g, room, _, called⟩ := h.exists_called [21, 1, 2]
  obtain ⟨g', room', _, called'⟩ := h'.exists_called [21, 1, 2]
  obtain ⟨t, C, switches, both⟩ := exists_spec_either (G := G) (X := ι × List Unit × QuantumCircuit G)
  let two (k : Bool) := bif k then g' else g
  have bound := (polyU_bound (dom := dom)).un_add (.un_const 2) |>.un_pow d
  have wide := bound.un_add polyU_bound
  have first := (called'.draft (passes_either two C l true) poly_param wide fun z => ⟨z.mem, le_add_left z.le⟩).mono
    (fun _ _ => id) fun _ _ hV => hV.mono (.refl _) (Nat.le_add_right ..)
  have second := called.draft (passes_either two C l false) poly_param polyU_bound fun z => ⟨z.mem, z.le⟩
  obtain ⟨s, e, H, enacts⟩ := (first.bind second).exists_prog ((wide.un_add (.un_const 2)).un_pow d')
    (length ▸ both two (bif · then M' else M) fun | false => called.spec | true => called'.spec)
  refine ⟨s, t, e, s.plugged_detWith, H, switches, room, room', fun i b V mem hV => ?_⟩
  obtain ⟨runs, solves⟩ := enacts ⟨i, b, mem.1, mem.2⟩ V hV
  have returned := called'.returns i _ V ⟨mem.1, le_add_left mem.2⟩ solves
  refine ⟨runs, _, returned.mono le_rfl le_rfl fun U ⟨solver, short⟩ => ⟨short, ?_⟩⟩
  have returned' := called.returns i b U mem (solver.mono (.refl _) (Nat.le_add_right ..))
  exact ⟨_, returned'.mono le_rfl le_rfl fun _ => And.right⟩

/-- «Such reductions can be composed» (after Definition 21.1). -/
theorem composable : Composable (QuasiLinearReduction G) := fun ⟨_, _, h⟩ ⟨_, _, h'⟩ =>
  have ⟨_, _, _, H⟩ := h.exists_comp h' rfl
  ⟨_, _, H.2.1⟩

end QL.P03
