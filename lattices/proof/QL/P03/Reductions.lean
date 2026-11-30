/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.Quantum.Texts.Close.Bounds
import QL.Quantum.Built.Universal.Basic
import QL.Quantum.Built.Universal.Unitary
import QL.P02.QFinite.Lift
public import QL.P03.PartOne.Closing
public import QLStatement.P03.PartTwo
import QL.Quantum.Texts.Gates.Raise
public import QL.P02.QKit
public import QL.Quantum.Ops.Calls.FillPoly

/-! # Paper 3, Part 2: reductions that use a circuit coherently; their unitary implementations and compositions -/

public section

namespace QL

open Common Alg
open scoped NNReal

/-! ## Parameters, recorded values -/

section
variable {ι ι' : Type} [Enc ι] [Enc ι'] {Γ : Ctx}

namespace P03

/-- A parameter and the numbers of input and output qubits of the box. -/
abbrev Par (ι : Type) : Type := ι × UnaryNumber × UnaryNumber

/-- The parameter and the two numbers of qubits are given; their sizes count separately. -/
abbrev ParCtx (ι : Type) [Enc ι] : Ctx := Ctx.nums₂.cons ι

theorem par_fst : Poly (ParCtx ι) (·.1) := .head

theorem par_ins : PolyU (ParCtx ι) (·.2.1.n) := Ctx.nums₂_fst.le .tail

theorem par_outs : PolyU (ParCtx ι) (·.2.2.n) := Ctx.nums₂_snd.le .tail

theorem par_le : (ParCtx ι).Le (.of ι) (·.1) := Ctx.Le.call par_fst

theorem ok_par : (QCtx.of (ParCtx ι)).Ok :=
  ⟨(Ctx.Unary.of_sz Poly.self.un_leafCount).cons.cons, .refl,
    PBd.sz.of_le fun _ => ((add_comm ..).trans (congrArg (· + _) (add_comm ..))).le, .refl, _, .sz,
    fun _ => Nat.lt_two_pow_self⟩

theorem le_par {w : Γ.ι → Par ι} (param : Poly Γ fun j => (w j).1) (ins : PolyU Γ fun j => (w j).2.1.n)
    (outs : PolyU Γ fun j => (w j).2.2.n) : Γ.Le (ParCtx ι) w := .cons param (Ctx.le_nums₂ ins outs)

theorem followsAt_stored [HMode] [Phase] {a o a₁ o₁ : ℕ} {δ γ : Type} [Enc δ] {line : List ℕ} {v : δ}
    {P : δ → Printed γ} {T : Alg holeSig γ} {𝓑 : Plug} {𝓢 : Socket a₁ o₁}
    (h : FollowsAt a o (P v) T 𝓑 𝓢) :
    FollowsAt a o (stored line v P) ((Alg.step line v).bind fun _ => T) 𝓑 𝓢 :=
  FollowsAt.calling (u := (Alg.step line v).bind (.ask (S := ⟨δ, fun _ => γ⟩))) (P := P) (ans := ⊤) (H := fun _ => T)
    (fun _ _ _ => trivial) (.step_bind (.ask h))

end P03

open P03

variable {w : Γ.ι → Par ι}

theorem Ctx.Le.param (h : Γ.Le (ParCtx ι) w) : Poly Γ fun j => (w j).1 := par_fst.le h

theorem Ctx.Le.ins (h : Γ.Le (ParCtx ι) w) : PolyU Γ fun j => (w j).2.1.n := par_ins.le h

theorem Ctx.Le.outs (h : Γ.Le (ParCtx ι) w) : PolyU Γ fun j => (w j).2.2.n := par_outs.le h

/-- Another parameter, for a box with the same numbers of qubits. -/
theorem Ctx.Le.reparam (h : Γ.Le (ParCtx ι) w) {i : Γ.ι → ι'} (param : Poly Γ i) :
    Γ.Le (ParCtx ι') fun j => (i j, (w j).2) := .cons param (h.trans .tail)

end

section
open P03
variable [HMode] [Phase] [Among]

/-- A value is recorded first, and the algorithm has the record among its data. -/
theorem HDoes.stored {Γ : Ctx} {a o N c : Γ.ι → ℕ} {γ δ : Γ.ι → Type} [∀ i, Enc (γ i)] [∀ i, Enc (δ i)]
    {v : ∀ i, δ i} {Q : ∀ i, Plug → δ i → Printed (γ i)} {G s R} (line : List ℕ) (hv : Poly Γ v)
    (h : HDoes (Γ.ext δ fun i y => y = v i) (a ·.1) (o ·.1) (N ·.1) (c ·.1) (fun p 𝓑 => Q p.1 𝓑 (v p.1))
      (fun p => G p.1) s fun p => R p.1) : HDoes Γ a o N c (fun i 𝓑 => P03.stored line (v i) (Q i 𝓑)) G s R :=
  .recorded line hv h fun _ _ _ => followsAt_stored

/-- There is room for the errors of the gates. -/
theorem HDoes.tolerant {Γ : Ctx} {a o N c : Γ.ι → ℕ} {γ : Γ.ι → Type} [∀ i, Enc (γ i)] {P R}
    {H : ∀ i, HBox (a i) (o i) → Prop} {Q : ∀ i, γ i → Prop}
    (h : HDoes Γ a o N c P (fun i β μ => H i β → μ.prob {y | ¬Q i y} ≤ 0.49) 0 R) :
    HDoes Γ a o N c P (fun i β μ => H i β → 1 / 2 ≤ μ.prob {y | Q i y}) tolerance R := by
  refine (h.noisy tolerance).imp fun i β μ ⟨ν, fails, near⟩ hβ => ?_
  have compl : μ.prob {y | ¬Q i y} = 1 - μ.prob {y | Q i y} := μ.pr_compl {y | Q i y}
  have small : (tolerance : ℝ) = 0.01 := by norm_num [tolerance]
  linarith [PMF.pr_le_add_tv μ ν {y | ¬Q i y}, fails hβ]

end

namespace P03

section
variable {I : Type} {O : I → Type} [Enc I] [∀ x, Enc (O x)] {a o : ℕ}

/-- `W` solves `A` with probability at least `p x` on the instance `x`. -/
@[expose] def Wins (A : Search I O) (p : I → ℝ) (W : RandomFunction I O) : Prop :=
  ∀ x, A.IsInstance x → p x ≤ A.wins x (W x)

/-- The box is a solver without advice for the instances of size at most `b`. -/
@[expose] def Solver (A : Search I O) (b : ℕ) (β : HBox a o) : Prop :=
  β.Plain ∧ ∀ x, A.IsInstance x → bitSize x ≤ b → 2 / 3 ≤ A.wins x (β.orc I O x)

theorem SolvesUpTo.solver {G : Type} [Gates G] [Gates.Matrices G] [Gates.Lawful G] {V : QuantumCircuit G}
    {A : Search I O} {b : ℕ} (h : SolvesUpTo V A b) (E : HEnv := .trivial) : Solver A b (V.box h.1 V.blank E) :=
  ⟨QuantumCircuit.plain_box h.1 E, by rw [QuantumCircuit.orc_box]; exact h.2⟩

/-- An easier problem, smaller instances. -/
theorem SolvesUpTo.mono {G : Type} [Gates G] [Gates.Matrices G] {V : QuantumCircuit G} {A A' : Search I O} {b b' : ℕ}
    (h : SolvesUpTo V A b) (sub : A'.Sub A) (le : b' ≤ b) : SolvesUpTo V A' b' :=
  ⟨h.1, fun x hx hb => (h.2 x (sub x hx).1 (hb.trans le)).trans (sub.wins_le hx _)⟩

end

theorem ok_of {δ : Type} [Enc δ] : (QCtx.of (.of δ)).Ok := .of Poly.self.un_leafCount .sz

variable {G : Type} [Gates G]

section
variable [φ : Form] [Gates.Matrices G] [Enc G] {α γ : Type} [Enc α] [Enc γ] {A : Both} {u : ℕ} {x : α}
  {V : QuantumCircuit G}

theorem Both.Uses.mono {Q : ℝ} {Φ Φ' : PMF (Option γ) → Prop} (h : A.Uses u x V Q Φ) (e : ∀ μ, Φ μ → Φ' μ) :
    A.Uses u x V Q Φ' := h.imp fun μ => .imp_left (e μ)

theorem Both.Follows.mono {T T' : Printed (Option γ)} (h : A.Follows u x V T)
    (le : ∀ ⦃a o⦄ (𝓢 : Socket a o) s, T 𝓢 s → T' 𝓢 s) : A.Follows u x V T' := by
  cases φ
  case machine =>
    obtain ⟨s, ⟨𝓢, N, δ, total, near, t, printed, stopped⟩, runs⟩ := h
    exact ⟨s, ⟨𝓢, N, δ, total, near, t, le _ _ printed, stopped⟩, runs⟩
  all_goals
    obtain ⟨s, out, printed, runs⟩ := h
    exact ⟨s, out, le _ _ printed, runs⟩

end

/-- Templates apply the circuits for the rotations and phase shifts and the gates over which circuits are written. -/
class Circuits.Built [HMode] [Phase] [Among] [Circuits] : Prop where
  turns : P02.Turns.Built
  gates : Alphabet.Built

attribute [instance] Circuits.Built.turns Circuits.Built.gates

/-- The circuits at hand are written down over `A`. -/
theorem WithCircuits.intro [κ : Circuits] {A : Alphabet} (same : κ.gates = A) (quick : P02.Turns.Quick A.G)
    {Φ : ∀ [Circuits], Prop} (h : @Φ κ) : WithCircuits A @Φ := ⟨⟨κ.turns, quick⟩, same ▸ h⟩

/-- Over the gates of the machine. -/
theorem Circuits.built_machine : @Built .all .all .any ⟨.machine, .of Crypto.Gate⟩ :=
  have turns : @P02.Turns.Built .all .all .any .machine := inferInstance
  have gates : @Alphabet.Built .all .all .any (.of Crypto.Gate) := inferInstance
  @Built.mk .all .all .any ⟨.machine, .of Crypto.Gate⟩ turns gates

/-- Over `G`, with words for the rotations and phase shifts. -/
theorem Circuits.built_over [Gates.Matrices G] [Gates.Lawful G] [Enc G] [Letters G] [Gates.Equipped G]
    [κ : Circuits] {W} (worded : @P02.Turns.Worded (HMode.plain.gates G) .none κ.turns (Letters.env G) W)
    (same : κ.gates = .of G) :
    @Built (HMode.all.gates G) .none (.only (Letters.env G)) κ :=
  @Built.mk (HMode.all.gates G) .none (.only _) κ (built_of_worded worded) (same ▸ Alphabet.built_over G .all id)

variable (G) in
/-- The circuits `τ` for the rotations and phase shifts are words over `G`. -/
structure Words [Gates.Matrices G] [Gates.Lawful G] [Enc G] (τ : P02.Turns) : Prop where
  spelt : ∃ _ : Letters G, Gates.Equipped G ∧ ∃ W, @P02.Turns.Worded (HMode.plain.gates G) .none τ (Letters.env G) W

variable (G) in
theorem exists_words [Gates.Matrices G] [Gates.Lawful G] [Enc G] [Gates.Turned G] : ∃ τ, Words G τ :=
  have ⟨letters, equipped, τ, words⟩ := Gates.Turned.exists_words (G := G)
  ⟨τ, letters, equipped, words⟩

/-- The circuits for the rotations and phase shifts of a form, if `τ` are those of the templates. -/
@[expose, reducible] noncomputable def Form.turns (τ : P02.Turns) : [Form] → P02.Turns
  | .templates | .compiled => τ
  | .machine => .machine

/-- They are written in polynomial time. -/
theorem Form.quick_turns [Gates.Matrices G] [Gates.Lawful G] [Enc G] {τ} (w : Words G τ) [φ : Form] :
    @P02.Turns.Quick (Form.gates G).G _ _ _ (Form.turns τ) := by
  obtain ⟨_, _, _, worded⟩ := w.spelt
  cases φ
  exacts [quick_of_worded worded, quick_machine, quick_of_worded worded]

@[expose, reducible, inherit_doc Form.turns]
noncomputable def Form.quickTurns [Gates.Matrices G] [Gates.Lawful G] [Enc G] {τ} (w : Words G τ) [Form] :
    QuickTurns (Form.gates G) := ⟨Form.turns τ, Form.quick_turns w⟩

/-- The data of the two programs with an oracle. -/
abbrev MadeA : Type := (Tape.Source × ℕ) × Made × ℕ

/-- The data of the two programs on the machine. -/
abbrev MadeM : Type := MadeU × MadeU

/-- The programs with these data. -/
abbrev Both.made (s : MadeA) (s' : MadeM) (e : ℕ) : Both :=
  ⟨asker s.1, s'.1.runner, e, s'.2.runner, s.2.1.oalg, s.2.2⟩

/-! ## Sizes and registers of circuits -/

theorem length_gates_le (V : QuantumCircuit G) : V.gates.length ≤ V.size :=
  (List.length_filterMap_le ..).trans (Nat.le_add_left ..)

theorem length_gates_trim (V : QuantumCircuit G) : V.trim.gates.length = V.gates.length := by
  rw [QuantumCircuit.gates_trim, List.length_map, List.length_attach]

section
variable {I : Type} {O : I → Type} {V : QuantumCircuit G} {A : Search I O}

theorem wins_mono {x : I} {μ ν : PMF (Option (O x))} (h : ∀ y, A.IsSolution x y → μ (some y) ≤ ν (some y)) :
    A.wins x μ ≤ A.wins x ν := by
  refine ENNReal.toReal_mono (ν.toOuterMeasure_ne_top _) ?_
  rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]
  refine ENNReal.tsum_le_tsum fun o => Set.indicator_apply_le' (fun ho => ?_) fun _ => zero_le
  obtain ⟨y, rfl, hy⟩ := id ho
  exact (h y hy).trans (Set.indicator_of_mem ho _).ge

/-- The number of queries, in the two ways in which it is written. -/
theorem total_eq_queryPrice {γ : Type} {ans : AllowedAnswers (Ask I O)} {t : Alg (Ask I O) γ} :
    t.total ans (Sum.elim 0 1) = t.wp ((Laws.on ans).fn queryPrice) 0 0 := by
  rw [total]
  congr 2
  funext q
  cases q <;> simp [queryPrice]

variable [Enc I]

/-- An oracle that solves the instances of size at most `s` agrees there with a solver for all instances. -/
theorem exists_solves (total : A.Total) {s : ℕ} {𝒪 : RandomFunction I O}
    (h : ∀ x, A.IsInstance x → bitSize x ≤ s → 2 / 3 ≤ A.wins x (𝒪 x)) :
    ∃ 𝒪' : RandomFunction I O, 𝒪'.Solves A (2 / 3) ∧ ∀ x, bitSize x ≤ s → 𝒪' x = 𝒪 x := by
  obtain ⟨spare, solves⟩ := total.exists_orc (p := 2 / 3)
  refine ⟨fun x => if bitSize x ≤ s then 𝒪 x else spare x, fun x hx => ?_, fun x small => ite_eq_left small⟩
  beta_reduce
  split
  exacts [h x hx ‹_›, solves x hx]

variable [∀ x, Enc (O x)]

/-- Solutions of instances of size at most `b` are written with less than `64 (b + g)³` bits. -/
theorem bitSize_lt_of_fits {g b : ℕ} (h : A.Fits (solBd g)) {x : I} {y : O x} (hx : A.IsInstance x) (le : bitSize x ≤ b)
    (hy : A.IsSolution x y) : bitSize y < 64 * (b + g) ^ 3 := by
  have short : leafCount y ≤ 32 * (b + g) ^ 3 := by
    refine (h x y hx hy).trans ?_
    unfold solBd
    gcongr
    exact (leafCount_le_length_bitsOf x).trans le
  have written : bitSize y + 1 = 2 * leafCount y := length_bitsOf y
  omega

/-- Inputs and outputs that do not fit into the registers do not occur. -/
theorem orc_eq_zero [Gates.Matrices G] {x : I} {y : O x} (h : V.inputQubits < bitSize x ∨ V.outputQubits ≤ bitSize y) :
    (V.solver : RandomFunction I O) x (some y) = 0 := by
  unfold QuantumCircuit.solver QuantumCircuit.asOracle
  split
  · refine (PMF.apply_eq_zero_iff ..).2 fun mem => ?_
    obtain ⟨u, -, read⟩ := (PMF.mem_support_map_iff ..).1 mem
    simp only [reading] at read
    split at read
    · next written =>
      have fits := written.choose_spec.length_le
      rw [Option.some.inj read] at fits
      simp [bitSize] at *
      omega
    · cases read
  · simp

variable [∀ x, Enc.Injective (O x)] {a o : ℕ}

theorem le_orc_resize [Gates.Matrices G] [Gates.Lawful G] [Spelling G] {E : HEnv} [Spelling.Sound G E] [HMode] [Phase]
    [Hosts G] (h : V.WellFormed) {x : I} {y : O x} (hx : bitSize x ≤ a) (hy : bitSize y < o) :
    (V.solver : RandomFunction I O) x (some y) ≤
      ((V.resize a o).solver : RandomFunction I O)
    x (some y) := by
  by_cases long : V.inputQubits < bitSize x ∨ V.outputQubits ≤ bitSize y
  · exact (orc_eq_zero long).trans_le zero_le
  · obtain ⟨input, output⟩ := not_or.1 long
    exact (QuantumCircuit.orc_resize h (not_lt.1 input) hx (not_le.1 output) hy).ge

end

/-! ## Reductions -/

/-- Conditions on the box. -/
abbrev Cond (ι : Type) : Type 1 := ∀ w : Par ι, HBox w.2.1.n w.2.2.n → Prop

variable {ι ι' : Type} [Enc ι] [Enc ι'] {I : ι → Type} {O : ∀ i, I i → Type} [∀ i, Enc (I i)] [∀ i x, Enc (O i x)]

/-- The parameters and an input. -/
abbrev RedCtx (inst : ∀ i, I i → Prop) : Ctx := (ParCtx ι).ext (fun w => I w.1) fun w => inst w.1

variable {Hyp : Cond ι} {inst : ∀ i, I i → Prop} {Goal : ∀ i, RandomFunction (I i) (O i) → Prop} {c : ι → ℕ}
  {P P' : ∀ i (x : I i), Printed (Option (O i x))} {s : ℝ≥0}

theorem le_red {Γ : Ctx} {w : Γ.ι → Par ι} {x : ∀ j, I (w j).1} (hw : Γ.Le (ParCtx ι) w) (hx : Poly Γ x)
    (h : ∀ j, inst (w j).1 (x j)) :
    Γ.Le (RedCtx inst) fun j => ⟨w j, x j, h j⟩ := hw.cut hx h

theorem red_par {P : ∀ w : Par ι, I w.1 → Prop} : ((ParCtx ι).ext (fun w => I w.1) P).Le (ParCtx ι) fun z => z.1 :=
  Ctx.Le.refl.ext

/-- A parameter with the value `v` that was recorded for it. -/
abbrev Recorded {δ : Type} (v : ι → δ) : Type := {p : ι × δ // p.2 = v p.1}

theorem Recorded.le {δ : Type} [Enc δ] {v : ι → δ} : (Ctx.of (Recorded v)).Le (.of ι) (·.1.1) :=
  Ctx.Le.call Poly.self.val.fst

/-- The value is read from the record. -/
theorem Recorded.read {δ : Type} [Enc δ] {v : ι → δ} : Poly (.of (Recorded v)) fun p => v p.1.1 :=
  Poly.self.val.snd.congr (·.2)

/-- The condition for the parameters with `R`. -/
abbrev Cond.on (Hyp : Cond ι) (R : ι → Prop) : Cond {i // R i} := fun w => Hyp (w.1.1, w.2)

theorem poly_sub_val {R : ι → Prop} : Poly (.of {i // R i}) fun i => i.1 := by poly

theorem le_sub_val {R : ι → Prop} : (Ctx.of {i // R i}).Le (.of ι) fun i => i.1 := Ctx.Le.call poly_sub_val

theorem poly_on {R : ι → Prop} {δ : Type} [Enc δ] {x : ι → δ} (h : Poly (.of ι) x) :
    Poly (.of {i // R i}) fun i => x i := h.le le_sub_val

theorem polyU_on {R : ι → Prop} {n : ι → ℕ} (h : PolyU (.of ι) n) : PolyU (.of {i // R i}) fun i => n i :=
  h.le le_sub_val

section
variable [HMode] [Phase] [Among]

/-- On the inputs with `inst`, an algorithm follows the printed algorithm `P` and makes at most `c i` coherent calls
and polynomially many other steps, for every box; if the box satisfies `Hyp`, the laws of its outputs satisfy `Goal`,
also if the circuits of a run are carried out with errors that add up to at most `s`. -/
@[expose] def ToAlg (Hyp : Cond ι) (inst : ∀ i, I i → Prop) (Goal : ∀ i, RandomFunction (I i) (O i) → Prop) (c : ι → ℕ)
    (P : ∀ i (x : I i), Printed (Option (O i x))) (s : ℝ≥0 := tolerance) : Prop :=
  PolyU (.of ι) c ∧ ∃ G, HDoes (RedCtx inst) (·.1.2.1.n) (·.1.2.2.n) (fun _ => 1) (fun z => c z.1.1)
    (fun z _ => P z.1.1 z.2.1) G s ∧
      ∀ w β (W : RandomFunction (I w.1) (O w.1)), Among.ok β.env → Hyp w β → (∀ x hx, G ⟨w, x, hx⟩ β (W x)) → Goal w.1 W

omit [Enc ι] [∀ i, Enc (I i)] [∀ i x, Enc (O i x)] [HMode] [Phase] [Among] in
/-- Laws on some inputs are completed by laws on the others. -/
private theorem exists_orc {i} {G : ∀ x, inst i x → PMF (Option (O i x)) → Prop} (law : ∀ x hx, ∃ μ, G x hx μ)
    {R : I i → Prop} {W : RandomFunction (I i) (O i)} (given : ∀ x hx, R x → G x hx (W x)) :
    ∃ W' : RandomFunction (I i) (O i), (∀ x hx, G x hx (W' x)) ∧ ∀ x, R x → W' x = W x := by
  classical
  choose μ good using law
  refine ⟨fun x => if R x then W x else if hx : inst i x then μ x hx else .pure none, fun x hx => ?_,
    fun x hx => ite_eq_left hx⟩
  beta_reduce
  split
  exacts [given x hx ‹_›, by simpa only [hx, dite_true] using good x hx]

namespace ToAlg

section
variable {A : ∀ i, Search (I i) (O i)} {p : ∀ i, I i → ℝ}

/-- Search problems. -/
theorem of_does (calls : PolyU (.of ι) c) (h : HDoes (RedCtx inst) (·.1.2.1.n) (·.1.2.2.n) (fun _ => 1)
      (fun z => c z.1.1) (fun z _ => P z.1.1 z.2.1)
      (fun z β μ => Hyp z.1 β → (A z.1.1).IsInstance z.2.1 → p z.1.1 z.2.1 ≤ (A z.1.1).wins z.2.1 μ) s)
    (sub : ∀ i x, (A i).IsInstance x → inst i x := by exact fun _ _ => id) :
    ToAlg Hyp inst (fun i => Wins (A i) (p i)) c P s :=
  ⟨calls, _, h, fun _ _ _ _ hβ wins x hx => wins x (sub _ x hx) hβ hx⟩

/-- The algorithm is run on computed parameters and inputs. -/
theorem does (h : ToAlg Hyp inst (fun i => Wins (A i) (p i)) c P s) {Γ : Ctx} {w : Γ.ι → Par ι} {x : ∀ j, I (w j).1}
    (hw : Γ.Le (ParCtx ι) w) (hx : Poly Γ x) (hi : ∀ j, inst (w j).1 (x j)) :
    HDoes Γ (fun j => (w j).2.1.n) (fun j => (w j).2.2.n) (fun _ => 1) (fun j => c (w j).1) (fun j _ => P (w j).1 (x j))
      (fun j β μ => Hyp (w j) β → (A (w j).1).IsInstance (x j) → p (w j).1 (x j) ≤ (A (w j).1).wins (x j) μ) s := by
  classical
  obtain ⟨-, G, h, goal⟩ := h
  refine (h.le (le_red hw hx hi)).imp' fun j β μ env _ good hβ inst => ?_
  obtain ⟨W, all, same⟩ := exists_orc (fun y hy => h.exists_law ⟨w j, y, hy⟩ β env) (R := (· = x j))
    (W := Function.update (fun _ => .pure none) (x j) μ) (by rintro _ _ rfl; rwa [Function.update_self])
  simpa only [same _ rfl, Function.update_self] using goal (w j) β W env hβ all _ inst

/-- No call is made. -/
theorem alone {r : ∀ i x, Alg noInterface (Option (O i x))}
    (time : Brisk (RedCtx fun i => (A i).IsInstance) (fun _ => ⊤) fun z => r z.1.1 z.2.1) (calls : PolyU (.of ι) c)
    (le : ∀ i x, p i x ≤ 1) (sol : ∀ i x, (A i).IsInstance x → (r i x).Sure ⊤ (∃ y ∈ ·, (A i).IsSolution x y)) :
    ToAlg Hyp (fun i => (A i).IsInstance) (fun i => Wins (A i) (p i)) c fun i x => .alone (r i x) :=
  .of_does calls <| (HDoes.alone time fun z => sol _ _ z.2.2).imp'
    (fun _ _ _ _ all _ _ _ => (le ..).trans (PMF.pr_eq_one all).ge) fun _ _ _ => trivial

end

/-- Other parameters, a stronger hypothesis, fewer inputs, a weaker goal, more calls. -/
theorem comp (h : ToAlg Hyp inst Goal c P s) {φ : ι' → ι} (hφ : Poly (.of ι') φ) {Hyp' : Cond ι'}
    {inst' : ∀ i, I (φ i) → Prop} {Goal' : ∀ i, RandomFunction (I (φ i)) (O (φ i)) → Prop} {c' : ι' → ℕ}
    (hyp : ∀ w β, Hyp' w β → Hyp (φ w.1, w.2) β) (hi : ∀ i x, inst' i x → inst (φ i) x)
    (goal : ∀ i W W', Goal (φ i) W → (∀ x, inst' i x → W' x = W x) → Goal' i W')
    (hc : PolyU (.of ι') c') (le : ∀ i, c (φ i) ≤ c' i) : ToAlg Hyp' inst' Goal' c' (fun i => P (φ i)) s := by
  obtain ⟨-, G, h, reached⟩ := h
  have par : (RedCtx inst').Le (ParCtx ι') fun z => z.1 := red_par (I := fun i => I (φ i))
  have moved := h.le (le_red (Γ := RedCtx inst') (w := fun z => (φ z.1.1, z.1.2)) (x := fun z => z.2.1)
    (par.reparam (hφ.le (.call par.param))) .var fun z => hi _ _ z.2.2)
  refine ⟨hc, _, moved.calls fun _ => le _, fun w β W' env hβ hW' => ?_⟩
  obtain ⟨W, all, same⟩ := exists_orc (fun x hx => h.exists_law ⟨(φ w.1, w.2), x, hx⟩ β env) (R := inst' w.1)
    fun x _ hx => hW' x hx
  exact goal _ W W' (reached (φ w.1, w.2) β W env (hyp w β hβ) all) fun x hx => (same x hx).symm

/-- Another description of the printed algorithm. -/
theorem text (h : ToAlg Hyp inst Goal c P s) (le : ∀ i x ⦃a o⦄ (𝓢 : Socket a o) s, P i x 𝓢 s → P' i x 𝓢 s) :
    ToAlg Hyp inst Goal c P' s :=
  h.imp_right <| .imp fun _ => .imp_left (·.text fun _ _ _ _ => le _ _ _ _)

/-- The algorithm followed by a polynomial-time function of its output. -/
theorem map {O' : ∀ i, I i → Type} [∀ i x, Enc (O' i x)] (h : ToAlg Hyp inst Goal c P s)
    {f : ∀ i x, Option (O i x) → Option (O' i x)}
    (hf : Poly ((RedCtx inst).all fun z => Option (O z.1.1 z.2.1)) fun z => f z.1.1.1 z.1.2.1 z.2.1)
    {Goal' : ∀ i, RandomFunction (I i) (O' i) → Prop}
    (goal : ∀ i W W', Goal i W → (∀ x, inst i x → W' x = (W x).map (f i x)) → Goal' i W') :
    ToAlg Hyp inst Goal' c (fun i x => (P i x).within fun t => t.bind fun o => .pure (f i x o)) s := by
  obtain ⟨hc, G, h, reached⟩ := h
  refine ⟨hc, _, (h.map hf).imp (fun _ _ _ => id) fun _ _ _ => trivial, fun w β W' env hβ hW' => ?_⟩
  obtain ⟨W, all, -⟩ := exists_orc (G := fun x hx μ => G ⟨w, x, hx⟩ β μ ∧ W' x = μ.map (f w.1 x)) hW' (R := ⊥)
    (W := fun _ => .pure none) nofun
  exact goal _ W W' (reached w β W env hβ fun x hx => (all x hx).1) fun x hx => (all x hx).2

/-- A text `u` makes records and returns a value `v` that depends on the parameter; the algorithm has it among its
parameters. -/
theorem noted {δ : Type} [Enc δ] {v : ι → δ} {u : ι → Alg holeSig δ} {Q : ∀ i (x : I i), Printed (Option (O i x))}
    (hu : Brisk (.of ι) (fun _ => holeAns) u) (out : ∀ i, (u i).Sure holeAns (· = v i))
    (idle : ∀ i (E : Fn holeSig) τ f, (u i).wp E τ f = f (v i)) (hc : PolyU (.of ι) c)
    (h : ToAlg (ι := Recorded v) (I := fun p => I p.1.1) (O := fun p => O p.1.1)
      (fun w => Hyp (w.1.1.1, w.2)) (fun p => inst p.1.1) (fun p => Goal p.1.1) (fun p => c p.1.1)
      (fun p => Q p.1.1) s)
    (follows : ∀ i x a o 𝓑 T, FollowsAt a o (Q i x) T 𝓑 (𝓑.socket a o) →
      FollowsAt a o (P i x) ((u i).bind fun _ => T) 𝓑 (𝓑.socket a o)) : ToAlg Hyp inst Goal c P s := by
  obtain ⟨-, G, h, reached⟩ := h
  let φ (i : ι) : Recorded v := ⟨(i, v i), rfl⟩
  have par : (RedCtx inst).Le (ParCtx ι) fun z => z.1 := red_par
  have held : Poly ((RedCtx inst).ext (fun _ => δ) fun z y => y = v z.1.1) fun p => v p.1.1.1 := Poly.var.congr (·.2.2)
  have rest := h.le (le_red (Γ := (RedCtx inst).ext (fun _ => δ) fun z y => y = v z.1.1)
    (w := fun p => (φ p.1.1.1, p.1.1.2)) (par.ext.reparam ((par.param.weaken.mk held).of_enc fun _ => rfl))
    Poly.var.weaken (·.1.2.2))
  exact ⟨hc, fun z => G ⟨(φ z.1.1, z.1.2), z.2⟩, .noted (hu.le (.call par.param)) (fun _ => out _) (fun _ => idle _)
    rest fun _ => follows _ _ _ _, fun w => reached (φ w.1, w.2)⟩

/-- The same for one printed line. -/
theorem stored {δ : Type} [Enc δ] {v : ι → δ} {Q : ∀ i, δ → ∀ x : I i, Printed (Option (O i x))} (line : List ℕ)
    (hv : Poly (.of ι) v) (h : ToAlg (ι := Recorded v) (I := fun p => I p.1.1) (O := fun p => O p.1.1)
      (fun w => Hyp (w.1.1.1, w.2)) (fun p => inst p.1.1) (fun p => Goal p.1.1) (fun p => c p.1.1)
      (fun p => Q p.1.1 (v p.1.1)) s) : ToAlg Hyp inst Goal c (fun i x => stored line (v i) (Q i · x)) s :=
  have hφ : Poly (.of ι) fun i => (⟨(i, v i), rfl⟩ : Recorded v) := (Poly.self.mk hv).of_enc fun _ => rfl
  .noted (.step line hv) (fun _ _ => out_step.1) (fun _ _ _ _ => wp_step ..) (h.1.le (.call hφ)) h
    fun _ _ _ _ _ _ => followsAt_stored

/-- A case distinction on the parameters. -/
theorem dite {R : ι → Prop} [DecidablePred R] (hR : Poly (.of ι) R) (hc : PolyU (.of ι) c)
    (h₁ : ToAlg (I := fun i : {i // R i} => I i) (O := fun i => O i) (Hyp.on R) (fun i => inst i) (fun i => Goal i)
      (fun i => c i) (fun i => P i) s)
    (h₂ : ToAlg (I := fun i : {i // ¬R i} => I i) (O := fun i => O i) (Hyp.on (¬R ·)) (fun i => inst i)
      (fun i => Goal i) (fun i => c i) (fun i => P i) s) : ToAlg Hyp inst Goal c P s := by
  obtain ⟨-, G₁, h₁, reached₁⟩ := h₁
  obtain ⟨-, G₂, h₂, reached₂⟩ := h₂
  have part (R : ι → Prop) := le_red (Γ := (RedCtx inst).sub fun z => R z.1.1) (I := fun i : {i // R i} => I i)
    (inst := fun i => inst i) (w := fun z => (⟨z.1.1.1, z.2⟩, z.1.1.2)) (x := fun z => z.1.2.1)
    (red_par.sub.reparam (red_par.param.weakenSub.of_enc fun _ => rfl)) Poly.var.weakenSub fun z => z.1.2.2
  refine ⟨hc, fun z β μ => (∀ h, G₁ ⟨(⟨_, h⟩, z.1.2), z.2⟩ β μ) ∧ ∀ h, G₂ ⟨(⟨_, h⟩, z.1.2), z.2⟩ β μ,
    .cases (hR.le (.call red_par.param)) ((h₁.le (part R)).imp fun z _ _ good => ⟨fun _ => good, (absurd z.2 ·)⟩)
      ((h₂.le (part (¬R ·))).imp fun z _ _ good => ⟨(absurd · z.2), fun _ => good⟩), fun w β W env hβ hW => ?_⟩
  by_cases h : R w.1
  exacts [reached₁ (⟨w.1, h⟩, w.2) β W env hβ fun x hx => (hW x hx).1 h,
    reached₂ (⟨w.1, h⟩, w.2) β W env hβ fun x hx => (hW x hx).2 h]

end ToAlg

/-! ## Units -/

/-- The units `U w` are circuits of the constructions `B`; with at most `c` calls they turn a box with `Hyp` into a box
with `Post`. -/
structure Units (Hyp Post : Cond ι) (c : ι → ℕ) (a' o' : Par ι → ℕ) (B : ι → Construction)
    (U : ∀ w, HUnit (a' w) (o' w)) : Prop where
  ins : PolyU (ParCtx ι) a'
  outs : PolyU (ParCtx ι) o'
  poly : Poly (ParCtx ι) U
  cost : PBd (ParCtx ι) fun w => (U w).cost
  count : PolyU (.of ι) c
  wf : ∀ w, (U w).WF w.2.1.n w.2.2.n
  calls : ∀ w, (U w).calls ≤ c w.1
  post : ∀ w β, Among.ok β.env → Hyp w β → Post (w.1, ⟨a' w⟩, ⟨o' w⟩) ((U w).box (wf w) β)
  builds : ∀ w, Builds w.2.1.n w.2.2.n (B w.1) (U w)

theorem Units.mono {Hyp' Post Post' : Cond ι} {c' a' o' B U}
    (h : Units Hyp Post c a' o' B U) (hyp : ∀ w β, Hyp' w β → Hyp w β) (post : ∀ w β, Post w β → Post' w β)
    (hc : PolyU (.of ι) c') (le : ∀ i, c i ≤ c' i) : Units Hyp' Post' c' a' o' B U :=
  { h with
    count := hc
    calls w := (h.calls w).trans (le _)
    post w β env hβ := post _ _ (h.post w β env (hyp w β hβ)) }

theorem Units.hunits {Post : Cond ι} {a' o' B U} (h : Units Hyp Post c a' o' B U) :
    HUnits (ParCtx ι) (·.2.1.n) (·.2.2.n) (c ·.1) (fun w _ => B w.1)
      (fun w β β' => Hyp w β → Post (w.1, ⟨a' w⟩, ⟨o' w⟩) β') U := ⟨h.poly, h.cost, h.wf, h.calls, h.builds, h.post⟩

/-- The units are written down, and the algorithm calls them. -/
theorem ToAlg.fillWriting [Alphabet] [Alphabet.Built] {Hyp₀ : Cond ι} {c₀ a' o' U B} (line : List ℕ)
    (h : ToAlg Hyp inst Goal c P s) (hU : Units Hyp₀ Hyp c₀ a' o' B U)
    (emb : ∀ w β β' e, HBox.Emb β β' e → Hyp w β → Hyp w β') (ok : Template Alphabet.G → Prop := ⊤)
    (shape : ∀ [Spelling Alphabet.G] w, ok ((U w).template Alphabet.G) := by exact fun _ => trivial) :
    ToAlg Hyp₀ inst Goal (fun i => c i * c₀ i) (fun i x => (P i x).afterWriting line (B i) ok) s := by
  obtain ⟨hc, G, h, reached⟩ := h
  obtain ⟨v, U', record, units⟩ := hU.hunits.exists_written
    (fun _ _ _ _ e post same hβ => emb _ _ _ e same (post hβ)) ok shape
  have le : (RedCtx inst).Le (ParCtx ι) (·.1) := red_par
  have read :=
    units.le (Δ := (RedCtx inst).ext (fun _ => BinaryTree) fun z x => x = v z.1) (φ := fun p => ⟨p.1.1, _, rfl⟩)
    (le.ext.cut (Poly.var.congr (·.2.2)) fun _ => rfl)
  have applied := HDoes.afterWritten (Γ := RedCtx inst) (a := (·.1.2.1.n)) (o := (·.1.2.2.n)) (c := (c ·.1.1))
    (c' := (c₀ ·.1.1)) (N := fun _ => 1) (P := fun z => P z.1.1 z.2.1) (R := ⊤) (B := (B ·.1.1)) (U := (U' ·.1))
    (G := fun z => G ⟨(z.1.1, ⟨a' z.1⟩, ⟨o' z.1⟩), z.2⟩)
    (Post := fun z β β' => Hyp₀ z.1 β → Hyp (z.1.1, ⟨a' z.1⟩, ⟨o' z.1⟩) β') line
    (fun {_ φ} given ins outs => h.le (le_red (w := fun j => ((φ j).1.1, ⟨a' (φ j).1⟩, ⟨o' (φ j).1⟩))
      (le_par (le.param.le given) ins outs) (Poly.var.le given) fun j => (φ j).2.2)) (record.le le) read
  exact ⟨hc.un_mul hU.count, _, applied,
    fun w β W env hβ => reached (w.1, ⟨a' w⟩, ⟨o' w⟩) _ W env (units.post ⟨w, _, rfl⟩ β env hβ)⟩

/-- A box with `Hyp₀` yields a box with `Hyp` and `b` input qubits that contains at most `c` copies of it, by the
construction `B`. -/
@[expose] def ToBox (Hyp₀ Hyp : Cond ι) (c b : ι → ℕ) (B : ι → Construction) : Prop :=
  ∃ o' U, Units Hyp₀ Hyp c (fun w => b w.1) o' B U

section
variable {Hyp₀ Hyp₀' Hyp Hyp' Post : Cond ι} {c c' c₀ b b₀ : ι → ℕ} {B B' B₀ : ι → Construction}

theorem ToBox.mono (h : ToBox Hyp₀ Hyp c b B) (h₀ : ∀ w β, Hyp₀' w β → Hyp₀ w β)
    (h₁ : ∀ w β, Hyp w β → Hyp' w β) (hc : PolyU (.of ι) c') (le : ∀ i, c i ≤ c' i) : ToBox Hyp₀' Hyp' c' b B :=
  have ⟨o', U, units⟩ := h
  ⟨o', U, units.mono h₀ h₁ hc le⟩

theorem ToBox.built (h : ToBox Hyp₀ Hyp c b B)
    (le : ∀ i ⦃a o⦄ (𝓢 : Socket a o) ⦃a' o'⦄ (𝓤 : Socket a' o'), B i 𝓢 𝓤 → B' i 𝓢 𝓤) : ToBox Hyp₀ Hyp c b B' :=
  have ⟨o', U, units⟩ := h
  ⟨o', U, { units with builds w := (units.builds w).mono fun 𝓢 𝓤 => le w.1 𝓢 𝓤 }⟩

/-- Other parameters. -/
theorem ToBox.comp (h : ToBox Hyp₀ Hyp c b B) {κ : Type} [Enc κ] {φ : κ → ι} (hφ : Poly (.of κ) φ) :
    ToBox (fun w => Hyp₀ (φ w.1, w.2)) (fun w => Hyp (φ w.1, w.2)) (fun j => c (φ j)) (fun j => b (φ j))
      fun j => B (φ j) :=
  have ⟨_, _, units⟩ := h
  have le : (ParCtx κ).Le (ParCtx ι) fun w => (φ w.1, w.2) := Ctx.Le.refl.reparam (hφ.le par_le)
  ⟨_, _, units.ins.le le, units.outs.le le, units.poly.le le, units.cost.le le, units.count.le (.call hφ),
    fun w => units.wf (φ w.1, w.2), fun _ => units.calls _, fun w => units.post (φ w.1, w.2),
    fun w => units.builds (φ w.1, w.2)⟩

/-- The inner units are put in for the copies in the outer box. -/
theorem ToBox.fillUnits (outer : ToBox Hyp Post c b B) {a₀ o₀ T} (inner : Units Hyp₀ Hyp c₀ a₀ o₀ B₀ T)
    (emb : ∀ w β β' e, HBox.Emb β β' e → Post w β → Post w β') :
    ToBox Hyp₀ Post (fun i => c i * c₀ i) b
      fun i _ _ 𝓢 _ _ 𝓤 => ∃ (a' o' : ℕ) (𝓢' : Socket a' o'), B₀ i 𝓢 𝓢' ∧ B i 𝓢' 𝓤 := by
  obtain ⟨o', S, outer⟩ := outer
  let φ (w : Par ι) : Par ι := (w.1, ⟨a₀ w⟩, ⟨o₀ w⟩)
  have hφ : (ParCtx ι).Le (ParCtx ι) φ := le_par par_fst inner.ins inner.outs
  have widths {P} (unit : Poly ((ParCtx ι).ext (fun w => HUnit (a₀ w) (o₀ w)) P) fun p => T p.1) :
      ((ParCtx ι).ext _ P).Le (ParCtx ι) fun p => φ p.1 := le_par par_fst.weaken unit.hunit_a unit.hunit_o
  refine ⟨fun w => o' (φ w), fun w => (S (φ w)).fill (T w),
    { ins := outer.ins
      outs := outer.outs.le hφ
      poly := inner.poly.share fun unit =>
        (outer.poly.le (widths unit)).hunit_fill unit inner.cost.weaken
          (wires := (outer.cost.le hφ).weaken.of_le fun _ => by unfold HUnit.cost; omega)
      cost := (((PBd.const 16).mul (outer.cost.le hφ)).mul ((PBd.const 1).add inner.cost)).of_le
        fun _ => HUnit.cost_fill_le
      count := outer.count.un_mul inner.count
      wf := fun w => (outer.wf _).fill (inner.wf w)
      calls := fun w => HUnit.calls_fill.trans_le (Nat.mul_le_mul (outer.calls _) (inner.calls w))
      post := fun w β env hβ => ?_
      builds := fun w => ((outer.builds (φ w)).fill (outer.wf _) (inner.wf w) (inner.builds w)).mono
        fun _ _ built => ⟨_, _, built⟩ }⟩
  obtain ⟨_, same⟩ := HUnit.emb_fill (outer.wf (φ w)) (inner.wf w) β
  exact emb _ _ _ _ same (outer.post (φ w) _ env (inner.post w β env hβ))

theorem ToBox.fill (outer : ToBox Hyp Post c b B) (inner : ToBox Hyp₀ Hyp c₀ b₀ B₀)
    (emb : ∀ w β β' e, HBox.Emb β β' e → Post w β → Post w β') :
    ToBox Hyp₀ Post (fun i => c i * c₀ i) b
      fun i _ _ 𝓢 _ _ 𝓤 => ∃ (a' o' : ℕ) (𝓢' : Socket a' o'), B₀ i 𝓢 𝓢' ∧ B i 𝓢' 𝓤 :=
  have ⟨_, _, units⟩ := inner
  outer.fillUnits units emb

/-- A case distinction on the parameters. -/
theorem ToBox.dite {R : ι → Prop} [DecidablePred R] (hR : Poly (.of ι) R) (hc : PolyU (.of ι) c)
    (hb : PolyU (.of ι) b) (h₁ : ToBox (Hyp₀.on R) (Hyp.on R) (fun i => c i) (fun i => b i) fun i => B i)
    (h₂ : ToBox (Hyp₀.on (¬R ·)) (Hyp.on (¬R ·)) (fun i => c i) (fun i => b i) fun i => B i) :
    ToBox Hyp₀ Hyp c b B := by
  obtain ⟨o₁, U₁, units₁⟩ := h₁
  obtain ⟨o₂, U₂, units₂⟩ := h₂
  let U (w : Par ι) : Σ o', HUnit (b w.1) o' := if h : R w.1 then ⟨_, U₁ (⟨w.1, h⟩, w.2)⟩ else ⟨_, U₂ (⟨w.1, h⟩, w.2)⟩
  have left (w : Par ι) (h : R w.1) : U w = ⟨_, U₁ (⟨w.1, h⟩, w.2)⟩ := dite_eq_left h
  have right (w : Par ι) (h : ¬R w.1) : U w = ⟨_, U₂ (⟨w.1, h⟩, w.2)⟩ := dite_eq_right h
  have par : (ParCtx ι).Le (.of ι) (·.1) := par_le
  have part (R : ι → Prop) : ((ParCtx ι).sub fun w => R w.1).Le (ParCtx {i // R i}) fun w =>
      (⟨w.1.1, w.2⟩, w.1.2) := Ctx.Le.refl.sub.reparam (by poly [par_fst])
  have code : Poly (ParCtx ι) fun w => if h : R w.1 then enc (U₁ (⟨w.1, h⟩, w.2)) else enc (U₂ (⟨w.1, h⟩, w.2)) :=
    (hR.le par).dite (units₁.poly.le (part R)).enc (units₂.poly.le (part (¬R ·))).enc
  have poly : Poly (ParCtx ι) fun w => (U w).2 := code.of_enc fun w => by
    split
    · rw [left w ‹_›]; rfl
    · rw [right w ‹_›]; rfl
  have outs : PolyU (ParCtx ι) fun w => (U w).1 :=
    have widths :
        Poly (ParCtx ι) fun w => if h : R w.1 then UnaryNumber.mk (o₁ (⟨w.1, h⟩, w.2)) else ⟨o₂ (⟨w.1, h⟩, w.2)⟩ :=
      (hR.le par).dite (units₁.outs.le (part R)) (units₂.outs.le (part (¬R ·)))
    widths.congr fun w => by
      split
      exacts [congrArg (UnaryNumber.mk ·.1) (left w ‹_›).symm, congrArg (UnaryNumber.mk ·.1) (right w ‹_›).symm]
  have cost : PBd (ParCtx ι) fun w => (U w).2.cost :=
    ((units₁.cost.le (part R)).of_sub.max (units₂.cost.le (part (¬R ·))).of_sub).of_le fun w => by
      by_cases h : R w.1
      · rw [left w h]; simp [h]
      · rw [right w h]; simp [h]
  have each (w : Par ι) : ∃ wf : (U w).2.WF w.2.1.n w.2.2.n, (U w).2.calls ≤ c w.1 ∧
      (∀ β, Among.ok β.env → Hyp₀ w β → Hyp (w.1, ⟨b w.1⟩, ⟨(U w).1⟩) ((U w).2.box wf β)) ∧
      Builds w.2.1.n w.2.2.n (B w.1) (U w).2 := by
    by_cases h : R w.1
    · let v : Par {i // R i} := (⟨w.1, h⟩, w.2)
      exact left w h ▸ ⟨units₁.wf v, units₁.calls v, units₁.post v, units₁.builds v⟩
    · let v : Par {i // ¬R i} := (⟨w.1, h⟩, w.2)
      exact right w h ▸ ⟨units₂.wf v, units₂.calls v, units₂.post v, units₂.builds v⟩
  choose wf calls post builds using each
  exact ⟨_, _, hb.le par, outs, poly, cost, hc, wf, calls, post, builds⟩

/-- The same for boxes that exist for all parameters. -/
theorem ToBox.ite (h : ToBox Hyp₀ Hyp c b B) (h' : ToBox Hyp₀' Hyp c b B') {R : ι → Bool}
    (hR : Poly (.of ι) R) (hb : PolyU (.of ι) b) :
    ToBox (fun w β => bif R w.1 then Hyp₀ w β else Hyp₀' w β) Hyp c b fun i => if R i then B i else B' i := by
  obtain ⟨_, _, units⟩ := id h
  refine .dite (R := (R · = true)) hR.eq_true units.count hb ?_ ?_
  · exact ((h.comp poly_sub_val).mono (fun w _ hβ => by simpa [Cond.on, w.1.2] using hβ) (fun _ _ => id)
      (polyU_on units.count) fun _ => le_rfl).built fun i _ _ _ _ _ _ built => by rwa [ite_eq_left i.2]
  · exact ((h'.comp poly_sub_val).mono (fun w _ hβ => by simpa [Cond.on, w.1.2] using hβ) (fun _ _ => id)
      (polyU_on units.count) fun _ => le_rfl).built fun i _ _ _ _ _ _ built => by rwa [ite_eq_right i.2]

end

/-- A classical reduction: the box is run. -/
theorem ToAlg.of_fast {J : ι → Type} {R : ∀ i, J i → Type} [∀ i, Enc (J i)] [∀ i x, Enc (R i x)] [∀ i x, Dec (R i x)]
    {s : ∀ i (x : I i), Alg (Ask (J i) (R i)) (Option (O i x))} {bd : ∀ i, I i → J i → ℕ}
    (fast : Fast ((Ctx.of ι).ext I inst) (fun z => bd z.1 z.2.1) fun z => s z.1 z.2.1) (hc : PolyU (.of ι) c)
    (calls : ∀ i x, inst i x → (s i x).total (askAns (bd i x)) (Sum.elim 0 1) ≤ c i)
    (goal : ∀ w β, Hyp w β → ∀ W : RandomFunction (I w.1) (O w.1),
      (∀ x, inst w.1 x → (s w.1 x).Dist (askLaws (bd w.1 x) (β.orc (J w.1) (R w.1)).spec) (W x)) → Goal w.1 W) :
    ToAlg Hyp inst Goal c (fun i x => .asking (bd i x) (s i x)) 0 := by
  have le : (RedCtx inst).Le ((Ctx.of ι).ext I inst) fun z => ⟨z.1.1, z.2.1, z.2.2⟩ :=
    (Ctx.Le.call red_par.param).cut .var _
  obtain ⟨E, -, hE⟩ := fast.events
  refine ⟨hc, fun z β => (s z.1.1 z.2.1).Dist (askLaws (bd z.1.1 z.2.1) (β.orc (J z.1.1) (R z.1.1)).spec),
    .of_dist ((fast.le le).hole (red_par (I := I)).ins (red_par (I := I)).outs fun z => calls _ _ z.2.2)
    (fun _ => .asking _ _) fun z β _ _ law => ?_, fun w β W _ hβ => goal w β hβ W⟩
  obtain ⟨μ, hμ⟩ := exists_dist_ask (hE ⟨_, z.2⟩) (β.orc (J z.1.1) (R z.1.1))
  exact (hμ.hole_query β).unique law ▸ hμ

/-- Fact 2.2, in the variant of the proof of Lemma 18.8: unitary implementations for the inputs of size at most `b`. -/
theorem ToAlg.exists_units [∀ i, Enc.Injective (I i)] [∀ i x, Enc.Injective (O i x)] [HSlot.Listed]
    (h : ToAlg Hyp inst Goal c P s) {b : ι → ℕ} (hb : PolyU (.of ι) b) {Post : Cond ι}
    (fit : ∀ i o (β : HBox (b i) o) W, β.Plain → Goal i W →
      (∀ x, inst i x → bitSize x ≤ b i → β.orc _ _ x = W x) → Post (i, ⟨b i⟩, ⟨o⟩) β)
    (allow : HMode.allow := by trivial) :
    ∃ o' U, Units (fun w β => β.Plain ∧ Hyp w β) Post (fun i => 2 * c i) (fun w => b w.1) o'
      (fun i => implementation (P i) fun x => inst i x ∧ bitSize x ≤ b i) U := by
  obtain ⟨hc, G, ⟨t, h⟩, reached⟩ := h
  have le : (ParCtx ι).Le (.of ι) (·.1) := par_le
  have fast := h.fast.le (le_red (Γ := RedCtx fun i x => inst i x ∧ bitSize x ≤ b i) red_par .var fun z => z.2.2.1)
  obtain ⟨m, hm, implement⟩ := HFast.exists_universal (Γ := ParCtx ι) (P := fun w x => inst w.1 x ∧ bitSize x ≤ b w.1)
    (O := fun w => O w.1) fast ok_par par_ins par_outs (.list_replicate (hc.le le) (.const false))
    fast.flags_sublist_replicate (hb.le le) (fun _ _ h => h.2) allow
  obtain ⟨U, hU, cost, unit⟩ := implement m hm fun _ => le_rfl
  choose wf calls dist makes using unit
  refine ⟨m, U, hb.le le, hm, hU, cost, by poly, wf,
    fun w => (calls w).1.trans_eq (congrArg (2 * ·) List.length_replicate), fun w β env hβ => ?_,
    fun w => makes w _ fun x hx => h.follows ⟨w, x, hx.1⟩⟩
  obtain ⟨W, all, same⟩ := exists_orc (fun x hx => (h.exists_law ⟨w, x, hx⟩ β env).imp fun _ => And.right)
    (R := (bitSize · ≤ b w.1)) fun x hx hb => h.goal ⟨w, x, hx⟩ β env _ (dist w (wf w) β x ⟨hx, hb⟩).within
  exact fit _ _ _ W (HUnit.plain_box _ hβ.1) (reached w β W env hβ.2 all) fun x _ hb => (same x hb).symm

/-- Fact 2.2, last sentence: the unitary implementation of a classical reduction with `c` runs contains `c` copies. -/
theorem Units.of_fast [∀ i, Enc.Injective (I i)] [∀ i x, Enc.Injective (O i x)] [HSlot.Listed] {J : ι → Type}
    {R : ∀ i, J i → Type} [∀ i, Enc (J i)] [∀ i x, Enc (R i x)] [∀ i x, Dec (R i x)]
    {s : ∀ i (x : I i), Alg (Ask (J i) (R i)) (Option (O i x))} {bd : ∀ i, I i → J i → ℕ}
    (fast : Fast ((Ctx.of ι).ext I inst) (fun z => bd z.1 z.2.1) fun z => s z.1 z.2.1) (hc : PolyU (.of ι) c)
    (calls : ∀ i x, inst i x → (s i x).total (askAns (bd i x)) (Sum.elim 0 1) ≤ c i)
    (goal : ∀ w β, Hyp w β → ∀ W : RandomFunction (I w.1) (O w.1),
      (∀ x, inst w.1 x → (s w.1 x).Dist (askLaws (bd w.1 x) (β.orc (J w.1) (R w.1)).spec) (W x)) → Goal w.1 W)
    {b : ι → ℕ} (hb : PolyU (.of ι) b) {Post : Cond ι}
    (fit : ∀ i o (β : HBox (b i) o) W, β.Plain → Goal i W →
      (∀ x, inst i x → bitSize x ≤ b i → β.orc _ _ x = W x) → Post (i, ⟨b i⟩, ⟨o⟩) β)
    (allow : HMode.allow := by trivial) (copies : ι → List Bool → Prop := fun _ => ⊤)
    (listed : ∀ i, copies i (.replicate (c i) false) := by exact fun _ => trivial) :
    ∃ o' U, Units (fun w β => β.Plain ∧ Hyp w β) Post c (fun w => b w.1) o' (fun i =>
      implementation (fun x => .asking (bd i x) (s i x)) (fun x => inst i x ∧ bitSize x ≤ b i) (copies i)) U ∧
      ∀ w, (U w).OnFixed := by
  have le : (ParCtx ι).Le (.of ι) (·.1) := par_le
  obtain ⟨E, -, hE⟩ := fast.events
  have small : (RedCtx fun i x => inst i x ∧ bitSize x ≤ b i).Le ((Ctx.of ι).ext I inst)
      fun z => ⟨z.1.1, z.2.1, z.2.2.1⟩ := (Ctx.Le.call red_par.param).cut .var _
  have runs := (fast.le small).hole (red_par (I := I)).ins (red_par (I := I)).outs fun z => calls _ _ z.2.2.1
  obtain ⟨m, hm, implement⟩ := HFast.exists_universal (Γ := ParCtx ι) (P := fun w x => inst w.1 x ∧ bitSize x ≤ b w.1)
    (O := fun w => O w.1) (t := fun z => (s z.1.1 z.2.1).subst (Hole.query _ _ (bd z.1.1 z.2.1))) runs ok_par
    par_ins par_outs (Poly.list_replicate (hc.le le) (.const false))
    (fun z _ _ => Hole.flags_query (runs.calls z)) (hb.le le) (fun _ _ h => h.2) allow (copies ·.1)
    fun w t => (Hole.directions_schedule t _).symm ▸ listed w.1
  obtain ⟨U, hU, cost, unit⟩ := implement m hm fun _ => le_rfl
  choose wf count dist makes using unit
  refine ⟨m, U, ⟨hb.le le, hm, hU, cost, hc, wf, fun w => (count w).1.trans_eq List.length_replicate,
    fun w β env hβ => ?_, fun w => makes w _ fun x _ => .asking (bd w.1 x) (s w.1 x)⟩, fun w => (count w).2⟩
  obtain ⟨W, law, -⟩ := exists_orc (fun x hx => exists_dist_ask (hE ⟨w.1, x, hx⟩) (β.orc (J w.1) (R w.1))) (R := ⊥)
    (W := fun _ => .pure none) nofun
  exact fit _ _ _ W (HUnit.plain_box _ hβ.1) (goal w β hβ.2 W law) fun x hx hb =>
    (dist w _ β x ⟨hx, hb⟩).unique ((law x hx).hole_query β)

end

/-! ## The programs -/

/-- `D w x β` holds of the laws of the output on `x`, if the circuits are carried out with small errors and the box `β`
stands among the gates `E`. These laws are near to laws that reach the goal; if errors are tolerated, each of them is
one of such laws. -/
structure Attains (Hyp : Cond ι) (Goal : ∀ i, RandomFunction (I i) (O i) → Prop) (s : ℝ≥0) (E : HEnv)
    (D : ∀ (w : Par ι) (x : I w.1), HBox w.2.1.n w.2.2.n → PMF (Option (O w.1 x)) → Prop) : Prop where
  near : ∀ w β, Hyp w β → β.env = E → ∃ W, Goal w.1 W ∧ ∀ x μ, D w x β μ → μ.totalVariation (W x) ≤ tolerance
  exact : ∀ w β, Hyp w β → β.env = E → tolerance ≤ s → ∀ x μ, D w x β μ → ∃ W, Goal w.1 W ∧ W x = μ

omit [Enc ι] [∀ i, Enc (I i)] [∀ i x, Enc (O i x)] in
/-- A reduction to a search problem wins on the input at hand, whichever law its output has there. -/
theorem Attains.le_wins {A : ∀ i, Search (I i) (O i)} {p : ∀ i, I i → ℝ} {E D}
    (h : Attains Hyp (fun i => Wins (A i) (p i)) tolerance E D) {w β} (hβ : Hyp w β) {x μ} (hμ : D w x β μ)
    (hx : (A w.1).IsInstance x) (env : β.env = E := by rfl) : p w.1 x ≤ (A w.1).wins x μ :=
  have ⟨_, wins, same⟩ := h.exact w β hβ env le_rfl x μ hμ
  same ▸ wins x hx

private theorem attains [HMode] [Phase] [Among] {G t E} (env : Among.ok E) (h : HRealizes (RedCtx inst) (·.1.2.1.n)
      (·.1.2.2.n) (fun _ => 1) (fun z => c z.1.1) (fun z _ => P z.1.1 z.2.1) G s ⊤ ⊤ t)
    (reached : ∀ w β (W : RandomFunction (I w.1) (O w.1)), Among.ok β.env → Hyp w β → (∀ x hx, G ⟨w, x, hx⟩ β (W x)) →
      Goal w.1 W) : Attains Hyp Goal s E fun w x β μ => ∃ hx, (t ⟨w, x, hx⟩).DistWithin β tolerance μ := by
  classical
  refine ⟨fun w β hβ e => ?_, fun w β hβ e le x μ ⟨hx, hμ⟩ => ?_⟩ <;> subst e
  · obtain ⟨W, law, -⟩ :=
      exists_orc (fun x hx => h.exists_law ⟨w, x, hx⟩ β env) (R := ⊥) (W := fun _ => .pure none) nofun
    exact ⟨W, reached w β W env hβ fun x hx => (law x hx).2, fun x _ ⟨hx, hμ⟩ => hμ.tv_le (h.fast.wf _) (law x hx).1⟩
  · obtain ⟨W, all, same⟩ := exists_orc (fun y hy => (h.exists_law ⟨w, y, hy⟩ β env).imp fun _ => And.right)
      (R := (· = x)) (W := Function.update (fun _ => .pure none) x μ)
      (by rintro _ _ rfl; rw [Function.update_self]; exact h.goal ⟨w, _, hx⟩ β env μ (hμ.mono le))
    exact ⟨W, reached w β W env hβ all, (same x rfl).trans (Function.update_self ..)⟩

variable [Gates.Matrices G] [Gates.Lawful G] [Enc G] [Gates.Turned G] [∀ i x, Enc.Injective (O i x)] {τ₀ : P02.Turns}
  (words : Words G τ₀)
  {P : Circuits → ∀ i (x : I i), Printed (Option (O i x))}
  (h : ∀ [HMode] [Phase] [Among] [τ : Circuits] [Circuits.Built] [HSlot.Listed] [Fact HMode.allow],
    ToAlg Hyp inst Goal c (P τ) s)
include words h

/-- The programs for a reduction that is built from any circuits for the rotations and phase shifts. A situation `j`
has a circuit, a parameter and an input; the first program is given `y`, the machine `y'`; both compute `u`. A further
program is given `y` and told `u`. -/
theorem exists_forms {κ : Type} {α α' : κ → Type} [∀ j, Enc (α j)] [∀ j, Enc (α' j)] {u k : κ → ℕ} {y : ∀ j, α j}
    {y' : ∀ j, α' j} {V : κ → QuantumCircuit G} {i : κ → ι} {x : ∀ j, I (i j)} (wf : ∀ j, (V j).WellFormed)
    (hx : ∀ j, inst (i j) (x j)) (hi : Poly (told u y) fun j => (i j, x j))
    (ins : PolyU (told u y) fun j => (V j).inputQubits) (outs : PolyU (told u y) fun j => (V j).outputQubits)
    (hk : PolyU (told u y) k) (known : (told u y').Le (told u y) id) (hV : Poly (told u y') V)
    (hu : Poly (untoldCtx u y) u) (hu' : Poly (untoldCtx u y') u) (pos : ∀ j, 1 ≤ u j) :
    ∃ᵈ (r : MadeA) (r' : MadeM) (e : ℕ), ∀ φ : Form,
    ∃ (E : HEnv) (D : _), Attains Hyp Goal s E D ∧ ∀ j, ∃ μ,
        D (i j, ⟨(V j).inputQubits⟩, ⟨(V j).outputQubits⟩) (x j) ((V j).box (wf j) (V j).blank E) μ ∧
        let W := (bitSize (y j) + u j + 2) ^ e
        let calls (ν) := (asker r.1).Coherent (u j) (y j) W (V j) G (c (i j)) W (· = ν)
        let follows := (asker r.1).Follows (y j) W (V j) G (P ⟨τ₀, .of G⟩ (i j) (x j))
        match φ with
        | .templates => (calls μ ∧ r.2.1.oalg.Coherent (u j) (y j) (V j) (c (i j))
            ((bitSize (y j) + u j + 2) ^ r.2.2) (· = μ) G) ∧ follows
        | .machine => (∀ good, r'.1.runner.Finds (u j) (y' j) good (μ.prob {o | ∃ z ∈ o, good z})) ∧
            r'.1.runner.FollowsOver (2⁻¹ ^ k j) (V j) (u j) (y' j) (P ⟨.machine, .of Crypto.Gate⟩ (i j) (x j))
        | .compiled => ((∀ good, r'.2.runner.Finds (u j) (y' j) good (μ.prob {o | good o})) ∧
            ∃ ν, calls ν ∧ μ.totalVariation ν ≤ 2⁻¹ ^ k j) ∧ follows := by
  let w j : Par ι := (i j, ⟨(V j).inputQubits⟩, ⟨(V j).outputQubits⟩)
  have hw : (told u y).Le (ParCtx ι) w := le_par hi.fst ins outs
  obtain ⟨-, _, ⟨t', machine⟩, reached'⟩ := @h .all .all .any ⟨.machine, .of Crypto.Gate⟩ Circuits.built_machine _ _
  have fast : HFast (told u y') (fun j => (V j).inputQubits) (fun j => (V j).outputQubits) (fun _ => 1)
      (fun j => c (i j))
      fun j => t' ⟨w j, x j, hx j⟩ := (HFast.le machine.1 (le_red hw hi.snd hx)).le known
  have digits : PolyU (told u y') fun j => k j + 7 := (hk.un_add (.const _)).le known
  obtain ⟨r', given⟩ := exists_passing (c := fun j => c (i j)) (t := fun j => t' ⟨w j, x j, hx j⟩) fast.weaken
    (.const 1) digits hV wf hu'
  obtain ⟨_, _, W, worded⟩ := words
  obtain ⟨-, _, ⟨t, over⟩, reached⟩ := @h (HMode.all.gates G) .none (.only _) ⟨τ₀, .of G⟩
    (Circuits.built_over (κ := ⟨τ₀, .of G⟩) worded rfl) _ ⟨trivial⟩
  let withGates := HMode.all.gates G
  let withoutT := Phase.none
  let among := Among.only (Letters.env G)
  have written := over.fast.le (le_red hw hi.snd hx)
  have more : PolyU (told u y') fun j => k j + 7 + 1 := digits.un_add (.const _)
  have marked := (written.le known).map (f := fun _ => some) Poly.var.some
  obtain ⟨T, raised, lifts⟩ := marked.exists_raised G (E := Letters.env G) QCtx.Ok.given more
  obtain ⟨r'', compiled⟩ := exists_passing (c := fun j => c (i j)) (t := T)
    (letI := HMode.all; letI := Phase.all; HFast.weaken raised) (.const 2) more hV wf hu'
  obtain ⟨⟨r, e⟩, called⟩ := exists_asking written (.const 1) wf hu pos
  choose ν law using fun j => written.exists_dist j ((V j).box (wf j) (V j).blank (Letters.env G))
  have calls j := ((called j).1 _ fun _ law' => law'.unique (law j)).calls_mono (min_le_left ..)
  have follows j := (called j).2 _ (over.follows ⟨w j, _, hx j⟩)
  have kitted : Gates.Kitted G := ⟨_, inferInstance⟩
  obtain ⟨r₀, e₀, exactly, -⟩ := exists_exactly written wf
  have toldCalls j : r₀.oalg.Coherent (u j) (y j) (V j) (c (i j)) ((bitSize (y j) + u j + 2) ^ e₀)
      (· = ν j) G :=
    have ⟨_, law', coherent⟩ := (exactly j).1
    coherent.mono le_rfl (one_mul _).le fun _ same => same.trans (law'.unique (law j))
  refine ⟨(r, r₀, e₀), (r', r''), e, fun
    | .templates =>
      ⟨_, _, attains rfl over reached, fun j => ⟨ν j, ⟨_, (law j).within⟩, ⟨calls j, toldCalls j⟩, follows j⟩⟩
    | .machine => ?_
    | .compiled => ⟨_, _, attains rfl over reached, fun j => ?_⟩⟩
  swap
  · obtain ⟨_, within, returns⟩ := (compiled j).1
    obtain ⟨_, -, events⟩ := written.events
    obtain ⟨μ, near, rfl⟩ := ((lifts j _ _ _ within).mono (s' := 2⁻¹ ^ (k j + 7))
      (by rw [pow_succ, ← mul_add]; norm_num)).of_map (events j)
    have marked (good : _ → Prop) : μ.prob {o | good o} ≤ (μ.map some).prob {o | ∃ y ∈ o, good y} :=
      (μ.pr_map ..).symm ▸ μ.pr_mono fun y fine => ⟨y, rfl, fine⟩
    exact ⟨μ, ⟨_, near.mono (half_pow_le_tolerance _)⟩,
      ⟨fun good => (returns good).mono (fun _ => id) (marked good), ν j, calls j,
      (near.tv_le (written.wf j) (law j)).trans (by simpa using half_pow_le le_self_add)⟩, follows j⟩
  · let onMachine := HMode.all
    let withT := Phase.all
    let any := Among.any
    refine ⟨.trivial, _, attains trivial machine reached', fun j => ?_⟩
    obtain ⟨μ, within, returns⟩ := (given j).1
    exact ⟨μ, ⟨_, within.mono (half_pow_le_tolerance _)⟩, returns,
      (given j).2 _ _ (half_pow_le le_self_add) (machine.follows ⟨w j, _, hx j⟩)⟩

omit h [Gates.Turned G] in
/-- For a reduction that needs no test and no exchange of registers: a program that is told `u`, is given `y` and writes
plain templates. -/
theorem exists_plain
    (h : ∀ [HMode] [Phase] [Among] [P02.Turns] [P02.Turns.Built], ∃ P, ToAlg Hyp inst Goal c P s)
    {κ : Type} {α : κ → Type} [∀ j, Enc (α j)] {u : κ → ℕ} {y : ∀ j, α j} {V : κ → QuantumCircuit G} {i : κ → ι}
    {x : ∀ j, I (i j)} (wf : ∀ j, (V j).WellFormed) (hx : ∀ j, inst (i j) (x j))
    (hi : Poly (told u y) fun j => (i j, x j)) (ins : PolyU (told u y) fun j => (V j).inputQubits)
    (outs : PolyU (told u y) fun j => (V j).outputQubits) :
    ∃ (R : PolyOracleProgram) (e : ℕ) (E : HEnv) (D : _), Attains Hyp Goal s E D ∧ ∀ j, ∃ μ,
      D (i j, ⟨(V j).inputQubits⟩, ⟨(V j).outputQubits⟩) (x j) ((V j).box (wf j) (V j).blank E) μ ∧
      R.RunsTemplates (u j) (y j) ((V j).spec G)
        (fun T => T.WellFormed (V j).inputQubits (V j).outputQubits ∧ T.Plain) (c (i j))
        ((bitSize (y j) + u j + 2) ^ e) (· = μ) := by
  obtain ⟨_, _, W, worded⟩ := words
  let plain := HMode.plain.gates G
  let withoutT := Phase.none
  let among := Among.only (Letters.env G)
  obtain ⟨_, -, _, ⟨t, over⟩, reached⟩ := @h plain .none among τ₀ (P02.Turns.Worded.built worded)
  have hw : (told u y).Le (ParCtx ι) fun j => (i j, ⟨(V j).inputQubits⟩, ⟨(V j).outputQubits⟩) :=
    le_par hi.fst ins outs
  have written := over.fast.le (le_red hw hi.snd hx)
  obtain ⟨r, runs⟩ := written.exists_runs G (E := Letters.env G)
  obtain ⟨e, cost⟩ := written.exists_cost_le
  refine ⟨r.oalg, e, _, _, attains rfl over reached, fun j => ?_⟩
  obtain ⟨μ, law⟩ := written.exists_dist j ((V j).box (wf j) (V j).blank (Letters.env G))
  obtain ⟨-, calls, size, run⟩ := (runs j).2 _ _ _ _ rfl rfl rfl (answers_box (wf j))
    (QuantumCircuit.total_spec (wf j) G)
  refine ⟨μ, ⟨_, law.within⟩, run _ (fun _ below => below.eq_of_dist law) _ fun _ _ h => ⟨h.template, h.plain_template⟩,
    calls, size _ ((cost j).trans (Nat.cast_le.2 ((one_mul _).trans_le ?_)))⟩
  gcongr
  exact leafCount_le_length_bitsOf _

/-- The same as `exists_forms` where the programs are given `g`, from which `u` is computed. -/
theorem exists_obeying {κ : Type} {α : κ → Type} [∀ j, Enc (α j)] {u : κ → ℕ} {g : ∀ j, α j} {V : κ → QuantumCircuit G}
    {i : κ → ι} {x : ∀ j, I (i j)} (wf : ∀ j, (V j).WellFormed) (hx : ∀ j, inst (i j) (x j))
    (hi : Poly (told u fun j => (g j, unary (V j).inputQubits, unary (V j).outputQubits)) fun j => (i j, x j))
    (hu : Poly (.given g) g → Poly (.given g) u) (pos : ∀ j, 1 ≤ u j) :
    ∃ᵈ (r : MadeA) (r' : MadeM) (e : ℕ), ∀ _ : Form,
    ∃ (E : HEnv) (D : _), Attains Hyp Goal s E D ∧ ∀ j,
      (∀ Q : ℝ, c (i j) ≤ Q → Both.Uses (.made r r' e) (u j) (g j) (V j) Q
        (D (i j, ⟨(V j).inputQubits⟩, ⟨(V j).outputQubits⟩) (x j) ((V j).box (wf j) (V j).blank E))) ∧
      Both.Follows (.made r r' e) (u j) (g j) (V j) (P ⟨Form.turns τ₀, Form.gates G⟩ (i j) (x j)) := by
  let y j := (g j, unary (V j).inputQubits, unary (V j).outputQubits)
  have input : Poly (told u y) y := (Poly.given (x := fun j => (UnaryNumber.mk (u j), y j))).snd
  have circuit : Poly (told u fun j => (g j, V j)) fun j => (UnaryNumber.mk (u j), g j, V j) := .given
  have known : (told u fun j => (g j, V j)).Le (told u y) id :=
    Poly.le_given (circuit.fst.mk (circuit.snd.fst.mk ((Poly.unary circuit.snd.snd.circuit_a).mk
      (.unary circuit.snd.snd.circuit_o))))
  replace hu := hu .given
  have number : Poly (untoldCtx u y) u := hu.le (poly_untold (x := y)).fst.le_given
  have number' : Poly (untoldCtx u fun j => (g j, V j)) u := hu.le (poly_untold (x := fun j => (g j, V j))).fst.le_given
  obtain ⟨r, r', e, forms⟩ := exists_forms words h wf hx hi (PolyU.of_unary input.snd.fst)
    (PolyU.of_unary input.snd.snd) input.fst.bitsOf.un_length known circuit.snd.snd number number' pos
  refine ⟨r, r', e, fun φ => ?_⟩
  obtain ⟨E, D, red, runs⟩ := forms φ
  refine ⟨E, D, red, fun j => ?_⟩
  obtain ⟨μ, within, run⟩ := runs j
  cases φ
  · exact ⟨fun Q hQ => ⟨μ, within, run.1.1.calls_mono (Nat.le_floor hQ),
      run.1.2.mono (Nat.le_floor hQ) le_rfl fun _ => id⟩, run.2⟩
  · exact ⟨fun _ _ => ⟨μ, within, run.1⟩, run.2⟩
  · obtain ⟨⟨finds, ν, calls, near⟩, follows⟩ := run
    exact ⟨fun Q hQ => ⟨μ, within, finds, ν, calls.calls_mono (Nat.le_floor hQ), near⟩, follows⟩

end P03

end QL
