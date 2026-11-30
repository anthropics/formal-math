/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.Quantum.Built.Universal.Composition.Unit
public import QL.P03.Reductions
public import QL.Quantum.Built.Universal.Composition.Calls
public import QL.Quantum.Texts.Close.Near
import QL.Run.Long.Rules.Shared
import QL.Run.Long.Rules.Trees
import QL.Run.Long.Rules.Cases
public import QLStatement.P03.Text.Two.Better
public import QL.P03.PartOne.ShortDual

/-! # Paper 3, Section 21: transformations of circuits with linear overhead -/

public section

namespace QL.P03

open QL.Common Alg

variable {G : Type} [Gates G] [Enc G]

/-- If `V` has `Pre`, then `U i V` has `Post` and at most `poly · (1 + |V|)` gates. -/
structure Grows (Γ : Ctx) (Pre Post : Γ.ι → QuantumCircuit G → Prop) (U : Γ.ι → QuantumCircuit G → QuantumCircuit G) :
    Prop where
  gates : ∃ m, PBd Γ m ∧ ∀ i V, Pre i V → (U i V).gates.length ≤ m i * (1 + V.gates.length)
  post : ∀ i V, Pre i V → Post i (U i V)

/-- Moreover `U i V` is computed in time linear in the time for `V`, up to factors that are polynomial in `i` and in
logarithms. -/
structure Lin (Γ : Ctx) (Pre Post : Γ.ι → QuantumCircuit G → Prop) (U : Γ.ι → QuantumCircuit G → QuantumCircuit G) :
    Prop
    extends Grows Γ Pre Post U where
  quick : ∀ ⦃Δ : Ctx⦄ ⦃W : Δ.ι → List BinaryTree⦄ ⦃T : Δ.ι → ℕ⦄ ⦃φ : Δ.ι → Γ.ι⦄ ⦃V : Δ.ι → QuantumCircuit G⦄, Δ.Le Γ φ →
    (PBd Δ fun j => (T j).log2) → (∀ j, Pre (φ j) (V j)) → Lng Δ W T (fun _ => ⊤) V →
      Lng Δ W T (fun _ => ⊤) fun j => U (φ j) (V j)

/-- Circuits with `Post` are computed in polynomial time. -/
structure Built (Γ : Ctx) (Post : Γ.ι → QuantumCircuit G → Prop) (W : Γ.ι → QuantumCircuit G) : Prop where
  lng : Lng Γ (fun _ => []) (fun _ => 0) (fun _ => ⊤) W
  post : ∀ i, Post i (W i)

section
variable {Γ Δ : Ctx} {P P' Q Q' R : Γ.ι → QuantumCircuit G → Prop} {U U' : Γ.ι → QuantumCircuit G → QuantumCircuit G}

namespace Grows

omit [Enc G]

theorem comp (h : Grows Γ P Q U) (h' : Grows Γ Q R U') : Grows Γ P R fun i V => U' i (U i V) where
  gates := by
    obtain ⟨m, hm, le⟩ := h.gates
    obtain ⟨m', hm', le'⟩ := h'.gates
    refine ⟨fun i => m' i * (1 + m i), by poly, fun i V hV => ?_⟩
    calc (U' i (U i V)).gates.length ≤ m' i * (1 + (U i V).gates.length) := le' _ _ (h.post _ _ hV)
      _ ≤ m' i * ((1 + V.gates.length) + m i * (1 + V.gates.length)) := by gcongr; exacts [by omega, le _ _ hV]
      _ = _ := by ring
  post i V hV := h'.post _ _ (h.post _ _ hV)

theorem le {P Q : Δ.ι → QuantumCircuit G → Prop} {U} (h : Grows Δ P Q U) {φ : Γ.ι → Δ.ι} (hφ : Γ.Le Δ φ)
    (pre : ∀ i V, P' i V → P (φ i) V) (post : ∀ i V, Q (φ i) V → Q' i V) : Grows Γ P' Q' fun i => U (φ i) where
  gates := by
    obtain ⟨_, hm, le⟩ := h.gates
    exact ⟨_, hm.le hφ, fun i V hV => le _ _ (pre i V hV)⟩
  post i V hV := post _ _ (h.post _ _ (pre i V hV))

end Grows

namespace Lin

/-- Composition. -/
theorem comp (h : Lin Γ P Q U) (h' : Lin Γ Q R U') : Lin Γ P R fun i V => U' i (U i V) :=
  ⟨h.toGrows.comp h'.toGrows, fun _ _ _ _ _ hφ lg pre hV =>
    h'.quick hφ lg (fun _ => h.post _ _ (pre _)) (h.quick hφ lg pre hV)⟩

/-- Other parameters, a stronger hypothesis, a weaker conclusion. -/
theorem le {P Q : Δ.ι → QuantumCircuit G → Prop} {U} (h : Lin Δ P Q U) {φ : Γ.ι → Δ.ι} (hφ : Γ.Le Δ φ)
    (pre : ∀ i V, P' i V → P (φ i) V) (post : ∀ i V, Q (φ i) V → Q' i V) : Lin Γ P' Q' fun i => U (φ i) :=
  ⟨h.toGrows.le hφ pre post, fun _ _ _ _ _ hψ lg hP => h.quick (hψ.trans hφ) lg fun _ => pre _ _ (hP _)⟩

theorem mono (h : Lin Γ P Q U) (pre : ∀ i V, P' i V → P i V) (post : ∀ i V, Q i V → Q' i V) : Lin Γ P' Q' U :=
  h.le .refl pre post

theorem congr (h : Lin Γ P Q U) (same : ∀ i V, P i V → U i V = U' i V) : Lin Γ P Q U' where
  gates := h.gates.imp fun _ h => ⟨h.1, fun i V hV => same i V hV ▸ h.2 i V hV⟩
  post i V hV := same i V hV ▸ h.post i V hV
  quick _ _ _ _ _ hφ lg pre hV := (h.quick hφ lg pre hV).congr fun j => same _ _ (pre j)

/-- The given circuit is not used. -/
theorem const {W} (h : Built Γ Q W) : Lin Γ P Q fun i _ => W i where
  gates := ⟨_, h.lng.size.bd (.const 0), fun i _ _ =>
    ((length_gates_le _).trans (W i).size_le_leafCount).trans (Nat.le_mul_of_pos_right _ (by omega))⟩
  post i _ _ := h.post i
  quick _ _ _ _ _ hφ _ _ _ := ((h.lng.le hφ).pick [] .nil fun _ => .nil).monoT (.const 0)

/-- The given circuit is computed. -/
theorem apply (h : Lin Γ P Q U) {V} (hV : Built Γ P V) : Built Γ Q fun i => U i (V i) :=
  ⟨h.quick .refl (.const 0) hV.post hV.lng, fun i => h.post _ _ (hV.post i)⟩

end Lin

end

theorem Built.le {Γ Δ : Ctx} {Q : Δ.ι → QuantumCircuit G → Prop} {Q' : Γ.ι → QuantumCircuit G → Prop} {W}
    (h : Built Δ Q W) {φ : Γ.ι → Δ.ι} (hφ : Γ.Le Δ φ) (post : ∀ i V, Q (φ i) V → Q' i V) :
    Built Γ Q' fun i => W (φ i) := by poly

theorem Built.of_poly {Γ : Ctx} {Q : Γ.ι → QuantumCircuit G → Prop} {W} (h : Poly Γ W) (post : ∀ i, Q i (W i)) :
    Built Γ Q W := ⟨.small h, post⟩

/-- The circuit without qubits is written in the same way over every set of gates. -/
theorem poly_empty {Γ : Ctx} : Poly Γ fun _ => (⟨0, 0, 0, []⟩ : QuantumCircuit G) :=
  (Poly.const (⟨0, 0, 0, []⟩ : QuantumCircuit)).of_enc fun _ => rfl

/-! ## Registers of given lengths -/

variable [Gates.Matrices G]

section
omit [Enc G]
variable {I : Type} {O : I → Type} [Enc I] [∀ x, Enc (O x)] {V : QuantumCircuit G} {A A' : Search I O} {b b' : ℕ}
  {p p' : ℝ}

variable (V A b p) in
/-- `V` is a unitary implementation of an algorithm that solves the instances of size at most `b` with probability at
least `p`. -/
@[expose] def Implements : Prop :=
  V.Unitary ∧ V.WellFormed ∧ ∀ x, A.IsInstance x → bitSize x ≤ b → p ≤ A.wins x (V.solver x)

theorem Implements.mono (h : Implements V A b p) (sub : A'.Sub A) (le : b' ≤ b) (le' : p' ≤ p) :
    Implements V A' b' p' :=
  ⟨h.1, h.2.1, fun x hx hb => le'.trans ((h.2.2 x (sub x hx).1 (hb.trans le)).trans (sub.wins_le hx _))⟩

theorem Implements.solver (h : Implements V A b p) (le : 2 / 3 ≤ p := by norm_num) : ImplementsSolver V A b :=
  h.mono (.refl _) le_rfl le

omit [Gates G] [Gates.Matrices G] in
/-- PAPER. P03 Definition 2.1, for solvers: `V` is a unitary implementation of an algorithm, with the law `μ`, that
solves the instances of size at most `b`. -/
theorem implementsSolver_iff [Gates G] [Gates.Matrices G] {I : Type} {O : I → Type} [Enc I] [∀ x, Enc (O x)]
    {V : QuantumCircuit G} {A : Search I O} {b : ℕ} : ImplementsSolver V A b ↔ ∃ μ,
      V.Implements (fun z => ∃ x : I, bitSize x ≤ b ∧ z = fun k : Fin V.inputQubits => (bitsOf x).getD k false) μ ∧
      ∀ x, A.IsInstance x → bitSize x ≤ b → 2 / 3 ≤ A.wins x (QuantumCircuit.asOracle μ (fun _ => reading) x) := by
  refine ⟨fun ⟨unitary, wf, solves⟩ => ⟨_, ⟨wf, unitary, fun _ _ => rfl⟩, solves⟩, fun ⟨μ, implements, solves⟩ =>
    ⟨implements.unitary, implements.wf, fun x inst short => (solves x inst short).trans_eq ?_⟩⟩
  simp only [QuantumCircuit.solver, QuantumCircuit.asOracle, implements.law _ ⟨x, short, rfl⟩]

theorem ImplementsSolver.mono (h : ImplementsSolver V A b) (sub : A'.Sub A) (le : b' ≤ b) : ImplementsSolver V A' b' :=
  Implements.mono h sub le le_rfl

variable [Gates.Lawful G] [Enc G] [Gates.Kitted G] [∀ x, Enc.Injective (O x)] {o : ℕ}

theorem Implements.resize (wf : V.WellFormed)
    (h : ∀ x, A.IsInstance x → bitSize x ≤ b → p ≤ A.wins x (V.solver x))
    (fit : ∀ x y, A.IsInstance x → bitSize x ≤ b → A.IsSolution x y → bitSize y < o) :
    Implements (V.resize b o).trim A b p := by
  obtain ⟨_, _⟩ := Gates.Kitted.exists_letters (G := G)
  let _ := HMode.all.gates G
  let _ := Phase.none
  refine ⟨QuantumCircuit.unitary_trim, (wf.resize ..).trim, fun x hx hb => ?_⟩
  rw [QuantumCircuit.orc_trim (wf.resize ..)]
  exact (h x hx hb).trans (wins_mono fun y hy => le_orc_resize wf hb (fit x y hx hb hy))

theorem SolvesUpTo.resize (h : SolvesUpTo V A b)
    (fit : ∀ x y, A.IsInstance x → bitSize x ≤ b → A.IsSolution x y → bitSize y < o) :
    ImplementsSolver (V.resize b o).trim A b := Implements.resize h.1 h.2 fit

end

/-- The numbers of input and output qubits are `a` and `o`, and there are no idle further qubits. -/
structure Neat (a o : ℕ) (V : QuantumCircuit G) : Prop where
  ins : V.inputQubits = a
  outs : V.outputQubits = o
  size : ∀ k, (∀ g : G, Gates.arity g ≤ k) → V.size ≤ a + o + (k + 1) * V.gates.length

section
variable {Γ : Ctx} {I : Γ.ι → Type} {O : ∀ i, I i → Type} [∀ i, Enc (I i)] [∀ i x, Enc (O i x)]

/-- Solutions of instances of size at most `b` have fewer than `o` bits. -/
structure Narrow (Γ : Ctx) {I : Γ.ι → Type} {O : ∀ i, I i → Type} [∀ i, Enc (I i)] [∀ i x, Enc (O i x)]
    (A : ∀ i, Search (I i) (O i)) (b o : Γ.ι → ℕ) : Prop where
  ins : PolyU Γ b
  outs : PolyU Γ o
  fit : ∀ i x y, (A i).IsInstance x → bitSize x ≤ b i → (A i).IsSolution x y → bitSize y < o i

variable {A : ∀ i, Search (I i) (O i)} {b o g : Γ.ι → ℕ}

theorem Narrow.of_fits (hb : PolyU Γ b) (hg : PolyU Γ g)
    (h : ∀ i, (A i).Fits (solBd (g i))) : Narrow Γ A b fun i => 64 * (b i + g i) ^ 3 :=
  ⟨hb, by poly, fun i _ _ => bitSize_lt_of_fits (h i)⟩

/-- The registers are cut or extended, and idle qubits are omitted. -/
theorem Narrow.lin [Gates.Lawful G] [Gates.Kitted G] [∀ i x, Enc.Injective (O i x)] (h : Narrow Γ A b o) :
    Lin Γ (fun i (V : QuantumCircuit G) => SolvesUpTo V (A i) (b i))
      (fun i V => ImplementsSolver V (A i) (b i) ∧ Neat (b i) (o i) V) fun i V => (V.resize (b i) (o i)).trim where
  gates := by
    refine ⟨_, .const 1, fun i V _ => ?_⟩
    rw [length_gates_trim, QuantumCircuit.length_gates_resize]
    omega
  post i V hV := ⟨hV.resize (h.fit i), rfl, rfl, fun _ arity =>
    (QuantumCircuit.size_trim_le_of_arity arity).trans_eq (by rw [length_gates_trim])⟩
  quick _ _ _ _ _ hφ lg _ hV := hV.once fun hV =>
    (hV.qcirc_resize lg (h.ins.toPoly.le hφ) (h.outs.toPoly.le hφ)
      (.of_bd ((h.ins.bd.add h.outs.bd).le hφ))).qcirc_trim lg

/-- The same if the input register has the right length. -/
theorem Narrow.lin_output [Gates.Lawful G] [Gates.Kitted G] [∀ i x, Enc.Injective (O i x)] (h : Narrow Γ A b o) :
    Lin Γ (fun i (V : QuantumCircuit G) => SolvesUpTo V (A i) (b i) ∧ V.inputQubits = b i)
      (fun i V => ImplementsSolver V (A i) (b i) ∧ Neat (b i) (o i) V) fun i V => (V.resize V.inputQubits (o i)).trim :=
  (h.lin.mono (fun _ _ => And.left) fun _ _ => id).congr fun _ _ hV => by rw [hV.2]

end

/-! ## From solvers to solvers -/

variable (G) in
/-- Implementations of solvers for `A'`, for inputs of a computed size, yield implementations for `A` and size `b`;
`Rel` says how. -/
@[expose] def Yields (Γ : Ctx) {I I' : Γ.ι → Type} {O : ∀ i, I i → Type} {O' : ∀ i, I' i → Type} [∀ i, Enc (I i)]
    [∀ i x, Enc (O i x)] [∀ i, Enc (I' i)] [∀ i x, Enc (O' i x)] (A : ∀ i, Search (I i) (O i)) (b : Γ.ι → ℕ)
    (A' : ∀ i, Search (I' i) (O' i)) (Rel : Γ.ι → ℕ → QuantumCircuit G → QuantumCircuit G → Prop := ⊤) : Prop :=
  ∃ s U, PolyU Γ s ∧ Lin Γ (fun i (V : QuantumCircuit G) => ImplementsSolver V (A' i) (s i))
    (fun i V => ImplementsSolver V (A i) (b i)) U ∧ ∀ i V, ImplementsSolver V (A' i) (s i) → Rel i (s i) V (U i V)

namespace Yields

variable {Γ : Ctx} {I I' I'' J : Γ.ι → Type} {O : ∀ i, I i → Type} {O' : ∀ i, I' i → Type}
  {O'' : ∀ i, I'' i → Type} {R : ∀ i, J i → Type} [∀ i, Enc (I i)] [∀ i x, Enc (O i x)] [∀ i, Enc (I' i)]
  [∀ i x, Enc (O' i x)] [∀ i, Enc (I'' i)] [∀ i x, Enc (O'' i x)] [∀ i, Enc (J i)]
  [∀ i x, Enc (R i x)] {A : ∀ i, Search (I i) (O i)} {A' : ∀ i, Search (I' i) (O' i)}
  {A'' : ∀ i, Search (I'' i) (O'' i)} {B : ∀ i, Search (J i) (R i)} {b b' : Γ.ι → ℕ}
  {Rel Rel' : Γ.ι → ℕ → QuantumCircuit G → QuantumCircuit G → Prop}

theorem rel (h : Yields G Γ A b A' Rel) (e : ∀ i s V U, Rel i s V U → Rel' i s V U) : Yields G Γ A b A' Rel' :=
  have ⟨s, U, hs, lin, how⟩ := h
  ⟨s, U, hs, lin, fun i V hV => e _ _ _ _ (how i V hV)⟩

theorem comp {Rel' : Γ.ι → ℕ → ℕ → QuantumCircuit G → QuantumCircuit G → Prop} (h : Yields G Γ A b A' Rel)
    (h' : ∀ s, PolyU Γ s → Yields G Γ A' s A'' fun i => Rel' i (s i)) :
    Yields G Γ A b A'' fun i s V U => ∃ W s', Rel' i s' s V W ∧ Rel i s' W U := by
  obtain ⟨s, _, hs, h, how⟩ := h
  obtain ⟨_, _, hs', h', how'⟩ := h' s hs
  exact ⟨_, _, hs', h'.comp h, fun i V hV => ⟨_, _, how' i V hV, how i _ (h'.post i V hV)⟩⟩

theorem post (h : Yields G Γ A b A' Rel)
    (e : ∀ i (V : QuantumCircuit G), ImplementsSolver V (A i) (b i) → ImplementsSolver V (B i) (b i)) :
    Yields G Γ B b A' Rel := by
  obtain ⟨_, _, hs, h, how⟩ := h
  exact ⟨_, _, hs, h.mono (fun _ _ h => h) e, how⟩

theorem pre (h : Yields G Γ A b A' Rel)
    (e : ∀ i (V : QuantumCircuit G) s, ImplementsSolver V (B i) s → ImplementsSolver V (A' i) s) :
    Yields G Γ A b B Rel := by
  obtain ⟨_, _, hs, h, how⟩ := h
  exact ⟨_, _, hs, h.mono (fun _ _ => e _ _ _) fun _ _ h => h, fun i V hV => how i V (e _ _ _ hV)⟩

/-- An easier problem, smaller instances, a better solver. -/
theorem mono {C : ∀ i, Search (I i) (O i)} {C' : ∀ i, Search (I' i) (O' i)} (h : Yields G Γ A b A' Rel)
    (sub : ∀ i, (C i).Sub (A i)) (le : ∀ i, b' i ≤ b i) (sub' : ∀ i, (A' i).Sub (C' i)) : Yields G Γ C b' C' Rel := by
  obtain ⟨_, _, hs, h, how⟩ := h
  exact ⟨_, _, hs, h.mono (fun i _ h => h.mono (sub' i) le_rfl) fun i _ h => h.mono (sub i) (le i),
    fun i V hV => how i V (hV.mono (sub' i) le_rfl)⟩

local_rules [le] Yields

end Yields

/-! ## Reductions that use the solver only through calls -/

variable [Gates.Kitted G] {ι : Type} [Enc ι] {I J : ι → Type} {O : ∀ i, I i → Type} {R : ∀ i, J i → Type}
  [∀ i, Enc (I i)] [∀ i x, Enc (O i x)] [∀ i, Enc.Injective (I i)] [∀ i x, Enc.Injective (O i x)]
  {Hyp : ∀ w : Par ι, HBox w.2.1.n w.2.2.n → Prop} {inst : ∀ i, I i → Prop}
  {Goal : ∀ i, RandomFunction (I i) (O i) → Prop} {c a o b s : ι → ℕ} {P : ∀ i (x : I i), Printed (Option (O i x))}
  {A : ∀ i, Search (I i) (O i)} {p : ι → ℝ}

/-- The given circuit is put in for the calls of the units. -/
theorem Composes.lin [Spelling G] [Spelling.Polys G] {Γ : Ctx} {a o c a' o' : Γ.ι → ℕ}
    {U : ∀ i, HUnit (a' i) (o' i)} {Pre Post : Γ.ι → QuantumCircuit G → Prop} (h : Composes Γ a o c U G)
    (pre : ∀ i V, Pre i V → V.inputQubits = a i ∧ V.outputQubits = o i)
    (post : ∀ i V, Pre i V → Post i ((U i).circuit V.trim)) :
    Lin Γ Pre Post fun i V => (U i).circuit V.trim where
  gates := by
    obtain ⟨m, hm, gates⟩ := h.gates
    exact ⟨m, hm, fun i V hV => (length_gates_le _).trans (gates i V (pre i V hV).1 (pre i V hV).2)⟩
  post := post
  quick _ _ _ _ _ hφ lg _ hV := hV.once fun hV => (hV.qcirc_trim lg).hunit_circuit (h.unit.le hφ) (h.cost.le hφ) lg

variable (Hyp a o) in
/-- `V` has `a i` input and `o i` output qubits, and as a box among the foreign gates `E` it satisfies `Hyp`. -/
@[expose] def Boxed [Gates.Lawful G] (E : HEnv) (i : ι) (V : QuantumCircuit G) : Prop :=
  V.inputQubits = a i ∧ V.outputQubits = o i ∧ ∃ wf : V.WellFormed,
    Hyp (i, ⟨V.inputQubits⟩, ⟨V.outputQubits⟩) (V.box wf V.blank E)

variable (A b p) in
/-- The box solves the instances of size at most `b` with probability at least `p`. -/
private def Succeeds (w : Par ι) (β : HBox w.2.1.n w.2.2.n) : Prop :=
  ∀ x, (A w.1).IsInstance x → bitSize x ≤ b w.1 → p w.1 ≤ (A w.1).wins x (β.orc _ _ x)

omit [∀ i, Enc.Injective (I i)] [∀ i x, Enc.Injective (O i x)] in
/-- Units over the gates of `G`, with the copies of `V` put in for their calls. -/
theorem Units.exists_made [Gates.Lawful G] [Letters G] [Gates.Equipped G] [HMode] [Phase] [Among] [Hosts G]
    {Post o' B U} (hU : Units (fun w β => β.Plain ∧ Hyp w β) Post c (fun w => b w.1) o' B U)
    (env : Among.ok (Letters.env G))
    (post : ∀ w β, Post w β → ∀ x, (A w.1).IsInstance x → bitSize x ≤ b w.1 → p w.1 ≤ (A w.1).wins x (β.orc _ _ x))
    (ha : PolyU (.of ι) a) (ho : PolyU (.of ι) o) : ∃ U', Lin (.of ι)
      (fun i (V : QuantumCircuit G) => ∀ E, Boxed Hyp a o E i V)
      (fun i V => Implements V (A i) (b i) (p i) ∧ V.inputQubits = b i) U' ∧
      ∀ i V, (∀ E, Boxed Hyp a o E i V) → (U' i V).Made (B i) V := by
  have le : (Ctx.of ι).Le (ParCtx ι) fun i => (i, ⟨a i⟩, ⟨o i⟩) := le_par .self ha ho
  have composes := Composes.of (G := G) (hU.poly.le le) (hU.cost.le le) ha.bd ho.bd fun _ => hU.calls _
  refine ⟨_, composes.lin (fun _ _ h => ⟨(h .trivial).1, (h .trivial).2.1⟩) fun i V hV => ?_, fun i V hV => ?_⟩
  all_goals
    obtain ⟨ins, outs, wf, hyp⟩ := hV (Letters.env G)
    rw [← ins, ← outs]
    have unit_wf := hU.wf (i, ⟨V.inputQubits⟩, ⟨V.outputQubits⟩)
  · refine ⟨⟨HUnit.unitary_circuit, HUnit.WF.circuit (C := V.trim) unit_wf wf.trim, fun x hx hb => ?_⟩, HUnit.a_circuit⟩
    rw [orc_circuit_trim unit_wf wf]
    exact post _ _ (hU.post _ _ env ⟨QuantumCircuit.plain_box wf _, hyp⟩) x hx hb
  · exact Builds.made wf unit_wf (hU.builds (i, ⟨V.inputQubits⟩, ⟨V.outputQubits⟩)) env

variable [Gates.Lawful G] (ha : PolyU (.of ι) a) (ho : PolyU (.of ι) o) (hb : PolyU (.of ι) b)
  (goal : ∀ i W, Goal i W → ∀ x, (A i).IsInstance x → bitSize x ≤ b i → inst i x ∧ p i ≤ (A i).wins x (W x))

section
include goal

omit [Enc ι] [∀ i, Enc.Injective (I i)] [∀ i x, Enc.Injective (O i x)] in
private theorem succeeds (i o) (β : HBox (b i) o) (W) (_ : β.Plain) (hW : Goal i W)
    (same : ∀ x, inst i x → bitSize x ≤ b i → β.orc _ _ x = W x) : Succeeds b A p (i, ⟨b i⟩, ⟨o⟩) β :=
  fun x hx le => same x (goal i W hW x hx le).1 le ▸ (goal i W hW x hx le).2

include ha ho hb

/-- Fact 2.2 for a reduction with circuits over `G`: the copies of `V` are put in for its calls. -/
theorem ToAlg.exists_made [Letters G] [Gates.Equipped G] [HMode] [Phase] [Among] [Hosts G] [HSlot.Listed]
    (h : ToAlg Hyp inst Goal c P) (env : Among.ok (Letters.env G)) (allow : HMode.allow) : ∃ U, Lin (.of ι)
    (fun i (V : QuantumCircuit G) => ∀ E, Boxed Hyp a o E i V)
    (fun i V => Implements V (A i) (b i) (p i) ∧ V.inputQubits = b i) U ∧ ∀ i V, (∀ E, Boxed Hyp a o E i V) →
      (U i V).Made (implementation (P i) fun x => inst i x ∧ bitSize x ≤ b i) V :=
  have ⟨_, _, units⟩ := h.exists_units hb (succeeds goal) allow
  units.exists_made env (fun _ _ h => h) ha ho

/-- Fact 2.2 for a classical reduction. -/
theorem exists_made_of_fast [∀ i, Enc (J i)] [∀ i x, Enc (R i x)] [∀ i x, Dec (R i x)]
    {r : ∀ i (x : I i), Alg (Ask (J i) (R i)) (Option (O i x))} {bd : ∀ i, I i → J i → ℕ}
    (fast : Fast ((Ctx.of ι).ext I inst) (fun z => bd z.1 z.2.1) fun z => r z.1 z.2.1) (hc : PolyU (.of ι) c)
    (calls : ∀ i x, inst i x → (r i x).total (askAns (bd i x)) (Sum.elim 0 1) ≤ c i)
    (law : ∀ w β, Hyp w β → ∀ W : RandomFunction (I w.1) (O w.1),
      (∀ x, inst w.1 x → (r w.1 x).Dist (askLaws (bd w.1 x) (β.orc (J w.1) (R w.1)).spec) (W x)) → Goal w.1 W) :
    ∃ U, Lin (.of ι) (fun i (V : QuantumCircuit G) => ∀ E, Boxed Hyp a o E i V)
      (fun i V => Implements V (A i) (b i) (p i)) U ∧ ∀ i V, (∀ E, Boxed Hyp a o E i V) → (U i V).Made
        (implementation (fun x => .asking (bd i x) (r i x)) fun x => inst i x ∧ bitSize x ≤ b i) V := by
  obtain ⟨_, _⟩ := Gates.Kitted.exists_letters (G := G)
  let _ := HMode.all.gates G
  let _ := Phase.none
  obtain ⟨_, _, units, -⟩ := Units.of_fast fast hc calls law hb (succeeds goal)
  obtain ⟨_, lin, made⟩ := units.exists_made (G := G) trivial (fun _ _ h => h) ha ho
  exact ⟨_, lin.mono (fun _ _ => id) fun _ _ => And.left, made⟩

end

include hb in
/-- Deterministic algorithms. -/
theorem exists_built_text {r : ∀ i x, Alg noInterface (Option (O i x))}
    (fast : Brisk ((Ctx.of ι).ext I fun i => (A i).IsInstance) (fun _ => ⊤) fun z => r z.1 z.2.1)
    (sol : ∀ i x, (A i).IsInstance x → (r i x).Sure ⊤ fun o => ∃ y ∈ o, (A i).IsSolution x y) :
    ∃ W, Built (.of ι) (fun i (V : QuantumCircuit G) => (Implements V (A i) (b i) 1 ∧ V.inputQubits = b i) ∧
      V.Made (implementation
      (fun x => .alone (r i x)) fun x => (A i).IsInstance x ∧ bitSize x ≤ b i) ⟨0, 0, 0, []⟩) W := by
  obtain ⟨_, _⟩ := Gates.Kitted.exists_letters (G := G)
  let _ := HMode.all.gates G
  let _ := Phase.none
  have computed := fast.le (Δ := RedCtx fun i => (A i).IsInstance) ((Ctx.Le.call red_par.param).cut .var fun z => z.2.2)
  have red := ToAlg.alone (Hyp := fun _ _ => True) (p := fun _ _ => 1) computed (.const (UnaryNumber.mk 0))
    (by simp) sol
  obtain ⟨_, lin, made⟩ :=
    red.exists_made (G := G) (.un_const 0) (.un_const 0) hb (fun _ _ h x hx _ => ⟨hx, h x hx⟩) trivial trivial
  have empty (i : ι) E : Boxed (fun _ _ => True) (fun _ => 0) (fun _ => 0) E i (⟨0, 0, 0, []⟩ : QuantumCircuit G) :=
    ⟨rfl, rfl, ⟨nofun, .nil⟩, trivial⟩
  have built := lin.apply (.of_poly poly_empty empty)
  exact ⟨_, built.lng, fun i => ⟨built.post i, made i _ (empty i)⟩⟩

include hb in
@[inherit_doc exists_built_text]
theorem exists_built {f : ∀ i x, O i x}
    (hf : Poly ((Ctx.of ι).ext I fun i => (A i).IsInstance) fun z => f z.1 z.2.1)
    (sol : ∀ i x, (A i).IsInstance x → (A i).IsSolution x (f i x)) :
    ∃ W, Built (.of ι) (fun i (V : QuantumCircuit G) => Implements V (A i) (b i) 1) W :=
  have ⟨W, built⟩ := exists_built_text (G := G) hb (.pure hf.some) fun _ _ hx => .pure ⟨_, rfl, sol _ _ hx⟩
  ⟨W, built.lng, fun i => (built.post i).1.1⟩

variable [∀ i x, Enc (R i x)] [∀ i, Enc (J i)] [∀ i x, Enc.Injective (R i x)] {A' : ∀ i, Search (J i) (R i)}

/-- The registers of the given solver are cut or extended first. -/
private theorem Narrow.boxed (hs : Narrow (.of ι) A' s o) {i} {V : QuantumCircuit G} (hV : SolvesUpTo V (A' i) (s i))
    (E) : Boxed (fun w β => Solver (A' w.1) (s w.1) β) s o E i (V.resize (s i) (o i)).trim :=
  have h := hs.lin.post i V hV
  ⟨h.2.ins, h.2.outs, _, h.1.2.solver E⟩

private theorem Narrow.comp {Post U} (hs : Narrow (.of ι) A' s o) (h : Lin (.of ι)
    (fun i (V : QuantumCircuit G) => ∀ E, Boxed (fun w β => Solver (A' w.1) (s w.1) β) s o E i V) Post U) :
    Lin (.of ι) (fun i V => SolvesUpTo V (A' i) (s i)) Post fun i V => U i (V.resize (s i) (o i)).trim :=
  hs.lin.comp (h.mono (fun _ _ h E => ⟨h.2.ins, h.2.outs, _, h.1.2.solver E⟩) fun _ _ h => h)

omit [∀ i, Enc.Injective (I i)] [∀ i x, Enc.Injective (O i x)] in
/-- Units for a solver that is given as a circuit. -/
theorem Units.exists_made_solver [Letters G] [Gates.Equipped G] [HMode] [Phase] [Among] [Hosts G] {Post o' B U}
    (hU : Units (fun w β => Solver (A' w.1) (s w.1) β) Post c (fun w => b w.1) o' B U) (env : Among.ok (Letters.env G))
    (post : ∀ w β, Post w β → ∀ x, (A w.1).IsInstance x → bitSize x ≤ b w.1 → p w.1 ≤ (A w.1).wins x (β.orc _ _ x))
    (hs : Narrow (.of ι) A' s o) : ∃ U', Lin (.of ι) (fun i (V : QuantumCircuit G) => SolvesUpTo V (A' i) (s i))
      (fun i V => Implements V (A i) (b i) (p i) ∧ V.inputQubits = b i) U' ∧
      ∀ i V, SolvesUpTo V (A' i) (s i) → (U' i V).Made (B i) (V.resize (s i) (o i)).trim :=
  have ⟨_, lin, made⟩ := (hU.mono (fun _ _ => And.right) post hU.count fun _ => le_rfl).exists_made (G := G) env
    (fun _ _ => id) hs.ins hs.outs
  ⟨_, hs.comp lin, fun i _ hV => made i _ (hs.boxed hV)⟩

include hb goal in
/-- A reduction to a problem whose solver is given as a circuit. -/
theorem ToAlg.exists_made_solver [Letters G] [Gates.Equipped G] [HMode] [Phase] [Among] [Hosts G] [HSlot.Listed]
    (h : ToAlg (fun w β => Solver (A' w.1) (s w.1) β) inst Goal c P) (env : Among.ok (Letters.env G))
    (allow : HMode.allow) (hs : Narrow (.of ι) A' s o) :
    ∃ U, Lin (.of ι) (fun i (V : QuantumCircuit G) => SolvesUpTo V (A' i) (s i))
      (fun i V => Implements V (A i) (b i) (p i)) U ∧ ∀ i V, SolvesUpTo V (A' i) (s i) → (U i V).Made
        (implementation (P i) fun x => inst i x ∧ bitSize x ≤ b i) (V.resize (s i) (o i)).trim :=
  have ⟨_, lin, made⟩ := h.exists_made hs.ins hs.outs hb goal env allow
  ⟨_, hs.comp (lin.mono (fun _ _ => id) fun _ _ => And.left), fun i _ hV => made i _ (hs.boxed hV)⟩

/-- If all queries have size at most `s`, an oracle for the instances of this size does as well as a solver. -/
theorem prob_le_of_short {J γ : Type} {R : J → Type} [Enc J] [∀ q, Enc (R q)] {A : Search J R} (total : A.Total)
    {s : ℕ} {bd : J → ℕ} {t : Alg (Ask J R) γ} (short : ∀ q, t.Asked (askAns bd) (.inr q) → bitSize q ≤ s) {P x}
    (wins : ∀ 𝒪 : RandomFunction J R, 𝒪.Solves A (2 / 3) → t.prob (askLaws bd 𝒪.spec) P ≤ x) {𝒪 : RandomFunction J R}
    (h : ∀ q, A.IsInstance q → bitSize q ≤ s → 2 / 3 ≤ A.wins q (𝒪 q)) : t.prob (askLaws bd 𝒪.spec) P ≤ x := by
  obtain ⟨𝒪', solves, agrees⟩ := exists_solves total h
  refine le_trans (le_of_eq (wp_congr_fn (good_askLaws ..) ?_ _)) (wins 𝒪' solves)
  rintro (_ | q) asked
  · rfl
  · have same : askLaws bd 𝒪.spec (.inr q) = askLaws bd 𝒪'.spec (.inr q) := by
      rw [askLaws_spec_inr, askLaws_spec_inr, RandomFunction.clip, RandomFunction.clip, agrees q (short q asked)]
    funext f
    simp only [Laws.fn, same]

/-- The running time bounds the number and the size of the queries. -/
theorem exists_query_bound {Γ : Ctx} {J γ : Γ.ι → Type} {R : ∀ i, J i → Type} [∀ i, Enc (J i)] [∀ i q, Enc (R i q)]
    [∀ i q, Dec (R i q)] [∀ i, Enc (γ i)] {bd : ∀ i, J i → ℕ} {t : ∀ i, Alg (Ask (J i) (R i)) (γ i)}
    (fast : Fast Γ bd t) : ∃ n, PBd Γ n ∧ ∀ i, (t i).total (askAns (bd i)) (Sum.elim 0 1) ≤ n i ∧
      ∀ q, (t i).Asked (askAns (bd i)) (.inr q) → bitSize q ≤ n i := by
  obtain ⟨E, hE, events⟩ := fast.events
  obtain ⟨K, hK, asks⟩ := fast.feas.asks
  refine ⟨_, hE.add ((PBd.const 2).mul hK), fun i => ⟨?_, fun q asked => ?_⟩⟩
  · grw [count_le_events fun q => by cases q <;> simp, events i, ← Nat.le_add_right]
  · have query_le : 2 + leafCount q ≤ K i := asks i _ asked
    have written : bitSize q + 1 = 2 * leafCount q := length_bitsOf q
    omega

/-- A classical reduction; the bound `s` for the size of the queries comes from the running time. -/
theorem yields_of_fast_of_narrow [∀ i x, Dec (R i x)] {g : ι → ℕ} {o : ι → ℕ → ℕ}
    {t : ∀ i (x : I i), Alg (Ask (J i) (R i)) (Option (O i x))}
    (fast : Fast ((Ctx.of ι).ext I fun i x => (A i).IsInstance x ∧ bitSize x ≤ b i) (fun z => solBd (g z.1)) fun z =>
      t z.1 z.2.1) (hb : PolyU (.of ι) b) (narrow : ∀ s, PolyU (.of ι) s → Narrow (.of ι) A' s fun i => o i (s i))
      (total : ∀ i, (A' i).Total)
    (wins : ∀ i (𝒪 : RandomFunction (J i) (R i)), 𝒪.Solves (A' i) (2 / 3) → ∀ x, (A i).IsInstance x → bitSize x ≤ b i →
      ((t i x).prob (askLaws (solBd (g i)) 𝒪.spec) fun o => ¬∃ y ∈ o, (A i).IsSolution x y) ≤ .ofReal (1 / 3)) :
    Yields G (.of ι) A b A' fun i s V U => U.Made (implementation (fun x => .asking (solBd (g i)) (t i x))
      fun x => (A i).IsInstance x ∧ bitSize x ≤ b i) (V.resize s (o i s)).trim ∧
      ∀ x q, (A i).IsInstance x → bitSize x ≤ b i → (t i x).Asked (askAns (solBd (g i))) (.inr q) → bitSize q ≤ s := by
  have small : Small (.of ι) I fun i x => (A i).IsInstance x ∧ bitSize x ≤ b i :=
    .of_le hb.bd fun _ x h => (leafCount_le_length_bitsOf x).trans h.2
  obtain ⟨n, hn, bound⟩ := exists_query_bound fast
  obtain ⟨_, hn', n_le⟩ := hn.of_ext small
  obtain ⟨s, hs, le_s⟩ := ok_of.exists_le hn'
  have le i x hx : n ⟨i, x, hx⟩ ≤ s i := (n_le i x hx).trans (le_s i)
  have ho := narrow s hs
  obtain ⟨_, lin, made⟩ := exists_made_of_fast (G := G) (A := A) (p := fun _ => 2 / 3) (bd := fun i _ => solBd (g i))
    (Hyp := fun w β => Solver (A' w.1) (s w.1) β)
    (Goal := fun i W => ∀ x, (A i).IsInstance x → bitSize x ≤ b i → 2 / 3 ≤ (A i).wins x (W x)) ho.ins ho.outs hb
    (fun _ _ h x hx le => ⟨⟨hx, le⟩, h x hx le⟩) fast hs
    (fun i x hx => (bound ⟨i, x, hx⟩).1.trans (Nat.cast_le.2 (le i x hx))) fun w β hβ W hW x hx small =>
      (hW x ⟨hx, small⟩).below.le_pr (by norm_num) (prob_le_of_short (total w.1)
        (fun q asked => ((bound ⟨_, x, hx, small⟩).2 q asked).trans (le ..))
        (fun 𝒪 solves => (wins _ 𝒪 solves x hx small).trans_eq (by norm_num)) hβ.2)
  exact ⟨s, _, hs, (ho.comp lin).mono (fun _ _ h => h.2) fun _ _ h => h, fun i V hV =>
    ⟨by simpa only [and_assoc, and_self] using made i _ (ho.boxed hV.2), fun x q hx small asked =>
      ((bound ⟨i, x, hx, small⟩).2 q asked).trans (le ..)⟩⟩

@[inherit_doc yields_of_fast_of_narrow]
theorem yields_of_fast [∀ i x, Dec (R i x)] {g : ι → ℕ}
    {t : ∀ i (x : I i), Alg (Ask (J i) (R i)) (Option (O i x))}
    (fast : Fast ((Ctx.of ι).ext I fun i x => (A i).IsInstance x ∧ bitSize x ≤ b i) (fun z => solBd (g z.1)) fun z =>
      t z.1 z.2.1) (hb : PolyU (.of ι) b) (hg : PolyU (.of ι) g) (fits : ∀ i, (A' i).Fits (solBd (g i)))
      (total : ∀ i, (A' i).Total)
    (wins : ∀ i (𝒪 : RandomFunction (J i) (R i)), 𝒪.Solves (A' i) (2 / 3) → ∀ x, (A i).IsInstance x →
      ((t i x).prob (askLaws (solBd (g i)) 𝒪.spec) fun o => ¬∃ y ∈ o, (A i).IsSolution x y) ≤ .ofReal (1 / 3)) :
    Yields G (.of ι) A b A' fun i s V U =>
      MadeOf U V s (g i) (fun x => .asking (solBd (g i)) (t i x)) (A i).IsInstance (b i) ∧
      ∀ x q, (A i).IsInstance x → bitSize x ≤ b i → (t i x).Asked (askAns (solBd (g i))) (.inr q) → bitSize q ≤ s :=
  (yields_of_fast_of_narrow (o := fun i s => 64 * (s + g i) ^ 3) fast hb (fun _ hs => .of_fits hs hg fits) total
    fun i 𝒪 h x hx _ => wins i 𝒪 h x hx).rel fun _ _ _ _ => id

end QL.P03
