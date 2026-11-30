/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.Given.Interp.Course
import QL.Cited.Reg09.Classical.Routines
public import QL.Quantum.Built.Party.Untold
import QL.Quantum.Built.Universal.Applying
public import QLStatement.Cited.Followed
import QL.Close.Party.Code
public import QL.Cited.Reg09.Quantum.Follows
public import QL.Algo.Lattice.Basis.Solve
import QL.Quantum.Texts.Calls.Obeys

/-! # Algorithms that call the circuit of a given program, and texts with quantum steps ([Reg09], Lemma 3.14) -/

public section

namespace QL

section

open Cryptography Process Common

variable {Γ Δ : Ctx}

section
variable {β : Γ.ι → Type} [∀ i, Enc (β i)] {R : ∀ i, Text outcomeSig (β i)} {K : ∀ i, PMF (β i)}

variable (Γ R K) in
/-- The text `R i` is carried out exactly: at most `k` calls of `C i`, output of the law `K i`. -/
@[expose] def Delivers : Prop := ∃ᵈ k : ℕ, ∃ C : Γ.ι → Common.QuantumCircuit, Poly Γ C ∧
  EffT Γ.prec (fun _ => true) (fun p _ y => leafCount y ≤ p.2.1.n) (fun p => R p.1) ∧
  ∀ i, (C i).WellFormed ∧ (R i).party.Calls k ∧ (∀ ans D, (R i).party.Asked ans D → D = C i) ∧
    ∀ 𝒪, 𝒪 (C i) = (outcome (C i)).map some → (R i).party.call 𝒪 = K i

theorem Delivers.le (h : Delivers Γ R K) {φ : Δ.ι → Γ.ι} (hφ : Δ.Le Γ φ) :
    Delivers Δ (fun j => R (φ j)) fun j => K (φ j) :=
  have ⟨k, _, hC, fast, spec⟩ := h
  ⟨k, _, hC.le hφ, fast.le hφ.under, fun j => spec (φ j)⟩

end

section
variable {ι : Type} {α β : ι → Type} [∀ i, Enc (α i)] [∀ i, Enc (β i)] {x : ∀ i, α i} {K : ∀ i, PMF (β i)}

/-- A classical program asks nothing. -/
theorem Cryptography.Code.Samples.exists_delivers {P : Code} [ProgramTable.Tabled nofun P.prog] (h : P.Samples x K) :
    ∃ R, Delivers (.given x) R K ∧ ∀ i, P.Draw (x i) (R i) := by
  obtain ⟨R, fast, spec⟩ := h.exists_draw
  have silent i ans D : ¬((R i).inside : Text outcomeSig _).party.Asked ans D := mt asked_party.1 not_asked_inside
  have never i : ((R i).inside : Text outcomeSig _).party.Calls 0 := costs_of_not_asked (silent i ⊤)
  exact ⟨fun i => (R i).inside, ⟨0, fun _ => .empty, .const _, (fast.time.le Ctx.Le.refl.ext).inside, fun i =>
    ⟨Common.QuantumCircuit.wf_empty, never i, fun ans D asked => (silent i ans D asked).elim,
      fun _ _ => (call_party_inside ..).trans (fast.law i)⟩⟩, fun i => (spec i).answered _⟩

/-- A quantum algorithm; if an answer is no outcome, what `f` writes is decoded. -/
theorem Cryptography.QPTBy.exists_delivers [∀ i, Dec (β i)] {g f : Code} [ProgramTable.Tabled nofun g.prog]
    [ProgramTable.Tabled nofun f.prog] (h : QPTBy g f x K) {Γ : Ctx} {φ : Γ.ι → ι} (input : Γ.Le (.given x) φ)
    (decode : PolyDec Γ fun j => β (φ j)) :
    ∃ R : ∀ i, Text outcomeSig (β i), Delivers Γ (fun j => R (φ j)) (fun j => K (φ j)) ∧
      ∀ i, RunQ g f (x i) (R i) := by
  have known : Poly Γ fun j => x (φ j) := Poly.given.le input
  obtain ⟨C, out, circuit, law, time, output⟩ := h
  let read i (y : List Bool) : β i := dec (QL.output (course f.prog (x i, y)))
  let last i (y : List Bool) : Text outcomeSig (β i) := passing (x i, y) (course f.prog (x i, y)) (read i y)
  have reads i y (hy : y ∈ (outcome (C i)).support) : read i y = out i y := by
    simp only [read, time.output_course (output ⟨i, y, hy⟩), dec_enc]
  let R i := (passing (x i) (course g.prog (x i)) (C i)).bind fun D =>
    (put (S := outcomeSig) D).bind fun y : Option (List Bool) => last i (y.getD [])
  have party i : (R i).party = ask (S := outcomeSig) (C i) fun y : Option (List Bool) => ret (read i (y.getD [])) := by
    simp only [R, last, party_bind, party_passing, ret_bind]
    rfl
  have delivers j 𝒪 (faithful : 𝒪 (C (φ j)) = (outcome (C (φ j))).map some) : (R (φ j)).party.call 𝒪 = K (φ j) := by
    rw [party, call_ask, faithful, (law _).2, PMF.bind_map]
    exact PMF.bind_congr_support fun y hy => congrArg PMF.pure (reads _ y hy)
  have runs i : RunQ g f (x i) (R i) := by
    refine ⟨_, last i, circuit.run i, fun D written y hy => ?_, rfl⟩
    obtain rfl := written.unique (circuit.2 i)
    simpa only [last, reads i y hy, Code.ran] using Code.run_ran time (output ⟨i, y, hy⟩)
  have single i : (R i).party.Calls 1 := party i ▸ ⟨le_rfl, fun _ => trivial⟩
  have only i ans D (asked : (R i).party.Asked ans D) : D = C i := by simpa [party, Asked] using asked
  refine ⟨R, ⟨1, _, circuit.poly.le input, ?_, fun j => ⟨(law _).1, single _, only _, delivers j⟩⟩, runs⟩
  refine (EffI.run circuit.1 known.weaken fun p => circuit.2 (φ p.1)).bind
    ((EffI.put (S := fun _ => outcomeSig) (by poly) (.of_le polyU_prec.bd.weaken fun _ _ h => h)).bind ?_)
  exact .passing_share (by poly) (time.poly_course (by poly)) fun states =>
    decode.feed Ctx.Le.refl.ext⁺ states.output

end

private theorem leafCount_le_of_readable {O : Type} [Enc O] {o : ℕ} {y : Option O} (h : Readable o reading y) :
    leafCount y ≤ o + 2 := by
  cases y with
  | none => exact Nat.le_add_left ..
  | some z =>
    obtain ⟨l, e⟩ := h.resolve_left nofun
    have spelled := (prefix_of_reading e.symm).length_le
    have := leafCount_le_length_bitsOf z
    have : leafCount (some z) = 2 + leafCount z := rfl
    simp only [List.length_cons, List.length_ofFn] at spelled
    omega

variable {I O : Γ.ι → Type} [∀ i, Enc (I i)] [∀ i, Enc.Injective (I i)] [∀ i, Dec (I i)] [∀ i, Enc (O i)]
  [∀ i, Enc.Injective (O i)] {R : ∀ i, I i → Text outcomeSig (Option (O i))}
  {W : ∀ i, RandomFunction (I i) fun _ => O i}

/-- The circuit of the given programs stands in the calls of `T`; the result is `T'`. -/
theorem Delivers.exists_running [HMode] {a o : Γ.ι → ℕ}
    (h : Delivers (Γ.all I) (fun p => R p.1 p.2.1) fun p => W p.1 p.2.1) (hΓ : (QCtx.of Γ).Ok) (short : Small Γ I ⊤)
    (decode : PolyDec Γ I) : ∃ a' o' : Γ.ι → ℕ, PolyU Γ a' ∧ PolyU Γ o' ∧
      ∀ {γ : Γ.ι → Type} [∀ i, Enc (γ i)] {c} {T : ∀ i, Alg holeSig (γ i)}, PBd Γ c →
        HFast Γ a' o' (fun _ => 1) c T → ∃ c' T', PBd Γ c' ∧ HFast Γ a o (fun _ => 1) c' T' ∧ ∀ i,
          (∀ A, Follows (a' i) (o' i) A (T i) → Follows (a i) (o i) (A.running (R i)) (T' i)) ∧
          ∀ β : HBox (a i) (o i), ∃ β' : HBox (a' i) (o' i), β'.answer reading = W i ∧
            ∀ ν, (T i).Dist (holeLaws β') ν → (T' i).Dist (holeLaws β) ν := by
  obtain ⟨k, C, hC, fast, spec⟩ := h
  obtain ⟨formed, fewCalls, only, delivers⟩ := by simpa only [forall_and] using spec
  let ok i (D : Common.QuantumCircuit) := ∃ x, True ∧ D = C ⟨i, x, trivial⟩
  have few : Small Γ (fun _ => Common.QuantumCircuit) ok := short.image (f := fun i x => C ⟨i, x, trivial⟩) hC
  obtain ⟨a₀, o₀, U₀, ha₀, ho₀, hU₀, cost₀, universal⟩ := exists_applying hΓ few
    (fun i _ ⟨x, _, e⟩ => e ▸ formed _) a o
  obtain ⟨size, hsize, small⟩ := short
  obtain ⟨b, hb, room⟩ := hΓ.exists_le hsize
  have first : Poly Γ fun i => (dec BinaryTree.nil : I i) := decode.feed .refl (.const _)
  have bound : PolyU (Γ.all I) fun p => o₀ p.1 + 2 := by poly
  obtain ⟨a', o', r, E, U, ha', ho', hU, cost, unit⟩ := exists_enactingOn (D := R) (ex := true) (ok := ok)
    (rd := fun _ => reading) (out := fun _ => id) (back := fun _ => reading) (z := fun _ => none) hΓ ha₀ ho₀ hb
    (.un_const 0) (.reading (PolyDec.list .bool) .var) few (hC.le (Ctx.Le.refl.cut first fun _ => trivial))
    (fun _ => ⟨_, trivial, rfl⟩) (fun i x ans D asked => ⟨x, trivial, only ⟨i, x, trivial⟩ ans D asked⟩) decode
    first .none .var (fun _ _ _ => id)
    ((fast.le (Ctx.Le.refl.cut (x := fun p => ⟨o₀ p.1 + 2⟩) bound fun _ => trivial)).anti fun _ q _ => by
      cases q
      exacts [leafCount_le_of_readable, id]) k
    fun n e i x => (Nat.cast_inj.1 e : k = n) ▸ fewCalls ⟨i, x, trivial⟩
  choose wf builds copies fits runs using unit
  choose wf₀ builds₀ law₀ using universal
  have calls {a o : Γ.ι → ℕ} {U : ∀ i, HUnit (a i) (o i)} (cost : PBd Γ fun i => (U i).cost) :
      PBd Γ fun i => (U i).calls := cost.of_le fun _ => HCirc.calls_le_cost.trans (Nat.le_add_left ..)
  refine ⟨a', o', ha', ho', fun {γ _ c T} hc quick => ⟨_, _, (hc.mul (calls cost)).mul (calls cost₀),
    (quick.fill hU cost wf).fill hU₀ cost₀ wf₀, fun i => ⟨fun A follows => ?_, fun β => ?_⟩⟩⟩
  · have inside x : leafCount x ≤ b i := (small i x trivial).trans (room i)
    have running : Builds (a₀ i) (o₀ i) (running (R i)) (U i) := fun 𝓑 ready =>
      have ⟨𝓢, e, carries, built⟩ := builds i 𝓑 ready
      ⟨𝓢, e, carries, r i, E i, built, fun x => ⟨fits i x (inside x), (runs i x (inside x)).1 _⟩⟩
    exact ((follows.after (wf i) running).after (wf₀ i) (builds₀ i)).mono
      fun 𝓢 s printed => ⟨ok i, fun x D asked => ⟨x, trivial, only ⟨i, x, trivial⟩ _ D asked⟩, printed⟩
  · refine ⟨(U i).box (wf i) ((U₀ i).box (wf₀ i) β), funext fun x => ?_,
      fun ν law => (law.hole_fill (quick.wf i)).hole_fill ((quick.fill hU cost wf).wf i)⟩
    have inside : leafCount x ≤ b i := (small i x trivial).trans (room i)
    rw [HBox.answer, ite_eq_left (fits i x inside)]
    exact (PMF.eq_of_tv_le_zero ((runs i x inside).2 _)).trans
      (delivers ⟨i, x, trivial⟩ _ (law₀ i β _ ⟨x, trivial, rfl⟩))

/-- The same for an algorithm that is steered by a printed one. -/
theorem Steered.running {γ : Γ.ι → Type} [∀ i, Enc (γ i)] {A : ∀ i, Printed (γ i)} {Spec L}
    (h : Steered Γ A Spec L) (given : Delivers (Γ.all I) (fun p => R p.1 p.2.1) fun p => W p.1 p.2.1)
    (short : Small Γ I ⊤) (decode : PolyDec Γ I) : Steered Γ (fun i => (A i).running (R i))
      (fun i _ _ _ K => ∃ (a o : ℕ) (β : HBox a o), β.answer reading = W i ∧ Spec i β K) L := by
  refine ⟨fun {Δ _ φ a o} le ok ha ho => ?_⟩
  let _ := HMode.plain
  obtain ⟨a', o', ha', ho', fill⟩ := (given.le le.under).exists_running (a := a) (o := o) (R := fun j => R (φ j))
    (W := fun j => W (φ j)) ok (short.le le) (decode.feed le.ext .var)
  obtain ⟨c, T, hc, fast, -, spec⟩ := h.run le ok ha' ho'
  obtain ⟨c', T', hc', fast', filled⟩ := fill hc fast
  refine ⟨c', T', hc', fast', nofun, fun j => ⟨(filled j).1 _ (spec j).1, fun β => ?_⟩⟩
  obtain ⟨β', answers, law⟩ := (filled j).2 β
  obtain ⟨K, ν, claim, near, dist⟩ := (spec j).2 β'
  exact ⟨K, ν, ⟨_, _, β', answers, claim⟩, near, law ν dist⟩

end

/-! ## Programs that follow texts with quantum steps -/

open Common Cryptography Process Real

theorem call_putTest {I : Type} (𝒪 : RandomFunction I fun _ => Bool) (y : I) :
    (putTest y).party.call 𝒪 = (𝒪 y).map (·.getD false) := by
  rw [putTest, party_bind, call_bind, party_put, call_query]
  rfl

/-- On the machine: the circuits `C i` are computed from the input. -/
theorem Steered.exists_serves {ι : Type} {u L : ι → ℕ} {α γ : ι → Type} [∀ i, Enc (α i)]
    [∀ i, Enc (γ i)] [∀ i, Enc.Injective (γ i)] {x : ∀ i, α i} {A : ∀ i, Printed (γ i)} {Spec}
    (h : Steered (told u x) A Spec L) {C : ι → Common.QuantumCircuit} (hC : Poly (told u x) C)
    (wf : ∀ i, (C i).WellFormed) :
    ∃ᵈ s : MadeQ, ∀ i, (C i).Serves s.qalg (u i) (x i) (A i) ∧
      ∃ K, Spec i ((C i).box (wf i) (C i).blank) K ∧
        Access.Near @PolyQuantumProgram.Returns s.qalg (u i) (x i) (L i) K := by
  let _ := HMode.plain
  obtain ⟨c, T, -, fast, -, spec⟩ := h.run .refl .given hC.circuit_a hC.circuit_o
  obtain ⟨s, H⟩ := (fast.map (f := fun _ => some) Poly.var.some).exists_runner (.const 1) hC wf
  refine ⟨s, fun i => ⟨(H i).2 _ ((spec i).1.within fun serves => serves.bind fun _ _ => .pure _), ?_⟩⟩
  obtain ⟨K, ν, claim, near, law⟩ := (spec i).2 ((C i).box (wf i) (C i).blank)
  exact ⟨K, claim, fun Φ hΦ => (H i).1 Φ fun μ hμ => hμ.eq_of_dist (law.map some) ▸ hΦ ν near⟩

section
variable {α β I O : Type} [Enc α] [Enc β] [Enc I] [Enc O] {g : Ticker} {P : PolyQuantumProgram} {u : ℕ} {x : α}
  {A : Printed β} {Φ : PMF (Option β) → Prop} (finds : g.Finds u x)
include finds

theorem Common.QuantumCircuit.Serves.after {C : Common.QuantumCircuit} (h : C.Serves P u x A)
    (halts : P.Returns u x Φ) :
    C.Serves (P.after g) u x A := PolyQuantumProgram.Follows.after finds h halts

theorem Common.Running.after {R : I → Text outcomeSig (Option O)} (h : Running R P u x A) (halts : P.Returns u x Φ) :
    Running R (P.after g) u x A := Common.QuantumCircuit.Serves.after finds h halts

end

namespace Reg09

/-- `K x` is the law of the quantum step with the decoder `D x`, which calls `𝒪`. -/
@[expose] def Steps {n : ℕ} {Ξ I O : Type}
    (D : Query n Ξ → RatVector n → Text (functionInterface I (Option O)) (Coef n))
    (𝒪 : I → PMF (Option O)) (K : Query n Ξ → PMF (Coef n)) : Prop :=
  ∀ ok C, (∀ x, ok x → x.Valid ∧ ∀ y, C x.ξ y = (D x y).party.call 𝒪) → IsStep ok C K

/-- The decoder `D` is fast, its queries are short, and `rd` reads the answers off the bits. -/
structure Decoder (Γ : Ctx) {Ξ I O : Γ.ι → Type} [∀ i, Enc (Ξ i)] [∀ i, Enc (I i)] [∀ i, Enc (O i)] {n : Γ.ι → ℕ}
    (rd : ∀ i, List Bool → Option (O i)) (idle : ∀ i, I i)
    (D : ∀ i, Query (n i) (Ξ i) → RatVector (n i) → Text (functionInterface (I i) (Option (O i))) (Coef (n i))) :
      Prop where
  read : Poly (Γ.all fun _ => List Bool) fun p => rd p.1 p.2.1
  short : Small Γ I ⊤
  poly_idle : Poly Γ idle
  fast : ∀ {Δ : Ctx} [Δ.Metered] {φ : Δ.ι → Γ.ι} {x : ∀ j, Query (n (φ j)) (Ξ (φ j))} {y}, Δ.Le Γ φ → Poly Δ x →
    Poly Δ (fun j => (x j).B) → Poly Δ y → (∀ j, (x j).Valid) →
      EffT Δ (fun _ => false) (fun _ => ⊤) fun j => D (φ j) (x j) (y j)

local_rules [le] Decoder

theorem effT_putTest {Γ : Ctx} {I : Γ.ι → Type} [∀ i, Enc (I i)] {P ex} :
    EffT (Γ.ext I P) ex (fun _ => ⊤) fun p => putTest p.2.1 := by poly [putTest]

/-- The circuit as an oracle whose answers are read by `rd`. -/
structure Reads {G I O : Type} [Gates G] [Gates.Matrices G] [Gates.Lawful G] [Enc I] (rd : List Bool → Option O)
    (𝒪 : QBox G → RandomFunction I fun _ => O) : Prop where
  calls : ∀ C wf σ, 𝒪 (.calls C wf σ) = (C.boxM wf σ).answer rd
  given : ∀ C wf, 𝒪 (.given C wf) = (C.box wf C.blank).answer rd
  device : ∀ E σ hσ, 𝒪 (.device E σ hσ) = E.ask σ rd

section
variable {G I O : Type} [Gates G] [Gates.Matrices G] [Gates.Lawful G] [Enc I]

theorem reads_orc [Enc O] : Reads (G := G) (I := I) (O := O) reading QBox.orc :=
  ⟨fun C wf σ => funext fun _ => by rw [HBox.answer, QuantumCircuit.law_boxM]; rfl,
    fun C wf => funext fun _ => by rw [HBox.answer, QuantumCircuit.law_box]; rfl, fun _ _ _ => rfl⟩

theorem reads_test : Reads (G := G) (I := I) List.head? QBox.test :=
  ⟨fun C wf σ => funext fun _ => by rw [HBox.answer, QuantumCircuit.law_boxM]; rfl,
    fun C wf => funext fun _ => by rw [HBox.answer, QuantumCircuit.law_box]; rfl, fun _ _ _ => rfl⟩

end

/-- An algorithm with coherent calls follows the text `t` with quantum steps. -/
theorem Decoder.steered {Γ : Ctx} {n κ : Γ.ι → ℕ} {γ Ξ I O : Γ.ι → Type} [∀ i, Enc (γ i)] [∀ i, Enc (Ξ i)]
    [∀ i, Enc (I i)] [∀ i, Enc.Injective (I i)] [∀ i, Enc (O i)] [∀ i, Enc.Injective (O i)] {rd idle D}
    (h : Decoder Γ (Ξ := Ξ) (I := I) (O := O) (n := n) rd idle D) (hκ : PolyU Γ κ)
    {t : ∀ i, Text (stepSig (n i) (Ξ i)) (γ i)} {Spec : ∀ i, RandomFunction (I i) (fun _ => O i) → PMF (γ i) → Prop}
    (ht : EffT Γ (fun _ => false) (fun _ => Query.Output) t) {H : ∀ i, Query (n i) Unit → Prop} (heads : Small Γ _ H)
    (bases : Small Γ (fun i => RatMatrix (n i) (n i)) fun i B => ∃ y, H i y ∧ B = y.B)
    (asks : ∀ i y, (t i).party.Asked Query.Output y → y.Valid ∧ H i y.head)
    (law : ∀ i 𝒪 K, Steps (D i) 𝒪 K → Spec i 𝒪 ((t i).party.call K)) {mode : HMode} :
    Steered Γ (fun i => withSteps (rd i) (1 / 2 ^ κ i) (D i) (t i)) (fun i _ _ β => Spec i (β.answer (rd i))) κ none
      mode := by
  refine ⟨fun {Δ _ φ a o} le ok ha ho => ?_⟩
  have h := h.le le
  obtain ⟨c, T, hc, fast, spec⟩ := exists_withSteps (rd := fun j => rd (φ j)) (D := fun j => D (φ j))
    (ok := fun _ => Query.Valid) ok ha ho (hκ.le le) h.read h.short h.poly_idle (fun _ _ => id)
    (fun valid _ basis => by poly)
    (ht.le le) (heads.le le) (bases.le le) fun j => asks (φ j)
  refine ⟨c, T, hc, fast.mono (.const 9) (fun _ => le_rfl) fun _ => le_rfl, nofun, fun j => ⟨(spec j).1, fun β => ?_⟩⟩
  obtain ⟨K, μ, steps, dist, near⟩ := (spec j).2 β
  exact ⟨_, μ, law _ _ K steps, near, dist⟩

end Reg09

end QL
