/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.Close.Short.Quick
public import QLStatement.P03.Lemmas.One
public import QL.P03.Decoding.Quantum
public import QL.P03.PartOne.Checks
public import QL.P03.PartOne.Runners
import QL.P03.PartOne.Bridge
import QL.Quantum.Texts.Close.Gates
public import QL.Quantum.Built.Universal.Untold
public import QL.Algo.Lattice.Basis.Solve
import QL.P02.QFinite.Lift
public import QL.P02.QWords

/-! # Paper 3, Section 2.1: algorithms over a given set of gates -/

public section

namespace QL.P03

open QL.Common Alg
open scoped NNReal

theorem half_pow_le_tolerance (k : ℕ) : 2⁻¹ ^ (k + 7) ≤ tolerance :=
  (pow_le_pow_of_le_one zero_le (by norm_num) (Nat.le_add_left 7 k)).trans
    (by rw [← NNReal.coe_le_coe]; norm_num [tolerance])

/-- Words for the rotations and phase shifts are written out as circuits. -/
private theorem quick_of_words {G : Type} [Gates G] [Gates.Matrices G] [Gates.Lawful G] [Enc G] [Spelling G]
    [Spelling.Polys G] {E : HEnv} [Spelling.Sound G E] [HMode] [Phase] [Hosts G] [P02.Turns] {W}
    (worded : P02.Turns.Worded E W) : P02.Turns.Quick G := by
  obtain ⟨C, poly, spec⟩ := Circ.exists_circuit (G := G) E
  refine ⟨fun p => C (W p.1 p.2.1 p.2.2).circ, .of_rule fun _ _ sum hp => ?_, fun k e d => ?_⟩
  · have words := worded.poly hp.fst (.of_le hp.snd.fst sum fun _ => Nat.le_add_right ..)
      (.of_le hp.snd.snd sum fun _ => Nat.le_add_left ..)
    exact poly (worded.spare.un_add (.un_const 2)) (words.1.hcirc_circ words.2)
  obtain ⟨unitary, outs, entries⟩ := spec _ _ (worded.wf k e d 0 0).circ
  refine ⟨unitary, outs, fun x y => ?_⟩
  have wires (x : P02.Two × P02.Further) : List.ofFn (P02.turnWires _ x) =
      decide (x.1.1 = 1) :: decide (x.1.2 = 1) :: .ofFn (x.2 · = 1) := by
    rw [List.ofFn_succ, List.ofFn_succ]
    rfl
  beta_reduce
  rw [← wires, ← wires, entries, (worded.wf k e d 0 0).gatesOp_circ]
  cases k
  exacts [(congrFun₂ (worded.rot e d) x y).symm, (congrFun₂ (worded.shift e d) x y).symm]

/-- The circuits over the gates of the machine. -/
theorem quick_machine : @P02.Turns.Quick Crypto.Gate _ _ _ .machine :=
  @quick_of_words _ _ _ _ _ _ _ _ _ .plain .all _ .machine _ (@P02.Turns.worded_machine .plain .trivial)

/-- The parameters stand before the circuit, or its sizes, and the instance. -/
theorem poly_numbers {ι : Type} {α β γ : ι → Type} [∀ i, Enc (α i)] [∀ i, Enc (β i)] [∀ i, Enc (γ i)] {u : ι → ℕ}
    {a : ∀ i, α i} {b : ∀ i, β i} {z : ∀ i, γ i} : Poly (untoldCtx u fun i => ((a i, b i), z i)) a :=
  (poly_untold (x := fun i => ((a i, b i), z i))).fst.fst

/-- The number in the bound for the time in Section 12 is computed from the parameters. -/
theorem poly_cvpTime {Γ : Ctx} {n m q : Γ.ι → ℕ} {α2 δ : Γ.ι → ℚ} (h : Poly Γ fun i => (n i, m i, q i, α2 i, δ i)) :
    Poly Γ fun i => cvpTime (m i) (α2 i) (δ i) := by poly [cvpTime]

section
variable {α I : Type} {O : I → Type} [Enc α] [Enc I] [∀ z, Enc (O z)] {u : ℕ} {a : α} {A B : Search I O} {p : ℝ}

/-- A solver of `B` solves the easier problem `A`. -/
theorem solves_of_sub {P : QRunner} (h : P.Solves u a B p) (sub : A.Sub B) : P.Solves u a A p :=
  fun z hz => (h z (sub z hz).1).mono (sub z hz).2 le_rfl

end

/-- The text has one law, so that every law below it is this law. -/
theorem of_below [HMode] [Phase] {Γ : Ctx} {γ : Γ.ι → Type} [∀ i, Enc (γ i)] {a o N c : Γ.ι → ℕ}
    {t : ∀ i, Alg holeSig (γ i)} (h : HFast Γ a o N c t) {i} {β : HBox (a i) (o i)} {Φ : PMF (γ i) → Prop}
    (hΦ : ∀ μ, (t i).Dist (holeLaws β) μ → Φ μ) (μ) (below : (t i).Below (holeLaws β) μ) : Φ μ :=
  have ⟨ν, law⟩ := h.exists_dist i β
  below.eq_of_dist law ▸ hΦ ν law

/-- A job with an input register, written as a template. -/
private theorem exists_reading {G : Type} [Gates G] [Gates.Matrices G] [Spelling G] {E : HEnv} [Spelling.Sound G E]
    (ρ : HReader) : ∃ S : Reading G, ∀ y, (ρ.job y).template G = S.on y := by
  obtain ⟨not, flips, loaded⟩ := ρ.rest.template_load (G' := G)
  refine ⟨⟨_, ρ.load.map fun c => (c.1, not c.2.1, not c.2.2), List.forall_mem_map.2 fun c _ => ?_⟩, fun y => ?_⟩
  · exact List.forall_mem_cons.2 ⟨flips _, List.forall_mem_singleton.2 (flips _)⟩
  · refine (loaded _).trans (congrArg (Template.mk _ _) (congrArg₂ List.cons (Prod.ext rfl ?_) rfl))
    refine (List.map_map ..).trans (.trans (List.map_congr_left fun c _ => ?_) (List.map_map ..).symm)
    dsimp only [Function.comp_apply]
    cases y.getD c.1 false <;> rfl

/-- The program that writes the jobs as templates follows what the jobs follow. -/
theorem follows_of_executes [HMode] [Phase] [Among] {G G' α γ : Type} [Gates G] [Gates.Matrices G] [Gates.Lawful G]
    [Gates G'] [Gates.Matrices G'] [Enc G'] [Spelling G'] {E : HEnv} [Spelling.Sound G' E] [Hosts G'] [Enc α] [Enc γ]
    {P : PolyOracleProgram} {u : ℕ} {x : α} {t : Alg holeSig (Option γ)} {C : Common.QuantumCircuit G} {A}
    (h : P.Executes u x (fun T => T.qubits * 2 + 1) (t.subst (Hole.trusted · G'))) (wf : C.WellFormed)
    (follows : Follows C.inputQubits C.outputQubits A t) (env : Among.ok E := by trivial) : P.Follows C u x A G' :=
  have ⟨script, out, printed, shown⟩ := exists_script (G' := G') wf follows env
  ⟨script, printed, out, fun κ input given => shown (h κ input given)⟩

section
variable {G : Type} [Gates G] [Gates.Matrices G] (I : Instance G)

theorem Instance.isData : Data I.B I.τ2 := ⟨isBasis_iff.1 I.basis, I.τ_pos⟩

theorem Instance.range : Range I.n I.δ := ⟨I.one_le, I.δ_pos, I.δ_le⟩

/-- The distinguisher as a box. -/
theorem Instance.exists_box [Gates.Lawful G] [HMode] [Phase] (E : HEnv := .trivial) :
    ∃ β : HBox (I.n * I.p) 1, β.Plain ∧ β.env = E ∧ I.acc = boxLaw I.p β ∧
      holeLaws (I.D.box I.test.wf I.D.blank E) = holeLaws β ∧ ∀ {α : Type} {t : Alg holeSig α} {s μ},
        t.DistWithin (I.D.box I.test.wf I.D.blank E) s μ → t.DistWithin β s μ := by
  obtain ⟨n, p, B, τ2, δ, ⟨a, o, w, l⟩, acc, hn, basis, τ0, δ0, δ1, ⟨wf, rfl : a = _, rfl : o = _⟩, tests⟩ := I
  exact ⟨_, Common.QuantumCircuit.plain_box wf E, rfl, (tests.eq ⟨wf, rfl, rfl⟩ E).trans (funext fun y => hbit_ofFn ..),
    rfl, id⟩

end

variable {G ι : Type} [Gates G] [Gates.Matrices G] [Gates.Lawful G] [Enc G] [Gates.Kitted G] {α γ : ι → Type}
  [∀ i, Enc (α i)] [∀ i, Enc (γ i)] [∀ i, Enc.Injective (γ i)] {u N c k : ι → ℕ} {x : ∀ i, α i}
  {C : ι → Common.QuantumCircuit G} {t : ∀ i, Alg holeSig (Option (γ i))}

/-- CLOSING on the quantum machine. The circuit is computed once. -/
theorem exists_given {L : ι → ℕ} (h : HFast ((told u x).ext _ fun i D => D = C i) (fun j => (C j.1).inputQubits)
      (fun j => (C j.1).outputQubits) (fun j => N j.1) (fun j => c j.1) fun j => t j.1)
    (hN : PBd (told u x) N) (hL : PolyU (told u x) L) (hC : Poly (told u x) C) (wf : ∀ i, (C i).WellFormed) :
    ∃ᵈ s : MadeQ, ∀ i,
      (∃ μ, (t i).DistWithin ((C i).box (wf i) (C i).blank) (2⁻¹ ^ L i) μ ∧ s.qalg.Returns (u i) (x i) (· = μ)) ∧
      ∀ A ε, 2⁻¹ ^ L i ≤ ε → Follows (C i).inputQubits (C i).outputQubits A (t i) →
        s.qalg.FollowsOver ε (C i) (u i) (x i) A := by
  obtain ⟨_, _⟩ := Gates.Kitted.exists_letters (G := G)
  obtain ⟨s, runs⟩ := HFast.exists_runner_over (.gates .all G) .none (p := True) HMode.le_over h hL hN hC wf
  exact ⟨s, fun i => ⟨(runs i).1.imp fun _ h => ⟨h.1, h.2 _ rfl⟩, fun A _ le follows => ((runs i).2 A follows).mono le⟩⟩

/-- The same with the budget of the analysis. -/
theorem exists_returns
    (h : HFast ((told u x).ext _ fun i D => D = C i) (fun j => (C j.1).inputQubits) (fun j => (C j.1).outputQubits)
      (fun j => N j.1) (fun j => c j.1) fun j => t j.1) (hN : PBd (told u x) N)
    (hk : PolyU (told u x) k) (hC : Poly (told u x) C) (wf : ∀ i, (C i).WellFormed) : ∃ᵈ s : MadeQ, ∀ i, (∀ Φ,
      (∀ μ, (t i).DistWithin ((C i).box (wf i) (C i).blank) tolerance μ → Φ μ) → s.qalg.Returns (u i) (x i) Φ) ∧
      ∀ A, Follows (C i).inputQubits (C i).outputQubits A (t i) →
        s.qalg.FollowsOver (2⁻¹ ^ k i) (C i) (u i) (x i) A := by
  obtain ⟨s, runs⟩ := exists_given (L := fun i => k i + 7) h hN (hk.un_add (.const _)) hC wf
  refine ⟨s, fun i => ⟨fun Φ hΦ => ?_, fun A => (runs i).2 A _ (half_pow_le le_self_add)⟩⟩
  obtain ⟨μ, within, returns⟩ := (runs i).1
  exact returns.mono fun _ e => e ▸ hΦ μ (within.mono (half_pow_le_tolerance _))

/-- `exists_given` for a program that is not told `u` and computes it. -/
theorem exists_passing {L : ι → ℕ}
    (h : HFast ((told u x).ext _ fun i D => D = C i) (fun j => (C j.1).inputQubits) (fun j => (C j.1).outputQubits)
      (fun j => N j.1) (fun j => c j.1) fun j => t j.1)
    (hN : PBd (told u x) N) (hL : PolyU (told u x) L) (hC : Poly (told u x) C) (wf : ∀ i, (C i).WellFormed)
    (hu : Poly (untoldCtx u x) u) : ∃ᵈ s : MadeU, ∀ i,
      (∃ μ, (t i).DistWithin ((C i).box (wf i) (C i).blank) (2⁻¹ ^ L i) μ ∧
        ∀ good, s.runner.Finds (u i) (x i) good (μ.prob {o | ∃ y ∈ o, good y})) ∧
      ∀ A ε, 2⁻¹ ^ L i ≤ ε → Follows (C i).inputQubits (C i).outputQubits A (t i) →
        s.runner.FollowsOver ε (C i) (u i) (x i) A := by
  obtain ⟨host, passes⟩ := exists_counter (x := fun i => enc (x i)) (γ := γ) hu
  obtain ⟨s, runs⟩ := exists_given (u := fun _ => 0) (x := fun i => (UnaryNumber.mk (u i), x i)) (N := N) (c := c)
    (t := t)
    (h.le le_told.under) (hN.le le_told) (hL.le le_told) (hC.le le_told) wf
  refine ⟨(host, s), fun i => ?_⟩
  obtain ⟨⟨μ, within, returns⟩, follows⟩ := runs i
  exact ⟨⟨μ, within, fun good => (passes _ i).finds good _ (returns.mono fun _ e => e ▸ le_rfl)⟩,
    fun A ε le printed => (passes _ i).followsOver (returns.mono fun _ _ => trivial) (le_trans (by positivity) le)
      (follows A ε le printed)⟩

/-- The same for lower bounds that hold of all laws within the error. -/
theorem exists_finding {L : ι → ℕ}
    (h : HFast ((told u x).ext _ fun i D => D = C i) (fun j => (C j.1).inputQubits) (fun j => (C j.1).outputQubits)
      (fun j => N j.1) (fun j => c j.1) fun j => t j.1)
    (hN : PBd (told u x) N) (hL : PolyU (told u x) L) (hC : Poly (told u x) C) (wf : ∀ i, (C i).WellFormed)
    (hu : Poly (untoldCtx u x) u) : ∃ᵈ s : MadeU, ∀ i,
      (∀ good p, (∀ μ, (t i).DistWithin ((C i).box (wf i) (C i).blank) (2⁻¹ ^ L i) μ →
        p ≤ μ.prob {o | ∃ y ∈ o, good y}) → s.runner.Finds (u i) (x i) good p) ∧
      ∀ A ε, 2⁻¹ ^ L i ≤ ε → Follows (C i).inputQubits (C i).outputQubits A (t i) →
        s.runner.FollowsOver ε (C i) (u i) (x i) A :=
  have ⟨s, runs⟩ := exists_passing h hN hL hC wf hu
  ⟨s, fun i => have ⟨⟨μ, within, finds⟩, follows⟩ := runs i
    ⟨fun good _ hp => (finds good).mono (fun _ => id) (hp μ within), follows⟩⟩

/-! ## The circuits over the set of gates, exactly -/

variable [Letters G] [Gates.Equipped G]

omit [Gates.Kitted G] in
/-- CLOSING in the model of the paper, for jobs that have the gates of `G` and no gate T: the circuits carry them out
exactly. Jobs that read `y` from a register are handed over as circuits that do so. -/
theorem exists_exactly (h : HFast (told u x) (mode := HMode.all.gates G) (ph := .none) (fun i => (C i).inputQubits)
      (fun i => (C i).outputQubits) N c t) (wf : ∀ i, (C i).WellFormed) : ∃ᵈ (s : Made) (e : ℕ), (∀ i,
      (∃ μ, (t i).Dist (holeLaws ((C i).box (wf i) (C i).blank (Letters.env G))) μ ∧
        s.oalg.Coherent (u i) (x i) (C i) (c i) (N i * (bitSize (x i) + u i + 2) ^ e) (· = μ) G) ∧
      ∀ A, @Follows _ (C i).inputQubits (C i).outputQubits (HMode.all.gates G) .none A (t i) (.only (Letters.env G)) →
        s.oalg.Follows (C i) (u i) (x i) A G) ∧
      (∀ i, Common.Carries s.oalg (u i) (x i) (fun T => T.qubits * 2 + 1) ((t i).subst (Hole.trusted · G)) ∧
        ∀ ok : Template G → Prop, ((t i).Asks holeAns fun J => ok (J.template G)) →
          s.oalg.Asks (u i) (x i) ((C i).spec G) fun l => ∀ S ∈ l, ok S) ∧
      ∃ T : HReader → Reading G, ∀ i (ρs : List HReader) y, (t i).Lists (ρs.map (·.job y)) →
        ∀ 𝓛 : OracleClass _ fun _ => List Bool, s.oalg.Asks (u i) (x i) 𝓛 (· = (ρs.map T).reverse.map (·.on y)) := by
  let withGates := HMode.all.gates G
  let withoutT := Phase.none
  let among := Among.only (Letters.env G)
  obtain ⟨s, H⟩ := h.exists_runs G (E := Letters.env G)
  obtain ⟨e, he⟩ := h.exists_cost_le
  have run i := (H i).2 _ _ _ _ rfl rfl rfl (answers_box (wf i))
    (Common.QuantumCircuit.total_spec (wf i) G)
  have size i : N i * (leafCount (x i) + u i + 2) ^ e ≤ N i * (bitSize (x i) + u i + 2) ^ e := by
    gcongr
    exact leafCount_le_length_bitsOf _
  have coherent i Φ hΦ :
      s.oalg.Coherent (u i) (x i) (C i) (c i) (N i * (bitSize (x i) + u i + 2) ^ e) Φ G :=
    ⟨(run i).2.2.2 Φ hΦ _ fun _ _ h => h.template, (run i).2.1, (run i).2.2.1 _ ((he i).trans (Nat.cast_le.2 (size i)))⟩
  refine ⟨s, e, fun i => ⟨?_, fun A follows => ?_⟩, fun i => ⟨(H i).1, fun ok asks =>
    ((run i).2.2.2 ⊤ (fun _ _ => trivial) ok fun J o _ => asks J o).calls.mono (fun _ => .rfl) fun _ => And.right⟩, ?_⟩
  · obtain ⟨μ, law⟩ := h.exists_dist i ((C i).box (wf i) (C i).blank (Letters.env G))
    exact ⟨μ, law, coherent i _ fun _ below => below.eq_of_dist law⟩
  · exact follows_of_executes (H i).1.executes (wf i) follows rfl
  · choose T handed using exists_reading (G := G)
    refine ⟨T, fun i ρs y lists 𝓛 => ?_⟩
    simpa only [List.map_map, List.map_reverse, Function.comp_def, handed] using
      (H i).1.executes.asks (coherent i ⊤ fun _ _ => trivial).runs.halts lists.trusted 𝓛

omit [Gates.Kitted G] in
/-- The same for polynomially many steps and a program that is not told `u`: one power bounds the calls and the size;
there are at most `c` calls. -/
theorem exists_asking (h : HFast (told u x) (mode := HMode.all.gates G) (ph := .none) (fun i => (C i).inputQubits)
      (fun i => (C i).outputQubits) N c t) (hN : PBd (told u x) N) (wf : ∀ i, (C i).WellFormed)
      (hu : Poly (untoldCtx u x) u)
    (pos : ∀ i, 1 ≤ u i) :
    ∃ᵈ s : MadeR, ∀ i, let W := (bitSize (x i) + u i + 2) ^ (Runner.ofSource s).d
      (∀ Φ, (∀ μ, (t i).Dist (holeLaws ((C i).box (wf i) (C i).blank (Letters.env G))) μ → Φ μ) →
        (Runner.ofSource s).P.Coherent (u i) (x i) W (C i) G (min (c i) W) W Φ) ∧
      ∀ A, @Follows _ (C i).inputQubits (C i).outputQubits (HMode.all.gates G) .none A (t i) (.only (Letters.env G)) →
        (Runner.ofSource s).P.Follows (x i) W (C i) G A := by
  let withGates := HMode.all.gates G
  let withoutT := Phase.none
  let among := Among.only (Letters.env G)
  have known := untold_le_told hu
  obtain ⟨s, d, H⟩ := exists_coherent (h.le known) (hN.le known) hu G (E := Letters.env G)
  exact ⟨(s, d), fun i => ⟨fun Φ hΦ => (H i (pos i)).2 _ (wf i) rfl rfl Φ (of_below h hΦ),
    fun A follows => (H i (pos i)).1.follows (wf i) follows rfl⟩⟩

variable {τ : P02.Turns} {W} (worded : @P02.Turns.Worded (HMode.plain.gates G) .none τ (Letters.env G) W)
include worded

omit [Gates.Kitted G] [Gates.Equipped G] in
/-- Templates over `G` apply the words for the rotations and phase shifts. -/
theorem built_of_worded : @P02.Turns.Built (HMode.all.gates G) .none (.only (Letters.env G)) τ :=
  @P02.Turns.Worded.built (HMode.all.gates G) .none _ τ _
    (@P02.Turns.Worded.mono _ _ .none τ _ _ worded ⟨nofun, fun _ => id, nofun⟩)

omit [Gates.Kitted G] in
/-- The words are circuits over `G`. -/
theorem quick_of_worded : @P02.Turns.Quick G _ _ _ τ :=
  @quick_of_words G _ _ _ _ _ _ _ _ (HMode.plain.gates G) .none _ τ W worded

end QL.P03
