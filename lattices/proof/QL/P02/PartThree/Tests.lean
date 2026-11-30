/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P02.Lemmas.Three.Tests
import QL.P02.PartThree.Text
public import QL.P02.Q.Decoder
import QL.Quantum.Built.Universal.Composition.Unit
import QL.Close.Short.FP
import QL.Comb.Fun
import Mathlib.NumberTheory.Bertrand
import QL.P02.LweGap
import QL.Close.Short.ToPoly

/-! # Paper 2, Lemmas 20.3 and 23.3 on the machine: programs write the distinguishers

The hypothesis `kit.Fits 𝒢` says that the kit describes the set of gates `𝒢`. -/

public section

namespace QL.P02

open Crypto Crypto.Quantum Ket Common Matrix Real

/-! ## One copy of a mixed advice -/

private theorem direction_map {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] {f : A → B}
    (inj : f.Injective) (z : A) (φ : A → ℂ) : direction (f z) (funMatrix f *ᵥ φ) = funMatrix f *ᵥ direction z φ := by
  have norm : nsq (funMatrix f *ᵥ φ) = nsq φ := nsq_mulVec_of_isometry _ (funMatrix_isometry inj) φ
  have zero : funMatrix f *ᵥ φ = 0 ↔ φ = 0 := by rw [← nsq_eq_zero_iff, norm, nsq_eq_zero_iff]
  simp only [direction, zero, norm]
  split_ifs
  exacts [(funMatrix_mulVec_single ..).symm, (mulVec_smul ..).symm]

section
variable [mode : HMode] [Phase] {a o a' o' : ℕ} {T : HUnit a' o'} [Unique (Fin T.r)]

/-- The further wires hold zero and the only register holds `u`. -/
private def alone (T : HUnit a' o') {W : Type} (u : W) : (Fin T.w → Bool) × (Fin T.r → W) :=
  (fun _ => false, fun _ => u)

omit mode [Phase] in
private theorem alone_injective {W : Type} : (alone T (W := W)).Injective :=
  fun _ _ e => congrFun (congrArg Prod.snd e) default

omit mode [Phase] in
private theorem tensorOfTwo_tensorOfFamily {W : Type} [Fintype W] [DecidableEq W] (φ : W → ℂ) :
    tensorOfTwo (ket fun _ => false) (tensorOfFamily fun _ => φ) = funMatrix (alone T) *ᵥ φ := by
  have single : tensorOfFamily (fun _ => φ) = funMatrix (fun u (_ : Fin T.r) => u) *ᵥ φ := funext fun v => by
    obtain ⟨u, rfl⟩ : ∃ u, v = fun _ => u := ⟨v default, funext fun _ => congrArg v (Subsingleton.elim ..)⟩
    exact (Fintype.prod_unique fun _ : Fin T.r => φ u).trans (funMatrix_mulVec_apply Function.const_injective ..).symm
  rw [ket_tensorOfTwo, single, mulVec_mulVec, funMatrix_mul]
  rfl

/-- A box that contains the unit, with the parts of a mixed advice in the only register, has the law of the unit. -/
private theorem law_purify_alone (plain : ¬mode.allow) (wf : T.WF a o) {β : HBox a o} {β' : HBox a' o'}
    {e : (Fin T.w → Bool) × (Fin T.r → β.W) → β'.W} (emb : (T.box wf β).Emb β' e) {H : Type} [Fintype H]
    [DecidableEq H] (z : H) {ψ : H → β.W → ℂ} (unit : ∑ k, nsq (ψ k) = 1)
    (unit' : ∑ k, nsq (funMatrix (e ∘ alone T) *ᵥ ψ k) = 1) (x) :
    (β'.purify z unit').law x = (T.box wf (β.purify z unit)).law x := by
  have inj : (e ∘ alone T).Injective := emb.inj.comp alone_injective
  have weights : HBox.weights unit' = HBox.weights unit := by
    simp only [HBox.weights, nsq_mulVec_of_isometry _ (funMatrix_isometry inj)]
  have normalized k : direction β'.zero (funMatrix (e ∘ alone T) *ᵥ ψ k) =
      funMatrix e *ᵥ tensorOfTwo (ket fun _ => false) (tensorOfFamily fun _ => direction β.zero (ψ k)) := by
    rw [tensorOfTwo_tensorOfFamily, mulVec_mulVec, funMatrix_mul, ← emb.zero]
    exact direction_map inj β.zero (ψ k)
  have along k : (T.box wf (β.along (ψ k))).Emb (β'.along (funMatrix (e ∘ alone T) *ᵥ ψ k)) e :=
    { emb with adv := normalized k }
  rw [HBox.law_purify, HUnit.law_box, HCirc.WF.law_purify _ _ _ plain wf.wf, PMF.map_bind, weights]
  exact congrArg _ (funext fun k => ((along k).law x).trans (HUnit.law_box wf ..))

variable {G : Type} [Gates G] [Gates.Matrices G] [Gates.Lawful G] [Spelling G] {E : HEnv} [Spelling.Sound G E] [Hosts G]
  {V : Common.QuantumCircuit G}

/-- The qubits of the only register in the circuit. -/
private def register (T : HUnit a' o') [Unique (Fin T.r)] (V : Common.QuantumCircuit G) (i : Fin V.otherQubits) :
    Fin (T.circuit V).otherQubits :=
  T.spot V (.inr (default, i))

omit mode [Phase] [Gates.Matrices G] [Gates.Lawful G] [Hosts G] in
private theorem register_injective : (register T V).Injective :=
  fun _ _ e => congrArg Prod.snd (Sum.inr_injective (HUnit.spot_injective e))

omit mode [Phase] [Gates.Matrices G] [Gates.Lawful G] [Hosts G] in
private theorem laid_alone (u : BitVec V.otherQubits) :
    T.laid V (alone T u) = .ofFnLE (Function.extend (register T V) (u[·]) fun _ => false) := by
  refine congrArg BitVec.ofFnLE (HUnit.spot_injective.extend_eq ?_ fun i off => ?_)
  · rintro (k | ⟨r, i⟩)
    · exact Function.extend_apply' _ _ _ fun ⟨_, e⟩ => Sum.inr_ne_inl (HUnit.spot_injective e)
    · obtain rfl : r = default := Subsingleton.elim ..
      exact register_injective.extend_apply ..
  · exact Function.extend_apply' _ _ _ fun ⟨_, e⟩ => off _ e

/-- With the advice on the qubits of the only register, the circuit has the law of the unit. -/
private theorem exists_state (plain : ¬mode.allow) (wf : T.WF V.inputQubits V.outputQubits) (hV : V.WellFormed)
    (σ : V.State) :
    ∃ ρ : (T.circuit V).State, ρ.1 = placedOn (register T V) σ.1 ∧
      ∀ x, (T.circuit V).lawWithState ρ x = (T.box wf (V.boxM hV σ E)).law x := by
  have emb := HUnit.emb_spot (E := E) wf hV
  have inj : (T.laid V ∘ alone T).Injective := emb.inj.comp alone_injective
  have unit : ∑ k, nsq (funMatrix (T.laid V ∘ alone T) *ᵥ σ.part k) = 1 := by
    simp only [nsq_mulVec_of_isometry _ (funMatrix_isometry inj), σ.sum_nsq_part]
  have parts : mixed σ.part = σ.1 := Matrix.ext σ.sum_part
  refine ⟨⟨mixed fun k => funMatrix (T.laid V ∘ alone T) *ᵥ σ.part k, posSemidef_mixed,
    trace_mixed.trans (mod_cast unit)⟩, (mixed_mulVec _).trans ?_, fun x => ?_⟩
  · rw [parts, Ket.funMatrix_mul_mul_conjTranspose, show T.laid V ∘ alone T = _ from funext laid_alone]
    rfl
  · exact (Common.QuantumCircuit.law_purify (wf.circuit hV) 0 unit rfl x E).symm.trans
      (law_purify_alone plain wf emb 0 σ.sum_nsq_part unit x)

end

/-! ## The units are written out -/

private theorem exists_polyProg {ι : Type} {α β : ι → Type} [∀ i, Enc (α i)] [∀ i, Enc (β i)] {x : ∀ i, α i}
    {f : ∀ i, β i} (h : Poly (.given x) f) :
    ∃ᵈ (s : Machine.Source) (C : ℕ), ∀ W : PolyProg, W = (s.plain, C) → FPBy W.1 W.2 x f := by
  obtain ⟨s, C, computes⟩ := h.exists_fp
  refine ⟨s, C, fun ⟨V, C'⟩ e => ?_⟩
  obtain ⟨program, exponent⟩ := Prod.mk.inj e
  rw [← program, ← exponent] at computes
  exact computes _ le_rfl

section
variable {𝒢 : GateSet} [Letters 𝒢.Gate] [Gates.Equipped 𝒢.Gate] [mode : HMode] [Phase] [Hosts 𝒢.Gate]
  (plain : ¬mode.allow)
include plain

private theorem runsOnce {k m q p a' : ℕ} {τ : ℕ → Query k m q p → Alg runsSig Bool} {T : HUnit a' 1}
    {V : Common.QuantumCircuit 𝒢.Gate} {Φ} (hV : V.WellFormed) (wf : T.WF V.inputQubits V.outputQubits)
    (chain : T.Chain 1) (builds : Builds V.inputQubits V.outputQubits (testOf τ) T)
    (good : ∀ σ, Φ σ ((T.box wf (V.boxM hV σ (Letters.env 𝒢.Gate))).test _)) : RunsOnce τ V (T.circuit V) Φ := by
  have one : Unique (Fin T.r) := chain.regs.symm ▸ Fin.instUnique
  obtain ⟨Z, copied⟩ := P03.exists_copiedAt (G := 𝒢.Gate) T.expand
  refine ⟨T.template _, register T V, wf.circuit hV, wf.template, chained chain, register_injective,
    ⟨_, _, _, fun r j => ?_, copied V (fun _ _ => .of_foreign (Gates.Equipped.own _)) wf.expand⟩,
    fun V' hV' ins outs => ?_, fun σ => ?_⟩
  · rw [Nat.add_sub_cancel_left, register, ← Subsingleton.elim (r.cast HUnit.r_template) default]
    rfl
  · have built : Builds V'.inputQubits V'.outputQubits (testOf τ) T := ins ▸ outs ▸ builds
    exact built.template (E := Letters.env _) hV' (ins ▸ outs ▸ wf)
  · obtain ⟨ρ, placed, law⟩ := exists_state (E := Letters.env 𝒢.Gate) plain wf hV σ
    refine ⟨ρ, placed, cast (congrArg _ (funext fun y => ?_)) (good σ)⟩
    exact ite_congr rfl (fun _ => congrArg _ (law _).symm) fun _ => rfl

variable {ι α : Type} [Enc α] {x : ι → α}

/-- The numbers `x i` and a circuit are given. -/
private noncomputable abbrev withCircuit (𝒢 : GateSet) (x : ι → α) : Ctx :=
  .given fun z : ι × Common.QuantumCircuit 𝒢.Gate => (x z.1, z.2)

private theorem exists_constructs {k m q p : ι → ℕ} {τ : ∀ i, ℕ → Query (k i) (m i) (q i) (p i) → Alg runsSig Bool}
    {Φ : ∀ i (V : Common.QuantumCircuit 𝒢.Gate), V.State →
      (RandomFunction (Query (k i) (m i) (q i) (p i)) fun _ => Bool) → Prop}
    {a' : ι × Common.QuantumCircuit 𝒢.Gate → ℕ} {T : ∀ z, HUnit (a' z) 1}
    (once : Once.Classical (withCircuit 𝒢 x) (·.2.inputQubits) (·.2.outputQubits) T)
    (builds : ∀ z, Builds z.2.inputQubits z.2.outputQubits (testOf (τ z.1)) (T z))
    (good : ∀ i V wf hV σ, Φ i V σ (((T (i, V)).box wf (V.boxM hV σ (Letters.env 𝒢.Gate))).test _)) :
    ∃ᵈ (s : Machine.Source) (C : ℕ), Constructs 𝒢 (s.plain, C) x fun i V D => RunsOnce (τ i) V D (Φ i V) := by
  have input : Poly (withCircuit 𝒢 x) fun z : ι × Common.QuantumCircuit 𝒢.Gate => (x z.1, z.2) := .given
  obtain ⟨s, C, fp⟩ := exists_polyProg (β := fun _ => Common.QuantumCircuit 𝒢.Gate)
    (once.poly.hunit_circuit once.cost input.snd)
  exact ⟨s, C, _, fp _ rfl, fun i V hV =>
    runsOnce plain hV (once.wf (i, V)) (once.chain _) (builds (i, V)) (good i V _ hV)⟩

end

/-! ## The inputs -/

section
variable {Γ : Ctx}

/-- The numbers are read off what is written. -/
private structure SolverCase.Given (Γ : Ctx) (x : Γ.ι → SolverCase) : Prop where
  hk : PolyU Γ fun i => (x i).k
  hm : PolyU Γ fun i => (x i).m
  hN : PolyU Γ fun i => (x i).N
  hp : PolyU Γ fun i => (x i).p
  hq : Poly Γ fun i => (x i).q

private theorem SolverCase.given {x : Γ.ι → SolverCase} (h : Poly Γ fun i => (x i).numbers) : SolverCase.Given Γ x :=
  have rest := h.snd.snd.snd
  ⟨.of_unary h.fst, .of_unary h.snd.fst, .of_unary h.snd.snd.fst, .of_unary rest.fst, rest.snd⟩

@[inherit_doc SolverCase.Given] private structure GapCase.Given (Γ : Ctx) (x : Γ.ι → GapCase) : Prop where
  hn : PolyU Γ fun i => (x i).n
  hm : PolyU Γ fun i => (x i).m
  hp : PolyU Γ fun i => (x i).p
  hq : Poly Γ fun i => (x i).q
  hγ : Poly Γ fun i => (x i).γ

private theorem GapCase.given {x : Γ.ι → GapCase} (h : Poly Γ fun i => (x i).numbers) : GapCase.Given Γ x :=
  have rest := h.snd.snd
  ⟨.of_unary h.fst, .of_unary h.snd.fst, .of_unary rest.fst, rest.snd.fst, rest.snd.snd⟩

end

/-! ## Lemma 20.3 -/

/-- The distinguisher is written for a comparison that is computed from what is given. -/
private theorem exists_distinguisher (𝒢 : GateSet) {ι β : Type} [Enc β] (x : ι → SolverCase) (told : ι → β) (kit : Kit)
    (fits : kit.Fits 𝒢) {test : ∀ i, (x i).Compared → Bool} (near : ∀ i, ChangeCos (x i).α (test i).curry)
    (digits : PolyU (withCircuit 𝒢 fun i => ((x i).numbers, told i)) fun z => (x z.1).p₀)
    (computed : Poly ((withCircuit 𝒢 fun i => ((x i).numbers, told i)).all fun z => (x z.1).Compared) fun y =>
      test y.1.1 y.2.1) : ∃ᵈ (s : Machine.Source) (C : ℕ),
      Constructs 𝒢 (s.plain, C) (fun i => ((x i).numbers, told i)) fun i => (x i).Distinguisher (test i) := by
  obtain ⟨letters, equipped⟩ := fits.equipped
  let callsAndGates := HMode.plain.gates 𝒢.Gate
  let withoutT := Phase.none
  have input : Poly (withCircuit 𝒢 fun i => ((x i).numbers, told i)) fun z => (((x z.1).numbers, told z.1), z.2) :=
    .given
  obtain ⟨hk, hm, hN, hp, hq⟩ := SolverCase.given input.fst.fst
  obtain ⟨_, T, once, builds, spec⟩ := exists_solverWith_unit (.of input.un_leafCount .sz) input.snd.circuit_a
    input.snd.circuit_o hk hm hN hq hp digits (fun z => near z.1) computed
  exact exists_constructs id once builds fun i V wf hV σ solves =>
    (spec _ wf _).2 (x i).δ (x i).α_mem.1 (x i).α_mem.2 (x i).δ_mem.1 (x i).δ_mem.2 (x i).le_N (x i).digits.1
      (x i).digits.2 (by rwa [Common.QuantumCircuit.orc_boxM])

/-- The case of a rational `α`. -/
private theorem exists_rational (kit : Kit) (𝒢 : GateSet) (fits : kit.Fits 𝒢) {ι : Type} (x : ι → SolverCase)
    (α : ι → ℚ) (same : ∀ i, (x i).α = α i)
    (reads : ∀ i, (x i).p₀ = digitsOf (10 ^ 6) ((x i).m + (x i).N) (α i) (x i).p) : ∃ᵈ (s : Machine.Source) (C : ℕ),
      Constructs 𝒢 (s.plain, C) (fun i => ((x i).numbers, α i)) fun i =>
        (x i).Distinguisher (cosLast (α i)).uncurry := by
  obtain ⟨letters, equipped⟩ := fits.equipped
  let callsAndGates := HMode.plain.gates 𝒢.Gate
  let withoutT := Phase.none
  have input : Poly (withCircuit 𝒢 fun i => ((x i).numbers, α i)) fun z => (((x z.1).numbers, α z.1), z.2) := .given
  obtain ⟨hk, hm, hN, hp, hq⟩ := SolverCase.given input.fst.fst
  have digits : PolyU (withCircuit 𝒢 fun i => ((x i).numbers, α i)) fun z => (x z.1).p₀ :=
    (polyU_digitsOf (10 ^ 6) (hm.un_add hN) input.fst.snd hp).congr fun z => congrArg UnaryNumber.mk (reads z.1).symm
  obtain ⟨_, T, once, builds, spec⟩ := exists_solver_unit (.of input.un_leafCount .sz) input.snd.circuit_a
    input.snd.circuit_o hk hm hN hq hp digits input.fst.snd
  refine exists_constructs id once builds fun i V wf hV σ solves => ?_
  have range : (0 : ℝ) < α i ∧ (α i : ℝ) < 1 := same i ▸ (x i).α_mem
  have enough : (10 ^ 6 / α i : ℝ) ≤ 2 ^ (x i).p₀ := same i ▸ (x i).digits.2
  rw [same i] at solves ⊢
  exact spec _ wf _ (x i).δ (mod_cast range.1) (mod_cast range.2) (x i).δ_mem.1 (x i).δ_mem.2 (x i).le_N
    (x i).digits.1 (mod_cast enough) (by rwa [Common.QuantumCircuit.orc_boxM])

/-- P02 Lemma 20.3; P03 Lemma 3.3, on the machine. -/
theorem exists_fromSolver (kit : Kit) (𝒢 : GateSet) (fits : kit.Fits 𝒢) :
    ∃ᵈ (s : Machine.Source) (C : ℕ) (s' : Machine.Source) (C' : ℕ), FromSolver 𝒢 (s.plain, C) (s'.plain, C') := by
  let ι := {z : SolverCase × ℚ // z.1.α = z.2 ∧ z.1.p₀ = digitsOf (10 ^ 6) (z.1.m + z.1.N) z.2 z.1.p}
  have near (z : ι) : ChangeCos z.1.1.α (cosLast z.1.2 : Query z.1.1.k z.1.1.N z.1.1.q z.1.1.p₀ → _) :=
    z.2.1 ▸ changeCos_cosLast z.1.2
  obtain ⟨s, C, rational⟩ := exists_rational kit 𝒢 fits (fun z : ι => z.1.1) (·.1.2) (·.2.1) (·.2.2)
  let ι' := {z : SolverCase × ℕ × ℚ // z.1.Told z.2}
  have near' (z : ι') : ChangeCos z.1.1.α (cosWith z.1.2.1 z.1.2.2 : Query z.1.1.k z.1.1.N z.1.1.q z.1.1.p₀ → _) :=
    changeCos_cosWith z.2.1 z.2.2
  have input' : Poly (withCircuit 𝒢 fun z : ι' => (z.1.1.numbers, unary z.1.1.p₀, z.1.2)) fun z =>
      ((z.1.1.1.numbers, unary z.1.1.1.p₀, z.1.1.2), z.2) := .given
  obtain ⟨-, -, hN', -, hq'⟩ := SolverCase.given input'.fst.fst
  have digits' := PolyU.of_unary input'.fst.snd.fst
  have told := input'.fst.snd.snd
  obtain ⟨s', C', real⟩ := exists_distinguisher 𝒢 (fun z : ι' => z.1.1) (fun z => (unary z.1.1.p₀, z.1.2)) kit fits
    (test := fun z => (cosWith z.1.2.1 z.1.2.2).uncurry) near' digits'
    (poly_cosWith hN'.weaken hq'.weaken digits'.weaken told.fst.weaken told.snd.weaken Poly.var.fst Poly.var.snd)
  exact ⟨s, C, s', C', ⟨fun z => (cosLast z.1.2).uncurry, near, rational⟩,
    ⟨fun z => (cosWith z.1.2.1 z.1.2.2).uncurry, near', real⟩⟩

/-- P02 Proposition B.2 for Lemma 20.3 on the machine: for every comparison `test` that the change (v) allows and that a
polynomial-time program `W` computes. -/
theorem exists_anyComparison (kit : Kit) (W : PolyProg) (𝒢 : GateSet) (fits : kit.Fits 𝒢) {ι β : Type} [Enc β]
    (x : ι → SolverCase) (told : ι → β) (test) (compares : Compares x told W test) :
    ∃ᵈ (s : Machine.Source) (C : ℕ), Constructs 𝒢 (s.plain, C) (fun i => ((x i).numbers, unary (x i).p₀, told i))
      fun i => (x i).Distinguisher (test i) := by
  let Γ := withCircuit 𝒢 fun i => ((x i).numbers, unary (x i).p₀, told i)
  have input :
      Poly Γ fun z : ι × Common.QuantumCircuit 𝒢.Gate => (((x z.1).numbers, unary (x z.1).p₀, told z.1), z.2) := .given
  exact exists_distinguisher 𝒢 x (fun i => (unary (x i).p₀, told i)) kit fits compares.1 (.of_unary input.fst.snd.fst)
    (compares.2.poly.le (Poly.le_given (φ := fun y : (Γ.all fun z => (x z.1).Compared).ι => ⟨y.1.1, y.2.1⟩)
      (input.fst.weaken.mk .var)))

/-- A witness: some comparison that Appendix B.2, (v), allows is computed in polynomial time. -/
theorem exists_compares :
    ∃ W test, Compares (fun z : {z : SolverCase × ℕ × ℚ // z.1.Told z.2} => z.1.1) (·.1.2) W test := by
  have input := Poly.given (x := fun z : Σ z : {z : SolverCase × ℕ × ℚ // z.1.Told z.2}, z.1.1.Compared =>
    ((z.1.1.1.numbers, unary z.1.1.1.p₀, z.1.1.2), z.2))
  obtain ⟨-, -, hN, -, hq⟩ := SolverCase.given input.fst.fst
  have told := input.fst.snd.snd
  obtain ⟨V, C, computes⟩ :=
    (poly_cosWith hN hq (.of_unary input.fst.snd.fst) told.fst told.snd input.snd.fst input.snd.snd).fp
  exact ⟨(V, C), fun z => (cosWith z.1.2.1 z.1.2.2).uncurry, fun z => changeCos_cosWith z.2.1 z.2.2, computes⟩

/-! ## Lemma 23.3 -/

/-- P02 Lemma 23.3 on the machine: for all bases `b` of `Λ'` that a polynomial-time program `W` computes. -/
theorem exists_fromGapSolver (kit : Kit) (W : PolyProg) (𝒢 : GateSet) (fits : kit.Fits 𝒢) (b) (finds : FindsBases W b) :
    ∃ᵈ (s : Machine.Source) (C : ℕ), Constructs 𝒢 (s.plain, C) GapCase.numbers fun x => x.Distinguisher (b x) := by
  obtain ⟨letters, equipped⟩ := fits.equipped
  let callsAndGates := HMode.plain.gates 𝒢.Gate
  let withoutT := Phase.none
  let Γ := withCircuit 𝒢 GapCase.numbers
  have input : Poly Γ fun z : GapCase × Common.QuantumCircuit 𝒢.Gate => (z.1.numbers, z.2) := .given
  obtain ⟨hn, hm, hp, hq, hγ⟩ := GapCase.given input.fst
  have computed : Poly (Γ.all fun z => z.1.In) fun y => b y.1.1 y.2.1 :=
    finds.2.poly.le (Poly.le_given (φ := fun y : (Γ.all fun z => z.1.In).ι => ⟨y.1.1, y.2.1⟩)
      (input.fst.weaken.mk .var))
  obtain ⟨_, T, once, builds, spec⟩ := exists_gap_unit (.of input.un_leafCount .sz) input.snd.circuit_a
    input.snd.circuit_o hn hm hq hp hγ (b := fun z => b z.1) computed
  exact exists_constructs id once builds fun x V wf hV σ solves =>
    spec _ wf _ x.α x.holds x.digits (finds.1 x) (by rwa [Common.QuantumCircuit.test_boxM])

/-- The basis `gapBasis` of `Λ'` is computed in polynomial time. -/
theorem exists_findsBases : ∃ᵈ (s : Machine.Source) (C : ℕ), FindsBases (s.plain, C) fun x => gapBasis x.γ := by
  have input := Poly.given (x := fun z : Σ x : GapCase, x.In => (z.1.numbers, z.2))
  obtain ⟨hn, hm, hp, hq, hγ⟩ := GapCase.given input.fst
  obtain ⟨s, C, computes⟩ := exists_polyProg (f := fun z : Σ x : GapCase, x.In => gapBasis z.1.γ z.2)
    (poly_gapBasis hn hm hq hp hγ input.snd)
  exact ⟨s, C, fun x => gapBases_gapBasis (one_pos.trans_le x.holds.γ_mem.1), computes _ rfl⟩

/-! ## The hypotheses can be met -/

variable {𝒢 : GateSet}

/-- For all `k, m ≥ 1`, `q ≥ 2`, `p` and `α ∈ (0, 1)` there are numbers as in Lemma 20.3, with the digits of Definition
20.1, and a solver. -/
theorem exists_solverCase (std : 𝒢.Standard) {k m q : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) (hq : 2 ≤ q) (p : ℕ) {α : ℝ}
    (hα : 0 < α ∧ α < 1) : ∃ x : SolverCase, (x.k, x.m, x.q, x.p, x.α) = (k, m, q, p, α) ∧ (∃ t, x.Told t) ∧
      (∀ a : ℚ, α = a → x.p₀ = digitsOf (10 ^ 6) (x.m + x.N) a x.p) ∧
        ∃ (V : Common.QuantumCircuit 𝒢.Gate) (σ : V.State),
        V.WellFormed ∧ x.δ ≤ (V.solverWithState σ).finds (uniformLaw _) (lweTorusAt (k := x.k) x.m x.q x.p x.α) := by
  have : NeZero q := ⟨by omega⟩
  have α_pos := hα.1
  let δ : ℝ := (q ^ k : ℝ)⁻¹
  have δ_pos : 0 < δ := by positivity
  have δ_le : δ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (mod_cast one_le_two.trans hq))
  let N := ⌈solverC * log (2 / δ)⌉₊
  let y : ℝ := (10 ^ 6 : ℕ) * (m + N : ℕ) / α
  have digits : 10 ^ 6 / α ≤ 2 ^ max p (Nat.clog 2 ⌈y⌉₊) :=
    calc 10 ^ 6 / α ≤ y := by
          refine div_le_div_of_nonneg_right ?_ α_pos.le
          exact_mod_cast Nat.le_mul_of_pos_right _ (by omega)
      _ ≤ 2 ^ Nat.clog 2 ⌈y⌉₊ := (Nat.le_ceil y).trans (mod_cast Nat.le_pow_clog one_lt_two _)
      _ ≤ _ := pow_le_pow_right₀ one_le_two (le_max_right ..)
  obtain ⟨κ, near⟩ := exists_rat_near (exp (-π * ⌈1 / (2 * α)⌉₊ ^ 2 * α ^ 2) / 2) (ε := 1 / 10 ^ 4) (by norm_num)
  obtain ⟨V, wf, solves⟩ := exists_solver_given std k m q p α
  refine ⟨⟨k, m, N, q, p, _, α, δ, hk, hm, hq, hα, ⟨δ_pos, δ_le⟩, Nat.le_ceil _, le_max_left .., digits⟩, rfl,
    ⟨(_, κ), rfl, (abs_sub_comm ..).trans_le near.le⟩, fun a e => ?_, V, V.blank.state, wf,
    solves.trans_eq (congrArg (RandomFunction.finds · _ _) (Form.pure_state (I := Query k m q p) V).2.symm)⟩
  rw [digitsOf, ← Nat.map_ceil (Rat.castHom ℝ) Rat.cast_strictMono]
  simp [y, e]

/-- For every `n ≥ 16` there are numbers as in Lemma 23.3 and, for every method to compute the bases, a solver. -/
theorem exists_gapCase (std : 𝒢.Standard) {n : ℕ} (hn : 16 ≤ n) : ∃ x : GapCase, x.n = n ∧
    ∀ b : x.In → RatMatrix (x.m + 1) (x.m + 1), ∃ (V : Common.QuantumCircuit 𝒢.Gate) (σ : V.State), V.WellFormed ∧
      SolvesGap x.γ b (V.deciderWithState σ) := by
  obtain ⟨q, prime, lo, hi⟩ := Nat.exists_prime_lt_and_le_two_mul (2 ^ n) (by positivity)
  let x : GapCase := ⟨n, _, q, _, 1, _, gapNumbers_witness hn rfl prime lo hi, mod_cast le_two_pow_digitsOf 200 _ _ 0⟩
  refine ⟨x, rfl, fun b => ?_⟩
  have : NeZero q := ⟨prime.ne_zero⟩
  obtain ⟨a, fit⟩ := Finite.exists_le fun y : x.In => (bitsOf (b y, 0.98 / x.γ)).length
  obtain ⟨V, wf, solves⟩ := exists_gap_solver std (x.m + 1) a (γ := x.γ) (mod_cast x.holds.γ_mem.1)
  have same : V.deciderWithState V.blank.state = V.decider (I := RatMatrix (x.m + 1) (x.m + 1) × ℚ) :=
    (Form.pure_state (O := Unit) V).1
  exact ⟨V, V.blank.state, wf, same ▸ fun y => solves _ (fit y)⟩

end QL.P02
