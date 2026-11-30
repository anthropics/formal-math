/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.P03.Composition.Basic
public import QL.Quantum.Texts.Close.Near
public import QL.Quantum.Texts.Gates.Kit
import QL.Quantum.Built.Universal.Composition.Unit
import QL.Close.Short.FP
import QL.Run.Long.Rules.Shared
public import QLStatement.P03.Lemmas.Unitary
import QL.Num.Logs.Basic

/-! # Fact 2.2 of paper 3 (Fact 19.2 of paper 2) and its variant on the trusted machine: gates, time and copies -/

public section

namespace QL.P03

open QL.Common

theorem two_pow_mul_le {A : ℕ} (hA : 2 ≤ A) (k : ℕ) : 2 ^ k * A ≤ A ^ (k + 1) := by
  rw [pow_succ]
  gcongr

private theorem near_time_le {A s L y C : ℕ} (hA : 2 ≤ A) (hy : y ≤ 2 * A + 1)
    (h₁ : L + 1 ≤ 2 ^ 4 * A * ((s + 1) * (s.log2 + 2))) :
    (L + 1) * (y + L.log2 + 2) ^ C ≤ A ^ (2 * C + 5) * (s + 1) * (s.log2 + 2) ^ (2 * C + 5) := by
  have digits : L.log2 ≤ 4 + A + (s.log2 + 1 + (s.log2 + 2)) := by
    refine (Nat.log2_mono (L.le_succ.trans (h₁.trans ?_))).trans_eq Nat.log2_two_pow
    rw [pow_add, pow_add, pow_add _ _ (s.log2 + 2)]
    gcongr
    exacts [A.lt_two_pow_self.le, Nat.lt_log2_self, Nat.lt_two_pow_self.le]
  have base : y + L.log2 + 2 ≤ A ^ 2 * (s.log2 + 2) ^ 2 := by
    obtain ⟨A, rfl⟩ := Nat.exists_eq_add_of_le hA
    nlinarith [Nat.zero_le (A * s.log2), Nat.zero_le (A ^ 2 * (s.log2 + 2) ^ 2), Nat.zero_le (A * s.log2 ^ 2),
      Nat.zero_le (s.log2 ^ 2)]
  logs

theorem leafCount_unary_le {n b : ℕ} {v : Fin n → ℕ} (h : ∀ k, v k ≤ b) :
    leafCount (fun k => unary (v k)) ≤ 3 * (n * n) + 1 + n * (b * 2 + 1) := by
  have entry k : leafCount (unary (v k)) ≤ b * 2 + 1 :=
    (leafCount_le_mul (k := 2) fun _ _ => one_le_two).trans (by simpa [unary] using h k)
  exact leafCount_vector_le entry

/-- A number that is known does not exceed a power of three. -/
theorem exists_le_three_pow {k : ℕ} (h : PBd.Constant k) : ∃ᵈ d : ℕ, k ≤ 3 ^ d :=
  have ⟨d, hd⟩ := (h (Γ := .given fun _ : Unit => ())).exists_le
  ⟨d, hd ()⟩

section
variable {G : Type} [Gates G] [Enc G] [Gates.Bounded G]

/-- The time for an input `x` that consists of `y` bits and of one or two circuits of size at most `s`. -/
theorem exists_near_time : ∃ᵈ d : ℕ, ∀ {α : Type} [Enc α] (x : α) (V V' : QuantumCircuit G) (s y C : ℕ), 1 ≤ y →
    leafCount x ≤ y + (leafCount V + leafCount V') → V.size ≤ s → V'.size ≤ s →
      (bitSize x + 1) * (y + (bitSize x).log2 + 2) ^ C ≤
      (y + 2) ^ ((d + 1) * (2 * C + 5)) * (s + 1) * (s.log2 + 2) ^ ((d + 1) * (2 * C + 5)) := by
  obtain ⟨c, hc, bits⟩ := QuantumCircuit.exists_leafCount_le (G := G)
  obtain ⟨d, hd⟩ := exists_le_three_pow hc
  refine ⟨d, fun x V V' s y C pos hx le le' => ?_⟩
  have short : y + 2 ≤ (y + 2) ^ (d + 1) := Nat.le_self_pow d.succ_ne_zero _
  have gate : c ≤ (y + 2) ^ (d + 1) := by logs [3 ≤ y + 2]
  have long (U : QuantumCircuit G) (le : U.size ≤ s) : leafCount U ≤ (y + 2) ^ (d + 1) * ((s + 1) * (s.log2 + 2)) :=
    (bits U).trans ((mul_assoc ..).trans_le (by gcongr))
  have length : bitSize x + 1 ≤ 2 ^ 4 * (y + 2) ^ (d + 1) * ((s + 1) * (s.log2 + 2)) := by
    have := Nat.le_mul_of_pos_right ((y + 2) ^ (d + 1)) (show 0 < (s + 1) * (s.log2 + 2) by positivity)
    have := add_le_add (long V le) (long V' le')
    rw [bitSize, length_bitsOf, mul_assoc]
    omega
  refine (near_time_le (by omega) (by omega) length).trans ?_
  rw [← pow_mul]
  gcongr
  exact Nat.le_mul_of_pos_left _ d.succ_pos

/-- The time in terms of the short part `y` of the input and the size of the circuits `V`, `V'`, the long part. -/
theorem exists_dtime_size {ι : Type} {α β δ : ι → Type} [∀ i, Enc (α i)] [∀ i, Enc (β i)] [∀ i, Enc (δ i)]
    [∀ i, Enc.Injective (β i)] {x : ∀ i, α i} {y : ∀ i, δ i} {f : ∀ i, β i} (h : NearLng x y f)
    {V V' : ι → QuantumCircuit G} {n : ι → ℕ}
    (hx : ∀ i, leafCount (x i) ≤ leafCount (y i) + (leafCount (V i) + leafCount (V' i))) (le : ∀ i, (V i).size ≤ n i)
    (le' : ∀ i, (V' i).size ≤ n i) : ∃ᵈ (s : Tape.Source) (C : ℕ), ∀ i (N : ℕ),
      (leafCount (y i) + 2) ^ C * (n i + 1) * ((n i).log2 + 2) ^ C ≤ N →
        DeterministicTime s.det (x i) N (· = f i) := by
  obtain ⟨s, C, time⟩ := NearLng.exists_dtime h
  obtain ⟨d, near⟩ := exists_near_time (G := G)
  refine ⟨s, (d + 1) * (2 * C + 5), fun i N hN => ?_⟩
  have le := (near _ _ _ _ _ C (BinaryTree.size_pos _) (hx i) (le i) (le' i)).trans hN
  exact (time i).mono (Nat.cast_le.2 le) (Nat.cast_le.2 le) fun _ e => e

end

/-- `x₀` is a shortest member of `dom`, if there is one. -/
@[expose] def ShortestIn (dom : BinaryTree → Prop) (x₀ : BinaryTree) : Prop :=
  ∀ x, dom x → dom x₀ ∧ (bitsOf x₀).length ≤ (bitsOf x).length

theorem exists_shortestIn (dom : BinaryTree → Prop) : ∃ x₀, ShortestIn dom x₀ := by
  by_cases h : ∃ x, dom x
  · exact ⟨Function.argminOn (fun x => (bitsOf x).length) dom h, fun x hx =>
      ⟨Function.argminOn_mem _ _ h, Function.argminOn_le (fun x => (bitsOf x).length) dom hx⟩⟩
  · exact ⟨.nil, fun x hx => (h ⟨x, hx⟩).elim⟩

theorem shortestIn_nil :
    ShortestIn ⊤ .nil := fun x _ => ⟨trivial, by cases x <;> simp [bitsOf_eq, enc_val, BinaryTree.prefixCode]⟩

variable {β : Type} [Enc β]

/-- The numbers `κ`, `u`, `T`, `a`, `o` in unary, and `z`. -/
private abbrev numbers (i : (Fin 5 → ℕ) × β) :=
  (unary (i.1 0), unary (i.1 1), unary (i.1 2), i.2, unary (i.1 3), unary (i.1 4))

/-! Each of the numbers is read: `κ` words of input, `u` as told, `T` steps, `a` input and `o` output qubits. -/

private theorem poly_numbers : Poly (.given (numbers (β := β))) numbers := .given

private theorem words : PolyU (.given (numbers (β := β))) (·.1 0) := .of_unary poly_numbers.fst

private theorem told : PolyU (.given (numbers (β := β))) (·.1 1) := .of_unary poly_numbers.snd.fst

private theorem steps : PolyU (.given (numbers (β := β))) (·.1 2) := .of_unary poly_numbers.snd.snd.fst

private theorem ins : PolyU (.given (numbers (β := β))) (·.1 3) := .of_unary poly_numbers.snd.snd.snd.snd.fst

private theorem outs : PolyU (.given (numbers (β := β))) (·.1 4) := .of_unary poly_numbers.snd.snd.snd.snd.snd

private theorem leafCount_numbers_le {κ u T a o : ℕ} {z : β} (hT : a + o ≤ T) (hz : leafCount z ≤ T * 2 + 1) :
    leafCount (numbers (![κ, u, T, a, o], z)) + 2 ≤ (κ + u + T + 2) ^ 3 := by
  refine le_trans ?_ (two_pow_mul_le (Nat.le_add_left ..) 2)
  change leafCount (unary κ, unary u, unary T, z, unary a, unary o) + 2 ≤ _
  simp only [leafCount, enc_mk, enc_unary, enc_un, BinaryTree.size_cons, BinaryTree.size_ofUnary] at *
  omega

/-- A gate uses at most `k` of the further qubits. -/
theorem usedCount_resize_le {G : Type} [Gates G] {k : ℕ} (hk : ∀ g : G, Gates.arity g ≤ k) (V : QuantumCircuit G)
    (a o : ℕ) :
    (V.resize a o).usedCount ≤ k * V.gates.length := by
  have size : (V.resize a o).inputQubits + (V.resize a o).outputQubits + (V.resize a o).usedCount +
      ((V.resize a o).gates.attach.map _).length ≤ _ := (V.resize a o).size_trim_le_of_arity hk
  rw [List.length_map, List.length_attach, QuantumCircuit.length_gates_resize, Nat.succ_mul] at size
  omega

variable (kit : Kit) (𝒢 : GateSet) (h : kit.Fits 𝒢)
include h

/-- The template and the circuit come from one unit, which keeps to the list `p`. -/
private theorem exists_jointly {P : PolyOracleProgram} {ok : ℕ → β → Prop}
    {c : (κ u T : ℕ) → β → QuantumCircuit 𝒢.Gate → ℕ → Prop}
    {H : ∀ {α γ : Type} [Enc α] [Enc γ], (κ u T : ℕ) → β → QuantumCircuit 𝒢.Gate → α → PMF (Option γ) → Prop}
    (keep : Bool) {p : (Fin 5 → ℕ) × β → List Bool} (hp : Poly (.given numbers) p)
    (short : ∀ T z, ok T z → leafCount z ≤ T * 2 + 1)
    (calls : ∀ κ u T z (V : QuantumCircuit 𝒢.Gate),
      c κ u T z V (Hole.applications keep (p (![κ, u, T, V.inputQubits, V.outputQubits], z))))
    (along : ∀ κ u T z (V : QuantumCircuit 𝒢.Gate), V.WellFormed →
      ∀ (α γ : Type) [Enc α] [Enc γ] (x : α) (μ : PMF (Option γ)),
      H κ u T z V x μ → CallsTo P u T V x μ ∧ P.Asks u x (serving V ⊤ V.law)
        (·.reverse.flatMap (·.directions.map (keep && ·)) <+: p (![κ, u, T, V.inputQubits, V.outputQubits], z))) :
    ∃ᵈ (s : Tape.Source) (s' : Machine.Source) (C : ℕ) (e : ℕ), Jointly 𝒢 P s.det s'.plain C e ok c H := by
  obtain ⟨_, equipped⟩ := h.equipped
  let _ := HMode.all.gates 𝒢.Gate
  let _ := Phase.none
  obtain ⟨U, hU, impl⟩ := exists_interprets (G := 𝒢.Gate) P words told ins outs steps keep hp
    (Letters.env _) (.of poly_numbers.un_leafCount .sz) trivial
  obtain ⟨k, hk, arity⟩ := Gates.Bounded.exists_bound (G := 𝒢.Gate)
  obtain ⟨f, hf⟩ := exists_le_three_pow hk
  obtain ⟨m, hm, gates⟩ := hU.gates
  obtain ⟨d, hd⟩ := (hm.max ((PBd.const 6).mul hU.cost)).exists_le
  have vector : Poly (.given fun i : (Fin 5 → ℕ) × β => (fun k => unary (i.1 k), i.2)) _ := .given
  have entry (k : Fin 5) := vector.fst.app (.const k)
  obtain ⟨s', C', fp⟩ := Poly.exists_fp (β := fun _ => Template 𝒢.Gate) (hU.unit.hunit_template.le
    ((entry 0).mk ((entry 1).mk ((entry 2).mk (vector.snd.mk ((entry 3).mk (entry 4)))))).le_given)
  let x (z : ((Fin 5 → ℕ) × β) × QuantumCircuit 𝒢.Gate) :=
    (unary (z.1.1 0), unary (z.1.1 1), unary (z.1.1 2), z.1.2, unary (z.1.1 3), unary (z.1.1 4), z.2)
  have g : NearLng x (numbers ·.1) x := .self
  have rest := g.snd.snd.snd.snd
  have le : (Ctx.given fun z : _ × QuantumCircuit 𝒢.Gate => numbers z.1).Le (.given (numbers (β := β))) (·.1) :=
    Poly.le_given (x := numbers) .given
  obtain ⟨s, C, time⟩ := exists_dtime_size (V := (·.2)) (NearLng.hunit_circuit_resize
    (g.fst.mk (g.snd.fst.mk (g.snd.snd.fst.mk (g.snd.snd.snd.fst.mk (rest.fst.mk rest.snd.fst))))) (hU.unit.le le)
    (hU.cost.le le) rest.snd.snd (ins.le le) (outs.le le))
    (fun _ => by simp only [x, leafCount, enc_mk, BinaryTree.size_cons]; omega) (fun _ => le_rfl) fun _ => le_rfl
  refine ⟨s, s', 3 * C + 3 ^ f + C', 3 * d, _, fun i => (exists_copied equipped.own (U i)).choose,
    fp _ (Nat.le_add_left ..), fun κ u T a o z V₀ wf₀ hT hz => ?_⟩
  intro i V N
  have wf : V.WellFormed := wf₀.resize a o
  have unit : Interprets 𝒢.Gate P (κ := κ) (u := u) (U i) V.inputQubits V.outputQubits T keep (p i) := impl i
  have power (n) := (Nat.pow_le_pow_left (leafCount_numbers_le (κ := κ) (u := u) hT (short _ _ hz)) n).trans_eq
    (pow_mul ..).symm
  have bd := (hd i).trans (power d)
  have listed α γ [Enc α] [Enc γ] (x : α) (μ : PMF (Option γ)) (h : H κ u T z V x μ) :
      CallsAlong V P u x T keep (p i) (· = μ) :=
    have ⟨⟨_, _, same, calling⟩, listed⟩ := along κ u T z V wf α γ x μ h
    ⟨calling.implemented same, listed⟩
  refine ⟨(HUnit.calls_template (G := 𝒢.Gate)).trans unit.calls ▸ calls κ u T z V,
    HUnit.size_template_le.trans ((le_max_right ..).trans bd), (time (i, V₀) N ?_).mono le_rfl le_rfl ?_⟩
  · exact Nat.mul_le_mul (Nat.mul_le_mul_right _ ((power C).trans (Nat.pow_le_pow_right (by omega) (by omega))))
      (Nat.pow_le_pow_right (by omega) (by omega))
  rintro _ rfl
  refine ⟨HUnit.WF.circuit (C := V.trim) unit.wf wf.trim, HUnit.unitary_circuit, rfl, ?_,
    ⟨_, ?_, (exists_copied equipped.own _).choose_spec V unit.wf⟩, HUnit.implements_circuit wf unit.wf,
    unit.imitates wf rfl rfl fun α _ x ⟨γ, _, μ, h⟩ => ⟨γ, _, _, listed α γ x μ h⟩, fun α γ _ _ x hx μ h => ?_⟩
  · exact ((List.length_filterMap_le ..).trans (Nat.le_add_left ..)).trans ((gates i V rfl rfl).trans
      (QuantumCircuit.length_gates_resize (C := V₀) ▸ Nat.mul_le_mul_right _ ((le_max_left ..).trans bd)))
  · exact (usedCount_resize_le (fun g => (arity g).1) V₀ a o).trans (Nat.mul_le_mul_right _ (hf.trans (by omega)))
  · obtain ⟨_, rfl, law⟩ := unit.law wf rfl rfl hx (listed α γ x μ h)
    exact law

/-- P03 Fact 2.2; P02 Fact 19.2, without the last sentence. The steps of the proof.
* The classical computation is made oblivious and reversible: the program is interpreted once; the run is saved at each
  job and resumed on the outcome (`Brisk.exists_control`, `Next.Saves`); its code becomes NOT, controlled NOT and
  Toffoli gates (`HUnit.expand`).
* A run of the subroutine is a call on fresh qubits, followed by a measurement (`Request.job`).
* Coins are qubits in the state `(|0⟩ + |1⟩)/√2` (`coinJob`); measurements are deferred (`Universal.exists_caller`).
* A gate that depends on the run is applied under a control that the classical computation sets (`Hole.prog`); the
  registers have `poly(t₀)` qubits.
* A call that depends on the run is applied in every run to the last register, between controlled swaps
  (`Universal.Plan`); if it does not occur, that register is a fresh one, which is not used again (`Hole.kraus`).
* Preparation needs no gate (`Hole.prog`); idle qubits of `𝒱'` are omitted (`QuantumCircuit.trim`); a swap takes
  `O(|𝒱'|)` gates (`HUnit.piece`, `Composes`); the time is `NearLng.hunit_circuit_trim`. -/
theorem exists_composition (P : PolyOracleProgram) : ∃ᵈ (s : Tape.Source) (s' : Machine.Source) (C : ℕ) (e : ℕ),
    Composition 𝒢 P s.det s'.plain C e := by
  refine exists_jointly kit 𝒢 h false (.list_replicate steps (.const false)) (fun _ _ _ => Nat.le_add_left ..)
    (fun _ _ _ _ _ => trivial) fun _ _ _ _ _ _ _ _ _ _ _ _ calls => ⟨calls, ?_⟩
  obtain ⟨_, _, same, calling⟩ := calls
  exact asks_replicate Request.length_directions_le (calling.implemented same).size

/-- P03 Fact 2.2; P02 Fact 19.2, last sentence: a dry run on a shortest input, which is built into the programs, finds
the directions of the calls, and there is one copy for each. -/
theorem exists_fixedComposition (P : PolyOracleProgram) (dom : BinaryTree → Prop) (x₀ : BinaryTree)
    (shortest : ShortestIn dom x₀) :
    ∃ᵈ (s : Tape.Source) (s' : Machine.Source) (C : ℕ) (e : ℕ), FixedComposition 𝒢 P dom s.det s'.plain C e := by
  obtain ⟨_, equipped⟩ := h.equipped
  let _ := HMode.all.gates 𝒢.Gate
  let _ := Phase.none
  obtain ⟨p, hp, found⟩ := exists_directions (G := 𝒢.Gate) P (words (β := Unit)) told outs steps x₀
  have first {x n} (h : dom x ∧ (bitsOf x).length ≤ n) : dom x₀ ∧ (bitsOf x₀).length ≤ n :=
    (shortest x h.1).imp_right (·.trans h.2)
  simp only [FixedComposition]
  refine exists_jointly kit 𝒢 h true hp (fun _ _ _ => Nat.le_add_left ..)
    (fun _ _ _ _ _ q ⟨_, input⟩ fixed => congrArg _ (found _ _ q (first input).2 (fixed x₀ (first input)))) ?_
  rintro κ u T z V wf α γ _ _ x μ ⟨input, calls, q, fixed⟩
  rw [found (![κ, u, T, V.inputQubits, V.outputQubits], z) _ q (first input).2 (fixed x₀ (first input))]
  refine ⟨calls, FixedCalls.asks (B := T) wf (Letters.env _) ?_⟩
  simpa only [FixedCalls, PolyOracleProgram.Asks, Gives, bitsOf_eq, enc_val] using fixed _ input

/-- The same if only the runs that occur are known to make the same calls; their directions are given. -/
theorem exists_listedComposition (P : PolyOracleProgram) : ∃ᵈ (s : Tape.Source) (s' : Machine.Source) (C : ℕ) (e : ℕ),
    ListedComposition 𝒢 P s.det s'.plain C e := by
  simp only [ListedComposition]
  exact exists_jointly kit 𝒢 h true poly_numbers.snd.snd.snd.fst (fun _ p h => (leafCount_bits_le p).trans (by omega))
    (fun _ _ _ _ _ => rfl) fun _ _ _ _ _ _ _ _ _ _ _ _ h => ⟨h.1, h.2.mono (fun _ => subset_rfl) fun _ e => by simp [e]⟩

/-- P03 Lemma 18.8, first step of the proof: the variant of Fact 2.2, with `2 Q` copies if every run makes at most `Q`
calls. -/
theorem exists_together (P : PolyOracleProgram) : ∃ᵈ (s : Tape.Source) (s' : Machine.Source) (C : ℕ) (e : ℕ),
    Together 𝒢 P s.det s'.plain C e := by
  simp only [Together]
  exact exists_jointly kit 𝒢 h false (p := fun i => .replicate i.2.length false)
    (.list_replicate poly_numbers.snd.snd.snd.fst.un_length (.const false))
    (fun _ _ h => (leafCount_le_mul (k := 2) fun _ _ => one_le_two).trans (by gcongr))
    (fun _ _ _ _ _ => by simp [Hole.applications]) fun _ _ _ q _ _ _ _ _ _ _ _ h =>
      ⟨h.1, asks_replicate (p := (·.directions.length)) (Q := q.length) (fun _ => le_rfl) h.2⟩

end QL.P03
