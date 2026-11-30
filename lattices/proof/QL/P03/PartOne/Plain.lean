/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P03.PartOne.Ends.Basic
import QL.Quantum.Closings.Coded
import QL.P03.PartOne.Written
import QL.Quantum.Texts.Close.Bounds

/-! # Paper 3, Part 1: one law for the program that generates the circuits and for a program on the quantum machine

The second program is given the standard code of its input, which contains the circuit, and is told the number of words
only (`QuantumTime`). The calls are counted for the first one. -/

public section

namespace QL.P03

open QL.Common Crypto

variable {G : Type} [Gates G] [Gates.Matrices G] [Gates.Lawful G] [Enc G]

/-- `P` is given `D` and runs in time linear in `N` and `|D|`; the law of its output is near to `μ`. -/
@[expose] def NearInTime {α γ : Type} [Enc α] [Enc γ] (P : Prog Empty Empty) (e N : ℕ) (x : α)
    (D : Common.QuantumCircuit G) (μ : PMF (Option γ)) : Prop := ∀ (good : γ → Prop) (p : ℝ),
  (∀ ν : PMF _, ν.totalVariation μ ≤ 2⁻¹ ^ (bitSize x + 7) → p ≤ ν.prob {o | ∃ y ∈ o, good y}) →
    QuantumTime P (x, D) (N * (D.size + 1) * (bitSize x + (D.size + 1).log2 + 2) ^ e : ℕ) good p

/-- `R` generates circuits with at most `Q` calls, and its output has the law `μ`. `P` writes the failure as the output
`none`. -/
structure LawAndTime {α γ : Type} [Enc α] [Enc γ] (P : Prog Empty Empty) (R : PolyOracleProgram) (Q e N : ℕ) (x : α)
    (D : Common.QuantumCircuit G) (μ : PMF (Option γ)) : Prop where
  calls : R.Coherent 0 x D Q (N * (bitSize x + 2) ^ e) (· = μ) G
  time : NearInTime P e N x D (μ.map some)

omit [Gates.Lawful G] in
/-- A bound for the probability of success that holds for all laws near to `μ` holds on the machine. -/
theorem LawAndTime.finds {α γ : Type} [Enc α] [Enc γ] {P R Q e N} {x : α} {D : Common.QuantumCircuit G}
    {μ : PMF (Option γ)} (h : LawAndTime P R Q e N x D μ) {good : γ → Prop} {p : ℝ}
    (near : ∀ ν : PMF _, ν.totalVariation μ ≤ 2⁻¹ ^ (bitSize x + 7) → p ≤ ν.prob {o | ∃ y ∈ o, good y}) :
    QuantumTime (β := Option γ) P (x, D) (N * (D.size + 1) * (bitSize x + (D.size + 1).log2 + 2) ^ e : ℕ)
      (∃ y ∈ ·, good y) p :=
  h.time _ p fun ν close => by
    have joined := (ν.tv_map_le (μ.map some) Option.join).trans close
    rw [PMF.map_comp, show Option.join ∘ some = id from rfl, PMF.map_id] at joined
    refine (near _ joined).trans_eq ((PMF.pr_map ..).trans (congrArg _ (Set.ext ?_)))
    rintro (_ | _) <;> simp

section
variable [Letters G] [Gates.Equipped G] {ι : Type} {α γ : ι → Type} [∀ i, Enc (α i)] [∀ i, Enc (γ i)]
  [∀ i, Enc.Injective (γ i)] {x : ∀ i, α i} {D : ι → Common.QuantumCircuit G} {N c : ι → ℕ}
  {t : ∀ i, Alg holeSig (Option (γ i))}

private theorem exists_nearInTime (h : HFast (told 0 x) (mode := HMode.all.gates G) (ph := .none)
      (fun i => (D i).inputQubits) (fun i => (D i).outputQubits) N c t) (wf : ∀ i, (D i).WellFormed)
    (pos : ∀ i, 1 ≤ N i) (hN : Poly (told 0 x) N) : ∃ (P : Prog Empty Empty) (e : ℕ), ∀ e' ≥ e, ∀ i μ,
      (t i).Dist (holeLaws ((D i).box (wf i) (D i).blank (Letters.env G))) μ → NearInTime P e' (N i) (x i) (D i) μ := by
  have kitted : Gates.Kitted G := ⟨_, inferInstance⟩
  obtain ⟨s, l, w, r, s', _, _, _, closed⟩ := exists_linear h wf pos hN
  obtain ⟨P, C, coded⟩ := (Expand.machine l w s.oalg s').exists_qtime_coded l x D
  refine ⟨P, C, fun e le i μ law good p near => ?_⟩
  obtain ⟨_, law', -, -, applied⟩ := (closed i).1
  obtain rfl := law.unique law'
  exact (coded i (pos i) (applied.mono le_rfl near)).mono (by gcongr) (fun _ => id) le_rfl

/-- Programs in these forms. -/
theorem exists_lawAndTime {a o : ι → ℕ} (h : HFast (told 0 x) (mode := HMode.all.gates G) (ph := .none) a o N c t)
    (wf : ∀ i, (D i).WellFormed) (ins : ∀ i, (D i).inputQubits = a i) (outs : ∀ i, (D i).outputQubits = o i)
    (pos : ∀ i, 1 ≤ N i) (hN : Poly (told 0 x) N) : ∃ (P : Prog Empty Empty) (R : PolyOracleProgram) (e : ℕ),
      ∀ i μ, (t i).Dist (holeLaws ((D i).box (wf i) (D i).blank (Letters.env G))) μ →
        LawAndTime P R (c i) e (N i) (x i) (D i) μ := by
  obtain rfl : _ = a := funext ins
  obtain rfl : _ = o := funext outs
  have kitted : Gates.Kitted G := ⟨_, inferInstance⟩
  let withGates := HMode.all.gates G
  let withoutT := Phase.none
  obtain ⟨R, e, called, -⟩ := exists_exactly h wf
  obtain ⟨P, C, marked⟩ := exists_nearInTime (h.map (f := fun _ => some) Poly.var.some) wf pos hN
  refine ⟨P, R.oalg, C + e, fun i μ law => ?_⟩
  obtain ⟨_, law', coherent⟩ := (called i).1
  obtain rfl := law.unique law'
  refine ⟨coherent.mono le_rfl ?_ fun _ => id, marked _ (by omega) i _ (law.map some)⟩
  gcongr
  exacts [Nat.le_add_left .., le_rfl, Nat.le_add_left ..]

end

variable (G) [Gates.Turned G]

/-- P03 Corollary 5.2, with the bounds of Theorem A. -/
theorem exists_lawAndTime_fixed : ∃ (P : Prog Empty Empty) (R : PolyOracleProgram) (e : ℕ),
    ∀ x : FixedIn G, ∃ μ, LawAndTime P R (callsA fixedC x.m x.δ) e ⌈1 / x.δ⌉₊ x.data x.D μ ∧
      ∀ ν : PMF _, ν.totalVariation μ ≤ 2⁻¹ ^ (bitSize x.data + 7) → FindsShort fixedC x.q x.g x.A x.α2 x.δ x.D ν := by
  obtain ⟨_, _, τ, W, worded⟩ := Gates.Turned.exists_words (G := G)
  let withGates := HMode.all.gates G
  let withoutT := Phase.none
  let among := Among.only (Letters.env G)
  let alphabet := Alphabet.of G
  have written := Alphabet.built_over G .all id
  have built := built_of_worded worded
  have allowed : Fact HMode.allow := ⟨trivial⟩
  obtain ⟨t, fast, finds⟩ := exists_fixed_told
  have data : Poly (told 0 fun x : FixedIn G => x.data) fun x => (x.A, x.q, x.g, x.α2, x.δ) := poly_told.2
  have known : (told 0 fun x : FixedIn G => x.data).Le (told 0 FixedData.data) FixedIn.toFixedData :=
    Poly.le_given (x := fun x : FixedData => (UnaryNumber.mk 0, x.data)) .given
  obtain ⟨P, R, e, forms⟩ := exists_lawAndTime (fast.le known) (·.test.wf) (·.test.ins) (·.test.out)
    (fun x => Nat.ceil_pos.2 (one_div_pos.2 x.params.δ0)) (by poly)
  refine ⟨P, R, e, fun ⟨x, ⟨a, o, wires, gates⟩, hD⟩ => ?_⟩
  obtain ⟨wf, rfl : a = _, rfl : o = _⟩ := id hD
  obtain ⟨μ, law⟩ := fast.exists_dist x (Common.QuantumCircuit.box _ wf (Common.QuantumCircuit.blank _) (Letters.env G))
  exact ⟨μ, forms ⟨x, _, hD⟩ μ law, fun ν near acc tests hδ =>
    half_le_pr ((finds x).1 _ (Common.QuantumCircuit.plain_box _ _) rfl (tests.eq hD _ ▸ hδ) 0) law near⟩

end QL.P03
