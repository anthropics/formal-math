/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P03.PartOne.Closing
public import QL.Quantum.Closings.Sent
public import QL.Quantum.Closings.Untold

/-! # Paper 3, Section 2.1: the circuits are written out, with each copy of the given circuit gate by gate -/

public section

namespace QL.P03

open QL.Common Alg
open scoped NNReal

@[inherit_doc solves_of_sub]
theorem Runners.SolvesOver.of_sub {α I : Type} {O : I → Type} [Enc α] [Enc I] [∀ z, Enc (O z)] {u : ℕ} {a : α}
    {A B : Search I O} {p : ℝ} {G : Type} [Gates G] [Gates.Matrices G] [Enc G] {P : Runners}
    {D : Common.QuantumCircuit G} (h : P.SolvesOver u a D B p) (sub : A.Sub B) : P.SolvesOver u a D A p :=
  fun z hz =>
    have ⟨calls, sends⟩ := h z (sub z hz).1
    have easier μ (wins : p ≤ B.wins z μ) : p ≤ A.wins z μ := wins.trans (sub.wins_le hz μ)
    ⟨calls.imp (Nat.cast_nonneg _) easier, sends.imp easier⟩

variable {G ι : Type} [Gates G] [Gates.Matrices G] [Gates.Lawful G] [Enc G] [Gates.Kitted G] {α γ : ι → Type}
  [∀ i, Enc (α i)] [∀ i, Enc (γ i)] [∀ i, Enc.Injective (γ i)] {u N c k : ι → ℕ} {x : ∀ i, α i}
  {C : ι → Common.QuantumCircuit G} {t : ∀ i, Alg holeSig (Option (γ i))}
  [Letters G] [Gates.Equipped G]

/-- The data of the program that calls the circuit and of the one that is given it. -/
abbrev MadeRunners : Type := MadeR × MadeR

/-- The programs with the data `s`. -/
@[expose] def Runners.ofSource (s : MadeRunners) : Runners := ⟨.ofSource s.1, .ofSource s.2⟩

omit [Gates.Kitted G] in
/-- CLOSING for both programs, which compute `u` and carry out the same jobs; the lengths of the registers are read off
the circuit. -/
theorem exists_runners {β : ι → Type} [∀ i, Enc (β i)] {a : ∀ i, β i}
    (h : HFast (told u fun i => ((a i, unary (C i).inputQubits, unary (C i).outputQubits), x i))
      (mode := HMode.all.gates G) (ph := .none) (fun i => (C i).inputQubits) (fun i => (C i).outputQubits) N c t)
    (hN : PBd (told u fun i => ((a i, unary (C i).inputQubits, unary (C i).outputQubits), x i)) N)
    (wf : ∀ i, (C i).WellFormed)
    (hu : Poly (untoldCtx u fun i => ((a i, unary (C i).inputQubits, unary (C i).outputQubits), x i)) u)
    (pos : ∀ i, 1 ≤ u i) : ∃ᵈ s : MadeRunners, ∀ i,
      (∀ Φ, (∀ μ, (t i).Dist (holeLaws ((C i).box (wf i) (C i).blank (Letters.env G))) μ → Φ μ) →
        (Runners.ofSource s).Return (u i) (a i) (C i) (x i) Φ) ∧
      ∀ A, @Follows _ (C i).inputQubits (C i).outputQubits (HMode.all.gates G) .none A (t i) (.only (Letters.env G)) →
        (Runners.ofSource s).FollowsOver (u i) (a i) (C i) (Expand.glue G) (x i) A := by
  let withGates := HMode.all.gates G
  let withoutT := Phase.none
  let among := Among.only (Letters.env G)
  let sized i := ((a i, unary (C i).inputQubits, unary (C i).outputQubits), x i)
  let given i := ((a i, C i), x i)
  have input := poly_untold (u := u) (x := given)
  have lengths : Poly (untoldCtx u given) sized :=
    (input.fst.fst.mk (.mk (.unary input.fst.snd.circuit_a) (.unary input.fst.snd.circuit_o))).mk input.snd
  have more : (untoldCtx u given).Le (untoldCtx u sized) fun i => i := .of_sz lengths.1 (pbd_untold.add lengths.2)
  have known := untold_le_told hu
  obtain ⟨s, d, calls⟩ := exists_coherent (h.le known) (hN.le known) hu G (E := Letters.env G)
  obtain ⟨s', d', sends⟩ := exists_sender (E := Letters.env G) ((h.le known).le more) ((hN.le known).le more)
    (hu.le more) input.fst.snd wf
  refine ⟨((s, d), (s', d')), fun i => ?_⟩
  obtain ⟨executes, coherent⟩ := calls i (pos i)
  obtain ⟨runs, written⟩ := sends i (pos i)
  refine ⟨fun Φ hΦ => ⟨?_, runs Φ (of_below h hΦ)⟩, fun A follows =>
    ⟨executes.follows (wf i) follows rfl, _, fun D wf' ins outs => ?_, executes, written⟩⟩
  · exact (coherent _ (wf i) rfl rfl Φ (of_below h hΦ)).calls_mono (min_le_right ..)
  · obtain ⟨script, out, printed, shown⟩ := Follows.templates G wf' (ins ▸ outs ▸ follows) rfl
    exact ⟨script, out, printed, fun _ _ _ => shown _ _ _⟩

omit [Gates.Lawful G] [Gates.Kitted G] [Letters G] [Gates.Equipped G] [∀ i, Enc (γ i)] [∀ i, Enc.Injective (γ i)] in
/-- Who is told `0` knows no more than the input. -/
theorem given_le_told : (Ctx.given x).Le (told 0 x) id := ((Poly.un_const 0).mk .given).le_given

/-- The input together with the number `0` is not longer than its string. -/
theorem size_told_lt {β : Type} [Enc β] (y : β) : (BinaryTree.ofUnary 0 ⫶ enc y).size < bitSize y + 2 := by
  have short : (enc y).size ≤ bitSize y := leafCount_le_length_bitsOf y
  rw [BinaryTree.size_cons, BinaryTree.size_ofUnary]
  omega

omit [Gates.Equipped G] in
/-- The circuits are written out by a program that computes the bound for their size. -/
theorem exists_unrolled {l : ℕ} (narrow : Expand.Narrow G l) (P : PolyOracleProgram) {w}
    (ample : Expand.Ample l G P.widthExponent P.timeExponent w) (hN : Poly (told 0 x) N) (e : ℕ) :
    ∃ᵈ r : Play.Herald × ℕ, ∀ i (D : Common.QuantumCircuit G) Q
      (Φ : PMF (Option (γ i)) → Prop),
        D.WellFormed → P.Coherent 0 (x i) D Q (N i * (bitSize (x i) + 2) ^ e) Φ G →
      ∀ E, P.Asks 0 (x i) (D.spec G) E → let width := (Expand.manyRounds P.widthExponent l).total l
        (Expand.unroller l w P r).Unrolls l (Expand.glue G) width P (x i) D (.basis 0)
          (N i * (bitSize (x i) + 2) ^ e) E Φ := by
  have known : Poly (.given x) N := hN.le given_le_told
  have long : PolyU (.given x) fun i => bitSize (x i) := Poly.given.bitsOf.un_length
  obtain ⟨r, unrolls⟩ :=
    Expand.exists_unrolls (γ := γ) (ξ := x) (N := fun i => N i * (bitSize (x i) + 2) ^ e) narrow P ample (by poly)
  refine ⟨r, fun i D Q Φ wf coherent E asks => ?_⟩
  rw [← Common.QuantumCircuit.specWithState_blank] at asks
  rw [← Expand.state_blank D]
  exact unrolls i D _ _ Q Φ E wf (Expand.coherentM_blank coherent) asks

/-- The three forms for the circuit `D` and the law `μ`: `P` generates the circuits; they are written out with each copy
of `D` gate by gate, so that a call costs the size of `D` (P03, proofs of Theorem 5.1, and of Theorem A); and these
gates are applied to the qubits of the machine. -/
structure ThreeForms {α γ : Type} [Enc α] [Enc γ] (l : ℕ) (w : BinaryTree × ℕ × ℕ) (P : PolyOracleProgram)
    (r : Play.Herald × ℕ) (s : Expand.Linear) (e : ℕ) (Z : Glue G) (width : Crypto.LenExpr) (x : α)
    (D : Common.QuantumCircuit G) (Q N : ℕ) (μ : PMF (Option γ)) : Prop where
  coherent : P.Coherent 0 x D Q (N * (bitSize x + 2) ^ e) (· = μ) G
  written : ∀ E, P.Asks 0 x (D.spec G) E →
    (Expand.unroller l w P r).Unrolls l Z width P x D (.basis 0) (N * (bitSize x + 2) ^ e) E (· = μ)
  applied : (Expand.machine l w P s).Applies l Z P x D Q N (2⁻¹ ^ bitSize x)
    (·.totalVariation μ ≤ 2⁻¹ ^ (bitSize x + 7))

/-- The second and third form for a program `s` that generates the circuits. -/
theorem exists_linearOf (h : HFast (told 0 x) (mode := HMode.all.gates G) (ph := .none) (fun i => (C i).inputQubits)
      (fun i => (C i).outputQubits) N c t) (wf : ∀ i, (C i).WellFormed) (pos : ∀ i, 1 ≤ N i) (hN : Poly (told 0 x) N)
      (s : Made) (e : ℕ)
    (carried : ∀ i, Common.Carries s.oalg 0 (x i) (fun T => T.qubits * 2 + 1) ((t i).subst (Hole.trusted · G))) :
    ∃ᵈ (l : ℕ) (w : BinaryTree × ℕ × ℕ) (r : Play.Herald × ℕ) (s' : Expand.Linear), ∃ Z width, ∀ i μ,
      (t i).Dist (holeLaws ((C i).box (wf i) (C i).blank (Letters.env G))) μ →
      s.oalg.Coherent 0 (x i) (C i) (c i) (N i * (bitSize (x i) + 2) ^ e) (· = μ) G →
        ThreeForms l w s.oalg r s' e Z width (x i) (C i) (c i) (N i) μ := by
  let withGates := HMode.all.gates G
  let withoutT := Phase.none
  obtain ⟨l, narrow⟩ := Expand.exists_narrow (G := G)
  obtain ⟨w, ample⟩ := Expand.exists_ample narrow s.oalg.widthExponent s.oalg.timeExponent
  obtain ⟨e₁, cost⟩ := h.exists_cost_le
  obtain ⟨E, hE, events⟩ := h.events
  obtain ⟨e₂, -, few⟩ := hE.exists_le_base 0
  have known : Poly (.given x) N := hN.le given_le_told
  obtain ⟨s', applies⟩ := Expand.exists_applies (γ := γ) narrow s.oalg ample known pos (e₁ + e₂)
  obtain ⟨r, unrolls⟩ := exists_unrolled (γ := γ) narrow s.oalg ample hN e
  refine ⟨l, w, r, s', _, _, fun i μ law coherent => ⟨coherent, unrolls i _ _ _ (wf i) coherent,
    (applies i _ _ μ (wf i) (Expand.steady_of_carries (carried i) (wf i) (h.wf i) ((cost i).trans ?_)
      ((events i).trans ?_) (h.calls i) law)).mono (half_pow_le le_self_add) fun _ => id⟩⟩
  · have := leafCount_le_length_bitsOf (x i)
    gcongr <;> omega
  · have short := leafCount_le_length_bitsOf (x i)
    have pos : 0 < leafCount (x i) := BinaryTree.size_pos _
    have told : (told 0 x).sz i < 2 ^ 0 * ((bitsOf (x i)).length + 2) := (size_told_lt _).trans_eq (one_mul _).symm
    exact Nat.cast_le.2 ((few i _ (by omega) told).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_left ..)))

/-- CLOSING in three forms: the circuits are generated, they are written out in time linear in the size of the given
circuit, and they are applied to the qubits of the machine in this time. -/
theorem exists_linear (h : HFast (told 0 x) (mode := HMode.all.gates G) (ph := .none) (fun i => (C i).inputQubits)
      (fun i => (C i).outputQubits) N c t) (wf : ∀ i, (C i).WellFormed) (pos : ∀ i, 1 ≤ N i) (hN : Poly (told 0 x) N) :
    ∃ᵈ (s : Made) (l : ℕ) (w : BinaryTree × ℕ × ℕ) (r : Play.Herald × ℕ) (s' : Expand.Linear) (e : ℕ), ∃ Z width, ∀ i,
      (∃ μ, (t i).Dist (holeLaws ((C i).box (wf i) (C i).blank (Letters.env G))) μ ∧
        ThreeForms l w s.oalg r s' e Z width (x i) (C i) (c i) (N i) μ) ∧
      ∀ A, @Follows _ (C i).inputQubits (C i).outputQubits (HMode.all.gates G) .none A (t i) (.only (Letters.env G)) →
        s.oalg.Follows (C i) 0 (x i) A G := by
  obtain ⟨s, e, called, carried, -⟩ := exists_exactly h wf
  obtain ⟨l, w, r, s', Z, width, forms⟩ := exists_linearOf h wf pos hN s e fun i => (carried i).1
  exact ⟨s, l, w, r, s', e, Z, width, fun i =>
    ⟨(called i).1.imp fun μ ⟨law, coherent⟩ => ⟨law, forms i μ law coherent⟩, (called i).2⟩⟩

/-- The same for an algorithm with calls to the distinguisher of an input of Theorem A. -/
theorem exists_linearFor {I : ι → Instance G} (h : HFast (told 0 x) (mode := HMode.all.gates G) (ph := .none)
      (fun i => (I i).n * (I i).p) (fun _ => 1) N c t) (pos : ∀ i, 1 ≤ N i) (hN : Poly (told 0 x) N) :
    ∃ᵈ (s : Made) (l : ℕ) (w : BinaryTree × ℕ × ℕ) (r : Play.Herald × ℕ) (s' : Expand.Linear) (e : ℕ), ∃ Z width, ∀ i,
      (∃ (μ : _) (β : HBox ((I i).n * (I i).p) 1), (β.Plain ∧ β.env = Letters.env G ∧ (I i).acc = boxLaw (I i).p β ∧
          (t i).Dist (holeLaws β) μ) ∧
        ThreeForms l w s.oalg r s' e Z width (x i) (I i).D (c i) (N i) μ) ∧
      ∀ A, @Follows _ ((I i).n * (I i).p) 1 (HMode.all.gates G) .none A (t i) (.only (Letters.env G)) →
        s.oalg.Follows (I i).D 0 (x i) A G := by
  let withGates := HMode.all.gates G
  let withoutT := Phase.none
  obtain ⟨s, l, w, r, s', e, Z, width, closed⟩ := exists_linear (C := fun i => (I i).D)
    ⟨h.brisk, fun i => (I i).test.ins ▸ (I i).test.out ▸ h.wf i, h.calls, h.cost⟩ (fun i => (I i).test.wf) pos hN
  refine ⟨s, l, w, r, s', e,
    Z, width, fun i => ⟨?_, fun A follows => (closed i).2 A ((I i).test.ins ▸ (I i).test.out ▸ follows)⟩⟩
  obtain ⟨μ, law, rest⟩ := (closed i).1
  obtain ⟨β, plain, same, acc, exact, -⟩ := (I i).exists_box (Letters.env G)
  exact ⟨μ, β, ⟨plain, same, acc, exact ▸ law⟩, rest⟩

end QL.P03
