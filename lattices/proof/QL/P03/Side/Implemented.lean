/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P03.Side.PartTwo
public import QL.P03.Ranks.Move
import QL.P03.Linear.Lin
import QL.P03.Quick
import QL.P03.Composition.NearLinear
import QL.Quantum.Built.Universal.Composition.Unit
import QL.P03.Ranks.Text
import QL.Run.Long.Rules.Shared
import QL.Num.Logs.Basic

/-! # Paper 3, end of the proof of Proposition 20.4: copies, gates and time of the unitary implementations -/

public section

namespace QL.P03

open QL.Common Real

variable {G : Type} [Gates G] [Gates.Matrices G] [Enc G]

theorem Rewrites.mono {α : Type} [Enc α] {M c d N b} {x : α} {V : QuantumCircuit G} {r : ℕ} {A : SivpAlg r} {f f' : ℝ}
    (h : Rewrites M c d N b x V A f) (le : f ≤ f') : Rewrites M c d N b x V A f' := by
  unfold Rewrites at h ⊢
  exact h.mono le_rfl le_rfl fun _ ⟨wf, unitary, gates, copies, wins⟩ => ⟨wf, unitary, gates, copies,
    fun B hB small => (wins B hB small).trans (sivp_wins_mono (rpow_le_rpow_of_exponent_le one_le_two le) ..)⟩

private theorem leafCount_le_succ {N : ℕ} (h : 6 ≤ N) : leafCount N ≤ N + 1 := by
  obtain ⟨j, e⟩ : ∃ j, N / 2 = j + 3 := ⟨N / 2 - 3, by omega⟩
  have pow : j < 2 ^ j := j.lt_two_pow_self
  exact (leafCount_nat_le_of_lt (show N < 2 ^ (j + 3) by rw [pow_add]; omega)).trans (by omega)

/-- CLOSING. The parameter `i` determines what is given, and the circuit. -/
theorem SivpBy.exists_rewrites [Gates.Lawful G] [Gates.Kitted G] [Letters G] [Gates.Equipped G] [HMode] [Phase]
    [Among] [Hosts G] {ι : Type} [Enc ι] {c : ℕ} {N r b : ι → ℕ} {f f' : ι → ℝ} {A : ∀ i, SivpAlg (r i)}
    (h : SivpBy (BySivp N f fun i => N i ^ c) r f' (fun i => N i ^ c) b A) (env : Among.ok (Letters.env G))
    (hN : PolyU (.of ι) N) (le : ∀ i, f i ≤ N i) {δ : Type} [Enc δ] {g : ι → δ} {V : ι → QuantumCircuit G}
    (solves : ∀ i, SolvesUpTo (V i) (SIVP (N i) (2 ^ f i)) (N i ^ c))
    (hi : Poly (.given fun i => ((unary (N i), g i), unary (b i))) fun i => i) (large : ∀ i, 6 ≤ N i)
    (short : ∀ i, leafCount ((unary (N i), g i), unary (b i)) + 2 ≤ (N i * b i) ^ 4) :
    ∃ᵈ (s : Tape.Source) (d : ℕ), ∀ i, Rewrites s.det c d (N i) (b i) (N i, g i) (V i) (A i) (f' i) := by
  obtain ⟨_, U, units⟩ := h.box
  have narrow : Narrow (.of ι) (fun i => SIVP (N i) (2 ^ f i)) (fun i => N i ^ c) _ := .of_fits (hN.un_pow c) hN
    fun i => fits_SIVP ((rpow_le_rpow_of_exponent_le one_le_two (le i)).trans_eq (rpow_natCast ..))
  let y i := ((unary (N i), g i), unary (b i))
  let x i := ((N i, g i), unary (b i), V i)
  let w i : Par ι := (i, ⟨N i ^ c⟩, ⟨64 * (N i ^ c + N i) ^ 3⟩)
  have known : (Ctx.given y).Le (.of ι) fun i => i := Ctx.Le.call hi
  have ins : PolyU (.given y) fun i => N i ^ c := narrow.ins.le known
  have outs : PolyU (.given y) fun i => 64 * (N i ^ c + N i) ^ 3 := narrow.outs.le known
  have par : (Ctx.given y).Le (ParCtx ι) w := le_par hi ins outs
  have input : NearLng x y x := .self
  have size i : leafCount (y i) = N i + 1 + leafCount (g i) + leafCount (unary (b i)) :=
    leafCount_unary (N i) ▸ rfl
  have digits i := leafCount_le_succ (large i)
  have rank := NearLng.unary_of input.fst.fst (fun i => by linarith [size i, digits i]) id fun i => by linarith [size i]
  have head : NearLng x y y := (rank.mk input.fst.snd).mk input.snd.fst
  have whole i : leafCount (x i) = leafCount (N i) + leafCount (g i) + (leafCount (unary (b i)) + leafCount (V i)) :=
    rfl
  obtain ⟨s, d₁, time⟩ := exists_dtime_size (V := V) (head.hunit_circuit_trim (units.poly.le par) (units.cost.le par)
    (head.resize ins outs input.snd.snd).trim) (fun i => by have := size i; have := digits i; have := whole i; omega)
    (fun _ => le_rfl) fun _ => le_rfl
  obtain ⟨m, hm, gates⟩ :=
    (Composes.of (G := G) (units.poly.le par) (units.cost.le par) ins.bd outs.bd fun _ => le_rfl).gates
  obtain ⟨d₂, m_le⟩ := hm.exists_le
  refine ⟨s, 4 * (d₁ + d₂), fun i => ?_⟩
  have pow_le {d : ℕ} (hd : d ≤ d₁ + d₂) : (leafCount (y i) + 2) ^ d ≤ (N i * b i) ^ (4 * (d₁ + d₂)) :=
    calc (leafCount (y i) + 2) ^ d ≤ (leafCount (y i) + 2) ^ (d₁ + d₂) := Nat.pow_le_pow_right (by omega) hd
      _ ≤ (N i * b i) ^ (4 * (d₁ + d₂)) := pow_mul (N i * b i) 4 _ ▸ Nat.pow_le_pow_left (short i) _
  let V' := shorten (N i) (N i ^ c) (V i)
  have solver : SolvesUpTo V' (SIVP (N i) (2 ^ f i)) (N i ^ c) := (narrow.lin.post i _ (solves i)).1.2
  have wf : (U (w i)).WF V'.inputQubits V'.outputQubits := units.wf (w i)
  obtain ⟨_, copied⟩ := exists_copied (G := G) Gates.Equipped.own (U (w i))
  refine (time i _ ?_).mono le_rfl le_rfl ?_
  · have := pow_le (Nat.le_add_right d₁ d₂)
    gcongr
    omega
  rintro _ rfl
  refine ⟨HUnit.WF.circuit (C := V'.trim) wf solver.1.trim, HUnit.unitary_circuit, ?_,
    ⟨_, _, HUnit.calls_template.trans_le (units.calls (w i)), copied V' wf, HUnit.implements_circuit solver.1 wf,
      fun _ hW ins outs =>
        (ins ▸ outs ▸ (units.builds (w i) : Builds V'.inputQubits V'.outputQubits _ _) : Builds _ _ _ _).template
        hW (ins ▸ outs ▸ wf) env⟩, fun B hB small => ?_⟩
  · refine (length_gates_le _).trans ((gates i V' rfl rfl).trans ?_)
    rw [show V'.gates.length = (V i).gates.length from (length_gates_trim _).trans QuantumCircuit.length_gates_resize]
    exact Nat.mul_le_mul_right _ ((m_le i).trans (pow_le (Nat.le_add_left ..)))
  · exact ((units.post (w i) _ env (solver.solver _)).2 B hB small).trans_eq
      (congrArg _ (congrFun (orc_circuit_trim wf solver.1) B).symm)

private theorem le_pow_four {N b s : ℕ} (hN : 6 ≤ N) (hb : 1 ≤ b) (h : s ≤ 16 * N ^ 2 + 4 * b) : s ≤ (N * b) ^ 4 := by
  logs

variable (G) [Gates.Lawful G]

/-- Witness: the hypotheses of `RoundImplemented` and `MoveImplemented` can be satisfied, with `f = f₀ = n = N` and
`x = 1`. -/
theorem exists_implementsSolver_range [Gates.Kitted G] (c : ℕ) : ∃ (N : ℕ) (V : QuantumCircuit G),
    c ≤ N ∧ c * logb 2 N ≤ N ∧ ImplementsSolver V (SIVP N (2 ^ (N : ℝ))) (N ^ c) := by
  obtain ⟨N, f, _, _, _, V, range, solves⟩ := exists_roundRange G c
  have factor_le : (2 : ℝ) ^ f ≤ 2 ^ (N : ℝ) := rpow_le_rpow_of_exponent_le one_le_two range.factor.2
  have narrow : Narrow (.of Unit) (fun _ => SIVP N (2 ^ f)) (fun _ => N ^ c) _ :=
    .of_fits (.un_const _) (.un_const N) fun _ => fits_SIVP (factor_le.trans_eq (rpow_natCast ..))
  exact ⟨N, _, range.rank, range.factor.1.trans range.factor.2,
    (solves.resize (narrow.fit ())).mono (sub_SIVP factor_le) le_rfl⟩

variable [Gates.Turned G]

/-- The situations of Lemma 20.3 with the bound `b`. -/
private abbrev RoundUpTo (l : ℕ) : Type := {z : RoundAt G l × UnaryNumber // bitSize (z.1.f₀, z.1.x₀) ≤ z.2.n}

/-- The program for Lemma 20.3, for the numbers `ξ` of the level `l`. -/
theorem exists_roundImplemented {τ₀} (words : Words G τ₀) (l : ℕ) : ∃ᵈ (s : Tape.Source) (d : ℕ),
    ∀ ξ, IsLevel ξ l → let _ : Circuits := ⟨τ₀, .of G⟩; RoundImplemented G l ξ s.det d := by
  obtain ⟨_, _, W, worded⟩ := words
  let withGates := HMode.all.gates G
  let withoutT := Phase.none
  let among := Among.only (Letters.env G)
  let circuits : Circuits := ⟨τ₀, .of G⟩
  have built := Circuits.built_over worded rfl
  have tests : Fact HMode.allow := ⟨trivial⟩
  have at' : Poly (.of (RoundUpTo G l)) (·.1.1) := Poly.self.val.fst
  have round := sivpBy_round (ι := RoundUpTo G l) (b := (·.1.2.n)) Poly.self.val.snd
    ⟨(xi_spec.1 l).1, le_rfl⟩ (RoundAt.polyU_N at') (RoundAt.polyU_r at') (RoundAt.poly_f₀ at') (RoundAt.poly_x₀ at')
    (·.1.1.range) (·.1.1.le)
  have input : Poly (.given fun z : RoundUpTo G l => ((unary z.1.1.N, z.1.1.r, z.1.1.f₀, z.1.1.x₀), unary z.1.2.n)) _ :=
    .given
  have hN := PolyU.of_unary input.fst.fst
  have rank_le (z : RoundAt G l) : z.r ≤ 2 * z.N + 1 := (le_or_gt z.r 1).elim (by omega) fun two_le =>
    (z.range.big.rank_le_two_mul ⟨(xi_spec.1 l).1, (xi_spec.1 l).2.le⟩ ⟨two_le, z.le.2⟩).trans (Nat.le_succ _)
  have hr := PolyU.of_bd input.fst.snd.fst ((((PBd.const 2).mul hN.bd).add (.const 1)).of_le fun z => rank_le z.1.1)
  have short (z : RoundUpTo G l) : leafCount ((unary z.1.1.N, z.1.1.r, z.1.1.f₀, z.1.1.x₀), unary z.1.2.n) + 2 ≤
      (z.1.1.N * z.1.2.n) ^ 4 := by
    obtain ⟨⟨z, b⟩, fits⟩ := z
    have large : 256 ≤ z.N := le_trans (by unfold cRound; omega) z.range.rank
    have given : leafCount (z.f₀, z.x₀) ≤ b.n := (leafCount_le_length_bitsOf _).trans fits
    have rank : leafCount z.r ≤ 2 * z.r + 1 := leafCount_nat_le_of_lt z.r.lt_two_pow_self
    refine le_pow_four (le_trans (by decide) large) ((BinaryTree.size_pos _).trans_le given) ?_
    change leafCount (unary z.N) + (leafCount z.r + leafCount (z.f₀, z.x₀)) + leafCount (unary b.n) + 2 ≤ _
    rw [leafCount_unary, leafCount_unary]
    nlinarith [rank_le z]
  obtain ⟨s, d, rewrites⟩ := round.exists_rewrites rfl (RoundAt.polyU_N at') (·.1.1.range.factor.2)
    (V := (·.1.1.V)) (·.1.1.solves)
    (((hN.mk (hr.mk input.fst.snd.snd)).mk (PolyU.of_unary input.snd)).of_enc fun _ => rfl)
    (fun z => le_trans (by unfold cRound; omega) z.1.1.range.rank) short
  refine ⟨s, d, fun ξ hξ N f x f₀ x₀ V range hV r b one_le le_ceil fits => ?_⟩
  exact rewrites ⟨(⟨N, r, f, x, f₀, x₀, V, range, range.le_of_le_ceil hξ.le one_le le_ceil, hV.2⟩, ⟨b⟩), fits⟩

/-- The situations of Proposition 20.4 with `f₀ ≤ N` and the bound `b`. -/
private abbrev MoveUpTo (κ : ℕ) : Type := {z : MoveAt G κ × UnaryNumber // z.1.g ≤ z.1.N ∧ 1 ≤ z.2.n}

/-- The program for Proposition 20.4, for `K ≤ κ` and `ε ≥ 1/κ`. -/
theorem exists_moveImplemented {τ₀} (words : Words G τ₀) {κ : ℕ} (hκ : 2 ≤ κ) :
    ∃ᵈ (s : Tape.Source) (d : ℕ), ∀ K ε : ℝ, 0 < K → K ≤ κ → 1 / κ ≤ ε → let _ : Circuits := ⟨τ₀, .of G⟩
      MoveImplemented G (setup κ 0) cB κ (1 / κ) K ε (cMove κ) s.det d := by
  obtain ⟨_, _, W, worded⟩ := words
  let withGates := HMode.all.gates G
  let withoutT := Phase.none
  let among := Among.only (Letters.env G)
  let circuits : Circuits := ⟨τ₀, .of G⟩
  have built := Circuits.built_over worded rfl
  have tests : Fact HMode.allow := ⟨trivial⟩
  have par : Poly (.of (MoveUpTo G κ)) fun z => (UnaryNumber.mk z.1.1.N, UnaryNumber.mk z.1.1.n, z.1.1.g,
      UnaryNumber.mk z.1.1.r) :=
    Poly.self.val.fst.of_enc fun _ => rfl
  have move := sivpBy_move (ι := MoveUpTo G κ) (b := (·.1.2.n)) hκ 0 par.fst
    par.snd.fst par.snd.snd.fst par.snd.snd.snd Poly.self.val.snd (·.1.1.range)
  have input : Poly (.given fun z : MoveUpTo G κ => ((unary z.1.1.N, z.1.1.n, z.1.1.g, z.1.1.r), unary z.1.2.n)) _ :=
    .given
  have hN := PolyU.of_unary input.fst.fst
  have hn := PolyU.of_bd input.fst.snd.fst (((PBd.const κ).mul hN.bd).of_le fun z => z.1.1.range.upper)
  have hr := PolyU.of_bd input.fst.snd.snd.snd (hn.bd.of_le fun z => z.1.1.range.input.2)
  have short (z : MoveUpTo G κ) : leafCount ((unary z.1.1.N, z.1.1.n, z.1.1.g, z.1.1.r), unary z.1.2.n) + 2 ≤
      (z.1.1.N * z.1.2.n) ^ 4 := by
    obtain ⟨⟨z, b⟩, g_le, pos⟩ := z
    have large : 4 * κ + 2 ≤ z.N := (add_two_le_moveC hκ).trans z.range.rank
    have nat (k : ℕ) : leafCount k ≤ 2 * k + 1 := leafCount_nat_le_of_lt k.lt_two_pow_self
    have n_le : z.n ≤ z.N ^ 2 := z.range.upper.trans (by nlinarith)
    refine le_pow_four (le_trans (by omega) large) pos ?_
    change leafCount (unary z.N) + (leafCount z.n + (leafCount z.g + leafCount z.r)) + leafCount (unary b.n) + 2 ≤ _
    rw [leafCount_unary, leafCount_unary]
    nlinarith [nat z.n, nat z.g, nat z.r, z.range.input.2]
  obtain ⟨s, d, rewrites⟩ := move.exists_rewrites rfl par.fst
    (fun z => z.1.1.range.given.1.trans (Nat.cast_le.2 z.2.1)) (V := (·.1.1.V)) (·.1.1.solves)
    (((hN.mk (hn.mk (input.fst.snd.snd.fst.mk hr))).mk (PolyU.of_unary input.snd)).of_enc fun _ => rfl)
    (fun z => le_trans (by omega) ((add_two_le_moveC hκ).trans z.1.1.range.rank)) short
  refine ⟨s, d, fun K ε K_pos hK hε N n g f V rank factor lower upper le_g g_le g_le' hV r b one_le le hb => ?_⟩
  have f_nonneg : 0 ≤ f := (RoundRange.lg_nonneg ..).trans factor
  exact (rewrites ⟨(⟨N, n, g, r, f, V, .of_le K_pos hK rank factor lower upper ⟨le_g, g_le⟩ ⟨one_le, le⟩,
    hV.2⟩, ⟨b⟩), g_le', hb⟩).mono (by gcongr)

/-- P03 Lemma 20.3: all programs, for the numbers `ξ` of the level `l`. -/
theorem exists_roundAndCircuit (l : ℕ) : ∃ᵈ (s : MadeA) (s' : MadeM) (e : ℕ) (t : Tape.Source) (d : ℕ),
    ∀ ξ, IsLevel ξ l → RoundAndCircuit G l ξ (.made s s' e) t.det d := by
  obtain ⟨τ₀, words⟩ := exists_words G
  obtain ⟨s, s', e, round⟩ := exists_round G words l
  obtain ⟨t, d, implemented⟩ := exists_roundImplemented G words l
  exact ⟨s, s', e, t, d, fun ξ hξ => .of_words words (round ξ hξ) (implemented ξ hξ)⟩

/-- P03 Proposition 20.4: all programs, for `K ≤ κ` and `ε ≥ 1/κ`. -/
theorem exists_moveAndCircuit {κ : ℕ} (hκ : 2 ≤ κ) : ∃ᵈ (s : MadeA) (s' : MadeM) (e : ℕ) (t : Tape.Source) (d : ℕ),
    ∀ K ε : ℝ, 0 < K → K ≤ κ → 1 / κ ≤ ε → MoveAndCircuit G K ε (cMove κ) (.made s s' e) t.det d := by
  obtain ⟨τ₀, words⟩ := exists_words G
  obtain ⟨s, s', e, move⟩ := exists_move G words hκ
  obtain ⟨t, d, implemented⟩ := exists_moveImplemented G words hκ
  exact ⟨s, s', e, t, d, fun K ε pos hK hε =>
    .of_setup (setup κ 0) rfl hK hε (.of_words words (move K ε pos hK hε) (implemented K ε pos hK hε))⟩

end QL.P03
