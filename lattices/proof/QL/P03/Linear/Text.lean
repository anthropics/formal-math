/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.Analysis.Asymp.Tactic.Rules
public import QLStatement.P03.Improve
public import QL.P03.Sivp.FromSvp
import QL.P03.Linear.Notions
public import QL.P03.Ranks.Move
import QL.P03.Linear.Tools
import QL.Algo.Draw.Quick
import QL.P02.Quick
import QL.Quantum.Built.Prepare.Quick
import QL.Num.Logs.Basic

/-! # Paper 3, Section 21: claims of the running text; the hypotheses can be satisfied -/

public section

namespace QL.P03

open QL.Common Alg Real Filter P02.Five

variable {G : Type} [Gates G] [Gates.Matrices G] [Gates.Lawful G] [Enc G] [Gates.Kitted G]

/-! ## Composition -/

omit [Gates.Lawful G] in
/-- No assumption. The identity is a reduction as in Definition 21.1. -/
theorem QuasiLinearReduction.refl {ι : Type} [Enc ι] {I : ι → Type} {O : ∀ i, I i → Type} [∀ i, Enc (I i)]
    [∀ i x, Enc (O i x)] {dom : ι → Prop} {P : ∀ i, Search (I i) (O i)} : QuasiLinearReduction G dom P P :=
  have same : Lin (.of (Sized dom)) (fun z (V : QuantumCircuit G) => ImplementsSolver V (P z.i) z.b) _ fun _ V => V :=
    ⟨⟨⟨_, .const 1, fun _ _ _ => by omega⟩, fun _ _ h => h⟩, fun _ _ _ _ _ _ _ _ h => h⟩
  have ⟨s, _, red, _⟩ := (Draft.pure same).exists_prog polyU_bound Given.spec_none
  ⟨s.det, _, red⟩

/-! ## The boundary -/

private theorem poly_two_pow {c n₀} : Poly (Roomy (InBetter 1 c n₀) Prod.fst) fun p => (2 ^ p.1.i.2 : ℚ) := by
  refine (Poly.const 2).rat_pow (.of_le Roomy.poly_param.snd (Roomy.polyU_rank Poly.self.fst) fun p => ?_)
  obtain ⟨-, -, exp_le⟩ := p.1.mem
  simpa using exp_le

private theorem boundary_svp : Yields G (Roomy (InBetter 1 7 cSivpSvp) (·.1))
    (fun p => SVP p.1.i.1 (p.1.i.1 ^ (7 : ℝ) * (2 ^ p.1.i.2) ^ (2 : ℝ))) (·.1.b) (fun p => SIVP p.1.i.1 (2 ^ p.1.i.2))
    fun p _ => BySvpSivp G p.1.i p.1.b := by
  have large (p : (Roomy (InBetter 1 7 cSivpSvp) (·.1)).ι) : 1000 ≤ p.1.i.1 :=
    (le_max_of_le_left (by norm_num)).trans p.1.mem.1
  refine .rel ((yields_svp (Roomy.polyU_rank Poly.self.fst) Roomy.polyU_bound poly_two_pow
    (fun _ => one_le_pow₀ one_le_two) large).mono (fun p => sub_SVP ?_) (fun _ => le_rfl)
      fun _ => sub_SIVP ?_) fun _ s _ _ h => .intro s h
  · simpa using hatG_le_pow (γ := 2 ^ p.1.i.2) (large p)
  · simp

private theorem boundary_sivp [Circuits] [TurnsIn G] : Yields G (Roomy (InBetter 1 7 cSivpSvp) (·.1))
    (fun p => SIVP p.1.i.1 (p.1.i.1 ^ (7 : ℝ) * (2 ^ p.1.i.2) ^ (1 / 2 : ℝ))) (·.1.b)
    (fun p => SVP (p.1.i.1 + 1) (2 ^ p.1.i.2)) fun p _ => BySivpSvp G cSvp p.1.i p.1.b := by
  refine .rel ((yields_sivp (Roomy.polyU_rank Poly.self.fst) Roomy.polyU_bound poly_two_pow
    (fun _ => one_le_pow₀ one_le_two) fun p => p.1.mem.1).mono (fun p => sub_SIVP ?_) (fun _ => le_rfl)
      fun _ => sub_SVP ?_) fun _ s _ _ h => .intro s h
  · have large : cSivpSvp ≤ p.1.i.1 := p.1.mem.1
    logs [(le_max_of_le_left (by norm_num) : 1 ≤ cSivpSvp)]
  · simp

private theorem InMove.moveRange {K : ℝ} {κ N f n : ℕ} (hK : 0 < K) (le : K ≤ κ)
    (h : InMove K (cMove κ + 2 * κ) (N, f, n)) : MoveRange κ N n f n f ∧ 2 ≤ n := by
  obtain ⟨large, lg_le, -, low, high⟩ := h
  replace low : N ≤ κ * n := by logs
  have κ_pos : 0 < κ := mod_cast hK.trans_le le
  have two_le : 2 ≤ n := Nat.le_of_mul_le_mul_left (c := κ) (by dsimp only at large; omega) κ_pos
  have exp_large : cMove κ * logb 2 N ≤ f := le_trans (by logs) lg_le
  replace high : n ≤ κ * N := by logs
  exact ⟨⟨(Nat.le_add_right ..).trans large, exp_large, low, high, ⟨le_rfl, by linarith⟩,
    one_le_two.trans two_le, le_rfl⟩, two_le⟩

private theorem boundary_move [Circuits] [TurnsIn G] {K ε : ℝ} {κ : ℕ} (two_le : 2 ≤ κ) (hK : 1 ≤ K) (K_le : K ≤ κ)
    (ε_le : 1 / κ ≤ ε) : Yields G (Roomy (InMove K (cMove κ + 2 * κ)) (·.2.2))
      (fun p => SIVP p.1.i.2.2 (2 ^ ((1 + ε) * (p.1.i.2.2 / p.1.i.1) * p.1.i.2.1))) (·.1.b)
      (fun p => SIVP p.1.i.1 (2 ^ p.1.i.2.1)) fun p _ V U => U.Made
        ((moveText (setup κ 0) cB κ (1 / κ) p.1.i.1 p.1.i.2.2 p.1.i.2.1 p.1.i.2.2).box p.1.b)
        (shorten p.1.i.2.1 (p.1.i.1 ^ cMove κ) V) := by
  let Γ := Roomy (InMove K (cMove κ + 2 * κ)) (·.2.2)
  have range (p : Γ.ι) := InMove.moveRange (one_pos.trans_le hK) K_le p.1.mem
  have hn : PolyU Γ (·.1.i.2.2) := Roomy.polyU_rank Poly.self.snd.snd
  have hN : PolyU Γ (·.1.i.1) :=
    .of_bd Roomy.poly_param.fst (((PBd.const κ).mul hn.bd).of_le fun p => (range p).1.lower)
  have hf : PolyU Γ (·.1.i.2.1) := by
    refine .of_le Roomy.poly_param.snd.fst hN.un_succ fun p => ?_
    obtain ⟨-, -, exp_le, -⟩ := p.1.mem
    exact exp_le.trans (Nat.div_le_self ..)
  obtain ⟨U, move, made⟩ :=
    lin_move (G := G) hn Roomy.polyU_bound two_le hN hf (fun p => (range p).2) fun p => (range p).1
  refine ⟨_, U, hN.un_pow _, move.mono (fun _ _ => id) fun p _ h => h.1.solver.mono (sub_SIVP ?_) le_rfl, made⟩
  gcongr
  exact one_le_two

omit [Gates.Lawful G] [Gates.Kitted G] in
theorem quickPassage [Circuits] (turns : P02.Turns.Quick G) : QuickPassage G :=
  ⟨Means.quick, P02.Prep.Series.quick, Draw.Reals.quick, P02.Rand.Logs.quick, P02.Reals.quick, turns⟩

section
omit [Gates.Kitted G]
variable [Gates.Turned G]

/-- The programs for the first two reductions on the boundary. -/
theorem exists_boundary : ∃ᵈ (s : Tape.Source) (d : ℕ) (s' : Tape.Source) (d' : ℕ),
    BoundaryBy G 7 cSivpSvp cSvp s.det d s'.det d' :=
  have ⟨_, _⟩ := exists_turnsIn G
  have ⟨s, d, svp⟩ := exists_prog_made Poly.self.fst boundary_svp
  have ⟨s', d', sivp⟩ := exists_prog_made Poly.self.fst boundary_sivp
  ⟨s, d, s', d', inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    quickPassage TurnsIn.quick, by norm_num, svp, sivp⟩

/-- The program for the third. -/
theorem exists_boundary_move {κ : ℕ} {K ε : ℝ} (two_le : 2 ≤ κ) (hK : 1 ≤ K) (K_le : K ≤ κ) (ε_le : 1 / κ ≤ ε) :
    ∃ᵈ (s : Tape.Source) (d : ℕ), BoundaryMoveBy G K ε κ (cMove κ) cB cRound s.det d :=
  have ⟨_, _⟩ := exists_turnsIn G
  have ⟨s, d, move, made⟩ := exists_prog_made Poly.self.snd.snd (boundary_move two_le hK K_le ε_le)
  ⟨s, d, move,
    .of_common (.of_setup (setup κ 0) rfl le_rfl le_rfl (.intro (TurnsIn.gates (G := G)) TurnsIn.quick made))⟩

/-- P03, the last paragraph of Section 21. -/
theorem boundary : Boundary (QuasiLinearReduction G) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, -, one_le, ⟨svp, -⟩, sivp, -⟩ := exists_boundary (G := G)
  refine ⟨⟨_, _, one_le, _, _, svp⟩, ⟨_, _, one_le, _, _, sivp⟩, fun K ε hK hε => ?_⟩
  obtain ⟨κ, two_le, K_le, ε_le⟩ := exists_level K hε
  obtain ⟨_, _, move, -⟩ := exists_boundary_move (G := G) two_le hK K_le ε_le
  exact ⟨_, _, _, move⟩

end

/-! ## The ranges -/

variable {K C : ℝ}

omit [Gates.Lawful G] in
/-- Witness: the hypothesis of Theorem 21.2 holds with `ε = 0`. -/
theorem improves_zero (hC : 1 ≤ C) : Improves (QuasiLinearReduction G) 0 C := by
  refine ⟨1, (·.1), (·.2), Poly.fp (x := fun i : Subtype (InStep C 1) => i.1) Poly.self.val, fun i hi => ?_, .refl⟩
  logs [hi.1]

/-- The range of Theorem 21.2 contains all large ranks. -/
theorem eventually_inStep (C : ℝ) (n₀ : ℕ) : ∀ᶠ n in atTop, InStep C n₀ (n, (n + 1) / 2) := by asymp [InStep]

/-- The range of Corollary 21.3 contains all large ranks. -/
theorem eventually_inBetter (hK : 1 ≤ K) (C : ℝ) (n₀ : ℕ) : ∀ᶠ n in atTop, InBetter K C n₀ (n, n) := by
  filter_upwards [eventually_inStep C n₀] with n ⟨large, lg_le, _⟩
  exact ⟨large, lg_le.trans (Nat.cast_le.2 (by omega)), le_mul_of_one_le_left n.cast_nonneg hK⟩

end QL.P03
