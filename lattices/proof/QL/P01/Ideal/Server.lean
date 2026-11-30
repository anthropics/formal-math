/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.Ideal.Part1
public import QL.P01.LongCircuits.Sampler
public import QLStatement.P01.Circuits.Sharp
import QL.P01.LongCircuits.Draws
import QL.P01.LongCircuits.Bridge
import QL.P01.Sampler.Sizes
import QL.P01.Sieve.Group.Params

/-! # The calls of Section 30 are answered by algorithms that execute long circuits -/

public section

namespace QL.NumberFields

open Alg Sampler

/-- The rank of the lattice in a call. -/
@[expose] def callRank : Part1.Query → ℕ := Sum.elim (·.1) (Sum.elim (·.m) (·.m))

/-- The algorithms `run` have the properties of Propositions 7.5, 7.3, 30.1 on the calls of Section 30. On lattices of
rank `m ≤ n` their circuits have size and space at most `F m poly(β)`, and `F m ≤ F₀ n ≤ T n poly(n)`, where `F₀` is
computed. -/
structure Serves (run : ∀ q : Part1.Query, Alg runSig (Part1.Answer q)) (F : ℕ → ℝ) (F₀ : ℕ → ℕ) (T : ℕ → ℝ) :
    Prop where
  served : Served (S := Part1) (fun q => Part1.Ok (callRank q) q) part1Bits run (fun q => F (callRank q))
    fun q => F (callRank q)
  refines : StandsFor (S := Part1) runLaws.ans runLaws run part1Ans part1Laws fun q => Part1.Ok (callRank q) q
  le : ∀ m n, 1 ≤ m → m ≤ n → F m ≤ F₀ n
  poly : ∀ {Γ : Ctx} {n : Γ.ι → ℕ}, PolyU Γ n → Poly Γ fun i => F₀ (n i)
  bound : ∃ᵈ c : ℕ, ∀ n, 1 ≤ n → (F₀ n + 1 : ℝ) ≤ (n + 1) ^ c * T n

/-- The algorithms that answer the calls of Section 30, with `t` for the circuit of Proposition 7.3. -/
noncomputable abbrev Part1.runs (even : Bool) (t : ∀ q, Alg runSig (drawSig.Answer q)) (q : Part1.Query) :
    Alg runSig (Part1.Answer q) := (Part1.texts even q).subst t

theorem Part1.runs_eq (even : Bool) (t : ∀ q, Alg runSig (drawSig.Answer q)) : Part1.runs even t =
    either (fun q : dualSig.Query => tick.bind fun _ => (dualBy even q.2 (1 / 2)).subst t)
      (either (S₂ := shapeSig) t fun q => tick.bind fun _ => q.alg.subst t) :=
  funext fun | .inl _ | .inr (.inl _) | .inr (.inr _) => rfl

/-- Whatever the samples, the outputs of the algorithms of 7.5 and 30.1 are correct. -/
theorem sure_texts (even : Bool) : ∀ q, (Part1.texts even q).Sure ⊤ (part1Ans q)
  | .inl ⟨0, _⟩ => fun _ _ _ _ => ⟨by simp, (·.elim0)⟩
  | .inl ⟨m + 1, _⟩ => fun a ⟨_, _, o⟩ => dual_spec.sure m.succ_pos a o
  | .inr (.inl _) => fun _ _ => trivial
  | .inr (.inr q) => fun a ⟨_, _, o⟩ valid => short_dual_vectors.1.sure q valid a o

/-- `N(m + 1, 145 m²) + 1` -/
@[expose] def callSize (m : ℕ) : ℕ := Sieve.parN (m + 1) (145 * m ^ 2) + 1

/-- A bound for `callSize m`, `1 ≤ m ≤ n`. -/
@[expose] def callSizes (n : ℕ) : ℕ := ((List.range n).map fun m => callSize (m + 1)).sum

/-- The trusted hypotheses of Proposition 30.1 give those of the library. -/
theorem _root_.QL.Iso.IsShape.valid {q : ShapeQuery} (ok : Iso.IsShape q) (hm : 1 ≤ q.m) : q.Valid := by
  refine ⟨shapeData_of_printed hm ok.form ok.posDef ok.short ?_, ok.eps.1, ok.eps.2⟩
  rw [topEigen, ← IntLat.quotient_eq]
  exact ok.width

/-- Proposition 30.1 over circuits of size and space `size x poly(β)` for the inputs `x`. -/
theorem solves_shape {size t} (h : Draws size t) :
    shapeTask.Solves (fun q => tick.bind fun _ => q.alg.subst t) (fun q => size q.draw) fun q => size q.draw := by
  obtain ⟨implements, executions, steps⟩ := short_dual_vectors
  have input : Poly (.asked shapeSig shapeTask.Valid) fun q => q.1 := ⟨.inp, .sz⟩
  have events := pbd_events_shape (ShapeQuery.polyU_m input) (ShapeQuery.poly_ε input)
  refine .of_text h.served h.refinesTop (fun _ _ _ _ => trivial) implements (fun _ => steps input) events
    (fun ⟨q, valid⟩ => ?_) (.const 1) (fun ⟨q, valid⟩ => ?_) (fun q valid => ?_)
    (cut_draws (ShapeQuery.polyU_m input).bd fun q => (executions q.1 q.2).asks.mono fun _ o => o.1 ▸ le_rfl)
  · exact ((executions q valid).cost ..).trans_eq (by simp [one_add_one_eq_two])
  · exact (executions q valid).asks.mono fun _ ⟨e, ok⟩ => ⟨ok, by simp [e]⟩
  · exact ⟨valid.eps_pos.le, valid.eps_le.trans_lt one_half_lt_one⟩

/-! ## The three kinds of calls -/

/-- The promise of Proposition 7.5 for `ε = 1/2`. -/
private def dualTask : Task dualSig :=
  ⟨fun q => 1 ≤ q.1 ∧ Matrix.PosDef q.2, dualAns, fun _ o => o ≠ none, fun _ => 1 / 2⟩

section
variable {size t} (h : Draws size t) {even : Bool} {F : ℕ → ℝ}
  (round : ∀ {m} {G : Matrix (Fin m) (Fin m) ℤ} {q}, IsRoundDrawBy even G q → size q ≤ F m)
include h round

private theorem solves_dual : dualTask.Solves (fun q => tick.bind fun _ => (dualBy even q.2 (1 / 2)).subst t)
    (fun q => F q.1) fun q => F q.1 :=
  have input : Poly (.asked dualSig dualTask.Valid) fun q => (UnaryNumber.mk q.1.1, q.1.2) := ⟨.inp, .sz⟩
  .of_subst h.refinesTop ⟨fun _ valid => dual_spec.sure valid.1, fun _ valid =>
      (prob_mono fun _ _ => not_not.1).trans (dual_spec.prob valid.1 valid.2 one_half_pos le_rfl)⟩
    (fun _ valid => (dual_spec.asks valid.1).mono fun _ call => call.valid valid.1 valid.2)
    (h.timed_dualBy input.fst input.snd (·.2.1) (·.2.2) (fun _ _ => round) (.const _))
    fun _ _ => ⟨one_half_pos.le, one_half_lt_one⟩

/-- The time of the calls, if the circuits for forms `2 b'` and those in the rounds of Proposition 7.5 have size at most
`F m poly(β)` on lattices of rank `m`. -/
theorem served_runs (doubled : ∀ q : Draw, (∃ G, q.G = 2 • G) → size q ≤ F q.m) :
    Served (S := Part1) (fun q => Part1.Ok (callRank q) q) part1Bits (Part1.runs even t) (fun q => F (callRank q))
      fun q => F (callRank q) := by
  have ⟨_, timed, event, _⟩ := solves_dual h round
  have dual : Served dualTask.Valid (fun _ => dualAns) (fun q => tick.bind fun _ => (dualBy even q.2 (1 / 2)).subst t)
      (fun q => F q.1) fun q => F q.1 :=
    ⟨timed, ⟨0, fun q _ => h.refinesTop.sure_subst (sure_texts even (.inl q))⟩, event⟩
  have sizes (q) (ok : Part1.Ok (callRank q) q) :
      Sum.elim (fun q => F q.1) (Sum.elim size fun q => size q.draw) q ≤ F (callRank q) := by
    obtain q | q | q := q
    exacts [le_rfl, doubled q ok.2.2, doubled q.draw ok.2.2]
  rw [Part1.runs_eq]
  refine (dual.add (h.served.add (solves_shape h).served)).mono ?_ (fun c => ⟨c.unpair.2, fun _ _ _ => id⟩) sizes sizes
  rintro (q | q | q) ok
  exacts [⟨ok.1, ok.2.2⟩, ok.1, ok.1]

/-- The answers. -/
theorem refines_runs : StandsFor (S := Part1) runLaws.ans runLaws (Part1.runs even t) part1Ans part1Laws
    fun q => Part1.Ok (callRank q) q := by
  have dual : StandsFor (S := dualSig) runLaws.ans runLaws
      (fun q => tick.bind fun _ => (dualBy even q.2 (1 / 2)).subst t) dualAns dualLaws dualTask.Valid :=
    ⟨fun _ _ ⟨_, hμ, ne⟩ => hμ.1 _ ne, fun q => h.refinesTop.sure_subst (sure_texts even (.inl q)), fun q valid f =>
      ((solves_dual h round).refines.wp q valid f).trans (Laws.fn_mono
        (fun μ hμ => ⟨(hμ valid).1, fun _ _ => by simpa [dualTask] using (hμ valid).2⟩) le_rfl)⟩
  rw [Part1.runs_eq]
  refine (dual.add (h.refinesTop.add (solves_shape h).refines)).mono ?_
  rintro (q | q | q) ok
  exacts [⟨ok.1, ok.2.2⟩, ok.1, ok.1]

end

/-! ## The sizes of the circuits -/

/-- A bound for the numbers `N(r, R)` that occur for lattices of rank at most `n`. -/
private noncomputable def sizeBound (n : ℕ) : ℝ := (n + 1) ^ 240 * IntLat.TT 0 n 1

private theorem parN_le {n r : ℕ} {R : ℚ} (hn : 1 ≤ n) (hr : 1 ≤ r) (hR : 2 ≤ R) (hrn : r ≤ n + 1)
    (hRn : R ≤ 147 * n ^ 2) : (Sieve.parN r R : ℝ) ≤ sizeBound n := by
  have cube : 4 * n ≤ (n + 1) ^ 3 :=
    calc 4 * n ≤ (n + 1) ^ 2 * 2 := by nlinarith
      _ ≤ (n + 1) ^ 2 * (n + 1) := by gcongr; omega
  refine (Sieve.parN_le_of_le hr hR hn hrn hRn).trans ?_
  rw [sizeBound, IntLat.TT, pow_zero, mul_one, mul_comm, show 240 = 3 * 80 from rfl, pow_mul]
  gcongr
  exact_mod_cast cube

private theorem callSize_le {m n : ℕ} (hm : 1 ≤ m) (hn : m ≤ n) : (callSize m : ℝ) ≤ sizeBound n + 1 := by
  have lower : 2 ≤ 145 * m ^ 2 := by nlinarith
  have upper : 145 * m ^ 2 ≤ 147 * n ^ 2 := by gcongr; norm_num
  simpa [callSize] using parN_le (r := m + 1) (R := 145 * m ^ 2) (hm.trans hn) (by omega) (mod_cast lower) (by omega)
    (mod_cast upper)

private theorem callSizes_le {n : ℕ} (hn : 1 ≤ n) : (callSizes n + 1 : ℝ) ≤ (n + 1) ^ 242 * IntLat.TT 0 n 1 := by
  have one_le : 1 ≤ sizeBound n := by
    have size : 2 ≤ callSize 1 := Nat.succ_le_succ (Sieve.parN_pos (by norm_num))
    have le : (callSize 1 : ℝ) ≤ sizeBound n + 1 := callSize_le le_rfl hn
    num
  have sum_le : (callSizes n : ℝ) ≤ n * (sizeBound n + 1) := by
    rw [callSizes, Nat.cast_list_sum, List.map_map]
    refine (List.sum_le_length_nsmul _ (sizeBound n + 1) (List.forall_mem_map.2 fun m hm => ?_)).trans_eq ?_
    · exact callSize_le m.succ_pos (List.mem_range.1 hm)
    · rw [List.length_map, List.length_range, nsmul_eq_mul]
  calc (callSizes n + 1 : ℝ) ≤ n * (sizeBound n + 1) + 1 := by gcongr
    _ ≤ n * (sizeBound n + sizeBound n) + sizeBound n := by gcongr
    _ = (2 * n + 1) * sizeBound n := by ring
    _ ≤ (n + 1) ^ 2 * sizeBound n := by gcongr; nlinarith
    _ = (n + 1) ^ 242 * IntLat.TT 0 n 1 := by rw [sizeBound, ← mul_assoc, ← pow_add]

private theorem callSize_le_callSizes {m n : ℕ} (hm : 1 ≤ m) (hn : m ≤ n) : callSize m ≤ callSizes n := by
  refine List.single_le_sum (by simp) _ (List.mem_map.2 ⟨m - 1, List.mem_range.2 (by omega), ?_⟩)
  rw [Nat.sub_add_cancel hm]

private theorem poly_callSizes {Γ : Ctx} {n : Γ.ι → ℕ} (hn : PolyU Γ n) : Poly Γ fun i => callSizes (n i) := by
  have rank : PolyU (Γ.ext (fun _ => ℕ) fun i m => m ∈ List.range (n i)) fun p => p.2.1 + 1 := by poly
  refine .nat_list_sum ((Poly.list_range hn).list_map (.nat_add (.parN rank.un_succ ?_) (.const 1)))
  poly

/-- The circuit of Proposition 7.3 serves the calls, with `N(m + 1, 145 m²) + 1` for `F m`. -/
theorem serves_runs {t} (h : Server t) :
    Serves (Part1.runs false t) (fun m => callSize m) callSizes fun n => IntLat.TT 0 n 1 :=
  have round {m G q} : IsRoundDrawBy (m := m) false G q → (q.copies + 1 : ℝ) ≤ callSize m :=
    fun ⟨_, _, _, _, e⟩ => e ▸ (Nat.cast_succ _).ge
  { served := served_runs h.toDraws round fun q _ => (Nat.cast_succ q.copies).ge
    refines := refines_runs h.toDraws round
    le _ _ hm hn := Nat.cast_le.2 (callSize_le_callSizes hm hn)
    poly hn := by exact poly_callSizes hn
    bound := ⟨242, fun _ hn => by exact callSizes_le hn⟩ }

end QL.NumberFields
