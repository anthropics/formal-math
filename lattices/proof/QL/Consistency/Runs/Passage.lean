/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Tie.Guest.Passage
public import QLStatement.Base.Tie.Guest.Clocked
public import QLStatement.Base.Tie.Text.Calls
import QL.Close.Short.ToPoly
import QL.Given.Programs.Stepwise
import QL.Run.Texts.Compose
import QL.Close.Words.Shapes
public import QL.Tactic.Small

/-! # A `Passage` is a run of the machine with one oracle

In `Passage` each transition names an oracle of its own. The answers can be put together. Further checks: the records of
`Alg.carryOn`, `Alg.forSteps` and `Alg.forTotal`, and `PolyOracleProgram.ComputesOn`. -/

public section

namespace QL

open Crypto Prog

variable {Ω E : Type} [DecidableEq Ω] {ar : Arity Ω Empty} {O O' : Crypto.Oracle ar}
  {c c' : Cfg Ω Empty (Transcript ar)}

/-- Later transitions ask the oracle after longer lists of exchanges only. -/
private theorem exec_congr {n : ℕ} (agree : ∀ o x q, c.side <:+ x → O o x q = O' o x q) :
    exec ar O nofun n c = exec ar O' nofun n c := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    have next : step ar O nofun c = step ar O' nofun c ∧ ∀ r ∈ step ar O' nofun c, c.side <:+ r.1.side := by
      obtain ⟨_, -, silent | ⟨o, q, asks⟩⟩ := Prog.step_cases c
      · exact ⟨(silent O O').1, fun r hr => ((silent O' O').2 r hr).2 ▸ List.suffix_rfl⟩
      · exact ⟨(asks O O').1 (agree _ _ _ List.suffix_rfl), fun r hr => ((asks O' O').2 r hr).2 ▸ List.suffix_cons ..⟩
    rw [exec, exec, next.1]
    exact List.flatMap_congr fun r hr => by rw [ih fun o x q later => agree o x q ((next.2 r hr).trans later)]

/-- CONSISTENCY of `Passage`: it is a branch of a run with one oracle; the branch has halted, and there is a record for
each transition and one at the end. -/
theorem Passage.exists_exec {seen : Exchange ar.inLen ar.outLen → List E → Prop} {es} (h : Passage seen c es c') :
    c'.Final ∧ ∃ O τ, (c', τ) ∈ exec ar O nofun ((es.filterMap Sum.getRight?).length - 1) c ∧
      1 ≤ (es.filterMap Sum.getRight?).length := by
  classical
  induction h with
  | last _ halted => exact ⟨halted, fun _ _ _ => 0, _, List.mem_singleton_self _, le_rfl⟩
  | @next c O r l es c' s _ first _ _ ih =>
    obtain ⟨halted, O', τ, later, pos⟩ := ih
    have count : ((Sum.inr (enc s) :: l.map Sum.inl ++ es).filterMap Sum.getRight?).length =
        (es.filterMap Sum.getRight?).length - 1 + 1 + 1 := by
      simp [List.filterMap_map, Function.comp_def]
      omega
    rw [count]
    obtain ⟨_, -, silent | ⟨o, q, asks⟩⟩ := Prog.step_cases c
    · exact ⟨halted, O', _, List.mem_flatMap.2 ⟨r, (silent O O').1 ▸ first, List.mem_map_of_mem later⟩, by omega⟩
    · let both : Crypto.Oracle ar := fun o x q => if x = c.side then O o x q else O' o x q
      have longer x (suffix : r.1.side <:+ x) : x ≠ c.side := fun same => by
        simpa [((asks O O).2 r first).2, same] using suffix.length_le
      have rest := exec_congr (O := O') (O' := both) (n := (es.filterMap Sum.getRight?).length - 1)
        fun o x q suffix => (ite_eq_right (longer x suffix)).symm
      exact ⟨halted, both, _, List.mem_flatMap.2 ⟨r, (asks O both).1 (ite_eq_left rfl).symm ▸ first,
        List.mem_map_of_mem (rest ▸ later)⟩, by omega⟩

/-- CONSISTENCY of `RunBy` (`RunAs`, `RunAlone`): an output of the text is spelled by a branch of the program that
halts. -/
theorem Common.PolyOracleProgram.RunBy.exists_exec {I γ : Type} {A : I → Type} [Enc I] {P : Common.PolyOracleProgram}
    {κ u input write ans spells} {t : Alg (coinSig ⊞ ⟨I, A⟩) γ} (h : P.RunBy κ u input write ans spells t) {es y}
    (run : t.Shown (Common.openly ans) es (some y)) : ∃ O R n, ∃ r ∈ exec (oracleAndCoin (P.width κ u)) O R n
      (.start P.prog [κ, u] input []), r.1.Final ∧ spells (readBits r.1.C.mem (r.1.C.aregs 0) _) y :=
  have ⟨c, passage, spelt⟩ := h es y run
  have ⟨halted, O, τ, reached, _⟩ := passage.exists_exec
  ⟨O, _, _, (c, τ), reached, halted, spelt⟩

/-- CONSISTENCY of the records of `Alg.carryOn`: a store instruction changes no place but those that `glance` shows. -/
theorem Machine.act_eq_outside {Ω Ξ : Type} {a : Act Ω Ξ} {u} (next : a.prog.at? a.pc = some (.atom u)) (C : Store) :
    (∀ r ≠ assignee a, (u.act C).regs r = C.regs r ∧ (u.act C).aregs r = C.aregs r) ∧
      ∀ v ≠ (u.act C).aregs (assignee a), (u.act C).mem v = C.mem v := by
  rw [assignee, next]
  cases u <;> simp +contextual [Atom.act]

/-- The run for two steps of a program whose only instruction sets a register is not silent. -/
theorem Alg.noted_forSteps {S : Interface} {h m} (w : Word) :
    (forSteps (S := S) (ar := .empty) h m (.cons (.atom (.const 3 w)) .nil) [] [] 2).Noted ⊤
      (enc (0, [1, w.toNat, 0, 0])) :=
  .inl (.inl rfl)

/-- CONSISTENCY of `forTotal`: the same holds with one count for all steps … -/
theorem Alg.noted_forTotal {S : Interface} {h m} (w : Word) :
    (forTotal (S := S) (ar := .empty) h m (.cons (.atom (.const 3 w)) .nil) [] [] 2).Noted ⊤
      (enc (0, [1, w.toNat, 0, 0])) :=
  .inl rfl

/-- … and a program is stopped that has no time to be read. -/
theorem Alg.forTotal_short {S : Interface} {h m N} {P : Prog Ω Empty} {ps input} (short : N < P.length) :
    forTotal (S := S) (ar := ar) h m P ps input N = .pure none :=
  ite_eq_left (short.trans_le (Nat.le_add_right ..))

namespace Common

open Alg Machine ProgramTable Cryptography
open scoped ENNReal

open Classical in
/-- CONSISTENCY of `PolyOracleProgram.ComputesOn`: it asks less than `PolyOracleProgram.Computes`. -/
theorem PolyOracleProgram.Computes.computesOn {I α γ : Type} [Enc I] [Enc α] [Enc γ] [Enc.Injective γ] {O : I → Type}
    [∀ q, Enc (O q)] {P : PolyOracleProgram} {u : ℕ} {x : α} {B : Search I O} {ok : I → Prop} {Q : ℕ} {good : γ → Prop}
    (h : P.Computes u x B ok Q good) : P.ComputesOn u x B ok Q good := by
  intro K obeys
  have given := gives_wordsOf x
  have halts := h.2.halts _ _ given
  let truth (p : Prop) : ℝ≥0∞ := if p then 1 else 0
  have tossed : P.prob u (wordsOf x) K (·.side.log ≠ []) = 0 := by
    refine ((K.law.mean_side (m' := 0) fun t _ => truth (t.log ≠ [])).trans (OracleLaw.mean_classical halts.1)).trans
      (ENNReal.tsum_eq_zero.2 fun t => mul_eq_zero_of_right _ ?_)
    simp only [ENNReal.iSup_eq_zero]
    exact fun 𝒪 r run _ => ite_eq_right (not_not.2 (h.1 _ _ given 𝒪 r run))
  have bad : P.prob u (wordsOf x) K (fun r => ¬∃ y, good y ∧ Says r.out y) = 0 := by
    obtain ⟨μ, sure, law⟩ := h.2.output _ _ given K obeys
    obtain ⟨ν, mean⟩ := exists_law_out halts K.law (P.wide u x)
    obtain rfl : μ = ν.map said := PMF.ext_some fun y =>
      (law y).symm.trans ((mean fun r => truth (Says r y)).trans (map_said_apply ν y).symm)
    refine (mean fun r => truth (¬∃ y, good y ∧ Says r y)).trans (ENNReal.tsum_eq_zero.2 fun r => ?_)
    refine mul_eq_zero.2 (or_iff_not_imp_left.2 fun possible => ite_eq_right (not_not.2 ?_))
    obtain ⟨y, spelled, good_y⟩ := PMF.mem_of_one_le_pr sure.ge ((PMF.mem_support_map_iff ..).2 ⟨r, possible, rfl⟩)
    exact ⟨y, good_y, said_eq_some.1 spelled⟩
  have calls := (h.2.calls.mono (fun _ => .rfl) (E' := fun l => l.length ≤ Q ∧ ∀ y ∈ l, ok y)
    fun _ hl => ⟨mod_cast hl.1, hl.2⟩) _ _ given K obeys
  have wrong := OracleLaw.mean_add_le.trans_eq ((congrArg₂ (· + ·) tossed bad).trans (add_zero 0))
  refine Tape.prob_le_one.antisymm (calls.ge.trans (le_trans (OracleLaw.mean_mono fun r => ?_)
    (OracleLaw.mean_add_le.trans ((add_le_add_right wrong _).trans_eq (add_zero _)))))
  split_ifs <;> simp_all

end Common

end QL
