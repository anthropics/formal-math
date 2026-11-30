/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.Run.Party.Texts.Coined
import QL.Run.Long.Paced.Calls
import QL.Text.Alg.Hosted.Shown
import QL.Run.Memory.Access
import QL.Run.Long.Library.Beads.Sort
import QL.Close.Long.Basic
import Crypto.World.Density
import Crypto.World.Labeled
public import QL.Given.Interp.Course
public import QL.Close.Party.Code
public import QLStatement.Base.Tie.Circuit.Rounds
public import QLStatement.Base.Model.Complexity
import QL.Data.Read.Reads
import QL.Prob.Test.Planted
import QL.Text.Party.Walk
import QLStatement.Base.Math.Ring
import QL.Crypto.Lwe.Gadget
import QL.Prob.Hash.Leftover
import QL.Close.Law.Executes
import QL.Consistency.Runs.Refused
import QL.Close.Short.ToPoly
import QL.Prob.Uniform.Coins
public import QL.Text.Alg.Records.Shown
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-! # `Process.upTo` determines the texts that draw nothing, not texts in general; draws from coins;
reductions -/

public section

namespace QL.Cryptography.Process

variable {S : Interface} {α σ : Type} {ans : AllowedAnswers S}

/-- CONSISTENCY of a tie by `upTo`: two texts that draw nothing and agree after all exchanges with answers in `ans` have
the same records, output and exchanges against every challenger with such answers. -/
theorem Certain.run_recorded_eq {t t' : Text S α} (certain : t.Certain) (certain' : t'.Certain)
    (agree : ∀ l : History S, (∀ e ∈ l, ans e.1 e.2) → t.upTo l = t'.upTo l) {h : ∀ q, σ → PMF (S.Answer q × σ)}
    (allowed : ∀ q s, ∀ r ∈ (h q s).support, ans q r.1) (s : σ) : t.recorded.run h s = t'.recorded.run h s := by
  have first := agree [] nofun
  induction t using text_induction generalizing t' s with
  | draw => exact certain.elim
  | ret a =>
    cases t' using text_induction with
    | ret => cases first; rfl
    | draw => exact certain'.elim
    | _ => cases first
  | put q k ih =>
    cases t' using text_induction with
    | put q' k' =>
      cases first
      refine PMF.bind_congr_support fun r hr => ?_
      have later l (hl : ∀ e ∈ l, ans e.1 e.2) : (k r.1).upTo l = (k' r.1).upTo l := by
        simpa [upTo] using agree (⟨q, r.1⟩ :: l) (List.forall_mem_cons.2 ⟨allowed q s r hr, hl⟩)
      exact ih _ (certain _) (certain' _) later _ (later [] nofun)
    | draw => exact certain'.elim
    | _ => cases first
  | record v k ih =>
    cases t' using text_induction with
    | record v' k' =>
      obtain rfl : v = v' := (List.cons.inj (congrArg Prod.fst first)).1
      have later l (hl : ∀ e ∈ l, ans e.1 e.2) : (k ()).upTo l = (k' ()).upTo l := by
        simpa [upTo, Prod.ext_iff] using agree l hl
      simp only [recorded, run_bind, ih () (certain ()) (certain' ()) later s (later [] nofun)]
    | draw => exact certain'.elim
    | _ => cases first

/-- A fair bit decides between `t` and `other`; `t` stands at the value that `upTo` follows. -/
private noncomputable def blend (t other : Text S α) : Text S α :=
  .draw fair fun b => if b = fair.support_nonempty.some then t else other

/-- Without `Certain` the tie says nothing of the other branches: a text that is `other` in half of its executions
agrees with `t` after all exchanges. -/
example (t other : Text S α) :
    ∃ u : Text S α, (∀ l, u.upTo l = t.upTo l) ∧ u.Same (.draw fair fun b => bif b then t else other) := by
  refine ⟨blend t other, fun l => by simp [blend, upTo], fun σ h s => ?_⟩
  simp only [blend, run]
  generalize fair.support_nonempty.some = followed
  ext x
  cases followed <;> simp [fair, PMF.bind_apply, tsum_fintype, add_comm]

/-! ## Draws that are made from coins -/

private theorem Certain.dist_alg {u : Text (coinSig ⊞ S) α} (certain : u.Certain) (K : ∀ q, PMF (S.Answer q)) :
    u.alg.Dist (.one (besideBits K)) (u.tossed.party.call K) := by
  induction u using text_induction with
  | ret => exact .pure _
  | put q _ ih => cases q <;> exact (Alg.Law.ask rfl).bind fun a _ => ih a (certain a)
  | record _ _ ih => exact fun f => (Alg.wp_tick _).trans ((zero_add _).trans (ih () (certain ()) f))
  | draw => exact certain.elim

/-- CONSISTENCY of `Coined`: with fair bits and answers in `ans`, the output has the law of the text within `ε`. -/
theorem Coined.law {t : Text S α} {ε a} (h : t.Coined ans ε a) {K : ∀ q, PMF (S.Answer q)}
    (allowed : ∀ q, ∀ y ∈ (K q).support, ans q y) :
    ∃ μ, a.Distributed (.fresh (besideBits K)) μ ∧ μ.totalVariation (t.party.call K) ≤ ε := by
  obtain ⟨u, rfl, certain, near⟩ := h
  exact ⟨_, (certain.dist_alg K).distributed, near.party.call fun q _ => allowed q⟩

/-- CONSISTENCY of `Taped`: on a uniform tape the output has the law of the text, within `ε`. -/
theorem Taped.law {t : Text silent α} {ε m u} (h : t.Taped ⊤ ε m u) :
    ((coins m).bind fun r => (u r).law).totalVariation t.law ≤ ε := by
  rw [← law_draw, law_eq_call, law_eq_call]
  exact h.2.party.call fun q => q.elim

/-- A text that draws nothing needs no tape. -/
theorem Certain.taped {t : Text S α} (certain : t.Certain) (m : ℕ) : t.Taped ans 0 m fun _ => t :=
  ⟨fun _ => certain, .of_same' (fun _ _ _ => PMF.bind_const ..) fun _ _ ⟨_, _, next⟩ => next⟩

/-- For a text without queries, what follows the records is the output. -/
theorem upTo_nil_silent (t : Text silent α) : (t.upTo []).2 = .inr t.value := by
  induction t using text_induction with
  | ret => rfl
  | put q => exact q.elim
  | record _ _ ih => exact ih ()
  | draw _ _ ih => exact ih _

/-- CONSISTENCY of `Taped`: on a uniform tape, records and output have the joint law of those of the text within `ε`. -/
theorem Taped.traced {t : Text silent α} {ε m u} (h : t.Taped ⊤ ε m u) :
    ((coins m).bind fun r => (u r).traced).totalVariation t.traced ≤ ε := h.2.traced.2

end QL.Cryptography.Process

/-- CONSISTENCY of `PolyOracleProgram.Enacts`: with an oracle without memory, the output of a program that halts has the
law of the text within `ε`. -/
theorem QL.Common.PolyOracleProgram.Enacts.outputs {α β I : Type} {O : I → Type} [Enc α] [Enc β]
    [Enc.Injective β] [Enc I] [∀ y, Enc (O y)] [∀ y, Dec (O y)] {P : PolyOracleProgram} {u} {x : α} {bd ε}
    {t : Cryptography.Text (askSig I O) (Option β)} (h : P.Enacts u x bd ε t) (halts : P.Halts u x)
    (𝒪 : RandomFunction I O) :
    P.Outputs u x (Obeys · 𝒪.spec) (·.totalVariation (t.party.call fun y => (𝒪 y).map (clip (bd y))) ≤ ε) := by
  obtain ⟨a, coined, executes⟩ := h
  obtain ⟨μ, law, near⟩ := coined.law (K := fun y => (𝒪 y).map (clip (bd y))) fun y _ possible z read => by
    obtain ⟨o, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 possible
    simpa using (Option.filter_eq_some_iff.1 read).2
  intro κ input given K obeys
  obtain ⟨_, rfl, spelt⟩ := Consistency.outputs_of_executes executes halts law κ input given K obeys
  exact ⟨_, near, spelt⟩
