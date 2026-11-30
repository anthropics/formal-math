/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.Run.Party.Texts.Coined
public import QL.Close.Party.PartyOracle
public import QL.Run.Party.Texts.Tape

/-! # Closings: a program with a coin and one oracle for an efficient text -/

public section

namespace QL

open Cryptography Process Common

/-- An efficient text with one oracle, as an algorithm with coins that is `Fast`. -/
theorem EffT.exists_fast {Γ : Ctx} {I β : Γ.ι → Type} {O : ∀ i, I i → Type} [∀ i, Enc (I i)] [∀ i x, Enc (O i x)]
    [∀ i x, Dec (O i x)] [∀ i, Enc (β i)] {ex : Γ.ι → Bool} {bd : ∀ i, I i → ℕ}
    {t : ∀ i, Text (askSig (I i) (O i)) (β i)} (h : EffT Γ ex (fun i => shortAns (bd i)) t)
    (bound : PolyU (Γ.ext I fun i x => (t i).party.Asked (shortAns (bd i)) x) fun p => bd p.1 p.2.1)
    (dec : Poly ((Γ.ext I fun i x => (t i).party.Asked (shortAns (bd i)) x).ext (fun _ => BinaryTree) fun _ _ => True)
      fun p => (dec p.2.1 : O p.1.1 p.1.2.1)) {L : Γ.ι → ℕ} (hL : PolyU Γ L) :
    ∃ s : ∀ i, Alg (Ask (I i) (O i)) (β i), Fast Γ bd s ∧ ∀ i, (t i).Coined (shortAns (bd i)) (err (ex i) (L i)) (s i) ∧
      Enacts (bd i) (err (ex i) (L i)) (s i) (t i).party :=
  have ⟨s, hs, H⟩ := h.exists_coined (small_short bound) hL
  have ⟨fast, enacts⟩ := hs.fast_of_carries (fun i => (H i).2) bound dec
  ⟨s, fast, fun i => ⟨(H i).1, enacts i⟩⟩

/-- The program `P` carries out an algorithm with coins that carries out the text `t`. -/
structure Cryptography.PerformsText {α γ I : Type} {O : I → Type} [Enc α] [Enc γ] [Enc I] [∀ x, Enc (O x)]
    (P : PolyOracleProgram) (u : ℕ)
    (x : α) (bd : I → ℕ) (ε : ℝ) (t : Text (askSig I O) (Option γ)) : Prop extends Performs P u x bd ε t.party where
  coined : ∃ a, t.Coined (shortAns bd) ε a ∧ Common.Carries P u x bd a

theorem Cryptography.PerformsText.enacts {α γ I : Type} {O : I → Type} [Enc α] [Enc γ] [Enc I] [∀ x, Enc (O x)]
    {P : PolyOracleProgram} {u : ℕ} {x : α} {bd : I → ℕ} {ε : ℝ} {t : Text (askSig I O) (Option γ)}
    (h : PerformsText P u x bd ε t) :
    P.Enacts u x bd ε t := h.coined.imp fun _ h => ⟨h.1, h.2.executes⟩

/-- Expectations of an algorithm with fair coins and an oracle with a state. -/
private theorem wp_alg {α I ω : Type} {O : I → Type} (step : ω → ∀ x : I, PMF (Option (O x) × ω))
    {u : Text (coinSig ⊞ askSig I O) α} (certain : u.Certain) (f : α → ENNReal) (m : ω) :
    u.alg.wp (logFn step) 0 (fun a _ => f a) m = ∑' r, u.tossed.party.run (fun x m => step m x) m r * f r.1 := by
  induction u using text_induction generalizing m with
  | ret a => exact (PMF.tsum_pure_mul (a, m) fun r => f r.1).symm
  | put q k ih =>
    rcases q with n | x
    · refine (logFn_inl step n (fun a => (Process.alg (k a)).wp (logFn step) 0 fun a _ => f a) m).trans
        (.symm ((PMF.tsum_bind_mul (fairBits n) (fun a => (party (tossed (k a))).run _ m) _).trans ?_))
      exact tsum_congr fun a => congrArg _ (ih a (certain a) m).symm
    · refine .symm ((PMF.tsum_bind_mul ..).trans ?_)
      exact tsum_congr fun r => congrArg _ (ih r.1 (certain _) r.2).symm
  | record v k ih => exact (Alg.wp_tick_apply ..).trans ((zero_add _).trans (ih () (certain ()) m))
  | draw => exact certain.elim

/-- The law of the output with an oracle that recalls its queries and answers. -/
theorem Cryptography.PerformsText.recalls {α γ I : Type} {O : I → Type} [Enc α] [Enc γ] [Enc I] [∀ x, Enc (O x)]
    {P : PolyOracleProgram} {u : ℕ} {x : α} {bd : I → ℕ} {t : Text (askSig I O) (Option γ)}
    (h : PerformsText P u x bd 0 t) (fits : ∀ y (z : O y), leafCount z ≤ bd y) (F : List (Σ y, O y) → ∀ y, PMF (O y)) :
    P.Outputs u x (Recalls · F) (· = (t.party.run (fun y l => recalled F l y) []).map Prod.fst) := by
  obtain ⟨_, ⟨w, rfl, certain, near⟩, carries⟩ := h.coined
  have parties : Process.Near (shortAns bd) 0 (party (tossed w)) t.party := near.party
  have answers : Serves (shortAns bd) (t.party.Asked (shortAns bd)) (fun y l => recalled F l y) fun _ => True := by
    intro y l _ _ r hr
    obtain ⟨z, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    exact ⟨fun _ _ => fits .., trivial⟩
  have same := PMF.eq_of_tv_le_zero (parties.tv_le _ _ [] (answers.within trivial))
  refine carries.recalls fits F _ fun μ below => ?_
  classical
  refine (PMF.eq_of_le fun a => ?_).symm
  have point := below fun b => if b = a then 1 else 0
  rw [wp_alg _ certain, same, ← PMF.tsum_map_mul _ Prod.fst fun b => if b = a then 1 else 0] at point
  simpa using point

variable {ι : Type} {u : ι → ℕ} {α γ I : ι → Type} {O : ∀ i, I i → Type} [∀ i, Enc (α i)] [∀ i, Enc (γ i)]
  [∀ i, Enc.Injective (γ i)] [∀ i, Enc (I i)] [∀ i x, Enc (O i x)] [∀ i x, Dec (O i x)] {x : ∀ i, α i} {ex : ι → Bool}
  {bd : ∀ i, I i → ℕ} {L : ι → ℕ}

/-- Closing for a text with one oracle; `none` is «no output». On other inputs the program halts in time too. -/
theorem EffT.exists_oalg {t : ∀ i, Text (askSig (I i) (O i)) (Option (γ i))}
    (h : EffT (told u x) ex (fun i => shortAns (bd i)) t)
    (bound : PolyU ((told u x).ext I fun i y => (t i).party.Asked (shortAns (bd i)) y) fun p => bd p.1 p.2.1)
    (dec : Poly (((told u x).ext I fun i y => (t i).party.Asked (shortAns (bd i)) y).ext
      (fun _ => BinaryTree) fun _ _ => True)
      fun p => (dec p.2.1 : O p.1.1 p.1.2.1)) (hL : PolyU (told u x) L) :
    ∃ᵈ s : Made, s.Clocked ∧ ∀ i, PerformsText s.oalg (u i) (x i) (bd i) (err (ex i) (L i)) (t i) :=
  have ⟨_, hs, H⟩ := h.exists_fast bound dec hL
  hs.exists_clocked.imp fun _ h => ⟨h.1, fun i => ⟨(H i).2.performs (h.2 i), _, (H i).1, h.2 i⟩⟩

/-- The same for a text that always has an output. -/
theorem EffT.exists_oalg_some {t : ∀ i, Text (askSig (I i) (O i)) (γ i)}
    (h : EffT (told u x) ex (fun i => shortAns (bd i)) t)
    (bound : PolyU ((told u x).ext I fun i y => (t i).party.Asked (shortAns (bd i)) y) fun p => bd p.1 p.2.1)
    (dec : Poly (((told u x).ext I fun i y => (t i).party.Asked (shortAns (bd i)) y).ext
      (fun _ => BinaryTree) fun _ _ => True)
      fun p => (dec p.2.1 : O p.1.1 p.1.2.1)) (hL : PolyU (told u x) L) :
    ∃ᵈ s : Made, s.Clocked ∧ ∀ i, PerformsText s.oalg (u i) (x i) (bd i) (err (ex i) (L i)) (some <$> t i) :=
  have asked i y : (party (some <$> t i)).Asked (shortAns (bd i)) y → (t i).party.Asked (shortAns (bd i)) y := by simp
  EffT.exists_oalg (h.map_do (.some .var)) (bound.le (.extMono asked))
    (dec_mono dec asked) hL

end QL
