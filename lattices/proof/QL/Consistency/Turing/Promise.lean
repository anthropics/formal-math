/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Model.Crypto
public import QLStatement.Base.Model.Complexity
public import QL.Consistency.Turing.Basic
import QL.Close.Long.Hosted
import QL.Given.Interp.Until
import QL.Given.Interp.Coin
import QL.Run.Texts.Sampling
import QL.Close.Party.Bridge
import QL.Close.Short.FP
import QL.Prob.Uniform.Coins

/-! # Promise and search problems

The formats `DeterministicTime` and `RandomizedTime` with a polynomial bound are the classes `FP` and `PPT`, for any
family of inputs: nothing is asked outside the promise (`QuantumTime`: `qtime_iff_qpt`). The classes of promise problems
are those of Turing machines. -/

namespace QL

open Common Cryptography Crypto Complexity Tape

variable {ι : Type} {α β : ι → Type} [∀ i, Enc (α i)] [∀ i, Enc (β i)] {x : ∀ i, α i}

theorem pbd_bitSize_pow (c : ℕ) : PBd (.given x) fun i => (bitSize (x i) + 2) ^ c :=
  (Poly.given.bitsOf.un_length.bd.add (.const 2)).pow c

theorem poly_shown : Poly (shown x fun i => bitSize (x i)) x := ⟨.inp, pbd_leafCount_of_bitSize⟩

/-! ## The formats with bounds that depend on the input -/

/-- Deterministic programs: a polynomial bound in `DeterministicTime` is `FP`. -/
public theorem dtime_iff_fp {f : ∀ i, β i} :
    (∃ P c, ∀ i, ∃ S, DeterministicTime P (x i) ((bitSize (x i) + 2) ^ c : ℕ) (space := S) (· = f i)) ↔ FP x f := by
  refine ⟨fun ⟨P, c, h⟩ => ?_, fun h => ?_⟩
  · choose S h using h
    exact (DeterministicTime.poly h .given (pbd_bitSize_pow c)).fp
  · obtain ⟨s, c, run⟩ := (h.poly.le poly_shown.le_given).exists_dtime pbd_leafCount_of_bitSize
    exact ⟨_, c, fun i => ⟨_, run i⟩⟩

/-- `PPT`: a Turing machine computes the output in polynomial time from the input and polynomially many fair bits. -/
public theorem ppt_iff_turing {K : ∀ i, PMF (β i)} :
    PPT x K ↔ ∃ (g : BitSequence → BitSequence) (c : ℕ) (f : ∀ i, BitSequence → β i), TM2.PolyTimeStr g ∧
      ∀ i, (∀ r, r.length = polyIn c (x i) → true :: bitsOf (f i r) <+: g (bitsOf (x i, r))) ∧
        K i = (Cryptography.coins (polyIn c (x i))).map (f i) := by
  refine ⟨fun ⟨V, C, c, f, computes, law⟩ => ?_, fun ⟨g, c, f, machine, h⟩ => ?_⟩
  · obtain ⟨g, machine, writes⟩ := fp_iff_turing.1 ⟨V, C, computes⟩
    exact ⟨g, c, f, machine, fun i => ⟨fun r long => writes ⟨i, r, long⟩, law i⟩⟩
  · obtain ⟨V, C, computes⟩ := (fp_iff_turing (ι := Σ i, {r : BitSequence // r.length = polyIn c (x i)})).2
      ⟨g, machine, fun p => (h p.1).1 p.2.1 p.2.2⟩
    exact ⟨V, C, c, f, computes, fun i => (h i).2⟩

/-- Programs with a coin: a polynomial bound in `RandomizedTime` is `PPT`, with the same law of the output. -/
public theorem rtime_iff_ppt {β : ι → Type} [∀ i, Enc (β i)] [∀ i, Enc.Injective (β i)] {K : ∀ i, PMF (β i)} :
    (∃ (P : CoinProgram) (c : ℕ),
      ∀ i, (∃ S, RandomizedTime P (x i) ((bitSize (x i) + 2) ^ c : ℕ) (space := S) fun _ : β i => True) ∧
      ∀ good, chance P (x i) good = (K i).prob {y | good y}) ↔ PPT x K := by
  refine ⟨fun ⟨P, c, h⟩ => ?_, fun h => ?_⟩
  · choose S run using fun i => (h i).1
    exact (RandomizedTime.eff (Γ := .given x) (x := x) (P := P) (T := fun i => (bitSize (x i) + 2) ^ c) (S := S)
      (ok := fun _ _ => True) run (fun i => (h i).2) .given (pbd_bitSize_pow c)).ppt
  · obtain ⟨ρ, g, tape, computed, law⟩ := (h.eff (ex := fun _ => true)).exists_tape
    let t i : Alg coinSig (β i) := (Alg.ask (S := coinSig) (ρ i)).bind fun r => .pure (g i (.ofFn r))
    have brisk : Brisk (shown x fun i => bitSize (x i)) (fun _ => ⊤) t :=
      (Feas.coin (tape.le poly_shown.le_given)).bind (.pure (computed.feed poly_shown.weaken.le_given
        (.ofFn_fun .var) fun _ => List.length_ofFn.ge))
    obtain ⟨s, c, run⟩ := brisk.exists_rtime pbd_leafCount_of_bitSize
    refine ⟨s.coin, c, fun i => ⟨⟨_, (run i).1.mono le_rfl le_rfl fun _ _ => trivial⟩, (run i).2.1.chance_eq ?_⟩⟩
    rw [law i _ le_rfl, coins_eq_uniform, PMF.map_comp]
    exact ((Alg.Law.ask rfl).map _).prob

/-! ## Classes of promise problems -/

namespace Promise

variable {I : Type} [Enc I] {A : Promise I}

/-- `InP`: a Turing machine answers every instance in polynomial time. -/
public theorem inP_iff_turing : A.InP ↔
    ∃ g, TM2.PolyTimeStr g ∧ ∀ x, A.yes x ∨ A.no x → ∃ b, A.Answer x b ∧ true :: bitsOf b <+: g (bitsOf x) := by
  refine ⟨fun ⟨f, ⟨V, C, computes⟩, right⟩ => ?_, fun ⟨g, machine, answers⟩ => ?_⟩
  · obtain ⟨g, machine, writes⟩ := fp_iff_turing.1 ⟨V, C, computes⟩
    exact ⟨g, machine, fun x promise => ⟨_, right ⟨x, promise⟩, writes ⟨x, promise⟩⟩⟩
  · choose f right writes using fun x : A.Instances => answers x.1 x.2
    obtain ⟨V, C, computes⟩ := fp_iff_turing.2 ⟨g, machine, writes⟩
    exact ⟨f, ⟨V, C, computes⟩, right⟩

/-- `InNP`: a Turing machine accepts a short witness of every YES instance and rejects all short strings for a
NO instance. -/
public theorem inNP_iff_turing : A.InNP ↔ ∃ (g : BitSequence → BitSequence) (c : ℕ), TM2.PolyTimeStr g ∧
    (∀ x, A.yes x → ∃ w : BitSequence, w.length ≤ (bitSize x + 2) ^ c ∧ true :: bitsOf true <+: g (bitsOf (x, w))) ∧
      ∀ x, A.no x → ∀ w : BitSequence, w.length ≤ (bitSize x + 2) ^ c → true :: bitsOf false <+: g (bitsOf (x, w)) := by
  refine ⟨fun ⟨R, c, guesses, decided⟩ => ?_, fun ⟨g, c, machine, complete, sound⟩ => ?_⟩
  · obtain ⟨g, machine, answers⟩ := inP_iff_turing.1 decided
    refine ⟨g, c, machine, fun x yes => ?_, fun x no w short => ?_⟩
    · obtain ⟨w, short, witness⟩ := guesses.1 x yes
      obtain ⟨_, right, writes⟩ := answers (x, w) (.inl witness)
      exact ⟨w, short, right.1 witness ▸ writes⟩
    · obtain ⟨_, right, writes⟩ := answers (x, w) (.inr (guesses.2 x no w short))
      exact right.2 (guesses.2 x no w short) ▸ writes
  · let writes (b : Bool) (p : I × BitSequence) : Prop := true :: bitsOf b <+: g (bitsOf p)
    have unique {b b' p} (h : writes b p) (h' : writes b' p) : b = b' := eq_of_marked_prefix h h'
    refine ⟨⟨writes true, writes false⟩, c, ⟨complete, sound⟩, inP_iff_turing.2 ⟨g, machine, ?_⟩⟩
    rintro p (accepts | rejects)
    exacts [⟨true, ⟨fun _ => rfl, unique accepts⟩, accepts⟩, ⟨false, ⟨unique rejects, fun _ => rfl⟩, rejects⟩]

end Promise

end QL
