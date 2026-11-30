/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import CryptoConsistency.Languages.Deciding
import CryptoConsistency.Hosting.Servers
import Crypto.Circuit.Register
import Crypto.Lang.Program.Surface
import Mathlib.Analysis.Complex.Basic

/-! # Qubits replace the coin

The host answers the coin of its guest by a program that measures 64 new qubits after Hadamard gates. -/

namespace Crypto.Complexity

open ITree Crypto.Comp Lang Lang.Circ Quantum Matrix Prog
open Hosting
open scoped PolyBd

namespace Coins

/-! ## A random word -/

section
variable {Ω Ξ : Type} {Θ : QSig Ω Ξ} {F : Θ.QOracle}

/-- Hadamard gates, then the measurement. -/
proc scatter {n : ℕ} (h : n ≤ 1 * 64) (size n) (var y : vec 1) (wire q : vec n) :=
  hadamards q
  measureString h y q

theorem actsOn_scatter {n : ℕ} (h : n ≤ 1 * 64) (y) : ActsOn F [.bits n] (⟦scatter h⟧ {} { y })
    (fun z => (Basis.head (.bits n) []).lift (single z z 1) * (Basis.head (.bits n) []).lift (hadamard n))
    fun z => (wordsOfBits 1 (toBV z), ()) := by
  have den : ⟦scatter (Θ := Θ) h⟧ {} { y } =
      (⟦(hadamards (n := n)).toStmt⟧ {} ()).bind fun _ => ⟦measureString h⟧ {} { y } := by
    run_proc [scatter]
    exact congrArg _ (funext fun _ => ITree.map_id' _)
  rw [den, ← op_hadamards (F := F) {}]
  exact (Circ.Clean.appliesOn (clean_hadamards {})).bind (f := fun _ => _) (actsOn_measureString h y)

/-- After Hadamard gates on zero wires all outcomes have the same weight. -/
theorem nsq_outcome {n : ℕ} (z : Fin n → Bool) : nsq (((Basis.head (.bits n) []).lift (single z z 1) *
    (Basis.head (.bits n) []).lift (hadamard n)) *ᵥ Pi.single (Basis.zero [.bits n]) 1) = 1 / 2 ^ n := by
  rw [← mulVec_mulVec, Lens.nsq_lift_single]
  refine (Finset.sum_eq_single (z, ()) (fun a ha ne => (ne (Prod.ext (by simpa using ha) rfl)).elim)
    (by simp)).trans ?_
  simp [Lens.lift_apply, hadamard, pow_right_comm _ n 2]

theorem val_scatter {n : ℕ} (h : n ≤ 1 * 64) (y) (g : BitVec n → ℝ) :
    val ((close F (⟦scatter h⟧ {} { y })).map fun s => g (bitsOfWords n s.1)) (Ket.zero n) =
      Ex (uniform (BitVec n)) g := by
  rw [(actsOn_scatter h y).val_zero _,
    ← Ex_uniform_bijective (e := toBV) (Function.bijective_iff_has_inverse.2 ⟨ofBV n, ofBV_toBV, toBV_ofBV⟩),
    Ex_uniform]
  simp only [nsq_outcome, bitsOfWords_wordsOfBits _ (show min n n ≤ 64 * 1 by omega), ← Finset.sum_mul]
  simp [div_eq_mul_inv]
  congr!

/-- The same on new qubits. -/
proc toss {n : ℕ} (h : n ≤ 1 * 64) (pos : 0 < n) (size n) (var y : vec 1) (wire idle : vec 0) :=
  fresh q : vec n do scatter h y q

theorem val_toss {n : ℕ} (h : n ≤ 1 * 64) (pos) (y) (g : BitVec n → ℝ) :
    val ((close F (⟦toss h pos⟧ {} { y })).map fun s => g (bitsOfWords n s.1)) (Ket.zero 0) =
      Ex (uniform (BitVec n)) g := by
  run_proc [toss]
  rw [val_close_withFresh]
  simpa using val_scatter h y g

end

/-- The program that measures 64 new qubits after Hadamard gates. -/
def tosser : Program (fun _ => noOracle) (fun _ => [.vec 0 .one]) fun _ => 1 where
  main n := { layout := layout%, body := toss (n := 64) le_rfl (by decide), result := place% (size 64) (var y) => y }

theorem exists_tosser : ∃ (A : Prog Empty Empty) (T : ℕ), ∀ g : Word → ℝ,
    val ((close nofun (A.timed .empty [0] 0 T [] wordBits)).map g) (Ket.zero 0) = Ex (uniform Word) g := by
  refine ⟨tosser.prog, tosser.time 0 Arity.empty.prices, fun g => ?_⟩
  rw [(tosser.computes 0).timed_eq (ar := .empty) (w := 0) (tosser.within (ar := fun _ => .empty) 0)
    trivial le_rfl le_rfl, Main.den, ITree.map_map, close_map, ITree.map_map]
  exact val_toss (n := 64) le_rfl (by decide) _ g

/-! ## The coin answered by a random word -/

section
variable {a : (o : Adjoin Empty) → BitVec (coinArity.inLen o) → Comp noOracle (BitVec (coinArity.outLen o))}
  {F : noOracle.QOracle} (scope : ∀ o q, Scoped 0 (a o q))
  (fair : ∀ q g, val ((close F (a none q)).map g) (Ket.zero 0) = Ex (uniform Word) g)
include scope fair

theorem coupled_tossing : Handler.Coupled (fun _ _ => True)
    ((answeredBy (Θ' := coinArity.qsig) a).comp noAnswers) coins where
  own := rfl
  call
    | none, q, s, _, _ => fun top ρ hρ k l hk ψ => by
      simp only [Handler.comp, simulate_eq_close F (H := noAnswers) rfl, close_map,
        Oracle.withCoin, rename_map, rename_sample, bind_map, val_sample]
      rw [((scope ..).close F).val_bind_zero hρ, fair]
      exact Ex_mono _ fun a => hk _ _ ⟨rfl, trivial⟩ ψ
  qcall := nofun

/-- Tossing keeps every mean. -/
theorem meanUnder_tossing {α : Type} {t : Comp coinArity.qsig α} (ht : Scoped 0 t) (f : α → ℝ) :
    meanUnder noAnswers [] ((simulate (answeredBy (Θ' := coinArity.qsig) a) 0 t ()).map (·.1)) f = mean t f := by
  rw [meanUnder_simulate _ _ rfl ⟨fun _ _ _ => scopedFrom_map.2 (scope ..), nofun, nofun⟩ ht]
  exact (Coupled.simulate (coupled_tossing scope fair) ht trivial).val_eq (fun _ _ h => by rw [h.1]) _

end

end Coins

open Coins

/-- A program without coin reaches every mean of a program with coin, which reads `input` words. -/
public theorem exists_closed (input bits : LenExpr) (G : Prog (Adjoin Empty) Empty) (c : ℕ) :
    ∃ (P : Prog Empty Empty) (e : ℕ), ∀ n l (f : BitVec (bits.eval n) → ℝ), (∀ y, 0 ≤ f y) →
      mean (G.timed coinArity [n] 0 (poly c n) (readWords (memOf l) 0 (input.eval n)) _) f ≤
        meanUnder noAnswers [] (P.timed .empty [n] 0 (poly e n) l _) f := by
  obtain ⟨A, T, fair⟩ := exists_tosser
  let P := (served { input, bits } (fun _ => true) coinArity.emb G Arity.empty.emb fun _ => A).assemble
  obtain ⟨B, hB, served⟩ :=
    tracks_served { input, bits } _ coinArity.emb G Arity.empty.emb (fun _ => A) (.poly c) (.const T)
  obtain ⟨e, time⟩ : ∃ e, ∀ n, P.length + wt n + (0 + 1) * B n ≤ poly e n := PolyBd.le_poly (by poly_bd)
  let a o (q : BitVec (coinArity.inLen o)) := A.timed .empty [0] 0 T (toWords q) (coinArity.outLen o)
  refine ⟨P, e, fun n l f pos => ?_⟩
  have run := served (n := n) (l := l) (a := a) rfl rfl shaped_empty shaped_coin rfl delivers_timed
    fun | none, _, _, e => by rw [e rfl]; exact delivers_timed (ar := .empty) (n := 0) (T := T)
  exact (meanUnder_tossing (a := a) (fun _ _ => scoped_timed ..) (fun _ => fair) (scoped_timed ..) _).symm.trans_le
    (meanUnder_le_of_refines _ _ (run.delivers.refines_timed (by rintro (⟨⟨⟩⟩ | ⟨⟨⟩⟩)) (time n)) pos)

/-- What is won with the coin is won without, if qubits may be used. -/
public theorem WonBy.closed {k : Model} {p : ℕ → ℝ} {K : Language Bool} (h : WonBy k p (decision K)) :
    ∃ (P : Prog Empty Empty) (c : ℕ), ∀ x : List Bool,
      p x.length ≤ Machine.outProb P (poly c x.length) x (verdictBit K x) := by
  obtain ⟨G, c, -, good⟩ := wonBy_decision.1 h
  obtain ⟨P, e, closed⟩ := exists_closed (.words .var) (.const 1) G c
  refine ⟨P, e, fun x => ?_⟩
  rw [outProb_eq_mean]
  exact (good x).trans (readWords_input x ▸ closed x.length (inputWords x) (fun y => if y = _ then 1 else 0)
    (by intros; positivity) :)

end Crypto.Complexity
