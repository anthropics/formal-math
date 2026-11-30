/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Host.Rounds.Trace
public import QL.Text.Alg.Records.Shown
import Crypto.Machine.Paths
public import QL.Quantum.Long.Held
import QL.Machine.Events.Occurs

/-! # A program as the guest of another; the law of what it returns -/

public section

namespace QL.Long

open Crypto Crypto.Lang QL.BinaryTree Machine Crypto.Asm Asm.Code Crypto.Comp Crypto.Quantum ITree Tape Alg
open Prog (Store awt)
open scoped ENNReal

variable {α β : Type}

/-! ## Calls -/

/-- The recorder alone. -/
abbrev Θ₁ : QSig (Adjoin Empty) Empty := (recording .empty).qsig

/-- Run `A` on the words at `b`; lengths and parameter are in the registers named. -/
abbrev callGuest (A : Prog Empty Empty) (b : AOp) (ℓ n lv : ℕ) : Asm.Code (Adjoin Empty) Empty :=
  callClosed A ⟨.reg ℓ, .reg n, .lit 0, .reg lv⟩ b

theorem runs_call {A : Prog Empty Empty} {b : AOp} {rℓ rn rv v ℓ n lv N T : ℕ} {C : Store} {t : Comp noOracle α}
    {R : α → Store → Prop} (hv : b.eval C.aregs = v) (hℓ : C.aregs rℓ = ℓ) (hn : C.aregs rn = n) (hlv : C.aregs rv = lv)
    (hA : A.Runs noOracle 0 0 (.start [lv] (readWords C.mem v ℓ)) t fun x D κ => R x D ∧ κ.steps ≤ N)
    (hT : v + ℓ + n ≤ T) {p} :
    (callGuest A b rℓ rn rv).Runs Θ₁ p ⊤ 0 C (nameless Θ₁ t) fun x D m =>
      (∃ G, R x G ∧ D = C.write (v + ℓ) (readWords G.mem (G.aregs 0) n)) ∧
        m ≤ N + lv + ℓ + n + 3 * awt T + 7 := by
  have entry : Frame.Reads ⟨.reg rℓ, .reg rn, .lit 0, .reg rv⟩ b C v ℓ n 0 lv := ⟨hv, hℓ, hn, rfl, hlv⟩
  refine ((runs_closed_le (M := ⊤) entry hA.forget hT).congr (fresh_zero _)).mono ?_
  rintro x _ _ ⟨_, κ, ⟨G, κ', ⟨out, le⟩, rfl, steps, -⟩, rfl, cost⟩
  exact ⟨⟨G, out, rfl⟩, by omega⟩

/-! ## The program of the long machine -/

/-- What the program that runs `c` and records its marks does. -/
noncomputable abbrev heard (c : BinaryTree) (Λ : ℕ) (μ : ℕ → Word) : Comp Θ₁ (Fin (mid.eval Λ) → Word) :=
  noting.den c Λ μ

section
variable {Ω : Type} (Δ : Device Ω) (c : BinaryTree)

/-- The code of the program of a device, started at the level `Λ`. -/
theorem runs_code {Λ : ℕ} {D : Store} (h : D.aregs 1 = Λ) :
    (Δ.program c).code.Runs (Δ.Θ (low.eval Λ)) (Δ.ar (low.eval Λ)).prices ⊤ 0 D (Δ.den c Λ D.mem)
      fun x E k => x = E.words (mid.eval Λ) ∧ (Δ.program c).code.overhead + k ≤ (Δ.program c).time Λ 1 :=
  (Device.runs h).congr (place_zero _ _)

theorem runs_program (Λ : ℕ) (l : List Word) :
    (Δ.program c).prog.length ≤ (Δ.program c).time Λ 1 ∧
    (Δ.program c).prog.Runs (Δ.Θ (low.eval Λ)) 0 0 (.start [Λ] l) (Δ.den c Λ (Prog.memOf l))
      fun x D κ => x = D.words (mid.eval Λ) ∧ κ.steps ≤ (Δ.program c).time Λ 1 := by
  have run := runs_assemble (decode_start (ps := [Λ]) (by simp) l) (runs_code Δ c (D := .start [Λ] l) rfl)
  have text : (Δ.program c).prog.length ≤ (Δ.program c).code.overhead :=
    (Nat.le_add_right ..).trans (Δ.program c).code.overhead_eq.ge
  refine ⟨text.trans (le_add_right (le_add_right (Nat.le_add_right ..))), run.mono fun _ _ _ ⟨result, steps⟩ =>
    ⟨result, ?_⟩⟩
  exact (Nat.le_add_left ..).trans steps

/-- The time in the form that the hosts use. -/
theorem time_le {a b j L : ℕ} (h : Packs a b j L) :
    (Δ.program c).time (packed a b j L) 1 ≤ 2 ^ 300 * textSize c * 2 ^ (19 * j) * (2 ^ a * (a + 1)) := by
  refine (Device.time_le h).trans ?_
  rw [← pow_mul, ← mul_assoc, mul_comm j]
  gcongr
  omega

end

/-! ## Means -/

/-- The mean of `f` at the result is at most `b`. -/
@[expose] def High (t : Comp noOracle α) (f : α → ℝ≥0∞) (b : ℝ≥0∞) : Prop :=
  ∀ y (ψ : Ket 0), worth emptyLaw t (fun a _ => f a) y ψ ≤ b

theorem High.mono {t : Comp noOracle α} {f b b'} (h : High t f b) (hb : b ≤ b') : High t f b' :=
  fun y ψ => (h y ψ).trans hb

theorem High.done (a : α) (f : α → ℝ≥0∞) : High (.done a) f (f a) := fun _ _ => le_rfl

/-- A computation whose result `x` is worth `b x`, and then a further one. -/
theorem High.bind {t : Comp noOracle α} (ht : t.Scoped 0) {b : α → ℝ≥0∞} {c} (h : High t b c)
    {k : α → Comp noOracle β} {f} (hk : ∀ x, High (k x) f (b x)) : High (t.bind k) f c := fun y ψ =>
  (worth_bind_le ht fun _ x _ => hk x).trans (h y ψ)

/-- A program that carries out an algorithm which terminates in every execution. -/
theorem high_of_obeys {c x : BinaryTree} {ok : Stream → Prop} {B A K E : ℕ} {t : Comp noOracle (Fin B → Word)}
    (h : Obeys (sampling runLaws runAns ok) 0 A B x (hosted c ⫶ nil) t) {s : Alg runSig (List Bool)}
    (sim : Sim runLaws.ans c x s K) (hB : 2 * (6 + K + (K + 1) * E) ≤ B) (fits : s.Asks runLaws.ans ok)
    (hE : s.events (.on runLaws.ans) ≤ E) (b : (Fin B → Word) → ℝ≥0∞) :
    High t b (s.wp (runLaws.fn 0) 0 fun o => b (outWords B (BinaryTree.bits o))) := fun y ψ => by
  obtain ⟨ε, -, never, stopped⟩ := sim.stopped Stream.raw_injective runLaws.good fits hB
  have mean := h.mean emptyLaw (fun x _ => b x) 0 _ (isPlacement_place le_rfl) ψ y
  rw [placement_id, rename_id, value_sampling] at mean
  simpa only [never hE, zero_mul, add_zero, enc_bits] using mean.trans (stopped ..)

/-! ## What the programs show -/

/-- Streams are seen as `B` says, marked values by their words. -/
abbrev display (B : ∀ _ : Stream, Behavior (Sight .empty) (List Bool)) : Display runSig (Sight .empty) := .onMachine B

/-- The device shows the run of a stream `J` as `B J`. So a code that carries out `t` shows an execution of `t`, or an
initial part of one if `t` may make more than `E` calls and rounds. This holds at the given `levels` of the machine. -/
structure Sees (B : ∀ _ : Stream, Behavior (Sight .empty) (List Bool)) (levels : Set ℕ := .univ) : Prop where
  answers : ∀ J l a, B J l (some a) → runLaws.ans J a
  traced : ∀ {t : Alg runSig (List Bool)} {c : BinaryTree} {a b j L K E : ℕ}, Packs a b j L →
    3 * textSize (hosted c) + 5 ≤ 2 ^ j → ∀ {μ : ℕ → Word} {input : List Word}, (∀ i < L, μ i = input.getD i 0) →
    Sim runLaws.ans c (start L input) t K → 2 * (6 + K + (K + 1) * E) ≤ 2 ^ j →
    t.Asks runLaws.ans (Stream.Fits (2 ^ j) (2 ^ a) (2 ^ b)) → packed a b j L ∈ levels →
    Traced ⊤ 0 (heard (hosted c) (packed a b j L) μ) fun l y => ∃ o, (t.Shown (display B)).stopped.loose l (some o) ∧
      y = o.elim (fun _ => 0) (fun o => outWords _ (BinaryTree.bits o)) ∧ (t.events (.on runLaws.ans) ≤ E → o ≠ none)

variable {B : ∀ _ : Stream, Behavior (Sight .empty) (List Bool)} {t : Alg runSig (List Bool)} {levels levels' : Set ℕ}

theorem Sees.mono (h : Sees B levels) (le : levels' ⊆ levels := by exact Set.subset_univ _) : Sees B levels' :=
  ⟨h.answers, fun packs code _ _ read sim rounds fits mem => h.traced packs code read sim rounds fits (le mem)⟩

theorem Sees.answers_display (h : Sees B levels) : (display B).Answers runLaws.ans :=
  fun J _ a ⟨_, l, _, _, shown⟩ => h.answers J l a shown

/-- Within `N` steps and on `s` qubits the program with the recorder shows an execution of `t` and writes `O` words of
its output; it may stop early and write zero if `t` may make more than `E` calls and rounds. It runs at one of the
`levels`. -/
structure Enacts (P : Prog (Adjoin Empty) Empty) (ps : List ℕ) (input : List Word) (O E N s : ℕ)
    (t : Alg runSig (List Bool)) (levels : Set ℕ := .univ) : Prop extends Keeps (recording .empty) P ps input N s where
  shows : ∀ B, Sees B levels → ∀ m ≤ 64 * O, ∀ T ≥ N, Traced ⊤ 0 (P.output Θ₁ ps 0 T input m) fun l r =>
    ∃ o, (t.Shown (display B)).stopped.loose l (some o) ∧ r = o.elim 0 (word m) ∧
      (t.events (.on runLaws.ans) ≤ E → o ≠ none)
  frugal : Frugal (silence P) ps input

/-- The program executes `t` and writes `O` words of its output. -/
@[expose] def Enacted (P : Prog Empty Empty) (ps : List ℕ) (input : List Word) (O : ℕ) (t : Alg runSig (List Bool))
    (levels : Set ℕ := .univ) : Prop :=
  ∀ B, Sees B levels → ∀ m ≤ 64 * O,
    Executes .empty ⊤ ps input P (t.Shown (display B)) fun (r : BitVec m) l => r = word m l

variable {P : Prog (Adjoin Empty) Empty} {ps : List ℕ} {input : List Word} {O E N s : ℕ}

theorem Enacts.mono {O' N' s'} (h : Enacts P ps input O E N s t levels) (hO : O' ≤ O) (hN : N ≤ N') (hs : s ≤ s') :
    Enacts P ps input O' E N' s' t levels :=
  ⟨h.toKeeps.mono hN hs, fun B hB m hm T hT => h.shows B hB m (by omega) T (hN.trans hT), h.frugal⟩

theorem Enacts.enacted [Withheld none P] (h : Enacts P ps input O E N s t levels)
    (events : t.events (.on runLaws.ans) ≤ E) : Enacted (silence P) ps input O t levels := fun B hB m hm => by
  refine Traced.executes (N := N) ((h.shows B hB m hm N le_rfl).mono ?_) fun T hT => ?_
  swap
  · rw [Prog.output, Prog.output, Prog.tree_eq_of_steps_le ((ceases_iff.1 (h.halts N le_rfl)).mono fun _ _ le =>
      (by omega : _ ≤ N).trans hT)]
  rintro _ r ⟨_ | o, ⟨l, last, rfl, idle, run⟩, result, whole⟩
  exacts [(whole events rfl).elim, ⟨l, last, o, rfl, idle, run, result⟩]

end QL.Long
