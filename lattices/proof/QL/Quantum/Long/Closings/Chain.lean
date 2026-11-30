/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.Long.Closings.Closing
public import QL.Quantum.Long.Closings.Rounds
import QL.Host.Stacks.Basic
import QL.Host.Device.Plain
import Crypto.Words.Memory
import Batteries.Data.BitVec.Lemmas
import QL.Num.Logs.Basic
import Crypto.Machine.Width
import QL.Machine.Runs.Halting
import QL.Machine.Events.Occurs
import QL.Poly.Tactic.Reuse.Unpack

/-! # Many short runs that pass on a short state and write a long output -/

public section

namespace QL.Long

open Crypto Crypto.Lang QL.BinaryTree Machine Alg Crypto.Asm Asm.Code Crypto.Comp ITree Par Rounds
open Prog (Store awt)
open Tape (unpack length_unpack getD_unpack)
open scoped ENNReal

/-- The first `n` bits, filled up with zeros. -/
@[expose] def fill (n : ℕ) (l : List Bool) : List Bool := (List.range n).map (l.getD · false)

section
variable {σ : Type}

/-- `n` rounds; each returns the next state and may write a block of `w` words. -/
@[expose] def chain (w : ℕ) (step : σ → Alg runSig (σ × Option (List Bool))) : ℕ → σ → Alg runSig (List Bool)
  | 0, _ => .pure []
  | n + 1, s =>
    (step s).bind fun o => (chain w step n o.1).bind fun rest => .pure (o.2.elim [] (fill (64 * w)) ++ rest)

variable [Enc σ]

/-- What a round starts from: `u` in unary and the state in `u` words. -/
@[expose] def resume (u : ℕ) (s : σ) : BinaryTree := ofUnary u ⫶ BinaryTree.bits (pad (64 * u) (enc s))

/-- The result of a round: the state in `u` words, a word that says whether a block follows, the block. -/
@[expose] def spell (u : ℕ) (o : σ × Option (List Bool)) : List Bool :=
  pad (64 * u) (enc o.1) ++ (fill 64 [o.2.isSome] ++ o.2.getD [])

end

/-- What determines a program: as `Source`, with the code of the rounds, which run no circuits if `quiet` is set. -/
structure Source₂ extends Source where
  round : BinaryTree
  quiet : Bool

namespace Source₂

variable (s : Source₂)

/-- The program for a round. -/
@[expose] def guest : Prog (Adjoin Empty) Empty :=
  bif s.quiet then (idleNoting.program (hosted s.round)).prog else (noting.program (hosted s.round)).prog

/-- What it does at the level `Λ` on the words `l`. -/
@[expose] noncomputable def turn (Λ : ℕ) (l : List Word) : Comp Θ₁ (Fin (mid.eval Λ) → Word) :=
  bif s.quiet then idleNoting.den (hosted s.round) Λ (Prog.memOf l) else heard (hosted s.round) Λ (Prog.memOf l)

/-- The first run gives the numbers, a run of `code` the first state; the rounds are runs of `round`. -/
@[expose] def marked : Prog (Adjoin Empty) Empty :=
  (s.numbers ;; later (noting.program (hosted s.code)).prog s.guest).assemble

instance {o} : Withheld o s.marked := .assemble ⟨s.handsNone_numbers.mono id le_top, avoids_later nofun nofun⟩

/-- The program of the trusted machine. -/
@[expose] def prog : Prog Empty Empty := silence s.marked

/-- The factor that the first run and the texts contribute to the time. -/
@[expose] def cost (x k : ℕ) : ℕ := s.firstCost x k * (textSize (hosted s.round) + 1)

end Source₂

/-- The program carries out `t`, which always terminates, within `N` steps and on `q` qubits. -/
abbrev Performs (P : Prog Empty Empty) (ps : List ℕ) (input : List Word) (N q : ℕ) (t : Alg runSig (List Bool)) :
    Prop := Machine.Performs runLaws runLaws.ans P ps input N q t

/-- The level made from `a`, `b`, `j`, `L` is large enough for the code `c`. -/
structure Stage (c : BinaryTree) (a b j L : ℕ) : Prop extends Packs a b j L where
  code : 3 * textSize (hosted c) + 5 ≤ 2 ^ j

theorem Stage.eval_mid {c : BinaryTree} {a b j L : ℕ} (h : Stage c a b j L) : mid.eval (packed a b j L) = 2 ^ j + L :=
  have ⟨_, _, result, _⟩ := h.eval
  result

/-! ## What a guest does -/

section
variable {α : Type} {R : ℕ} (g : Comp Θ₁ (Fin R → Word)) (t : Alg runSig α) (out : α → List Bool)

/-- In the mean the result of `g` is worth at most what the output of `t`, written by `out`, is worth. -/
@[expose] def Averages : Prop :=
  ∀ b, High (mute g) b (t.wp (runLaws.fn 0) 0 fun a => b (outWords R (BinaryTree.bits (out a))))

/-- `g` shows an execution of `t` and returns its output, written by `out`. -/
@[expose] def Reveals (B : ∀ _ : Stream, Behavior (Sight .empty) (List Bool)) : Prop :=
  Traced ⊤ 0 g fun l y => ∃ a, (t.Shown (display B)).loose l (some a) ∧ y = outWords R (BinaryTree.bits (out a))

end

/-- An execution of `t` and then one of `r a`; their streams are seen as `B` and `B'` say. -/
@[expose] def ShownThen {α β : Type} (t : Alg runSig α) (r : α → Alg runSig β)
    (B B' : ∀ _ : Stream, Behavior (Sight .empty) (List Bool)) : Behavior (Sight .empty) β := fun l o =>
  ∃ l₁ a l₂, t.Shown (display B) l₁ (some a) ∧ (r a).Shown (display B') l₂ o ∧ l = l₁ ++ l₂

/-- The program executes `t` at one of the `levels`, then `r a` at one of the `levels'`, and writes `O` words. -/
@[expose] def EnactedThen (P : Prog Empty Empty) (ps : List ℕ) (input : List Word) (O : ℕ) {α : Type}
    (t : Alg runSig α) (r : α → Alg runSig (List Bool)) (levels levels' : Set ℕ) : Prop :=
  ∀ B B', Sees B levels → Sees B' levels' → ∀ m ≤ 64 * O,
    Executes .empty ⊤ ps input P (ShownThen t r B B') fun (y : BitVec m) l => y = word m l

theorem EnactedThen.enacted {P ps input O} {α : Type} {t : Alg runSig α} {r levels levels'}
    (h : EnactedThen P ps input O t r levels levels') (le : levels' ⊆ levels) :
    Enacted P ps input O (t.bind r) levels := fun B hB m hm =>
  (h B B hB (hB.mono le) m hm).mono fun _ o _ run result => ⟨o, Behavior.to_loose (.inr run), result⟩

/-- From `x` the code `c` carries out `t` and writes its output by `out` in `2 ^ j` rounds; streams have `2 ^ a` acts on
`2 ^ b` cells. -/
structure Carried (c x : BinaryTree) {α : Type} (t : Alg runSig α) (out : α → List Bool) (E a b j : ℕ) : Prop where
  follows : ∃ K, Sim runLaws.ans c x (t.bind fun y => .pure (out y)) K ∧ 2 * (6 + K + (K + 1) * E) ≤ 2 ^ j
  fits : t.Asks runLaws.ans (Stream.Fits (2 ^ j) (2 ^ a) (2 ^ b))
  events : t.events (.on runLaws.ans) ≤ E

namespace Carried

variable {α : Type} {t : Alg runSig α} {out : α → List Bool} {c : BinaryTree} {E a b j L : ℕ} {input : List Word}
  (h : Carried c (start L input) t out E a b j) (stage : Stage c a b j L) {μ : ℕ → Word}
  (hμ : ∀ i < L, μ i = input.getD i 0)
include h stage hμ

theorem averages : Averages (heard (hosted c) (packed a b j L) μ) t out :=
  have ⟨_, sim, enough⟩ := h.follows
  high_of_obeys (obeys_program _ stage.toPacks stage.code hμ) sim (enough.trans (stage.eval_mid ▸ Nat.le_add_right ..))
    (h.fits.bind fun _ _ => .pure) h.events

theorem reveals {B levels} (hB : Sees B levels) (level : packed a b j L ∈ levels) :
    Reveals (heard (hosted c) (packed a b j L) μ) t out B := by
  obtain ⟨K, sim, rounds⟩ := h.follows
  refine (hB.traced stage.toPacks stage.code hμ sim rounds (h.fits.bind fun _ _ => .pure) level).mono ?_
  rintro _ _ ⟨_ | o, ⟨l, last, rfl, idle, run⟩, rfl, whole⟩
  · exact (whole h.events rfl).elim
  · obtain ⟨y, shown, rfl⟩ := shown_map.1 run
    exact ⟨y, ⟨l, last, rfl, idle, shown⟩, rfl⟩

end Carried

/-! ## Words and their bits -/

private theorem length_fill (n : ℕ) (l : List Bool) : (fill n l).length = n := by simp [fill]

private theorem fill_append {n : ℕ} {l : List Bool} (h : l.length = n) (l' : List Bool) : fill n (l ++ l') = l :=
  List.ext_getElem (by simp [fill, h]) fun i _ hi => by simp [fill, List.getElem?_append_left hi, hi]

private theorem getLsbD_ext_outWords {R i p : ℕ} (hi : i < R) (hp : p < 64) (o : List Bool) :
    (ext (outWords R (BinaryTree.bits o)) i).getLsbD p = o.getD (64 * i + p) false := by
  have lt : 64 * i + p < 64 * R := by omega
  simp only [ext, hi, dite_true, outWords, outBits, getLsbD_wordsOfBits, hp, decide_true, Bool.true_and,
    BitVec.getLsbD_ofFnLE, lt, unbits_bits]

private theorem unpack_slice {R p q : ℕ} (h : p + q ≤ R) (o : List Bool) :
    unpack (readWords (ext (outWords R (BinaryTree.bits o))) p q) = fill (64 * q) (o.drop (64 * p)) := by
  refine List.ext_getElem ((length_unpack _).trans (by simp [fill, readWords])) fun i _ lt => ?_
  have hi : i / 64 < q := by simp [fill] at lt; omega
  have place : 64 * (p + i / 64) + i % 64 = 64 * p + i := by omega
  rw [← List.getD_eq_getElem _ false, getD_unpack, List.getD_eq_getElem _ _ (by simpa [readWords])]
  simp only [readWords, fill, List.getElem_map, List.getElem_range]
  rw [getLsbD_ext_outWords (by omega) (by omega), place]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]

section
variable {σ : Type} [Enc σ] {R u w : ℕ}

/-- A result that begins with a written state is the input of the next round. -/
private theorem start_slice (h : u ≤ R) {o : List Bool} {s : σ} (state : fill (64 * u) o = pad (64 * u) (enc s)) :
    start u (readWords (ext (outWords R (BinaryTree.bits o))) 0 u) = resume u s := by
  have slice : unpack (readWords (ext (outWords R (BinaryTree.bits o))) 0 u) = pad (64 * u) (enc s) :=
    (unpack_slice (by omega) o).trans state
  refine congrArg (ofUnary u ⫶ BinaryTree.bits ·) (List.ext_getElem (by simp [pad]) fun i _ hi => ?_)
  rw [← List.getD_eq_getElem _ false hi, ← slice, getD_unpack, List.getElem_ofFn, testBit_wordsNum]
  rfl

private theorem start_spell (h : u ≤ R) (o : σ × Option (List Bool)) :
    start u (readWords (ext (outWords R (BinaryTree.bits (spell u o)))) 0 u) = resume u o.1 :=
  start_slice h (fill_append (length_fill ..) _)

private theorem unpack_more (h : u + w + 1 ≤ R) (out : List Word) (o : σ × Option (List Bool)) :
    unpack (more u w out (ext (outWords R (BinaryTree.bits (spell u o))))) =
      unpack out ++ o.2.elim [] (fill (64 * w)) := by
  have rest : (spell u o).drop (64 * u) = fill 64 [o.2.isSome] ++ o.2.getD [] := List.drop_left' (length_fill ..)
  have block : (spell u o).drop (64 * (u + 1)) = o.2.getD [] := by
    rw [Nat.mul_succ, ← List.drop_drop, rest, List.drop_left' (length_fill ..)]
  have flag : (spell u o).getD (64 * u) false = o.2.isSome := by
    rw [List.getD_eq_getElem?_getD, ← List.head?_drop, rest]
    rfl
  rw [more, getLsbD_ext_outWords (by omega) (by decide), Nat.add_zero, flag]
  cases e : o.2 with
  | none => exact (List.append_nil _).symm
  | some l => exact List.flatMap_append.trans (congrArg _ ((unpack_slice (by omega) _).trans (by rw [block, e]; rfl)))

end

/-! ## The rounds: the law of the output, and what they show -/

section Rounds

variable {α β γ : Type} {R : ℕ} {g : Comp Θ₁ (Fin R → Word)} {t : Alg runSig α} {out : α → List Bool} {I : α → Prop}
  {k : (Fin R → Word) → Comp Θ₁ β} {B B' : ∀ _ : Stream, Behavior (Sight .empty) (List Bool)} {levels : Set ℕ}

/-- What follows the result `a` is worth at most `v a`. -/
private theorem Averages.bind (h : Averages g t out) (scope : g.Scoped 0) (sure : t.Sure runLaws.ans I) {f}
    {v : α → ℝ≥0∞} (next : ∀ a, I a → High (mute (k (outWords R (BinaryTree.bits (out a))))) f (v a)) :
    High (mute (g.bind k)) f (t.wp (runLaws.fn 0) 0 v) := by
  rw [mute_bind]
  refine (High.bind (scoped_mute scope) (h fun x => ⨅ (a) (_ : I a ∧ x = outWords R (BinaryTree.bits (out a))), v a)
    fun x y ψ => le_iInf₂ ?_).mono (wp_mono (runLaws.good 0) fun a ha => iInf₂_le a ⟨sure a ha, rfl⟩)
  rintro a ⟨ha, rfl⟩
  exact next a ha y ψ

/-- What follows the result `a` shows an execution of `r a`. -/
private theorem Reveals.bind (h : Reveals g t out B) (hB : Sees B levels) (scope : g.Scoped 0)
    (sure : t.Sure runLaws.ans I) {r : α → Alg runSig γ} {Q : β → γ → Prop}
    (next : ∀ a, I a → Traced ⊤ 0 (k (outWords R (BinaryTree.bits (out a))))
      fun l b => ∃ c, ((r a).Shown (display B')).loose l (some c) ∧ Q b c) :
    Traced ⊤ 0 (g.bind k) fun l b => ∃ c, (ShownThen t r B B').loose l (some c) ∧ Q b c := by
  refine .bind_of_shown scope h fun y =>
    (Traced.all fun a => .all fun ha : I a ∧ y = outWords R (BinaryTree.bits (out a)) => ha.2 ▸ next a ha.1).mono ?_
  rintro l b rest _ ⟨a, ⟨l₁, between, rfl, idle, one⟩, result⟩
  obtain ⟨c, two, related⟩ := rest a ⟨sure a (one.out hB.answers_display), result⟩
  obtain ⟨l₂, last, e, idle', two⟩ := two.prepend ((Display.absorbs_onMachine (S := runSig) B').shown _) idle
  exact ⟨c, ⟨l₁ ++ l₂, last, by rw [List.append_assoc, e, List.append_assoc], idle', l₁, a, l₂, one, two, rfl⟩, related⟩

variable {σ : Type} [Enc σ] {u w : ℕ} {turn : List Word → Comp Θ₁ (Fin R → Word)}
  {step : σ → Alg runSig (σ × Option (List Bool))} {I : σ → Prop} (scope : ∀ l, (turn l).Scoped 0)
  (room : u + w + 1 ≤ R) (keeps : ∀ s, I s → (step s).Sure runLaws.ans (I ·.1))
include scope room keeps

private theorem high_roundsM (mean : ∀ s l, I s → start u l = resume u s → Averages (turn l) (step s) (spell u))
    (f : List Bool → ℝ≥0∞) (n : ℕ) {s l} (hs : I s) (hl : start u l = resume u s) (out : List Word) :
    High (mute (roundsM u w turn n l out)) (fun x => f (unpack x))
      ((chain w step n s).wp (runLaws.fn 0) 0 fun r => f (unpack out ++ r)) := by
  induction n generalizing s l out with
  | zero => simpa [chain, roundsM] using High.done out fun x => f (unpack x)
  | succ n ih =>
    refine (mean s l hs hl).bind (scope l) (keeps s hs) fun o ho => ?_
    have rest :=
      ih ho (start_spell (R := R) (by omega) o) (more u w out (ext (outWords R (BinaryTree.bits (spell u o)))))
    simpa only [unpack_more room, wp_bind, wp_pure, List.append_assoc] using rest

private theorem traced_roundsM (hB : Sees B levels)
    (shown : ∀ s l, I s → start u l = resume u s → Reveals (turn l) (step s) (spell u) B) (n : ℕ) {s l} (hs : I s)
    (hl : start u l = resume u s) (out : List Word) : Traced ⊤ 0 (roundsM u w turn n l out) fun l x =>
      ∃ r, ((chain w step n s).Shown (display B)).loose l (some r) ∧ unpack x = unpack out ++ r := by
  induction n generalizing s l out with
  | zero => exact .done ⟨[], Behavior.to_loose ⟨rfl, by simp⟩, by simp⟩
  | succ n ih =>
    refine ((shown s l hs hl).bind hB (scope l) (keeps s hs) (B' := B) fun o ho => ?_).mono
      fun _ _ ⟨r, both, output⟩ => ⟨r, both.mono fun _ => .inr, output⟩
    refine (ih ho (start_spell (by omega) o) _).mono fun l x ⟨r, rest, output⟩ => ?_
    rw [unpack_more room, List.append_assoc] at output
    exact ⟨_, rest.mono fun _ h => shown_map.2 ⟨r, h, rfl⟩, output⟩

end Rounds

private theorem output_of_runs {Ω : Type} {Θ : QSig Ω Empty} {P : Prog Ω Empty} {ps : List ℕ} {input : List Word}
    {N T : ℕ} {c : Comp Θ (List Word)} (run : P.Runs Θ 0 0 (.start ps input) c fun x D κ =>
      (∀ v, (Asm.decode D).mem ((Asm.decode D).aregs 0 + v) = x.getD v 0) ∧ P.length + κ.steps ≤ N)
    (hT : N ≤ T) (m : ℕ) : P.output Θ ps 0 T input m = c.map fun x => word m (unpack x) := by
  refine Prog.Runs.output_eq hT (.map (run.mono fun x D _ ⟨output, steps⟩ =>
    ⟨.symm (BitVec.eq_of_getLsbD_eq fun i hi => ?_), steps⟩))
  have mem : D.mem (D.aregs 0 + i / 64) = x.getD (i / 64) 0 := output _
  rw [Store.result, getLsbD_readBits _ _ _ _ hi, mem, word, BitVec.getLsbD_ofFnLE, dite_eq_left hi, getD_unpack]

/-- Of the `N` steps, `4 Z + 5` are left for the numbers `ps`. -/
private theorem Performs.of_runs {P : Prog Empty Empty} {ps : List ℕ} {input : List Word} {N q Z : ℕ}
    {t : Alg runSig (List Bool)} {c : Comp noOracle (List Word)} (told : Informed ps Z) (room : 4 * Z + 5 ≤ N)
    (run : P.Runs noOracle 0 0 (.start ps input) c fun x D κ =>
      (∀ v, (Asm.decode D).mem ((Asm.decode D).aregs 0 + v) = x.getD v 0) ∧ P.length + κ.steps ≤ N - (4 * Z + 5))
    (fits : c.QubitsWithin q 0)
    (high : ∀ f : List Bool → ℝ≥0∞, High c (fun x => f (unpack x)) (t.wp (runLaws.fn 0) 0 f)) :
    Performs P ps input N q t := by
  have halts T (hT : N ≤ T) : Ceases .empty P ps T input := by
    have rel := run.rel_of_le ((N.sub_le _).trans hT)
    refine Tape.ceases_iff.2 ((rel.total run.total).of_path fun es a p => ?_)
    obtain ⟨_, -, -, steps⟩ := rel.path p
    have numbers := told.words_le
    rw [Tape.weight_empty]
    omega
  refine ⟨⟨Tape.qubitsWith_iff.2 (run.qubitsWithin fits), halts⟩, fun _ _ => id, fun T m hT f => ?_⟩
  rw [Tape.avg_output (halts T hT).timely fun r _ => f r, output_of_runs run ((N.sub_le _).trans hT),
    Tape.worth_map]
  exact high (fun l => f (word m l)) ..

/-! ## The time -/

/-- The work of a first run and of `r` rounds, without the factors for the texts. -/
abbrev work (a j a' j' r : ℕ) : ℕ := 2 ^ (19 * j) * (2 ^ a * (a + 1)) + (r + 1) * (2 ^ (19 * j') * (2 ^ a' * (a' + 1)))

/-- The numbers of the host have at most `n` digits: what it costs to handle addresses up to `T`. -/
private theorem addresses_le {a b j k a' b' j' u O r n U T : ℕ} (first : Packs a b j k) (rounds : Packs a' b' j' u)
    (fit : packed a b j k < 2 ^ n ∧ packed a' b' j' u < 2 ^ n ∧ r < 2 ^ n ∧ O < 2 ^ n) (digits : n ≤ U) (pos : 0 < U)
    (origin : O ≤ 2 * (U * 2 ^ j')) (hT : T = packed a b j k + (r + 1) * (packed a' b' j' u + 2 * O)) :
    (T + 1) * (1 + awt T) ≤ 30 * (U ^ 2 * work a j a' j' r) := by
  have short : awt T ≤ 2 * n := Prog.awt_le_of_lt (by
    have square : 2 ^ n ≤ 2 ^ n * 2 ^ n := Nat.le_mul_self _
    have : (r + 1) * (packed a' b' j' u + 2 * O) ≤ 2 ^ n * (3 * 2 ^ n) := Nat.mul_le_mul (by omega) (by omega)
    rw [pow_add, two_mul n, pow_add, show 2 ^ wordBits = 2 ^ 64 from rfl]
    nlinarith)
  have left : 2 ^ (19 * j) * (2 ^ a * (a + 1)) ≤ work a j a' j' r := Nat.le_add_right ..
  have right : (r + 1) * (2 ^ (19 * j') * (2 ^ a' * (a' + 1))) ≤ work a j a' j' r := Nat.le_add_left ..
  generalize work a j a' j' r = W at *
  have level : packed a b j k + 1 ≤ 2 * (U * W) := by logs [Nat.succ_le_of_lt first.packed_lt]
  have levels : (r + 1) * packed a' b' j' u ≤ 2 * (U * W) := by logs [rounds.packed_lt]
  have blocks : (r + 1) * O ≤ 2 * (U * W) := by logs
  have top : T + 1 ≤ 8 * (U * W) := by rw [hT, mul_add, mul_left_comm]; omega
  logs [1 + awt T ≤ 3 * U]

/-- The reading of the numbers, the addresses `F`, the first run `N₁` and the rounds `N₂`, whose calls cost `z`. -/
private theorem steps_le {U τ F N₁ N₂ z a j a' j' r : ℕ} (large : 2 ≤ U) (calls : z ≤ 4 * U)
    (addresses : F ≤ 30 * (U ^ 2 * work a j a' j' r)) (first : N₁ ≤ 2 ^ 300 * U * 2 ^ (19 * j) * (2 ^ a * (a + 1)))
    (round : N₂ ≤ 2 ^ 300 * τ * 2 ^ (19 * j') * (2 ^ a' * (a' + 1))) :
    2 ^ 450 * U ^ 22 + 2 ^ 20 * (U ^ 2 * F) + 100 * F + z * (N₁ + (r + 1) * N₂) + 3000 * U ≤
      2 ^ 500 * U ^ 22 * (τ + 1) * work a j a' j' r := by
  have left : 2 ^ (19 * j) * (2 ^ a * (a + 1)) ≤ work a j a' j' r := Nat.le_add_right ..
  have right : (r + 1) * (2 ^ (19 * j') * (2 ^ a' * (a' + 1))) ≤ work a j a' j' r := Nat.le_add_left ..
  generalize work a j a' j' r = W at *
  have pos : 0 < W := lt_of_lt_of_le (by positivity) left
  replace first : N₁ ≤ 2 ^ 300 * (U * (τ + 1) * W) := by logs
  replace round : (r + 1) * N₂ ≤ 2 ^ 300 * (U * (τ + 1) * W) := by logs [τ ≤ τ + 1]
  clear left right
  generalize (r + 1) * N₂ = N at *
  logs

/-! ## The program -/

/-- The qubits of a run at a level. -/
theorem qubitsWithin_heard {c : BinaryTree} {a b j L q : ℕ} (h : Packs a b j L)
    (hq : 2 ^ 101 * ((2 ^ j) ^ 6 * 2 ^ b) ≤ q) (μ) :
    (heard c (packed a b j L) μ).QubitsWithin q 0 := by
  have cells := Device.ancillas_handler (D := noting) h
  exact (Device.qubitsWithin_den cells μ).mono (Nat.cast_le.2 (by omega))

namespace Source₂

variable (s : Source₂)

private theorem scoped_turn (Λ l) : (s.turn Λ l).Scoped 0 := by
  unfold turn
  cases s.quiet
  exacts [Device.scoped_den (D := noting) _, Device.scoped_den (D := idleNoting) _]

private theorem runs_guest {a b j L : ℕ} (h : Packs a b j L) :
    ∃ N ≤ 2 ^ 300 * textSize (hosted s.round) * 2 ^ (19 * j) * (2 ^ a * (a + 1)), s.guest.length ≤ N ∧
      ∀ l, s.guest.Runs Θ₁ 0 0 (.start [packed a b j L] l) (s.turn (packed a b j L) l) fun x D κ =>
        x = D.words _ ∧ κ.steps ≤ N := by
  unfold guest turn
  cases s.quiet <;> simp only [Bool.cond_false, Bool.cond_true]
  · exact ⟨_, time_le noting _ h, (runs_program _ _ _ []).1, fun l => (runs_program noting _ _ l).2⟩
  · exact ⟨_, time_le idleNoting _ h, (runs_program _ _ _ []).1, fun l => (runs_program idleNoting _ _ l).2⟩

variable {ps : List ℕ} {given input : List Word} {k x n a b j a' b' j' u w r : ℕ} (told : Spans s.level x ps input k)
  (handed : Handed s.front x ps given input k)
  (numbers : Announces s.first s.a k input n (layout (packed a b j k) (packed a' b' j' u) k u w r))
  (first : Stage s.code a b j k) (rounds : Packs a' b' j' u) (state : u ≤ 2 ^ j) (block : u + 1 + w < 2 ^ j')
include told handed numbers first rounds state block

private theorem runs_prog :
    (s.numbers ;; later (noting.program (hosted s.code)).prog s.guest).Runs Θ₁ 0 ⊤ 0 (.start ps given)
        ((heard (hosted s.code) (packed a b j k) (Prog.memOf ((List.range k).map (input.getD · 0)))).bind
          fun y => roundsM u w (s.turn (packed a' b' j' u)) r (readWords (ext y) 0 u) [])
      fun y D m => (∀ v, D.mem (D.aregs 0 + v) = y.getD v 0) ∧
        (s.numbers ;; later (noting.program (hosted s.code)).prog s.guest).overhead + m + (4 * (k + x) + 5) ≤
          s.cost x k * work a j a' j' r := by
  obtain ⟨O, hO⟩ : ∃ O, O = k + u + (u + w + 1) + 1 := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T, T = packed a b j k + (r + 1) * (packed a' b' j' u + 2 * O) := ⟨_, rfl⟩
  obtain ⟨size_le, level_le, rounds_le⟩ := s.le_unit x k
  have digits := numbers.digits.trans rounds_le
  have origin : O < 2 ^ n := numbers.fit _ (by simp [layout, hO])
  have addresses := addresses_le first.toPacks rounds ⟨numbers.fit _ (by simp [layout]),
    numbers.fit _ (by simp [layout]), numbers.fit _ (by simp [layout]), origin⟩ digits (by omega)
    (by nlinarith [j'.two_pow_pos]) hT
  obtain ⟨length₁, run₁⟩ := runs_program noting (hosted s.code) (packed a b j k) ((List.range k).map (input.getD · 0))
  obtain ⟨N₂, time₂, length₂, run₂⟩ := s.runs_guest rounds
  obtain ⟨-, -, words₂, -⟩ := rounds.eval
  have text := (overhead_seq_le s.numbers _).trans (Nat.add_le_add_left
    (overhead_later (noting.program (hosted s.code)).prog s.guest) _)
  have small : ∀ y ∈ layout (packed a b j k) (packed a' b' j' u) k u w r, y ≤ T := by
    simp only [layout, List.forall_mem_cons, hT, add_mul r, mul_add r]
    have : r ≤ r * (2 * O) := Nat.le_mul_of_pos_right _ (by omega)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, nofun⟩ <;> omega
  refine .seq_pure ((Source.runs_numbers told handed numbers small).mono fun _ E m ⟨⟨regs, mem⟩, steps⟩ => ?_)
  refine (runs_later told.len regs mem run₁ run₂ (first.eval_mid ▸ le_add_right state) (by omega) hO hT.ge).mono
    fun _ _ _ ⟨output, steps'⟩ => ⟨output, ?_⟩
  have code_le : textSize (hosted s.code) ≤ s.unit x k := le_trans (by unfold Source.size; omega) size_le
  refine le_trans ?_ (steps_le (z := 4) (by omega) (by omega) addresses
    ((time_le noting (hosted s.code) first.toPacks).trans (by gcongr)) time₂)
  generalize 2 ^ 450 * _ = reading at steps ⊢
  rw [add_mul r]
  omega

variable {σ : Type} [Enc σ] {E : ℕ} {t : Alg runSig σ} {step : σ → Alg runSig (σ × Option (List Bool))} {I : σ → Prop}
  (carried : Carried s.code (start k input) t (fun y => (enc y).prefixCode) E a b j) (begins : t.Sure runLaws.ans I)
  (keeps : ∀ y, I y → (step y).Sure runLaws.ans (I ·.1))
include carried begins keeps

/-- A first run of `t`, then `r` rounds of `step`; `I` holds of the states. -/
theorem performs {N q : ℕ}
    (mean : ∀ y l, I y → start u l = resume u y → Averages (s.turn (packed a' b' j' u) l) (step y) (spell u))
    (hN : s.cost x k * work a j a' j' r ≤ N) (hq : 2 ^ 101 * ((2 ^ j) ^ 6 * 2 ^ b) ≤ q)
    (fits : ∀ l, (s.turn (packed a' b' j' u) l).QubitsWithin q 0) :
    Performs s.prog ps given N q (t.bind (chain w step r)) := by
  have result : u ≤ mid.eval (packed a b j k) := first.eval_mid ▸ le_add_right state
  obtain ⟨-, -, result', -⟩ := rounds.eval
  have code := s.runs_prog told handed numbers first rounds state block
  have room : 4 * (k + x) + 5 ≤ N :=
    have ⟨_, _, _, _, steps⟩ := code.exists_post
    (le_of_add_le_right steps).trans hN
  have run := runs_silence (runs_assemble (N := N - (4 * (k + x) + 5)) (Asm.decode_start told.four given)
    (code.mono fun _ _ _ ⟨output, steps⟩ => ⟨output, Nat.le_sub_of_add_le (steps.trans hN)⟩))
  rw [← length_silence] at run
  have scope {c Λ μ} : (heard c Λ μ).Scoped 0 := Device.scoped_den (D := noting) _
  refine .of_runs told.informed room run (qubitsWithin_mute ?_) fun f => ?_
  · exact scope.qubitsWithin_bind (qubitsWithin_heard first.toPacks hq _) fun _ =>
      qubitsWithin_roundsM (s.scoped_turn _) fits ..
  · refine (carried.averages first fun v hv => by simp [Prog.memOf, hv]).bind scope begins fun y hy => ?_
    exact high_roundsM (s.scoped_turn _) (by omega) keeps mean f r hy (start_slice result rfl) []

/-- The program executes `t` and the rounds. -/
theorem enacted {O : ℕ} {levels levels' : Set ℕ} (level : packed a b j k ∈ levels) (shown : ∀ B, Sees B levels' →
      ∀ y l, I y → start u l = resume u y → Reveals (s.turn (packed a' b' j' u) l) (step y) (spell u) B) :
    EnactedThen s.prog ps given O t (chain w step r) levels levels' := fun B B' hB hB' m _ => by
  have run := runs_assemble (Asm.decode_start told.four given)
    ((s.runs_prog told handed numbers first rounds state block).mono fun _ _ _ h => ⟨h.1, le_of_add_le_left h.2⟩)
  have result : u ≤ mid.eval (packed a b j k) := first.eval_mid ▸ le_add_right state
  obtain ⟨-, -, result', -⟩ := rounds.eval
  refine Traced.executes (.map (.mono ((carried.reveals first (fun v hv => by simp [Prog.memOf, hv]) hB level).bind
    hB (Device.scoped_den (D := noting) _) begins (B' := B') (r := chain w step r) (Q := fun x y => unpack x = y)
      fun y hy => ?_) ?_)) fun T hT => output_of_runs run hT m
  · exact traced_roundsM (s.scoped_turn _) (by omega) keeps hB' (shown B' hB') r hy (start_slice result rfl) []
  · rintro l x ⟨r, ⟨l', last, e, idle, whole⟩, rfl⟩
    exact ⟨l', last, _, e, idle, whole, rfl⟩

end Source₂

end QL.Long
