/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.Play.Sweep
import Crypto.Asm.MacroSound

/-! # A classical program lays out the input of a quantum program that is told two numbers

The host is told the number `ℓ` of words of its input. The classical program writes `ℓ + 1` times a power of `log ℓ`
words, which end with the two numbers in unary. The steps of the host and of the two programs add. A program that makes
rounds need not halt; it is not called, but goes on in the frame of the host. -/

public section

namespace QL.Play

open Crypto Crypto.Asm Asm.Code Asm.Code.Reaches Machine Par Long Crypto.Comp ITree Common Tape
open Prog (Store awt)

/-- The power `(a + 2) ^ e` of the parameter number `i`. -/
@[expose] def power (i : Fin 4) (e : ℕ) : Par := ((par i).add (lit 2)).pow (num e)

/-- The number `(ℓ + 1) (log (ℓ + 1) + 2) ^ d` of words that the classical program writes goes to register 8. -/
@[expose] def ration (d : ℕ) : Asm.Code Empty Empty := atom (.acopy 2 (.reg 1)) ;; measure [power 3 d, lit 0]

/-- The number `κ` is read off the end. The registers 2, 3, 4 get the beginning, the end and the length of what is left,
and register 5 gets `(κ + 2) ^ e`. -/
@[expose] def frame (e : ℕ) : Asm.Code Empty Empty :=
  atom (.acopy 2 (.reg 8)) ;; atom (.acopy 5 (.reg 2)) ;; plus 5 2 ;; untally 1 ;; atom (.acopy 3 (.reg 5)) ;;
    atom (.acopy 4 (.reg 5)) ;; (Macro.subA 4 (.reg 2) 0 32).body ;; codes [power 0 e] 5

/-- The two calls, and the pointer to the result. -/
@[expose] def unpackingCode (d e : ℕ) (W A : Prog Empty Empty) : Asm.Code Empty Empty :=
  (ration d).lift ;; callClosed W ⟨.reg 8, .reg 8, .lit 0, .reg 8⟩ (.lit 0) ;; (frame e).lift ;;
    callClosed A ⟨.reg 4, .reg 5, .lit 0, .reg 4⟩ (.reg 2) ;; atom (.acopy 0 (.reg 3))

/-- `W` lays out the input of `A`, which is told two numbers `κ`, `s` and writes `(κ + 2) ^ e` words. -/
@[expose] def unpacking (d e : ℕ) (W A : Prog Empty Empty) : Prog Empty Empty :=
  (unpackingCode d e W (countingBoth A)).assemble

/-- The numbers `κ` and `s` are read off the end and go to the registers 1 and 2; what is left is moved to the front of
the memory. -/
@[expose] def retrieve : Asm.Code Empty Empty :=
  atom (.acopy 5 (.reg 8)) ;; plus 5 8 ;; untally 1 ;; untally 1 ;; untally 2 ;; atom (.acopy 26 (.reg 8)) ;;
    atom (.aset 28 (.lit 0)) ;; moveWords skip 0 26 28 5 ;; atom (.aset 3 (.lit 0))

/-- `W` lays out the input of a program that makes rounds and goes on from here. -/
@[expose] def relaying (d : ℕ) (W : Prog Empty Empty) : Asm.Code (Adjoin Empty) Empty :=
  (ration d).lift ;; callClosed W ⟨.reg 8, .reg 8, .lit 0, .reg 8⟩ (.lit 0) ;; retrieve.lift

variable {C : Store} {d e ℓ R κ s T X : ℕ} {input l : List Word}

private theorem values_power {ρ : Fin 4 → ℕ} {i : Fin 4} {a : ℕ} (h : ρ i = a) (small : 2 * (a + 2) ^ e + a + 2 ≤ T) :
    (power i e).eval ρ = (a + 2) ^ e ∧ (power i e).Below ρ T := by
  have exponent : e < (a + 2) ^ e := Nat.lt_pow_self (by omega)
  simp [power, Par.eval, Par.Below, h, below_num (show e ≤ T by omega) (by omega)]
  omega

private theorem size_power (i : Fin 4) (e : ℕ) : (power i e).size ≤ 4 * e + 5 := by
  have digits : e.size ≤ e := Nat.size_le.2 e.lt_two_pow_self
  simp only [power, Par.size, Par.size_num]
  omega

private theorem reaches_ration (words : R = (ℓ + 1) * ((ℓ + 1).log2 + 2) ^ d)
    (small : 2 * ((ℓ + 1).log2 + 2) ^ d + (ℓ + 1).log2 + 2 ≤ T) (hX : R ≤ X) :
    Reaches (inMemory ∅ 0) (ration d) (.start [ℓ] input) fun D m =>
      D.aregs 8 = R ∧ m ≤ (4 * d + 6) * (40 * (T + 1) ^ 3) + 80 * (X + 1 + awt X) := by
  have told : (Store.start [ℓ] input).aregs 1 = ℓ := aregs_start [ℓ] input 0
  have short : ℓ + 1 ≤ X := le_trans (words ▸ Nat.le_mul_of_pos_right _ (by positivity)) hX
  refine atom_seq (by simp) ((reaches_measure (X := X) (T := T) (κ := ℓ) (s := ℓ) (u := 0) (V := 0)
    ⟨by simp [told], by simp [told], by simp [Store.start, writeAt]⟩
    (fun ρ _ _ log => .cons (values_power log small) (.cons ⟨rfl, by simp [Par.Below]⟩ .nil)) (by positivity)
    (words ▸ hX)).use (by write_set) fun D m ⟨_, product, steps⟩ _ => ⟨words ▸ product, ?_⟩)
  have text : ((power 3 d).size + 1) * (40 * (T + 1) ^ 3) ≤ (4 * d + 6) * (40 * (T + 1) ^ 3) :=
    Nat.mul_le_mul_right _ (Nat.succ_le_succ (size_power 3 d))
  have address : awt ℓ ≤ awt X := Prog.awt_mono (by omega)
  simp [told, Par.size] at steps ⊢
  omega

private theorem reaches_frame {low : List Word} (words : C.aregs 8 = R) (len : low.length = R ∧ l.length + κ + 1 = R)
    (mem : ∀ v, C.mem v = (notched (low ++ l) κ).getD v 0) (small : 2 * (κ + 2) ^ e + κ + 2 ≤ T) (hX : 2 * R ≤ X) :
    Reaches free (frame e) C fun D m =>
      (D.aregs 2 = R ∧ D.aregs 3 = R + l.length ∧ D.aregs 4 = l.length ∧ D.aregs 5 = (κ + 2) ^ e) ∧
        readWords D.mem R l.length = l ∧ m ≤ (4 * e + 5) * (40 * (T + 1) ^ 3) + 40 * (X + 1 + awt X) := by
  have address : awt R ≤ awt X ∧ awt (R + l.length) ≤ awt X := ⟨Prog.awt_mono (by omega), Prog.awt_mono (by omega)⟩
  refine atom_seq trivial (atom_seq trivial (seq ((reaches_plus (v := R) (y := R) (by simp [words])
    (by simp [words])).use le_free fun D₁ m₁ ⟨last, steps₁⟩ same₁ => ?_)))
  refine seq ((reaches_untally (l := low ++ l) (n := κ) (by simp [last]; omega)
    fun v => (same₁.mem v (by simp)).trans (mem v)).use le_free fun D₂ m₂ ⟨count, stop, left, steps₂⟩ same₂ => ?_)
  have base : D₂.aregs 2 = R := by simpa [words] using (same₂.aregs 2 (by simp)).trans (same₁.aregs 2 (by simp))
  rw [List.length_append, len.1] at stop
  refine atom_seq trivial (atom_seq trivial (seq ((Macro.reaches_subA (T := R) (N := R) (A := R + l.length) (B := R)
    (by decide) (by simp; omega) (by simp [stop]) (by simp [base]) (.inl le_rfl) le_rfl).use le_free
      fun D₃ m₃ ⟨difference, steps₃⟩ same₃ => ?_)))
  have counted : D₃.aregs 1 = κ := by simpa [count] using same₃.aregs 1 (by simp)
  refine (reaches_codes le_rfl (fun _ => rfl) (.cons (values_power (i := 0) counted small) .nil)).use le_free
    fun D₄ m₄ ⟨result, steps₄⟩ same₄ => ⟨⟨?_, ?_, ?_, result 0 (by simp)⟩, ?_, ?_⟩
  · simpa [base] using (same₄.aregs 2 (by simp)).trans (same₃.aregs 2 (by simp))
  · simpa [stop] using (same₄.aregs 3 (by simp)).trans (same₃.aregs 3 (by simp))
  · simpa [difference] using same₄.aregs 4 (by simp)
  · refine List.ext_getElem (by simp [readWords]) fun v _ hv => ?_
    have held := ((same₄.mem (R + v) id).trans (same₃.mem _ (by simp))).trans (left (R + v))
    simpa [readWords, ← len.1, hv] using held
  · have text := Nat.mul_le_mul_right (40 * (T + 1) ^ 3) (size_power 0 e)
    simp only [Macro.cost, Macro.addSteps] at steps₃
    simp [words, stop] at steps₄ ⊢
    omega

private theorem reaches_retrieve {low : List Word} (words : C.aregs 8 = R)
    (len : low.length = R ∧ l.length + s + 2 * κ + 3 = R)
    (mem : ∀ v, C.mem v = (notched (notched (notched (low ++ l) s) κ) κ).getD v 0) (hX : R ≤ X) :
    Reaches free retrieve C fun D m => Ready κ s l.length l 0 D ∧ m ≤ 40 * (X + 1 + awt X) := by
  have address : awt R ≤ awt X := Prog.awt_mono hX
  refine atom_seq trivial (seq ((reaches_plus (v := R) (y := R) (by simp [words]) (by simp [words])).use le_free
    fun D₁ m₁ ⟨last, steps₁⟩ same₁ => ?_))
  refine seq ((reaches_untally (n := κ) (by simp [last]; omega)
    fun v => (same₁.mem v (by simp)).trans (mem v)).use le_free fun D₂ m₂ ⟨_, stop₂, mem₂, steps₂⟩ same₂ => ?_)
  refine seq ((reaches_untally (n := κ) (by simp [stop₂]; omega) mem₂).use le_free
    fun D₃ m₃ ⟨first, stop₃, mem₃, steps₃⟩ same₃ => ?_)
  refine seq ((reaches_untally (n := s) (by simp [stop₃]; omega) mem₃).use le_free
    fun D₄ m₄ ⟨second, stop, left, steps₄⟩ same₄ => ?_)
  have base : D₄.aregs 8 = R := by
    simpa [words] using (same₄.aregs 8 (by simp)).trans ((same₃.aregs 8 (by simp)).trans
      ((same₂.aregs 8 (by simp)).trans (same₁.aregs 8 (by simp))))
  replace first : D₄.aregs 1 = κ := (same₄.aregs 1 (by simp)).trans first
  refine atom_seq trivial (atom_seq trivial (seq ((reaches_copyWords (s := R) (d := 0) (n := l.length)
    (by simp [base]) (by simp) (by simp [stop, len.1]) (.inl (Nat.zero_le _))).use le_free
      fun D₅ m₅ ⟨_, moved, steps₅⟩ same₅ => .atom trivial ⟨⟨?_, ?_, by simp, fun v hv => ?_⟩, ?_⟩)))
  · simpa [first] using same₅.aregs 1 (by simp)
  · simpa [second] using same₅.aregs 2 (by simp)
  · simpa [moved, writeAt, readWords, hv, ← len.1] using left (R + v)
  · simp [words, base]
    omega

open Crypto.Lang in
private theorem overhead_ration {Ω : Type} : ((ration d).lift : Asm.Code Ω Empty).overhead ≤
    10 + (10 + (10 + (300 + (((power 3 d).size + 1) * 100 + 300)))) := by
  iterate 4 refine (overhead_seq_le ..).trans (Nat.add_le_add (of_decide_eq_true (by kernel_rfl)) ?_)
  exact (overhead_seq_le ..).trans (Nat.add_le_add (overhead_codes ..) (of_decide_eq_true (by kernel_rfl)))

open Crypto.Lang in
private theorem overhead_relaying (W : Prog Empty Empty) :
    (relaying d W).overhead ≤ (4 * d + 6) * 100 + 1500 + W.length := by
  have call : (callClosed .nil ⟨.reg 8, .reg 8, .lit 0, .reg 8⟩ (.lit 0) : Asm.Code (Adjoin Empty) Empty).overhead ≤
      50 := of_decide_eq_true (by kernel_rfl)
  have last : (retrieve.lift : Asm.Code (Adjoin Empty) Empty).overhead ≤ 500 := of_decide_eq_true (by kernel_rfl)
  have size := size_power 3 d
  grw [relaying, overhead_seq_le, overhead_seq_le, overhead_host W, overhead_ration, call, last]
  omega

open Crypto.Lang in
private theorem overhead_unpackingCode (W A : Prog Empty Empty) :
    (unpackingCode d e W A).overhead ≤ (4 * (d + e) + 11) * 100 + 1500 + W.length + A.length := by
  have framed : ((frame e).lift : Asm.Code Empty Empty).overhead ≤
      10 + (10 + (100 + (100 + (10 + (10 + (100 + (power 0 e).size * 100)))))) := by
    iterate 7 refine (overhead_seq_le ..).trans (Nat.add_le_add (of_decide_eq_true (by kernel_rfl)) ?_)
    exact overhead_codes ..
  have first : (callClosed .nil ⟨.reg 8, .reg 8, .lit 0, .reg 8⟩ (.lit 0) : Asm.Code Empty Empty).overhead ≤ 50 :=
    of_decide_eq_true (by kernel_rfl)
  have second : (callClosed .nil ⟨.reg 4, .reg 5, .lit 0, .reg 4⟩ (.reg 2) : Asm.Code Empty Empty).overhead ≤ 50 :=
    of_decide_eq_true (by kernel_rfl)
  have pointer : (atom (.acopy 0 (.reg 3)) : Asm.Code Empty Empty).overhead ≤ 50 := of_decide_eq_true (by kernel_rfl)
  have sizes := And.intro (size_power 3 d) (size_power 0 e)
  grw [unpackingCode, overhead_seq_le, overhead_seq_le, overhead_seq_le, overhead_seq_le, overhead_host W,
    overhead_host A, overhead_ration, framed, first, second, pointer]
  omega

/-- The words are written behind the input, which is filled up with zeros. -/
private theorem writeAt_memOf (short : input.length ≤ R) (v : ℕ) :
    writeAt (Prog.memOf input) R l v = (copied R input ++ l).getD v 0 := by
  have filled : Prog.memOf input = writeAt (fun _ => 0) 0 (copied R input) :=
    funext fun v => (getD_append_copied [] short v).symm
  have joined := writeAt_append (fun _ => (0 : Word)) 0 (copied R input) l
  rw [List.length_map, List.length_range, Nat.zero_add, ← filled] at joined
  exact congrFun joined v

variable {W A : Prog Empty Empty} {l' : List Word} {N₀ N : ℕ}

/-- As a guest, the program counts the two numbers and makes the run of `A`. -/
private theorem runs_counted (same : ∀ v, l.getD v 0 = l'.getD v 0) (halts : HaltsOn A [κ, s] l' N) :
    let words := notched (notched l s) κ
    (countingBoth A).Runs noOracle 0 0 (Store.start [words.length] words).forget
      (A.tree noOracle 0 0 (.start [κ, s] l') N)
      fun r E k => E.forget = r.1.forget ∧ A.length + k.steps ≤ 8 * κ + 6 * s + 14 + N := by
  intro words
  have timely := haltsOn_iff.1 halts
  have counted := runs_countingBoth (input := l)
    ((congrArg (A.Runs noOracle 0 0 · _ _) (Expand.start_of_getD same _)).mpr (Prog.runs_tree timely.total))
  rw [show words.length = l.length + s + 1 + κ + 1 by simp [words]; omega]
  refine counted.forget.of_path ?_
  rintro _ r _ k path ⟨_, _, ⟨_, _, rfl, store, steps⟩, rfl, equal⟩
  have time := timely.path path
  dsimp only at time
  exact ⟨k, le_rfl, store, by omega⟩

/-- The number of words is computed and `W` writes the words `w`; then `c` is run. -/
private theorem runs_laying {Ω α : Type} {Θ : QSig Ω Empty} {c : Asm.Code Ω Empty} {t : Comp Θ α} {w : List Word}
    {Q : α → Store → ℕ → Prop} (words : R = (ℓ + 1) * ((ℓ + 1).log2 + 2) ^ d) (len : input.length = ℓ)
    (small : 2 * ((ℓ + 1).log2 + 2) ^ d + (ℓ + 1).log2 + 2 ≤ T) (hX : 2 * R ≤ X)
    (hW : W.Runs noOracle 0 0 (Store.start [R] input).forget (.done ()) fun _ D k =>
      readWords D.mem (D.aregs 0) R = w ∧ W.length + k.steps ≤ N₀)
    (rest : ∀ D : Store, D.aregs 8 = R → (∀ v, D.mem v = (copied R input ++ w).getD v 0) →
      ∀ k, 2 * W.length + k ≤ 2 * N₀ + (4 * d + 6) * (40 * (T + 1) ^ 3) + 100 * (X + 1 + awt X) →
        c.Runs Θ 0 ⊤ 0 D t fun a E m => Q a E (k + m)) :
    ((ration d).lift ;; callClosed W ⟨.reg 8, .reg 8, .lit 0, .reg 8⟩ (.lit 0) ;; c).Runs Θ 0 ⊤ 0
      (.start [ℓ] input) t Q := by
  have short : input.length ≤ R := len.trans_le ((Nat.le_succ _).trans
    (words ▸ Nat.le_mul_of_pos_right _ (by positivity)))
  obtain ⟨D₁, m₁, rationed, width, steps₁⟩ := reaches_ration (input := input) (X := X) words small (by omega)
  have mem₁ : D₁.mem = Prog.memOf input := funext fun v => rationed.agree.mem v id
  have padded : D₁.guest 0 R R = (Store.start [R] input).forget := by
    refine congrArg Store.forget (Expand.start_of_getD (fun v => ?_) [R])
    simpa [mem₁, readWords, Prog.memOf] using getD_append_copied [] short v
  have first := runs_closed_le (Θ := Θ) (p := 0) (w := 0) (M := ⊤) (C := D₁) (v := 0) (k := 0) (T := X)
    (fr := ⟨.reg 8, .reg 8, .lit 0, .reg 8⟩) (b := .lit 0) ⟨rfl, width, width, rfl, width⟩ (padded ▸ hW) (by omega)
  rw [nameless_done, fresh_zero] at first
  refine .seq_pure (rationed.runs le_top (.seq_pure (first.mono ?_)))
  rintro _ _ _ ⟨G, k₁, ⟨laid, time₁⟩, rfl, cost⟩
  rw [laid, Nat.zero_add]
  refine (rest (D₁.write R w) width (fun v => (congrArg (writeAt · R _ v) mem₁).trans (writeAt_memOf short v))
    (m₁ + _) (by omega)).mono fun a E _ h => (congrArg (Q a E) (Nat.add_assoc ..)).mp h

/-- The registers and the memory are ready for the rounds on the words `l'`, which `W` writes, filled up with zeros. -/
theorem runs_relaying {B : ℕ} (words : R = (ℓ + 1) * ((ℓ + 1).log2 + 2) ^ d)
    (len : input.length = ℓ ∧ l.length + s + 2 * κ + 3 = R) (same : ∀ v, l.getD v 0 = l'.getD v 0) (le : B ≤ l.length)
    (small : 2 * ((ℓ + 1).log2 + 2) ^ d + (ℓ + 1).log2 + 2 ≤ T) (hX : 2 * R ≤ X)
    (hW : W.Runs noOracle 0 0 (Store.start [R] input).forget (.done ()) fun _ D k =>
      readWords D.mem (D.aregs 0) R = notched (notched (notched l s) κ) κ ∧ W.length + k.steps ≤ N₀) :
    (relaying d W).Runs Θ₁ 0 ⊤ 0 (.start [ℓ] input) (.done ()) fun _ D k => Ready κ s B l' 0 D ∧
      (relaying d W).overhead + ([ℓ].map Prog.wt).sum + k ≤
        2 * N₀ + (4 * d + 6) * (140 * (T + 1) ^ 3) + 2000 * (X + 1) := by
  refine runs_laying words len.1 small hX hW fun D width mem k steps => ?_
  obtain ⟨E, m, retrieved, ready, more⟩ := reaches_retrieve (X := X) (low := copied R input) width ⟨by simp, len.2⟩
    (fun v => (mem v).trans (by simp only [notched, List.append_assoc])) (by omega)
  refine retrieved.runs le_top
    ⟨{ ready with mem v hv := (ready.mem v (hv.trans_le le)).trans (same v) }, ?_⟩
  have short : ℓ + 1 ≤ R := words ▸ Nat.le_mul_of_pos_right _ (by positivity)
  have told : ([ℓ].map Prog.wt).sum ≤ 4 * (X + 1) := (Informed.single (by omega)).words_le
  have address := Prog.awt_le_self X
  have text := overhead_relaying (d := d) W
  have cube : (4 * d + 6) * 100 ≤ (4 * d + 6) * (100 * (T + 1) ^ 3) :=
    Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (Nat.pow_pos T.succ_pos))
  simp only [mul_left_comm (4 * d + 6)] at *
  omega

variable (words : R = (ℓ + 1) * ((ℓ + 1).log2 + 2) ^ d) (len : input.length = ℓ ∧ l.length + s + 2 * κ + 3 = R)
  (same : ∀ v, l.getD v 0 = l'.getD v 0)
  (small : 2 * ((ℓ + 1).log2 + 2) ^ d + (ℓ + 1).log2 + 2 ≤ T ∧ 2 * (κ + 2) ^ e + κ + 2 ≤ T)
  (hX : 2 * R + (κ + 2) ^ e ≤ X)
  (hW : W.Runs noOracle 0 0 (Store.start [R] input).forget (.done ()) fun _ D k =>
    readWords D.mem (D.aregs 0) R = notched (notched (notched l s) κ) κ ∧ W.length + k.steps ≤ N₀)
include words len same small hX hW

private theorem runs_unpackingCode (halts : HaltsOn A [κ, s] l' N) :
    (unpackingCode d e W (countingBoth A)).Runs noOracle 0 ⊤ 0 (.start [ℓ] input)
      (A.output noOracle [κ, s] 0 N l' (64 * (κ + 2) ^ e)) fun y D k => y = D.result _ ∧ 2 * (W.length + A.length) + k ≤
        2 * (N₀ + N) + (4 * (d + e) + 11) * (40 * (T + 1) ^ 3) + 200 * (X + 1 + awt X) := by
  refine runs_laying (X := X) words len.1 small.1 (by omega) hW fun D₁ width mem k₁ steps₁ => ?_
  have guest := runs_counted same halts
  have left : (notched (notched l s) κ).length = l.length + s + 1 + κ + 1 := by simp; omega
  generalize notched (notched l s) κ = rest at guest left mem
  obtain ⟨D₂, m₂, framed, ⟨base, pointer, long, out⟩, held, steps₂⟩ := reaches_frame (X := X) (l := rest) (κ := κ)
    (low := copied R input) width ⟨by simp, by omega⟩ (fun v => (mem v).trans (by rw [← List.append_assoc])) small.2
    (by omega)
  have second := runs_closed_le (Θ := noOracle) (p := 0) (w := 0) (M := ⊤) (k := 0) (T := X)
    (fr := ⟨.reg 4, .reg 5, .lit 0, .reg 4⟩) (b := .reg 2) ⟨base, long, out, rfl, long⟩
    (by rwa [Store.guest, held]) (by omega)
  rw [nameless_self, fresh_zero] at second
  refine .seq_pure (framed.runs le_top (.congr (.map (f := fun r : Store × Cost => r.1.result _)
    (.seq_done (second.mono ?_))) (by simp [Prog.output])))
  rintro r _ _ ⟨E, k₂, ⟨store, time₂⟩, rfl, cost₂⟩
  refine .atom trivial ⟨result_pointed store pointer, ?_⟩
  have address : awt (R + rest.length) ≤ awt X := Prog.awt_mono (by omega)
  rw [show 4 * (d + e) + 11 = 4 * d + 6 + (4 * e + 5) by omega, Nat.add_mul]
  simp only [Atom.steps, Operand.eval_reg, Store.write, pointer]
  omega

/-- The outputs and the qubits are those of `A` on the words `l'`, which `W` writes, filled up with zeros. -/
theorem within_unpacking {q : ℝ} {Φ : ((BitVec (64 * (κ + 2) ^ e) → Prop) → ℝ) → Prop} (hA : Within A [κ, s] l' N q Φ) :
    Within (unpacking d e W A) [ℓ] input
      (2 * (N₀ + N) + (4 * (d + e) + 11) * (140 * (T + 1) ^ 3) + 2000 * (X + 1) : ℕ) q Φ := by
  obtain ⟨qubits, N', time, halts, law⟩ := hA
  have short : ℓ + 1 ≤ R := words ▸ Nat.le_mul_of_pos_right _ (by positivity)
  have told : ([ℓ].map Prog.wt).sum ≤ 4 * (X + 1) := (Informed.single (by omega)).words_le
  have address := Prog.awt_le_self X
  have text := overhead_unpackingCode (d := d) (e := e) W (countingBoth A)
  have cube : (4 * (d + e) + 11) * 100 ≤ (4 * (d + e) + 11) * (100 * (T + 1) ^ 3) :=
    Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (Nat.pow_pos T.succ_pos))
  have later : N' ≤ N := Nat.cast_le.1 time
  have run := runs_unpackingCode words len same small hX hW halts
  rw [length_countingBoth] at text
  simp only [mul_left_comm (4 * (d + e) + 11)] at *
  generalize total : 2 * (N₀ + N) + _ + _ = M
  exact within_of_last told (runs_assemble (Q := fun y D => y = D.result _) (N := M - 4 * (X + 1))
    (decode_start (by simp) _) (run.mono fun _ _ k ⟨result, steps⟩ => ⟨result, by omega⟩)) (by omega) qubits halts law
    le_rfl

end QL.Play
