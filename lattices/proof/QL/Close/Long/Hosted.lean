/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Run.Long.Paced.Calls
public import QL.Close.Long.Basic
import QL.Run.Long.Rules.Texts
import QL.Run.Long.Rules.Trees
import Crypto.Machine.Sober
import QL.Data.Basic.Prefix
public import QL.Text.Alg.Loops.Counter

/-! # Closings for families: given programs as guests, short inputs, bounds up to a polynomial -/

public section

open scoped ENNReal

namespace QL

open Alg Tape Crypto
open Machine (roundsAt)

/-- A deterministic program ends in one store, which holds its output. -/
theorem DeterministicTime.exists_end {α β : Type} [Enc α] [Enc β] {P : Prog Empty Empty} {x : α} {T S : ℝ}
    {ok : β → Prop} (h : DeterministicTime P x T (space := S) ok) :
      ∃ N D κ y, Tape.treeOn noOracle P x N = .done (D, κ) ∧
      ((P.length + κ.steps : ℕ) : ℝ) ≤ T ∧ ((P.length + κ.space : ℕ) : ℝ) ≤ S ∧ ok y ∧ Says (D.result N) y := by
  obtain ⟨plain, N, all⟩ := timeWith_iff.1 h
  obtain ⟨l, ends⟩ : ∃ l, treeOn _ P x N = .done l := (plain.tree N).eq_done all.total
  obtain ⟨time, space, y, written⟩ := (ends ▸ all :).result
  exact ⟨N, l.1, l.2, y, ends, le_trans (Nat.cast_le.2 (by omega)) time, space, written⟩

variable {ι : Type} {α β : ι → Type} [∀ i, Enc (α i)] {x : ∀ i, α i} {sz T : ι → ℕ} {M : ι → ℕ∞}

/-! ## Texts with a given program -/

section With
variable {α' β' : ι → Type} [∀ i, Enc (β i)] [∀ i, Enc (α' i)] [∀ i, Enc (β' i)] [∀ i, Enc.Injective (β' i)]

/-- The time of the given program on the query of a call. -/
abbrev Tape.callTime {S : Interface} {I O : Type} (TA : I → ℕ) : (S ⊞ progSig I O).Query → ℕ :=
  Sum.elim 0 fun q : I × UnaryNumber => TA q.1

private theorem Alg.Costed.withCost_le {S : Interface} {I O γ : Type} {ans : AllowedAnswers (S ⊞ progSig I O)}
    {u t : Alg _ γ} {n N : ℕ} {TA : I → ℕ} (h : Costed ans u t n) (calls : t.total ans (callTime TA) ≤ N) :
    u.wp ((Laws.on ans).fn (withCost TA)) 1 0 ≤ (n + N : ℕ) := by
  refine (wp_le_events_add (p := callTime TA) ?_).trans ?_
  · rintro (q | q)
    exacts [le_self_add, ((Nat.cast_succ _).trans (add_comm ..)).le]
  · grw [h.events, h.mimics.total, calls, Nat.cast_add]

/-- Time and memory of a host with `n` events of its own, whose guest has length `a` and takes `N` steps in all. -/
theorem exists_hostBound {n : ι → ℕ} (time : Fit (bare sz) (fun i => T i) n)
    (input : Fit (bare sz) (fun i => T i) fun i => leafCount (x i)) (c : ℕ × ℕ) : ∃ᵈ C : ℕ, ∀ i N a S,
      (n i + N + bitSize (x i) + a + 1) * roundsAt c (sz i) ≤ (T i + N + a + 1) * (sz i + 2) ^ C ∧
      ownSpace c (sz i) (bitSize (x i)) (n i) (n i + N) a S ≤ (T i + N + S + a + 1) * (sz i + 2) ^ C := by
  obtain ⟨K, hK, own⟩ := (time.add (input.mul (.const 2))).succ.exists_nat
  obtain ⟨C, hC⟩ := ((((PBd.const 2).mul hK).add (.const 3)).mul ((PBd.const 3).mul (PBd.sz.roundsAt c))).exists_le
  refine ⟨C, fun i N a S => ⟨le_trans ?_ (Nat.mul_le_mul_left _ (hC i)), le_trans ?_ (Nat.mul_le_mul_left _ (hC i))⟩⟩
  all_goals
    have short : n i + bitSize (x i) + 1 ≤ K i * (T i + 1) :=
      le_trans (by have := length_bitsOf_le (x i); unfold bitSize; omega) (own i)
    rw [← mul_assoc]
  · exact Nat.mul_le_mul (by nlinarith) (Nat.le_mul_of_pos_left _ three_pos)
  · exact ownSpace_le (by nlinarith [Nat.zero_le ((N + S + a) * K i)])

/-- Closing, deterministic: the program executes the text and calls the given program `A`, whose runs take `N` steps in
all and memory `S` each. -/
theorem Paced.exists_detHost_total {ans : ∀ i, AllowedAnswers (noInterface ⊞ progSig (α' i) (β' i))}
    {t : ∀ i, Alg _ (β i)} (h : Paced (bare sz) (fun i => [enc (x i)]) T M ans t)
    (input : Fit (bare sz) (fun i => T i) fun i => leafCount (x i)) :
    ∃ᵈ (s : Tape.Source) (C : ℕ), ∀ (A : Prog Empty Empty) i (N S : ℕ) (TA : α' i → ℕ),
      Replies .empty A (ans i) (t i) TA S → (t i).total (ans i) (callTime TA) ≤ N →
      DeterministicTime (s.detWith A) (x i) ((T i + N + A.length + 1) * (sz i + 2) ^ C : ℕ)
        (space := ((T i + N + S + A.length + 1) * (sz i + 2) ^ C : ℕ)) ((t i).Out (ans i)) ∧
      BehavesOn ⊤ (s.detWith A) (x i)
        ((t i).Shown ((Display.plain (ar := .empty)).add (.program A (α' i) (β' i)))) := by
  obtain ⟨u, n, big, time, costed⟩ := h
  obtain ⟨s, c, H⟩ := big.exists_dtime_own
  obtain ⟨C, bound⟩ := exists_hostBound time input c
  refine ⟨s, C, fun A i N S TA hA calls => ?_⟩
  obtain ⟨run, performs⟩ := H A i _ _ S TA (fun q o => hA q ((costed i).mimics.asked.1 o))
    ((costed i).withCost_le calls) (.inr (costed i).events)
  obtain ⟨steps, space⟩ := bound i N A.length S
  exact ⟨run.mono (Nat.cast_le.2 steps) (Nat.cast_le.2 space) fun _ => (costed i).out.1, performs _ (costed i).mimics⟩

end With

/-! ## Short inputs -/

private theorem le_shown : ((bare sz).ext α fun i y => y = x i).Le (shown x sz) fun p => p.1 :=
  .of_sz (Poly.var.congr fun p => p.2.2).1 PBd.sz.weaken

section
variable [∀ i, Enc (β i)] {S : ι → Interface} [∀ i, InterfaceCode (S i)] [∀ i, SigBig (S i)]
  {ans : ∀ i, AllowedAnswers (S i)} {t : ∀ i, Alg (S i) (β i)}

/-- A short input is loaded. -/
theorem Big.given (h : Big (shown x sz) (fun _ => []) M ans t) (hx : PBd (bare sz) fun i => leafCount (x i)) :
    Big (bare sz) (fun i => [enc (x i)]) M ans t := Big.loadVar (f := fun i _ => t i) hx (h.le le_shown)

theorem Paced.of_shown (h : Paced (shown x sz) (fun _ => []) T M ans t) (hx : PBd (bare sz) fun i => leafCount (x i)) :
    Paced (bare sz) (fun i => [enc (x i)]) T M ans t :=
  have ⟨u, n, big, ⟨K, hK, time⟩, costed⟩ := h
  ⟨u, n, big.given hx, ⟨K, hK, time⟩, costed⟩

/-- The length of the input is bounded by the length of its string. -/
theorem pbd_leafCount_of_bitSize : PBd (bare fun i => bitSize (x i)) fun i => leafCount (x i) :=
  PBd.sz.of_le fun _ => leafCount_le_length_bitsOf _

theorem Lng.of_shown {f : ∀ i, β i} (h : Lng (shown x sz) (fun _ => []) T M f)
    (hx : PBd (bare sz) fun i => leafCount (x i)) : Lng (bare sz) (fun i => [enc (x i)]) T M f := Big.given h hx

theorem Feas.big_given (h : Feas (shown x sz) ans t) (short : ∀ i, (t i).Asks (ans i) SigBig.Small)
    (hx : PBd (bare sz) fun i => leafCount (x i)) : Big (bare sz) (fun i => [enc (x i)]) M ans t :=
  (Big.feas h short).given hx

end

/-! ## Bounds up to a polynomial -/

section Fit

variable {S : ι → ℕ}

/-- Time and memory of a text with `n` events. The memory is bounded by `S`, or by the number of events. -/
private theorem exists_exponent {n : ι → ℕ} (time : Fit (bare sz) (fun i => T i) n)
    (input : Fit (bare sz) (fun i => T i) fun i => leafCount (x i))
    (stored : Fit (bare sz) (fun i => S i) fun i => leafCount (x i) + (T i).log2) (mem : ∀ i, min (M i) (T i) ≤ S i)
    (e : ℕ × ℕ) : ∃ᵈ c : ℕ, ∀ i, ∃ R : ℕ, min (M i) (n i) ≤ R ∧
      (n i + bitSize (x i) + 1) * roundsAt e (sz i) ≤ (T i + 1) * (sz i + 2) ^ c ∧
      (R + bitSize (x i) + (n i + bitSize (x i)).log2 + 1) * roundsAt e (sz i) ≤ (S i + 1) * (sz i + 2) ^ c := by
  have steps := time.add input.bitSize
  obtain ⟨K, hK, le⟩ := steps.exists_nat
  have pointer := steps.log2_fit (stored.of_le fun _ => Nat.le_add_left ..)
  have room := ((Fit.refl (n := S)).succ.mul_right (hK.add (.const 1))).add
    (stored.of_le fun _ => Nat.le_add_right ..).bitSize
  obtain ⟨c, hc⟩ := (steps.succ.mul_right (PBd.sz.roundsAt e)).exists_pow₂
    ((room.add pointer).succ.mul_right (PBd.sz.roundsAt e))
  refine ⟨c, fun i => ⟨_, ?_, hc i⟩⟩
  refine (min_le_iff.1 (mem i)).elim (fun h => (min_le_left ..).trans (h.trans (Nat.cast_le.2 (by nlinarith))))
    fun h => (min_le_right ..).trans (Nat.cast_le.2 ?_)
  have := le i
  have := Nat.cast_le.1 h
  nlinarith

private theorem fit_stored (input : Fit (bare sz) (fun i => T i) fun i => leafCount (x i)) :
    Fit (bare sz) (fun i => T i) fun i => leafCount (x i) + (T i).log2 :=
  input.add (Fit.refl.of_le fun _ => Nat.log2_le_self _)

variable [∀ i, Enc (β i)] (input : Fit (bare sz) (fun i => T i) fun i => leafCount (x i))
include input

/-- Closing, deterministic: the program executes the text in time `T` and memory `S`, up to a polynomial in `sz`; the
memory holds the input and a pointer. -/
theorem Paced.exists_dtime_mem {t : ∀ i, Alg noInterface (β i)} (h : LngText (bare sz) (fun i => [enc (x i)]) T M t)
    (stored : Fit (bare sz) (fun i => S i) fun i => leafCount (x i) + (T i).log2) (mem : ∀ i, min (M i) (T i) ≤ S i) :
    ∃ᵈ (s : Tape.Source) (c : ℕ), ∀ i,
      DeterministicTime s.det (x i) ((T i + 1) * (sz i + 2) ^ c : ℕ) (space := ((S i + 1) * (sz i + 2) ^ c : ℕ))
        ((t i).Out ⊤) ∧
      BehavesOn ⊤ s.det (x i) ((t i).Shown (.plain (ar := .empty))) := by
  obtain ⟨u, n, big, time, costed⟩ := h
  obtain ⟨s, e, H⟩ := big.exists_dtime
  obtain ⟨c, hc⟩ := exists_exponent time input stored mem e
  refine ⟨s, c, fun i => ?_⟩
  obtain ⟨R, room, steps, space⟩ := hc i
  obtain ⟨run, performs⟩ := H i _ R (costed i).events room
  exact ⟨run.mono (Nat.cast_le.2 steps) (Nat.cast_le.2 space) fun _ => (costed i).out.1, performs _ (costed i).mimics⟩

/-- Closing, deterministic: time and memory `T`. -/
theorem Paced.exists_dtime {t : ∀ i, Alg noInterface (β i)} (h : LngText (bare sz) (fun i => [enc (x i)]) T M t) :
    ∃ᵈ (s : Tape.Source) (c : ℕ), ∀ i,
      DeterministicTime s.det (x i) ((T i + 1) * (sz i + 2) ^ c : ℕ) ((t i).Out ⊤) ∧
      BehavesOn ⊤ s.det (x i) ((t i).Shown (.plain (ar := .empty))) :=
  h.exists_dtime_mem input (fit_stored input) fun _ => min_le_right ..

/-- The same for a function. -/
theorem Lng.exists_dtime_fit {f : ∀ i, β i} (h : Lng (bare sz) (fun i => [enc (x i)]) T M f) :
    ∃ᵈ (s : Tape.Source) (c : ℕ), ∀ i,
      DeterministicTime s.det (x i) ((T i + 1) * (sz i + 2) ^ c : ℕ) (· = f i) :=
  have ⟨s, c, run⟩ := (Paced.long h).exists_dtime input
  ⟨s, c, fun i => (run i).1.mono le_rfl le_rfl fun _ => id⟩

/-- Closing, with coins. -/
theorem Paced.exists_rtime [∀ i, Enc.Injective (β i)] {t : ∀ i, Alg coinSig (β i)}
    (h : Paced (bare sz) (fun i => [enc (x i)]) T M (fun _ => ⊤) t) : ∃ᵈ (s : Tape.Source) (c : ℕ), ∀ i,
      RandomizedTime s.coin (x i) ((T i + 1) * (sz i + 2) ^ c : ℕ) ((t i).Out ⊤) ∧
      Samples s.coin (x i) .fair (t i) ∧ BehavesOn ⊤ s.coin (x i) ((t i).Shown (.coin (ar := .empty))) := by
  obtain ⟨u, n, big, time, costed⟩ := h
  obtain ⟨s, e, H⟩ := big.exists_rtime
  obtain ⟨c, hc⟩ := exists_exponent (M := M) time input (fit_stored input) (fun _ => min_le_right ..) e
  refine ⟨s, c, fun i => ?_⟩
  obtain ⟨R, room, steps, space⟩ := hc i
  obtain ⟨run, samples, performs⟩ := H i _ R (costed i).events room
  exact ⟨run.mono (Nat.cast_le.2 steps) (Nat.cast_le.2 space) fun _ => (costed i).out.1,
    samples.mimic (costed i).mimics fun _ _ _ => trivial, performs _ (costed i).mimics⟩

end Fit

/-- Closing, deterministic: a text on a short input that runs in time polynomial in `sz`. -/
theorem Brisk.exists_dtime [∀ i, Enc (β i)] {t : ∀ i, Alg noInterface (β i)} (h : Brisk (shown x sz) (fun _ => ⊤) t)
    (hx : PBd (bare sz) fun i => leafCount (x i)) : ∃ᵈ (s : Tape.Source) (c : ℕ), ∀ i,
      DeterministicTime s.det (x i) ((sz i + 2) ^ c : ℕ) ((t i).Out ⊤) ∧
      BehavesOn ⊤ s.det (x i) ((t i).Shown (.plain (ar := .empty))) :=
  have ⟨s, c, run⟩ :=
    ((Paced.feas (T := fun _ => 0) (M := fun _ => 0) h fun _ => nofun).of_shown hx).exists_dtime (.of_bd hx)
  ⟨s, c, fun i => by simpa only [zero_add, one_mul] using run i⟩

/-- The same with coins. -/
theorem Brisk.exists_rtime [∀ i, Enc (β i)] [∀ i, Enc.Injective (β i)] {t : ∀ i, Alg coinSig (β i)}
    (h : Brisk (shown x sz) (fun _ => ⊤) t) (hx : PBd (bare sz) fun i => leafCount (x i)) :
    ∃ᵈ (s : Tape.Source) (c : ℕ),
      ∀ i, RandomizedTime s.coin (x i) ((sz i + 2) ^ c : ℕ) ((t i).Out ⊤) ∧
      Samples s.coin (x i) .fair (t i) ∧ BehavesOn ⊤ s.coin (x i) ((t i).Shown (.coin (ar := .empty))) :=
  have ⟨s, c, run⟩ := ((Paced.feas (T := fun _ => 0) (M := fun _ => 0) h fun _ _ _ =>
    ⟨rfl, fun _ => rfl⟩).of_shown hx).exists_rtime (.of_bd hx)
  ⟨s, c, fun i => by simpa only [zero_add, one_mul] using run i⟩

/-- Closing: a function of a short input that is computed in time polynomial in `sz`; the constant stands apart. -/
theorem Poly.exists_dtime_rounds [∀ i, Enc (β i)] {f : ∀ i, β i} (h : Poly (shown x sz) f)
    (hx : PBd (bare sz) fun i => leafCount (x i)) : ∃ᵈ (s : Tape.Source) (a : ℕ × ℕ), ∀ i,
      DeterministicTime s.det (x i) (Machine.roundsAt a (sz i)) (· = f i) := by
  have long : Lng (bare sz) (fun i => [enc (x i)]) (fun _ => 0) (fun _ => 0) f := (Lng.small h).of_shown hx
  obtain ⟨s, c, run⟩ := long.exists_dtime
  have length : PBd (bare sz) fun i => 0 + bitSize (x i) + 2 := ((PBd.const 0).add hx.bitSize).add (.const 2)
  have digits : PBd (bare sz) fun i => (0 + 1 + bitSize (x i)).log2 := length.log2.log2_mono fun _ => by omega
  obtain ⟨a, le⟩ := ((length.add digits).mul (PBd.sz.roundsAt c)).exists_roundsAt
  exact ⟨s, a, fun i => (run i 0 (min_le_right ..)).mono
    (Nat.cast_le.2 ((Nat.mul_le_mul_right _ le_self_add).trans (le i)))
    (Nat.cast_le.2 ((Nat.mul_le_mul_right _ (by omega)).trans (le i))) fun _ => id⟩

/-- The same with one exponent. -/
theorem Poly.exists_dtime [∀ i, Enc (β i)] {f : ∀ i, β i} (h : Poly (shown x sz) f)
    (hx : PBd (bare sz) fun i => leafCount (x i)) :
    ∃ᵈ (s : Tape.Source) (c : ℕ),
      ∀ i, DeterministicTime s.det (x i) ((sz i + 2) ^ c : ℕ) (· = f i) :=
  have ⟨s, a, run⟩ := h.exists_dtime_rounds hx
  ⟨s, a.1 + a.2, fun i => (run i).mono (Nat.cast_le.2 (Machine.roundsAt_le_pow ..))
    (Nat.cast_le.2 (Machine.roundsAt_le_pow ..)) fun _ => id⟩

namespace Common

variable {u : ι → ℕ}

/-- The program is given `x`; time is polynomial in the size of `x` and in `u`, which it is not told. -/
abbrev untoldCtx (u : ι → ℕ) (x : ∀ i, α i) : Ctx := shown x fun i => u i + leafCount (x i)

theorem pbd_untold : PBd (untoldCtx u x) u := PBd.sz.of_le fun _ => Nat.le_add_right ..

theorem poly_untold : Poly (untoldCtx u x) x := ⟨.inp, PBd.sz.of_le fun _ => Nat.le_add_left ..⟩

/-- Closing, deterministic: the time is polynomial in a number that the program is not told. -/
theorem exists_untoldTime [∀ i, Enc (β i)] {t : ∀ i, Alg noInterface (β i)} (h : Brisk (untoldCtx u x) (fun _ => ⊤) t) :
    ∃ᵈ (s : Source) (c : ℕ), ∀ i, BehavesOn ⊤ s.det (x i) ((t i).Shown (.plain (ar := .empty))) ∧
      ∀ good, 1 ≤ u i → (t i).Sure ⊤ good →
        DeterministicTime s.det (x i) ((u i * (bitSize (x i) + 2)) ^ c : ℕ)
        good := by
  obtain ⟨s, c, run⟩ := h.exists_dtime (PBd.sz.of_le fun _ => Nat.le_add_left ..)
  refine ⟨s, 2 * c, fun i => ⟨(run i).2, fun good pos sure => ?_⟩⟩
  have short : leafCount (x i) ≤ bitSize (x i) := leafCount_le_length_bitsOf _
  have bound : (u i + leafCount (x i) + 2) ^ c ≤ (u i * (bitSize (x i) + 2)) ^ (2 * c) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left (by nlinarith [Nat.mul_le_mul_right (bitSize (x i) + 2) pos]) _
  exact (run i).1.mono (Nat.cast_le.2 bound) (Nat.cast_le.2 bound) sure

end Common

/-- The number `2 ^ n i` is not told. -/
abbrev Ctx.untold (n : ι → ℕ) (x : ∀ i, α i) : Ctx := Common.untoldCtx (fun i => 2 ^ n i) x

theorem PBd.untold {n : ι → ℕ} : PBd (.untold n x) fun i => 2 ^ n i := Common.pbd_untold

theorem Poly.untold {n : ι → ℕ} : Poly (.untold n x) x := Common.poly_untold

/-- Closing: the program executes the text in time `2^(c n) s^c`, for every large `c`. -/
theorem Feas.exists_expTime [∀ i, Enc (β i)] {n : ι → ℕ} {t : ∀ i, Alg noInterface (β i)}
    (h : Brisk (.untold n x) (fun _ => ⊤) t) :
    ∃ᵈ (s : Tape.Source) (c₀ : ℕ), ∀ i, BehavesOn ⊤ s.det (x i) ((t i).Shown (.plain (ar := .empty))) ∧
      ∀ c, c₀ ≤ c → ∀ good, (t i).Sure ⊤ good → Common.ExpTime s.det c (n i) (x i) good := by
  obtain ⟨s, c₀, run⟩ := Common.exists_untoldTime h
  refine ⟨s, c₀, fun i => ⟨(run i).1, fun c hc good sure => ?_⟩⟩
  have bound : (2 ^ n i * (bitSize (x i) + 2)) ^ c₀ ≤ 2 ^ (c * n i) * (bitSize (x i) + 2) ^ c :=
    (Nat.pow_le_pow_right (by positivity) hc).trans_eq (by rw [mul_pow, ← pow_mul, mul_comm (n i)])
  exact ((run i).2 good Nat.one_le_two_pow sure).mono (Nat.cast_le.2 bound) (Nat.cast_le.2 bound) fun _ => id

end QL
