/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.Quantum.Long.Device.Turn
public import QL.Quantum.Long.Closings.Closing
import QL.Host.Rounds.Stretches
import QL.Close.Format.Bounds
import QL.Machine.Runs.Halting
import QL.Data.Sizes.Rules
public import QLStatement.Base.Tie.Run.Stretches

/-! # Las Vegas programs that run long circuits

The code of the text is executed on a table, a step in each round, until it returns; a round may run a long circuit. -/

public section

namespace QL

open Crypto Alg Machine Par
open scoped Function

namespace Long

/-- The program for a round, and the expression for the number of words of a state. -/
structure Resumed : Type where
  round : Source
  words : Par

/-- The program of the trusted machine. -/
@[expose] def Resumed.prog (s : Resumed) : Prog Empty Empty :=
  silence ((Tell.mk (s.words.add s.words) (s.words.add s.words) s.words).resume s.round.marked)

variable {ι : Type} {ps : ι → List ℕ} {input : ι → List Word} {k B M W sz : ι → ℕ} [Parts sz]
  {same : ι → ι → Prop}

/-- A number of words above a given polynomial in `k` of degree `e`, from which `k` can be read. -/
private structure Widens (n : Par) (e x : ℕ) (ps : List ℕ) (k b : ℕ) : Prop where
  values : Par.Values (params ps) (b + b + b + 1 + x) [n.add n, n.add n, n] [b + b, b + b, b]
  back : k = b - 2 ^ (b.size - 1)
  le : k ≤ b
  root : (k + 1) ^ (e + 1) ≤ b

private theorem exists_widens {lv : Par} {x : ℕ} {Y : ι → ℕ} (told : ∀ i, Spans lv x (ps i) (input i) (k i))
    (hY : PBd (top k input) Y) :
    ∃ᵈ (n : Par) (e : ℕ), ∃ b, PBd (top k input) b ∧ Indifferent (Eq on k) b ∧
      ∀ i, Y i ≤ b i ∧ Widens n e x (ps i) (k i) (b i) := by
  obtain ⟨a, ha⟩ := hY.exists_roundsAt
  let X i := 2 ^ a.1 * (k i + 2) ^ (a.2 + 1)
  have hX : PBd (top k input) X := (PBd.const_two_pow a.1).mul ((PBd.sz.add (.const 2)).pow _)
  refine ⟨.wide 0 a.1 a.2 lv, a.2, fun i => 2 ^ ((X i).log2 + 1) + k i,
    (((PBd.const 2).mul hX).of_le fun i => ?_).add .sz,
    fun _ _ => congrArg fun k => 2 ^ ((2 ^ a.1 * (k + 2) ^ (a.2 + 1)).log2 + 1) + k, fun i => ?_⟩
  all_goals have level : k i + 2 ≤ X i :=
    (Nat.le_self_pow a.2.succ_ne_zero _).trans (Nat.le_mul_of_pos_left _ a.1.two_pow_pos)
  · rw [pow_succ']
    exact Nat.mul_le_mul_left 2 (Nat.log2_self_le (by omega))
  have above : X i < 2 ^ ((X i).log2 + 1) := Nat.lt_log2_self
  have rounds : Y i ≤ X i := (ha i).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) a.2.le_succ))
  have root : (k i + 1) ^ (a.2 + 1) ≤ X i :=
    (Nat.pow_le_pow_left (Nat.le_succ _) _).trans (Nat.le_mul_of_pos_left _ a.1.two_pow_pos)
  have eval : (Par.wide 0 a.1 a.2 lv).eval (params (ps i)) = 2 ^ ((X i).log2 + 1) + k i := by
    rw [eval_wide, (told i).eval]
    rfl
  dsimp only
  generalize (X i).log2 + 1 = j at *
  have half := And.intro eval (Below.wide ((told i).below.mono (by omega)) (eval.trans_le
    (show _ ≤ 2 ^ j + k i + (2 ^ j + k i) + (2 ^ j + k i) + 1 + x by omega)))
  have whole := And.intro (congrArg₂ (· + ·) eval eval)
    (show ((Par.wide 0 a.1 a.2 lv).add (.wide 0 a.1 a.2 lv)).Below _ _ from ⟨half.2, half.2, by rw [eval]; omega⟩)
  have digits : (2 ^ j + k i).size = j + 1 :=
    le_antisymm (Nat.size_le.2 (by rw [pow_succ]; omega)) (Nat.lt_size.2 (Nat.le_add_right ..))
  exact ⟨by omega, .cons whole (.cons whole (.cons half .nil)), by rw [digits]; simp, Nat.le_add_left .., by omega⟩

/-- One program makes the rounds `step` from the states that are `live`, and keeps its bounds whatever the state is.
The words that a round reads and the sizes of the text are bounded apart. -/
private theorem exists_guest {σ : Type} [Enc σ] {live : ι → Option σ → Prop} {b : ι → ℕ} {n : Par} {e x : ℕ}
    {step : ι → Option σ → Alg runSig (Option σ ⊕ List Bool)} (wide : ∀ i, Widens n e x (ps i) (k i) (b i))
    (s : Scaled k input sz same) (hMW : Poly (sized k input sz) fun i => (M i, W i))
    (hB : PBd (sized k input sz) B) (hb : PBd (sized k input sz) b)
    (feas : Feas ((sized k input sz).ext _ live) (fun _ => runLaws.ans) fun p => step p.1 p.2.1)
    (short : ∀ i o, live i o → 2 * leafCount o + 64 ≤ 64 * b i)
    (fits : ∀ i o, live i o → (step i o).Asks runLaws.ans (Stream.Fits (B i) (M i) (W i)))
    (blind : Indifferent same fun i => (M i, W i, b i)) :
    ∃ᵈ P : Source, ∃ q, PBd (sized k input sz) q ∧ ∃ Λ : ι → ℕ, Indifferent same Λ ∧
      (∀ i (r : BitVec (64 * b i)), Keeps (recording .empty) P.marked [b i + b i] (joined (input i) r)
        (q i * (M i + W i + 1)) (q i * (W i + 1))) ∧ ∀ i o, live i o →
        Carries P.prog [b i + b i] (joined (input i) (written (b i) (.inl o))) (b i) 1 (q i * (M i + W i + 1))
          (q i * (W i + 1)) ((step i o).bind fun y => .pure (roundBits y)) ∧
        Enacts P.marked [b i + b i] (joined (input i) (written (b i) (.inl o))) (b i) 1 (q i * (M i + W i + 1))
          (q i * (W i + 1)) ((step i o).bind fun y => .pure (roundBits y)) {Λ i} := by
  let state (p : Σ i, BitVec (64 * b i) × Option σ) := live p.1 p.2.2 ∧ p.2.1 = written (b p.1) (.inl p.2.2)
  let Δ := across (fun p : Σ i, BitVec (64 * b i) × Option σ => b p.1) (fun p => input p.1) (·.2.1)
  have digit : Poly Δ fun p => 2 ^ ((b p.1).size - 1) :=
    (Poly.const 2).nat_pow (un_half.toPoly.un_size.un_sub (.un_const 1))
  have level : PolyU Δ fun p => k p.1 :=
    .of_le ((un_half.toPoly.nat_sub digit).congr fun p => (wide p.1).back.symm) un_half fun p => (wide p.1).le
  let Γ := (sized k input sz).allow fun i => b i + b i
  let Δ' := sized (fun p : Δ.ι => b p.1 + b p.1) (fun p => joined (input p.1) p.2.1)
    (Γ.pull (fun p : Δ.ι => p.1) Δ.inp).sz
  have words : PBd Δ' fun p => b p.1 + b p.1 := (PBd.allowed (sized k input sz) fun i => b i + b i).pull Sigma.fst
  have up : Δ'.Le Δ fun p => p := .of_sz .inp words
  have le : Δ'.Le (sized k input sz) (·.1) :=
    { inp := (across_le level fun p => (wide p.1).le).inp.le up
      bounds := ⟨_, fun _ => Pol.Bounds.self.shift⟩ }
  have back {n} (hn : PBd Δ' n) : ∃ m, PBd (sized k input sz) m ∧ ∀ p, n p ≤ m p.1 :=
    have ⟨m, hm, le⟩ := PBd.of_pull (Γ := Γ) hn
    ⟨m, hm.le (Ctx.Le.refl.allow _ (hb.add hb)), le⟩
  have scaled : Scaled (fun p : Δ.ι => b p.1 + b p.1) (fun p => joined (input p.1) p.2.1) Δ'.sz
      fun p p' => p.1 = p'.1 ∨ same p.1 p'.1 :=
    { level := words
      first n hn :=
        have ⟨_, hm, above⟩ := PBd.of_pull (Γ := Γ) hn
        have text : (Ctx.two ι Γ.inp (fun i => b i + b i) k).Le (top k input) fun i => i := .of_sz .inp .two_of_two
        have apart := (text.trans s.top_le).allow (fun i => b i + b i) .one_of_two
        (((hm.le apart).of_two_pow e.succ_ne_zero fun i => (wide i).root.trans (by omega)).pull
          (inp := Δ.inp) _).of_le above
      binary n hn :=
        have ⟨_, hm, above⟩ := back hn
        have ⟨m, computed, bound, above', alike⟩ := s.binary _ hm
        ⟨_, computed.le le, bound.le le, fun p => (above p).trans (above' _), alike.comap Sigma.fst⟩ }
  have shown : Poly (Δ.sub state) fun p => p.1.2.2 :=
    (poly_state (b := fun p : {p // state p} => b p.1.1) (input := fun p => input p.1.1) (·.2.2)
      fun p => short _ _ p.2.1).le (φ := fun p => p) (.of_sz .inp .sz)
  have known : Poly (Δ'.sub state) fun p => p.1.2.2 := shown.le (up.sub.toSub (·.2))
  obtain ⟨c, K', hK', sim⟩ := ((feas.le (le.sub.cut known fun p => p.2.1)).bind
    (k := fun _ y => .pure (roundBits y)) (.pure (roundBits.poly .var))).sim
  obtain ⟨K, hK, steps⟩ : ∃ K, PBd Δ' K ∧ ∀ p, K' p ≤ K p.1 := ⟨_, hK'.of_sub, fun p => by simp [p.2]⟩
  obtain ⟨P, q', hq', Λ, hΛ, made⟩ := exists_long_poly (fun _ => .told length_joined.le) (fun _ => .none) scaled
    (hMW.le le) c hK (.const 1) (hB.le le) (hb.le le)
    ((blind.comp fun (M, W, b) => (M, W, b + b)).comap Sigma.fst)
  obtain ⟨q, hq, le_q⟩ := back hq'
  refine ⟨P, q, hq, fun i => Λ ⟨i, 0, none⟩, fun _ _ e => hΛ _ _ (.inr e), fun i r => (made ⟨i, r, none⟩).1.mono
    (Nat.mul_le_mul_right _ (le_q _)) (Nat.mul_le_mul_right _ (le_q _)), fun i o ho => ?_⟩
  let p : (Δ'.sub state).ι := ⟨⟨i, written (b i) (.inl o), o⟩, ho, rfl⟩
  obtain ⟨carried, enacts⟩ := (made p.1).2 ((sim p).mono (steps p)) ((fits i o ho).bind fun _ _ => .pure)
  rw [hΛ ⟨i, written (b i) (.inl o), o⟩ ⟨i, 0, none⟩ (.inl rfl)] at enacts
  exact ⟨carried.mono (Nat.mul_le_mul_right _ (le_q _)) (Nat.mul_le_mul_right _ (le_q _)),
    enacts.mono le_rfl (Nat.mul_le_mul_right _ (le_q _)) (Nat.mul_le_mul_right _ (le_q _))⟩

/-- The steps of a round whose program takes `N` steps. -/
private abbrev roundTime (lv n : Par) (T N : ℕ) : ℕ := (Tell.mk lv lv n).time T N

private theorem rounds_mul_le (lv n : Par) (T K E q X : ℕ) :
    (3 * ((K + 1) * (1 + E)) + 2 + 10) * roundTime lv n T (q * (X + 1)) ≤
      (3 * (K + 1) + 12) * ((q + 1) * roundTime lv n T 1) * ((E + 1) * (X + 1)) := by
  have round : roundTime lv n T (q * (X + 1)) ≤ (q + 1) * roundTime lv n T 1 * (X + 1) := by
    simp only [roundTime, Tell.time, add_assoc]
    generalize 30 + _ = v
    exact Nat.le.intro (k := q * v * (X + 1) + 3 * (X + 1) + v * X) (by ring)
  rw [mul_mul_mul_comm]
  exact Nat.mul_le_mul (by nlinarith) round

/-- The oracles that run the streams. -/
@[reducible] private def running : Oracles runSig := ⟨runLaws.ans, runLaws, 0, fun _ _ => id, fun _ => Nat.zero_le _⟩

end Long

open Long

variable {ι : Type} {ps : ι → List ℕ} {input : ι → List Word} {k E B M W m sz : ι → ℕ} [Parts sz]
  {t : ι → Alg runSig (List Bool)} {lv : Par} {x : ℕ} {same : ι → ι → Prop}

/-- One Las Vegas program for the algorithms `t i`, which make `E i` calls and rounds on average. The time is linear in
`E i`, the numbers of qubits do not depend on it; all but the streams and `E i` is polynomial. -/
theorem Feas.exists_resumed (told : ∀ i, Spans lv x (ps i) (input i) (k i)) (s : Scaled k input sz same)
    (hMW : Poly (sized k input sz) fun i => (M i, W i))
    (h : Feas (sized k input sz) (fun _ => runLaws.ans) t) (hB : PBd (sized k input sz) B)
    (hm : PBd (sized k input sz) m) (fits : ∀ i, (t i).Asks runLaws.ans (Stream.Fits (B i) (M i) (W i)))
    (events : ∀ i, (t i).events runLaws ≤ E i) (blind : Indifferent same fun i => (M i, W i, k i)) :
    ∃ᵈ P : Resumed, ∃ p, PBd (sized k input sz) p ∧ ∃ Λ : ι → ℕ, Indifferent same Λ ∧ ∀ i,
      (∀ G : BitVec (m i) → Prop, ((t i).Sure runLaws.ans fun l => G (word (m i) l)) →
        LasVegasOn P.prog (ps i) (input i) (p i * ((E i + 1) * (M i + W i + 1)) : ℕ) (p i * (W i + 1) : ℕ) G) ∧
      CircuitQubits P.prog (ps i) (input i) (p i * (M i + W i + 1) : ℕ) ∧
      ∀ B, Sees B {Λ i} → Executes .empty ⊤ (ps i) (input i) P.prog ((t i).Shown (display B))
        fun (r : BitVec (m i)) l => r = word (m i) l := by
  obtain ⟨c, K, Z, hK, hZ, sim⟩ := h.simZ
  obtain ⟨Q, hQ, asks⟩ := h.asks
  obtain ⟨O, hO, small⟩ := h.small
  have answer J l : runLaws.ans J l → l.length ≤ J.b := fun ⟨_, e, h⟩ => (Stream.length_of_law (e ▸ h)).le
  obtain ⟨live, ⟨z, hz, short⟩, feas, staged⟩ :=
    exists_staged (Γ := sized k input sz) (Y := fun i => Z i + Q i + O i + (2 * B i + 1))
    (top_start.le s.le_top) (by poly) (fun i => (sim i).mono le_rfl (by omega))
    (fun i q o => ⟨(asks i q o).trans (by omega), fun l hl => ((leafCount_bits_le l).trans
      (Nat.succ_le_succ (Nat.mul_le_mul_left 2 ((answer q l hl).trans (fits i q o).1)))).trans (Nat.le_add_left ..)⟩)
    fun i l o => (small i l o).trans (by omega)
  obtain ⟨n, e, b, hb, words, wide⟩ := exists_widens told (s.first _ ((hz.add hm).add (.const 2)))
  replace hb := hb.le s.le_top
  obtain ⟨P, q, hq, Λ, hΛ, kept, round⟩ := exists_guest (fun i => (wide i).2) s hMW hB hb feas
    (fun i o ho => by have := short i o ho; have := (wide i).1; omega)
    (fun i o ho => ((staged i).asks o ho).mono (fits i))
    ((blind.mk (words.mono fun i i' e => congrArg (·.2.2) (blind i i' e))).comp fun ((M, W, _), b) => (M, W, b))
  let rest i := roundTime (n.add n) n (b i + b i + b i + 1 + x) 1
  have hrest : PBd (sized k input sz) rest := by poly [rest, roundTime, Tell.time]
  refine ⟨⟨P, n⟩, fun i => (3 * (K i + 16 * Z i + 1) + 12) * ((q i + 1) * rest i) + (q i + 1), by poly, Λ, hΛ,
    fun i => ?_⟩
  obtain ⟨room, values, -, level_le, -⟩ := wide i
  have resumes := Tell.resumes (X := ⟨n.add n, n.add n, n⟩) values (by omega)
    ((told i).informed.mono (by omega)) ((told i).len.trans level_le) fun r => (kept i r).halts _ le_rfl
  have circuits := resumes.circuitQubits fun r => (kept i r).halts _ le_rfl
  refine ⟨fun G hG => ?_, circuits.mono (Nat.cast_le.2 (Nat.mul_le_mul_right _ (le_add_left (Nat.le_succ _)))),
    fun B hB => ?_⟩
  swap
  · have answers := hB.answers_display
    refine (resumes.executes (step := stage c (start (k i) (input i))) (D := display B) (by omega)
      (Display.absorbs_onMachine (S := runSig) B) (staged i).loops.start fun o ho =>
      ((round i o ho).2.shows B hB _ le_rfl _ le_rfl).mono ?_).mono
        fun l y _ run result => ⟨y, Behavior.to_loose
          ((staged i).shows (closed_withCalls fun q : Empty => q.elim) answers run), result⟩
    rintro l _ ⟨_ | y, ⟨l, last, rfl, idle, run⟩, rfl, whole⟩
    · exact (whole (events_stage ..) rfl).elim
    obtain ⟨y, body, rfl⟩ := shown_map.1 run
    exact ⟨y, ⟨l, last, rfl, idle, body⟩, rfl, (staged i).loops.keeps o ho y (body.out answers)⟩
  have solves := (sim i).sim.solves (𝒪 := running) hG (fun _ _ => Nat.zero_le _) (events i)
  have rounds : (Alg.loop (stage c (start (k i) (input i))) none).wp (runLaws.fn 0) 1 0 ≤
      (3 * ((K i + 16 * Z i + 1) * (1 + E i)) + 2 : ℕ) :=
    (wp_mono_laws (fun _ => le_rfl) zero_le le_rfl).trans (((staged i).events solves).trans_eq (by push_cast; rfl))
  refine (resumes.silence.lasVegasOn (staged i).loops (runLaws.good 0) rounds
    ((staged i).sure solves) (by omega) (q := q i * (W i + 1)) (fun r => ?_) fun o ho g y => ?_).mono
      (Nat.cast_le.2 ?_) (Nat.cast_le.2 ?_) fun _ => id
  · rw [← output_silence]
    exact Comp.qubitsWithin_map.2 (qubitsOn_iff.1 (kept i r).silence.qubitsOn _)
  · obtain rfl : y = [] := List.eq_nil_iff_forall_not_mem.2 fun e _ => e.1.elim
    obtain ⟨ε, -, never, mean⟩ := (round i o ho).1.mean
    rw [← output_silence]
    exact (Tape.avg_output ((kept i _).silence.halts _ le_rfl).timely fun r _ => g r).ge.trans
      ((mean _ (64 * b i) le_rfl le_rfl g).trans_eq (by rw [never (events_stage ..), zero_mul, add_zero]; rfl))
  · exact (rounds_mul_le ..).trans (Nat.mul_le_mul_right _ (Nat.le_add_right ..))
  · exact Nat.mul_le_mul_right _ (le_add_left (Nat.le_succ _))

end QL
