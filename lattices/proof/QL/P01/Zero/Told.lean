/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.Zero.Answers.Queries
public import QL.Close.Short.Quasi
public import QL.Quantum.Long.Closings.Told

/-! # Programs that are told parameters of their input

A program reads as many words as its level says and carries out an algorithm on their bits (`Conducts`); the algorithm
may be that of Corollary 9.11 for an algorithm with a filtration oracle (`Consults`). The zero word says «failure». -/

public section

namespace QL

open Alg Machine

/-- A program that is told `n` and `κ`, the bound for its steps and qubits, and the constants in that bound. -/
structure QuasiProg : Type where
  source : Source
  steps : ℕ → ℕ → ℕ
  (K d c : ℕ)

/-- The program of the trusted machine. -/
@[expose] def QuasiProg.prog (x : QuasiProg) : Crypto.Prog Empty Empty := x.source.long

namespace Machine

/-- The bits of the words that the program reads. -/
@[expose]
def Source.reads (s : Source) (ps : List ℕ) (input : List Crypto.Word) : List Bool := inputBits (s.words ps) input

/-- Told `ps`, the program of `s` carries out `t` on the bits that it reads, call by call, within `N` steps and `N`
qubits, at one level for all inputs. -/
@[expose] def Conducts (s : Source) (ps : List ℕ) (N : ℕ) (t : List Bool → Alg runSig (List Bool)) : Prop :=
  ∃ Λ, ∀ input, Long.Leads s.long ps input (s.words ps) N (t (s.reads ps input)) Λ

namespace Conducts

variable {s : Source} {ps : List ℕ} {N T m : ℕ} {t : List Bool → Alg runSig (List Bool)} (h : Conducts s ps N t)
  (hT : N ≤ T)
include h hT

theorem halts : HaltsWithin s.long ps N T :=
  uses_of_keeps (fun input => have ⟨_, _, carries⟩ := (h.choose_spec input).carries; carries.toKeeps) hT

variable (hm : m ≤ 64 * s.words ps) {input : List Crypto.Word}
include hm

/-- Every branch that occurs returns the zero word or an output of `t`. -/
theorem out : ∀ r ∈ runs s.long ps T input m, r.weight ≠ 0 →
    r.out = 0 ∨ ∃ l, (t (s.reads ps input)).Out runLaws.ans l ∧ r.out = word m l :=
  have ⟨_, _, carries⟩ := (h.choose_spec input).carries
  carries.sure T m hT hm

/-- Zero error: `t` returns nothing or a good word, the latter with probability at least one half. -/
theorem finds {good : BitVec m → Prop}
    (sure : (t (s.reads ps input)).Sure runLaws.ans fun l => l = [] ∨ good (word m l))
    (fail : (t (s.reads ps input)).prob runLaws (fun l => ¬good (word m l)) ≤ 1 / 2) :
    Finds s.long ps T input good where
  never_wrong r hr occurs := by
    obtain zero | ⟨l, out, e⟩ := h.out hT hm r hr occurs
    · exact .inl zero
    · obtain rfl | isGood := sure l out
      · exact .inl (e.trans (word_nil _))
      · exact .inr (e ▸ isGood)
  succeeds :=
    have ⟨_, events, carries⟩ := (h.choose_spec input).carries
    half_le_of_one_sub_le fail (carries.law events T m hT hm good)

end Conducts

/-- The program reads `L n κ` words and takes quasi-polynomial time. -/
structure AtLevel (x : QuasiProg) (L : ℕ → ℕ → ℕ) : Prop where
  words : ∀ n κ, x.source.words [n, κ] = L n κ
  pos : ∀ n κ, 1 ≤ x.steps n κ
  fast : ∀ n κ, x.steps n κ ≤ quasi x.K x.d x.c n κ

/-- The program reads `levelAll both 1 2 c n κ D m` words and takes time polynomial in this number. -/
structure AtLevelAll (both : Bool) (c : ℕ) (s : Source) (N : ℕ → ℕ → ℕ → ℕ → ℕ) (T e : ℕ) : Prop where
  words : ∀ n κ D m, s.words [n, κ, D, m] = levelAll both 1 2 c n κ D m
  pos : ∀ n κ D m, 1 ≤ N n κ D m
  fast : ∀ n κ D m, N n κ D m ≤ 2 ^ T * (levelAll both 1 2 c n κ D m + 2) ^ e

/-- ONE program, told `n` and `κ`, carries out the algorithms `t`, at the level `level K d c n κ`. -/
theorem exists_conducts_two {K₀ d₀ c₀ K d c : ℕ} {R : ℕ → ℕ → Prop} {t : (told K₀ d₀ c₀ R).ι → Alg runSig (List Bool)}
    (h : Long.Prompt (told K₀ d₀ c₀ R) t) (le : ∀ n κ, quasi K₀ d₀ c₀ n κ ≤ level K d c n κ) :
    ∃ᵈ x : QuasiProg, AtLevel x (level K d c) ∧
      ∀ n κ (hR : R n κ), Conducts x.source [n, κ] (x.steps n κ) fun l => t ⟨(n, κ, l), hR⟩ := by
  obtain ⟨code, a, leads⟩ := (h.le (top_le_told le)).exists_told
  have words n κ : Source.words ⟨code, a, .level K d c⟩ [n, κ] = level K d c n κ := Par.eval_level ..
  let factor := timeCoef (textSize (hosted code)) a (8 * (K.size + d.size + c.size) + 90) c + 1
  refine ⟨⟨⟨code, a, .level K d c⟩, fun n κ => factor * timeAt a (level K d c n κ), factor, _, _⟩,
    ⟨words, fun n κ => ?_, fun n κ => mul_timeAt_level_le ..⟩, fun n κ hR => ?_⟩
  · exact Nat.one_le_iff_ne_zero.2 (by unfold timeAt; positivity)
  · have pair : n + κ ≤ level K d c n κ := (add_le_join ..).trans (le_join_right ..)
    simp only [Conducts, Source.reads, words]
    exact (leads ⟨by simp, by simp; omega⟩ (Par.eval_level ..) (Par.below_level ..) (Par.size_level ..)
      (Nat.mul_le_mul_right _ (Nat.le_succ _))).imp fun _ leads input => leads ⟨(n, κ, input), hR⟩ rfl

/-- ONE program, told `n`, `κ`, `D` and `m`, carries out the algorithms `t`, at the level `levelAll both 1 2 c`. -/
theorem exists_conducts_four {both : Bool} {c : ℕ} {ι : Type} {n κ D m : ι → ℕ}
    {t : ι × List Bool → Alg runSig (List Bool)} (h : Long.Prompt (toldAll both 1 4 (2 * c) n κ D m) t) :
    ∃ᵈ (s : Source) (N : ℕ → ℕ → ℕ → ℕ → ℕ) (T : ℕ) (e : ℕ), AtLevelAll both c s N T e ∧
      ∀ i, Conducts s [n i, κ i, D i, m i] (N (n i) (κ i) (D i) (m i)) fun x => t (i, x) := by
  have size_le n κ D m : quasiAll both 1 4 (2 * c) n κ D m ≤ levelAll both 1 2 c n κ D m :=
    le_of_eq_of_le (by simp only [quasiAll]; ring) (sq_quasiAll_le both 1 2 c n κ D m)
  obtain ⟨code, a, leads⟩ := (h.le (top_le_toldAll size_le)).exists_told
  have words n κ D m :
      Source.words ⟨code, a, .levelAll both 1 2 c⟩ [n, κ, D, m] = levelAll both 1 2 c n κ D m := Par.eval_levelAll ..
  refine ⟨⟨code, a, .levelAll both 1 2 c⟩, timeAll (hosted code) a both 1 2 c, _, _,
    ⟨words, one_le_timeAll _ a both 1 2 c, fun n κ D m => mul_timeAt_le ..⟩, fun i => ?_⟩
  have all : join (n i) (κ i) + join (D i) (m i) ≤ levelAll both 1 2 c (n i) (κ i) (D i) (m i) :=
    (add_le_join ..).trans (le_join_right ..)
  have left := add_le_join (n i) (κ i)
  have right := add_le_join (D i) (m i)
  simp only [Conducts, Source.reads, words]
  exact (leads ⟨by simp, by simp; omega⟩ (Par.eval_levelAll ..) (Par.below_levelAll ..) (Par.size_levelAll ..)
    (by rw [timeAll])).imp fun _ leads input => leads (i, input) rfl

/-- The level pays for the words of the input and of the output. -/
theorem AtLevelAll.room {both c s N T e} (h : AtLevelAll both c s N T e) (n κ D m : ℕ) :
    (n + κ + D + m + 2) ^ 4 ≤ s.words [n, κ, D, m] := by
  rw [h.words]
  refine le_trans ?_ (sq_quasiAll_le ..)
  rw [quasiAll, one_mul, mul_pow, ← pow_mul]
  exact Nat.le_mul_of_pos_right _ (by positivity)

/-- A power of the level is of the form `2^(C Y²) β^C`. -/
theorem levelAll_pow_le {both : Bool} {c a κ D m β Y : ℕ} (T e : ℕ) (hβ : 2 ^ a + κ + D + m + 2 ≤ β)
    (le : rankOf both D m ^ 2 * a + rankOf both D m ^ 4 ≤ Y) :
    2 ^ T * (levelAll both 1 2 c (2 ^ a) κ D m + 2) ^ e ≤
      2 ^ (max (2 * c * e) (T + 14 * e) * Y ^ 2) * β ^ max (2 * c * e) (T + 14 * e) := by
  have level_le := levelAll_le both 1 2 c (2 ^ a) κ D m
  rw [quasiAll, Nat.log2_two_pow] at level_le
  have two_le : 1 + 1 ≤ β := (Nat.le_add_left ..).trans hβ
  calc 2 ^ T * (levelAll both 1 2 c (2 ^ a) κ D m + 2) ^ e
      ≤ β ^ T * ((β * β ^ (2 + 4) * 2 ^ (c * Y ^ 2)) ^ 2) ^ e := by
        gcongr
        exact level_le.trans (by gcongr)
    _ = 2 ^ (2 * c * e * Y ^ 2) * β ^ (T + 14 * e) := by simp only [mul_pow, ← pow_mul]; ring
    _ ≤ _ := by gcongr <;> omega

end Machine

variable (stop : ∀ x : FiltQuery, Alg runSig (Option (x.Chain × x.Cert)))

/-- The algorithm of Corollary 9.11 for `t`; «failure» is written as the zero word. -/
@[expose] noncomputable def answered (q₀ : ℕ) (t : Alg filtSig (List Bool)) : Alg runSig (List Bool) :=
  (queried stop q₀ t).bind fun o => .pure (o.elim [] Prod.fst)

/-- Told `ps`, the program of `s` carries out `t` on the bits that are read; `t` asks at most `q₀` queries, which are
answered by `stop` as in Corollary 9.11. -/
structure Consults (s : Source) (ps : List ℕ) (N q₀ : ℕ) (t : List Bool → Alg filtSig (List Bool)) : Prop where
  asking : ∀ x, Asking (t x) q₀
  conducts : Conducts s ps N fun x => answered stop q₀ (t x)

variable {stop}

theorem prompt_answered {Γ : Ctx} {q₀ : Γ.ι → ℕ} {t : Γ.ι → Alg filtSig (List Bool)}
    (h : Long.Prompt Γ fun i => queried stop (q₀ i) (t i)) : Long.Prompt Γ fun i => answered stop (q₀ i) (t i) :=
  h.map (by poly)

namespace Consults

variable {s : Source} {ps : List ℕ} {N q₀ T m : ℕ} {t : List Bool → Alg filtSig (List Bool)}
  (h : Consults stop s ps N q₀ t) (hT : N ≤ T)
include h hT

theorem halts : HaltsWithin s.long ps N T := h.conducts.halts hT

variable (hs : Certifies stop) (hm : m ≤ 64 * s.words ps) {input : List Crypto.Word}
include hs hm

/-- Every branch that occurs returns the zero word or an output of `t`. -/
theorem out : ∀ r ∈ runs s.long ps T input m, r.weight ≠ 0 →
    r.out = 0 ∨ ∃ l, (t (s.reads ps input)).Out filtAns l ∧ r.out = word m l := by
  intro r hr occurs
  obtain zero | ⟨_, ⟨_ | y, out, rfl⟩, e⟩ := h.conducts.out hT hm r hr occurs
  · exact .inl zero
  · exact .inl (e.trans (word_nil _))
  · exact .inr ⟨_, (h.asking _).sure_queried hs.answers _ out y rfl, e⟩

/-- What `t` surely returns is found with zero error. -/
theorem finds {good : BitVec m → Prop} (sure : (t (s.reads ps input)).Sure filtAns fun l => good (word m l)) :
    Finds s.long ps T input good := by
  have H := h.asking (s.reads ps input)
  refine h.conducts.finds hT hm ?_ ?_
  · rintro _ ⟨_ | y, out, rfl⟩
    · exact .inl rfl
    · exact .inr (sure _ (H.sure_queried hs.answers _ out y rfl))
  · refine (prob_bind_pure _).le.trans ((prob_mono ?_).trans (H.prob_queried hs.answers))
    rintro (_ | y) out bad
    · rfl
    · exact (bad (sure _ (H.sure_queried hs.answers _ out y rfl))).elim

end Consults

/-! ## Quasi-polynomial time for a fixed rank -/

/-- The numbers that the program is told: a power of two and a positive number. -/
@[expose] def PowerAndWords (n κ : ℕ) : Prop := n = 2 ^ n.log2 ∧ 1 ≤ κ

theorem powerAndWords {a κ : ℕ} (hκ : 1 ≤ κ) : PowerAndWords (2 ^ a) κ := ⟨by rw [Nat.log2_two_pow], hκ⟩

/-- The situations of a program that reads `Q (n + κ + 2)²` words. -/
abbrev toldCtx (Q : ℕ) : Ctx := told (Q ^ 2) 4 2 PowerAndWords

theorem toldCtx_n {Q : ℕ} (hQ : 1 ≤ Q) : PolyU (toldCtx Q) fun p => 2 ^ p.1.1.log2 :=
  (told_n (Nat.one_le_pow 2 Q hQ) (by omega)).congr fun p => congrArg _ p.2.1

theorem toldCtx_κ {Q : ℕ} (hQ : 1 ≤ Q) : PolyU (toldCtx Q) fun p => p.1.2.1 := told_κ (Nat.one_le_pow 2 Q hQ) (by omega)

variable (stop) in
/-- Told `n = 2^a` and `κ`, the program reads at least `Q (n + κ + 2)²` words and carries out `t a κ`, which asks at
most `1 + a` queries, in quasi-polynomial time. -/
structure RunsTold (Q : ℕ) (x : QuasiProg) (t : ℕ → ℕ → List Bool → Alg filtSig (List Bool)) : Prop where
  pos : ∀ n κ, 1 ≤ x.steps n κ
  fast : ∀ n κ, x.steps n κ ≤ Machine.quasi x.K x.d x.c n κ
  room : ∀ n κ, Q * (n + κ + 2) ^ 2 ≤ x.source.words [n, κ]
  consults : ∀ a κ, 1 ≤ κ → Consults stop x.source [2 ^ a, κ] (x.steps (2 ^ a) κ) (1 + a) (t a κ)

/-- The algorithms `t a κ` ask at most `1 + a` queries of rank at most `k` and take quasi-polynomial time. -/
abbrev OracularTold (Q k : ℕ) (t : ℕ → ℕ → List Bool → Alg filtSig (List Bool)) : Prop :=
  Oracular (toldCtx Q) (fun p => 2 ^ p.1.1.log2) (fun _ => k) (fun p => 1 + (2 ^ p.1.1.log2).log2)
    fun p => t p.1.1.log2 p.1.2.1 p.1.2.2

variable {Q : ℕ} {x : QuasiProg} {t : ℕ → ℕ → List Bool → Alg filtSig (List Bool)}

/-- ONE program carries out the algorithms `t a κ`, their queries being answered as in Corollary 9.11. -/
theorem exists_runsTold (hs : Certifies stop) (hQ : 1 ≤ Q) {k : ℕ} (h : OracularTold Q k t) :
    ∃ᵈ x : QuasiProg, RunsTold stop Q x t := by
  let d := 8 * max k 2 ^ 2
  have two_le : 2 ≤ d := le_trans (by decide) (Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left (le_max_right k 2) 2))
  let Γ := told (Q ^ 2) (2 * d) 2 PowerAndWords
  have up : Γ.Le (toldCtx Q) fun p => p :=
    .of_sz .inp (PBd.sz.of_le fun _ => Nat.add_le_add_right (by unfold Machine.quasi; gcongr; omega) _)
  have room : Room Γ (fun p => 2 ^ p.1.1.log2) fun _ => k := .of_level (told_quasi.of_le fun p => by
    rw [Machine.quasi, ← p.2.1, show 16 * max k 2 ^ 2 = 2 * d by omega]
    exact Nat.mul_le_mul_right _ ((Nat.pow_le_pow_left (by omega) _).trans (Nat.le_mul_of_pos_left _ (by positivity))))
  have prompt := (h.le up).prompt_queried hs room
  have size_le n κ : Machine.quasi (Q ^ 2) (2 * d) 2 n κ ≤ level Q d 1 n κ :=
    calc Machine.quasi (Q ^ 2) (2 * d) 2 n κ = Machine.quasi Q d 1 n κ ^ 2 := by simp only [Machine.quasi]; ring
      _ ≤ level Q d 1 n κ := sq_quasi_le_level ..
  obtain ⟨x, atLevel, conducts⟩ := exists_conducts_two (prompt_answered prompt) size_le
  refine ⟨x, atLevel.pos, atLevel.fast, fun n κ => ?_, fun a κ hκ => ⟨fun x => ?_, ?_⟩⟩
  · rw [atLevel.words]
    refine le_trans ?_ ((Nat.le_mul_of_pos_right _ (by positivity)).trans (quasi_le_level Q d 1 n κ))
    gcongr
  · simpa only [Nat.log2_two_pow] using h.asking ⟨(2 ^ a, κ, x), powerAndWords hκ⟩
  · simpa only [Nat.log2_two_pow] using conducts (2 ^ a) κ (powerAndWords hκ)

namespace RunsTold

variable (h : RunsTold stop Q x t) {a κ T r : ℕ} (hκ : 1 ≤ κ) (hT : x.steps (2 ^ a) κ ≤ T)
include h hκ hT

theorem halts : HaltsWithin x.prog [2 ^ a, κ] (x.steps (2 ^ a) κ) T :=
  (h.consults a κ hκ).halts hT

variable (hs : Certifies stop) (hr : r ≤ 64 * x.source.words [2 ^ a, κ]) {input : List Crypto.Word}
include hs hr

theorem out : ∀ b ∈ runs x.prog [2 ^ a, κ] T input r, b.weight ≠ 0 → b.out = 0 ∨
    ∃ l, (t a κ (x.source.reads [2 ^ a, κ] input)).Out filtAns l ∧ b.out = word r l :=
  (h.consults a κ hκ).out hT hs hr

theorem finds {good : BitVec r → Prop}
    (sure : (t a κ (x.source.reads [2 ^ a, κ] input)).Sure filtAns fun l => good (word r l)) :
    Finds x.prog [2 ^ a, κ] T input good :=
  (h.consults a κ hκ).finds hT hs hr sure

end RunsTold

end QL
