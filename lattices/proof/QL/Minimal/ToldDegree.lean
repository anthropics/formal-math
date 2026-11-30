/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.Zero.Told
public import QLStatement.P01.Text.Two.Coefficients

/-! # Programs that are told the degree and the shape of a matrix, or the degree and one of three numbers

An algorithm for `n` and `κ` is run at `κ = n`, twice; the first answer is taken, whole or without its first row. -/

public section

namespace QL.Minimal

open Alg Machine

/-- The situations of a program that is told `n` and a shape `r × s`; time is polynomial in `2^((s² lg n + s⁴)²)`. -/
abbrev shapeCtx (c : ℕ) {ι : Type} (a r s : ι → ℕ) : Ctx := toldAll true 1 4 (2 * c) (2 ^ a ·) r s fun _ => 0

section
variable {c : ℕ} {ι : Type} {a r s : ι → ℕ}

theorem shape_degree : PolyU (shapeCtx c a r s) fun p => 2 ^ a p.1 := toldAll_n le_rfl (by decide)

theorem shape_rows : PolyU (shapeCtx c a r s) fun p => r p.1 := toldAll_κ le_rfl (by decide)

theorem shape_columns : PolyU (shapeCtx c a r s) fun p => s p.1 := toldAll_D le_rfl (by decide)

theorem shape_bits : Poly (shapeCtx c a r s) (·.2) := toldAll_bits

theorem shape_pow : PBd (shapeCtx c a r s) fun p => 2 ^ (2 * c * (s p.1 ^ 2 * (2 ^ a p.1).log2 + s p.1 ^ 4) ^ 2) :=
  toldAll_pow le_rfl

end

/-- For `r ≤ s` a power of the level is at most `2^(C s⁸ a²)`. -/
private theorem levelAll_shape_le {c a r s : ℕ} (T e : ℕ) (ha : 1 ≤ a) (hs : 1 ≤ s) (le : r ≤ s) :
    2 ^ T * (levelAll true 1 2 c (2 ^ a) r s 0 + 2) ^ e ≤ 2 ^ (9 * max (2 * c * e) (T + 14 * e) * s ^ 8 * a ^ 2) := by
  have power {i j : ℕ} (h : i ≤ j) : s ^ i ≤ s ^ j := Nat.pow_le_pow_right hs h
  have square : a ≤ a ^ 2 := Nat.le_self_pow two_ne_zero a
  have rank : s ^ 2 * a + s ^ 4 ≤ 2 * s ^ 4 * a := by
    nlinarith [Nat.mul_le_mul_right a (power (by omega : 2 ≤ 4)), Nat.le_mul_of_pos_right (s ^ 4) ha]
  have numbers : 2 ^ a + r + s + 0 + 2 ≤ 2 ^ (5 * s ^ 8 * a ^ 2) := by
    have linear : s ≤ s ^ 8 := Nat.le_self_pow (by omega) s
    have rest : r + s + 3 ≤ 2 ^ (4 * s) := le_trans (by omega) (Nat.lt_two_pow_self (n := 4 * s))
    calc 2 ^ a + r + s + 0 + 2 ≤ 2 ^ a * (r + s + 3) := by nlinarith [Nat.one_le_two_pow (n := a)]
      _ ≤ 2 ^ (a + 4 * s) := pow_add 2 a _ ▸ Nat.mul_le_mul_left _ rest
      _ ≤ _ := Nat.pow_le_pow_right two_pos (by nlinarith [Nat.mul_le_mul linear square, Nat.mul_le_mul hs square])
  refine (levelAll_pow_le T e numbers rank).trans_eq ?_
  rw [← pow_mul, ← pow_add]
  ring_nf

/-- ONE program, told `n = 2^a` and a shape `r × s`, carries out the algorithms `t`, for `r ≤ s` in time
`2^(C s⁸ a²)`. -/
theorem exists_conducts_shape {c : ℕ} {ι : Type} {a r s : ι → ℕ} {t : ι × List Bool → Alg runSig (List Bool)}
    (h : Long.Prompt (shapeCtx c a r s) t) : ∃ᵈ (P : Source) (C : ℕ), ∀ i,
      (2 ^ a i + r i + s i + 2) ^ 4 ≤ P.words [2 ^ a i, r i, s i] ∧ ∃ N,
        (Conducts P [2 ^ a i, r i, s i] N fun x => t (i, x)) ∧
          (1 ≤ a i → 1 ≤ s i → r i ≤ s i → N ≤ 2 ^ (C * s i ^ 8 * a i ^ 2)) := by
  have size_le n κ D m : quasiAll true 1 4 (2 * c) n κ D m ≤ levelAll true 1 2 c n κ D m :=
    le_of_eq_of_le (by simp only [quasiAll]; ring) (sq_quasiAll_le true 1 2 c n κ D m)
  obtain ⟨code, b, leads⟩ := (h.le (top_le_toldAll size_le)).exists_told
  have params n r s : Par.params [n, r, s] = Par.params [n, r, s, 0] := funext fun i => by fin_cases i <;> rfl
  have value n r s : (Par.levelAll true 1 2 c).eval (Par.params [n, r, s]) = levelAll true 1 2 c n r s 0 :=
    params n r s ▸ Par.eval_levelAll ..
  have words n r s : Source.words ⟨code, b, .levelAll true 1 2 c⟩ [n, r, s] = levelAll true 1 2 c n r s 0 :=
    value n r s
  refine ⟨⟨code, b, .levelAll true 1 2 c⟩, _, fun i => ⟨?_, timeAll (hosted code) b true 1 2 c (2 ^ a i) (r i) (s i) 0,
    ?_, fun ha hs le => (mul_timeAt_le ..).trans (levelAll_shape_le _ _ ha hs le)⟩⟩
  · rw [words]
    refine le_trans ?_ (sq_quasiAll_le ..)
    rw [quasiAll, one_mul, mul_pow, ← pow_mul]
    exact Nat.le_mul_of_pos_right _ (by positivity)
  have all : join (2 ^ a i) (r i) + join (s i) 0 ≤ levelAll true 1 2 c (2 ^ a i) (r i) (s i) 0 :=
    (add_le_join ..).trans (le_join_right ..)
  have left := add_le_join (2 ^ a i) (r i)
  have right := add_le_join (s i) 0
  have pos := (a i).two_pow_pos
  simp only [Conducts, Source.reads, words]
  exact (leads ⟨by simp, by simp; omega⟩ (value ..) (params .. ▸ Par.below_levelAll ..) (Par.size_levelAll ..)
    (by rw [timeAll])).imp fun _ leads input => leads (i, input) rfl

theorem prompt_twice {Γ : Ctx} {t : Γ.ι → Alg runSig (List Bool)} (h : Long.Prompt Γ t) :
    Long.Prompt Γ fun i => twice (t i) :=
  h.bind (fun _ _ ⟨_, all, mem⟩ => all _ mem) ((h.le Ctx.Le.refl.ext).map (by poly))

/-- With zero error, two runs fail with probability at most `1/4`. -/
theorem prob_twice {t : Alg runSig (List Bool)} {good : List Bool → Prop}
    (sure : t.Sure runLaws.ans fun l => l = [] ∨ good l) (fail : t.prob runLaws (¬good ·) ≤ 1 / 2) :
    (twice t).prob runLaws (¬good ·) ≤ 1 / 2 * (1 / 2) := by
  refine prob_bind_le_mul fail (fun l out bad => ?_) fun l out isGood => ?_
  · obtain rfl := (sure l out).resolve_right bad
    exact (prob_bind_pure _).le.trans (by simpa only [ite_eq_left] using fail)
  · rintro _ ⟨l', out', rfl⟩
    split_ifs with failed
    · obtain rfl | isGood' := sure l' out'
      exacts [failed ▸ isGood, not_not_intro isGood']
    · exact isGood

/-- A program that runs an algorithm with zero error twice succeeds with probability at least `3/4`. -/
theorem three_quarters_le {s : Source} {ps : List ℕ} {N T m : ℕ} {t : List Bool → Alg runSig (List Bool)}
    (h : Conducts s ps N fun x => twice (t x)) (hT : N ≤ T) (hm : m ≤ 64 * s.words ps) {input : List Crypto.Word}
    {good : BitVec m → Prop} (sure : (t (s.reads ps input)).Sure runLaws.ans fun l => l = [] ∨ good (word m l))
    (fail : (t (s.reads ps input)).prob runLaws (fun l => ¬good (word m l)) ≤ 1 / 2) :
    3 / 4 ≤ outputWeight s.long ps T input good := by
  obtain ⟨_, events, carries⟩ := (h.choose_spec input).carries
  have success := (tsub_le_tsub_left (prob_twice sure fail) 1).trans (carries.law events T m hT hm good)
  have quarter : (1 : ENNReal) - 1 / 2 * (1 / 2) = .ofReal (3 / 4) := by
    rw [show (3 / 4 : ℝ) = 1 - 1 / 2 * (1 / 2) by norm_num, ENNReal.ofReal_sub _ (by norm_num),
      ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_div_of_pos two_pos]
    simp
  rwa [quarter, ENNReal.ofReal_le_ofReal_iff', or_iff_left (by norm_num)] at success

variable {stop : ∀ x : FiltQuery, Alg runSig (Option (x.Chain × x.Cert))}

/-- What `t` surely returns is returned with zero error when `stop` answers the queries. -/
theorem answered_zeroError (hs : Certifies stop) {q₀ : ℕ} {t : Alg filtSig (List Bool)} (asking : Asking t q₀)
    {good : List Bool → Prop} (sure : t.Sure filtAns good) :
    ((answered stop q₀ t).Sure runLaws.ans fun l => l = [] ∨ good l) ∧
      (answered stop q₀ t).prob runLaws (¬good ·) ≤ 1 / 2 := by
  constructor
  · rintro _ ⟨_ | y, out, rfl⟩
    · exact .inl rfl
    · exact .inr (sure _ (asking.sure_queried hs.answers _ out y rfl))
  · refine (prob_bind_pure _).le.trans ((prob_mono ?_).trans (asking.prob_queried hs.answers))
    rintro (_ | y) out bad
    · rfl
    · exact (bad (sure _ (asking.sure_queried hs.answers _ out y rfl))).elim

private theorem quasi_le_two_pow (K d c : ℕ) {a r : ℕ} (ha : 1 ≤ a) (hr : r ≤ 8) :
    Machine.quasi K d c (2 ^ a) r ≤ 2 ^ ((K.size + 4 * d + c) * a ^ 2) := by
  have square : a ≤ a ^ 2 := Nat.le_self_pow two_ne_zero a
  have base : 2 ^ a + r + 2 ≤ 2 ^ (4 * a ^ 2) :=
    calc 2 ^ a + r + 2 ≤ 2 ^ (a + 3) := by
          have : 2 ^ 1 ≤ 2 ^ a := Nat.pow_le_pow_right two_pos ha
          rw [pow_add]
          omega
      _ ≤ _ := Nat.pow_le_pow_right two_pos (by omega)
  have factor : K ≤ 2 ^ (K.size * a ^ 2) :=
    K.lt_size_self.le.trans (Nat.pow_le_pow_right two_pos (Nat.le_mul_of_pos_right _ (by omega)))
  calc Machine.quasi K d c (2 ^ a) r ≤ 2 ^ (K.size * a ^ 2) * (2 ^ (4 * a ^ 2)) ^ d * 2 ^ (c * a ^ 2) := by
        rw [Machine.quasi, Nat.log2_two_pow]
        gcongr
    _ = _ := by
        rw [← pow_mul, ← pow_add, ← pow_add]
        ring_nf

/-- The first row of the answer, `n` numbers of `κ` words, is dropped. -/
theorem _root_.QL.OracularTold.withoutFirstRow {Q k : ℕ} (hQ : 1 ≤ Q) {t : ℕ → ℕ → List Bool → Alg filtSig (List Bool)}
    (h : OracularTold Q k t) : OracularTold Q k (withoutFirstRow t) :=
  have hκ := toldCtx_κ hQ
  have hn := toldCtx_n hQ
  h.map (by poly)

/-- One of two algorithms is run; `K` bounds the ranks of the queries of both. -/
private theorem oracular_either {Γ : Ctx} {n q₀ : Γ.ι → ℕ} {k k' K : ℕ} {t t' : Γ.ι → Alg filtSig (List Bool)}
    {T : Γ.ι → Prop} [∀ i, Decidable (T i)] (hT : Poly Γ T) (h : Oracular Γ n (fun _ => k) q₀ t)
    (h' : Oracular Γ n (fun _ => k') q₀ t') (le : k ≤ K) (le' : k' ≤ K) :
    Oracular Γ n (fun _ => K) q₀ fun i => if T i then t i else t' i := by
  refine ⟨.ite hT h.brisk.weakenSub h'.brisk.weakenSub, fun i => ?_, h.queries, h.pos, fun i => ?_⟩
  all_goals split_ifs
  · exact (h.within i).mono fun _ within => ⟨within.1, within.2.1, within.2.2.1, within.2.2.2.trans le⟩
  · exact (h'.within i).mono fun _ within => ⟨within.1, within.2.1, within.2.2.1, within.2.2.2.trans le'⟩
  · exact h.count i
  · exact h'.count i

variable (stop) in
/-- Told `n = 2^a` and `r`, the program reads at least `Q (2 n + 2)²` words and carries out `t a n` twice, in time
`2^(c a²)`; `t a n` asks at most `1 + a` queries, which are answered by `stop` as in Corollary 9.11. -/
structure RunsTwice (s : Source) (c r Q : ℕ) (t : ℕ → ℕ → List Bool → Alg filtSig (List Bool)) : Prop where
  room a : Q * (2 ^ a + 2 ^ a + 2) ^ 2 ≤ s.words [2 ^ a, r]
  asking a x : Asking (t a (2 ^ a) x) (1 + a)
  conducts a : ∃ N, (Conducts s [2 ^ a, r] N fun x => twice (answered stop (1 + a) (t a (2 ^ a) x))) ∧
    (1 ≤ a → N ≤ 2 ^ (c * a ^ 2))

section
variable {s : Source} {c r Q : ℕ} {t : ℕ → ℕ → List Bool → Alg filtSig (List Bool)} (h : RunsTwice stop s c r Q t)
include h

theorem RunsTwice.mono {Q' : ℕ} (le : Q' ≤ Q) : RunsTwice stop s c r Q' t :=
  { h with room a := (Nat.mul_le_mul_right _ le).trans (h.room a) }

/-- What `t` surely returns is the output with probability at least `3/4`. -/
theorem RunsTwice.output (hs : Certifies stop) {a m : ℕ} (ha : 1 ≤ a) (hm : m ≤ 64 * s.words [2 ^ a, r])
    {good : BitVec m → Prop} {input : List Crypto.Word}
    (sure : (t a (2 ^ a) (inputBits (s.words [2 ^ a, r]) input)).Sure filtAns fun l => good (word m l)) :
    3 / 4 ≤ outputWeight s.long [2 ^ a, r] (2 ^ (c * a ^ 2)) input good :=
  have ⟨_, run, time⟩ := h.conducts a
  have ⟨zeroError, fail⟩ := answered_zeroError hs (h.asking a _) (good := fun l => good (word m l)) sure
  three_quarters_le run (time ha) hm zeroError fail

end

/-- ONE program, told `n = 2^a` and one of three numbers, carries out the algorithm that belongs to this number. -/
theorem exists_runsTwice (hs : Certifies stop) {Q k₁ k₂ k₃ r₁ r₂ r₃ : ℕ} (hQ : 1 ≤ Q)
    {t₁ t₂ t₃ : ℕ → ℕ → List Bool → Alg filtSig (List Bool)} (h₁ : OracularTold Q k₁ t₁) (h₂ : OracularTold Q k₂ t₂)
    (h₃ : OracularTold Q k₃ t₃) (first : r₁ < r₂) (second : r₂ < r₃) (third : r₃ ≤ 8) : ∃ᵈ (s : Source) (c : ℕ),
      RunsTwice stop s c r₁ Q t₁ ∧ RunsTwice stop s c r₂ Q t₂ ∧ RunsTwice stop s c r₃ Q t₃ := by
  let k := max k₁ (max k₂ k₃)
  let d := 8 * max k 2 ^ 2
  have two_le : 2 ≤ d := le_trans (by decide) (Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left (le_max_right k 2) 2))
  let Γ := told ((4 * Q) ^ 2) (2 * d) 2 fun n _ => n = 2 ^ n.log2
  have hn : PolyU Γ fun p => p.1.1 := told_n (Nat.one_le_pow _ _ (by omega)) (by omega)
  have hr : PolyU Γ fun p => p.1.2.1 := told_κ (Nat.one_le_pow _ _ (by omega)) (by omega)
  have up : Γ.Le (toldCtx Q) fun p => ⟨(p.1.1, p.1.1, p.1.2.2), p.2, p.2 ▸ Nat.one_le_two_pow⟩ := by
    refine .of_sz (hn.mk (hn.mk told_bits)).1 (PBd.sz.of_le fun p => Nat.add_le_add_right ?_ _)
    refine Nat.mul_le_mul_right _ ?_
    calc Q ^ 2 * (p.1.1 + p.1.1 + 2) ^ 4 ≤ Q ^ 2 * (2 * (p.1.1 + p.1.2.1 + 2)) ^ 4 := by gcongr; omega
      _ = (4 * Q) ^ 2 * (p.1.1 + p.1.2.1 + 2) ^ 4 := by ring
      _ ≤ _ := by gcongr; omega
  have room : Room Γ (fun p => 2 ^ p.1.1.log2) fun _ => k := .of_level (told_quasi.of_le fun p => by
    rw [Machine.quasi, ← p.2, show 16 * max k 2 ^ 2 = 2 * d by omega]
    exact Nat.mul_le_mul_right _ ((Nat.pow_le_pow_left (by omega) _).trans (Nat.le_mul_of_pos_left _ (by positivity))))
  let t (r a κ x) := if r = r₁ then t₁ a κ x else if r = r₂ then t₂ a κ x else t₃ a κ x
  have short : Oracular Γ (fun p => 2 ^ p.1.1.log2) (fun _ => k) (fun p => 1 + (2 ^ p.1.1.log2).log2) fun p =>
      t p.1.2.1 p.1.1.log2 p.1.1 p.1.2.2 :=
    oracular_either (hr.toPoly.eq (.const r₁)) (h₁.le up) (oracular_either (hr.toPoly.eq (.const r₂)) (h₂.le up)
      (h₃.le up) (le_max_left ..) (le_max_right ..)) (le_max_left ..) (le_max_right ..)
  have size_le n κ : Machine.quasi ((4 * Q) ^ 2) (2 * d) 2 n κ ≤ level (4 * Q) d 1 n κ :=
    calc Machine.quasi ((4 * Q) ^ 2) (2 * d) 2 n κ = Machine.quasi (4 * Q) d 1 n κ ^ 2 := by
          simp only [Machine.quasi]
          ring
      _ ≤ level (4 * Q) d 1 n κ := sq_quasi_le_level ..
  obtain ⟨x, atLevel, conducts⟩ :=
    exists_conducts_two (prompt_twice (prompt_answered (short.prompt_queried hs room))) size_le
  have power a : 2 ^ a = 2 ^ (2 ^ a).log2 := by rw [Nat.log2_two_pow]
  have runs r (small : r ≤ 8) : RunsTwice stop x.source (x.K.size + 4 * x.d + x.c) r Q (t r) := by
    refine ⟨fun a => ?_, fun a y => ?_, fun a => ⟨_, ?_, fun ha =>
      (atLevel.fast _ r).trans (quasi_le_two_pow _ _ _ ha small)⟩⟩
    · rw [atLevel.words]
      refine le_trans ?_ ((Nat.le_mul_of_pos_right _ (by positivity)).trans (quasi_le_level (4 * Q) d 1 _ r))
      calc Q * (2 ^ a + 2 ^ a + 2) ^ 2 ≤ Q * (2 * (2 ^ a + r + 2)) ^ 2 := by gcongr; omega
        _ = 4 * Q * (2 ^ a + r + 2) ^ 2 := by ring
        _ ≤ _ := by gcongr
    · simpa only [Nat.log2_two_pow] using short.asking ⟨(2 ^ a, r, y), power a⟩
    · simpa only [Nat.log2_two_pow] using conducts (2 ^ a) r (power a)
  refine ⟨x.source, x.K.size + 4 * x.d + x.c, ?_, ?_, ?_⟩
  · simpa only [t, ite_true] using runs r₁ (by omega)
  · simpa only [t, first.ne', ite_true, ite_false] using runs r₂ (by omega)
  · simpa only [t, (first.trans second).ne', second.ne', ite_false] using runs r₃ third

end QL.Minimal
