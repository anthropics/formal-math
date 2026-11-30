/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P03.Ranks.Round

/-! # Paper 3, proof of Proposition 20.4: the composition of several applications of Lemma 20.3 -/

public section

namespace QL.P03

open QL.Common Real Alg

/-! ## The ranks and the approximation factors -/

noncomputable instance (l c N : ℕ) (f x : ℚ) : HasApp (roundRank (xi l) c N f x) :=
  inferInstanceAs (HasApp (xi l / 2 * (2 - 1 / x) * (1 - c * logb 2 N / f) * N - c * √N))

section
variable (l c : ℕ) (x : ℚ) (L n : ℕ)

/-- One application of Lemma 20.3, with `ξ = ξ_l`, to `(N_j, f_j)`; `L` stands for `C₁ lg N`. -/
@[expose]
noncomputable def moveStep (s : ℕ × ℚ) : ℕ × ℚ := (⌊app (roundRank (xi l) c s.1 s.2 x) 1 - 1 / 2⌋₊, x * s.2 + L)

/-- Lemma 20.3 applies to `s`, whose rank is at most `b`. -/
structure Applies (b : ℕ) (s : ℕ × ℚ) : Prop where
  range : RoundRange c s.1 s.2 x s.2 x
  lg_le : c * logb 2 s.1 ≤ L
  rank_le : s.1 ≤ b

/-- At most `J` applications lead from `s` to a rank of at least `r` and a factor of at most `2^F`. -/
@[expose] def Reach (b r : ℕ) (F : ℝ) : ℕ → ℕ × ℚ → Prop
  | 0, _ => False
  | J + 1, s => Applies c x L b s ∧ let s' := moveStep l c x L s
    if Again x n s' (moveStep l c x L s') then Reach b r F J s' else r ≤ s'.1 ∧ s'.2 ≤ F

end

variable {x : ℚ} {l c L n r : ℕ} {s : ℕ × ℚ}

theorem moveStep_fst_le {y : ℝ} (hy : 0 ≤ y) (h : roundRank (xi l) c s.1 s.2 x ≤ y) : (moveStep l c x L s).1 ≤ y :=
  floor_app_le hy (by push_cast; linarith)

/-- `N_(j+1)` differs from the bound for `N'` in Lemma 20.3 by at most `2`. -/
theorem sub_le_moveStep_fst : roundRank (xi l) c s.1 s.2 x - 2 ≤ (moveStep l c x L s).1 :=
  le_trans (by push_cast; linarith) (sub_le_floor_app ..)

theorem cast_moveStep_snd : ((moveStep l c x L s).2 : ℝ) = x * s.2 + L := by simp [moveStep]

theorem poly_moveStep {Γ : Ctx} {L : Γ.ι → ℕ} {x : Γ.ι → ℚ} {s : Γ.ι → ℕ × ℚ} (l c : ℕ) (hx : Poly Γ x) (hL : Poly Γ L)
    (hs : Poly Γ s) : Poly Γ fun i => moveStep l c (x i) (L i) (s i) := by
  have ξ : PolyA Γ fun _ => app (xi l) := poly_xiApp (.un_const l) .var
  have : PolyA Γ fun i => app (roundRank (xi l) c (s i).1 (s i).2 (x i)) := show PolyA Γ fun i =>
    app (xi l / 2 * (2 - 1 / x i) * (1 - c * logb 2 (s i).1 / (s i).2) * (s i).1 - c * √(s i).1 : ℝ) by poly
  poly [moveStep]

section
variable {b J : ℕ} {F : ℝ}

theorem Reach.applies (h : Reach l c x L n b r F J s) : Applies c x L b s := by
  cases J
  exacts [h.elim, h.1]

theorem Reach.next (h : Reach l c x L n b r F (J + 1) s) {s'} (e : s' = moveStep l c x L s)
    (again : Again x n s' (moveStep l c x L s')) : Reach l c x L n b r F J s' := by
  subst e
  simpa only [again, ite_true] using h.2

theorem Reach.last (h : Reach l c x L n b r F (J + 1) s) {s'} (e : s' = moveStep l c x L s)
    (done : ¬Again x n s' (moveStep l c x L s')) : r ≤ s'.1 ∧ s'.2 ≤ F := by
  subst e
  simpa only [done, ite_false] using h.2

/-- The ranks up to `N_(j+1)` are in the range of Lemma 20.3. -/
theorem le_roundRank_of_le_moveStep (h₁ : 1 ≤ r) (h : r ≤ (moveStep l c x L s).1) :
    r ≤ roundRank (xi l) c s.1 s.2 x + 1 := by
  have le_max : (r : ℝ) ≤ max 0 (roundRank (xi l) c s.1 s.2 x) :=
    (Nat.cast_le.2 h).trans (moveStep_fst_le (le_max_left ..) (le_max_right ..))
  have pos : (0 : ℝ) < r := mod_cast h₁
  exact ((le_max_iff.1 le_max).resolve_left pos.not_ge).trans (le_add_of_nonneg_right zero_le_one)

theorem Applies.factor_le (h : Applies c x L b s) : x * s.2 + c * logb 2 s.1 ≤ (moveStep l c x L s).2 := by
  rw [cast_moveStep_snd]
  exact add_le_add_right h.lg_le _

theorem Applies.next_le (h : Applies c x L b s) :
    (moveStep l c x L s).1 ≤ 2 * b ∧ |(moveStep l c x L s).2| ≤ 2 * b + L := by
  obtain ⟨⟨-, ⟨le_f, f_le⟩, ⟨le_x, x_le⟩, -⟩, -, rank_le⟩ := h
  have f_nonneg : (0 : ℝ) ≤ s.2 := (RoundRange.lg_nonneg ..).trans le_f
  have rank_le : (s.1 : ℝ) ≤ b := mod_cast rank_le
  have error_mem : 0 ≤ c * logb 2 s.1 / s.2 ∧ c * logb 2 s.1 / s.2 ≤ 1 :=
    ⟨div_nonneg (RoundRange.lg_nonneg ..) f_nonneg, div_le_one_of_le₀ le_f f_nonneg⟩
  have main_le : xi l / 2 * (2 - 1 / x) * (1 - c * logb 2 s.1 / s.2) * s.1 ≤ 2 / 2 * (2 - 0) * (1 - 0) * b := by
    gcongr
    exacts [sub_nonneg.2 error_mem.2, sub_nonneg.2 ((div_le_iff₀ (by linarith)).2 (by linarith)),
      (xi_spec.1 l).2.le, by positivity, error_mem.1]
  constructor
  · rw [← Nat.cast_le (α := ℝ)]
    exact moveStep_fst_le (by positivity) ((sub_le_self _ (by positivity)).trans (by push_cast; linarith))
  · rw [← Rat.cast_le (K := ℝ), Rat.cast_abs, cast_moveStep_snd, abs_of_nonneg (by positivity)]
    push_cast
    nlinarith

theorem Applies.bound_pos (h : Applies (cRound l) x L b s) : 0 < b := by
  have := h.range.rank.trans h.rank_le
  unfold cRound at this
  omega

theorem Applies.calls_le (h : Applies c x L b s) (hc : 2 ≤ c) : s.1 ^ c ≤ b ^ (c + 1) :=
  (Nat.pow_le_pow_left h.rank_le _).trans
    (Nat.pow_le_pow_right (two_pos.trans_le ((hc.trans h.range.rank).trans h.rank_le)) c.le_succ)

end

theorem two_le_cRound (l : ℕ) : 2 ≤ cRound l := by unfold cRound; omega

/-! ## One application -/

/-- The numbers of one application of Lemma 20.3, which leads to the rank `r` and is implemented for the inputs of size
at most `z`. -/
private structure StepAt (l : ℕ) : Type where
  (L b r z : ℕ)
  x : ℚ
  s : ℕ × ℚ
  applies : Applies (cRound l) x L b s
  rank : 1 ≤ r ∧ r ≤ (moveStep l (cRound l) x L s).1

private instance : Enc (StepAt l) :=
  ⟨fun p => enc (UnaryNumber.mk p.s.1, UnaryNumber.mk p.r, UnaryNumber.mk p.z, p.x, p.s.2)⟩

variable [HMode] [Phase] [Among] [Circuits] [Circuits.Built] [HSlot.Listed] [Fact HMode.allow]

/-- One application of Lemma 20.3. -/
private theorem sivpBy_stepAt (l : ℕ) :
    SivpBy (ι := StepAt l) (BySivp (·.s.1) (·.s.2) fun p => p.s.1 ^ cRound l) (·.r)
      (fun p => (moveStep l (cRound l) p.x p.L p.s).2) (fun p => p.s.1 ^ cRound l) (·.z)
      fun p => roundText (thmBBoth l) cB (roundPick cB) p.s.1 p.s.2 p.x p.s.2 p.x p.r := by
  have par : Poly (.of (StepAt l)) fun p => (UnaryNumber.mk p.s.1, UnaryNumber.mk p.r, UnaryNumber.mk p.z, p.x,
      p.s.2) :=
    Poly.self.of_enc fun _ => rfl
  have hN : PolyU (.of (StepAt l)) (·.s.1) := par.fst
  have round := sivpBy_round par.snd.snd.fst ⟨(xi_spec.1 l).1, le_rfl⟩ hN par.snd.fst par.snd.snd.snd.snd
    par.snd.snd.snd.fst (·.applies.range) fun p => ⟨p.rank.1, le_roundRank_of_le_moveStep p.rank.1 p.rank.2⟩
  exact round.mono (fun _ _ h => h) (·.applies.factor_le) (hN.un_pow _) fun _ => le_rfl

/-- The same for numbers that are computed. -/
private theorem sivpBy_moveStep {ι : Type} [Enc ι] {L b r z : ι → ℕ} {x : ι → ℚ} {s : ι → ℕ × ℚ} (hb : PolyU (.of ι) b)
    (hr : PolyU (.of ι) r) (hz : PolyU (.of ι) z) (hx : Poly (.of ι) x) (hs : Poly (.of ι) s)
    (H : ∀ i, Applies (cRound l) (x i) (L i) (b i) (s i))
    (le : ∀ i, 1 ≤ r i ∧ r i ≤ (moveStep l (cRound l) (x i) (L i) (s i)).1) :
    SivpBy (BySivp (fun i => (s i).1) (fun i => (s i).2) fun i => (s i).1 ^ cRound l) r
      (fun i => (moveStep l (cRound l) (x i) (L i) (s i)).2) (fun i => (s i).1 ^ cRound l) z
      fun i => roundText (thmBBoth l) cB (roundPick cB) (s i).1 (s i).2 (x i) (s i).2 (x i) (r i) := by
  have hN : PolyU (.of ι) fun i => (s i).1 := .of_bd hs.fst (hb.bd.of_le fun i => (H i).rank_le)
  exact (sivpBy_stepAt l).comp (φ := fun i => ⟨L i, b i, r i, z i, x i, s i, H i, le i⟩)
    ((hN.mk (hr.mk (hz.mk (hx.mk hs.snd)))).of_enc fun _ => rfl)

end QL.P03

end

namespace QL.P03

open QL.Common Real Alg

variable {l r : ℕ}

/-! ## Several applications

The bounds «are preserved when two reductions are composed». Groups of `2^k` consecutive applications are composed,
so that the programs have a description of length `O(log J)`. -/

/-- The numbers that all applications share; `w` bounds the size of the pairs `(N_j, f_j)`, whose denominators are at
most `2^d`. -/
structure Frame : Type where
  (L n b r d w : ℕ)
  x : ℚ
  F : ℝ
  room : 4 * (b + 2 + L.size + d) + 11 ≤ w

instance : Enc Frame := ⟨fun C => enc (C.L, C.n, UnaryNumber.mk C.b, UnaryNumber.mk C.w, C.x)⟩

/-- A pair `s = (N_j, f_j)`, from which at most `J` applications are left. -/
structure Stage (l : ℕ) (C : Frame) : Type where
  J : ℕ
  s : ℕ × ℚ
  reach : Reach l (cRound l) C.x C.L C.n C.b C.r C.F J s
  den : s.2.den * C.x.den ^ J ≤ 2 ^ C.d

instance {C : Frame} : Enc (Stage l C) := ⟨fun p => enc p.s⟩

namespace Stage

variable {C : Frame} (p : Stage l C)

/-- The pair after the application to `p`. -/
noncomputable abbrev step : ℕ × ℚ := moveStep l (cRound l) C.x C.L p.s

/-- The application to `p` is not the last one. -/
abbrev More : Prop := Again C.x C.n p.step (moveStep l (cRound l) C.x C.L p.step)

/-- The pairs after `p.s`. -/
noncomputable abbrev rest : List (ℕ × ℚ) := laterPairs C.x (moveStep l (cRound l) C.x C.L) C.n p.J p.step

/-- The algorithm from `p` on. -/
noncomputable abbrev text [Circuits] (r : ℕ) : SivpAlg r :=
  roundsText (thmBBoth l) cB (roundPick cB) (cRound l) C.x p.s p.rest r

/-- The implementation of its applications but the last one. -/
abbrev earlier [Circuits] : Construction :=
  earlierRounds (thmBBoth l) cB (roundPick cB) (cRound l) C.x p.s p.rest

theorem J_eq : p.J = p.J - 1 + 1 := by
  obtain ⟨_ | _, _, reach, _⟩ := p
  exacts [reach.elim, rfl]

theorem den_step : p.step.2.den * C.x.den ^ (p.J - 1) ≤ 2 ^ C.d := by
  have den_le : p.step.2.den ≤ p.s.2.den * C.x.den :=
    Nat.le_of_dvd (by positivity) (by simpa [step, moveStep, mul_comm] using Rat.mul_den_dvd C.x p.s.2)
  refine le_trans ?_ (p.J_eq ▸ p.den : p.s.2.den * C.x.den ^ (p.J - 1 + 1) ≤ _)
  rw [pow_succ', ← mul_assoc]
  gcongr

/-- After `2^k` applications, or before the last one if it comes earlier. -/
noncomputable def after : ℕ → Stage l C → Stage l C
  | 0, p => if h : p.More then ⟨p.J - 1, p.step, Reach.next (p.J_eq ▸ p.reach) rfl h, p.den_step⟩ else p
  | k + 1, p => after k (after k p)

/-- The pairs on the way. -/
noncomputable def trail : ℕ → Stage l C → List (ℕ × ℚ)
  | 0, p => if p.More then [p.step] else []
  | k + 1, p => trail k p ++ trail k (after k p)

/-- The unitary implementation of these applications, if there is one at least. -/
noncomputable def links [Circuits] : ℕ → Stage l C → Construction
  | 0, p => (roundText (thmBBoth l) cB (roundPick cB) p.s.1 p.s.2 C.x p.s.2 C.x (p.after 0).s.1).box
      ((p.after 0).s.1 ^ cRound l)
  | k + 1, p => if (after k p).More then
      fun _ _ 𝓢 _ _ 𝓤 => ∃ (a' o' : ℕ) (𝓢' : Socket a' o'), links k p 𝓢 𝓢' ∧ links k (after k p) 𝓢' 𝓤
    else links k p

variable {p} {k : ℕ}

theorem after_of_last (last : ¬p.More) : p.after k = p := by
  induction k with
  | zero => exact dite_eq_right last
  | succ k ih => rw [after, ih, ih]

theorem More.before (h : (p.after k).More) : p.More := by
  by_contra last
  exact last (after_of_last last ▸ h)

theorem More.add_le (h : (p.after k).More) : (p.after k).J + 2 ^ k ≤ p.J := by
  induction k generalizing p with
  | zero => rw [after, dite_eq_left h.before]; exact p.J_eq.ge
  | succ k ih =>
    have second := ih h
    have first := ih (More.before h)
    rw [after]
    omega

theorem last_of_le (le : p.J ≤ 2 ^ k) : ¬(p.after k).More := fun h => by
  have := h.add_le
  have := (p.after k).J_eq
  omega

private theorem leafCount_le_of_rank {s : ℕ × ℚ} (rank : s.1 ≤ 2 * C.b) (factor : |s.2| ≤ 2 * C.b + C.L)
    (den : s.2.den ≤ 2 ^ C.d) : leafCount s ≤ C.w := by
  have sum_le : 2 * C.b + C.L ≤ 2 ^ (C.b + 2 + C.L.size) := by
    have := Nat.mul_le_mul C.b.lt_two_pow_self (Nat.lt_size_self C.L)
    rw [pow_add, pow_add]
    nlinarith
  have first := leafCount_nat_le_of_le ((rank.trans (Nat.le_add_right ..)).trans sum_le)
  have second := leafCount_rat_le_of_le den (factor.trans (mod_cast sum_le))
  have room := C.room
  change leafCount s.1 + leafCount s.2 ≤ _
  omega

theorem leafCount_le : leafCount p.s ≤ C.w := by
  have range := p.reach.applies.range
  have rank := p.reach.applies.rank_le
  have nonneg : (0 : ℝ) ≤ p.s.2 := (RoundRange.lg_nonneg ..).trans range.factor.1
  refine leafCount_le_of_rank (by omega) ?_ ((Nat.le_mul_of_pos_right _ (by positivity)).trans p.den)
  rw [abs_of_nonneg (mod_cast nonneg)]
  exact le_trans (mod_cast range.factor.2) (mod_cast by omega : (p.s.1 : ℚ) ≤ _)

theorem bitlen_step_le : leafCount p.step ≤ C.w :=
  leafCount_le_of_rank p.reach.applies.next_le.1 p.reach.applies.next_le.2
    ((Nat.le_mul_of_pos_right _ (by positivity)).trans p.den_step)

theorem More.after_zero (h : p.More) : (p.after 0).J = p.J - 1 ∧ (p.after 0).s = p.step := by
  rw [after, dite_eq_left h]
  exact ⟨rfl, rfl⟩

theorem trail_eq_nil : p.trail k = [] ↔ ¬p.More := by
  induction k generalizing p with
  | zero => simp [trail]
  | succ k ih =>
    rw [trail, List.append_eq_nil_iff, ih, ih]
    exact and_iff_left_of_imp fun last => mt More.before last

theorem getLastD_trail : (p.trail k).getLastD p.s = (p.after k).s := by
  induction k generalizing p with
  | zero => by_cases h : p.More <;> simp [trail, after, h]
  | succ k ih => rw [trail, after, ← ih, ← ih, List.getLastD_eq_getLast?, List.getLast?_append]; grind

theorem length_trail_le : (p.trail k).length ≤ 2 ^ k := by
  induction k generalizing p with
  | zero => by_cases h : p.More <;> simp [trail, h]
  | succ k ih => exact List.length_append.trans_le ((add_le_add ih ih).trans_eq (by ring))

theorem More.length_trail (h : (p.after k).More) : (p.trail k).length = 2 ^ k := by
  induction k generalizing p with
  | zero => simp [trail, h.before]
  | succ k ih => rw [trail, List.length_append, ih h, ih (More.before h), pow_succ, mul_two]

/-- The two halves of the list. -/
theorem halves : (p.trail (k + 1)).take (2 ^ k) = p.trail k ∧ (p.trail (k + 1)).drop (2 ^ k) = (p.after k).trail k := by
  by_cases h : (p.after k).More
  · exact ⟨List.take_left' h.length_trail, List.drop_left' h.length_trail⟩
  · rw [trail, trail_eq_nil.2 h, List.append_nil]
    exact ⟨List.take_of_length_le length_trail_le, List.drop_of_length_le length_trail_le⟩

theorem More.rest_eq (h : p.More) : p.rest = p.step :: (p.after 0).rest := by
  rw [rest, rest, step, step, h.after_zero.1, h.after_zero.2, p.J_eq, laterPairs]
  exact ite_eq_left h

theorem rest_of_last (last : ¬p.More) : p.rest = [] := by
  rw [rest, p.J_eq, laterPairs]
  exact ite_eq_right last

/-- The bound for the number of applications is not reached. -/
theorem length_rest_lt : p.rest.length < p.J := by
  induction e : p.J generalizing p with
  | zero => exact absurd (e ▸ p.J_eq) (by decide)
  | succ J ih =>
    by_cases h : p.More
    · rw [h.rest_eq]
      exact Nat.succ_lt_succ (ih (h.after_zero.1.trans (by omega)))
    · simp [rest_of_last h]

theorem rest_eq : p.rest = p.trail k ++ (p.after k).rest := by
  induction k generalizing p with
  | zero =>
    by_cases h : p.More
    · rw [h.rest_eq, trail, ite_eq_left h]
      rfl
    · rw [after_of_last h, trail, ite_eq_right h]
      rfl
  | succ k ih => rw [trail, after, List.append_assoc, ← ih, ← ih]

theorem rest_eq_trail (le : p.J ≤ 2 ^ k) : p.rest = p.trail k := by
  rw [rest_eq (k := k), rest_of_last (last_of_le le), List.append_nil]

variable {a o a₁ o₁ a₂ o₂ : ℕ} {𝓢 : Socket a₁ o₁} {𝓢' : Socket a₂ o₂}

/-- The implementation of the later applications calls that of the earlier ones. -/
theorem More.earlier [Circuits] (h : p.More) (built : p.links k 𝓢 𝓢') {𝓤 : Socket a o}
    (rest : (p.after k).earlier 𝓢' 𝓤) : p.earlier 𝓢 𝓤 := by
  induction k generalizing p a₁ o₁ a₂ o₂ with
  | zero =>
    rw [links, h.after_zero.2] at built
    rw [Stage.earlier, h.after_zero.2] at rest
    rw [Stage.earlier, h.rest_eq]
    exact ⟨_, _, _, built, rest⟩
  | succ k ih =>
    rw [links] at built
    split at built
    · obtain ⟨_, _, _, first, second⟩ := built
      exact ih h first (ih ‹_› second rest)
    · exact ih h built (by rwa [after, after_of_last ‹_›] at rest)

theorem More.earlier_of_le [Circuits] (h : p.More) (le : p.J ≤ 2 ^ k) (built : p.links k 𝓢 𝓢') : p.earlier 𝓢 𝓢' :=
  h.earlier built (by rw [Stage.earlier, rest_of_last (last_of_le le)]; rfl)

theorem More.text_eq [Circuits] (h : p.More) (le : p.J ≤ 2 ^ k) :
    ((p.after k).text r).afterWriting [20, 4, 4] p.earlier = p.text r := by
  have last : p.rest.getLastD p.s = (p.after k).s := by rw [rest_eq_trail le, getLastD_trail]
  have ne : p.rest ≠ [] := h.rest_eq ▸ List.cons_ne_nil _ _
  simp only [text, roundsText, rest_of_last (last_of_le le), last, ne, List.getLastD_nil, ite_true, ite_false]

/-! ### The loop that computes the pairs -/

variable (l C) in
/-- One round: the pair at hand, if the loop has not ended, and the pairs so far. -/
noncomputable def turn (z : Option (ℕ × ℚ) × List (ℕ × ℚ)) : Option (ℕ × ℚ) × List (ℕ × ℚ) :=
  z.1.elim z fun s => let s' := moveStep l (cRound l) C.x C.L s
    if Again C.x C.n s s' then (some s', z.2 ++ [s]) else (none, z.2)

theorem iterate_turn (J : ℕ) (o : Option (ℕ × ℚ)) (u) : ((turn l C)^[J] (o, u)).2 =
    u ++ o.elim [] (laterPairs C.x (moveStep l (cRound l) C.x C.L) C.n J) := by
  induction J generalizing o u with
  | zero => cases o <;> simp [laterPairs]
  | succ J ih =>
    rw [Function.iterate_succ_apply]
    cases o with
    | none => exact ih none u
    | some s =>
      simp only [turn, Option.elim_some, laterPairs]
      split_ifs <;> simp [ih]

theorem leafCount_turn_le (p : Stage l C) (j : ℕ) : let z := (turn l C)^[j] (some p.step, [])
    (∀ s ∈ z.1, ∃ p' : Stage l C, s = p'.step) ∧ leafCount z.2 ≤ j * C.w + 1 := by
  induction j with
  | zero => exact ⟨fun _ e => ⟨p, (Option.some.inj e).symm⟩, by simp [leafCount]⟩
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    generalize (turn l C)^[j] (some p.step, []) = z at ih ⊢
    obtain ⟨_ | s, u⟩ := z
    · exact ⟨ih.1, ih.2.trans (by gcongr; omega)⟩
    obtain ⟨p', rfl⟩ := ih.1 s rfl
    simp only [turn, Option.elim_some]
    split_ifs with more
    · refine ⟨fun _ e => ⟨p'.after 0, ?_⟩, ?_⟩
      · rw [step, (More.after_zero more).2]
        exact (Option.some.inj e).symm
      · have both := leafCount_append u [p'.step]
        have last : leafCount [p'.step] ≤ C.w + 1 := Nat.succ_le_succ bitlen_step_le
        have before : leafCount u ≤ j * C.w + 1 := ih.2
        change leafCount (u ++ [p'.step]) ≤ _
        rw [add_mul]
        omega
    · exact ⟨nofun, ih.2.trans (by gcongr; omega)⟩

end Stage

/-- The shared numbers and a pair. -/
abbrev Stop (l : ℕ) : Type := Σ C : Frame, Stage l C

namespace Stop

noncomputable abbrev after (k : ℕ) (q : Stop l) : Stop l := ⟨q.1, q.2.after k⟩

section
variable {Γ : Ctx} {q : Γ.ι → Stop l} (hq : Poly Γ q)
include hq

theorem numbers :
    Poly Γ fun i => ((q i).1.L, (q i).1.n, UnaryNumber.mk (q i).1.b, UnaryNumber.mk (q i).1.w, (q i).1.x) :=
  hq.sigma_fst.of_enc fun _ => rfl

theorem pair : Poly Γ fun i => (q i).2.s := by poly

theorem bound : PolyU Γ fun i => (q i).1.b := (numbers hq).snd.snd.fst

theorem ratio : Poly Γ fun i => (q i).1.x := (numbers hq).snd.snd.snd.snd

theorem room : PBd Γ fun i => (q i).1.w := PolyU.bd (numbers hq).snd.snd.snd.fst

theorem rank : PolyU Γ fun i => (q i).2.s.1 :=
  .of_bd (pair hq).fst ((bound hq).bd.of_le fun i => (q i).2.reach.applies.rank_le)

/-- The later pair is the last one in the list. -/
theorem moved {k : ℕ} (h : Poly Γ fun i => (q i).2.trail k) : Poly Γ fun i => (q i).after k :=
  have last := (h.list_getLastD (pair hq)).congr fun _ => Stage.getLastD_trail
  (hq.sigma_fst.mk (last.resize ((room hq).of_le fun _ => Stage.leafCount_le))).of_enc fun _ => rfl

/-- Each pair is computed once, from the preceding one. -/
theorem rest {J : ℕ} (hJ : ∀ i, (q i).2.J = J) (first : Poly Γ fun i => (q i).2.step) :
    Poly Γ fun i => (q i).2.rest := by
  have loop : Poly Γ fun i => (Stage.turn l (q i).1)^[J] (some (q i).2.step, []) := by
    refine .iterate (.un_const J) (first.some.mk .nil) ?_
      (.of_le (((PBd.const (J + 1)).mul (room hq)).add (.const 3)) ?_)
    · have hx := ratio hq
      have hL : Poly Γ fun i => (q i).1.L := (numbers hq).fst
      have hn : Poly Γ fun i => (q i).1.n := (numbers hq).snd.fst
      refine .option_elim Poly.var.fst Poly.var.weakenSub ?_
      refine (poly_moveStep l (cRound l) hx.weaken.weaken hL.weaken.weaken .var).share ?_
      keep next
      poly
    · rintro i _ ⟨j, le, rfl⟩
      obtain ⟨held, listed⟩ := (q i).2.leafCount_turn_le j
      generalize (Stage.turn l (q i).1)^[j] (some (q i).2.step, []) = z at held listed
      have pair : leafCount z.1 ≤ (q i).1.w + 2 := by
        obtain ⟨_ | s, _⟩ := z
        · exact Nat.le_add_left ..
        · obtain ⟨p, rfl⟩ := held s rfl
          exact (Nat.add_comm ..).trans_le (Nat.add_le_add_right Stage.bitlen_step_le 2)
      change leafCount z.1 + leafCount z.2 ≤ _
      nlinarith [Nat.mul_le_mul_right (q i).1.w le]
  exact loop.snd.congr fun i => (Stage.iterate_turn ..).trans (by rw [← hJ i]; rfl)

end

/-- A pair to which the lemma is applied, not for the last time, with the records of the next `2^k` pairs. -/
structure Noted (l k : ℕ) : Type where
  stop : Stop l
  more : stop.2.More

noncomputable instance {k : ℕ} : Enc (Noted l k) := ⟨fun q => enc (q.stop, q.stop.2.trail k)⟩

theorem Noted.given {k : ℕ} : Poly (.of (Noted l k)) fun q => (q.stop, q.stop.2.trail k) :=
  Poly.self.of_enc fun _ => rfl

variable {ι : Type} [Enc ι]

/-- The box is a solver for the pair of `q`. -/
abbrev Given (q : ι → Stop l) : Cond ι :=
  BySivp (fun i => (q i).2.s.1) (fun i => (q i).2.s.2) fun i => (q i).2.s.1 ^ cRound l

variable [HMode] [Phase] [Among]

/-- A solver for the pair of `q` yields one for the pair of `q'`. -/
abbrev Passes (q q' : ι → Stop l) (c : ι → ℕ) (B : ι → Construction) : Prop :=
  ToBox (Given q) (Given q') c (fun i => (q' i).2.s.1 ^ cRound l) B

theorem Passes.congr {q q' q'' : ι → Stop l} {c B} (h : Passes q q' c B) (e : ∀ i, q' i = q'' i) :
    Passes q q'' c B := funext e ▸ h

variable [Circuits] [Circuits.Built] [HSlot.Listed] [Fact HMode.allow]

/-- The implementation of at most `2^k` applications, none of which is the last one; the pairs are read from their
records. -/
theorem passes (k : ℕ) : Passes (ι := Noted l k) (·.stop) (·.stop.after k)
    (fun q => q.stop.1.b ^ ((cRound l + 1) * 2 ^ k)) fun q => q.stop.2.links k := by
  have here (k) : Poly (.of (Noted l k)) (·.stop) := Noted.given.fst
  have later (k) : Poly (.of (Noted l k)) (·.stop.after k) := moved (here k) Noted.given.snd
  have hc (k) := (bound (here k)).un_pow ((cRound l + 1) * 2 ^ k)
  induction k with
  | zero =>
    have next (q : Noted l 0) : (q.stop.2.after 0).s = q.stop.2.step := q.more.after_zero.2
    have two_le (q : Noted l 0) : 2 ≤ (q.stop.2.after 0).s.1 :=
      (two_le_cRound l).trans (q.stop.2.after 0).reach.applies.range.rank
    have round := sivpBy_moveStep (bound (here 0)) (rank (later 0)) ((rank (later 0)).un_pow (cRound l))
      (ratio (here 0)) (pair (here 0)) (·.stop.2.reach.applies)
      fun q => ⟨one_le_two.trans (two_le q), (congrArg (·.1) (next q)).le⟩
    have calls (q : Noted l 0) : q.stop.2.s.1 ^ cRound l ≤ q.stop.1.b ^ ((cRound l + 1) * 2 ^ 0) := by
      simpa using q.stop.2.reach.applies.calls_le (two_le_cRound l)
    exact (round.mono (fun _ _ h => h) (fun q => by rw [next]) (hc 0) calls).solver two_le
  | succ k ih =>
    have earlier : Poly (.of (Noted l (k + 1))) (·.stop.2.trail k) :=
      ((Poly.const _).list_take Noted.given.snd).congr fun _ => Stage.halves.1
    have further : Poly (.of (Noted l (k + 1))) fun q => (q.stop.2.after k).trail k :=
      ((Poly.const _).list_drop Noted.given.snd).congr fun _ => Stage.halves.2
    let R (q : Noted l (k + 1)) := (q.stop.after k).2.More
    have hR : Poly (.of _) R := further.list_eq_nil.not.congr_iff fun _ => Stage.trail_eq_nil.not.trans not_not
    have half := ih.comp (φ := fun q : Noted l (k + 1) => ⟨q.stop, q.more⟩)
      (((here _).mk earlier).of_enc fun _ => rfl)
    refine ToBox.dite hR (hc (k + 1)) ((rank (later (k + 1))).un_pow (cRound l)) ?_ ?_
    · have first := half.comp (φ := fun q : {q // R q} => q.1) poly_sub_val
      have second := ih.comp (φ := fun q : {q // R q} => ⟨q.1.stop.after k, q.2⟩)
        ((poly_on ((moved (here _) earlier).mk further)).of_enc fun _ => rfl)
      have both := second.fill first fun _ _ _ _ => Solver.sivp_emb
      refine (both.mono (fun _ _ h => h) (fun _ _ h => h) (polyU_on (hc _)) fun q => ?_).built
        fun q _ _ _ _ _ _ built => by rwa [Stage.links, ite_eq_left q.2]
      exact (pow_add ..).ge.trans_eq (by congr 1; ring)
    · have only : Passes (ι := {q // ¬R q}) (·.1.stop) (·.1.stop.after k) (·.1.stop.1.b ^ ((cRound l + 1) * 2 ^ k))
          (·.1.stop.2.links k) := half.comp (φ := fun q : {q // ¬R q} => q.1) poly_sub_val
      have same (q : {q // ¬R q}) : q.1.stop.after k = q.1.stop.after (k + 1) :=
        congrArg (Sigma.mk _) (Stage.after_of_last q.2).symm
      refine ((only.congr same).mono (fun _ _ h => h) (fun _ _ h => h) (polyU_on (hc _)) fun q => ?_).built
        fun q _ _ _ _ _ _ built => by rwa [Stage.links, ite_eq_right q.2]
      exact Nat.pow_le_pow_right q.1.stop.2.reach.applies.bound_pos (by gcongr; omega)

/-- The last application. -/
theorem sivpBy_last {q : ι → Stop l} {z : ι → ℕ} (hq : Poly (.of ι) q) (hr : PolyU (.of ι) fun i => (q i).1.r)
    (hz : PolyU (.of ι) z) (pos : ∀ i, 1 ≤ (q i).1.r) (last : ∀ i, ¬(q i).2.More) :
    SivpBy (Given q) (fun i => (q i).1.r) (fun i => (q i).1.F) (fun i => (q i).1.b ^ (cRound l + 1)) z
      fun i => (q i).2.text (q i).1.r := by
  have ends i := Reach.last ((q i).2.J_eq ▸ (q i).2.reach) rfl (last i)
  have round := sivpBy_moveStep (bound hq) hr hz (ratio hq) (pair hq) (fun i => (q i).2.reach.applies)
    fun i => ⟨pos i, (ends i).1⟩
  have only := round.mono (fun _ _ h => h) (fun i => (ends i).2) ((bound hq).un_pow _)
    fun i => (q i).2.reach.applies.calls_le (two_le_cRound l)
  exact only.congr fun i => by rw [Stage.text, Stage.rest_of_last (last i)]; rfl

end Stop

open Stop in
/-- The composition of at most `J ≤ 2^k` reductions, each of which calls the preceding algorithm; «the same bounds hold
for the composition». -/
public theorem sivpBy_reach [HMode] [Phase] [Among] [Circuits] [Circuits.Built] [HSlot.Listed] [Fact HMode.allow]
    (J k : ℕ) (hJ : J ≤ 2 ^ k) {ι : Type} [Enc ι] {L n b r z : ι → ℕ} {x : ι → ℚ} {s : ι → ℕ × ℚ} {F : ι → ℝ}
    (hL : Poly (.of ι) L) (hn : Poly (.of ι) n) (hb : PolyU (.of ι) b) (hr : PolyU (.of ι) r) (hz : PolyU (.of ι) z)
    (hx : Poly (.of ι) x) (hs : Poly (.of ι) s) (pos : ∀ i, 1 ≤ r i)
    (first : Poly (.of ι) fun i => moveStep l (cRound l) (x i) (L i) (s i))
    (H : ∀ i, Reach l (cRound l) (x i) (L i) (n i) (b i) (r i) (F i) J (s i)) :
    SivpBy (BySivp (fun i => (s i).1) (fun i => (s i).2) fun i => (s i).1 ^ cRound l) r F
      (fun i => b i ^ ((cRound l + 1) * (2 ^ k + 1))) z fun i =>
        let next := moveStep l (cRound l) (x i) (L i)
        .stored [20, 4, 3] (laterPairs (x i) next (n i) J (next (s i))) fun later => .provided (later.length < J)
          (roundsText (thmBBoth l) cB (roundPick cB) (cRound l) (x i) (s i) later (r i)) := by
  let d i := leafCount (s i).2 + J * leafCount (x i)
  have den i : (s i).2.den * (x i).den ^ J ≤ 2 ^ d i := by
    rw [pow_add, mul_comm J, pow_mul]
    gcongr <;> exact den_le_of_leafCount le_rfl
  let q i : Stop l := ⟨⟨L i, n i, b i, r i, d i, _, x i, F i, le_rfl⟩, J, s i, H i, den i⟩
  have hw : PolyU (.of ι) fun i => 4 * (b i + 2 + (L i).size + d i) + 11 := by poly [d]
  have hq : Poly (.of ι) q := ((hL.mk (hn.mk (hb.mk (hw.mk hx)))).mk hs).of_enc fun _ => rfl
  let v i := (q i).2.rest
  refine .stored (v := v) [20, 4, 3] (rest hq (fun _ => rfl) first) (.provided ?_ fun _ => (q _).2.length_rest_lt)
  have par : (Ctx.of (Recorded v)).Le (.of ι) (·.1.1) := Recorded.le
  have later : Poly (.of (Recorded v)) fun p => (q p.1.1).2.trail k :=
    Recorded.read.congr fun _ => Stage.rest_eq_trail hJ
  replace hq := hq.le par
  replace hr := hr.le par
  replace hz := hz.le par
  have hc := (hb.le par).un_pow ((cRound l + 1) * (2 ^ k + 1))
  let R (p : Recorded v) := (q p.1.1).2.More
  refine .dite (R := R) (later.list_eq_nil.not.congr_iff fun _ => Stage.trail_eq_nil.not.trans not_not) hc hz ?_ ?_
  · have last := sivpBy_last (ι := {p // R p}) (poly_on (moved hq later)) (polyU_on hr) (polyU_on hz)
      (fun _ => pos _) fun _ => Stage.last_of_le hJ
    have start : Poly (.of {p // R p}) fun p => (⟨q p.1.1.1, p.2⟩ : Noted l k) :=
      (poly_on (hq.mk later)).of_enc fun _ => rfl
    have calls i : b i ^ (cRound l + 1) * b i ^ ((cRound l + 1) * 2 ^ k) ≤ b i ^ ((cRound l + 1) * (2 ^ k + 1)) :=
      le_of_eq (by ring)
    obtain ⟨_, _, earlier⟩ := ((passes k).comp start).built (B' := fun p => (q p.1.1.1).2.earlier)
      fun p _ _ _ _ _ _ => p.2.earlier_of_le hJ
    have chain := last.afterWriting [20, 4, 4] earlier fun _ _ _ _ => Solver.sivp_emb
    exact (chain.mono (fun _ _ h => h) (fun _ => le_rfl) (polyU_on hc) fun _ => calls _).congr fun p => p.2.text_eq hJ
  · refine (sivpBy_last (poly_on hq) (polyU_on hr) (polyU_on hz) (fun _ => pos _) (·.2)).mono (fun _ _ h => h)
      (fun _ => le_rfl) (polyU_on hc) fun p => ?_
    exact Nat.pow_le_pow_right (H _).applies.bound_pos (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))

end QL.P03
