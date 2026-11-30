/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P02.CoinsTime.Time
public import QL.P02.Tower.Inv
import QL.Num.Logs.Basic
import QL.Comb.List.Split

/-! # Paper 2, proof of Proposition 11.6: the states of Algorithm 11.8 for every oracle, sizes, numbers of calls -/

public section

open scoped ENNReal

namespace QL.P02.Tw

open Alg Real

variable {n m q : ℕ} (T : Tw n m q)

/-- `q + d √m β √(R₀ + j_*)` -/
@[expose] noncomputable def normBd : ℝ := q + T.d * (√m * √T.bsq * √(T.R 0 + T.js))

/-- An integer that is at least `normBd q^E₀`. -/
@[expose] noncomputable def cap : ℤ := T.d * m * q * (T.ϱ₀ ^ 2 + T.js + 1) * q ^ T.E 0

/-- The entries are bounded. -/
@[expose] def Fits (c : T.ZV) : Prop := ∀ l, |c l| ≤ T.cap

/-- A list has polynomial size. -/
structure ListOk (Q : List T.ZV) : Prop where
  length : Q.length ≤ T.p
  fits : ∀ y ∈ Q, T.Fits y

section
variable (a : Input n T.modulus)

/-- `w` is the vector of an attempt for `l ∈ I_j` with the batch number `β` after `i` stages have succeeded. -/
@[expose] def Holds (P : List T.Led) (β j : ℕ) (l : Fin T.mb) (i : ℕ) (w : T.ZV) : Prop :=
  ∃ s, T.Batch (a.read q ∘ T.lift j l) P β (min (i * T.a₀) T.a) s ∧ s.1 = i ∧ w = T.start j l + s.2.1

/-- `Q` is the list of level `j` after the attempts for the indices in `L`. -/
@[expose] def Lists (P : List T.Led) (j : ℕ) (log : T.Log) (L : List (Fin T.mb)) (Q : List T.ZV) : Prop :=
  ∃ o, T.Lev (a.read q) P j log L o ∧ Q = T.vectors o.1

/-- `Q` is the list of level `k`, which is complete. -/
@[expose] def Completes (k : ℕ) (Q : List T.ZV) : Prop := ∃ S, T.Run (a.read q) k S ∧ S.1 = k ∧ Q = T.vectors S.2.1

end

variable {T} {E : T.Sym → Fin n → ZMod q} {P : List T.Led} {β k j i τ : ℕ} {s : T.Att}
  {log : T.Log} {a : Input n T.modulus} {l : Fin T.mb} {w : T.ZV} {L : List (Fin T.mb)} {Q : List T.ZV}

/-! ## The sizes of the vectors -/

/-- `‖ŷ‖² ≤ R_j ≤ R₀ + j` -/
private theorem Ready.norm_le (hP : T.Ready j P) {y} (hy : y ∈ P) : ‖hat T.width y.2‖ ≤ √(T.R 0 + T.js) := by
  have rat : T.normHat y.2 ≤ T.R 0 + T.js := by grw [(hP.member y hy).norm, hP.valid.R_le, hP.le]
  refine le_sqrt_of_sq_le ?_
  rw [← normHat_eq]
  exact_mod_cast rat

/-- P02, proof of Proposition 11.6: the bound for the vectors of the lists. -/
theorem Ready.norm_le_normBd (hP : T.Ready j P) {y} (hy : y ∈ P) : ‖hat T.width y.2‖ ≤ T.normBd := by
  logs [normBd, hP.norm_le hy, hP.valid.two_le_m, hP.valid.one_le, hP.valid.two_le_d]

/-- `|c_l| ≤ ‖ĉ‖ q^E₀` -/
theorem Valid.abs_le_norm_hat [NeZero q] (hT : T.Valid) (c : T.ZV) (l) : |(c l : ℝ)| ≤ ‖hat T.width c‖ * q ^ T.E 0 := by
  have width_pos : (0 : ℝ) < T.width l := mod_cast hT.width_pos l
  have le_width : 1 / (q : ℝ) ^ T.E 0 ≤ T.width l := by simpa [rs] using (Rat.cast_le (K := ℝ)).2 (hT.width_mem l).1
  rw [← div_le_iff₀ (by positivity [NeZero.pos q])]
  calc |(c l : ℝ)| / q ^ T.E 0 ≤ |(c l : ℝ)| * T.width l := by grw [div_eq_mul_one_div, le_width]
    _ = ‖hat T.width c l‖ := by simp [hat, -Rat.norm_cast_real, abs_of_pos width_pos]
    _ ≤ ‖hat T.width c‖ := PiLp.norm_apply_le ..

theorem Valid.fits [NeZero q] (hT : T.Valid) {c : T.ZV} (h : ‖hat T.width c‖ ≤ T.normBd) : T.Fits c := by
  intro l
  have β_le : √T.bsq ≤ q := by logs [hT.lt]
  have root_le : √(T.R 0 + T.js) ≤ T.ϱ₀ ^ 2 + T.js := by
    rw [R]
    exact_mod_cast sqrt_natCast_le (T.ϱ₀ ^ 2 + T.js)
  have q_le : (q : ℝ) ≤ T.d * m * q := by logs [hT.two_le_d, hT.two_le_m]
  have real : |(c l : ℝ)| ≤ T.cap :=
    calc |(c l : ℝ)| ≤ (q + T.d * (m * q * (T.ϱ₀ ^ 2 + T.js))) * q ^ T.E 0 := by
          grw [hT.abs_le_norm_hat, h, normBd, sqrt_natCast_le, β_le, root_le]
      _ ≤ (T.d * m * q + T.d * (m * q * (T.ϱ₀ ^ 2 + T.js))) * q ^ T.E 0 := by gcongr
      _ = T.cap := by
        rw [cap]
        push_cast
        ring
  exact_mod_cast real

theorem Ready.listOk [NeZero q] (hP : T.Ready j P) : T.ListOk (T.vectors P) :=
  ⟨by simp [hP.len], List.forall_mem_map.2 fun _ hy => hP.valid.fits (hP.norm_le_normBd hy)⟩

variable [NeZero q] [NeZero m]

section
variable (hP : T.Ready j P) (hβ : β < T.μ)
include hP hβ

private theorem Batch.norm_le_stages (h : T.Batch E P β k s) (hk : k ≤ T.a) :
    ‖hat T.width s.2.1‖ ≤ T.d * (√m * √T.bsq * √(T.R 0 + T.js)) := by
  refine (h.norm_le (R := √(T.R 0 + T.js)) (fun i hi t => ⟨?_, hP.dvd_tuple hβ (hi.trans_le hk) t⟩) hk).trans
    ?_
  · obtain ⟨y, hy, e⟩ := hP.tuple hβ (hi.trans_le hk) t
    exact e ▸ hP.norm_le hy
  · gcongr
    exact (h.le hP.valid hk).1

/-- P02, proof of Proposition 11.6: the bound for the vectors `w` of the attempts. -/
theorem Batch.norm_le_normBd (h : T.Batch E P β k s) (hk : k ≤ T.a) {l : Fin T.mb} (hl : T.level l = j + 1) :
    ‖hat T.width (T.start (j + 1) l + s.2.1)‖ ≤ T.normBd := by
  have start_le : ‖hat T.width (T.start (j + 1) l)‖ ≤ q := by
    rw [hat_start hl, PiLp.norm_single]
    split_ifs <;> simp [NeZero.one_le]
  grw [hat_add, norm_add_le, start_le, h.norm_le_stages hP hβ hk, normBd]

theorem Holds.fits (h : T.Holds a P β (j + 1) l i w) (hl : T.level l = j + 1) : T.Fits w := by
  obtain ⟨s, batch, -, rfl⟩ := h
  exact hP.valid.fits (batch.norm_le_normBd hP hβ (min_le_right ..) hl)

omit hβ in
theorem Lists.listOk (h : T.Lists a P (j + 1) log L Q) (lev : ∀ l ∈ L, T.level l = j + 1) : T.ListOk Q := by
  obtain ⟨o, h, rfl⟩ := h
  refine ⟨(List.length_map _).trans_le (h.length_le.trans ?_), List.forall_mem_map.2 fun y hy l => ?_⟩
  · unfold target
    split_ifs
    exacts [le_rfl, hP.valid.μ_pos.trans_le hP.valid.μ_le_p]
  · obtain ⟨hl, β, hβ, s, hs, -, e⟩ := h.result y hy
    have fits := hP.valid.fits (hs.norm_le_normBd hP hβ le_rfl (lev _ hl)) l
    rw [e, Tw.result, kept]
    split_ifs
    exacts [(Int.abs_ediv_le_abs ..).trans fits, fits]

end

theorem Completes.listOk (hT : T.Valid) (h : T.Completes a k Q) (hk : k ≤ T.js + 1) : T.ListOk Q := by
  obtain ⟨S, run, complete, rfl⟩ := h
  obtain le | rfl := hk.eq_or_lt.symm.imp_left Nat.le_of_lt_succ
  · exact (run.ready hT complete le).listOk
  · obtain ⟨S', run', complete', lev, -⟩ := run.of_complete complete
    exact Lists.listOk (run'.ready hT complete' le_rfl) ⟨_, lev, rfl⟩ fun _ => mem_indices.1

/-! ## The states of the algorithm, for every oracle -/

variable {b : Matrix (Fin n) (Fin m) (ZMod q) → ℕ}

theorem one_le_range (unit : Bool) : 1 ≤ if unit then (units q).length else q := by
  split_ifs
  exacts [length_units_pos, NeZero.pos q]

private theorem sure_pairText : (pairText n m q (units q)).Sure (idealAns n b) fun x => IsUnit (x.2 x.1) := by
  rintro _ ⟨i, -, φ, hφ, -, -, rfl⟩
  obtain ⟨u, hu, e⟩ := out_tab hφ (Fin.ofNat m i)
  have lt : u < (units q).length := by simpa using hu (one_le_range _)
  change IsUnit (φ _)
  rw [show φ _ = _ from e]
  simpa [lt] using (mem_units.1 (List.getElem_mem lt)).2

private theorem sure_iteration (h : T.Batch (a.read q ∘ T.lift j l) P β k s) (stage : s.1 + 1 = T.stage k) :
    (T.iteration (units q) a (T.stage k) (T.start j l + s.2.1) (T.tuple P β k)).Sure (idealAns n b) fun o => ∀ w ∈ o,
      ∃ s', T.Batch (a.read q ∘ T.lift j l) P β (k + 1) s' ∧ s'.1 = s.1 + 1 ∧ w = T.start j l + s'.2.1 := by
  rintro _ ⟨ς, -, x, hx, _, ⟨-, -, rfl⟩, o, -, -, -, rfl⟩ w hw
  obtain ⟨z, hit, rfl⟩ := Option.mem_map.1 hw
  refine ⟨_, h.succ (.inr ⟨stage, ς, x, o, sure_pairText x hx, rfl⟩), ?_⟩
  rw [inst_syms, next, Option.mem_def.1 hit]
  exact ⟨rfl, add_assoc ..⟩

/-- One round of the loop over the stages. -/
theorem sure_stageText (hT : T.Valid) {u v} (e : List.range' 1 T.d = u ++ τ :: v) (h : T.Holds a P β j l u.length w) :
    (T.stageText (units q) a (T.vectors P) β τ w).Sure (idealAns n b) fun o =>
      ∀ w' ∈ o, T.Holds a P β j l (u ++ [τ]).length w' := by
  obtain ⟨rfl, hi⟩ := List.range'_eq_append_cons e
  obtain ⟨s, batch, stages, rfl⟩ := h
  rw [List.length_append, List.length_singleton]
  rw [← stages] at batch hi ⊢
  refine (Sure.forEachUntil (P := T.Holds a P β j l (s.1 + 1)) (fun _ _ => True) trivial ?_).bind ?_
  · rintro u k v - e - _ ⟨o, ⟨_, ⟨-, -, rfl⟩, ho⟩, rfl⟩
    have mem : k ∈ T.positions (1 + s.1) := e ▸ by simp
    have stage : T.stage k = 1 + s.1 := hT.stage_of_mem_positions (by omega) mem
    obtain ⟨lower, upper⟩ := hT.mem_positions (by omega) mem
    obtain _ | w := o
    · trivial
    · rw [← stage] at ho
      obtain ⟨s', batch', stages, e⟩ := sure_iteration (batch.mono ((min_le_left ..).trans lower)) (by omega) _ ho w rfl
      exact ⟨s', batch'.mono upper, stages, e⟩
  · rintro (_ | w) h
    exacts [.pure (by simp), .pure (by simpa using h)]

omit [NeZero q] [NeZero m] in
theorem holds_zero : T.Holds a P β j l 0 (T.start j l) := ⟨_, by simpa using .zero, rfl, (add_zero _).symm⟩

private theorem sure_attempt (hT : T.Valid) :
    (T.attempt (units q) a (T.vectors P) j l).Sure (idealAns n b) fun o => ∀ w ∈ o,
    ∃ β < T.μ, ∃ s, T.Batch (a.read q ∘ T.lift j l) P β T.a s ∧ T.Wins j s ∧ w = T.start j l + s.2.1 := by
  rintro _ ⟨_, hβ, β, ⟨-, -, rfl⟩, r, hr, -, -, rfl⟩ w hw
  obtain ⟨all, short⟩ := Option.mem_filter_iff.1 hw
  obtain rfl : r = .inl w := by simpa using all
  have holds : T.Holds a P β j l (List.range' 1 T.d).length w := by
    refine Sure.forEachUntil (P := ⊤) (fun u => T.Holds a P β j l u.length) holds_zero ?_ _ hr
    rintro u τ v w e h _ ⟨-, -, _ | w', o, rfl⟩
    exacts [trivial, sure_stageText hT e h _ o w' rfl]
  obtain ⟨s, batch, stages, rfl⟩ := holds
  exact ⟨β, hβ hT.μ_pos, s, batch.mono (min_le_right ..), ⟨by simpa using stages, by simpa using short⟩, rfl⟩

/-- One round of the loop over the indices of a level. -/
theorem Lists.of_out (hT : T.Valid) (h : T.Lists a P j log L Q) (needed : Q.length < T.target j) {o}
    (ho : (T.attempt (units q) a (T.vectors P) j l).Out (idealAns n b) o) :
    T.Lists a P j log (L ++ [l]) (Q ++ (o.map (T.kept j)).toList) := by
  obtain ⟨s, lev, rfl⟩ := h
  obtain _ | w := o
  · exact ⟨s, lev.skip, by simp⟩
  · obtain ⟨β, hβ, s', batch, win, rfl⟩ := sure_attempt hT _ ho w rfl
    exact ⟨_, lev.attempt (by simpa using needed) hβ batch, by simp [record, result, win]⟩

omit [NeZero m] [NeZero q] in
theorem Lists.lt_target (h : T.Lists a P j log L Q) (ne : Q.length ≠ T.target j) : Q.length < T.target j := by
  obtain ⟨o, lev, rfl⟩ := h
  exact lt_of_le_of_ne (by simpa using lev.length_le) ne

private theorem sure_lists (hT : T.Valid) :
    (T.levelText (units q) a (T.vectors P) j).Sure (idealAns n b) fun o => ∀ Q ∈ o,
    T.Lists a P j log (T.indices j) Q ∧ Q.length = T.target j := by
  refine (Sure.forEachUntil (P := fun Q => T.Lists a P j log (T.indices j) Q ∧ Q.length = T.target j)
    (fun L Q => T.Lists a P j log L Q ∧ Q.length < T.target j) ⟨⟨_, .nil, rfl⟩, hT.target_pos⟩ ?_).bind ?_
  · rintro u l v Q e ⟨h, needed⟩ _ ⟨-, -, o, ho, rfl⟩
    have next := h.of_out hT needed ho
    split_ifs with full
    · obtain ⟨s, lev, e'⟩ := next
      exact ⟨⟨s, by simpa [e] using lev.append v, e'⟩, full⟩
    · exact ⟨next, next.lt_target full⟩
  · rintro (_ | Q) h
    exacts [.pure (by simp), .pure (by simpa using h)]

omit [NeZero m] [NeZero q] in
theorem completes_zero : T.Completes a 0 ((T.indices 0).map fun l => Pi.single l (q ^ (T.E 0 - 1))) :=
  ⟨_, .zero, rfl, by simp [first]⟩

/-- One round of the loop over the levels. -/
theorem sure_levelText (hT : T.Valid) {u v} (e : List.range' 1 (T.js + 1) = u ++ j :: v)
    (h : T.Completes a u.length Q) :
    (T.levelText (units q) a Q j).Sure (idealAns n b) fun o => ∀ Q' ∈ o, T.Completes a (u ++ [j]).length Q' := by
  obtain ⟨rfl, -⟩ := List.range'_eq_append_cons e
  obtain ⟨S, run, complete, rfl⟩ := h
  intro o ho Q' hQ'
  obtain ⟨⟨s, lev, rfl⟩, full⟩ := sure_lists (log := S.2.2) hT o ho Q' hQ'
  rw [add_comm 1, List.length_map] at *
  exact ⟨_, by simpa using run.round complete lev, by simp [close, full], rfl⟩

private theorem sure_text (hT : T.Valid) (a) : (T.text (units q) a).Sure (idealAns n b) (a.Solved T.width) := by
  rintro _ ⟨_, ⟨-, -, rfl⟩, r, hr, -, -, rfl⟩ c hc
  obtain ⟨Q, all, head⟩ := Option.mem_bind_iff.1 hc
  obtain rfl : r = .inl Q := by simpa using all
  have completes : T.Completes a (List.range' 1 (T.js + 1)).length Q := by
    refine Sure.forEachUntil (P := ⊤) (fun u => T.Completes a u.length) completes_zero ?_ _ hr
    rintro u j v Q e h _ ⟨-, -, _ | Q', o, rfl⟩
    exacts [trivial, sure_levelText hT e h _ o Q' rfl]
  obtain ⟨S, run, complete, rfl⟩ := completes
  rw [List.length_range'] at run complete
  exact (run.sound hT ((ite_eq_left complete).trans head)).imp_right (·.2)

/-! ## The calls of the algorithm -/

private theorem Valid.sum_length_indices {m q : ℕ} {T : Tw n m q} (hT : T.Valid) :
    ((List.range' 1 (T.js + 1)).map fun j => (T.indices j).length).sum ≤ T.mb := by
  have middle : ∀ j ∈ List.range' 1 T.js, (T.indices j).length = T.p' := fun j hj => by
    rw [List.mem_range'_1] at hj
    rw [hT.length_indices, ite_eq_right (by omega), ite_eq_left (by omega)]
  have last : (T.indices (1 + T.js)).length = T.p'' := by simp [hT.length_indices, add_comm 1]
  rw [List.range'_1_concat, List.map_append, List.sum_append, List.map_congr_left middle, List.map_singleton,
    last]
  simp [mb]

omit [NeZero m] [NeZero q] in
/-- A loop whose round for `x` costs at most `N x · r + c`. -/
private theorem costs_forEachUntil {S : Interface} {ans : AllowedAnswers S} {ok p} {t c r : ℕ} {ι σ α : Type}
    {l : List ι} {s : σ} {f : ι → σ → Alg S (σ ⊕ α)} (N : ι → ℕ) (h : ∀ x s, Costs ans ok p t (f x s) (N x * r + c) ⊤) :
    Costs ans ok p t (forEachUntil l s f) ((l.map N).sum * r + l.length * (c + t) + t) ⊤ := by
  refine .loop (s := (l, s)) ⊤ (fun z => (z.1.map N).sum * r + z.1.length * (c + t) + t) trivial ?_
  rintro ⟨_ | ⟨x, l⟩, s⟩ -
  · exact ⟨0, by simp, .pure trivial⟩
  · refine ⟨_, by simp only [List.map_cons, List.sum_cons, List.length_cons, add_mul]; omega, (h x s).map ?_⟩
    rintro (_ | _) -
    exacts [⟨trivial, by simp only [List.map_cons, List.sum_cons, List.length_cons, add_mul]; omega⟩, trivial]

/-- All random choices are made uniformly from finite intervals of `ℤ`. The price of a run, if a choice costs `u`, a
query `v` and a round of a loop `t`: at most `m̄` attempts, each with at most `a` iterations. -/
private theorem costs_text (hT : T.Valid) (u v t : ℕ) (a) :
    Costs (idealAns n b) UnifOnly (Sum.elim (fun _ => u) fun _ => v) t (T.text (units q) a)
      (T.mb * (u + (T.a * (2 * (m * (u + t) + t) + u + v + t) + T.d * (t + t) + t) + t) + (T.js + 1) * (t + t) + t)
      ⊤ := by
  let C {α : Type} (x : Alg (SisIdeal n m q) α) (r : ℕ) : Prop :=
    Costs (idealAns n b) UnifOnly (Sum.elim (fun _ => u) fun _ => v) t x r ⊤
  have pick {a} (h : 1 ≤ a) : C (pick a) u :=
    (Spends.call (S := SisIdeal n m q) (q := .inl (.inl a)) h).imp fun _ _ => trivial
  have query (A) : C (consult A) v := (Spends.call (S := SisIdeal n m q) (q := .inr A) trivial).imp fun _ _ => trivial
  have last {α : Type} [Enc α] {line} {x : α} : C (.step line x) 0 := .step trivial
  have signs : C (signText n m q) (m * (u + t) + t) :=
    ((Spends.tab fun _ => pick one_le_two).bind fun _ _ => last).le (by simp)
  have entries (i) : C (tab fun t => entryText n m q (units q) (t = Fin.ofNat m i)) (m * (u + t) + t) :=
    ((Spends.tab (P := ⊤) fun _ => (pick (one_le_range _)).map fun _ _ => trivial).imp fun _ _ => trivial).le (by simp)
  have pair : C (pairText n m q (units q)) (u + (m * (u + t) + t)) :=
    (pick (NeZero.pos m)).bind fun i _ => (entries i).bind fun _ _ => last
  set one := 2 * (m * (u + t) + t) + u + v with hone
  have iteration (τ w y) : C (T.iteration (units q) a τ w y) one :=
    (signs.bind fun _ _ => pair.bind fun _ _ => .step_bind ((query _).bind fun _ _ => last)).le (by omega)
  have stage (Q β τ w) : C (T.stageText (units q) a Q β τ w) ((T.positions τ).length * (one + t) + t) := by
    refine (Spends.forEachUntil (P := ⊤) ⊤ trivial fun _ _ _ _ _ _ => ?_).map fun _ _ => trivial
    exact (Spends.step_bind (iteration ..)).map (by rintro (_ | _) - <;> trivial)
  have tuples : ((List.range' 1 T.d).map fun τ => (T.positions τ).length).sum = T.a := by
    rw [← List.length_flatMap, ← hT.range_a, List.length_range]
  set att := u + (T.a * (one + t) + T.d * (t + t) + t)
  have attempt (Q j l) : C (T.attempt (units q) a Q j l) att :=
    (pick hT.μ_pos).bind fun β _ => .step_bind <| ((costs_forEachUntil _ fun τ w =>
      .step_bind ((stage Q β τ w).map fun _ _ => trivial)).bind fun _ _ => last).le (by simp [tuples])
  have level (Q j) : C (T.levelText (units q) a Q j) ((T.indices j).length * (att + t) + t) := by
    refine (Spends.forEachUntil (P := ⊤) ⊤ trivial fun _ l _ _ _ _ => ?_).map fun _ _ => trivial
    exact .step_bind ((attempt Q j l).map fun _ _ => by split_ifs <;> trivial)
  refine .step_bind <| ((costs_forEachUntil _ fun j Q => .step_bind ((level Q j).map fun _ _ => trivial)).bind
    fun _ _ => last).le ?_
  grw [hT.sum_length_indices, List.length_range', add_zero]

/-- P02, proof of Proposition 11.6: a run makes at most `a m̄` queries. -/
theorem queries_le (hT : T.Valid) (a) : (T.text (units q) a).total (idealAns n b) (Sum.elim 0 1) ≤ (T.a * T.mb : ℕ) :=
  ((costs_text hT 0 1 0 a).le (by simp [mul_comm])).total

/-- The random choices are uniform, and the number of steps is bounded, as Proposition A.4 asks: the queries, and the
other steps. -/
theorem combSteps (hT : T.Valid) : CombSteps b T.steps (T.text (units q)) := by
  refine ⟨fun a => (costs_text hT (u := 0) (v := 0) (t := 0) a).asks, fun a => ?_⟩
  have others := (costs_text (b := b) hT (u := 1) (v := 0) (t := 1) a).cost
  calc _ ≤ _ + (T.text (units q) a).total (idealAns n b) (Sum.elim 0 1) := by
        refine le_trans ?_ (wp_add (f := 0) (g := 0) (good_on ..) le_rfl fun _ _ _ => Laws.fn_add)
        rw [add_zero, add_zero]
        exact wp_mono_laws (fun _ => le_rfl) (by rintro (_ | _) <;> simp) Nat.cast_one.ge
    _ ≤ _ + (T.a * T.mb : ℕ) := add_le_add others (queries_le hT a)
    _ = T.steps := by
      rw [steps, eq_natCast, ← Nat.cast_add]
      exact congrArg _ (by ring)

theorem combText (hT : T.Valid) : CombText b T.width T.steps (T.text (units q)) := ⟨sure_text hT, (combSteps hT).runs⟩

end QL.P02.Tw
