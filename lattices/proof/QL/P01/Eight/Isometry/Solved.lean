/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.Eight.Isometry.Standard
import QL.P01.Four.Groups.Steps
import QL.Poly.Tactic.Enc.Derive
import QL.P01.Eight.Isometry.Engine
import QL.P01.Sharp.Circuit.Numbers

/-! # The algorithms of Section 39, with steps and quantum space

Each algorithm is the text of its proof, and the calls are answered by algorithms for the statements that the proof
cites. `Solves t M W` says: the promise of the task is kept, in at most `M poly(β)` steps and quantum space at most
`W poly(β)`; and `T 0 k m 1 = (k m)^(2 lg m)` for `k ≥ 1`. -/

public section

namespace QL.Eight

open Matrix QL.Pair QL.Sharp Alg Module
open Iso (T)

/-- The call `x` is valid and costs at most `a` steps and space `b`. -/
abbrev Costs {S : Interface} (ok : S.Query → Prop) (M W : S.Query → ℝ) (a b : ℝ) (x : S.Query) : Prop :=
  ok x ∧ M x ≤ a ∧ W x ≤ b

theorem Costs.add {S S' : Interface} {ok ok' M M' W W' a b} {P : S.Query → Prop} {P' : S'.Query → Prop}
    (h : ∀ x, P x → Costs ok M W a b x) (h' : ∀ x, P' x → Costs ok' M' W' a b x) :
    ∀ x, Sum.elim P P' x → Costs (S := S ⊞ S') (Sum.elim ok ok') (Sum.elim M M') (Sum.elim W W') a b x
  | .inl x => h x
  | .inr x => h' x

/-- The factor that is not counted. -/
abbrev slack (C m : ℕ) : ℕ := (m + 2) ^ (48 + C)

theorem pbd_slack {Γ : Ctx} {m : Γ.ι → ℕ} (h : PolyU Γ m) (C : ℕ) : PBd Γ fun i => slack C (m i) := by poly

theorem le_slack {x : ℝ} (hx : 0 ≤ x) {c C : ℕ} (h : c ≤ 48 + C) (m : ℕ) : ((m + 2) ^ c : ℕ) * x ≤ slack C m * x := by
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Nat.pow_le_pow_right (by omega) h)) hx

theorem one_le_slack {x : ℝ} (hx : 1 ≤ x) (C m : ℕ) : 1 ≤ slack C m * x :=
  (le_slack (c := 0) (zero_le_one.trans hx) (by omega) m).trans' (by simpa)

/-- `T₁(a m, β) ≤ T₁(m, β) poly(β)` for `a ≤ 16`. -/
theorem T_mul_le_slack {a m : ℕ} (ha : 1 ≤ a) (ha' : a ≤ 16) (hm : 1 ≤ m) (C : ℕ) :
    T 0 1 (a * m) 1 ≤ slack C m * T 0 1 m 1 := by
  have := T_eight_le 0 0 (β := m + 2) hm (by omega) (by omega) ha ha'
  rw [pow_zero, T_eq_mul (β := m + 2), mul_comm (T 0 1 m 1), ← Nat.cast_pow] at this
  exact this.trans (le_slack (zero_le_one.trans one_le_T_zero) (by omega) m)

/-- A call to the algorithm of Proposition 39.3 in rank `a m`. -/
theorem costs_hull {a m : ℕ} (ha : 1 ≤ a) (ha' : a ≤ 16) (hm : 1 ≤ m) (C : ℕ) {M : ℝ} (hM : T 0 1 m 1 ≤ M)
    (x : HullQuery) (h : hullTask.Valid x ∧ x.r = a * m) :
    Costs hullTask.Valid (fun q => T 0 1 q.r 1) (fun q => T 0 1 q.r 1)
      (slack C m * M) (slack C m * T 0 1 m 1) x :=
  have space : T 0 1 x.r 1 ≤ slack C m * T 0 1 m 1 := h.2 ▸ T_mul_le_slack ha ha' hm C
  ⟨h.1, space.trans (mul_le_mul_of_nonneg_left hM (Nat.cast_nonneg _)), space⟩

theorem add_sub {S S' : Interface} {a a₀ : AllowedAnswers S} {b b₀ : AllowedAnswers S'} (h : ∀ q x, a q x → a₀ q x)
    (h' : ∀ q x, b q x → b₀ q x) :
    ∀ q x, a.add b q x → a₀.add b₀ q x
  | .inl q => h q
  | .inr q => h' q

theorem poly_asked {S : Interface} [InterfaceCode S] {ok} : PolyT (.asked S ok) fun q => InterfaceCode.q q.1 :=
  ⟨Computes.inp, PBd.sz⟩

/-- Proposition 39.3, from the algorithm `td` of Proposition 38.2 (b) and executions `tc` of that of [PT18]. -/
theorem solves_hull {td tc} (hd : dualTask.Solves td (fun q => T 0 1 q.m 1) fun q => T 0 1 q.m 1)
    (hc : Lagrange.squaresTask.Solves tc 1 1) :
    hullTask.Solves (answeredBy (S₂ := hullSig) (fun q => hullAlg q.S q.L q.N q.ε) (either td tc))
      (fun q => T 0 1 q.r 1) fun q => T 0 1 q.r 1 := by
  have hq : Poly (.asked hullSig hullTask.Valid) fun q => q.1 := poly_asked
  have hS := HullQuery.poly_S hq
  have hε := HullQuery.poly_ε hq
  have output : hullTask.Implements preAns preLaws fun q => hullAlg q.S q.L q.N q.ε :=
    ⟨fun _ v => (abides_hullAlg v).sure, fun _ v => by simpa [hullTask, preLaws] using prob_hullAlg v⟩
  have between c := feas_hullAlg hS (HullQuery.poly_L hq) (HullQuery.poly_N hq) hε (·.2) c
  refine .of_text (hd.served.add hc.served) (hd.refines.add hc.refines) (fun _ => preAns_of_small _) output
    (fun _ => between _) (hullEvents.bd hε) (fun _ => events_hullAlg _)
    (pbd_slack hS.enum_of_matrix.card 0) (fun q => (abides_hullAlg q.2).asks.mono ?_) fun _ v => v.eps.lt_one
  have hr : 1 ≤ q.1.r := Fintype.card_pos_iff.2 q.2.pair.pos
  have dual := T_mul_le_slack (a := 8) (by omega) (by omega) hr 0
  have one := one_le_slack (x := T 0 1 q.1.r 1) one_le_T_zero 0 q.1.r
  refine Costs.add (S := dualSig) (S' := Lagrange.squaresSig) (fun x h => ?_) fun _ _ => ⟨trivial, one, one⟩
  have rank : T 0 1 x.m 1 = T 0 1 (8 * q.1.r) 1 := congrArg (T 0 1 · 1) h.2
  exact ⟨h.1, rank.trans_le dual, rank.trans_le dual⟩

private theorem sqrt_pow_four (m : ℕ) : √(((96 * m) ^ 4 : ℚ) : ℝ) = (96 ^ 2 : ℕ) * m ^ 2 := by
  rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
  push_cast
  ring

/-- The parameters and the input of the circuit that the algorithm of Theorem 39.6 executes. -/
private noncomputable abbrev AnyQuery.gen (q : AnyQuery) := anyQuery q.S q.Λ q.Ω q.chain q.Q q.v

private theorem poly_any : Poly (.asked anySig anyTask.Valid) fun q => q.1 := poly_asked

/-- Theorem 39.6, with the size of the circuit of Theorem 36.3 as the bound. -/
private theorem solves_any_sz {tg} (hg : genTask.Solves tg (fun q => q.query.sz) 1) : anyTask.Solves
    (answeredBy (S₂ := anySig) (fun q => anyGens q.ix q.S q.Λ q.Ω q.chain q.Q q.v q.ε) tg) (fun q => q.gen.sz) 1 := by
  have hε := AnyQuery.poly_ε poly_any
  have output : anyTask.Implements genTask.ans genTask.laws
      fun q => anyGens q.ix q.S q.Λ q.Ω q.chain q.Q q.v q.ε :=
    ⟨fun q => sure_anyGens q.ix, fun q => prob_anyGens q.ix⟩
  have between c := feas_anyGens c _ (AnyQuery.poly_S poly_any) (AnyQuery.poly_Λ poly_any) (AnyQuery.poly_Ω poly_any)
    (AnyQuery.poly_chain poly_any) (AnyQuery.poly_Q poly_any) (AnyQuery.poly_v poly_any) hε (·.2)
  refine .of_text hg.served hg.refines (fun _ _ _ => Task.ans_of_small) output between
    (((PBd.const 2).mul (repeats.polyU hε).bd).add (.const 1)) (fun q => (events_anyGens _ _).trans_eq (by simp))
    (.const 1) (fun q => (asks_anyGens q.1.ix).of_top.mono ?_) fun _ v => v.eps.lt_one
  rintro _ rfl
  exact ⟨q.2.valid_anyQuery, by simp, by simp⟩

/-- Theorem 39.6, from the circuit `tg` of Theorem 36.3. -/
theorem solves_any : ∃ᵈ C : ℕ, ∀ {tg}, genTask.Solves tg (fun q => q.query.sz) 1 → anyTask.Solves
    (answeredBy (S₂ := anySig) (fun q => anyGens q.ix q.S q.Λ q.Ω q.chain q.Q q.v q.ε) tg) (·.steps C 1) 1 := by
  have hm := (AnyQuery.poly_S poly_any).enum_of_matrix.card.bd
  have pos (q : (Ctx.asked anySig anyTask.Valid).ι) : 1 ≤ Fintype.card q.1.ix.T :=
    Fintype.card_pos_iff.2 q.2.isHull.pair.pos
  have rank (q : AnyQuery) : Enumeration.card (Oct × q.ix.T) ≤ 8 * Fintype.card q.ix.T := card_oct.le
  have steps {t : ∀ q : (Ctx.asked anySig anyTask.Valid).ι, Alg runSig (anySig.Answer q.1)}
      (timed : Timed _ runAll t (fun q => q.1.gen.sz) 1) := TimedBy.steps_one hm 8 (96 ^ 2) 0 (timed.by
    fun q => ⟨_, _, _, q.2.valid_anyQuery.params, rank _, (sqrt_pow_four _).le, le_rfl, le_rfl, by simp⟩) pos
  obtain ⟨-, -, C, uniform_bound⟩ := steps (.pure .nil)
  refine ⟨C + 1, fun hg => { solves_any_sz hg with
    timed := (steps (solves_any_sz hg).timed).1.timed.absorb (hm.pow 2) (fun q => ?_) fun q => ?_ }⟩
  · exact q.2.bound_le rfl rfl rfl (uniform_bound q.2.valid_anyQuery.params (pos q) (rank _) (sqrt_pow_four _).le)
  · exact le_mul_of_one_le_left zero_le_one (mod_cast Nat.one_le_pow _ _ (pos q))

variable {th} (hh : hullTask.Solves th (fun q => T 0 1 q.r 1) fun q => T 0 1 q.r 1)

/-- The query comes with the number `k`. -/
@[expose, instance_reducible] noncomputable def preparedSummands : InterfaceCode summandsSig :=
  .holding summandsSig fun q => enc (UnaryNumber.mk (kOf q.L q.N))

attribute [local instance] preparedSummands in
include hh in
/-- The algorithm of Theorem 31.2 (b) on such queries; Lemma 37.15 (a) counts the executions of the circuit `ts`. -/
theorem solves_preparedSummands {ts} (hs : split2Task.Solves ts (fun q => Four.szK q.2 q.1.rank q.1.query.Rsq) 1) :
    @Task.Solves _ preparedSummands summandsTask (answeredBy (S₂ := summandsSig) summands (either th ts))
      (fun q => T 0 (kOf q.L q.N) q.r 1) fun q => T 0 1 q.r 1 := by
  let Γ := Ctx.asked summandsSig summandsTask.Valid
  have both : Poly Γ fun q => (q.1, UnaryNumber.mk (kOf q.1.L q.1.N)) := poly_asked
  have hq : Poly Γ fun q => q.1 := both.fst
  have asks (q : Γ.ι) x (o : (summands q.1).Asked (hullTask.ans.add split2Task.ans) x) :=
    asks_summands q.2 x (o.mono (add_sub (fun _ _ => id) fun _ _ _ => trivial))
  have sub c c' : ∀ x a, (hullTask.small c).add (split2Task.small c') x a → hullTask.ans.add split2Task.ans x a :=
    add_sub (fun _ _ => Task.ans_of_small) fun _ _ => Task.ans_of_small
  have feas c c' := feas_summands c c' hq (·.2) both.snd
  have short q x o := (congrArg leafCount (asks q (.inl x) o).2).le
  have rank (q : Γ.ι) : 1 ≤ q.1.r := Fin.pos_iff_nonempty.2 q.2.pair.pos
  have k_pos (q : PairQuery) : 1 ≤ kOf q.L q.N := le_max_left ..
  have k_le (q : Γ.ι) : kOf q.1.L q.1.N ≤ q.1.r :=
    max_le (rank q) ((Four.kZero_le q.2.pair).trans_eq (Fintype.card_fin _))
  let size (q : PairQuery) := Four.szK (kOf q.L q.N) (8 * q.r) ((96 * q.r) ^ 4)
  have calls (q : Γ.ι) : (summands q.1).Asks (hullTask.ans.add split2Task.ans) fun x =>
      Sum.elim hullTask.Valid split2Task.Valid x ∧
      Sum.elim (fun x => T 0 1 x.r 1) (fun x => Four.szK x.2 x.1.rank x.1.query.Rsq) x =
        x.elim (fun _ => T 0 1 q.1.r 1) (fun _ => size q.1) ∧
      Sum.elim (fun x => T 0 1 x.r 1) 1 x ≤ T 0 1 q.1.r 1 := by
    rintro (x | x) o
    · obtain ⟨⟨valid, same⟩, -⟩ := asks q _ o
      exact ⟨valid, congrArg (T 0 1 · 1) same, (congrArg (T 0 1 · 1) same).le⟩
    · obtain ⟨⟨valid, r, eight, -, radius⟩, eight', number⟩ := asks q _ o
      obtain rfl : r = q.1.r := by omega
      exact ⟨valid, congr(Four.szK $number $eight $radius), one_le_T_zero⟩
  have cost (q : Γ.ι) : CostTwo 8 q.1.r (kOf q.1.L q.1.N) ((96 ^ 2 : ℕ) * q.1.r ^ 2) 1 (size q.1) :=
    ⟨_, _, _, k_pos _, (k_le q).trans (by omega), Nat.le_mul_of_pos_left _ (by omega), le_rfl,
      one_le_pow₀ (mod_cast Nat.mul_pos (by omega) (rank q)), (sqrt_pow_four _).le, by rw [Nat.cast_one, one_mul]⟩
  have solved : summandsTask.Solves (answeredBy (S₂ := summandsSig) summands (either th ts))
      (fun q => max (T 0 1 q.r 1) (size q)) fun q => T 0 1 q.r 1 := by
    refine .of_text_add hh.served hs.served (hh.refines.add hs.refines) sub implements_summands feas
      (summandsEvents.bd hq) (fun _ => events_summands ..) (.const 1) (fun q x o => ?_) (fun _ v => v.eps.lt_one)
      (pbd_hullCall hq (·.2)) short
    obtain ⟨valid, steps, space⟩ := calls q x o
    refine ⟨valid, steps.trans_le ?_, by simpa using space⟩
    cases x <;> simp
  obtain ⟨_, sub, -, served, keeps⟩ := hh.served.exists_servedIn_add hs.served sub feas
    (fun q => (calls q).mono fun _ => And.left) (pbd_hullCall hq (·.2)) short
  have steps := TimedBy.steps_two (PairQuery.polyU_r hq).bd (M := fun q => T 0 1 q.1.r 1) 8 (96 ^ 2)
    (.of_calls solved.timed served (fun q x o => keeps x (calls q x (o.mono sub)).1) fun q x o =>
      have ⟨_, steps, space⟩ := calls q x (o.mono sub)
      ⟨steps ▸ x.rec (fun _ => .inr le_rfl) fun _ => .inl (cost q), space⟩)
    fun q => ⟨k_pos _, (k_le q).trans (by omega), le_rfl⟩
  have bound (q : PairQuery) : (kOf q.L q.N * q.r : ℝ) ^ (2 * Real.logb 2 q.r) = T 0 (kOf q.L q.N) q.r 1 := by
    rw [T_of_pos (k_pos q), pow_zero, mul_one]
  exact { solved with
    timed := (steps.2 fun q => (T_mono le_rfl (k_pos _) le_rfl le_rfl le_rfl).trans (bound _).ge).timed.mono
      (fun q => (bound _).le) fun _ => le_rfl }

include hh in
/-- Theorem 31.2 (b), from the algorithm `th` of Proposition 39.3 and the decomposition circuit `ts`. -/
theorem solves_summands {ts} (hs : split2Task.Solves ts (fun q => Four.szK q.2 q.1.rank q.1.query.Rsq) 1) :
    summandsTask.Solves (answeredBy (S₂ := summandsSig) summands (either th ts))
      (fun q => T 0 (kOf q.L q.N) q.r 1) fun q => T 0 1 q.r 1 :=
  (solves_preparedSummands hh hs).of_holding (PairQuery.un_kOf poly_asked (·.2))

/-- Theorem 31.1, from the algorithm `t` of Theorem 31.2 (b). -/
theorem solves_decompose {t} (h : summandsTask.Solves t (fun q => T 0 (kOf q.L q.N) q.r 1) fun q => T 0 1 q.r 1) :
    blocksTask.Solves (answeredBy (S₂ := blocksSig) decompose t) (fun q => T 0 q.m q.m 1) fun q => T 0 1 q.m 1 := by
  refine .of_text h.served h.refines (fun _ _ _ => Task.ans_of_small) implements_decompose
    (fun c => feas_decompose c poly_asked (·.2)) (.const 1) (fun _ => (events_decompose ..).trans_eq (by simp))
      (.const 1)
    (fun q => (asks_decompose q.2).of_top.mono fun x h => ⟨h.1, ?_⟩) fun _ v => v.eps.lt_one
  simp [h.2.2, h.2.1]

include hh in
/-- Corollary 39.8, from the algorithms `th`, `ta` of Proposition 39.3 and Theorem 39.6 and `tl` of Lenstra and
Silverberg. -/
theorem solves_standard {ta tl C} (ha : anyTask.Solves ta (·.steps C 1) 1) (hl : lsTask.Solves tl 1 1) :
    standardTask.Solves (answeredBy (S₂ := standardSig) standard (either (either th ta) tl))
      (fun q => T 0 q.u q.m 1) fun q => T 0 1 q.m 1 := by
  have hq : Poly (.asked standardSig standardTask.Valid) fun q => q.1 := poly_asked
  have hq' : Poly (.asked standardSig standardTask.Valid) fun q =>
    ((UnaryNumber.mk q.1.n, q.1.table, q.1.bar, UnaryNumber.mk q.1.m, q.1.G, q.1.mul), q.1.ε) := poly_asked
  have hm : PolyU _ _ := hq'.fst.snd.snd.snd.fst
  have events : PBd (.asked standardSig standardTask.Valid) fun q => 1 + (1 + (2 * q.1.u + 1)) := by poly [CMQuery.u]
  have top : ∀ x a, ((hullTask.ans.add anyTask.ans).add lsTask.ans) x a →
      ((hullTask.ans.add anyTask.ans).add ⊤ : AllowedAnswers (Gen ⊞ lsSig)) x a :=
        add_sub (fun _ _ => id) fun _ _ _ => trivial
  refine .of_text ((hh.served.add ha.served).add hl.served) ((hh.refines.add ha.refines).add hl.refines)
    (fun _ => add_sub (add_sub (fun _ _ => Task.ans_of_small) fun _ _ => Task.ans_of_small) fun _ _ =>
      Task.ans_of_small)
    implements_standard (fun _ => feas_standard _ _ _ hq (·.2)) events
    (fun q => events_standard q.2 fun x a ⟨_, h, e⟩ => top x a (h a e)) (pbd_slack hm 0) (fun q x o => ?_)
    fun _ v => v.1.lt_one
  have hm : 1 ≤ q.1.m := q.2.2.1.trans (Nat.div_le_self ..)
  have steps : T C q.1.u q.1.m 1 ≤ slack 0 q.1.m * T 0 q.1.u q.1.m 1 := by
    rw [T_eq_mul, Nat.cast_one, one_pow, mul_one]
    exact le_mul_of_one_le_left (zero_le_one.trans one_le_T_zero) (mod_cast Nat.one_le_pow _ _ (by omega))
  exact Costs.add (Costs.add
      (fun x h => costs_hull le_rfl (by omega) hm 0 (T_mono le_rfl q.2.2.1 le_rfl le_rfl le_rfl) x (by rwa [one_mul]))
      fun _ h => ⟨h.1, h.2.trans_le steps, one_le_slack one_le_T_zero ..⟩)
    (fun _ h => ⟨h, one_le_slack one_le_T_zero .., one_le_slack one_le_T_zero ..⟩) x
    (asks_standard q.2 C 1 x (o.mono top))

end QL.Eight
