/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.Exchange.Flags.Orders
public import QL.P01.Eight.Isometry.SharpTexts
public import QL.Quantum.Long.Closings.Pile
public import QL.P01.Eight.Isometry.Solved
import QL.P01.Exchange.Flags.Numbers
import QL.P01.Exchange.Flags.Lemma
import QL.Text.Alg.Loops.Counter

/-! # Theorems 40.3 and 31.5, with steps and quantum space

The calls are answered by algorithms `th` for Proposition 39.3 and `ta` for Theorem 39.6. -/

public section

open QL.Iso (T)

namespace QL

open QL.Pair QL.Eight QL.Exchange QL.Long Alg

namespace Exchange

/-! ## The number of steps (Step 3 of the proof) -/

section
open Matrix Module Real

/-- `2m ≤ D ≤ 4m²` -/
theorem PiQuery.Valid.D_bounds {q : PiQuery} (h : q.Valid) : 2 * q.m ≤ q.D ∧ q.D ≤ 4 * q.m ^ 2 := by
  have := Fin.pos_iff_nonempty.1 h.pos
  refine ⟨by simpa [two_mul] using card_le_finrank_ring h.left h.right, ?_⟩
  refine (IsPair.finrank_rr (h.left.isPair h.right).1).2.trans_eq ?_
  rw [Fintype.card_sum, Fintype.card_fin]
  ring

theorem PiQuery.Valid.one_le_D {q : PiQuery} (h : q.Valid) : 1 ≤ q.D := by
  have := h.D_bounds.1
  have := h.pos
  omega

private theorem PiQuery.W_nonneg (q : PiQuery) : 0 ≤ q.W := by unfold PiQuery.W; positivity

/-- The numbers `μ_j`. -/
private theorem dims_map {ι : Type} (p : ℕ → Submodule ℤ (Matrix ι ι ℚ)) (n : ℕ) :
    dims ((List.range (n + 1)).map p) = (List.range n).map fun j => dimTwo (p j) (p (j + 1)) := by
  simp only [dims, List.length_map, List.length_range, Nat.add_sub_cancel]
  refine List.map_congr_left fun j hj => ?_
  have := List.mem_range.1 hj
  simp [Nat.lt_succ_of_lt this, Nat.succ_lt_succ this]

/-- The bound of Theorem 39.6 in rank `2m`. -/
private theorem steps_anyCall (q : PiQuery) {d : Ladder q.m} (hs : 1 ≤ d.s) (x ε C) :
    (q.anyCall q.sum (q.terms d) x ε).steps C 1 = anySteps C (2 * q.m) q.D
      ((List.range (q.depth d)).map fun j => dimTwo (q.term d j) (q.term d (j + 1))) 1 := by
  have rank : Fintype.card (Fin q.m ⊕ Fin q.m) = 2 * q.m := by simp [two_mul]
  change anySteps C (Fintype.card (Fin q.m ⊕ Fin q.m)) (finrank ℤ (rr q.sum q.sum (endStr (omegaList q.π q.π'))))
    (dims (q.terms d)) 1 = _
  rw [rank, q.terms_eq hs, dims_map, endStr_omegaList]
  rfl

/-- Step 3 for parts (a) and (b). -/
theorem exists_steps_flag (C : ℕ) : ∃ᵈ C' : ℕ, ∀ {q : PiQuery} {l'}, q.Valid → IsFlag q.Λ' q.π' l' → ∀ x ε,
    (q.anyCall q.sum (q.terms (q.flagLadder l')) x ε).steps C 1 ≤ slack C' q.m * q.W := by
  obtain ⟨C', hC'⟩ := exists_anySteps_le_flag C
  refine ⟨C', fun {q l'} h hl x ε => ?_⟩
  have fits := h.fits_flag hl
  rw [steps_anyCall q fits.setting.one_le]
  refine (hC' (β := q.m + 2) fits.setting.one_le fits.le h.left.one_le h.le h.D_bounds.1 h.D_bounds.2 (by omega)
    (by omega) (by simp) fun j hj => ?_).trans ((mul_comm ..).trans_le ?_)
  · choose θ hθ using fits.link
    rw [List.length_map, List.length_range] at hj
    simpa [hj] using (fits.setting.isChain θ hθ).2.2 h.flag.index j hj
  · exact Nat.cast_pow (α := ℝ) .. ▸ le_slack q.W_nonneg (Nat.le_add_left ..) q.m

/-- Step 3 for part (c). -/
theorem exists_steps_residue (C : ℕ) : ∃ᵈ C' : ℕ, ∀ {q : PiQuery}, q.Valid → ∀ T x ε,
    (q.anyCall q.sum (q.terms (q.residueLadder T)) x ε).steps C 1 ≤
      slack C' q.m * (q.D : ℝ) ^ logb 2 (q.m ^ 2 * q.e) := by
  obtain ⟨C', hC'⟩ := exists_anySteps_le_residue C
  refine ⟨C', fun {q} h T x ε => (steps_anyCall q le_rfl ..).trans_le ((hC' (β := q.m + 2) h.left.one_le h.le
    h.D_bounds.1 h.D_bounds.2 (by omega) (by omega) (by simp [PiQuery.depth])).trans ((mul_comm ..).trans_le ?_))⟩
  exact Nat.cast_pow (α := ℝ) .. ▸ le_slack (by positivity) (Nat.le_add_left ..) q.m

private theorem PiQuery.asks_stage (q : PiQuery) (L c o ε) :
    (q.stage L c o ε).Asks ⊤ fun y => ∃ x ∈ o, y = q.anyCall L c x ε := by
  refine .bind ?_ fun _ _ => .step_bind .step
  cases o
  exacts [.pure, .ask ⟨_, rfl, rfl⟩]

/-- The calls in Step 1. -/
theorem PiQuery.Valid.asks_single {q : PiQuery} (h : q.Valid) (d) : (q.single d).Asks (hullTask.ans.add ⊤)
    (Sum.elim (· = q.hullCall q.sum) fun y => ∃ x, q.IsHull x ∧ y = q.anyCall q.sum (q.terms d) x (q.ε / 2)) :=
  .step_bind <| .step_bind <| .step_bind <| .step_bind <| .bind (.inl (.ask rfl)) fun _ out =>
    .inr ((q.asks_stage _ _ _ _).mono fun _ ⟨x, hx, e⟩ => ⟨x, out_inl.1 out h.hullIn x hx, e⟩)

/-- The call in a round of Step 4. -/
theorem PiQuery.asks_round (q : PiQuery) (o c) : (q.round (q.sum, q.ring) o c).Asks ⊤ fun y => ∃ x ∈ o,
    y = q.anyCall q.sum (q.terms (q.flagLadder (flagOf q.Λ' q.π' c))) x (q.ε / (2 * flagBound q.u)) :=
  .step_bind (.step_bind (.step_bind (q.asks_stage _ _ _ _)))

theorem PiQuery.Valid.one_le_W {q : PiQuery} (h : q.Valid) : 1 ≤ q.W := by
  have := h.nonempty
  have lg_nonneg := logb_nonneg one_lt_two (Nat.one_le_cast.2 h.pos : (1 : ℝ) ≤ q.m)
  refine one_le_mul_of_one_le_of_one_le (one_le_rpow (mod_cast h.one_le_D) (by positivity)) (Nat.one_le_cast.2 ?_)
  exact Finset.one_le_prod fun j _ => le_min h.one_le_D (Nat.mul_pos (by positivity) h.left.corank_pos)

end

/-! ## The algorithms -/

noncomputable instance (q : PiQuery) : Enc (q.Lat × q.Group) := inferInstance

/-- The algorithm of Theorem 40.3 (b), whose output is long, in rounds. -/
@[expose] noncomputable def isomRounds (th : ∀ q, Alg runSig (hullSig.Answer q))
    (ta : ∀ q, Alg runSig (anySig.Answer q)) :
    Rounds isomsSig (fun q => (q.Lat × q.Group) × Option q.Hull) fun q => One q.m where
  pre q := q.common.subst th
  count q p := q.count p.2
  round q p c := (q.round p.1 p.2 c).subst ta
  join _ := gather

theorem alg_isomRounds (th ta) (q : PiQuery) : (isomRounds th ta).alg q = (isometries q).subst (either th ta) := by
  have rounds (p : (q.Lat × q.Group) × Option q.Hull) :
      (collect (q.count p.2) (q.round p.1 p.2)).inr.subst (either th ta) =
        collect (q.count p.2) fun c => (q.round p.1 p.2 c).subst ta := (subst_subst ..).trans (subst_collect ta)
  exact congrArg (fun k => ((q.common.subst th).bind k).bind _) (funext rounds).symm

/-- The lines of Theorem 31.5 before the call. -/
@[expose] noncomputable def OrdersQuery.front (q : OrdersQuery) : Alg runSig (ℕ × List (Submodule ℤ (Fin q.m → ℚ))) :=
  (Alg.step [31, 5, 1] q.e).bind fun e => (Alg.step [31, 5, 2] q.flag).bind fun l => .pure (e, l)

noncomputable instance (q : OrdersQuery) : Enc (Kept (q.e, q.flag)) := inferInstance

/-- The algorithm of Theorem 31.5: that of Theorem 40.3 (b) for `π = 1 - ζ`. -/
@[expose] noncomputable def ordersRounds (th : ∀ q, Alg runSig (hullSig.Answer q))
    (ta : ∀ q, Alg runSig (anySig.Answer q)) :
    Rounds ordersSig (fun q => Kept (q.e, q.flag) × (q.toPi.Lat × q.toPi.Group) × Option q.toPi.Hull)
      fun q => One q.m :=
  (isomRounds th ta).comap (X' := ordersSig) (v := fun q => (q.e, q.flag)) (front := OrdersQuery.front)
    (P := fun _ => True) (c := OrdersQuery.toPi) (idle := fun _ => ((⊥, ⊥), none)) (out := fun _ a => a)

section
variable {th : ∀ q, Alg runSig (hullSig.Answer q)} {ta : ∀ q, Alg runSig (anySig.Answer q)} {S : Interface}
  {th' : ∀ q, Alg S (hullSig.Answer q)} {ta' : ∀ q, Alg S (anySig.Answer q)}
  {B B' : ∀ _ : Stream, Behavior (Sight .empty) (List Bool)} {D : ∀ q, Behavior (Sight .empty) (S.Answer q)}
  (hull : ∀ q l o, (th q).Shown (display B) l o → (th' q).Shown (.onMachine D) l o)
  (any : ∀ q l o, (ta q).Shown (display B') l o → (ta' q).Shown (.onMachine D) l o)
include hull any

/-- The first part and the rounds show an execution of the text, if this holds of their calls. -/
theorem shown_isomRounds {q : PiQuery} {l r}
    (h : ShownThen ((isomRounds th ta).pre q) ((isomRounds th ta).rounds q) B B' l (some r)) :
    ((isometries q).subst (either th' ta')).Shown (.onMachine D) l (some (gather r)) := by
  obtain ⟨l₀, ⟨held, o⟩, l, first, rest, rfl⟩ := h
  have common : (q.common.inl.subst (either th' ta')).Shown (.onMachine D) l₀ (some (held, o)) := by
    rw [inl, subst_subst, shown_subst]
    exact first.of_subst (D := display B) (h := th) (ans' := ⊤) rfl (fun _ _ _ _ => trivial) fun q _ => hull q
  have rest : ((collect (q.count o) (q.round held o)).subst ta).Shown (display B') l (some r) :=
    subst_collect ta ▸ rest
  have rounds :
      ((collect (q.count o) (q.round held o)).inr.subst (either th' ta')).Shown (.onMachine D) l (some r) := by
    rw [inr, subst_subst, shown_subst]
    exact rest.of_subst (D := display B') (h := ta) (ans' := ⊤) rfl (fun _ _ _ _ => trivial) fun q _ => any q
  exact shown_map.2 ⟨r, common.bind rounds, rfl⟩

@[inherit_doc shown_isomRounds] theorem shown_ordersRounds {q : OrdersQuery} {l r}
    (h : ShownThen ((ordersRounds th ta).pre q) ((ordersRounds th ta).rounds q) B B' l (some r)) :
    ((orders q).subst (either th' ta')).Shown (.onMachine D) l (some (gather r)) := by
  obtain ⟨_, _, _, pre, rounds, rfl⟩ := h
  obtain ⟨_, _, _, front, kept, rfl⟩ := shown_bind.1 pre
  obtain ⟨o, call, rfl⟩ := shown_map.1 kept
  obtain ⟨_, e, _, first, rest, rfl⟩ := shown_bind.1 front
  obtain ⟨l', second, -⟩ := shown_map.1 rest
  obtain ⟨_, -, rfl⟩ := shown_map.1 first
  obtain ⟨_, -, rfl⟩ := shown_map.1 second
  rw [List.append_assoc, List.append_assoc]
  exact Shown.bind first (Shown.bind second (shown_isomRounds hull any ⟨_, o, _, call, rounds, rfl⟩))

end

variable {th ta} {C : ℕ} (hh : hullTask.Solves th (fun q => T 0 1 q.r 1) fun q => T 0 1 q.r 1)
  (ha : anyTask.Solves ta (·.steps C 1) 1)

private theorem rank_hullCall (q : PiQuery) : (q.hullCall q.sum).r = 2 * q.m :=
  (Fintype.card_sum ..).trans (by simp [two_mul])

private theorem ans_of_small (c c' : ℕ) : ∀ q a,
    (hullTask.small c).add (anyTask.small c') q a → hullTask.ans.add anyTask.ans q a :=
  add_sub (fun _ _ => Task.ans_of_small) fun _ _ => Task.ans_of_small

/-- Proposition 39.3 is called once. -/
private theorem size_hullCall {q : PiQuery} (h : q.Valid) {d x}
    (o : (q.single d).Asked (hullTask.ans.add anyTask.ans) (.inl x)) :
    (InterfaceCode.q x).size ≤ (InterfaceCode.q (S := hullSig) (q.hullCall q.sum)).size :=
  (congrArg _ (congrArg _ (h.asks_single d _ (o.mono (add_sub (fun _ _ => id) fun _ _ _ => trivial))))).le

/-- Step 3: the calls of Step 1 cost at most `T₁ + M` steps and space `T₁`, up to a polynomial factor. -/
private theorem costs_single {q : PiQuery} (h : q.Valid) {d} (hd : q.Fits d) {C' : ℕ} {M : ℝ} (hM : 0 ≤ M)
    (steps : ∀ x ε, (q.anyCall q.sum (q.terms d) x ε).steps C 1 ≤ slack C' q.m * M) :
    (q.single d).Asks (hullTask.ans.add anyTask.ans) (Costs (S := Gen) (Sum.elim hullTask.Valid anyTask.Valid)
      (Sum.elim (fun q => T 0 1 q.r 1) (·.steps C 1)) (Sum.elim (fun q => T 0 1 q.r 1) 1)
      (slack C' q.m * (T 0 1 q.m 1 + M)) (slack C' q.m * T 0 1 q.m 1)) := by
  have one : 1 ≤ T 0 1 q.m 1 := Sharp.one_le_T_zero
  refine fun y o => Costs.add ?_ ?_ y (h.asks_single d y (o.mono (add_sub (fun _ _ => id) fun _ _ _ => trivial)))
  · rintro _ rfl
    exact costs_hull one_le_two (by omega) h.pos C' (le_add_of_nonneg_right hM) _ ⟨h.hullIn, rank_hullCall q⟩
  · rintro _ ⟨x, hx, rfl⟩
    refine ⟨h.anyIn hd hx (SmallEps.half h.eps), (steps ..).trans ?_, one_le_slack one ..⟩
    gcongr
    exact le_add_of_nonneg_left (zero_le_one.trans one)

include hh ha

/-- Theorem 40.3 (a); its first sentence is `isPGroup_flagGroup`. -/
theorem solves_reduction :
    flagTask.Solves (answeredBy (S₂ := flagSig) reduction (either th ta)) (fun q => T 0 1 q.m 1 + q.W)
      fun q => T 0 1 q.m 1 := by
  obtain ⟨C', steps⟩ := exists_steps_flag C
  have both : Poly (.asked flagSig flagTask.Valid) fun q => (q.1, q.1.prepared) := poly_asked
  have hp := FlagQuery.poly_toPiQuery both.fst
  have costs (q : (Ctx.asked flagSig flagTask.Valid).ι) :=
    costs_single q.2.1 (q.2.1.fits_flag q.2.2) q.1.W_nonneg (steps q.2.1 q.2.2)
  exact .of_text_add hh.served ha.served (hh.refines.add ha.refines) ans_of_small
    implements_reduction (fun _ _ => feas_reduction _ _ both.fst (·.2) both.snd) (.const _)
    (fun q => q.1.events_single ..) (pbd_slack (PiQuery.polyU_m hp) C') costs (fun _ v => SmallEps.lt_one v.1.eps)
    (PiQuery.poly_hullCall hp both.snd.fst).2 fun q _ => size_hullCall q.2.1

/-- Theorem 40.3 (c); its first sentence is `isPGroup_residueGroup`. -/
theorem solves_residue :
    residueTask.Solves (answeredBy (S₂ := residueSig) residue (either th ta))
      (fun q => T 0 1 q.m 1 + (q.D : ℝ) ^ Real.logb 2 (q.m ^ 2 * q.e)) fun q => T 0 1 q.m 1 := by
  obtain ⟨C', steps⟩ := exists_steps_residue C
  have both : Poly (.asked residueSig residueTask.Valid) fun q => (q.1, q.1.prepared) := poly_asked
  have hp := ResidueQuery.poly_toPiQuery both.fst
  have fits {q : ResidueQuery} (v : residueTask.Valid q) : q.Fits (q.residueLadder q.T) :=
    v.2.elim fun _ => v.1.fits_residue
  have costs (q : (Ctx.asked residueSig residueTask.Valid).ι) :=
    costs_single q.2.1 (fits q.2) (by positivity) (steps q.2.1 q.1.T)
  exact .of_text_add hh.served ha.served (hh.refines.add ha.refines) ans_of_small
    implements_residue (fun _ _ => feas_residue _ _ both.fst (·.2) both.snd) (.const _)
    (fun q => q.1.events_single ..) (pbd_slack (PiQuery.polyU_m hp) C') costs (fun _ v => SmallEps.lt_one v.1.eps)
    (PiQuery.poly_hullCall hp both.snd.fst).2 fun q _ => size_hullCall q.2.1

/-- Theorem 40.3 (b): the first call takes `T₁` steps, and each of the fewer than `2^(u(u+1)/2)` others `W T₀`. -/
theorem solves_isometries : isomsTask.SolvesInRounds (isomRounds th ta) (fun q => T 0 1 q.m 1) (fun q => T 0 1 q.m 1)
    (fun q => flagBound q.u) PiQuery.W 1 := by
  obtain ⟨C', steps⟩ := exists_steps_flag C
  have both : Poly (.asked isomsSig isomsTask.Valid) fun q => (q.1, q.1.prepared, q.1.fixed) := poly_asked
  have hq := both.fst
  have hull (q : PiQuery) (h : q.Valid) := hh.implements.sure _ h.hullIn
  have call {q : PiQuery} (h : q.Valid) {x} (hx : q.IsHull x) (c) :=
    h.anyIn (h.fits_flag (isFlag_flagOf h.right c)) hx h.smallEps_flag
  have asks (q : PiQuery) (h : q.Valid) :
      (isometries q).Asks (hullTask.ans.add anyTask.ans) (Sum.elim hullTask.Valid anyTask.Valid) := by
    refine .bind (.bind (.inl (.step_bind (.step_bind (.bind (.ask h.hullIn) fun _ _ => .pure)))) ?_) fun _ _ => .pure
    rintro ⟨_, o⟩ first
    obtain ⟨rfl, ho⟩ := q.out_common first
    exact .inr (.collect fun c _ => (q.asks_round o c).of_top.mono
      fun _ ⟨x, hx, e⟩ => e ▸ call h (ho h.hullIn x hx) c)
  have hm := PiQuery.polyU_m hq
  refine
    { implements := funext (alg_isomRounds th ta) ▸ implements_isometries.subst (hh.refines.add ha.refines) asks
      pre := ?_
      count := .ite' Poly.var.snd.option_isSome.eq_true (flagCount.poly (PiQuery.un_u hq (·.2))).weaken (.const 0)
      count_le := fun q h ⟨_, o⟩ _ => ?_
      round := ?_
      eps := fun _ h => h.eps.1.le }
  · have first (q : (Ctx.asked isomsSig isomsTask.Valid).ι) :=
      rank_hullCall q.1 ▸ T_mul_le_slack one_le_two (by omega) q.2.pos 0
    refine .step_share both.snd.fst.fst fun sum => ?_
    have called := (hh.served.call (PiQuery.poly_hullCall hq.weaken sum) fun p => p.1.2.hullIn).absorb
      (pbd_slack hm 0).weaken (first ·.1) (first ·.1)
    exact .step_share both.snd.fst.snd.weaken fun ring =>
      (called.le Ctx.Le.refl.ext).map ((sum.weaken.mk ring).weaken.mk .var)
  · have := h.nonempty
    cases o
    exacts [Nat.zero_le _, (flagCount_lt_flagBound h.left.corank_pos).le]
  · refine ha.served.subst (fun _ _ _ => Task.ans_of_small) (fun c => ?_) (.const 1) (fun _ => PiQuery.events_round ..)
      (pbd_slack hm.weaken⁺ C') ?_
    · have kept (p : ((isomRounds th ta).begun isomsTask.Valid).ι) := p.1.1.out_common p.2.2
      have held : Poly ((isomRounds th ta).begun isomsTask.Valid) fun p => p.2.1 := .var
      have recorded := held.fst.congr (kept · |>.1)
      exact (PiQuery.feas_round hq.weaken.weaken (·.1.1.2) c recorded.fst.weaken recorded.snd.weaken
        both.snd.snd.weaken.weaken held.snd.weaken .var fun p => hull _ p.1.1.2 _ (kept p.1).2).congr
        fun p => by rw [← (kept p.1).1]
    · rintro ⟨⟨⟨q, valid⟩, ⟨_, o⟩, out⟩, c, _⟩
      obtain ⟨rfl, out⟩ := q.out_common out
      refine (q.asks_round o c).of_top.mono ?_
      rintro _ ⟨x, hx, rfl⟩
      exact ⟨call valid (hull q valid o out x hx) c, steps valid (isFlag_flagOf valid.right c) ..,
        one_le_slack le_rfl ..⟩

/-- Theorem 31.5. -/
theorem solves_orders : ordersTask.SolvesInRounds (ordersRounds th ta) (fun q => T 0 1 q.m 1) (fun q => T 0 1 q.m 1)
    (fun q => flagBound q.toPi.u) (fun q => ordersW q.toPi.u q.m) 1 := by
  have both : Poly (.asked ordersSig ordersTask.Valid)
      fun q => (q.1, q.1.toPi, q.1.toPi.prepared, q.1.toPi.fixed) := poly_asked
  have hq := both.fst
  have front {M W} : Timed (.asked ordersSig ordersTask.Valid) runAll (fun q => q.1.front) M W :=
    (Timed.step _ (PiQuery.poly_e both.snd.fst)).bind (fun _ _ ⟨_, h, e⟩ => h _ e)
      ((Timed.step _ (PiQuery.poly_flag both.snd.fst).weaken).map (.mk (.weaken .var) .var))
  have form := (OrdersQuery.poly_G hq).matrix_intCast
  have indices := form.enum_of_matrix.sum form.enum_of_matrix
  have nothing := (Poly.pi_zero indices (.const (0 : ℚ))).zbot.mk (poly_zero_like (poly_diag form form)).zbot
  have all := (solves_isometries hh ha).comap (T' := ordersTask) (front := OrdersQuery.front) (P := fun _ => True)
    (c := OrdersQuery.toPi) (idle := fun _ => ((⊥, ⊥), none)) (out := fun _ a => a) front
    (fun _ => .step_bind (.step_bind (.pure rfl))) (.const True) both.snd.weaken.weakenSub
    (nothing.weakenSub.mk .none)
    (fun _ ⟨_, _, shape⟩ _ => shape.valid_toPi)
    (fun _ _ ⟨_, _, shape⟩ _ => shape.promise) (fun _ _ no => (no trivial).elim)
    fun _ ⟨_, _, shape⟩ => ⟨shape.eps.1.le, le_rfl⟩
  have factor := ((PBd.const 2).mul (OrdersQuery.polyU_m hq).bd).pow 12
  refine { all with round := all.round.absorb factor.weaken⁺ (fun p => ?_) fun p => ?_ }
  all_goals obtain ⟨u, a, shape⟩ := p.1.1.2
  · exact shape.u_toPi ▸ shape.W_toPi_le.trans_eq (by push_cast; ring)
  · exact le_mul_of_one_le_left zero_le_one (mod_cast Nat.one_le_pow _ _ (Nat.mul_pos two_pos shape.valid_toPi.pos))

end Exchange

theorem Sharp.Circuits.via_reduction [Lagrange.Program] {𝒞 : Circuits} : 𝒞.Via Five.calls.reduction 𝒞.reduction :=
  (via_hull.either via_any).answeredBy _

theorem Sharp.Circuits.via_residue [Lagrange.Program] {𝒞 : Circuits} : 𝒞.Via Five.calls.residue 𝒞.residue :=
  (via_hull.either via_any).answeredBy _

end QL
