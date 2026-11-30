/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.Claims.Programs.Performed
public import QLStatement.P01.Side.AnsweringInBits
import QL.P01.Claims.Programs.WithOracle
public import QL.Close.Letters.Clerk.Replied
import QL.Given.Programs.Clerk

/-! # Corollary 9.11 for a given program whose queries and answers travel bit by bit -/

public section

open scoped ENNReal

namespace QL.ModuleLattices

open Alg Common Crypto

variable (A : Prog (Adjoin (Adjoin Empty)) Empty)

/-- An input, a bound for the steps and the lengths, a bound for the number of queries. -/
abbrev RunData : Type := BinaryTree × UnaryNumber × UnaryNumber

/-- On these data the run of `A` with the filtration oracle ends with a `good` output; its queries have ring degree at
most `n` and rank at most `k`, and their list is `fine`. -/
@[expose] def Suits (n k : ℕ) (d : RunData) (good : BinaryTree → Prop) (fine : List FiltQuery → Prop) : Prop :=
  1 ≤ d.2.2.n ∧ ∃ m,
  (AnswerLaw.law (W := 64 * 1) fun e q =>
    .pure (Letter.reply (sending (filtrationOf ·.q.G)) e.base.log q)).prob
    (m := m) A [(wordsOf d.1).length] d.2.1.n (wordsOf d.1) (fun r => r.side.log = [] ∧
      (∃ y, (good y ∧ bitSize y < d.2.1.n) ∧ Says r.out y) ∧ ∃ l : List FiltQuery,
        (fine l ∧ l.length ≤ d.2.2.n ∧ ∀ y ∈ l, filtrationProblem.IsInstance y ∧ y.n ≤ n ∧ y.k ≤ k) ∧
          Letter.queriesMade r.side.base.log = l.map bitsOf) ≠ 0

variable {A}

theorem shown_of_hearing {γ : Type} {t : Alg filtSig γ} {f l o}
    (h : (hearing t).Shown (Letter.asking (sending f)) l (some o)) : t.Shown (.queries (Alg.graph f)) l (some o) := by
  rw [hearing, shown_subst] at h
  refine Shown.mono_some (D := Display.withCalls ..) (fun q _ _ shown => ?_) (by rfl) h
  obtain ⟨_, ⟨rfl, heard⟩, rfl⟩ := shown_map.1 shown
  exact ⟨rfl, by rintro _ ⟨⟩; exact heard _ rfl ▸ map_listSpan_basisRows _⟩

open Classical in
/-- The interpreter asks what `A` asks, and it returns a `good` output. -/
theorem Suits.exists_wp_le {n k d good fine} (h : Suits A n k d good fine) {E : Fn filtSig}
    {charge : FiltQuery → ℝ≥0∞ →o ℝ≥0∞} (answer : ∀ y g, E y g ≤ charge y (g (filtrationOf y.q.G)))
    (refused : ∀ y, ¬filtrationProblem.IsInstance y → ∀ v, charge y v = ⊤) :
    ∃ l, (fine l ∧ l.length ≤ d.2.2.n ∧ ∀ y ∈ l, filtrationProblem.IsInstance y ∧ y.n ≤ n ∧ y.k ≤ k) ∧ ∃ y, good y ∧
      ∀ g, (interpreted A d.1 d.2.1.n).wp E 0 g ≤ l.foldl (fun v y => charge y v) (g y) := by
  obtain ⟨-, m, occurs⟩ := h
  let _ : Common.Coins filtSig := ⟨fun _ => .pure fun _ => false⟩
  obtain ⟨l, y, isFine, ⟨isGood, -⟩, run⟩ := Letter.wp_served_of_run (E := E) (charge := charge)
    (s := fun y _ => if filtrationProblem.IsInstance y then
      (Alg.ask (S := filtSig) y).bind fun Y => .pure (some (Y.map basisRows, 0)) else .pure none) (fun y _ k => by
      split_ifs with inst
      exacts [answer y _, le_top.trans_eq (refused y inst _).symm]) (fun _ => And.right) occurs
  refine ⟨l, isFine, y, isGood, fun g => (run _).trans ?_⟩
  have mono (l : List FiltQuery) : Monotone fun v => l.foldl (fun v y => charge y v) v := by
    induction l with
    | nil => exact monotone_id
    | cons y _ ih => exact ih.comp (charge y).mono
  refine mono l (iSup₂_le fun r spelt => ?_)
  have said : ∃ y : BinaryTree, Says r.1 y := ⟨y, spelt⟩
  exact le_of_eq (congrArg g (by rw [Option.elim, dite_eq_left said, said.choose_spec.unique spelt]))

open Classical in
private theorem Suits.wp_le {n k d good fine} (h : Suits A n k d good fine) : (interpreted A d.1 d.2.1.n).wp
    ((Laws.on filtAns).fn fun y => if filtrationProblem.IsInstance y ∧ y.n ≤ n ∧ y.k ≤ k then 1 else ⊤) 0
    (fun y => if good y then 0 else ⊤) ≤ d.2.2.n := by
  let price (y : FiltQuery) : ℝ≥0∞ := if filtrationProblem.IsInstance y ∧ y.n ≤ n ∧ y.k ≤ k then 1 else ⊤
  obtain ⟨l, ⟨-, count, within⟩, y, isGood, run⟩ := h.exists_wp_le (E := (Laws.on filtAns).fn price)
    (charge := fun y => ⟨(price y + ·), fun _ _ le => add_le_add_right le _⟩)
    (fun y _ => Laws.fn_le_const fun _ answer => (Laws.ans_on.1 answer).symm ▸ le_rfl)
    fun y bad _ => by simp [price, bad]
  have paid (v : ℝ≥0∞) : l.foldl (fun v y => price y + v) v = l.length + v := by
    clear count run
    induction l generalizing v with
    | nil => simp
    | cons y l ih =>
      rw [List.foldl_cons, ih (fun y mem => within y (.tail _ mem)),
        show price y = 1 from ite_eq_left (within y (.head _)), List.length_cons, Nat.cast_succ, add_assoc]
  exact (run _).trans ((paid _).trans_le (by simpa [isGood] using count))

open Classical in
/-- If the interpreter ends with answers to queries that are `known` only, then `A` asks no others. -/
theorem Suits.known {n k d good fine} (h : Suits A n k d good fine) {known : FiltQuery → Prop} {o}
    (out : (interpreted A d.1 d.2.1.n).Out (fun q a => filtAns q a ∧ known q) o) : ∃ l, fine l ∧ ∀ y ∈ l, known y := by
  let charge (y : FiltQuery) (v : ℝ≥0∞) := if filtrationProblem.IsInstance y then if known y then v else 0 else ⊤
  obtain ⟨l, ⟨isFine, -, within⟩, y, -, run⟩ := h.exists_wp_le
    (E := (Laws.on (S := filtSig) fun q a => filtAns q a ∧ known q).fn 0)
    (charge := fun y => ⟨charge y, fun _ _ le => by unfold charge; split_ifs <;> simp [le]⟩)
    (fun y g => (Laws.fn_le_const fun _ answer => by
      obtain ⟨rfl, isKnown⟩ := Laws.ans_on.1 answer
      dsimp only [charge, OrderHom.coe_mk]
      split_ifs <;> simp).trans_eq (zero_add _)) fun y bad _ => ite_eq_right bad
  refine ⟨l, isFine, ?_⟩
  have ended (v) (pos : l.foldl (fun v y => charge y v) v ≠ 0) : v ≠ 0 ∧ ∀ y ∈ l, known y := by
    clear isFine run
    induction l generalizing v with
    | nil => exact ⟨pos, nofun⟩
    | cons y l ih =>
      obtain ⟨first, rest⟩ := ih (fun y mem => within y (.tail _ mem)) _ pos
      simp only [charge, (within y (.head _)).1, ite_true, ne_eq, ite_eq_right_iff, not_forall] at first
      exact ⟨first.2, List.forall_mem_cons.2 ⟨first.1, rest⟩⟩
  exact (ended 1 (zero_lt_one.trans_le ((out.le_wp_on (f := 1)).trans (run 1))).ne').2

variable {δ : Type} [Enc δ] {π : δ → RunData} {n k : δ → ℕ}

variable (A π n k) in
/-- The program `A` on all inputs whose data suit it. -/
@[expose] noncomputable def onSuited : FiltProblem
    (ι := {d // 1 ≤ n d ∧ 2 ≤ k d ∧ ∃ good fine, Suits A (n d) (k d) (π d) good fine}) (fun _ => δ) fun _ =>
      BinaryTree where
  n d := n d
  k d := k d
  queries d := (π d).2.2.n
  ρ _ := 1
  data d := d.1
  text d := interpreted A (π d).1 (π d).2.1.n
  key d := enc (n d, k d)

private theorem brisk_interpreted (classical : A.classical) {Γ : Ctx} {x : Γ.ι → BinaryTree} {T : Γ.ι → ℕ}
    (hx : Poly Γ x) (hT : PolyU Γ T) : Brisk Γ (fun _ => filtAns) fun i => interpreted A (x i) (T i) := by
  classical
  let _ : Common.Coins filtSig := ⟨fun _ => .pure fun _ => false⟩
  let Δ := Γ.ext (fun _ => FiltQuery × ℕ) fun i p => p.2 ≤ T i
  have query : Poly Δ fun p => p.2.1.1 := Poly.var.fst
  have inst : Poly Δ fun p => filtrationProblem.IsInstance p.2.1.1 :=
    query.filtQuery_valid.and' ((Poly.const 1).nat_le query.un_filtQuery_k.toPoly)
  have answer : Brisk (Δ.sub fun p => filtrationProblem.IsInstance p.2.1.1) (fun _ => filtAns) fun p =>
      (Alg.ask (S := filtSig) p.1.2.1.1).bind fun Y => .pure (some (Y.map basisRows, 0)) :=
    .bind (.ask query.weakenSub
      (.filtrationOf (Given.poly_G (FiltQuery.poly_q query.weakenSub)) fun p => p.2.1.posDef))
      (.pure (.some (.mk (Poly.var.list_map Poly.var.basisRows) (.const 0))))
  have run := Letter.brisk_served (O := SentChain) (ans := fun _ => filtAns)
    (s := fun _ y _ => if filtrationProblem.IsInstance y then
      (Alg.ask (S := filtSig) y).bind fun Y => .pure (some (Y.map basisRows, 0)) else .pure none)
    .filtQuery (.pure (.lam (.fin .var) (.const false))) (.ite inst answer (.pure .none))
    classical hx hT hT fun _ y _ => by
      split_ifs
      exacts [by rintro _ ⟨_, -, rfl⟩ _ ⟨⟩; exact Nat.zero_le _, .pure nofun]
  have output {R} : Poly (Γ.ext (fun i => Option (BitVec (T i) × ℕ)) R) fun p =>
      (p.2.1.bind fun r => said r.1).getD BinaryTree.nil :=
    (Poly.var.option_bind (ProgramTable.poly_said .val hT.weaken⁺ Poly.var.fst)).option_getD (.const _)
  refine (run.bind (k := fun _ o => .pure ((o.bind fun r => said r.1).getD BinaryTree.nil)) (.pure output)).congr
    fun i => congrArg (Alg.bind _) (funext ?_)
  rintro (_ | r)
  · rfl
  by_cases spelt : ∃ y : BinaryTree, Says r.1 y
  · rw [Option.bind_some, said_eq_some.2 spelt.choose_spec, Option.elim, dite_eq_left spelt]
    rfl
  · rw [Option.bind_some, Option.eq_none_iff_forall_ne_some.2 fun y e => spelt ⟨y, said_eq_some.1 e⟩, Option.elim,
      dite_eq_right spelt]
    rfl

theorem feasible_onSuited (classical : A.classical) (read : ∀ {Γ : Ctx} {d : Γ.ι → δ}, Poly Γ d →
    Poly Γ fun i => (π (d i), n (d i), k (d i))) : (onSuited A π n k).Feasible := by
  choose good fine suits using
    fun d : {d // 1 ≤ n d ∧ 2 ≤ k d ∧ ∃ good fine, Suits A (n d) (k d) (π d) good fine} => d.2.2.2
  have input := (read (poly_roomy (ρ := (onSuited A π n k).ρ) (x := (onSuited A π n k).data))).fst
  have bounds := (read (Poly.given (x := (onSuited A π n k).data))).snd
  exact
    { oracular :=
        { brisk := brisk_interpreted classical input.fst input.snd.fst
          within d y asked :=
            have ⟨⟨module, nonzero⟩, small⟩ : filtrationProblem.IsInstance y ∧ y.n ≤ n d ∧ y.k ≤ k d :=
              by_contra fun bad =>
              ENNReal.natCast_ne_top _
                (top_le_iff.1 ((ite_eq_right bad).ge.trans (asked.le_wp_on.trans (suits d).wp_le)))
            ⟨module, nonzero, small⟩
          queries := input.snd.snd
          pos d := (suits d).1
          count d := le_trans ((wp_mono_laws (fun _ => le_rfl) (fun _ => by dsimp only; split <;> simp) le_rfl).trans
            (wp_mono (Laws.good ..) fun _ _ => zero_le)) (suits d).wp_le }
      n_pos d := d.2.1
      two_le d := d.2.2.1
      room_pos _ := le_rfl
      room_le _ := Nat.one_le_two_pow
      room_le_rpow _ := Nat.cast_one.trans_le (Real.one_le_rpow one_le_two (sq_nonneg _))
      degree := bounds.fst
      rank := ⟨_, bounds.snd, fun _ => ⟨le_rfl, Nat.le_mul_of_pos_left _ (by decide)⟩, .of_enc id⟩ }

theorem Suits.sure {n k d good fine} (h : Suits A n k d good fine) :
    (interpreted A d.1 d.2.1.n).Sure filtAns good :=
  fun _ out => by_contra fun bad =>
    ENNReal.natCast_ne_top _ (top_le_iff.1 ((ite_eq_right bad).ge.trans (out.le_wp_on.trans h.wp_le)))

variable (A)

/-- Corollary 9.11 on the machine, over the algorithm `stop` of Corollary 9.9. -/
theorem exists_answeringInBits (classical : A.classical) {stop} (hs : Certifies stop) : ∃ᵈ x : ReportingProg,
    ∀ [Sampler.Supplier] {T}, Budgeted stop T → @AnsweringInBits _ (settings T) x.prog x.verifier x.C A := by
  obtain ⟨x, solved⟩ := (feasible_onSuited (π := id) (n := (·.2.1.n + 2)) (k := (·.2.1.n + 2)) classical fun input =>
    ((PolyU.toPoly input.snd.fst).nat_add (.const 2)).share fun wide => input.weaken.mk (wide.mk wide)).exists_solver hs
  refine ⟨x, fun paper _ => (solved.queries paper (label := fun d => enc d.1.2.1.n) fun _ _ same =>
    congrArg (fun m => enc (m + 2, m + 2)) (Enc.Injective.inj same)).imp fun _ queries y t T q₀ κ good hq hκ computes =>
      ?_⟩
  obtain ⟨asks, few⟩ := computes (filtrationOf ·.q.G) fun _ inst => (sol_iff inst.1).2 rfl
  have small (y : FiltQuery) (inst : filtrationProblem.IsInstance y) (short : bitSize y < T) :
      y.n ≤ T + 2 ∧ y.k ≤ T + 2 :=
    have rank_le : y.r ≤ leafCount y := (le_add_left (dim_le_leafCount y.q.Z.row)).trans y.leafCount_matrices_le
    have fits : y.r ≤ T + 2 := rank_le.trans ((leafCount_le_length_bitsOf y).trans (le_add_right short.le))
    ⟨((Nat.le_mul_of_pos_left _ inst.2).trans inst.1.rank_eq.ge).trans fits, (Nat.div_le_self ..).trans fits⟩
  obtain ⟨m, runs⟩ := asks.asked
    (fine := fun l => True ∧ l.length ≤ q₀ ∧ ∀ y ∈ l, filtrationProblem.IsInstance y ∧ y.n ≤ T + 2 ∧ y.k ≤ T + 2)
    (fun l o shown => have ⟨count, all⟩ := few l o (shown_of_hearing shown)
      ⟨trivial, List.length_reverse.trans_le count, fun y mem => have ⟨inst, short⟩ := all y (List.mem_reverse.1 mem)
        ⟨inst, small y inst short⟩⟩) fun _ _ _ _ _ => rfl
  have suits : Suits A (T + 2) (T + 2) (y, ⟨T⟩, ⟨q₀⟩) good ⊤ := ⟨hq, m, (runs T le_rfl).trans_ne one_ne_zero⟩
  exact ⟨solved.solvesVerifiably hs (i := ⟨_, by omega, by omega, good, _, suits⟩) hκ suits.sure,
    queries ⟨_, by omega, by omega, good, _, suits⟩ κ⟩

end QL.ModuleLattices
