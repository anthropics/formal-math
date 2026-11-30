/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.Claims.Programs.QueriedInBits
public import QL.P01.Zero.Guest
import QL.Text.Alg.Hosted.Replies
import QL.Text.Alg.Law.Chance
import QL.Machine.Runs.Halting
import Crypto.World.Weights
import QL.Text.Alg.Law.Weights
import QL.Text.Alg.Records.Determined

/-! # Corollary 9.11 when the queries are answered by executions of any program that meets Corollary 9.9 -/

public section

open scoped ENNReal NNReal

namespace QL

open Alg Common Crypto

/-- A program that carries out `t` returns its outputs with the probabilities of `t`. -/
theorem Long.Runs.returns_law {α β : Type} [Enc α] [Enc β] [Enc.Injective β] {s κ T levels} {x : α}
    {t : Alg runSig (Option β)} {μ} (h : Long.Runs s κ (enc x) t T levels) (law : t.Dist runLaws μ) {N : ℝ}
    (le : T ≤ N) : P01.Returns s.prog κ x N N fun prob => ∀ S : Set β, prob S = μ.prob (some '' S) := by
  intro input given
  obtain ⟨qubits, halts⟩ := h.halts input given.1 given.begins
  refine ⟨T + 1, qubits.mono le, T, le, halts, fun S => ?_⟩
  let p (good : BitVec (T + 1) → Prop) : ℝ := outputWeight s.prog [κ] T input good
  have lower (S : Set β) : μ.prob (some '' S) ≤ p fun r => ∃ y ∈ S, Says r y := by
    have miss : (t.prob runLaws fun o => ¬∃ y, o = some y ∧ y ∈ S) ≤ .ofReal (μ.prob (some '' S)ᶜ) :=
      (law.prob _).le.trans (ENNReal.ofReal_le_ofReal (μ.pr_mono fun _ out ⟨y, mem, same⟩ => out ⟨y, same.symm, mem⟩))
    simpa [PMF.pr_compl] using
      h.le_says given.1 given.begins (fun _ _ short => short.trans (Nat.lt_succ_self T)) (μ.pr_nonneg _) miss
  have failure : μ.prob {none} ≤ p fun r => r.setWidth 1 = 0 := by
    have fails := h.fails input given.1 given.begins
    rw [law.prob, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (μ.pr_nonneg _),
      ENNReal.ofReal_le_ofReal_iff (outputWeight_nonneg _), outputWeight_setWidth (Nat.le_add_left 1 T)] at fails
    exact le_trans (by linarith! [μ.pr_compl {none}]) fails
  have marked {r : BitVec (T + 1)} {y : β} (spelt : Says r y) : r.setWidth 1 ≠ 0 := fun zero => by
    have first : r.getLsbD 0 = true := by
      simpa [bitList, -BitVec.getLsbD_eq_getElem] using (spelt.getElem (i := 0) (Nat.succ_pos _)).symm
    simpa [first, -BitVec.getLsbD_eq_getElem] using congrArg (·.getLsbD 0) zero
  have apart : (p fun r => ∃ y ∈ Sᶜ, Says r y) + (p fun r => r.setWidth 1 = 0) ≤ p fun r => ¬∃ y ∈ S, Says r y := by
    simp only [p, outputWeight, Prog.haltedPayoff, ← List.sum_map_add]
    refine List.sum_le_sum fun r mem => ?_
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (Prog.run_weight_nonneg _ _ _ _ _ _ _ _ r mem)
    by_cases other : ∃ y ∈ Sᶜ, Says r.out y
    · obtain ⟨y, notMem, spelt⟩ := id other
      rw [ite_eq_left other, ite_eq_right (marked spelt),
        ite_eq_left fun ⟨_, mem, spelt'⟩ => notMem (spelt'.unique spelt ▸ mem), add_zero]
    · rw [ite_eq_right other, zero_add]
      by_cases zero : r.out.setWidth 1 = 0
      · rw [ite_eq_left zero, ite_eq_left fun ⟨_, _, spelt⟩ => marked spelt zero]
      · rw [ite_eq_right zero]
        split <;> simp
  have total := outputWeight_add_not_le (P := s.prog) (ps := [κ]) (T := T) (input := input)
    fun r : BitVec (T + 1) => ∃ y ∈ S, Says r y
  have cover : 1 - μ.prob (some '' S) ≤ μ.prob (some '' Sᶜ) + μ.prob {none} := by
    rw [← μ.pr_compl]
    refine (μ.pr_mono ?_).trans (μ.pr_union_le ..)
    rintro (_ | y) <;> simp
  exact le_antisymm (by linarith [lower Sᶜ]) (lower S)

/-- The prices of the members of a list, with the weights `1, 1/2, 1/4, …`, and `v` with the next weight. -/
private noncomputable def halvingSum {X : Type} (p : X → ℝ≥0) (v : ℝ≥0) (l : List X) : ℝ≥0 :=
  l.foldr (fun x w => p x + w / 2) v

/-- These sums determine the list. -/
private theorem eq_of_halvingSum_le {X : Type} {a b : List X} (h : ∀ p v, halvingSum p v a ≤ halvingSum p v b) : a =
    b := by
  classical
  have small (l : List X) (p : X → ℝ≥0) (le : ∀ x, p x ≤ 1) : (halvingSum p 0 l : ℝ) < 2 := by
    induction l with
    | nil => simp [halvingSum]
    | cons x l ih =>
      have : (p x : ℝ) ≤ 1 := le x
      change (p x : ℝ) + halvingSum p 0 l / 2 < 2
      linarith
  have free (l : List X) : (halvingSum (fun _ => 0) 1 l : ℝ) ≤ 1 := by
    induction l with
    | nil => simp [halvingSum]
    | cons x l ih =>
      change (0 : ℝ) + halvingSum (fun _ => 0) 1 l / 2 ≤ 1
      linarith
  induction a generalizing b with
  | nil =>
    obtain _ | ⟨z, b⟩ := b
    · rfl
    have : (1 : ℝ) ≤ 0 + halvingSum (fun _ => 0) 1 b / 2 := h (fun _ => 0) 1
    linarith [free b]
  | cons x a ih =>
    obtain _ | ⟨z, b⟩ := b
    · have : (1 : ℝ) + halvingSum (fun _ => 1) 0 a / 2 ≤ 0 := h (fun _ => 1) 0
      linarith [(halvingSum (fun _ => 1) 0 a).coe_nonneg]
    obtain rfl : x = z := by
      by_contra ne
      let p (w : X) : ℝ≥0 := if w = x then 1 else 0
      have : (p x : ℝ) + halvingSum p 0 a / 2 ≤ p z + halvingSum p 0 b / 2 := h p 0
      simp only [p, ite_true, ite_eq_right (Ne.symm ne), NNReal.coe_one, NNReal.coe_zero] at this
      linarith [small b p fun w => by unfold p; split <;> simp, (halvingSum p 0 a).coe_nonneg]
    refine congrArg _ (ih fun p v => ?_)
    have : (p x : ℝ) + halvingSum p v a / 2 ≤ p x + halvingSum p v b / 2 := h p v
    exact NNReal.coe_le_coe.1 (by linarith)

namespace ModuleLattices

section
variable {α : Type} {t t' : Alg filtSig α} {l : List FiltQuery} {y : α} {q₀ : ℕ}

/-- With the filtration oracle, `t` asks the queries `l`, in this order, and returns `y`. -/
abbrev Traced (t : Alg filtSig α) (l : List FiltQuery) (y : α) : Prop := t.Shown (.queries filtAns) l (some y)

theorem Traced.asking (run : Traced t l y) (proper : ∀ x ∈ l, Proper x) (few : l.length ≤ q₀) (pos : 1 ≤ q₀) :
    Asking t q₀ :=
  ⟨pos, (congrArg (t.wp · 0 0) Laws.fn_graph).trans_le ((run.wp_det _ _).trans_le (by simpa [Pi.one_def] using few)),
    fun x asked => proper x (run.mem_of_asked asked)⟩

/-- The verification of Corollary 9.11 (b) gives the same verdict. -/
theorem Traced.out_check (run : Traced t l y) (run' : Traced t' l y) {z b}
    (out : (check (S := noInterface) guarded t z).Out ⊤ b) : (check (S := noInterface) guarded t' z).Out ⊤ b := by
  classical
  obtain ⟨verdicts, verified, rest⟩ := out
  refine ⟨verdicts, verified, out_step_bind.2 ?_⟩
  rw [out_step_bind] at rest
  split_ifs at rest ⊢ with all
  swap
  · exact rest
  obtain ⟨o, replay, verdict⟩ := rest
  refine ⟨o, run.out_hosted run' (I := (· = z.2)) ?_ rfl replay, verdict⟩
  rintro q - _ rfl _ ⟨_, -, rfl⟩ r found
  obtain ⟨a, listed, rfl⟩ := Option.map_eq_some_iff.1 found
  exact ⟨((all_verdicts verified).1 all _ (List.of_mem_dlookup listed)).eq, rfl⟩

variable {S : Interface} {L : Laws S} {stop : ∀ x : FiltQuery, Alg S (Option (x.Chain × x.Cert))}

private theorem Traced.dist_reported (run : Traced t l y) (run' : Traced t' l y) (proper : ∀ x ∈ l, Proper x)
    (hs : Vouches L stop) {μ} (law : (reported stop q₀ t).Dist L μ) : (reported stop q₀ t').Dist L μ := fun g => by
  refine (run'.wp_hosted_congr (L.good 0) run (I := ⊤) (fun x mem _ _ => sure_queryHost ?_) trivial _).trans (law g)
  rintro r out _ ⟨⟩
  exact ⟨(hs.sure x (proper x mem).1 (proper x mem).2 _ out r rfl).1, trivial⟩

end

variable {Q : Prog Empty Empty} {stop : ∀ x : FiltQuery, Alg runSig (Option (x.Chain × x.Cert))}
  {K : ∀ x, PMF (certSig.Answer x)}

/-- Every call on a module lattice has the law `K`. -/
abbrev HasLaws (O : certSig.Oracle) (K : ∀ x, PMF (certSig.Answer x)) : Prop :=
  ∀ past (X : ModuleLattice), O past X.query = K X.query

/-- The calls, as the text of Corollary 9.11 makes them. -/
abbrev calling (x : FiltQuery) : Alg certSig (Option (x.Chain × x.Cert)) := .ask (S := certSig) x

namespace ExecutedBy

variable (h : ExecutedBy Q stop K)
include h

private theorem vouches {L : Laws certSig} (same : ∀ x, Proper x → L x = {K x}) : Vouches L calling where
  sure x valid rank := by
    rintro o ⟨μ, mem, occurs⟩
    obtain rfl : μ = K x := by simpa [same x ⟨valid, rank⟩] using mem
    exact h.certifies.sure x valid rank o ((h.dist x).out occurs)
  fail x valid rank :=
    ((Law.ask (same x ⟨valid, rank⟩)).prob _).trans_le (((h.dist x).prob _).ge.trans (h.certifies.fail x valid rank))

variable {α : Type} {t : Alg filtSig α} {l : List FiltQuery} {y : α} {q₀ : ℕ} {O : certSig.Oracle}
  (run : Traced t l y) (proper : ∀ x ∈ l, Proper x) (few : l.length ≤ q₀) (pos : 1 ≤ q₀) (follows : HasLaws O K)
include run proper few pos follows

/-- Corollary 9.11, for any text. -/
theorem queried_text :
    (queried calling q₀ t).chance O {none} ≤ 1 / 2 ∧
      (queried calling q₀ t).chance O {o | ∀ z ∈ o, z.1 = y ∧ Checked t z} = 1 ∧ ∀ z, Checked t z → z.1 = y := by
  have asking := run.asking proper few pos
  let L : Laws certSig := fun x => Set.range (O · x)
  have laws past x : O past x ∈ L x := ⟨past, rfl⟩
  have answers := h.vouches (L := L) fun x ⟨valid, rank⟩ => Set.range_eq_singleton fun past =>
    follows past (.ofValid valid rank)
  have sound z (checked : Checked t z) : z.1 = y := Out.det checked.out (run.out Display.answers_queries)
  have rounds := asking.rounds_queried answers (T := 0) (fun x => (wp_ask_le ..).trans_eq (by simp)) run.events_ne_top
  refine ⟨chance_le laws (by norm_num) ((asking.prob_queried answers).trans_eq (by simp)),
    Alg.chance_le_one.antisymm ?_, sound⟩
  have never : (queried calling q₀ t).prob L (· ∉ {o | ∀ z ∈ o, z.1 = y ∧ Checked t z}) ≤ .ofReal 0 :=
    (prob_eq_zero fun o occurs => not_not.2 fun z hz =>
      have checked := asking.checked_queried answers o occurs z hz
      ⟨sound z checked, checked⟩).trans_le zero_le
  exact (sub_zero _).ge.trans (le_chance laws rounds le_rfl never)

/-- The law of the text with the oracle is that of the algorithm that executes the program. -/
private theorem exists_law : ∃ μ, (reported stop q₀ t).Dist runLaws μ ∧
    ∀ A, (reported calling q₀ t).chance O A = μ.prob A := by
  have asking := run.asking proper few pos
  have answers := h.vouches (L := .one K) fun _ _ => rfl
  have rounds := asking.rounds_queried answers (T := 0) (fun x => (wp_ask_le ..).trans_eq (by simp)) run.events_ne_top
  obtain ⟨μ, law⟩ := exists_dist (t := reported calling q₀ t) rounds
  let L : Laws certSig := fun x => Set.range (O · x)
  have laws past x : O past x ∈ L x := ⟨past, rfl⟩
  have serves : Alg.Serves filtAns t (Laws.one K).ans (queryHost calling (Nat.clog 2 (2 * q₀))) ⊤ := by
    refine fun x _ asked _ => sure_queryHost ?_
    rintro r out _ ⟨⟩
    exact ⟨(answers.sure x (asking.valid x asked).1 (asking.valid x asked).2 _ out r rfl).1, trivial⟩
  have asks : (reported calling q₀ t).Asks (Laws.one K).ans Proper :=
    (asks_hosted serves trivial fun x _ asked _ =>
      .step_bind (.bind (.tries (.ask (asking.valid x asked))) fun _ _ => .step_bind .pure)).bind fun _ _ => .pure
  have same p τ g : (reported calling q₀ t).wp (L.fn p) τ g = (reported calling q₀ t).wp ((Laws.one K).fn p) τ g :=
    wp_congr_fn (Laws.good _ p) (fun x asked => funext fun k => by
      rw [Laws.fn, show L x = Laws.one K x from Set.range_eq_singleton fun past =>
        follows past (.ofValid (asks x asked).1 (asks x asked).2), Laws.fn]) g
  have upper A : (reported calling q₀ t).prob L (· ∈ A) ≤ .ofReal (μ.prob A) := ((same ..).trans (law.prob _)).le
  refine ⟨μ, reported_eq ▸ law.subst fun x _ => h.dist x, fun A => le_antisymm
    (chance_le laws (μ.pr_nonneg _) (upper A)) ?_⟩
  simpa [PMF.pr_compl] using le_chance laws ((same ..).trans_ne rounds) (μ.pr_nonneg Aᶜ) (upper Aᶜ)

end ExecutedBy

variable {A : Prog (Adjoin (Adjoin Empty)) Empty}

open Classical in
/-- The interpreter asks the queries of `A` in the order of `A`. -/
private theorem Suits.traced {n k d y} {l : List FiltQuery} (h : Suits A n k d (· = y) (· = l.reverse))
    (halts : (interpreted A d.1 d.2.1.n).events (.on filtAns) ≠ ⊤) :
    Traced (interpreted A d.1 d.2.1.n) l y ∧ l.length ≤ d.2.2.n ∧ ∀ x ∈ l, Proper x := by
  obtain ⟨y', out⟩ := exists_out_det one_ne_zero
    (ne_top_of_le_ne_top halts (wp_det_le (S := filtSig) (O := fun x => filtrationOf x.q.G) fun _ _ => rfl))
  obtain rfl := h.sure y' out
  obtain ⟨l', run⟩ := Out.exists_shown (D := .queries filtAns) (fun _ => ⟨[], rfl⟩)
    (out.mono fun q _ answer => ⟨[q], rfl, fun _ same => Option.some.inj same ▸ answer⟩)
  let charge (p : FiltQuery → ℝ≥0) (x : FiltQuery) : ℝ≥0∞ →o ℝ≥0∞ :=
    ⟨fun v => if filtrationProblem.IsInstance x then p x + v / 2 else ⊤, fun _ _ le => by
      dsimp only
      split
      exacts [by gcongr, le_rfl]⟩
  have paid p := h.exists_wp_le (E := fun x g => charge p x (g (filtrationOf x.q.G))) (charge := charge p)
    (fun _ _ => le_rfl) fun _ bad _ => ite_eq_right bad
  obtain ⟨_, ⟨rfl, few, valid⟩, -⟩ := paid 0
  replace valid x (mem : x ∈ l) := (valid x (List.mem_reverse.2 mem)).1
  refine ⟨eq_of_halvingSum_le (a := l') (b := l) (fun p v => ?_) ▸ run, List.length_reverse.ge.trans few, valid⟩
  have below (u : List FiltQuery) : (halvingSum p v u : ℝ≥0∞) ≤ u.foldr (charge p · ·) v := by
    induction u with
    | nil => rfl
    | cons x u ih =>
      change ((p x + halvingSum p v u / 2 : ℝ≥0) : ℝ≥0∞) ≤ ite ..
      split
      exacts [by push_cast [ENNReal.coe_div two_ne_zero]; gcongr, le_top]
  have exact (u : List FiltQuery) (valid : ∀ x ∈ u, filtrationProblem.IsInstance x) :
      u.foldr (charge p · ·) v = halvingSum p v u := by
    induction u with
    | nil => rfl
    | cons x u ih =>
      change ite .. = ((p x + halvingSum p v u / 2 : ℝ≥0) : ℝ≥0∞)
      rw [ite_eq_left (valid x (.head _)), ih fun x mem => valid x (.tail _ mem)]
      push_cast [ENNReal.coe_div two_ne_zero]
      rfl
  obtain ⟨_, ⟨rfl, -⟩, _, rfl, bound⟩ := paid p
  rw [← ENNReal.coe_le_coe, ← exact l valid, ← List.foldl_reverse]
  exact (below l').trans ((run.foldr_le_wp (charge p) fun _ => v).trans (bound fun _ => v))

/-- Corollary 9.11 on the machine: the quantum program has the law of the text whose calls are executions of `Q`, and
the classical program, which is the same for all `Q`, gives the verdict of the verification. -/
theorem exists_solvesSuited (classical : A.classical) : ∃ V C', ∀ {Q stop K}, ExecutedBy Q stop K →
    ∃ P C, ∀ d n k κ, 1 ≤ n → 2 ≤ k → 1 ≤ κ →
      (∀ good fine, Suits A n k d good fine →
        (SolvesWithin P κ (d, n, k) (steps C n k κ) fun o : BinaryTree × List Bool =>
          (good o.1 ∧ o.2.length ≤ certBits C n k κ ∧ Rules V C' 1 ((d, n, k), o) true) ∧
            ∃ l : List Answered, o.2 = bitsOf l ∧ l.length ≤ d.2.2.n ∧ (∀ e ∈ l, e.Passes) ∧
              ∃ queries, fine queries ∧ ∀ y ∈ queries, ∃ e ∈ l, e.1 = y) ∧
        ∀ o : BinaryTree × List Bool, ∃ b, Rules V C' 1 ((d, n, k), o) b ∧ (b → good o.1)) ∧
      ∀ (t : Alg filtSig BinaryTree) l y, Traced t l y → Suits A n k d (· = y) (· = l.reverse) →
        (∀ O, HasLaws O K → P01.Returns P κ (d, n, k) (steps C n k κ) (steps C n k κ) fun prob =>
          ∀ S, prob S = (reported calling d.2.2.n t).chance O (some '' S)) ∧
        ∀ y' (r : List Answered), r.length ≤ d.2.2.n →
          ∃ b, Rules V C' 1 ((d, n, k), y', bitsOf r) b ∧ (check (S := noInterface) guarded t (y', r)).Out ⊤ b := by
  classical
  have family := feasible_onSuited (δ := RunData × ℕ × ℕ) (π := (·.1)) (n := (·.2.1)) (k := (·.2.2)) classical id
  obtain ⟨_, _, paper⟩ := exists_budgeted
  obtain ⟨v, -, -, rules, -⟩ := family.exists_solver paper.certifies
  refine ⟨v.verifier, v.C, fun h => ?_⟩
  obtain ⟨x, solved⟩ := family.exists_solver h.certifies
  refine ⟨x.prog, x.C, fun d n k κ degree rank hκ => ⟨fun good _ suits => ?_, fun t l y run suits => ?_⟩⟩
  · have rules := rules ⟨(d, n, k), degree, rank, good, _, suits⟩
    refine ⟨(solved.solvesRecording h.certifies (i := ⟨(d, n, k), degree, rank, good, _, suits⟩) hκ suits.sure).mono
      le_rfl ?_, fun o => ⟨_, rules o, fun accepted => suits.sure _ (of_decide_eq_true accepted).out⟩⟩
    rintro ⟨y, _⟩ ⟨⟨isGood, short, -⟩, l, rfl, few, checked⟩
    refine ⟨⟨isGood, short, (?_ : _ = true) ▸ rules (y, bitsOf l)⟩, l, rfl, few, checked.passes,
      suits.known checked.out_recorded⟩
    exact decide_eq_true ⟨l, FiltProblem.spelled_bitsOf few, checked⟩
  let i : {d : RunData × ℕ × ℕ // 1 ≤ d.2.1 ∧ 2 ≤ d.2.2 ∧ ∃ good fine, Suits A d.2.1 d.2.2 d.1 good fine} :=
    ⟨(d, n, k), degree, rank, _, _, suits⟩
  obtain ⟨run', few, proper⟩ := suits.traced (family.oracular.brisk.events_ne_top i)
  refine ⟨fun O follows => ?_, fun y' r short => ?_⟩
  · obtain ⟨μ, law, chance⟩ := h.exists_law run proper few suits.1 follows
    obtain ⟨_, runs, le⟩ := solved.carries.choose_spec i κ
    simp only [chance]
    exact runs.returns_law (run.dist_reported run' proper h.certifies.answers law) (le hκ)
  · obtain ⟨b, out⟩ := (family.oracular.brisk_check.halts ⟨i, (y', r), trivial⟩).out
    refine ⟨b, ?_, run'.out_check run out⟩
    refine (?_ : b = _) ▸ rules i (y', bitsOf r)
    have written := FiltProblem.spelled_bitsOf (i := i)
      (p := onSuited (δ := RunData × ℕ × ℕ) A (·.1) (·.2.1) (·.2.2)) short
    refine Bool.eq_iff_iff.2 (.trans ⟨?_, fun ⟨r', spelled, checked⟩ => ?_⟩ decide_eq_true_iff.symm)
    · rintro rfl
      exact ⟨r, written, out⟩
    · obtain rfl := Enc.Injective.inj (spelled.1.trans written.1.symm)
      exact out.unique checked

end ModuleLattices

end QL
