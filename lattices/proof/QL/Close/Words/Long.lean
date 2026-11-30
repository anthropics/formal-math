/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.Machine.Events.Occurs
public import QLStatement.Base.Tie.Run.Untold
public import QL.Close.Long.Hosted
public import QL.Close.Words.Classical
import QL.Close.Words.Shapes
import QL.Close.Format.Reading
import QL.Close.Short.AskWord
import QL.Close.Short.ToPoly
import QL.Text.Alg.Records.Queries

/-! # From programs with stacks to the trusted machine: texts with coins and an oracle on words

The program is told the lengths of the input and of a query, and nothing about its time. -/

public section

open scoped ENNReal

namespace QL.Common

open Alg Tape Crypto

section

/-- The same call, with no data beside it. -/
private def plainly (q : bitSig.Query) : Alg (ghostSig Unit) (List Bool) := .ask (S := ghostSig Unit) ((), q)

end

section
variable {α γ I : Type} {O : I → Type} [Enc α] [Enc γ] [Enc I] [∀ x, Enc (O x)] {bd : I → ℕ}
  {t : Alg (Ask I O) γ} {w : ℕ} {x : α}

variable (bd t w) in
/-- The queries, the answers as far as they are read, and the output fit into `w` words. -/
structure WordsHold : Prop where
  query : ∀ y, t.Asked (askAns bd) (.inr y) → 2 * leafCount y ≤ 64 * w
  answer : ∀ y, t.Asked (askAns bd) (.inr y) → 2 * bd y ≤ 64 * w
  output : t.Sure (askAns bd) (bitSize · < 64 * w)

/-- The program `P`, given `x`, carries out the text `t` with an oracle on `w` words in time polynomial in `u`. -/
structure BitwiseOracleProgram.Carries (P : BitwiseOracleProgram) (u : ℝ) (x : α) (w : ℕ) (bd : I → ℕ)
    (t : Alg (Ask I O) γ) : Prop where
  halts : P.Halts u x w
  runs : ∀ (L : OracleClass I O) [L.Total] (Φ : PMF (Option γ) → Prop),
    (∀ μ, Below (t.bind fun y => .pure (some y)) (askLaws bd L) μ → Φ μ) → P.Runs u x w L Φ
  executes : P.Executes x w bd t

/-- More time, and less is said of the output. -/
theorem BitwiseOracleProgram.Runs.imp {P : BitwiseOracleProgram} {u u' : ℝ} {L : OracleClass I O}
    {Φ Φ' : PMF (Option γ) → Prop} (h : P.Runs u x w L Φ) (imp : ∀ μ, Φ μ → Φ' μ) (pos : 0 ≤ u) (le : u ≤ u') :
    P.Runs u' x w L Φ' :=
  have allows {T} (hT : P.Allows u' x w T) : P.Allows u x w T := le_trans (by gcongr) hT
  ⟨fun T hT => h.1 T (allows hT), h.2.1, fun T hT K hK =>
    (h.2.2 T (allows hT) K hK).imp fun μ => And.imp_left (imp μ)⟩

/-- CONSISTENCY. The notion is not void: there are a bound for the time and an oracle on words. -/
theorem BitwiseOracleProgram.not_runs_bot [Enc.Injective I] [∀ x, Enc.Injective (O x)]
    (P : BitwiseOracleProgram) (u : ℝ) (L : OracleClass I O) :
    ¬P.Runs (γ := γ) u x w L ⊥ := fun ⟨_, total, output⟩ =>
  have ⟨K, hK⟩ := exists_obeys L (h := total) (64 * w)
  have ⟨_, no, _⟩ := output _ (Nat.le_ceil _) K hK
  no

variable [∀ x, Dec (O x)]

/-- The mean over the runs of the program of `s` on `x` is at most what the text `b` is worth. -/
private abbrev Averages (s : Source) (x : α) (K : AnswerLaw (64 * w)) (b : Alg bitSig γ) : Prop :=
  ∀ (f : γ → ℝ≥0∞) T m (g : BitVec m → ℝ≥0∞), (∀ r y, Machine.Agrees (true :: bitsOf y) r → g r ≤ f y) →
    (K.law.mean s.oracle [(wordsOf x).length] T (wordsOf x) fun r => g r.out) ≤
      b.wp (Machine.bitFn K) 0 (fun y _ => f y) []

/-- The law of the output is possible for the text. -/
private theorem exists_below [Enc.Injective γ] {K : AnswerLaw (64 * w)} {L : OracleClass I O} (hK : Obeys K L)
    (wide : ∀ y, t.Asked (askLaws bd L).ans (.inr y) → 2 * leafCount y ≤ 64 * w ∧ 2 * bd y ≤ 64 * w) {s : Source}
    {T m : ℕ} (fits : t.Sure (askLaws bd L).ans (bitSize · < m))
    (run : Averages s x K (t.subst (inWords bd)))
    (halts : (K.law.mean (m := m) s.oracle [(wordsOf x).length] T (wordsOf x) fun _ => 1) = 1) :
    ∃ μ, Below (t.bind fun y => .pure (some y)) (askLaws bd L) μ ∧
      ∀ y, K.law.prob (m := m) s.oracle [(wordsOf x).length] T (wordsOf x) (Says ·.out y) = μ (some y) := by
  classical
  have mean {f} := OracleLaw.mean_eq_avg (K := K.law) (m := m) (f := f) (T := T) (input := wordsOf x)
    (ps := [(wordsOf x).length]) (s.classical_oracleWith .nil)
  obtain ⟨ν, hν⟩ := Machine.exists_law_avg (mean ▸ halts)
  simp only [← mean] at hν
  refine ⟨ν.map Common.said, fun f => ?_,
    fun y => (hν fun r => if Says r y then 1 else 0).trans (map_said_apply ν y).symm⟩
  let g (y : γ) : ℝ≥0∞ := if bitSize y < m then f (some y) else ⊤
  have read (r : BitVec m) y (h : Machine.Agrees (true :: bitsOf y) r) : f (Common.said r) ≤ g y := by
    unfold g
    split_ifs with fits
    exacts [(congrArg f (said_eq_some.2 (h.says fits))).le, le_top]
  calc ∑' o, ν.map Common.said o * f o = ∑' r, ν r * f (Common.said r) := PMF.tsum_map_mul ..
    _ ≤ t.wp ((askLaws bd L).fn 0) 0 g := (hν _).ge.trans ((run g T m _ read).trans (hK.wp_inWords wide g))
    _ ≤ _ := wp_mono (Laws.good _ 0) fun y out => (ite_eq_left (fits y out)).le

end

/-- A power of the sum of all lengths is within the time. -/
private theorem le_of_allows {α : Type} [Enc α] {x : α} {s : Prog Machine.Names Empty} {u w d T : ℕ} {v : ℝ}
    (one : 1 ≤ v) (near : u ≤ v + 1) (allows : (BitwiseOracleProgram.mk s (2 * d)).Allows v x w T) :
    (u + leafCount x + w + 2) ^ d ≤ T := by
  have short : (leafCount x : ℝ) ≤ bitSize x := Nat.cast_le.2 (leafCount_le_length_bitsOf _)
  have base : ((u + leafCount x + w + 2 : ℕ) : ℝ) ≤ v ^ 2 * (bitSize x + w + 2) ^ 2 := by
    push_cast
    nlinarith [mul_nonneg (sub_nonneg.2 one) (add_nonneg (bitSize x).cast_nonneg w.cast_nonneg),
      sq_nonneg (v * (bitSize x + w + 2) - 1), (bitSize x).cast_nonneg (α := ℝ), w.cast_nonneg (α := ℝ)]
  refine Nat.cast_le.1 (le_trans ?_ allows)
  rw [Nat.cast_pow]
  exact (pow_le_pow_left₀ (Nat.cast_nonneg _) base d).trans_eq (by simp only [mul_pow, pow_mul])

variable {ι : Type} {α γ I : ι → Type} {O : ∀ i, I i → Type} [∀ i, Enc (α i)] [∀ i, Enc (γ i)]
  [∀ i, Enc.Injective (γ i)] [∀ i, Enc (I i)] [∀ i x, Enc (O i x)] [∀ i x, Dec (O i x)] {x : ∀ i, α i} {u : ι → ℕ}
  {bd : ∀ i, I i → ℕ} {t : ∀ i, Alg (Ask (I i) (O i)) (γ i)}

/-- The program of `s` with coins and an oracle, and the exponent `C`. -/
@[expose] def asker (s : Source × ℕ) : BitwiseOracleProgram := ⟨s.1.oracle, s.2⟩

section
variable {w : ι → ℕ} {allowed : ∀ i, BitVec (64 * w i) → BitVec (64 * w i) → Prop} {b : ∀ i, Alg bitSig (γ i)}
omit [∀ i, Enc.Injective (γ i)] [∀ i, Enc (I i)] [∀ i x, Enc (O i x)] [∀ i x, Dec (O i x)]

/-- The program of `s`, given `x`, carries out the text `b` on `w` words; `T` steps suffice if
`enough T`. -/
private structure SpeltBy {α γ : Type} [Enc α] [Enc γ] (s : Source) (x : α) (w : ℕ)
    (allowed : BitVec (64 * w) → BitVec (64 * w) → Prop) (b : Alg bitSig γ) (enough : ℕ → Prop) :
    Prop where
  shows : ∀ {fair m} {B : Behavior (Sight (oracleAndCoin (64 * w))) γ}, (∀ q a, fair ⟨some none, q, a⟩ → allowed q a) →
    (∀ l y, b.Shown (Machine.wordDisplay allowed) l (some y) → B l (some y) ∧ bitSize y < m) →
    Executes (oracleAndCoin (64 * w)) fair [(wordsOf x).length] (wordsOf x) s.oracle B (m := m) Says
  mean : ∀ K : AnswerLaw (64 * w), Machine.Keeping allowed K.law → Averages s x K b
  time : ∀ T, enough T →
    (allowed = ⊤ → HaltsWith (oracleAndCoin (64 * w)) s.oracle [(wordsOf x).length] T (wordsOf x)) ∧
    ∀ (K : AnswerLaw (64 * w)) m, Machine.Keeping allowed K.law →
      (K.law.mean (m := m) s.oracle [(wordsOf x).length] T (wordsOf x) fun _ => 1) = 1

variable (x u allowed b) in
/-- A program for texts on words; `(u + |x| + w + 2)^d` steps suffice for each event, and for the rest.
This holds for the worst case and for each run against its own queries. -/
private abbrev Spells : Prop :=
  ∃ᵈ (s : Source) (d : ℕ), ∀ i, SpeltBy s (x i) (w i) (allowed i) (b i) (fun T => ∃ n : ℕ,
    (b i).events (.on (bitAns (allowed i))) ≤ n ∧ (n + 1) * (u i + leafCount (x i) + w i + 2) ^ d ≤ T) ∧
    ∀ c n T m : ℕ, allowed i = ⊤ → (b i).unpaid (bitAns (allowed i)) ((c : ℝ≥0∞) • (·.elim 0 1)) ≤ n →
      ∀ O, ∀ r ∈ runsWith (ar := oracleAndCoin (64 * w i)) s.oracle [(wordsOf (x i)).length] T (wordsOf (x i)) O m,
        r.cost ≤ (n + c * r.side.base.log.length + 1) * (u i + leafCount (x i) + w i + 2) ^ d

/-- The program computes the number of words. -/
private theorem exists_spells
    (bits : Feas (shown x fun i => u i + leafCount (x i) + w i) (fun i => bitAns (allowed i)) b)
    (hw : PolyU (shown x fun i => u i + leafCount (x i) + w i) w) : Spells x u allowed b := by
  let sz i := u i + leafCount (x i) + w i
  have input : PBd (bare sz) fun i => leafCount (x i) :=
    PBd.sz.of_le fun _ => (Nat.le_add_left ..).trans (Nat.le_add_right ..)
  have le : (fed sz 0 fun i => wordsOf (x i)).Le (shown x sz) (·.1) :=
    .of_sz (poly_fed.fst.of_prefix fun p => Machine.inputBits_length _ ▸ (gives_wordsOf (x p.1)).begins).1
      (PBd.sz.of_le fun _ => le_self_add)
  obtain ⟨s, z, hz, H⟩ := ((bits.le le).bind (k := fun _ y => .pure (true :: bitsOf y))
    (.pure (.cons (.const true) Poly.var.bitsOf))).exists_worths
    (t := fun i => (b i).bind fun y => .pure (true :: bitsOf y))
    (input.bitSize.of_le fun _ => length_wordsOf_le_bitSize _) (.const 0)
    (PBd.sz.of_le fun _ => Nat.le_add_left ..) (hw.le le)
  obtain ⟨d, steps⟩ :=
    ((((hz.mul (.const 3)).add (.const 11)).mul (input.bitSize.add (.const 1))).add (.const 1)).exists_le
  have linear {k l n p T : ℕ} (each : k * (l + 1) + 1 ≤ p) (all : (n + 1) * p ≤ T) : k * (l + 1 + n) < T := by
    nlinarith [Nat.mul_le_mul_left (n + 1) each, Nat.zero_le (n * k * l)]
  refine ⟨s, d, fun i => ?_⟩
  obtain ⟨short, worths⟩ := H i
  have free := mul_zero (z i : ℝ≥0∞) ▸ worths 0
  have timed on (n : ℕ) (few : ∀ y : ℕ, ((b i).subst plainly).wp
      ((keeping (wordsIn (allowed i)) (following on)).price y) y 0 [] ≤ y * n) :
      Timed (L := w i) s.oracle (x i) ((z i * 3 + 11) * (bitSize (x i) + 1 + n)) on := by
    have run := worths 1 _ _ (Machine.deaf (chasing on)) (fun q => keeping (wordsIn (allowed i)) (following on) ((), q))
      0 [] (Machine.good_deaf good_chasing) (fun _ => keeps_deaf)
      ⟨fun q => (good_keeping (ans := wordsIn (allowed i)) (good_following (on := on))).le ((), q)⟩ fun q f μ =>
        le_trans (by cases q <;> exact le_rfl) (le_keeping (good_following (on := on)) ((), q) f μ)
    refine Tape.timed (z := z i) (s.classical_oracleWith .nil) (by omega) ((run.silence good_chasing).one.mono ?_)
    have paid := few (z i)
    rw [wp_subst] at paid
    rw [mul_one]
    exact (add_le_add_right paid _).trans (by norm_cast; nlinarith)
  refine ⟨⟨fun admits read => Priced.executes fun T goal fair => ⟨⊤, free.one.logging le_rfl admits fair ?_⟩,
    fun K keeps f T m g hg => ?_, fun T ⟨n, few, hT⟩ => ?_⟩, fun c n T m all few O r hr => ?_⟩
  · intro l _ shown
    obtain ⟨y, run, rfl⟩ := shown_map.1 shown
    exact le_zero_iff.1 ((said_le List.prefix_rfl).trans_eq (fine_eq_zero.2 (read l y run)))
  · refine (free.one.mean_le (s.classical_oracleWith .nil) keeps (F := fun l _ => Tape.said f l) fun r l hl => ?_).trans
      (wp_mono_apply keeps.good (fun y _ _ => said_le List.prefix_rfl) _)
    refine le_iInf₂ fun y ⟨u, e⟩ => hg r.out y fun j hj hj' => ?_
    rw [hl j hj (by rw [← e, List.length_append]; omega), ← e, List.getD_append _ _ _ _ hj']
  · have free on (keeps : ∀ tr q a, on (⟨some none, q, a⟩ :: tr) → allowed i q a) :=
      timed on n (wp_following_le keeps ((wp_subst_le_on (good_on _ 1) (fun _ _ _ o => by exact o)
        (fun q _ => events_ask (S := ghostSig Unit) _ ((), q)) 0).trans few))
    refine ⟨fun all => ⟨s.classical_oracleWith _, fun O r hr => ?_⟩, fun K m keeps => (free _ fun _ _ _ possible =>
      keeps _ _ _ (right_ne_zero_of_mul possible)).ends K T m (fun _ => id) (linear (steps i) hT)⟩
    have paid := ((free ⊤ fun _ _ _ _ => all.ge _ _ trivial).cost T 0 O r hr fun _ _ => trivial).trans_lt
      (linear (steps i) hT)
    exact ⟨halted_of_cost_lt hr paid, paid.le⟩
  · have paid y := wp_following (on := (· <:+ r.side)) (Q := r.side.base.log.length) y (fun _ _ _ next =>
      ⟨all.ge _ _ trivial, Nat.cast_succ (R := ℝ≥0∞) _ ▸ Nat.cast_le.2 (log_base_suffix next).length_le⟩)
      ((wp_subst (h := plainly) ..).trans_le few)
    have along := timed _ (n + c * r.side.base.log.length) fun y => (paid y).trans_eq (by push_cast; rfl)
    exact (along.cost T m O r hr fun _ => id).trans (linear (steps i) le_rfl).le

/-- For polynomially many events, the time that the format allows suffices; it exceeds `2 Z`. -/
private theorem exists_spelt {Z : ι → ℕ}
    (bits : Brisk (shown x fun i => u i + leafCount (x i) + w i) (fun i => bitAns (allowed i)) b)
    (hZ : PBd (shown x fun i => u i + leafCount (x i) + w i) Z) (spells : Spells x u allowed b) :
    ∃ᵈ s : Source × ℕ, ∀ i (v : ℝ), 1 ≤ v → u i ≤ v + 1 →
      SpeltBy s.1 (x i) (w i) (allowed i) (b i) ((asker s).Allows v (x i) (w i)) ∧
        ∀ T, (asker s).Allows v (x i) (w i) T → ∀ y : γ i, leafCount y ≤ Z i → bitSize y < T := by
  obtain ⟨E, hE, events⟩ := bits.events
  obtain ⟨e, few⟩ := (hE.add (.const 1)).exists_le
  obtain ⟨s, d, H⟩ := spells
  obtain ⟨c, short⟩ := ((PBd.const 2).mul hZ).exists_le
  refine ⟨(s, 2 * (e + d + c)), fun i v one near => ?_⟩
  have power {T k} (allows : (asker (s, 2 * (e + d + c))).Allows v (x i) (w i) T) (le : k ≤ e + d + c) :
      (u i + leafCount (x i) + w i + 2) ^ k ≤ T :=
    (Nat.pow_le_pow_right (by omega) le).trans (le_of_allows one near allows)
  exact ⟨⟨(H i).1.shows, (H i).1.mean, fun T allows => (H i).1.time T ⟨E i, events i,
    (Nat.mul_le_mul_right _ (few i)).trans ((pow_add ..).ge.trans (power allows le_self_add))⟩⟩,
    fun T allows y size => (bitSize_lt_two_mul size).trans_le ((short i).trans (power allows le_add_self))⟩

end

/-- The program `P`, given `x`, carries out the text `t` within `T` steps, whatever the oracle on `w` words
answers. -/
structure CarriesIn {α γ I : Type} {O : I → Type} [Enc α] [Enc γ] [Enc I] [∀ x, Enc (O x)]
    (P : Prog Machine.Names Empty) (T : ℕ) (x : α) (w : ℕ) (bd : I → ℕ) (t : Alg (Ask I O) γ) :
    Prop where
  halts : HaltsWith (oracleAndCoin (64 * w)) P [(wordsOf x).length] T (wordsOf x)
  calls : ∀ (K : AnswerLaw (64 * w)) (Q : ℕ), t.wp ((Laws.on (askAns bd)).fn queryPrice) 0 0 ≤ Q →
    K.law.prob (m := 64 * w) P [(wordsOf x).length] T (wordsOf x) (·.side.base.log.length ≤ Q) = 1
  output : ∀ (K : AnswerLaw (64 * w)) (L : OracleClass I O), Obeys K L →
    ∃ μ, Below (t.bind fun y => .pure (some y)) (askLaws bd L) μ ∧
      ∀ y, K.law.prob (m := 64 * w) P [(wordsOf x).length] T (wordsOf x) (Says ·.out y) = μ (some y)

section
variable {α γ I : Type} {O : I → Type} [Enc α] [Enc γ] [Enc I] [∀ x, Enc (O x)] [∀ x, Dec (O x)] {s : Source} {x : α}
  {w : ℕ} {bd : I → ℕ} {t : Alg (Ask I O) γ} {enough : ℕ → Prop}

/-- The program executes the text, and the answers that it reads are short. -/
private theorem SpeltBy.within (h : SpeltBy s x w (Admitted bd t (askAns bd)) (t.subst (inWords bd)) enough)
    (room : WordsHold bd t w) : Executes (oracleAndCoin (64 * w)) ⊤ [(wordsOf x).length] (wordsOf x) s.oracle
      (t.Shown ((askDisplay bd _).within (askAns bd))) (m := 64 * w) Says :=
  h.shows (fun _ _ _ => admitted_askAns.ge _ _ trivial) fun _ y shown =>
    have calls := shown_of_inWords (fun _ _ _ => trivial) room.query room.answer le_rfl shown
    ⟨calls, room.output y (calls.out (Display.answers_within _))⟩

private theorem SpeltBy.executes (h : SpeltBy s x w (Admitted bd t (askAns bd)) (t.subst (inWords bd)) enough)
    (room : WordsHold bd t w) {C : ℕ} : (asker (s, C)).Executes x w bd t :=
  ⟨_, (h.within room).of_within⟩

private theorem SpeltBy.carriesIn [Enc.Injective γ]
    (h : SpeltBy s x w (Admitted bd t (askAns bd)) (t.subst (inWords bd)) enough) (room : WordsHold bd t w) {T : ℕ}
    (hT : enough T) : CarriesIn s.oracle T x w bd t := by
  have halts := (h.time T hT).1 admitted_askAns
  refine ⟨halts, fun K Q count =>
    prob_eq_one_of_fair (fair := ⊤) halts (fun _ _ _ _ _ => trivial) fun 𝒪 r hr fair => ?_,
    fun K L hK => ?_⟩
  · obtain ⟨y, qs, -, shown, -, _, queries, rfl⟩ := (h.within room).seen halts hr fair
    have few := shown.countP_le (c := fun q => (Sum.getRight? q).isSome) (p := queryPrice)
      (by rintro (_ | _) <;> simp [queryPrice])
    rw [queries.length_eq, List.length_reverse, List.length_filterMap_eq_countP]
    exact Nat.cast_le.1 (few.trans count)
  · have run := h.mean K fun _ _ _ _ => admitted_askAns.ge _ _ trivial
    have sub := mono_of_asked (t := t) fun q _ => askAns_of_laws (bd := bd) (L := L) q
    exact exists_below hK (fun y o => ⟨room.query y (sub.2 _ o), room.answer y (sub.2 _ o)⟩)
      (fun y o => room.output y (sub.1 y o)) run (Tape.mean_const halts 1)

end

/-- Closing, classical with an oracle: the time is polynomial in a number that the program is not told; it computes the
number `w` of words of a query. -/
theorem Fast.exists_asker {w : ι → ℕ} (h : Fast (untoldCtx u x) bd t)
    (hw : PolyU (shown x fun i => u i + leafCount (x i) + w i) w) (room : ∀ i, WordsHold (bd i) (t i) (w i)) :
    ∃ᵈ s : Source × ℕ, ∀ i (v : ℝ), 1 ≤ v → u i ≤ v + 1 → (asker s).Carries v (x i) (w i) (bd i) (t i) := by
  have le : (shown x fun i => u i + leafCount (x i) + w i).Le (untoldCtx u x) fun i => i :=
    .of_sz .inp (PBd.sz.of_le fun _ => Nat.le_add_right ..)
  have bits := (h.on.le le).inWords ((PBd.const 64).mul hw.bd) fun i => (room i).query
  obtain ⟨s, H⟩ := exists_spelt bits (.const 0) (exists_spells bits.feas hw)
  refine ⟨s, fun i v one near => ?_⟩
  have spelt := (H i v one near).1
  have halts : (asker s).Halts v (x i) (w i) := fun T allows => (spelt.carriesIn (room i) allows).halts
  exact ⟨halts, fun L total Φ hΦ => ⟨halts, total, fun T allows K hK =>
    ((spelt.carriesIn (room i) allows).output K L hK).imp fun μ h => ⟨hΦ μ h.1, h.2⟩⟩, spelt.executes (room i)⟩

omit [∀ i, Enc.Injective (γ i)] in
/-- Words of polynomial length hold what a text asks, reads and returns; their number exceeds `M`. -/
theorem exists_wordsHold (h : Feas (untoldCtx u x) (fun i => askAns (bd i)) t)
    (read : Readable (untoldCtx u x) O bd fun i y => (t i).Asked (askAns (bd i)) (.inr y)) {M : ι → ℕ}
    (hM : PBd (untoldCtx u x) M) :
    ∃ᵈ e : ℕ, ∀ i, WordsHold (bd i) (t i) ((bitSize (x i) + u i + 2) ^ e) ∧ M i ≤ (bitSize (x i) + u i + 2) ^ e := by
  obtain ⟨K, hK, asks⟩ := h.asks
  have query i y (asked : (t i).Asked (askAns (bd i)) (.inr y)) : leafCount y ≤ K i :=
    (Nat.le_add_left ..).trans (asks i _ asked)
  obtain ⟨B, hB, answer⟩ := read.bound.bd.of_ext (.of_le hK query)
  obtain ⟨Z, hZ, output⟩ := h.small
  refine (((hK.add hB).add hZ).add hM).exists_le.imp fun e bound i => ?_
  have short : u i + leafCount (x i) ≤ bitSize (x i) + u i := by simpa [add_comm] using leafCount_le_length_bitsOf (x i)
  have room : K i + B i + Z i + M i ≤ (bitSize (x i) + u i + 2) ^ e :=
    (bound i).trans (Nat.pow_le_pow_left (Nat.add_le_add_right short 2) e)
  refine ⟨⟨fun y asked => ?_, fun y asked => ?_, fun y out => ?_⟩, le_add_self.trans room⟩
  · linarith [query i y asked]
  · linarith [answer i y asked]
  · linarith [output i y out, length_bitsOf y]

/-- A query on words pays what the query pays. -/
private theorem unpaid_inWords {γ I : Type} {O : I → Type} [Enc I] [∀ x, Enc (O x)] [∀ x, Dec (O x)] {bd : I → ℕ}
    {t : Alg (Ask I O) γ} {W F : ℕ} {allowed : BitVec W → BitVec W → Prop} {ans} {c : ℝ≥0∞}
    (sure : ∀ q, t.Asked ans q → (inWords bd q).Sure (bitAns allowed) (ans q))
    (few : ∀ q, t.Asked ans q → (inWords bd q).events (.on (bitAns allowed)) ≤ F) :
    (t.subst (inWords bd)).unpaid (bitAns allowed) (((F + 1) * c) • (·.elim 0 1)) ≤
      (F + 1) * t.unpaid ans (c • queryPrice) := by
  refine unpaid_subst (by finiteness) le_add_self ?_
  rintro (n | y) asked f
  · refine (wp_unpaid_le (few _ asked) fun a out => le_trans ?_ (Fn.le_paying (sure _ asked a out))).trans
      ((add_comm ..).trans_le (add_le_add_left le_self_add _))
    simp [queryPrice]
  · refine add_le_add le_add_self ((Fn.paying_le (x := (Laws.on ans).fn 0 _ f) fun l hl => ?_).trans_eq ?_)
    · exact (zero_add _).ge.trans (Laws.le_fn_on (p := 0) (f := f) (sure _ asked _ ⟨l, hl, rfl⟩))
    · simp [Fn.paying, queryPrice]

/-- Closing, classical with an oracle: the time of a run with `Q` queries is `Q + 1` times a polynomial in the length of
the input. The program is told neither the bound `N` for `Q` nor the number `w` of words of a query. -/
theorem exists_askerFor {N E : ι → ℕ} (h : Feas (untoldCtx 0 x) (fun i => askAns (bd i)) t)
    (read : Readable (untoldCtx 0 x) O bd fun i y => (t i).Asked (askAns (bd i)) (.inr y))
    (hE : PBd (untoldCtx 0 x) E) (net : ∀ i, (t i).unpaid (askAns (bd i)) ((E i : ℝ≥0∞) • queryPrice) ≤ E i)
    (count : ∀ i, (t i).wp ((Laws.on (askAns (bd i))).fn queryPrice) 0 0 ≤ N i) :
    ∃ᵈ (s : Source × ℕ) (e : ℕ), ∀ i, let w := (bitSize (x i) + 2) ^ e
      (asker s).Executes (x i) w (bd i) (t i) ∧
      (∀ T m O, ∀ r ∈ runsWith (ar := oracleAndCoin (64 * w)) s.1.oracle [(wordsOf (x i)).length] T (wordsOf (x i)) O m,
        r.cost ≤ (r.side.base.log.length + 1) * (bitSize (x i) + w + 2) ^ s.2) ∧
        ∀ T, (N i + 1) * (bitSize (x i) + w + 2) ^ s.2 ≤ T → CarriesIn s.1.oracle T (x i) w (bd i) (t i) := by
  obtain ⟨e, holds⟩ := exists_wordsHold h read (.const 0)
  let w i := (bitSize (x i) + 2) ^ e
  have room i : WordsHold (bd i) (t i) (w i) := (holds i).1
  let Γ := shown x fun i => 0 + leafCount (x i) + w i
  let allowed i := Admitted (W := 64 * w i) (bd i) (t i) (askAns (bd i))
  have le : Γ.Le (untoldCtx 0 x) fun i => i := .of_sz .inp (PBd.sz.of_le fun _ => Nat.le_add_right ..)
  have words : PBd Γ fun i => 64 * w i := (PBd.const 64).mul (PBd.sz.of_le fun _ => Nat.le_add_left ..)
  have call : Brisk (Γ.query (fun i => Ask (I i) (O i)) fun i => (t i).Asked (askAns (bd i)))
      (fun p => bitAns (allowed p.1)) fun p => inWords (bd p.1) p.2.1 := by
    refine Feas.query_add (Γ := Γ) (S := fun _ => coinSig) (S' := fun i => askSig (I i) (O i))
      (ans := fun i => bitAns (allowed i)) (P := fun i => (t i).Asked (askAns (bd i)))
      (h := fun i => inWords (O := O i) (bd i)) ?_ ?_
    · exact .flips_query (Γ := Γ) (allowed := allowed)
    · exact .bind (.ask_word (.val_prefixCode .var) words.weaken)
        (.pure (Poly.readUp (read.le le).dec.weaken (read.le le).bound.weaken .var))
  have sure i := sure_inWords_on (bd := bd i) (ans := askAns (bd i)) (fun _ _ _ => trivial) (room i).query
  obtain ⟨_, each, steps⟩ := call.events
  obtain ⟨F, hF, most⟩ := each.of_ext (h.le le).asks
  obtain ⟨c, few⟩ := (((hF.add (.const 1)).mul (hE.le le)).add (.const 1)).exists_le
  obtain ⟨s, d, H⟩ := exists_spells (u := fun _ => 0)
    ((h.le le).subst call.feas sure (by rintro i (n | y) <;> trivial)) (by
      have input : Poly Γ x := poly_untold.le le
      poly [w])
  have spelt i q o : (inWords (bd i) q).events (.on (bitAns (allowed i))) ≤ F i :=
    (steps ⟨i, q, o⟩).trans (Nat.cast_le.2 (most i q o))
  have time i Q : ((F i + 1) * E i * (Q + 1) + 1) * (0 + leafCount (x i) + w i + 2) ^ d ≤
      (Q + 1) * (bitSize (x i) + w i + 2) ^ (c + d) :=
    have short : 0 + leafCount (x i) + w i + 2 ≤ bitSize (x i) + w i + 2 := by
      simpa using leafCount_le_length_bitsOf (x i)
    calc _ ≤ (Q + 1) * ((F i + 1) * E i + 1) * (0 + leafCount (x i) + w i + 2) ^ d := by gcongr; nlinarith
      _ ≤ (Q + 1) * (bitSize (x i) + w i + 2) ^ c * (bitSize (x i) + w i + 2) ^ d := by
        gcongr
        exact (few i).trans (Nat.pow_le_pow_left short c)
      _ = _ := by rw [mul_assoc, ← pow_add]
  refine ⟨(s, c + d), e, fun i => ⟨(H i).1.executes (room i), fun T m O r hr => ?_, fun T hT =>
    (H i).1.carriesIn (room i) ⟨(F i + 1) * E i * (N i + 1), ?_, (time i _).trans hT⟩⟩⟩
  · refine ((H i).2 ((F i + 1) * E i) ((F i + 1) * E i) T m admitted_askAns ?_ O r hr).trans
      (le_trans (le_of_eq (by ring)) (time i _))
    push_cast
    exact (unpaid_inWords (sure i) (spelt i)).trans (mul_le_mul_right (net i) _)
  · push_cast
    grw [events_subst_le (sure i) (spelt i), events_le_unpaid, net i, count i, mul_assoc, mul_add_one (E i : ℝ≥0∞),
      add_comm (E i : ℝ≥0∞)]

end QL.Common
