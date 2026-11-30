/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Close.Letters.Exist
public import QL.Close.Letters.Talk
public import QLStatement.Base.Tie.Run.Replies
public import QL.Run.Long.Library.Steady
import QL.Run.Long.Paced.Loops
import QL.Run.Long.Library.Prefix
import QL.Run.Long.Rules.Shared
import QL.Run.Long.Rules.Trees
public import QL.Text.Alg.Cost.Limit
import QL.Close.Format.Reading
import QL.Close.Short.AskWord

/-! # From programs with stacks to the trusted machine: queries and answers that travel bit by bit -/

public section

open scoped ENNReal

namespace QL.Common

open Alg Tape Crypto Filter Topology

section
variable {I γ : Type} {O : I → Type} [∀ x, Enc (O x)] {ans : ℕ → AllowedAnswers (askSig I O)} {L : OracleClass I O}

variable (ans L) in
/-- The answers to `x` of at most `b` bits that `L` allows lie in `ans b`. -/
@[expose] def ShortIn (b : ℕ) (x : I) : Prop := ∀ μ ∈ L x, ∀ o ∈ μ.support, (∀ y ∈ o, bitSize y ≤ b) → ans b x o

variable (ans) in
/-- So it is for the queries of `t`. -/
@[expose] def Allowed (t : Alg (askSig I O) γ) (L : OracleClass I O) : Prop :=
  ∀ b x, t.Asked (ans b) x → ShortIn ans L b x

variable (ans) in
@[expose, inherit_doc Allowed] def AllowedAsk (t : Alg (Ask I O) γ) (L : OracleClass I O) : Prop :=
  ∀ b x, t.Asked (AllowedAnswers.add ⊤ (ans b)) (.inr x) → ShortIn ans L b x

theorem Allowed.inr {t : Alg (askSig I O) γ} (h : Allowed ans t L) : AllowedAsk ans t.inr L := fun b x asked =>
  h b x asked.of_inr

end

theorem _root_.QL.OracleLaw.LasVegas.mono {Ω : Type} [DecidableEq Ω] {ar : Arity Ω Empty} {K : OracleLaw ar}
    {P ps input} {N N' : ℝ≥0∞} (h : K.LasVegas P ps input N) (le : N ≤ N') : K.LasVegas P ps input N' :=
  ⟨h.terminates, fun T => (h.steps T).trans le⟩

/-- The program `P`, given `x`, with oracles whose answers to `y` are possible for `L` and have at most `bd y` bits: an
event of the text `t`, whose calls have answers in `ans`, takes `B^C` steps, and `B^C` cells suffice. -/
structure BitwiseOracleProgram.Gambles {I α γ : Type} {O : I → Type} [Enc I] [∀ x, Enc (O x)] [Enc α]
    (P : BitwiseOracleProgram) (B : ℕ) (x : α)
    (L : OracleClass I O) (bd : I → ℕ) (ans : AllowedAnswers (Ask I O)) (t : Alg (Ask I O) γ) : Prop where
  vegas : ∀ N, N ≠ ⊤ → t.events (Laws.fair.add (S' := askSig I O) L) ≤ N →
    VegasByLetters P.prog x L bd ((N + 1) * B ^ P.timeExponent)
  paced : ∀ T m 𝒪, ∀ r ∈ runsWith (ar := oracleAndCoin (64 * 1)) P.prog [(wordsOf x).length] T (wordsOf x) 𝒪 m,
    Letter.AnswersFit L bd r.side.base.log → ∀ cnt (R : ℕ), (∀ n, cnt (.inl n) → n ≠ 0) →
      (∀ τ : ℝ≥0∞, t.wp ((refund ans cnt (R * τ)).price τ) τ 0 ≤ R * τ) →
        r.cost ≤ (r.side.length + 1) * (R + 1) * B ^ P.timeExponent
  housed : ∀ T m 𝒪, ∀ r ∈ runsWith (ar := oracleAndCoin (64 * 1)) P.prog [(wordsOf x).length] T (wordsOf x) 𝒪 m,
    Letter.AnswersFit L bd r.side.base.log → r.space ≤ B ^ P.timeExponent

/-- The program halts in time polynomial in `v`, the length of `x` and `b`, if the answers to a query `y` have at most
`bd y` bits and `bd y ≤ b` for the queries `y` in `asked b`. -/
@[expose] def BitwiseOracleProgram.Prompt {I α : Type} {O : I → Type} [Enc I] [∀ x, Enc (O x)] [Enc α]
    (P : BitwiseOracleProgram) (v : ℝ) (x : α) (L : OracleClass I O) (asked : ℕ → I → Prop) : Prop :=
  ∀ bd b T, (∀ y, asked b y → bd y ≤ b) → P.Allows v x b T → ∀ 𝒪, ∀ r ∈ runsWith (ar := oracleAndCoin (64 * 1)) P.prog
    [(wordsOf x).length] T (wordsOf x) 𝒪 0, Letter.AnswersFit L bd r.side.base.log → r.halted

theorem BitwiseOracleProgram.Prompt.mono {I α : Type} {O : I → Type} [Enc I] [∀ x, Enc (O x)] [Enc α]
    {P : BitwiseOracleProgram} {v : ℝ} {x : α} {L : OracleClass I O} {asked asked' : ℕ → I → Prop}
    (h : P.Prompt v x L asked) (le : ∀ b y, asked b y → asked' b y) :
    P.Prompt v x L asked' := fun bd b T short => h bd b T fun y hy => short y (le b y hy)

namespace Letter

variable {I α γ : Type} {O : I → Type} [Enc I] [∀ x, Enc (O x)] [Enc α]

/-! ## The value of an exchange -/

section
variable {K : AnswerLaw 64} {tr : Transcript (oracleAndCoin 64)} {quiet : Prop}

/-- A call for a bit, or for coins, on words. -/
private noncomputable abbrev letterFn (K : AnswerLaw 64) : FnT sig (Transcript (oracleAndCoin 64)) := callFn K

private theorem callFn_query (y : Option Bool) (f) : letterFn K (.inr y) f tr = ∑' a, K tr (word 64 (bitsOf y)) a *
    f (readUp 32 (bitList a)) (⟨some none, word 64 (bitsOf y), a⟩ :: tr) := rfl

/-- These bits have been sent and fetched; if `quiet`, no coin has been tossed. -/
private def At (quiet : Prop) (s f : List Bool) (tr : Transcript (oracleAndCoin 64)) : Prop :=
  (quiet → tr.log = []) ∧ pending tr.base.log = (s, f)

private theorem desk_cons (y : Option Bool) (a : BitVec 64) :
    pending (Transcript.base (⟨some none, word 64 (bitsOf y), a⟩ :: tr)).log = y.elim
      ((bit a).elim ([], []) fun b => ((pending tr.base.log).1, (pending tr.base.log).2 ++ [b]))
      fun b => ((pending tr.base.log).1 ++ [b], []) := by
  conv_rhs => rw [← bit_word y]
  rfl

/-- The bits are sent; `J s` holds when the bits `s` have been sent. -/
private theorem wp_send_keeping {J : List Bool → Transcript (oracleAndCoin 64) → Prop}
    (step : ∀ s b tr a, J s tr → J (s ++ [b]) (⟨some none, word 64 (bitsOf (some b)), a⟩ :: tr))
    {sent rest : List Bool} (now : J sent tr) {F} {c : ℝ≥0∞} (le : ∀ tr, J (sent ++ rest) tr → F () tr ≤ c) :
    (forEach rest () fun b _ => (query (some b)).bind fun _ => .pure ()).wp (letterFn K) 0 F tr ≤ c := by
  induction rest generalizing sent tr with
  | nil => simpa [wp_forEach_nil good_callFn] using le tr (by simpa using now)
  | cons b rest ih =>
    rw [wp_forEach_cons good_callFn]
    refine (zero_add _).trans_le ((ENNReal.tsum_le_tsum fun a => mul_le_mul_right ?_ _).trans_eq
      ((K tr _).tsum_mul_const c))
    exact ih (step _ b _ a now) (by simpa using le)

private theorem wp_send {sent rest : List Bool} (now : At quiet sent [] tr) {F} {c : ℝ≥0∞}
    (le : ∀ tr, At quiet (sent ++ rest) [] tr → F () tr ≤ c) :
    (forEach rest () fun b _ => (query (some b)).bind fun _ => .pure ()).wp (letterFn K) 0 F tr ≤ c :=
  wp_send_keeping (J := (At quiet · [])) (fun _ b _ a now => ⟨now.1, (desk_cons (some b) a).trans (now.2 ▸ rfl)⟩) now le

/-- The bits are fetched; `J p` holds when the bits `p` have been fetched, and `ends` when the message has ended. -/
private theorem wp_fetch_keeping {J : List Bool → Transcript (oracleAndCoin 64) → Prop} {ends}
    (step : ∀ p tr a, J p tr → (bit a).elim ends (fun b => J (p ++ [b])) (⟨some none, fetch 64, a⟩ :: tr))
    (now : J [] tr) {f} {G : Option α → ℝ≥0∞} (le : ∀ o tr, ends tr → f o tr ≤ G o) :
    (loop (fun l => (query none).bind fun o => .pure (o.join.elim (.inr (read l)) fun b => .inl (l ++ [b]))) []).wp
      (letterFn K) 0 f tr ≤ ∑' l, answerProbability K tr l * G (read l) := by
  let X (p : List Bool) (tr : Transcript (oracleAndCoin 64)) :=
    ⨅ _ : J p tr, ∑' l, answerProbability K tr l * G (read (p ++ l))
  refine (wp_loop_le_apply X (fun p tr => le_iInf fun now => ?_) [] tr).trans (iInf_le _ now)
  rw [tsum_spells]
  refine (zero_add _).trans_le (ENNReal.tsum_le_tsum fun a => mul_le_mul_right ?_ _)
  simp only [wp_pure, join_readUp]
  have next := step p tr a now
  obtain e | ⟨b, e⟩ := Option.eq_none_or_eq_some (bit a) <;> rw [e] at next ⊢
  · exact (le _ _ next).trans_eq (by simp)
  · exact (iInf_le _ next).trans_eq (by simp only [List.append_assoc]; rfl)

private theorem wp_fetch (silent : quiet → tr.log = []) {f} {G : Option α → ℝ≥0∞}
    (le : ∀ o tr, At quiet [] [] tr → f o tr ≤ G o) :
    (loop (fun l => (query none).bind fun o => .pure (o.join.elim (.inr (read l)) fun b => .inl (l ++ [b]))) []).wp
      (letterFn K) 0 f tr ≤ ∑' l, answerProbability K tr l * G (read l) := by
  refine wp_fetch_keeping (J := fun _ tr => quiet → tr.log = []) (fun _ tr a silent => ?_) silent le
  obtain e | ⟨b, e⟩ := Option.eq_none_or_eq_some (bit a) <;> rw [e]
  exacts [⟨silent, by rw [desk_cons, e]; rfl⟩, silent]

/-- The tosses are fair and keep `J`. -/
private theorem wp_flips_at {n : ℕ} {f} {J : Transcript (oracleAndCoin 64) → Prop}
    (coin : ∀ tr a, J tr → J (⟨none, (0 : BitVec 0), a⟩ :: tr)) (now : J tr) :
    (flips n).wp (Machine.bitFn K) 0 f tr ≤ Laws.fair.fn 0 n fun a => ⨆ (tr) (_ : J tr), f a tr := by
  refine le_trans (wp_le_of_inv (E' := (bitLaws (W := 64) ⊤).fn 0) J (Laws.good _ 0)
    (fun q o F tr now => ?_) (fun a _ tr now => le_iSup₂_of_le tr now le_rfl) now) (wp_flips n _)
  obtain rfl : q = none := asks_flips q o
  exact fn_coin_le fun a => le_iSup₂_of_le (f := fun tr (_ : J tr) => F (bitList a) tr) _ (coin tr a now) le_rfl

/-- A text whose queries are exchanges with an oracle that speaks `L` is worth at most what it is worth with `L` and
fair coins; a `quiet` text tosses no coin. -/
private theorem wp_chat [∀ x, Enc.Injective (O x)] {L : OracleClass I O} (speaks : AnswersByLetters K L)
    {t : Alg (Ask I O) γ} (coinless : quiet → t.Asks ⊤ (·.isRight)) {f} {g : γ → ℝ≥0∞}
    (le : ∀ y (tr : Transcript (oracleAndCoin 64)), (quiet → tr.log = []) → f y tr ≤ g y) :
    ((t.subst chat).subst (inWords fun _ => 32)).wp (Machine.bitFn K) 0 f [] ≤
      t.wp ((Laws.fair.add (S' := askSig I O) L).fn 0) 0 g := by
  rw [wp_subst, wp_subst]
  refine wp_le_of_inv (At quiet [] []) (Laws.good_top _ 0) ?_ (fun y _ tr now => le y tr now.1) ⟨fun _ => rfl, rfl⟩
  rintro (n | x) asked f tr now
  · obtain rfl : quiet = False := eq_false fun silent => by simpa using coinless silent _ asked
    exact wp_flips_at (fun _ _ now => ⟨nofun, now.2⟩) now
  refine wp_send now fun tr sent => ?_
  obtain ⟨-, μ, allowed, law⟩ := speaks.2 tr x sent.2
  refine (wp_fetch sent.1 fun o tr now => ?_).trans ((tsum_spells_read_le law _).trans
    (le_add_self.trans (Laws.le_fn (L := Laws.fair.add (S' := askSig I O) L) (q := .inr x) allowed)))
  exact le_iSup₂_of_le tr now le_rfl

/-! ### The same, with the list of the queries -/

/-- The mean over fair coins and the answers of `L`. The state is the list of the queries, the latest first. -/
@[expose] noncomputable def askedFn (L : OracleClass I O) : FnT (Ask I O) (List I)
  | .inl n, f, l => ∑' a, fairBits n a * f a l
  | .inr x, f, l => ⨆ μ ∈ L x, ∑' o, μ o * f o (x :: l)

omit [Enc I] [∀ x, Enc (O x)] in
theorem good_askedFn {L : OracleClass I O} : (askedFn L).Good ⊤ := by
  refine ⟨?_⟩
  rintro (n | x) f g c le l
  · exact PMF.tsum_mul_le_add fun a _ => le a trivial l
  · exact iSup₂_le fun μ mem => (PMF.tsum_mul_le_add fun o _ => le o trivial _).trans (add_le_add_right
      (le_iSup₂_of_le (f := fun (μ : PMF _) _ => ∑' o, μ o * g o (x :: l)) μ mem le_rfl) c)

/-- These bits have been sent and fetched, and `l` are the queries. -/
private def Made (l : List I) (s f : List Bool) (tr : Transcript (oracleAndCoin 64)) : Prop :=
  pending tr.base.log = (s, f) ∧ queriesMade tr.base.log = l.map bitsOf

private theorem Made.send {l : List I} {s} (now : Made l s [] tr) (b a) :
    Made l (s ++ [b]) [] (⟨some none, word 64 (bitsOf (some b)), a⟩ :: tr) :=
  ⟨(desk_cons (some b) a).trans (now.1 ▸ rfl), by rw [log_cons, queriesMade, bit_word, now.2]; simp⟩

/-- The query counts from the first call that fetches. -/
private theorem Made.fetch {l : List I} {x p} (now : Made (if p = [] then l else x :: l) (bitsOf x) p tr) (a) :
    (bit a).elim (Made (x :: l) [] []) (fun b => Made (if p ++ [b] = [] then l else x :: l) (bitsOf x) (p ++ [b]))
      (⟨some none, fetch 64, a⟩ :: tr) := by
  have queries : queriesMade (Transcript.base (⟨some none, Letter.fetch 64, a⟩ :: tr)).log = (x :: l).map bitsOf := by
    rw [log_cons, queriesMade, bit_word, now.1, now.2]
    by_cases first : p = [] <;> simp [first]
  obtain e | ⟨b, e⟩ := Option.eq_none_or_eq_some (bit a) <;> rw [e]
  exacts [⟨by rw [desk_cons, e]; rfl, queries⟩, ⟨by rw [desk_cons, e, now.1]; rfl, by simpa using queries⟩]

/-- As `wp_chat`, for values that depend on the list of the queries. -/
private theorem wp_chat_asked [∀ x, Enc.Injective (O x)] {L : OracleClass I O} (speaks : AnswersByLetters K L)
    {t : Alg (Ask I O) γ} {f} {g : γ → List I → ℝ≥0∞} (le : ∀ y tr l, Made l [] [] tr → f y tr ≤ g y l) :
    ((t.subst chat).subst (inWords fun _ => 32)).wp (Machine.bitFn K) 0 f [] ≤ t.wp (askedFn L) 0 g [] := by
  rw [wp_subst, wp_subst]
  refine (wp_le_map (φ := fun X tr => ⨅ (l) (_ : Made l [] [] tr), X l) (g := g) (τ := 0) (τ' := 0) good_askedFn
    (fun _ _ e _ => iInf₂_mono fun l _ => e l) (fun _ _ => by simp) (fun q _ F G e tr => le_iInf₂ fun l now => ?_)
    (fun y _ tr => le_iInf₂ (le y tr)) []).trans (iInf₂_le ([] : List I) ⟨rfl, rfl⟩)
  have below a tr l (now : Made l [] [] tr) : F a tr ≤ G a l := (e a trivial tr).trans (iInf₂_le l now)
  obtain n | x := q
  · refine (wp_flips_at (J := Made l [] []) (fun _ _ => id) now).trans ((zero_add _).trans_le ?_)
    exact iSup₂_le fun _ fair => fair ▸ PMF.tsum_mul_mono fun a _ => iSup₂_le fun tr => below a tr l
  refine wp_send_keeping (J := (Made l · [])) (fun _ c _ a now => now.send c a) now fun tr sent => ?_
  obtain ⟨-, μ, allowed, law⟩ := speaks.2 tr x sent.1
  exact (wp_fetch_keeping (J := fun p => Made (if p = [] then l else x :: l) (bitsOf x) p)
    (fun _ _ a now => now.fetch a) sent fun o tr => below o tr _).trans ((tsum_spells_read_le law _).trans
      (le_iSup₂_of_le (f := fun (μ : PMF _) _ => ∑' o, μ o * G o (x :: l)) μ allowed le_rfl))

end

/-! ## The price of an exchange -/

section
variable {K : AnswerLaw 64} {tr : Transcript (oracleAndCoin 64)} {L : OracleClass I O} {bd : I → ℕ} {z : ℝ≥0∞}

/-- The exchanges can occur, and these bits have been sent and fetched. -/
private def Live (K : AnswerLaw 64) (s f : List Bool) (tr : Transcript (oracleAndCoin 64)) : Prop :=
  K.law.chance tr ≠ 0 ∧ pending tr.base.log = (s, f)

private theorem price_send {sent rest : List Bool} (now : Live K sent [] tr) {F} {c : ℝ≥0∞}
    (le : ∀ tr, Live K (sent ++ rest) [] tr → F () tr ≤ c) :
    (forEach rest () fun b _ => (query (some b)).bind fun _ => .pure ()).wp ((letterFn K).price z) z F tr ≤
      z * (2 * rest.length + 1) + c := by
  induction rest generalizing sent tr with
  | nil => simpa [wp_forEach_nil (good_callFn.price z)] using add_le_add_right (le tr (by simpa using now)) z
  | cons b rest ih =>
    rw [wp_forEach_cons (good_callFn.price z)]
    refine (add_le_add_right (add_le_add_right (PMF.tsum_mul_le fun a possible => ih (sent := sent ++ [b])
      ⟨mul_ne_zero now.1 possible, (desk_cons (some b) a).trans (now.2 ▸ rfl)⟩ (by simpa using le)) z) z).trans_eq ?_
    simp only [List.length_cons]
    push_cast
    ring

private theorem price_fetch (kept : ∀ tr, K.law.chance tr ≠ 0 → AnswersFit L bd tr.base.log) {x : I}
    (now : Live K (bitsOf x) [] tr) {f} {G : Option (O x) → ℝ≥0∞}
    (le : ∀ μ ∈ L x, ∀ o ∈ μ.support, (∀ y ∈ o, bitSize y ≤ bd x) → ∀ tr, Live K [] [] tr → f o tr ≤ G o) :
    (loop (fun l => (query none).bind fun o => .pure (o.join.elim (.inr (read l)) fun b => .inl (l ++ [b]))) []).wp
      ((letterFn K).price z) z f tr ≤ z * (2 * (bd x + 1)) + ∑' l, answerProbability K tr l * G (read l) := by
  let X (p : List Bool) (tr : Transcript (oracleAndCoin 64)) := ⨅ _ : Live K (bitsOf x) p tr ∧ p.length ≤ bd x,
    z * (2 * ((bd x - p.length : ℕ) + 1)) + ∑' l, answerProbability K tr l * G (read (p ++ l))
  refine (wp_loop_le_apply X (fun p tr => le_iInf fun ⟨now, short⟩ => ?_) [] tr).trans
    (iInf_le _ ⟨now, Nat.zero_le _⟩)
  have round : z * (2 * ((bd x - p.length : ℕ) + 1)) = z + (z + z * (2 * (bd x - p.length : ℕ))) := by ring
  rw [tsum_spells, round, add_assoc, add_assoc]
  refine add_le_add_right (add_le_add_right (PMF.tsum_mul_le_add fun a possible => ?_) z) z
  have next : K.law.chance (⟨some none, fetch 64, a⟩ :: tr) ≠ 0 := mul_ne_zero now.1 possible
  have last := kept _ next (fetch 64, a) tr.base.log x List.suffix_rfl (bit_word none) (congrArg Prod.fst now.2)
  simp only [wp_pure, join_readUp]
  obtain e | ⟨b, e⟩ := Option.eq_none_or_eq_some (bit a) <;> rw [e, now.2] at last <;> rw [e]
  · obtain ⟨μ, mem, answer⟩ := last
    exact le_add_left ((le μ mem _ answer (fun y hy => (congrArg List.length (bitsOf_of_read hy)).trans_le short) _
      ⟨next, by rw [desk_cons, e]; rfl⟩).trans_eq (by simp))
  · have left : bd x - p.length = bd x - (p ++ [b]).length + 1 := by
      simp only [List.length_append, List.length_singleton, Option.elim] at last ⊢
      omega
    have later : Live K (bitsOf x) (p ++ [b]) (⟨some none, fetch 64, a⟩ :: tr) :=
      ⟨next, by rw [desk_cons, e, now.2]; rfl⟩
    refine (iInf_le _ ⟨later, by simpa using last⟩).trans_eq ?_
    rw [left, Nat.cast_succ]
    simp only [List.append_assoc]
    rfl

/-- With an oracle that speaks `L` in short answers, each event of the text has at most `c` events of the exchange. -/
private theorem price_chat [∀ x, Enc.Injective (O x)] (speaks : AnswersByLetters K L)
    (kept : ∀ tr, K.law.chance tr ≠ 0 → AnswersFit L bd tr.base.log) {ans : AllowedAnswers (askSig I O)}
    {t : Alg (Ask I O) γ} {c : ℕ} (pos : 1 ≤ c)
    (short : ∀ x, t.Asked (AllowedAnswers.add ⊤ ans) (.inr x) → 2 * (bitSize x + bd x) + 3 ≤ c ∧
      ∀ μ ∈ L x, ∀ o ∈ μ.support, (∀ y ∈ o, bitSize y ≤ bd x) → ans x o) :
    (t.subst chat).wp ((letterFn K).price z) z 0 [] ≤ z * c * t.events (Laws.fair.add (S' := askSig I O) L) := by
  let laws := Laws.fair.add (S' := askSig I O) L
  let E : Fn (Ask I O) := fun q g => laws.fn (fun _ => z * c) q fun a => ⨆ _ : AllowedAnswers.add ⊤ ans q a, g a
  have good : E.Good (AllowedAnswers.add ⊤ ans) := ⟨fun q f g d le => (laws.good_top _).le q _ _ d fun a _ =>
    iSup_le fun allowed => (le a allowed).trans (add_le_add_right (by exact le_iSup_of_le allowed le_rfl) d)⟩
  have more : z ≤ z * c := le_mul_of_one_le_right' (by exact_mod_cast pos)
  rw [wp_subst]
  refine (wp_le_of_inv (Live K [] []) good ?_ (g := 0) (fun _ _ _ _ => le_rfl) ⟨one_ne_zero, rfl⟩).trans
    ((wp_mono_fn (laws.good_top _) le_rfl fun q _ g => (laws.good_top _).le_of_le q fun a _ =>
      iSup_le fun _ => le_rfl).trans (wp_le_mul_events more fun _ _ => le_rfl))
  rintro (n | x) asked f tr now
  · have fair := wp_flips_at (K := K) (n := n) (f := f) (J := Live K [] [])
      (fun _ a now => ⟨chance_coin now.1 a, now.2⟩) now
    refine add_le_add more (fair.trans ((zero_add _).trans_le (iSup₂_mono fun _ _ => ?_)))
    exact ENNReal.tsum_le_tsum fun a => mul_le_mul_right (le_iSup (fun _ => _) trivial) _
  obtain ⟨small, allowed⟩ := short x asked
  let G (o : Option (O x)) := ⨆ (_ : ans x o) (tr) (_ : Live K [] [] tr), f o tr
  refine (price_send now (c := z * (2 * (bd x + 1)) + ⨆ μ ∈ L x, ∑' o, μ o * G o) fun tr sent => ?_).trans ?_
  · obtain ⟨-, μ, mem, law⟩ := speaks.2 tr x sent.2
    refine (price_fetch kept sent (G := G) fun ν mem o possible brief tr now =>
      le_iSup_of_le (allowed ν mem o possible brief) (le_iSup₂_of_le tr now le_rfl)).trans (add_le_add_right ?_ _)
    exact (tsum_spells_read_le law _).trans (le_iSup₂_of_le (f := fun (μ : PMF _) _ => ∑' o, μ o * G o) μ mem le_rfl)
  · rw [← add_assoc, ← mul_add]
    exact add_le_add_left (mul_le_mul_right (by exact_mod_cast small.trans_eq' (by ring)) z) _

end

/-! ## An oracle that is cut at `b` bits -/

section
variable {K : AnswerLaw 64} {tr : Transcript (oracleAndCoin 64)} {b : ℕ} {L : OracleClass I O}

/-- Some message has reached `b` bits. -/
private def Long (b : ℕ) (tr : Transcript (oracleAndCoin 64)) : Prop :=
  ∃ l, l <:+ tr.base.log ∧ b ≤ (pending l).2.length

private theorem Long.cons (h : Long b tr) (e) : Long b (e :: tr) :=
  h.imp fun _ => .imp_left (·.trans (log_base_suffix (List.suffix_cons e tr)))

private theorem eventually_not_long (tr) : ∀ᶠ b in atTop, ¬Long b tr :=
  (eventually_gt_atTop tr.base.log.length).mono fun _ lt ⟨l, earlier, long⟩ =>
    lt.not_ge (long.trans ((length_desk_le l).trans earlier.length_le))

/-- What has been fetched spells an answer. -/
private def Spelt (O : I → Type) [∀ x, Enc (O x)] (log : List (BitVec 64 × BitVec 64)) : Prop :=
  ∃ x, (pending log).1 = bitsOf x ∧ (read (pending log).2 : Option (O x)) ≠ none

open Classical in
/-- As `K` until a message has reached `b` bits; from then on no message spells an answer. -/
private noncomputable def cutAt (O : I → Type) [∀ x, Enc (O x)] (K : AnswerLaw 64) (b : ℕ) : AnswerLaw 64 := fun tr q =>
  if Long b tr then .pure (word 64 (bitsOf (if Spelt O tr.base.log then some false else none))) else K tr q

private theorem chance_cutAt : ∀ {tr}, (∀ e tr', tr = e :: tr' → ¬Long b tr') →
    (cutAt O K b).law.chance tr = K.law.chance tr
  | [], _ => rfl
  | e :: tr, short => by
    have earlier := chance_cutAt (tr := tr) fun e _ eq long => short _ _ rfl (eq ▸ long.cons e)
    obtain ⟨_ | _ | ⟨⟨⟩⟩, q, a⟩ := e
    · exact congrArg (· * _) earlier
    · exact congrArg₂ (· * ·) earlier (congrFun (congrArg _ (ite_eq_right (short _ _ rfl))) a)

variable [Enc.Injective I] [∀ x, Enc.Injective (O x)]

/-- A message of more than `b` bits spells no answer. -/
private theorem short_or_unspelt (possible : (cutAt O K b).law.chance tr ≠ 0) :
    (pending tr.base.log).2.length ≤ b ∨ ¬Spelt O tr.base.log := by
  induction tr with
  | nil => exact .inl (Nat.zero_le _)
  | cons e tr ih =>
    obtain ⟨_ | _ | ⟨⟨⟩⟩, q, a⟩ := e
    · exact ih (left_ne_zero_of_mul possible)
    replace possible : a ∈ (cutAt O K b tr q).support := right_ne_zero_of_mul possible
    rw [log_cons, Spelt, pending]
    obtain sent | ⟨_, sent⟩ := Option.eq_none_or_eq_some (bit q) <;>
      obtain got | ⟨c, got⟩ := Option.eq_none_or_eq_some (bit a) <;> simp only [sent, got, Option.elim]
    rotate_left 2
    iterate 3 exact .inl (Nat.zero_le _)
    by_cases long : Long b tr
    · rw [cutAt, ite_eq_left long, PMF.mem_support_pure_iff] at possible
      rw [possible, bit_word] at got
      obtain ⟨x, asked, spelt⟩ : Spelt O (Transcript.base tr).log := by_contra fun no => by simp [no] at got
      refine .inr fun ⟨x', asked', longer⟩ => ?_
      obtain rfl : x = x' := bitsOf_injective (asked.symm.trans asked')
      obtain ⟨y, read⟩ := Option.ne_none_iff_exists'.1 spelt
      obtain ⟨y', read'⟩ := Option.ne_none_iff_exists'.1 longer
      obtain rfl : y = y' := eq_of_bitsOf_prefix (l := bitsOf y')
        ⟨[c], by rw [bitsOf_of_read read, bitsOf_of_read read']⟩ List.prefix_rfl
      simpa using (bitsOf_of_read read).symm.trans (bitsOf_of_read read')
    · exact .inl (by simpa using not_le.1 fun le => long ⟨_, List.suffix_rfl, le⟩)

private theorem kept_cutAt (speaks : AnswersByLetters K L) (possible : (cutAt O K b).law.chance tr ≠ 0) :
    AnswersFit (fun x => insert (.pure none) (L x)) (fun _ => b + 1) tr.base.log := by
  induction tr with
  | nil => exact fun _ _ _ last => by simp [Transcript.base, Transcript.log] at last
  | cons e tr ih =>
    have earlier := left_ne_zero_of_mul possible
    obtain ⟨_ | _ | ⟨⟨⟩⟩, q, a⟩ := e
    · exact ih earlier
    intro e log x last fetch asked
    obtain same | before := List.suffix_cons_iff.1 (log_cons .. ▸ last :)
    swap
    · exact ih earlier e log x before fetch asked
    obtain ⟨rfl, rfl⟩ := List.cons.inj same
    by_cases long : Long b tr
    · replace possible : a ∈ (cutAt O K b tr q).support := right_ne_zero_of_mul possible
      rw [cutAt, ite_eq_left long, PMF.mem_support_pure_iff] at possible
      rw [possible, bit_word]
      split_ifs with spelt
      · exact Nat.lt_succ_of_le ((short_or_unspelt earlier).resolve_right (not_not.2 spelt))
      · exact ⟨_, .inl rfl, (PMF.mem_support_pure_iff ..).2 (by_contra fun some => spelt ⟨x, asked, some⟩)⟩
    · obtain ⟨u, kept⟩ := speaks.1 (⟨some none, q, a⟩ :: tr)
        ((chance_cutAt (O := O) fun _ _ e => (List.cons.inj e).2 ▸ long).symm.trans_ne possible)
      have now := kept _ _ x List.suffix_rfl fetch asked
      revert now
      cases bit a
      · exact fun ⟨μ, mem, possible⟩ => ⟨μ, .inr mem, possible⟩
      · exact fun _ => Nat.lt_succ_of_lt (not_le.1 fun le => long ⟨_, List.suffix_rfl, le⟩)

omit [Enc.Injective I] [∀ x, Enc.Injective (O x)]

open Classical in
/-- As long as no message is long, the two oracles are the same. -/
private theorem wp_cutAt {u : Alg bitSig γ} (f) :
    u.wp (Machine.bitFn (cutAt O K b)) 0 (fun y tr => if Long b tr then 0 else f y tr) [] ≤
      u.wp (Machine.bitFn K) 0 f [] := by
  refine (wp_le_map (φ := fun (X : _ → ℝ≥0∞) tr => if Long b tr then 0 else X tr) (g := f) (τ := 0) (τ' := 0)
    (Machine.good_bitFn (κ := K)) (fun _ _ le => Pi.le_def.2 fun tr => ?_) (fun _ _ => by simp)
    (fun q _ F G le tr => ?_) (fun _ _ => le_rfl) []).trans ?_ <;>
    dsimp only
  · split
    exacts [le_rfl, le tr]
  swap
  · split <;> simp
  by_cases long : Long b tr
  · rw [ite_eq_left long]
    cases q <;> exact PMF.tsum_mul_le fun a _ => (le _ trivial _).trans_eq (ite_eq_left (long.cons _))
  · rw [ite_eq_right long]
    have later l tr : F l tr ≤ G l tr := (le l trivial tr).trans (by dsimp only; split <;> simp)
    obtain _ | q := q
    · exact PMF.tsum_mul_mono fun a _ => later ..
    · simp only [Machine.askFn, AnswerLaw.law, OracleLaw.withCoin, cutAt, ite_eq_right long]
      exact PMF.tsum_mul_mono fun a _ => later ..

private theorem callFn_le_one (q tr) : letterFn K q 1 tr ≤ 1 :=
  wp_le_one Machine.good_bitFn (by rintro (_ | _) _ <;> exact PMF.tsum_mul_le fun _ _ => le_rfl) le_rfl tr

private theorem exists_unended_le (ends : ∑' l, answerProbability K tr l = 1) {ε : ℝ≥0∞} (pos : 0 < ε) :
    ∃ n, unended K n tr ≤ ε := by
  rw [ENNReal.tsum_eq_iSup_sum] at ends
  obtain ⟨s, most⟩ := lt_iSup_iff.1 ((ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero pos.ne').trans_eq ends.symm)
  exact ⟨_, (ENNReal.le_sub_of_add_le_right (ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self)
    ((add_le_add_right most.le _).trans (unended_add_sum_le s))).trans tsub_tsub_le⟩

private theorem eventually_fetch_le {f : ℕ → Option α → Transcript (oracleAndCoin 64) → ℝ≥0∞} {ok : Option α → Prop}
    (le : f ≤ 1) (ends : ∀ o, ok o → ∀ tr, At False [] [] tr → Tendsto (f · o tr) atTop (𝓝 0)) {ε : ℝ≥0∞}
    (pos : 0 < ε) (n : ℕ) {p} (allowed : ∀ l, answerProbability K tr l ≠ 0 → ok (read (p ++ l))) : ∀ᶠ b in atTop,
      (loop (fun l => (query none).bind fun o => .pure (o.join.elim (.inr (read l)) fun b => .inl (l ++ [b]))) p).wp
        (letterFn (cutAt O K b)) 0 (f b) tr ≤ ε + unended K n tr := by
  induction n generalizing p tr with
  | zero => exact .of_forall fun b => le_add_left (wp_le_one good_callFn callFn_le_one (le b) tr)
  | succ n ih =>
    let next (a : BitVec 64) : Transcript (oracleAndCoin 64) := ⟨some none, fetch 64, a⟩ :: tr
    have first {a l} (possible : K tr (fetch 64) a ≠ 0)
        (later : (bit a).elim (l = []) fun c => ∃ l', l = c :: l' ∧ answerProbability K (next a) l' ≠ 0) :
          answerProbability K tr l ≠ 0 := by
      obtain e | ⟨c, e⟩ := Option.eq_none_or_eq_some (bit a) <;> rw [e] at later
      · exact later ▸ mt (PMF.toOuterMeasure_apply_eq_zero_iff ..).1 (Set.not_disjoint_iff.2 ⟨a, possible, e⟩)
      · obtain ⟨l, rfl, later⟩ := later
        exact mt ENNReal.tsum_eq_zero.1 fun zero => mul_ne_zero possible ((ite_eq_left e).trans_ne later) (zero a)
    have each a : ∀ᶠ b in atTop, K tr (fetch 64) a ≠ 0 → (bit a).elim (f b (read p) (next a)) (fun c =>
        (loop (fun l => (query none).bind fun o => .pure (o.join.elim (.inr (read l)) fun b => .inl (l ++ [b])))
          (p ++ [c])).wp (letterFn (cutAt O K b)) 0 (f b) (next a)) ≤
          ε + (bit a).elim 0 fun _ => unended K n (next a) := by
      refine eventually_imp_distrib_left.2 fun possible => ?_
      obtain e | ⟨c, e⟩ := Option.eq_none_or_eq_some (bit a) <;> rw [e]
      · have ended : At False [] [] (next a) := ⟨nofun, by rw [desk_cons, e]; rfl⟩
        exact ((ends _ (by simpa using allowed [] (first possible (e ▸ rfl))) _ ended).eventually
          (Iic_mem_nhds pos)).mono fun _ => le_add_right
      · exact ih fun l later => by simpa using allowed (c :: l) (first possible (e ▸ ⟨l, rfl, later⟩))
    filter_upwards [eventually_all.2 each, eventually_not_long tr] with b each short
    rw [wp_loop_eq_apply (E := letterFn _) good_callFn, zero_add, wp_bind, query, wp_ask, callFn_query, cutAt,
      ite_eq_right short]
    refine PMF.tsum_mul_le_add fun a possible => le_trans (le_of_eq ?_) (each a possible)
    simp only [wp_pure, join_readUp]
    cases bit a <;> rfl

/-- A round whose finitely many continuations tend to zero. -/
private theorem tendsto_round {ν : ℕ → PMF (BitVec 64)} {F : ℕ → BitVec 64 → ℝ≥0∞}
    (each : ∀ a, Tendsto (F · a) atTop (𝓝 0)) : Tendsto (fun b => 0 + ∑' a, ν b a * F b a) atTop (𝓝 0) :=
  ENNReal.tendsto_nhds_zero.2 fun ε pos =>
    (eventually_all.2 fun a => ENNReal.tendsto_nhds_zero.1 (each a) ε pos).mono fun _ le =>
      (zero_add _).trans_le (PMF.tsum_mul_le fun a _ => le a)

private theorem tendsto_send {sent rest : List Bool} (now : At False sent [] tr) {F : ℕ → Unit → _ → ℝ≥0∞}
    (later : ∀ tr, At False (sent ++ rest) [] tr → Tendsto (F · () tr) atTop (𝓝 0)) : Tendsto (fun b =>
      (forEach rest () fun b _ => (query (some b)).bind fun _ => .pure ()).wp (letterFn (cutAt O K b)) 0 (F b) tr)
      atTop (𝓝 0) := by
  induction rest generalizing sent tr with
  | nil => simpa [wp_forEach_nil good_callFn] using later tr (by simpa using now)
  | cons c rest ih =>
    have each a := ih (sent := sent ++ [c]) (tr := ⟨some none, word 64 (bitsOf (some c)), a⟩ :: tr)
      ⟨now.1, (desk_cons (some c) a).trans (now.2 ▸ rfl)⟩ (by simpa using later)
    simp only [wp_forEach_cons good_callFn]
    exact tendsto_round each

private theorem tendsto_flips {n : ℕ} (now : At False [] [] tr) {F : ℕ → (Fin n → Bool) → _ → ℝ≥0∞}
    (later : ∀ a tr, At False [] [] tr → Tendsto (F · a tr) atTop (𝓝 0)) :
    Tendsto (fun b => (flips n).wp (Machine.bitFn (cutAt O K b)) 0 (F b) tr) atTop (𝓝 0) := by
  have rounds (rest : List ℕ) (got : List Bool) {tr} (now : At False [] [] tr) : Tendsto (fun b =>
      (forEach rest got fun _ l => (ask (S := bitSig) none).bind fun w => .pure (l ++ [w.headD false])).wp
        (Machine.bitFn (cutAt O K b)) 0 (fun l => F b fun i => l.getD i false) tr) atTop (𝓝 0) := by
    induction rest generalizing got tr with
    | nil => simpa [wp_forEach_nil Machine.good_bitFn] using later _ tr now
    | cons c rest ih =>
      have each (a : Word) :=
        ih (got ++ [(bitList a).headD false]) (tr := ⟨none, (0 : BitVec 0), a⟩ :: tr) ⟨nofun, now.2⟩
      simp only [wp_forEach_cons Machine.good_bitFn]
      exact tendsto_round each
  exact rounds _ _ now

omit [Enc I] [∀ x, Enc (O x)] in
/-- Coins are allowed as before, and more answers. -/
private theorem monotone_coins {ans : ℕ → AllowedAnswers (askSig I O)} (mono : Monotone ans) :
    Monotone fun b => AllowedAnswers.add (S := coinSig) ⊤ (ans b) := by
  rintro _ _ le (_ | x)
  exacts [le_rfl, mono le x]

omit [Enc I] [∀ x, Enc (O x)] in
private theorem iSup_coins (ans : ℕ → AllowedAnswers (askSig I O)) :
    AllowedAnswers.add (S := coinSig) ⊤ (⨆ b, ans b) = ⨆ b, AllowedAnswers.add ⊤ (ans b) := by
  funext q
  cases q <;> simp only [iSup_apply, AllowedAnswers.add]
  exact iSup_const.symm

open Classical in
/-- The chance that a message is cut tends to zero. -/
private theorem tendsto_long [∀ x, Enc.Injective (O x)] (speaks : AnswersByLetters K L) {t : Alg (Ask I O) γ}
    {ans : ℕ → AllowedAnswers (askSig I O)} (mono : Monotone ans) (tame : t.Tame fun b => AllowedAnswers.add ⊤ (ans b))
    (none : ∀ x, ans 0 x none) (allowed : AllowedAsk ans t L) :
    Tendsto (fun b => ((t.subst chat).subst (inWords fun _ => 32)).wp (Machine.bitFn (cutAt O K b)) 0
      (fun _ tr => if Long b tr then 1 else 0) []) atTop (𝓝 0) := by
  simp only [wp_subst]
  refine tendsto_wp (J := At False [] []) (E := fun b q => (chat q).wp (letterFn (cutAt O K b)) 0)
    (f := fun b _ tr => if Long b tr then 1 else 0) (monotone_coins mono) (fun _ => (good_callFn.subst _).top)
    (fun _ _ => wp_le_one good_callFn callFn_le_one le_rfl) tame ?_
    (fun _ _ _ => by dsimp only; split <;> simp) (fun _ _ tr _ => ?_) (μ := []) ⟨nofun, rfl⟩
  · rintro (n | x) asked f tr le now ends
    · exact tendsto_flips now fun a => ends a (le_iSup (fun b => AllowedAnswers.add ⊤ (ans b)) 0 (.inl n) a trivial)
    refine tendsto_send now fun tr sent => ENNReal.tendsto_nhds_zero.2 fun ε pos => ?_
    obtain ⟨whole, μ, mem, law⟩ := speaks.2 tr x sent.2
    obtain ⟨n, rare⟩ := exists_unended_le whole (ENNReal.half_pos pos.ne')
    refine (eventually_fetch_le le ends (ENNReal.half_pos pos.ne') n fun l possible => ?_).mono fun _ le =>
      le.trans ((add_le_add_right rare _).trans_eq (ENNReal.add_halves ε))
    obtain e | ⟨y, e⟩ := Option.eq_none_or_eq_some (read ([] ++ l) : Option (O x)) <;> rw [e]
    · exact le_iSup (fun b => AllowedAnswers.add ⊤ (ans b)) 0 (.inr x) _ (none x)
    · obtain ⟨b, asked, short⟩ :=
        (((eventually_of_iSup (monotone_coins mono)).2 _ asked).and (eventually_ge_atTop (bitSize y))).exists
      refine le_iSup (fun b => AllowedAnswers.add ⊤ (ans b)) b (.inr x) _
        (allowed b x asked μ mem _ ?_ fun _ e => Option.some.inj e ▸ short)
      exact (law y).symm.trans_ne (bitsOf_of_read e ▸ possible)
  · exact tendsto_const_nhds.congr' ((eventually_not_long tr).mono fun _ short => (ite_eq_right short).symm)

/-! ### The value with the oracle that is cut -/

/-- As `askedFn`, but a query without an answer of at most `b` bits costs one. -/
@[expose] noncomputable def shortFn (L : OracleClass I O) (b : ℕ) : FnT (Ask I O) (List I)
  | .inl n, f, l => ∑' a, fairBits n a * f a l
  | .inr x, f, l => ⨆ μ ∈ L x, ∑' o, μ o * o.elim 1 fun y => if bitSize y ≤ b then f (some y) (x :: l) else 1

omit [Enc I] in
theorem good_shortFn : (shortFn L b).Good ⊤ := by
  refine ⟨?_⟩
  rintro (n | x) f g c le l
  · exact PMF.tsum_mul_le_add fun a _ => le a trivial l
  refine iSup₂_le fun μ mem => (PMF.tsum_mul_le_add (c := c) ?_).trans
    (add_le_add_right (le_iSup₂_of_le (f := fun (μ : PMF _) _ => ∑' o, μ o * _) μ mem le_rfl) c)
  rintro (_ | y) -
  · exact le_add_self
  · dsimp only [Option.elim]
    split
    exacts [le _ trivial _, le_add_self]

omit [Enc I] in
theorem shortFn_le_one (q l) : shortFn L b q 1 l ≤ 1 := by
  obtain n | x := q
  · exact PMF.tsum_mul_le fun _ _ => le_rfl
  · exact iSup₂_le fun _ _ => PMF.tsum_mul_le (by rintro (_ | y) - <;> simp)

omit [Enc I] in
/-- There is no difference if all answers are short. -/
theorem shortFn_le {x : I} (short : ∀ μ ∈ L x, ∀ o ∈ μ.support, ∃ y ∈ o, bitSize y ≤ b) (f l) :
    shortFn L b (.inr x) f l ≤ askedFn L (.inr x) f l :=
  iSup₂_mono fun μ mem => PMF.tsum_mul_mono fun o possible => by
    obtain ⟨y, rfl, brief⟩ := short μ mem o possible
    exact (ite_eq_left brief).le

/-- Moreover, no message has reached `b` bits. -/
private def Short (b : ℕ) (l : List I) (s f : List Bool) (tr : Transcript (oracleAndCoin 64)) : Prop :=
  ¬Long b tr ∧ Made l s f tr

private theorem not_long_cons (short : ¬Long b tr) {q a : BitVec 64}
    (now : (pending (Transcript.base (⟨some none, q, a⟩ :: tr)).log).2.length < b) :
    ¬Long b (⟨some none, q, a⟩ :: tr) := fun ⟨l, earlier, long⟩ => by
  obtain rfl | before := List.suffix_cons_iff.1 (log_cons .. ▸ earlier :)
  exacts [now.not_ge long, short ⟨l, before, long⟩]

/-- The fetching of the answer to `x` loses at most what the oracle that is not cut fails to win. -/
private theorem wp_fetch_cutAt {l : List I} {x : I} (now : Short (b + 1) l (bitsOf x) [] tr) {f} (one : f ≤ 1)
    {G : Option (O x) → ℝ≥0∞} (long : ∀ o, ¬(∃ y ∈ o, bitSize y ≤ b) → 1 ≤ G o)
    (le : ∀ o tr, Short (b + 1) (x :: l) [] [] tr → f o tr ≤ G o) :
    (loop (fun l => (query none).bind fun o => .pure (o.join.elim (.inr (read l)) fun b => .inl (l ++ [b]))) []).wp
      (letterFn (cutAt O K (b + 1))) 0 f tr ≤ 1 - ∑' s, answerProbability K tr s * (1 - G (read s)) := by
  let Going (p : List Bool) := Short (b + 1) (if p = [] then l else x :: l) (bitsOf x) p
  let won (p : List Bool) tr := ∑' s, answerProbability K tr s * (1 - G (read (p ++ s)))
  let X (p : List Bool) tr := 1 - ⨆ _ : Going p tr, won p tr
  refine (wp_loop_le_apply X (fun p tr => ?_) [] tr).trans (tsub_le_tsub_left (le_iSup_of_le now le_rfl) 1)
  rw [zero_add]
  by_cases going : Going p tr
  swap
  · refine (wp_le_one good_callFn callFn_le_one ?_ tr).trans (by simp [X, going])
    rintro (_ | o) tr
    exacts [tsub_le_self, one o tr]
  obtain ⟨short, made⟩ := id going
  rw [wp_bind, query, wp_ask, callFn_query, cutAt, ite_eq_right short]
  refine ENNReal.le_sub_of_add_le_right (ne_top_of_le_ne_top ENNReal.one_ne_top (iSup_le fun _ =>
    (ENNReal.tsum_le_tsum fun s => mul_le_of_le_one_right' tsub_le_self).trans tsum_spells_le_one)) ?_
  rw [iSup_pos going, show won p tr = _ from tsum_spells _, ← PMF.tsum_mul_add]
  refine PMF.tsum_mul_le fun a _ => ?_
  have next := made.fetch a
  simp only [wp_pure, join_readUp]
  obtain e | ⟨c, e⟩ := Option.eq_none_or_eq_some (bit a) <;> rw [e] at next ⊢
  · have lost := le (read p) _ ⟨not_long_cons short (next.1 ▸ b.succ_pos), next⟩
    rw [Option.elim_none, Option.elim_none, List.append_nil]
    exact (add_le_add_right (tsub_le_tsub_left lost 1) _).trans_eq (add_tsub_cancel_of_le (one ..))
  · change X (p ++ [c]) _ + ∑' s, _ * (1 - G (read (p ++ c :: s))) ≤ 1
    obtain room | full := lt_or_ge p.length b
    · replace next : Going (p ++ [c]) (⟨some none, fetch 64, a⟩ :: tr) :=
        ⟨not_long_cons short (by rw [next.1]; simpa using room), next⟩
      simp only [X, iSup_pos next, won, List.append_assoc, List.singleton_append]
      exact (tsub_add_cancel_of_le ((ENNReal.tsum_le_tsum fun s => mul_le_of_le_one_right' tsub_le_self).trans
        tsum_spells_le_one)).le
    · have lost s : 1 - G (read (p ++ c :: s)) = 0 := tsub_eq_zero_of_le (long _ fun ⟨y, spelt, brief⟩ => by
        have length := congrArg List.length (bitsOf_of_read spelt)
        simp only [List.length_append, List.length_cons] at length
        change (bitsOf y).length ≤ b at brief
        omega)
      simp [lost, X]

/-- With the oracle that is cut, a text loses at most what it loses with `L` if every long answer is a loss. -/
private theorem wp_chat_cutAt [∀ x, Enc.Injective (O x)] (speaks : AnswersByLetters K L) {t : Alg (Ask I O) γ} {f}
    {g : γ → List I → ℝ≥0∞} (one : f ≤ 1) (le : ∀ y tr l, Short (b + 1) l [] [] tr → f y tr ≤ g y l) :
    ((t.subst chat).subst (inWords fun _ => 32)).wp (Machine.bitFn (cutAt O K (b + 1))) 0 f [] ≤
      t.wp (shortFn L b) 0 g [] := by
  rw [wp_subst, wp_subst]
  let φ (X : List I → ℝ≥0∞) (tr : Transcript (oracleAndCoin 64)) := 1 ⊓ ⨅ (l) (_ : Short (b + 1) l [] [] tr), X l
  have start : Short (b + 1) ([] : List I) [] [] [] :=
    ⟨fun ⟨_, earlier, long⟩ => by obtain rfl := List.suffix_nil.1 earlier; exact absurd long nofun, rfl, rfl⟩
  refine (wp_le_map (φ := φ) (g := g) (τ := 0) (τ' := 0) good_shortFn
    (fun _ _ e _ => inf_le_inf_left _ (iInf₂_mono fun l _ => e l)) (fun _ _ => by simp [φ]) (fun q _ F G e tr => ?_)
    (fun y _ tr => le_inf (one y tr) (le_iInf₂ (le y tr))) []).trans (inf_le_right.trans (iInf₂_le ([] : List I) start))
  have small : F ≤ 1 := fun a tr => (e a trivial tr).trans inf_le_left
  have below a tr l (now : Short (b + 1) l [] [] tr) : F a tr ≤ G a l :=
    (e a trivial tr).trans (inf_le_right.trans (iInf₂_le l now))
  refine le_inf (wp_le_one good_callFn callFn_le_one small tr) (le_iInf₂ fun l now => ?_)
  obtain n | x := q
  · refine (wp_flips_at (J := Short (b + 1) l [] []) (fun _ _ => id) now).trans ((zero_add _).trans_le ?_)
    exact iSup₂_le fun _ fair => fair ▸ PMF.tsum_mul_mono fun a _ => iSup₂_le fun tr => below a tr l
  refine wp_send_keeping (J := (Short (b + 1) l · [])) (fun s c tr a ⟨short, made⟩ =>
    ⟨not_long_cons short ((made.send c a).1 ▸ b.succ_pos), made.send c a⟩) now fun tr sent => ?_
  obtain ⟨whole, μ, allowed, law⟩ := speaks.2 tr x sent.2.1
  let H (o : Option (O x)) := o.elim 1 fun y => if bitSize y ≤ b then G (some y) (x :: l) else 1
  refine (wp_fetch_cutAt (G := H) sent small ?_ ?_).trans (le_trans ?_ ((tsum_spells_read_le law H).trans
    (le_iSup₂_of_le (f := fun (μ : PMF _) _ => ∑' o, μ o * H o) μ allowed le_rfl)))
  · rintro (_ | y) long
    exacts [le_rfl, (ite_eq_right fun brief => long ⟨y, rfl, brief⟩).ge]
  · rintro (_ | y) tr ended
    · exact small ..
    · dsimp only [H, Option.elim]
      split
      exacts [below _ _ _ ended, small ..]
  · rw [tsub_le_iff_right, ← ENNReal.tsum_add]
    exact whole.ge.trans (ENNReal.tsum_le_tsum fun s =>
      (mul_one _).ge.trans ((mul_le_mul_right le_add_tsub _).trans_eq (mul_add ..)))

open Classical in
/-- Every run is short for some `b`. -/
private theorem mean_le_of_short {P ps T input m} {f : RunOutcome (oracleAndCoin 64) m → ℝ≥0∞} {c : ℝ≥0∞}
    (short : ∀ b, (K.law.mean P ps T input fun r => if Long b r.side then 0 else f r) ≤ c) :
    K.law.mean P ps T input f ≤ c := by
  by_cases hP : P.classical
  swap
  · exact (OracleLaw.mean_eq_zero hP).trans_le zero_le
  simp only [OracleLaw.mean_classical hP] at short ⊢
  refine ENNReal.tsum_eq_iSup_sum.trans_le (iSup_le fun runs => ?_)
  obtain ⟨b, brief⟩ := ((eventually_all_finset runs).2 fun tr _ => eventually_not_long tr).exists
  refine (Finset.sum_le_sum fun tr mem => mul_le_mul_right ?_ _).trans ((ENNReal.sum_le_tsum runs).trans (short b))
  exact iSup_mono fun _ => iSup₂_mono fun r _ => iSup_mono fun ends => (ite_eq_right (ends.2 ▸ brief tr mem)).ge

end

/-! ## The exchange with labels -/

/-- Calls for bits; the label is what has been sent and fetched. -/
abbrev labelSig : Interface := Talk (List Bool × List Bool) (Option Bool) fun _ => Option Bool

/-- `pending`, for exchanges that have been read. -/
private def table : Heard (Option Bool) (fun _ => Option Bool) → List Bool × List Bool
  | [] => ([], [])
  | e :: l => e.1.elim (e.2.join.elim ([], []) fun b => ((table l).1, (table l).2 ++ [b]))
      fun b => ((table l).1 ++ [b], [])

/-- Only the calls that fetch need a label. -/
private def label (l : Heard (Option Bool) fun _ => Option Bool) (y : Option Bool) : List Bool × List Bool :=
  y.elim (table l) fun _ => ([], [])

private theorem desk_eq {log l} (h : Hears log l) : pending log = table l := by
  induction h with
  | nil => rfl
  | cons e _ ih => rw [pending, table, ih, e.1.2, bit_word, bit_of_heard e.2]

/-- A round of the loop that fetches the answer to `x`. -/
private noncomputable def fetchRound (x : I) (l : List Bool) : Alg labelSig (List Bool ⊕ Option (O x)) :=
  (query ⟨(bitsOf x, l), none⟩).bind fun o => .pure (o.join.elim (.inr (read l)) fun b => .inl (l ++ [b]))

/-- `exchange` with labels. -/
noncomputable def labeled (x : I) : Alg labelSig (Option (O x)) :=
  (forEach (bitsOf x) () fun b _ => (query ⟨([], []), some b⟩).bind fun _ => .pure ()).bind fun _ =>
    .loop (fetchRound x) []

/-- `chat` with labels. -/
private noncomputable def labeledChat : ∀ q, Alg labelSig ((Ask I O).Answer q) := either (S₁ := coinSig) toss labeled

private theorem unlabel_labeled (t : Alg (Ask I O) γ) : (t.subst labeledChat).subst unlabel = t.subst chat := by
  rw [subst_subst]
  refine congrArg (fun h => t.subst h) (funext ?_)
  rintro (n | x)
  · rfl
  rw [labeledChat, either, labeled, subst, subst_forEach]
  rfl

private theorem labels_labeled (t : Alg (Ask I O) γ) : Labels label (t.subst labeledChat) := by
  refine (Tells.subst_keeps (J := (table · = ([], []))) ?_ rfl).mono fun _ _ _ => trivial
  rintro (n | x) l start
  · exact ⟨trivial, fun _ => start⟩
  refine ⟨fun p l => ∃ sent, sent ++ p.1 = bitsOf x ∧ table l = (sent, []), ⟨[], rfl, start⟩, ?_⟩
  rintro ⟨_ | ⟨b, rest⟩, ⟨⟩⟩ l ⟨sent, all, now⟩
  · refine ⟨fun p l => table l = (bitsOf x, p), by simpa [← all] using now, fun p l now => ⟨now.symm, fun o => ?_⟩⟩
    obtain _ | _ | b := o
    exacts [rfl, rfl, (congrArg (fun d => (d.1, d.2 ++ [b])) now :)]
  · exact ⟨rfl, fun _ => ⟨sent ++ [b], by simpa using all, by simp [Heard.after, table, now]⟩⟩

/-- The answer to a query in `asked` has at most `b` bits and lies in `ans`. -/
private def letters (asked : I → Prop) (ans : AllowedAnswers (askSig I O)) (b : ℕ) : AllowedAnswers labelSig :=
  AllowedAnswers.add (S := coinSig) (S' := askSig _ _) ⊤ fun y o =>
    y.query = none → ∀ x, asked x → y.label.1 = bitsOf x →
    o.join.elim (ans x (read y.label.2)) fun _ => y.label.2.length < b

section
variable {asked : I → Prop} {ans : AllowedAnswers (askSig I O)} {b : ℕ} {x : I}

private theorem sure_fetchRound (hx : asked x) (l : List Bool) : (fetchRound x l).Sure (letters asked ans b)
    (Sum.elim (fun l' => l.length < b ∧ l'.length = l.length + 1) (ans x)) := by
  rintro _ ⟨o, allowed, rfl⟩
  replace allowed := allowed rfl x hx rfl
  revert allowed
  cases o.join <;> simp

private theorem sure_labeled (hx : asked x) : (labeled x).Sure (letters asked ans b) (ans x) :=
  .bind (P := ⊤) (fun _ _ => trivial) fun _ _ => .loop ⊤ trivial fun l _ => (sure_fetchRound hx l).mono <| by
    rintro (_ | _) h
    exacts [trivial, h]

private theorem sure_labeledChat : ∀ q : (Ask I O).Query, (∀ x, q = .inr x → asked x) →
    (labeledChat q).Sure (letters asked ans b) (AllowedAnswers.add ⊤ ans q)
  | .inl _, _ => fun _ _ => trivial
  | .inr x, hx => sure_labeled (hx x rfl)

/-- What has been fetched of the answer is short. -/
theorem AnswersFit.length_le {L : OracleClass I O} {u : I → ℕ} {log : List (BitVec 64 × BitVec 64)}
    (kept : AnswersFit L u log) (sent : (pending log).1 = bitsOf x) : (pending log).2.length ≤ u x := by
  obtain _ | ⟨e, log⟩ := log
  · exact Nat.zero_le _
  have last := kept e log x List.suffix_rfl
  rw [pending] at sent ⊢
  revert sent last
  cases bit e.1 <;> cases bit e.2 <;> simp +contextual

private theorem AnswersFit.keepsTo {L : OracleClass I O} {u log} (kept : AnswersFit L u log)
    (le : ∀ x, asked x → u x ≤ b)
    (allowed : ∀ x, asked x → ∀ μ ∈ L x, ∀ o ∈ μ.support, (∀ y ∈ o, bitSize y ≤ b) → ans x o) :
    KeepsTo (letters asked ans b) label log := by
  rintro _ _ o l last (_ | @⟨e, _, log, _, first, earlier⟩) (rfl : _ = none) x hx sent
  replace sent : (pending log).1 = bitsOf x := desk_eq earlier ▸ sent
  have now := kept e log x last (first.1.2 ▸ bit_word none) sent
  have short := AnswersFit.length_le (fun e l x h => kept e l x (h.trans ((List.suffix_cons ..).trans last))) sent
  rw [bit_of_heard first.2, desk_eq earlier] at now
  rw [desk_eq earlier] at short
  revert now
  cases o.join
  · rintro ⟨μ, mem, possible⟩
    exact allowed x hx μ mem _ possible fun y hy =>
      (congrArg List.length (bitsOf_of_read hy)).trans_le (short.trans (le x hx))
  · exact (·.trans_le (le x hx))

end

/-- With the oracle that is cut at `b` bits, the answers to the queries of `t` lie in `ans (b + 1)`. -/
private theorem keepsTo_cutAt [Enc.Injective I] [∀ x, Enc.Injective (O x)] {K : AnswerLaw 64} {L : OracleClass I O}
    {ans : ℕ → AllowedAnswers (askSig I O)} {t : Alg (Ask I O) γ} {b : ℕ} (speaks : AnswersByLetters K L)
    (allowed : AllowedAsk ans t L) (none : ∀ y, ans (b + 1) y none) (tr) (possible : (cutAt O K b).law.chance tr ≠ 0) :
    KeepsTo (letters (fun y => t.Asked (AllowedAnswers.add ⊤ (ans (b + 1))) (.inr y)) (ans (b + 1)) (b + 1)) label
      tr.base.log := by
  refine (kept_cutAt speaks possible).keepsTo (fun _ _ => le_rfl) ?_
  rintro y asked μ (rfl | mem) o possible
  · exact fun _ => (PMF.mem_support_pure_iff ..).1 possible ▸ none y
  · exact allowed _ y asked μ mem o possible

/-- The events of a call with labels. -/
private theorem events_labeledChat {asked : I → Prop} {ans : AllowedAnswers (askSig I O)} {b c : ℕ} (pos : 1 ≤ c) :
    ∀ q : (Ask I O).Query, (∀ x, q = .inr x → asked x ∧ 2 * (bitSize x + b) + 3 ≤ c) →
      (labeledChat q).events (.on (letters asked ans b)) ≤ c
  | .inl _, _ => (events_ask ..).trans (by exact_mod_cast pos)
  | .inr x, h => by
    obtain ⟨hx, small⟩ := h x rfl
    have call {β : Type} q (k : _ → β) : ((ask q).bind fun o => .pure (k o)).events (.on (letters asked ans b)) ≤ 1 :=
      (wp_bind_le (r' := 0) (good_on ..) (events_ask ..) fun _ _ => le_rfl).trans_eq (add_zero 1)
    refine (wp_bind_le (good_on ..) (wp_forEach_le (good_on ..) ⊤ trivial (fun _ _ _ _ _ _ _ _ => trivial)
      fun _ _ _ _ _ _ => call ..) fun _ _ =>
      wp_loop_measure (s := []) (good_on ..) (fun l : List Bool => l.length ≤ b) (b - ·.length) (Nat.zero_le b)
        (fun l l' _ round => ?_) fun _ _ => call ..).trans ?_
    · have ⟨short, longer⟩ := sure_fetchRound hx l _ round
      omega
    · rw [one_add_one_eq_two]
      exact_mod_cast small.trans_eq' (by simp only [List.length_nil, Nat.sub_zero]; ring)

/-- A query, and a request for some coins, makes a call. -/
private theorem calls_labeledChat {ans : AllowedAnswers labelSig} {cnt} :
    ∀ q : (Ask I O).Query, (∀ n, q = .inl n → cnt (.inl n)) →
    (∀ y, cnt (.inr y)) → ∀ a, ¬(labeledChat q).Out (uncounted ans cnt) a
  | .inl n, coins, _, _, call => call.2 (coins n rfl)
  | .inr x, _, letters, _, call => by
    obtain ⟨_, -, _, rounds, round⟩ := call
    obtain same | ⟨_, ⟨_, call, -⟩, -⟩ := rounds.cases_head
    · obtain ⟨_, call, -⟩ := (same ▸ round :)
      exact call.2 (letters _)
    · exact call.2 (letters _)

/-- A message is read in polynomial time. -/
theorem poly_read {Γ : Ctx} {α : Γ.ι → Type} [∀ i, Enc (α i)] [∀ i, Dec (α i)] [∀ i, Enc.Injective (α i)]
    {l : Γ.ι → List Bool} (hd : PolyDec Γ α) (hl : Poly Γ l) : Poly Γ fun i => (read (l i) : Option (α i)) := by
  have decoded : Poly Γ fun i => (dec (BinaryTree.parse (l i)) : α i) := hd.app hl.val_parse
  refine Poly.congr (a := fun i => if bitsOf (dec (BinaryTree.parse (l i)) : α i) = l i then
    some (dec (BinaryTree.parse (l i)))
    else none) (by poly) fun i => Option.ext fun y => ?_
  rw [read_eq_some, Option.ite_none_right_eq_some, Option.some.injEq]
  refine ⟨fun h => h.2 ▸ h.1, ?_⟩
  rintro e
  have decoded : (dec (BinaryTree.parse (l i)) : α i) = y := by simp [← e, bitsOf_eq]
  exact ⟨decoded ▸ e, decoded⟩

private theorem small_letter {Γ : Ctx} {P} : Small Γ (fun _ => Option (Option Bool)) P :=
  .of_le (.const 8) fun _ o _ => leafCount_heard o

private theorem brisk_labeled {Γ : Ctx} {I : Γ.ι → Type} {O : ∀ i, I i → Type} [∀ i, Enc (I i)] [∀ i x, Enc (O i x)]
    [∀ i x, Dec (O i x)] [∀ i x, Enc.Injective (O i x)] {asked : ∀ i, I i → Prop}
    {ans : ∀ i, AllowedAnswers (askSig (I i) (O i))} {b : Γ.ι → ℕ} {x : ∀ i, I i} (hx : Poly Γ x) (hb : PBd Γ b)
    (hd : PolyDec Γ fun i => O i (x i)) (mem : ∀ i, asked i (x i)) :
    Brisk Γ (fun i => letters (asked i) (ans i) (b i)) fun i => labeled (O := O i) (x i) := by
  refine .bind (.forEach (fun _ _ _ => True) (fun _ => trivial) (fun _ _ _ _ _ _ _ _ _ => trivial)
    .unit hx.bitsOf .unit ?send)
    (.loop_measure (fun p l => l.length ≤ b p.1) (fun p l => b p.1 - l.length) (by poly) ?fetch
      (.length_le hb.weaken) (hb.weaken.of_le fun _ => Nat.sub_le ..) (fun _ => Nat.zero_le _) fun p l l' _ round => ?_)
  case send => exact .bind (.ask ((PolyT.const _).cons (Poly.var.fst.some)) small_letter) (.pure .unit)
  case fetch =>
    refine .bind (.ask ((PolyT.const _).cons (Poly.none (α := fun _ => Bool))) small_letter) (.pure ?_)
    refine .option_elim (by poly) (.inr (poly_read ?_ (by poly))) (by poly)
    exact hd.weaken.weaken.weaken.feed Ctx.Le.refl.sub.ext .var
  have ⟨short, longer⟩ := sure_fetchRound (mem p.1) l _ round
  omega

/-- A text with coins, its queries being exchanged bit by bit. -/
private theorem feas_labeledChat {Γ : Ctx} {pace : Pace} {I γ : Γ.ι → Type} {O : ∀ i, I i → Type} [∀ i, Enc (I i)]
    [∀ i, Enc (γ i)] [∀ i x, Enc (O i x)] [∀ i x, Dec (O i x)] [∀ i x, Enc.Injective (O i x)]
    {ans : ∀ i, AllowedAnswers (askSig (I i) (O i))} {b : Γ.ι → ℕ} {t : ∀ i, Alg (Ask (I i) (O i)) (γ i)}
    (fast : Feas Γ (fun i => AllowedAnswers.add ⊤ (ans i)) t) (hb : PBd Γ b)
    (read : PolyDec (Γ.all I) fun p => O p.1 p.2.1) :
    Feas Γ (fun i => letters (fun y => (t i).Asked (AllowedAnswers.add ⊤ (ans i)) (.inr y)) (ans i) (b i)) fun i =>
      (t i).subst labeledChat := by
  have decode : Readable Γ O (fun _ _ => 0) fun i y => (t i).Asked (AllowedAnswers.add ⊤ (ans i)) (.inr y) :=
    (Readable.mk (.un_const 0) read).mono fun _ _ _ => trivial
  let kept i := letters (fun y => (t i).Asked (AllowedAnswers.add ⊤ (ans i)) (.inr y)) (ans i) (b i)
  refine fast.subst (Feas.query_add (S := fun _ => coinSig) (S' := fun i => askSig (I i) (O i)) (ans := kept)
    (h := fun i => labeledChat (O := O i)) ?coins ?query)
    (fun _ q asked => sure_labeledChat q fun _ e => e ▸ asked) (by rintro _ (_ | _) <;> trivial)
  case coins =>
    let Δ := Γ.query (fun _ => coinSig) fun i n => (t i).Asked (AllowedAnswers.add ⊤ (ans i)) (.inl n)
    exact Feas.inl (Γ := Δ) (t := fun p => .ask (S := coinSig) p.2.1)
      (.coin (@Poly.var _ _ (fun _ => ⟨InterfaceCode.q (S := coinSig)⟩) _))
  case query =>
    let Δ := Γ.query (fun i => askSig (I i) (O i)) fun i y => (t i).Asked (AllowedAnswers.add ⊤ (ans i)) (.inr y)
    have call : Brisk Δ (fun p => kept p.1) fun p => labeled (O := O p.1) p.2.1 :=
      brisk_labeled .var hb.weaken decode.dec fun p => p.2.2
    exact call.anyPace

end Letter

open Letter

variable {ι : Type} {α γ I : ι → Type} {O : ∀ i, I i → Type} [∀ i, Enc (α i)] [∀ i, Enc (γ i)]
  [∀ i, Enc (I i)] [∀ i, Enc.Injective (I i)] [∀ i x, Enc (O i x)] [∀ i x, Dec (O i x)] [∀ i x, Enc.Injective (O i x)]
  {x : ∀ i, α i} {u : ι → ℕ}

/-- The calls for the letters of answers in `ans b` to the queries of `t`. -/
private abbrev spelling {I γ : Type} {O : I → Type} [Enc I] [∀ x, Enc (O x)] (t : Alg (Ask I O) γ)
    (ans : ℕ → AllowedAnswers (askSig I O)) (b : ℕ) : AllowedAnswers labelSig :=
  letters (fun y => t.Asked (AllowedAnswers.add ⊤ (ans b)) (.inr y)) (ans b) b

omit [∀ i, Enc.Injective (I i)] in
/-- The program that exchanges the letters; the outputs have polynomially many bits. -/
private theorem exists_talks {t : ∀ i, Alg (Ask (I i) (O i)) (γ i)} {ans : ∀ i, ℕ → AllowedAnswers (askSig (I i) (O i))}
    (fast : Brisk (untoldCtx (fun p : ι × ℕ => u p.1 + p.2) fun p => x p.1)
      (fun p => AllowedAnswers.add ⊤ (ans p.1 p.2)) fun p => t p.1)
    (read : PolyDec ((untoldCtx (fun p : ι × ℕ => u p.1 + p.2) fun p => x p.1).all fun p => I p.1)
      fun p => O p.1.1 p.2.1) : ∃ᵈ (s : Source × ℕ) (e : ℕ), ∀ i,
      (asker s).Talks (fun _ => u i) (x i) (spelling (t i) (ans i)) label 0 ((t i).subst labeledChat) ∧
      ∀ b y, ((t i).subst labeledChat).Out (spelling (t i) (ans i) b) y →
        bitSize y < (bitSize (x i) + u i + b + 2) ^ e := by
  have text : Brisk (untoldCtx (fun p : ι × ℕ => u p.1 + p.2) fun p => x p.1) (fun p => spelling (t p.1) (ans p.1) p.2)
      fun p => (t p.1).subst labeledChat := feas_labeledChat fast (pbd_untold.of_le fun _ => Nat.le_add_left ..) read
  obtain ⟨E, hE, events⟩ := text.events
  obtain ⟨Z, hZ, small⟩ := fast.small
  obtain ⟨e, short⟩ := ((PBd.const 2).mul hZ).exists_le
  obtain ⟨s, talks⟩ := exists_talker (d := 0) (ans := fun i => spelling (t i) (ans i)) text.feas
    (fun _ _ _ _ => trivial) (label := fun _ => label) PolyDec.bool.option (fun _ => leafCount_letter) hE
    (fun p => (wp_unpaid_le (events p) fun _ _ => le_rfl).trans_eq (zero_add _))
    fun i => labels_labeled (t i)
  refine ⟨s, e, fun i => ⟨talks i, fun b y out => ?_⟩⟩
  have size : leafCount y ≤ Z (i, b) :=
    small (i, b) y (Sure.subst_asked (fun _ => id) (fun q asked => sure_labeledChat q fun _ e => e ▸ asked) y out)
  refine (bitSize_lt_two_mul size).trans_le ((short (i, b)).trans (Nat.pow_le_pow_left ?_ e))
  have := leafCount_le_length_bitsOf (x i)
  change u i + b + leafCount (x i) + 2 ≤ (bitsOf (x i)).length + u i + b + 2
  omega

/-- A text that is fast for the answers in `ans i b`, in `b` and a number `u i`; if it is `quiet`, no coin is tossed. -/
private theorem exists_chatting {t : ∀ i, Alg (Ask (I i) (O i)) (γ i)}
    {ans : ∀ i, ℕ → AllowedAnswers (askSig (I i) (O i))}
    (fast : Brisk (untoldCtx (fun p : ι × ℕ => u p.1 + p.2) fun p => x p.1)
      (fun p => AllowedAnswers.add ⊤ (ans p.1 p.2))
      fun p => t p.1)
    (read : PolyDec ((untoldCtx (fun p : ι × ℕ => u p.1 + p.2) fun p => x p.1).all fun p => I p.1)
      fun p => O p.1.1 p.2.1) (mono : ∀ i, Monotone (ans i)) (none : ∀ i y, ans i 0 y none) :
    ∃ᵈ s : Source × ℕ, ∀ i (v : ℝ) (L : OracleClass (I i) (O i)), u i + 1 ≤ v → AllowedAsk (ans i) (t i) L →
      ((asker s).Confers v (x i) L (t i) ∧ BegunByLetters s.1.oracle (x i) L (t i) ∧
        (asker s).Prompt v (x i) L fun b y => (t i).Asked (AllowedAnswers.add ⊤ (ans i b)) (.inr y)) ∧
      ((t i).wp ((Laws.on (AllowedAnswers.add ⊤ (⨆ b, ans i b))).fn 1) 0 0 ≠ ⊤ →
        ∀ quiet : Prop, (quiet → (t i).Asks ⊤ (·.isRight)) → ∀ p (good : γ i → Prop), p ≤ 1 →
        (t i).prob (Laws.fair.add (S' := askSig _ _) L) (¬good ·) ≤ .ofReal (1 - p) → ∀ K : AnswerLaw (64 * 1),
          AnswersByLetters K L →
            .ofReal p ≤ ⨆ T, K.law.prob (m := T) (asker s).prog [(wordsOf (x i)).length] T (wordsOf (x i))
            fun r => (quiet → r.side.log = []) ∧ ∃ y, good y ∧ Says r.out y) := by
  classical
  obtain ⟨s, e, H⟩ := exists_talks fast read
  refine ⟨(s.1, s.2 + e + 1), fun i v L large allowed => ?_⟩
  obtain ⟨talks, short⟩ := H i
  have long {b T} (allows : (asker (s.1, s.2 + e + 1)).Allows v (x i) b T) :
      (bitSize (x i) + u i + b + 2) ^ (s.2 + e + 1) ≤ T := by
    refine Nat.cast_le.1 (le_trans ?_ allows)
    push_cast
    refine (pow_le_pow_left₀ (by positivity) ?_ _).trans_eq (mul_pow ..)
    nlinarith [mul_nonneg (u i).cast_nonneg (add_nonneg (bitSize (x i)).cast_nonneg (b.cast_nonneg (α := ℝ))),
      mul_le_mul_of_nonneg_right large (by positivity : (0 : ℝ) ≤ bitSize (x i) + b + 2), (u i).cast_nonneg (α := ℝ)]
  have time {b T} (allows : (asker (s.1, s.2 + e + 1)).Allows v (x i) b T) :
      (bitSize (x i) + u i + b + 2) ^ s.2 < T := (Nat.pow_lt_pow_right (by omega) (by omega)).trans_le (long allows)
  have prompt :
      (asker (s.1, s.2 + e + 1)).Prompt v (x i) L fun b y => (t i).Asked (AllowedAnswers.add ⊤ (ans i b)) (.inr y) :=
    fun bd b T le allows 𝒪 r hr keeps => halted_of_cost_lt hr (((talks.timed b _ (fun _ earlier =>
      (keeps.keepsTo le (allowed b)).mono (log_base_suffix earlier)) rfl).cost T 0 𝒪 r hr fun _ => id).trans_lt
        (time allows))
  refine ⟨⟨⟨fun m => ?_, fun b T => prompt _ b T fun _ _ => le_rfl, s.1.classical_oracleWith _⟩,
    fun 𝒪 T r hr ⟨b, kept⟩ => unlabel_labeled (t i) ▸
      talks.begun b T 0 𝒪 r hr (kept.keepsTo (fun _ _ => le_rfl) (allowed b)), prompt⟩,
    fun calls quiet coinless p good one rare K speaks => ?_⟩
  · exact unlabel_labeled (t i) ▸ talks.executes _ m fun _ some =>
      (not_forall_not.1 some).imp fun b keeps => keeps.keepsTo (fun _ _ => le_rfl) (allowed b)
  obtain ⟨N, -, few⟩ := fast.events
  have tame : (t i).Tame fun b => AllowedAnswers.add ⊤ (ans i b) :=
    ⟨iSup_coins (ans i) ▸ calls, .of_forall fun b => ne_top_of_le_ne_top (ENNReal.natCast_ne_top _) (few (i, b))⟩
  let wins {m} (r : RunOutcome (oracleAndCoin (64 * 1)) m) := (quiet → r.side.log = []) ∧ ∃ y, good y ∧ Says r.out y
  suffices 1 ≤ (⨆ T, K.law.prob (m := T) s.1.oracle [(wordsOf (x i)).length] T (wordsOf (x i)) wins) +
      .ofReal (1 - p) by
    obtain neg | pos := le_total p 0
    · exact (ENNReal.ofReal_of_nonpos neg).trans_le zero_le
    · refine ENNReal.le_of_add_le_add_right ENNReal.ofReal_ne_top (le_trans (le_of_eq ?_) this)
      rw [← ENNReal.ofReal_add pos (sub_nonneg.2 one), add_sub_cancel, ENNReal.ofReal_one]
  refine ge_of_tendsto'
    (by simpa only [add_zero] using (tendsto_long speaks (mono i) tame (none i) allowed).const_add _) fun b => ?_
  obtain ⟨T, allows⟩ : ∃ T, (asker (s.1, s.2 + e + 1)).Allows v (x i) (b + 1) T := ⟨_, Nat.le_ceil _⟩
  have possible := keepsTo_cutAt (b := b) speaks allowed fun y => mono i (Nat.zero_le _) y _ (none i y)
  have mean := talks.mean (b + 1) _ possible
  rw [unlabel_labeled] at mean
  have fits y out : bitSize y < T :=
    (short (b + 1) y out).trans_le ((Nat.pow_le_pow_right (by omega) (by omega)).trans (long allows))
  have cases (r : RunOutcome (oracleAndCoin (64 * 1)) T) :
      (1 : ℝ≥0∞) ≤ (if Long b r.side then 0 else if wins r then 1 else 0) +
      (if Long b r.side then 0 else if wins r then 0 else 1) + if Long b r.side then 1 else 0 := by
    split_ifs <;> simp
  refine ((talks.timed (b + 1) _ possible rfl).ends _ T T (fun _ => id) (time allows)).ge.trans
    ((OracleLaw.mean_mono cases).trans
    (OracleLaw.mean_add_le.trans (add_le_add (OracleLaw.mean_add_le.trans (add_le_add ?win ?lose)) ?long)))
  case long => exact mean _ T T _ fun _ _ _ _ => le_rfl
  case win =>
    refine (OracleLaw.mean_le_of_chance (on := (¬Long b ·)) (fun tr short => (chance_cutAt fun _ _ e long =>
      short (e.symm ▸ long.cons _ :)).le) fun r long => ite_eq_left (not_not.1 long)).trans
        (le_iSup_of_le T (OracleLaw.mean_mono fun r => ?_))
    split_ifs <;> simp
  case lose =>
    let lost (y : γ i) (tr : Transcript (oracleAndCoin 64)) : ℝ≥0∞ := if (quiet → tr.log = []) ∧ good y then 0 else 1
    refine (mean (fun y tr => if Long b tr then 0 else lost y tr) T T _ fun r y out spelt => ?_).trans
      ((wp_cutAt lost).trans ((wp_chat speaks coinless fun y tr silent => ?_).trans rare))
    · have won (h : (quiet → r.side.log = []) ∧ good y) : wins r := ⟨h.1, y, h.2, spelt.says (fits y out)⟩
      by_cases fine : (quiet → r.side.log = []) ∧ good y
      · simp [won fine]
      · simp only [lost, ite_eq_right fine]
        split_ifs <;> simp
    · by_cases fine : good y <;> simp [lost, fine, eq_true silent]

/-- The bits of the output spell no other object. -/
private theorem eq_of_agrees {β : Type} [Enc β] [Enc.Injective β] {m : ℕ} {r : BitVec m} {y y' : β}
    (agrees : Machine.Agrees (true :: bitsOf y) r) (spelt : Says r y') : y' = y := by
  obtain short | long := lt_or_ge (bitSize y) m
  · exact spelt.unique (agrees.says short)
  have inside : (true :: bitsOf y').length ≤ m := spelt.length_le.trans_eq List.length_ofFn
  have within : (true :: bitsOf y').length ≤ (true :: bitsOf y).length := inside.trans (long.trans (Nat.le_succ _))
  refine eq_of_marked_prefix (List.prefix_iff_getElem.2 ⟨within, fun j hj => ?_⟩) List.prefix_rfl
  rw [spelt.getElem hj, List.getElem_ofFn, ← List.getD_eq_getElem _ false]
  exact agrees j (hj.trans_le inside) (hj.trans_le within)

open Classical in
/-- Closing of a text that need not end. It is fast for the answers in `ans i b`, in `b` and a number `u i`; the program
is told neither. In time polynomial in `b`, the program has halted with an output and a list of queries that `win`,
unless the text loses or gets no answer of at most `b` bits. At no time is it more likely than a loss of the text that
the program has halted and every output that may begin with the bits that are read loses. -/
theorem exists_stopper [∀ i, Enc.Injective (γ i)] {t : ∀ i, Alg (Ask (I i) (O i)) (γ i)}
    {ans : ∀ i, ℕ → AllowedAnswers (askSig (I i) (O i))}
    (fast : Brisk (untoldCtx (fun p : ι × ℕ => u p.1 + p.2) fun p => x p.1)
      (fun p => AllowedAnswers.add ⊤ (ans p.1 p.2)) fun p => t p.1)
    (read : PolyDec ((untoldCtx (fun p : ι × ℕ => u p.1 + p.2) fun p => x p.1).all fun p => I p.1)
      fun p => O p.1.1 p.2.1) (none : ∀ i b y, ans i b y none) :
    ∃ᵈ s : Source × ℕ, ∀ i (L : OracleClass (I i) (O i)), AllowedAsk (ans i) (t i) L →
      ∀ K : AnswerLaw (64 * 1), AnswersByLetters K L → ∀ win : γ i → List (I i) → Prop,
        (∀ b T, (bitSize (x i) + u i + b + 4) ^ s.2 ≤ T →
          1 ≤ (K.law.prob (m := T) s.1.oracle [(wordsOf (x i)).length] T (wordsOf (x i)) fun r =>
            ∃ y l, win y l ∧ Says r.out y ∧ queriesMade r.side.base.log = l.map bitsOf) +
            (t i).wp (shortFn L b) 0 (fun y l => if win y l then 0 else 1) []) ∧
        ∀ m T, (K.law.prob (m := m) s.1.oracle [(wordsOf (x i)).length] T (wordsOf (x i)) fun r =>
          ∀ y, (∀ y', Says r.out y' → y' = y) → ¬∃ l, queriesMade r.side.base.log = l.map bitsOf ∧ win y l) ≤
            (t i).wp (askedFn L) 0 (fun y l => if win y l then 0 else 1) [] := by
  obtain ⟨s, e, H⟩ := exists_talks fast read
  refine ⟨(s.1, s.2 + e + 1), fun i L allowed K speaks win => ?_⟩
  obtain ⟨talks, short⟩ := H i
  have possible b := keepsTo_cutAt (b := b) speaks allowed (none i _)
  have mean b := talks.mean _ _ (possible b)
  simp only [unlabel_labeled] at mean
  have same b tr (brief : ¬Long b tr) : (cutAt (O i) K b).law.chance tr = K.law.chance tr :=
    chance_cutAt fun _ _ e long => brief (e.symm ▸ long.cons _ :)
  let won y (tr : Transcript (oracleAndCoin 64)) := ∃ l, queriesMade tr.base.log = l.map bitsOf ∧ win y l
  refine ⟨fun b T long => ?_, fun m T => mean_le_of_short fun b => ?_⟩
  swap
  · refine (OracleLaw.mean_le_of_chance (on := (¬Long b ·)) (fun tr brief => (same b tr brief).ge)
      fun r long => ite_eq_left (not_not.1 long)).trans
        ((mean b (fun y tr => if Long b tr then 0 else if won y tr then 0 else 1) T m _ fun r y _ spelt => ?_).trans
          ((wp_cutAt _).trans (wp_chat_asked speaks fun y tr l now => ?_)))
    · split_ifs with _ bad fine
      exacts [le_rfl, (bad y (fun _ => eq_of_agrees spelt) fine).elim, le_rfl, le_rfl, zero_le]
    · split_ifs with fine good good
      exacts [le_rfl, zero_le, (fine ⟨l, now.2, good⟩).elim, le_rfl]
  have fits y out : bitSize y < T :=
    (short (b + 1 + 1) y out).trans_le ((Nat.pow_le_pow_right (by omega) (by omega)).trans long)
  let wins (r : RunOutcome (oracleAndCoin (64 * 1)) T) :=
    ∃ y l, win y l ∧ Says r.out y ∧ queriesMade r.side.base.log = l.map bitsOf
  have cases r : (1 : ℝ≥0∞) ≤ (if Long (b + 1) r.side then 0 else if wins r then 1 else 0) +
      if ¬Long (b + 1) r.side ∧ wins r then 0 else 1 := by
    by_cases Long (b + 1) r.side <;> by_cases wins r <;> simp [*]
  refine ((talks.timed _ _ (possible (b + 1)) rfl).ends _ T T (fun _ => id)
    ((Nat.pow_lt_pow_right (by omega) (show s.2 < s.2 + e + 1 by omega)).trans_le long)).ge.trans
      ((OracleLaw.mean_mono cases).trans (OracleLaw.mean_add_le.trans (add_le_add ?win ?lose)))
  case win =>
    refine (OracleLaw.mean_le_of_chance (on := (¬Long (b + 1) ·)) (fun tr brief => (same _ tr brief).le)
      fun r long => ite_eq_left (not_not.1 long)).trans (OracleLaw.mean_mono fun r => ?_)
    split_ifs <;> simp
  case lose =>
    refine (mean (b + 1) (fun y tr => if ¬Long (b + 1) tr ∧ won y tr then 0 else 1) T T _
      fun r y out spelt => ?_).trans (wp_chat_cutAt speaks (fun y tr => ?_) fun y tr l now => ?_)
    · split_ifs with fine lost good
      exacts [le_rfl, zero_le, good.2.elim fun l ⟨asked, good'⟩ =>
        (fine ⟨good.1, y, l, good', spelt.says (fits y out), asked⟩).elim, le_rfl]
    · dsimp only
      split <;> simp
    · split_ifs with fine good good
      exacts [le_rfl, zero_le, (fine ⟨now.1, l, now.2.2, good⟩).elim, le_rfl]

omit [∀ i, Enc.Injective (I i)] in
/-- Closing of a Las Vegas text whose steps are fast for the answers in `ans i b`, in `b` and a number `u i b`; the
program is told neither. An event of the text takes polynomial time: on average, and between two calls. -/
theorem exists_gambler {u : ι → ℕ → ℕ}
    {t : ∀ i, Alg (Ask (I i) (O i)) (γ i)} {ans : ∀ i, ℕ → AllowedAnswers (askSig (I i) (O i))}
    (fast : Feas (untoldCtx (fun p : ι × ℕ => u p.1 p.2 + p.2) fun p => x p.1)
      (fun p => AllowedAnswers.add ⊤ (ans p.1 p.2))
      fun p => t p.1)
    (read : PolyDec ((untoldCtx (fun p : ι × ℕ => u p.1 p.2 + p.2) fun p => x p.1).all fun p => I p.1)
      fun p => O p.1.1 p.2.1) :
    ∃ᵈ s : Source × ℕ, ∀ i (L : OracleClass (I i) (O i)), AllowedAsk (ans i) (t i) L →
      ByLetters s.1.oracle (x i) L (t i) ∧
      BegunByLetters s.1.oracle (x i) L (t i) ∧ ∀ bd b,
        (∀ y, (t i).Asked (AllowedAnswers.add ⊤ (ans i b)) (.inr y) → bd y ≤ b) →
        (asker s).Gambles (bitSize (x i) + u i b + b + 2) (x i) L bd (AllowedAnswers.add ⊤ (ans i b)) (t i) := by
  let Γ := untoldCtx (fun p : ι × ℕ => u p.1 p.2 + p.2) fun p => x p.1
  have longest : PBd Γ (·.2) := pbd_untold.of_le fun _ => Nat.le_add_left ..
  obtain ⟨Z, hZ, asks⟩ := fast.asks
  obtain ⟨e, bound⟩ := (((PBd.const 2).mul (((PBd.const 2).mul hZ).add longest)).add (.const 5)).exists_le
  let kept i b := letters (fun y => (t i).Asked (AllowedAnswers.add ⊤ (ans i b)) (.inr y)) (ans i b) b
  have text : Feas Γ (fun p => kept p.1 p.2) fun p => (t p.1).subst labeledChat := feas_labeledChat fast longest read
  obtain ⟨s, plays⟩ := exists_playing (d := 0) text (fun _ _ _ _ => trivial)
    (label := fun _ => label) PolyDec.bool.option (fun _ => leafCount_letter) (.const 0) fun i => labels_labeled (t i)
  refine ⟨(s.1, s.2 + e), fun i L allowed => ⟨fun m => ?_, fun 𝒪 T r hr ⟨b, kept⟩ => ?_, fun bd b short => ?_⟩⟩
  · exact unlabel_labeled (t i) ▸ (plays i).1.executes _ m fun _ some =>
      (not_forall_not.1 some).imp fun b keeps => keeps.keepsTo (fun _ _ => le_rfl) (allowed b)
  · exact unlabel_labeled (t i) ▸ (plays i).1.begun b T 0 𝒪 r hr (kept.keepsTo (fun _ _ => le_rfl) (allowed b))
  let c := 2 * (2 * Z (i, b) + b) + 3
  have small y (asked : (t i).Asked (AllowedAnswers.add ⊤ (ans i b)) (.inr y)) : 2 * (bitSize y + b) + 3 ≤ c := by
    have length : bitSize y ≤ 2 * leafCount y := length_bitsOf_le y
    have size : leafCount y ≤ Z (i, b) := le_trans (by simp [InterfaceCode.q]) (asks (i, b) _ asked)
    omega
  have power : c + 2 ≤ (bitSize (x i) + u i b + b + 2) ^ e := (bound (i, b)).trans (Nat.pow_le_pow_left (by
    have := leafCount_le_length_bitsOf (x i)
    change u i b + b + leafCount (x i) + 2 ≤ (bitsOf (x i)).length + u i b + b + 2
    omega) e)
  refine ⟨fun N finite events K speaks kept => ?_, fun T m 𝒪 r hr kept cnt R some spaced => ?_,
    fun T m 𝒪 r hr kept => ?_⟩
  · refine ((plays i).1.vegas b K (fun tr possible => (kept tr possible).keepsTo short (allowed b)) (c * N)
      (by finiteness) fun z => ?_).mono ?_
    · rw [unlabel_labeled, ← mul_assoc]
      refine (price_chat speaks kept (by omega) fun y asked => ⟨by have := small y asked; have := short y asked; omega,
        fun μ mem o possible brief => allowed b y asked μ mem o possible fun a ha => (brief a ha).trans
          (short y asked)⟩).trans (mul_le_mul_right events _)
    · have factor : c * N + 1 ≤ (N + 1) * (c + 2 : ℕ) := by
        push_cast
        rw [add_mul, one_mul, mul_comm N]
        exact add_le_add (mul_le_mul_left le_self_add _) (le_add_left one_le_two)
      refine (mul_le_mul_left (factor.trans (mul_le_mul_right (Nat.cast_le.2 power) _)) _).trans_eq ?_
      simp only [asker]
      push_cast
      ring
  · let counted : labelSig.Query → Prop := Sum.elim (· ≠ 0) ⊤
    refine ((plays i).1.paced b T m 𝒪 r hr (kept.keepsTo short (allowed b)) counted ((R + 1) * (c + 1))
      (fun _ => id) fun τ => ?_).trans ?_
    · have more : τ ≤ (c + 1) * τ := le_mul_of_one_le_left' le_add_self
      refine (wp_subst ..).trans_le ((wp_mono_fn (Fn.good_paying.price _) more fun q asked f => ?_).trans
        ((spaced ((c + 1) * τ)).trans ?_))
      · refine (wp_refund_le (sure_labeledChat q fun _ e => e ▸ asked) (events_labeledChat (c := c) (by omega) q
          fun y e => ⟨e ▸ asked, small y (e ▸ asked)⟩) (fun pays => calls_labeledChat q
            (fun n e => some n (e ▸ pays)) fun _ => trivial) ?_ f).trans
          (add_le_add_left (mul_le_mul_left le_self_add _) _)
        push_cast
        rw [mul_assoc, add_mul (R : ℝ≥0∞), one_mul, add_comm]
        exact add_le_add_right (mul_le_mul_left le_self_add _) _
      · push_cast
        rw [mul_assoc]
        exact mul_le_mul_left le_self_add _
    · rw [show (asker (s.1, s.2 + e)).timeExponent = e + s.2 from Nat.add_comm .., pow_add, ← mul_assoc,
        mul_assoc _ (R + 1)]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (le_trans (by nlinarith) (Nat.mul_le_mul_left _ power)))
  · refine ((plays i).1.housed b T m 𝒪 r hr (kept.keepsTo short (allowed b))).trans ?_
    rw [show (asker (s.1, s.2 + e)).timeExponent = e + s.2 from Nat.add_comm .., pow_add]
    exact Nat.mul_le_mul_right _ ((Nat.le_add_left ..).trans power)

/-- The same for a deterministic text, with bounds for the answers that depend on the query. -/
theorem exists_promptConverser {t : ∀ i, Alg (askSig (I i) (O i)) (γ i)}
    {ans : ∀ i, ℕ → AllowedAnswers (askSig (I i) (O i))}
    (fast : Brisk (untoldCtx (fun p : ι × ℕ => u p.1 + p.2) fun p => x p.1) (fun p => ans p.1 p.2) fun p => t p.1)
    (read : PolyDec ((untoldCtx (fun p : ι × ℕ => u p.1 + p.2) fun p => x p.1).all fun p => I p.1)
      fun p => O p.1.1 p.2.1) (mono : ∀ i, Monotone (ans i)) (none : ∀ i y, ans i 0 y none) :
    ∃ᵈ s : Source × ℕ, ∀ i (v : ℝ) (L : OracleClass (I i) (O i)), u i + 1 ≤ v → Allowed (ans i) (t i) L →
      ((asker s).Converses v (x i) L (t i) ∧ BegunByLetters s.1.oracle (x i) L (t i).inr ∧
        (asker s).Prompt v (x i) L fun b => (t i).Asked (ans i b)) ∧
        ((t i).wp ((Laws.on (⨆ b, ans i b)).fn 1) 0 0 ≠ ⊤ → ∀ p good, p ≤ 1 →
          (t i).prob L (¬good ·) ≤ .ofReal (1 - p) → (asker s).FindsWithEvery (x i) L p good) := by
  refine (exists_chatting (t := fun i => (t i).inr) (.inr fast) read mono none).imp fun s closes i v L large allowed =>
    (closes i v L large allowed.inr).imp (.imp_right (.imp_right fun prompt => prompt.mono fun _ _ => Asked.of_inr))
      fun finds calls p good one rare K speaks => ?_
  have coinless : (t i).inr.Asks (S := Ask (I i) (O i)) ⊤ (·.isRight) :=
    .subst (ans := ⊤) (ok := ⊤) (fun _ _ _ => trivial) (fun _ _ => trivial) fun _ _ => .ask rfl
  simpa only [true_imp_iff] using
    finds ((wp_inr _).trans_ne calls) True (fun _ => coinless) p good one (prob_inr.trans_le rare) K speaks

/-- The conversation and the output alone. -/
theorem exists_converser {t : ∀ i, Alg (askSig (I i) (O i)) (γ i)} {ans : ∀ i, ℕ → AllowedAnswers (askSig (I i) (O i))}
    (fast : Brisk (untoldCtx (fun p : ι × ℕ => u p.1 + p.2) fun p => x p.1) (fun p => ans p.1 p.2) fun p => t p.1)
    (read : PolyDec ((untoldCtx (fun p : ι × ℕ => u p.1 + p.2) fun p => x p.1).all fun p => I p.1)
      fun p => O p.1.1 p.2.1) (mono : ∀ i, Monotone (ans i)) (none : ∀ i y, ans i 0 y none) :
    ∃ᵈ s : Source × ℕ, ∀ i (v : ℝ) (L : OracleClass (I i) (O i)), u i + 1 ≤ v → Allowed (ans i) (t i) L →
      (asker s).Converses v (x i) L (t i) ∧ ((t i).wp ((Laws.on (⨆ b, ans i b)).fn 1) 0 0 ≠ ⊤ → ∀ p good, p ≤ 1 →
        (t i).prob L (¬good ·) ≤ .ofReal (1 - p) → (asker s).FindsWithEvery (x i) L p good) :=
  (exists_promptConverser fast read mono none).imp fun _ closes i v L large allowed =>
    (closes i v L large allowed).imp_left And.left

/-! ## A function as the oracle; long answers -/

namespace Letter

section
variable {I : Type} {O : I → Type} [Enc I] [∀ x, Enc (O x)] {F : ∀ y, O y}

variable (F) in
/-- The answers of the oracle for `F`. -/
def replies : AllowedAnswers labelSig := AllowedAnswers.add (S := coinSig) (S' := askSig _ _) ⊤ fun y o =>
  o = some (y.query.elim ((read y.label.1).bind fun x => (bitsOf (F x))[y.label.2.length]?) fun _ => none)

private theorem Replied.keepsTo {log} (h : Replied F log) : KeepsTo (replies F) label log := by
  rintro _ x o l last (_ | @⟨e, _, log, _, first, earlier⟩)
  have fits (y : Option Bool) : (bitsOf y).length ≤ 64 := by obtain _ | _ | _ := y <;> decide
  refine (first.2 _).2 ⟨?_, leafCount_letter _⟩
  rw [h e log last, reply, first.1.2, bit_word, desk_eq earlier]
  cases x <;> exact holds_word (fits _)

private theorem replied_of_chance {tr : Transcript (oracleAndCoin 64)}
    (possible : (AnswerLaw.law fun e q => .pure (reply F e.base.log q)).chance tr ≠ 0) : Replied F tr.base.log := by
  induction tr with
  | nil => exact fun _ _ last => by simp [Transcript.base, Transcript.log] at last
  | cons e tr ih =>
    have earlier := ih (left_ne_zero_of_mul possible)
    obtain ⟨_ | _ | ⟨⟨⟩⟩, q, a⟩ := e
    · exact earlier
    intro e log last
    obtain same | before := List.suffix_cons_iff.1 (log_cons .. ▸ last :)
    · obtain ⟨rfl, rfl⟩ := List.cons.inj same
      exact (PMF.mem_support_pure_iff ..).1 (right_ne_zero_of_mul possible)
    · exact earlier e log before

private theorem asks_labeled (x : I) : (labeled (O := O) x).Asks ⊤ (·.isRight) :=
  .bind (.forEach (fun _ _ => True) trivial (fun _ _ _ _ _ _ _ _ => trivial) fun _ _ _ _ _ _ =>
    .bind (.ask rfl) fun _ _ => .pure) fun _ _ =>
      .loop ⊤ trivial (fun _ _ _ _ => trivial) fun _ _ => .bind (.ask rfl) fun _ _ => .pure

variable [Enc.Injective I]

/-- The call that fetches the bit after `l` of the answer to `x`. -/
private theorem yields_fetch (x : I) (l : List Bool) : Yields (replies F) (·.isRight) (fun _ => 0)
    (query ⟨(bitsOf x, l), none⟩ : Alg labelSig _) (some (bitsOf (F x))[l.length]?) 0 :=
  .ask (S := labelSig) rfl fun _ => by simp [replies, AllowedAnswers.add, read_bitsOf]

private theorem yields_labeled [∀ x, Enc.Injective (O x)] (x : I) :
    Yields (replies F) (·.isRight) (fun _ => 0) (labeled x) (some (F x)) 0 := by
  have fetched (l rest) (e : bitsOf (F x) = l ++ rest) :
      Yields (replies F) (·.isRight) (fun _ => 0) (.loop (fetchRound x) l) (some (F x)) 0 := by
    induction rest generalizing l with
    | nil =>
      obtain rfl : bitsOf (F x) = l := by simpa using e
      exact .stop (((yields_fetch x _).map _).congr (by simp [read_bitsOf]))
    | cons b rest ih => exact .more (((yields_fetch x l).map _).congr (by simp [e])) (ih (l ++ [b]) (by simp [e]))
  have sent := Yields.forEach (ans := replies F) (ok := (·.isRight)) (w := fun _ => 0) (l := bitsOf x) (s := ())
    (f := fun b _ => (query ⟨([], []), some b⟩).bind fun _ => .pure ()) (g := fun _ _ => ()) (d := fun _ _ => 0)
    fun _ b _ _ => (Yields.ask (S := labelSig) (q := .inr ⟨([], []), some b⟩) (ok := (·.isRight)) rfl
      fun _ => .rfl).map fun _ => ()
  exact .first (sent.weightless fun _ _ => rfl) (fetched [] _ rfl)

end

/-- An exchange with the oracle for `F` takes time linear in the length of the answer. -/
theorem steady_labeled {Γ : Ctx} {V : Γ.ι → List BinaryTree} {T : Γ.ι → ℕ} {M : Γ.ι → ℕ∞} {I : Γ.ι → Type}
    {O : ∀ i, I i → Type} [∀ i, Enc (I i)] [∀ i, Enc.Injective (I i)] [∀ i x, Enc (O i x)]
    [∀ i x, Enc.Injective (O i x)] {F : ∀ i y, O i y} {x : ∀ i, I i} (hx : Poly Γ x)
    (time : Fit Γ (fun i => T i) fun i => leafCount (F i (x i))) (room : Fit Γ M fun i => leafCount (F i (x i))) :
    Steady Γ V T M (fun i => replies (F i)) (fun _ q => q.isRight) (fun _ _ => 0) (fun i => labeled (x i))
      (fun i => some (F i (x i))) fun _ => 0 := by
  have short {β} {t : Alg labelSig β} {ans : AllowedAnswers labelSig} : t.Asks ans SigBig.Small := by
    rintro (_ | _) - <;> exact ⟨rfl, fun _ => rfl⟩
  let bits i := bitsOf (F i (x i))
  let round i (l : Hid (List Bool)) : Alg labelSig ((Hid (List Bool) × List Bool) ⊕ Unit) :=
    (query ⟨(bitsOf (x i), l.val), none⟩).bind fun o =>
      .pure (o.join.elim (.inr ()) fun b => .inl (⟨l.val ++ [b]⟩, [b]))
  let J i (l : Hid (List Bool)) (o : List Bool) := o = l.val ∧ o <+: bits i
  have next i l r (out : (round i l).Out (replies (F i)) r) :
      r = (bits i)[l.val.length]?.elim (.inr ()) fun b => .inl (⟨l.val ++ [b]⟩, [b]) :=
    ((yields_fetch (x i) l.val).map _).sure r out
  have more i l o y (now : J i l o) (out : (round i l).Out (replies (F i)) (.inl y)) :
      J i y.1 (o ++ y.2) ∧ (bits i).length + 1 - y.1.val.length + 0 < (bits i).length + 1 - l.val.length := by
    obtain ⟨rfl, rest, e⟩ := now
    have value := next i l _ out
    cases rest <;> simp only [← e] at value <;> simp at value
    subst value
    exact ⟨⟨rfl, by simp [← e]⟩, by simp [← e]; omega⟩
  have fetch : Paced Γ V T M (fun i => replies (F i)) fun i => emit (round i) ⟨[]⟩ := by
    refine .emit J (fun _ _ => 0) (fun i l => (bits i).length + 1 - l.val.length) (.small .hid)
      (fun _ => ⟨rfl, List.nil_prefix⟩) more (fun i l o now => ?_) (.feas ?_ fun _ => short) time.bitSize.succ
      (.of_fit (Fit.list (l := bits) Small.all_bool room.bitSize fun _ => ⟨le_rfl, fun _ _ => trivial⟩) ?_)
    · have := now.1 ▸ now.2.length_le
      omega
    · refine .bind (.ask ((PolyT.const _).cons (Poly.none (α := fun _ => Bool))) small_letter) (.pure ?_)
      exact .option_elim (by poly) (.inr .unit) (.inl (Poly.hid.mk (Poly.var.cons .nil)))
    · exact fun _ _ ⟨_, now⟩ => leafCount_le_of_sublist now.2.sublist
  have whole i : (emit (round i) ⟨[]⟩).Sure (replies (F i)) (·.1 = bits i) := by
    refine .loop (fun p => J i p.1 p.2) ⟨rfl, List.nil_prefix⟩ ?_
    rintro ⟨l, o⟩ now _ ⟨_ | _, out, rfl⟩
    · exact (more i l o _ now out).1
    · have value := next i l _ out
      cases e : (bits i)[l.val.length]? <;> rw [e] at value <;> cases value
      exact now.2.eq_of_length_le (now.1 ▸ List.getElem?_eq_none_iff.1 e)
  have answer := fetch.map (f := fun i p => (read p.1 : Option (O i (x i))))
    ((fetch.var.fst.of_prefix fun p => ⟨[], (List.append_nil _).trans (whole _ _ p.2.2).symm⟩).some.congr
      fun p => ((congrArg read (whole _ _ p.2.2)).trans (read_bitsOf _)).symm)
  have rounds : Paced Γ V T M (fun i => replies (F i)) fun i => .loop (fetchRound (O := O i) (x i)) [] := by
    refine answer.same fun i => (Same.loop (s := (⟨[]⟩, [])) (fun p : Hid (List Bool) × List Bool => p.1.val)
      (fun p : List Bool × Unit => read p.1) fun p reached => ?_).symm
    have now : J i p.1 p.2 := reached.inv (I := fun p => J i p.1 p.2) ⟨rfl, List.nil_prefix⟩ <| by
      rintro ⟨l, o⟩ _ now ⟨_ | _, out, ⟨⟩⟩
      exact (more i l o _ now out).1
    refine (Same.refl.bind fun o _ => ?_).trans (Same.assoc.trans Same.assoc).symm
    cases o.join
    exacts [now.1 ▸ fun _ _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ => rfl]
  refine ⟨.bindFeas (.forEach (fun _ _ _ => True) (fun _ => trivial) (fun _ _ _ _ _ _ _ _ _ => trivial) .unit hx.bitsOf
    .unit ?_) (fun _ => short) rounds.weaken, fun i => yields_labeled (x i)⟩
  exact .bind (.ask ((PolyT.const _).cons Poly.var.fst.some) small_letter) (.pure .unit)

end Letter

omit [∀ i, Enc.Injective (I i)] [∀ i x, Dec (O i x)] [∀ i x, Enc.Injective (O i x)] in
/-- Closing of a deterministic text on long data, with the oracle for `F`; the answers may be long. The input is
short. -/
theorem exists_asksInBits {F : ∀ i y, O i y} {t : ∀ i, Alg (askSig (I i) (O i)) (γ i)} {f : ∀ i, γ i} {sz T : ι → ℕ}
    (h : Steady ((bare sz).ext α fun i a => a = x i) (fun _ => []) (fun p => T p.1) (fun p => T p.1)
      (fun p => replies (F p.1)) (fun _ q => q.isRight) (fun _ _ => 0) (fun p => (t p.1).subst labeled)
      (fun p => f p.1) fun _ => 0) (hx : PBd (bare sz) fun i => leafCount (x i)) :
    ∃ᵈ (s : Tape.Source) (c : ℕ), ∀ i,
      AsksInBits (F i) s.oracle (x i) (t i) ((T i + 1) * (sz i + 2) ^ c : ℕ) (· = f i) := by
  have quiet i : ((t i).subst labeled).Asks ⊤ fun q : labelSig.Query => q.isRight :=
    .subst_asked (ans := ⊤) (fun _ _ _ _ => trivial) fun y _ => asks_labeled y
  have chats i : (t i).inr.subst labeledChat = (t i).subst labeled := subst_subst ..
  have plain i : ((t i).subst labeled).subst unlabel = (t i).subst exchange :=
    (chats i ▸ unlabel_labeled (t i).inr :).trans (subst_subst ..)
  obtain ⟨s, c, talks⟩ := exists_talksIn (label := fun _ => label) (ans := fun i => replies (F i))
    (t := fun i => (t i).subst labeled) h.paced hx (fun _ _ _ => trivial)
    PolyDec.bool.option (.of_le (.const 8) (by
      rintro ⟨p, _ | q, asked⟩ o -
      · exact absurd ((h.yields p).asks _ asked) nofun
      · exact leafCount_heard o))
    (fun _ => leafCount_letter) fun i => chats i ▸ labels_labeled (t i).inr
  refine ⟨s, c + 1, fun i => ⟨fun m => ?_, bitSize (f i) + 1, fun N late => ?_⟩⟩
  · exact plain i ▸ (talks i).executes _ m fun _ fair => (not_not.1 fair).keepsTo
  let K : AnswerLaw (64 * 1) := fun e q => .pure (reply (F i) e.base.log q)
  have possible tr (pos : K.law.chance tr ≠ 0) := (replied_of_chance pos).keepsTo
  have ends := ((talks i).timed _ possible).ends K N (bitSize (f i) + 1) (fun _ => id) (by
    refine lt_of_lt_of_le ?_ (Nat.cast_le.1 late)
    exact Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_right (by omega) c.lt_succ_self) (T i).succ_pos)
  let wins (r : RunOutcome (oracleAndCoin (64 * 1)) (bitSize (f i) + 1)) :=
    r.side.log = [] ∧ ∃ y, y = f i ∧ Says r.out y
  classical
  have lose := (talks i).sure (quiet i) K possible N _ (fun r => if wins r then 0 else 1) fun r y out spelt silent =>
    have value := (h.yields ⟨i, _, rfl⟩).sure y out
    ite_eq_left ⟨silent, y, value, spelt.says (value ▸ Nat.lt_succ_self _)⟩
  have either (r) : (1 : ℝ≥0∞) ≤ (if wins r then 1 else 0) + if wins r then 0 else 1 := by split_ifs <;> simp
  refine Tape.prob_le_one.antisymm (ends.ge.trans ((OracleLaw.mean_mono either).trans
    (OracleLaw.mean_add_le.trans_eq ?_)))
  rw [lose, add_zero, OracleLaw.prob]
  congr!

theorem AsksInBits.imp {I α γ : Type} {O : I → Type} [Enc I] [∀ x, Enc (O x)] [Enc α] [Enc γ] {F : ∀ y, O y} {P}
    {x : α} {t : Alg (askSig I O) γ} {T T' : ℝ} {good good' : γ → Prop} (h : AsksInBits F P x t T good)
    (hT : T ≤ T') (hg : ∀ y, good y → good' y) : AsksInBits F P x t T' good' :=
  ⟨h.executes, h.halts.imp fun _ halts N late => Tape.prob_eq_one_of_imp (halts N (hT.trans late))
    fun _ ⟨silent, y, hy, out⟩ => ⟨silent, y, hg y hy, out⟩⟩

end QL.Common
