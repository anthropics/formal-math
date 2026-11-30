/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Tie.Guest.Clerk
public import QL.Given.Interp.Counted
import QL.Close.Letters.Close
import QL.Run.Texts.Mimic
import QL.Run.Texts.Hosted
import QL.Close.Short.ToPoly
import QL.Given.Programs.Clock
public import QL.Close.Letters.Exist

/-! # A program whose queries and answers travel bit by bit is run in polynomial time -/

public section

namespace QL.Common.Letter

open Alg Crypto ProgramTable Machine

/-! ## A host that counts the calls -/

section
variable {S S' : Interface} {σ β : Type} {ans : AllowedAnswers S'} (g : Host S S' σ)

/-- The host `g` for a given number of calls. -/
private def counting : Host S S' (σ × ℕ) := fun q s => tick.bind fun _ =>
  if s.2 = 0 then .pure none else (g q s.1).bind fun o => .pure (o.map fun r => (r.1, r.2, s.2 - 1))

/-- The output of a text with the host `g`. -/
private def outcome (t : Alg S (Option β)) (s : σ) : Alg S' (Option β) :=
  (t.hosted g s).bind fun o => .pure (o.bind Prod.fst)

private theorem lags_tick {α : Type} {u t : Alg S' α} (h : Lags ans u t) : Lags ans (tick.bind fun _ => u) t :=
  ⟨.trans (fun _ _ _ _ _ _ => (wp_tick_apply ..).trans (zero_add _)) h.mimics,
    fun E x f hE => (h.more E x f hE).trans (le_add_self.trans (le_wp_tick (f := fun _ => u.wp E x f)))⟩

/-- The count does not matter if it is large enough for the call `q` and for those that follow. -/
private theorem lags_call {n : ℕ} {α : Type} (q : S.Query) (f : S.Answer q → α) {k : α → Alg S (Option β)}
    (rest : ∀ a s, ∀ j ≥ n, Lags ans (outcome (counting g) (k a) (s, j)) (outcome g (k a) s)) (s) (j) (le : n + 1 ≤ j) :
    Lags ans (outcome (counting g) (((ask q).bind fun a => .pure (some (f a))).andThen k) (s, j))
      (outcome g (((ask q).bind fun a => .pure (some (f a))).andThen k) s) := by
  let next (o : Option (S.Answer q × σ)) := o.elim (.pure none) fun r => outcome g (k (f r.1)) r.2
  have both : Lags ans
      ((g q s).bind fun o => o.elim (.pure none) fun r => outcome (counting g) (k (f r.1)) (r.2, j - 1))
      ((g q s).bind next) := .bind (by rintro (_ | r) -; exacts [.refl, rest _ _ _ (by omega)])
  have unfolded : Same ans (outcome g (((ask q).bind fun a => .pure (some (f a))).andThen k) s) ((g q s).bind next) :=
    (Same.assoc.trans Same.assoc).trans (Same.refl.bind (by rintro (_ | r) - <;> exact fun _ _ _ _ _ _ _ => rfl))
  refine .same ⟨(lags_tick both).mimics.trans (unfolded 0).symm, fun E x f hE =>
    (unfolded.wp hE x f).trans_le ((lags_tick both).more E x f hE)⟩ ?_
  refine (Same.assoc.trans (Same.assoc.trans Same.assoc)).trans (Same.refl.bind fun _ _ => ?_)
  rw [ite_eq_right (by omega)]
  exact Same.assoc.trans (Same.refl.bind (by rintro (_ | r) - <;> exact fun _ _ _ _ _ _ _ => rfl))

end

/-- A run of at most `N` steps makes at most `N + 1` calls. -/
private theorem lags_forTotal {S : Interface} {σ : Type} {ans : AllowedAnswers S} (g : Host timedSig S σ)
    (m P ps input N s) :
    Lags ans (outcome (counting g) (forTotal (ar := oracleAndCoin (64 * 1)) pass m P ps input N) (s, N + 1))
      (outcome g (forTotal (ar := oracleAndCoin (64 * 1)) pass m P ps input N) s) := by
  rw [forTotal]
  split
  · exact Lags.refl.same fun _ _ _ _ _ _ _ => rfl
  refine carryOn_induction (N := N)
    (M := fun n t => ∀ s, ∀ j ≥ n, Lags ans (outcome (counting g) t (s, j)) (outcome g t s))
    (fun _ _ _ _ _ => Lags.refl.same fun _ _ _ _ _ _ _ => rfl) (fun n v t rest s j le => ?_) ?_ _ (Nat.sub_le ..) _
      s _ le_rfl
  · have noted :
        Lags ans ((note v).bind fun _ => outcome (counting g) t (s, j)) ((note v).bind fun _ => outcome g t s) :=
      .bind fun _ _ => rest s j (by omega)
    exact ⟨fun ω _ E f m hE => noted.mimics ω _ E f m hE, fun E x f hE => noted.more E x f hE⟩
  · rintro n (_ | _ | ⟨⟨⟩⟩) q left - k rest
    exacts [lags_call g _ _ rest, lags_call g _ id rest]

/-- The calls are those for random bits and those of `s`. -/
theorem asks_served {I α : Type} {O : I → Type} [Enc I] [∀ x, Enc (O x)] [Enc α] {S : Interface} [Coins S]
    {ans : AllowedAnswers S} {s : ∀ x, ℕ → Alg S (Option (O x × ℕ))} {ok m P N} {x : α}
    (coin : ∀ n, (tosses n).Asks ans ok) (query : ∀ y left, (s y left).Asks ans ok) :
    (served s m P x N).Asks ans ok := by
  refine (asks_hosted (ans := ⊤) (I := ⊤) (fun _ _ _ _ _ _ _ _ => ⟨trivial, trivial⟩) trivial ?_).bind fun _ _ => .pure
  rintro (n | ⟨q, left⟩) ⟨sent, rest⟩ - -
  · exact (coin n).bind fun _ _ => .pure
  rw [clerk]
  cases bit q
  swap
  · exact .pure
  refine .bind ?_ (by rintro (_ | _) - <;> exact .pure)
  cases rest
  swap
  · exact .pure
  dsimp only [Option.elim]
  cases (read sent : Option I)
  exacts [.pure, (query _ _).bind (by rintro (_ | _) - <;> exact .pure)]

/-! ## Time -/

variable {I : Type} {O : I → Type} [Enc I] [Dec I] [∀ x, Enc (O x)] {S : Interface} [InterfaceCode S] [Coins S]
  {Γ : Ctx} {ans : Γ.ι → AllowedAnswers S} {s : Γ.ι → ∀ x, ℕ → Alg S (Option (O x × ℕ))} {N B : Γ.ι → ℕ}

/-- An answer takes no more steps than are left. -/
private abbrev timely : AllowedAnswers timedSig := AllowedAnswers.add (S := coinSig) ⊤ fun q a => a.2 ≤ q.2

/-- The calls of a run of at most `N` steps. -/
private abbrev Due (N : ℕ) : timedSig.Query → Prop := Sum.elim (· = 64) (·.2 ≤ N)

/-- A call sends one bit at most, and the answers have at most `B` bits. -/
private abbrev Tidy (N B : ℕ) (p : Tray × ℕ) : Prop := p.1.1.length + p.2 ≤ N + 1 ∧ ∀ l ∈ p.1.2, l.length ≤ B

private theorem asks_pass {N : ℕ} (m P ps input) :
    (forTotal (ar := oracleAndCoin (64 * 1)) pass m P ps input N).Asks timely (Due N) := by
  refine asks_forTotal ?_ P ps input
  rintro (_ | _ | ⟨⟨⟩⟩) q left le
  exacts [.bind (.ask rfl) fun _ _ => .pure, .bind (.ask le) fun _ _ => .pure]

private theorem poly_bit {Δ : Ctx} {q : Δ.ι → BitVec (64 * 1)} (hq : Poly Δ q) : Poly Δ fun i => bit (q i) := by
  classical
  have holds (b : Bool) : Poly Δ fun i => Holds (q i) (some b) :=
    ((Poly.const (bitsOf (some b))).eq ((Poly.const _).list_take (poly_bitList (.un_const _) hq))).congr_iff fun _ =>
      List.prefix_iff_eq_take.symm
  exact .ite' (holds true) (.const _) (.ite' (holds false) (.const _) (.const _))

omit [Dec I] [InterfaceCode S] in
private theorem sure_clerk {ans : AllowedAnswers S} {s : ∀ x, ℕ → Alg S (Option (O x × ℕ))} {N B : ℕ}
    (short : ∀ x, ∀ left ≤ N, bitSize x ≤ N + 1 → (s x left).Sure ans (∀ y ∈ ·, y.2 ≤ left ∧ bitSize y.1 ≤ B))
    (q p) (due : Due N q) (tidy : Tidy N B p) :
    (counting (clerk s) q p).Sure ans fun o => ∀ r, o = some r → timely q r.1 ∧ Tidy N B r.2 := by
  obtain ⟨⟨sent, rest⟩, j⟩ := p
  rintro _ ⟨_, -, out⟩ r rfl
  split at out
  · cases out
  obtain ⟨_ | a, out, ⟨⟩⟩ := out
  have fewer : sent.length + (j - 1) + 1 ≤ N + 1 := by
    have := tidy.1
    dsimp only at *
    omega
  obtain n | ⟨q, left⟩ := q
  · obtain ⟨_, -, ⟨⟩⟩ := out
    exact ⟨trivial, Nat.le_of_succ_le fewer, tidy.2⟩
  rw [clerk] at out
  rcases sending : bit q with _ | b <;> rw [sending] at out
  swap
  · obtain rfl := Option.some.inj out
    exact ⟨Nat.zero_le _, by simpa [Nat.add_right_comm] using fewer, nofun⟩
  obtain ⟨_ | ⟨l, taken⟩, found, ⟨⟩⟩ := out
  have answer : taken ≤ left ∧ l.length ≤ B := by
    obtain _ | l := rest
    · rcases spelt : (read sent : Option I) with _ | x <;> rw [spelt] at found
      · cases found
      obtain ⟨_ | y, found, ⟨⟩⟩ := found
      exact short x left due (by rw [bitSize, bitsOf_of_read spelt]; omega) _ found y rfl
    · cases found
      exact ⟨Nat.zero_le _, tidy.2 _ rfl⟩
  refine ⟨answer.1, ?_⟩
  obtain _ | ⟨_, l⟩ := l
  · exact ⟨by simp; omega, nofun⟩
  · exact ⟨Nat.le_of_succ_le fewer, by rintro _ ⟨⟩; exact Nat.le_of_succ_le answer.2⟩

variable (hI : PolyDec Γ fun _ => I) (coin : Brisk (Γ.all fun _ => UnaryNumber) (fun p => ans p.1) fun p =>
  tosses p.2.1.n) (hs : Brisk (Γ.ext (fun _ => I × ℕ) fun i p => p.2 ≤ N i) (fun p => ans p.1) fun p =>
    s p.1 p.2.1.1 p.2.1.2)
include hI hs

/-- A word for the oracle sends a bit or fetches one. -/
private theorem brisk_word {Δ : Ctx} {φ : Δ.ι → Γ.ι} (le : Δ.Le Γ φ) {q : Δ.ι → BitVec (64 * 1) × ℕ} {tray : Δ.ι → Tray}
    (hq : Poly Δ q) (htray : Poly Δ tray) (due : ∀ p, (q p).2 ≤ N (φ p)) :
    Brisk Δ (fun p => ans (φ p)) fun p => clerk (s (φ p)) (.inr (q p)) (tray p) := by
  let solve p (x : I) : Alg S (Option (List Bool × ℕ)) :=
    (s (φ p) x (q p).2).andThen fun y => .pure (some (bitsOf y.1, y.2))
  have solved {R} : Brisk (Δ.ext (fun _ => I) R) (fun p => ans (φ p.1)) fun p => solve p.1 p.2.1 :=
    .andThen (hs.le (Ctx.Le.cut (Δ := Δ.ext (fun _ => I) R) le.ext (Poly.var.mk hq.snd.weaken) fun p => due p.1))
      (.pure (.some (.mk Poly.var.fst.bitsOf Poly.var.snd)))
  have fresh : Brisk Δ (fun p => ans (φ p)) fun p => (read (tray p).1).elim (.pure none) (solve p) :=
    .option_elim (poly_read (hI.le le.under) htray.fst) (.pure .none) solved
  let answer p := (tray p).2.elim ((read (tray p).1).elim (.pure none) (solve p)) fun l => .pure (some (l, 0))
  have answered : Brisk Δ (fun p => ans (φ p)) answer :=
    .option_elim htray.snd fresh.weakenSub (.pure (.some (.mk .var (.const 0))))
  have handed {R} : Poly (Δ.ext (fun _ => List Bool × ℕ) R) fun p =>
      (p.2.1.1.casesOn ([], none) fun _ l => ((tray p.1).1, some l) : Tray) :=
    (Poly.ite' (Poly.var.fst.eq .nil) (.const ([], none)) (htray.fst.weaken.mk (.some Poly.var.fst.list_tail))).congr
      fun p => by cases p.2.1.1 <;> rfl
  let fetch p : Alg S (Option ((BitVec (64 * 1) × ℕ) × Tray)) := (answer p).andThen fun r =>
    .pure (some ((word _ (bitsOf r.1.head?), r.2), r.1.casesOn ([], none) fun _ l => ((tray p).1, some l)))
  have fetched : Brisk Δ (fun p => ans (φ p)) fetch := answered.andThen
    (.pure (.some (.mk (.mk (poly_word (.un_const _) Poly.var.fst.list_head?.bitsOf) Poly.var.snd) handed)))
  exact .option_elim (t := fetch) (poly_bit hq.fst) fetched.weakenSub
    (.pure (.some (.mk (.const _) (.mk (htray.fst.weaken.list_append (.cons .var .nil)) .none))))

include coin

private theorem brisk_clerk :
    Brisk ((Γ.ext (fun _ => Tray × ℕ) fun i => Tidy (N i) (B i)).query (fun _ => timedSig) fun p => Due (N p.1))
      (fun p => ans p.1.1) fun p => counting (clerk (s p.1.1)) p.2.1 p.1.2.1 := by
  let Δ := Γ.ext (fun _ => Tray × ℕ) fun i => Tidy (N i) (B i)
  let Θ := Δ.query (fun _ => timedSig) fun p => Due (N p.1)
  have answered : Brisk Θ (fun p => ans p.1.1) fun p => clerk (s p.1.1) p.2.1 p.1.2.1.1 := by
    refine .query_cases (Γ := Δ) (S := fun _ => coinSig) (T := fun _ => S) (ans := fun p => ans p.1)
      (P := fun p => Due (N p.1)) (h := fun (p : Δ.ι) q => clerk (s p.1) q p.2.1.1) ?_ ?_
    · let Ξ := Δ.query (fun _ => coinSig) fun p n => Due (N p.1) (.inl n)
      have outer : Ξ.Le Δ (·.1) := @Ctx.Le.ext _ _ _ (fun _ => ⟨InterfaceCode.q (S := coinSig)⟩) _ _ .refl
      have count : PolyU Ξ fun p => p.2.1 := @Poly.var _ _ (fun _ => ⟨InterfaceCode.q (S := coinSig)⟩) _
      have tossed : Brisk Ξ (fun p => ans p.1.1) fun p => tosses p.2.1 :=
        coin.le ((outer.trans Ctx.Le.refl.ext).cut count fun _ => trivial)
      exact tossed.bind (.pure (.some (.mk .var (Poly.var.fst.le outer).weaken)))
    · exact brisk_word hI hs Ctx.Le.refl.ext.ext .var Poly.var.weaken.fst fun p => p.2.2
  have state : Poly Θ fun p => p.1.2.1 := Poly.var.weaken
  let answer (p : Θ.ι) := (clerk (s p.1.1) p.2.1 p.1.2.1.1).bind fun o =>
    .pure (o.map fun r => (r.1, r.2, p.1.2.1.2 - 1))
  have counted : Brisk Θ (fun p => ans p.1.1) answer := answered.bind (.pure (Poly.var.option_map
    (Poly.var.fst.mk (Poly.var.snd.mk (state.snd.weaken.weaken.nat_sub (.const 1))))))
  have checked : Brisk Θ (fun p => ans p.1.1) fun p => if p.1.2.1.2 = 0 then .pure none else answer p :=
    .ite state.snd.nat_eq_zero (.pure .none) counted.weakenSub
  exact Feas.tick.bind checked.weaken

/-- The program is interpreted; the bits of a query are at most as many as the steps. -/
theorem brisk_served {α : Γ.ι → Type} [∀ i, Enc (α i)] {x : ∀ i, α i} {m : Γ.ι → ℕ}
    {P : Prog (Adjoin (Adjoin Empty)) Empty} (hP : P.Classical) (hx : Poly Γ x) (hm : PolyU Γ m) (hN : PolyU Γ N)
    (within : ∀ i y left, (s i y left).Sure (ans i) (∀ a ∈ ·, a.2 ≤ left)) :
    Brisk Γ ans fun i => served (s i) (m i) P (x i) (N i) := by
  have more : PolyU Γ fun i => N i + 1 := hN.un_add (.un_const 1)
  have words := hx.wordsOf
  have run : Brisk Γ (fun _ => timely) fun i =>
      forTotal (ar := oracleAndCoin (64 * 1)) pass (m i) P [(wordsOf (x i)).length] (wordsOf (x i)) (N i) := by
    refine brisk_forTotal (W := fun _ => 64 * 1) hP (words.list_length.cons (.const _))
      ((words.un_length.bd.add (.const 1)).of_le fun _ => by simp) words hm hN (.un_const _) ?_ ?_
    · exact .bind (.ask (PolyT.const _) ((Small.pi (.fin (.un_const 64)) .all_bool).mono fun _ _ _ _ => trivial))
        (.pure (.some (.mk (.bv_ofFnLE (.un_const 64) (by poly)) (.const 0))))
    · exact .bind (.ask ((PolyT.const _).cons Poly.var)
        (((Small.bitVec (.const _)).prod (.nat_le Poly.var.snd)).mono fun _ _ le => ⟨trivial, le⟩)) (.pure (.some .var))
  obtain ⟨_, size, short⟩ := hs.small
  have fitting : Small Γ (fun _ => I × ℕ) fun i p => bitSize p.1 ≤ N i + 1 ∧ p.2 ≤ N i :=
    ((Small.of_le more.bd fun _ y le => (leafCount_le_length_bitsOf y).trans le).prod (.nat_le hN.toPoly))
  obtain ⟨b, size, le⟩ := (size.le (Ctx.Le.refl.ext.cut .var fun p => p.2.2.2)).of_ext fitting
  have answers i y left (due : left ≤ N i) (fits : bitSize y ≤ N i + 1) :
      (s i y left).Sure (ans i) (∀ a ∈ ·, a.2 ≤ left ∧ bitSize a.1 ≤ 2 * b i) := by
    rintro _ out a rfl
    have bits : bitSize a.1 + 1 = 2 * leafCount a.1 := length_bitsOf _
    have whole : 1 + 1 + (leafCount a.1 + leafCount a.2) ≤ b i :=
      (short ⟨i, (y, left), due⟩ _ out).trans (le i (y, left) ⟨fits, due⟩)
    exact ⟨within i y left _ out a rfl, by omega⟩
  have serves i q p due := sure_clerk (answers i) q p due
  have tidy : Small Γ (fun _ => Tray × ℕ) fun i => Tidy (N i) (2 * b i) :=
    (((Small.all_bool.list more.bd).prod (Small.all_bool.list ((PBd.const 2).mul size)).option).prod
      (.nat_le more.toPoly)).mono fun _ _ h => ⟨⟨⟨le_of_add_le_left h.1, fun _ _ => trivial⟩,
        fun l e => ⟨h.2 l e, fun _ _ => trivial⟩⟩, le_of_add_le_right h.1⟩
  have host := brisk_clerk (B := fun i => 2 * b i) hI coin hs
  obtain ⟨_, calls, asked⟩ := run.asks
  have served := host.le
    (Δ := (Γ.query (fun _ => timedSig) fun i => (forTotal (ar := oracleAndCoin (64 * 1)) pass (m i) P
      [(wordsOf (x i)).length] (wordsOf (x i)) (N i)).Asked timely).ext (fun _ => Tray × ℕ)
        fun p => Tidy (N p.1) (2 * b p.1))
    ((Ctx.Le.refl.ext.ext.cut .var fun p => p.2.2).cut Poly.var.weaken fun p => asks_pass _ _ _ _ _ p.1.2.2)
  obtain ⟨_, cost, events⟩ := served.events
  obtain ⟨_, cost, anyState⟩ := cost.of_ext tidy.weaken
  obtain ⟨_, cost, anyCall⟩ := cost.of_ext ⟨_, calls, asked⟩
  obtain ⟨_, room, small⟩ := tidy
  refine ((run.hosted (I := fun i => Tidy (N i) (2 * b i)) (fun i q p o => serves i q p (asks_pass _ _ _ _ _ o))
    (fun i => ⟨by simp, by simp⟩)
    ((Poly.const ([], none)).mk more.toPoly) room (fun i q p o kept => ?_) served.feas (fun _ _ _ => trivial) cost
    fun i q p o kept => ?_).bind (.pure (.option_bind .var (.fst .var)))).lags fun i => lags_forTotal ..
  · exact (serves i q p (asks_pass _ _ _ _ _ o) kept).mono fun _ h r e => le_add_left (small i _ (h r e).2)
  · exact (events ⟨⟨i, q, o⟩, p, kept⟩).trans (Nat.cast_le.2 ((anyState ⟨i, q, o⟩ p kept).trans (anyCall i q o)))

end QL.Common.Letter
