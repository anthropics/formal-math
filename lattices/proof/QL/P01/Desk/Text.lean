/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Machine.Runs.Terminating
public import QL.Close.Letters.Exist
public import QLStatement.Base.Tie.Guest.Desk
public import QL.Host.Stacks.Port
import QL.Run.Long.Stack.Moves.Trees
import QL.Data.Basic.Prefix
public import QL.Text.Alg.Loops.Tab

/-! # A program on letters, some of whose messages are answered by another one: the texts of the host

The host collects the bits that `G` sends. When the first bit is fetched, the message is exchanged with the oracle, or
`B` is run on it; then the answer is handed out bit by bit. -/

public section

open scoped ENNReal

namespace QL.Machine.Desk

open QL.BinaryTree Crypto Tape Alg Common Common.Letter

/-- The coin and the oracle. -/
abbrev Names : Type := Adjoin (Adjoin Empty)

/-- The words of the result of the second program, for a message of `c` bits. -/
abbrev room (e c : ℕ) : ℕ := (c + 2) ^ e + 2

/-! ## A power in unary -/

section Texts
variable {Γ : Ctx} {L : Γ.ι → St} {u v l : Γ.ι → List Bool} {r : Γ.ι → List Sym}

/-- Each bit on the stack `5` is replaced by the word on the stack `7`. -/
private theorem times (e : ∀ i, L i 7 = (u i).map some ++ [none] ++ r i) :
    Move Γ (fun i => (L i).put 5 ((v i).map some ++ [none]))
      (fun i => (L i).put 5 (((v i).flatMap fun _ => u i).map some ++ [none]))
      (fun i => (v i).length * ((u i).length + 1)) fun _ => () := by
  let lay i (rest done : List Bool) := ((L i).put 8 (laid done ++ [none])).put 5 (rest.map some ++ [none])
  let I i (x : Hid (List Bool × List Bool)) := x.val.2 ++ (x.val.1.flatMap fun _ => u i) = (v i).flatMap fun _ => u i
  have copies : Move Γ (fun i => lay i (v i) []) (fun i => (L i).put 8 (laid ((v i).flatMap fun _ => u i) ++ [none]))
      (fun i => (v i).length * ((u i).length + 1)) fun _ => () := by
    refine .loop (x₀ := fun i => ⟨(v i, [])⟩) I (fun i x => lay i x.val.1 x.val.2)
      (fun i x => x.val.1.casesOn ((L i).put 8 (laid x.val.2 ++ [none])) fun _ w => lay i w (x.val.2 ++ u i))
      (fun i x => x.val.1.casesOn (.inr ()) fun _ w => .inl ⟨(w, x.val.2 ++ u i)⟩) (fun i x => x.val.1.casesOn 0
        fun _ _ => (u i).length) (fun i x => x.val.1.length * ((u i).length + 1)) .hid (fun _ => ⟨rfl, rfl, le_rfl⟩)
      .hid (.popSplit (Γ := Γ.ext _ I) (L := fun p => (L p.1).put 8 (laid p.2.1.val.2 ++ [none])) 5 (·.2.1.val.1)
        (by decide) (.finish (.const (enc (.inr () : Hid (List Bool × List Bool) ⊕ Unit))) ?_ ?_)
        (.seq (.copy (Γ := (Γ.ext _ I).ext (fun _ => Bool) _) 7 8 6 (fun p => u p.1.1)
          (r := fun p => r p.1.1) (fun p => by simp [e]) (.of_le .refl ?_))
          (.finish (.const (enc (.inl ⟨([], [])⟩ : Hid (List Bool × List Bool) ⊕ Unit))) ?_ ?_))) ?_ ?_
    iterate 2
      rintro ⟨⟨_, ⟨_ | _, _⟩, _⟩, ⟨⟩⟩
      rfl
    iterate 2
      rintro ⟨⟨_, ⟨_ | _, _⟩, _⟩, _, ⟨⟩⟩
      rfl
    · rintro ⟨⟨_, ⟨_ | _, _⟩, _⟩, _, ⟨⟩⟩
      ext k : 1
      by_cases k = 5 <;> by_cases k = 8 <;> simp_all [lay, laid_append]
    · rintro i ⟨_ | _, _⟩ _ h ⟨⟩
      exact ⟨by simpa [I] using h, rfl, by simp [add_mul]; omega⟩
    · rintro i ⟨_ | _, _⟩ _ h ⟨⟩
      exact ⟨rfl, by rw [← show _ = List.flatMap _ (v i) from h]; simp, zero_le⟩
  refine .seq (.mark 8) (.seq (.starts copies fun i => ?_) (.ends (.turn 8 5
    (fun i => ((v i).flatMap fun _ => u i).reverse) (r := fun i => L i 8) (fun _ => by simp [laid])
    (.of_le .refl fun i => by simp [Nat.mul_le_mul_left])) fun _ => by rw [St.set_put]; simp [laid]))
  exact St.put_comm (by decide)

/-- A word of `|u|^n` bits. -/
private def power (u : List Bool) : ℕ → List Bool
  | 0 => [false]
  | n + 1 => (power u n).flatMap fun _ => u

private theorem length_power (u : List Bool) (n : ℕ) : (power u n).length = u.length ^ n := by
  induction n <;> simp [power, pow_succ, *]

/-- The exponent is taken from the stack `0`, the base lies on the stack `7`, the power goes to the stack `5`. -/
private theorem raise (e : ∀ i, L i 7 = (u i).map some ++ [none] ++ r i) (two : ∀ i, 2 ≤ (u i).length) :
    Move Γ (fun i => (L i).put 0 ((l i).map some ++ [none]))
      (fun i => (L i).put 5 ((power (u i) (l i).length).map some ++ [none])) (fun i => (u i).length ^ (l i).length)
      fun _ => () := by
  let now i (n : ℕ) := (L i).put 5 ((power (u i) n).map some ++ [none])
  let I i (x : Hid (List Bool × ℕ)) := x.val.1.length + x.val.2 = (l i).length
  have pos i n : 1 ≤ (u i).length ^ n := Nat.one_le_pow _ _ (by have := two i; omega)
  have grows i {m n} (le : m ≤ n) : (u i).length ^ m ≤ (u i).length ^ n := Nat.pow_le_pow_right
      (by have := two i; omega) le
  refine .seq (.mark 5) (.seq (.push 5 (.const (some false))) (.fit (.loop (x₀ := fun i => ⟨(l i, 0)⟩) I
    (fun i x => (now i x.val.2).put 0 (x.val.1.map some ++ [none]))
    (fun i x => x.val.1.casesOn (now i x.val.2) fun _ w => (now i (x.val.2 + 1)).put 0 (w.map some ++ [none]))
    (fun i x => x.val.1.casesOn (.inr ()) fun _ w => .inl ⟨(w, x.val.2 + 1)⟩)
    (fun i x => x.val.1.casesOn 0 fun _ _ => (u i).length ^ (x.val.2 + 1))
    (fun i x => 4 * (u i).length ^ (l i).length - 3 * (u i).length ^ x.val.2) .hid
    (fun i => ⟨rfl, ?_, Nat.sub_le ..⟩) .hid (.popSplit (Γ := Γ.ext _ I) (L := fun p => now p.1 p.2.1.val.2) 0
      (·.2.1.val.1) (by decide) (.finish (.const (enc (.inr () : Hid (List Bool × ℕ) ⊕ Unit))) ?_ ?_)
      (.seq (.fit (.starts (times (Γ := (Γ.ext _ I).ext (fun _ => Bool) _)
        (L := fun p => (L p.1.1).put 0 (p.1.2.1.val.1.tail.map some ++ [none]))
        (u := fun p => u p.1.1) (v := fun p => power (u p.1.1) p.1.2.1.val.2) (r := fun p => r p.1.1)
        fun p => by simp [e]) fun _ => St.put_comm (by decide)) ((Fit.refl.mul (.const 2)).of_le ?_))
        (.finish (.const (enc (.inl ⟨([], 0)⟩ : Hid (List Bool × ℕ) ⊕ Unit))) ?_ ?_))) ?_ ?_)
    (Fit.refl.mul (.const 4))))
  · simpa [now, power] using St.put_comm (by decide)
  iterate 2
    rintro ⟨⟨_, ⟨_ | _, _⟩, _⟩, ⟨⟩⟩
    rfl
  · rintro ⟨⟨i, ⟨_ | _, n⟩, _⟩, _, ⟨⟩⟩
    have := two i
    simp only [length_power, pow_succ]
    nlinarith [pos i n]
  · rintro ⟨⟨_, ⟨_ | _, _⟩, _⟩, _, ⟨⟩⟩
    rfl
  · rintro ⟨⟨_, ⟨_ | _, _⟩, _⟩, _, ⟨⟩⟩
    exact St.put_comm (by decide)
  · rintro i ⟨_ | _, n⟩ _ h ⟨⟩
    simp only [I, List.length_cons] at h ⊢
    have := grows i (show n + 1 ≤ (l i).length by omega)
    have := Nat.mul_le_mul_left ((u i).length ^ n) (two i)
    have := pos i n
    refine ⟨by omega, trivial, ?_⟩
    rw [pow_succ] at *
    omega
  · rintro i ⟨_ | _, n⟩ _ h ⟨⟩
    exact ⟨rfl, by rw [← show _ = (l i).length from h]; simp [now], zero_le⟩

/-! ## The desk -/

/-- The stacks: the port, the bits that have been sent and those that are to be handed out, each above what is no longer
needed, and `x` above the exponent. -/
@[expose] def desk (e : ℕ) (sent l : List Bool) (x : List Sym) (j : List Sym × List Sym) : St :=
  Tape.tab [[none], [], laid sent ++ none :: j.1, l.map some ++ none :: j.2, x ++ (.replicate e (some false) ++ [none])]

/-- The stacks hold the tray. -/
@[expose] def lay (e : ℕ) (tray : Tray) (j : List Sym × List Sym) : St :=
  desk e tray.1 (tray.2.getD []) [some tray.2.isSome] j

/-- The letter that the bits spell. -/
@[expose] def heard (a : List Bool) : Option Bool := (readUp 32 a : Option (Option Bool)).join

theorem heard_bitList (a : BitVec 64) : heard (bitList a) = Letter.bit a := join_readUp a

/-- A letter is exchanged with the oracle. -/
noncomputable abbrev letter (c : Option Bool) : Alg (rawSig Bool) Sym :=
  shortCall false (false, 1, bitList (wordOf c)) heard

/-- The result of the second program spells a tree. -/
abbrev spelt : AllowedAnswers (rawSig Bool) := rawAns fun g a => g = true → ∃ v : BinaryTree, true :: v.prefixCode <+: a

/-- The message is passed on, and the answer is fetched. -/
@[expose] noncomputable def exchange (s : List Bool) : Alg (rawSig Bool) (Hid (List Bool)) :=
  (loop (sendOne letter) ⟨s⟩).bind fun _ => (loop (fetchOne letter) ⟨[]⟩).bind fun l => charge l.val.length l

open Classical in
/-- The string of the tree that `a` spells. -/
@[expose] noncomputable def spelling (a : List Bool) : List Bool :=
  if h : ∃ v : BinaryTree, true :: v.prefixCode <+: a then h.choose.prefixCode else []

theorem spelling_eq {v : BinaryTree} {a} (h : true :: v.prefixCode <+: a) : spelling a = v.prefixCode := by
  have found : ∃ v : BinaryTree, true :: v.prefixCode <+: a := ⟨v, h⟩
  obtain ⟨_, e⟩ := found.choose_spec
  obtain ⟨_, rfl⟩ := h
  rw [spelling, dite_eq_left found, (parse_prefixCode_append ..).symm.trans
    ((congrArg parse (List.tail_eq_of_cons_eq e :)).trans (parse_prefixCode_append ..))]

/-- The second program is run on the message, with `n` words for its result. -/
@[expose] noncomputable def consult (n : ℕ) (s : List Bool) : Alg (rawSig Bool) (Hid (List Bool)) :=
  after (n + s.length) <| (ask (rawQ true (true, n, s))).bind fun a : List Bool => charge n ⟨spelling a⟩

/-- The address of the message decides who answers it. -/
@[expose] noncomputable def obtain (e : ℕ) (sent : List Bool) : Alg (rawSig Bool) (Hid (List Bool)) :=
  after sent.length (bif sent.tail.headD false then consult (room e sent.length) (sent.drop 4) else exchange
      (sent.drop 2))

/-- The first letter of `l` is handed out. -/
@[expose] noncomputable def handing (e : ℕ) (sent l : List Bool) (j : List Sym × List Sym) : List Bool × St :=
  (bitList (wordOf l.head?), lay e (.after sent l) (l.casesOn (laid sent ++ none :: j.1, j.2) fun _ _ => j))

/-- The bit `b` is filed, and `l` is dropped. -/
@[expose] noncomputable def filing (e : ℕ) (sent l : List Bool) (j : List Sym × List Sym) (b : Bool) : List Bool × St :=
  (bitList (wordOf none), lay e (sent ++ [b], none) (j.1, l.map some ++ none :: j.2))

/-- The letter is answered. -/
@[expose] noncomputable def answer (e : ℕ) (tray : Tray) (j : List Sym × List Sym) :
    Option Bool → Alg (rawSig Bool) (Hid (List Bool × St))
  | none => bif tray.2.isSome then charge 0 ⟨handing e tray.1 (tray.2.getD []) j⟩ else
      (obtain e tray.1).bind fun l => charge 0 ⟨handing e tray.1 l.val (j.1, none :: j.2)⟩
  | some b => charge 0 ⟨filing e tray.1 (tray.2.getD []) j b⟩

/-- A message has the address of the oracle or of the second program. -/
@[expose] def Addressed (sent : List Bool) : Prop :=
  (∃ s, sent = true :: false :: s) ∨ ∃ s, sent = true :: true :: false :: false :: s

variable {e : Γ.ι → ℕ} {sent : Γ.ι → List Bool} {x : Γ.ι → List Sym} {j : Γ.ι → List Sym × List Sym}

private theorem poly_word {c : Γ.ι → Option Bool} (hc : Poly Γ c) : Poly Γ fun i => bitList (wordOf (c i)) :=
  (Poly.list_take_un (.un_const 64) ((Poly.val_prefixCode (t := fun i => enc (c i)) hc).list_append
    (.const (.replicate 64 false)))).congr fun i => by
    rw [bitList_word, bitsOf_eq, List.takeD_eq_take_append]

private theorem poly_heard (hl : Poly Γ l) : Poly Γ fun i => heard (l i) := by
  have := Poly.readUp (α := fun _ => Option Bool) PolyDec.bool.option (.un_const 32) hl
  poly [heard]

private theorem speaks : Speaks letter spelt := fun _ _ _ low hc =>
  inFrame_short low (.const false) (.un_const 1) (poly_word hc) (fun _ _ h => h.1.le) (poly_heard .var)

private theorem shallow : Shallow Γ (fun _ => ⊤) fun i => desk (e i) (sent i) (l i) (x i) (j i) :=
  .tab (n := fun i => 1 + (sent i).length + (l i).length + (x i).length + (j i).1.length + (j i).2.length + e i) fit_top
    fun _ => by simp; omega

/-- The short word `l` is the output. -/
private theorem say (hl : Poly Γ l) : Move Γ L (fun i => (l i, L i).leaves) (fun _ => 0) fun _ => () :=
  .seq (.mark 1) (.ends (.pushAll 1 (hl.list_map (f := fun _ => some) (.some .var)).list_reverse) fun _ => by simp)

private theorem move_handing : Move Γ (fun i => desk (e i) (sent i) (l i) [] (j i))
    (fun i => (handing (e i) (sent i) (l i) (j i)).leaves) (fun _ => 0)
    fun i => Hid.mk (handing (e i) (sent i) (l i) (j i)) := by
  have popped : Move Γ (fun i => desk (e i) (sent i) (l i) [] (j i)) (fun i => (handing (e i) (sent i) (l i) (j i)).2)
      (fun _ => 0) fun i => (l i).head? := by
    refine .starts (.popSplit (L := fun i => (desk (e i) (sent i) [] [] (j i)).set 3 (j i).2) 3 l (by decide)
      (.seq (.mark 3) (.seq (.mark 2) (.seq (.push 4 (.const (some false)))
        (.finish (.const (enc (none : Option Bool))) (fun p => by rw [show l p.1 = [] from p.2]; rfl) ?_))))
      (.seq (.push 4 (.const (some true))) (.finish (Poly.some .var) (fun p => by rw [p.2.2]; rfl) ?_)))
      fun _ => by stacks [desk]
    · rintro ⟨i, h⟩
      simp only [handing, show l i = [] from h]
      stacks [desk, lay]
    · rintro ⟨i, c, h⟩
      obtain ⟨w, h⟩ : ∃ w, l i = c :: w := ⟨_, h⟩
      simp only [handing, h]
      stacks [desk, lay]
  refine .of_enc (b := fun _ => ()) (.bind popped (.ends (say (poly_word .var)) fun p => ?_)) fun _ => rfl
  rw [p.2.2]
  rfl

private theorem inFrame_exchange {s : Γ.ι → List Bool} : InFrame Γ (fun _ => []) (fun _ => ⊤)
    (fun i => (desk (e i) (sent i) [] [] (j i)).put 5 ((s i).map some ++ [none])) (fun _ => spelt)
    (fun i l => desk (e i) (sent i) l.val [] ((j i).1, none :: (j i).2)) fun i => exchange (s i) := by
  have turned {Δ : Ctx} {e : Δ.ι → ℕ} {j : Δ.ι → List Sym × List Sym} {sent l : Δ.ι → List Bool} : Move Δ
      (fun p => ((desk (e p) (sent p) [] [] (j p)).put 6 [none]).put 6 (laid ((l p).flatMap ([·]))))
      (fun p => desk (e p) (sent p) (l p) [] ((j p).1, none :: (j p).2)) (fun p => (l p).length) fun p =>
          Hid.mk (l p) :=
    .of_enc (.ends (.turn 6 3 (fun p => (l p).reverse) (r := fun _ => []) (fun _ => by simp [desk, Tape.tab, laid])
      (.of_le .refl fun _ => by simp)) fun _ => by stacks [desk, laid]) fun _ => rfl
  refine .bind (speaks.send 5 shallow) (.first (.mark 6) ?_)
  exact .andThen (f := fun _ l => l) (speaks.fetch 6 ([·]) (shallow.put 6 fit_top)) turned

/-- The message and the room for the result go to the stack for calls. -/
private theorem posed {s : Γ.ι → List Bool} (short : ∀ i, (sent i).length ≤ (s i).length + 4) :
    Move Γ (fun i => (desk (e i) (sent i) [] [] (j i)).put 5 ((s i).map some ++ [none]))
      (fun i => (desk (e i) (sent i) [] [] (j i)).put 1 (Raw.laid (true, room (e i) (sent i).length, s i)))
      (fun i => room (e i) (sent i).length + (s i).length) fun _ => () := by
  have part {n : Γ.ι → ℕ} (le : ∀ i, n i ≤ 6 * (room (e i) (sent i).length + (s i).length)) :
      Fit Γ (fun i => (room (e i) (sent i).length + (s i).length : ℕ)) n := (Fit.refl.mul (.const 6)).of_le le
  have exponent i : e i ≤ ((sent i).length + 2) ^ e i :=
    (e i).lt_two_pow_self.le.trans (Nat.pow_le_pow_left (Nat.le_add_left ..) _)
  have large i : 3 ≤ room (e i) (sent i).length := Nat.add_le_add_right (Nat.one_le_pow _ _ (by omega)) 2
  let u i := false :: false :: sent i
  let base i := ((desk (e i) (sent i) [] [] (j i)).put 1 (none :: ((s i).map some ++ [none]))).put 7
    ((u i).map some ++ [none])
  refine .seq (.turn 5 6 s (r := fun _ => []) (fun _ => by simp [desk, Tape.tab]) (part fun _ => by omega)) ?_
  refine .seq (.turn 6 1 (fun i => (s i).reverse) (r := fun _ => []) (fun _ => by simp [desk, Tape.tab, laid])
    (part fun _ => by simp; omega)) (.seq (.mark 1) (.seq (.mark 7) ?_))
  refine .seq (.copy 2 7 6 (fun i => (sent i).reverse) (r := fun i => (j i).1) (fun _ => by simp [desk, Tape.tab, laid])
    (part fun i => by have := short i; have := large i; simp; omega)) ?_
  refine .seq (.push 7 (.const (some false))) (.seq (.push 7 (.const (some false))) (.seq (.mark 0) ?_))
  refine .seq (.copy 4 0 6 (fun i => .replicate (e i) false) (r := fun _ => []) (fun _ => by simp [desk, Tape.tab])
    (part fun i => by have := exponent i; simp [room]; omega)) ?_
  refine .seq (.fit (.starts (raise (L := base) (u := u) (l := fun i => .replicate (e i) false) (r := fun _ => [])
    (fun _ => by simp [base, desk, Tape.tab]) fun _ => by simp [u]) fun _ => by stacks [base, u, desk, laid])
    (part fun _ => by simp [u, room, add_assoc]; omega))
        (.seq (.push 5 (.const (some false))) (.seq (.push 5 (.const (some false))) ?_))
  refine .seq (.spread 5 1 (fun _ => .replicate 64 false) (fun i => false :: false :: power (u i) (e i))
    (r := fun _ => []) (fun _ => by simp [base, desk, Tape.tab])
        (part fun _ => by simp [length_power, u, room, add_assoc]; omega)) ?_
  refine .ends (.drop 7 u (r := fun _ => []) (fun _ => by simp [base, desk, Tape.tab])
    (part fun i => by have := short i; have := large i; simp [u]; omega)) fun i => ?_
  rw [Errand.laid_words]
  stacks [base, u, desk, Raw.laid, length_power]

/-- The tree that the result spells is to be handed out. -/
private theorem spelled {v : Γ.ι → BinaryTree} : Move Γ
    (fun i => (desk (e i) (sent i) [] [] (j i)).put 1 (laid (true :: ((v i).prefixCode ++ l i)) ++ [none]))
    (fun i => desk (e i) (sent i) (v i).prefixCode [] ((j i).1, none :: (j i).2))
    (fun i => (v i).prefixCode.length + (l i).length) fun _ => () := by
  refine .seq (.turn 1 5 (fun i => (true :: ((v i).prefixCode ++ l i)).reverse) (r := fun _ => [])
    (fun _ => by simp [desk, Tape.tab, laid]) (Fit.refl.succ.of_le fun _ => by simp; omega)) ?_
  refine .seq (.pop 5 (fun _ => some true) (fun i => (v i).prefixCode.map some ++ ((l i).map some ++ [none]))
    fun _ => by simp [desk, Tape.tab, laid]) (.seq (.mark 6) ?_)
  refine .seq (.tree 5 6 v (fun i => (l i).map some ++ [none]) (fun _ => by simp)
    (Fit.refl.succ.of_le fun i => by have := length_prefixCode (v i); omega)) ?_
  refine .seq (.drop 5 l (r := fun _ => []) (fun _ => by simp) (.of_le .refl fun _ => le_add_self)) ?_
  exact .ends (.turn 6 3 (fun i => (v i).prefixCode.reverse) (r := fun _ => [])
      (fun _ => by simp [desk, Tape.tab, laid])
    (.of_le .refl fun _ => by simp)) fun _ => by stacks [desk, laid]

private theorem inFrame_consult {s : Γ.ι → List Bool} (short : ∀ i, (sent i).length ≤ (s i).length + 4) :
    InFrame Γ (fun _ => []) (fun _ => ⊤) (fun i => (desk (e i) (sent i) [] [] (j i)).put 5 ((s i).map some ++ [none]))
      (fun _ => spelt) (fun i l => desk (e i) (sent i) l.val [] ((j i).1, none :: (j i).2))
      fun i => consult (room (e i) (sent i).length) (s i) := by
  refine .after (posed short) (.andThen (InFrame.ask (q := fun i => rawQ true (true, room (e i) (sent i).length, s i))
    (Poly.const true) ⟨_, .const 1, fun _ _ _ => le_rfl⟩ (shallow.put 1 fit_top)) ?_)
  let Δ := Γ.ext (fun i => (rawSig Bool).Answer (rawQ true (true, room (e i) (sent i).length, s i))) fun i =>
    (ask (rawQ true (true, room (e i) (sent i).length, s i))).Out spelt
  have found (p : Δ.ι) : ∃ v : BinaryTree, true :: v.prefixCode <+: p.2.1 := p.2.2.2 rfl
  choose v spells using found
  choose rest split using spells
  refine .fit (.of_enc (.ends (.starts (spelled (Γ := Δ) (v := v) (l := rest)) fun p => ?_)
    fun p => by rw [spelling_eq ⟨_, split p⟩]) fun _ => rfl) ((Fit.refl.mul (.const 64)).of_le fun p => ?_)
  · exact congrArg (fun a => St.put _ 1 (laid a ++ [none])) (split p)
  · have := (congrArg List.length (split p)).trans p.2.2.1
    simp only [List.length_append, List.length_cons, rawQ] at this
    omega

private theorem inFrame_obtain (addressed : ∀ i, Addressed (sent i)) : InFrame Γ (fun _ => []) (fun _ => ⊤)
    (fun i => desk (e i) (sent i) [] [] (j i)) (fun _ => spelt)
    (fun i l => desk (e i) (sent i) l.val [] ((j i).1, none :: (j i).2)) fun i => obtain (e i) (sent i) := by
  obtain ⟨k, s, rfl⟩ : ∃ (k : Γ.ι → Bool) (s : Γ.ι → List Bool), sent = fun i => true :: k i :: s i :=
    ⟨fun i => (sent i).tail.headD false, fun i => (sent i).drop 2, funext fun i => by
      obtain ⟨_, e⟩ | ⟨_, e⟩ := addressed i <;> simp [e]⟩
  have read : Move Γ (fun i => desk (e i) (true :: k i :: s i) [] [] (j i))
      (fun i => (desk (e i) (true :: k i :: s i) [] [] (j i)).put 5 ((s i).map some ++ [none]))
      (fun i => (true :: k i :: s i).length) fun i => some (k i) :=
    .seq (.mark 5) (.seq (.copy 2 5 6 (fun i => (true :: k i :: s i).reverse) (r := fun i => (j i).1)
      (fun _ => by simp [desk, Tape.tab, laid]) (.of_le .refl fun _ => by simp)) (.bind (.pop 5 (fun _ => some true)
        (fun i => (k i :: s i).map some ++ [none]) fun _ => by simp [desk, Tape.tab, laid])
        (.ends (.pop (Γ := Γ.ext (fun _ => Sym) _) 5 _ (fun p => (s p.1).map some ++ [none]) fun _ => by simp)
          fun _ => by stacks [desk])))
  have skip {Δ : Ctx} {σ : Δ.ι → St} {s s' : Δ.ι → List Bool} (zeros : ∀ p, s p = false :: false :: s' p) :
      Move Δ (fun p => (σ p).put 5 ((s p).map some ++ [none])) (fun p => (σ p).put 5 ((s' p).map some ++ [none]))
        (fun _ => 0) fun _ => () := by
    refine .bind (.pop 5 (fun _ => some false) (fun p => (false :: s' p).map some ++ [none] ++ σ p 5)
      fun p => by simp [zeros p]) (.bind (.pop (Γ := Δ.ext (fun _ => Sym) _) 5 (fun _ => some false)
        (fun p => (s' p.1).map some ++ [none] ++ σ p.1 5) fun _ => by simp) (.ends (.give .unit) fun _ => ?_))
    ext k : 1
    by_cases k = 5 <;> simp [*]
  refine .afterGiven read (.cond_bool ((Poly.var.option_getD (.const false)).congr fun p => by rw [p.2.2]; rfl)
    (.first (skip fun p => ?_) (inFrame_consult fun p => by simp; omega)) inFrame_exchange)
  have one : k p.1.1 = true := p.2
  obtain ⟨_, e⟩ | ⟨_, e⟩ := addressed p.1.1 <;> simp_all

/-- The letter and the state of the tray are read. -/
private theorem move_read {tray : Γ.ι → Tray} (short : ∀ i, (u i).length ≤ 64) :
    Move Γ (fun i => (lay (e i) (tray i) (j i)).put 1 (laid (u i) ++ [none]))
      (fun i => desk (e i) (tray i).1 ((tray i).2.getD []) [] (j i)) (fun _ => 0)
      fun i => (heard (u i), (tray i).2.isSome) := by
  refine .bind (.loadBits 1 (fun i => (u i).reverse) (r := fun _ => []) (fun _ => by simp [lay, desk, Tape.tab, laid])
    ((PBd.const 64).of_le fun _ => by simp [short])) ?_
  refine .bind (.pop (Γ := Γ.ext (fun _ => List Bool) _) 4 (fun p => some (tray p.1).2.isSome)
    (fun p => .replicate (e p.1) (some false) ++ [none]) fun _ => by simp [lay, desk, Tape.tab]) ?_
  refine .ends (.give (((poly_heard Poly.var.weaken.list_reverse).mk (Poly.var.option_getD (.const false))).congr
    fun p => ?_)) fun _ => by stacks [lay, desk]
  rw [p.2.2, p.1.2.2, List.reverse_reverse]
  rfl

private theorem move_filing {b : Γ.ι → Bool} (hb : Poly Γ b) : Move Γ (fun i => desk (e i) (sent i) (l i) [] (j i))
    (fun i => (filing (e i) (sent i) (l i) (j i) (b i)).leaves) (fun _ => 0)
    fun i => Hid.mk (filing (e i) (sent i) (l i) (j i) (b i)) :=
  .of_enc (.seq (.push 2 hb.some) (.seq (.mark 3) (.seq (.ends (.push 4 (.const (some false)))
    fun _ => by stacks [desk, lay, laid]) (say (.const (bitList (word 64 (bitsOf (none : Option Bool)))))))))
    fun _ => rfl

private theorem inFrame_first (addressed : ∀ i, Addressed (sent i)) : InFrame Γ (fun _ => []) (fun _ => ⊤)
    (fun i => desk (e i) (sent i) [] [] (j i)) (fun _ => spelt) (fun _ b => b.val.leaves) fun i =>
      (obtain (e i) (sent i)).bind fun l => charge 0
          (Hid.mk (handing (e i) (sent i) l.val ((j i).1, none :: (j i).2))) :=
  .andThen (inFrame_obtain addressed) move_handing

theorem inFrame_answer {tray : Γ.ι → Tray} (short : ∀ i, (u i).length ≤ 64)
    (addressed : ∀ i, heard (u i) = none → (tray i).2 = none → Addressed (tray i).1) :
    InFrame Γ (fun _ => []) (fun _ => ⊤) (fun i => (lay (e i) (tray i) (j i)).put 1 (laid (u i) ++ [none]))
      (fun _ => spelt) (fun _ b => b.val.leaves) fun i => after 0 (answer (e i) (tray i) (j i) (heard (u i))) := by
  let Δ := Γ.ext (fun _ => Option Bool × Bool) fun i x => x = (heard (u i), (tray i).2.isSome)
  have flag : Poly Δ fun p => (tray p.1).2.isSome := Poly.var.snd.congr fun p => by rw [p.2.2]
  refine .afterGiven (move_read short) (.optionSplit (Γ := Δ) (F := fun p c => answer (e p.1) (tray p.1) (j p.1) c)
    (Poly.var.fst.congr fun p => by rw [p.2.2]) (.cond_bool flag.weakenSub ?_ ?_) ?_)
  · exact .ends move_handing.work fun _ _ o => by rw [out_charge.1 o]
  · have none (p : ((Δ.sub fun p => heard (u p.1) = none).sub fun p => ¬(tray p.1.1).2.isSome = true).ι) :
        (tray p.1.1.1).2 = none := by simpa using p.2
    exact .starts (inFrame_first fun p => addressed _ p.1.2 (none p)) fun p => by rw [none p, Option.getD_none]
  · exact .ends (move_filing .var).work fun _ _ o => by rw [out_charge.1 o]

/-! ## The start and the end -/

/-- The answer of the program that tells the number `n`. -/
abbrev numbered : AllowedAnswers (rawSig ℕ) := rawAns fun n a => true :: bitsOf n <+: a

/-- The number `n` of words of the result is asked for, and the desk is set up. -/
@[expose] noncomputable def opening (e n : ℕ) (ws : List Word) : Alg (rawSig ℕ) (Hid (List Bool × St)) :=
  after 0 <| (shortCall n (true, (ws.length + 2) ^ e, unpack ws) fun a => (Dec.dec (parse a.tail) : ℕ)).bind fun _ =>
    charge 0 ⟨(.replicate 64 false, (lay e ([], none) ([], [])).put 0 (commission (unpack ws) n))⟩

theorem inFrame_opening : InFrame
    (bare fun i : ℕ × ℕ × List Word => i.1 + i.2.1 + i.2.2.length + (i.2.2.length + 2) ^ i.1) (fun _ => []) (fun _ => ⊤)
    (fun i => started i.1 i.2.2) (fun _ => numbered) (fun _ b => b.val.leaves) fun i => opening i.1 i.2.1 i.2.2 := by
  let Γ := bare fun i : ℕ × ℕ × List Word => i.1 + i.2.1 + i.2.2.length + (i.2.2.length + 2) ^ i.1
  have read : Move Γ (fun i => started i.1 i.2.2) (fun _ => Tape.tab []) (fun _ => 0)
      fun i => (List.replicate i.1 false, unpack i.2.2) := by
    refine .bind (.loadBits 1 (fun i : Γ.ι => .replicate i.1 false)
      (r := fun i : Γ.ι => laid (unpack i.2.2) ++ [none, none]) (fun _ => by simp [started, Tape.tab])
      (PBd.sz.of_le fun _ => by simp [Γ]; omega)) ?_
    refine .bind (.loadBits (Γ := Γ.ext (fun _ => List Bool) _) 1 (fun p => (unpack p.1.2.2).reverse)
      (r := fun _ => [none]) (fun _ => by simp [laid])
      (((PBd.const 64).mul PBd.sz).weaken.of_le fun _ => by simp [Γ]; omega)) ?_
    refine .seq (.drop 1 (fun _ => []) (r := fun _ => []) (fun _ => by simp) (.const 0)) ?_
    exact .ends (.give ((Poly.var.weaken.mk Poly.var.list_reverse).congr fun p => by
      rw [p.2.2, p.1.2.2, List.reverse_reverse])) fun _ => by stacks [started]
  let Δ := Γ.ext (fun _ => List Bool × List Bool) fun i x => x = (List.replicate i.1 false, unpack i.2.2)
  have exponent : PolyU Δ fun p => p.1.1 := Poly.var.fst.un_length.congr fun p => by simp [p.2.2]
  have bits : Poly Δ fun p => unpack p.1.2.2 := Poly.var.snd.congr fun p => by rw [p.2.2]
  have words : Poly Δ fun p => p.1.2.2.length := (bits.un_length.toPoly.nat_div (.const 64)).congr fun _ => by simp
  have space : PolyU Δ fun p => (p.1.2.2.length + 2) ^ p.1.1 :=
    .of_bd ((words.nat_add (.const 2)).nat_pow exponent) (PBd.sz.weaken.of_le fun _ => le_add_self)
  refine .afterGiven read (.andThen (inFrame_short .nil (.const true) space bits (fun _ _ h => h.1.le)
    (PolyDec.nat.app Poly.var.list_tail.val_parse)) ?_)
  let Θ := Δ.ext (fun _ => ℕ) fun p => (shortCall p.1.2.1 (true, (p.1.2.2.length + 2) ^ p.1.1, unpack p.1.2.2)
    fun a => (Dec.dec (parse a.tail) : ℕ)).Out numbered
  have number : PolyU Θ fun p => p.1.1.2.1 := by
    refine .of_bd (Poly.var.congr ?_) (PBd.sz.weaken.weaken.of_le fun _ => by simp [Γ]; omega)
    rintro ⟨_, _, a, ⟨-, rest, rfl⟩, read⟩
    exact (out_charge.1 read).trans ((congrArg Dec.dec (parse_prefixCode_append ..)).trans (dec_enc _))
  have order : Poly Θ fun p => commission (unpack p.1.1.2.2) p.1.1.2.1 ++ [none] :=
    ((bits.weaken.list_map (f := fun _ => some) (.some .var)).list_append (Poly.cons (.const none)
      ((Poly.list_replicate number (.const _)).list_append (.const _)))).list_append (.const _)
  refine .of_enc (b := fun _ => ()) (.seq (.pushAll 0 order.list_reverse)
      (.seq (.mark 2) (.seq (.mark 3) (.seq (.mark 4)
    (.seq (.pushAll 4 (Poly.list_replicate exponent.weaken (.const (some false)))) (.seq (.ends
      (.push 4 (.const (some false))) fun _ => by stacks [lay, desk]) (say (.const _)))))))) fun _ => rfl

/-- The bits on the port are the output. -/
theorem inFrame_closing {σ : Γ.ι → St} (empty : ∀ i, σ i 0 = [none]) : InFrame Γ (fun _ => []) (fun _ => ⊤)
    (fun i => ((σ i).put 0 (laid (l i))).put 1 (x i)) (fun _ => rawAns (G := Unit) ⊤) (fun _ b => b.val.leaves)
    fun i => charge (l i).length (Hid.mk (l i, ((σ i).set 0 []).put 1 (x i))) :=
  have turned : Move Γ (fun i => ((σ i).put 0 (laid (l i))).put 1 (x i))
      (fun i => (l i, ((σ i).set 0 []).put 1 (x i)).leaves) (fun i => (l i).length) fun _ => () :=
    .ends (.turn 0 1 (fun i => (l i).reverse) (r := fun _ => []) (fun _ => by simp [laid, empty])
      (.of_le .refl fun _ => by simp)) fun _ => by
        ext k : 1
        by_cases k = 0 <;> by_cases k = 1 <;> simp_all [laid]
  .ends (Errand.work (turned.of_enc fun _ => rfl)) fun _ _ o => by rw [out_charge.1 o]

end Texts

end QL.Machine.Desk
