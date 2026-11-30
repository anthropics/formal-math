/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Host.Stacks.Basic
public import QL.Host.Device.Plain
import QL.Run.Long.Rules.Call
import QL.Run.Long.Rules.Rename
import QL.Run.Long.Rules.Shared
import QL.Run.Long.Library.Prefix
import QL.Run.Long.Rules.Trees
public import QL.Text.Alg.Ask.Check
import QL.Run.Long.Rules.Texts
public import QL.Run.Long.Rules.Basic
import QL.Text.Alg.Loops.Tab
import QL.Text.Alg.Memory.Array.Basic

/-! # The program that the host runs: input, calls and output pass through the stack for calls as strings -/

public section

open scoped ENNReal

namespace QL

open QL.BinaryTree Alg Tape

local_rules InFrame

variable {Γ : Ctx} {M : Γ.ι → ℕ∞} {L : Γ.ι → St} {N : Γ.ι → ℕ} {l : Γ.ι → List Bool} {u v : Γ.ι → BinaryTree}

namespace Errand

/-- The tree at the beginning of the string on the stack `j` goes to the stack `d`; the rest is removed. -/
private theorem parse (j d : ℕ) (v : Γ.ι → BinaryTree) (l : Γ.ι → List Bool)
    (e : ∀ i, L i j = ((v i).prefixCode ++ l i).map some ++ [none]) (hN : ∀ i, (v i).size + (l i).length ≤ N i)
    (apart : Distinct [8, j, d] := by decide) :
    Move Γ L (fun i => ((L i).set j []).put d (seg (v i))) N fun _ => () := by
  obtain ⟨-, ne⟩ : (8 ≠ j ∧ 8 ≠ d) ∧ j ≠ d := by simpa using apart.1
  obtain ⟨hj, hd⟩ : j < 9 ∧ d < 9 := by simpa using apart.2
  refine seq (mark d hd) ?_
  refine seq (tree j d v (fun i => (l i).map some ++ [none]) (fun _ => by simp [ne, e])
    (.of_le .refl fun i => le_self_add.trans (hN i)) apart) ?_
  refine ends (drop j l (r := fun _ => []) (fun _ => by simp [ne])
    (.of_le .refl fun i => le_add_self.trans (hN i)) hj) fun i => ?_
  ext k : 1
  by_cases kj : k = j <;> by_cases kd : k = d <;> simp_all [seg]

theorem laid_words (w : List Bool) :
    laid (w.flatMap fun _ => .replicate 64 false) = .replicate (64 * w.length) (some false) := by
  induction w with
  | nil => rfl
  | cons c w ih =>
    rw [List.flatMap_cons, laid_append, ih, laid, List.reverse_replicate, List.map_replicate, ← List.replicate_add]
    rfl

/-- The query of a given program, as strings; the stack `5` is kept. -/
private theorem query {b} {r : Γ.ι → List Sym} : Move Γ (fun i => (tab [[], seg (v i ⫶ u i)]).put 5 (r i))
    (fun i => (tab [[], Raw.laid (b, (u i).prefixCode.length, (v i).prefixCode)]).put 5 (r i))
    (fun i => (v i ⫶ u i).size)
    fun _ => () := by
  have first : Fit Γ (fun i => (v i ⫶ u i).size) fun i => (v i).size := .of_le .refl fun _ => le_self_add
  have second : Fit Γ (fun i => (v i ⫶ u i).size) fun i => (u i).prefixCode.length :=
    .prefixCode (.of_le .refl fun _ => le_add_self)
  refine seq (turnSeg 1 _ 2 (fun _ => by simp [Tape.tab]) .refl) ?_
  refine seq (pop 2 (fun _ => some true) (fun i => (v i).prefixCode.map some ++ cur (u i))
    fun _ => by simp [Tape.tab, cur, prefixCode]) ?_
  refine seq (mark 3) ?_
  refine seq (tree 2 3 v (fun i => cur (u i)) (fun _ => by simp) first) ?_
  refine seq (turnSeg 3 v 1 (fun _ => by simp [Tape.tab, seg]) first) ?_
  refine seq (mark 1) ?_
  refine ends (spread 2 1 (fun _ => .replicate 64 false) _ (r := fun _ => []) (fun _ => by simp [cur]) second)
    fun i => ?_
  rw [laid_words]
  stacks [Raw.laid, cur]

/-- A copy of the tree is put on the stack `5`. -/
private theorem keep : Move Γ (fun i => tab [[], seg (v i)]) (fun i => (tab [[], seg (v i)]).put 5 (seg (v i)))
    (fun i => (v i).size) fun _ => () := by
  refine seq (turnSeg 1 v 2 (fun _ => rfl) .refl) (seq (mark 5) ?_)
  refine seq (copy 2 5 6 (fun i => (v i).prefixCode) (r := fun _ => []) (fun _ => by simp [Tape.tab, cur])
    Fit.refl.prefixCode) (seq (mark 1) ?_)
  exact ends (pourCur 2 v 1 (fun _ => by simp [Tape.tab]) .refl) fun _ => by stacks [seg]

/-- Any answer `c :: l` is read as a tree, which goes to the stack `2`: zeros close what `l` leaves open. -/
private theorem anyAnswer {c : Γ.ι → Bool} {r : Γ.ι → List Sym} :
    Move Γ (fun i => (tab [[], laid (c i :: l i) ++ [none]]).put 5 (r i))
      (fun i => (tab [[], [], seg (BinaryTree.parse (l i))]).put 5 (r i)) (fun i => (l i).length) fun _ => () := by
  have word {w : Γ.ι → List Bool} (e : ∀ i, (w i).length = (l i).length + 1) :
      Fit Γ (fun i => ((l i).length : ℕ)) fun i => (w i).length := Fit.refl.succ.of_le fun i => (e i).le
  choose rest closed using fun i => prefixCode_parse_prefix (l i)
  have short i : (BinaryTree.parse (l i)).size + (rest i).length ≤ 4 * ((l i).length + 1) := by
    have := congrArg List.length (closed i)
    have := size_parse_le (l i)
    simp only [List.length_append, List.length_replicate] at *
    omega
  refine seq (mark 4) (seq (copy 1 4 6 (fun i => (c i :: l i).reverse) (r := fun _ => [])
    (fun _ => by simp [Tape.tab, laid]) (word fun _ => by simp)) (seq (mark 3) ?_))
  refine seq (spread 4 3 (fun _ => [false]) (fun i => c i :: l i) (r := fun _ => [])
    (fun _ => by simp [Tape.tab, laid]) (word fun _ => rfl)) ?_
  refine seq (pour 1 3 (fun i => (c i :: l i).reverse) (r := fun _ => []) (fun _ => by simp [Tape.tab, laid])
    (word fun _ => by simp)) ?_
  refine seq (pop 3 (fun i => some (c i)) (fun i => ((BinaryTree.parse (l i)).prefixCode ++ rest i).map some ++ [none])
    fun i => ?_)
    ?_
  · have zeros : (l i).flatMap (fun _ => [false]) = .replicate (l i).length false := by
      induction l i <;> simp_all [List.replicate_succ]
    simp [Tape.tab, laid, closed i, zeros, add_comm 1, List.replicate_succ']
  refine .fit (ends (parse 3 2 _ rest (fun _ => by simp) short) fun _ => by stacks []) ?_
  exact Fit.refl.succ.mul (.const 4)

/-- The result goes from the stack `3` to the stack `1`, and the trees on the stacks `2` and `5` are removed. -/
private theorem handOver {y : Γ.ι → BinaryTree} :
    Move Γ (fun i => ((tab [[], [], seg (v i)]).put 5 (seg (u i))).put 3 (seg (y i))) (fun i => tab [[], seg (y i)])
      (fun i => (v i).size + (u i).size + (y i).size) fun _ => () := by
  refine seq (dropSeg 2 v (fun _ => by simp [Tape.tab]) (.of_le .refl fun _ => by omega)) ?_
  refine seq (dropSeg 5 u (fun _ => by simp [Tape.tab]) (.of_le .refl fun _ => by omega)) ?_
  refine seq (turnSeg 3 y 4 (fun _ => by simp [Tape.tab]) (.of_le .refl fun _ => by omega)) (seq (mark 1) ?_)
  exact ends (pourCur 4 y 1 (fun _ => by simp [Tape.tab]) (.of_le .refl fun _ => by omega)) fun _ => by stacks [seg]

/-- The output goes from the stack `4` to the stack `1`, as a string that begins with `true`. -/
private theorem output : Move Γ (fun i => (tab [[], [], seg (u i), [], [none]]).put 4 (laid (v i).prefixCode))
    (fun i => (tab [[], [], seg (u i)]).put 1 ((true :: (v i).prefixCode).map some ++ [none])) (fun i => (v i).size)
    fun _ => () := by
  refine seq (turnSeg 4 v 1 (fun _ => by simp [Tape.tab, seg]) .refl) ?_
  exact ends (push 1 (.const (some true))) fun _ => by stacks [cur]

end Errand

namespace Tape

/-- A coin or a query to the oracle, with data in `G` that are not sent. -/
@[expose, reducible] def ghostSig (G : Type) : Interface := ⟨G × Option (List Bool), fun _ => List Bool⟩

@[instance_reducible] instance {G : Type} : InterfaceCode (ghostSig G) :=
  ⟨fun q => enc q.2, fun _ => inferInstanceAs (Enc (List Bool))⟩

/-- The input of a guest, with data in `G` that are not sent. -/
@[expose, reducible] def guestSig (G : Type) : Interface := ⟨G × List Bool, fun _ => List Bool⟩

@[instance_reducible] instance {G : Type} : InterfaceCode (guestSig G) :=
  ⟨fun q => enc q.2, fun _ => inferInstanceAs (Enc (List Bool))⟩

variable {α β γ G : Γ.ι → Type} {rans : ∀ i, AllowedAnswers (rawSig (G i))} {g : ∀ i, G i}

section
variable {G : Type} (g : G)

/-- The call `r` with the data `g`. -/
@[expose] def rawQ (r : Raw) : (rawSig G).Query := (g, r)

/-- A call with a short query and a short answer. -/
@[expose] def shortCall {γ : Type} (r : Raw) (f : List Bool → γ) : Alg (rawSig G) γ :=
  (ask (rawQ g r)).bind fun a => charge 0 (f a)

/-- `n` random bits: the first bits of `n` coins. -/
@[expose] def coinServe (n : ℕ) : Alg (rawSig G) (Fin n → Bool) :=
  shortCall g (false, n, []) fun a i => a.getD (64 * i) false

/-- A coin, or a query of `L` words. -/
@[expose] def bitServe (L : ℕ) : Option (List Bool) → Alg (rawSig G) (List Bool)
  | none => shortCall g (false, 1, []) fun a => a
  | some q => shortCall g (true, L, q.takeD (64 * L) false) fun a => a

/-- The call of the given program of the kind `k`. -/
@[expose] def progCall {α : Type} [Enc α] (k : Bool) (q : α × UnaryNumber) : Raw :=
  (k, (ofUnary q.2.n).prefixCode.length, (enc q.1).prefixCode)

open Classical in
/-- The object that the given program has written is read. -/
@[expose] noncomputable def progServe {α : Type} [Enc α] (k : Bool) (β : Type) [Enc β] (q : α × UnaryNumber) :
    Alg (rawSig G) β :=
  after (1000 * leafCount q) <| (ask (rawQ g (progCall k q))).bind fun a : List Bool =>
    if h : ∃ y : β, true :: (enc y).prefixCode <+: a then charge (1000 * leafCount q) h.choose else stuck

/-- Whatever the given program has written is read as a tree, and `f` of the tree is the answer. -/
@[expose] def progRead {α β : Type} [Enc α] (k : Bool) (f : BinaryTree → β) (q : α × UnaryNumber) : Alg (rawSig G) β :=
  after (1000 * leafCount q) <| (ask (rawQ g (progCall k q))).bind fun a : List Bool =>
    charge (1000 * leafCount q) (f (parse a.tail))

end

/-- A short call, above any contents of the stacks. -/
theorem inFrame_short [∀ i, Enc (γ i)] {r : Γ.ι → Raw} {f : ∀ i, List Bool → γ i} (low : Shallow Γ M L)
    (hb : Poly Γ fun i => (r i).1) (hn : PolyU Γ fun i => (r i).2.1) (hq : Poly Γ fun i => (r i).2.2)
    (len : ∀ i (a : List Bool), rans i (rawQ (g i) (r i)) a → a.length ≤ 64 * (r i).2.1)
    (hf : Poly (Γ.ext (fun _ => List Bool) fun i => rans i (rawQ (g i) (r i))) fun p => f p.1 p.2.1) :
    InFrame Γ (fun _ => []) M L rans (fun i _ => L i) fun i => shortCall (g i) (r i) (f i) := by
  have some {l : Γ.ι → List Bool} (hl : Poly Γ l) : Poly Γ fun i => (l i).map Option.some := hl.list_map Poly.var.some
  have word : Poly Γ fun i => (r i).laid :=
    (some (.list_replicate ((Poly.un_const 64).un_mul hn) (.const false))).list_append
      (.cons .none ((some hq).list_append (.const [none])))
  have posed : Errand Γ (fun _ => []) M L (fun i => (L i).put 1 (r i).laid) (fun _ => 0) fun _ => () :=
    .within (.ends (.pushAll 1 word.list_reverse) fun _ => by simp) low (.const 0)
  let Δ := Γ.ext (fun i => (rawSig (G i)).Answer (rawQ (g i) (r i))) fun i => rans i (rawQ (g i) (r i))
  let answer (p : Δ.ι) : List Bool := p.2.1
  have short : PBd Δ fun p => (answer p).length := ((PBd.const 64).mul hn.bd).weaken.of_le fun p => len _ _ p.2.2
  have read : Move Δ (fun p => (L p.1).put 1 (laid (answer p) ++ [none])) (fun p => L p.1) (fun _ => 0)
      fun p => f p.1 (answer p) := by
    refine .bind (.loadBits 1 (fun p => (answer p).reverse) (r := fun p : Δ.ι => L p.1 1) (fun _ => by simp [laid])
      (short.of_le fun _ => List.length_reverse.le)) ?_
    refine .ends (.give (hf.feed Ctx.Le.refl.ext.ext ?_ fun p => p.1.2.2)) fun _ => St.set_put
    exact Poly.var.list_reverse.congr fun p => by rw [p.2.2, List.reverse_reverse]
  have room : Fit Γ M fun i => (r i).laid.length := .of_bd (word.leafCount.of_le fun _ => (length_lt_leafCount _).le)
  exact .first posed ((InFrame.ask (q := fun i => rawQ (g i) (r i)) hb ⟨_, .const 1, fun _ _ _ => le_rfl⟩
    (low.put 1 room)).andThen (read.within (low.weaken.put 1 ((Fit.of_bd short).succ.of_le fun _ => by simp))
      (.const 0)))

theorem length_progCall {α : Type} [Enc α] (k : Bool) (q : α × UnaryNumber) :
    (progCall k q).2.1 + (progCall k q).2.2.length + 2 = 2 * leafCount q := by
  have := length_prefixCode (ofUnary q.2.n)
  have := length_prefixCode (enc q.1)
  change (ofUnary q.2.n).prefixCode.length + (enc q.1).prefixCode.length + 2 =
    2 * ((enc q.1).size + (ofUnary q.2.n).size)
  omega

/-- The answer to the call of a given program, and the tree that is read off it. -/
private theorem size_answer {α : Type} [Enc α] {k : Bool} {q : α × UnaryNumber} {a : List Bool} (ne : a ≠ [])
    (le : a.length ≤ 64 * (progCall k q).2.1) :
    a.tail.length + 2 ≤ 128 * leafCount q ∧ (parse a.tail).size ≤ 256 * leafCount q := by
  have := List.length_pos_of_ne_nil ne
  have := length_progCall k q
  have := size_parse_le a.tail
  rw [List.length_tail] at *
  omega

/-- The call `r` has been answered. -/
private abbrev answered (rans : ∀ i, AllowedAnswers (rawSig (G i))) (g : ∀ i, G i) (r : Γ.ι → Raw) : Ctx :=
  Γ.ext (fun i => (rawSig (G i)).Answer (rawQ (g i) (r i))) fun i => rans i (rawQ (g i) (r i))

attribute [local instance] bigSig.encAnswer in
/-- A given program is called, and `y` is computed from the query and the tree that its answer begins with. -/
private theorem inFrame_call [∀ i, Enc (α i)] [∀ i, Enc (β i)] (k : Bool) {q : ∀ i, α i × UnaryNumber}
    {next : ∀ i, List Bool → Alg (rawSig (G i)) (β i)} {y : ∀ p : (answered rans g fun i => progCall k (q i)).ι, β p.1}
    (room : Fit Γ M fun i => leafCount (q i)) (len : ∀ i (a : List Bool), rans i (rawQ (g i) (progCall k (q i))) a →
      a ≠ [] ∧ a.length ≤ 64 * (progCall k (q i)).2.1)
    (read : Lng (answered rans g fun i => progCall k (q i)) (fun p => [parse (List.tail p.2.1), enc (q p.1)])
      (fun p => leafCount (q p.1)) (fun p => M p.1) y)
      (gives : ∀ p, charge (1000 * leafCount (q p.1)) (y p) = next p.1 p.2.1) :
    InFrame Γ (fun _ => []) M (fun i => tab [[], seg (enc (q i))])
      (β := fun i => (bigSig (α i × UnaryNumber) fun _ => β i).Answer (q i)) rans
        (fun i (y : β i) => tab [[], seg (enc y)])
      fun i => after (1000 * leafCount (q i)) ((ask (rawQ (g i) (progCall k (q i)))).bind (next i)) := by
  have words i := length_progCall k (q i)
  have kept : Fit Γ M fun i => (seg (enc (q i))).length := room.seg
  have posed : Errand Γ (fun _ => []) M (fun i => tab [[], seg (enc (q i))])
      (fun i => ((tab []).put 5 (seg (enc (q i)))).put 1 (progCall k (q i)).laid) (fun i => 1000 * leafCount (q i))
      fun _ => () := by
    refine .fit (.within
      (.seq .keep (.ends (.query (b := k) (v := fun i => enc (q i).1) (u := fun i => ofUnary (q i).2.n))
      fun _ => by stacks [progCall])) (.tab kept fun _ => by simp) room)
      (.of_le .refl fun _ => Nat.le_mul_of_pos_left _ (by decide))
  have call : Fit Γ M fun i => (progCall k (q i)).laid.length :=
    (room.mul (.const 128)).of_le fun i => by
      have := words i
      simp [Raw.laid]
      omega
  refine .after posed (.bind (InFrame.ask (q := fun i => rawQ (g i) (progCall k (q i))) (Poly.const k)
    ⟨_, .const 1, fun _ _ _ => le_rfl⟩ ((Shallow.nil.put 5 kept).put 1 call)) ?_)
  let Δ := answered rans g fun i => progCall k (q i)
  let a (p : Δ.ι) : List Bool := p.2.1
  have split (p : Δ.ι) : (a p).headD false :: (a p).tail = a p := by
    obtain ⟨_, _, e⟩ := List.exists_cons_of_ne_nil (len p.1 (a p) p.2.2).1
    rw [e]; rfl
  have short (p : Δ.ι) := (size_answer (len p.1 (a p) p.2.2).1 (len p.1 (a p) p.2.2).2).1
  have small (p : Δ.ι) := (size_answer (len p.1 (a p) p.2.2).1 (len p.1 (a p) p.2.2).2).2
  have wide : Fit Δ (fun p => M p.1) fun p => 256 * leafCount (q p.1) := room.weaken.mul (.const 256)
  have bits : Fit Δ (fun p => M p.1) fun p => (a p).tail.length + 2 := wide.of_le fun p => by have := short p; omega
  have tree := (Errand.anyAnswer (Γ := Δ) (c := fun p => (a p).headD false) (l := fun p => (a p).tail)
    (r := fun p => seg (enc (q p.1)))).within (V := fun _ => []) (M := fun p : Δ.ι => M p.1)
    (.put (.tab bits fun p => by simp) 5 kept.weaken) (bits.of_le fun _ => le_self_add)
  have low : Shallow Δ (fun p => M p.1) fun p => (tab [[], [], seg (parse (a p).tail)]).put 5 (seg (enc (q p.1))) :=
    .put (.tab (wide.mul (.const 2)) fun p => by have := small p; simp [length_seg]; omega) 5 kept.weaken
  have run := read.big.onto (V := fun _ => []) (W := fun p => [parse (a p).tail, enc (q p.1)]) [2, 5] 3
    (fun _ => .cons (by simp [Tape.tab]) (.cons (by simp [Tape.tab]) .nil)) low
  have decoded :=
    Errand.of_work (run.refineHid (t := fun p : Δ.ι => charge (leafCount (q p.1)) (Hid.mk (y p)))
    (fun _ b => b) (.const 1) fun _ => .of_le fun _ _ _ _ _ _ _ => le_rfl)
  have back := (Errand.handOver (Γ := Δ) (v := fun p => parse (a p).tail) (u := fun p => enc (q p.1))
    (y := fun p => enc (y p))).within (V := fun _ => []) (low.putSeg 3 read.sizeM)
    (((wide.of_le small).add room.weaken).add read.sizeM)
  have unit : Fit Δ (fun p => (1000 * leafCount (q p.1) : ℕ)) fun p => leafCount (q p.1) :=
    .of_le .refl fun _ => Nat.le_mul_of_pos_left _ (by decide)
  have whole := ((tree.fit ((unit.mul (.const 128)).of_le fun p => le_self_add.trans (short p))).seq
    ((decoded.fit unit).seq (back.fit ((((unit.mul (.const 256)).of_le small).add unit).add
      (read.size.mono unit)))))
  have returned := (whole.of_enc (α := fun p : Δ.ι => (bigSig (α p.1 × UnaryNumber) fun _ => β p.1).Answer (q p.1))
    (a := y) fun _ => rfl).work (ans := fun p : Δ.ι => rans p.1)
  refine ((returned.starts fun p => ?_).ends fun p y o => by rw [out_charge.1 o]).congr gives
  rw [split p]
  stacks [SigBig.a, rawQ, a]

variable {S S' : Γ.ι → Interface} [∀ i, InterfaceCode (S i)] [∀ i, SigBig (S i)] [∀ i, InterfaceCode (S' i)]
  [∀ i, SigBig (S' i)]

/-- One program answers the queries that are `ok` as `h` does, by calls to the outside. -/
@[expose] def Server (Γ : Ctx) {S : Γ.ι → Interface} [∀ i, InterfaceCode (S i)] [∀ i, SigBig (S i)]
    (ok : ∀ i, (S i).Query → Prop) {G : Γ.ι → Type} (rans : ∀ i, AllowedAnswers (rawSig (G i)))
    (h : ∀ i q, Alg (rawSig (G i)) ((S i).Answer q)) : Prop :=
  InFrame (Γ.query S ok) (fun _ => []) (fun p => (SigBig.q p.2.1).length) (fun p => tab [[], SigBig.q p.2.1])
    (fun p => rans p.1) (fun p a => tab [[], SigBig.a p.2.1 a]) fun p => h p.1 p.2.1

namespace Server

theorem none {ok} {h} : Server Γ (S := fun _ => noInterface) ok rans h :=
  @InFrame.mk _ _ _ _ _ _ _ _ (_) _ _ _ ⟨0, _, .of_bd (.const 0), @Stk.mk _ _ _ _ _ _ _ _ _ (_) _ _ _
    ⟨nil, _, _, _, .const 0, .const 0, .const 0, fun p => p.1.2.1.elim⟩ ⟨_, .const 0, fun p => p.1.2.1.elim⟩⟩

/-- Queries and answers are short: the stack for calls stays empty. -/
private theorem of_short {ok h}
    (served : InFrame (Γ.query S ok) (fun _ => []) (fun p => (SigBig.q p.2.1).length) (fun _ => tab [])
      (fun p => rans p.1) (fun _ _ => tab []) fun p => h p.1 p.2.1)
    (short : ∀ i (q : (S i).Query), SigBig.Small q := by exact fun _ _ => ⟨rfl, fun _ => rfl⟩) :
    Server Γ ok rans h := by
  refine (served.starts fun p => ?_).ends fun p a _ => ?_
  · rw [(short ..).1]; stacks []
  · rw [(short ..).2]; stacks []

theorem coin {ok} {g : ∀ i, ℕ → G i}
    (len : ∀ i g (r : Raw) (a : List Bool), rans i (rawQ g r) a → a.length ≤ 64 * r.2.1) :
    Server Γ (S := fun _ => coinSig) ok rans fun i n => coinServe (g i n) n := by
  let Δ := Γ.query (fun _ => coinSig) ok
  have hn : PolyU Δ fun p => p.2.1 := ⟨Computes.inp.tl, Poly.query.leafCount⟩
  refine of_short (inFrame_short .nil (.const false) hn .nil (fun _ => len _ _ _) (.lam (.fin hn.weaken) ?_))
  exact Poly.var.weaken.list_getD ((Poly.const 64).nat_mul Poly.var.fin_val) (.const false)

theorem bitOf {c : ∀ i, (ghostSig (γ i)).Query → BinaryTree} {ok} {L : Γ.ι → ℕ} {g : ∀ i, (ghostSig (γ i)).Query → G i}
    (hq : Poly (@Ctx.query Γ (fun i => ghostSig (γ i)) (fun i => ⟨c i, fun _ => inferInstanceAs (Enc (List Bool))⟩) ok)
      fun p => p.2.1.2)
    (hL : PolyU ((@Ctx.query Γ (fun i => ghostSig (γ i)) (fun i => ⟨c i, fun _ => inferInstanceAs (Enc (List Bool))⟩)
      ok).ext (fun _ => List Bool) fun p s => p.2.1.2 = some s) fun p => L p.1.1)
    (len : ∀ i g (r : Raw) (a : List Bool), rans i (rawQ g r) a → a.length ≤ 64 * r.2.1) :
    @Server Γ (fun i => ghostSig (γ i)) (fun i => ⟨c i, fun _ => inferInstanceAs (Enc (List Bool))⟩) _ ok _ rans
      fun i q => bitServe (g i q) (L i) q.2 := by
  let _ i : InterfaceCode (ghostSig (γ i)) := ⟨c i, fun _ => inferInstanceAs (Enc (List Bool))⟩
  let Δ := Γ.query (fun i => ghostSig (γ i)) ok
  have hW := (Poly.un_const 64).un_mul hL
  refine of_short (.optionSplit (F := fun (p : Δ.ι) o => bitServe (g p.1 p.2.1) (L p.1) o) hq ?_ ?_)
  · exact inFrame_short .nil (.const false) (.un_const 1) .nil (fun _ => len _ _ _) .var
  · exact inFrame_short .nil (.const true) hL (.list_takeD hW .var (.const false)) (fun _ => len _ _ _) .var

theorem bit {ok} {L : Γ.ι → ℕ} {g : ∀ i, (ghostSig (γ i)).Query → G i}
    (hL : PolyU Γ L)
    (len : ∀ i g (r : Raw) (a : List Bool), rans i (rawQ g r) a → a.length ≤ 64 * r.2.1) :
    Server Γ (S := fun i => ghostSig (γ i)) ok rans fun i q => bitServe (g i q) (L i) q.2 :=
  bitOf ⟨Computes.inp.tl, Poly.query.leafCount⟩ (hL.le Ctx.Le.refl.ofQuery.ext) len

theorem guest {ok} {L : Γ.ι → ℕ} {g : ∀ i, (guestSig (γ i)).Query → G i}
    (hL : PolyU Γ L)
    (len : ∀ i g (r : Raw) (a : List Bool), rans i (rawQ g r) a → a.length ≤ 64 * r.2.1) :
    Server Γ (S := fun i => guestSig (γ i)) ok rans fun i q => shortCall (g i q) (false, L i, q.2) fun a => a := by
  let Δ := Γ.query (fun i => guestSig (γ i)) ok
  have hq : Poly Δ fun p => p.2.1.2 := ⟨Computes.inp.tl, Poly.query.leafCount⟩
  exact of_short (inFrame_short .nil (.const false) (hL.le Ctx.Le.refl.ofQuery) hq (fun _ => len _ _ _) .var)

/-- Short queries whose answers are read off the bits of one call. -/
theorem bits {Q : Γ.ι → Type} [inst : ∀ i, InterfaceCode ⟨Q i, fun _ => List Bool⟩] {ok} {g : ∀ i, Q i → G i}
    {r : ∀ i, Q i → Raw} (same : ∀ i q, (inst i).a q = inferInstanceAs (Enc (List Bool)))
    (hb : Poly (Γ.query (fun i => ⟨Q i, fun _ => List Bool⟩) ok) fun p => (r p.1 p.2.1).1)
    (hn : PolyU (Γ.query (fun i => ⟨Q i, fun _ => List Bool⟩) ok) fun p => (r p.1 p.2.1).2.1)
    (hq : Poly (Γ.query (fun i => ⟨Q i, fun _ => List Bool⟩) ok) fun p => (r p.1 p.2.1).2.2)
    (len : ∀ i g (r : Raw) (a : List Bool), rans i (rawQ g r) a → a.length ≤ 64 * r.2.1)
    {f : ∀ i, Q i → List Bool → List Bool}
    (hf : Poly ((Γ.query (fun i => ⟨Q i, fun _ => List Bool⟩) ok).ext (fun _ => List Bool)
      fun p => rans p.1 (rawQ (g p.1 p.2.1) (r p.1 p.2.1))) fun p => f p.1.1 p.1.2.1 p.2.1) :
    Server Γ (S := fun i => ⟨Q i, fun _ => List Bool⟩) ok rans fun i q => shortCall (g i q) (r i q) (f i q) := by
  obtain ⟨enc_q, rfl⟩ :
      ∃ e : ∀ i, Q i → BinaryTree, inst = fun i => ⟨e i, fun _ => inferInstanceAs (Enc (List Bool))⟩ :=
    ⟨fun i => (inst i).q, funext fun i => congrArg (InterfaceCode.mk _) (funext (same i))⟩
  refine ((inFrame_short .nil hb hn hq (fun _ => len _ _ _) hf).starts fun _ => ?_).ends fun _ _ _ => ?_
  all_goals stacks [SigBig.q, SigBig.a]

theorem prog [∀ i, Enc (α i)] [∀ i, Enc (β i)] (k : Bool) {ok : ∀ i, α i × UnaryNumber → Prop}
    {g : ∀ i, α i × UnaryNumber → G i} (good : ∀ i q (a : List Bool), ok i q → rans i (rawQ (g i q) (progCall k q)) a →
      a.length ≤ 64 * (progCall k q).2.1 ∧ ∃ y : β i, true :: (enc y).prefixCode <+: a) :
    Server Γ (S := fun i => bigSig (α i × UnaryNumber) fun _ => β i) ok rans fun i q =>
      progServe (g i q) k (β i) q := by
  let Δ := Γ.query (fun i => bigSig (α i × UnaryNumber) fun _ => β i) ok
  have room : Fit Δ (fun p => (SigBig.q p.2.1).length) fun p => leafCount (α := α p.1 × UnaryNumber) p.2.1 :=
    .of_le .refl fun _ => size_le_length_seg _
  let Θ := answered (Γ := Δ) (fun p => rans p.1) (fun p => g p.1 p.2.1) fun p => progCall k p.2.1
  have len (p : Δ.ι) (a : List Bool) (o : rans p.1 (rawQ (g p.1 p.2.1) (progCall k p.2.1)) a) :
      a ≠ [] ∧ a.length ≤ 64 * (progCall k p.2.1).2.1 :=
    have ⟨le, _, _, e⟩ := good _ _ a p.2.2 o
    ⟨e ▸ nofun, le⟩
  have found (p : Θ.ι) := (good _ _ p.2.1 p.1.2.2 p.2.2).2
  have tree (p : Θ.ι) : enc (found p).choose = parse (List.tail p.2.1) :=
    have ⟨_, e⟩ := (found p).choose_spec
    (parse_eq_of_prefix ⟨_, congrArg List.tail e⟩).symm
  have small (p : Θ.ι) : leafCount (found p).choose ≤ 256 * leafCount (α := α p.1.1 × UnaryNumber) p.1.2.1 :=
    (congrArg BinaryTree.size (tree p)).trans_le (size_answer (len _ _ p.2.2).1 (len _ _ p.2.2).2).2
  exact inFrame_call (Γ := Δ) (β := fun p => β p.1) k room len (y := fun p => (found p).choose)
    ((Lng.var ((Fit.refl.mul (.const 256)).of_le small) ((room.weaken.mul (.const 256)).of_le small)).congrV
      fun p => by rw [tree]) fun p => by rw [dite_eq_left (found p)]

theorem read [∀ i, Enc (α i)] [∀ i, Enc (β i)] (k : Bool) {ok : ∀ i, α i × UnaryNumber → Prop}
    {g : ∀ i, α i × UnaryNumber → G i} {f : ∀ i, α i × UnaryNumber → BinaryTree → β i}
    (len : ∀ i g (r : Raw) (a : List Bool), rans i (rawQ g r) a → a.length = 64 * r.2.1)
    (reads : Lng ((Γ.hid (fun i => α i × UnaryNumber) ok).hid (fun _ => BinaryTree) fun p v =>
      v.size ≤ 256 * leafCount p.2.1.val) (fun p => [p.2.1.val, enc p.1.2.1.val]) (fun p => leafCount p.1.2.1.val)
        (fun p => leafCount p.1.2.1.val)
      fun p => f p.1.1 p.1.2.1.val p.2.1.val) :
    Server Γ (S := fun i => bigSig (α i × UnaryNumber) fun _ => β i) ok rans fun i q =>
      progRead (g i q) k (f i q) q := by
  let Δ := Γ.query (fun i => bigSig (α i × UnaryNumber) fun _ => β i) ok
  have outer : Δ.Le Γ (·.1) := Ctx.Le.refl.ofQuery
  have room : Fit Δ (fun p => (SigBig.q p.2.1).length) fun p => leafCount (α := α p.1 × UnaryNumber) p.2.1 :=
    .of_le .refl fun _ => size_le_length_seg _
  have full (p : Δ.ι) (a : List Bool) (o : rans p.1 (rawQ (g p.1 p.2.1) (progCall k p.2.1)) a) :
      a ≠ [] ∧ a.length ≤ 64 * (progCall k p.2.1).2.1 :=
    have odd := length_prefixCode (ofUnary p.2.1.2.n)
    ⟨List.ne_nil_of_length_pos (len _ _ _ _ o ▸ by simp only [progCall]; omega), (len _ _ _ _ o).le⟩
  let Θ := answered (Γ := Δ) (fun p => rans p.1) (fun p => g p.1 p.2.1) fun p => progCall k p.2.1
  have asked := outer.hide (P := ok) (fun p => p.2.1) fun p => p.2.2
  have seen := Ctx.Le.hide (Δ := Θ) (Γ := Γ.hid (fun i => α i × UnaryNumber) ok)
    (P := fun p (v : BinaryTree) => v.size ≤ 256 * leafCount p.2.1.val) asked.ext (fun p => parse (List.tail p.2.1))
    fun p => (size_answer (full _ _ p.2.2).1 (full _ _ p.2.2).2).2
  exact inFrame_call (Γ := Δ) (β := fun p => β p.1) k room full ((reads.le seen).mono .refl room.weaken)
    fun _ => rfl

theorem add {ok : ∀ i, (S i ⊞ S' i).Query → Prop} {h h'} (r : Server Γ (fun i q => ok i (.inl q)) rans h)
    (r' : Server Γ (fun i q => ok i (.inr q)) rans h') : Server Γ ok rans fun i => Sum.rec (h i) (h' i) :=
  InFrame.reply_cases r r'

end Server

/-- The input is read, `t` is carried out with its calls answered by `h`, the output is written. -/
@[expose] def whole {S : Interface} {G β : Type} [Enc β] (n : ℕ) (t : Alg S β) (h : ∀ q, Alg (rawSig G) (S.Answer q)) :
    Alg (rawSig G) (Hid β) :=
  after n <| ((t.inr.bind fun b => .pure (Hid.mk b)).answer h).bind fun b => charge (10 * leafCount b.val) b

/-- The input goes to the stack `2`. -/
private theorem Errand.first {ι : Type} {sz : ι → ℕ} {x : ι → BinaryTree} {pad : ι → List Bool}
    (short : ∀ i, (pad i).length ≤ 63) :
    Move (bare sz) (fun i => tab [[], ((x i).prefixCode ++ pad i).reverse.map some ++ [none, none]])
      (fun i => tab [[], [], seg (x i), [], [none]]) (fun i => 200 * (x i).size) fun _ => () := by
  have long i : (x i).prefixCode.length + (pad i).length ≤ 200 * (x i).size ∧ (x i).size + (pad i).length ≤
      200 * (x i).size := by
    have := short i
    have := length_prefixCode_le (x i)
    have := (x i).size_pos
    omega
  refine .seq (.turn 1 3 (fun i => ((x i).prefixCode ++ pad i).reverse) (r := fun _ => [none])
    (fun _ => by simp [Tape.tab])
    (.of_le .refl fun i => by simpa [add_comm] using (long i).1)) ?_
  refine .seq (.parse 3 2 x pad (fun _ => by simp [Tape.tab, laid]) fun i => (long i).2) ?_
  refine .seq (.mark 4) ?_
  exact .ends (.drop 1 (fun _ => []) (r := fun _ => []) (fun _ => by simp) (.const 0)) fun _ => by stacks []

theorem _root_.QL.Alg.Asked.of_inr {S S' : Interface} {β : Type} {ans : AllowedAnswers (S' ⊞ S)} {t : Alg S β} {q}
    (o : t.inr.Asked ans (.inr q)) : t.Asked (fun q => ans (.inr q)) q :=
  have ⟨_, o, e⟩ := asked_subst o
  Sum.inr.inj e ▸ o

private theorem asked_inr {S S' : Interface} {β : Type} {ans : AllowedAnswers S} {ans' : AllowedAnswers S'}
    {t : Alg S β} {q} (o : (t.inr.bind fun b => .pure (Hid.mk b)).Asked (ans'.add ans) (.inr q)) : t.Asked ans q :=
  o.elim (·.of_inr) fun ⟨_, _, o⟩ => o.elim

/-- The outermost frame. -/
theorem ok_outermost : Frame.Ok ⟨[], 1, 2, St.empty, 0⟩ [] := ⟨.nil, by simp, by simp, fun _ => le_rfl⟩

/-- The text with its calls answered finds its input on the stack `2`; its output ends on the stack `1`. -/
private theorem inFrame_served {x : Γ.ι → BinaryTree} {S : Γ.ι → Interface} [∀ i, InterfaceCode (S i)]
    [∀ i, SigBig (S i)] [∀ i, Enc (β i)] {ans : ∀ i, AllowedAnswers (S i)} {t : ∀ i, Alg (S i) (β i)}
    {h : ∀ i q, Alg (rawSig (G i)) ((S i).Answer q)} (ht : Big Γ (fun i => [x i]) M ans t)
    (input : Fit Γ M fun i => (x i).size) (hh : Server Γ (fun i => (t i).Asked (ans i)) rans h)
    (sure : ∀ i q, (t i).Asked (ans i) q → (h i q).Sure (rans i) (ans i q)) :
    InFrame Γ (fun _ => []) M (fun i => tab [[], [], seg (x i), [], [none]]) rans
      (fun i (b : Hid (β i)) => (tab [[], [], seg (x i)]).put 1 ((true :: (enc b.val).prefixCode).map some ++ [none]))
      fun i => (((t i).inr.bind fun b => .pure (Hid.mk b)).answer (h i)).bind fun b =>
        charge (10 * leafCount b.val) b := by
  obtain ⟨Z, hZ, room⟩ := ht.fitAll
  obtain ⟨_, hA, asks⟩ := ht.asks
  let u i : Alg (rawSig (G i) ⊞ S i) (Hid (β i)) := (t i).inr.bind fun b => .pure (Hid.mk b)
  let Θ := Γ.query S fun i q => (u i).Asked ((rans i).add (ans i)) (.inr q)
  have queries : FitM Θ (fun p => M p.1) fun p => (SigBig.q p.2.1).length :=
    ⟨_, hA.weaken, fun p => (asks _ _ (asked_inr p.2.2)).2⟩
  have handler := (InFrame.le hh (Δ := Θ) (Ctx.Le.refl.ext.cut .var fun p => asked_inr p.2.2)).mono queries
  have answered := (ht.inr (ans := fun i => (rans i).add (ans i))).run.answer
    ⟨_, hA, fun i q o => (asks i q (asked_inr o)).1⟩ handler fun i q o => sure i q (asked_inr o)
  have low : Shallow Γ M fun i => tab [[], [], seg (x i), [], [none]] :=
    .tab (input.mul (.const 2)).succ fun _ => by simp [length_seg]
  let Δ := Γ.ext (fun i => Hid (β i)) fun i => ((u i).answer (h i)).Out (rans i)
  have fits i : (u i).Sure ((rans i).add (ans i)) fun b => (leafCount b.val : ℕ∞) ≤ Z i * (M i + 1) :=
    fun _ ⟨b, o, e⟩ => e ▸ room i b (out_inr.1 o)
  have output : Fit Δ (fun p => M p.1) fun p => leafCount p.2.1.val :=
    ⟨_, hZ.weaken, fun p => (fits p.1).answer_asked (fun q o => sure _ q (asked_inr o)) _ p.2.2⟩
  refine (answered.inner (W := fun _ => [_]) [2] 4 (fun _ => .cons rfl .nil) low).andThen (f := fun _ b => b) ?_
  refine .of_enc (b := fun _ => ()) ?_ fun _ => rfl
  exact .fit (.within .output (low.weaken.putLaid 4 output) output)
    (.of_le .refl fun _ => Nat.le_mul_of_pos_left _ (by decide))

end Tape

/-- One program over the calls to the outside. -/
theorem Big.exists_whole {ι : Type} {sz : ι → ℕ} {x : ι → BinaryTree} {M : ι → ℕ∞} {S : ι → Interface}
    [∀ i, InterfaceCode (S i)] [∀ i, SigBig (S i)] {β : ι → Type} [∀ i, Enc (β i)] {ans : ∀ i, AllowedAnswers (S i)}
    {t : ∀ i, Alg (S i) (β i)} {G : ι → Type} {rans : ∀ i, AllowedAnswers (rawSig (G i))}
    {h : ∀ i q, Alg (rawSig (G i)) ((S i).Answer q)} (ht : Big (bare sz) (fun i => [x i]) M ans t)
    (hh : Server (bare sz) (fun i => (t i).Asked (ans i)) rans h)
    (sure : ∀ i q, (t i).Asked (ans i) q → (h i q).Sure (rans i) (ans i q)) :
    ∃ᵈ (c : BinaryTree) (w : ℕ), 1 ≤ w ∧ ∃ R Z, PBd (bare sz) R ∧ PBd (bare sz) Z ∧ ∀ i, ∃ st : Hid (β i) → St,
      SimB (rans i) c nil (firstSt (pack (x i).prefixCode) 0) w (R i * (M i + (x i).size + 1)) st
        (whole (200 * (x i).size) (t i) (h i)) (R i) (Z i) ∧
      ∀ b, ∃ σ : St, st b = σ.put 0 ((true :: (enc b.val).prefixCode).map some ++ [none]) := by
  let M' (i : ι) : ℕ∞ := M i + (x i).size
  have input : Fit (bare sz) M' fun i => (x i).size := .of_le_self fun _ => le_add_self
  have core := inFrame_served (ht.mono (M' := M') (.of_le_self fun _ => le_self_add)) input hh sure
  let pad i := List.replicate (64 * (pack (x i).prefixCode).length - (x i).prefixCode.length) false
  have short i : (pad i).length ≤ 63 := by simp only [pad, List.length_replicate, length_pack]; omega
  have start := (Tape.Errand.first (x := x) short).within (V := fun _ => []) (M := M')
    (.tab ((input.mul (.const 2)).add (.const 65)) fun i => by
      have := short i
      have := length_prefixCode_le (x i)
      simp; omega) (input.mul (.const 200))
  let last i (b : Hid (β i)) := (tab [[], [], seg (x i)]).put 1 ((true :: (enc b.val).prefixCode).map some ++ [none])
  have program : InFrame (bare sz) (fun _ => []) M' _ rans last fun i => whole (200 * (x i).size) (t i) (h i) :=
    .after start core
  obtain ⟨w, A, ⟨R, hR, room⟩, used⟩ :=
    program.use .refl (.frame_mk .nil (.const 1) (.const 2)) fun _ => ok_outermost
  obtain ⟨c, K', Z, hK', hZ, sim⟩ := used.sim
  refine ⟨c, 2 + w, by omega, _, Z, hK'.add hR, hZ, fun i => ⟨fun b => Frame.over _ (last i b), ?_,
    fun b => ⟨_, ok_outermost.over_put (c := 1)⟩⟩⟩
  have first : firstSt (pack (x i).prefixCode) 0 =
      St.empty.put 0 (((x i).prefixCode ++ pad i).reverse.map some ++ [none, none]) := by
    rw [firstSt, unpack_pack]
    rfl
  rw [first, ← ok_outermost.over_call]
  refine ((sim i).mono (by omega) le_rfl).wide le_rfl ((zero_add _).trans_le ?_)
  exact (room i).trans (scale_mono (by omega) _)

end QL
