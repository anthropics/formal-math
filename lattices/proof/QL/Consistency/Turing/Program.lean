/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Given.Turing.Tape
public import QL.Data.Read.Decode
public import QL.Host.Device.Formats
public import QL.Run.Party.Eff.Laws
import QL.Close.Party.Oracle
import QL.Close.Short.FP
import QL.Given.Programs.Basic
import QL.Close.Words.Shapes
import QL.Close.Short.ToPoly
import QL.Text.Party.Laws
public import QL.Poly.Given.Arguments

/-! # A probabilistic oracle Turing machine that runs for polynomially many steps is a program of the machine -/

namespace QL

open Cryptography Common Function

/-- A fixed function on a finite type is looked up in its table. -/
theorem Poly.of_finite {Γ : Ctx} {α β : Type} [Finite α] [Enc α] [Enc.Injective α] [Enc β] (f : α → β) {a : Γ.ι → α}
    (ha : Poly Γ a) : Poly Γ fun i => f (a i) :=
  have := Fintype.ofFinite α
  let _ : Enumeration α := ⟨Finset.univ.toList, Finset.nodup_toList _, by simp⟩
  (Poly.const f).app ha

namespace OracleTuring

open Turing

/-! ## Tapes as lists -/

/-- The cells to the left of the head, nearest first, and the cells from the head on. -/
abbrev Lists : Type := List (Option Bool) × List (Option Bool)

/-- The symbol in the cell `z`. -/
def cell (p : Lists) (z : ℤ) : Option Bool := if 0 ≤ z then p.2.getD z.toNat none else p.1.getD (-z - 1).toNat none

/-- The symbol `y.1` is written, and the head moves by `y.2`. -/
def move (p : Lists) (y : Option Bool × ℤ) : Lists :=
  if 0 < y.2 then (y.1 :: p.1, p.2.tail)
  else if y.2 < 0 then (p.1.tail, p.1.headD none :: y.1 :: p.2.tail) else (p.1, y.1 :: p.2.tail)

/-- The tape that holds `w`. -/
def holding (w : BitSequence) : Lists := ([], w.map some)

/-- The string from the head to the first blank. -/
def front (p : Lists) : BitSequence := (p.2.takeWhile (·.isSome)).filterMap id

theorem cell_move (p : Lists) (s : Option Bool) (v : SignType) :
    cell (move p (s, v)) = fun z => update (cell p) 0 s (z + v) := by
  funext z
  obtain ⟨l, r⟩ := p
  cases v
  · rcases z with (_ | n) | n <;> simp [cell, move, update_apply]
    grind
  · rcases z with (_ | _ | n) | n <;> simp [cell, move, List.head?_eq_getElem?, update_apply] <;> grind
  · rcases z with n | _ | n <;> simp [cell, move, update_apply] <;> grind

theorem cell_holding (w : BitSequence) : cell (holding w) = tape w := by
  funext z
  cases e : w[z.toNat]? <;> simp [cell, holding, tape, e]

theorem string_cell (p : Lists) : string (cell p) = front p := by
  have cells : ∀ n ≤ (front p).length, cell p n = tape (front p) n := by
    obtain ⟨l, r⟩ := p
    induction r with
    | nil => simp [cell, front, tape]
    | cons s r ih =>
      rintro (_ | n) hn <;> cases s <;> simp_all [cell, front, tape, Int.le_add_one]
  have last : cell p (front p).length = none := (cells _ le_rfl).trans (by simp [tape])
  have blank : ∃ n : ℕ, tape (front p) n = none := ⟨_, cells _ le_rfl ▸ last⟩
  have first : Nat.find blank = (front p).length := by simp [Nat.find_eq_iff, tape]
  have same : Nat.find (p := fun n : ℕ => cell p n = none) ⟨_, last⟩ = Nat.find blank :=
    Nat.find_congr last fun n hn => by rw [cells n hn]
  rw [← string_tape (front p), string, string, dite_eq_left ⟨_, last⟩, dite_eq_left blank, same, first]
  exact List.filterMap_congr fun n hn => cells n (List.mem_range.1 hn).le

theorem leafCount_move_le (p : Lists) (y : Option Bool × ℤ) : leafCount (move p y) ≤ leafCount p + 8 := by
  obtain ⟨_ | _ | _, v⟩ := y <;> obtain ⟨_ | _, _ | _⟩ := p <;> unfold move <;> split_ifs <;> simp [leafCount] <;> omega

/-! ## The run on lists -/

variable {k : ℕ} {Q : Type} (M : OracleTuring k Q)

/-- Configurations with the tapes as lists. -/
abbrev State (k : ℕ) (Q : Type) : Type := (Q ⊕ Bool) × (Fin (k + 3) → Lists)

/-- The entry of the table of `M`; moves are integers. -/
def entry (y : Q × (Fin (k + 3) → Option Bool)) : (Q ⊕ Bool) × (Fin (k + 3) → Option Bool × ℤ) :=
  ((M.next y.1 y.2).1, fun i => (((M.next y.1 y.2).2 i).1, ((M.next y.1 y.2).2 i).2))

/-- One step from the state `q`. -/
def advance (q : Q) (T : Fin (k + 3) → Lists) : State k Q :=
  let y := M.entry (q, fun i => (T i).2.headD none)
  (y.1, fun i => move (T i) (y.2 i))

/-- One step or call. -/
def round (c : State k Q) : Process (functionInterface BitSequence BitSequence) (State k Q) :=
  c.1.elim (fun q => .ret (M.advance q c.2)) fun b => if b then .ret c else
    (Process.query (S := functionInterface BitSequence BitSequence) (front (c.2 2))).bind fun a =>
      .ret (.inl M.resume, update c.2 2 (holding a))

/-- The output, if the machine has halted. -/
def result (c : State k Q) : Option BitSequence :=
  c.1.elim (fun _ => none) fun b => if b then some (front (c.2 0)) else none

/-- The configuration that the lists describe. -/
def cfg (c : State k Q) : Configuration (k + 3) Q Bool := (c.1, fun i => cell (c.2 i))

theorem cfg_advance (q : Q) (T : Fin (k + 3) → Lists) : cfg (M.advance q T) = M.step (cfg (.inl q, T)) := by
  have head (p : Lists) : p.2.headD none = cell p 0 := by cases e : p.2 <;> simp [cell, e]
  simp only [cfg, advance, entry, step, head, cell_move]

theorem play_cfg (n : ℕ) (c : State k Q) :
    M.play n (cfg c) = (Process.iter (fun _ => M.round) c n).bind fun c => .ret (result c) := by
  induction n generalizing c with
  | zero => obtain ⟨_ | _ | _, T⟩ := c <;> simp [cfg, play, Process.iter, result, string_cell]
  | succ n ih =>
    rw [Process.iter_succ', Process.bind_assoc']
    simp only [← ih]
    obtain ⟨q | _ | _, T⟩ := c
    · exact congrArg (M.play n) (M.cfg_advance q T).symm
    · simp [cfg, play, round, Process.query, string_cell, ← cell_holding, comp_update, ← comp_def cell]
    · cases n <;> rfl

/-! ## The run is efficient -/

section
variable [Finite Q] [Enc Q]

theorem exists_leafCount_round_le : ∃ m, ∀ (L : ℕ) (c c' : State k Q),
    (M.round c).CanReturn (fun _ (a : BitSequence) => a.length ≤ L) c' → leafCount c' ≤ leafCount c + (m + 4 * L) := by
  obtain ⟨b, states⟩ := (Set.finite_range fun s : Q ⊕ Bool => leafCount s).bddAbove
  refine ⟨b + (k + 3) * 8, fun L ⟨s, T⟩ c' out => ?_⟩
  have pair {s' : Q ⊕ Bool} {T' : Fin (k + 3) → Lists} (h : leafCount T' ≤ leafCount T + ((k + 3) * 8 + 4 * L)) :
      leafCount (s', T') ≤ leafCount (s, T) + (b + (k + 3) * 8 + 4 * L) := by
    have state : leafCount s' ≤ b := states ⟨s', rfl⟩
    change leafCount s' + leafCount T' ≤ leafCount s + leafCount T + _
    omega
  obtain q | _ | _ := s
  · obtain rfl : c' = M.advance q T := out
    refine pair ((leafCount_fun_le_add T fun i => leafCount_move_le ..).trans ?_)
    simp [Enumeration.list]
  · obtain ⟨a, short, rfl⟩ := out
    have symbol : ∀ s : Option Bool, leafCount s ≤ 4 := by decide
    have answer : leafCount (a.map some) ≤ (a.map some).length * 4 + 1 := leafCount_le_mul fun s _ => symbol s
    refine pair ((leafCount_update_le T 2 _).trans ?_)
    change leafCount T + (1 + leafCount (a.map some)) ≤ _
    rw [List.length_map] at answer
    omega
  · obtain rfl : c' = (.inr true, T) := out
    exact Nat.le_add_right ..

variable [Enc.Injective Q] {Γ : Ctx} {L : Γ.ι → ℕ}

theorem effI_round {c : Γ.ι → State k Q} (hc : Poly Γ c) (hL : PBd Γ L) :
    EffI Γ (fun _ => true) (fun i _ (a : BitSequence) => a.length ≤ L i) fun i => M.round (c i) := by
  have advance {Δ : Ctx} {q T} (hq : Poly Δ q) (hT : Poly Δ T) : Poly Δ fun i => M.advance (q i) (T i) := by
    have entry : Poly Δ fun i => M.entry (q i, fun j => (T i j).2.headD none) := .of_finite _ (by poly)
    poly [OracleTuring.advance, move]
  poly [round, holding, front]

theorem effI_play {τ : Γ.ι → ℕ} {c : Γ.ι → State k Q} (hτ : PolyU Γ τ) (hc : Poly Γ c) (hL : PBd Γ L) :
    EffI Γ (fun _ => true) (fun i _ (a : BitSequence) => a.length ≤ L i) fun i => M.play (τ i) (cfg (c i)) := by
  obtain ⟨m, grows⟩ := M.exists_leafCount_round_le
  let I i j (c' : State k Q) := leafCount c' ≤ leafCount (c i) + j * (m + 4 * L i)
  have kept i j c₁ (_ : j < τ i) (h : I i j c₁) c₂
      (out : (M.round c₁).CanReturn (fun _ (a : BitSequence) => a.length ≤ L i) c₂) :
      I i (j + 1) c₂ := by
    have grown := grows _ _ _ out
    simp only [I, add_one_mul] at h ⊢
    omega
  have small : Small Γ (fun _ => State k Q) fun i c' => ∃ j ≤ τ i, I i j c' := by
    refine .of_le (m := fun i => leafCount (c i) + τ i * (m + 4 * L i)) (by poly) fun i c' ⟨j, hj, h⟩ => h.trans ?_
    gcongr
  have run := EffI.iter' (ex := fun _ => true) (f := fun _ _ => M.round) I hτ hc (fun _ => Nat.le_add_right ..)
    kept small (M.effI_round Poly.var.snd hL.weaken)
  exact (run.bind (.ret (by poly [result, front]))).congr fun i => (M.play_cfg ..).symm

end

/-- As long as the answers are short, a polynomial number of steps is carried out in probabilistic polynomial time. -/
public theorem effI_party [Finite Q] {Γ : Ctx} {τ L : Γ.ι → ℕ} {x : Γ.ι → BitSequence} (hτ : PolyU Γ τ) (hx : Poly Γ x)
    (hL : PBd Γ L) :
    EffI Γ (fun _ => true) (fun i _ (a : BitSequence) => a.length ≤ L i) fun i => M.party (τ i) (x i) := by
  let _ : Enc Q := ⟨fun q => enc (Finite.equivFin Q q)⟩
  have : Enc.Injective Q := ⟨fun _ _ h => (Finite.equivFin Q).injective (Enc.Injective.inj h)⟩
  let start (x r : BitSequence) : State k Q := (.inl M.start, fun j => holding (Turing.tapes x r j))
  refine (EffI.draw (k := fun i r => M.play (τ i) (cfg (start (x i) r))) (.coins hτ)
    (M.effI_play hτ.weaken ?_ hL.weaken)).congr fun i => by simp only [party, cfg, start, cell_holding]
  poly [start, holding]

/-! ## The program -/

/-- The string `s` on the tape for queries is put as the query `ask s`; the answer `y` is written as `write _ y`. -/
def relay {I : Type} {O : I → Type} (ask : BitSequence → I) (write : ∀ q, O q → BitSequence) (s : BitSequence) :
    Process (askSig I O) BitSequence :=
  (Process.query (S := askSig I O) (ask s)).bind fun y => .ret (y.elim [] (write _))

variable [Finite Q] {ι : Type} {α I γ : ι → Type} {O : ∀ i, I i → Type} [∀ i, Enc (α i)] [∀ i, Enc (I i)]
  [∀ i, Enc (γ i)] [∀ i q, Enc (O i q)] {u τ L : ι → ℕ} {x : ∀ i, α i} {w : ι → BitSequence}

section
variable [∀ i, Enc.Injective (γ i)] [∀ i q, Dec (O i q)] {ask : ∀ i, BitSequence → I i}
  {write : ∀ i q, O i q → BitSequence} {read : ∀ i, BitSequence → Option (γ i)} (hτ : PolyU (told u x) τ)
  (hL : PolyU (told u x) L) (hw : Poly (told u x) w) (hask : Poly ((told u x).all fun _ => BitSequence) fun p =>
    ask p.1 p.2.1) (hO : PolyDec ((told u x).all I) fun p => O p.1 p.2.1)
  (hwrite : Poly (((told u x).all I).all fun p => O p.1 p.2.1) fun p => write p.1.1 _ p.2.1)
  (hread : Poly ((told u x).all fun _ => BitSequence) fun p => read p.1 p.2.1)
  {N : ι → ℕ} (hN : PBd (told u x) N) (written : ∀ i q y, leafCount y ≤ L i → (write i q y).length ≤ N i)
include hτ hL hw hask hO hwrite hread hN written

theorem exists_performs : ∃ P : PolyOracleProgram, ∀ i, PerformsText P (u i) (x i) (fun _ => L i) 0
    (((M.party (τ i) (w i)).subst (relay (ask i) (write i))).bind fun o => .ret (o.bind (read i))).given := by
  let ans i : AllowedAnswers (askSig (I i) (O i)) := shortAns fun _ => L i
  have sure i s (_ : True) a (out : (relay (ask i) (write i) s).CanReturn (ans i) a) : List.length a ≤ N i := by
    obtain ⟨_ | y, short, rfl⟩ := out
    exacts [Nat.zero_le _, written i _ y (short y rfl)]
  let Δ := (told u x).query (fun _ => functionInterface BitSequence BitSequence) ⊤
  have outer : Δ.Le (told u x) (·.1) := Ctx.Le.refl.ofQuery
  have query : Δ.Le ((told u x).all I) fun p => ⟨p.1, ask p.1 p.2.1, trivial⟩ :=
    outer.cut (hask.feed outer Poly.query fun _ => trivial) fun _ => trivial
  have small := small_short (Γ := told u x) (O := O) (P := fun _ _ => True) (bd := fun i _ => L i) hL.weaken
  have relayed : EffI Δ (fun _ => true) (fun p => ans p.1) fun p => relay (ask p.1) (write p.1) p.2.1 :=
    .bind (.query (Poly.var.le query) (small.le query)) (.ret (Poly.var.option_elim .nil (hwrite.le query.ext.all)))
  have party := ((M.effI_party hτ hw hN).subst ⊤ (fun _ _ _ => trivial) sure relayed).bind
    (k := fun i o => .ret (o.bind (read i))) (.ret (Poly.var.option_bind (hread.le Ctx.Le.refl.ext.all)))
  obtain ⟨s, -, performs⟩ := EffT.exists_oalg (EffI.given party) hL.weaken (dec_mono hO fun _ _ _ => trivial)
    (.un_const 0)
  exact ⟨_, performs⟩

theorem exists_runs :
    ∃ P : PolyOracleProgram, ∀ i (𝒢 : ∀ q, PMF (O i q)), (∀ q, ∀ y ∈ (𝒢 q).support, leafCount y ≤ L i) →
    let G s := (𝒢 (ask i s)).map (write i _)
    P.Runs (u i) (x i) (RandomFunction.spec fun q => (𝒢 q).map some)
      (fun q => ∃ s, (M.party (τ i) (w i)).Asked (fun s (a : BitSequence) => a ∈ (G s).support) s ∧ q = ask i s) ⊤
      (· = ((M.party (τ i) (w i)).call G).map (·.bind (read i))) := by
  refine (M.exists_performs hτ hL hw hask hO hwrite hread hN written).imp fun P performs i 𝒢 fits => ?_
  intro G
  have whole : RandomFunction.clip (fun _ => L i) (fun q => (𝒢 q).map some) = fun q => (𝒢 q).map some :=
    clip_eq fun q o ho => by
    obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 ho
    rintro _ ⟨rfl⟩
    exact fits q y hy
  have answers s : (relay (ask i) (write i) s).call (fun q => (𝒢 q).map some) = G s := by
    same_draws [relay, Process.call_bind, Process.call_query (S := askSig (I i) (O i))]
  refine (performs i).runs _ _ _ (fun q asked => ?_) (fun _ e => by cases e) _ fun μ _ close => ?_
  · obtain ⟨s, reached, put⟩ := Process.asked_subst (by simpa [Process.asked_bind, Process.Asked] using asked)
    refine ⟨s, reached.mono fun s a out => ?_, by simpa [relay, Process.query, Process.bind, Process.Asked] using put⟩
    rw [← answers, Process.mem_support_call]
    exact out.mono fun _ _ h => by simpa only [whole] using clipped_spec.1 h
  · rw [PMF.eq_of_tv_le_zero close, whole, Process.party_given, Process.call_bind, Process.call_subst, funext answers]
    rfl

end

/-- If the number `τ i` of steps, a bound `L i` and the input `w i` are computed from `(1^(u i), x i)` in polynomial
time, there is a program that, told `u i` and given `x i`, does what `M` does in `τ i` steps on `w i`, with every oracle
whose answers have at most `L i` bits: it puts only queries that `M` may put, and the outputs have the same law. -/
public theorem exists_oalg
    (h : FP (fun i => (UnaryNumber.mk (u i), x i)) fun i => (UnaryNumber.mk (τ i), UnaryNumber.mk (L i), w i)) :
    ∃ P : PolyOracleProgram, ∀ i (G : BitSequence → PMF BitSequence), (∀ s, ∀ a ∈ (G s).support, a.length ≤ L i) →
      P.Runs (I := BitSequence) (O := fun _ => BitSequence) (u i) (x i) (RandomFunction.spec fun s => (G s).map some)
        ((M.party (τ i) (w i)).Asked fun s (a : BitSequence) => a ∈ (G s).support) ⊤
          (· = (M.party (τ i) (w i)).call G) := by
  have bits : PolyU (told u x) fun i => 2 * L i + 1 := ((Poly.un_const 2).un_mul h.poly.snd.fst).un_succ
  obtain ⟨P, runs⟩ := M.exists_runs (O := fun _ _ => BitSequence) (ask := fun _ => id) (write := fun _ _ => id)
    (read := fun _ => some) h.poly.fst bits h.poly.snd.snd .var (.list .bool) .var (.some .var) bits.bd
    fun _ _ a fits => (length_lt_leafCount a).le.trans fits
  refine ⟨P, fun i G short => ?_⟩
  have fits s a (ha : a ∈ (G s).support) : leafCount a ≤ 2 * L i + 1 := by grw [leafCount_bits_le, short s a ha]
  simpa [← Function.id_def, PMF.map_id] using runs i G fits

/-- In particular for `(|x| + u + 2)^c` steps on the string of `x` and answers of at most `(|x| + u + 2)^d` bits. -/
public theorem exists_oalg_pow (c d : ℕ) :
    ∃ P : PolyOracleProgram, ∀ (α : Type) [Enc α] (u : ℕ) (x : α) (G : BitSequence → PMF BitSequence),
    (∀ s, ∀ a ∈ (G s).support, a.length ≤ (bitSize x + u + 2) ^ d) →
      P.Runs (I := BitSequence) (O := fun _ => BitSequence) u x (RandomFunction.spec fun s => (G s).map some) ⊤ ⊤
        (· = (M.party ((bitSize x + u + 2) ^ c) (bitsOf x)).call G) := by
  have ⟨hu, hx⟩ := poly_told (u := Prod.fst) (x := fun i : ℕ × BinaryTree => i.2)
  have size := (hx.bitsOf.un_length.un_add hu).un_add (.un_const 2)
  obtain ⟨P, runs⟩ := M.exists_oalg (Poly.mk (size.un_pow c) (.mk (size.un_pow d) hx.bitsOf)).fp
  refine ⟨P, fun α _ u x G short => ?_⟩
  have tree := (runs (u, enc x) G short).mono (fun _ => subset_rfl) (ok' := ⊤) (fun _ _ => trivial) le_rfl fun _ => id
  exact ⟨tree.halts, tree.total, tree.calls, tree.output⟩

/-- The same for oracles whose answers depend on the earlier queries and answers. -/
public theorem exists_oalg_recalls
    (h : FP (fun i => (UnaryNumber.mk (u i), x i)) fun i => (UnaryNumber.mk (τ i), UnaryNumber.mk (L i), w i)) :
    ∃ P : PolyOracleProgram, ∀ i, P.Halts (u i) (x i) ∧
      ∀ F : List (Σ _ : BitSequence, {a : BitSequence // a.length ≤ L i}) → BitSequence →
        PMF {a : BitSequence // a.length ≤ L i}, P.Outputs (u i) (x i) (Recalls · F) (· = ((M.party (τ i) (w i)).run
          (fun s l => (F l s).map fun a => (a.1, ⟨s, a⟩ :: l)) []).map Prod.fst) := by
  have hL : PolyU (told u x) L := h.poly.snd.fst
  let _ i : Dec {a : BitSequence // a.length ≤ L i} :=
    ⟨fun v => ⟨(dec v : BitSequence).take (L i), List.length_take_le ..⟩,
      fun a => Subtype.ext ((congrArg _ (dec_enc a.1)).trans (List.take_of_length_le a.2))⟩
  have read : PolyDec ((told u x).all fun _ => BitSequence) fun p => {a : BitSequence // a.length ≤ L p.1} :=
    (Poly.list_take_un hL.weaken⁺ (PolyDec.list .bool)).of_enc fun _ => rfl
  obtain ⟨P, performs⟩ := M.exists_performs (O := fun i _ => {a : BitSequence // a.length ≤ L i}) (ask := fun _ => id)
    (write := fun _ _ => Subtype.val) (read := fun _ => some) h.poly.fst ((Poly.un_const 2).un_mul hL).un_succ
    h.poly.snd.snd .var read (Poly.var.of_enc fun _ => rfl) (.some .var) hL.bd fun _ _ a _ => a.2
  refine ⟨P, fun i => ⟨?_, fun F => ?_⟩⟩
  · exact ((performs i).runs (fun _ => .pure none) ⊤ ⊤ (fun _ _ => trivial) (fun _ e => by cases e) ⊤
      fun _ _ _ => trivial).halts
  · have fits (a : {a : BitSequence // a.length ≤ L i}) : leafCount a ≤ 2 * L i + 1 :=
      (leafCount_bits_le a.1).trans (by grw [a.2])
    refine ((performs i).recalls (fun _ => fits) F).mono (fun _ => id) fun μ law => law.trans ?_
    have answers (s : BitSequence) l : (relay id (fun _ => Subtype.val) s).run (fun s l => recalled F l s) l =
        (F l s).map fun a => (a.1, ⟨s, a⟩ :: l) := by
      rw [relay, Process.run_bind, Process.run_query (S := askSig BitSequence fun _ => _), recalled, PMF.bind_map]
      rfl
    simp [Process.run_subst, answers]

/-! ## Queries, answers and outputs that are written objects -/

/-- Given `x i`, an object of `β i` is read from its tree in polynomial time. -/
@[expose] public def _root_.QL.Legible {ι : Type} {α : ι → Type} [∀ i, Enc (α i)] (x : ∀ i, α i) (β : ι → Type)
    [∀ i, Enc (β i)] : Prop :=
  ∃ read : ∀ i, BinaryTree → β i, FP (fun p : ι × BinaryTree => (x p.1, p.2)) (fun p => read p.1 p.2) ∧
    ∀ i y, read i (enc y) = y

public theorem _root_.QL.PolyDec.legible {β : ι → Type} [∀ i, Enc (β i)] [∀ i, Dec (β i)] (h : PolyDec (.given x) β) :
    Legible x β :=
  have input : Poly (.given fun p : ι × BinaryTree => (x p.1, p.2)) fun p => (x p.1, p.2) := .given
  ⟨fun _ => dec, (h.feed input.fst.le_given input.snd).fp, fun _ => dec_enc⟩

theorem asked_of_agree {S : Interface} {β : Type} {t : Process S β} {ans ans' : AllowedAnswers S} {q}
    (agree : ∀ q, t.Asked ans q → ∀ a, ans' q a → ans q a) (h : t.Asked ans' q) : t.Asked ans q := by
  induction t <;> simp only [Process.Asked] at * <;> grind

/-- The same for a machine that writes the strings of its queries `q : I i` and reads the strings of the answers
`y : O i q`; the program returns `y` when the machine writes the string of `y`. -/
public theorem exists_oalg_written
    (h : FP (fun i => (UnaryNumber.mk (u i), x i)) fun i => (UnaryNumber.mk (τ i), UnaryNumber.mk (L i), w i))
    (hI : Legible (fun i => (UnaryNumber.mk (u i), x i)) I)
    (hO : Legible (fun p : Σ i, I i => ((UnaryNumber.mk (u p.1), x p.1), p.2)) fun p => O p.1 p.2) :
    ∃ P : PolyOracleProgram, ∀ i (𝒢 : ∀ q, PMF (O i q)) (G : BitSequence → PMF BitSequence),
      (∀ q, G (bitsOf q) = (𝒢 q).map bitsOf) → (∀ q, ∀ y ∈ (𝒢 q).support, bitSize y ≤ L i) →
      let asked := (M.party (τ i) (w i)).Asked fun s (a : BitSequence) => a ∈ (G s).support
      (∀ s, asked s → ∃ q : I i, s = bitsOf q) → ∀ (γ : Type) [Enc γ] [Enc.Injective γ],
        P.Runs (u i) (x i) (RandomFunction.spec fun q => (𝒢 q).map some) (fun q => asked (bitsOf q)) ⊤
          fun μ => ∀ y : γ, μ (some y) = (M.party (τ i) (w i)).call G (some (bitsOf y)) := by
  obtain ⟨readI, queries, readI_enc⟩ := hI
  obtain ⟨readO, answers, readO_enc⟩ := hO
  let _ i q : Dec (O i q) := ⟨readO ⟨i, q⟩, readO_enc ⟨i, q⟩⟩
  have hL : PolyU (told u x) L := h.poly.snd.fst
  let ask i (s : BitSequence) : I i := readI i (.parse s)
  have hask : Poly ((told u x).all fun _ => BitSequence) fun p => ask p.1 p.2.1 :=
    queries.poly.le (Δ := (told u x).all fun _ => BitSequence) (φ := fun p => (p.1, .parse p.2.1))
      (Poly.given.weaken.mk Poly.var.val_parse).le_given
  have hO : PolyDec ((told u x).all I) fun p => O p.1 p.2.1 :=
    answers.poly.le (Δ := ((told u x).all I).all fun _ => BinaryTree) (φ := fun p => (⟨p.1.1, p.1.2.1⟩, p.2.1))
      ((Poly.given.weaken.mk .var).weaken.mk .var).le_given
  let read (s : BitSequence) : Option BinaryTree := if (BinaryTree.parse s).prefixCode = s then some (.parse s)
    else none
  have hread : Poly ((told u x).all fun _ => BitSequence) fun p => read p.2.1 :=
    (Poly.var.val_parse.val_prefixCode.eq .var).ite' Poly.var.val_parse.some .none
  obtain ⟨P, runs⟩ := M.exists_runs (write := fun _ _ => bitsOf) (read := fun _ => read) h.poly.fst hL h.poly.snd.snd
    hask hO Poly.var.bitsOf hread ((PBd.const 2).mul hL.bd) fun _ _ y fits => by have := length_bitsOf y; omega
  refine ⟨P, fun i 𝒢 G written short => ?_⟩
  intro asked legible γ _ _
  have ask_bitsOf (q : I i) : ask i (bitsOf q) = q := (congrArg _ (BinaryTree.parse_prefixCode _)).trans (readI_enc ..)
  have agree s (hs : asked s) : (𝒢 (ask i s)).map bitsOf = G s := by
    obtain ⟨q, rfl⟩ := legible s hs
    rw [written, ask_bitsOf]
  have trees := runs i 𝒢 fun q y hy => (leafCount_le_length_bitsOf y).trans (short q y hy)
  dsimp only at trees
  rw [← Process.call_congr_on (fun _ _ => id) fun s hs => (agree s hs).symm] at trees
  refine ⟨trees.halts, trees.total, trees.calls.mono (fun _ => subset_rfl) fun l hl => ⟨le_top, fun q hq => ?_⟩,
    fun κ input given 𝒪 obeys => ?_⟩
  · obtain ⟨s, reached, rfl⟩ := hl.2 q hq
    replace reached : asked s := asked_of_agree (fun s hs _ => agree s hs ▸ id) reached
    obtain ⟨q, rfl⟩ := legible s reached
    rwa [ask_bitsOf]
  · obtain ⟨_, rfl, prob⟩ := trees.output κ input given 𝒪 obeys
    refine ⟨_, fun y => (map_decoded _ y).trans ?_, fun y => (prob (enc y)).trans (map_decoded _ y).symm⟩
    have reads (o : Option BitSequence) : some (enc y) = o.bind read ↔ some (bitsOf y) = o := by
      obtain _ | s := o
      · simp
      · refine ⟨fun e => ?_, fun e => by simp [read, ← Option.some.inj e, bitsOf]⟩
        obtain ⟨spelt, tree⟩ := Option.ite_none_right_eq_some.1 e.symm
        rw [← spelt, Option.some.inj tree, bitsOf]
    simp [PMF.map_apply, reads]

end OracleTuring

end QL
