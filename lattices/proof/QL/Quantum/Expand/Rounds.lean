/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.Expand.Records
public import QL.Quantum.Texts.Calls.Typed
import QL.Data.Index.Strings
import QL.Quantum.Listing.Read.Kinds
import QL.Comb.List.Blocks
import QL.Num.Bits.Basic

/-! # The lines of a template, round by round; what a round needs is computed in polynomial time -/

public section

namespace QL.Expand

open Crypto Common

/-! ## The rounds -/

section
variable {w r n : ℕ} (F : Frame) {G : Type} [Gates G] [Enc G]

/-- The short list and the long piece number `φ` of a step. -/
@[expose] def Frame.third (s : Template.Step w r G) (φ : ℕ) : List (List ℕ) × Long :=
  if φ = 0 then (F.parts s).1 else if φ = 1 then (F.parts s).2.1 else ((F.parts s).2.2, .none)

/-- The short list and the long piece number `φ` of gates that are followed by any step. -/
@[expose] def Frame.thirds (u : List (Template.Step w r G)) (φ : ℕ) : List (List ℕ) × Long :=
  (u.flatMap fun s => (F.third s φ).1, u.getLast?.elim .none fun s => (F.third s φ).2)

/-- What the round number `i` writes: first the head, then three rounds for each group `u j` of steps. -/
@[expose] def Frame.round (u : ℕ → List (Template.Step w r G)) (i : ℕ) : List (List ℕ) × Long :=
  if i = 0 then (F.head, .none) else F.thirds (u ((i - 1) / 3)) ((i - 1) % 3)

section
variable {F} {u : List (Template.Step w r G)} (gates : ∀ s ∈ u.dropLast, isOther s = false)
include gates

private theorem thirds_eq (C : List (Placed n G)) : let f φ := (F.thirds u φ).1 ++ F.long C (F.thirds u φ).2
    f 0 ++ f 1 ++ f 2 = u.flatMap (F.piece C) := by
  induction u with
  | nil => rfl
  | cons s u ih =>
    rcases u with _ | ⟨s', u⟩
    · simp [Frame.thirds, Frame.third, Frame.piece, Frame.long]
    obtain ⟨g⟩ | _ | _ | _ := s
    · rw [List.flatMap_cons, ← ih fun s hs => gates s (.tail _ hs)]
      simp [Frame.thirds, Frame.third, Frame.parts.eq_1, Frame.piece, Frame.long.eq_1]
    all_goals cases gates _ (.head _)

theorem length_thirds {y φ : ℕ} (last : ∀ s ∈ u, (F.third s φ).1.length ≤ y) :
    (F.thirds u φ).1.length ≤ u.length + y := by
  induction u with
  | nil => simp [Frame.thirds]
  | cons s u ih =>
    rcases u with _ | ⟨s', u⟩
    · simpa [Frame.thirds] using le_add_left (last s (.head _))
    have := ih (fun s hs => gates s (.tail _ hs)) fun s hs => last s (.tail _ hs)
    obtain ⟨g⟩ | _ | _ | _ := s
    · have : (F.third (.gate g : Template.Step w r G) φ).1.length ≤ 1 := by
        unfold Frame.third
        split_ifs <;> simp [Frame.parts]
      simp only [Frame.thirds, List.flatMap_cons, List.length_append, List.length_cons] at *
      omega
    all_goals cases gates _ (.head _)

end

theorem Frame.flatMap_round (C : List (Placed n G)) {u : ℕ → List (Template.Step w r G)} {R : ℕ}
    (gates : ∀ j < R, ∀ s ∈ (u j).dropLast, isOther s = false) :
    (List.range (3 * R + 1)).flatMap (fun i => (F.round u i).1 ++ F.long C (F.round u i).2) =
      F.head ++ ((List.range R).flatMap u).flatMap (F.piece C) := by
  induction R with
  | zero => simp [round, long]
  | succ R ih =>
    rw [List.range_succ (n := R), List.flatMap_append, List.flatMap_append, ← List.append_assoc,
      ← ih fun j hj => gates j (by omega), List.flatMap_singleton, ← thirds_eq (gates R R.lt_succ_self),
      show 3 * (R + 1) + 1 = 3 * R + 1 + 3 from rfl, List.range_add]
    simp [round, List.range_succ, Nat.add_assoc, Nat.mul_add_div]

/-- The seven lines that describe a long piece: its kind and numbers, the first pattern, the increments. -/
@[expose] def Frame.orders (ω : ℕ) : Long → List (List ℕ)
  | .none => []
  | .copy inv k => copyOrders inv (F.a + F.o) (F.port 0) (2 ^ (64 * ω) + F.hidden k 0 - (F.a + F.o)) 0 0 0
  | .chain back k => [bif back then 4 else 3, 0, 0, 0, F.w] :: F.link k 0 ++ [[0, 0, 1], [0, 0, 1, 1, 1], [0, 0, 1]]
  | .swap c k k' => [3, 0, 0, 0, F.w] :: F.exchange c k k' 0 ++ [[0, 0, 1, 1], [0, 0, 0, 1, 1], [0, 0, 1, 1]]

end

/-- The binary digits of `n` records for the lines `l`. -/
@[expose] def spelt (ρ ω n : ℕ) (l : List (List ℕ)) : List Bool := (List.range (n * (ρ * (64 * ω)))).map fun k =>
  ((l.getD (k / (ρ * (64 * ω))) []).getD (k % (ρ * (64 * ω)) / (64 * ω)) 0).testBit (k % (ρ * (64 * ω)) % (64 * ω))

theorem getD_spelt {ρ ω n i k j : ℕ} (l : List (List ℕ)) (hi : i < n) (hk : k < ρ) (hj : j < 64 * ω) :
    (spelt ρ ω n l).getD (j + 64 * ω * k + ρ * (64 * ω) * i) false = ((l.getD i []).getD k 0).testBit j := by
  have inner : j + 64 * ω * k < ρ * (64 * ω) := by nlinarith
  have outer : j + 64 * ω * k + ρ * (64 * ω) * i < n * (ρ * (64 * ω)) := by
    nlinarith [Nat.mul_le_mul_right (ρ * (64 * ω)) hi]
  rw [spelt, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range outer, Option.map_some,
    Option.getD_some]
  simp only [Nat.add_mul_div_left _ _ (Nat.zero_lt_of_lt inner), Nat.div_eq_of_lt inner, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt inner, Nat.add_mul_div_left _ _ (Nat.zero_lt_of_lt hj), Nat.div_eq_of_lt hj, Nat.mod_eq_of_lt hj,
    Nat.zero_add]

/-- The digits of `L` records for the lines `p.1` and of seven records for the lines `p.2`. -/
abbrev sheet (ρ ω L : ℕ) (p : List (List ℕ) × List (List ℕ)) : List Bool := spelt ρ ω (L + 7) (p.1.takeD L [] ++ p.2)

/-! ## A step is found in the blocks -/

section
variable {α : Type}

/-- The member number `i` of the list that the blocks unroll to. -/
@[expose] def pick (B : List (ℕ × List α)) (i : ℕ) : Option α := (List.range B.length).findSome? fun j =>
  let s := ((B.take j).map fun b => b.1 * b.2.length).sum
  let b := B.getD j (0, [])
  if s ≤ i ∧ i - s < b.1 * b.2.length then b.2[(i - s) % b.2.length]? else none

private theorem getElem?_flatten_replicate (k : ℕ) (l : List α) {i : ℕ} (h : i < k * l.length) :
    (List.replicate k l).flatten[i]? = l[i % l.length]? := by
  rw [List.flatten_eq_flatMap, List.getElem?_flatMap_div (k := l.length) (by simp) (Nat.pos_of_lt_mul_left h)]
  simp [Nat.div_lt_of_lt_mul (mul_comm k _ ▸ h)]

theorem pick_eq (B : List (ℕ × List α)) (i : ℕ) :
    pick B i = (B.flatMap fun b => (List.replicate b.1 b.2).flatten)[i]? := by
  induction B generalizing i with
  | nil => rfl
  | cons b B ih =>
    have len : (List.replicate b.1 b.2).flatten.length = b.1 * b.2.length := by simp
    rw [List.flatMap_cons, List.getElem?_append, len, ← ih, pick, List.length_cons, List.range_succ_eq_map,
      List.findSome?_cons, List.findSome?_map]
    by_cases h : i < b.1 * b.2.length
    · have pos : 0 < b.2.length := Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt h)
      rw [ite_eq_left h, getElem?_flatten_replicate _ _ h]
      simp [h, Nat.mod_lt _ pos]
    · simp only [List.take_zero, List.map_nil, List.sum_nil, Nat.sub_zero, List.getD_cons_zero, h, and_false, ite_false]
      refine congrArg (List.findSome? · _) (funext fun j => ?_)
      simp only [Function.comp, List.take_succ_cons, List.map_cons, List.sum_cons, List.getD_cons_succ, Nat.sub_sub]
      exact if_congr (by omega) rfl rfl

end

/-! ## Polynomial time -/

variable {G : Type} [Gates G] [Enc G]

/-- A step as numbers. -/
private def raw {w r : ℕ} : Template.Step w r G →
    (BinaryTree × List ℕ) ⊕ (Bool × List ℕ × List ℕ × ℕ) ⊕ (ℕ × ℕ) ⊕ ℕ × ℕ × ℕ
  | .gate g => .inl (enc g.gate, (List.ofFn g.qubit).map (·.1))
  | .call b ins outs k => .inr (.inl (b, ins.map (·.1), outs.map (·.1), k))
  | .zero k t => .inr (.inr (.inl (k, t)))
  | .swap c k k' => .inr (.inr (.inr (c, k, k')))

section
variable {Γ : Ctx} {w r ω φ : Γ.ι → ℕ} {s : ∀ i, Template.Step (w i) (r i) G} {F : Γ.ι → Frame}

private theorem poly_raw (h : Poly Γ s) : Poly Γ fun i => raw (s i) := by
  refine (poly_template_view h).of_enc fun i => ?_
  have val {n} (l : List (Fin n)) : enc l = enc (l.map (·.1)) := by induction l <;> simp [*]; rfl
  cases s i with
  | gate g => exact congrArg (fun x => BinaryTree.nil ⫶ _ ⫶ x) (val _)
  | call => exact congrArg₂ (fun x y => _ ⫶ BinaryTree.nil ⫶ _ ⫶ x ⫶ y ⫶ _) (val _) (val _)
  | _ => rfl

/-- The numbers of a frame are known. -/
structure Known (Γ : Ctx) (F : Γ.ι → Frame) : Prop where
  a : Poly Γ fun i => (F i).a
  o : Poly Γ fun i => (F i).o
  w : Poly Γ fun i => (F i).w
  r : Poly Γ fun i => (F i).r
  t : PolyU Γ fun i => (F i).t
  code : ∀ n, Poly Γ fun i => (F i).code n

private theorem poly_third (hF : Known Γ F) (hω : PolyU Γ ω) (hs : Poly Γ s) (hφ : Poly Γ φ) :
    Poly Γ fun i => ((F i).third (s i) (φ i)).map id ((F i).orders (ω i)) := by
  obtain ⟨ha, ho, hw, hr, ht, code⟩ := hF
  refine (Poly.sum_elim
    (f := fun i g => if φ i = 0 then ([1 :: g.1.prefixCode.foldr Nat.bit 0 :: g.2.map (F i).wire], []) else ([], []))
    (g := fun i => Sum.elim
      (fun c => if φ i = 0 then ((F i).plug (c.2.1 ++ c.2.2.1), (F i).orders (ω i) (.copy c.1 c.2.2.2))
        else if φ i = 1 then ([], []) else (((F i).plug (c.2.1 ++ c.2.2.1)).reverse, []))
      (Sum.elim (fun c => if φ i = 0 then ([(F i).not₁ ((F i).conj 0)], (F i).orders (ω i) (.chain false c.1))
          else if φ i = 1 then ([(F i).cnot ((F i).conj (F i).w) ((F i).wire c.2)],
            (F i).orders (ω i) (.chain true c.1))
          else ([(F i).not₁ ((F i).conj 0)], []))
        fun c => if φ i = 0 then ([], (F i).orders (ω i) (.swap c.1 c.2.1 c.2.2)) else ([], [])))
    (poly_raw hs) ?_ ?_).congr fun i => ?_
  · have number := (Poly.var (Γ := Γ) (α := fun _ => BinaryTree × List ℕ)
      (P := fun i g => raw (s i) = .inl g)).fst.val_prefixCode.nat_ofBits
    poly [Frame.wire, Frame.port]
  · poly [Frame.plug, Frame.orders, copyOrders, Frame.link, Frame.exchange, Frame.hidden, Frame.conj, Frame.wire,
      Frame.port, Frame.not₁, Frame.cnot, Frame.toffoli]
  · cases s i <;> simp only [Frame.third, raw, Frame.parts, Sum.elim_inl, Sum.elim_inr] <;> split_ifs <;>
      simp [gateLine, gateNumber, natOfBits, bitsOf_eq, Frame.orders, List.map_ofFn, Function.comp_def]

variable {n L : Γ.ι → ℕ}

private theorem Known.head (hF : Known Γ F) : Poly Γ fun i => (F i).head := by
  obtain ⟨ha, ho, hw, hr, ht, -⟩ := hF
  poly [Frame.head, Frame.further, Frame.wire, Frame.port]

local_rules [weaken] Known

theorem poly_pick {α : Γ.ι → Type} [∀ i, Enc (α i)] {B : ∀ i, List (ℕ × List (α i))} (hB : Poly Γ B) (hn : Poly Γ n) :
    Poly Γ fun i => pick (B i) (n i) := by poly [pick]

theorem poly_round {u : ∀ i, ℕ → List (Template.Step (w i) (r i) G)} (hF : Known Γ F) (hω : PolyU Γ ω) (hn : Poly Γ n)
    (hu : Poly Γ fun i => u i ((n i - 1) / 3)) :
    Poly Γ fun i => ((F i).round (u i) (n i)).map id ((F i).orders (ω i)) := by
  have third {P} := poly_third (Γ := Γ.ext (fun i => Template.Step (w i) (r i) G) P) hF.weaken hω.weaken .var
    (φ := fun p => (n p.1 - 1) % 3) (by poly)
  let parts i := (u i ((n i - 1) / 3)).map fun s => ((F i).third s ((n i - 1) % 3)).map id ((F i).orders (ω i))
  have group : Poly Γ fun i => ((parts i).flatMap (·.1), (parts i).getLast?.elim [] (·.2)) :=
    Poly.share (a := parts) (hu.list_map third) fun parts => .mk (parts.list_flatMap (f := fun _ x => x.1) Poly.var.fst)
      (.option_elim (b := fun _ => []) (f := fun _ x => x.2) parts.list_getLast? (.nil (α := fun _ => List ℕ))
        Poly.var.snd)
  refine ((hn.eq (.const 0)).ite' (hF.head.mk .nil) group).congr fun i => ?_
  rw [Frame.round]
  split
  · rfl
  · refine Prod.ext (List.flatMap_map ..) ?_
    simp only [parts, Frame.thirds, Prod.map, List.getLast?_map]
    cases List.getLast? _ <;> rfl

theorem poly_sheet {p : Γ.ι → List (List ℕ) × List (List ℕ)} (ρ : ℕ) (hω : PolyU Γ ω) (hL : PolyU Γ L)
    (hp : Poly Γ p) : Poly Γ fun i => sheet ρ (ω i) (L i) (p i) := by
  have short := Poly.list_takeD hL hp.fst .nil
  poly [spelt]

end

/-! ## The two programs -/

/-- What the programs are given, in rows of `n` bits: a query, the lines number `0, …, κ` of `l`, a string. -/
structure Given (I : Type) [Enc I] (x : ℕ) : Type where
  (n ω κ : ℕ)
  y : I
  l : List (List ℕ)
  s : List Bool
  pos : 0 < ω
  fits : (bitsOf y).length ≤ n
  room : (κ + 1) * ((5 + x) * (64 * ω)) ≤ n

namespace Given

variable {I : Type} [Enc I] {x : ℕ} (g : Given I x)

/-- The four rows. -/
@[expose] def rows : List Bool := List.ofFn (padTo g.n (bitsOf g.y)) ++
  List.ofFn (padTo g.n (spelt (5 + x) g.ω (g.κ + 1) g.l)) ++ List.ofFn (padTo g.n g.s) ++
    List.ofFn (padTo g.n (.replicate g.ω true))

theorem length_rows : g.rows.length = g.n * 4 := by simp [rows]; omega

theorem number_le : 64 * g.ω ≤ g.n :=
  ((Nat.le_mul_of_pos_left _ (by omega)).trans (Nat.le_mul_of_pos_left _ g.κ.succ_pos)).trans g.room

/-- The number at the place `k` of the line `j`, as a record holds it. -/
@[expose] def entry (j k : ℕ) : ℕ := (g.l.getD j []).getD k 0 % 2 ^ (64 * g.ω)

end Given

private theorem prefix_padTo {n : ℕ} {l : List Bool} (h : l.length ≤ n) : l <+: List.ofFn (padTo n l) :=
  ofFn_padTo h ▸ List.prefix_append ..

private theorem digits_spelt {ρ ω L i k : ℕ} (l : List (List ℕ)) (hi : i < L) (hk : k < ρ) :
    ((spelt ρ ω L l).drop ((i * ρ + k) * (64 * ω))).take (64 * ω) = lowBits (64 * ω) ((l.getD i []).getD k 0) := by
  have inside : (i * ρ + k + 1) * (64 * ω) ≤ L * (ρ * (64 * ω)) :=
    mul_assoc L .. ▸ Nat.mul_le_mul_right _ (by nlinarith)
  rw [Nat.succ_mul] at inside
  refine List.ext_getElem (by simp [spelt, lowBits]; omega) fun j _ hj => ?_
  replace hj : j < 64 * ω := by simpa [lowBits] using hj
  have split : (i * ρ + k) * (64 * ω) + j = j + 64 * ω * k + ρ * (64 * ω) * i := by ring
  simp only [lowBits, List.getElem_take, List.getElem_drop, List.getElem_map, List.getElem_range, split]
  exact (List.getElem_eq_getD false).trans (getD_spelt l hi hk hj)

section
variable {ι I : Type} [Enc I] {x : ℕ} (g : ι → Given I x)

/-- The situation of the two programs. -/
abbrev seeing : Ctx := .given fun i => (g i).rows

theorem reads_length : PolyU (seeing g) fun i => (g i).n :=
  ((Poly.given (x := fun i => (g i).rows)).un_length.un_div (.const 4)).congr fun i =>
    congrArg _ (by simp [Given.length_rows])

theorem reads_query : Poly (seeing g) fun i => (g i).y := (Poly.given (x := fun i => (g i).rows)).of_prefix fun i =>
  (prefix_padTo (g i).fits).trans (by simp only [Given.rows, List.append_assoc, List.prefix_append])

private theorem reads_string : Poly (seeing g) fun i => List.ofFn (padTo (g i).n (g i).s) :=
  have n := reads_length g
  (n.list_take_un (n.list_drop_un (n.list_drop_un .given))).congr fun i => by simp [Given.rows]

theorem reads_words : PolyU (seeing g) fun i => (g i).ω := by
  have n := reads_length g
  refine ((n.list_drop_un (n.list_drop_un (n.list_drop_un .given))).list_filter (q := fun _ b => b)
    .var).un_length.congr fun i => congrArg _ ?_
  have fits : (List.replicate (g i).ω true).length ≤ (g i).n := by
    have := (g i).number_le
    simp
    omega
  simp [Given.rows, ofFn_padTo fits]

/-- The numbers in the lines that are shown are read. -/
theorem reads_entry {Δ : Ctx} {φ : Δ.ι → ι} (le : Δ.Le (seeing g) φ) {j : Δ.ι → ℕ} (hj : Poly Δ j)
    (shown : ∀ i, j i ≤ (g (φ i)).κ) {k : ℕ} (hk : k < 5 + x) : Poly Δ fun i => (g (φ i)).entry (j i) k := by
  have rest := ((reads_length g).list_drop_un .given).le le
  have words : PolyU Δ fun i => (g (φ i)).ω := (reads_words g).le le
  have bits := (Poly.un_const 64).un_mul words
  have start : Poly Δ fun i => (j i * (5 + x) + k) * (64 * (g (φ i)).ω) := by poly
  refine (poly_natOfBits (bits.list_take_un (start.list_drop rest))).congr fun i => ?_
  replace shown := Nat.lt_succ_of_le (shown i)
  generalize g (φ i) = g, j i = j at shown ⊢
  obtain ⟨t, e⟩ := prefix_padTo (n := g.n) (l := spelt (5 + x) g.ω (g.κ + 1) g.l) (by simpa [spelt] using g.room)
  have inside : (j * (5 + x) + k) * (64 * g.ω) + 64 * g.ω ≤ (spelt (5 + x) g.ω (g.κ + 1) g.l).length := by
    simp only [spelt, List.length_map, List.length_range, ← Nat.succ_mul, ← mul_assoc (g.κ + 1)]
    exact Nat.mul_le_mul_right _ (by nlinarith)
  rw [Given.rows, List.append_assoc, List.append_assoc, List.drop_left' (by simp), ← e, List.append_assoc,
    List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by rw [List.length_drop]; omega),
    digits_spelt _ shown hk, Given.entry, natOfBits_lowBits]

end

/-- A string that is computed from four rows of `n` bits is written by a program within `(n + 2) ^ C` steps. -/
theorem exists_code {ι : Type} {n : ι → ℕ} {x f : ι → List Bool} (len : ∀ i, (x i).length = n i * 4)
    (h : Poly (.given x) f) : ∃ᵈ (c : BinaryTree) (C : ℕ), ∀ i J, (n i + 2) ^ C ≤ J → answer c J (x i) = f i := by
  obtain ⟨c, t, ht, run⟩ := h.1
  obtain ⟨d, hd⟩ := ht.exists_le
  refine ⟨c, 4 * d, fun i J hJ => ?_⟩
  have size : leafCount (x i) + 2 ≤ (n i + 2) ^ 4 := by
    have := leafCount_bits_le (x i)
    calc _ ≤ 8 * (n i + 2) := by rw [len] at this; omega
      _ ≤ (n i + 2) ^ 3 * (n i + 2) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.le_add_left 2 _) 3)
  have := (run i).mono ((hd i).trans (((Nat.pow_le_pow_left size d).trans_eq (pow_mul ..).symm).trans hJ))
  simp only [enc_bits] at this
  rw [this.answer_eq, BinaryTree.unbits_bits]

section
variable {I : Type} [Enc I] {x : ℕ} (ok : Given I x → Prop) (turn : Given I x → ℕ → List (List ℕ) × List (List ℕ))
  (w : I → ℕ)

/-- Within `(n + 2) ^ C` steps, the program `c 0` writes the short list and the orders `turn g i` of the round `i`, and
`c 1` the answer for the guest: the first `w y` outcomes. -/
structure Writes (c : Fin 2 → BinaryTree) (C : ℕ) : Prop where
  round : ∀ g i J, ok g → i < 2 ^ (64 * g.ω) → g.s = lowBits (64 * g.ω) i → (g.n + 2) ^ C ≤ J →
    answer (c 0) J g.rows = sheet (5 + x) g.ω (3 * g.n + 1) (turn g i)
  reply : ∀ (g : Given I x) J, w g.y ≤ g.s.length → g.s.length ≤ g.n → (g.n + 2) ^ C ≤ J →
    answer (c 1) J g.rows = bitsOf (g.s.take (w g.y))

variable {ok turn w}

theorem exists_writes (rounds : ∀ {ι : Type} (g : ι → Given I x) {i : ι → ℕ}, (∀ j, ok (g j)) → Poly (seeing g) i →
      Poly (seeing g) fun j => turn (g j) (i j))
    (outcomes : ∀ {Γ : Ctx} {y : Γ.ι → I}, Poly Γ y → PolyU Γ fun j => w (y j)) :
    ∃ᵈ (c₀ : BinaryTree) (c₁ : BinaryTree) (C : ℕ), Writes ok turn w ![c₀, c₁] C := by
  let ι := {p : Given I x × ℕ // ok p.1 ∧ p.2 < 2 ^ (64 * p.1.ω) ∧ p.1.s = lowBits (64 * p.1.ω) p.2}
  let g (i : ι) := i.1.1
  have count := (poly_natOfBits (((Poly.un_const 64).un_mul (reads_words g)).list_take_un (reads_string g))).congr
    (a' := fun i : ι => i.1.2) fun i => by
    obtain ⟨t, e⟩ := prefix_padTo (n := i.1.1.n) (l := i.1.1.s) (by simpa [i.2.2, lowBits] using i.1.1.number_le)
    rw [← e, List.take_left' (by simp [g, i.2.2, lowBits]), i.2.2.2, natOfBits_lowBits,
      Nat.mod_eq_of_lt i.2.2.1]
  obtain ⟨c₀, C₀, round⟩ := exists_code (fun i => (g i).length_rows) (poly_sheet (5 + x) (reads_words g)
    ((Poly.un_const 3).un_mul (reads_length g)).un_succ (rounds g (·.2.1) count))
  let g' (i : {g : Given I x // w g.y ≤ g.s.length ∧ g.s.length ≤ g.n}) := i.1
  obtain ⟨c₁, C₁, reply⟩ := exists_code (fun i => (g' i).length_rows) (f := fun i => bitsOf (i.1.s.take (w i.1.y)))
    (((outcomes (reads_query g')).list_take_un (reads_string g')).enc.val_prefixCode.congr fun i => by
      obtain ⟨t, e⟩ := prefix_padTo i.2.2
      rw [← e, List.take_append_of_le_length i.2.1]; rfl)
  have le {n C C' J : ℕ} (h : (n + 2) ^ C' ≤ J) (hC : C ≤ C') : (n + 2) ^ C ≤ J :=
    (Nat.pow_le_pow_right (by omega) hC).trans h
  exact ⟨c₀, c₁, C₀ + C₁, fun g i J ok hi hs hJ => round ⟨(g, i), ok, hi, hs⟩ J (le hJ (Nat.le_add_right ..)),
    fun g J h h' hJ => reply ⟨g, h, h'⟩ J (le hJ (Nat.le_add_left ..))⟩

end

/-! ## The programs for templates -/

variable [Gates.Matrices G] [Letters G] {x : ℕ}

/-- The frame: the lengths of the registers stand in the first line of the given circuit. -/
abbrev Given.frame (g : Given (Template G) x) : Frame :=
  ⟨g.entry 0 2, g.entry 0 3, g.entry 0 4, g.y.registerCount, g.y.qubits, flipCode G⟩

/-- The short list and the orders of a round; each step is a group. -/
abbrev Given.turn (g : Given (Template G) x) (i : ℕ) : List (List ℕ) × List (List ℕ) :=
  (g.frame.round (g.y.steps[·]?.toList) i).map id (g.frame.orders g.ω)

variable [Letters.Fast G]

theorem reads_frame {ι : Type} (g : ι → Given (Template G) x) : Known (seeing g) fun i => (g i).frame := by
  have T := reads_query g
  have length (k) (hk : k < 5 + x) := reads_entry g .refl (.const 0) (fun _ => Nat.zero_le _) hk
  have code (n) : Poly (seeing g) fun _ => flipCode G n :=
    (Letters.Fast.letter (G := G) (.const (flipGate n))).enc.val_tl.val_prefixCode.nat_ofBits.congr fun _ => by
      rw [flipCode, gateNumber, natOfBits, bitsOf_eq, ← show some (flipLetter G n) = _ from Option.some_get _]
      rfl
  exact ⟨length 2 (by omega), length 3 (by omega), length 4 (by omega), (polyU_template_r T).toPoly,
    polyU_template_w T, code⟩

variable (G x) in
theorem exists_writes_turn : ∃ᵈ (c₀ : BinaryTree) (c₁ : BinaryTree) (C : ℕ),
    Writes (I := Template G) (x := x) ⊤ Given.turn (·.qubits) ![c₀, c₁] C := by
  refine exists_writes (fun g i _ count => poly_round (reads_frame g) (reads_words g) count ?_) polyU_template_w
  refine (Poly.option_elim (b := fun _ => []) (f := fun _ s => [s]) (poly_pick (poly_blocks (reads_query g))
    (n := fun j => (i j - 1) / 3) (by poly)) .nil (Poly.var.cons .nil)).congr fun j => ?_
  rw [pick_eq, ← Template.steps]
  cases (g j).y.steps[(i j - 1) / 3]? <;> rfl

end QL.Expand
