/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.Expand.Laws
public import Crypto.Lang.Program.Sizes
public import QL.Machine.Text.Tail
public import QL.Gauss.Form.SamplingInstance
public import QL.Text.Party.Laws
import Crypto.Lang.Program.Overhead
import QL.Close.Format.Printed

/-! # The host as one text for all levels; its time; two ways to tell the sizes -/

public section

namespace QL.Expand

open Crypto Crypto.Lang Crypto.Asm Common Machine

/-! ## The sizes are read off the level -/

/-- How the sizes are computed from the level. -/
structure Level : Type where
  (words query seen spare number given rounds parts : LenExpr)

/-- The number of steps of the tree machine: a power of the length of a row, and the length of an answer. -/
@[expose] def Level.steps (L : Level) (x C : ℕ) : LenExpr :=
  .add (.pow (.add (.add (.add (.mul (.const 64) L.seen) L.spare) (.mul (.add L.words (.const 1))
    (.mul (.const (5 + x)) (.mul (.const 64) L.number)))) (.const 2)) (C + 4)) (.mul (.const 64) L.query)

/-- The sizes are read off the level `Λ`, by arithmetic on small numbers. -/
structure Reads (L : Level) (x C Λ : ℕ) (D : Dims) : Prop where
  words : L.words.eval Λ = D.κ
  query : L.query.eval Λ = D.V
  seen : L.seen.eval Λ = D.U
  spare : L.spare.eval Λ = D.P
  extra : (LenExpr.const x).eval Λ = D.x
  number : L.number.eval Λ = D.ω
  steps_eq : D.J = (D.n + 2) ^ (C + 4) + 64 * D.V
  given : L.given.eval Λ = D.G
  rounds : L.rounds.eval Λ = D.N
  parts : L.parts.eval Λ = D.K
  reach : ∀ e ∈ [L.words, L.query, L.seen, L.spare, L.number, L.given, L.rounds, L.parts], e.reach Λ ≤ 8 * Λ + 64 + D.J
  level : Λ ≤ D.N + D.G + 2 * D.κ + 1

variable {L : Level} {e x C Λ Λ' : ℕ} {D D' : Dims} (h : Reads L x C Λ D) (h' : Reads L x C Λ' D')

include h in
/-- The number of steps of the tree machine. -/
theorem Reads.steps : (L.steps x C).eval Λ = D.J := by
  have extra : x = D.x := h.extra
  simp only [h.steps_eq, Level.steps, LenExpr.eval, h.words, h.query, h.seen, h.spare, h.number, extra]

include h in
/-- The tree machine has the time for programs with an exponent up to `C`, and room for texts of `C` digits. -/
theorem Reads.le_steps {C₀ : ℕ} {c : BinaryTree} (le : C₀ + (textSize c).size ≤ C) :
    (D.n + 2) ^ C₀ ≤ D.J ∧ textSize c ≤ D.J :=
  have power {k} (hk : k ≤ C + 4) : (D.n + 2) ^ k ≤ D.J :=
    h.steps_eq ▸ le_add_right (Nat.pow_le_pow_right (by omega) hk)
  ⟨power (by omega), (Nat.lt_size_self _).le.trans ((Nat.pow_le_pow_left (by omega) _).trans (power (by omega)))⟩

/-- The homes of the variables. -/
@[expose] def Reads.laid : Lang.Layout Λ (Input D) (State D) :=
  layout% [h.words, h.query, h.seen, h.spare, h.extra, h.number, h.steps, h.given, h.rounds, h.parts]

/-- The host at one level, with the statement `load` that writes the programs and the statements `P` that run them. -/
@[expose] def wrapOf (load : Code D.sig D.M) (P : SmallCode D) :
    Reduction (recording (oracleAndCoin (64 * D.V))) D.sig Λ D.κ D.V D.V where
  layout := h.laid
  host := serve D P
  pre := preP D load
  post := .skip
  result := place% (var gin gout) => gout

/-- The host at one level that runs the programs of the list `c`. -/
@[expose] def wrapAt (c : BinaryTree) : Reduction (recording (oracleAndCoin (64 * D.V))) D.sig Λ D.κ D.V D.V :=
  wrapOf h (Machine.load _ c) (smallAt D)

/-- The length of the text, and that of the code that computes the sizes. -/
@[expose] def Reads.fixed (c : BinaryTree) : ℕ := (wrapAt h c).overhead + ((wrapAt h c).layout.block 0).length

theorem haltsWith_of_within {Ω : Type} [DecidableEq Ω] {ar : Arity Ω Empty} {P : Prog Ω Empty} {ps T Inp l}
    (hP : P.classical) (h : P.Within ar ps 0 T Inp) (hl : Inp l) : HaltsWith ar P ps T l :=
  ⟨hP, fun O => h O nofun l hl⟩

private theorem code_preP {l l'} (hl : l.code = l'.code) : (preP D l).code = (preP D' l').code := by same_code

private theorem site_serve (E k lv) : (serve D (smallAt D)).site E k lv = (serve D' (smallAt D')).site E k lv := by
  unfold Lang.Host.site
  congr 1
  any_goals funext o; rcases o with _ | _ | _ | _ | _
  all_goals kernel_rfl

/-- The text is the same at all levels. -/
theorem text_wrapAt (c : BinaryTree) : (wrapAt h c).text = (wrapAt h' c).text := by
  have same : D.x = D'.x := h.extra.symm.trans h'.extra
  refine Reduction.SameText.text (.of_parts ?_ (code_preP (code_loadOf ..)) rfl site_serve)
  simp only [wrapAt, wrapOf, Reads.laid, same]
  rfl

/-- The recorder is not handed on. -/
theorem withheld_wrapAt (c : BinaryTree) (A) : Withheld none ((wrapAt h c).text.plug A) :=
  .reduction _ _ (by rintro (_ | _ | _ | _ | _) <;> nofun)

/-! ## The length of the text -/

/-- The weight of the formulas in the layout, at most. -/
@[expose] def Level.weight (L : Level) (x C : ℕ) : ℕ := 256 * ((L.steps x C).weight + L.words.weight + L.query.weight +
  L.seen.weight + L.spare.weight + L.number.weight + L.given.weight + L.rounds.weight + L.parts.weight + x + 16)

/-- The same sizes stand in the text as literals. -/
structure Level.Like (L L₀ : Level) : Prop where
  words : L.words.reads ∧ L₀.words.reads
  number : L.number.reads ∧ L₀.number.reads
  query : L.query.literal = L₀.query.literal
  seen : L.seen.literal = L₀.seen.literal
  spare : L.spare.literal = L₀.spare.literal
  given : L.given.literal = L₀.given.literal
  rounds : L.rounds.literal = L₀.rounds.literal
  parts : L.parts.literal = L₀.parts.literal

/-- A bound on the length of the text for `L` and `C`, from the text at `h` with each instruction that writes programs
once. -/
@[expose] def Reads.bound (L' : Level) (C' : ℕ) (c : BinaryTree) : ℕ :=
  2 * textSize c * (2 ^ 11 * L'.weight x C' ^ 4 + (wrapOf h (loadUnit _) (smallAt D)).overhead)

theorem Reads.fixed_le {L₀ C₀ Λ₀ D₀} (h₀ : Reads L₀ x C₀ Λ₀ D₀) (like : L.Like L₀) (c : BinaryTree) :
    h.fixed c ≤ h₀.bound L C c := by
  have load := below_load (Θ := D.sig) (M := D.M) c
  have shortest : (wrapAt h c).overhead ≤ 2 * textSize c * (wrapOf h (loadUnit _) (smallAt D)).overhead :=
    (wrapAt h c).overhead_le (.left (.invoke (below_libOf load)) (.refl load.pos))
  have extra : D.x = x ∧ D₀.x = x := ⟨h.extra.symm, h₀.extra.symm⟩
  have steps {L : Level} (read : L.words.reads) (C) : (L.steps x C).reads := by
    simp [Level.steps, LenExpr.reads, read]
  have none {e : LenExpr} (read : e.reads) : e.literal = none := ite_eq_left read
  have sizes : (wrapOf h (loadUnit _) (smallAt D)).overhead + ((wrapAt h c).layout.block 0).length ≤
      2 ^ 11 * L.weight x C ^ 4 + (wrapOf h₀ (loadUnit _) (smallAt D₀)).overhead := by
    refine Reduction.overhead_le_of_sorts (X := wrapOf h (loadUnit _) (smallAt D)) ?_ ?_ (code_preP (code_loadOf ..))
      rfl site_serve
    · simp only [wrapOf, Reads.laid, Lang.Layout.weight, Homes.weight, Home.formula, LenExpr.weight, LenExpr.reads,
        Level.weight, extra, like.words, like.number, steps like.words.1, Bool.true_or, Bool.or_true, Bool.false_or,
        ↓reduceIte]
      split_ifs <;> omega
    · simp only [wrapOf, Reads.laid, Lang.Layout.sorts, Args.toList, Home.sort, Home.formula, Home.far,
        LenExpr.literal_add, LenExpr.literal_mul, LenExpr.literal_const, extra, like.query, like.seen, like.spare,
        like.given, like.rounds, like.parts, none like.words.1, none like.words.2, none like.number.1,
        none like.number.2, none (steps like.words.1 _), none (steps like.words.2 _)]
  have pos := textSize_pos c
  refine (Nat.add_le_add shortest (Nat.le_mul_of_pos_left _ (by omega))).trans
    ((Nat.mul_add ..).ge.trans (Nat.mul_le_mul_left _ sizes))

/-! ## The time -/

private theorem Dims.row (D : Dims) : D.n = 64 * D.U + D.P + (D.κ + 1) * ((5 + D.x) * (64 * D.ω)) ∧
    (5 + D.x) * (64 * D.ω) ≤ (D.κ + 1) * ((5 + D.x) * (64 * D.ω)) ∧ 5 + D.x ≤ (5 + D.x) * (64 * D.ω) ∧
    D.κ + 1 ≤ (D.κ + 1) * ((5 + D.x) * (64 * D.ω)) :=
  have := D.number_pos
  ⟨rfl, Nat.le_mul_of_pos_left _ D.κ.succ_pos, Nat.le_mul_of_pos_right _ (by omega),
    Nat.le_mul_of_pos_right _ (by positivity)⟩

section
variable {u t : ℕ}

include h in
private theorem reach_steps : (L.steps x C).reach Λ ≤ 8 * Λ + 64 + D.J := by
  have reach := h.reach
  simp only [List.forall_mem_cons] at reach
  obtain rfl : x = D.x := h.extra
  have := D.facts
  obtain ⟨row, record, numbers, records⟩ := D.row
  have := h.steps_eq
  simp only [Level.steps, LenExpr.reach, LenExpr.eval, h.words, h.query, h.seen, h.spare, h.number, ← row,
    max_eq_left (show 1 ≤ D.n + 2 by omega), Nat.max_le]
  omega

private theorem reach_le : h.laid.reach 0 ≤ 16 * Λ + 8 * (D.M * D.M) + 8 * D.long + D.M := by
  generalize bound : 16 * Λ + 8 * (D.M * D.M) + 8 * D.long + D.M = y
  have facts := D.facts
  have heap : D.M = 256 * D.J := rfl
  have wider {z} (le : z ≤ 8 * Λ + 64 + D.J) : z ≤ y := by omega
  have reach := fun e he => wider (h.reach e he)
  have steps := wider (reach_steps h)
  simp only [List.forall_mem_cons] at reach
  obtain rfl : x = D.x := h.extra
  have := D.part_le
  have := D.cap
  obtain ⟨row, record, numbers, records⟩ := D.row
  have := Nat.le_mul_self D.M
  have := Nat.mul_left_comm D.G 3 ((5 + D.x) * D.ω)
  simp only [Reads.laid, Lang.Layout.reach, Lang.Layout.top, Homes.reach, Home.reach, Homes.cells, Home.cells,
    LenExpr.reach,
    LenExpr.eval, h.words, h.query, h.seen, h.spare, h.number, h.steps, h.given, Lang.Shape.size, Nat.mul_one,
    Nat.zero_add, Nat.add_zero, Nat.max_le, reach, steps, and_true, true_and, ← row, ← heap]
  clear reach steps wider
  generalize D.L * ((5 + D.x) * D.ω) = a₀, (D.L + 7) * ((5 + D.x) * (64 * D.ω)) = a₁,
    (D.κ + 1) * ((5 + D.x) * (64 * D.ω)) = a₂, (5 + D.x) * (64 * D.ω) = a₃, D.G * (3 * ((5 + D.x) * D.ω)) = a₄,
    D.G * ((5 + D.x) * D.ω) = a₅, (5 + D.x) * D.ω = a₆, D.M * D.M = a₇, D.M = M, D.n = n, D.long = l at *
  omega

variable (hy : Suffice D.M u t) {P : SmallCode D} {E : Env} {A : Bounds} {T₀ T : ℕ} (wires : E.Q = [])
  (within : A.Within T₀ 0 0)
include hy wires within

/-- A record is passed on by work that does not depend on the given circuit. -/
private theorem price_record_le (hT : T₀ + t + u ≤ T) :
    (serve D P).price E A 1 (.inl none) ≤ 2 * (u * opCost T) + u := by
  have := hy.facts
  have := D.facts
  have : D.M = 256 * D.J := rfl
  refine Host.price_call_one_le _ (t := t) rfl (.leaf ?_) ?_ (congrArg _ wires) within hT <;>
    simp only [Src.Points, Var.exchange] <;> side

private theorem price_ask_le (ht : 64 * D.work u ≤ t) (hP : ∀ k, (P k).Fits t (2 * u))
    (hT : T₀ + t + 2 ^ 28 * D.work u * (2 ^ D.K + 1) ≤ T) :
    (serve D P).price E A 1 (.inl (some (some none))) ≤
      2 ^ 22 * D.paid u * (2 ^ D.K + 1) * copyCost T + u * opCost T + 31 * (2 ^ 28 * D.work u * (2 ^ D.K + 1)) := by
  have := hy.facts
  have := D.facts
  have : D.M = 256 * D.J := rfl
  have work : u + D.long ≤ D.work u := Nat.le_mul_of_pos_right _ D.N.succ_pos
  have paid : u + D.few ≤ D.paid u := Nat.le_mul_of_pos_right _ D.N.succ_pos
  have test : ((going D).demand.work + .copyFree 1).Within u u ∧ (going D).demand.peak ≤ t := by
    simp only [going]
    side
  have parts {y z} (le : 65 * u + y ≤ z) : 64 * u + (u + y) * (2 ^ D.K + 1) ≤ z * (2 ^ D.K + 1) :=
    (Nat.add_le_add_right (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)) _).trans
      ((Nat.add_mul ..).symm.trans_le (Nat.mul_le_mul_right _ (by omega)))
  have fits : (answerP D P).Takes t (2 ^ 28 * D.work u * (2 ^ D.K + 1)) (2 ^ 22 * D.paid u * (2 ^ D.K + 1)) :=
    ((fits_openP hy).seq ((fits_sendP hy ht hP).while test)).mono (parts (by omega)) (parts (by omega))
  have few := fits.calls
  refine ((serve D P).price_call_le (t := t) (v := u) rfl (fits.cost_le_copies 1 (congrArg _ wires) within hT) ?_
    within (le_of_add_le_left hT)).trans (by omega)
  simp only [Src.Points]
  side

end

/-- The unit of work for what does not depend on the given circuit. -/
@[expose] def Dims.unit (D : Dims) : ℕ := 2 ^ 43 * D.M ^ 14

/-- The words of an address and of a number, for a host with a text of length `S`. -/
@[expose] def Dims.charge (D : Dims) (S : ℕ) : ℕ :=
  opCost ((S + 1) * 2 ^ 29 * (D.work D.unit * (2 ^ D.K + 1))) + 1 + D.ω

/-- The time of a host with a text of length `S` that sends `Q` parts and whose guest makes `T` steps; the start costs
no more than a part. -/
@[expose] def Dims.time (D : Dims) (S T Q : ℕ) : ℕ :=
  (S + 1) * 2 ^ 35 * (T * D.unit + (Q + 1) * D.paid D.unit) * D.charge S

private theorem Dims.few_le (D : Dims) : D.few ≤ D.long ∧ D.long = D.few * (D.ω + 1) ∧ D.G + 1 ≤ D.few := by
  unfold few long recordWork
  exact ⟨Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ D.ω.succ_pos), mul_right_comm ..,
    Nat.le_mul_of_pos_left _ (by positivity)⟩

private theorem Dims.pow_le_unit (D : Dims) (i c : ℕ) (hi : i ≤ 4 := by decide) (hc : c ≤ 2 ^ 123 := by decide) :
    c * D.M ^ i ≤ D.unit :=
  have facts := D.facts
  have heap : D.M = 256 * D.J := rfl
  calc c * D.M ^ i ≤ 2 ^ 43 * 256 ^ 10 * D.M ^ 4 := Nat.mul_le_mul hc (Nat.pow_le_pow_right (by omega) hi)
    _ ≤ 2 ^ 43 * D.M ^ 10 * D.M ^ 4 := by gcongr; omega
    _ = _ := by rw [Dims.unit]; ring

/-- The numbers in which the time is counted: the work `W` of a part, the share `V` of it that is paid in full, the
number `k` of parts, a bound `A` for all addresses and the price `Z` of an operation on them. -/
private structure Scale (D : Dims) (S W V k A Z : ℕ) : Prop where
  work : W = D.work D.unit
  paid : V = D.paid D.unit
  parts : k = 2 ^ D.K + 1
  address : A = (S + 1) * 2 ^ 29 * (W * k)
  price : Z = opCost A + 1

namespace Scale

variable {S W V k A Z : ℕ}

private theorem le_paid (s : Scale D S W V k A Z) : D.unit + D.few ≤ V :=
  s.paid ▸ Nat.le_mul_of_pos_right _ (Nat.succ_pos _)

private theorem paid_le_work (s : Scale D S W V k A Z) : V ≤ W :=
  s.paid ▸ s.work ▸ Nat.mul_le_mul_right _ (Nat.add_le_add_left D.few_le.1 _)

private theorem le_work (s : Scale D S W V k A Z) : D.unit + D.long ≤ W :=
  s.work ▸ Nat.le_mul_of_pos_right _ D.N.succ_pos

private theorem work_le (s : Scale D S W V k A Z) : W ≤ V * (D.ω + 1) := by
  rw [s.paid, s.work, Dims.paid, mul_right_comm, add_mul]
  exact Nat.mul_le_mul_right _ (Nat.add_le_add (Nat.le_mul_of_pos_right _ D.ω.succ_pos) D.few_le.2.1.le)

private theorem le_address (s : Scale D S W V k A Z) :
    W ≤ W * k ∧ 2 ^ 29 * (W * k) ≤ A ∧ 2 ^ 29 * ((S + 1) * W) ≤ A := by
  have all : W ≤ W * k := Nat.le_mul_of_pos_right _ (s.parts ▸ Nat.succ_pos _)
  rw [s.address, mul_assoc]
  exact ⟨all, Nat.le_mul_of_pos_left _ S.succ_pos, (mul_left_comm ..).trans_le (by gcongr)⟩

private theorem room (s : Scale D S W V k A Z) : Suffice D.M (2 ^ 42 * D.M ^ 13) (64 * W) := by
  have facts := D.facts
  have heap : D.M = 256 * D.J := rfl
  have work := s.le_work
  have power := D.pow_le_unit 4 (2 ^ 65)
  exact ⟨by omega, le_rfl, by omega⟩

private theorem room_unit (s : Scale D S W V k A Z) : Suffice D.M D.unit (64 * W) :=
  have unit : D.unit = 2 * D.M * (2 ^ 42 * D.M ^ 13) := by rw [Dims.unit]; ring
  s.room.mono (unit ▸ Nat.le_mul_of_pos_left _ (by have := D.facts; change 0 < 2 * (256 * D.J); omega))

/-- The price of `y` parts, of which there is one at least. -/
private theorem parts_le (s : Scale D S W V k A Z) {y : ℕ} (pos : 0 < y) :
    2 ^ 22 * V * y * copyCost A + 3 * (D.unit * opCost A) + 31 * (2 ^ 28 * W * y) ≤
      y * (2 ^ 34 * (V * (Z + D.ω))) := by
  have price := s.price
  have moved := s.work_le
  have copies : V * copyCost A ≤ V * (Z + D.ω) := Nat.mul_le_mul_left _ (by rw [opCost_eq] at price; omega)
  have unit : D.unit * opCost A ≤ V * (Z + D.ω) := Nat.mul_le_mul (le_of_add_le_left s.le_paid) (by omega)
  have words : V * (D.ω + 1) ≤ V * (Z + D.ω) := Nat.mul_le_mul_left _ (by omega)
  calc _ ≤ 2 ^ 22 * V * y * copyCost A + y * (3 * (D.unit * opCost A)) + 31 * (2 ^ 28 * W * y) := by
        have := Nat.le_mul_of_pos_left (3 * (D.unit * opCost A)) pos
        omega
    _ = y * (2 ^ 22 * (V * copyCost A) + 3 * (D.unit * opCost A) + 31 * 2 ^ 28 * W) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (by omega)

include h in
private theorem level_le (s : Scale D S W V k A Z) : Λ ≤ 3 * V ∧ D.κ ≤ D.n := by
  have facts := D.facts
  have heap : D.M = 256 * D.J := rfl
  have linear : 64 * D.M ≤ D.unit := by simpa using D.pow_le_unit 1 64
  have paid := s.le_paid
  have rounds : D.N + 1 ≤ V := s.paid ▸ Nat.le_mul_of_pos_left _ (by omega)
  have words : D.κ ≤ D.n :=
    le_add_left (D.κ.le_succ.trans (Nat.le_mul_of_pos_right _ (Nat.mul_pos (by omega) (by omega))))
  have level := h.level
  have few := D.few_le
  omega

private theorem reach_le (s : Scale D S W V k A Z) : h.laid.reach 0 ≤ 80 * V + 8 * D.long := by
  have square := D.pow_le_unit 2 8
  have linear : 64 * D.M ≤ D.unit := by simpa using D.pow_le_unit 1 64
  have reach := Expand.reach_le h
  have level := (s.level_le h).1
  have paid := s.le_paid
  rw [← sq] at reach
  omega

/-- The code that computes the sizes. -/
private theorem layout_le (s : Scale D S W V k A Z) (fixed : (h.laid.block 0).length ≤ S) :
    h.laid.cost 0 ≤ (S + 1) * 2 ^ 27 * V * (Z + D.ω) := by
  have facts := D.facts
  have heap : D.M = 256 * D.J := rfl
  have linear : 64 * D.M ≤ D.unit := by simpa using D.pow_le_unit 1 64
  have paid := s.le_paid
  have far := s.reach_le h
  have added : addendOps (h.laid.reach 0) ≤ 32 * V + V * (D.ω + 1) := by
    have : D.long ≤ V * (D.ω + 1) := D.few_le.2.1 ▸ Nat.mul_le_mul_right _ (by omega)
    rw [addendOps_def]
    omega
  have most : h.laid.reach 0 ≤ A := by
    have address := s.le_address
    have fewer := s.paid_le_work
    have work := s.le_work
    omega
  have copy : copyCost A ≤ V * Z :=
    le_trans (by rw [s.price, opCost_eq]; omega) (Nat.le_mul_of_pos_left _ (by omega))
  grw [Layout.cost, Asm.Block.cost_le_copying _ most fixed, Work.steps_nat, Work.block_ops, Work.block_copies, added,
    copy, s.price]
  simp only [copyRate, Bool.cond_false]
  clear * -
  ring_nf
  omega

/-- The steps before the guest begins and after it has ended. -/
private theorem fixed_le (s : Scale D S W V k A Z) {c : BinaryTree} (text : textSize c ≤ D.J) (fixed : h.fixed c ≤ S) :
    (wrapAt h c).fixed 1 ≤ 5 * ((S + 1) * 2 ^ 27 * V * (Z + D.ω)) := by
  rw [Reads.fixed] at fixed
  have facts := D.facts
  have heap : D.M = 256 * D.J := rfl
  have linear : 64 * D.M ≤ D.unit := by simpa using D.pow_le_unit 1 64
  have paid := s.le_paid
  have fewer := s.paid_le_work
  have work := s.le_work
  have address := s.le_address
  have words := (s.level_le h).2
  have hy := s.room_unit
  have unit : D.unit = 2 * D.M * (2 ^ 42 * D.M ^ 13) := by rw [Dims.unit]; ring
  have load := (fits_load (Θ := D.sig) s.room c le_rfl).mono (unit ▸ Nat.mul_le_mul_right _ (by omega) : _ ≤ D.unit)
  have reach : (wrapAt h c).layout.reach 0 ≤ 128 * W := (s.reach_le h).trans (by omega)
  have most : V ≤ (S + 1) * V := Nat.le_mul_of_pos_left _ S.succ_pos
  have less : (S + 1) * V ≤ (S + 1) * W := Nat.mul_le_mul_left _ fewer
  have layout : (wrapAt h c).layout.cost 0 ≤ _ := s.layout_le h (le_of_add_le_right fixed)
  have result : (wrapAt h c).result.Points (64 * W) ((S + 1) * 2 ^ 27 * V) := by
    simp only [Src.Points, wrapAt, wrapOf, Nat.mul_assoc, Nat.mul_left_comm (S + 1)]
    side
  have before : (wrapAt h c).pre.Fits (64 * W) (64 * D.unit) := fits_preP hy load (by omega)
  have after : (wrapAt h c).post.Fits (64 * W) 0 := .skip
  have rest := (wrapAt h c).fixed_one_le (T := A) (before.mono ?_) (after.mono (Nat.zero_le _)) result ?_
    ((wrapAt h c).within_bounds reach) ?_ ?_
  · have wider : (S + 1) * 2 ^ 27 * V * (opCost A + 1) ≤ (S + 1) * 2 ^ 27 * V * (Z + D.ω) :=
      Nat.mul_le_mul_left _ (s.price ▸ Nat.le_add_right ..)
    rw [Nat.mul_add_one, mul_right_comm (S + 1)] at *
    omega
  case refine_2 =>
    change _ + 2 * 3 ≤ _
    rw [mul_right_comm]
    omega
  case refine_3 =>
    have wide : 64 * D.V ≤ 128 * W := by omega
    rintro (_ | _ | _ | _ | _)
    exacts [⟨show 64 ≤ _ by omega, Nat.zero_le _⟩, ⟨Nat.zero_le _, show 64 ≤ _ by omega⟩, ⟨wide, wide⟩]
  all_goals rw [mul_right_comm]; omega

end Scale

/-- A step of the guest costs a unit of work and a query the work of all parts that it may have; `q` parts are counted
apart, at a price `b` that covers the work of the host. -/
theorem time_wrapAt {S : ℕ} {c : BinaryTree} (text : textSize c ≤ D.J) (fixed : h.fixed c ≤ S) : let X := wrapAt h c
    ∃ b, X.host.Covers X.env X.bounds 1 (X.price 1 - forQuery (X.price 1 (.inl (some (some none))))) (forQuery b) ∧
      ∀ T Q q, X.time (askingTime T Q) 1 + Prog.wt Λ + q * b ≤ D.time S T (Q * (2 ^ D.K + 1) + q) := by
  obtain ⟨W, V, k, A, Z, s⟩ : ∃ W V k A Z, Scale D S W V k A Z := ⟨_, _, _, _, _, rfl, rfl, rfl, rfl, rfl⟩
  have facts := D.facts
  have heap : D.M = 256 * D.J := rfl
  have linear : 64 * D.M ≤ D.unit := by simpa using D.pow_le_unit 1 64
  have paid := s.le_paid
  have fewer := s.paid_le_work
  have work := s.le_work
  have address := s.le_address
  have level := (s.level_le h).1
  have hy := s.room_unit
  have within := (wrapAt h c).within_bounds (show _ ≤ 128 * W from (s.reach_le h).trans (by omega))
  have record : (wrapAt h c).price 1 (.inl none) ≤ 2 * (D.unit * (Z + D.ω)) := by
    refine (price_record_le (T := A) hy rfl within (by omega)).trans ?_
    rw [s.price, Nat.mul_add, Nat.mul_add_one]
    omega
  have ask : (wrapAt h c).price 1 (.inl (some (some none))) ≤ k * (2 ^ 34 * (V * (Z + D.ω))) := by
    have price := price_ask_le (E := (wrapAt h c).env) (T := A) hy rfl within (s.work ▸ le_rfl) (fits_smallAt hy)
      (by rw [← s.work, ← s.parts, mul_assoc]; omega)
    rw [← s.work, ← s.paid, ← s.parts] at price
    exact price.trans (le_trans (by omega) (s.parts_le (s.parts ▸ Nat.succ_pos _)))
  have each : 2 ^ 22 * D.paid D.unit * copyCost A + 3 * (D.unit * opCost A) + 31 * (2 ^ 28 * D.work D.unit) ≤
      2 ^ 34 * (V * (Z + D.ω)) := by
    simpa only [mul_one, one_mul, s.work, s.paid] using s.parts_le one_pos
  refine ⟨_, covers_serve hy (s.work ▸ le_rfl) (fits_smallAt hy) rfl within (by rw [← s.work]; omega) each,
    fun T Q q => ?_⟩
  have outside := s.fixed_le h text fixed
  have coin : (wrapAt h c).price 1 (.inl (some none)) = 1 := rfl
  simp only [Reduction.time, askingTime, Dims.time, Dims.charge, ← s.work, ← s.paid, ← s.parts, ← s.address,
    ← s.price]
  have pos : 0 < Z + D.ω := by omega
  have told : Prog.wt Λ ≤ 2 * (Z + D.ω) + 8 := by
    have := awt_le_opCost (show Λ ≤ A by omega)
    have price := s.price
    rw [Prog.wt_eq]
    omega
  generalize (wrapAt h c).price 1 (.inl none) = r, (wrapAt h c).price 1 (.inl (some none)) = a,
    (wrapAt h c).price 1 (.inl (some (some none))) = b, Z + D.ω = Y at *
  have steps : T * (1 + r + a) ≤ T * (5 * (D.unit * Y)) := Nat.mul_le_mul_left _ (by
    have : 0 < D.unit * Y := Nat.mul_pos (by omega) pos
    omega)
  have queries := Nat.mul_le_mul_left Q ask
  have charged : (S + 1) * V ≤ (S + 1) * V * Y := Nat.le_mul_of_pos_right _ pos
  have text := Nat.le_mul_of_pos_right S (show 0 < V by omega)
  have wide := Nat.le_mul_of_pos_left Y (show 0 < V by omega)
  rw [Reads.fixed] at fixed
  clear * - told steps queries charged text wide outside fixed facts heap linear paid
  ring_nf at *
  omega

include h in
/-- The time covers the level, the bits of a query and the words of the given circuit. -/
theorem Reads.le_time (S T Q : ℕ) :
    Λ ≤ D.time S T Q ∧ 64 * D.total ≤ D.time S T Q ∧ D.G * D.ω ≤ D.time S T Q := by
  obtain ⟨W, V, k, A, Z, s⟩ : ∃ W V k A Z, Scale D S W V k A Z := ⟨_, _, _, _, _, rfl, rfl, rfl, rfl, rfl⟩
  have facts := D.facts
  have heap : D.M = 256 * D.J := rfl
  have linear : 64 * D.M ≤ D.unit := by simpa using D.pow_le_unit 1 64
  have level := (s.level_le h).1
  have work := s.work_le
  have words : V ≤ V * (D.ω + 1) := Nat.le_mul_of_pos_right _ D.ω.succ_pos
  have short : D.L * ((5 + D.x) * (D.ω * 1)) ≤ (D.L + 7) * ((5 + D.x) * (64 * D.ω)) :=
    Nat.mul_le_mul (Nat.le_add_right ..) (Nat.mul_le_mul_left _ (by omega))
  have long : D.G * (3 * ((5 + D.x) * (D.ω * 1))) ≤ D.long := by
    rw [Dims.long, recordWork, mul_comm]
    exact Nat.mul_le_mul (by nlinarith) D.G.le_succ
  have total : D.total ≤ W := s.work ▸ (mul_comm ..).trans_le (Nat.mul_le_mul (by omega) D.N.le_succ)
  have given : D.G * D.ω ≤ D.total :=
    le_trans (le_add_left (Nat.mul_le_mul_left _ (by nlinarith))) (Nat.le_mul_of_pos_left _ D.rounds_pos)
  have time : 2 ^ 35 * (V * (D.ω + 1)) ≤ D.time S T Q := by
    rw [Dims.time, ← s.paid, ← mul_assoc]
    refine Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_mul_of_pos_left _ S.succ_pos)
      (le_add_left (Nat.le_mul_of_pos_left _ Q.succ_pos))) ?_
    unfold Dims.charge
    omega
  omega

/-- The sizes with the number of steps that `Level.steps` computes. -/
@[expose] def Dims.sized (κ V U P x ω G N K C : ℕ) (pos : 0 < U ∧ 0 < ω ∧ κ < G ∧ 0 < N) (seen : U ≤ V)
    (count : 2 ^ K * N ≤ 2 ^ (64 * ω) ∧ G ≤ 2 ^ (64 * ω)) : Dims :=
  { κ, V, U, P, x, ω, G, N, K, count, pos
    J := (64 * U + P + (κ + 1) * ((5 + x) * (64 * ω)) + 2) ^ (C + 4) + 64 * V
    seen := ⟨seen, Nat.le_add_left ..⟩
    room := by
      intro n
      calc _ ≤ (3 * n + 8) * n + n * 4 := by gcongr; exact le_add_left (Nat.le_mul_of_pos_left _ κ.succ_pos)
        _ ≤ (n + 2) ^ 3 := by ring_nf; omega
        _ ≤ _ := le_add_right (Nat.pow_le_pow_right (by omega) (by omega)) }

/-! ## The time is linear in the size of the given circuit -/

/-- The factor of the time for a text of length `S` and records of `5 + x` numbers. -/
@[expose] def factor (S x : ℕ) : ℕ := (S + 1) * 2 ^ 36 * (x + 6) ^ 2 * (S + (x + 6) ^ 2 + 256)

/-- An address has as many words as the work has digits. -/
private theorem Dims.charge_le (D : Dims) (S : ℕ) {v : ℕ} (h : D.unit + D.few ≤ 2 ^ v) :
    D.charge S ≤ S + v + 128 * D.ω := by
  obtain ⟨-, words, -, rounds⟩ := D.pos
  have all : (D.N + 1) * (2 ^ D.K + 1) ≤ 2 ^ (64 * D.ω + 2) :=
    calc _ ≤ 2 * D.N * (2 * 2 ^ D.K) := by gcongr <;> linarith [Nat.one_le_two_pow (n := D.K)]
      _ ≤ _ := by linarith [D.count.1, pow_add 2 (64 * D.ω) 2]
  have work : (S + 1) * 2 ^ 29 * (D.work D.unit * (2 ^ D.K + 1)) ≤ 2 ^ (S + 29 + (v + D.ω + (64 * D.ω + 2))) := by
    have long : D.unit + D.long ≤ (D.unit + D.few) * (D.ω + 1) := by
      rw [D.few_le.2.1, add_mul D.unit]
      exact Nat.add_le_add_right (Nat.le_mul_of_pos_right _ D.ω.succ_pos) _
    grw [Dims.work, mul_assoc (_ + _) (D.N + 1), all, long, h, show D.ω + 1 ≤ 2 ^ D.ω from D.ω.lt_two_pow_self,
      show S + 1 ≤ 2 ^ S from S.lt_two_pow_self]
    exact le_of_eq (by ring)
  have := (opCost_mono work).trans_eq (opCost_pow _)
  rw [charge]
  omega

/-- The units of work pay for addresses as long as the heap, the records for addresses as long as a number. -/
private theorem Dims.time_le_units (D : Dims) (S T Q : ℕ) : D.time S T Q ≤
    factor S D.x * (T * (D.unit * D.M) + (Q + 1) * (D.N + 1) * (D.unit * D.M + (D.G + 1) * D.ω)) := by
  obtain ⟨X, hX⟩ : ∃ X, X = (D.x + 6) ^ 2 := ⟨_, rfl⟩
  have facts := D.facts
  have heap : D.M = 256 * D.J := rfl
  have one : 1 ≤ X := hX ▸ Nat.one_le_pow _ _ (by omega)
  have few : D.few ≤ 2 ^ (X + (64 * D.ω + 1)) := by
    rw [Dims.few, ← hX, pow_add]
    exact Nat.mul_le_mul X.lt_two_pow_self.le (by linarith [D.count.2, D.pos.2.2.1, pow_succ 2 (64 * D.ω)])
  have unit : D.unit ≤ 2 ^ (43 + 14 * D.M) := by
    rw [Dims.unit, pow_add, pow_mul']
    gcongr
    exact D.M.lt_two_pow_self.le
  have both {a b : ℕ} : 2 ^ a + 2 ^ b ≤ 2 ^ (a + b + 1) := by
    linarith [pow_succ 2 (a + b), Nat.pow_le_pow_right two_pos (a.le_add_right b),
      Nat.pow_le_pow_right two_pos (b.le_add_left a)]
  have wide : D.charge S ≤ (S + X + 256) * D.M := by
    have := D.charge_le S ((Nat.add_le_add unit few).trans both)
    have := Nat.le_mul_of_pos_right (S + X) (show 0 < D.M by omega)
    rw [add_mul]
    omega
  have records : D.few * D.charge S ≤ (S + X + 256) * (D.unit * D.M + X * ((D.G + 1) * D.ω)) := by
    obtain more | less := le_total D.unit D.few
    · have := D.charge_le S (v := X + (64 * D.ω + 1) + 1) (by linarith [pow_succ 2 (X + (64 * D.ω + 1))])
      have := Nat.le_mul_of_pos_right (S + X) D.number_pos
      grw [show D.charge S ≤ (S + X + 256) * D.ω by rw [add_mul]; omega, Dims.few, ← hX]
      exact (le_of_eq (by ring)).trans (Nat.mul_le_mul_left _ (Nat.le_add_left ..))
    · grw [less, wide]
      exact (le_of_eq (by ring)).trans (Nat.mul_le_mul_left _ (Nat.le_add_right ..))
  calc D.time S T Q = (S + 1) * 2 ^ 35 * (T * (D.unit * D.charge S) +
          (Q + 1) * (D.N + 1) * (D.unit * D.charge S + D.few * D.charge S)) := by rw [time, paid]; ring
    _ ≤ _ := by
        grw [records, wide, factor, ← hX]
        generalize D.unit = u, D.M = M, (D.G + 1) * D.ω = g, (Q + 1) * (D.N + 1) = q, S + X + 256 = a
        have := Nat.le_mul_of_pos_left (T * (u * M) + q * (u * M)) one
        calc _ ≤ (S + 1) * 2 ^ 35 * (a * (2 * (T * (u * M) + q * (u * M)) + 2 * (X * (q * g)))) :=
              Nat.mul_le_mul_left _ (by ring_nf; omega)
          _ ≤ (S + 1) * 2 ^ 35 * (a * (2 * (X * (T * (u * M) + q * (u * M))) + 2 * (X * (q * g)))) := by gcongr
          _ = _ := by ring

/-- A power of `g` is paid for by `2 ^ g` and a constant factor, and a product by a sum. -/
theorem mul_pow_le (y g m : ℕ) : y * (g + 1) ^ m ≤ (y * (2 * m) ^ m) ^ 2 + 2 ^ g := by
  refine (Nat.pow_le_pow_iff_left two_ne_zero).1 ?_
  calc (y * (g + 1) ^ m) ^ 2 = y ^ 2 * (g + 1) ^ (2 * m) := by ring
    _ ≤ y ^ 2 * ((2 * m) ^ (2 * m) * 2 ^ g) := Nat.mul_le_mul_left _ (Nat.succ_pow_le_mul_two_pow ..)
    _ = (y * (2 * m) ^ m) ^ 2 * 2 ^ g := by ring
    _ ≤ _ := by nlinarith [Nat.zero_le ((y * (2 * m) ^ m) ^ 2), Nat.zero_le (2 ^ g)]

/-- What `T` steps of the guest and a round cost apart from the given circuit, if `w` bounds the words of a number but
for the number of digits of the size of the given circuit. -/
private def apart (x C κ V U P w T : ℕ) : ℕ :=
  ((T + 1) * (2 ^ 163 * (((64 * U + P + (κ + 1) * ((5 + x) * 64) + 2) * w) ^ (C + 4) + 64 * V) ^ 15) *
    (2 * ((C + 4) * 15)) ^ ((C + 4) * 15)) ^ 2

/-- A round takes time linear in the size of the given circuit, PLUS a polynomial in the other sizes. -/
private theorem Dims.time_le (D : Dims) (steps : D.J = (D.n + 2) ^ (C + 4) + 64 * D.V) {w g : ℕ}
    (words : D.ω ≤ w * (g + 1)) (given : 2 ^ g ≤ D.G) (S T Q : ℕ) : D.time S T Q ≤
      factor S D.x * ((Q + 1) * (D.N + 1) * (apart D.x C D.κ D.V D.U D.P w T + 3 * (D.G * D.ω))) := by
  have pos := D.number_pos
  obtain ⟨R, hR⟩ : ∃ R, R = 64 * D.U + D.P + (D.κ + 1) * ((5 + D.x) * 64) + 2 := ⟨_, rfl⟩
  have row : D.n + 2 ≤ R * w * (g + 1) := by
    refine le_trans ?_ ((Nat.mul_le_mul_left R words).trans_eq (mul_assoc ..).symm)
    have := Nat.le_mul_of_pos_right (64 * D.U + D.P + 2) pos
    rw [hR, Dims.n]
    ring_nf at this ⊢
    omega
  have heap : D.unit * D.M ≤ 2 ^ 163 * ((R * w) ^ (C + 4) + 64 * D.V) ^ 15 * (g + 1) ^ ((C + 4) * 15) :=
    calc _ = 2 ^ 163 * D.J ^ 15 := by rw [unit, Dims.M]; ring
      _ ≤ 2 ^ 163 * (((R * w) ^ (C + 4) + 64 * D.V) * (g + 1) ^ (C + 4)) ^ 15 := by
        grw [steps, row, mul_pow _ (g + 1), add_mul _ (64 * _), ← Nat.le_mul_of_pos_right (64 * D.V) (by positivity)]
      _ = _ := by rw [mul_pow, ← pow_mul, mul_assoc]
  have units : (T + 1) * (D.unit * D.M) ≤ apart D.x C D.κ D.V D.U D.P w T + D.G * D.ω := by
    grw [heap, ← mul_assoc, mul_pow_le, given, apart, ← hR, ← Nat.le_mul_of_pos_right D.G pos]
  have records : (D.G + 1) * D.ω ≤ 2 * (D.G * D.ω) := by
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ (by linarith [Nat.one_le_two_pow.trans given])
  refine (D.time_le_units S T Q).trans (Nat.mul_le_mul_left _ ?_)
  grw [Nat.le_mul_of_pos_left (n := (Q + 1) * (D.N + 1)) (T * _) (by positivity), ← mul_add]
  exact Nat.mul_le_mul_left _ (by linarith)

private theorem pbd_apart {Γ : QL.Ctx} {κ V U P w T : Γ.ι → ℕ} (hκ : PBd Γ κ) (hV : PBd Γ V) (hU : PBd Γ U)
    (hP : PBd Γ P) (hw : PBd Γ w) (hT : PBd Γ T) :
    PBd Γ fun i => apart x C (κ i) (V i) (U i) (P i) (w i) (T i) := by poly [apart]

private theorem reach_digits (Λ : ℕ) : (Machine.lead .var).reach Λ ≤ 8 * Λ + 64 ∧ (rest .var).reach Λ ≤ 8 * Λ + 64 ∧
    width.reach Λ ≤ 8 * Λ + 64 ∧ mid.reach Λ ≤ 8 * Λ + 64 := by
  refine ⟨(LenExpr.reach_le_peak ..).trans ?_, (LenExpr.reach_le_peak ..).trans ?_, (LenExpr.reach_le_peak ..).trans ?_,
    (LenExpr.reach_le_peak ..).trans ?_⟩ <;>
    simp only [width, mid, rest, Machine.lead, LenExpr.peak, Magnitude.num_nat] <;> omega

/-! ## The level of `PolyOracleProgram.Written`: many rounds -/

/-- The number of words of the input. -/
@[expose] def wordsE : LenExpr := .div mid 2
/-- One if the number of rounds is the larger one of the two leading digits. -/
@[expose] def flagE : LenExpr := .sub mid (.mul (.const 2) wordsE)
/-- The larger digit if `f` is one, the smaller one if it is zero. -/
@[expose] def pickE (f : LenExpr) : LenExpr := .add (.mul f (Machine.lead .var)) (.mul (.sub (.const 1) f) width)

/-- How `listingLevel` is read, for queries of the guest with the exponent `e`. -/
@[expose] def manyRounds (e x : ℕ) : Level where
  words := wordsE
  query := .pow (.add wordsE (.const 1)) e
  seen := .pow (.add wordsE (.const 1)) e
  spare := .const 0
  number := .add (.add (.div (.add (.add (.log2 .var) (.log2 width)) (.const 3)) 64) (.const 1)) (.const x)
  given := pickE (.sub (.const 1) flagE)
  rounds := pickE flagE
  parts := .const 0

/-- The numbers have room for the product of the bounds for rounds and records. -/
theorem wide_many (x n g : ℕ) : 16 * (4 ^ n * 4 ^ g) ≤ 2 ^ (64 * (numberWords n g + x)) :=
  calc 16 * (4 ^ n * 4 ^ g) = 2 ^ (2 * (n + g + 2)) := by rw [pow_mul]; ring
    _ ≤ _ := Nat.pow_le_pow_right two_pos (by unfold numberWords; omega)

/-- The sizes for a guest that reads `κ` words and asks `(κ + 1) ^ e` words, one part of `4 ^ n` rounds and `2 · 4 ^ g`
records. -/
@[expose] def dims (e x C κ n g : ℕ) (hg : κ < 4 ^ g) : Dims :=
  .sized κ ((κ + 1) ^ e) ((κ + 1) ^ e) 0 x (numberWords n g + x) (2 * 4 ^ g) (4 ^ n) 0 C
    ⟨by positivity, Nat.add_pos_left (Nat.succ_pos _) _, by omega, by positivity⟩ le_rfl
    (by constructor <;> nlinarith [wide_many x n g, Nat.one_le_pow n 4 (by decide), Nat.one_le_pow g 4 (by decide)])

private theorem eval_digits {a b k : ℕ} (hb : b < a) (hk : k < 2 ^ b) : let Λ := 2 ^ a + (2 ^ b + k)
    (Machine.lead .var).eval Λ = 2 ^ a ∧ width.eval Λ = 2 ^ b ∧ mid.eval Λ = k ∧ Λ.log2 = a := by
  have : 2 * 2 ^ b ≤ 2 ^ a := pow_succ' 2 b ▸ Nat.pow_le_pow_right two_pos hb
  have first := eval_lead_rest (e := .var) (n := 2 ^ a + (2 ^ b + k)) rfl (by omega)
  have second := eval_lead_rest first.2 hk
  exact ⟨first.1, second.1, second.2,
    (Nat.log2_eq_iff (by positivity)).2 ⟨Nat.le_add_right .., by rw [pow_succ]; omega⟩⟩

theorem reads_level {κ n g : ℕ} (hn : 2 * κ + 1 < 4 ^ n) (hg : κ < 4 ^ g) :
    Reads (manyRounds e x) x C (listingLevel κ n g) (dims e x C κ n g hg) := by
  have rounds : 4 ^ n = 2 ^ (2 * n) := (pow_mul 2 2 n).symm
  have given : 2 * 4 ^ g = 2 ^ (2 * g + 1) := by rw [pow_succ', pow_mul]; rfl
  have key {Λ a b f} (ab : b < a) (small : 2 * κ + f < 2 ^ b) (level : Λ = 2 ^ a + (2 ^ b + (2 * κ + f)))
      (hf : f ≤ 1) (sum : a + b = 2 * n + 2 * g + 1) (hN : f * 2 ^ a + (1 - f) * 2 ^ b = 4 ^ n)
      (hG : (1 - f) * 2 ^ a + (1 - (1 - f)) * 2 ^ b = 2 * 4 ^ g) :
      Reads (manyRounds e x) x C Λ (dims e x C κ n g hg) := by
    obtain ⟨high, low, rest, log⟩ := eval_digits ab small
    rw [← level] at high low rest log
    have words : wordsE.eval Λ = κ := by simp only [wordsE, LenExpr.eval, rest]; omega
    have flag : flagE.eval Λ = f := by simp only [flagE, LenExpr.eval, rest, words]; omega
    have number : (manyRounds e x).number.eval Λ = numberWords n g + x := by
      simp only [manyRounds, LenExpr.eval, low, log, Nat.log2_two_pow, numberWords]; omega
    have query : (manyRounds e x).query.eval Λ = (κ + 1) ^ e := by simp only [manyRounds, LenExpr.eval, words]
    refine ⟨words, query, query, rfl, rfl, number, rfl,
      .trans (by simp only [manyRounds, pickE, LenExpr.eval, flag, high, low]) hG,
      .trans (by simp only [manyRounds, pickE, LenExpr.eval, flag, high, low]) hN, rfl, ?_, ?_⟩
    · obtain ⟨-, -, -, -, rows, -, row, -⟩ := (dims e x C κ n g hg).facts
      have digits := reach_digits Λ
      have exponent : a + b < 2 ^ a + 2 ^ b := Nat.add_lt_add a.lt_two_pow_self b.lt_two_pow_self
      change 64 * (κ + 1) ^ e + 64 * (numberWords n g + x) ≤ _ at row
      have read : wordsE.reach Λ ≤ 8 * Λ + 64 := by simp only [wordsE, LenExpr.reach]; omega
      have test : flagE.reach Λ ≤ 8 * Λ + 64 := by simp only [flagE, LenExpr.reach, LenExpr.eval, words]; omega
      simp only [List.forall_mem_cons, manyRounds, pickE, LenExpr.reach, LenExpr.eval, words, flag, high, low, log,
        Nat.log2_two_pow, max_eq_left (Nat.le_add_left 1 κ), hN, hG, max_le_iff]
      obtain rfl | rfl : f = 0 ∨ f = 1 := by omega
      all_goals and_intros <;> first | omega | nofun
    · change _ ≤ 4 ^ n + 2 * 4 ^ g + 2 * κ + 1
      obtain rfl | rfl : f = 0 ∨ f = 1 := by omega
      all_goals omega
  by_cases more : g < n
  · exact key (a := 2 * n) (b := 2 * g + 1) (f := 1) (by omega) (by omega)
      (by rw [listingLevel, ite_eq_left more]; omega) le_rfl (by omega) (by omega) (by omega)
  · exact key (a := 2 * g + 1) (b := 2 * n) (f := 0) (by omega) (by omega)
      (by rw [listingLevel, ite_eq_right more]; omega) (by omega) (by omega) (by omega) (by omega)

theorem reads_least (e x C : ℕ) : Reads (manyRounds e x) x C (listingLevel 0 1 0) (dims e x C 0 1 0 one_pos) :=
  reads_level (by decide) _

theorem like_manyRounds (e x : ℕ) : (manyRounds e x).Like (manyRounds (min e 1) x) := by
  cases e <;> simp only [Nat.zero_min, Nat.min_eq_right (Nat.le_add_left ..)] <;>
    exact ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The host, for guests with the exponent `e` for the length of their queries. -/
@[expose] def host (e x C : ℕ) (c : BinaryTree) :
    HostProgram (Adjoin (Adjoin (Adjoin Empty))) Empty (Adjoin (Adjoin (Adjoin Empty))) Empty :=
  (wrapAt (reads_least e x C) c).text

/-- The time is linear in a bound `N` for the rounds and in the size `s` of the given circuit. -/
theorem exists_timeMany_le (e x C S k : ℕ) : ∃ᵈ d : ℕ, ∀ κ n g hg T N s, T ≤ (64 * κ + n + 2) ^ k →
    4 ^ n ≤ 4 * (3 * N + 2 * κ + 2) → 4 ^ g ≤ 4 * (s + κ + 1) → let D := dims e x C κ n g hg
    D.time S T (T * 2) ≤ (N + 1) * (s + 1) * (64 * κ + n + 2) ^ d * D.ω := by
  let Γ : QL.Ctx :=
    .mk {p : ℕ × ℕ × ℕ // p.2.2 ≤ (64 * p.1 + p.2.1 + 2) ^ k} (fun _ => .nil) fun p => 64 * p.1.1 + p.1.2.1
  have hκ : PBd Γ (·.1.1) := PBd.sz.of_le fun p => by change _ ≤ 64 * p.1.1 + p.1.2.1; omega
  have hn : PBd Γ (·.1.2.1) := PBd.sz.of_le fun p => Nat.le_add_left ..
  have hT : PBd Γ (·.1.2.2) := ((PBd.sz.add (.const 2)).pow k).of_le fun p => p.2
  have query := (hκ.add (.const 1)).pow e
  have rest := pbd_apart (x := x) (C := C) hκ query query (.const 0) (hn.add (.const (x + 2))) hT
  obtain ⟨d, hd⟩ := (show PBd Γ fun p => 24 * 4 * factor S x * (p.1.2.2 * 2 + 1) * (p.1.1 + 1) ^ 2 * (_ + 6) from
    (by poly : PBd Γ _).mul (rest.add (.const 6))).exists_le
  refine ⟨d, fun κ n g hg T N s hT hn hs => ?_⟩
  intro D
  have words : D.ω ≤ (n + (x + 2)) * (g + 1) := by
    have : numberWords n g ≤ n + g + 2 := by unfold numberWords; omega
    change numberWords n g + x ≤ _
    nlinarith [Nat.zero_le (n * g), Nat.zero_le (x * g)]
  refine (D.time_le rfl words ((Nat.pow_le_pow_left (by decide) g).trans
    (Nat.le_mul_of_pos_left (4 ^ g) two_pos)) ..).trans ?_
  change factor S x * ((T * 2 + 1) * (4 ^ n + 1) * (apart x C κ _ _ 0 _ T + 3 * (2 * 4 ^ g * D.ω))) ≤ _
  have rounds : 4 ^ n + 1 ≤ 24 * ((N + 1) * (κ + 1)) := by nlinarith [Nat.zero_le (N * κ)]
  have records : 4 ^ g ≤ 4 * ((s + 1) * (κ + 1)) := by nlinarith [Nat.zero_le (s * κ)]
  have pos : 0 < 4 ^ g * D.ω := Nat.mul_pos (by positivity) D.number_pos
  grw [← hd ⟨(κ, n, T), hT⟩, Nat.le_mul_of_pos_right (apart ..) pos, rounds, records]
  exact le_of_eq (by simp only [D, dims, Dims.sized]; ring)

/-! ## The level of `PolyOracleProgram.UnrollsPerCall`: each round is a part -/

/-- The number of words of the input. -/
@[expose] def eighthE : LenExpr := .div width 8

/-- How `perCallLevel` is read, for queries of the guest with the exponent `e` and short lists with the exponent `d`. -/
@[expose] def perCall (e x d : ℕ) : Level where
  words := eighthE
  query := .pow (.add eighthE (.const 2)) e
  seen := .pow (.add eighthE (.const 2)) e
  spare := .pow (.add (.mul (.const 64) eighthE) (.const 2)) d
  number := .mul (.const (x + 1))
    (.add (.div (.add (.add (.add (.log2 .var) (.log2 width)) (.mul (.const 3) mid)) (.const 4)) 64) (.const 1))
  given := .mul (.const 2) (Machine.lead .var)
  rounds := .const 1
  parts := .add (.mul (.const 3) mid) (.const 4)

/-- The sizes for a guest that reads `8 ^ j` words, at most `16 · 8 ^ n` parts and `64 · 8 ^ g` records. -/
@[expose] def dimsPer (e x d C j n g : ℕ) (le : j ≤ g) : Dims :=
  .sized (8 ^ j) ((8 ^ j + 2) ^ e) ((8 ^ j + 2) ^ e) ((64 * 8 ^ j + 2) ^ d) x ((x + 1) * perCallWords j n g)
    (64 * 8 ^ g) 1 (3 * n + 4) C ⟨by positivity, Nat.mul_pos x.succ_pos (Nat.succ_pos _),
      (Nat.pow_le_pow_right (by decide) le).trans_lt (by have : 0 < 8 ^ g := by positivity
                                                         omega), one_pos⟩ le_rfl
    (have digits {i} (hi : i ≤ 64 * perCallWords j n g) : 2 ^ i ≤ 2 ^ (64 * ((x + 1) * perCallWords j n g)) :=
      Nat.pow_le_pow_right two_pos (hi.trans (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ x.succ_pos)))
    ⟨(mul_one _).trans_le (digits (by unfold perCallWords; omega)),
      le_of_eq_of_le (by rw [pow_add, pow_mul]; ring) (digits (i := 3 * g + 6) (by unfold perCallWords; omega))⟩)

theorem reads_perCall {d j n g : ℕ} (le : j ≤ g) (short : n ≤ 8 ^ j) :
    Reads (perCall e x d) x C (perCallLevel j n g) (dimsPer e x d C j n g le) := by
  have eight (c i : ℕ) : 2 ^ (3 * i + c) = 2 ^ c * 8 ^ i := by rw [pow_add, pow_mul, mul_comm]; rfl
  have powers : 1 ≤ 8 ^ j ∧ 8 ^ j ≤ 8 ^ g := ⟨Nat.one_le_pow _ _ (by decide), Nat.pow_le_pow_right (by decide) le⟩
  obtain ⟨high, second, last, log⟩ := eval_digits (a := 3 * g + 5) (b := 3 * j + 3) (k := n) (by omega)
    (by rw [eight]; omega)
  have level : perCallLevel j n g = 2 ^ (3 * g + 5) + (2 ^ (3 * j + 3) + n) := by simp only [eight]; rfl
  rw [← level] at high second last log
  have lower : (width.eval (perCallLevel j n g)).log2 = 3 * j + 3 := by rw [second, Nat.log2_two_pow]
  simp only [eight] at high second level
  generalize perCallLevel j n g = Λ at *
  have words : eighthE.eval Λ = 8 ^ j := by simp only [eighthE, LenExpr.eval, second]; omega
  have query : (perCall e x d).query.eval Λ = (8 ^ j + 2) ^ e := by simp only [perCall, LenExpr.eval, words]
  have spare : (perCall e x d).spare.eval Λ = (64 * 8 ^ j + 2) ^ d := by simp only [perCall, LenExpr.eval, words]
  have sum : 3 * g + 5 + (3 * j + 3) + 3 * n + 4 = 3 * (j + n + g) + 12 := by ring
  have number : (perCall e x d).number.eval Λ = (x + 1) * perCallWords j n g := by
    simp only [perCall, LenExpr.eval, log, lower, last, sum, perCallWords]
  refine ⟨words, query, query, spare, rfl, number, rfl, ?_, rfl, congrArg (3 * · + 4) last, ?_,
    show _ ≤ 1 + 64 * 8 ^ g + _ + 1 by omega⟩
  · simp only [perCall, LenExpr.eval, high]
    change _ = 64 * 8 ^ g
    omega
  · obtain ⟨-, -, -, -, rows, -, row, -⟩ := (dimsPer e x d C j n g le).facts
    have padded : (64 * 8 ^ j + 2) ^ d ≤ (dimsPer e x d C j n g le).n := le_add_right (Nat.le_add_left ..)
    have digits := reach_digits Λ
    have read : eighthE.reach Λ ≤ 8 * Λ + 64 := max_le digits.2.2.1 (by omega)
    have exponents : j < 8 ^ j ∧ g < 8 ^ g := ⟨Nat.lt_pow_self (by decide), Nat.lt_pow_self (by decide)⟩
    have more : x + 1 ≤ (x + 1) * perCallWords j n g := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    change 64 * (8 ^ j + 2) ^ e + 64 * ((x + 1) * perCallWords j n g) ≤ _ at row
    simp only [perCall, LenExpr.eval, log, lower, last] at number
    simp only [List.forall_mem_cons, perCall, LenExpr.reach, LenExpr.eval, words, high, log, lower,
      last, number, max_eq_left (show 1 ≤ 8 ^ j + 2 by omega),
      max_eq_left (show 1 ≤ 64 * 8 ^ j + 2 by omega), Nat.max_le, List.not_mem_nil, false_imp_iff, implies_true,
      and_true]
    omega

theorem reads_leastPer (e x d C : ℕ) : Reads (perCall e x d) x C (perCallLevel 0 0 0) (dimsPer e x d C 0 0 0 le_rfl) :=
  reads_perCall _ (Nat.zero_le _)

theorem like_perCall (e x d : ℕ) : (perCall e x (d + 1)).Like (perCall (min e 1) x 1) := by
  cases e <;> simp only [Nat.zero_min, Nat.min_eq_right (Nat.le_add_left ..)] <;>
    exact ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The host that sends a part for each third of a call. -/
@[expose] def hostPer (e x d C : ℕ) (c : BinaryTree) :
    HostProgram (Adjoin (Adjoin (Adjoin Empty))) Empty (Adjoin (Adjoin (Adjoin Empty))) Empty :=
  (wrapAt (reads_leastPer e x d C) c).text

theorem parts_per_le (n : ℕ) : 2 ^ (3 * n + 4) + 1 ≤ 17 * 8 ^ n := by
  rw [pow_add, pow_mul, show 2 ^ 3 = 8 from rfl]
  linarith [Nat.one_le_pow n 8 (by decide)]

/-- With a bounded number of parts for each of `m` calls, a call takes time linear in the size `s` of the given circuit,
PLUS a polynomial in the length of the input and the logarithm of the number of parts. -/
theorem exists_timePer_le (e x d C S k : ℕ) : ∃ᵈ c : ℕ, ∀ j n g le T s m Q, T ≤ (64 * 8 ^ j + 2) ^ k →
    8 ^ g ≤ 8 * (s + 8 ^ j) → Q ≤ 272 * m → let D := dimsPer e x d C j n g le
    D.time S T Q ≤ (m + 1) * ((64 * 8 ^ j + n + 2) ^ c + 2 ^ c * s) * D.ω := by
  let Γ : QL.Ctx := .mk {p : ℕ × ℕ × ℕ // p.2.2 ≤ (64 * p.1 + 2) ^ k} (fun _ => .nil) fun p => 64 * p.1.1 + p.1.2.1
  have hκ : PBd Γ (·.1.1) := PBd.sz.of_le fun p => by change _ ≤ 64 * p.1.1 + p.1.2.1; omega
  have hn : PBd Γ (·.1.2.1) := PBd.sz.of_le fun p => Nat.le_add_left ..
  have query := (hκ.add (.const 2)).pow e
  have input := ((PBd.const 64).mul hκ).add (.const 2)
  have rest := pbd_apart (x := x) (C := C) hκ query query (input.pow d)
    ((PBd.const (x + 1)).mul ((hκ.add hn).add (.const 2))) ((input.pow k).of_le fun p => p.2)
  obtain ⟨b, hb⟩ := ((PBd.const (272 * 2 * factor S x)).mul (rest.add ((PBd.const (3 * 64 * 8)).mul hκ))).exists_le
  refine ⟨b + (272 * 2 * (3 * 64 * 8) * factor S x).size, fun j n g le T s m Q hT given parts => ?_⟩
  intro D
  have words : D.ω ≤ (x + 1) * (8 ^ j + n + 2) * (g + 1) := by
    have digits : j < 8 ^ j := Nat.lt_pow_self (by decide)
    have : perCallWords j n g ≤ 8 ^ j + n + g + 1 := by unfold perCallWords; omega
    rw [mul_assoc]
    exact Nat.mul_le_mul_left _ (by nlinarith [Nat.zero_le ((8 ^ j + n) * g)])
  refine (D.time_le rfl words ((Nat.pow_le_pow_left (by decide) g).trans
    (Nat.le_mul_of_pos_left (8 ^ g) (by decide))) ..).trans ?_
  change factor S x * ((Q + 1) * 2 * (apart x C (8 ^ j) _ _ _ _ T + 3 * (64 * 8 ^ g * D.ω))) ≤ _
  have calls : Q + 1 ≤ 272 * (m + 1) := by omega
  have polynomial {c} := (hb ⟨(8 ^ j, n, T), hT⟩).trans (Nat.pow_le_pow_right (Nat.succ_pos _) (b.le_add_right c))
  have linear {c} : c ≤ 2 ^ (b + c.size) := c.lt_size_self.le.trans (Nat.pow_le_pow_right two_pos (Nat.le_add_left ..))
  grw [← polynomial, ← linear, given, calls, Nat.le_mul_of_pos_right (apart ..) D.number_pos]
  exact le_of_eq (by simp only [D, dimsPer, Dims.sized]; ring)

end QL.Expand
