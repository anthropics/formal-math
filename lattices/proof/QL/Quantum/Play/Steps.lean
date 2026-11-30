/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.Play.Orders
public import Crypto.Lang.Program.Sizes
import Crypto.Lang.Program.Overhead

/-! # The host that applies listed circuits to its qubits: one text for all levels, and its time -/

public section

namespace QL.Play

open Crypto Crypto.Lang Crypto.Asm Machine Expand

/-! ## The steps of the procedures -/

section
variable {Ω Ξ : Type} {Θ : QSig Ω Ξ} {y u t S x ω : ℕ} (hy : Suffice y u t)
include hy

private theorem fits_scan (hS : S ≤ y) (hx : x ≤ y) (hω : ω ≤ y) (pos) :
    (scan (Θ := Θ) (S := S) (x := x) (ω := ω) pos).Fits t u :=
  .of_growth hy ⟨[.X, .X, .X, 0, 0, 0, 0], [0]⟩ (by simp [*]) (by simp) (by kernel_rfl)

private theorem fits_watch (hx : x ≤ y) (hω : ω ≤ y) (pos) : (watch (Θ := Θ) (x := x) (ω := ω) pos).Fits t u :=
  .of_growth hy ⟨[.X, .X, 0, 0, 0], [0]⟩ (by simp [*]) (by simp) (by kernel_rfl)

private theorem fits_sweep (hω : ω ≤ y) (kind pos) : (sweep (Θ := Θ) (ω := ω) kind pos).Fits t u :=
  .of_growth hy ⟨[.X], [0]⟩ (by simp [*]) (by simp) (by kernel_rfl)

end

variable {D D' : Dims} {u t : ℕ}

/-- The number of pieces of work for a query, and for the start. -/
@[expose] def Dims.bulk (D : Dims) : ℕ := D.N + D.q + D.ℓ + 1

/-- What the tree machine handles bounds all sizes but those in `bulk`. -/
@[expose] def Dims.Roomy (D : Dims) : Prop :=
  64 * D.U + 64 * D.V + ((5 + D.x) * D.ω + D.x + (D.S + 1) * (6 * D.ω) + D.S) ≤ D.J

section
variable (roomy : D.Roomy) (hy : Suffice D.M u t)
include roomy hy

/-- The products of sizes that occur in the counts of steps, as linear facts for `omega`. -/
private theorem sizes : D.N * ((5 + D.x) * D.ω) ≤ D.N * D.J ∧ D.N * (D.S * (4 * D.ω)) ≤ D.N * D.J ∧
    D.N * D.S ≤ D.N * D.J ∧ D.N * (4 * D.ω) ≤ D.N * D.J ∧ D.N ≤ D.N * D.J ∧ D.S * (4 * D.ω) + 4 * D.ω ≤ D.J ∧
    D.P * (4 * D.ω) = D.N * (D.S * (4 * D.ω)) + D.N * (4 * D.ω) ∧ D.total = D.N * ((5 + D.x) * D.ω) ∧
    2 ^ 42 * (D.N * D.J + D.J) ≤ u * (D.N + 1) ∧ 2 ^ 42 * (D.q + 1) ≤ u * (D.q + 1) ∧
    2 ^ 42 * (D.ℓ + 1) ≤ u * (D.ℓ + 1) ∧ u * (D.N + 1) + u * D.q + u * D.ℓ = D.bulk * u ∧ D.M = 256 * D.J ∧
    u * (D.q + 1) = u * D.q + u ∧ u * (D.ℓ + 1) = u * D.ℓ + u ∧ u ≤ u * (D.N + 1) := by
  have room := hy.facts
  have heap : D.M = 256 * D.J := rfl
  have pos := D.number_pos
  have rows : D.S * (4 * D.ω) + 4 * D.ω ≤ (D.S + 1) * (6 * D.ω) := by nlinarith
  unfold Dims.Roomy at roomy
  have each {a} (ha : a ≤ D.J) : D.N * a ≤ D.N * D.J := Nat.mul_le_mul_left _ ha
  have records : D.N ≤ D.N * D.J := Nat.le_mul_of_pos_right _ (by omega)
  have orders : D.P * (4 * D.ω) = D.N * (D.S * (4 * D.ω)) + D.N * (4 * D.ω) := by
    unfold Dims.P
    ring
  have work : 2 ^ 42 * (D.N * D.J + D.J) ≤ u * (D.N + 1) := by
    rw [← Nat.succ_mul, mul_comm _ D.J, ← mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)
  have unit (k) : 2 ^ 42 * (k + 1) ≤ u * (k + 1) := Nat.mul_le_mul_right _ (by omega)
  have bulk : u * (D.N + 1) + u * D.q + u * D.ℓ = D.bulk * u := by
    unfold Dims.bulk
    ring
  exact ⟨each (by omega), each (by omega), each (by omega), each (by omega), records, by omega, orders, by simp, work,
    unit _, unit _, bulk, heap, Nat.mul_succ .., Nat.mul_succ .., Nat.le_mul_of_pos_right _ (Nat.succ_pos _)⟩

variable (ht : 64 * (D.bulk * u) ≤ t)
include ht

private theorem fits_compile : (compile D).Fits t (64 * (D.bulk * u)) := by
  have room := hy.facts
  have facts := D.facts
  have size := sizes roomy hy
  unfold Dims.Roomy at roomy
  have add := (fits_addInto (Θ := sig) (n := D.ω) (t := t) (by omega)).mono (show _ ≤ u by omega)
  have fill := (fits_fill (Θ := sig) (n := 64 * D.U) (t := t) (by omega)).mono (show _ ≤ u by omega)
  have scan := fits_scan (Θ := sig) (S := D.S) (x := D.x) (ω := D.ω) hy (by omega) (by omega) (by omega)
  have watch := fits_watch (Θ := sig) (x := D.x) (ω := D.ω) hy (by omega) (by omega)
  have count : (limit D).Fits t (16 * (D.bulk * u)) := by fits_records hy, u
  have gates : (scanAll D).Fits t (8 * (D.bulk * u)) := by fits_records hy, u
  have reads : (watchAll D).Fits t (8 * (D.bulk * u)) := by fits_records hy, u
  fits_records hy, D.bulk * u

private theorem fits_reply : (reply D).Fits t (64 * (D.bulk * u)) := by
  have room := hy.facts
  have facts := D.facts
  have size := sizes roomy hy
  unfold Dims.Roomy at roomy
  fits_records hy, D.bulk * u

private theorem fits_ask : ((runQuery D).seq (reply D)).Fits t (256 * (D.bulk * u)) := by
  have room := hy.facts
  have facts := D.facts
  have size := sizes roomy hy
  have orders : D.P * (2 + D.ω) ≤ D.P * (4 * D.ω) := Nat.mul_le_mul_left _ (by omega)
  refine Stmt.Fits.mono ((takes_play (v := 64 * (D.bulk * u)) (fits_compile roomy hy ht) ?_).seq
    (fits_reply roomy hy ht)) (by omega)
  side

omit ht in
private theorem fits_coin : ((runCoin D).seq (land D)).Fits t (64 * u) := by
  have room := hy.facts
  have facts := D.facts
  have size := sizes roomy hy
  have sweep := fits_sweep (Θ := sig) (ω := D.ω) hy (by omega)
  have fill := (fits_fill (Θ := sig) (n := 64) (t := t) (by omega)).mono (show _ ≤ u by omega)
  have before : (prepare D).Fits t (16 * u) := by fits_records hy, u
  have after : (land D).Fits t (16 * u) := by fits_records hy, u
  refine Stmt.Fits.mono ((takes_play (v := u) before ?_).seq after) (by omega)
  side

private theorem fits_preP {e} (he : e.Fits t u) : (preP D e).Fits t (2 ^ 13 * (D.bulk * u)) := by
  have room := hy.facts
  have facts := D.facts
  have size := sizes roomy hy
  unfold Dims.Roomy at roomy
  have fill (n) (hn : n ≤ D.J) := (fits_fill (Θ := sig) (n := n) (t := t) (by omega)).mono (show _ ≤ u by omega)
  have digits : D.π ≤ D.J := (Nat.le_add_right D.π D.ω).trans (by omega : D.n ≤ D.J)
  have ones := fill D.π digits
  have number := fill D.ω (by omega)
  have small := fits_smallW (Θ := sig) (M := D.M) (W := D.J) (n := D.n) hy le_rfl (by omega) (by omega) D.rows_le
  have pack := fits_packRecords (Θ := sig) (n := D.S) (x := 1) (ω := D.ω) hy (by omega) (by omega) (by omega)
  have square : 2 ^ 42 * (D.M * D.M) ≤ u :=
    (Nat.mul_le_mul_left _ (sq D.M ▸ Nat.pow_le_pow_right hy.pos (by decide))).trans hy.unit
  have library : (libOf (Θ := sig) 2 D.M e).Fits t (32 * u) := by
    fits hy, u
    omega
  have table : (tabulate D e).Fits t (64 * u) := by
    fits hy, u
    all_goals omega
  have copy := Expand.fits_copy (Θ := sig) (n := D.ℓ) (t := t) (by omega)
  fits_records hy, u

end

/-! ## The sizes are read off the level -/

/-- How the sizes are computed from the level. -/
structure Level : Type where
  (input output seen number records qubits precision : LenExpr)

namespace Level

variable (L : Level) (x C C' : ℕ)

/-- The number of bits of a row. -/
@[expose] def row : LenExpr := .add L.precision L.number

/-- The number of rows of the table. -/
@[expose] def rows : LenExpr := .pow (.add L.row (.const 2)) C

/-- The number of steps of the tree machine. -/
@[expose] def steps : LenExpr :=
  .pow (.mul (.const 64) (.add (.add (.add L.row L.seen) L.output) (.const (x + 6)))) (C + C' + 2)

/-- The weight of the formulas for the homes of the variables; no size is computed for it. -/
@[expose] def weight : ℕ :=
  let query : LenExpr := .mul L.records (.mul (.const (5 + x)) (.mul L.number (.const 1)))
  let lines : LenExpr := .add (.mul L.records (L.rows C)) L.records
  let gates : LenExpr := .mul lines (.mul (.const 4) L.number)
  let reads : LenExpr := .mul (.const (64 + 64)) (.mul (.const 4) L.number)
  (([L.input, L.output, L.seen, .const x, L.number, L.records, L.qubits, L.precision, L.rows C, L.steps x C C', L.row,
    .mul (.const 256) (L.steps x C C'), query, .mul (.const 64) query, gates, reads, L.input] ++
    [L.input, L.output, query, query, .const 1, gates, reads, .add (.add lines (.mul (.const 64) L.seen)) (.const 128),
      .mul (L.rows C) (.mul (.const (5 + 1)) L.number)]).map (·.weight + 1)).sum + 1

end Level

/-- The sizes are read off the level `Λ`, by arithmetic on numbers that are not larger than the work for a query. -/
structure Reads (L : Level) (x C C' Λ : ℕ) (D : Dims) : Prop where
  input : L.input.eval Λ = D.ℓ
  output : L.output.eval Λ = D.V
  seen : L.seen.eval Λ = D.U
  extra : (LenExpr.const x).eval Λ = D.x
  number : L.number.eval Λ = D.ω
  records : L.records.eval Λ = D.N
  qubits : L.qubits.eval Λ = D.q
  precision : L.precision.eval Λ = D.π
  rows_eq : D.S = (D.n + 2) ^ C
  steps_eq : D.J = (64 * (D.n + D.U + D.V + (D.x + 6))) ^ (C + C' + 2)
  reach : ∀ e ∈ [L.input, L.output, L.seen, L.number, L.records, L.qubits, L.precision], e.reach Λ ≤ D.bulk * D.J
  level : Λ ≤ D.bulk * D.J

variable {L : Level} {x C C' Λ Λ' : ℕ} (h : Reads L x C C' Λ D) (h' : Reads L x C C' Λ' D')

include h in
theorem Reads.rows : (L.rows C).eval Λ = D.S := by
  simp only [h.rows_eq, Level.rows, Level.row, LenExpr.eval, h.number, h.precision]

include h in
theorem Reads.steps : (L.steps x C C').eval Λ = D.J := by
  have extra : x = D.x := h.extra
  simp only [h.steps_eq, Level.steps, Level.row, LenExpr.eval, h.number, h.precision, h.seen, h.output, extra]

private theorem room_le (n z C C' : ℕ) : (n + 2) ^ C * (64 * (n + z + 6)) ^ 2 ≤ (64 * (n + z + 6)) ^ (C + C' + 2) :=
  ((Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _)).trans_eq (pow_add ..).symm).trans
    (Nat.pow_le_pow_right (by omega) (by omega))

include h in
private theorem Reads.roomy : D.Roomy ∧ (D.n + 2) ^ C ≤ D.J := by
  have room := room_le D.n (D.U + D.V + D.x) C C'
  have pos : 1 ≤ D.S := h.rows_eq ▸ Nat.one_le_pow _ _ (by omega)
  rw [← h.rows_eq, show D.n + (D.U + D.V + D.x) + 6 = D.n + D.U + D.V + (D.x + 6) by omega, ← h.steps_eq] at room
  obtain ⟨S, e⟩ := Nat.exists_eq_add_of_le pos
  rw [Dims.Roomy, ← h.rows_eq, e]
  rw [e, Dims.n] at room
  ring_nf at room ⊢
  omega

include h in
/-- The tree machine has the time for programs with an exponent up to `C'`, and room for texts of `C'` digits. -/
theorem Reads.le_steps {C₀ : ℕ} {c : BinaryTree} (le : C₀ + (textSize c).size ≤ C') :
    (D.n + 2) ^ C₀ ≤ D.J ∧ textSize c ≤ D.J :=
  have power {k} (hk : k ≤ C') : (D.n + 2) ^ k ≤ D.J := h.steps_eq ▸
    (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))
  ⟨power (by omega), (Nat.lt_size_self _).le.trans ((Nat.pow_le_pow_left (by omega) _).trans (power (by omega)))⟩

/-- The homes of the variables. -/
@[expose] def Reads.laid : Lang.Layout Λ (Input D) (State D) :=
  layout% [h.input, h.output, h.seen, h.extra, h.number, h.records, h.qubits, h.precision, h.rows, h.steps]

/-- The host at one level, with the statement `load` that writes the program for the table. -/
@[expose] def wrapOf (load : Code sig D.M) :
    Reduction (recording (oracleAndCoin (64 * D.total))) sig Λ D.ℓ D.V D.V [] unwired where
  layout := h.laid
  host := serve D
  pre := preP D load
  post := .skip
  result := place% (var gin gout) => gout
  lv := Λ
  level := .var .z

/-- The host at one level; `c` is the program for the table. -/
@[expose] def wrapAt (c : BinaryTree) :
    Reduction (recording (oracleAndCoin (64 * D.total))) sig Λ D.ℓ D.V D.V [] unwired :=
  wrapOf h (Machine.load _ (c ⫶ c ⫶ .nil))

/-- The length of the text, and that of the code that computes the sizes. -/
@[expose] def Reads.fixed (c : BinaryTree) : ℕ := (wrapAt h c).overhead + ((wrapAt h c).layout.block 0).length

private theorem code_preP {l l'} (hl : l.code = l'.code) : (preP D l).code = (preP D' l').code := by same_code

private theorem site_serve (E k lv) : (serve D).site E k lv = (serve D').site E k lv := by
  unfold Lang.Host.site
  congr 1
  any_goals funext o; rcases o with _ | _ | _ | _ | _
  all_goals same_code

/-- The text is the same at all levels. -/
theorem text_wrapAt (c : BinaryTree) : (wrapAt h c).text = (wrapAt h' c).text ∧ h.fixed c = h'.fixed c := by
  have extra : D.x = D'.x := h.extra.symm.trans h'.extra
  have same : (wrapAt h c).SameText (wrapAt h' c) :=
    .of_parts (by simp only [wrapAt, wrapOf, Reads.laid, extra]; rfl) (code_preP (code_loadOf ..)) rfl site_serve
  exact ⟨same.text, by rw [Reads.fixed, same.overhead, same.block, Reads.fixed]⟩

/-- The same sizes stand in the text as literals. -/
structure Level.Like (L : Level) (C : ℕ) (L₀ : Level) (C₀ : ℕ) : Prop where
  number : L.number.reads ∧ L₀.number.reads
  input : L.input.literal = L₀.input.literal
  output : L.output.literal = L₀.output.literal
  seen : L.seen.literal = L₀.seen.literal
  records : L.records.literal = L₀.records.literal
  qubits : L.qubits.literal = L₀.qubits.literal
  precision : L.precision.literal = L₀.precision.literal
  rows : (L.rows C).literal = (L₀.rows C₀).literal

/-- A bound on the length of a text with formulas of weight `w`, from the text at `h` with each instruction that writes
programs once. -/
@[expose] def Reads.bound (w : ℕ) (c : BinaryTree) : ℕ :=
  2 * textSize (c ⫶ c ⫶ .nil) * (2 ^ 11 * w ^ 4 + (wrapOf h (loadUnit _)).overhead)

theorem Reads.fixed_le {L₀ C₀ C₀' Λ₀ D₀} (h₀ : Reads L₀ x C₀ C₀' Λ₀ D₀) (like : L.Like C L₀ C₀) (c : BinaryTree) :
    h.fixed c ≤ h₀.bound (L.weight x C C') c := by
  have weight : h.laid.weight = L.weight x C C' := by
    simp only [Reads.laid, Lang.Layout.weight, Homes.weight, Home.formula, show D.x = x from h.extra.symm, Level.weight,
      Level.row, List.map_append, List.map, List.sum_append, List.sum_cons, List.sum_nil]
  rw [← weight]
  have load := below_load (Θ := sig) (M := D.M) (c ⫶ c ⫶ .nil)
  have table : (tabulate D (Machine.load _ (c ⫶ c ⫶ .nil))).Below (textSize (c ⫶ c ⫶ .nil))
      (tabulate D (loadUnit _)) := .letR (.letW (.letW (.letW (.letW (.letW (.letW (.letW (.letW
    (.left (.invoke (below_libOf load)) (.refl load.pos))))))))))
  have shortest : (wrapAt h c).overhead ≤ 2 * textSize (c ⫶ c ⫶ .nil) * (wrapOf h (loadUnit _)).overhead :=
    (wrapAt h c).overhead_le (.left (.invoke table) (.refl load.pos))
  have extra : D.x = x ∧ D₀.x = x := ⟨h.extra.symm, h₀.extra.symm⟩
  have steps {L : Level} (read : L.number.reads) (C C') : (L.steps x C C').literal = none :=
    ite_eq_left (by simp [Level.steps, Level.row, LenExpr.reads, read])
  have none {e : LenExpr} (read : e.reads) : e.literal = none := ite_eq_left read
  have sizes : (wrapOf h (loadUnit _)).overhead + (h.laid.block 0).length ≤
      2 ^ 11 * h.laid.weight ^ 4 + (wrapOf h₀ (loadUnit _)).overhead := by
    refine Reduction.overhead_le_of_sorts (X := wrapOf h (loadUnit _)) (X' := wrapOf h₀ (loadUnit _)) le_rfl ?_
      (code_preP (code_loadOf ..)) rfl site_serve
    simp only [wrapOf, Reads.laid, Lang.Layout.sorts, Args.toList, Home.sort, Home.formula, Home.far,
      LenExpr.literal_add, LenExpr.literal_mul, LenExpr.literal_const, extra, like.input, like.output, like.seen,
      like.records, like.qubits, like.precision, like.rows, none like.number.1, none like.number.2,
      steps like.number.1, steps like.number.2]
  have pos := textSize_pos (c ⫶ c ⫶ .nil)
  refine (Nat.add_le_add shortest (Nat.le_mul_of_pos_left _ (by omega))).trans
    ((Nat.mul_add ..).ge.trans (Nat.mul_le_mul_left _ sizes))

/-! ## The time -/

/-- The unit of work. -/
@[expose] def Dims.unit (D : Dims) : ℕ := 2 ^ 43 * D.M ^ 14

/-- The time of a host with a text of length `S` whose guest makes `T` steps and asks `Q` queries. -/
@[expose] def Dims.time (D : Dims) (S T Q : ℕ) : ℕ :=
  (S + 1) * 2 ^ 20 * ((T + (Q + 1) * D.bulk) * D.unit * (opCost ((S + 1) * 2 ^ 15 * (D.bulk * D.unit)) + 1))

private theorem Dims.pow_le_unit (D : Dims) : 2 ^ 65 * D.M ^ 4 ≤ D.unit ∧ 2 ^ 65 * D.M ≤ D.unit ∧
    D.unit = 2 * D.M * (2 ^ 42 * D.M ^ 13) :=
  have facts := D.facts
  have heap : D.M = 256 * D.J := rfl
  have four : 2 ^ 65 * D.M ^ 4 ≤ D.unit :=
    calc _ ≤ 2 ^ 43 * 256 ^ 10 * D.M ^ 4 := Nat.mul_le_mul_right _ (by decide)
      _ ≤ 2 ^ 43 * D.M ^ 10 * D.M ^ 4 := by
        gcongr
        have : 0 < D.n := Nat.add_pos_right _ D.number_pos
        omega
      _ = _ := by rw [Dims.unit]; ring
  ⟨four, (Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide) _)).trans four, by rw [Dims.unit]; ring⟩

private theorem reach_le : h.laid.reach 0 ≤ 2 ^ 12 * (D.bulk * D.J) := by
  obtain ⟨roomy, rows⟩ := h.roomy
  have one : 1 ≤ D.bulk := Nat.succ_pos _
  have wide : D.J ≤ D.bulk * D.J := Nat.le_mul_of_pos_left _ one
  have most {a b} (ha : a ≤ D.bulk) (hb : b ≤ D.J) : a * b ≤ D.bulk * D.J := Nat.mul_le_mul ha hb
  have reach := h.reach
  simp only [List.forall_mem_cons] at reach
  obtain rfl : x = D.x := h.extra
  have facts := D.facts
  have base : 64 * (D.n + D.U + D.V + (D.x + 6)) ≤ D.J := h.steps_eq ▸ Nat.le_self_pow (by omega) _
  have many : D.N + D.q + D.ℓ + 1 = D.bulk := rfl
  have long : D.bulk ≤ D.bulk * D.J := Nat.le_mul_of_pos_right _ (by omega)
  have rows' : (D.S + 1) * (4 * D.ω) ≤ (D.S + 1) * (6 * D.ω) := by gcongr; decide
  unfold Dims.Roomy at roomy
  have words := most (a := D.N) (b := (5 + D.x) * D.ω) (by omega) (by omega)
  have gates := most (a := D.N) (b := D.S) (by omega) (by omega)
  have tape : (D.N * D.S + D.N) * (4 * D.ω) ≤ D.bulk * D.J :=
    (by ring : _ = D.N * ((D.S + 1) * (4 * D.ω))).trans_le (most (by omega) (by omega))
  have table : D.S * ((5 + 1) * D.ω) ≤ (D.S + 1) * (6 * D.ω) := Nat.mul_le_mul_right _ D.S.le_succ
  have row : D.π + D.ω = D.n := rfl
  simp only [Reads.laid, Lang.Layout.reach, Lang.Layout.top, Homes.reach, Home.reach, Homes.cells, Home.cells,
    Level.steps, Level.rows, Level.row, LenExpr.reach, LenExpr.eval, h.output, h.seen, h.number, h.records,
    h.precision, Lang.Shape.size, Nat.mul_one, Nat.zero_add, Nat.max_le, row, ← h.rows_eq, ← h.steps_eq,
    max_eq_left (show 1 ≤ D.n + 2 by omega), max_eq_left (show 1 ≤ 64 * (D.n + D.U + D.V + (D.x + 6)) by omega)]
  simp only [Dims.B, Dims.P, Dims.total, Nat.mul_one] at *
  have : D.ω ≤ D.n := Nat.le_add_left ..
  omega

section
variable {c : BinaryTree} {A : ℕ} (hy : Suffice D.M u (64 * (D.bulk * u))) (far : 2 ^ 9 * (D.bulk * u) ≤ A)
include hy

private theorem scale : 2 ^ 42 * (D.bulk * D.J) ≤ D.bulk * u ∧ D.N * D.J + D.q + D.ℓ + 1 ≤ 2 * (D.bulk * D.J) ∧
    u ≤ D.bulk * u ∧ (wrapAt h c).layout.reach 0 ≤ D.bulk * u := by
  have room := hy.facts
  have heap : D.M = 256 * D.J := rfl
  have scaled : 2 ^ 42 * (D.bulk * D.J) ≤ D.bulk * u := by
    rw [mul_left_comm]
    exact Nat.mul_le_mul_left _ (by omega)
  have := Nat.mul_le_mul_right D.J (show D.N ≤ D.bulk by unfold Dims.bulk; omega)
  have := Nat.le_mul_of_pos_right D.bulk (show 0 < D.J by omega)
  have many : D.N + D.q + D.ℓ + 1 ≤ D.bulk := le_rfl
  exact ⟨scaled, by omega, Nat.le_mul_of_pos_left _ (Nat.succ_pos _), (reach_le h).trans (by omega)⟩

include far

private theorem price_le : (wrapAt h c).price 1 (.inl none) ≤ 2 * (u * (opCost A + 1)) ∧
    (wrapAt h c).price 1 (.inl (some none)) ≤ 2 * (64 * u * (opCost A + 1)) ∧
    (wrapAt h c).price 1 (.inl (some (some none))) ≤ 2 * (256 * (D.bulk * u) * (opCost A + 1)) := by
  obtain ⟨-, -, one, reach⟩ := scale h (c := c) hy
  have room := hy.facts
  have served (x v) {S k z long} (served : (serve D).call x = .code S (n := k) z long)
      (fits : S.Fits (64 * (D.bulk * u)) v) (answer) (hv : v ≤ 256 * (D.bulk * u)) :
      (wrapAt h c).price 1 (.inl x) ≤ 2 * (v * (opCost A + 1)) :=
    ((serve D).price_call_one_le (T := A) served fits answer (List.length_map _)
      ((wrapAt h c).within_bounds reach) (by omega)).trans (by rw [Nat.mul_add_one]; omega)
  refine ⟨served _ _ rfl (.leaf ?_) ?_ (by omega), served _ _ rfl (fits_coin h.roomy.1 hy) ?_ (by omega),
    served _ _ rfl (fits_ask h.roomy.1 hy le_rfl) ?_ le_rfl⟩
  all_goals simp only [Src.Points, Var.exchange]; side

omit far in
private theorem fixed_le {S : ℕ} (load : (Machine.load (Θ := sig) D.M (c ⫶ c ⫶ .nil)).Fits (64 * (D.bulk * u)) u)
    (fixed : h.fixed c ≤ S) (far : 2 ^ 15 * ((S + 1) * (D.bulk * u)) ≤ A) :
    (wrapAt h c).fixed 1 ≤ 5 * (2 ^ 13 * ((S + 1) * (D.bulk * u)) * (opCost A + 1)) := by
  obtain ⟨scaled, query, one, reach⟩ := scale h (c := c) hy
  have room := hy.facts
  have size := sizes h.roomy.1 hy
  have roomy : _ ≤ D.J := h.roomy.1
  have most : D.bulk * u ≤ (S + 1) * (D.bulk * u) := Nat.le_mul_of_pos_left _ S.succ_pos
  rw [Reads.fixed] at fixed
  have pre : (wrapAt h c).pre.Fits (64 * (D.bulk * u)) (2 ^ 13 * (D.bulk * u)) := fits_preP h.roomy.1 hy le_rfl load
  have post : (wrapAt h c).post.Fits (64 * (D.bulk * u)) 0 := .skip
  have layout : (wrapAt h c).layout.cost 0 ≤ 2 ^ 13 * ((S + 1) * (D.bulk * u)) * opCost A :=
    Lang.Layout.cost_le _ (le_trans (Nat.mul_le_mul (show _ ≤ S + 1 by omega)
      (show _ ≤ 2 * (D.bulk * u) by rw [addendOps_def]; omega)) (by rw [mul_left_comm]; omega)) (by omega)
  refine ((wrapAt h c).fixed_one_le (T := A) (v := 2 ^ 13 * ((S + 1) * (D.bulk * u))) (pre.mono (by omega))
    (post.mono (Nat.zero_le _)) (by simp only [Src.Points, wrapAt, wrapOf]; side) (show _ + 2 * 3 ≤ _ by omega)
    ((wrapAt h c).within_bounds reach) ?_ (by omega)).trans (by rw [Nat.mul_add_one]; omega)
  have wide : 64 * D.total ≤ D.bulk * u := by omega
  rintro (_ | _ | _ | _ | _)
  exacts [⟨show 64 ≤ _ by omega, Nat.zero_le _⟩, ⟨Nat.zero_le _, show 64 ≤ _ by omega⟩, ⟨wide, wide⟩]

end

/-- A step of the guest costs a unit of work, and a query a unit for each record and each qubit. -/
theorem time_wrapAt {S : ℕ} {c : BinaryTree} (text : textSize (c ⫶ c ⫶ .nil) ≤ D.J) (fixed : h.fixed c ≤ S) (T Q : ℕ) :
    (wrapAt h c).time (askingTime T Q) 1 + Prog.wt Λ ≤ D.time S T Q := by
  obtain ⟨four, linear, unit⟩ := D.pow_le_unit
  have facts := D.facts
  have heap : D.M = 256 * D.J := rfl
  have pos : 0 < D.n := Nat.add_pos_right _ D.number_pos
  have one : D.unit ≤ D.bulk * D.unit := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have small : Suffice D.M (2 ^ 42 * D.M ^ 13) (64 * (D.bulk * D.unit)) := ⟨by omega, le_rfl, by omega⟩
  have hy := small.mono (u' := D.unit) (unit ▸ Nat.le_mul_of_pos_left _ (by omega))
  have load := (fits_load (Θ := sig) small (c ⫶ c ⫶ .nil) le_rfl).mono
    (unit ▸ Nat.mul_le_mul_right _ (by omega) : _ ≤ D.unit)
  have most : D.bulk * D.unit ≤ (S + 1) * (D.bulk * D.unit) := Nat.le_mul_of_pos_left _ S.succ_pos
  obtain ⟨A, address⟩ : ∃ A, 2 ^ 15 * ((S + 1) * (D.bulk * D.unit)) = A := ⟨_, rfl⟩
  obtain ⟨record, coin, ask⟩ := price_le h (c := c) (A := A) hy (by omega)
  have outside := fixed_le h hy load fixed address.le
  have told := awt_le_opCost (show Λ ≤ A by have := (scale h (c := c) hy).1; have := h.level; omega)
  have steps := Nat.mul_le_mul_left T (Nat.add_le_add (Nat.add_le_add_left record 1) coin)
  have queries := Nat.mul_le_mul_left Q ask
  have length : (wrapAt h c).overhead ≤ S := le_of_add_le_left fixed
  rw [Dims.time, mul_right_comm (S + 1) (2 ^ 15), mul_comm _ (2 ^ 15), address, Reduction.time, askingTime, Prog.wt_eq]
  have some : 1 ≤ D.unit := by omega
  have paid : opCost A + 1 ≤ D.bulk * D.unit * (opCost A + 1) := Nat.le_mul_of_pos_left _ (by omega)
  have each : T ≤ T * (D.unit * (opCost A + 1)) := Nat.le_mul_of_pos_right _ (by positivity)
  have text : S ≤ S * (D.bulk * D.unit * (opCost A + 1)) := Nat.le_mul_of_pos_right _ (by omega)
  generalize opCost A = Z, D.unit = u, D.bulk = b at *
  clear * - outside told steps queries length paid each text
  ring_nf at *
  omega

end QL.Play
