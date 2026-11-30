/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.Closings.Linear
import QL.Quantum.Long.Closings.Closing
import QL.Num.Logs.Basic

/-! # Classical programs that write circuits out and are not told the orders of magnitude

A first run computes the level from the input and the logarithm of the size of the given circuit. The time is a product
(`PolyOracleProgram.Unrolls`) or, for each call, a sum (`PolyOracleProgram.UnrollsPerCall`). -/

namespace QL

open Crypto Common Machine Play

/-! ## The time of the front -/

/-- A power of the logarithm of the size is paid for by the size. -/
theorem exists_add_le (c : ℕ) : ∃ᵈ d : ℕ, ∀ κ j, (64 * κ + j + 2) ^ c ≤ (64 * κ + 2) ^ d + 2 ^ j := by
  refine ⟨(c + (2 * c).size * c) * 2, fun κ j => ?_⟩
  have factor : (2 * c) ^ c ≤ (64 * κ + 2) ^ ((2 * c).size * c) := pow_mul (M := ℕ) .. ▸ Nat.pow_le_pow_left
    ((Nat.lt_size_self _).le.trans (Nat.pow_le_pow_left (Nat.le_add_left ..) _)) c
  calc _ ≤ (64 * κ + 2) ^ c * (j + 1) ^ c := mul_pow (M := ℕ) .. ▸ Nat.pow_le_pow_left (by nlinarith) c
    _ ≤ ((64 * κ + 2) ^ c * (2 * c) ^ c) ^ 2 + 2 ^ j := Expand.mul_pow_le ..
    _ ≤ _ := by grw [factor, ← pow_add, ← pow_mul]

set_option exponentiation.threshold 456 in
/-- The time of the front is a polynomial in `κ` PLUS a multiple of `B` and of the words of the records, if `B` has `y`
digits more than the square of the size. The numbers `22` and `455` are the exponents in `Herald.cost`. -/
theorem Play.Herald.exists_cost_le (F : Herald) (c : ℕ) : ∃ᵈ d : ℕ, ∀ κ s Y B y ω, let j := (s + 1).log2
    0 < F.ρ → Y + y ≤ (64 * κ + j + 2) ^ c → Y ≤ B → B ≤ 2 ^ y * (s + 1) ^ 2 → j < 64 * ω →
    ∃ a, Prog.awt (F.reach Y B) ≤ a ∧ F.cost s Y B a ≤ (64 * κ + 2) ^ d + 2 ^ d * (B + (s + 1) * (y + ω)) := by
  obtain ⟨d, sum⟩ := exists_add_le ((c + F.ρ + 3) * 22 + 456)
  refine ⟨d + (F.ρ + F.ρ + 470), fun κ s Y B y ω => ?_⟩
  intro j pos small le digits words
  have size : s + 1 < 2 ^ (j + 1) ∧ 2 ^ j ≤ s + 1 := ⟨Nat.lt_log2_self, Nat.log2_self_le s.succ_ne_zero⟩
  have numbers : F.ρ < 2 ^ F.ρ := Nat.lt_two_pow_self
  have far : F.reach Y B ≤ 340 * (F.ρ * B) := by
    have linear : B ≤ F.ρ * B := Nat.le_mul_of_pos_left _ pos
    unfold Herald.reach
    omega
  refine ⟨y + F.ρ + 2 * (j + 1), Prog.awt_le_of_lt (far.trans_lt (by logs [wordBits, digits, size.1.le])), ?_⟩
  obtain ⟨U, hU⟩ : ∃ U, U = 64 * κ + j + 2 := ⟨_, rfl⟩
  have two : 2 ≤ U := by omega
  have both : Y + (y + F.ρ + 2 * (j + 1)) ≤ U ^ (c + F.ρ + 3) := by
    have one : 0 < U ^ c := hU ▸ by positivity
    have address : F.ρ + 2 * (j + 1) + 1 ≤ U ^ (F.ρ + 3) := by
      have record : 2 ^ F.ρ ≤ U ^ F.ρ := Nat.pow_le_pow_left two _
      have cube : 2 * 2 * U ≤ U ^ 3 := (Nat.mul_le_mul_right U (Nat.mul_le_mul two two)).trans_eq (by ring)
      rw [pow_add]
      exact le_trans (by omega) (Nat.add_le_mul (by omega) (by omega))
    have once := Nat.le_mul_of_pos_left (F.ρ + 2 * (j + 1)) one
    rw [← hU] at small
    rw [add_assoc c, pow_add]
    exact le_trans (by omega) ((mul_add_one ..).ge.trans (Nat.mul_le_mul_left _ address))
  have first : 2 ^ 455 * (Y ^ 22 + Y * (y + F.ρ + 2 * (j + 1))) ≤ U ^ ((c + F.ρ + 3) * 22 + 456) := by
    have square : U ^ (c + F.ρ + 3) * U ^ (c + F.ρ + 3) ≤ (U ^ (c + F.ρ + 3)) ^ 22 :=
      (sq _).ge.trans (Nat.pow_le_pow_right (hU ▸ by positivity) (by decide))
    have constant : 2 ^ 456 ≤ U ^ 456 := Nat.pow_le_pow_left two _
    grw [le_of_add_le_right both, le_of_add_le_left both, square, pow_add U _ 456, pow_mul, ← constant]
    omega
  have moved : y + F.ρ + 2 * (j + 1) ≤ 2 ^ (F.ρ + 8) * (y + ω) := by
    rw [pow_add]
    nlinarith [Nat.mul_le_mul numbers (show 1 ≤ ω by omega), Nat.zero_le (2 ^ F.ρ * y)]
  have rest : 2 ^ 455 * (F.ρ * (B + (s + 1) * (y + F.ρ + 2 * (j + 1)))) + 2 ^ j ≤
      2 ^ (F.ρ + F.ρ + 470) * (B + (s + 1) * (y + ω)) := by
    have records : s + 1 ≤ B + (s + 1) * (y + ω) := le_add_left (Nat.le_mul_of_pos_right _ (by omega))
    have slower : B + (s + 1) * (y + F.ρ + 2 * (j + 1)) ≤ 2 ^ (F.ρ + 8) * (B + (s + 1) * (y + ω)) := by
      grw [moved, mul_left_comm, mul_add (2 ^ _), ← Nat.le_mul_of_pos_left B (Nat.two_pow_pos _)]
    generalize B + (s + 1) * (y + ω) = R at *
    have half : 2 ^ 455 * (F.ρ * (2 ^ (F.ρ + 8) * R)) ≤ 2 ^ (F.ρ + F.ρ + 469) * R := by logs [numbers.le]
    have other : R ≤ 2 ^ (F.ρ + F.ρ + 469) * R := Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
    grw [slower, pow_succ' 2 (F.ρ + F.ρ + 469), mul_assoc 2]
    omega
  have polynomial : U ^ ((c + F.ρ + 3) * 22 + 456) ≤ (64 * κ + 2) ^ d + 2 ^ j := hU ▸ sum κ j
  grw [Herald.cost, mul_add, first, polynomial, ← Nat.pow_le_pow_right (n := 64 * κ + 2) (by omega) (d.le_add_right _),
    ← Nat.pow_le_pow_right two_pos (Nat.le_add_left _ d), ← rest]
  omega

/-- The size times the number of digits of `p`. -/
theorem mul_size_le (s p : ℕ) : (s + 1) * p.size ≤ (2 * p + 1) * (2 * p + 1) + (s + 1) * (s + 1).log2 := by
  obtain less | more := le_total (2 ^ p.size) (s + 1)
  · exact le_add_left (Nat.mul_le_mul_left _ ((Nat.le_log2 s.succ_ne_zero).2 less))
  have power : 2 ^ p.size ≤ 2 * p + 1 := by
    obtain rfl | pos := p.eq_zero_or_pos
    · simp
    have half : 2 ^ (p.size - 1) ≤ p := Nat.lt_size.1 (Nat.sub_one_lt (Nat.size_pos.2 pos).ne')
    rw [← Nat.two_pow_pred_mul_two (Nat.size_pos.2 pos)]
    omega
  exact le_add_right (Nat.mul_le_mul (more.trans power) (p.size.lt_two_pow_self.le.trans power))

namespace Expand

variable {G : Type} [Gates G] [Gates.Matrices G] [Enc G] [Letters G] [Gates.Lawful G] [Enc.Injective G]

/-! ## The time as a product -/

omit [Gates.Lawful G] [Enc.Injective G] in
/-- The time covers the level, the bits of a query and the words of the given circuit. -/
theorem Ample.covers {x a b w} (ample : Ample x G a b w) (κ u N s : ℕ) (V : Common.QuantumCircuit G)
    (size : V.size ≤ s) :
    let k := κ + u + 1
    let n := Nat.clog 4 (3 * N + 2 * k + 2)
    let g := Nat.clog 4 (s + k + 1)
    let ω := numberWords n g + x
    let T := (N + 1) * (s + 1) * (64 * k + n + 2) ^ w.2.2 * ω
    listingLevel k n g ≤ T ∧ 64 * ((manyRounds a x).total x).eval (listingLevel k n g) ≤ T ∧ (V.size + 1) * ω ≤ T := by
  obtain ⟨_, _, -, ample⟩ := ample
  obtain ⟨_, h, F, -, given, -, -, time, -⟩ := ample κ u N s V size
  obtain ⟨level, query, records⟩ := h.le_time F _ _
  exact ⟨level.trans time, (h.total ▸ query).trans time, (Nat.mul_le_mul_right _ given).trans (records.trans time)⟩

omit [Letters G] [Gates.Lawful G] [Enc.Injective G] in
attribute [local irreducible] OracleLaw.prob in
/-- The bounds for the gates and for the steps of a run may be raised. -/
theorem _root_.QL.Common.PolyOracleProgram.Relays.mono {γ : Type} [Enc γ] {P P₀ : PolyOracleProgram} {Z : Glue G}
    {V : Common.QuantumCircuit G} {σ κ u told ρ ω W input input' size size' spent spent' time E}
    {Φ : PMF (Option γ) → Prop} (h : P.Relays ρ ω P₀ Z V σ κ u told W input input' size spent time E Φ)
    (larger : ∀ l, size l ≤ size' l) (slower : ∀ l, spent l ≤ spent' l) :
    P.Relays ρ ω P₀ Z V σ κ u told W input input' size' spent' time E Φ := by
  refine ⟨⟨h.1.halts, h.1.oracle, fun K hK => Tape.prob_eq_one_of_imp (h.1.asks K hK) ?_, h.1.output⟩, h.2⟩
  rintro r ⟨parts, l, log, each, l', copies, few, steps, good⟩
  exact ⟨parts, l, log, each, l', copies, few.trans (larger _), steps.trans (slower _), good⟩

/-- The program that computes the level and writes the circuits out with the data `w`. -/
@[expose] public def unroller (x : ℕ) (w : BinaryTree × ℕ × ℕ) (P : PolyOracleProgram) (s : Herald × ℕ) :
    PolyOracleProgram :=
  ⟨s.1.asking (writer x w P).prog, P.widthExponent, s.2⟩

/-- The gates that are written out. -/
theorem unrolled_le (N s y c d : ℕ) (two : 2 ≤ y) :
    10 * (N + y ^ c) * (s + 1) ≤ (N + 1) * (s + 1) * y ^ (d + (c + 4)) := by
  have power : 10 * y ^ c ≤ y ^ (d + (c + 4)) :=
    calc _ ≤ y ^ c * 2 ^ 4 := by omega
      _ ≤ y ^ c * y ^ 4 := by gcongr
      _ ≤ _ := (pow_add ..).ge.trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_left ..))
  have one : 1 ≤ y ^ c := Nat.one_le_pow _ _ (by omega)
  calc _ ≤ (N + 1) * (s + 1) * (10 * y ^ c) := by nlinarith [Nat.mul_le_mul_left (N * (s + 1)) one]
    _ ≤ _ := Nat.mul_le_mul_left _ power

omit [Gates.Matrices G] [Enc G] [Letters G] [Gates.Lawful G] [Enc.Injective G] in
/-- The front costs a polynomial in `κ` PLUS a multiple of the time `B` that covers the sizes of its guest and of the
words of the records, if the guest returns `out` words and `B` has `y` digits more than the square of the size. -/
theorem Case.exists_front {ι : Type} {α : ι → Type} [∀ i, Enc (α i)] {ξ : ∀ i, α i} (F : Herald) (pos : 0 < F.ρ)
    {out y : Case ξ G → ℕ} : let Γ : Ctx := .mk (Case ξ G) (fun _ => .nil) (64 * ·.κ)
    PBd Γ out → PBd Γ y → ∃ᵈ d : ℕ, ∃ q, PBd Γ q ∧ ∀ (z : Case ξ G) B ω, let s := z.V.size + 1
      B ≤ 2 ^ y z * s ^ 2 → z.j < 64 * ω → ∃ Y a, (F.unit z.κ z.j ≤ Y ∧ out z ≤ Y) ∧
        Prog.awt (F.reach Y (B + Y)) ≤ a ∧ F.cost z.V.size Y (B + Y) a ≤ q z + 2 ^ d * (B + (s * y z + s * ω + s)) := by
  intro Γ hV hy
  let Δ : Ctx := .mk (Case ξ G) (fun _ => .nil) fun z => 64 * z.κ + z.j
  have first : PBd Δ fun z => F.unit z.κ z.j := F.pbd_unit
    (PBd.sz.of_le fun z => by change _ ≤ 64 * z.κ + z.j; omega) (PBd.sz.of_le fun z => Nat.le_add_left ..)
  have wider {f} (h : PBd Γ f) : PBd Δ f := h.via (Γ := Δ) id (PBd.sz.of_le fun z => Nat.le_add_right ..)
  obtain ⟨c₁, bounded⟩ := (first.add (wider hV)).exists_le
  obtain ⟨d₁, sum⟩ := exists_add_le c₁
  let p (z : Case ξ G) := (64 * z.κ + 2) ^ d₁ + 2
  have hp : PBd Γ p := ((PBd.sz.add (.const 2)).pow d₁).add (.const 2)
  have digits : PBd Γ (p · |>.size) := hp.of_le fun _ => Nat.size_le.2 Nat.lt_two_pow_self
  obtain ⟨c, small⟩ := ((first.add (wider hV)).add (wider (hy.add digits))).exists_le
  obtain ⟨d, cost⟩ := F.exists_cost_le c
  refine ⟨d + 7, fun z => (64 * z.κ + 2) ^ d + 2 ^ d * (p z + (2 * p z + 1) * (2 * p z + 1)),
    ((PBd.sz.add (.const 2)).pow d).add ((PBd.const_two_pow d).mul (by poly)), fun z B ω => ?_⟩
  intro s time words
  have few : F.unit z.κ z.j + out z + 2 ≤ p z + s := by
    have added : _ ≤ (64 * z.κ + 2) ^ d₁ + 2 ^ z.j := (bounded z).trans (sum ..)
    have power : 2 ^ z.j ≤ s := Nat.log2_self_le (Nat.succ_ne_zero _)
    unfold p
    omega
  have both : B + (F.unit z.κ z.j + out z) ≤ 2 ^ (y z + (p z).size) * s ^ 2 := by
    have square : s ≤ s ^ 2 ∧ 1 ≤ s ^ 2 := ⟨Nat.le_self_pow two_ne_zero _, Nat.one_le_pow _ _ (Nat.succ_pos _)⟩
    have long : (p z + 1) * (2 ^ y z * s ^ 2) ≤ 2 ^ (p z).size * (2 ^ y z * s ^ 2) :=
      Nat.mul_le_mul_right _ (p z).lt_size_self
    have more : s ^ 2 ≤ 2 ^ y z * s ^ 2 := Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
    obtain ⟨p', hp'⟩ : ∃ p', p z = p' + 2 := ⟨_, rfl⟩
    rw [pow_add, mul_comm (2 ^ y z), mul_assoc]
    nlinarith [Nat.mul_le_mul_left p' (square.2.trans more)]
  obtain ⟨a, address, steps⟩ := cost z.κ z.V.size _ _ _ ω pos (small z) (Nat.le_add_left ..) both words
  refine ⟨_, a, ⟨Nat.le_add_right .., Nat.le_add_left ..⟩, address, steps.trans ?_⟩
  have records : s * (p z).size ≤ (2 * p z + 1) * (2 * p z + 1) + s * (64 * ω) :=
    (mul_size_le ..).trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ words.le) _)
  change _ + _ * (_ + s * _) ≤ _
  grw [mul_add s, mul_add s, records, le_of_add_le_left few]
  ring_nf
  omega

omit [Gates.Matrices G] [Enc G] [Letters G] [Gates.Lawful G] [Enc.Injective G] in
/-- The number `N` has polynomially many digits. -/
theorem Case.exists_count {ι : Type} {α : ι → Type} [∀ i, Enc (α i)] {ξ : ∀ i, α i} {N : ι → ℕ}
    (hN : Poly (.given ξ) N) :
    ∃ y, PBd (.mk (Case ξ G) (fun _ => .nil) (64 * ·.κ)) y ∧ ∀ z : Case ξ G, N z.i + 1 ≤ 2 ^ y z := by
  obtain ⟨d, digits⟩ := hN.un_size.bd.exists_le
  refine ⟨fun z => (64 * z.κ + 2) ^ d, (PBd.sz.add (.const 2)).pow d, fun z => ?_⟩
  have short : leafCount (ξ z.i) ≤ 64 * z.κ := z.given.begins.size_le.trans (by omega)
  exact (Nat.lt_size_self _).trans_le (Nat.pow_le_pow_right two_pos
    ((digits z.i).trans (Nat.pow_le_pow_left (Nat.add_le_add_right short 2) d)))

omit [Gates.Matrices G] [Enc G] [Letters G] [Gates.Lawful G] [Enc.Injective G] in
/-- The words of a number hold the size and are at most linear in it. -/
theorem Case.words_le {ι : Type} {α : ι → Type} [∀ i, Enc (α i)] {ξ : ∀ i, α i} (N : ι → ℕ) (x : ℕ) (z : Case ξ G) :
    z.j < 64 * z.ω N 0 x ∧ z.ω N 0 x ≤ (z.n N 0 + z.κ + x + 8) * (z.V.size + 1) := by
  have narrower : (z.j + 3) / 64 + 1 + x ≤ z.ω N 0 x := (z.le_pow N 0 x).2.2.2
  have size : z.j ≤ z.V.size := Nat.lt_succ_iff.1 ((Nat.log2_lt (Nat.succ_ne_zero _)).2 Nat.lt_two_pow_self)
  have most : z.g ≤ z.j + 1 + (z.κ + 1) := Nat.clog_le_of_le_pow (by
    have circuit : 2 ^ (z.j + 1) ≤ 4 ^ (z.j + 1) := Nat.pow_le_pow_left (by decide) _
    have input : z.κ + 1 < 4 ^ (z.κ + 1) := Nat.lt_pow_self (by decide)
    have pos : 0 < 2 ^ (z.j + 1) := Nat.two_pow_pos _
    rw [pow_add 4, show 2 ^ (z.j + 1) - 1 + (z.κ + 1) + 1 = 2 ^ (z.j + 1) + (z.κ + 1) by omega]
    nlinarith [Nat.le_self_pow (z.κ.succ_ne_zero) 4])
  have words : z.ω N 0 x ≤ z.n N 0 + z.κ + x + 8 + z.V.size := by
    simp only [ω, numberWords]
    omega
  exact ⟨by omega, words.trans (by nlinarith)⟩

attribute [local irreducible] Herald.asking OracleLaw.prob Executes in
/-- The clause of `PolyOracleProgram.Unrolls` on one input, for the front that computes the level followed by the
writer. -/
theorem Case.unrolls {x : ℕ} (narrow : Narrow G x) {P : PolyOracleProgram} {w}
    (ample : Ample x G P.widthExponent P.timeExponent w) {ι : Type} {α : ι → Type} [∀ i, Enc (α i)] {ξ : ∀ i, α i}
    {N : ι → ℕ} {z : Case ξ G} {γ : Type} [Enc γ] [Enc.Injective γ] {σ : z.V.State} {ok : Template G → Prop} {Q}
    {Φ : PMF (Option γ) → Prop} {E} (hV : z.V.WellFormed) (hP : P.CoherentWithState 0 (ξ z.i) z.V σ ok Q (z.size N 0) Φ)
    (asks : P.Asks 0 (ξ z.i) (z.V.specWithState σ G) E) {first : BinaryTree} {n Y B T d v : ℕ} {a}
    (announced : Long.Announces first a (join z.κ z.j) (z.words x) n (z.sizes N 0 x P.widthExponent)) :
    let F : Herald := ⟨5 + x, x, first, a⟩; let S := z.written N 0 x w.2.2
    F.unit z.κ z.j ≤ Y ∧ (z.κ + 2) ^ P.widthExponent ≤ Y → Prog.awt (F.reach Y (S + Y)) ≤ v →
    10 * (z.size N 0 + P.time z.κ 0) * (z.V.size + 1) ≤ B → 6 * S + F.cost z.V.size Y (S + Y) v ≤ T →
    (unroller x w P (F, d)).Relays (5 + x) (z.ω N 0 x) P (glue G) z.V
      σ.1 z.κ 0 [z.κ, z.V.size] (64 * ((manyRounds P.widthExponent x).total x).eval (z.level N 0)) z.input (z.words x)
      (fun _ => B) (fun _ => T) T E Φ := by
  intro F S small address gates late
  obtain ⟨rounds, -, size, -⟩ := z.le_pow N 0 x
  obtain ⟨fit, few, some, words⟩ := z.listed x narrow
  have wider := z.add_gap N 0 x
  have total : ((manyRounds P.widthExponent x).total x).eval (z.level N 0) = z.query N 0 x P.widthExponent :=
    (reads_level (C := 0) (by omega) z.lt_given).total.trans (total_dimsOver (C := 0) (C' := 0) _ (room x _ _)).symm
  obtain ⟨level, query, records⟩ : z.level N 0 ≤ S ∧ 64 * _ ≤ S ∧ (z.V.size + 1) * z.ω N 0 x ≤ S :=
    ample.covers z.κ 0 _ _ z.V size
  have number : 0 < (z.V.size + 1) * z.ω N 0 x := Nat.mul_pos (Nat.succ_pos _) (wider ▸ Nat.add_pos_left some.2 _)
  rw [total] at query ⊢
  refine ample.relays hV hP asks size z.given (fun _ => gates)
    (slow := (6 * · + F.cost z.V.size Y (S + Y) v)) total.symm fun halts => ?_
  have mirror := Herald.mirrors_asking (F := F) (B := S + Y) (A := (writer x w P).prog) z.given.1 fit few some words
    announced small (by rw [wider]; omega) (by omega) address late
  rw [wider] at mirror
  exact mirror halts

/-- The time of the guest, six times, and that of the front are multiples of `U`. -/
private theorem product_le {S U s ω p q y L front : ℕ} (time : S ≤ U * p) (words : s * ω ≤ U) (pos : 0 < s ∧ 0 < ω)
    (cost : front ≤ q + L * (S + (s * y + s * ω + s))) : 6 * S + front ≤ U * (6 * p + q + L * (p + (y + 2))) := by
  have size : s ≤ U := (Nat.le_mul_of_pos_right _ pos.2).trans words
  grw [cost, time, words, size, Nat.le_mul_of_pos_left q (pos.1.trans_le size)]
  exact le_of_eq (by ring)

attribute [local irreducible] PolyOracleProgram.Relays in
/-- The closing for the circuits over `G`: if `N` is computed from the input, the host need not be told it. -/
public theorem exists_unrolls {x : ℕ} (narrow : Narrow G x) (P : PolyOracleProgram) {w}
    (ample : Ample x G P.widthExponent P.timeExponent w) {ι : Type} {α γ : ι → Type} [∀ i, Enc (α i)] [∀ i, Enc (γ i)]
    [∀ i, Enc.Injective (γ i)] {ξ : ∀ i, α i} {N : ι → ℕ} (hN : Poly (.given ξ) N) :
    ∃ᵈ s : Herald × ℕ, ∀ i (V : Common.QuantumCircuit G) (σ : V.State)
      (ok : Template G → Prop) Q (Φ : PMF (Option (γ i)) → Prop) E,
        V.WellFormed → P.CoherentWithState 0 (ξ i) V σ ok Q (N i) Φ → P.Asks 0 (ξ i) (V.specWithState σ G) E →
      (unroller x w P s).Unrolls x (glue G) ((manyRounds P.widthExponent x).total x) P (ξ i) V σ.1 (N i) E Φ := by
  obtain ⟨first, a, announces⟩ := Case.exists_announces (G := G) N 0 x hN P.widthExponent
  let Γ : Ctx := .mk (Case ξ G) (fun _ => .nil) (64 * ·.κ)
  obtain ⟨y, hy, count⟩ := Case.exists_count (G := G) hN
  have hκ : PBd Γ (·.κ) := PBd.sz.of_le fun z => by change _ ≤ 64 * z.κ; omega
  have hn : PBd Γ (·.n N 0) := (hy.add (hκ.add (.const 3))).of_le fun z => Nat.clog_le_of_le_pow (by
    have input : z.κ + 1 ≤ 4 ^ z.κ := Nat.lt_pow_self (by decide)
    have rounds : N z.i + 1 ≤ 4 ^ y z := (count z).trans (Nat.pow_le_pow_left (by decide) _)
    rw [Case.size, pow_zero, pow_add, pow_add]
    nlinarith)
  let p (z : Case ξ G) := 2 * (64 * (z.κ + 1) + z.n N 0 + 2) ^ w.2.2
  let r (z : Case ξ G) := z.n N 0 + z.κ + x + 8
  have ⟨guest, number⟩ : PBd Γ p ∧ PBd Γ r := ⟨by poly [p], by poly [r]⟩
  obtain ⟨d, q, hq, front⟩ := Case.exists_front (G := G) ⟨5 + x, x, first, a⟩ (Nat.add_pos_left (by decide) _)
    ((hκ.add (.const 2)).pow P.widthExponent) (hy.add (guest.mul number))
  have rest : PBd Γ fun z => 2 ^ d * (p z + (y z + p z * r z + 2)) := (PBd.const_two_pow d).mul (by poly)
  obtain ⟨b, bound⟩ := ((((PBd.const 6).mul guest).add hq).add rest).exists_le
  refine ⟨(⟨5 + x, x, first, a⟩, b + (P.timeExponent + 4)), fun i V σ ok Q Φ E hV hP asks κ input given => ?_⟩
  intro n g ω T
  let z : Case ξ G := ⟨i, κ, input, V, given⟩
  obtain ⟨_, announced⟩ := announces z
  have same : z.size N 0 = N i := mul_one _
  have power : 2 ^ (z.j + 1) - 1 + 1 = 2 ^ (z.j + 1) ∧ 2 ^ (z.j + 1) ≤ 2 * (V.size + 1) :=
    ⟨Nat.sub_add_cancel Nat.one_le_two_pow, Nat.two_pow_log2_succ_le⟩
  have ⟨rounds, records⟩ : n = z.n N 0 ∧ g = z.g :=
    ⟨by rw [Case.n, same],
      congrArg (Nat.clog 4) (show 2 ^ (z.j + 1) + (κ + 1) = 2 ^ (z.j + 1) - 1 + (κ + 1) + 1 by omega)⟩
  have wide : z.ω N 0 x = ω := by rw [Case.ω, ← rounds, ← records]
  have words : z.j < 64 * ω ∧ ω ≤ r z * (V.size + 1) := wide ▸ z.words_le N x
  have time : z.written N 0 x w.2.2 ≤ (N i + 1) * (V.size + 1) * p z * ω := by
    grw [Case.written, same, power.1, power.2, wide]
    exact le_of_eq (by simp only [p]; ring)
  obtain ⟨Y, v, small, address, cost⟩ := front z (z.written N 0 x w.2.2) ω (by
    grw [time, words.2, show N i + 1 ≤ _ from count z, pow_add, ← (p z * r z).lt_two_pow_self.le]
    exact le_of_eq (by ring)) words.1
  suffices late : 6 * z.written N 0 x w.2.2 + Herald.cost _ V.size Y (z.written N 0 x w.2.2 + Y) v ≤ T * ω by
    have relays := Case.unrolls (d := b + (P.timeExponent + 4)) narrow ample hV (same ▸ hP) asks announced small address
      (show _ ≤ T from same ▸ unrolled_le _ _ _ _ _ (Nat.le_add_left ..)) late
    rwa [wide, Case.level, ← rounds, ← records] at relays
  have unit : (V.size + 1) * ω ≤ (N i + 1) * (V.size + 1) * ω :=
    Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  refine (product_le (time.trans_eq (mul_right_comm ..)) unit ⟨V.size.succ_pos, by omega⟩ cost).trans ?_
  exact (mul_right_comm ..).trans_le (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
    ((bound z).trans (Nat.pow_le_pow_right (Nat.succ_pos _) (b.le_add_right _)))))

/-! ## The time as a sum -/

namespace Case

variable {ι : Type} {α : ι → Type} [∀ i, Enc (α i)] {ξ : ∀ i, α i} (N : ι → ℕ) (x : ℕ) (z : Case ξ G)

/-- The order of magnitude of the calls in a template. -/
abbrev calls : ℕ := Nat.clog 8 (N z.i + 1)
/-- The order of magnitude of the input. -/
abbrev filled : ℕ := Nat.clog 8 (z.κ + z.calls N)
/-- The order of magnitude of the circuit. -/
abbrev lines : ℕ := Nat.clog 8 (2 ^ (z.j + 1) + 8 ^ z.filled N)
/-- The words of a number. -/
abbrev wide : ℕ := (x + 1) * perCallWords (z.filled N) (z.calls N) (z.lines N)
/-- The words of a part: `Dims.total` of `dimsPer`, literally (one round, numbers of `wide` words). -/
abbrev part (e d : ℕ) : ℕ :=
  1 * ((3 * (64 * (8 ^ z.filled N + 2) ^ e + (64 * 8 ^ z.filled N + 2) ^ d + (8 ^ z.filled N + 1) *
    ((5 + x) * (64 * z.wide N x))) + 1) * ((5 + x) * (z.wide N x * 1)) +
      64 * 8 ^ z.lines N * (3 * ((5 + x) * (z.wide N x * 1))))

/-- The numbers that the first run writes. -/
abbrev sizesPer (e d : ℕ) : List ℕ :=
  let ω₀ := sizeWords z.V.size + x; let gap := z.wide N x - ω₀; let pad := 8 ^ z.filled N - z.κ
  [perCallLevel (z.filled N) (z.calls N) (z.lines N), ω₀, gap, z.κ + nextPow2 (z.V.size + 1) * (5 + x) * ω₀,
    z.κ + pad + nextPow2 (z.V.size + 1) * (5 + x) * (ω₀ + gap), (8 ^ z.filled N + 2) ^ e, pad] ++
  [64 * z.part N x e d]

omit [Gates.Matrices G] [Letters G] [Gates.Lawful G] [Enc.Injective G] in
/-- The first run computes the level and the sizes. -/
theorem exists_announcesPer (hN : Poly (.given ξ) N) (e d : ℕ) :
    ∃ᵈ (first : BinaryTree) (a : ℕ × ℕ), ∀ z : Case ξ G, ∃ n,
    Long.Announces first a (join z.κ z.j) (z.words x) n (z.sizesPer N x e d) := by
  let Γ := top (fun z : Case ξ G => join z.κ z.j) (·.words x)
  obtain ⟨hκ, hj, count, power, narrow⟩ := knows (G := G) N x hN
  have calls : PolyU Γ (·.calls N) := .un_clog (.const 8) (by poly)
  have filled : PolyU Γ (·.filled N) := .un_clog (.const 8) (by poly)
  have lines : PolyU Γ (·.lines N) := .un_clog (.const 8) (by poly)
  obtain ⟨first, a, h⟩ := Long.exists_announces (k := fun z : Case ξ G => join z.κ z.j) (input := (·.words x))
    (xs := (·.sizesPer N x e d)) (by poly [sizesPer, part, wide, perCallLevel, perCallWords])
  exact ⟨first, a, fun z => ⟨_, h z⟩⟩

omit [Gates.Matrices G] [Enc G] [Letters G] [Gates.Lawful G] [Enc.Injective G] in
/-- The orders of magnitude are as large as needed, and not much larger. -/
theorem sizes_per : z.κ + z.calls N ≤ 8 ^ z.filled N ∧ 8 ^ z.filled N ≤ 8 * (z.κ + z.calls N) + 1 ∧
    z.filled N ≤ z.lines N ∧ z.j < 64 * z.wide N x ∧ sizeWords z.V.size + x ≤ z.wide N x ∧
    z.wide N x ≤ (x + 1) * (2 * 8 ^ z.filled N + z.calls N + 3) * (z.V.size + 1) := by
  have above : 2 ^ (z.j + 1) + 8 ^ z.filled N ≤ 8 ^ z.lines N := Nat.le_pow_clog (by decide) _
  have digits : z.j + 1 ≤ 3 * z.lines N :=
    (Nat.pow_le_pow_iff_right one_lt_two).1 (pow_mul 2 3 _ ▸ le_of_add_le_left above)
  have most : z.lines N ≤ z.j + 1 + z.filled N + 1 := Nat.clog_le_of_le_pow (by
    have circuit : 2 ^ (z.j + 1) ≤ 8 ^ (z.j + 1) := Nat.pow_le_pow_left (by decide) _
    rw [pow_succ 8, pow_add 8]
    nlinarith [Nat.one_le_pow (z.j + 1) 8 (by decide), Nat.one_le_pow (z.filled N) 8 (by decide)])
  have size : z.j ≤ z.V.size := Nat.lt_succ_iff.1 ((Nat.log2_lt (Nat.succ_ne_zero _)).2 Nat.lt_two_pow_self)
  have small : z.filled N < 8 ^ z.filled N := Nat.lt_pow_self (by decide)
  have words : (z.j + 3) / 64 + 1 ≤ perCallWords (z.filled N) (z.calls N) (z.lines N) ∧
      z.j < 64 * perCallWords (z.filled N) (z.calls N) (z.lines N) ∧
      perCallWords (z.filled N) (z.calls N) (z.lines N) ≤ 2 * 8 ^ z.filled N + z.calls N + 3 + z.V.size := by
    unfold perCallWords
    omega
  refine ⟨Nat.le_pow_clog (by decide) _, ?_, (Nat.pow_le_pow_iff_right (by decide)).1 (le_of_add_le_right above),
    words.2.1.trans_le (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ x.succ_pos)), ?_, ?_⟩
  · obtain zero | pos := (z.κ + z.calls N).eq_zero_or_pos
    · simp [filled, zero]
    · exact le_add_right (Nat.pow_clog_lt_mul (by decide) pos).le
  · change (z.j + 3) / 64 + 1 + x ≤ (x + 1) * _
    nlinarith [words.1, Nat.zero_le ((z.j + 3) / 64)]
  · rw [mul_assoc]
    exact Nat.mul_le_mul_left _ (words.2.2.trans (by nlinarith))

end Case

/-- The program that computes the level and writes the circuits out, a part for each third of a call. -/
@[expose] public def unrollerPer (x : ℕ) (w : BinaryTree × ℕ × ℕ × ℕ) (P : PolyOracleProgram) (s : Herald × ℕ) :
    PolyOracleProgram :=
  ⟨s.1.asking (writerPer x w P).prog, P.widthExponent, s.2⟩

/-- CONSISTENCY, for `PolyOracleProgram.UnrollsPerCall`: zeros after the input do not change what it gives. -/
public theorem gives_rightpad {α : Type} [Enc α] {ξ : α} {κ k : ℕ} {input : List Word} (h : Gives κ input ξ)
    (le : κ ≤ k) : Gives k (input.rightpad k 0) ξ := by
  have same (l : List Word) n : wordsNum (l ++ .replicate n 0) = wordsNum l := by
    induction l with
    | nil => induction n <;> simp_all [wordsNum, List.replicate_succ]
    | cons _ _ ih => simp only [List.cons_append, wordsNum, ih]
  refine ⟨by simp [h.1, le], h.2.trans (List.prefix_iff_getElem.2 ⟨by simpa using le, fun i hi => ?_⟩)⟩
  simp only [List.rightpad, same, List.getElem_ofFn]

/-- The time of the guest for `c` calls, six times, and that of the front, which contains the time for no call and
`64 + 2` times the words of the records: a polynomial PLUS a multiple of the size `s`, for each call. -/
private theorem sum_le {c p q P K L s y j ω front : ℕ} (pos : 0 < ω) (words : j < 64 * ω)
    (digits : (s + 1) * y ≤ P + (s + 1) * j)
    (cost : front ≤ q + L * ((0 + 1) * (p + K * (2 * (s + 1))) * ω + ((s + 1) * y + (s + 1) * ω + (s + 1)))) :
    6 * ((c + 1) * (p + K * (2 * (s + 1))) * ω) + front ≤
      (c + 1) * ((6 + L) * (p + 2 * K) + q + L * (P + 66) + ((6 + L) * (2 * K) + 66 * L) * s) * ω := by
  have records : (s + 1) * y + (s + 1) * ω + (s + 1) ≤ (P + 66 * (s + 1)) * ω := by
    nlinarith [Nat.mul_le_mul_left (s + 1) words.le, Nat.mul_le_mul_left P pos, Nat.mul_le_mul_left (s + 1) pos]
  have start : front ≤ (q + L * (p + K * (2 * (s + 1)) + (P + 66 * (s + 1)))) * ω := by
    grw [cost, records, Nat.le_mul_of_pos_right q pos]
    exact le_of_eq (by ring)
  grw [start, Nat.le_mul_of_pos_left (n := c + 1) ((q + _) * ω) c.succ_pos]
  exact le_of_eq (by ring)

/-- The factor of the size is at most a power of two. -/
private theorem factor_le (b k c : ℕ) : (6 + 2 ^ c) * (2 * 2 ^ k) + 66 * 2 ^ c ≤ 2 ^ (b + (k + c + 8)) := by
  refine le_trans ?_ (Nat.pow_le_pow_right two_pos (Nat.le_add_left ..))
  rw [pow_add, pow_add]
  nlinarith [Nat.mul_le_mul k.two_pow_pos c.two_pow_pos, k.two_pow_pos, c.two_pow_pos]

/-- The time for no call is a product of two numbers that are linear in `s`. -/
private theorem mul_le_sq {p K s r ω : ℕ} (pos : 0 < s) (words : ω ≤ r * s) :
    (0 + 1) * (p + K * (2 * s)) * ω ≤ (p + K * 2) * r * s ^ 2 := by
  grw [words, Nat.le_mul_of_pos_right p pos]
  exact le_of_eq (by ring)

attribute [local irreducible] PolyOracleProgram.Relays Herald.asking writerPer in
/-- P03 Proposition 11.4 (Time): if `P` asks for at most `Q / N` templates, whatever the oracle answers, each has `O(N)`
calls and a polynomial number of steps for each of its calls, and `N` is computed from the input, then a call that is
made costs the size of the circuit times a constant PLUS a polynomial. -/
public theorem exists_unrollsPerCall [Letters.Fast G] {x : ℕ} (narrow : Narrow G x) (P : PolyOracleProgram)
    (large : P.widthExponent < x) (d : ℕ) {ι : Type} {α γ : ι → Type} [∀ i, Enc (α i)] [∀ i, Enc (γ i)]
    [∀ i, Enc.Injective (γ i)] {ξ : ∀ i, α i} {N : ι → ℕ} (hN : Poly (.given ξ) N) :
    ∃ᵈ (w : BinaryTree × ℕ × ℕ × ℕ) (s : Herald × ℕ), ∃ Z width, ∀ i {V : Common.QuantumCircuit G} {Q N₀ : ℕ}
      {Φ : PMF (Option (γ i)) → Prop} {bd} {t : Alg (Ask (Template G) fun _ => List Bool) (Option (γ i))},
      V.WellFormed → P.Coherent 0 (ξ i) V Q N₀ Φ G → P.Executes 0 (ξ i) bd t →
      t.wp ((Laws.on ⊤).fn (Sum.elim (fun _ => 0) fun _ => (N i : ENNReal))) 0 0 ≤ Q → 1 ≤ N i →
      (P.Asks 0 (ξ i) (V.spec G) fun l => ∀ S ∈ l, ∃ N' ≤ N i, S.Sparse N' (((bitsOf (ξ i)).length + 2) ^ d)) →
      ∀ E, P.Asks 0 (ξ i) (V.spec G) E →
        (unrollerPer x w P s).UnrollsPerCall x Z width P (ξ i) V (.basis 0) (N i) Q E Φ := by
  obtain ⟨w, thrifty⟩ := exists_thrifty narrow P large d
  obtain ⟨first, a, announces⟩ := Case.exists_announcesPer (G := G) N x hN P.widthExponent w.2.2.1
  let Γ : Ctx := .mk (Case ξ G) (fun _ => .nil) (64 * ·.κ)
  obtain ⟨y₀, hy, count⟩ := Case.exists_count (G := G) hN
  have hκ : PBd Γ (·.κ) := PBd.sz.of_le fun z => by change _ ≤ 64 * z.κ; omega
  have calls : PBd Γ (·.calls N) := hy.of_le fun z =>
    Nat.clog_le_of_le_pow ((count z).trans (Nat.pow_le_pow_left (by decide) _))
  have filled : PBd Γ (8 ^ ·.filled N) :=
    (((PBd.const 8).mul (hκ.add calls)).add (.const 1)).of_le fun z => (z.sizes_per N x).2.1
  let p (z : Case ξ G) := (64 * 8 ^ z.filled N + z.calls N + 2) ^ w.2.2.2
  let r (z : Case ξ G) := (p z + 2 ^ w.2.2.2 * 2) * ((x + 1) * (2 * 8 ^ z.filled N + z.calls N + 3))
  have guest : PBd Γ p := by poly [p]
  have whole : PBd Γ r := (guest.add ((PBd.const_two_pow _).mul (.const 2))).mul (by poly)
  obtain ⟨c, q, hq, front⟩ := Case.exists_front (G := G) ⟨5 + x, x, first, a⟩ (Nat.add_pos_left (by decide) _)
    ((filled.add (.const 2)).pow P.widthExponent) (y := fun z => (r z).size)
    (whole.of_le fun _ => Nat.size_le.2 Nat.lt_two_pow_self)
  let K := 2 ^ w.2.2.2
  have calling : PBd Γ fun z => (6 + 2 ^ c) * (p z + 2 * K) :=
    ((PBd.const 6).add (.const_two_pow c)).mul (guest.add ((PBd.const 2).mul (.const_two_pow _)))
  have reading : PBd Γ fun z => 2 ^ c * ((2 * r z + 1) * (2 * r z + 1) + 66) := (PBd.const_two_pow c).mul (by poly)
  have gates : PBd Γ fun z => (64 * 8 ^ z.filled N + 2) ^ d + 9 := by poly
  obtain ⟨b, bound⟩ := (((calling.add hq).add reading).add gates).exists_le
  refine ⟨w, (⟨5 + x, x, first, a⟩, b + (w.2.2.2 + c + 8)), glue G, (perCall P.widthExponent x w.2.2.1).total x,
    fun i V Q N₀ Φ bd t hV coherent executes few pos sparse E asked κ input given => ?_⟩
  intro n j g ω each time
  let z : Case ξ G := ⟨i, κ, input, V, given⟩
  obtain ⟨_, announced⟩ := announces z
  obtain ⟨room, -, le, words, narrower, short⟩ : κ + n ≤ 8 ^ j ∧ _ ∧ j ≤ g ∧ z.j < 64 * ω ∧ _ ≤ ω ∧ ω ≤ _ :=
    z.sizes_per N x
  obtain ⟨fit, listed, some, fits⟩ := z.listed x narrow
  have power : V.size < 2 ^ (z.j + 1) ∧ 2 ^ (z.j + 1) ≤ 2 * (V.size + 1) :=
    ⟨(Nat.lt_succ_self _).trans Nat.lt_log2_self, Nat.two_pow_log2_succ_le⟩
  have total : z.part N x P.widthExponent w.2.2.1 = _ :=
    (reads_perCall (C := 0) le (le_of_add_le_right room)).total.symm
  obtain ⟨⟨level, query, records⟩, relays⟩ := thrifty hV coherent executes few pos sparse E asked _ j _ power.1.le
    (gives_rightpad given (le_of_add_le_left room)) (le_of_add_le_right room) total
  have spent k : (k + 1) * (p z + K * 2 ^ (z.j + 1)) * ω ≤ (k + 1) * (p z + K * (2 * (V.size + 1))) * ω := by
    grw [power.2]
  obtain ⟨Y, v, small, address, cost⟩ := front z ((0 + 1) * (p z + K * 2 ^ (z.j + 1)) * ω) ω ((spent 0).trans
    ((mul_le_sq V.size.succ_pos short).trans (Nat.mul_le_mul_right _ (r z).lt_size_self.le))) words
  have polynomial : _ ≤ (64 * κ + 0 + 2) ^ (b + (w.2.2.2 + c + 8)) :=
    (bound z).trans (Nat.pow_le_pow_right (Nat.succ_pos _) (b.le_add_right _))
  have constant := factor_le b w.2.2.2 c
  have slowed k : 6 * ((k + 1) * (p z + K * 2 ^ (z.j + 1)) * ω) + _ ≤ time k :=
    calc _ ≤ 6 * ((k + 1) * (p z + K * (2 * (V.size + 1))) * ω) + _ := by grw [spent]
      _ ≤ _ := sum_le (by omega) words (mul_size_le ..) (cost.trans (by grw [spent]))
      _ ≤ time k := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
          (Nat.add_le_add (le_of_add_le_left polynomial) (Nat.mul_le_mul_right _ constant)))
  have wider : sizeWords V.size + x + (ω - (sizeWords V.size + x)) = ω := Nat.add_sub_cancel' narrower
  have padded : input.rightpad (8 ^ j) 0 = input ++ .replicate (8 ^ j - κ) 0 := given.1 ▸ rfl
  rw [show ((perCall P.widthExponent x w.2.2.1).total x).eval (perCallLevel j n g) = _ from total.symm]
  refine (relays (fun _ _ le => Nat.add_le_add_right (Nat.mul_le_mul_left 6 le) _) fun halts => ?_).mono
    (fun l => Nat.mul_le_mul_left _ (Nat.add_le_add (le_of_add_le_right polynomial) (Nat.add_le_add_right
      (Nat.mul_le_mul_right _ (le_trans (by have := c.two_pow_pos; omega) constant)) _))) fun l => slowed _
  have filled : 8 ^ j ≤ perCallLevel j n g := by unfold perCallLevel; omega
  have mirror := Herald.mirrors_asking (F := ⟨5 + x, x, first, a⟩) (A := (writerPer x w P).prog) given.1 fit listed
    some fits announced small ⟨le_add_right ((congrArg _ wider).trans_le records), le_add_right level,
      le_add_right ((Nat.sub_le ..).trans (filled.trans level))⟩ (le_add_right query) address (slowed Q)
  rw [wider, ← padded] at mirror
  exact mirror halts

end Expand

end QL
