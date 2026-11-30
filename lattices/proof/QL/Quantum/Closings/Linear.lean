/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.Closings.Applied
public import QL.Quantum.Play.Front
public import QL.Quantum.Play.Host
import QL.Close.Short.Quasi
import QL.Quantum.Long.Closings.Closing
import QL.Num.Logs.Basic

/-! # The quantum machine in time linear in the size of the given circuit

A first run computes the level from the input and the logarithm of the size; then the circuits are written out and
applied to qubits (`PolyQuantumProgram.Applies`). -/

public section

namespace QL

open Crypto Common Machine Play

variable {G : Type} [Gates G]

theorem Common.PolyQuantumProgram.Applies.mono [Gates.Matrices G] [Enc G] {α γ : Type} [Enc α] [Enc γ]
    {P : PolyQuantumProgram} {e : ℕ} {Z : Glue G} {P₀ : PolyOracleProgram} {x : α} {D : Common.QuantumCircuit G}
    {Q N : ℕ} {ε ε' : ℝ} {Φ Φ' : PMF (Option γ) → Prop} (h : P.Applies e Z P₀ x D Q N ε Φ) (le : ε ≤ ε')
    (imp : ∀ μ, Φ μ → Φ' μ) :
    P.Applies e Z P₀ x D Q N ε' Φ' :=
  fun κ input given =>
  have ⟨within, δ, pos, W, executes⟩ := h κ input given
  ⟨within.mono le_rfl le_rfl fun _ => .imp fun μ => .imp_left (imp μ), δ, pos, W, fun B run => (executes B run).mono
    fun _ o _ ⟨l₀, parts, each, events, errors, shown⟩ spelt =>
      ⟨o, Behavior.to_loose ⟨l₀, parts, each, events, errors.trans le, shown⟩, spelt⟩⟩

/-- The time of the host is linear in `Z` and polynomial in `Y`. -/
theorem Play.Dims.time_le (D : Play.Dims) {S T Λ Z Y : ℕ} (large : T ≤ Z * Y ∧ Λ ≤ Z * Y ∧ D.total ≤ Z * Y)
    (bulk : D.bulk ≤ D.total * Y) (small : D.unit ≤ Y ∧ S + 1 ≤ Y) (digits : 0 < Z ∧ Z ≤ 2 ^ Y) :
    D.time S (2 * T + Prog.wt Λ) (2 * T / D.total) ≤ Z * (2 ^ 40 * Y ^ 5) := by
  obtain ⟨guest, level, total⟩ := large
  obtain ⟨unit, text⟩ := small
  obtain ⟨pos, digits⟩ := digits
  have some : 0 < Z * Y := Nat.mul_pos pos (by omega)
  have queries : (2 * T / D.total + 1) * D.bulk ≤ 3 * (Z * Y) * Y := by
    grw [bulk, ← mul_assoc, add_one_mul, Nat.div_mul_le_self]
    exact Nat.mul_le_mul_right _ (by omega)
  have steps : 2 * T + Prog.wt Λ + (2 * T / D.total + 1) * D.bulk ≤ 7 * (Z * Y) * Y := by
    have told := Prog.wt_le_succ Λ
    have more : Z * Y ≤ Z * Y * Y := Nat.le_mul_of_pos_right _ (by omega)
    rw [mul_assoc] at queries ⊢
    omega
  have address : Prog.awt ((S + 1) * 2 ^ 15 * (D.bulk * D.unit)) ≤ 5 * Y :=
    Prog.awt_le_of_lt (by logs [wordBits, bulk.trans (Nat.mul_le_mul_right _ total), Y < 2 ^ Y])
  have cost : Asm.opCost ((S + 1) * 2 ^ 15 * (D.bulk * D.unit)) + 1 ≤ 200 * Y := by unfold Asm.opCost; omega
  grw [Play.Dims.time, steps, cost, unit, text]
  logs

theorem Play.Dims.time_mono (D : Play.Dims) {S S' T Q : ℕ} (le : S ≤ S') : D.time S T Q ≤ D.time S' T Q :=
  Nat.mul_le_mul (by gcongr) (Nat.mul_le_mul_left _ (Nat.succ_le_succ (Asm.opCost_mono (by gcongr))))

/-- The first run is polynomial in `κ` and `j`. -/
theorem Play.Herald.pbd_unit (F : Herald) {Γ : Ctx} {κ j : Γ.ι → ℕ} (hκ : PBd Γ κ) (hj : PBd Γ j) :
    PBd Γ fun i => F.unit (κ i) (j i) := by
  have level : PBd Γ fun i => join (κ i) (j i) := by poly [join]
  exact (PBd.const _).mul ((level.roundsAt F.a).mul (level.add (.const 2)))

namespace Expand

/-- The lines of a circuit fit into records whose numbers have `sizeWords` words and `x` more. -/
theorem fit_narrow [Enc G] {x : ℕ} (narrow : Narrow G x) (V : Common.QuantumCircuit G) :
    Fit (5 + x) (sizeWords V.size + x) V.lines := by
  have digits : V.size + 1 < 2 ^ ((V.size + 1).log2 + 1) := Nat.lt_log2_self
  have room : 2 ^ ((V.size + 1).log2 + 1 + 3) ≤ 2 ^ (64 * (sizeWords V.size + x)) :=
    Nat.pow_le_pow_right two_pos (by unfold sizeWords; omega)
  have lengths : V.inputQubits + V.outputQubits + V.otherQubits ≤ V.size := Nat.le_add_right ..
  rw [pow_add] at room
  exact fit_given narrow (by unfold sizeWords; omega) (by omega)

theorem Steady.mono [Gates.Matrices G] [Enc G] [Letters G] {α γ : Type} [Enc α] [Enc γ] {P : PolyOracleProgram} {ξ : α}
    {V : Common.QuantumCircuit G} {u N N' Q c : ℕ} {μ : PMF (Option γ)} (h : Steady P u ξ V N Q c μ) (le : N ≤ N') :
    Steady P u ξ V N' Q c μ :=
  ⟨h.halts, fun κ input given K => Tape.prob_eq_one_of_imp (h.small κ input given K) fun _ =>
    .imp fun _ => .imp_right fun all S hS => (all S hS).imp_right (·.trans le), h.few,
    fun ν ε hε near => h.near ν ε hε fun S hS => near S (hS.imp_right (·.trans le))⟩

/-- A number of the records has room for the kinds of lines. -/
theorem room (x n g : ℕ) : 3 + x ≤ 2 ^ (64 * (numberWords n g + x)) :=
  le_trans (by unfold numberWords; omega) Nat.lt_two_pow_self.le

/-- The precision of the words pays for the number of gates. -/
theorem errors_le {b κ ω m : ℕ} (bits : b ≤ 64 * κ) (gates : m ≤ 2 ^ (128 * ω)) :
    (m : ℝ) * 2⁻¹ ^ (64 * (κ + 1) + 128 * ω) ≤ 2⁻¹ ^ (b + 7) := by
  have few : (m : ℝ) * 2⁻¹ ^ (128 * ω) ≤ 1 := by
    rw [inv_pow, mul_inv_le_iff₀ (by positivity), one_mul]
    exact_mod_cast gates
  rw [pow_add, mul_left_comm]
  exact (mul_le_of_le_one_right (by positivity) few).trans (half_pow_le (by omega))

/-! ## The numbers -/

/-- An input in words, and a circuit. -/
structure Case {ι : Type} {α : ι → Type} [∀ i, Enc (α i)] (ξ : ∀ i, α i) (G : Type) [Gates G] : Type where
  i : ι
  κ : ℕ
  input : List Word
  V : Common.QuantumCircuit G
  given : Gives κ input (ξ i)

namespace Case

variable {ι : Type} {α : ι → Type} [∀ i, Enc (α i)] {ξ : ∀ i, α i} (N : ι → ℕ) (c x : ℕ) (z : Case ξ G)

/-- The logarithm of the size of the circuit. -/
abbrev j : ℕ := (z.V.size + 1).log2
/-- The bound for the size of the templates. -/
abbrev size : ℕ := N z.i * (64 * z.κ + 2) ^ c
/-- The order of magnitude of the templates. -/
abbrev n : ℕ := Nat.clog 4 (3 * z.size N c + 2 * (z.κ + 1) + 2)
/-- The order of magnitude of the circuit. -/
abbrev g : ℕ := Nat.clog 4 (2 ^ (z.j + 1) - 1 + (z.κ + 1) + 1)
/-- The words of a number. -/
abbrev ω : ℕ := numberWords (z.n N c) z.g + x
/-- The number from which the host that writes the circuits reads its sizes. -/
abbrev level : ℕ := listingLevel (z.κ + 1) (z.n N c) z.g
/-- The input of the machine. -/
abbrev words [Enc G] : List Word := z.input ++ listing (5 + x) (sizeWords z.V.size + x) z.V.lines

/-- The words that a number gains. -/
abbrev gap : ℕ := z.ω N c x - (sizeWords z.V.size + x)
/-- The words of a query, in the form of `Dims.total` at the level. -/
abbrev query (e : ℕ) : ℕ :=
  4 ^ z.n N c * (3 * (64 * (z.κ + 1 + 1) ^ e + 0 + (z.κ + 1 + 1) * ((5 + x) * (64 * z.ω N c x))) + 1 +
    3 * (2 * 4 ^ z.g)) * ((5 + x) * (z.ω N c x * 1))

/-- The numbers that the first run writes. -/
abbrev sizes (e : ℕ) : List ℕ := [z.level N c, sizeWords z.V.size + x, z.gap N c x,
  z.κ + nextPow2 (z.V.size + 1) * (5 + x) * (sizeWords z.V.size + x),
  z.κ + 1 + nextPow2 (z.V.size + 1) * (5 + x) * (sizeWords z.V.size + x + z.gap N c x), (z.κ + 2) ^ e, 1] ++
  [64 * z.query N c x e]

/-- What the first run knows. -/
theorem knows [Enc G] (hN : Poly (.given ξ) N) : let Γ := top (fun z : Case ξ G => join z.κ z.j) (·.words x)
    PolyU Γ (·.κ) ∧ PolyU Γ (·.j) ∧ Poly Γ (N ·.i) ∧ Poly Γ (nextPow2 <| ·.V.size + 1) ∧
      Poly Γ (sizeWords ·.V.size) := by
  intro Γ
  obtain ⟨hκ, hj⟩ := un_of_join (top_level : PolyU Γ _)
  have hξ : Poly Γ fun z => ξ z.i := top_begins fun z => by
    obtain ⟨rest, more⟩ : ∃ rest, join z.κ z.j = z.κ + rest :=
      Nat.exists_eq_add_of_le (le_add_right ((Nat.le_add_right ..).trans (Nat.le_self_pow two_ne_zero _)))
    rw [Begins, more, inputBits_append z.given.1, ← inputBits_length, z.given.1]
    exact z.given.begins.trans (List.prefix_append ..)
  exact ⟨hκ, hj, Poly.le (Δ := Γ) (φ := Case.i) hN hξ.le_given, (Poly.const 2).nat_pow (hj.un_add (.const _)),
    (((hj.un_add (.const _)).un_div (.const 64)).un_add (.const _)).toPoly⟩

/-- The first run computes the level and the sizes. -/
theorem exists_announces [Enc G] (hN : Poly (.given ξ) N) (e : ℕ) :
    ∃ᵈ (first : BinaryTree) (a : ℕ × ℕ), ∀ z : Case ξ G, ∃ n,
    Long.Announces first a (join z.κ z.j) (z.words x) n (z.sizes N c x e) := by
  let Γ := top (fun z : Case ξ G => join z.κ z.j) (·.words x)
  obtain ⟨hκ, hj, count, power, narrow⟩ := knows (G := G) N x hN
  have hn : PolyU Γ fun z => z.n N c := .un_clog (.const 4) (by poly [size])
  have hg : PolyU Γ fun z => z.g := .un_clog (.const 4) (by poly)
  obtain ⟨first, a, h⟩ := Long.exists_announces (k := fun z : Case ξ G => join z.κ z.j) (input := (·.words x))
    (xs := (·.sizes N c x e)) (by poly [sizes, gap, query, level, ω, listingLevel, numberWords])
  exact ⟨first, a, fun z => ⟨_, h z⟩⟩

theorem lt_given : z.κ + 1 < 4 ^ z.g := lt_of_lt_of_le (by omega) (Nat.le_pow_clog (b := 4) (by decide) _)

/-- The orders of magnitude are not much larger than the numbers. -/
theorem pow_le (pos : 1 ≤ N z.i) : 4 ^ z.n N c ≤ N z.i * (4 * (3 * (64 * z.κ + 2) ^ c + 2 * (z.κ + 1) + 2)) ∧
    4 ^ z.g ≤ (z.V.size + 1) * (4 * (z.κ + 3)) ∧ 2 ^ (z.j + 1) ≤ 2 * (z.V.size + 1) := by
  have power : 2 ^ (z.j + 1) ≤ 2 * (z.V.size + 1) := Nat.two_pow_log2_succ_le
  have one := (z.j + 1).two_pow_pos
  refine ⟨(Nat.pow_clog_lt_mul (by decide) (by omega)).le.trans (by unfold size; nlinarith),
    (Nat.pow_clog_lt_mul (by decide) (by omega)).le.trans ?_, power⟩
  rw [show 2 ^ (z.j + 1) - 1 + (z.κ + 1) + 1 = 2 ^ (z.j + 1) + (z.κ + 1) by omega]
  nlinarith

/-- The orders of magnitude have polynomially many digits. -/
theorem exists_digits (hN : Poly (.given ξ) N) (pos : ∀ i, 1 ≤ N i) :
    let Γ : Ctx := .mk (Case ξ G) (fun _ => .nil) fun z => 64 * z.κ + z.j
    Γ.Bdd fun z y => z.n N c ≤ y ∧ z.g ≤ y ∧ N z.i * (z.V.size + 1) ≤ 2 ^ y := by
  intro Γ
  obtain ⟨d, digits⟩ := hN.un_size.bd.exists_le
  have hκ : PBd Γ (·.κ) := PBd.sz.of_le fun z => by change _ ≤ 64 * z.κ + z.j; omega
  have hj : PBd Γ (·.j) := PBd.sz.of_le fun z => Nat.le_add_left ..
  refine ⟨fun z => (64 * z.κ + 2) ^ d + (z.j + 1) + 4 * (3 * (64 * z.κ + 2) ^ c + 2 * (z.κ + 1) + 2) + 4 * (z.κ + 3),
    by poly, fun z => ?_⟩
  have short : leafCount (ξ z.i) ≤ 64 * z.κ := z.given.begins.size_le.trans (by omega)
  have count : N z.i ≤ 2 ^ (64 * z.κ + 2) ^ d := (Nat.lt_size_self _).le.trans (Nat.pow_le_pow_right two_pos
    ((digits z.i).trans (Nat.pow_le_pow_left (Nat.add_le_add_right short 2) d)))
  have size : z.V.size + 1 ≤ 2 ^ (z.j + 1) := Nat.lt_log2_self.le
  obtain ⟨rounds, records, -⟩ := z.pow_le N c (pos _)
  have exponent {k a b A B : ℕ} (h : 4 ^ k ≤ a * b) (ha : a ≤ 2 ^ A) (hb : b ≤ B) : k ≤ A + B :=
    (Nat.pow_le_pow_iff_right one_lt_two).1 ((Nat.pow_le_pow_left (by decide) k).trans (h.trans
      (pow_add 2 A B ▸ Nat.mul_le_mul ha (hb.trans B.lt_two_pow_self.le))))
  have digitsOfRounds := exponent rounds count le_rfl
  have digitsOfRecords := exponent records size le_rfl
  exact ⟨by omega, by omega, (Nat.mul_le_mul count size).trans
    ((pow_add ..).ge.trans (Nat.pow_le_pow_right two_pos (by omega)))⟩

/-- The sizes of the host that plays the circuits. -/
abbrev played (e C C' : ℕ) : Play.Dims :=
  dimsOver (dims e x 0 (z.κ + 1) (z.n N c) z.g z.lt_given) C C' (room x _ _)

/-- The words of a query are linear in the number of rounds and in the size of the circuit. -/
theorem total_le (pos : 1 ≤ N z.i) (e C C' : ℕ) : let E := dims e x 0 (z.κ + 1) (z.n N c) z.g z.lt_given
    (z.played N c x e C C').total ≤ N z.i * (z.V.size + 1) * (4 * (3 * (64 * z.κ + 2) ^ c + 2 * (z.κ + 1) + 2) *
      (E.L + 24 * (z.κ + 3)) * ((5 + x) * E.ω)) ∧
    (z.played N c x e C C').bulk ≤ (z.played N c x e C C').total * (64 * E.U + 5) := by
  intro E
  obtain ⟨rounds, records, -⟩ := z.pow_le N c pos
  have total : (z.played N c x e C C').total = 4 ^ z.n N c * (E.L + 3 * (2 * 4 ^ z.g)) * ((5 + x) * E.ω) :=
    congrArg (_ * ·) (congrArg _ (mul_one _))
  have bulk : (z.played N c x e C C').bulk = 4 ^ z.n N c * (E.L + 3 * (2 * 4 ^ z.g)) + 2 * 4 ^ z.g * (64 * E.U + 1) +
    (z.κ + 1 + 2 * 4 ^ z.g * ((5 + x) * E.ω)) + 1 := rfl
  have words : 0 < (5 + x) * E.ω := Nat.mul_pos (by omega) E.number_pos
  have given := z.lt_given
  have one : 0 < 4 ^ z.n N c := by positivity
  rw [bulk, total]
  generalize 4 ^ z.n N c = a, 4 ^ z.g = b, (5 + x) * E.ω = r, E.L = L, E.U = U at *
  constructor
  · have : L + 3 * (2 * b) ≤ (z.V.size + 1) * (L + 24 * (z.κ + 3)) := by nlinarith
    grw [this, rounds]
    exact le_of_eq (by ring)
  · have part : 6 * b ≤ a * (L + 3 * (2 * b)) := le_trans (by omega) (Nat.le_mul_of_pos_left _ one)
    have long := Nat.mul_le_mul_right r part
    have short : a * (L + 3 * (2 * b)) ≤ a * (L + 3 * (2 * b)) * r := Nat.le_mul_of_pos_right _ words
    generalize a * (L + 3 * (2 * b)) = m at *
    nlinarith [Nat.mul_le_mul_right U (part.trans short)]

/-- The steps of the host that writes the circuits out. -/
abbrev written (b : ℕ) : ℕ :=
  (z.size N c + 1) * (2 ^ (z.j + 1) - 1 + 1) * (64 * (z.κ + 1) + z.n N c + 2) ^ b * z.ω N c x

/-- A bound for all factors of `N |V|`; `y` bounds the logarithm of this product. -/
def factor (e b C S y : ℕ) : ℕ :=
  let A := 4 * (3 * (64 * z.κ + 2) ^ c + 2 * (z.κ + 1) + 2)
  let U := (z.κ + 1 + 1) ^ e
  let ω := z.ω N c x
  let unit := 2 ^ 43 * (256 * (64 * (64 * (z.κ + 1) + 128 * ω + ω + U + U + (x + 6))) ^ C) ^ 14
  let level := A + 10 * (z.κ + 3)
  let guest := 4 * (64 * z.κ + 2) ^ c * ((64 * (z.κ + 1) + z.n N c + 2) ^ b * ω)
  let query := A * (3 * (64 * U + 0 + (z.κ + 1 + 1) * ((5 + x) * (64 * ω))) + 1 + 24 * (z.κ + 3)) * ((5 + x) * ω)
  let qubits := 8 * (z.κ + 3) * (64 * U + 5)
  y + unit + (S + 1) + level + guest + query + qubits

/-- The level, the time and the qubits of the host that plays the circuits. -/
theorem le_factor (pos : 1 ≤ N z.i) (e b C C' S : ℕ) {y : ℕ} (digits : N z.i * (z.V.size + 1) ≤ 2 ^ y) :
    let Z := N z.i * (z.V.size + 1); let D := z.played N c x e C C'; let Y := z.factor N c x e b (C + C' + 2) S y
    Z ≤ 2 ^ Y ∧ z.level N c ≤ Z * Y ∧ D.time S (2 * z.written N c x b + Prog.wt (z.level N c))
      (2 * z.written N c x b / D.total) ≤ Z * (2 ^ 40 * Y ^ 5) ∧ max D.q 64 ≤ (z.V.size + 1) * Y ∧
      z.written N c x b ≤ Z * Y ∧ z.query N c x e ≤ Z * Y := by
  intro Z D Y
  obtain ⟨rounds, records, power⟩ := z.pow_le N c pos
  let E := dims e x 0 (z.κ + 1) (z.n N c) z.g z.lt_given
  obtain ⟨total, bulk⟩ : D.total ≤ Z * (_ * (E.L + _) * (_ * E.ω)) ∧ D.bulk ≤ D.total * (64 * E.U + 5) :=
    z.total_le N c x pos e C C'
  obtain ⟨A, hA⟩ : ∃ A, A = 4 * (3 * (64 * z.κ + 2) ^ c + 2 * (z.κ + 1) + 2) := ⟨_, rfl⟩
  have sum : Y = y + D.unit + (S + 1) + (A + 10 * (z.κ + 3)) +
      4 * (64 * z.κ + 2) ^ c * ((64 * (z.κ + 1) + z.n N c + 2) ^ b * z.ω N c x) +
      A * (E.L + 24 * (z.κ + 3)) * ((5 + x) * E.ω) + 8 * (z.κ + 3) * (64 * E.U + 5) := hA ▸ rfl
  rw [← hA] at rounds total
  clear_value Y
  have count : N z.i ≤ Z ∧ z.V.size + 1 ≤ Z :=
    ⟨Nat.le_mul_of_pos_right _ (Nat.succ_pos _), Nat.le_mul_of_pos_left _ pos⟩
  have level : z.level N c ≤ Z * (A + 10 * (z.κ + 3)) :=
    calc _ ≤ 4 ^ z.n N c + 2 * 4 ^ z.g + (2 * (z.κ + 1) + 1) := by unfold level listingLevel; split <;> omega
      _ ≤ Z * A + 2 * (Z * (4 * (z.κ + 3))) + Z * (2 * (z.κ + 3)) :=
        Nat.add_le_add (Nat.add_le_add (by grw [rounds, count.1]) (by grw [records, count.2]))
          (le_trans (by omega) (Nat.le_mul_of_pos_left _ (by omega)))
      _ = _ := by ring
  have guest : (z.size N c + 1) * (2 ^ (z.j + 1) - 1 + 1) ≤ Z * (4 * (64 * z.κ + 2) ^ c) := by
    have : 0 < z.size N c := Nat.mul_pos pos (by positivity)
    exact (Nat.mul_le_mul (show _ ≤ 2 * z.size N c by omega) (show _ ≤ 2 * (z.V.size + 1) by omega)).trans_eq
      (by simp only [Z]; ring)
  have more {a} (le : a ≤ Y := by omega) : Z * a ≤ Z * Y := Nat.mul_le_mul_left _ le
  have few : Z ≤ 2 ^ Y := digits.trans (Nat.pow_le_pow_right two_pos (by omega))
  have wide : 64 * E.U + 5 ≤ 8 * (z.κ + 3) * (64 * E.U + 5) := Nat.le_mul_of_pos_left _ (by omega)
  have steps : z.written N c x b ≤ Z * Y := le_trans (by grw [written, mul_assoc (_ * _), guest, mul_assoc Z]) more
  refine ⟨few, level.trans more, D.time_le ⟨steps, level.trans more, total.trans more⟩
    (bulk.trans (Nat.mul_le_mul_left _ (by omega))) (by omega) ⟨by omega, few⟩,
    le_trans ?_ (Nat.mul_le_mul_left _ (show 8 * (z.κ + 3) * (64 * E.U + 5) ≤ _ by omega)), steps, total.trans more⟩
  refine max_le (b := 64) (show 2 * 4 ^ z.g * (64 * E.U + 1) ≤ _ from ?_)
    ((Nat.mul_le_mul (show 16 ≤ _ by omega) (show 4 ≤ _ by omega)).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))
  grw [records]
  exact le_of_eq_of_le (by ring)
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (show 64 * E.U + 1 ≤ _ by omega)))

/-- The number `Y` bounds all that is not linear in `N |V|`, if the text of the host has the length `S`. -/
structure Bounds (F : Herald) (e b C C' S Y : ℕ) : Prop where
  small : F.unit z.κ z.j ≤ Y ∧ z.ω N c x ≤ Y ∧ (z.κ + 2) ^ e ≤ Y
  later : F.unit (z.κ + 1) z.j ≤ Y
  digits : N z.i * (z.V.size + 1) ≤ 2 ^ Y
  level : z.level N c ≤ N z.i * (z.V.size + 1) * Y
  time : (z.played N c x e C C').time S (2 * z.written N c x b + Prog.wt (z.level N c))
    (2 * z.written N c x b / (z.played N c x e C C').total) ≤ N z.i * (z.V.size + 1) * Y
  qubits : max (z.played N c x e C C').q 64 ≤ (z.V.size + 1) * Y
  guest : z.written N c x b ≤ N z.i * (z.V.size + 1) * Y
  query : 64 * z.query N c x e ≤ N z.i * (z.V.size + 1) * Y

/-- Such a bound is polynomial in the number of words and in the logarithm of the size of the circuit. -/
theorem exists_bounds (hN : Poly (.given ξ) N) (pos : ∀ i, 1 ≤ N i) (F : Herald) (e b C C' S : ℕ) :
    ∃ᵈ d : ℕ, ∀ z : Case ξ G, ∃ Y, 2 ^ 480 * Y ^ 23 ≤ (64 * z.κ + z.j + 2) ^ d ∧ z.Bounds N c x F e b C C' S Y := by
  obtain ⟨y, hy, digits⟩ := exists_digits (G := G) N c hN pos
  let Γ : Ctx := .mk (Case ξ G) (fun _ => .nil) fun z => 64 * z.κ + z.j
  have hκ : PBd Γ (·.κ) := PBd.sz.of_le fun z => by change _ ≤ 64 * z.κ + z.j; omega
  have hj : PBd Γ (·.j) := PBd.sz.of_le fun z => Nat.le_add_left ..
  have hn : PBd Γ (·.n N c) := hy.of_le fun z => (digits z).1
  have hg : PBd Γ (·.g) := hy.of_le fun z => (digits z).2.1
  have hω : PBd Γ (·.ω N c x) := ((hn.add hg).add (.const (x + 3))).of_le fun z => by
    simp only [ω, numberWords]
    omega
  have small : PBd Γ fun z => z.factor N c x e b (C + C' + 2) S (y z) := by poly [factor]
  have front : PBd Γ fun z => F.unit z.κ z.j + F.unit (z.κ + 1) z.j :=
    (F.pbd_unit hκ hj).add (F.pbd_unit (hκ.add (.const 1)) hj)
  have host := ((PBd.const (2 ^ 40)).mul (small.pow 5)).add ((PBd.const 64).mul small)
  have bound := ((host.add front).add hω).add ((hκ.add (.const 2)).pow e)
  obtain ⟨d, hd⟩ := ((PBd.const (2 ^ 480)).mul (bound.pow 23)).exists_le
  refine ⟨d, fun z => ⟨_, hd z, ?_⟩⟩
  obtain ⟨few, level, time, qubits, guest, query⟩ := z.le_factor N c x (pos _) e b C C' S (digits z).2.2
  generalize z.factor N c x e b (C + C' + 2) S (y z) = Y at *
  exact ⟨by omega, by omega, few.trans (Nat.pow_le_pow_right two_pos (by omega)),
    level.trans (Nat.mul_le_mul_left _ (by omega)),
    time.trans (Nat.mul_le_mul_left _ (by omega)), qubits.trans (Nat.mul_le_mul_left _ (by omega)),
    guest.trans (Nat.mul_le_mul_left _ (by omega)),
    (Nat.mul_le_mul_left 64 query).trans ((mul_left_comm ..).trans_le (Nat.mul_le_mul_left _ (by omega)))⟩

/-- The orders of magnitude are large enough. -/
theorem le_pow : 3 * z.size N c + 2 * (z.κ + 1) + 2 ≤ 4 ^ z.n N c ∧ z.V.size + 1 + (z.κ + 1) < 4 ^ z.g + 1 ∧
    z.V.size ≤ 2 ^ (z.j + 1) - 1 ∧ sizeWords z.V.size + x ≤ z.ω N c x := by
  have above : 2 ^ (z.j + 1) - 1 + (z.κ + 1) + 1 ≤ 4 ^ z.g := Nat.le_pow_clog (by decide) _
  have size : z.V.size + 1 < 2 ^ (z.j + 1) := Nat.lt_log2_self
  have : z.j + 1 ≤ 2 * z.g := (Nat.pow_le_pow_iff_right one_lt_two).1 (pow_mul 2 2 _ ▸ le_trans (by omega) above)
  refine ⟨Nat.le_pow_clog (by decide) _, by omega, by omega, ?_⟩
  change (z.j + 3) / 64 + 1 + x ≤ (z.n N c + z.g + 2) / 32 + 1 + x
  omega

/-- The number of gates has at most the digits of two numbers. -/
theorem gates_le (pos : 1 ≤ N z.i) {b : ℕ} (bits : b ≤ 64 * z.κ) :
    (b + 2) ^ c * (10 * (z.size N c + 1) * (z.V.size + 1)) ≤ 2 ^ (128 * z.ω N c x) := by
  obtain ⟨rounds, records, -⟩ := z.le_pow N c x
  have room := wide_many x (z.n N c) z.g
  have calls : (b + 2) ^ c ≤ z.size N c := le_trans (by gcongr) (Nat.le_mul_of_pos_left _ pos)
  have one : 4 ^ z.n N c ≤ 4 ^ z.n N c * 4 ^ z.g := Nat.le_mul_of_pos_right _ (by positivity)
  rw [show 128 * z.ω N c x = 64 * z.ω N c x + 64 * z.ω N c x by omega, pow_add]
  refine Nat.mul_le_mul (le_trans (by omega) room) (le_trans ?_ room)
  rw [mul_assoc]
  exact Nat.mul_le_mul (by decide) (Nat.mul_le_mul (by omega) (by omega))

/-- What the front asks of the listing. -/
theorem listed [Enc G] (narrow : Narrow G x) : let ω₀ := sizeWords z.V.size + x
    Fit (5 + x) ω₀ z.V.lines ∧ z.V.lines.length ≤ z.V.size + 1 ∧ (0 < 5 + x ∧ 0 < ω₀) ∧
      ω₀ ≤ z.j + (x + 1) ∧ z.j + (x + 1) ≤ 64 * ω₀ := by
  have words : 0 < (z.j + 3) / 64 + 1 + x ∧ (z.j + 3) / 64 + 1 + x ≤ z.j + (x + 1) ∧
    z.j + (x + 1) ≤ 64 * ((z.j + 3) / 64 + 1 + x) := by omega
  exact ⟨fit_narrow narrow z.V, z.V.length_lines_le, ⟨by omega, words.1⟩,
    words.2⟩

theorem add_gap : sizeWords z.V.size + x + z.gap N c x = z.ω N c x := Nat.add_sub_cancel' (z.le_pow N c x).2.2.2

end Case

/-! ## The program -/

/-- The sizes at the least level, at which the text of the host is measured. -/
theorem least (e x C C' : ℕ) : Play.Reads (over (manyRounds e x) x) x C (C' + 16) (listingLevel 0 1 0)
    (dimsOver (dims e x 0 0 1 0 one_pos) C (C' + 16) (room x 1 0)) :=
  reads_over (reads_least e x 0) _ rfl (Nat.le_add_left ..)

/-- A bound for the length of the text of the host, which is computed without writing the powers out. -/
def textBound (e x : ℕ) (t : BinaryTree) (C C' : ℕ) : ℕ :=
  (least (min e 1) x (min C 1) 0).bound ((over (manyRounds e x) x).weight x C (C' + 16)) t

/-- The host that plays circuits with the table that `t` writes, around the guest `A`. -/
@[expose] def player (e x : ℕ) (t : BinaryTree × ℕ × ℕ) (A : Prog (Adjoin (Adjoin Empty)) Empty) : Prog Empty Empty :=
  silence ((Play.wrapAt (least e x t.2.1 t.2.2) t.1).text.plug (louder A))

/-- The data of the program: the first run, the program for the table with two exponents, the exponent of the time. -/
abbrev Linear : Type := Herald × (BinaryTree × ℕ × ℕ) × ℕ

/-- The program of the quantum machine for the guest `P`: it computes the level, writes the circuits out with the data
`w`, and plays them. -/
@[expose] def machine (x : ℕ) (w : BinaryTree × ℕ × ℕ) (P : PolyOracleProgram) (s : Linear) : PolyQuantumProgram :=
  ⟨s.1.before (player P.widthExponent x s.2.1 (writer x w P).prog), P.widthExponent, s.2.2⟩

variable [Gates.Matrices G] [Enc G] [Letters G]

attribute [local irreducible] Play.wrapAt Play.Reads.fixed in
/-- At the level, the circuits are written out and played. -/
theorem Case.plays {x : ℕ} (narrow : Narrow G x) {P : PolyOracleProgram} {w}
    (ample : Ample x G P.widthExponent P.timeExponent w) {ι : Type} {α : ι → Type} [∀ i, Enc (α i)] {ξ : ∀ i, α i}
    {N : ι → ℕ} {c : ℕ} {z : Case ξ G} {β γ : Type} [Enc β] [Enc γ] {Q k μ} {y : β} {κ u : ℕ} {input : List Word}
    (sum : z.κ = κ + u) (given : Gives κ input y) (steady : Steady (γ := γ) P u y z.V (z.size N c) Q k μ)
    {t : BinaryTree} {C C₁ C' T : ℕ} (tabulates : Tabulates G t C C₁)
    (long : C₁ + (textSize (t ⫶ t ⫶ .nil)).size ≤ C') : let D := z.played N c x P.widthExponent C (C' + 16)
    D.time (textBound P.widthExponent x t C C') (2 * z.written N c x w.2.2 + Prog.wt (z.level N c))
      (2 * z.written N c x w.2.2 / D.total) ≤ T →
    64 * ((manyRounds P.widthExponent x).total x).eval (z.level N c) = 64 * D.total ∧
    ∃ (W : WordTable G (2⁻¹ ^ D.π)) (tab : List (List ℕ)), Spells W (5 + x) D.ω (64 * D.U) (D.gates tab) D.reads ∧
      Plays (64 * D.U) (64 * D.V) (D.gates tab) D.reads (player P.widthExponent x (t, C, C') (writer x w P).prog)
        (writer x w P).prog (z.level N c) (notched input u ++ listing (5 + x) (z.ω N c x) z.V.lines)
        (z.written N c x w.2.2) T := by
  intro D time
  obtain ⟨rounds, records, size, wider⟩ := z.le_pow N c x
  obtain ⟨W, tab, holds, written⟩ := tabulates D.π
  obtain ⟨short, writes⟩ := written D.n D.ω (Nat.le_add_right ..) (Nat.le_add_left ..)
  have reads := reads_level (e := P.widthExponent) (x := x) (C := 0) (n := z.n N c) (by omega) z.lt_given
  have h := reads_over (C := C) (C' := C' + 16) reads (room x _ _) rfl (Nat.le_add_left ..)
  obtain ⟨steps, text⟩ := h.le_steps (long.trans (Nat.le_add_right ..))
  have total : 64 * ((manyRounds P.widthExponent x).total x).eval (z.level N c) = 64 * D.total :=
    congrArg _ (reads.total.trans (total_dimsOver ..).symm)
  have always := ample.always size given.1 (steady.halts _ _ given) (steady.small _ _ given)
  rw [← sum] at always
  have halts := (always _ total).1
  have few : z.V.lines.length ≤ 2 * 4 ^ z.g := z.V.length_lines_le.trans (by omega)
  have len : (notched input u ++ listing (5 + x) (z.ω N c x) z.V.lines).length ≤ D.ℓ := by
    rw [List.length_append, length_listing ((fit_narrow narrow z.V).wider wider), List.length_append, given.1]
    exact Nat.add_le_add (show _ ≤ z.κ + 1 by simp; omega) (Nat.mul_le_mul_right _ few)
  have fixed : (least P.widthExponent x C C').fixed t ≤ textBound P.widthExponent x t C C' :=
    (least ..).fixed_le _ (like_over (like_manyRounds ..) x C) t
  obtain ⟨ends, holding, law, executes⟩ := Play.exists_run h (least P.widthExponent x C C')
    ⟨text, writes _ steps, fun v hv => (holds.kinds v hv).2⟩ halts len ((D.time_mono fixed).trans time)
  exact ⟨total, W, tab, fun q _ R plays => holds.circuit (D := D) narrow (Nat.lt_add_of_pos_left (Nat.succ_pos _)) short
    plays.listed.2.2.1 plays.pure plays.fits, holding, ends, law _ le_rfl, executes _ le_rfl⟩

variable [Gates.Lawful G] [Enc.Injective G]

/-- The clauses of `PolyQuantumProgram.Applies` for the guest `P`, which is told `κ` and `u`, and the program `H` with
the time `T` and `q` qubits. -/
@[expose] def AppliedBy {γ : Type} [Enc γ] (P : PolyOracleProgram) (κ u : ℕ) (input : List Word)
    (V : Common.QuantumCircuit G) (Q : ℕ) (ε : ℝ) (μ : PMF (Option γ)) (H : Prog Empty Empty) (ps : List ℕ)
    (input' : List Word) (T q : ℕ) : Prop :=
  Within H ps input' T q (m := P.width κ u)
    (fun p => ∃ μ' : PMF (Option γ), μ'.totalVariation μ ≤ ε ∧ ∀ y, p (Says · y) = (μ' (some y)).toReal) ∧
  ∃ δ ≥ 0, ∃ W : WordTable G δ, ∀ A : Behavior (Sight (oracleAndCoin (P.width κ u))) (Option γ),
    Executes _ ⊤ [κ, u] input P.prog A (m := P.width κ u) (orFailure Says) →
    Executes .empty ⊤ ps input' H (W.carrying (glue G) V Q ε A)
      (m := P.width κ u) (orFailure Says)

section
variable {x : ℕ} (narrow : Narrow G x) {P : PolyOracleProgram} {w} (ample : Ample x G P.widthExponent P.timeExponent w)
  {ι : Type} {α : ι → Type} [∀ i, Enc (α i)] {ξ : ∀ i, α i} {N : ι → ℕ} {c : ℕ} {z : Case ξ G} {γ : Type}
  [Enc γ] {Q : ℕ} {μ : PMF (Option γ)} (hV : z.V.WellFormed) (pos : 1 ≤ N z.i) {t first : BinaryTree}
  {C C₁ C' n Y B : ℕ} {a} (tabulates : Tabulates G t C C₁) (long : C₁ + (textSize (t ⫶ t ⫶ .nil)).size ≤ C')
  (bounds : z.Bounds N c x ⟨5 + x, x, first, a⟩ P.widthExponent w.2.2 C (C' + 16)
    (textBound P.widthExponent x t C C') Y)
include narrow ample hV pos tabulates long bounds

attribute [local irreducible] textBound player writer in
/-- These clauses hold of the player, which is told the level and finds the records spread out. -/
theorem Case.appliedBy_player {β : Type} [Enc β] {y : β} {κ u b : ℕ} {input : List Word} (sum : z.κ = κ + u)
    (given : Gives κ input y) (bits : b ≤ 64 * z.κ) (steady : Steady P u y z.V (z.size N c) ((b + 2) ^ c) Q μ) :
    AppliedBy P κ u input z.V Q (2⁻¹ ^ (b + 7)) μ (player P.widthExponent x (t, C, C') (writer x w P).prog)
    [z.level N c]
      (notched input u ++ listing (5 + x) (sizeWords z.V.size + x + z.gap N c x) z.V.lines)
      (N z.i * (z.V.size + 1) * Y) ((z.V.size + 1) * Y) := by
  obtain ⟨-, records, size, -⟩ := z.le_pow N c x
  have qubits : z.V.size + 1 ≤ 2 * 4 ^ z.g := by omega
  obtain ⟨total, W, tab, spells, plays⟩ := Case.plays narrow ample sum given steady tabulates long bounds.time
  obtain ⟨i, k, words, V, whole⟩ := z
  obtain rfl : k = κ + u := sum
  obtain ⟨within, carried⟩ := ample.applied hV steady size given (by positivity)
    (errors_le bits (Case.gates_le N c x _ pos bits)) (Nat.mul_le_mul_right _ qubits) total spells plays
  rw [Case.add_gap]
  exact ⟨within.mono le_rfl (Nat.cast_le.2 bounds.qubits) fun _ => id, _, by positivity, W, carried⟩

attribute [local irreducible] textBound player writer Herald.before in
/-- The clauses hold of the front that computes the level, followed by the player. -/
theorem Case.appliedBy_before
    (steady : Steady P 0 (ξ z.i) z.V (z.size N c) (((bitsOf (ξ z.i)).length + 2) ^ c) Q μ)
    (announced : Long.Announces first a (join z.κ z.j) (z.words x) n (z.sizes N c x P.widthExponent))
    (final : 2 ^ 480 * Y ^ 23 ≤ B) :
    AppliedBy P z.κ 0 z.input z.V Q (2⁻¹ ^ ((bitsOf (ξ z.i)).length + 7)) μ
      (Herald.before ⟨5 + x, x, first, a⟩ (player P.widthExponent x (t, C, C') (writer x w P).prog)) [z.κ, z.V.size]
      (z.words x)
      (N z.i * ((z.V.size + 1) * B)) ((z.V.size + 1) * B) := by
  obtain ⟨fit, few, some, words⟩ := z.listed x narrow
  have wider := z.add_gap N c x
  obtain ⟨within, δ, nonneg, W, carried⟩ := Case.appliedBy_player narrow ample hV pos tabulates long bounds rfl z.given
    (z.given.2.length_le.trans_eq List.length_ofFn) steady
  have records : z.V.size + 1 ≤ N z.i * (z.V.size + 1) := Nat.le_mul_of_pos_left _ pos
  have positive : 0 < Y := (wider ▸ Nat.add_pos_left some.2 _ :).trans_le bounds.small.2.1
  obtain ⟨address, slowed⟩ := Herald.linear_le (F := ⟨5 + x, x, first, a⟩) bounds.small.1 records bounds.digits
  obtain ⟨fronted, same⟩ := Herald.within_before (F := ⟨5 + x, x, first, a⟩) z.given.1 fit few some words announced
    ⟨bounds.small.1, bounds.small.2.2⟩ ⟨wider ▸ Nat.mul_le_mul records bounds.small.2.1, bounds.level,
      Nat.mul_pos (by omega) positive⟩ (by have := bounds.query; simp; omega) address within
  have time : 2 ^ 460 * Y ^ 22 ≤ B := le_trans (by logs) final
  have poly : Y ≤ B := le_trans (by logs) final
  exact ⟨fronted.mono (Nat.cast_le.2 (slowed.trans ((Nat.mul_le_mul_left _ time).trans_eq (mul_assoc ..))))
    (Nat.cast_le.2 (Nat.mul_le_mul_left _ poly)) fun _ => id, δ, nonneg, W, fun A run => same (carried A run)⟩

end

attribute [local irreducible] textBound player writer Herald.before in
/-- The closing on the quantum machine, in time `N |V|` times a polynomial, for a guest whose templates have size `N`
times a polynomial whatever the oracle answers. -/
theorem exists_applies [Gates.Equipped G] {x : ℕ} (narrow : Narrow G x) (P : PolyOracleProgram) {w}
    (ample : Ample x G P.widthExponent P.timeExponent w) {ι : Type} {α γ : ι → Type} [∀ i, Enc (α i)] [∀ i, Enc (γ i)]
    {ξ : ∀ i, α i} {N : ι → ℕ} (hN : Poly (.given ξ) N) (pos : ∀ i, 1 ≤ N i) (c : ℕ) :
    ∃ᵈ s : Linear, ∀ i (V : Common.QuantumCircuit G) Q (μ : PMF (Option (γ i))), V.WellFormed →
      Steady P 0 (ξ i) V (N i * ((bitsOf (ξ i)).length + 2) ^ c) (((bitsOf (ξ i)).length + 2) ^ c) Q μ →
      (machine x w P s).Applies x (glue G) P (ξ i) V Q (N i)
        (2⁻¹ ^ ((bitsOf (ξ i)).length + 7)) (·.totalVariation μ ≤ 2⁻¹ ^ ((bitsOf (ξ i)).length + 7)) := by
  obtain ⟨t, C, C₁, tabulates⟩ := exists_tabulates (G := G)
  obtain ⟨first, a, announces⟩ := Case.exists_announces (G := G) N c x hN P.widthExponent
  let C' := C₁ + (textSize (t ⫶ t ⫶ .nil)).size
  obtain ⟨d, bound⟩ := Case.exists_bounds (G := G) N c x hN pos ⟨5 + x, x, first, a⟩ P.widthExponent w.2.2 C (C' + 16)
    (textBound P.widthExponent x t C C')
  refine ⟨(⟨5 + x, x, first, a⟩, (t, C, C'), d), fun i V Q μ hV steady κ input given => ?_⟩
  obtain ⟨_, announced⟩ := announces ⟨i, κ, input, V, given⟩
  obtain ⟨Y, final, bounds⟩ := bound ⟨i, κ, input, V, given⟩
  have bits : (bitsOf (ξ i)).length ≤ 64 * κ := given.2.length_le.trans_eq List.length_ofFn
  exact Case.appliedBy_before narrow ample hV (pos i) tabulates le_rfl bounds (steady.mono (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left (Nat.add_le_add_right bits 2) c))) announced final

end Expand

end QL
