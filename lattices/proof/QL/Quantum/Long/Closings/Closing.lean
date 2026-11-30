/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.Long.Closings.Self
import QL.Host.Device.Input
public import QL.Data.Sizes.Binary
import QL.Num.Logs.Basic

/-! # From an algorithm that runs long circuits to a program of the trusted machine

A first run computes the level from `k` words. The main run reads `L` words and needs time polynomial in `2 ^ e`
and `2 ^ f` between two events. -/

public section

namespace QL

open Crypto QL.BinaryTree Alg Machine

namespace Long

/-! ## Situations -/

theorem Spans.indifferent {ι : Type} {lv x same} {ps : ι → List ℕ} {input : ι → List Word} {k : ι → ℕ}
    (h : ∀ i, Spans lv x (ps i) (input i) (k i)) (told : Indifferent same ps) : Indifferent same k :=
  fun i i' e => by rw [← (h i).eval, ← (h i').eval, told i i' e]

/-- The program is told the number of words. -/
theorem Spans.told {input : List Word} {k : ℕ} (h : input.length ≤ k) : Spans (.par 0) 0 [k] input k :=
  ⟨by simp, rfl, le_rfl, h, by simp⟩

/-- No run precedes the first one. -/
theorem Handed.none {x k : ℕ} {ps : List ℕ} {input : List Word} : Handed none x ps input input k := rfl

section
variable {ι : Type} {input : ι → List Word} {k L e f n : ι → ℕ}

/-- The situations of the main run: `L` words are read, and the time between events is polynomial in `2 ^ e` and
`2 ^ f`. -/
@[expose, reducible] def main (L e f : ι → ℕ) (input : ι → List Word) : Ctx :=
  .two ι (fun i => start (L i) (input i)) (fun i => 2 ^ e i) fun i => 2 ^ f i

/-- The numbers in which the time is polynomial, but for the length of streams and loops. -/
@[expose, reducible] def scale (k e f : ι → ℕ) : Ctx :=
  .two ι (fun _ => nil) (fun i => 2 ^ e i) fun i => k i + 2 ^ f i

/-- The main run knows what a run at the level `L` knows. -/
theorem main_le_top (le : ∀ i, L i ≤ 2 ^ f i) : (main L e f input).Le (top L input) fun i => i :=
  .of_sz .inp (PBd.two_of_two.of_le le)

theorem of_scale {Γ : Ctx} {k e f p : Γ.ι → ℕ} (h : PBd (scale k e f) p) (hk : PBd Γ k)
    (he : PBd Γ fun i => 2 ^ e i) (hf : PBd Γ fun i => 2 ^ f i) : PBd Γ p :=
  have le : Γ.Le (scale k e f) fun i => i := .of_two (Poly.const nil).1 he (hk.add hf)
  h.le le

theorem scale_level : PBd (scale k e f) k := PBd.two_of_two.of_le fun _ => Nat.le_add_right ..

/-- The exponent that is linear in `e` and `f`. -/
@[expose] def linExp (d : ℕ × ℕ × ℕ) (e f : ℕ) : ℕ := d.1 + d.2.1 * e + d.2.2 * f

theorem poly_linExp {Γ : Ctx} {e f : Γ.ι → ℕ} (he : Poly Γ e) (hf : Poly Γ f) (d : ℕ × ℕ × ℕ) :
    Poly Γ fun i => linExp d (e i) (f i) :=
  ((Poly.const d.1).nat_add ((Poly.const d.2.1).nat_mul he)).nat_add ((Poly.const d.2.2).nat_mul hf)

theorem pbd_two_pow_linExp {Γ : Ctx} {e f : Γ.ι → ℕ} (he : PBd Γ fun i => 2 ^ e i) (hf : PBd Γ fun i => 2 ^ f i)
    (d : ℕ × ℕ × ℕ) : PBd Γ fun i => 2 ^ linExp d (e i) (f i) :=
  (((PBd.const_two_pow d.1).mul (he.pow d.2.1)).mul (hf.pow d.2.2)).of_le fun i => by
    rw [linExp, pow_add, pow_add, mul_comm d.2.1, mul_comm d.2.2, pow_mul, pow_mul]

/-- What is polynomial in `2 ^ e` and `2 ^ f` is below a power of two whose exponent is linear in `e` and `f`. -/
theorem exists_lt_two_pow {inp : ι → BinaryTree} (h : PBd (.two ι inp (fun i => 2 ^ e i) fun i => 2 ^ f i) n) :
    ∃ᵈ d : ℕ × ℕ × ℕ, ∀ i, n i < 2 ^ linExp d (e i) (f i) := by
  obtain ⟨d, hd⟩ := h.exists_two
  refine ⟨(d.1 + d.2.1 + d.2.2, d.2), fun i => (hd i).trans_le ?_⟩
  have succ_le (x : ℕ) : 2 ^ x + 1 ≤ 2 ^ (x + 1) := Nat.pow_lt_pow_right one_lt_two x.lt_succ_self
  calc _ ≤ 2 ^ d.1 * ((2 ^ (e i + 1)) ^ d.2.1 * (2 ^ (f i + 1)) ^ d.2.2) := by gcongr <;> exact succ_le _
    _ = _ := by rw [linExp]; ring

/-- The exponents `e` and `f` are computed in the first run. -/
theorem exists_exponent_main (he : Poly (top k input) e) (hf : Poly (top k input) f) (n)
    (h : PBd (main L e f input) n) :
    ∃ j, Poly (top k input) j ∧ PBd (scale k e f) (fun i => 2 ^ j i) ∧ (∀ i, n i < 2 ^ j i) ∧
      Indifferent (Function.onFun Eq fun i => (e i, f i)) j :=
  have ⟨d, lt⟩ := exists_lt_two_pow h
  ⟨_, poly_linExp he hf d,
    pbd_two_pow_linExp (e := e) (f := f) .one_of_two (PBd.two_of_two.of_le fun _ => Nat.le_add_left ..) d, lt,
    fun _ _ => congrArg fun x : ℕ × ℕ => linExp d x.1 x.2⟩

/-- A polynomial bound is below a power of two that is polynomial, with a known exponent. -/
theorem _root_.QL.Ctx.Binary.exists_exponent {Γ : Ctx} {n : Γ.ι → ℕ} {same} (h : Γ.Binary same) (hn : PBd Γ n) :
    ∃ j, PolyU Γ j ∧ PBd Γ (fun i => 2 ^ j i) ∧ (∀ i, n i < 2 ^ j i) ∧ Indifferent same j :=
  have ⟨m, known, bound, le, blind⟩ := h n hn
  ⟨_, known.un_size, bound.two_pow_size, fun i => (le i).trans_lt (m i).lt_size_self, blind.comp Nat.size⟩

/-- The situations of a run at the level `L`; bounds are polynomial in the parts of `sz`. -/
@[expose, reducible] def sized (L : ι → ℕ) (input : ι → List Word) (sz : ι → ℕ) [Parts sz] : Ctx :=
  ⟨ι, fun i => start (L i) (input i), sz⟩

/-- The level `k` and the sizes are polynomial in each other, and polynomial bounds are computed, alike in situations
that are the `same`. -/
structure Scaled (k : ι → ℕ) (input : ι → List Word) (sz : ι → ℕ) [Parts sz] (same : ι → ι → Prop := ⊥) : Prop where
  level : PBd (sized k input sz) k
  /-- bounds in the parts of `sz` are bounds in `k` -/
  first : ∀ n, PBd (sized k input sz) n → PBd (top k input) n
  binary : (sized k input sz).Binary same

variable {same : ι → ι → Prop}

/-- The run knows what a run at the level `k` knows. -/
theorem Scaled.le_top {sz : ι → ℕ} [Parts sz] (h : Scaled k input sz same) :
    (sized k input sz).Le (top k input) fun i => i := .of_sz .inp h.level

/-- A run at the level `k` computes what the run with the sizes `sz` computes. -/
theorem Scaled.poly {sz : ι → ℕ} [Parts sz] (h : Scaled k input sz same) {α : ι → Type} [∀ i, Enc (α i)]
    {x : ∀ i, α i} (hx : Poly (sized k input sz) x) : Poly (top k input) x :=
  have ⟨c, _, time, run⟩ := hx.1; ⟨⟨c, _, h.first _ time, run⟩, h.first _ hx.2⟩

theorem Scaled.top_le {sz : ι → ℕ} [Parts sz] (h : Scaled k input sz same) :
    (top k input).Le (sized k input sz) fun i => i := .of_sz .inp (h.first _ .sz)

end

/-! ## Levels

For `2 ^ j` rounds and streams of `2 ^ a` acts on `2 ^ b` cells the exponents are raised until they decrease. -/

/-- The exponent of the number of cells at a level. -/
@[expose] def cellExp (b j : ℕ) : ℕ := b + j + 1

/-- The exponent of the number of acts at a level. -/
@[expose] def actExp (a b j : ℕ) : ℕ := max a (cellExp b j) + 1

derive_poly cellExp actExp

theorem lt_cellExp (b j : ℕ) : j < cellExp b j := by unfold cellExp; omega

theorem cellExp_lt_actExp (a b j : ℕ) : cellExp b j < actExp a b j := by unfold actExp; omega

/-- The level for streams of `M` acts on `W` cells, `2 ^ j` rounds and `L` words. -/
abbrev levelOf (M W j L : ℕ) : ℕ := packed (actExp M.size W.size j) (cellExp W.size j) j L

/-- A program runs at the one level in `Λ i`, which is the same in situations that are the `same`. -/
@[expose] def Levels {ι : Type} (same : ι → ι → Prop) (Λ : ι → Set ℕ) : Prop :=
  Indifferent same Λ ∧ ∀ i, (Λ i).Subsingleton

theorem Levels.mono {ι : Type} {same same' : ι → ι → Prop} {Λ : ι → Set ℕ} (h : Levels same Λ)
    (le : ∀ i i', same' i i' → same i i') : Levels same' Λ := ⟨h.1.mono le, h.2⟩

theorem Levels.one {ι : Type} {same : ι → ι → Prop} {a : ι → ℕ} (h : Indifferent same a) : Levels same fun i => {a i} :=
  ⟨h.comp fun x => ({x} : Set ℕ), fun _ => Set.subsingleton_singleton⟩

/-- A stream fits the level that is made from its exponents. -/
theorem fits_level {J : Stream} {B a b j : ℕ} (h : J.Fits B (2 ^ a) (2 ^ b)) (hB : B ≤ 2 ^ j) :
    J.Fits (2 ^ j) (2 ^ actExp a b j) (2 ^ cellExp b j) :=
  h.mono hB (Nat.pow_le_pow_right two_pos (by unfold actExp; omega))
    (Nat.pow_le_pow_right two_pos (by unfold cellExp; omega))

theorem fits_size {J : Stream} {B M W : ℕ} (h : J.Fits B M W) : J.Fits B (2 ^ M.size) (2 ^ W.size) :=
  h.mono le_rfl M.lt_size_self.le W.lt_size_self.le

/-- The steps of a stream with `2 ^ a` acts on `2 ^ b` cells, but for a polynomial factor. -/
@[expose] def streamCost (a b : ℕ) : ℕ := (2 ^ a + 2 ^ b) * (a + b + 1)

/-- The factor that is lost when bounds on acts and cells are replaced by powers of two. -/
@[expose] def digitCost (M W : ℕ) : ℕ := 2 * (M.size + W.size + 1)

derive_poly bd digitCost

theorem streamCost_size_le (M W : ℕ) : streamCost M.size W.size ≤ digitCost M W * (M + W + 1) := by
  have acts : 2 ^ M.size ≤ 2 * M + 1 := M.two_pow_size_le
  have cells : 2 ^ W.size ≤ 2 * W + 1 := W.two_pow_size_le
  calc (2 ^ M.size + 2 ^ W.size) * (M.size + W.size + 1) ≤ 2 * (M + W + 1) * (M.size + W.size + 1) := by
        gcongr
        omega
    _ = digitCost M W * (M + W + 1) := by rw [digitCost]; ring

theorem two_pow_size_le_digitCost (M W : ℕ) : 2 ^ W.size ≤ digitCost M W * (W + 1) :=
  W.two_pow_size_le.trans (by unfold digitCost; nlinarith)

/-- The steps of a stream at the level that is made from its exponents. -/
private theorem steps_le (j a b : ℕ) : 2 ^ actExp a b j * (actExp a b j + 1) ≤ 16 * (2 ^ j) ^ 2 * streamCost a b := by
  have acts : 2 ^ actExp a b j ≤ 4 * 2 ^ j * (2 ^ a + 2 ^ b) := by
    logs [actExp, cellExp, 2 ^ a ≤ 2 ^ a + 2 ^ b, 2 ^ b ≤ 2 ^ a + 2 ^ b]
  have digits : actExp a b j + 1 ≤ 4 * (j + 1) * (a + b + 1) := by
    have : actExp a b j + 1 ≤ 4 * (j + 1) + (a + b) := by unfold actExp cellExp; omega
    nlinarith [Nat.zero_le (j * (a + b))]
  logs [streamCost, j + 1 ≤ 2 ^ j]

/-- The factor that `2 ^ j` rounds contribute to steps and qubits. -/
@[expose] def weight (j : ℕ) : ℕ := 2 ^ 102 * (2 ^ j) ^ 21

theorem pbd_weight {Γ : Ctx} {j : Γ.ι → ℕ} (h : PBd Γ fun i => 2 ^ j i) : PBd Γ fun i => weight (j i) :=
  (PBd.const_two_pow 102).mul (h.pow 21)

theorem steps_le_weight (j a b : ℕ) :
    2 ^ (19 * j) * (2 ^ actExp a b j * (actExp a b j + 1)) ≤ weight j * streamCost a b := by
  logs [weight, steps_le j a b]

theorem qubits_le_weight (j b : ℕ) : 2 ^ 101 * ((2 ^ j) ^ 6 * 2 ^ cellExp b j) ≤ weight j * 2 ^ b := by
  logs [weight, cellExp]

/-- The rounds of the machine for `E` events with `K` steps between them. -/
theorem pbd_rounds {Γ : Ctx} {K E : Γ.ι → ℕ} (hK : PBd Γ K) (hE : PBd Γ E) :
    PBd Γ fun i => 2 * (6 + K i + (K i + 1) * E i) := by poly

/-! ## The first run -/

theorem pbd_firstCost {Γ : Ctx} {k : Γ.ι → ℕ} (hk : PBd Γ k) (s : Source) (x : ℕ) :
    PBd Γ fun i => s.firstCost x (k i) := by poly [Source.firstCost, Source.unit, hk.roundsAt s.a]

/-- The numbers are computed once; then their digits are written. -/
private theorem poly_header {Γ : Ctx} {xs : Γ.ι → List ℕ} (h : Poly Γ xs) :
    Poly Γ fun i => header (xs i).sum.size (xs i) := by
  have digits : PolyU Γ fun i => (xs i).sum.size := h.nat_list_sum.un_size
  poly [header]

/-- One code writes numbers that are computed in polynomial time. -/
theorem exists_announces {ι : Type} {input : ι → List Word} {k : ι → ℕ} {xs : ι → List ℕ} (h : Poly (top k input) xs) :
    ∃ᵈ (c : BinaryTree) (a : ℕ × ℕ), ∀ i, Announces c a (k i) (input i) (xs i).sum.size (xs i) := by
  obtain ⟨c, s, hs, run⟩ := (poly_header h).1
  obtain ⟨a, rounds⟩ := (hs.max h.nat_list_sum.un_size.bd).exists_roundsAt
  refine ⟨c, a, fun i => ⟨?_, (le_max_right ..).trans (rounds i), fun y hy => ?_⟩⟩
  · rw [← enc_bits]
    exact (run i).mono ((le_max_left ..).trans (rounds i))
  · exact (List.single_le_sum (by simp) y hy).trans_lt (Nat.lt_size_self _)

/-- The numbers from which a level is made. -/
private theorem poly_exponents {Γ : Ctx} {a b j L : Γ.ι → ℕ} (hab : Poly Γ fun i => (a i, b i)) (hj : Poly Γ j)
    (hL : Poly Γ L) : Poly Γ fun i => [actExp (a i) (b i) (j i), cellExp (b i) (j i), j i, L i] := by
  have ha := hab.fst
  have hb := hab.snd
  poly

end Long

/-! ## The closing -/

open Long

variable {ι : Type} {ps : ι → List ℕ} {given input : ι → List Word} {k L a b K E B O sz : ι → ℕ} [Parts sz]
  {lv : Par} {x : ℕ} {front : Option Front} {same : ι → ι → Prop}

/-- One program carries out the algorithms that the code `c` simulates, and keeps its bounds on all inputs. It computes
`k` from the numbers it is told, then `L`, `a`, `b` and the exponent of the rounds from the input in time polynomial in
`k`; the time is linear in the number `2 ^ a` of acts of a stream, the number of qubits in the number `2 ^ b` of cells.
The main run is bounded in the parts of `sz`, the whole program in those of `sz'`: `level` bounds `k`, `exponent` gives
a power of two above a bound of the main run, and `read` bounds the words that the main run reads. The main run has one
level in situations that are the `same`. The program is `given` words, from which `front` makes `input`. -/
theorem Long.exists_long {inp : ι → BinaryTree} {sz' : ι → ℕ} [Parts sz']
    (told : ∀ i, Spans lv x (ps i) (input i) (k i)) (handed : ∀ i, Handed front x (ps i) (given i) (input i) (k i))
    (hL : Poly (top k input) L) (hab : Poly (top k input) fun i => (a i, b i))
    (level : PBd ⟨ι, inp, sz'⟩ k) (exponent : ∀ n, PBd (sized L input sz) n →
      ∃ j, Poly (top k input) j ∧ PBd ⟨ι, inp, sz'⟩ (fun i => 2 ^ j i) ∧ (∀ i, n i < 2 ^ j i) ∧ Indifferent same j)
    (read : PBd (sized L input sz) L) (c : BinaryTree) (hK : PBd (sized L input sz) K)
    (hE : PBd (sized L input sz) E) (hB : PBd (sized L input sz) B) (hO : PBd (sized L input sz) O)
    (blind : Indifferent same fun i => (a i, b i, L i)) :
    ∃ᵈ P : Long.Source, ∃ p, PBd ⟨ι, inp, sz'⟩ p ∧ ∃ Λ : ι → ℕ, Indifferent same Λ ∧ ∀ i,
      Keeps (recording .empty) P.marked (ps i) (given i) (p i * streamCost (a i) (b i)) (p i * 2 ^ b i) ∧
      ∀ {t}, Sim runLaws.ans c (start (L i) (input i)) t (K i) →
        t.Asks runLaws.ans (Stream.Fits (B i) (2 ^ a i) (2 ^ b i)) →
        Long.Carries P.prog (ps i) (given i) (O i) (E i) (p i * streamCost (a i) (b i)) (p i * 2 ^ b i) t ∧
        Enacts P.marked (ps i) (given i) (O i) (E i) (p i * streamCost (a i) (b i)) (p i * 2 ^ b i) t {Λ i} := by
  obtain ⟨j, hj, rounds, big, blind'⟩ := exponent _
    (((((pbd_rounds hK hE).max hB).max hO).max read).max (.const (3 * textSize (hosted c) + 5)))
  simp only [max_lt_iff] at big
  obtain ⟨c₀, a₀, first⟩ := exists_announces (poly_exponents hab hj hL)
  let P : Long.Source := ⟨⟨lv, c₀, a₀⟩, c, front⟩
  let p i := P.firstCost x (k i) * (16 * (2 ^ j i) ^ 2) + 2 ^ 300 * P.size * weight (j i)
  refine ⟨P, p, ((pbd_firstCost level P x).mul ((PBd.const 16).mul (rounds.pow 2))).add
    (((PBd.const_two_pow 300).mul (.const P.size)).mul (pbd_weight rounds)), _,
    (blind.mk blind').comp fun ((a, b, L), j) => packed (actExp a b j) (cellExp b j) j L, fun i => ?_⟩
  obtain ⟨⟨⟨⟨events_lt, bound_lt⟩, words_lt⟩, read_lt⟩, code_lt⟩ := big i
  have packs : Packs (actExp (a i) (b i) (j i)) (cellExp (b i) (j i)) (j i) (L i) :=
    ⟨read_lt, lt_cellExp .., cellExp_lt_actExp ..⟩
  have rounds_le : weight (j i) ≤ p i :=
    le_add_left (Nat.le_mul_of_pos_left _ (by unfold Source.size Front.size; positivity))
  have makes := Source.makes (s := P) (N := p i * streamCost (a i) (b i)) (told i) (handed i) (first i) packs
    (by
      rw [add_mul, add_mul, mul_assoc, mul_assoc (P.firstCost ..), mul_assoc (_ * P.size)]
      exact add_le_add (Nat.mul_le_mul_left _ (steps_le ..)) (Nat.mul_le_mul_left _ (steps_le_weight ..)))
    (le_trans (Nat.mul_le_mul_right _ (by norm_num))
      ((qubits_le_weight ..).trans (Nat.mul_le_mul_right _ rounds_le)))
  refine ⟨makes.toKeeps, fun {t} sim fits => ?_⟩
  have follows : Follows runLaws.ans c (input i) (L i) (E i) (2 ^ j i) t := ⟨K i, sim, events_lt.le⟩
  have asks := fits.mono fun _ hJ => fits_level hJ bound_lt.le
  have room : O i ≤ 2 ^ j i + L i := le_add_right words_lt.le
  exact ⟨carries_of_makes makes packs code_lt.le follows asks room,
    enacts_of_makes makes packs code_lt.le follows asks room rfl⟩

/-- The same when all but the streams is polynomial; `M` and `W` are computed in binary. -/
theorem Long.exists_long_poly {M W : ι → ℕ} (told : ∀ i, Spans lv x (ps i) (input i) (k i))
    (handed : ∀ i, Handed front x (ps i) (given i) (input i) (k i))
    (s : Scaled k input sz same) (hMW : Poly (sized k input sz) fun i => (M i, W i))
    (c : BinaryTree) (hK : PBd (sized k input sz) K)
    (hE : PBd (sized k input sz) E) (hB : PBd (sized k input sz) B) (hO : PBd (sized k input sz) O)
    (blind : Indifferent same fun i => (M i, W i, k i)) :
    ∃ᵈ P : Long.Source, ∃ p, PBd (sized k input sz) p ∧ ∃ Λ : ι → ℕ, Indifferent same Λ ∧ ∀ i,
      Keeps (recording .empty) P.marked (ps i) (given i) (p i * (M i + W i + 1)) (p i * (W i + 1)) ∧
      ∀ {t}, Sim runLaws.ans c (start (k i) (input i)) t (K i) → t.Asks runLaws.ans (Stream.Fits (B i) (M i) (W i)) →
        Long.Carries P.prog (ps i) (given i) (O i) (E i) (p i * (M i + W i + 1)) (p i * (W i + 1)) t ∧
        Enacts P.marked (ps i) (given i) (O i) (E i) (p i * (M i + W i + 1)) (p i * (W i + 1)) t {Λ i} := by
  obtain ⟨P, p, hp, Λ, hΛ, hP⟩ := exists_long told handed top_level.toPoly
    (s.poly (hMW.fst.nat_size.mk hMW.snd.nat_size)) s.level
    (fun n hn => (s.binary.exists_exponent hn).imp fun _ hj => ⟨s.poly hj.1.toPoly, hj.2⟩) s.level c hK hE hB hO
    (blind.comp fun (M, W, k) => (M.size, W.size, k))
  refine ⟨P, fun i => p i * digitCost (M i) (W i), hp.mul (digitCost.bd hMW.fst hMW.snd), Λ, hΛ, fun i => ?_⟩
  have steps := (Nat.mul_le_mul_left (p i) (streamCost_size_le (M i) (W i))).trans_eq (mul_assoc ..).symm
  have qubits := (Nat.mul_le_mul_left (p i) (two_pow_size_le_digitCost (M i) (W i))).trans_eq (mul_assoc ..).symm
  exact ⟨(hP i).1.mono steps qubits, fun sim fits => ((hP i).2 sim (fits.mono fun _ => fits_size)).imp
    (·.mono steps qubits) (·.mono le_rfl steps qubits)⟩

end QL
