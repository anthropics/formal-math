/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Tie.Circuit.Formats
public import QL.Quantum.Long.Closings.Words
public import QL.Quantum.Long.SeenLong
import QL.Machine.Runs.Halting
import QL.Close.Format.Printed
import QL.Close.Short.Quasi
import QL.Close.Format.Bounds
import QL.Host.Rounds.Stretches
import QL.Num.Logs.Basic

/-! # The closing: a program that is told numbers reads matrices, executes long circuits and writes a matrix

The bounds are the size or the space of the circuits times a power of the size `Γ.sz` of the situation. -/

public section

namespace QL.Long

open Alg Machine MLWE
open Crypto (Prog Word toWords)
open scoped ENNReal Function

/-- Told `ps`, a program finds a level at which it can compute what `Γ` gives from the input. -/
structure Opens (Γ : Ctx) (ps : Γ.ι → List ℕ) (input : Γ.ι → List Word) : Prop where
  two : ∀ i, 2 ≤ Γ.sz i
  /-- a polynomial bound is a power of the size -/
  power : ∀ n, PBd Γ n → ∃ᵈ e : ℕ, ∀ i, n i ≤ Γ.sz i ^ e
  unary : PolyU Γ Γ.sz
  /-- polynomial bounds are computed, and depend on the numbers only -/
  binary : Γ.Binary (Eq on ps)
  short : PBd Γ fun i => (Γ.inp i).size
  /-- the level `k`, the expression `lv` that gives it, what a run at this level knows, and bounds in `k` alone -/
  found : ∃ᵈ (lv : Par) (x : ℕ), ∃ k, PBd Γ k ∧ (top k input).Le Γ id ∧
    (∀ n, PBd (Γ.allow k) n → PBd (top k input) n) ∧ ∀ i, Spans lv x (ps i) (input i) (k i)

/-- The same if the run `front` comes first, which turns the input into `work`. -/
@[expose] def Found (Γ : Ctx) (ps : Γ.ι → List ℕ) (input : Γ.ι → List Word) : Prop :=
  ∃ᵈ (lv : Par) (x : ℕ) (front : Option Front), ∃ k work, PBd Γ k ∧ (top k work).Le Γ id ∧
    (∀ n, PBd (Γ.allow k) n → PBd (top k work) n) ∧
    ∀ i, Spans lv x (ps i) (work i) (k i) ∧ Handed front x (ps i) (input i) (work i) (k i)

section
variable {ι : Type} (ps : ι → List ℕ) (L : ι → ℕ) (input : ι → List Word) (β : ι → ℕ)

/-- The size `β` in three parts: the first two numbers and the rest. -/
@[expose, reducible] def fedParts : Parts β :=
  ⟨fun i => [min ((ps i).getD 0 0) (β i), min ((ps i).getD 1 0) (β i - (ps i).getD 0 0),
    β i - (ps i).getD 0 0 - (ps i).getD 1 0], fun _ => by simp; omega⟩

/-- The numbers in unary and `L` words of the input are given; bounds are polynomial in the first two and `β`. -/
@[expose, reducible] def fed : Ctx :=
  @Ctx.mk ι (fun i => enc ((List.range 4).map fun j => UnaryNumber.mk ((ps i).getD j 0), inputBits (L i) (input i))) β
    (fedParts ps β)

/-- Only the numbers are given. -/
abbrev numbers : Ctx := fed ps 0 (fun _ => []) fun i => ((List.range 4).map ((ps i).getD · 0)).sum

/-- The numbers and the input are given. -/
abbrev reading : Ctx := fed ps (fun i => (input i).length) input β

variable {ps L input β}

/-- The three parts, if the first two numbers fit into the size. -/
private abbrev Split (ps : ι → List ℕ) (L : ι → ℕ) (input : ι → List Word) (β : ι → ℕ) : Prop :=
  (fed ps L input β).Three (fun i => (ps i).getD 0 0) (fun i => (ps i).getD 1 0)
    fun i => β i - (ps i).getD 0 0 - (ps i).getD 1 0

private theorem split (pair : ∀ i, (ps i).getD 0 0 + (ps i).getD 1 0 ≤ β i) : Split ps L input β := fun i => by
  have := pair i
  rw [show (fed ps L input β).parts.vars i = [min _ _, min _ _, _] from rfl, min_eq_left, min_eq_left] <;> omega

private theorem fed_pars (small : ∀ i, ∀ j < 4, (ps i).getD j 0 ≤ β i) (size : PBd (fed ps L input β) β) :
    Poly (fed ps L input β) fun i => (List.range 4).map fun j => UnaryNumber.mk ((ps i).getD j 0) :=
  ⟨Computes.inp.hd, (((PBd.const 4).mul (size.add (.const 1))).add (.const 1)).of_le fun i =>
    (leafCount_le_mul (k := β i + 1) (List.forall_mem_map.2 fun j hj =>
      (BinaryTree.size_ofUnary _).trans_le (Nat.succ_le_succ (small i j (List.mem_range.1 hj))))).trans (by simp)⟩

private theorem fed_par (parts : Split ps L input β) (small : ∀ i, ∀ j < 4, (ps i).getD j 0 ≤ β i)
    (size : PBd (fed ps L input β) β) (j : ℕ) (hj : j < 4 := by decide) :
    PolyU (fed ps L input β) fun i => (ps i).getD j 0 :=
  have read : PolyU (fed ps L input β) fun i => (ps i).getD j 0 :=
    ((fed_pars small size).list_getD (.const j) (.const (UnaryNumber.mk 0))).congr fun i => by simp [hj]
  have bound : PBd (fed ps L input β) fun i => (ps i).getD j 0 :=
    match j, hj with
    | 0, _ => parts.fst
    | 1, _ => parts.snd
    | j + 2, hj => size.of_le fun i => small i _ hj
  read.resize (((PBd.two_pow 1).succ_mul bound).of_le fun _ =>
    (BinaryTree.size_ofUnary _).trans_le (by dsimp only; omega))

private theorem split_numbers : Split ps 0 (fun _ => []) (numbers ps).sz := split fun _ => by simp [List.range_succ]

theorem numbers_par (j : ℕ) (hj : j < 4 := by decide) : PolyU (numbers ps) fun i => (ps i).getD j 0 :=
  fed_par split_numbers (fun _ _ hj => List.single_le_sum (by simp) _ (List.mem_map_of_mem (List.mem_range.2 hj)))
    .sz j hj

private theorem le_numbers {Γ : Ctx} {φ : Γ.ι → ι}
    (h : Poly Γ fun i => (List.range 4).map fun j => UnaryNumber.mk ((ps (φ i)).getD j 0))
    (bound : ∀ j < 4, PBd Γ fun i => (ps (φ i)).getD j 0) : Γ.Le (numbers ps) φ :=
  split_numbers.le (h.mk (Poly.nil (α := fun _ => Bool))).1 (bound 0 (by decide)) (bound 1 (by decide))
    (((bound 2 (by decide)).add (bound 3 (by decide))).of_le fun _ => by simp [List.range_succ])

private theorem poly_inputBits {Γ : Ctx} {L : Γ.ι → ℕ} {input : Γ.ι → List Word}
    (h : Computes Γ fun i => enc (inputBits (L i) (input i))) (hL : PBd Γ fun i => 64 * L i) :
    Poly Γ fun i => inputBits (L i) (input i) :=
  ⟨h, ((PBd.two_pow 1).succ_mul hL).of_le fun _ => (leafCount_bits_le _).trans (by simp; omega)⟩

/-- The numbers are found once; from them the program `c` computes the number `L` of words that are kept. -/
private theorem poly_fed {Γ : Ctx} {φ : Γ.ι → ι} {R : Γ.ι → ℕ} {c : BinaryTree} {t : ι → ℕ}
    (pars : Poly Γ fun i => (List.range 4).map fun j => UnaryNumber.mk ((ps (φ i)).getD j 0))
    (bound : ∀ j < 4, PBd Γ fun i => (ps (φ i)).getD j 0)
    (length : ∀ i, Eval c ((numbers ps).inp i) (enc (UnaryNumber.mk (L i))) (t i)) (time : PBd Γ fun i => t (φ i))
    (short : PBd Γ fun i => L (φ i)) (words : Poly Γ fun i => inputBits (R i) (input (φ i))) (le : ∀ i, L (φ i) ≤ R i) :
    Poly Γ fun i => ((List.range 4).map fun j => UnaryNumber.mk ((ps (φ i)).getD j 0),
      inputBits (L (φ i)) (input (φ i))) := by
  refine pars.share fun pars => pars.mk ?_
  obtain ⟨_, _, told, start⟩ := (le_numbers pars fun j hj => (bound j hj).weaken).inp
  refine (Poly.list_take_un ((Poly.un_const 64).un_mul ?_) words.weaken).congr fun p => take_inputBits (le p.1) _
  exact ⟨⟨_, _, (told.add time.weaken).add (.const 1), fun p => (start p).comp (length _)⟩, short.weaken.leafCount_un⟩

/-- `roundsAt a` as an expression. -/
private def roundsPar (a : ℕ × ℕ) (e : Par) : Par :=
  ((Par.lit 2).pow (.num a.1)).mul ((e.add (.lit 2)).pow (.num a.2))

private theorem eval_roundsPar (a : ℕ × ℕ) (e : Par) (ρ) : (roundsPar a e).eval ρ = roundsAt a (e.eval ρ) := by
  simp [roundsPar, roundsAt, Par.eval]

private theorem below_roundsPar {a : ℕ × ℕ} {e : Par} {ρ T} (he : e.Below ρ T) (base : e.eval ρ + 2 ≤ T)
    (le : roundsAt a (e.eval ρ) ≤ T) : (roundsPar a e).Below ρ T := by
  have factor : 2 ^ a.1 ≤ T := (Nat.le_mul_of_pos_right _ (by positivity)).trans le
  have power : (e.eval ρ + 2) ^ a.2 ≤ T := (Nat.le_mul_of_pos_left _ a.1.two_pow_pos).trans le
  have degree : a.2 ≤ T := a.2.lt_two_pow_self.le.trans ((Nat.pow_le_pow_left (Nat.le_add_left 2 _) _).trans power)
  have two : 2 ≤ T := le_of_add_le_right base
  exact ⟨⟨two, Par.below_num (a.1.lt_two_pow_self.le.trans factor) two, two_pos, by simpa [Par.eval]⟩,
    ⟨⟨he, two, base⟩, Par.below_num degree two, Nat.succ_pos _, by simpa [Par.eval]⟩,
    (eval_roundsPar a e ρ).trans_le le⟩

/-- The level of `opens`: it is at least a polynomial in the sum of the numbers, and the numbers can be read off it. -/
private def rungPar (a : ℕ × ℕ) : Par :=
  (roundsPar a ((((Par.par 0).add (.par 1)).add (.par 2)).add (.par 3))).join
    (((Par.par 0).join (.par 1)).join ((Par.par 2).join (.par 3)))

/-- Its value on the numbers `l`. -/
private def rung (a : ℕ × ℕ) (l : List ℕ) : ℕ :=
  join (roundsAt a (l.getD 0 0 + l.getD 1 0 + l.getD 2 0 + l.getD 3 0))
    (join (join (l.getD 0 0) (l.getD 1 0)) (join (l.getD 2 0) (l.getD 3 0)))

private theorem eval_rungPar (a : ℕ × ℕ) (l : List ℕ) : (rungPar a).eval (Par.params l) = rung a l := by
  simp [rungPar, rung, eval_roundsPar, Par.eval, Par.params]

private theorem sum_le_rung (a : ℕ × ℕ) (l : List ℕ) :
    l.getD 0 0 + l.getD 1 0 + l.getD 2 0 + l.getD 3 0 ≤ rung a l := by
  have := add_le_join (l.getD 0 0) (l.getD 1 0)
  have := add_le_join (l.getD 2 0) (l.getD 3 0)
  have := add_le_join (join (l.getD 0 0) (l.getD 1 0)) (join (l.getD 2 0) (l.getD 3 0))
  exact le_trans (by omega) (le_join_right ..)

private theorem below_rungPar (a : ℕ × ℕ) (l : List ℕ) : (rungPar a).Below (Par.params l) (rung a l + 2) := by
  have := sum_le_rung a l
  have := add_le_join (join (l.getD 0 0) (l.getD 1 0)) (join (l.getD 2 0) (l.getD 3 0))
  have := add_le_join (roundsAt a (l.getD 0 0 + l.getD 1 0 + l.getD 2 0 + l.getD 3 0))
    (join (join (l.getD 0 0) (l.getD 1 0)) (join (l.getD 2 0) (l.getD 3 0)))
  refine .join (below_roundsPar ?_ ?_ ?_) ((Par.Below.join ?_ ?_ ?_).join (.join ?_ ?_ ?_) ?_) ?_
  all_goals
    simp only [Par.Below, Par.eval, Par.eval_join, eval_roundsPar, Par.params, Fin.val_zero, Fin.val_one, Fin.val_two,
      show ((3 : Fin 4) : ℕ) = 3 from rfl, rung] at *
    omega

/-- The level is at least the square of its polynomial. -/
private theorem sq_le_rung (a : ℕ × ℕ) (l : List ℕ) :
    roundsAt a (l.getD 0 0 + l.getD 1 0 + l.getD 2 0 + l.getD 3 0) ^ 2 ≤ rung a l :=
  (Nat.pow_le_pow_left (Nat.le_add_right ..) 2).trans (Nat.le_add_right ..)

private theorem pbd_rung (a : ℕ × ℕ) : PBd (numbers ps) fun i => rung a (ps i) := by
  have := (numbers_par (ps := ps) 0).bd
  have := (numbers_par (ps := ps) 1).bd
  have := (numbers_par (ps := ps) 2).bd
  have := (numbers_par (ps := ps) 3).bd
  unfold rung join roundsAt
  poly

private theorem top_pars (a : ℕ × ℕ) :
    Poly (top (fun i => rung a (ps i)) input) fun i => (List.range 4).map fun j => UnaryNumber.mk ((ps i).getD j 0) :=
  have h := (un_of_join (top_level (L := fun i => rung a (ps i)) (input := input))).2
  have ⟨h₀, h₁⟩ := un_of_join (un_of_join h).1
  have ⟨h₂, h₃⟩ := un_of_join (un_of_join h).2
  h₀.cons (h₁.cons (h₂.cons (h₃.cons .nil)))

private theorem getD_le (small : ∀ i, ∀ p ∈ ps i, p ≤ β i) (i) (j) (_ : j < 4) : (ps i).getD j 0 ≤ β i :=
  List.getD_of_forall (small i) (Nat.zero_le _) j

/-- The parts of `β` are below roots of the level, if its polynomial exceeds `β` and has a degree of at least four. -/
private theorem roots_rung (parts : Split ps L input β) {a : ℕ × ℕ}
    (degree : 4 ≤ a.2) (i)
    (above : β i + 1 ≤ roundsAt a ((ps i).getD 0 0 + (ps i).getD 1 0 + (ps i).getD 2 0 + (ps i).getD 3 0)) :
    Roots (fun j => if j = 0 then (1, 1) else (if j < 3 then 8 else 2, 2))
      (rung a (ps i) :: (fed ps L input β).parts.vars i) (β i + rung a (ps i)) := by
  set sum := (ps i).getD 0 0 + (ps i).getD 1 0 + (ps i).getD 2 0 + (ps i).getD 3 0
  have root {x e} (h : (x + 1) ^ e ≤ roundsAt a sum) : (x + 1) ^ (e * 2) ≤ β i + rung a (ps i) + 1 :=
    (pow_mul ..).trans_le ((Nat.pow_le_pow_left h 2).trans ((sq_le_rung a _).trans (by omega)))
  have square {x} (h : x ≤ β i) : 0 < 2 ∧ (x + 1) ^ 2 ≤ β i + rung a (ps i) + 1 :=
    ⟨two_pos, root (e := 1) ((pow_one _).trans_le ((Nat.succ_le_succ h).trans above))⟩
  have eighth {x} (h : x ≤ sum) : 0 < 8 ∧ (x + 1) ^ 8 ≤ β i + rung a (ps i) + 1 := ⟨by decide, root (e := 4)
    (((Nat.pow_le_pow_left (by omega) 4).trans (Nat.pow_le_pow_right (by omega) degree)).trans
      (Nat.le_mul_of_pos_left _ a.1.two_pow_pos))⟩
  have total : _ = β i := (fed ps L input β).parts.sum_vars i
  rw [parts i] at total ⊢
  rintro (_ | _ | _ | _ | j)
  · simp only [List.sum_cons, List.sum_nil] at total
    simp only [ite_true, List.drop_zero, List.headD_cons, List.sum_cons, List.sum_nil, pow_one]
    omega
  · exact ⟨eighth ((Nat.le_add_right ..).trans ((Nat.le_add_right ..).trans (Nat.le_add_right ..))), square total.le⟩
  · exact ⟨eighth ((Nat.le_add_left ..).trans ((Nat.le_add_right ..).trans (Nat.le_add_right ..))),
      square ((Nat.le_add_left ..).trans total.le)⟩
  · have rest : β i - (ps i).getD 0 0 - (ps i).getD 1 0 ≤ β i := (Nat.sub_le ..).trans (Nat.sub_le ..)
    exact ⟨square rest, square rest⟩
  · simp [show ¬j + 1 + 1 + 1 + 1 < 3 by omega]

/-- The numbers are at most `β`; from them `β` and a bound `L` for the length of the input are computed. The bounds
`size` for `β` and `near` for the bits that are read are stated in the three parts of `β`; `power` turns such bounds
into powers of `β`. -/
private theorem opens (four : ∀ i, (ps i).length ≤ 4) (small : ∀ i, ∀ p ∈ ps i, p ≤ β i) (two : ∀ i, 2 ≤ β i)
    (parts : Split ps L input β) (le : ∀ i, (input i).length ≤ L i) (hL : PolyU (numbers ps) L)
    (hβ : PolyU (numbers ps) β) (size : PBd (fed ps L input β) β)
    (near : (fed ps L input β).Le (numbers ps) id → PBd (fed ps L input β) fun i => 64 * L i)
    (power : ∀ n, PBd (fed ps L input β) n → ∃ᵈ e : ℕ, ∀ i, n i ≤ β i ^ e) :
    Opens (fed ps L input β) ps input ∧ (fed ps L input β).Le (numbers ps) id ∧
      Poly (fed ps L input β) fun i => inputBits (L i) (input i) := by
  have pars := fed_pars (getD_le small) size
  have par j hj := fed_par parts (getD_le small) size j hj
  have down := le_numbers (φ := id) pars fun j hj => (par j hj).bd
  have bits := poly_inputBits (Γ := fed ps L input β) Computes.inp.tl (near down)
  have unary : PolyU (fed ps L input β) β := (hβ.le down).resize size.leafCount_un
  have first := (par 0 (by decide)).toPoly
  have second := (par 1 (by decide)).toPoly
  have binary : (fed ps L input β).Binary (Eq on ps) :=
    (parts.binary first second ((unary.toPoly.nat_sub first).nat_sub second)).mono fun i i' (same : ps i = ps i') => by
      have size : β i = β i' :=
        congrArg UnaryNumber.n (hβ.indifferent i i' (by simp only [Function.onFun, same, Pi.zero_apply]))
      simp only [Function.onFun, parts i, parts i', same, size]
  obtain ⟨c, t, ht, length⟩ := hL.computes
  obtain ⟨a₀, ha⟩ := (hL.bd.max (hβ.bd.add (.const 1))).exists_roundsAt
  obtain ⟨a₁, ha₁⟩ := ht.exists_roundsAt
  let a := (a₀.1, max (max a₀.2 a₁.2) 4)
  let sum i := (ps i).getD 0 0 + (ps i).getD 1 0 + (ps i).getD 2 0 + (ps i).getD 3 0
  have pow_le i {d} (le : d ≤ a.2) : ((numbers ps).sz i + 2) ^ d ≤ (sum i + 2) ^ a.2 := by
    gcongr
    exacts [by simp, by simp [sum, List.range_succ, add_assoc]]
  have le_rounds i : max (L i) (β i + 1) ≤ roundsAt a (sum i) :=
    (ha i).trans (Nat.mul_le_mul_left _ (pow_le i (le_max_of_le_left (le_max_left ..))))
  have rounds_le i : roundsAt a (sum i) ≤ rung a (ps i) := (Nat.le_add_right ..).trans (add_le_join ..)
  have le_rung i : max (L i) (β i) ≤ rung a (ps i) :=
    ((max_le_max_left _ (β i).le_succ).trans (le_rounds i)).trans (rounds_le i)
  have length_le i : L i ≤ rung a (ps i) := le_of_max_le_left (le_rung i)
  have time_le i : t i ≤ 2 ^ a₁.1 * rung a (ps i) := (ha₁ i).trans (Nat.mul_le_mul_left _
    (((pow_le i (le_max_of_le_left (le_max_right ..))).trans (Nat.le_mul_of_pos_left _ a.1.two_pow_pos)).trans
      (rounds_le i)))
  have roots i := roots_rung parts (a := a) (le_max_right ..) i (le_of_max_le_right (le_rounds i))
  have below {n : ι → ℕ} (h : ∀ i, n i ≤ β i) : PBd (top (fun i => rung a (ps i)) input) n :=
    PBd.sz.of_le fun i => (h i).trans (le_of_max_le_right (le_rung i))
  have read := poly_fed (φ := id) (top_pars (ps := ps) (input := input) a)
    (fun j hj => below fun i => getD_le small i j hj) length
    (((PBd.const_two_pow a₁.1).mul .sz).of_le time_le) (PBd.sz.of_le length_le) top_bits length_le
  have given : (top (fun i => rung a (ps i)) input).Le (fed ps L input β) id :=
    parts.le read.1 (below fun i => getD_le small i 0 (by decide))
      (below fun i => getD_le small i 1 (by decide)) (below fun _ => (Nat.sub_le ..).trans (Nat.sub_le ..))
  exact ⟨⟨two, power, unary, binary, (pars.mk bits).2, rungPar a, 2, _, (pbd_rung a).le down, given,
    fun _ hn => (hn.of_roots (inp := fun _ => .nil) _ roots).via _ ((below fun _ => le_rfl).add .sz),
    fun i => ⟨four i, eval_rungPar .., below_rungPar .., (le i).trans (length_le i),
      fun p hp => le_add_right ((small i p hp).trans (le_of_max_le_right (le_rung i)))⟩⟩, down, bits⟩

/-- The first two numbers are at most half of the size. -/
private theorem Split.size (h : Split ps L input β) (half : ∀ i, 2 * ((ps i).getD 0 0 + (ps i).getD 1 0) ≤ β i) :
    PBd (fed ps L input β) β := ((PBd.two_pow 1).succ_mul h.trd).of_le fun i => by have := half i; omega

/-- Lengths of inputs: as numbers that are computed, or in inequalities. -/
macro "words" " [" l:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (intros; try with_reducible apply And.intro
             all_goals first
               | simp only [List.length_append, RatWord.words, length_toWords_mat, bits, Crypto.wordBits, $l,*]; omega
               | conv =>
                   enter [2]
                   simp only [List.length_append, RatWord.words, length_toWords_mat, bits, Crypto.wordBits, $l,*]
                 poly))

/-- The program is told `m`, `κ` and at most two more numbers; `β` counts the bits of `u`, which holds at least `m²`
entries. -/
theorem opens_more {m κ : ι → ℕ} {more : ι → List ℕ} {u : ι → List Word} (hm : ∀ i, 1 ≤ m i) (hκ : ∀ i, 1 ≤ κ i)
    (few : ∀ i, (more i).length ≤ 2) (below : ∀ i, ∀ p ∈ more i, p ≤ bits (u i))
    (le : ∀ i, κ i * (m i * m i) ≤ (u i).length)
    (hL : PolyU (numbers fun i => m i :: κ i :: more i) fun i => (input i).length)
    (hβ : PolyU (numbers fun i => m i :: κ i :: more i) fun i => bits (u i))
    (near : let Γ := reading (fun i => m i :: κ i :: more i) input fun i => bits (u i)
      PBd Γ Γ.sz → PBd Γ fun i => bits (input i)) :
    let Γ := reading (fun i => m i :: κ i :: more i) input fun i => bits (u i)
    Opens Γ (fun i => m i :: κ i :: more i) input ∧ Γ.Le (numbers fun i => m i :: κ i :: more i) id ∧ Reads Γ input :=
  have big i : m i ≤ (u i).length ∧ κ i ≤ (u i).length :=
    ⟨by nlinarith [le i, Nat.mul_le_mul (hκ i) (m i).le_mul_self],
      (Nat.le_mul_of_pos_right _ (Nat.mul_pos (hm i) (hm i))).trans (le i)⟩
  have small i : ∀ p ∈ m i :: κ i :: more i, p ≤ bits (u i) := by
    have := big i
    refine List.forall_mem_cons.2 ⟨?_, List.forall_mem_cons.2 ⟨?_, below i⟩⟩ <;> words []
  have floor i : 2 ^ 6 ≤ bits (u i) := by
    have := big i
    have := hm i
    words []
  have half i : 2 * (m i + κ i) ≤ bits (u i) := by have := big i; words []
  have square i : 2 ^ 3 * ((m i + 1) ^ 2 * (κ i + 1)) ≤ bits (u i) :=
    calc _ ≤ 2 ^ 3 * ((2 * m i) ^ 2 * (2 * κ i)) := by have := hm i; have := hκ i; gcongr <;> omega
      _ = 64 * (κ i * (m i * m i)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left 64 (le i)
  have parts : Split (fun i => m i :: κ i :: more i) _ input fun i => bits (u i) :=
    split fun i => le_trans (by simp; omega) (half i)
  opens (fun i => Nat.add_le_add_right (few i) 2) small (fun i => le_trans (by decide) (floor i)) parts
    (fun _ => le_rfl) hL hβ (size := parts.size half) (near := fun _ => near (parts.size half))
    (power := fun _ => parts.exists_le_pow _ _ (by decide) floor square
      (fun i => by have := half i; have := hm i; simp; omega) fun i => by have := half i; simp; omega)

/-- The program is told `m` and `κ` only. -/
theorem opens_pair {m κ : ι → ℕ} (input : ι → List Word) (hm : ∀ i, 1 ≤ m i) (hκ : ∀ i, 1 ≤ κ i)
    (u : ι → List Word := input) (le : ∀ i, κ i * (m i * m i) ≤ (u i).length := by words [])
    (len : PolyU (numbers fun i => [m i, κ i]) m → PolyU (numbers fun i => [m i, κ i]) κ →
      PolyU (numbers fun i => [m i, κ i]) (fun i => (input i).length) ∧
      PolyU (numbers fun i => [m i, κ i]) fun i => bits (u i) := by words [])
    (near : let Γ := reading (fun i => [m i, κ i]) input fun i => bits (u i)
      PBd Γ Γ.sz → PBd Γ fun i => bits (input i) := by exact id) :
    let Γ := reading (fun i => [m i, κ i]) input fun i => bits (u i)
    Opens Γ (fun i => [m i, κ i]) input ∧ PolyU Γ m ∧ PolyU Γ κ ∧ Reads Γ input :=
  have ⟨hL, hβ⟩ := len (numbers_par 0) (numbers_par 1)
  have ⟨o, down, h⟩ := opens_more (more := fun _ => []) hm hκ (by simp) (by simp) le hL hβ near
  ⟨o, (numbers_par 0).le down, (numbers_par 1).le down, h⟩

/-- The numbers are at most the length of the input, which is computed from them. -/
theorem opens_input (four : ∀ i, (ps i).length ≤ 4) (pos : ∀ i, 1 ≤ (input i).length)
    (small : ∀ i, ∀ p ∈ ps i, p ≤ (input i).length) (len : PolyU (numbers ps) fun i => (input i).length) :
    let Γ := reading ps input fun i => bits (input i)
    Opens Γ ps input ∧ Γ.Le (numbers ps) id ∧ Reads Γ input :=
  have floor i : 2 ^ 6 ≤ bits (input i) := Nat.mul_le_mul_left 64 (pos i)
  have half i : 2 * ((ps i).getD 0 0 + (ps i).getD 1 0) ≤ bits (input i) := by
    have := getD_le small i 0 (by decide)
    have := getD_le small i 1 (by decide)
    words []
  have parts : Split ps _ input fun i => bits (input i) := split fun i => le_trans (by omega) (half i)
  opens four (fun i p hp => (small i p hp).trans (Nat.le_mul_of_pos_left _ (by decide)))
    (fun i => le_trans (by decide) (floor i)) parts (fun _ => le_rfl) len ((Poly.un_const 64).un_mul len)
    (size := parts.size half) (near := fun _ => parts.size half)
    (power := fun _ hn => hn.exists_le_pow_of_large (by decide) floor)

end

/-- A number between `M` and `S`, up to polynomial factors, is computed; it is one number in situations that are the
`same`. -/
@[expose] def Gauge (Γ : Ctx) (M S : Γ.ι → ℝ) (same : Γ.ι → Γ.ι → Prop := ⊥) : Prop :=
  ∃ n p : Γ.ι → ℕ, (Poly Γ n ∧ Indifferent same n) ∧ PBd Γ p ∧ ∀ i, M i ≤ p i * n i ∧ n i + 1 ≤ p i * S i

namespace Gauge

variable {Γ : Ctx} {M M' S S' : Γ.ι → ℝ} {n p : Γ.ι → ℕ} {same : Γ.ι → Γ.ι → Prop}

theorem of_poly (hn : Poly Γ n) (same : Γ.ι → Γ.ι → Prop := ⊥) (blind : Indifferent same n := by nofun) :
    Gauge Γ (fun i => n i + 1) (fun i => n i + 1) same :=
  ⟨_, _, ⟨hn.nat_succ, blind.comp (· + 1)⟩, .const 2, fun i => by
    have := (n i).cast_nonneg (α := ℝ); push_cast; constructor <;> linarith⟩

theorem apart {same' : Γ.ι → Γ.ι → Prop} (h : Gauge Γ M S same) (le : ∀ i i', same' i i' → same i i' := by nofun) :
    Gauge Γ M S same' :=
  have ⟨n, p, ⟨hn, blind⟩, rest⟩ := h
  ⟨n, p, ⟨hn, blind.mono le⟩, rest⟩

theorem pos (h : Gauge Γ M S same) (i) : 0 < S i :=
  have ⟨n, _, _, _, le⟩ := h
  pos_of_mul_pos_right ((n i).cast_add_one_pos.trans_le (le i).2) (Nat.cast_nonneg _)

theorem absorb (h : Gauge Γ M S same) (hp : PBd Γ p) (hM : ∀ i, M' i ≤ p i * M i) (hS : ∀ i, S i ≤ p i * S' i) :
    Gauge Γ M' S' same :=
  have ⟨n, q, hn, hq, le⟩ := h
  ⟨n, _, hn, hp.mul hq, fun i => by
    rw [Nat.cast_mul]
    exact ⟨(hM i).trans (by rw [mul_assoc]; gcongr; exact (le i).1),
      (le i).2.trans (by rw [mul_comm (p i : ℝ), mul_assoc]; gcongr; exact hS i)⟩⟩

theorem mono (h : Gauge Γ M S same) (hM : ∀ i, M' i ≤ M i) (hS : ∀ i, S i ≤ S' i) : Gauge Γ M' S' same :=
  h.absorb (.const 1) (by simpa) (by simpa)

theorem of_le (hn : Poly Γ n) (hp : PBd Γ p) (one : ∀ i, 1 ≤ p i * S i) (le : ∀ i, n i ≤ p i * S i)
    (same : Γ.ι → Γ.ι → Prop := ⊥) (blind : Indifferent same n := by nofun) : Gauge Γ (fun i => n i + 1) S same :=
  ((of_poly hn same blind).absorb ((PBd.const 2).mul (hp.add (.const 1)))
    (fun i => le_mul_of_one_le_left (by positivity) (mod_cast by omega))) fun i => by
      have pos : 0 ≤ S i := (pos_of_mul_pos_right (one_pos.trans_le (one i)) (Nat.cast_nonneg _)).le
      push_cast
      linarith [one i, le i]

theorem one (same : Γ.ι → Γ.ι → Prop := ⊥) : Gauge Γ (fun _ => 1) (fun _ => 1) same :=
  (of_poly (.const 0) same fun _ _ _ => rfl).mono (by simp) (by simp)

theorem add (h : Gauge Γ M S same) (h' : Gauge Γ M' S' same) :
    Gauge Γ (fun i => M i + M' i) (fun i => S i + S' i) same := by
  obtain ⟨n, p, hn, hp, le⟩ := id h
  obtain ⟨n', p', hn', hp', le'⟩ := id h'
  refine ⟨_, _, ⟨hn.1.nat_add hn'.1, (hn.2.mk hn'.2).comp fun x => x.1 + x.2⟩, hp.add hp', fun i => ?_⟩
  have := h.pos i
  have := h'.pos i
  have left : (p i : ℝ) ≤ (p i + p' i : ℕ) := mod_cast Nat.le_add_right ..
  have right : (p' i : ℝ) ≤ (p i + p' i : ℕ) := mod_cast Nat.le_add_left ..
  rw [Nat.cast_add (n i), mul_add, mul_add]
  exact ⟨add_le_add ((le i).1.trans (by gcongr)) ((le' i).1.trans (by gcongr)),
    le_trans (by linarith) (add_le_add ((le i).2.trans (by gcongr)) ((le' i).2.trans (by gcongr)))⟩

end Gauge

/-- The probabilities `p` are those of the words that spell `w a`, where `a` has the distribution `μ`. -/
@[expose]
def RendersLaw {α : Type} {k r c : ℕ} (μ : PMF α) (w : α → Matrix (Fin r) (Fin c) ℤ)
    (p : (MatrixInMemory k r c → Prop) → ℝ) :
    Prop :=
  ∀ good : Matrix (Fin r) (Fin c) ℤ → Prop, p (fun y => good y.mat) = μ.prob {a | good (w a)}

namespace RendersLaw

variable {α : Type} {k r c : ℕ} {μ : PMF α} {w : α → Matrix (Fin r) (Fin c) ℤ} {p : (MatrixInMemory k r c → Prop) → ℝ}
  (h : RendersLaw μ w p) {G : MatrixInMemory k r c → Prop}
include h

private theorem eq : p G = μ.prob {a | ∀ y, y.mat = w a → G y} := by
  simpa only [mat_injective.eq_iff, forall_eq] using h fun A => ∀ y, y.mat = A → G y

theorem pr_le {A : Set α} (hG : ∀ a ∈ A, a ∈ μ.support → ∀ y, y.mat = w a → G y) : μ.prob A ≤ p G := by
  rw [h.eq, PMF.prob, ← μ.toOuterMeasure_apply_inter_support]
  exact μ.pr_mono fun a ha => hG a ha.1 ha.2

theorem eq_one (hG : ∀ a ∈ μ.support, ∀ y, y.mat = w a → G y) : p G = 1 :=
  (h.eq.trans_le (μ.pr_le_one _)).antisymm (μ.pr_univ.ge.trans (h.pr_le fun a _ => hG a))

end RendersLaw

/-- The probabilities `p` are those of the words that spell `w a` for the outputs `a` of `t`. -/
structure Renders {α : Type} {k r c : ℕ} (t : Alg runSig α) (w : α → Matrix (Fin r) (Fin c) ℤ)
    (p : (MatrixInMemory k r c → Prop) → ℝ) : Prop where
  nonneg : ∀ G, 0 ≤ p G
  add_le : ∀ G, p G + p (¬G ·) ≤ 1
  le : ∀ G, 1 - (t.prob runLaws fun a => ¬∀ y, y.mat = w a → G y) ≤ .ofReal (p G)

namespace Renders

variable {α : Type} {k r c : ℕ} {t : Alg runSig α} {w : α → Matrix (Fin r) (Fin c) ℤ}
  {p : (MatrixInMemory k r c → Prop) → ℝ} (h : Renders t w p) {G : MatrixInMemory k r c → Prop}
include h

theorem sub_le {bad : α → Prop} {ε : ℝ} (h₀ : 0 ≤ ε) (prob : t.prob runLaws bad ≤ .ofReal ε)
    (hG : ∀ a y, t.Out runLaws.ans a → ¬bad a → y.mat = w a → G y) : 1 - ε ≤ p G := by
  have := (tsub_le_tsub_left ((prob_mono fun a o n => by_contra fun g => n fun y => hG a y o g).trans prob) 1).trans
    (h.le G)
  rwa [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ h₀, ENNReal.ofReal_le_ofReal_iff (h.nonneg _)] at this

theorem eq_one (hG : ∀ a y, t.Out runLaws.ans a → y.mat = w a → G y) : p G = 1 :=
  ((le_add_of_nonneg_right (h.nonneg _)).trans (h.add_le G)).antisymm ((sub_zero _).ge.trans
    (h.sub_le (bad := fun _ => False) le_rfl (by simp [prob_eq_zero fun _ _ => id]) fun a y o _ => hG a y o))

theorem law {μ : PMF α} (law : t.OutLaw μ) : RendersLaw μ w p := by
  have key (g : _ → Prop) : μ.prob {a | g (w a)} ≤ p fun y => g y.mat := by
    refine le_of_eq_of_le (by rw [μ.pr_compl, sub_sub_cancel]) (h.sub_le (bad := fun a => ¬g (w a))
      (μ.pr_nonneg {a | g (w a)}ᶜ) ?_ fun a y _ n e => e ▸ not_not.1 n)
    rw [law.prob, PMF.prob, ENNReal.ofReal_toReal (μ.toOuterMeasure_ne_top _)]
    rfl
  intro good
  have total : _ + μ.prob {a | ¬good (w a)} = _ := μ.pr_add_pr_compl {a | good (w a)}
  linarith [key good, key (¬good ·), h.add_le fun y => good y.mat]

end Renders

/-- The words spell `w a` for answers `a` of at most `k` bits that keep the promise of the task. -/
structure Keeps {X : Interface} [InterfaceCode X] (T : Task X) (q : X.Query) {k r c : ℕ}
    (w : X.Answer q → Matrix (Fin r) (Fin c) ℤ)
    (p : (MatrixInMemory k r c → Prop) → ℝ) : Prop where
  sure : ∀ {G}, (∀ a y, T.Ok q a → leafCount a ≤ k → y.mat = w a → G y) → p G = 1
  good : ∀ {G}, (∀ a y, T.Ok q a → T.Good q a → leafCount a ≤ k → y.mat = w a → G y) → 1 - (T.eps q : ℝ) ≤ p G

/-- The algorithm `t`, and then its output as a matrix. -/
@[expose] def shown {α : Type} {r c : ℕ} (t : Alg runSig α) (w : α → Matrix (Fin r) (Fin c) ℤ) :
    Alg runSig (Matrix (Fin r) (Fin c) ℤ) :=
  t.bind fun a => .pure (w a)

theorem renders {P ps N input} {α : Type} {k r c : ℕ} {t : Alg runSig α} {w : α → Matrix (Fin r) (Fin c) ℤ}
    {l : α → List Bool} (e : t.Sure runLaws.ans fun a => MatrixInMemory.mat (κ := k) (word _ (l a)) = w a)
    (h : ∀ G : MatrixInMemory k r c → Prop, 1 - (t.prob runLaws fun a => ¬G (word _ (l a))) ≤
      .ofReal (outputWeight P ps N input G)) : Renders (k := k) t w (outputWeight P ps N input) :=
  ⟨outputWeight_nonneg, outputWeight_add_not_le, fun G =>
    (tsub_le_tsub_left (prob_mono fun a o n g => n (g _ (e a o))) 1).trans (h G)⟩

section
variable {ι : Type} {ps : ι → List ℕ} {key : ι → BinaryTree} {S : Interface} {R : ∀ q, Set (InputTrial (S.Answer q))}
  {t : ∀ q, Alg runSig (S.Answer q)} {kind : S.Query → ℕ} (answers : AnswersOn R t kind)
include answers

/-- The circuits of the kind `n` are run at the level `Λ n i`. The calls are answered by runs of circuits in `R`, by
plans that depend on the numbers `ps i` and on `key i` only if this holds of the levels. -/
theorem exists_books_by_kind {Λ : ℕ → ι → Set ℕ} (levels : ∀ n, Levels (Eq on fun i => (ps i, key i)) (Λ n)) :
    ∃ (books : Books) (m : _) (read : _), ∀ i (level : Set ℕ), ∃ B, Sees B level ∧ ∀ {α : Type} {u : Alg S α},
      (u.Asks ⊤ fun q => level ⊆ Λ (kind q) i) → ∀ {l o}, (u.subst t).Shown (display B) l o →
        u.Shown (.onInputs R (m := m) read ((books (ps i) (key i)).1 ∘ kind)) l o := by
  obtain ⟨τ, m, read, shown⟩ := answers.shown
  let book i : Book := ⟨fun n s => (planOf · (τ n s)) '' Λ n i, fun n _ => ((levels n).2 i).image _⟩
  have : Nonempty Book := ⟨⟨fun _ _ => ∅, fun _ _ => Set.subsingleton_empty⟩⟩
  have same : Indifferent (Eq on fun i => (ps i, key i)) book :=
    fun i i' e => Subtype.ext (funext fun n => by simp only [book, (levels n).1 i i' e])
  obtain ⟨books, found⟩ := same.exists_comp
  refine ⟨books.curry, m, read, fun i level => ⟨_, sees_planned level, fun asks => shown (asks.mono fun q mem s => ?_)⟩⟩
  have listed : _ ⊆ (book i).1 (kind q) s := Set.image_mono mem
  rwa [found i] at listed

/-- All circuits are run at one level. For `Spells`, `spells` is `writtenAs k w`. -/
theorem exists_books {Λ : ι → Set ℕ} (levels : Levels (Eq on fun i => (ps i, key i)) Λ) :
    ∃ books : Books, ∀ i {P input} {m : ℕ} {α : Type} {u : Alg S α} {spells : BitVec m → α → Prop},
      (∀ B, Sees B (Λ i) → Executes .empty ⊤ (ps i) input P ((u.subst t).Shown (display B)) spells) →
        RunsOnInputs P (ps i) input R u spells (books (ps i) (key i)).1 kind := by
  obtain ⟨books, _, _, found⟩ := exists_books_by_kind answers fun _ => levels
  refine ⟨books, fun i _ _ _ _ _ _ h => ?_⟩
  obtain ⟨B, sees, shown⟩ := found i (Λ i)
  exact ⟨_, _, (h B sees).mono fun _ a _ run result =>
    ⟨a, Behavior.to_loose (shown (fun _ _ => subset_rfl) run), result⟩⟩

end

theorem abs_lt_of_leafCount_le {z : ℤ} {n : ℕ} (h : leafCount z ≤ n) : |z| < 2 ^ n :=
  (abs_lt_two_pow_leafCount z).trans_le (pow_le_pow_right₀ one_le_two h)

/-- An object `a` is written as the matrix `w e i a`, where `e` will fix the width of an entry; the entries are
short. -/
structure Printable (Γ : Ctx) {α : Γ.ι → Type} [∀ i, Enc (α i)] (P : ∀ i, α i → Prop) {r c : ℕ → Γ.ι → ℕ}
    (w : ∀ e i, α i → Matrix (Fin (r e i)) (Fin (c e i)) ℤ) : Prop where
  rows : ∀ e, PolyU Γ (r e)
  cols : ∀ e, PolyU Γ (c e)
  poly : ∀ e, Poly (Γ.ext α P) fun p => w e p.1 p.2.1
  short : ∃ z, PBd (Γ.ext α P) z ∧ ∀ e p j l, |w e p.1 p.2.1 j l| < 2 ^ z p

section
variable {Γ : Ctx} {α : Γ.ι → Type} [∀ i, Enc (α i)] {P P' : ∀ i, α i → Prop}

theorem Printable.fixed {r c : Γ.ι → ℕ} {w : ∀ i, α i → Matrix (Fin (r i)) (Fin (c i)) ℤ} (hr : PolyU Γ r)
    (hc : PolyU Γ c) (hw : Poly (Γ.ext α P) fun p => w p.1 p.2.1) : Printable Γ P fun _ => w :=
  ⟨fun _ => hr, fun _ => hc, fun _ => hw, _, hw.leafCount, fun _ _ _ _ =>
    abs_lt_of_leafCount_le (leafCount_entry_le ..)⟩

theorem Printable.mono {r c : ℕ → Γ.ι → ℕ} {w : ∀ e i, α i → Matrix (Fin (r e i)) (Fin (c e i)) ℤ} (h : Printable Γ P w)
    (le : ∀ i a, P' i a → P i a) : Printable Γ P' w :=
  have l : (Γ.ext α P').Le (Γ.ext α P) fun p => ⟨p.1, p.2.1, le _ _ p.2.2⟩ :=
    Ctx.Le.refl.ext.cut .var fun p => le _ _ p.2.2
  have ⟨_, hz, short⟩ := h.short
  ⟨h.rows, h.cols, fun e => (h.poly e).le l, _, hz.le l, fun e p => short e ⟨p.1, p.2.1, le _ _ p.2.2⟩⟩

end

theorem fit_of_abs_lt {k n r c : ℕ} {A : Matrix (Fin r) (Fin c) ℤ} (pos : 1 ≤ k) (le : n ≤ k)
    (h : ∀ i j, |A i j| < 2 ^ n) :
    Fit k A := fun i j => (h i j).trans_le (pow_le_pow_right₀ one_le_two (by omega))

/-- The number `β` is at least the size, and polynomial bounds are powers of it. -/
structure Above (Γ : Ctx) (β : Γ.ι → ℕ) : Prop where
  sz_le : ∀ i, Γ.sz i ≤ β i
  power : ∀ n, PBd Γ n → ∃ᵈ C : ℕ, ∀ i, n i ≤ β i ^ C

/-- One program carries out `t i`; it makes `E poly` calls and rounds on average, and its circuits have size at most `M
poly` and space at most `W poly`. -/
structure _root_.QL.TimedMany (Γ : Ctx) {β : Γ.ι → Type} [∀ i, Enc (β i)] (t : ∀ i, Alg runSig (β i)) (E : Γ.ι → ℕ)
    (M W : Γ.ι → ℝ) : Prop where
  feas : Feas Γ (fun _ => runLaws.ans) t
  events : Γ.Bdd fun i p => (t i).events runLaws ≤ (p * E i : ℕ)
  fits : ∃ B, PBd Γ B ∧ Γ.Bdd fun i p => (t i).Asks runLaws.ans (Stream.Under (B i) p (M i) (W i))

theorem _root_.QL.Timed.many {Γ : Ctx} {β : Γ.ι → Type} [∀ i, Enc (β i)] {t : ∀ i, Alg runSig (β i)} {M W}
    (h : Timed Γ runLaws t M W) : TimedMany Γ t 1 M W := ⟨h.feas, by simpa using h.events, h.fits⟩

theorem _root_.QL.TimedMany.map {Γ : Ctx} {β γ : Γ.ι → Type} [∀ i, Enc (β i)] [∀ i, Enc (γ i)]
    {t : ∀ i, Alg runSig (β i)} {E M W}
    (h : TimedMany Γ t E M W) {f : ∀ i, β i → γ i}
    (hf : Poly (Γ.ext β fun i => (t i).Out runLaws.ans) fun p => f p.1 p.2.1) :
    TimedMany Γ (fun i => (t i).bind fun a => .pure (f i a)) E M W :=
  ⟨h.feas.bind (.pure hf), h.events,
    h.fits.imp fun _ => .imp_right (·.imp fun _ _ under => under.bind fun _ _ => .pure)⟩

theorem _root_.QL.TimedMany.le {Γ Δ : Ctx} {φ} {β : Γ.ι → Type} [∀ i, Enc (β i)] {t : ∀ i, Alg runSig (β i)} {E M W}
    (h : TimedMany Γ t E M W) (l : Δ.Le Γ φ) :
    TimedMany Δ (fun j => t (φ j)) (fun j => E (φ j)) (fun j => M (φ j)) fun j => W (φ j) :=
  have ⟨_, hp, events⟩ := h.events
  have ⟨_, hB, _, hq, under⟩ := h.fits
  ⟨h.feas.le l, ⟨_, hp.le l, fun _ => events _⟩, _, hB.le l, _, hq.le l, fun _ => under _⟩

namespace Opens

theorem add_le {n w β d : ℕ} {S S' : ℝ} (two : 2 ≤ β) (hn : n + 1 ≤ S * β ^ d) (hw : w + 1 ≤ S' * β ^ d) (le : S' ≤ S) :
    (n + w + 1 : ℕ) ≤ S * β ^ (d + 1) ∧ (w + 1 : ℕ) ≤ S' * β ^ (d + 1) := by logs

variable {Γ : Ctx} {ps : Γ.ι → List ℕ} {input : Γ.ι → List Word} (o : Opens Γ ps input)
  {M W S S' : Γ.ι → ℝ} {α : Γ.ι → Type} [∀ i, Enc (α i)]
include o

/-- No run comes first. -/
theorem plain : Found Γ ps input :=
  have ⟨lv, x, k, hk, up, first, spans⟩ := o.found
  ⟨lv, x, none, k, input, hk, up, first, fun i => ⟨spans i, .none⟩⟩

/-- The run at the level `k` keeps `k` and the sizes of `Γ` apart; its bounds are bounds in `Γ`. -/
theorem scaled {k work same} (told : Indifferent same ps) (hk : PBd Γ k) (up : (top k work).Le Γ id)
    (first : ∀ n, PBd (Γ.allow k) n → PBd (top k work) n) : Scaled k work (Γ.allow k).sz same ∧
    (sized k work (Γ.allow k).sz).Le Γ id ∧ ∀ {p}, PBd (sized k work (Γ.allow k).sz) p → PBd Γ p :=
  have level : PBd (sized k work (Γ.allow k).sz) k := .allowed Γ k
  have le : (sized k work (Γ.allow k).sz).Le Γ id :=
    { inp := up.inp.le (.of_sz .inp level)
      bounds := ⟨_, fun _ => Pol.Bounds.self.shift⟩ }
  have back {p} (hp : PBd (sized k work (Γ.allow k).sz) p) : PBd Γ p := hp.along (Ctx.Le.refl.allow k hk).bounds
  have scaled : Scaled k work (Γ.allow k).sz same :=
    { level := level
      first := first
      binary n hn := (o.binary.mono told n (back hn)).imp fun _ hm => ⟨hm.1.le le, hm.2.1.le le, hm.2.2⟩ }
  ⟨scaled, le, back⟩

/-- The level at which the input is read. -/
theorem level (same : Γ.ι → Γ.ι → Prop := ⊥) (told : Indifferent same ps := by nofun) :
    ∃ᵈ (lv : Par) (x : ℕ), ∃ k, Scaled k input (Γ.allow k).sz same ∧
    (sized k input (Γ.allow k).sz).Le Γ id ∧ (∀ {p}, PBd (sized k input (Γ.allow k).sz) p → PBd Γ p) ∧
      ∀ i, Spans lv x (ps i) (input i) (k i) :=
  have ⟨lv, x, k, hk, up, first, spans⟩ := o.found
  have ⟨scaled, le, back⟩ := o.scaled told hk up first
  ⟨lv, x, k, scaled, le, back, spans⟩

theorem un_pow (e : ℕ) : PolyU Γ fun i => Γ.sz i ^ e := o.unary.un_pow e

theorem one_le_pow (e : ℕ) (i) : 1 ≤ Γ.sz i ^ e := Nat.pow_pos (two_pos.trans_le (o.two i))

theorem exists_pow {n : Γ.ι → ℕ} (h : PBd Γ n) : ∃ᵈ e₀ : ℕ, ∀ e ≥ e₀, ∀ i, n i ≤ Γ.sz i ^ e :=
  have ⟨e₀, h⟩ := o.power n h
  ⟨e₀, fun _ he i => (h i).trans (Nat.pow_le_pow_right (two_pos.trans_le (o.two i)) he)⟩

theorem exists_fit {r c : Γ.ι → ℕ} {P : ∀ i, Matrix (Fin (r i)) (Fin (c i)) ℤ → Prop} (h : Small Γ _ P) :
    ∃ᵈ e₀ : ℕ, ∀ e ≥ e₀, ∀ i A, P i A → Fit (Γ.sz i ^ e) A :=
  have ⟨_, hz, small⟩ := h
  have ⟨e₀, h⟩ := o.exists_pow hz
  ⟨e₀, fun e he i A hA => fit_of_abs_lt (o.one_le_pow e i) (h e he i) fun j k =>
    abs_lt_of_leafCount_le ((leafCount_entry_le A j k).trans (small i A hA))⟩

/-- From some exponent on, the objects are short and their matrices fit. -/
theorem exists_prints {P : ∀ i, α i → Prop} {r c : ℕ → Γ.ι → ℕ} {w : ∀ e i, α i → Matrix (Fin (r e i)) (Fin (c e i)) ℤ}
    (h : Printable Γ P w) (small : Small Γ α P) :
    ∃ᵈ e₀ : ℕ, ∀ e ≥ e₀, ∀ i a, P i a → leafCount a ≤ Γ.sz i ^ e ∧ Fit (Γ.sz i ^ e) (w e i a) := by
  obtain ⟨z, hz, short⟩ := h.short
  obtain ⟨_, hz, le⟩ := (hz.add Poly.var.leafCount).of_ext small
  obtain ⟨e₀, he⟩ := o.exists_pow hz
  refine ⟨e₀, fun e h₀ i a ha => ?_⟩
  have sum := (le i a ha).trans (he e h₀ i)
  exact ⟨(Nat.le_add_left ..).trans sum, fit_of_abs_lt (o.one_le_pow e i) ((Nat.le_add_right ..).trans sum)
    (short e ⟨i, a, ha⟩)⟩

theorem exists_mul_le {same} (h : Gauge Γ M S same) {p : Γ.ι → ℕ} (hp : PBd Γ p) :
    ∃ᵈ C : ℕ, ∀ C' ≥ C, ∀ i, M i * p i ≤ S i * Γ.sz i ^ C' := by
  obtain ⟨n, q, -, hq, le⟩ := id h
  obtain ⟨C, hC⟩ := o.exists_pow ((hq.mul hq).mul hp)
  exact ⟨C, fun C' h' i => by logs [h.pos i, (le i).1, (le i).2, hC C' h' i, (n i : ℝ) ≤ q i * S i]⟩

/-- The circuits are bounded by numbers that the program computes. -/
theorem exists_fits {same} (hM : Gauge Γ M S same) (hW : Gauge Γ W S' same) {B : Γ.ι → ℕ} (hB : PBd Γ B)
    (told : Indifferent same ps := by nofun) :
    ∃ n w : Γ.ι → ℕ, Poly Γ n ∧ Poly Γ w ∧ Indifferent same (fun i => (n i, w i)) ∧ ∃ᵈ d : ℕ,
      (∀ i, n i + 1 ≤ S i * Γ.sz i ^ d) ∧ (∀ i, w i + 1 ≤ S' i * Γ.sz i ^ d) ∧
      ∀ i (D : ℕ) (J : Stream), J.Under D (B i) (M i) (W i) → J.Fits D (n i) (w i) := by
  have number {M S} (h : Gauge Γ M S same) : ∃ n : Γ.ι → ℕ, Poly Γ n ∧ Indifferent same n ∧ ∃ᵈ d₀ : ℕ,
      (∀ d ≥ d₀, ∀ i, n i + 1 ≤ S i * Γ.sz i ^ d) ∧ ∀ i (a : ℕ), a ≤ B i * max (M i) 0 → a ≤ n i := by
    obtain ⟨n, p, ⟨hn, blind⟩, hp, le⟩ := id h
    obtain ⟨j, hj, power, lt, blind'⟩ := (o.binary.mono told).exists_exponent (hB.mul hp)
    obtain ⟨d, hd⟩ := o.exists_pow (power.mul hp)
    refine ⟨_, ((Poly.const 2).nat_pow hj).nat_mul hn, (blind'.mk blind).comp fun x => 2 ^ x.1 * x.2, d,
      fun d' h' i => ?_, fun i a ha => ?_⟩
    · logs [(le i).2, h.pos i, hd d' h' i, ((2 ^ j i * n i : ℕ) + 1 : ℝ) ≤ 2 ^ j i * (n i + 1)]
    · refine le_trans ?_ (Nat.mul_le_mul_right _ (lt i).le)
      rw [mul_assoc]
      exact_mod_cast ha.trans (mul_le_mul_of_nonneg_left (max_le (le i).1 (by positivity)) (B i).cast_nonneg)
  obtain ⟨n, hn, blind, d, few, acts⟩ := number hM
  obtain ⟨w, hw, blind', e, narrow, cells⟩ := number hW
  exact ⟨n, w, hn, hw, blind.mk blind', max d e, few _ (le_max_left d e), narrow _ (le_max_right d e),
    fun i _ _ ⟨_, _, ha, hb, hJ⟩ => hJ.mono le_rfl (acts i _ ha) (cells i _ hb)⟩

theorem above : Above Γ Γ.sz := ⟨fun _ => le_rfl, o.power⟩

/-- A polynomial is absorbed in the exponent. -/
theorem exists_time {p : Γ.ι → ℕ} (hp : PBd Γ p) :
    ∃ᵈ C : ℕ, ∀ i {n d e : ℕ} {S : ℝ}, n ≤ S * Γ.sz i ^ d → C + d ≤ e → ((p i * n : ℕ) : ℝ) ≤ S * Γ.sz i ^ e := by
  obtain ⟨C, hC⟩ := o.power p hp
  refine ⟨C, fun i n d e S hn he => ?_⟩
  have two : (2 : ℝ) ≤ Γ.sz i := mod_cast o.two i
  have hS : 0 ≤ S := nonneg_of_mul_nonneg_left (n.cast_nonneg.trans hn) (by positivity)
  calc ((p i * n : ℕ) : ℝ) ≤ Γ.sz i ^ C * (S * Γ.sz i ^ d) := by
        rw [Nat.cast_mul]
        exact mul_le_mul (mod_cast hC i) hn n.cast_nonneg (by positivity)
    _ = S * Γ.sz i ^ (C + d) := by ring
    _ ≤ _ := by gcongr; linarith

/-- One program for an algorithm that makes polynomially many calls in every execution.
Its main run has one level `Λ` in situations that are the `same`. -/
theorem within {same} (told : Indifferent same ps) (hM : Gauge Γ M S same) (hW : Gauge Γ W S' same)
    (le : ∀ i, S' i ≤ S i) {r c k : Γ.ι → ℕ} {t : ∀ i, Alg runSig (Matrix (Fin (r i)) (Fin (c i)) ℤ)} (hk : PolyU Γ k)
    (pos : ∀ i, 1 ≤ k i) (hr : PBd Γ r) (hc : PBd Γ c) (h : Timed Γ runAll t M W)
    (fit : ∀ i, (t i).Sure runLaws.ans (Fit (k i))) :
    ∃ᵈ (P : Source) (C : ℕ), ∃ Λ : Γ.ι → ℕ, Indifferent same Λ ∧ ∀ i,
      Writes P (ps i) (input i) (k i) (t i) {Λ i} ∧ ∀ C' ≥ C,
        Within P.prog (ps i) (input i) (S i * Γ.sz i ^ C') (S' i * Γ.sz i ^ C') (Renders (k := k i) (t i) id) := by
  have h := h.map (f := fun i A => rowsBits (k i) (List.ofFn A)) (.rowsBits hk.weaken (.ofFn_fun .var))
  obtain ⟨E, hE, events⟩ := h.events
  obtain ⟨B, hB, _, factor, under⟩ := h.fits
  obtain ⟨n, w, hn, hw, sizes, d, acts, cells, fits⟩ := o.exists_fits hM hW factor told
  obtain ⟨lv, x, L, s, l, back, spans⟩ := o.level same told
  obtain ⟨code, _, hK, sim⟩ := (h.feas.le l).sim
  obtain ⟨P, p, hp, Λ, hΛ, made⟩ := exists_long_poly spans (fun _ => .none) s ((hn.mk hw).le l) code hK (hE.le l)
    (hB.le l) ((hk.bd.mul (hr.mul hc)).le l)
    ((sizes.mk (Spans.indifferent spans told)).comp fun ((n, w), L) => (n, w, L))
  have H i := (made i).2 (sim i) ((under i).mono (fits i _))
  obtain ⟨C, scaled⟩ := o.exists_time (back hp)
  refine ⟨P, C + (d + 1), Λ, hΛ, fun i => ⟨((H i).2.enacted (events i)).spells
    fun B hB l o run => ?_, fun C' hC => ?_⟩⟩
  · obtain ⟨A, shown, rfl⟩ := shown_map.1 run
    exact ⟨A, shown, mat_written (pos i) (fit i A (shown.out hB.answers_display))⟩
  obtain ⟨time, space⟩ := add_le (o.two i) (acts i) (cells i) (le i)
  exact (H i).1.within (scaled i time hC) (scaled i space hC)
    (renders ((fit i).mono fun _ => mat_written (pos i)) ((H i).1.law (events i) _ _ le_rfl (mul_assoc ..).le))

variable {same : Γ.ι → Γ.ι → Prop} (told : Indifferent same ps) (hM : Gauge Γ M S same) (hW : Gauge Γ W S' same)
  (le : ∀ i, S' i ≤ S i)
include told hM hW le

/-- One Las Vegas program for an algorithm that makes `E poly` calls and rounds on average and writes `m` bits; the
steps are linear in a bound `R` for `E`, the qubits do not depend on it. -/
theorem resumed {E m : Γ.ι → ℕ} {R : Γ.ι → ℝ} {t : Γ.ι → Alg runSig (List Bool)} (h : TimedMany Γ t E M W)
    (hm : PBd Γ m) (count : ∀ i, E i + 1 ≤ R i * 2) : ∃ᵈ (P : Resumed) (C : ℕ), ∃ Λ, Levels same Λ ∧ ∀ i,
      (∀ B, Sees B (Λ i) → Executes .empty ⊤ (ps i) (input i) P.prog ((t i).Shown (display B))
        fun (r : BitVec (m i)) l => r = word (m i) l) ∧ ∀ C' ≥ C,
      CircuitQubits P.prog (ps i) (input i) (S i * Γ.sz i ^ C') ∧
      ∀ G : BitVec (m i) → Prop, ((t i).Sure runLaws.ans fun l => G (word (m i) l)) →
        LasVegasOn P.prog (ps i) (input i) (R i * (S i * Γ.sz i ^ C')) (S' i * Γ.sz i ^ C') G := by
  obtain ⟨p, hp, events⟩ := h.events
  obtain ⟨B, hB, _, factor, under⟩ := h.fits
  obtain ⟨n, w, hn, hw, sizes, d, acts, cells, fits⟩ := o.exists_fits hM hW factor told
  obtain ⟨u, hu⟩ := o.exists_pow ((PBd.const 2).mul (hp.add (.const 1)))
  obtain ⟨lv, x, L, s, l, back, spans⟩ := o.level same told
  obtain ⟨P, q, hq, Λ, hΛ, H⟩ := (h.feas.le l).exists_resumed spans s ((hn.mk hw).le l) (hB.le l) (hm.le l)
    (fun i => (under i).mono (fits i _)) events
    ((sizes.mk (Spans.indifferent spans told)).comp fun ((n, w), L) => (n, w, L))
  obtain ⟨C, scaled⟩ := o.exists_time (back hq)
  refine ⟨P, C + (u + (d + 1)), _, .one hΛ, fun i => ⟨(H i).2.2, fun C' hC => ?_⟩⟩
  obtain ⟨time, space⟩ := add_le (o.two i) (acts i) (cells i) (le i)
  refine ⟨(H i).2.1.mono (scaled i time (le_trans (by omega) hC)), fun G sure => ((H i).1 G sure).mono
    ((scaled i (S := R i * S i) ?_ hC).trans_eq (mul_assoc ..)) (scaled i space (le_trans (by omega) hC)) fun _ => id⟩
  have power : 2 * (p i + 1) ≤ (Γ.sz i : ℝ) ^ u := mod_cast hu u le_rfl i
  have rounds : 0 ≤ R i := by linarith [count i, (E i).cast_nonneg (α := ℝ)]
  have calls : ((p i * E i + 1 : ℕ) : ℝ) ≤ R i * Γ.sz i ^ u :=
    calc _ ≤ (E i + 1) * (p i + 1 : ℝ) := by
          push_cast; nlinarith [(E i).cast_nonneg (α := ℝ), (p i).cast_nonneg (α := ℝ)]
      _ ≤ R i * (2 * (p i + 1)) := by
        rw [← mul_assoc]
        gcongr
        exact count i
      _ ≤ _ := by gcongr
  rw [Nat.cast_mul, pow_add, mul_mul_mul_comm]
  exact mul_le_mul calls time (by positivity) (by positivity)

/-- One Las Vegas program for an algorithm that makes polynomially many calls and rounds on average. -/
theorem lasVegas {r c : Γ.ι → ℕ} {t : ∀ i, Alg runSig (Matrix (Fin (r i)) (Fin (c i)) ℤ)} (hr : PBd Γ r) (hc : PBd Γ c)
    (h : Timed Γ runLaws t M W) : ∃ᵈ (P : Resumed) (C : ℕ) (e : ℕ), ∃ Λ, Levels same Λ ∧ ∀ i,
      P.Writes (ps i) (input i) (Γ.sz i ^ e) (t i) (Λ i) ∧ ∀ C' ≥ C,
      CircuitQubits P.prog (ps i) (input i) (S i * Γ.sz i ^ C') ∧
      ∀ good : MatrixInMemory (Γ.sz i ^ e) (r i) (c i) → Prop, (∀ y, (t i).Out runLaws.ans y.mat → good y) →
        LasVegasOn P.prog (ps i) (input i) (S i * Γ.sz i ^ C') (S' i * Γ.sz i ^ C') good := by
  obtain ⟨e, fit⟩ := o.exists_fit h.feas.small
  have hk := o.un_pow e
  obtain ⟨P, C, Λ, hΛ, H⟩ := o.resumed told hM hW le (R := 1) (m := fun i => matrixBits (Γ.sz i ^ e) (r i) (c i))
    (h.many.map (f := fun i A => rowsBits (Γ.sz i ^ e) (List.ofFn A)) (.rowsBits hk.weaken (.ofFn_fun .var)))
    (((PBd.const 64).mul (hk.bd.mul (hr.mul hc))).of_le fun _ => (mul_assoc ..).le) fun _ => by norm_num
  have read i A (out : (t i).Out runLaws.ans A) := mat_written (o.one_le_pow e i) (fit e le_rfl i A out)
  refine ⟨P, C, e, Λ, hΛ, fun i => ⟨fun B hB => ((H i).1 B hB).mono ?_, fun C' hC =>
    ((H i).2 C' hC).imp_right fun vegas good hg => (vegas good ?_).mono (one_mul _).le le_rfl fun _ => id⟩⟩
  · rintro l _ _ run rfl
    obtain ⟨A, shown, rfl⟩ := shown_map.1 run
    exact ⟨A, Behavior.to_loose shown, read i A (shown.out hB.answers_display)⟩
  · rintro _ ⟨A, hA, rfl⟩
    exact hg _ ((read i A hA).symm ▸ hA)

variable {r c : ℕ → Γ.ι → ℕ}

/-- The output `a` is written as `w e i a`, with `Γ.sz i ^ e` words for an entry. -/
theorem close {w : ∀ e i, α i → Matrix (Fin (r e i)) (Fin (c e i)) ℤ}
    {t : ∀ i, Alg runSig (α i)} (h : Timed Γ runAll t M W) (hw : Printable Γ (fun i => (t i).Out runLaws.ans) w) :
    ∃ᵈ e₀ : ℕ, ∀ e ≥ e₀, ∃ᵈ (P : Source) (C : ℕ), ∃ Λ, Levels same Λ ∧ ∀ i,
      Writes P (ps i) (input i) (Γ.sz i ^ e) (shown (t i) (w e i)) (Λ i) ∧
      (t i).Sure runLaws.ans (leafCount · ≤ Γ.sz i ^ e) ∧ ∀ C' ≥ C,
        Within P.prog (ps i) (input i) (S i * Γ.sz i ^ C') (S' i * Γ.sz i ^ C')
          (Renders (k := Γ.sz i ^ e) (t i) (w e i)) := by
  obtain ⟨e₀, fit⟩ := o.exists_prints hw h.feas.small
  refine ⟨e₀, fun e he => ?_⟩
  obtain ⟨P, C, Λ, hΛ, H⟩ := o.within told hM hW le (o.un_pow e) (o.one_le_pow e) (hw.rows e).bd (hw.cols e).bd
    (h.map (hw.poly e)) fun i _ ⟨a, ha, eq⟩ => eq ▸ (fit e he i a ha).2
  exact ⟨P, C, _, .one hΛ, fun i => ⟨(H i).1, fun a ha => (fit e he i a ha).1, fun C' hC =>
    ((H i).2 C' hC).mono le_rfl le_rfl fun _ h => ⟨h.nonneg, h.add_le, h.le⟩⟩⟩

/-- One program reads the query `q i`, carries out `t (q i)` and writes the answer. -/
theorem solves {X : Interface} [InterfaceCode X] {T : Task X} {t : ∀ q, Alg runSig (X.Answer q)} {M₁ W₁ : X.Query → ℝ}
    {q : Γ.ι → X.Query} {w : ∀ e i, X.Answer (q i) → Matrix (Fin (r e i)) (Fin (c e i)) ℤ} (h : T.Solves t M₁ W₁)
    (hq : PolyT Γ fun i => InterfaceCode.q (q i)) (valid : ∀ i, T.Valid (q i)) (leM : ∀ i, M₁ (q i) ≤ M i)
    (leW : ∀ i, W₁ (q i) ≤ W i) (hw : Printable Γ (fun i => T.Ok (q i)) w) :
    ∃ᵈ (P : Source) (C : ℕ) (e : ℕ), ∃ Λ, Levels same Λ ∧ ∀ i,
      Writes P (ps i) (input i) (Γ.sz i ^ e) (shown (t (q i)) (w e i)) (Λ i) ∧
      ∀ C' ≥ C, Within P.prog (ps i) (input i) (S i * Γ.sz i ^ C') (S' i * Γ.sz i ^ C')
        (Keeps (k := Γ.sz i ^ e) T (q i) (w e i)) := by
  have ok i := h.implements.sure _ (valid i)
  obtain ⟨e, H⟩ := o.close told hM hW le ((h.served.call hq valid).mono leM leW) (hw.mono ok)
  obtain ⟨P, C, Λ, hΛ, H⟩ := H e le_rfl
  refine ⟨P, C, e, Λ, hΛ, fun i => ?_⟩
  obtain ⟨writes, short, within⟩ := H i
  exact ⟨writes, fun C' hC => (within C' hC).mono le_rfl le_rfl fun _ s =>
    ⟨fun hG => s.eq_one fun a y ha => hG a y (ok i a ha) (short a ha),
      fun hG => s.sub_le (mod_cast (h.eps _ (valid i)).1) (h.implements.prob _ (valid i)) fun a y ha g =>
        hG a y (ok i a ha) (not_not.1 g) (short a ha)⟩⟩

end Opens

end QL.Long
