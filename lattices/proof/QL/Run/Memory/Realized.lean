/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Text.Alg.Memory.Array.Weave
public import QL.Run.Memory.Carry

/-! # Data structures in one array, with all that a program needs

`Realized` collects the texts for the operations of a structure, their meaning and their time. -/

public section

namespace QL

open Alg Keeper

variable {Γ : Ctx} {S D D' : Γ.ι → Interface} [∀ i, InterfaceCode (S i)] [∀ i, InterfaceCode (D i)]
  [∀ i, InterfaceCode (D' i)] {σ σ' α β γ : Γ.ι → Type} [∀ i, Enc (γ i)] {ans : ∀ i, AllowedAnswers (S i)}
  {ok : ∀ i, α i → Prop} {ok' : ∀ i, β i → Prop} {pace : Pace}

/-! ## Texts that answer accesses -/

attribute [local instance] Mem.encAnswer

private theorem feas_even [∀ i, Enc (α i)] [∀ i, Enc (β i)] {q : ∀ i, ArrQ (α i)} (hq : Poly Γ q) (small : Small Γ α ok)
    (small' : Small Γ β ok') :
    Feas Γ (fun i => (ans i).add (arrAns (Sum.elim (ok i) (ok' i)))) fun i => weave (.inl (q i)) :=
  .access (h := fun i q => weave (.inl q)) hq
    (fun hn => .bind (feas_get (by poly) (Small.sum small small').weakenSub) (.pure (by poly)))
    fun hn hx => feas_set (by poly) hx.inl

private theorem feas_odd [∀ i, Enc (α i)] [∀ i, Enc (β i)] {q : ∀ i, ArrQ (β i)} (hq : Poly Γ q) (small : Small Γ α ok)
    (small' : Small Γ β ok') :
    Feas Γ (fun i => (ans i).add (arrAns (Sum.elim (ok i) (ok' i)))) fun i => weave (.inr (q i)) :=
  .access (h := fun i q => weave (.inr q)) hq
    (fun hn => .bind (feas_get (by poly) (Small.sum small small').weakenSub) (.pure (by poly)))
    fun hn hx => feas_set (by poly) hx.inr

/-! ## A structure in an array -/

variable [∀ i, SigBig (D i)] [∀ i, SigBig (D' i)]

variable (Γ ans) in
/-- The structure `δ`, started in `s`, lies in `R` cells of an array: the texts `ops` carry out the operations that find
`pre`, in the first `used` cells; on the operations in `asked` they are fast and keep to the cells, and their answers
lie in `given`, whatever allowed objects the cells hold. -/
structure Realized (δ : ∀ i, Keeper (D i) (σ i)) (s : ∀ i, σ i) (pre : ∀ i, (D i).Query → σ i → Prop)
    (asked : ∀ i, (D i).Query → Prop) (given : ∀ i, AllowedAnswers (D i)) (R : Γ.ι → ℕ) : Type 1 where
  Cell : Γ.ι → Type
  [enc : ∀ i, Enc (Cell i)]
  [inj : ∀ i, Enc.Injective (Cell i)]
  ok : ∀ i, Cell i → Prop
  cells : Small Γ Cell ok
  size : Poly Γ R
  ops : ∀ i q, Alg (S i ⊞ arrSig (Cell i)) ((D i).Answer q)
  rel : ∀ i, Arr (Cell i) → σ i → Prop
  steps : Γ.ι → ℕ
  start : ∀ i, rel i (fun _ => none) (s i)
  used : Γ.ι → ℕ
  fewer : ∀ i, used i ≤ R i
  carried : ∀ i, (δ i).Carried (pre i) array (within (ok i) (used i)) (ops i) (rel i) (steps i)
  brisk : Brisk (Γ.query D asked) (fun p => (ans p.1).add (arrAns (ok p.1))) fun p => ops p.1 p.2.1
  abides : ∀ i q, asked i q → (ops i q).Abides ((ans i).add (arrAns (ok i))) (WithinCells (ok i) (R i)) (given i q)
  answers : Γ.Bdd fun i m => ∀ q a, asked i q → given i q a → ((InterfaceCode.a q).enc a).size ≤ m
  short : ∀ i (q : (D i).Query), SigBig.Small q
  plain : ∀ i q, (ops i q).Unmarked

namespace Realized

attribute [instance] enc inj

variable {δ : ∀ i, Keeper (D i) (σ i)} {s : ∀ i, σ i} {pre : ∀ i, (D i).Query → σ i → Prop}
  {asked : ∀ i, (D i).Query → Prop} {given : ∀ i, AllowedAnswers (D i)} {R R' : Γ.ι → ℕ}
  {δ' : ∀ i, Keeper (D' i) (σ' i)} {s' : ∀ i, σ' i} {pre' : ∀ i, (D' i).Query → σ' i → Prop}
  {asked' : ∀ i, (D' i).Query → Prop} {given' : ∀ i, AllowedAnswers (D' i)}

/-- The accesses of the operations are carried out in another array. -/
private theorem brisk_carry (r : Realized Γ ans δ s pre asked given R) {ok' : ∀ i, γ i → Prop}
    {h : ∀ i, ∀ q : ArrQ (r.Cell i), Alg (S i ⊞ arrSig (γ i)) ((arrSig (r.Cell i)).Answer q)}
    (hh : ∀ {Δ : Ctx} {φ : Δ.ι → Γ.ι} {q : ∀ j, ArrQ (r.Cell (φ j))}, Δ.Le Γ φ → Poly Δ q →
      Brisk Δ (fun j => (ans (φ j)).add (arrAns (ok' (φ j)))) fun j => h (φ j) (q j))
    (sure : ∀ i q, (h i q).Sure ((ans i).add (arrAns (ok' i))) (arrAns (r.ok i) q)) (event : ∀ i q, (h i q).Event) :
    Brisk (Γ.query D asked) (fun p => (ans p.1).add (arrAns (ok' p.1))) fun p =>
      (r.ops p.1 p.2.1).subst (carry (h p.1)) :=
  r.brisk.carry (hh Ctx.Le.refl.ext⁺ .var) ⟨_, .const 0, fun p _ _ => ((r.abides _ _ p.1.2.2).asks _ p.2.2).elim⟩
    (fun _ q _ => sure _ q) fun _ => event _

/-- Two structures in one array. -/
@[expose] def add (r : Realized Γ ans δ s pre asked given R) (r' : Realized Γ ans δ' s' pre' asked' given' R') :
    Realized Γ ans (fun i => (δ i).add (δ' i)) (fun i => (s i, s' i)) (fun i => both (pre i) (pre' i))
      (fun i => Sum.elim (asked i) (asked' i)) (fun i => (given i).add (given' i)) fun i => 2 * max (R i) (R' i) where
  Cell i := r.Cell i ⊕ r'.Cell i
  ok i := Sum.elim (r.ok i) (r'.ok i)
  cells := Small.sum r.cells r'.cells
  size := (Poly.const 2).nat_mul (r.size.nat_max r'.size)
  ops i q := (Keeper.pair (r.ops i) (r'.ops i) q).subst (carry weave)
  rel i := Relation.Comp (fun m₀ m => ∀ j, m₀ (2 * j) = (m.1 j).map .inl ∧ m₀ (2 * j + 1) = (m.2 j).map .inr)
    fun m x => r.rel i m.1 x.1 ∧ r'.rel i m.2 x.2
  steps i := max (r.steps i) (r'.steps i) * (1 + 1)
  start i := ⟨((fun _ => none : Arr _), (fun _ => none : Arr _)), fun _ => ⟨rfl, rfl⟩, r.start i, r'.start i⟩
  used i := 2 * max (r.used i) (r'.used i)
  fewer i := Nat.mul_le_mul_left 2 (max_le_max (r.fewer i) (r'.fewer i))
  carried i := (((r.carried i).mono (fun _ _ => id) (le_max_left ..)).add
    ((r'.carried i).mono (fun _ _ => id) (le_max_right ..))).trans carried_weave
  brisk := .query_add (ans := fun i => (ans i).add (arrAns (Sum.elim (r.ok i) (r'.ok i))))
    (h := fun i q => (Keeper.pair (r.ops i) (r'.ops i) q).subst (carry weave))
    (by
      simp only [Keeper.pair, subst_first]
      exact r.brisk_carry (fun hφ hq => feas_even hq (r.cells.le hφ) (r'.cells.le hφ))
        (fun _ q => sure_weave (.inl q)) fun _ q => event_weave (.inl q))
    (by
      simp only [Keeper.pair, subst_second]
      exact r'.brisk_carry (fun hφ hq => feas_odd hq (r.cells.le hφ) (r'.cells.le hφ))
        (fun _ q => sure_weave (.inr q)) fun _ q => event_weave (.inr q))
  abides i := by
    rintro (q | q) h <;> simp only [Keeper.pair, subst_first, subst_second]
    · exact (r.abides i q h).subst fun | .inl _ => False.elim | .inr c => abides_weave (q := .inl c)
    · exact (r'.abides i q h).subst fun | .inl _ => False.elim | .inr c => abides_weave (q := .inr c)
  answers := have ⟨_, hm, le⟩ := r.answers
    have ⟨_, hm', le'⟩ := r'.answers
    ⟨_, hm.max hm', fun
      | i, .inl q, a, h, h' => le_max_of_le_left (le i q a h h')
      | i, .inr q, a, h, h' => le_max_of_le_right (le' i q a h h')⟩
  short i := by
    rintro (q | q)
    exacts [r.short i q, r'.short i q]
  plain i := by
    rintro (q | q) <;> simp only [Keeper.pair, subst_first, subst_second]
    exacts [(r.plain i q).subst (unmarked_carry fun c => unmarked_weave (.inl c)),
      (r'.plain i q).subst (unmarked_carry fun c => unmarked_weave (.inr c))]

private theorem feas_access {α : Γ.ι → Type} [∀ i, Enc (α i)] {ok : ∀ i, α i → Prop} {q : ∀ i, ArrQ (α i)}
    {pace : Pace} (hq : Poly Γ q) (small : Small Γ α ok) :
    Feas Γ (fun i => (ans i).add (arrAns (ok i))) fun i => op (D := arrSig (α i)) (q i) :=
  .access (h := fun i q => op (D := arrSig (α i)) q) hq (fun hn => feas_get hn small.weakenSub) feas_set

/-- An array whose accesses are not checked: the text itself keeps to the cells and writes allowed objects. -/
def plainArray {α : Γ.ι → Type} [∀ i, Enc (α i)] [∀ i, Enc.Injective (α i)] {ok : ∀ i, α i → Prop} {R : Γ.ι → ℕ}
    (hR : Poly Γ R) (small : Small Γ α ok) :
    Realized Γ ans (fun _ => array) (fun _ _ => none) (fun i => within (ok i) (R i)) (fun i => (·.Within (ok i) (R i)))
      (fun i => arrAns (ok i)) R where
  Cell := α
  ok := ok
  cells := small
  size := hR
  ops _ q := op q
  rel _ := Eq
  steps _ := 1
  start _ := rfl
  used := R
  fewer _ := le_rfl
  carried _ := .refl
  brisk := feas_access .var small.weaken
  abides _ _ h := .call h
  answers := have ⟨_, hm, le⟩ := small
    ⟨_, hm.add (.const 2), fun i _ _ _ => leafCount_le_of_arrAns (le i)⟩
  short _ _ := ⟨rfl, fun _ => rfl⟩
  plain _ _ := trivial

end Realized

end QL
