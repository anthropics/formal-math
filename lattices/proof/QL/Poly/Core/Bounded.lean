/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Poly.Core.Ctx
public import QL.Poly.Bound.Head
public import QL.Witness.Late
public import QL.Witness.Attr
public import Mathlib.Tactic.NormNum.Basic
import Mathlib.Data.Nat.Size

/-! # Numbers and sizes that are polynomially bounded -/

public section

namespace QL

open QL.BinaryTree Monomial

/-- Polynomially bounded in the size of the situation. -/
@[expose] def PBd (Γ : Ctx) (n : Γ.ι → ℕ) : Prop := ∃ᵈ d : Pol, ∀ i, n i < d.val (Γ.parts.vars i)

/-- `c` is bounded in every context. This is true of every `c` (`PBd.const`); a proof names the bound that `extract`
reads. -/
@[extract_unfold]
abbrev PBd.Constant (c : ℕ) : Prop := ∀ {Γ : Ctx}, PBd Γ fun _ => c

/-- The numbers `m i` are polynomially bounded and have the properties `R i`. As fields of a structure, both come
without redexes. -/
structure Ctx.BddBy (Γ : Ctx) (R : Γ.ι → ℕ → Prop) (m : Γ.ι → ℕ) : Prop where
  bd : PBd Γ m
  holds : ∀ i, R i (m i)

/-- `R i m` holds of a number `m` that is polynomially bounded in the size of the situation `i`. -/
@[expose] def Ctx.Bdd (Γ : Ctx) (R : Γ.ι → ℕ → Prop) : Prop := ∃ m, Γ.BddBy R m

/-- The objects of which `P` holds have polynomial size. -/
@[expose] def Small (Γ : Ctx) (α : Γ.ι → Type) [∀ i, Enc (α i)] (P : ∀ i, α i → Prop) : Prop :=
  Γ.Bdd fun i m => ∀ a, P i a → leafCount a ≤ m

variable {Γ Δ : Ctx} {α β : Γ.ι → Type} [∀ i, Enc (α i)] [∀ i, Enc (β i)] {P : ∀ i, α i → Prop} {R R' : Γ.ι → Prop}

namespace PBd

variable {m n : Γ.ι → ℕ}

theorem of_le (h : PBd Γ n) (e : ∀ i, m i ≤ n i) : PBd Γ m := h.imp fun _ h i => (e i).trans_lt (h i)
theorem of_lt (h : PBd Γ n) (e : ∀ i, m i < n i) : PBd Γ m := h.of_le fun i => (e i).le
theorem sz : PBd Γ Γ.sz := ⟨.one 1 [[1]], fun _ => by simp [evalMax, eval, Γ.parts.sum_vars]⟩
/-- Part `j` of the size. -/
theorem part (j : ℕ) : PBd Γ fun i => ((Γ.parts.vars i).drop j).headD 0 := ⟨_, fun _ => (Pol.Bounds.self j).1⟩
theorem const (c : ℕ) : PBd Γ fun _ => c :=
  ⟨.one (.above (c + 1) 0) [], fun _ => by simpa [evalMax] using Factor.le_above (n := c + 1) (e := 0)⟩

/-- The exact form of a product. -/
theorem succ_mul : PBd Γ m → PBd Γ n → PBd Γ fun i => (m i + 1) * (n i + 1) - 1 := fun ⟨d, h⟩ ⟨e, h'⟩ =>
  ⟨d.mul e, fun i => (Nat.sub_lt (by simp) one_pos).trans_le ((Nat.mul_le_mul (h i) (h' i)).trans Pol.le_mul)⟩

/-- The exact form of a power. -/
theorem succ_pow (h : PBd Γ m) (c : ℕ) : PBd Γ fun i => (m i + 1) ^ c - 1 :=
  have ⟨d, h⟩ := h
  ⟨d.pow c, fun i => (Nat.sub_lt (by simp) one_pos).trans_le ((Nat.pow_le_pow_left (h i) c).trans Pol.le_pow)⟩

theorem two_pow (k : ℕ) : PBd Γ fun _ => 2 ^ k - 1 := ⟨.one ⟨0, k⟩ [], fun _ => by simp [evalMax]⟩

/-- A product is zero if the bound for a factor says that the factor is. -/
theorem mul : PBd Γ m → PBd Γ n → PBd Γ fun i => m i * n i := fun ⟨d, h⟩ ⟨e, h'⟩ =>
  ⟨if d.isOne then d else if e.isOne then e else d.mul e, fun i => by
    split_ifs with zero zero
    · simpa [Pol.eq_zero_of_lt zero (h i)] using Pol.val_pos
    · simpa [Pol.eq_zero_of_lt zero (h' i)] using Pol.val_pos
    · exact (Nat.mul_lt_mul'' (h i) (h' i)).trans_le Pol.le_mul⟩

theorem max : PBd Γ m → PBd Γ n → PBd Γ fun i => max (m i) (n i) := fun ⟨d, h⟩ ⟨e, h'⟩ =>
  ⟨d.max e, fun i => max_lt ((h i).trans_le Pol.le_max.1) ((h' i).trans_le Pol.le_max.2)⟩
theorem min : PBd Γ m → PBd Γ n → PBd Γ fun i => min (m i) (n i) := fun ⟨d, h⟩ ⟨e, h'⟩ =>
  ⟨d.min e, fun i => by unfold Pol.min; split; exacts [min_lt_of_left_lt (h i), min_lt_of_right_lt (h' i)]⟩
/-- The better of two bounds for the same number. -/
theorem better (h h' : PBd Γ n) : PBd Γ n := (h.min h').of_le fun _ => (min_self _).ge
theorem add : PBd Γ m → PBd Γ n → PBd Γ fun i => m i + n i := fun ⟨d, h⟩ ⟨e, h'⟩ =>
  ⟨d.add e, fun i => (Nat.add_lt_add (h i) (h' i)).trans_le Pol.le_add⟩
theorem pow (h : PBd Γ m) (c : ℕ) : PBd Γ fun i => m i ^ c :=
  ((h.succ_pow c).max (two_pow 1)).of_le fun i => by
    cases c with
    | zero => simp
    | succ c => exact le_max_of_le_left (Nat.le_sub_one_of_lt (Nat.pow_lt_pow_left (by simp) (by simp)))
theorem sub (h : PBd Γ m) : PBd Γ fun i => m i - n i := h.of_le fun _ => Nat.sub_le ..
/-- The number of digits. -/
theorem lg (h : PBd Γ n) : PBd Γ fun i => (n i).size := have ⟨d, h⟩ := h; ⟨d.lg, fun i => Pol.size_lt_lg (h i)⟩

/-- The constant and the degree. -/
theorem exists_lt (h : PBd Γ n) : ∃ᵈ d : ℕ × ℕ, ∀ i, n i < 2 ^ d.1 * (Γ.sz i + 1) ^ d.2 :=
  have ⟨d, h⟩ := h
  ⟨(d.flat.bits, d.flat.deg), fun i => (h i).trans_le (Γ.parts.sum_vars i ▸ Pol.le_flat.trans Tier.le_deg)⟩

/-- An exponent `f` that is read off the constant and the degree is taken tier by tier. -/
theorem exists_each (h : PBd Γ n) (f : ℕ × ℕ → ℕ) :
    ∃ᵈ e : ℕ, ∀ i, ∃ d, f d ≤ e ∧ n i < 2 ^ d.1 * (Γ.sz i + 1) ^ d.2 :=
  have ⟨d, h⟩ := h
  ⟨(d.alone.map fun t => f (t.bits, t.deg)).foldr Max.max 0, fun i =>
    have ⟨t, ht, le⟩ := d.exists_alone (Γ.parts.vars i)
    ⟨(t.bits, t.deg), List.le_max_of_le (List.mem_map_of_mem (f := fun t : Tier => f (t.bits, t.deg)) ht) le_rfl,
      (h i).trans_le (Γ.parts.sum_vars i ▸ le.trans Tier.le_deg)⟩⟩

theorem exists_le (h : PBd Γ n) : ∃ᵈ d : ℕ, ∀ i, n i ≤ (Γ.sz i + 2) ^ d :=
  have ⟨e, h⟩ := h.exists_each fun d => d.1 + d.2
  ⟨e, fun i => have ⟨_, le, h⟩ := h i
    h.le.trans (le_trans (by rw [pow_add]; gcongr <;> omega) (Nat.pow_le_pow_right (by omega) le))⟩

theorem late (h : PBd Γ n) : Late fun d => ∀ i, n i ≤ (Γ.sz i + 2) ^ d :=
  have ⟨d₀, h⟩ := h.exists_le
  ⟨d₀, fun _ le i => (h i).trans (Nat.pow_le_pow_right (by omega) le)⟩

/-- The largest number that the polynomial bounds. -/
theorem val (d : Pol) : PBd Γ fun i => d.val (Γ.parts.vars i) - 1 := ⟨d, fun _ => Nat.sub_lt Pol.val_pos one_pos⟩

/-- A bound in the sizes of `j` is below a function of `π j`, where `σ` bounds these sizes by those of `π j`. -/
theorem of_bounds {n : Δ.ι → ℕ} (h : PBd Δ n) (π : Δ.ι → Γ.ι) (σ : ℕ → Pol × Pol) :
    ∃ m, PBd Γ m ∧ ∀ j, Pol.Bounds σ (Δ.parts.vars j) (Γ.parts.vars (π j)) → n j ≤ m (π j) :=
  have ⟨d, h⟩ := h
  ⟨_, val (d.subst σ), fun j le => Nat.le_sub_one_of_lt ((h j).trans_le (Pol.le_subst le))⟩

/-- A bound that is polynomial in a size which is bounded in another situation. -/
theorem of_fiber {n : Δ.ι → ℕ} (h : PBd Δ n) (π : Δ.ι → Γ.ι) (hm : PBd Γ m) (le : ∀ j, Δ.sz j ≤ m (π j)) :
    ∃ m', PBd Γ m' ∧ ∀ j, n j ≤ m' (π j) :=
  have ⟨e, hm⟩ := hm; have ⟨b, hb, below⟩ := h.of_bounds π fun _ => (e, e)
  ⟨b, hb, fun j => below j (.of_sum ((Δ.parts.sum_vars j).trans_lt ((le j).trans_lt (hm _))))⟩

/-- A monotone polynomial bound in the size alone. -/
theorem exists_mono (h : PBd Γ n) :
    ∃ p : ℕ → ℕ, PBd ⟨ℕ, fun _ => nil, fun x => x⟩ p ∧ Monotone p ∧ ∀ i, n i ≤ p (Γ.sz i) :=
  have ⟨d, h⟩ := h.exists_lt
  ⟨_, (two_pow d.1).succ_mul (sz.succ_pow d.2), fun _ _ _ => by dsimp only; gcongr,
    fun j => Nat.le_sub_one_of_lt ((h j).trans_eq (by
      rw [Nat.sub_add_cancel Nat.one_le_two_pow, Nat.sub_add_cancel (Nat.one_le_pow _ _ (by simp))]))⟩

theorem along {n : Δ.ι → ℕ} (h : PBd Δ n) {φ : Γ.ι → Δ.ι} (hφ : Γ.Bounds Δ φ) : PBd Γ fun i => n (φ i) :=
  have ⟨σ, hφ⟩ := hφ; have ⟨d, h⟩ := h; ⟨d.subst σ, fun i => (h _).trans_le (Pol.le_subst (hφ i))⟩

theorem _root_.QL.Ctx.Bounds.of_sz {φ : Γ.ι → Δ.ι} (h : PBd Γ fun i => Δ.sz (φ i)) : Γ.Bounds Δ φ :=
  have ⟨d, h⟩ := h; ⟨fun _ => (d, d), fun i => .of_sum ((Δ.parts.sum_vars _).trans_lt (h i))⟩

/-- A change of situation under which the size grows polynomially. -/
theorem via {n : Δ.ι → ℕ} (h : PBd Δ n) (φ : Γ.ι → Δ.ι) (hφ : PBd Γ fun i => Δ.sz (φ i)) : PBd Γ fun i => n (φ i) :=
  h.along (.of_sz hφ)

theorem pow_via {n : Δ.ι → ℕ} (h : PBd Δ n) (φ : Γ.ι → Δ.ι) {e : Γ.ι → ℕ}
    (hφ : PBd Γ fun i => (Δ.sz (φ i) + 2) ^ e i) : PBd Γ fun i => n (φ i) ^ e i :=
  have ⟨d, h⟩ := h.exists_le
  (hφ.pow d).of_le fun _ => (Nat.pow_le_pow_left (h _) _).trans_eq (pow_right_comm ..)

section
variable {ι : Type} {π : ι → Γ.ι} {inp : ι → BinaryTree} {m : ι → ℕ}

theorem pull (h : PBd Γ n) (π : ι → Γ.ι) : PBd (Γ.pull π inp) fun p => n (π p) := h.imp fun _ h p => h (π p)
theorem older (h : PBd Γ n) : PBd (Γ.over π inp m) fun p => n (π p) :=
  have ⟨d, h⟩ := h; ⟨d.shift, fun p => (h (π p)).trans_le Pol.le_shift⟩
theorem newest : PBd (Γ.over π inp m) m := part 0

/-- The further part of the size is bounded. -/
theorem _root_.QL.Ctx.Bounds.toOver {ψ : Δ.ι → ι} (h : Δ.Bounds Γ fun j => π (ψ j)) (hm : PBd Δ fun j => m (ψ j)) :
    Δ.Bounds (Γ.over π inp m) ψ :=
  have ⟨_, h⟩ := h; have ⟨_, hm⟩ := hm; ⟨_, fun j => (h j).cons (hm j)⟩

/-- A bound in the sizes of `π p` is below a function of `π p`. -/
theorem of_pull {k : ι → ℕ} (h : PBd (Γ.pull π inp) k) : ∃ b, PBd Γ b ∧ ∀ p, k p ≤ b (π p) :=
  have ⟨d, h⟩ := h; ⟨_, val d, fun p => Nat.le_sub_one_of_lt (h p)⟩

/-- … also in the presence of a further part, where this part is bounded. -/
theorem of_over {k : ι → ℕ} (h : PBd (Γ.over π inp m) k) (hn : PBd Γ n) :
    ∃ b, PBd Γ b ∧ ∀ p, m p ≤ n (π p) → k p ≤ b (π p) :=
  have ⟨e, hn⟩ := hn; have ⟨b, hb, below⟩ := h.of_bounds π (e.cons Pol.self)
  ⟨b, hb, fun p le => below p (Pol.Bounds.self.cons (le.trans_lt (hn _)))⟩

end

theorem weaken (h : PBd Γ n) : PBd (Γ.ext α P) fun p => n p.1 := h.older
theorem weakenSub (h : PBd Γ n) : PBd (Γ.sub R) fun p => n p.1 := h.pull _
theorem var : PBd (Γ.ext α P) fun p => leafCount p.2.1 := newest

/-- A bound that holds when a small object is given is a bound without it. -/
theorem of_ext {n : (Γ.ext α P).ι → ℕ} (h : PBd (Γ.ext α P) n) (hs : Small Γ α P) :
    Γ.Bdd fun i m => ∀ a ha, n ⟨i, a, ha⟩ ≤ m :=
  have ⟨_, hm, hs⟩ := hs; have ⟨b, hb, le⟩ := h.of_over hm
  ⟨b, hb, fun i a ha => le ⟨i, a, ha⟩ (hs i a ha)⟩

/-- The part of a bound that does not read the newest object, and the rest. -/
theorem split {n : (Γ.ext α P).ι → ℕ} (h : PBd (Γ.ext α P) n) : ∃ᵈ c : ℕ, ∃ m m', PBd Γ m ∧ PBd Γ m' ∧
    ∀ p, n p ≤ m p.1 + (QL.leafCount p.2.1 + 1) ^ c * (m' p.1 + 1) :=
  have ⟨d, h⟩ := h
  ⟨_, _, _, val (d.side Tier.low), val (d.side Tier.high), fun p => by
    rw [Nat.sub_add_cancel Pol.val_pos]
    exact Nat.le_of_lt_succ (((h p).trans_le (d.val_le_split ..)).trans_eq (by
      rw [Nat.succ_eq_add_one, Nat.add_right_comm, Nat.sub_add_cancel Pol.val_pos]))⟩

/-- The sum of a bound over the members of a list. -/
theorem sum_mem {l : ∀ i, List (α i)} {n : ∀ i, α i → ℕ} (h : PBd (Γ.ext α fun i x => x ∈ l i) fun p => n p.1 p.2.1)
    (hl : PBd Γ fun i => QL.leafCount (l i)) : PBd Γ fun i => ((l i).map (n i)).sum :=
  have ⟨d, h⟩ := h; have ⟨e, hl⟩ := hl.add hl
  of_le (n := fun i => (d.sumHead.subst (e.cons Pol.self)).val (Γ.parts.vars i))
    (((val (d.sumHead.subst (e.cons Pol.self))).add (const 1)).of_le fun _ => by omega) fun i => by
    refine le_trans ?_
      ((Pol.sum_val_le (P := d) ((l i).map QL.leafCount) ?_).trans (Pol.le_subst (Pol.Bounds.self.cons (hl i))))
    · rw [List.map_map]; exact List.sum_le_sum fun x hx => (h ⟨i, x, hx⟩).le
    · have := leafCount_list (l i); have := length_lt_leafCount (l i)
      rw [List.sum_map_add, List.map_id', List.map_const', List.sum_replicate_nat, List.length_map]
      dsimp only
      omega

open Classical in
theorem of_sub {n : (Γ.sub R).ι → ℕ} (h : PBd (Γ.sub R) n) : PBd Γ fun i => if h : R i then n ⟨i, h⟩ else 0 :=
  h.imp fun _ h i => by
    dsimp only
    split
    exacts [h ⟨i, ‹_›⟩, Pol.val_pos]

/-- A bound in each of two cases. -/
theorem cases (hR : ∀ i, R i ∨ R' i) (h : PBd (Γ.sub R) fun p => n p.1) (h' : PBd (Γ.sub R') fun p => n p.1) :
    PBd Γ n :=
  (h.of_sub.max h'.of_sub).of_le fun i => by obtain h | h := hR i <;> simp [h]

end PBd

/-- Proves that what holds of a number holds of all larger numbers, by the lemmas of `gcongr`. -/
macro "upward" : tactic => `(tactic| (intro _ _ _ _; beta_reduce; change _ → _; gcongr <;> norm_num))

namespace Ctx.Bdd

variable {Q Q' Q'' : Γ.ι → ℕ → Prop}

theorem imp (h : Γ.Bdd Q) (e : ∀ i m, Q i m → Q' i m) : Γ.Bdd Q' :=
  have ⟨m, hm, h⟩ := h; ⟨m, hm, fun i => e i _ (h i)⟩

/-- The number `m` gives the number `g i m`. -/
theorem map {g : Γ.ι → ℕ → ℕ} (h : Γ.Bdd Q) (e : ∀ i m, Q i m → Q' i (g i m))
    (hg : ∀ {m}, PBd Γ m → PBd Γ fun i => g i (m i)) : Γ.Bdd Q' :=
  have ⟨_, hm, h⟩ := h; ⟨_, hg hm, fun i => e i _ (h i)⟩

/-- The numbers `m` and `n` give the number `g i m n`. -/
theorem map₂ {g : Γ.ι → ℕ → ℕ → ℕ} (h : Γ.Bdd Q) (h' : Γ.Bdd Q') (e : ∀ i m n, Q i m → Q' i n → Q'' i (g i m n))
    (hg : ∀ {m n}, PBd Γ m → PBd Γ n → PBd Γ fun i => g i (m i) (n i)) : Γ.Bdd Q'' :=
  have ⟨_, hm, h⟩ := h; have ⟨_, hn, h'⟩ := h'; ⟨_, hg hm hn, fun i => e i _ _ (h i) (h' i)⟩

/-- One number serves for both. -/
theorem and (h : Γ.Bdd Q) (h' : Γ.Bdd Q') (up : ∀ i, Monotone (Q i) := by upward)
    (up' : ∀ i, Monotone (Q' i) := by upward) : Γ.Bdd fun i m => Q i m ∧ Q' i m :=
  h.map₂ h' (fun i _ _ q q' => ⟨up i (le_max_left ..) q, up' i (le_max_right ..) q'⟩) .max

/-- One number serves for all values of a small object. -/
theorem of_ext {Q : (Γ.ext α P).ι → ℕ → Prop} (h : (Γ.ext α P).Bdd Q) (hs : Small Γ α P)
    (up : ∀ i, Monotone (Q i) := by upward) : Γ.Bdd fun i m => ∀ a ha, Q ⟨i, a, ha⟩ m :=
  have ⟨_, hm, h⟩ := h; have ⟨n, hn, le⟩ := hm.of_ext hs; ⟨n, hn, fun i a ha => up _ (le i a ha) (h _)⟩

theorem of_sub {Q : (Γ.sub R).ι → ℕ → Prop} (h : (Γ.sub R).Bdd Q) : Γ.Bdd fun i m => ∀ r, Q ⟨i, r⟩ m :=
  have ⟨_, hm, h⟩ := h; ⟨_, hm.of_sub, fun i r => by simpa only [dite_eq_left r] using h ⟨i, r⟩⟩

end Ctx.Bdd

namespace Small

variable {Q : ∀ i, α i → Prop}

theorem mono {P' : ∀ i, α i → Prop} (h : Small Γ α P) (h' : ∀ i a, P' i a → P i a) : Small Γ α P' :=
  h.imp fun i _ le a ha => le a (h' i a ha)

/-- The better of two bounds. -/
theorem min (h : Small Γ α P) (h' : Small Γ α fun _ _ => True) : Small Γ α P :=
  h.map₂ h' (fun _ _ _ le le' a ha => Nat.le_min.2 ⟨le a ha, le' a trivial⟩) .min

theorem of_le {m} (hm : PBd Γ m) (h : ∀ i a, P i a → leafCount a ≤ m i) : Small Γ α P := ⟨m, hm, h⟩

theorem leafCount_le {a : ∀ i, α i} (h : Small Γ α P) (e : ∀ i, P i (a i)) : PBd Γ fun i => leafCount (a i) :=
  have ⟨_, hm, le⟩ := h
  hm.of_le fun i => le i _ (e i)

theorem of_leafCount_le {Q : ∀ i, β i → Prop} (h : Small Γ β Q)
    (e : ∀ i a, P i a → ∃ b, Q i b ∧ leafCount a ≤ leafCount b) : Small Γ α P := by
  obtain ⟨m, hm, le⟩ := h
  refine .of_le hm fun i a ha => ?_
  obtain ⟨b, hb, a_le⟩ := e i a ha
  exact a_le.trans (le i b hb)

theorem along (h : Small Γ α P) {φ : Δ.ι → Γ.ι} (hφ : Δ.Bounds Γ φ) : Small Δ (fun j => α (φ j)) fun j => P (φ j) :=
  have ⟨_, hm, h⟩ := h; ⟨_, hm.along hφ, fun _ => h _⟩
theorem via (h : Small Γ α P) (φ : Δ.ι → Γ.ι) (hφ : PBd Δ fun j => Γ.sz (φ j)) :
    Small Δ (fun j => α (φ j)) fun j => P (φ j) := h.along (.of_sz hφ)
theorem of_sub (h : Small (Γ.sub R) (fun p => α p.1) fun p => P p.1) : Small Γ α fun i a => R i ∧ P i a :=
  (Ctx.Bdd.of_sub h).imp fun _ _ le a ha => le ha.1 a ha.2
theorem of_sub_of_imp (hR : ∀ i x, P i x → R i) (h : Small (Γ.sub R) (fun p => α p.1) fun p => P p.1) : Small Γ α P :=
  h.of_sub.mono fun i x hx => ⟨hR i x hx, hx⟩
theorem or (h : Small Γ α P) (h' : Small Γ α Q) : Small Γ α fun i x => P i x ∨ Q i x :=
  (h.and h').imp fun _ _ le x hx => hx.elim (le.1 x) (le.2 x)
theorem prod {Q : ∀ i, β i → Prop} (h : Small Γ α P) (h' : Small Γ β Q) :
    Small Γ (fun i => α i × β i) fun i x => P i x.1 ∧ Q i x.2 :=
  h.map₂ h' (fun _ _ _ le le' _ hx => add_le_add (le _ hx.1) (le' _ hx.2)) .add

/-- Objects that are small when some small object is given. -/
theorem bind {Q : ∀ p : (Γ.ext α P).ι, β p.1 → Prop} (h : Small Γ α P) (h' : Small (Γ.ext α P) (fun p => β p.1) Q) :
    Small Γ β fun i b => ∃ a ha, Q ⟨i, a, ha⟩ b :=
  (h'.of_ext h).imp fun _ _ le b ⟨a, ha, hb⟩ => le a ha b hb

theorem sigma {τ : ∀ i, α i → Type} [∀ i a, Enc (τ i a)] {Q : ∀ i a, τ i a → Prop} (h : Small Γ α P)
    (h' : Small (Γ.ext α P) (fun p => τ p.1 p.2.1) fun p => Q p.1 p.2.1) :
    Small Γ (fun i => Σ a, τ i a) fun i x => P i x.1 ∧ Q i x.1 x.2 :=
  h.map₂ (h'.of_ext h) (fun _ _ _ le le' _ hx => add_le_add (le _ hx.1) (le' _ hx.1 _ hx.2)) .add

end Small

end QL
