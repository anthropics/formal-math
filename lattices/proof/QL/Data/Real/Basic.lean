/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Num.App.Functions
public import QL.Data.Real.Bounds
import QL.Data.Ring.Sum
public import QL.Data.Index.Choices
import QL.Num.Logs.Basic

/-! # Real numbers are approximated in polynomial time: arithmetic, sums and series -/

public section

open Real

namespace QL

/-- A number in unary is given in addition: a precision, or the index of a term. -/
abbrev Ctx.prec (Γ : Ctx) : Ctx := Γ.ext (fun _ => UnaryNumber) fun _ _ => True

theorem polyU_prec {Γ : Ctx} : PolyU Γ.prec fun p => p.2.1.n := Poly.var

/-- `a i k` is computed in time polynomial in the size of `i` and in `k`. -/
@[expose, extract_call] def PolyA (Γ : Ctx) (a : Γ.ι → ℕ → ℚ) : Prop := Poly Γ.prec fun p => a p.1 p.2.1.n

/-- Some procedure approximates `f i` to `k` binary places in polynomial time. -/
@[expose, poly_judgment]
def PolyR (Γ : Ctx) (f : Γ.ι → ℝ) : Prop := ∃ _ : ∀ i, HasApp (f i), PolyA Γ fun i => app (f i)

variable {Γ Δ : Ctx} {α : Γ.ι → Type} [∀ i, Enc (α i)] {P : ∀ i, α i → Prop} {R : Γ.ι → Prop} {f g : Γ.ι → ℝ}
  {n : Γ.ι → ℕ} {z : Γ.ι → ℤ} {q : Γ.ι → ℚ}

attribute [local poly high] Poly.un_succ

/-! ### Rounded numerators and their sums -/

section Scaled
variable {q' : Γ.ι → ℚ} {d m : Γ.ι → ℕ}

/-- The rounded numerator of `z / d`, without a greatest common divisor. -/
private theorem scaled_div (hz : Poly Γ z) (hd : Poly Γ d) (hm : PolyU Γ m) (e : ∀ i, q i = z i / d i) :
    Poly Γ fun i => scaled (m i) (q i) := by
  refine ((hz.int_mul ((Poly.const 2).int_pow hm)).int_div hd.int_natCast).congr fun i => ?_
  rw [scaled, e, ← Rat.floor_intCast_div_natCast]
  push_cast
  rw [div_mul_eq_mul_div]

theorem scaled_self (hq : Poly Γ q) (hm : PolyU Γ m) : Poly Γ fun i => scaled (m i) (q i) :=
  scaled_div hq.rat_num hq.rat_den hm fun _ => (Rat.num_div_den _).symm

private theorem scaled_mul (hq : Poly Γ q) (hq' : Poly Γ q') (hm : PolyU Γ m) :
    Poly Γ fun i => scaled (m i) (q i * q' i) := by
  refine scaled_div (hq.rat_num.int_mul hq'.rat_num) (hq.rat_den.nat_mul hq'.rat_den) hm fun i => ?_
  push_cast
  rw [← div_mul_div_comm, Rat.num_div_den, Rat.num_div_den]

private theorem scaled_pow (hq : Poly Γ q) (hn : PolyU Γ n) (hm : PolyU Γ m) :
    Poly Γ fun i => scaled (m i) (q i ^ n i) := by
  refine scaled_div (hq.rat_num.int_pow hn) (hq.rat_den.nat_pow hn) hm fun i => ?_
  push_cast
  rw [← div_pow, Rat.num_div_den]

end Scaled

/-- A sum of integers over a list whose length and members have bounds of their own. -/
private theorem int_sum {l : ∀ i, List (α i)} {x : ∀ i, α i → ℤ} (hl : Poly Γ l) (hn : PBd Γ fun i => (l i).length)
    (hs : Small Γ α fun i a => a ∈ l i) (hx : Poly (Γ.ext α fun i a => a ∈ l i) fun p => x p.1 p.2.1) :
    Poly Γ fun i => ((l i).map (x i)).sum := by
  obtain ⟨m, hm, le⟩ := hx.leafCount.of_ext hs
  refine .list_sum_small (hl.list_map_small hn hs hx) hn (by simp) (.const 0) (Poly.var₁.int_add .var₂)
    (.int_abs_le_two_pow hm) (fun i => List.forall_mem_map.2 fun a ha => abs_le_of_leafCount (le i a ha))
    ((Small.int_abs_le_two_pow (hn.add hm)).mono ?_)
  rintro i _ ⟨u, few, terms, rfl⟩
  exact (List.abs_sum_le_two_pow terms).trans (pow_le_pow_right₀ one_le_two (by omega))

/-! ### Sequences of approximations -/

theorem prec_succ : PolyU Γ.prec fun p => p.2.1.n + 1 := (Poly.un_n .var).un_succ

/-- More places: the length is the sum of the two lengths. -/
theorem prec_add (hn : PolyU Γ n) : PolyU Γ.prec fun p => p.2.1.n + n p.1 + 1 :=
  ((Poly.un_n .var).un_add hn.weaken).un_succ.resize
    (((Poly.un_n .var).leafCount.add hn.leafCount.weaken).of_le fun p => by
    simp [leafCount]
    omega)

theorem prec_succ_add (hn : PolyU Γ n) : PolyU Γ.prec fun p => p.2.1.n + 1 + n p.1 :=
  (prec_add hn).congr fun _ => congrArg UnaryNumber.mk (Nat.add_right_comm ..)

namespace PolyA

section
variable {a b : Γ.ι → ℕ → ℚ}

theorem congr (h : PolyA Γ a) (e : ∀ i k, a i k = b i k) : PolyA Γ b := Poly.congr h fun _ => e ..

local_rules [le, weaken, weakenSub, extMono] PolyA

theorem via {a : Δ.ι → ℕ → ℚ} (h : PolyA Δ a) (φ : Γ.ι → Δ.ι) (hφ : Computes Γ fun i => Δ.inp (φ i))
    (hs : PBd Γ fun i => Δ.sz (φ i)) : PolyA Γ fun i => a (φ i) := h.le (.of_sz hφ hs)

/-- At a number of places that is computed. -/
theorem «at» (h : PolyA Γ a) (hn : PolyU Γ n) : Poly Γ fun i => a i (n i) :=
  Poly.cut (β := fun _ => ℚ) (P := fun _ _ => True) h hn fun _ => trivial

theorem shift (h : PolyA Γ a) (hn : PolyU Γ n) : PolyA Γ fun i k => a i (k + n i) :=
  h.weaken.at ((Poly.un_n .var).un_add hn.weaken)

variable {a : ∀ i, α i → ℕ → ℚ} (h : PolyA (Γ.ext α P) fun p => a p.1 p.2.1)
include h

/-- The members of a family, at a precision that is computed from the given one. -/
theorem fam {n : Γ.prec.ι → ℕ} (hn : PolyU Γ.prec n) :
    Poly (Γ.prec.ext (fun p => α p.1) fun p => P p.1) fun p => a p.1.1 p.2.1 (n p.1) :=
  (h.le (Δ := Γ.prec.ext (fun p => α p.1) fun p => P p.1) (Ctx.Le.refl.ext.ext.cut .var fun p => p.2.2)).at hn.weaken

end

/-- The term of a sequence whose index is computed. -/
theorem term {a : Γ.ι → ℕ → ℕ → ℚ} (h : PolyA Γ.prec fun p => a p.1 p.2.1.n) {φ : Δ.ι → Γ.ι} (hφ : Δ.Le Γ φ)
    {j : Δ.ι → ℕ} (hj : PolyU Δ j) : PolyA Δ fun x => a (φ x) (j x) :=
  h.le (φ := fun x => ⟨φ x, ⟨j x⟩, trivial⟩) (hφ.cut (α := fun _ => UnaryNumber) (P := fun _ _ => True) hj fun _ =>
    trivial)

/-- The diagonal sequence of `HasApp.lim`. -/
theorem lim {a : Γ.ι → ℕ → ℕ → ℚ} (h : PolyA Γ.prec fun p => a p.1 p.2.1.n) :
    PolyA Γ fun i k => a i (k + 1) (k + 1) :=
  (h.term Ctx.Le.refl.ext prec_succ).at prec_succ

theorem on {_ : ∀ i, Decidable (R i)} {a b : Γ.ι → ℕ → ℚ} (ha : PolyA Γ a) (hR : ∀ i, R i) :
    PolyA Γ fun i k => if R i then a i k else b i k := ha.congr fun i _ => (ite_eq_left (hR i)).symm

theorem ofEq [∀ i, HasApp (f i)] {h : ∀ i, f i = g i} (hf : PolyA Γ fun i => app (f i)) :
    PolyA Γ fun i => @app (g i) (.ofEq (h i)) := hf

theorem ofImp [∀ i, HasApp (f i)] {h : ∀ i, R i → f i = g i} (hf : PolyA Γ fun i => app (f i)) (hR : ∀ i, R i) :
    PolyA Γ fun i => @app (g i) (.ofImp (R i) (h i)) := on hf hR

end PolyA

@[poly] theorem PolyR.of_app [∀ i, HasApp (f i)] (hf : PolyA Γ fun i => app (f i)) : PolyR Γ f := ⟨_, hf⟩

@[poly] theorem Poly.approx [∀ i, HasApp (f i)] (hf : PolyA Γ fun i => QL.app (f i)) (hn : PolyU Γ n) :
    Poly Γ fun i => QL.app (f i) (n i) := hf.at hn

attribute [local poly] scaled_self

/-! ### Rational numbers and case distinctions -/

namespace PolyA

@[poly] theorem ratCast (h : Poly Γ q) : PolyA Γ fun i => app (q i) := h.weaken

@[poly] theorem intCast (h : Poly Γ z) : PolyA Γ fun i => app (z i) := h.rat_intCast.weaken

@[poly] theorem natCast (h : Poly Γ n) : PolyA Γ fun i => app (n i) := h.rat_natCast.weaken

@[poly] theorem zero : PolyA Γ fun _ => app 0 := Poly.const (0 : ℚ)

@[poly] theorem one : PolyA Γ fun _ => app 1 := Poly.const (1 : ℚ)

@[poly] theorem ofNat (c : ℕ) [c.AtLeastTwo] : PolyA Γ fun _ => app ofNat(c) := natCast (.const c)

@[poly] theorem ofScientific (m : ℕ) (s : Bool) (e : ℕ) : PolyA Γ fun _ => app (OfScientific.ofScientific m s e) :=
  ratCast (.const _)

@[poly high] theorem invRat (h : Poly Γ q) : PolyA Γ fun i => app (q i : ℝ)⁻¹ := ratCast h.rat_inv

@[poly high] theorem invNat (h : Poly Γ n) : PolyA Γ fun i => app (n i : ℝ)⁻¹ := invRat h.rat_natCast

theorem invOfNat (c : ℕ) [c.AtLeastTwo] : PolyA Γ fun _ => app (ofNat(c) : ℝ)⁻¹ := invNat (.const c)

@[poly] theorem dite [∀ i, Decidable (R i)] {f : ∀ i, R i → ℝ} {g : ∀ i, ¬R i → ℝ} [∀ i h, HasApp (f i h)]
    [∀ i h, HasApp (g i h)] (h : Poly Γ R) (hf : PolyA (Γ.sub R) fun p => app (f p.1 p.2))
    (hg : PolyA (Γ.sub fun i => ¬R i) fun p => app (g p.1 p.2)) :
    PolyA Γ fun i => app (dite (R i) (f i) (g i)) := by
  have swap (R : Γ.ι → Prop) : (Γ.prec.sub fun p => R p.1).Le (Γ.sub R).prec fun p => ⟨⟨p.1.1, p.2⟩, p.1.2⟩ := .swap
  exact h.weaken.dite (f := fun (p : Γ.prec.ι) h => app (f p.1 h) p.2.1.n)
    (g := fun (p : Γ.prec.ι) h => app (g p.1 h) p.2.1.n) (Poly.le hf (swap R) :) (Poly.le hg (swap _) :)

@[poly] theorem ite [∀ i, HasApp (f i)] [∀ i, HasApp (g i)] [∀ i, Decidable (R i)] (h : Poly Γ R)
    (hf : PolyA (Γ.sub R) fun p => app (f p.1))
    (hg : PolyA (Γ.sub fun i => ¬R i) fun p => app (g p.1)) : PolyA Γ fun i => app (if R i then f i else g i) :=
  dite (f := fun i _ => f i) (g := fun i _ => g i) h hf hg

/-! ### The size of a number -/

variable [∀ i, HasApp (f i)]

/-- Approximations with `c` more places than are asked for are as long as the number and the precision say. -/
theorem dyadic {z : Γ.ι → ℕ → ℤ} {c : Γ.ι → ℕ} (hz : Poly Γ.prec fun p => z p.1 p.2.1.n) (hc : PolyU Γ c)
    (e : ∀ i k, app (f i) k = z i k / 2 ^ (k + c i + 1)) (h : PExp Γ f) :
    PolyA Γ fun i => app (f i) := by
  obtain ⟨m, hm, le⟩ := h
  have places := prec_add hc
  have num_le (i k) : |z i k| ≤ 2 ^ (m i + 1 + (k + c i + 1)) := by
    have quot_le : |(app (f i) k : ℝ)| ≤ 2 ^ (m i + 1) := norm_le_two_pow_succ (E := ℝ) (app_spec ..) (le i)
    rw [e] at quot_le
    logs
  have num : Poly Γ.prec fun p => z p.1 p.2.1.n :=
    hz.resize_small (.int_abs_le_two_pow ((hm.weaken.add (.const 1)).add places.bd)) fun p => num_le ..
  have den : Poly Γ.prec fun p => 2 ^ (p.2.1.n + c p.1 + 1) :=
    ((Poly.const 2).nat_pow places).resize_small (.nat_le_two_pow places.bd) fun _ => le_rfl
  have short : PBd Γ.prec fun p => 2 * m p.1 + 4 * (p.2.1.n + c p.1 + 1) + 11 := by poly [places.bd]
  refine ((num.rat_mkRat den).resize (short.of_le fun p => (leafCount_mkRat_le ..).trans ?_)).congr fun p => ?_
  · have natAbs_le : (z p.1 p.2.1.n).natAbs ≤ 2 ^ (m p.1 + 1 + (p.2.1.n + c p.1 + 1)) := by
      exact_mod_cast (Int.natCast_natAbs _).trans_le (num_le p.1 p.2.1.n)
    have size_le := Nat.size_le_size natAbs_le
    rw [Nat.size_pow] at size_le ⊢
    omega
  · simp [e, Rat.mkRat_eq_div]

variable (hf : PolyA Γ fun i => app (f i))
include hf

@[poly] theorem neg : PolyA Γ fun i => app (-f i) := Poly.rat_neg hf

@[poly] theorem max [∀ i, HasApp (g i)] (hg : PolyA Γ fun i => app (g i)) : PolyA Γ fun i => app (max (f i) (g i)) :=
  Poly.rat_max hf hg

@[poly] theorem abs : PolyA Γ fun i => app |f i| := hf.max hf.neg

theorem _root_.QL.poly_appUp (hn : PolyU Γ n) : Poly Γ fun i => appUp (f i) (n i) := by
  have := hf.at hn
  poly [appUp]

theorem expAbove : PolyU Γ fun i => expAbove (f i) := by
  have first : Poly Γ fun i => app (f i) 0 := hf.at (.un_const 0)
  refine .of_bd (poly_appUp hf.abs (.un_const 0)).rat_natCeil.nat_size
    ((first.leafCount.add (.const 4)).of_le fun i => expAbove_le (m := _ + 1) ?_)
  exact norm_le_two_pow_succ (E := ℝ) ((abs_sub_comm ..).trans_le (app_spec (f i) 0)) (cast_abs_le_of_leafCount le_rfl)

theorem pexp : PExp Γ f := ⟨_, hf.expAbove.bd, fun _ => le_expAbove _⟩

/-- With a bound that is known. -/
theorem expAbove_of_le (h : PExp Γ f) : PolyU Γ fun i => QL.expAbove (f i) :=
  have ⟨_, hm, le⟩ := h
  hf.expAbove.resize_small (.un (hm.add (.const 3))) fun i => expAbove_le (le i)

theorem natAbove (h : PBd Γ fun i => ⌈f i⌉₊) : PolyU Γ fun i => natAbove (f i) :=
  .of_bd (poly_appUp hf (.un_const 0)).rat_natCeil ((h.add (.const 2)).of_le fun _ => natAbove_le _)

private theorem expBelow_of_le {m : Γ.ι → ℕ} (hm : PBd Γ m) (le : ∀ i, 2⁻¹ ^ m i ≤ |f i|) :
    PolyU Γ fun i => expBelow (f i) :=
  Poly.un_sInf (fun i => exists_le_app (abs_pos.1 (lt_of_lt_of_le (by positivity) (le i))))
    ((hm.add (.const 2)).of_le fun i => Nat.sInf_le (le_app_of_le (le i))) (by poly)

theorem expBelow (h0 : ∀ i, f i ≠ 0) (h : PLog Γ f) : PolyU Γ fun i => expBelow (f i) :=
  have ⟨_, hm, mem⟩ := h.exists_pow
  hf.expBelow_of_le hm fun i => (mem i (h0 i)).1

end PolyA

/-- The logarithm of a number that is bounded below. -/
theorem PLog.of_rat_le [∀ i, HasApp (f i)] (hf : PolyA Γ fun i => app (f i)) (hq : Poly Γ q) (h0 : ∀ i, 0 < q i)
    (h : ∀ i, q i ≤ |f i|) : PLog Γ f := by
  obtain ⟨m, hm, mem⟩ := (ratCast hq).exists_pow
  have pos i : (0 : ℝ) < q i := mod_cast h0 i
  exact of_between hm (fun i => (mem i (pos i).ne').1.trans ((abs_of_pos (pos i)).trans_le (h i))) hf.pexp

@[poly] theorem PLog.of_one_le [∀ i, HasApp (f i)] (hf : PolyA Γ fun i => app (f i)) (h : ∀ i, 1 ≤ |f i|) :
    PLog Γ f :=
  of_between (.const 0) (by simpa using h) hf.pexp

/-! ### Arithmetic -/

namespace PolyA

section
variable [∀ i, HasApp (f i)] [∀ i, HasApp (g i)] (hf : PolyA Γ fun i => app (f i))
include hf

private theorem inv_of (h0 : ∀ i, f i ≠ 0) (below : PolyU Γ fun i => QL.expBelow (f i)) :
    PolyA Γ fun i => app (f i)⁻¹ :=
  on ((invRat (hf.weaken.at (prec_succ_add (below.un_add below).un_succ))).at prec_succ) h0

@[poly] theorem inv (h0 : ∀ i, f i ≠ 0) (h : PLog Γ f) : PolyA Γ fun i => app (f i)⁻¹ :=
  hf.inv_of h0 (hf.expBelow h0 h)

theorem inv_of_le (hq : Poly Γ q) (h0 : ∀ i, 0 < q i) (h : ∀ i, q i ≤ |f i|) : PolyA Γ fun i => app (f i)⁻¹ :=
  hf.inv (fun i => abs_pos.1 ((Rat.cast_pos.2 (h0 i)).trans_le (h i))) (PLog.of_rat_le hf hq h0 h)

theorem inv_of_one_le (h : ∀ i, 1 ≤ f i) : PolyA Γ fun i => app (f i)⁻¹ :=
  hf.inv_of (fun i => (one_pos.trans_le (h i)).ne') (hf.expBelow_of_le (.const 0) fun i => by
    simpa using (h i).trans (le_abs_self _))

theorem pow_of (he : PolyU Γ fun i => QL.expAbove (f i)) (hn : PolyU Γ n) : PolyA Γ fun i => app (f i ^ n i) := by
  have extra : PolyU Γ fun i => (QL.expAbove (f i) + 2) * n i := he.un_succ.un_succ.un_mul hn
  refine dyadic (z := fun i k => scaled (k + 1) (app (f i) (k + 1 + (QL.expAbove (f i) + 2) * n i) ^ n i))
    (scaled_pow (hf.weaken.at (prec_succ_add extra)) hn.weaken prec_succ) (.un_const 0) (fun i k => ?_)
    (PExp.pow ⟨_, he.bd, fun _ => le_expAbove _⟩ hn.bd)
  change toPlaces (k + 1) (∏ _ ∈ Finset.range (n i), app (f i) _) = _
  rw [Finset.prod_const, Finset.card_range, toPlaces_eq]

@[poly] theorem pow (hn : PolyU Γ n) : PolyA Γ fun i => app (f i ^ n i) := hf.pow_of hf.expAbove hn

theorem pow_of_le (c : ℕ) (le : ∀ i, |f i| ≤ 2 ^ c) (hn : PolyU Γ n) : PolyA Γ fun i => app (f i ^ n i) :=
  hf.pow_of (hf.expAbove_of_le (.of_abs_le c le)) hn

omit hf in
@[poly high] theorem sqrtRat (h : Poly Γ q) : PolyA Γ fun i => app √(q i) := by
  change Poly Γ.prec fun p => (⌊q p.1 * 4 ^ p.2.1.n⌋₊.sqrt : ℚ) / 2 ^ p.2.1.n
  poly

@[poly] theorem sqrt : PolyA Γ fun i => app √(f i) := by
  refine dyadic (z := fun i k => (scaled ((k + 1) * 2) (app (f i) ((k + 1) * 2))).toNat.sqrt) (by poly) (.un_const 0)
    (fun i k => ?_) ⟨_, hf.expAbove.bd, fun i => ?_⟩
  · rw [scaled, pow_mul', Int.floor_toNat]
    norm_num
    rfl
  · rw [abs_of_nonneg (sqrt_nonneg _), sqrt_le_left (by positivity)]
    exact (le_abs_self _).trans ((le_expAbove _).trans (le_self_pow₀ (one_le_pow₀ one_le_two) two_ne_zero))

theorem mul_of (hg : PolyA Γ fun i => app (g i)) (he : PolyU Γ fun i => QL.expAbove (f i))
    (he' : PolyU Γ fun i => QL.expAbove (g i)) : PolyA Γ fun i => app (f i * g i) := by
  have extra : PolyU Γ fun i => QL.expAbove (f i) + QL.expAbove (g i) + 2 := (he.un_add he').un_add (.un_const 2)
  exact dyadic (z := fun i k => scaled (k + 1) (app (f i) (k + 1 + (QL.expAbove (f i) + QL.expAbove (g i) + 2)) *
      app (g i) (k + 1 + (QL.expAbove (f i) + QL.expAbove (g i) + 2))))
    (scaled_mul (hf.weaken.at (prec_succ_add extra)) (hg.weaken.at (prec_succ_add extra)) prec_succ)
    (.un_const 0) (fun _ _ => rfl) (PExp.mul ⟨_, he.bd, fun _ => le_expAbove _⟩ ⟨_, he'.bd, fun _ => le_expAbove _⟩)

@[poly high] theorem div_natCast (hn : Poly Γ n) : PolyA Γ fun i => app (f i / n i) := by
  refine hf.mul_of (invNat hn) hf.expAbove ((invNat hn).expAbove_of_le (.of_abs_le 0 fun i => ?_))
  rw [abs_inv, Nat.abs_cast, pow_zero]
  exact Nat.cast_inv_le_one _

section
variable (hg : PolyA Γ fun i => app (g i))
include hg

@[poly] theorem add : PolyA Γ fun i => app (f i + g i) := Poly.rat_add (hf.weaken.at prec_succ) (hg.weaken.at prec_succ)

@[poly] theorem sub : PolyA Γ fun i => app (f i - g i) := hf.add hg.neg

@[poly] theorem mul : PolyA Γ fun i => app (f i * g i) := hf.mul_of hg hf.expAbove hg.expAbove

theorem mul_of_le (c : ℕ) (le : ∀ i, |g i| ≤ 2 ^ c) : PolyA Γ fun i => app (f i * g i) :=
  hf.mul_of hg hf.expAbove (hg.expAbove_of_le (.of_abs_le c le))

@[poly] theorem min : PolyA Γ fun i => app (min (f i) (g i)) := (hf.neg.max hg.neg).neg

end

@[poly] theorem projIcc {a b : Γ.ι → ℝ} [∀ i, HasApp (a i)] [∀ i, HasApp (b i)] {h : ∀ i, a i ≤ b i}
    (ha : PolyA Γ fun i => app (a i)) (hb : PolyA Γ fun i => app (b i)) :
    PolyA Γ fun i => app (Set.projIcc (a i) (b i) (h i) (f i) : ℝ) := ha.max (hb.min hf)

@[poly] theorem div {g : Γ.ι → ℝ} [∀ i, HasApp (g i)⁻¹] (hg : PolyA Γ fun i => app (g i)⁻¹) :
    PolyA Γ fun i => app (f i / g i) := hf.mul hg

end

/-! ### Sums, products, maxima -/

section
variable {f : ∀ i, α i → ℝ} [∀ i a, HasApp (f i a)]

theorem list_sum_small {l : ∀ i, List (α i)} (hl : Poly Γ l) (hn : PolyU Γ fun i => (l i).length)
    (hs : Small Γ α fun i a => a ∈ l i) (hf : PolyA (Γ.ext α fun i a => a ∈ l i) fun p => app (f p.1 p.2.1)) :
    PolyA Γ fun i => app ((l i).map (f i)).sum := by
  obtain ⟨_, hm, le⟩ := hf.expAbove.bd.of_ext hs
  have places := prec_add hn
  have terms := scaled_self (hf.fam (a := fun i a => app (f i a)) places) places.weaken
  refine dyadic (z := fun i k => ((l i).map fun a =>
      scaled (k + (l i).length + 1) (app (f i a) (k + (l i).length + 1))).sum)
    (int_sum hl.weaken hn.bd.weaken hs.weaken terms) hn (fun _ _ => rfl) ⟨_, hn.bd.add hm, fun i => ?_⟩
  rw [← List.length_map (f i)]
  exact List.abs_sum_le_two_pow (List.forall_mem_map.2 fun a ha =>
    (le_expAbove _).trans (pow_le_pow_right₀ one_le_two (le i a ha)))

section
variable {s : ∀ i, Finset (α i)} (hs : Poly Γ s)
  (hf : PolyA (Γ.ext α fun i a => a ∈ s i) fun p => app (f p.1 p.2.1))
include hs hf

theorem sum_small (hn : PolyU Γ fun i => (s i).card) (small : Small Γ α fun i a => a ∈ s i) :
    PolyA Γ fun i => app (∑ a ∈ s i, f i a) := by
  refine (list_sum_small hs.finset_elems (hn.congr fun _ => by simp) (small.mono fun _ _ => mem_elems.1)
    (hf.extMono fun _ _ => mem_elems.1)).congr fun i k => ?_
  change ((List.sum _ : ℤ) : ℚ) / _ = ((Finset.sum _ _ : ℤ) : ℚ) / _
  rw [sum_elems, length_elems]

@[poly] theorem sum : PolyA Γ fun i => app (∑ a ∈ s i, f i a) := by
  exact sum_small hs hf hs.finset_card (.mem_finset hs)

@[poly] theorem prod : PolyA Γ fun i => app (∏ a ∈ s i, f i a) := by
  have above : PolyU Γ fun i => QL.expAbove (∑ a ∈ s i, |f i a|) := (sum (f := fun i a => |f i a|) hs hf.abs).expAbove
  have places : PolyU Γ.prec fun p => p.2.1.n + 1 + (QL.expAbove (∑ a ∈ s p.1, |f p.1 a|) + 2) * (s p.1).card := by
    poly
  refine dyadic (z := fun i k => scaled (k + 1)
      (∏ a ∈ s i, app (f i a) (k + 1 + (QL.expAbove (∑ a ∈ s i, |f i a|) + 2) * (s i).card) : ℚ))
    (scaled_self ?_ prec_succ) (.un_const 0) (fun _ _ => rfl) ⟨_, above.bd.mul hs.finset_card.bd, fun i => ?_⟩
  · exact .finset_prod (.const 1) hs.weaken (hf.fam (a := fun i a => app (f i a)) places)
  rw [Finset.abs_prod, pow_mul, ← Finset.prod_const]
  refine Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun a ha => ?_
  calc |f i a| ≤ ∑ a ∈ s i, |f i a| := Finset.single_le_sum (f := fun a => |f i a|) (fun _ _ => abs_nonneg _) ha
    _ ≤ 2 ^ QL.expAbove (∑ a ∈ s i, |f i a|) := (le_abs_self _).trans (le_expAbove _)

end

end

/-! ### Series -/

theorem sum_range {a : Γ.ι → ℕ → ℝ} [∀ i j, HasApp (a i j)] (ha : PolyA Γ.prec fun p => app (a p.1 p.2.1.n))
    (hn : PolyU Γ n) (h : PExp Γ fun i => ∑ j ∈ Finset.range (n i), a i j) :
    PolyA Γ fun i => app (∑ j ∈ Finset.range (n i), a i j) := by
  have places := prec_add hn
  have num : Poly Γ.prec fun p => (((List.range (n p.1)).map UnaryNumber.mk).map fun u =>
      scaled (p.2.1.n + n p.1 + 1) (app (a p.1 u.n) (p.2.1.n + n p.1 + 1))).sum :=
    int_sum hn.weaken.un_range (hn.bd.weaken.of_le (by simp)) (Poly.small_range hn.weaken) (scaled_self
      ((ha.term (a := fun i j => app (a i j)) Ctx.Le.refl.ext.ext (.un_n .var)).at places.weaken) places.weaken)
  refine dyadic (z := fun i k => ∑ j ∈ Finset.range (n i), appScaled (a i j) (k + n i))
    (num.congr fun _ => ?_) hn (fun i k => ?_) h
  · rw [List.map_map]
    rfl
  · change ((Finset.sum _ _ : ℤ) : ℚ) / _ = _
    rw [Finset.card_range]

theorem series {a : Γ.ι → ℕ → ℝ} [∀ i j, HasApp (a i j)] {hs : ∀ i, HasSum (a i) (f i)}
    {h : ∀ i j, n i ≤ j → |a i j| ≤ 2⁻¹ ^ j} (ha : PolyA Γ.prec fun p => app (a p.1 p.2.1.n)) (hn : PolyU Γ n)
    (bound : PExp Γ f) : PolyA Γ fun i => @app (f i) (.series (a i) (n i) (hs i) (h i)) := by
  have partialSums : PolyA Γ.prec fun p => app (∑ j ∈ Finset.range (n p.1 + p.2.1.n + 1), a p.1 j) :=
    sum_range (a := fun p : Γ.prec.ι => a p.1) (ha.term (a := fun i j => app (a i j)) Ctx.Le.refl.ext.ext (.un_n .var))
      ((prec_add hn).congr fun _ => congrArg (UnaryNumber.mk <| · + 1) (add_comm ..))
      (bound.weaken.near fun p => Real.abs_sum_range_sub_le (hs p.1) (h p.1) _)
  exact lim (a := fun i k => app (∑ j ∈ Finset.range (n i + k + 1), a i j)) partialSums

end PolyA

local_rules [congr, weaken, weakenSub] PolyR

attribute [poly high] PolyA.invOfNat
attribute [poly low] PolyA.ofEq

end QL
