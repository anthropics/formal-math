/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Data.Height.Matrix
public import QL.Data.Ring.Basic
public import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Matrix.Rank

/-! # Heights along a formula

The judgments `LowElt`, `LowVec` and `Low` bound the height of an element, a vector and a matrix; `poly` proves them
along a formula, where heights add. The rules that compute a value read its size off its height. -/

public section

namespace QL

open Matrix

variable {Γ : Ctx} {J K L M R : Γ.ι → Type} [∀ i, CommRing (R i)] [∀ i, Enc (R i)] [∀ i, Height (R i)]

variable (Γ) in
/-- The heights of the sets `S i` are polynomially bounded. -/
@[expose] def LowOn (S : ∀ i, R i → Prop) : Prop := Γ.Bdd fun i m => HtOn m (S i)

variable (Γ) in
/-- The heights of the matrices `A i` are polynomially bounded: `LowOn` for the sets of their entries. -/
@[expose] def Low (A : ∀ i, Matrix (J i) (K i) (R i)) : Prop := Γ.Bdd fun i m => Ht m (A i)

variable (Γ) in
/-- The heights of the elements `x i` are polynomially bounded. -/
@[expose] def LowElt (x : ∀ i, R i) : Prop := LowOn Γ fun i => (· = x i)

variable (Γ) in
/-- The heights of the vectors `u i` are polynomially bounded. -/
@[expose] def LowVec (u : ∀ i, J i → R i) : Prop := LowOn Γ fun i x => ∃ j, x = u i j

namespace LowOn

variable {S S' : ∀ i, R i → Prop}

local_rules [le] LowOn

/-- The better of two bounds for the height. -/
theorem better (h h' : LowOn Γ S) : LowOn Γ S :=
  h.map₂ h' (fun _ _ _ => .min) .min

theorem mono (h : LowOn Γ S) (e : ∀ i x, S' i x → S i x) : LowOn Γ S' := h.imp fun i _ ht => ht.mono (e i)

theorem small (h : LowOn Γ S) (h1 : Poly Γ fun i => (1 : R i)) : Small Γ R S :=
  have ⟨_, hm, ht⟩ := h
  .htOn h1 hm ht

theorem union (h : LowOn Γ S) (h' : LowOn Γ S') : LowOn Γ fun i x => S i x ∨ S' i x :=
  h.map₂ h' (fun _ _ _ => .union) .add

theorem mul (h : LowOn Γ S) (h' : LowOn Γ S') : LowOn Γ fun i x => ∃ y z, S i y ∧ S' i z ∧ x = y * z :=
  h.map₂ h' (fun _ _ _ => .mul) .add

theorem add (h : LowOn Γ S) (h' : LowOn Γ S') : LowOn Γ fun i x => ∃ y z, S i y ∧ S' i z ∧ x = y + z :=
  h.map₂ h' (fun _ _ _ => .add) fun hm hn => (hm.add hn).add (.const 1)

theorem sub (h : LowOn Γ S) (h' : LowOn Γ S') : LowOn Γ fun i x => ∃ y z, S i y ∧ S' i z ∧ x = y - z :=
  h.map₂ h' (fun _ _ _ => .sub) fun hm hn => (hm.add hn).add (.const 1)

theorem sum [∀ i, Fintype (J i)] (h : LowOn Γ S) (hJ : PBd Γ fun i => Fintype.card (J i)) :
    LowOn Γ fun i x => ∃ (s : Finset (J i)) (f : J i → R i), (∀ j ∈ s, S i (f j)) ∧ x = ∑ j ∈ s, f j := by
  refine h.map (fun i _ ht => (ht.sum _).mono ?_) hJ.lg.add
  rintro _ ⟨s, f, hf, rfl⟩
  refine ⟨s.toList.map f, ?_, by simpa using hf, by simp⟩
  simpa using s.card_le_univ.trans (Nat.lt_size_self _).le

theorem dot [∀ i, Fintype (K i)] (h : LowOn Γ S) (h' : LowOn Γ S') (hK : PBd Γ fun i => Fintype.card (K i)) :
    LowOn Γ fun i x => ∃ u v : K i → R i, (∀ j, S i (u j)) ∧ (∀ j, S' i (v j)) ∧ x = u ⬝ᵥ v :=
  ((h.mul h').sum hK).mono fun _ _ ⟨_, _, hu, hv, e⟩ => ⟨.univ, _, fun j _ => ⟨_, _, hu j, hv j, rfl⟩, e⟩

end LowOn

section
variable {x y : ∀ i, R i} {u v : ∀ i, J i → R i} {w : ∀ i, K i → R i} {A : ∀ i, Matrix (J i) (K i) (R i)} {n : Γ.ι → ℕ}

local_rules [le] LowElt LowVec

/-! ## Elements -/

namespace LowElt

theorem better (h h' : LowElt Γ x) : LowElt Γ x := LowOn.better h h'

/-- The size of an element bounds its height. -/
@[poly low] theorem of_poly (hx : Poly Γ x) : LowElt Γ x := ⟨_, hx.leafCount, fun _ => .elem _⟩

@[poly] theorem sub (hx : LowElt Γ x) (hy : LowElt Γ y) : LowElt Γ fun i => x i - y i :=
  (LowOn.sub hx hy).mono fun _ _ e => ⟨_, _, rfl, rfl, e⟩

@[poly] theorem mul (hx : LowElt Γ x) (hy : LowElt Γ y) : LowElt Γ fun i => x i * y i :=
  (LowOn.mul hx hy).mono fun _ _ e => ⟨_, _, rfl, rfl, e⟩

@[poly] theorem pow (hx : LowElt Γ x) (hn : PBd Γ n) : LowElt Γ fun i => x i ^ n i :=
  have ⟨_, hm, ht⟩ := hx
  ⟨_, hn.mul hm, fun i => ((ht i).prod (n i)).mono fun _ e =>
    ⟨.replicate (n i) (x i), by simp, fun _ => List.eq_of_mem_replicate, by simpa using e⟩⟩

@[poly] theorem natCast (hn : Poly Γ n) : LowElt Γ fun i => (n i : R i) :=
  ⟨_, hn.leafCount, fun i => (HtOn.natCast (lt_two_pow_leafCount (n i)).le).mono fun _ e => ⟨_, le_rfl, e⟩⟩

@[poly] theorem ofNat {c : ℕ} [c.AtLeastTwo] : LowElt Γ fun i => (ofNat(c) : R i) := natCast (.const c)

@[poly] theorem ratCast {F : Γ.ι → Type} [∀ i, Field (F i)] [∀ i, Enc (F i)] [∀ i, Height (F i)] {q : Γ.ι → ℚ}
    (hq : Poly Γ q) : LowElt Γ fun i => (q i : F i) := ⟨_, hq.leafCount, fun _ => .ratCast _⟩

@[poly] theorem dotProduct [∀ i, Fintype (J i)] (hu : LowVec Γ u) (hv : LowVec Γ v)
    (hJ : PBd Γ fun i => Fintype.card (J i)) : LowElt Γ fun i => u i ⬝ᵥ v i :=
  (LowOn.dot hu hv hJ).mono fun _ _ e => ⟨_, _, (⟨·, rfl⟩), (⟨·, rfl⟩), e⟩

@[poly] theorem neg (hx : LowElt Γ x) : LowElt Γ fun i => -x i := by
  simpa using (natCast (R := R) (.const 0)).sub hx

@[poly] theorem det [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)] {Q : ∀ i, Matrix (J i) (J i) (R i)} (h : Low Γ Q)
    (hJ : PBd Γ fun i => Fintype.card (J i)) : LowElt Γ fun i => (Q i).det :=
  h.map (fun _ _ ht => ht.dets.mono fun _ e => ⟨_, .refl _, e⟩) fun hm => hJ.mul (hm.add hJ)

end LowElt

/-! ## Vectors -/

namespace LowVec

theorem better (h h' : LowVec Γ u) : LowVec Γ u := LowOn.better h h'

/-- The size of a vector bounds its height. -/
@[poly low] theorem of_poly [∀ i, Enumeration (J i)] [∀ i, Enc (J i)] (hu : Poly Γ u) : LowVec Γ u :=
  ⟨_, hu.leafCount, fun _ => .values _⟩

@[poly] theorem sub (hu : LowVec Γ u) (hv : LowVec Γ v) : LowVec Γ fun i => u i - v i :=
  (LowOn.sub hu hv).mono fun _ _ ⟨j, e⟩ => ⟨_, _, ⟨j, rfl⟩, ⟨j, rfl⟩, e⟩

@[poly] theorem smul (hx : LowElt Γ x) (hu : LowVec Γ u) : LowVec Γ fun i => x i • u i :=
  (LowOn.mul hx hu).mono fun _ _ ⟨j, e⟩ => ⟨_, _, rfl, ⟨j, rfl⟩, e⟩

@[poly] theorem mulVec [∀ i, Fintype (K i)] (hA : Low Γ A) (hw : LowVec Γ w) (hK : PBd Γ fun i => Fintype.card (K i)) :
    LowVec Γ fun i => A i *ᵥ w i :=
  (LowOn.dot hA hw hK).mono fun i _ ⟨j, e⟩ => ⟨A i j, _, (⟨j, ·, rfl⟩), (⟨·, rfl⟩), e⟩

@[poly] theorem row {j : ∀ i, J i} (hA : Low Γ A) : LowVec Γ fun i => (A i).row (j i) :=
  LowOn.mono hA fun i _ ⟨k, e⟩ => ⟨j i, k, e⟩

@[poly] theorem col {k : ∀ i, K i} (hA : Low Γ A) : LowVec Γ fun i => (A i).col (k i) :=
  LowOn.mono hA fun i _ ⟨j, e⟩ => ⟨j, k i, e⟩

@[poly] theorem neg (hu : LowVec Γ u) : LowVec Γ fun i => -u i :=
  LowOn.mono (hu.imp fun _ _ => HtOn.neg) fun _ _ ⟨j, e⟩ => ⟨_, ⟨j, rfl⟩, e⟩

@[poly] theorem add (hu : LowVec Γ u) (hv : LowVec Γ v) : LowVec Γ fun i => u i + v i :=
  (LowOn.add hu hv).mono fun _ _ ⟨j, e⟩ => ⟨_, _, ⟨j, rfl⟩, ⟨j, rfl⟩, e⟩

@[poly] theorem vecMul [∀ i, Fintype (J i)] (hu : LowVec Γ u) (hA : Low Γ A) (hJ : PBd Γ fun i => Fintype.card (J i)) :
    LowVec Γ fun i => u i ᵥ* A i :=
  (LowOn.dot hu hA hJ).mono fun i _ ⟨k, e⟩ => ⟨_, (A i · k), (⟨·, rfl⟩), (⟨·, k, rfl⟩), e⟩

end LowVec

end

/-! ## Matrices -/

namespace Low

variable {A A' : ∀ i, Matrix (J i) (K i) (R i)} {B : ∀ i, Matrix (K i) (L i) (R i)} {n : Γ.ι → ℕ}

local_rules [le] Low

theorem better (h h' : Low Γ A) : Low Γ A := LowOn.better h h'

/-- A matrix all of whose entries occur in `A`. -/
theorem sub {C : ∀ i, Matrix (L i) (M i) (R i)} (h : Low Γ A) (e : ∀ i j k, ∃ j' k', C i j k = A i j' k') : Low Γ C :=
  LowOn.mono h fun i _ ⟨j, k, e'⟩ => e' ▸ e i j k

/-- A matrix whose entries are those of `A` or zero. -/
theorem or_zero (h : Low Γ A) (e : ∀ i j k, A' i j k = A i j k ∨ A' i j k = 0) : Low Γ A' :=
  h.imp fun i _ ht => Ht.patched ht fun j k => (e i j k).imp_right .inr

@[poly] theorem transpose (h : Low Γ A) : Low Γ fun i => (A i)ᵀ := h.sub fun _ j k => ⟨k, j, rfl⟩

@[poly] theorem submatrix {e : ∀ i, L i → J i} {e' : ∀ i, M i → K i} (h : Low Γ A) :
    Low Γ fun i => (A i).submatrix (e i) (e' i) := h.sub fun _ _ _ => ⟨_, _, rfl⟩

section Blocks
variable {Ω : ∀ i, Matrix (J i ⊕ K i) (L i ⊕ M i) (R i)} (h : Low Γ Ω)
include h

@[poly] theorem toBlocks₁₁ : Low Γ fun i => (Ω i).toBlocks₁₁ := h.sub fun _ _ _ => ⟨_, _, rfl⟩

end Blocks

@[poly] theorem zero : Low Γ fun i => (0 : Matrix (J i) (K i) (R i)) :=
  ⟨_, .const 0, fun _ => ht_iff.2 ⟨1, one_pos, le_rfl, fun _ _ => .zero⟩⟩

@[poly] theorem one [∀ i, DecidableEq (J i)] : Low Γ fun i => (1 : Matrix (J i) (J i) (R i)) :=
  ⟨_, .const 0, fun _ => .one⟩

@[poly] theorem fromRows {B : ∀ i, Matrix (L i) (K i) (R i)} (hA : Low Γ A) (hB : Low Γ B) :
    Low Γ fun i => (A i).fromRows (B i) :=
  (LowOn.union hA hB).mono fun _ _ ⟨j, k, e⟩ =>
    match j, e with | .inl j, e => .inl ⟨j, k, e⟩ | .inr j, e => .inr ⟨j, k, e⟩

@[poly] theorem fromBlocks {B : ∀ i, Matrix (J i) (M i) (R i)} {C : ∀ i, Matrix (L i) (K i) (R i)}
    {D : ∀ i, Matrix (L i) (M i) (R i)} (hA : Low Γ A) (hB : Low Γ B) (hC : Low Γ C) (hD : Low Γ D) :
    Low Γ fun i => Matrix.fromBlocks (A i) (B i) (C i) (D i) := by
  refine ((LowOn.union hA hB).union (LowOn.union hC hD)).mono ?_
  rintro _ _ ⟨j | j, k | k, rfl⟩
  exacts [.inl (.inl ⟨j, k, rfl⟩), .inl (.inr ⟨j, k, rfl⟩), .inr (.inl ⟨j, k, rfl⟩), .inr (.inr ⟨j, k, rfl⟩)]

@[poly] theorem add (h : Low Γ A) (h' : Low Γ A') : Low Γ fun i => A i + A' i :=
  (LowOn.add h h').mono fun _ _ ⟨j, l, e⟩ => ⟨_, _, ⟨j, l, rfl⟩, ⟨j, l, rfl⟩, e⟩

@[poly] theorem matrix_sub (h : Low Γ A) (h' : Low Γ A') : Low Γ fun i => A i - A' i :=
  (LowOn.sub h h').mono fun _ _ ⟨j, l, e⟩ => ⟨_, _, ⟨j, l, rfl⟩, ⟨j, l, rfl⟩, e⟩

@[poly] theorem neg (h : Low Γ A) : Low Γ fun i => -A i :=
  LowOn.mono (h.imp fun _ _ => HtOn.neg) fun _ _ ⟨j, l, e⟩ => ⟨_, ⟨j, l, rfl⟩, e⟩

@[poly] theorem kronecker {B : ∀ i, Matrix (L i) (M i) (R i)} (hA : Low Γ A) (hB : Low Γ B) :
    Low Γ fun i => kroneckerMap (· * ·) (A i) (B i) :=
  (LowOn.mul hA hB).mono fun _ _ ⟨j, l, e⟩ => ⟨_, _, ⟨j.1, l.1, rfl⟩, ⟨j.2, l.2, rfl⟩, e⟩

theorem smul {x : ∀ i, R i} (hx : Poly Γ x) (h : Low Γ A) : Low Γ fun i => x i • A i :=
  h.map (fun _ _ => .smul _) hx.leafCount.add

section
variable {x : ∀ i, R i} {u v : ∀ i, J i → R i} {w : ∀ i, K i → R i}

@[poly] theorem matrix_smul (hx : LowElt Γ x) (hA : Low Γ A) : Low Γ fun i => x i • A i :=
  (LowOn.mul hx hA).mono fun _ _ ⟨j, l, e⟩ => ⟨_, _, rfl, ⟨j, l, rfl⟩, e⟩

@[poly] theorem vecMulVec (hu : LowVec Γ u) (hw : LowVec Γ w) : Low Γ fun i => vecMulVec (u i) (w i) :=
  (LowOn.mul hu hw).mono fun _ _ ⟨j, l, e⟩ => ⟨_, _, ⟨j, rfl⟩, ⟨l, rfl⟩, e⟩

@[poly] theorem two_rows (hu : LowVec Γ u) (hv : LowVec Γ v) : Low Γ fun i => of ![u i, v i] :=
  (LowOn.union hu hv).mono fun _ _ ⟨j, l, e⟩ => by fin_cases j; exacts [.inl ⟨l, e⟩, .inr ⟨l, e⟩]

@[poly] theorem replicateRow (hu : LowVec Γ u) : Low Γ fun i => replicateRow (L i) (u i) :=
  LowOn.mono hu fun _ _ ⟨_, l, e⟩ => ⟨l, e⟩

end

@[poly] theorem mul [∀ i, Fintype (K i)] (h : Low Γ A) (h' : Low Γ B) (hK : PBd Γ fun i => Fintype.card (K i)) :
    Low Γ fun i => A i * B i :=
  (LowOn.dot h h' hK).mono fun i _ ⟨j, k, e⟩ => ⟨A i j, (B i · k), (⟨j, ·, rfl⟩), (⟨·, k, rfl⟩), e⟩

@[poly] theorem pow [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)] {Q : ∀ i, Matrix (J i) (J i) (R i)} (h : Low Γ Q)
    (hn : PBd Γ n) (hJ : PBd Γ fun i => Fintype.card (J i)) : Low Γ fun i => Q i ^ n i :=
  h.map (fun i _ ht => (ht.powers (n i)).ht fun j k => ⟨_, le_rfl, j, k, rfl⟩) fun hm => hn.mul (hm.add hJ)

@[poly] theorem adjugate [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)] {Q : ∀ i, Matrix (J i) (J i) (R i)}
    (h : Low Γ Q) (hJ : PBd Γ fun i => Fintype.card (J i)) : Low Γ fun i => (Q i).adjugate :=
  h.map (fun _ _ ht => ht.dets.ht fun j k => ⟨_, .updateRow_single _ k j, adjugate_apply ..⟩) fun hm =>
    hJ.mul (hm.add hJ)

@[poly] theorem minors [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)] {Q : ∀ i, Matrix (J i) (J i) (R i)} (h : Low Γ Q)
    (hJ : PBd Γ fun i => Fintype.card (J i)) : LowOn Γ fun i => IsMinor (Q i) :=
  h.map (fun _ _ => Ht.minors) fun hm => hJ.mul (hm.add hJ)

@[poly] theorem inv [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)] {Q : ∀ i, Matrix (J i) (J i) ℚ} (h : Low Γ Q)
    (hJ : PBd Γ fun i => Fintype.card (J i)) : Low Γ fun i => (Q i)⁻¹ :=
  h.map (fun _ _ => .inv) fun hm => hJ.mul (((PBd.const 2).mul hm).add hJ)

theorem of_int {Z : ∀ i, Matrix (J i) (K i) ℤ} (hn : PBd Γ n) (le : ∀ i j k, |Z i j k| ≤ 2 ^ n i) : Low Γ Z :=
  ⟨n, hn, fun i => ht_int.2 (le i)⟩

@[poly] theorem intCast {Z : ∀ i, Matrix (J i) (K i) ℤ} (h : Low Γ Z) : Low Γ fun i => (Z i).map (Int.cast : ℤ → R i) :=
  h.imp fun _ _ ht => .intCast (ht_int.1 ht)

@[poly] theorem rowsGram {r s : Γ.ι → ℕ} {Q : ∀ i, Matrix (Fin (r i)) (Fin (r i)) ℚ}
    {Z : ∀ i, Matrix (Fin (s i)) (Fin (r i)) ℤ} (hQ : Low Γ Q) (hZ : Low Γ Z) (hr : PBd Γ r) :
    Low Γ fun i => QL.rowsGram (Q i) (Z i) :=
  hQ.map₂ hZ (fun _ _ _ ht ht' => ht.rowsGram (ht_int.1 ht')) fun hm hm' => by poly

@[poly] theorem num [∀ i, Fintype (J i)] [∀ i, Fintype (K i)] {Q : ∀ i, Matrix (J i) (K i) ℚ} (h : Low Γ Q) :
    Low Γ fun i => (Q i).num := h.map (fun _ _ => .num) fun hm => hm.add hm

@[poly] theorem diagonal [∀ i, DecidableEq (J i)] {v : ∀ i, J i → R i} (hv : LowVec Γ v) :
    Low Γ fun i => Matrix.diagonal (v i) :=
  hv.imp fun _ _ ht => ht.or_one_or_zero.ht fun j k => ⟨_, ⟨j, rfl⟩, by by_cases same : j = k <;> simp [same]⟩

variable [∀ i, Enumeration (J i)] [∀ i, Enc (J i)] [∀ i, Enumeration (K i)] [∀ i, Enc (K i)]

/-- The size of a matrix bounds its height. -/
@[poly low] theorem of_poly (hA : Poly Γ A) : Low Γ A := ⟨_, hA.leafCount, fun _ => .of_leafCount _⟩

omit [∀ i, Enumeration (K i)] [∀ i, Enc (K i)] in
/-- The denominators of the rows multiply. -/
@[poly] theorem of_rows [∀ i, Fintype (J i)] {f : ∀ i, J i → K i → R i} (hJ : PolyEnum Γ J)
    (h : LowVec (Γ.all J) fun p => f p.1 p.2.1) : Low Γ fun i => of (f i) := by
  obtain ⟨_, hm, ht⟩ := h
  obtain ⟨m, hm, le⟩ := hm.of_ext hJ.small
  refine ⟨_, hJ.card_bd.mul hm, fun i => ?_⟩
  have rows j : HtOn (m i) fun x => ∃ k, x = f i j k := (ht ⟨i, j, trivial⟩).of_le (le i j trivial)
  simpa using! HtOn.iUnion rows

/-- The products of the rows of two matrices. -/
theorem mul_transpose_of_poly [∀ i, Enumeration (L i)] [∀ i, Enc (L i)] [∀ i, Fintype (K i)]
    {B : ∀ i, Matrix (L i) (K i) (R i)} (hA : Poly Γ A) (hB : Poly Γ B) : Low Γ fun i => A i * (B i)ᵀ := by
  refine ⟨_, (hA.leafCount.add hB.leafCount).add hA.leafCount, fun i => ?_⟩
  obtain _ | ⟨⟨j⟩⟩ := isEmpty_or_nonempty (J i)
  · exact ht_iff.2 ⟨1, one_pos, Nat.one_le_two_pow, isEmptyElim⟩
  · exact (Ht.of_leafCount _).mul_of_le (Ht.of_leafCount _).transpose ((card_le_two_pow_leafCount (A i j)).trans
      (Nat.pow_le_pow_right two_pos (leafCount_apply_le (δ := fun _ => K i → R i) (A i) j)))

/-- The height of the minors is linear in the size of the matrix. -/
theorem minors_of_poly [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)] {Q : ∀ i, Matrix (J i) (J i) (R i)}
    (hQ : Poly Γ Q) : LowOn Γ fun i => IsMinor (Q i) := ⟨_, (PBd.const 2).mul hQ.leafCount, fun i => .minors (Q i)⟩

/-- The height of an inverse is linear in the size of the matrix. -/
theorem inv_of_poly [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
    {Q : ∀ i, Matrix (J i) (J i) ℚ} (hQ : Poly Γ Q) : Low Γ fun i => (Q i)⁻¹ :=
  ⟨_, (PBd.const 4).mul hQ.leafCount, fun i => .inv_of_leafCount (Q i)⟩

/-- The better of the two bounds for an inverse that is computed from a matrix at hand. -/
@[poly high] theorem inv_of_both [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)] {Q : ∀ i, Matrix (J i) (J i) ℚ}
    (hQ : Poly Γ Q) (h : Low Γ Q) (hJ : PBd Γ fun i => Fintype.card (J i)) : Low Γ fun i => (Q i)⁻¹ :=
  (h.inv hJ).better (inv_of_poly hQ)

section
variable [∀ i, Fintype (J i)] [∀ i, Fintype (K i)] [∀ i, DecidableEq (K i)] {C : ∀ i, Matrix (J i) (K i) ℚ}
  (hC : Poly Γ C)
include hC

/-- The height of the inverse of a Gram matrix is linear in the size of the columns. -/
theorem colGram_inv : Low Γ fun i => ((C i)ᵀ * C i)⁻¹ := by
  have hm := (PBd.const 4).mul ((PBd.const 2).mul hC.leafCount)
  refine ⟨_, hm.add hm, fun i => ?_⟩
  obtain le | lt := le_or_gt (Enumeration.card (K i)) (Enumeration.card (J i))
  · obtain ⟨D, pos, small, minors⟩ := HtOn.colGram_minors (C i) le
    exact .inv_of_minors pos small (minors _ ⟨_, .refl _, rfl⟩) fun j k =>
      minors _ ⟨_, .updateRow_single _ k j, adjugate_apply ..⟩
  · have singular : ¬IsUnit ((C i)ᵀ * C i).det := fun unit => lt.not_ge <| by
      simp only [Enumeration.card_eq]
      exact (rank_of_isUnit _ ((isUnit_iff_isUnit_det _).2 unit)).ge.trans
        ((rank_mul_le_right ..).trans (rank_le_card_height _))
    exact ht_iff.2 ⟨1, one_pos, Nat.one_le_two_pow, fun j k => by
      simpa only [nonsing_inv_apply_not_isUnit _ singular] using! Tame.zero⟩

end

end Low

end QL
