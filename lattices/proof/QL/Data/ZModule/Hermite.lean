/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Data.ZModule.Basis
import QL.LinAlg.Hermite.Sizes
import QL.LinAlg.Det.Entries
public import QL.Data.Matrix.Basic
import QL.Data.Matrix.Det
public import QL.LinAlg.Hermite.Run

/-! # Hermite normal forms in polynomial time

A subgroup of `ℤ^ν` is encoded by its HNF basis, which `padded` computes. Its loops carry a bound for the
entries beside each vector (`Vec`): read off the size of the vector, the bound would be squared in each round. -/

namespace QL

open Matrix Module Submodule Hnf

variable {Γ : Ctx} {ν r : Γ.ι → ℕ} {X : ∀ i, Submodule ℤ (Fin (ν i) → ℤ)}

theorem abs_le_leafCount {ν : ℕ} {v : Fin ν → ℤ} {b : ℕ} (h : leafCount v ≤ b) (c) : |v c| ≤ 2 ^ b :=
  abs_le_of_leafCount ((leafCount_apply_le v c).trans h)

theorem dim_le_two_pow_leafCount {ν : ℕ} (v : Fin ν → ℤ) : (ν : ℤ) ≤ 2 ^ leafCount v := by
  have dim_lt : ν < leafCount v := (Enumeration.card_fin ν).ge.trans_lt (card_lt_leafCount v)
  exact_mod_cast dim_lt.le.trans Nat.lt_two_pow_self.le

/-- The entries of the Hermite normal form have at most five times the length of the matrix. -/
public theorem abs_hnf_le {r ν : ℕ} (M : Matrix (Fin r) (Fin ν) ℤ) (i c) : |hnf M i c| ≤ 2 ^ (5 * leafCount M) := by
  have rows_le : ∑ j, leafCount (M j) ≤ leafCount M :=
    (Fin.sum_univ_def _).trans_le ((Nat.le_add_left ..).trans_eq (leafCount_fun M.row).symm)
  exact (abs_hnfBasis_le_sum (fun j => dim_le_two_pow_leafCount (M j)) (fun _ => abs_le_leafCount le_rfl) ..).trans
    (pow_le_pow_right₀ one_le_two (Nat.mul_le_mul_left 5 rows_le))

namespace Low

variable {M : ∀ i, Matrix (Fin (r i)) (Fin (ν i)) ℤ} (hM : Low Γ M) (hr : PBd Γ r)
include hM hr

public theorem hnf (hν : PBd Γ ν) : Low Γ fun i => hnf (M i) := by
  obtain ⟨m, hm, ht⟩ := hM
  refine .of_int ((PBd.const 5).mul (hr.mul (hm.max hν.lg))) fun i j k => ?_
  have cols : (ν i : ℤ) ≤ 2 ^ (ν i).size := mod_cast (ν i).lt_size_self.le
  simpa [QL.hnf] using abs_hnfBasis_le_sum (w := fun _ => max (m i) (ν i).size)
    (fun _ => cols.trans (pow_le_pow_right₀ one_le_two (le_max_right ..)))
    (fun a b => (ht_int.1 (ht i) a b).trans (pow_le_pow_right₀ one_le_two (le_max_left ..))) j k

public theorem hnfTransform (h : ∀ i, LinearIndependent ℤ (M i).row) : Low Γ fun i => hnfTransform (M i) :=
  have ⟨_, hm, ht⟩ := hM
  .of_int (hr.add hm) fun i => abs_hnfTransform_le (h i) (ht_int.1 (ht i))

end Low

namespace Poly

section
variable {H : ∀ i, Matrix (Fin (ν i)) (Fin (ν i)) ℤ} {v w : ∀ i, Fin (ν i) → ℤ} {a b : Γ.ι → ℤ} {k l : ∀ i, Fin (ν i)}

/-- A vector with a bound for its entries. -/
structure Vec (Γ : Ctx) {ν : Γ.ι → ℕ} (v : ∀ i, Fin (ν i) → ℤ) : Prop where
  poly : Poly Γ v
  small : Small Γ (fun _ => ℤ) fun i z => ∃ c, z = v i c

theorem Vec.of_le (hv : Poly Γ v) {m : Γ.ι → ℕ} (hm : PBd Γ m) (e : ∀ i c, |v i c| ≤ 2 ^ m i) : Vec Γ v :=
  ⟨hv, (Small.int_abs_le_two_pow hm).mono fun i _ ⟨c, h⟩ => h ▸ e i c⟩

theorem Vec.app (hv : Vec Γ v) (hk : Poly Γ k) : Poly Γ fun i => v i (k i) :=
  (hv.poly.app hk).resize_small hv.small fun _ => ⟨_, rfl⟩

local_rules [weaken] Vec

theorem Vec.entry (hv : Vec Γ v) : Poly (Γ.all fun i => Fin (ν i)) fun p => v p.1 p.2.1 :=
  hv.weaken.app var

/-- A function on `Fin ν`, in `ν` rounds with short indices. -/
theorem lam_fin {α : Γ.ι → Type} [∀ i, Enc (α i)] {f : ∀ i, Fin (ν i) → α i}
    (hν : PolyEnum Γ fun i => Fin (ν i)) (hn : PBd Γ ν) (hf : Poly (Γ.all fun i => Fin (ν i)) fun p => f p.1 p.2.1) :
    Poly Γ f :=
  list_map_small (f := fun i j => (⟨j, f i j⟩ : Σ _, α i)) hν (hn.of_le fun _ => List.length_finRange.le)
    ((Small.fin hn).mono fun _ _ _ => trivial) (var.mk hf).ofAll

/-- `a v - b w`, the numbers being computed once -/
theorem Vec.comb (hν : PolyEnum Γ fun i => Fin (ν i)) (hn : PBd Γ ν) (ha : Poly Γ a) (hb : Poly Γ b)
    (hv : Vec Γ v) (hw : Vec Γ w) : Vec Γ fun i => a i • v i - b i • w i := by
  constructor
  · refine let_ (f := fun i (x : ℤ × ℤ) => x.1 • v i - x.2 • w i) (ha.mk hb) (lam_fin hν.weaken hn.weaken ?_)
    exact (var.weaken.fst.int_mul hv.weaken.entry).int_sub (var.weaken.snd.int_mul hw.weaken.entry)
  · have entries : Poly (Γ.all fun i => Fin (ν i)) fun p => a p.1 * v p.1 p.2.1 - b p.1 * w p.1 p.2.1 :=
      (ha.weaken.int_mul hv.entry).int_sub (hb.weaken.int_mul hw.entry)
    exact ((Small.fin hn).image (f := fun i c => a i * v i c - b i * w i c) entries).mono
      fun _ _ ⟨c, e⟩ => ⟨c, trivial, e⟩

theorem Vec.ite {R : Γ.ι → Prop} [∀ i, Decidable (R i)] (h : Poly Γ R) (hv : Vec Γ v) (hw : Vec Γ w) :
    Vec Γ fun i => if R i then v i else w i := by
  refine ⟨h.ite' hv.poly hw.poly, (hv.small.or hw.small).mono ?_⟩
  rintro i _ ⟨c, rfl⟩
  split
  · exact .inl ⟨c, rfl⟩
  · exact .inr ⟨c, rfl⟩

section
variable (hν : PolyEnum Γ fun i => Fin (ν i)) (hn : PBd Γ ν) (hr : Vec Γ fun i => H i (k i)) (hv : Vec Γ v)
  (hk : Poly Γ k)
include hν hn hr hv hk

omit hν hn hr in
theorem entry_eq_zero : Poly Γ fun i => v i (k i) = 0 :=
  (hv.app hk).int_natAbs.nat_eq_zero.congr_iff fun _ => Int.natAbs_eq_zero

theorem elim : Poly Γ fun i => elim (H i) (v i) (k i) := by
  have pivot : Poly Γ fun i => H i (k i) (k i) := hr.app hk
  have entry : Poly Γ fun i => v i (k i) := hv.app hk
  have gcd : Poly Γ fun i => ((H i (k i) (k i)).gcd (v i (k i)) : ℤ) := (pivot.int_gcd entry).int_natCast
  exact ite' (entry_eq_zero hv hk) hv.poly (Vec.comb hν hn (pivot.int_div gcd) (entry.int_div gcd) hv hr).poly

theorem join : Vec Γ fun i => join (H i) (v i) (k i) := by
  have pivot : Poly Γ fun i => H i (k i) (k i) := hr.app hk
  have entry : Poly Γ fun i => v i (k i) := hv.app hk
  have as_difference : (fun i => Hnf.join (H i) (v i) (k i)) = fun i => if v i (k i) = 0 then H i (k i) else
      (H i (k i) (k i)).gcdA (v i (k i)) • H i (k i) - (-(H i (k i) (k i)).gcdB (v i (k i))) • v i := by
    funext i
    rw [neg_smul, sub_neg_eq_add, Hnf.join]
  rw [as_difference]
  exact .ite (entry_eq_zero hv hk) hr (.comb hν hn (pivot.int_gcdA entry) (pivot.int_gcdB entry).int_neg hr hv)

theorem cutRow (hl : Poly Γ l) : Poly Γ fun i => Hnf.reduceEntry (H i) (l i) (v i) (k i) := by
  have quotient : Poly Γ fun i => v i (k i) / H i (k i) (k i) := (hv.app hk).int_div (hr.app hk)
  have reduced : Vec Γ fun i => (1 : ℤ) • v i - (v i (k i) / H i (k i) (k i)) • H i (k i) :=
    .comb hν hn (const 1) quotient hv hr
  exact (ite' (hl.fin_lt hk) reduced.poly hv.poly).congr fun _ => by rw [one_smul, Hnf.reduceEntry]

end

theorem growth_le (a b n : ℕ) :
    (2 * 2 ^ b + 1) * 2 ^ (a + n * (b + 2)) ≤ (2 : ℤ) ^ (a + (n + 1) * (b + 2)) := by
  have factor_le : (2 * 2 ^ b + 1 : ℤ) ≤ 2 ^ (b + 2) := by
    have : (0 : ℤ) < 2 ^ b := by positivity
    rw [pow_add]
    omega
  calc (2 * 2 ^ b + 1) * (2 : ℤ) ^ (a + n * (b + 2)) ≤ 2 ^ (b + 2) * 2 ^ (a + n * (b + 2)) := by gcongr
    _ = 2 ^ (a + (n + 1) * (b + 2)) := by ring

/-- A fold in which the entries grow at most by the factor `2 B + 1` in each step, `B ≤ 2 ^ b` a bound for the entries
of `H` and `2 ^ a` one for those of `v`. -/
theorem foldl_vec {u : ∀ i, List (Fin (ν i))} {f : ∀ i, (Fin (ν i) → ℤ) → Fin (ν i) → Fin (ν i) → ℤ}
    {a b : Γ.ι → ℕ} (ha : PBd Γ a) (hb : PBd Γ b) (ea : ∀ i c, |v i c| ≤ 2 ^ a i) (eb : ∀ i k c, |H i k c| ≤ 2 ^ b i)
    (hn : PBd Γ ν) (hu : Poly Γ u) (count : PBd Γ fun i => (u i).length) (hv : Poly Γ v)
    (hf : Poly (Γ.ext (fun i => (Fin (ν i) → ℤ) × Fin (ν i))
      fun i p => ∀ c, |p.1 c| ≤ 2 ^ (a i + (u i).length * (b i + 2))) fun p => f p.1 p.2.1.1 p.2.1.2)
    (h : ∀ i A B x, (∀ k c, |H i k c| ≤ B) → (∀ c, |x c| ≤ A) → ∀ k c, |f i x k c| ≤ (2 * B + 1) * A) :
    Vec Γ fun i => (u i).foldl (f i) (v i) := by
  let Short i (n : ℕ) (x : Fin (ν i) → ℤ) : Prop := ∀ c, |x c| ≤ 2 ^ (a i + n * (b i + 2))
  have bits : PBd Γ fun i => a i + (u i).length * (b i + 2) := ha.add (count.mul (hb.add (.const 2)))
  have start i : Short i 0 (v i) := by simpa [Short] using ea i
  have mono i {m n x} (hx : Short i m x) (le : m ≤ n) : Short i n x := fun c =>
    (hx c).trans (pow_le_pow_right₀ one_le_two (by gcongr))
  have step i (s : List (Fin (ν i))) y x (hx : Short i s.length x) : Short i (s ++ [y]).length (f i x y) := fun c =>
    (h i _ _ x (eb i) hx y c).trans (List.length_append ▸ growth_le ..)
  have result i := List.foldl_prefix_induction (fun s => Short i s.length) (start i) (fun s y _ x _ => step i s y x)
    (List.append_nil (u i)).symm
  refine .of_le (foldl_inv' (fun i s => Short i s.length) hu count hv start (fun i s y _ x _ => step i s y x) ?_ ?_)
    bits result
  · exact (Small.finPi hn (.int_abs_le_two_pow bits)).mono fun i x ⟨_, hs, hx⟩ => mono i hx hs.length_le
  · exact hf.extMono fun i p ⟨_, _, e, hx⟩ => mono i hx (by simp [e])

/-- A fold in which the entries grow at most by the factor `2 B + 1` in each step, `B` a bound for the entries of
`H`. -/
theorem foldl_rows {u : ∀ i, List (Fin (ν i))} {f : ∀ i, (Fin (ν i) → ℤ) → Fin (ν i) → Fin (ν i) → ℤ}
    (hH : Poly Γ H) (hu : Poly Γ u) (hv : Poly Γ v)
    (hf : Poly (Γ.all fun i => (Fin (ν i) → ℤ) × Fin (ν i)) fun p => f p.1 p.2.1.1 p.2.1.2)
    (h : ∀ i A B x, (∀ k c, |H i k c| ≤ B) → (∀ c, |x c| ≤ A) → ∀ k c, |f i x k c| ≤ (2 * B + 1) * A) :
    Poly Γ fun i => (u i).foldl (f i) (v i) :=
  (foldl_vec hv.leafCount hH.leafCount (fun _ => abs_le_leafCount le_rfl)
    (fun i k => abs_le_leafCount (leafCount_apply_le (H i) k))
    hv.enum_of_fun.un.bd hu (.length hu) hv hf.ofAll h).poly

/-- The reduced representative modulo the rows of a square matrix. -/
public theorem reduceByRows {W : ∀ i, Matrix (Fin (ν i)) (Fin (ν i)) ℤ} {y : ∀ i, Fin (ν i) → ℤ} (hW : Poly Γ W)
    (hy : Poly Γ y) : Poly Γ fun i => QL.reduceByRows (W i) (y i) := by
  have rows : PolyEnum Γ fun i => Fin (ν i) := hW.enum_of_matrix
  refine foldl_rows (f := fun i y j => y - (y j / W i j j) • W i j) hW rows hy (by poly) fun i A B x hB hA j c => ?_
  have A_nonneg : 0 ≤ A := (abs_nonneg _).trans (hA c)
  have B_nonneg : 0 ≤ B := (abs_nonneg _).trans (hB j c)
  have quotient_le : |x j / W i j j| ≤ A := (Int.abs_ediv_le_abs ..).trans (hA j)
  calc |x c - x j / W i j j * W i j c| ≤ |x c| + |x j / W i j j| * |W i j c| := abs_mul (x j / _) _ ▸ abs_sub ..
    _ ≤ A + A * B := by
        gcongr
        exacts [hA c, hB j c]
    _ ≤ (2 * B + 1) * A := by linarith [mul_nonneg A_nonneg B_nonneg]

section
variable {b : Γ.ι → ℕ} (hν : PolyEnum Γ fun i => Fin (ν i)) (hn : PBd Γ ν) (hb : PBd Γ b)
  (eb : ∀ i k c, |H i k c| ≤ 2 ^ b i)
include hν hn hb eb

theorem rest (hH : Poly Γ H) (hv : Poly Γ v) (hk : Poly Γ k) : Vec Γ fun i => rest (H i) (v i) (k i) := by
  have first : Poly Γ fun i => (List.finRange (ν i)).take (k i) := list_take_un (hk.un_fin_val hn) hν
  have count : PBd Γ fun i => ((List.finRange (ν i)).take (k i)).length := hn.of_le (by simp)
  refine foldl_vec hv.leafCount hb (fun _ => abs_le_leafCount le_rfl) eb hn first count hv ?_ fun _ _ _ _ => abs_elim_le
  have index := Small.fin hn
  refine elim hν.weaken hn.weaken ?_ (.of_le var.fst (by poly) fun p => p.2.2)
    (var.snd.resize_small index.weaken fun _ => trivial)
  exact .of_le (hH.weaken.matrix_app (var.snd.resize_small index.weaken fun _ => trivial)) hb.weaken fun p => eb p.1 _

theorem reduceAbove (hH : Poly Γ H) : Poly Γ fun i => reduceAbove (H i) := by
  refine lam_fin hν hn (Vec.poly ?_)
  have count : PBd Γ fun i => (List.finRange (ν i)).length := hn.of_le (by simp)
  refine foldl_vec (f := fun p : (Γ.all fun i => Fin (ν i)).ι => Hnf.reduceEntry (H p.1) p.2.1)
    (v := fun p : (Γ.all fun i => Fin (ν i)).ι => H p.1 p.2.1) hb.weaken hb.weaken (fun p => eb p.1 p.2.1)
    (fun p => eb p.1) hn.weaken hν.weaken count.weaken (hH.weaken.matrix_app var) ?_
    fun _ _ _ _ h h' => abs_reduceEntry_le h h' _
  have index := Small.fin hn
  refine cutRow hν.weaken.weaken hn.weaken.weaken ?_ (.of_le var.fst (by poly) fun p => p.2.2)
    (var.snd.resize_small index.weaken.weaken fun _ => trivial) var.weaken
  exact .of_le (hH.weaken.weaken.matrix_app (var.snd.resize_small index.weaken.weaken fun _ => trivial))
    hb.weaken.weaken fun p => eb p.1.1 _

theorem step (hH : Poly Γ H) (hv : Poly Γ v) : Poly Γ fun i => Hnf.reduceAbove (insertRow (H i) (v i)) := by
  have remainder : Vec (Γ.all fun i => Fin (ν i)) fun p => Hnf.rest (H p.1) (v p.1) p.2.1 :=
    rest hν.weaken hn.weaken hb.weaken (fun p => eb p.1) hH.weaken hv.weaken var
  have row {Δ : Ctx} {φ : Δ.ι → (Γ.all fun i => Fin (ν i)).ι} (o : Δ.Le _ φ)
      (h : Poly Δ fun j => Hnf.rest (H (φ j).1) (v (φ j).1) (φ j).2.1) :
      Vec Δ fun j => insertRow (H (φ j).1) (v (φ j).1) (φ j).2.1 := by
    refine join (H := fun j => H (φ j).1) (hν.weaken.le o) (hn.weaken.le o) ?_ ⟨h, remainder.small.le o⟩ (var.le o)
    exact .of_le ((hH.weaken.matrix_app var).le o) (hb.weaken.le o) fun j => eb _ _
  have inserted : Poly Γ fun i => insertRow (H i) (v i) :=
    lam_fin hν hn (remainder.poly.share fun h => (row Ctx.Le.refl.ext h).poly)
  obtain ⟨_, bits, entries_le⟩ := (Small.fin hn).bind (β := fun _ => ℤ) (row .refl remainder.poly).small
  refine let_ (f := fun _ X => Hnf.reduceAbove X) inserted (reduceAbove hν.weaken hn.weaken bits.weaken (fun p k c =>
    ?_) var)
  rw [p.2.2]
  exact abs_le_of_leafCount (entries_le p.1 _ ⟨k, trivial, c, rfl⟩)

end

end

end Poly

/-- The normal forms of the parts of `l` have entries of at most `5 W` bits. -/
public def Weight {ν : ℕ} (l : List (Fin ν → ℤ)) (W : ℕ) : Prop :=
  ∀ u : List _, u.Sublist l → ∀ k c, |Hnf.padded u k c| ≤ 2 ^ (5 * W)

namespace Weight

variable {ν W b : ℕ} {l : List (Fin ν → ℤ)}

public theorem of_sum (w : (Fin ν → ℤ) → ℕ) (hw : ∀ x ∈ l, (ν : ℤ) ≤ 2 ^ w x ∧ ∀ c, |x c| ≤ 2 ^ w x)
    (le : (l.map w).sum ≤ W) : Weight l W := fun u hu k c =>
  (abs_padded_le_sum (fun x hx => hw x (hu.subset hx)) k c).trans (pow_le_pow_right₀ one_le_two
    (Nat.mul_le_mul_left _ (((hu.map w).sum_le_sum (by simp)).trans le)))

public theorem leafCount (l : List (Fin ν → ℤ)) : Weight l (leafCount l) :=
  of_sum QL.leafCount (fun x _ => ⟨dim_le_two_pow_leafCount x, abs_le_leafCount le_rfl⟩)
    ((Nat.le_succ _).trans_eq (leafCount_list l).symm)

public theorem of_le (h : ∀ x ∈ l, ∀ c, |x c| ≤ 2 ^ b) : Weight l (l.length * (b + ν)) :=
  of_sum (fun _ => b + ν) (fun x hx =>
    ⟨mod_cast Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right two_pos (Nat.le_add_left ..)),
      fun c => (h x hx c).trans (pow_le_pow_right₀ one_le_two (Nat.le_add_right ..))⟩) (by simp)

/-- The entries of the basis of a span. -/
public theorem abs_zgen_le (h : Weight l W) (k c) : |zgen (span ℤ {x | x ∈ l}) k c| ≤ 2 ^ (5 * W) := by
  have row_mem : (hnfBasis (finrank ℤ (span ℤ {x | x ∈ l})) (span ℤ {x | x ∈ l})).row k ∈
      (pivots (Hnf.padded l)).map (Hnf.padded l) := ofFn_hnfBasis l rfl ▸ List.mem_ofFn.2 ⟨k, rfl⟩
  obtain ⟨j, -, row_eq⟩ := List.mem_map.1 row_mem
  exact (congrArg abs (congrFun row_eq c)).ge.trans (h l (.refl _) j c)

end Weight

namespace Poly

section
variable {l : ∀ i, List (Fin (ν i) → ℤ)} {W : Γ.ι → ℕ}

theorem padded (hν : PolyEnum Γ fun i => Fin (ν i)) (hn : PBd Γ ν) (hl : Poly Γ l) (hc : PBd Γ fun i => (l i).length)
    (hs : Small Γ _ fun i x => x ∈ l i) (hW : PBd Γ W) (h : ∀ i, Weight (l i) (W i)) :
    Poly Γ fun i => padded (l i) := by
  have bits : PBd Γ fun i => 5 * W i := by poly
  have part {i u v} (split : l i = u ++ v) := h i u (split ▸ List.sublist_append_left ..)
  refine foldl_of_length hl hc (pi_zero hν (pi_zero hν (const 0))) ?_
    ((Small.finPi hn (.finPi hn (.int_abs_le_two_pow bits))).mono ?_)
  · refine step hν.weaken hn.weaken bits.weaken (fun p => ?_) var.fst (var.snd.resize_small hs.weaken fun p => ?_)
    · obtain ⟨_, _, split, state⟩ := p.2.2
      rw [state]
      exact part split
    · obtain ⟨_, _, split, -⟩ := p.2.2
      simp [split]
  · rintro i _ ⟨_, _, split, rfl⟩
    exact part split

theorem leafCount_span {ν W : ℕ} {l : List (Fin ν → ℤ)} (h : Weight l W) : QL.leafCount (span ℤ {x | x ∈ l}) ≤
    3 * QL.leafCount (Enumeration.list : List (Fin ν)) + 1 +
      finrank ℤ (span ℤ {x | x ∈ l}) * QL.leafCount (Enumeration.list : List (Fin ν)) +
      finrank ℤ (span ℤ {x | x ∈ l}) * ν * (10 * W + 5) := by
  set X := span ℤ {x | x ∈ l}
  set d := QL.leafCount (Enumeration.list : List (Fin ν))
  have card_le : Enumeration.card (Fin ν) ≤ d := (length_lt_leafCount _).le
  have zero_le : QL.leafCount (0 : Fin ν → ℤ) ≤ d + Enumeration.card (Fin ν) * 2 := leafCount_fun_le _ fun _ => le_rfl
  have row_le k : QL.leafCount ((QL.hnfBasis (finrank ℤ X) X).row k) ≤ d + ν * (10 * W + 5) :=
    (leafCount_fun_le _ fun c => leafCount_int_le_of_le (h.abs_zgen_le k c)).trans_eq
      (by rw [Enumeration.card_fin, ← mul_assoc 2]; rfl)
  have rows_le := leafCount_le_mul (List.forall_mem_ofFn_iff.2 row_le)
  rw [List.length_ofFn, mul_add, ← mul_assoc] at rows_le
  change QL.leafCount (0 : Fin ν → ℤ) + QL.leafCount (List.ofFn (QL.hnfBasis (finrank ℤ X) X).row) ≤ _
  omega

theorem rank_mul_le {ν : ℕ} (l : List (Fin ν → ℤ)) :
    finrank ℤ (span ℤ {x | x ∈ l}) * QL.leafCount (Enumeration.list : List (Fin ν)) ≤ QL.leafCount l := by
  have rank_le : finrank ℤ (span ℤ {x | x ∈ l}) ≤ l.length := by
    rw [← Set.range_list_get]
    exact (finrank_range_le_card (R := ℤ) l.get).trans_eq (Fintype.card_fin _)
  have length_mul_le : l.length * QL.leafCount (Enumeration.list : List (Fin ν)) ≤ (l.map QL.leafCount).sum := by
    simpa using List.length_nsmul_le_sum (l.map QL.leafCount) _ (List.forall_mem_map.2 fun x _ => leafCount_enum_le x)
  rw [leafCount_list l]
  exact (Nat.mul_le_mul_right _ rank_le).trans (length_mul_le.trans (Nat.le_succ _))

/-- The subgroup spanned by a list of vectors, with bounds for their number, their sizes, the entries of the normal
forms and the rank. -/
public theorem intSpan_weight {m c : Γ.ι → ℕ} (hν : PolyEnum Γ fun i => Fin (ν i)) (hn : PBd Γ ν) (hl : Poly Γ l)
    (hc : PBd Γ fun i => (l i).length) (hs : Small Γ _ fun i x => x ∈ l i) (hW : PBd Γ W)
    (h : ∀ i, Weight (l i) (W i)) (hm : PBd Γ m)
    (e : ∀ i, finrank ℤ (span ℤ {x | x ∈ l i}) * QL.leafCount (Enumeration.list : List (Fin (ν i))) ≤ m i)
    (cells : PBd Γ c) (e' : ∀ i, finrank ℤ (span ℤ {x | x ∈ l i}) * ν i ≤ c i) :
    Poly Γ fun i => span ℤ {x | x ∈ l i} := by
  have rows : Poly Γ fun i => (pivots (Hnf.padded (l i))).map (Hnf.padded (l i)) := by
    refine let_ (f := fun _ H => (pivots H).map H) (padded hν hn hl hc hs hW h)
      (list_map ?_ (var.weaken.matrix_app var))
    exact list_filter hν.weaken (((var.weaken.matrix_app var).app var).ne (const 0)).decide
  have bound : PBd Γ fun i =>
      3 * QL.leafCount (Enumeration.list : List (Fin (ν i))) + 1 + m i + c i * (10 * W i + 5) := by poly
  refine resize (mk (pi_zero hν (const 0)) (rows.congr fun i => (ofFn_hnfBasis (l i) rfl).symm))
    (bound.of_le fun i => ?_)
  grw [leafCount_span (h i), e i, e' i]

/-- … with a bound for the entries of the vectors. -/
public theorem intSpan_bits {b : Γ.ι → ℕ} (hν : PolyEnum Γ fun i => Fin (ν i)) (hn : PBd Γ ν) (hl : Poly Γ l)
    (hc : PBd Γ fun i => (l i).length) (hb : PBd Γ b) (e : ∀ i, ∀ x ∈ l i, ∀ c, |x c| ≤ 2 ^ b i) :
    Poly Γ fun i => span ℤ {x | x ∈ l i} :=
  have rank i : finrank ℤ (span ℤ {x | x ∈ l i}) ≤ ν i := (finrank_le _).trans_eq (finrank_fin_fun ℤ)
  intSpan_weight hν hn hl hc ((Small.finPi hn (.int_abs_le_two_pow hb)).mono e) (hc.mul (hb.add hn))
    (fun i => .of_le (e i)) (hn.mul hν.leafCount) (fun i => Nat.mul_le_mul_right _ (rank i)) (hn.mul hn)
    fun i => Nat.mul_le_mul_right _ (rank i)

/-- The subgroup spanned by a list of vectors. -/
@[poly, extract_inline] public theorem intSpan_list (hν : PolyEnum Γ fun i => Fin (ν i)) (hl : Poly Γ l)
    (hc : Known (PBd.length hl) := by poly) : Poly Γ fun i => span ℤ {x | x ∈ l i} :=
  have frame := (hl.leafCount.of_le fun i => rank_mul_le (l i)).better ((hν.un.bd.mul hν.leafCount).of_le fun _ =>
    Nat.mul_le_mul_right _ ((finrank_le _).trans_eq (finrank_fin_fun ℤ)))
  intSpan_weight hν hν.un.bd hl hc (.mem hl) hl.leafCount (fun _ => .leafCount _) frame (fun _ => le_rfl) frame
    fun _ => Nat.mul_le_mul_left _ ((List.length_finRange ..).ge.trans (length_lt_leafCount _).le)

end

/-- The subgroup spanned by the rows of a matrix. -/
@[poly, extract_inline] public theorem rowSpan {κ : Γ.ι → Type} [∀ i, Enumeration (κ i)] [∀ i, Enc (κ i)]
    {M : ∀ i, Matrix (κ i) (Fin (ν i)) ℤ}
    (hν : PolyEnum Γ fun i => Fin (ν i)) (hM : Poly Γ M) (hκ : Known hM.enum_of_matrix := by poly) :
    Poly Γ fun i => rowSpan (M i) := by
  refine (intSpan_list hν (values (f := M) hM) ((PolyEnum.enumCard hκ).bd.of_le fun _ => (List.length_map _).le)).congr
    fun i => congrArg _ (Set.ext fun _ => List.mem_map.trans ?_)
  simp
  rfl

@[poly] public theorem hnfBasis (hr : PolyEnum Γ fun i => Fin (r i)) (hX : Poly Γ X) :
    Poly Γ fun i => hnfBasis (r i) (X i) := by
  have index : PolyU (Γ.all fun i => Fin (r i)) fun p => p.2.1.1 := un_fin_val var hr.un.bd.weaken
  have row : Poly (Γ.all fun i => Fin (r i)) fun p =>
      (List.ofFn (QL.hnfBasis (finrank ℤ (X p.1)) (X p.1)).row)[p.2.1.1]?.getD 0 :=
    (hX.zgen_list.weaken.list_getElem?_un index).option_getD hX.zsub_zero.weaken
  exact (ite' (hX.un_zrank.toPoly.eq hr.un.toPoly) (matrix_of (lam hr row)) (lam hr hX.zsub_zero.weaken)).congr
    fun _ => (hnfBasis_eq ..).symm

/-- The HNF basis with its own number of rows. -/
@[poly high] public theorem hnfBasis_finrank (hX : Poly Γ X) : Poly Γ fun i => QL.hnfBasis (finrank ℤ (X i)) (X i) := by
  refine resize hX.zgen_list.of_ofFn ((hX.zsub_zero.enum_of_fun.leafCount.add hX.zgen_list.leafCount).of_le fun i => ?_)
  exact (Nat.le_succ _).trans ((leafCount_fin_fun _).trans_le (Nat.add_le_add_right
    (leafCount_finRange_mono ((X i).finrank_le.trans_eq (finrank_fin_fun ℤ))) _))

variable {M : ∀ i, Matrix (Fin (r i)) (Fin (ν i)) ℤ}

/-- The Hermite normal form is computed. -/
@[poly] public theorem hnf (hν : PolyEnum Γ fun i => Fin (ν i)) (hM : Poly Γ M)
    (hr : Known hM.enum_of_matrix := by poly) : Poly Γ fun i => hnf (M i) :=
  have bits := (PBd.const 5).mul hM.leafCount
  resize_ht (const 1) hr hν bits (fun _ => ht_int.2 (abs_hnf_le _))
    ((hnfBasis hr (rowSpan hν hM hr)).resize_shape hM (.int_abs_le_two_pow bits) fun _ => abs_hnf_le _)

/-- The transformation to the Hermite normal form is computed. -/
@[poly] public theorem hnfTransform (hν : PolyEnum Γ fun i => Fin (ν i)) (hM : Poly Γ M)
    (h : ∀ i, LinearIndependent ℤ (M i).row) (hr : Known hM.enum_of_matrix := by poly) :
    Poly Γ fun i => hnfTransform (M i) := by
  refine resize_small ?_ (.matrix hr hr (.int_abs_le_two_pow (hM.leafCount.add hM.leafCount))) fun i j k =>
    (abs_hnfTransform_le (h i) (ht_int.1 (.of_leafCount (M i))) j k).trans (pow_le_pow_right₀ one_le_two
      (Nat.add_le_add_right ((Enumeration.card_fin _).ge.trans (card_lt_leafCount (M i).row).le) _))
  have form := hnf hν hM hr
  have gram := mul_transpose (const 1) form hr
  have det := det (const 1) gram hr
  refine congr ?_ fun i => (hnfTransform_eq (h i)).symm
  exact (matrix_mul (const 1) hr (mul_transpose₂ (const 1) hM form hr hr) (gram.adjugate (const 1) hr) hr).matrix_map
    (var.int_div det.weaken)

end Poly

end QL
