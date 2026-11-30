/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Algo.Field.Roots.Cells
import QL.Data.Ring.Sum

/-! # The approximation of roots takes polynomial time -/

public section

namespace QL

/-! ## Heights -/

namespace Roots

variable {n q m : ℕ} {a : Fin (n + 1) → ℤ} {w : QI}

private theorem tame_qi {d M : ℕ} :
    Tame d M w ↔ ((∃ y : ℤ, d * w.re = y) ∧ ∃ z : ℤ, d * w.im = z) ∧ ‖w.toC‖ ≤ M :=
  ⟨fun ⟨⟨⟨y, hy⟩, z, hz⟩, h⟩ => ⟨⟨⟨y, by simpa using hy.symm⟩, z, by simpa using hz.symm⟩, h⟩,
    fun ⟨⟨⟨y, hy⟩, z, hz⟩, h⟩ => ⟨⟨⟨y, by simpa using hy.symm⟩, z, by simpa using hz.symm⟩, h⟩⟩

private theorem tame_re {d M : ℕ} (h : Tame d M w) : Tame d M w.re :=
  ⟨(tame_qi.1 h).1.1, (Complex.abs_re_le_norm w.toC).trans h.nrm⟩

/-- If `d w = y + z i`, then `w⁻¹ = d (y - z i) / (y² + z²)`. -/
private theorem htOn_inv (h : HtOn m (· = w)) : HtOn (4 * m) (· = w⁻¹) := by
  obtain rfl | ne := eq_or_ne w 0
  · simpa using h.of_le (by omega)
  obtain ⟨d, pos, hd, h⟩ := h
  obtain ⟨⟨⟨y, hy⟩, z, hz⟩, le⟩ := tame_qi.1 (h w rfl)
  have norm : ((y ^ 2 + z ^ 2).toNat : ℝ) = (d * ‖w.toC‖) ^ 2 := by
    rw [mul_pow, ← QI.cast_sq, QI.sq, ← Int.cast_natCast, Int.toNat_of_nonneg (by positivity)]
    exact_mod_cast (by push_cast; rw [← hy, ← hz]; ring : ((y ^ 2 + z ^ 2 : ℤ) : ℚ) = d ^ 2 * (w.re ^ 2 + w.im ^ 2))
  have norm_pos : 0 < ‖w.toC‖ := by simpa using ne
  have pos' : 0 < (y ^ 2 + z ^ 2).toNat := by rw [← Nat.cast_pos (α := ℝ), norm]; positivity
  have one_le : 1 ≤ d * ‖w.toC‖ := by
    rw [← one_le_sq_iff₀ (by positivity), ← norm]
    exact_mod_cast pos'
  have integral : Den (y ^ 2 + z ^ 2).toNat w⁻¹ := by
    have : ((y ^ 2 + z ^ 2).toNat : QI) * w⁻¹ = d * star (d * w) := by
      rw [mul_inv_eq_iff_eq_mul₀ ne]
      have cast := Int.toNat_of_nonneg (show 0 ≤ y ^ 2 + z ^ 2 by positivity)
      ext <;> simp [← Int.cast_natCast (R := ℚ) (Int.toNat _), cast, ← hy, ← hz] <;> ring
    rw [Den, this]
    exact mul_mem (natCast_mem ..) ⟨⟨y, by simp [hy]⟩, -z, by simp [hz]⟩
  refine .of_tame (M := d) ⟨integral, ?_⟩ pos' ?_ (hd.trans (Nat.pow_le_pow_right two_pos (by omega)))
  · change ‖QI.toC w⁻¹‖ ≤ d
    rwa [map_inv₀, norm_inv, inv_le_iff_one_le_mul₀ norm_pos]
  · rw [← Nat.cast_le (α := ℝ), norm]
    grw [le, hd]
    exact le_of_eq (by push_cast; ring)

/-- The approximations are centers of squares. -/
theorem htOn_approx : HtOn (level a q + (2 * radius a).size + n + 2) (· ∈ approx a q) := by
  set j := level a q + (2 * radius a).size + n + 2
  refine ⟨2 ^ j, by positivity, le_rfl, fun w hw => ?_⟩
  obtain ⟨x, -, hx⟩ := List.mem_filterMap.1 (List.mem_dedup.1 hw)
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 (List.mem_of_find?_eq_some hx)
  have part {t : ℕ} (ht : t < 2 ^ j) : (∃ z : ℤ, (2 ^ j : ℕ) * ((2 * t + 1) * half a j - radius a) = z) ∧
      |(2 * t + 1) * half a j - radius a| ≤ radius a := by
    have : (t + 1 : ℚ) ≤ 2 ^ j := mod_cast ht
    refine ⟨⟨(2 * t + 1) * radius a - 2 ^ j * radius a, by rw [half]; push_cast; field_simp⟩, abs_le.2 ⟨?_, ?_⟩⟩
    · rw [neg_le_sub_iff_le_add, half]
      exact le_add_of_nonneg_left (by positivity)
    · rw [half, sub_le_iff_le_add, ← mul_div_assoc, div_le_iff₀ (by positivity)]
      nlinarith [(radius a).cast_nonneg (α := ℚ)]
  refine tame_qi.2 ⟨⟨(part (cells_lt a hp).1).1, (part (cells_lt a hp).2.1).1⟩, ?_⟩
  calc ‖(center a j p).toC‖ ≤ |((center a j p).re : ℝ)| + |((center a j p).im : ℝ)| :=
        Complex.norm_le_abs_re_add_abs_im _
    _ ≤ radius a + radius a := by
        have re : |(center a j p).re| ≤ radius a := (part (cells_lt a hp).1).2
        have im : |(center a j p).im| ≤ radius a := (part (cells_lt a hp).2.1).2
        exact_mod_cast add_le_add re im
    _ ≤ (2 ^ j : ℕ) := mod_cast (two_mul _).ge.trans
        ((Nat.lt_size_self _).le.trans (Nat.pow_le_pow_right two_pos (by omega)))

/-- Sums of `n + 1` terms `c wᵉ` with `e ≤ n`. -/
private theorem htOn_values {A : ℕ} (h : HtOn m (· = w)) : HtOn (n + (A + n * m)) fun x =>
    ∃ (c : Fin (n + 1) → ℤ) (e : Fin (n + 1) → ℕ), (∀ i, |c i| ≤ 2 ^ A ∧ e i ≤ n) ∧ x = ∑ i, c i * w ^ e i := by
  have ints : HtOn A fun x : QI => ∃ z : ℤ, |z| ≤ 2 ^ A ∧ x = z :=
    ⟨1, one_pos, Nat.one_le_two_pow, fun _ ⟨z, hz, e⟩ => e ▸ (Tame.intCast z).mono dvd_rfl (by zify; exact hz)⟩
  refine ((ints.mul (h.prod n)).sum n).mono ?_
  rintro _ ⟨c, e, le, rfl⟩
  refine ⟨.ofFn fun i => c i * w ^ e i, by simpa using Nat.lt_two_pow_self, List.forall_mem_ofFn_iff.2 fun i => ?_,
    List.sum_ofFn.symm⟩
  exact ⟨_, _, ⟨_, (le i).1, rfl⟩, ⟨.replicate (e i) w, by simpa using (le i).2, by simp, by simp⟩, rfl⟩

theorem _root_.QL.HtOn.biUnion {α R : Type} [CommRing R] [Enc R] [Height R] {S : α → R → Prop} {l : List α}
    (h : ∀ x ∈ l, HtOn m (S x)) :
    HtOn (l.length * m) fun y => ∃ x ∈ l, S x y := by
  induction l with
  | nil => exact (HtOn.one.mono (by simp)).of_le (Nat.zero_le _)
  | cons x l ih =>
    rw [List.forall_mem_cons] at h
    exact ((h.1.union (ih h.2)).mono (by simp)).of_le (by simp [add_mul, add_comm])

theorem htOn_lagrangeApprox {A : ℕ} {l : List QI} (ha : ∀ i, |a i| ≤ 2 ^ A) (h : HtOn m (· ∈ l))
    (len : l.length ≤ n) :
    HtOn (n + n * (5 * (2 * n + A + n * m))) fun x => ∃ j, x = lagrangeApprox a l j := by
  have term w (hw : w ∈ l) : HtOn (5 * (2 * n + A + n * m)) fun x => ∃ j, x = quotient a w j * (slope a w)⁻¹ := by
    have values := htOn_values (n := n) (A := n + A) (h.mono (S' := (· = w)) fun _ e => e ▸ hw)
    have wide i : |a i| ≤ 2 ^ (n + A) := (ha i).trans (pow_le_pow_right₀ one_le_two (Nat.le_add_left ..))
    have derivative : HtOn (n + (n + A + n * m)) (· = slope a w) := values.mono fun _ e =>
      ⟨fun i => i * a i, fun i => i - 1, fun i => ⟨by
        rw [abs_mul, pow_add, Nat.abs_cast]
        gcongr
        exacts [mod_cast i.is_le.trans Nat.lt_two_pow_self.le, ha i], (Nat.sub_le ..).trans i.is_le⟩,
        by simp [e, slope]⟩
    refine ((values.mul (htOn_inv derivative)).mono ?_).of_le (by omega)
    rintro _ ⟨j, rfl⟩
    refine ⟨_, _, ⟨fun i => if (j : ℕ) < i then a i else 0, fun i => i - j - 1, fun i => ⟨?_, ?_⟩, ?_⟩, rfl, rfl⟩
    · dsimp only
      split <;> simp [wide]
    · exact ((Nat.sub_le ..).trans (Nat.sub_le ..)).trans i.is_le
    · simp [quotient]
  obtain ⟨d, pos, hd, sum⟩ :=
    ((HtOn.biUnion term).sum n).of_le (Nat.add_le_add_left (Nat.mul_le_mul_right _ len) _)
  refine ⟨d, pos, hd, ?_⟩
  rintro _ ⟨j, rfl⟩
  exact tame_re (sum _ ⟨_, by simpa using len.trans Nat.lt_two_pow_self.le,
    List.forall_mem_map.2 fun w hw => ⟨w, hw, j, rfl⟩, rfl⟩)

theorem length_approx_le : (approx a q).length ≤ n * (4 * n + 1) ^ 2 + 1 :=
  (List.dedup_sublist _).length_le.trans
    ((List.length_filterMap_le ..).trans ((List.length_map ..).trans_le (length_cells_le ..)))

end Roots

/-! ## Time -/

variable {Γ : Ctx} {n q j : Γ.ι → ℕ} {a : ∀ i, Fin (n i + 1) → ℤ} {w : Γ.ι → QI}

namespace Roots

private theorem un_degree (ha : Poly Γ a) : PolyU Γ n := ha.enum_of_fun.un.un_pred

private derive_poly radius half center taylorAt Keep quarters

@[poly] private theorem poly_cells (ha : Poly Γ a) (hj : PolyU Γ j) : Poly Γ fun i => cells (a i) (j i) := by
  have hn := un_degree ha
  refine .seq (fun i => cells (a i)) (fun i j l => (quarters l).filter fun p =>
    Keep (a i) (center (a i) (j + 1) p) (2 * half (a i) (j + 1))) hj (by simp only [cells]; poly) (fun _ _ _ => rfl)
      (by poly)
    ((((Small.nat_le_two_pow hj.bd).prod (.nat_le_two_pow hj.bd)).list
      (n := fun i => n i * (4 * n i + 1) ^ 2 + 1) (by poly)).mono ?_)
  rintro i _ ⟨t, ht, rfl⟩
  have := Nat.pow_le_pow_right two_pos ht
  exact ⟨length_cells_le .., fun _ h => ⟨(cells_lt _ h).1.le.trans this, (cells_lt _ h).2.1.le.trans this⟩⟩

@[poly] private theorem poly_level (ha : Poly Γ a) (hq : PolyU Γ q) : PolyU Γ fun i => level (a i) (q i) := by
  have hn := un_degree ha
  simp only [level]; poly

@[poly] theorem poly_value {p : ∀ i, Fin (n i) → ℚ} (hp : Poly Γ p) (hw : Poly Γ w) :
    Poly Γ fun i => value (p i) (w i) := by
  poly [value]

@[poly] theorem poly_quotient {j : ∀ i, Fin (n i)} (ha : Poly Γ a) (hw : Poly Γ w) (hj : Poly Γ j) :
    Poly Γ fun i => quotient (a i) (w i) (j i) := by
  have hn' := un_degree ha
  poly [quotient]

derive_poly slope

private theorem poly_weightedSum {L : Γ.ι → List (QI × QI)} (ha : Poly Γ a) (hL : Poly Γ L) :
    Poly Γ fun i (j : Fin (n i)) => ((L i).map fun p => quotient (a i) p.1 j * p.2).sum.re := by poly [un_degree]

/-- The numbers `f'(w)⁻¹` are computed once. -/
@[poly] theorem poly_lagrangeApprox {l : Γ.ι → List QI} (ha : Poly Γ a) (hl : Poly Γ l) :
    Poly Γ fun i => lagrangeApprox (a i) (l i) :=
  have weighted : Poly Γ fun i => (l i).map fun w => (w, (slope (a i) w)⁻¹) := by poly
  (poly_weightedSum ha weighted).congr fun _ => by
    ext
    simp [lagrangeApprox, Function.comp_def]

derive_poly lip

end Roots

private theorem Roots.poly_centers {j : Γ.ι → ℕ} (ha : Poly Γ a) (hj : PolyU Γ j) :
    Poly Γ fun i => (Roots.cells (a i) (j i)).map (Roots.center (a i) (j i)) := by poly

/-- The time is polynomial in the size of the coefficients and in `q`. -/
@[poly] theorem Poly.approxRoots (ha : Poly Γ a) (hq : PolyU Γ q) : Poly Γ fun i => Roots.approx (a i) (q i) := by
  have hn := Roots.un_degree ha
  let j i := Roots.level (a i) (q i) + (2 * Roots.radius (a i)).size + n i + 2
  have hj : PolyU Γ j := by simp only [j]; poly
  have hl : Poly Γ fun i => (Roots.cells (a i) (j i)).map (Roots.center (a i) (j i)) :=
    Roots.poly_centers ha hj
  refine .resize_small (.list_dedup (hl.list_filterMap (hl.weaken.list_find? (by poly))))
    ((Small.htOn (.const 1) hj.bd fun _ => Roots.htOn_approx).list (n := fun i => n i * (4 * n i + 1) ^ 2 + 1)
      (by poly))
    fun _ => ⟨Roots.length_approx_le, fun _ => id⟩

/-- The subdivision of squares approximates the zeros. -/
noncomputable instance (n : ℕ) : (Roots.task n).Method where
  out x := Roots.approx x.1 x.2
  spec x squarefree :=
    have ⟨z, zeros, near, le, _⟩ := Roots.approx_spec x.1 squarefree x.2
    ⟨z, zeros, near.imp fun _ _ h => h.trans le⟩

@[poly] theorem Poly.runRoots (ha : Poly Γ a) (hq : PolyU Γ q) : Poly Γ fun i => (Roots.task (n i)).run (a i, q i) :=
  .approxRoots ha hq

end QL
