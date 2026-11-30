/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Data.Height.Matrix
public import QL.Algo.Draw.Klein.Centers
import QL.LinAlg.Positive.Factor
import QL.Text.Alg.Course.Meets
import QL.Algo.Lattice.Rat.Plane

/-! # Rules for the sampler of Klein and of Gentry, Peikert and Vaikuntanathan, for any one-dimensional sampler -/

public section

open scoped ENNReal

theorem QL.Draw.polyU_dim {Γ : Ctx} {k : Γ.ι → ℕ} {t : ∀ i, Fin (k i) → ℚ} (ht : Poly Γ t) : PolyU Γ k := by poly

namespace QL.Klein

open Alg Draw Matrix

variable {S : Interface} {k : ℕ} {α : Type} [Zero α] [Enc α] {D : Fin k → (Fin k → α) → Alg S α} {L : Laws S}
  {ans : AllowedAnswers S}

theorem dist_pass {κ} (h : ∀ i z, (D i z).Dist L (κ i z)) : (pass D).Dist L (inTurn κ (List.finRange k).reverse) :=
  .forEach fun i _ z => (h i z).map_step _

/-- The property `P i z x` of the draw `x` of `z_i` depends only on the `z_j` with `j > i`. -/
@[expose] def Later {α : Type} (P : Fin k → (Fin k → α) → α → Prop) : Prop :=
  ∀ i z z', (∀ j, i < j → z j = z' j) → P i z = P i z'

/-- The integers that were drawn for `u` have the property `P`; the others are zero. -/
@[expose] def Drawn (P : Fin k → (Fin k → α) → α → Prop) (u : List (Fin k)) (z : Fin k → α) : Prop :=
  ∀ j, if j ∈ u then P j z (z j) else z j = 0

variable {P : Fin k → (Fin k → α) → α → Prop}

omit [Enc α] in
theorem drawn_nil : Drawn P [] 0 := by simp [Drawn]

omit [Enc α] in
theorem Drawn.step (later : Later P) {u l v z} {x : α} (e : (List.finRange k).reverse = u ++ l :: v) (h : Drawn P u z)
    (hx : P l z x) : Drawn P (u ++ [l]) (Function.update z l x) := by
  have order := List.pairwise_append.1 (e ▸ List.pairwise_reverse.2 (List.pairwise_lt_finRange k) :
    (u ++ l :: v).Pairwise (· > ·))
  have same {j} (le : l ≤ j) : P j (Function.update z l x) = P j z :=
    later _ _ _ fun _ lt => Function.update_of_ne (le.trans_lt lt).ne' ..
  intro j
  obtain rfl | ne := eq_or_ne j l
  · simpa [same le_rfl] using hx
  have before := h j
  by_cases hj : j ∈ u
  · simpa [hj, ne, same (order.2.2 j hj l List.mem_cons_self).le] using before
  · simpa [hj, ne] using before

theorem sure_pass (h : ∀ i z, (D i z).Sure ans (P i z)) (later : Later P) :
    (pass D).Sure ans fun z => ∀ i, P i z (z i) := by
  refine (Sure.forEach (Drawn P) drawn_nil ?_).mono fun z drawn i => by simpa using drawn i
  rintro u i v z e drawn _ ⟨x, o, _, -, rfl⟩
  exact drawn.step later e (h i z x o)

/-! ## Rational Gram matrices -/

theorem sure_drawAt {α : Type} {D : ℚ → ℚ → Alg S α} {G t sq} {i : Fin k} {z P}
    (h : (D (sqAt G sq i) (ctr G t z i)).Sure ans P) : (drawAt D (ortho G sq) t i z).Sure ans P := .step_bind h

theorem dist_passAt {D : ℚ → ℚ → Alg S ℤ} {G t sq} {κ : Fin k → (Fin k → ℤ) → PMF ℤ}
    (h : ∀ i z, (D (sqAt G sq i) (ctr G t z i)).Dist L (κ i z)) :
    (passAt D G t sq).Dist L (inTurn κ (List.finRange k).reverse) := dist_pass (D := drawAt D (ortho G sq) t) h

/-- The integers that were drawn lie within `R` of their centers. -/
abbrev Near (G : Matrix (Fin k) (Fin k) ℚ) (t R : Fin k → ℚ) : List (Fin k) → (Fin k → ℤ) → Prop :=
  Drawn fun j z x => |x - ctr G t z j| ≤ R j

variable {G : Matrix (Fin k) (Fin k) ℚ} {t R : Fin k → ℚ}

theorem later_near : Later fun j z x => |x - ctr G t z j| ≤ R j := fun _ _ _ same => by simp only [ctr_congr same]

/-- The pair `x` holds the center `ĉ_j` and an integer within `R j` of it. -/
abbrev AtCenter (G : Matrix (Fin k) (Fin k) ℚ) (t R : Fin k → ℚ) (j : Fin k) (w : WithCenters k) (x : ℤ × ℚ) : Prop :=
  x.2 = ctr G t w.ints j ∧ |x.1 - ctr G t w.ints j| ≤ R j

theorem later_atCenter : Later (AtCenter G t R) := fun _ w w' same => by
  have center := ctr_congr (G := G) (t := t) (z := WithCenters.ints w) (z' := WithCenters.ints w') fun j lt =>
    congrArg Prod.fst (same j lt)
  funext x
  simp only [AtCenter, center]

theorem Drawn.near {u} {w : WithCenters k} (h : Drawn (AtCenter G t R) u w) : Near G t R u w.ints := fun j => by
  have entry := h j
  split at entry
  · exact (ite_eq_left ‹_›).mpr entry.2
  · exact (ite_eq_right ‹_›).mpr (congrArg Prod.fst entry)

/-- A pass can be completed by the integers nearest to the centers. -/
private theorem Near.complete (half : ∀ l, 1 / 2 ≤ R l) {u v z} (e : (List.finRange k).reverse = u ++ v)
    (h : Near G t R u z) : ∃ z', (∀ j ∈ u, z' j = z j) ∧ Near G t R (List.finRange k).reverse z' := by
  induction v generalizing u z with
  | nil => exact ⟨z, fun _ _ => rfl, by simpa [e] using h⟩
  | cons l v ih =>
    have nearest : |round (ctr G t z l) - ctr G t z l| ≤ R l :=
      (abs_sub_comm ..).trans_le ((abs_sub_round _).trans (half l))
    obtain ⟨z', same, near⟩ := ih (by simpa using e) (h.step later_near e nearest)
    have fresh : l ∉ u := fun hl => (List.nodup_append.1 (e ▸ List.nodup_reverse.2 (List.nodup_finRange k))).2.2 l hl l
      List.mem_cons_self rfl
    exact ⟨z', fun j hj => (same j (by simp [hj])).trans
      (Function.update_of_ne (ne_of_mem_of_not_mem hj fresh) ..), near⟩

/-- Proof of P02 Lemma A.2 (a): the bound for `‖y‖²` bounds the coordinates `z_i + t_i = ⟨b_i^*, y⟩`. -/
private theorem Near.size_le (hG : G.PosDef) (half : ∀ l, 1 / 2 ≤ R l) {u v z} (e : (List.finRange k).reverse = u ++ v)
    (h : Near G t R u z) (j) : |(z j : ℚ)| ≤ |G⁻¹ j j| * ∑ i, gsSq G i * R i ^ 2 + 1 + |t j| := by
  have pos := gsSq_pos hG
  by_cases hj : j ∈ u
  swap
  · rw [show z j = 0 by simpa [hj] using h j, Int.cast_zero, abs_zero]
    positivity
  obtain ⟨z', same, near⟩ := h.complete half e
  have norm_le : quad G (fun j => t j + z' j) ≤ ∑ i, gsSq G i * R i ^ 2 := by
    rw [quad_eq_sum_ctr hG]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      (sq_abs (z' i - ctr G t z' i) ▸ pow_le_pow_left₀ (abs_nonneg _) (by simpa using near i) 2) (pos i).le
  have coordinate := coord_sq_le hG (fun j => t j + z' j) j
  grw [le_abs_self (G⁻¹ j j), norm_le, same j hj] at coordinate
  have triangle : |(z j : ℚ)| ≤ |t j + z j| + |t j| := by simpa using abs_sub (t j + z j) (t j)
  nlinarith [sq_abs (t j + z j), sq_nonneg (|t j + z j| - 1), abs_nonneg (t j + z j)]

variable {Γ : Ctx} {k : Γ.ι → ℕ} {G : ∀ i, Matrix (Fin (k i)) (Fin (k i)) ℚ} {t R : ∀ i, Fin (k i) → ℚ} {sq : Γ.ι → ℚ}
  {z : ∀ i, Fin (k i) → ℤ} {j : ∀ i, Fin (k i)} (hG : Poly Γ G) (h0 : ∀ i l, gsSq (G i) l ≠ 0)
include hG h0

omit hG h0 in
private theorem poly_shifted (ht : Poly Γ t) (hz : Poly Γ z) : Poly Γ fun i j => t i j + z i j :=
  ht.pi_add (hz.fun_map (φ := fun _ (a : ℤ) => (a : ℚ)) Poly.var.rat_intCast) (Poly.var.fst.rat_add Poly.var.snd)

theorem poly_ctr (ht : Poly Γ t) (hz : Poly Γ z) (hj : Poly Γ j) : Poly Γ fun i => ctr (G i) (t i) (z i) (j i) :=
  (hG.gsCenter h0 (poly_shifted ht hz) hj).rat_sub (ht.app hj)

theorem poly_ortho (hs : Poly Γ sq) : Poly Γ fun i => ortho (G i) (sq i) :=
  have tables := hG.gsTables h0
  (Poly.lam hG.enum_of_matrix (hs.weaken.rat_div (tables.snd.weaken.app .var))).mk tables.fst

/-- The centers, from the recorded coefficients. -/
theorem poly_ctr_of_ortho (hg : Poly Γ fun i => ortho (G i) (sq i)) (ht : Poly Γ t) (hz : Poly Γ z) (hj : Poly Γ j) :
    Poly Γ fun i => ctr (G i) (t i) (z i) (j i) :=
  (have shifted := poly_shifted ht hz; hG.gsCenter_of_column (fun _ => h0 _) shifted
    ((hg.snd.weaken.app .var).app hj.weaken)).rat_sub (ht.app hj)

omit hG h0 in
theorem poly_ints {w : ∀ i, WithCenters (k i)} (hw : Poly Γ w) : Poly Γ fun i => (w i).ints :=
  hw.fun_map (φ := fun _ (x : ℤ × ℚ) => x.1) Poly.var.fst

omit hG h0 in
theorem poly_ctrs {w : ∀ i, WithCenters (k i)} (hw : Poly Γ w) : Poly Γ fun i => (w i).ctrs :=
  hw.fun_map (φ := fun _ (x : ℤ × ℚ) => x.2) Poly.var.snd

omit h0 in
theorem small_near (hk : PolyU Γ k) (ht : Poly Γ t) (hR : Poly Γ R) (pd : ∀ i, (G i).PosDef)
    (half : ∀ i l, 1 / 2 ≤ R i l) : Small Γ (fun i => Fin (k i) → ℤ) fun i z =>
      ∃ u v, (List.finRange (k i)).reverse = u ++ v ∧ Near (G i) (t i) (R i) u z := by
  have digits : PBd Γ fun i => 5 * leafCount (G i) + 2 * leafCount (R i) + k i + leafCount (t i) + 2 := by poly
  refine ((Small.int_abs_le_two_pow digits).finPi hk.bd).mono ?_
  rintro i z ⟨u, v, e, h⟩ j
  have inverse := (Ht.inv_of_leafCount (G i)).abs_le j j
  have term l : gsSq (G i) l * R i l ^ 2 ≤ 2 ^ leafCount (G i) * (2 ^ leafCount (R i)) ^ 2 := by
    grw [gsSq_le_diag (pd i) l, le_abs_self (G i l l), ← sq_abs,
      rat_abs_le_of_leafCount (leafCount_entry_le (G i) l l), rat_abs_le_of_leafCount (leafCount_apply_le (R i) l)]
  have norm := Finset.sum_le_card_nsmul .univ _ _ fun l _ => term l
  have one {a : ℕ} : (1 : ℚ) ≤ 2 ^ a := one_le_pow₀ one_le_two
  refine Int.cast_le (R := ℚ).1 (Int.cast_abs.trans_le ((h.size_le (pd i) (half i) e j).trans ?_))
  grw [norm, inverse, rat_abs_le_of_leafCount (leafCount_apply_le (t i) j), Finset.card_fin, nsmul_eq_mul,
    (mod_cast (k i).lt_two_pow_self.le : (k i : ℚ) ≤ 2 ^ k i)]
  push_cast
  rw [show (2 : ℚ) ^ (4 * leafCount (G i)) * (2 ^ k i * (2 ^ leafCount (G i) * (2 ^ leafCount (R i)) ^ 2)) =
    2 ^ (5 * leafCount (G i) + 2 * leafCount (R i) + k i) by ring, pow_add _ _ 2, pow_add _ _ (leafCount (t i))]
  nlinarith [one (a := 5 * leafCount (G i) + 2 * leafCount (R i) + k i), one (a := leafCount (t i))]

/-- The integers stay small together with their centers. -/
theorem small_centered (hk : PolyU Γ k) (ht : Poly Γ t) (hR : Poly Γ R) (pd : ∀ i, (G i).PosDef)
    (half : ∀ i l, 1 / 2 ≤ R i l) : Small Γ (fun i => WithCenters (k i)) fun i w =>
      ∃ u v, (List.finRange (k i)).reverse = u ++ v ∧ Drawn (AtCenter (G i) (t i) (R i)) u w := by
  have entry := ((small_near hG hk ht hR pd half).prod (Small.fin hk.bd)).image
    (f := fun i x => (x.1 x.2, ctr (G i) (t i) x.1 x.2)) ((Poly.var.fst.app Poly.var.snd).mk
      (poly_ctr hG.weaken (fun _ => h0 _) ht.weaken Poly.var.fst Poly.var.snd))
  refine ((entry.or (Poly.const (0 : ℤ × ℚ)).small).finPi hk.bd).mono ?_
  rintro i w ⟨u, v, e, h⟩ j
  have drawn := h j
  split at drawn
  · exact .inl ⟨(WithCenters.ints w, j), ⟨⟨u, v, e, h.near⟩, trivial⟩, Prod.ext rfl drawn.1⟩
  · exact .inr drawn

/-- The draw of one integer takes polynomial time if `D` does. -/
theorem brisk_drawAt {S : Γ.ι → Interface} [∀ i, InterfaceCode (S i)] {ans : ∀ i, AllowedAnswers (S i)}
    {α : Type} [Enc α] {D : ∀ i, ℚ → ℚ → Alg (S i) α} (hg : Poly Γ fun i => ortho (G i) (sq i)) (ht : Poly Γ t)
    (hz : Poly Γ z) (hj : Poly Γ j)
    (hD : ∀ {P}, Poly (Γ.ext (fun _ => ℚ × ℚ) P) (fun p => sqAt (G p.1) (sq p.1) (j p.1)) →
      Poly (Γ.ext _ P) (fun p => ctr (G p.1) (t p.1) (z p.1) (j p.1)) → Brisk (Γ.ext _ P) (fun p => ans p.1)
        fun p => D p.1 (sqAt (G p.1) (sq p.1) (j p.1)) (ctr (G p.1) (t p.1) (z p.1) (j p.1))) :
    Brisk Γ ans fun i => drawAt (D i) (ortho (G i) (sq i)) (t i) (j i) (z i) :=
  .step_share ((hg.fst.app hj).mk (poly_ctr_of_ortho hG h0 hg ht hz hj)) fun recorded => hD recorded.fst recorded.snd

variable {S : Γ.ι → Interface} [∀ i, InterfaceCode (S i)] {ans : ∀ i, AllowedAnswers (S i)}
  {D : ∀ i, ℚ → ℚ → Alg (S i) ℤ} (hk : PolyU Γ k) (ht : Poly Γ t)
include hk

omit hG h0 in
/-- The pass takes polynomial time if the draws do and the integers stay small. -/
theorem brisk_pass {D : ∀ i, Fin (k i) → (Fin (k i) → α) → Alg (S i) α}
    {P : ∀ i, Fin (k i) → (Fin (k i) → α) → α → Prop} (later : ∀ i, Later (P i))
    (sure : ∀ i l z, (D i l z).Sure (ans i) (P i l z))
    (small : Small Γ (fun i => Fin (k i) → α) fun i z =>
      ∃ u v, (List.finRange (k i)).reverse = u ++ v ∧ Drawn (P i) u z)
    (hD : ∀ {P}, Brisk (Γ.ext (fun i => Fin (k i) × (Fin (k i) → α)) P) (fun p => ans p.1)
      fun p => D p.1 p.2.1.1 p.2.1.2) : Brisk Γ ans fun i => pass (D i) := by
  unfold pass
  refine .forEach (fun i => Drawn (P i)) (fun _ => drawn_nil) ?_ small (by poly) (by poly)
    (hD.bind (.step _ (by poly)))
  rintro i u l v z e h _ ⟨x, o, _, -, rfl⟩
  exact h.step (later i) e (sure i l z x o)

include ht in
/-- The draws lie within `R` of their centers (proof of P02 Lemma A.2 (a)). -/
theorem brisk_pass_drawAt (hR : Poly Γ R) (pd : ∀ i, (G i).PosDef) (half : ∀ i l, 1 / 2 ≤ R i l)
    (sure : ∀ i l c, (D i (sqAt (G i) (sq i) l) c).Sure (ans i) fun x => |x - c| ≤ R i l)
    (hD : ∀ {Δ : Ctx} {φ}, Δ.Le Γ φ → ∀ {s c : Δ.ι → ℚ}, Poly Δ c → Poly Δ s →
      Brisk Δ (fun p => ans (φ p)) fun p => D (φ p) (s p) (c p)) (hg : Poly Γ fun i => ortho (G i) (sq i)) :
    Brisk Γ ans fun i => pass (drawAt (D i) (ortho (G i) (sq i)) (t i)) :=
  brisk_pass hk (fun _ => later_near) (fun i l _ => sure_drawAt (sure i l _)) (small_near hG hk ht hR pd half)
    (brisk_drawAt hG.weaken (fun _ => h0 _) hg.weaken ht.weaken Poly.var.snd Poly.var.fst
      fun width center => hD Ctx.Le.refl.ext.ext center width)

end QL.Klein
