/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Algo.Lattice.Rat.Schmidt
public import QL.Algo.Lattice.Rat.GsList
import QL.Lattice.Reduce.Gram.FullRank
import QL.Run.Inside.Det
import QL.Poly.Tactic.Enc.Derive
import QL.Data.Matrix.Det
import QL.Data.ZModule.Hermite
import QL.LinAlg.Positive.Factor
import QL.Poly.Tactic.Reuse.Keep
public import QL.Lattice.Reduce.Gram.Size
import QL.Analysis.Operator.Form
import QL.LinAlg.Form.Integer

/-! # Polynomial time: nearest plane, size reduction, bases from full-rank sets, enumeration -/

public section

namespace QL

open Matrix

variable {Γ : Ctx} {n : Γ.ι → ℕ}

theorem Small.int_abs_le_rat {q : Γ.ι → ℚ} (h : Poly Γ q) : Small Γ (fun _ => ℤ) fun i z => |(z : ℚ)| ≤ q i :=
  (Small.int_abs_le h.rat_floor).mono fun _ _ h => Int.le_floor.2 (by exact_mod_cast h)

theorem rows_le_two_pow {n : ℕ} {α R : Type} [Enc α] [Semiring R] [PartialOrder R] [IsOrderedRing R]
    (G : Matrix (Fin n) (Fin n) α) : (n : R) ≤ 2 ^ leafCount G := by
  simpa using Nat.mono_cast (α := R) ((rows_le_leafCount G).trans Nat.lt_two_pow_self.le)

private theorem ht_rowsGram {n b : ℕ} (G : Matrix (Fin n) (Fin n) ℚ) {B : Matrix (Fin n) (Fin n) ℤ}
    (h : ∀ i j, |B i j| ≤ 2 ^ b) : Ht (2 * b + 3 * leafCount G) (rowsGram G B) := by
  have := rows_le_leafCount G
  exact ((Ht.of_leafCount G).rowsGram h).mono (by omega)

private theorem basis_bits {n : ℕ} {G : Matrix (Fin n) (Fin n) ℚ} {V : Matrix (Fin n) (Fin n) ℤ} (hG : G.PosDef)
    (hV : V.det ≠ 0) (k j) :
    |basisOfFullRank G V k j| ≤ 2 ^ (n * (3 * leafCount G) + 5 * leafCount G + 2 * leafCount V) := by
  have gram_le i : rowsGram G V i i ≤ 2 ^ (2 * leafCount V + 3 * leafCount G) :=
    (le_abs_self _).trans ((ht_rowsGram G (abs_entry_le_leafCount V)).abs_le i i)
  have form_le :
      quadZ G (basisOfFullRank G V k) ≤ 2 ^ leafCount G * 2 ^ (2 * leafCount V + 3 * leafCount G) :=
    calc _ = rowsGram G (basisOfFullRank G V) k k := (rowsGram_apply_self ..).symm
      _ ≤ n * 2 ^ (2 * leafCount V + 3 * leafCount G) :=
        (le_abs_self _).trans (abs_gram_basisOfFullRank_le hG hV gram_le k k)
      _ ≤ _ := by grw [rows_le_two_pow G]
  have coord_le := abs_intCast_le_mul hG (le_of_abs_le ((Ht.of_leafCount G).inv.abs_le j j)) form_le
  rw [← pow_add, ← pow_add, Fintype.card_fin] at coord_le
  exact_mod_cast coord_le.trans (pow_le_pow_right₀ one_le_two (by nlinarith [rows_le_leafCount G]))

/-! ## The outputs of the texts of the nearest plane algorithm and of size reduction -/

section
open Alg hiding pure bind

variable {n : ℕ} {K : Type} [Field K] [LinearOrder K] [FloorRing K] {G : Matrix (Fin n) (Fin n) K}

/-- The coordinates of `x` from `m` on. -/
private def tailFrom (x : Fin n → ℤ) (m : ℕ) : Fin n → ℤ := fun j => if m ≤ (j : ℕ) then x j else 0

private theorem update_tailFrom (x : Fin n → ℤ) (i : Fin n) :
    Function.update (tailFrom x (i + 1)) i (x i) = tailFrom x i := by
  funext j
  rcases eq_or_ne j i with rfl | ne
  · simp [tailFrom]
  · simp [tailFrom, Function.update_of_ne ne, lt_iff_le_and_ne, ne.symm, Fin.val_inj]

private theorem tailFrom_zero (x : Fin n → ℤ) : tailFrom x 0 = x := funext fun _ => ite_eq_left (Nat.zero_le _)

/-- A loop that finds the coordinates below `m`, the last one first, each from the later ones. -/
private theorem foldl_update_below {x : Fin n → ℤ} {c : Fin n → (Fin n → ℤ) → ℤ} {m : ℕ} (hm : m ≤ n)
    (hc : ∀ i : Fin n, (i : ℕ) < m → c i (tailFrom x (i + 1)) = x i) {u v} (split : LLL.below n m = u ++ v) :
    u.foldl (fun y i => Function.update y i (c i y)) (tailFrom x m) = tailFrom x v.length := by
  induction m generalizing u with
  | zero => simp_all [LLL.below]
  | succ m ih =>
    obtain _ | ⟨i, u⟩ := u
    · have : v.length = m + 1 := by simpa [LLL.below, hm] using congrArg List.length split.symm
      simp [this]
    · rw [LLL.below_succ hm, List.cons_append, List.cons.injEq] at split
      obtain ⟨rfl, split⟩ := split
      rw [List.foldl_cons, hc ⟨m, hm⟩ m.lt_succ_self, update_tailFrom x ⟨m, hm⟩]
      exact ih (by omega) (fun i hi => hc i (by omega)) split

omit [LinearOrder K] [FloorRing K] in
private theorem sum_tailFrom (x : Fin n → ℤ) (i : Fin n) :
    ∑ j, gsMu G j i * tailFrom x (i + 1) j = ∑ j, gsMu G j i * x j :=
  Finset.sum_congr rfl fun j _ => by
    rcases lt_or_ge i j with lt | le
    · simp [tailFrom, lt]
    · simp [gsMu_eq_zero G le]

private theorem plane_partial (G : Matrix (Fin n) (Fin n) K) (t : Fin n → K) {u v} (split : LLL.below n n = u ++ v) :
    u.foldl (fun y i => Function.update y i ⌈t i + ∑ j, gsMu G j i * (t j - y j) - 1 / 2⌉) 0 =
      tailFrom (nearestPlane G t) v.length := by
  rw [show (0 : Fin n → ℤ) = tailFrom (nearestPlane G t) n from funext fun j => (ite_eq_right j.2.not_ge).symm]
  refine foldl_update_below le_rfl (fun i _ => ?_) split
  simp only [mul_sub, Finset.sum_sub_distrib, sum_tailFrom, nearestPlane_apply G t i, add_sub_assoc]

private theorem sizeRed_partial [IsStrictOrderedRing K] (G : Matrix (Fin n) (Fin n) K) (k : Fin n) {u v}
    (split : LLL.below n k = u ++ v) :
    u.foldl (fun (y : Fin n → ℤ) i => Function.update y i (-round (∑ j, gsMu G j i * y j))) (Pi.single k 1) =
      tailFrom (sizeRed G k) v.length := by
  have first : Pi.single k 1 = tailFrom (sizeRed G k) k := funext fun j => by
    rcases lt_trichotomy j k with lt | rfl | lt
    · simp [tailFrom, lt.ne, lt.not_ge]
    · simp [tailFrom, sizeRed_diag]
    · simp [tailFrom, lt.ne', sizeRed_lower G lt]
  rw [first]
  refine foldl_update_below k.2.le (fun i lt => ?_) split
  rw [sum_tailFrom, sizeRed_apply G k i, Pi.single_eq_of_ne (Fin.ne_of_lt lt), round_eq, ← Int.ceil_neg]
  congr 1
  ring

/-- The rows in `u` are done. -/
private def rowsDone (G : Matrix (Fin n) (Fin n) K) (u : List (Fin n)) : Matrix (Fin n) (Fin n) ℤ :=
  .of fun k => if k ∈ u then sizeRed G k else (1 : Matrix (Fin n) (Fin n) ℤ) k

private theorem updateRow_rowsDone (u k) : (rowsDone G u).updateRow k (sizeRed G k) = rowsDone G (u ++ [k]) := by
  ext i j
  rcases eq_or_ne i k with rfl | ne
  · simp [rowsDone]
  · simp [rowsDone, ne]

theorem foldl_planeRound (t : Fin n → K) : (LLL.below n n).foldl (planeRound (of (gsMu G)) t) 0 = nearestPlane G t :=
  (plane_partial G t (List.append_nil _).symm).trans (tailFrom_zero _)

variable {S : Interface} {ans : AllowedAnswers S}

theorem out_planeText [Enc K] {t x} : (planeText G t).Out ans x ↔ x = nearestPlane G t := by
  simp only [planeText, bind_eq, out_bind, out_step, exists_eq_left]
  exact out_forEach_step.trans (Eq.congr_right (foldl_planeRound t))

variable [IsStrictOrderedRing K]

private theorem out_sizeRedRow {k x} : (sizeRedRow (.of (gsMu G)) k).Out ans x ↔ x = sizeRed G k :=
  out_forEach_step.trans (Eq.congr_right ((sizeRed_partial G k (List.append_nil _).symm).trans (tailFrom_zero _)))

theorem value_sizeRedRow {k} (O : ∀ q, S.Answer q) : (sizeRedRow (.of (gsMu G)) k).value O = sizeRed G k :=
  (out_sizeRedRow.2 rfl).value_eq

/-- The loop of `sizeRedText` over the vectors. -/
private def sizeRedRows (μ : Matrix (Fin n) (Fin n) K) : Alg S (Matrix (Fin n) (Fin n) ℤ) :=
  forEach (List.finRange n) 1 fun k N => do pure (N.updateRow k (← sizeRedRow μ k))

private theorem sure_sizeRedRows : (sizeRedRows (.of (gsMu G))).Sure ans (· = sizeRed G) := by
  refine (Sure.forEach (fun u N => N = rowsDone G u) rfl ?_).mono fun N e => e.trans (by ext; simp [rowsDone])
  rintro u k v _ - rfl _ ⟨x, o, rfl⟩
  rw [out_sizeRedRow.1 o, updateRow_rowsDone]

theorem sure_sizeRedText [Enc K] : (sizeRedText G).Sure ans (· = sizeRed G) :=
  .bind (.step (P := (· = .of (gsMu G))) rfl) fun _ e => e ▸ sure_sizeRedRows

theorem sure_basisOfFullRankText {G : Matrix (Fin n) (Fin n) ℚ} {V : Matrix (Fin n) (Fin n) ℤ} :
    (basisOfFullRankText G V).Sure ans (· = basisOfFullRank G V) := by
  refine .bind (.step (P := (· = flagBasis V)) rfl) ?_
  rintro _ rfl
  refine .bind sure_sizeRedText ?_
  rintro _ rfl
  exact .step rfl

end

namespace Poly

private theorem growth_le (a b n : ℕ) : (2 ^ a + 1) * (2 + 2 ^ b) ^ n ≤ (2 : ℚ) ^ (a + 1 + n * (b + 2)) := by
  have one_le (c : ℕ) : (1 : ℚ) ≤ 2 ^ c := one_le_pow₀ one_le_two
  calc (2 ^ a + 1) * (2 + 2 ^ b) ^ n ≤ (2 ^ a * 2 ^ 1) * (2 ^ b * 2 ^ 2 : ℚ) ^ n := by
        gcongr ?_ * ?_ ^ n <;> linarith [one_le a, one_le b]
    _ = 2 ^ (a + 1 + n * (b + 2)) := by rw [← pow_add, ← pow_add, ← pow_mul, ← pow_add, mul_comm]

/-- A vector whose coordinates are rounded combinations of the later ones. -/
private theorem abs_le_of_ceil {n a b : ℕ} {x : Fin n → ℤ} {m : Fin n → Fin n → ℚ} {u : Fin n → ℚ}
    (h0 : ∀ j k, j ≤ k → m j k = 0) (hx : ∀ k, x k = ⌈u k - ∑ j, m j k * x j - 1 / 2⌉) (hm : ∀ j k, |m j k| ≤ 2 ^ b)
    (hu : ∀ k, |u k| ≤ 2 ^ a) (j) :
    |x j| ≤ 2 ^ (a + 1 + n * (b + 2)) := by
  have step k : |(x k : ℚ)| ≤ 2 ^ a + 1 + |∑ j, m j k * x j| := by
    have := hu k
    rw [hx k]
    generalize ∑ j, m j k * x j = s
    grind [Int.le_ceil (u k - s - 1 / 2), Int.ceil_lt_add_one (u k - s - 1 / 2)]
  have coord_le : |(x j : ℚ)| ≤ 2 ^ (a + 1 + n * (b + 2)) :=
    calc |(x j : ℚ)| ≤ ∑ k, |(x k : ℚ)| :=
          Finset.single_le_sum (f := fun k => |(x k : ℚ)|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
      _ ≤ (2 ^ a + 1) * (2 + 2 ^ b) ^ n := sum_abs_le_of_later (by positivity) (by positivity) h0 hm step
      _ ≤ 2 ^ (a + 1 + n * (b + 2)) := growth_le ..
  exact_mod_cast coord_le

end Poly

derive_poly LLL.below

section
open Alg hiding pure bind

variable {S : Γ.ι → Interface} [∀ i, InterfaceCode (S i)] {ans : ∀ i, AllowedAnswers (S i)} {pace : Pace}
  {G : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℚ} (hG : Poly Γ G) (h0 : ∀ i k, QL.gsSq (G i) k ≠ 0)

private theorem small_tailFrom {x : ∀ i, Fin (n i) → ℤ} {b : Γ.ι → ℕ} (hE : PolyEnum Γ fun i => Fin (n i))
    (hb : PBd Γ b) (le : ∀ i j, |x i j| ≤ 2 ^ b i) :
    Small Γ (fun i => Fin (n i) → ℤ) fun i y => ∃ m, y = tailFrom (x i) m := by
  refine (Small.pi hE (.int_abs_le_two_pow hb)).mono ?_
  rintro i _ ⟨m, rfl⟩ j
  unfold tailFrom
  split
  exacts [le i j, by simp]

include hG h0

/-- The vectors that the nearest plane algorithm holds are small. -/
theorem small_planeRounds {t : ∀ i, Fin (n i) → ℚ} (ht : Poly Γ t) (hn : Known hG.enum_of_matrix := by poly) :
    Small Γ (fun i => Fin (n i) → ℤ) fun i y =>
    ∃ u v, LLL.below (n i) (n i) = u ++ v ∧ y = u.foldl (planeRound (of (gsMu (G i))) (t i)) 0 := by
  have hE : PolyEnum Γ fun i => Fin (n i) := hn
  obtain ⟨b, hb, μ_le⟩ := Poly.gsMu_small hG h0
  have center i k := (HtOn.values (t i)).add
    ((HtOn.gsMu (h0 i) k).dot (.values (t i)) (card_le_two_pow_leafCount (t i)))
  have states := small_tailFrom hE (b := fun i => leafCount (t i) + (2 * leafCount (G i) + 2 * leafCount (G i) +
      leafCount (t i) + leafCount (t i)) + 1 + 1 + n i * (b i + 2)) (by poly) fun i =>
    Poly.abs_le_of_ceil (fun _ _ => gsMu_eq_zero _) (nearestPlane_apply (G i) (t i))
      (fun j k => rat_abs_le_of_leafCount (μ_le i _ ⟨j, k, rfl⟩)) fun k =>
        have ⟨_, _, _, tame⟩ := center i k
        mod_cast (tame_rat.1 (tame _ ⟨_, _, ⟨k, rfl⟩, ⟨_, _, (⟨·, rfl⟩), (⟨·, rfl⟩), rfl⟩, rfl⟩)).2
  exact states.mono fun i y ⟨u, v, split, e⟩ => ⟨_, e.trans (plane_partial _ _ split)⟩

/-- The nearest plane algorithm, from the table of the coefficients `μ_jk`. -/
theorem feas_planeText_of_gsMu {t : ∀ i, Fin (n i) → ℚ} (ht : Poly Γ t)
    (coefficients : Poly Γ fun i => of (gsMu (G i))) (hn : Known hG.enum_of_matrix := by poly) :
    Feas Γ ans fun i => planeText (G i) (t i) := by
  have hE : PolyEnum Γ fun i => Fin (n i) := hn
  have states := small_planeRounds hG h0 ht hE
  poly [planeText, planeRound]
  refine states.weaken.mono ?_
  rintro ⟨i, _, first⟩ y ⟨u, v, split, o⟩
  obtain rfl := out_step.1 first
  exact ⟨u, v, split, out_forEach_step.1 o⟩

@[poly] theorem feas_planeText {t : ∀ i, Fin (n i) → ℚ} (ht : Poly Γ t) (hn : Known hG.enum_of_matrix := by poly)
    (cells : Known (PBd.cells hG) := by poly) : Feas Γ ans fun i => planeText (G i) (t i) :=
  feas_planeText_of_gsMu hG h0 ht (hG.gsMu_fun h0 hn cells) hn

private theorem sizeRed_le (hn : PBd Γ n) : Γ.Bdd fun i b => ∀ k j, |sizeRed (G i) k j| ≤ 2 ^ b := by
  obtain ⟨b, hb, μ_le⟩ := Poly.gsMu_small hG h0
  refine ⟨fun i => 0 + 1 + n i * (b i + 2), by poly, fun i k => Poly.abs_le_of_ceil (fun _ _ => gsMu_eq_zero _)
    (sizeRed_apply (G i) k) (fun j k => rat_abs_le_of_leafCount (μ_le i _ ⟨j, k, rfl⟩)) fun j => ?_⟩
  rw [Pi.single_apply]
  split <;> simp

section
variable {μ : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℚ} (hμ : Poly Γ μ) (e : ∀ i, μ i = .of (gsMu (G i))) {b : Γ.ι → ℕ}
  (hb : PBd Γ b) (le : ∀ i k j, |sizeRed (G i) k j| ≤ 2 ^ b i) (hE : PolyEnum Γ fun i => Fin (n i))
omit hG h0
include hμ e hb le hE

private theorem feas_sizeRedRow {k : ∀ i, Fin (n i)} (hk : Poly Γ k) : Feas Γ ans fun i => sizeRedRow (μ i) (k i) := by
  have states := small_tailFrom hE hb fun i => le i (k i)
  poly [sizeRedRow]
  refine states.mono fun i y ⟨u, v, split, o⟩ => ?_
  rw [e] at o
  exact ⟨_, (out_forEach_step.1 o).trans (sizeRed_partial _ _ split)⟩

private theorem feas_sizeRedRows : Feas Γ ans fun i => sizeRedRows (μ i) := by
  refine .forEach (fun i u N => N = rowsDone (G i) u) (fun _ => rfl) ?_
    ((Small.matrix hE hE (.int_abs_le_two_pow hb)).mono ?_) (by poly) (by poly)
    (.bind (feas_sizeRedRow hμ.weaken (fun _ => e _) hb.weaken (fun _ => le _) hE.weaken (by poly)) (by poly))
  · rintro i u k v _ - rfl _ ⟨x, o, rfl⟩
    rw [e] at o
    rw [out_sizeRedRow.1 o, updateRow_rowsDone]
  · rintro i _ ⟨u, v, -, rfl⟩ k j
    rw [rowsDone, Matrix.of_apply]
    split
    · exact le i k j
    · rw [Matrix.one_apply]
      split <;> simp [one_le_pow₀]

end

@[poly] theorem feas_sizeRedText (hn : Known hG.enum_of_matrix := by poly) (cells : Known (PBd.cells hG) := by poly) :
    Feas Γ ans fun i => sizeRedText (G i) :=
  have ⟨_, hb, le⟩ := sizeRed_le hG h0 (PolyEnum.un hn).bd
  .bind (.step _ (hG.gsMu_fun h0 hn cells))
    (feas_sizeRedRows .var (fun p => out_step.1 p.2.2) hb.weaken (fun _ => le _) (Poly.weaken hn))

/-- Size reduction, from the Gram-Schmidt coefficients; the form serves only to bound the numbers. -/
private theorem Poly.sizeRed_of_gsMu (hn : PolyEnum Γ fun i => Fin (n i)) (hμ : Poly Γ fun i => of (QL.gsMu (G i))) :
    Poly Γ fun i => sizeRed (G i) :=
  have ⟨_, hb, le⟩ := sizeRed_le hG h0 hn.un.bd
  Feas.poly_of_brisk (ans := fun _ => ⊤) (feas_sizeRedRows hμ (fun _ => rfl) hb le hn) fun _ => sure_sizeRedRows

@[poly] theorem Poly.nearestPlane {x : ∀ i, Fin (n i) → ℚ} (hx : Poly Γ x) (hn : Known hG.enum_of_matrix := by poly)
    (cells : Known (PBd.cells hG) := by poly) : Poly Γ fun i => nearestPlane (G i) (x i) :=
  Feas.poly_of_brisk (ans := fun _ => ⊤) (feas_planeText hG h0 hx hn cells) fun _ _ => out_planeText.1

@[poly] theorem Poly.sizeRed (hn : Known hG.enum_of_matrix := by poly) (cells : Known (PBd.cells hG) := by poly) :
    Poly Γ fun i => sizeRed (G i) :=
  Feas.poly_of_brisk (ans := fun _ => ⊤) (feas_sizeRedText hG h0 hn cells) fun _ => sure_sizeRedText

end

/-- The height of the first basis of Lemma A.1. -/
theorem Low.flagBasis {V : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℤ} (low : Low Γ V) (h : ∀ i, (V i).det ≠ 0)
    (hn : PBd Γ n) : Low Γ fun i => flagBasis (V i) :=
  (low.transpose.hnfTransform hn fun i => linearIndependent_cols_of_det_ne_zero (h i)).transpose

namespace Poly

variable {G : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℚ} {x : ∀ i, Fin (n i) → ℚ}

@[poly] theorem flagBasis {V : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℤ} (hV : Poly Γ V) (h : ∀ i, (V i).det ≠ 0)
    (hn : Known hV.enum_of_matrix := by poly) : Poly Γ fun i => flagBasis (V i) :=
  (Low.flagBasis (.of_poly hV) h (PolyEnum.un hn).bd).resize_like (.const 1) hV
    (hnfTransform hn hV.transpose_sq (fun i => linearIndependent_cols_of_det_ne_zero (h i)) hn).transpose_sq

end Poly

/-- The values that size reduction for the Gram matrix `G i` records are computed each from the one before, and `b i`
from the last. -/
structure Reducing (Γ : Ctx) {n : Γ.ι → ℕ} (G : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℚ) {β : Γ.ι → Type}
    [∀ i, Enc (β i)] (b : ∀ i, β i) : Prop where
  coefficients : Poly Γ fun i => of (gsMu (G i))
  rows : (Poly Γ fun i => of (gsMu (G i))) → Poly Γ fun i => sizeRed (G i)
  result : (Poly Γ fun i => sizeRed (G i)) → Poly Γ b

section
variable {G : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℚ} {V : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℤ} (hG : Poly Γ G)
  {pace : Pace} {S : Γ.ι → Interface} [∀ i, InterfaceCode (S i)] {ans : ∀ i, AllowedAnswers (S i)}
include hG

section
variable {E : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℤ} (flag : Poly Γ E) (first : ∀ i, E i = QL.flagBasis (V i))
  (pos : ∀ i, (G i).PosDef) (full : ∀ i, (V i).det ≠ 0)
include flag first full pos

omit hG flag in
private theorem gsSq_flag_ne_zero (i k) : gsSq (rowsGram (G i) (E i)) k ≠ 0 :=
  (gsSq_pos (posDef_rowsGram (pos i) (first i ▸ isUnit_det_flagBasis (full i)).ne_zero) k).ne'

theorem Poly.reducing (hV : PBd Γ fun i => QL.leafCount (V i)) (hn : Known hG.enum_of_matrix := by poly) :
    Reducing Γ (fun i => QL.rowsGram (G i) (E i)) fun i => basisOfFullRank (G i) (V i) := by
  replace hn : PolyEnum Γ fun i => Fin (n i) := hn
  have bits : PBd Γ fun i => n i * (3 * QL.leafCount (G i)) + 5 * QL.leafCount (G i) + 2 * QL.leafCount (V i) := by poly
  have gram := hG.rowsGram flag hn hn
  have h0 := gsSq_flag_ne_zero first pos full
  refine ⟨gram.gsMu_fun h0 hn, gram.sizeRed_of_gsMu h0 hn, fun reduction => ?_⟩
  obtain rfl := funext first
  exact ((Poly.const 1).matrix_mul hn reduction flag hn).resize_small (.matrix hn hn (.int_abs_le_two_pow bits))
    fun i => basis_bits (pos i) (full i)

end

variable (hV : Poly Γ V) (pos : ∀ i, (G i).PosDef) (full : ∀ i, (V i).det ≠ 0)
include hV pos full

/-- P01 Lemma A.1: the text runs in polynomial time. -/
theorem feas_basisOfFullRankText (hn : Known hG.enum_of_matrix := by poly) (cells : Known (PBd.cells hG) := by poly) :
    Feas Γ ans fun i => basisOfFullRankText (G i) (V i) := by
  replace hn : PolyEnum Γ fun i => Fin (n i) := hn
  have bits : PBd Γ fun i => n i * (3 * leafCount (G i)) + 5 * leafCount (G i) + 2 * leafCount (V i) := by poly
  have gram := (Low.of_poly hG).rowsGram (.flagBasis (.of_poly hV) full hn.un.bd) hn.un.bd
  refine .resize_sure (.bind (.step _ (hV.flagBasis full hn)) (.bind (feas_sizeRedText
    (Low.resize_like ((gram.le Ctx.Le.refl.ext).imp fun p _ ht => by simpa only [Alg.out_step.1 p.2.2])
      (.const 1) hG.weaken (hG.weaken.rowsGram .var hn.weaken hn.weaken) (PBd.weaken cells))
    (gsSq_flag_ne_zero (fun p => Alg.out_step.1 p.2.2) (fun _ => pos _) fun _ => full _) hn.weaken (PBd.weaken cells))
    (.step _ (by poly)))) (.like hG (.int_abs_le_two_pow bits) cells) fun i _ o => ?_
  exact sure_basisOfFullRankText _ o ▸ basis_bits (pos i) (full i)

/-- So its value is computed in polynomial time. -/
@[poly] theorem Poly.basisOfFullRank (hn : Known hG.enum_of_matrix := by poly)
    (cells : Known (PBd.cells hG) := by poly) : Poly Γ fun i => basisOfFullRank (G i) (V i) :=
  Feas.poly_of_brisk (ans := fun _ => ⊤) (feas_basisOfFullRankText hG hV pos full hn cells)
    fun _ => sure_basisOfFullRankText

end

/-- The families of coordinates that the enumeration along the Gram-Schmidt vectors holds are small. -/
theorem Small.mem_gsPart {G : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℚ} {x : ∀ i, Fin (n i) → ℚ} {R : Γ.ι → ℚ}
    (hG : Poly Γ G) (h0 : ∀ i k, gsSq (G i) k ≠ 0) (hx : Poly Γ x) (hR : Poly Γ R) :
    Small Γ (fun i => Fin (n i) → ℤ) fun i z => ∃ k ≤ n i, z ∈ gsPart (G i) (x i) (R i) k := by
  refine (Small.pi hG.enum_of_matrix (Small.int_abs_le_rat ?_)).mono fun i z ⟨k, hk, hz⟩ => abs_le_of_mem_gsPart hk hz
  poly

end QL
