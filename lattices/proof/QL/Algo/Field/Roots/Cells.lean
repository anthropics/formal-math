/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Data.Ring.GaussRat
import Mathlib.Analysis.Polynomial.MahlerMeasure
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import QL.Num.Logs.Basic

/-! # Approximation of the complex roots of a squarefree integer polynomial
Weyl's method: a square that contains all roots is divided into four, again and again; a square is dropped if the Taylor
coefficients at its center show that it contains no root. A square that is kept lies near a root, so few are kept. -/

public section

namespace QL.Roots

open Polynomial

/-! ## The distance from a point to the roots of a polynomial, and between its roots -/

/-- If a root lies within `r` of `c`, the Taylor coefficients at `c` satisfy `|a_0| ≤ |a_k| (2r)^k` for some `k ≥ 1`. -/
theorem exists_coeff_of_root {f : ℂ[X]} {c z : ℂ} {r : ℝ} (hz : z ∈ f.roots) (h : ‖z - c‖ ≤ r) :
    ∃ k, 1 ≤ k ∧ k ≤ f.natDegree ∧ ‖(taylor c f).coeff 0‖ ≤ ‖(taylor c f).coeff k‖ * (2 * r) ^ k := by
  by_contra! H
  obtain ⟨hf, root⟩ := mem_roots'.1 hz
  have e := (taylor_eval_sub c f z).trans root
  rw [eval_eq_sum_range, natDegree_taylor, Finset.sum_range_succ', add_eq_zero_iff_eq_neg, pow_zero, mul_one] at e
  have term (i) (hi : i ∈ Finset.range f.natDegree) :
      ‖(taylor c f).coeff (i + 1) * (z - c) ^ (i + 1)‖ < ‖(taylor c f).coeff 0‖ / 2 * (1 / 2) ^ i :=
    calc _ ≤ ‖(taylor c f).coeff (i + 1)‖ * r ^ (i + 1) := by rw [norm_mul, norm_pow]; gcongr
      _ = ‖(taylor c f).coeff (i + 1)‖ * (2 * r) ^ (i + 1) / 2 * (1 / 2) ^ i := by rw [mul_pow, one_div_pow]; field
      _ < _ := by gcongr; exact H _ le_add_self (Finset.mem_range.1 hi)
  have sum_lt := (norm_sum_le ..).trans_lt (Finset.sum_lt_sum_of_nonempty
    (Finset.nonempty_range_iff.2 (natDegree_pos_iff_degree_pos.2 (degree_pos_of_root hf root)).ne') term)
  rw [e, norm_neg, ← Finset.mul_sum] at sum_lt
  nlinarith [sum_geometric_two_le f.natDegree, norm_nonneg ((taylor c f).coeff 0)]

/-- If no root is smaller than `d`, then `|g(0)|` is the Mahler measure of `g(d X)`. -/
private theorem coeff_le {g : ℂ[X]} {d : ℂ} (hd : d ≠ 0) (h : ∀ w ∈ g.roots, ‖d‖ ≤ ‖w‖) (k : ℕ) :
    ‖g.coeff k‖ * ‖d‖ ^ k ≤ g.natDegree.choose k * ‖g.coeff 0‖ := by
  have le := (g.comp (C d * X + C 0)).norm_coeff_le_choose_mul_mahlerMeasure k
  have large (w) (hw : w ∈ (g.comp (C d * X + C 0)).roots) : max 1 ‖w‖ = ‖w‖ := by
    refine max_eq_right ((le_mul_iff_one_le_right (norm_pos_iff.2 hd)).1 (norm_mul d w ▸ h _ ?_))
    rw [← map_roots_comp_C_mul_X_add_C g d 0 hd.isUnit]
    exact Multiset.mem_map.2 ⟨w, hw, add_zero _⟩
  have zero := congrArg norm (IsAlgClosed.splits (g.comp (C d * X + C 0))).coeff_zero_eq_leadingCoeff_mul_prod_roots
  rw [mahlerMeasure_eq_leadingCoeff_mul_prod_roots, Multiset.map_congr rfl large] at le
  rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, ← normHom_apply (Multiset.prod _),
    map_multiset_prod] at zero
  simpa [natDegree_comp, hd] using le.trans_eq (congrArg _ zero.symm)

/-- If `|a_0| ≤ |a_k| r^k` for the Taylor coefficients at `c` and some `k ≥ 1`, a root lies within `(deg f) r` of
`c`. -/
theorem exists_root_of_coeff {f : ℂ[X]} {c : ℂ} {r : ℝ} {k : ℕ} (hf : f ≠ 0) (hk : 1 ≤ k) (hr : 0 ≤ r)
    (h : ‖(taylor c f).coeff 0‖ ≤ ‖(taylor c f).coeff k‖ * r ^ k) : ∃ z ∈ f.roots, ‖z - c‖ ≤ f.natDegree * r := by
  by_cases ha : (taylor c f).coeff k = 0
  · exact ⟨c, (mem_roots hf).2 (by simpa [ha] using h), by simp; positivity⟩
  obtain ⟨w, hw, least⟩ := (taylor c f).roots.toFinset.exists_min_image (‖·‖) (by
    have := (le_natDegree_of_ne_zero ha).trans_eq (IsAlgClosed.splits _).natDegree_eq_card_roots
    rw [Multiset.toFinset_nonempty, ← Multiset.card_pos]; omega)
  refine ⟨w + c, (mem_roots hf).2 (by simpa [hf, taylor_eval] using hw), ?_⟩
  rw [add_sub_cancel_right]
  obtain rfl | ne := eq_or_ne w 0
  · exact norm_zero.trans_le (by positivity)
  have choose_le : (f.natDegree.choose k : ℝ) ≤ f.natDegree ^ k := mod_cast Nat.choose_le_pow ..
  refine le_of_pow_le_pow_left₀ (n := k) (by omega) (by positivity) (le_of_mul_le_mul_left ?_ (norm_pos_iff.2 ha))
  grw [coeff_le ne fun y hy => least y (Multiset.mem_toFinset.2 hy), natDegree_taylor, choose_le, h]
  exact le_of_eq (by ring)

/-- The resultant of `f` and `f'` (the discriminant, up to the sign and a power of the leading coefficient) is a nonzero
integer; hence distinct roots are far apart. -/
theorem one_le_mul_dist {f : ℤ[X]} (hf : (f.aroots ℂ).Nodup) {D : ℝ} (hD : 1 ≤ D)
    (h : ∀ z ∈ f.aroots ℂ, ∀ z' ∈ f.aroots ℂ, ‖z - z'‖ ≤ D) {z z' : ℂ} (hz : z ∈ f.aroots ℂ) (hz' : z' ∈ f.aroots ℂ)
    (ne : z ≠ z') : 1 ≤ (f.leadingCoeff.natAbs : ℝ) ^ (2 * f.natDegree) * D ^ f.natDegree ^ 2 * ‖z - z'‖ := by
  set g := f.map (algebraMap ℤ ℂ) with hg
  let s : Finset ℂ := ⟨g.roots, hf⟩
  have splits := IsAlgClosed.splits g
  have inj : Function.Injective (algebraMap ℤ ℂ) := Int.cast_injective
  have degree : g.natDegree = f.natDegree := natDegree_map_eq_of_injective inj f
  have card : s.card = f.natDegree := splits.natDegree_eq_card_roots.symm.trans degree
  have slope (x) (hx : x ∈ s) : g.derivative.eval x = f.leadingCoeff * ∏ y ∈ s.erase x, (x - y) := by
    conv_lhs => rw [splits.eq_prod_roots, derivative_C_mul, eval_C_mul, eval_multiset_prod_X_sub_C_derivative hx,
      leadingCoeff_map_of_injective inj]
    rfl
  have res : ((f.resultant f.derivative f.natDegree f.natDegree : ℤ) : ℂ) =
      (f.leadingCoeff : ℂ) ^ (2 * f.natDegree) * ∏ p ∈ s.offDiag, (p.1 - p.2) := by
    have := resultant_eq_prod_eval g g.derivative f.natDegree ((natDegree_derivative_le g).trans (by omega)) splits
    rw [degree, hg, derivative_map, resultant_map_map, ← derivative_map, leadingCoeff_map_of_injective inj] at this
    rw [Finset.prod_finset_product _ s s.erase (by simp [and_comm, eq_comm]), two_mul, pow_add, mul_assoc]
    refine this.trans (congrArg _ ((Finset.prod_congr (s₁ := s) rfl slope).trans ?_))
    rw [Finset.prod_mul_distrib, Finset.prod_const, card]
  have ne_zero : f.resultant f.derivative f.natDegree f.natDegree ≠ 0 := by
    rw [← Int.cast_ne_zero (α := ℂ), res]
    exact mul_ne_zero (pow_ne_zero _ (by simpa using (mem_aroots.1 hz).1))
      (Finset.prod_ne_zero_iff.2 fun p hp => sub_ne_zero.2 (Finset.mem_offDiag.1 hp).2.2)
  have others : ∏ p ∈ s.offDiag.erase (z, z'), ‖p.1 - p.2‖ ≤ D ^ f.natDegree ^ 2 :=
    calc _ ≤ ∏ _p ∈ s.offDiag.erase (z, z'), D := Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun p hp =>
          have ⟨left, right, _⟩ := Finset.mem_offDiag.1 (Finset.mem_of_mem_erase hp); h _ left _ right
      _ ≤ _ := by
        rw [Finset.prod_const]
        exact pow_le_pow_right₀ hD (Finset.card_erase_le.trans (by simp [card, sq]))
  calc (1 : ℝ) ≤ ‖((f.resultant f.derivative f.natDegree f.natDegree : ℤ) : ℂ)‖ := by
        rw [Complex.norm_intCast]
        exact_mod_cast Int.one_le_abs ne_zero
    _ = _ * ((∏ p ∈ s.offDiag.erase (z, z'), ‖p.1 - p.2‖) * ‖z - z'‖) := by
        rw [res, norm_mul, norm_prod, ← Finset.prod_erase_mul _ _ (Finset.mem_offDiag.2 ⟨hz, hz', ne⟩ : (z, z') ∈ _)]
    _ ≤ _ := by
        rw [norm_pow, Complex.norm_intCast, Nat.cast_natAbs, Int.cast_abs, mul_assoc]
        gcongr

/-! ## The squares -/

variable {n : ℕ} (a : Fin (n + 1) → ℤ)

/-- A bound of the roots of `∑ a_i X^i`. -/
@[expose] def radius : ℕ := 1 + ∑ i, (a i).natAbs

/-- Half the side of the squares after `j` divisions. -/
@[expose] def half (j : ℕ) : ℚ := radius a / 2 ^ j

/-- The center of the square number `p` after `j` divisions. -/
@[expose]
def center (j : ℕ) (p : ℕ × ℕ) : QI := ⟨(2 * p.1 + 1) * half a j - radius a, (2 * p.2 + 1) * half a j - radius a⟩

/-- The Taylor coefficient number `k` at `c`. -/
@[expose]
def taylorAt (c : QI) (k : ℕ) : QI := ∑ i : Fin (n + 1), (((i : ℕ).choose k : ℕ) : QI) * (a i : QI) * c ^ ((i : ℕ) - k)

/-- `|c_0| ≤ |c_k| (2r)^k` for some `k ≥ 1`, the `c_k` being the Taylor coefficients at `c`; otherwise no root lies
within `r`. -/
@[expose] def Keep (c : QI) (r : ℚ) : Prop :=
  ∃ k : Fin (n + 1), (k : ℕ) ≠ 0 ∧ (taylorAt a c 0).sq ≤ (taylorAt a c k).sq * (2 * r) ^ (2 * (k : ℕ))

instance (c : QI) (r : ℚ) : Decidable (Keep a c r) := inferInstanceAs (Decidable (∃ _, _))

/-- The four quarters of each square. -/
@[expose] def quarters (l : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  (l ×ˢ [(0, 0), (0, 1), (1, 0), (1, 1)]).map fun x : (ℕ × ℕ) × ℕ × ℕ => (2 * x.1.1 + x.2.1, 2 * x.1.2 + x.2.2)

/-- The squares that are kept after `j` divisions. -/
@[expose] def cells : ℕ → List (ℕ × ℕ)
  | 0 => if a = 0 then [] else [(0, 0)]
  | j + 1 => (quarters (cells j)).filter fun p => Keep a (center a (j + 1) p) (2 * half a (j + 1))

/-- The roots are approximated with absolute error at most `2^(-level a q)`. -/
@[expose] def level (q : ℕ) : ℕ := q + (2 * radius a).size * (n + 1) ^ 2 + n + 7

/-- Approximations of the roots of `∑ a_i X^i`: of the centers near one root, the first one is taken. -/
@[expose] def approx (q : ℕ) : List QI :=
  let j := level a q + (2 * radius a).size + n + 2
  let l := (cells a j).map (center a j)
  (l.filterMap fun x => l.find? fun y => (x - y).sq ≤ (2 / 2 ^ level a q) ^ 2).dedup

private theorem mem_quarters {l : List (ℕ × ℕ)} {p : ℕ × ℕ} : p ∈ quarters l ↔ (p.1 / 2, p.2 / 2) ∈ l := by
  simp only [quarters, List.mem_map, Prod.exists, List.mem_product, List.mem_cons, List.not_mem_nil, or_false,
    Prod.ext_iff]
  refine ⟨?_, fun h => ⟨_, _, p.1 % 2, p.2 % 2, ⟨h, by omega⟩, by omega⟩⟩
  rintro ⟨x, y, e, e', ⟨h, quarter⟩, eq⟩
  convert h <;> omega

theorem cells_lt {j p} (h : p ∈ cells a j) : p.1 < 2 ^ j ∧ p.2 < 2 ^ j ∧ a ≠ 0 := by
  induction j generalizing p with
  | zero => unfold cells at h; split at h <;> simp_all
  | succ j ih =>
    obtain ⟨left, right, ne⟩ := ih (mem_quarters.1 (List.mem_filter.1 h).1)
    exact ⟨by omega, by omega, ne⟩

private theorem nodup_cells (j : ℕ) : (cells a j).Nodup := by
  induction j with
  | zero => unfold cells; split <;> simp
  | succ j ih =>
    refine ((ih.product (by decide)).map_on ?_).filter _
    rintro ⟨x, e⟩ hx ⟨y, e'⟩ hy h
    have h1 := (List.mem_product.1 hx).2
    have h2 := (List.mem_product.1 hy).2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h1 h2
    simp only [Prod.ext_iff] at h h1 h2 ⊢
    omega

private theorem half_pos (j : ℕ) : 0 < half a j := by
  unfold half radius; positivity

/-- The polynomial over `ℂ`. -/
private noncomputable abbrev pol : ℂ[X] := (ofFn (n + 1) a).map (algebraMap ℤ ℂ)

private theorem natDegree_pol : (pol a).natDegree ≤ n :=
  natDegree_map_le.trans (Nat.lt_succ_iff.1 (ofFn_natDegree_lt (by omega) a))

private theorem pol_ne_zero (h : a ≠ 0) : pol a ≠ 0 := fun h' =>
  h (injective_ofFn (n + 1) (by simpa using (Polynomial.map_eq_zero_iff (algebraMap ℤ ℂ).injective_int).1 h'))

private theorem toC_taylorAt (c : QI) (k : ℕ) : (taylorAt a c k).toC = (taylor c.toC (pol a)).coeff k := by
  rw [pol, ofFn_eq_sum_monomial, Polynomial.map_sum, taylor_coeff, map_sum, eval_finsetSum, taylorAt, map_sum]
  simp [hasseDeriv_monomial, mul_comm]

private theorem keep_iff {c : QI} {r : ℚ} (hr : 0 ≤ r) : Keep a c r ↔ ∃ k, 1 ≤ k ∧ k ≤ n ∧
    ‖(taylor c.toC (pol a)).coeff 0‖ ≤ ‖(taylor c.toC (pol a)).coeff k‖ * (2 * r) ^ k := by
  have (k : ℕ) : (taylorAt a c 0).sq ≤ (taylorAt a c k).sq * (2 * r) ^ (2 * k) ↔
      ‖(taylor c.toC (pol a)).coeff 0‖ ≤ ‖(taylor c.toC (pol a)).coeff k‖ * (2 * r) ^ k := by
    rw [← Rat.cast_le (K := ℝ)]
    push_cast
    rw [QI.cast_sq, QI.cast_sq, toC_taylorAt, toC_taylorAt, pow_mul', ← mul_pow,
      sq_le_sq₀ (by positivity) (by positivity)]
  simp only [Keep, this]
  exact ⟨fun ⟨k, h, h'⟩ => ⟨k, by omega, by omega, h'⟩, fun ⟨k, h, hk, h'⟩ => ⟨⟨k, by omega⟩, by simp; omega, h'⟩⟩

/-- The Mahler measure lies between the roots and the sum of the coefficients. -/
private theorem norm_le_radius {z : ℂ} (hz : z ∈ (pol a).roots) : ‖z‖ ≤ radius a := by
  have lead : 1 ≤ ‖(pol a).leadingCoeff‖ := by
    rw [leadingCoeff_map_of_injective (algebraMap ℤ ℂ).injective_int, eq_intCast, Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs (leadingCoeff_ne_zero.2 (mem_aroots.1 hz).1)
  obtain ⟨q, factor⟩ := dvd_iff_isRoot.2 (isRoot_of_mem_roots hz)
  rw [factor, leadingCoeff_mul, leadingCoeff_X_sub_C, one_mul] at lead
  calc ‖z‖ ≤ max 1 ‖z‖ * q.mahlerMeasure := (le_max_right ..).trans
        (le_mul_of_one_le_right (by positivity) (one_le_mahlerMeasure_of_one_le_norm_leadingCoeff lead))
    _ = (pol a).mahlerMeasure := by rw [factor, mahlerMeasure_mul, mahlerMeasure_X_sub_C]
    _ ≤ (pol a).sum fun _ c => ‖c‖ := mahlerMeasure_le_sum_norm_coeff _
    _ ≤ radius a := by
        rw [sum_over_range' _ (by simp) _ (Nat.lt_succ_of_le (natDegree_pol a))]
        simp [radius, Finset.sum_range, ofFn_coeff_eq_val_of_lt a (Fin.is_lt _)]

/-- A square that is kept lies near a root. -/
private theorem exists_root {j p} (h : p ∈ cells a (j + 1)) :
    ∃ z ∈ (pol a).roots, ‖z - (center a (j + 1) p).toC‖ ≤ 4 * n * half a (j + 1) := by
  have hp := half_pos a (j + 1)
  obtain ⟨k, hk, -, hk'⟩ := (keep_iff a (by positivity)).1 (of_decide_eq_true (List.mem_filter.1 h).2)
  obtain ⟨z, hz, hz'⟩ := exists_root_of_coeff (pol_ne_zero a (cells_lt a h).2.2) hk (by positivity) hk'
  exact ⟨z, hz, hz'.trans (by logs [natDegree_pol a])⟩

private theorem exists_half {t h R : ℝ} {p : ℕ} (ht : |t - ((2 * p + 1) * h - R)| ≤ h) :
    ∃ e : ℕ, e < 2 ∧ |t - ((2 * (2 * p + e : ℕ) + 1) * (h / 2) - R)| ≤ h / 2 := by
  rw [abs_le] at ht
  rcases le_total t ((2 * p + 1) * h - R) with h | h
  exacts [⟨0, by omega, abs_le.2 (by push_cast; constructor <;> linarith)⟩,
    ⟨1, by omega, abs_le.2 (by push_cast; constructor <;> linarith)⟩]

private theorem norm_le_of_cell {z w : ℂ} {r : ℝ} (h1 : |z.re - w.re| ≤ r) (h2 : |z.im - w.im| ≤ r) : ‖z - w‖ ≤ 2 * r :=
  (Complex.norm_le_abs_re_add_abs_im _).trans (by simp only [Complex.sub_re, Complex.sub_im]; linarith)

/-- Every root lies in a square that is kept. -/
private theorem exists_cell {z : ℂ} (hz : z ∈ (pol a).roots) (j : ℕ) :
    ∃ p ∈ cells a j, |z.re - (center a j p).toC.re| ≤ half a j ∧ |z.im - (center a j p).toC.im| ≤ half a j := by
  induction j with
  | zero =>
    have ha : a ≠ 0 := by rintro rfl; simp [pol] at hz
    refine ⟨(0, 0), by simp [cells, ha], ?_⟩
    simpa [center, half] using And.intro ((Complex.abs_re_le_norm z).trans (norm_le_radius a hz))
      ((Complex.abs_im_le_norm z).trans (norm_le_radius a hz))
  | succ j ih =>
    obtain ⟨p, hp, h1, h2⟩ := ih
    have hh : (half a (j + 1) : ℝ) = half a j / 2 := by simp [half, pow_succ, div_div]
    simp only [center, QI.toC_re, QI.toC_im] at h1 h2
    push_cast at h1 h2
    obtain ⟨e, he, h1⟩ := exists_half h1
    obtain ⟨e', he', h2⟩ := exists_half h2
    have h : |z.re - (center a (j + 1) (2 * p.1 + e, 2 * p.2 + e')).toC.re| ≤ half a (j + 1) ∧
        |z.im - (center a (j + 1) (2 * p.1 + e, 2 * p.2 + e')).toC.im| ≤ half a (j + 1) := by
      simpa [center, hh] using And.intro h1 h2
    refine ⟨_, List.mem_filter.2 ⟨mem_quarters.2 ?_, decide_eq_true ?_⟩, h⟩
    · convert hp <;> omega
    · obtain ⟨k, hk, hk', h⟩ := exists_coeff_of_root hz (norm_le_of_cell h.1 h.2)
      exact (keep_iff a (by have := half_pos a (j + 1); positivity)).2
        ⟨k, hk, hk'.trans (natDegree_pol a), by exact_mod_cast h⟩

private theorem mem_Ico {t h R : ℝ} {p : ℕ} (h0 : 0 < h) (ht : |t - ((2 * p + 1) * h - R)| ≤ 4 * n * h) :
    p ∈ Finset.Ico ⌈((t + R) / h - 1 - 4 * n) / 2⌉₊ (⌈((t + R) / h - 1 - 4 * n) / 2⌉₊ + (4 * n + 1)) := by
  have h1 : (t + R) / h ≤ 2 * p + 1 + 4 * n := by logs
  have h2 : 2 * p + 1 - 4 * n ≤ (t + R) / h := by logs
  exact Finset.mem_Ico.2 ⟨Nat.ceil_le.2 (by linarith), by logs⟩

theorem length_cells_le (j : ℕ) : (cells a j).length ≤ n * (4 * n + 1) ^ 2 + 1 := by
  rcases j with _ | j
  · unfold cells; split <;> simp
  let I (t : ℝ) := let m := ⌈((t + radius a) / half a (j + 1) - 1 - 4 * n) / 2⌉₊; Finset.Ico m (m + (4 * n + 1))
  have : (cells a (j + 1)).toFinset ⊆ (pol a).roots.toFinset.biUnion fun z => I z.re ×ˢ I z.im := fun p hp => by
    obtain ⟨z, hz, h⟩ := exists_root a (List.mem_toFinset.1 hp)
    have h0 : (0 : ℝ) < half a (j + 1) := by exact_mod_cast half_pos a _
    refine Finset.mem_biUnion.2 ⟨z, Multiset.mem_toFinset.2 hz, Finset.mem_product.2 ⟨mem_Ico h0 ?_, mem_Ico h0 ?_⟩⟩
    · simpa [center] using (Complex.abs_re_le_norm _).trans h
    · simpa [center] using (Complex.abs_im_le_norm _).trans h
  rw [← List.toFinset_card_of_nodup (nodup_cells a _)]
  refine ((Finset.card_le_card this).trans (Finset.card_biUnion_le_card_mul _ _ ((4 * n + 1) ^ 2) fun z _ => ?_)).trans
    ?_
  · simp [I, sq]
  · exact Nat.le_succ_of_le (Nat.mul_le_mul_right _
      ((Multiset.toFinset_card_le _).trans ((card_roots' _).trans (natDegree_pol a))))

/-- If `r` is the kernel of `g` on `l`, the first members of the classes are a system of representatives. -/
private theorem representatives {α β : Type} [DecidableEq α] {l : List α} {g : α → β} {r : α → α → Bool}
    (h : ∀ x ∈ l, ∀ y ∈ l, r x y ↔ g x = g y) {m : List α} (hm : m = (l.filterMap fun x => l.find? (r x)).dedup) :
    (∀ x ∈ m, x ∈ l) ∧ (m.map g).Nodup ∧ ∀ x ∈ l, g x ∈ m.map g := by
  have mem {w} : w ∈ m ↔ ∃ x ∈ l, l.find? (r x) = some w := by simp [hm]
  have eq {x w} (hx : x ∈ l) (hw : l.find? (r x) = some w) : g x = g w :=
    (h x hx w (List.mem_of_find?_eq_some hw)).1 (List.find?_some hw)
  refine ⟨fun w hw => ?_, (hm ▸ List.nodup_dedup _ : m.Nodup).map_on fun w hw w' hw' e => ?_, fun x hx => ?_⟩
  · obtain ⟨x, -, hx⟩ := mem.1 hw
    exact List.mem_of_find?_eq_some hx
  · obtain ⟨x, hx, hw⟩ := mem.1 hw
    obtain ⟨x', hx', hw'⟩ := mem.1 hw'
    have : l.find? (r x) = l.find? (r x') := List.find?_congr fun y hy => by
      rw [Bool.eq_iff_iff, h x hx y hy, h x' hx' y hy, eq hx hw, eq hx' hw', e]
    simpa [hw, hw'] using this
  · obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨x, hx, (h x hx x hx).2 rfl⟩)
    exact List.mem_map.2 ⟨w, mem.2 ⟨x, hx, hw⟩, (eq hx hw).symm⟩

private theorem two_mul_radius_le : (2 * radius a : ℝ) ≤ 2 ^ (2 * radius a).size := by
  exact_mod_cast (Nat.lt_size_self _).le

private theorem separation (hf : (pol a).roots.Nodup) (q : ℕ) {y y' : ℂ} (hy : y ∈ (pol a).roots)
    (hy' : y' ∈ (pol a).roots) (ne : y ≠ y') : 2 ^ (n + 7) * (2 ^ level a q : ℝ)⁻¹ ≤ ‖y - y'‖ := by
  set D : ℝ := 2 ^ (2 * radius a).size with hD
  have h1 : 1 ≤ D := one_le_pow₀ one_le_two
  have hR := two_mul_radius_le a
  have hd : (ofFn (n + 1) a).natDegree < n + 1 := ofFn_natDegree_lt (by omega) a
  have hl : ((ofFn (n + 1) a).leadingCoeff.natAbs : ℝ) ≤ D := by
    have : (ofFn (n + 1) a).leadingCoeff.natAbs ≤ 2 * radius a := by
      rw [leadingCoeff, ofFn_coeff_eq_val_of_lt a hd, radius]
      have := Finset.single_le_sum (f := fun i => (a i).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ ⟨_, hd⟩)
      omega
    exact le_trans (by exact_mod_cast this) hR
  have h := one_le_mul_dist hf h1 (fun z hz z' hz' => (norm_sub_le z z').trans
    (by linarith [norm_le_radius a hz, norm_le_radius a hz'])) hy hy' ne
  logs [level, 2 * (ofFn (n + 1) a).natDegree + (ofFn (n + 1) a).natDegree ^ 2 ≤ (n + 1) ^ 2, hD]

private theorem half_le (L : ℕ) : 4 * (n + 1) * (half a (L + (2 * radius a).size + n + 2) : ℝ) ≤ (2 ^ L)⁻¹ := by
  logs [half, two_mul_radius_le a]

/-- The part of [MSW15, Theorem 5] that Lemma 29.8(b) uses, for squarefree `f`: disks of radius `ρ` that isolate the
complex roots `z`. The time is `Poly.approxRoots`. -/
theorem approx_spec (hf : Squarefree ((ofFn (n + 1) a).map (Int.castRingHom ℚ))) (q : ℕ) :
    let ρ : ℝ := (2 ^ level a q)⁻¹
    ∃ z : List ℂ, (z : Multiset ℂ) = (ofFn (n + 1) a).aroots ℂ ∧ (approx a q).Forall₂ (fun w z => ‖w.toC - z‖ ≤ ρ) z ∧
      ρ ≤ (2 ^ q)⁻¹ ∧ ∀ y ∈ z, ∀ y' ∈ z, y ≠ y' → 64 * n * ρ < ‖y - y'‖ := by
  intro ρ
  have hn : (pol a).roots.Nodup := by
    have := nodup_roots ((PerfectField.separable_iff_squarefree.2 hf).map (f := algebraMap ℚ ℂ))
    rwa [Polynomial.map_map, RingHom.ext_int (RingHom.comp _ _) (algebraMap ℤ ℂ)] at this
  have hρ : ρ = (2 ^ level a q)⁻¹ := rfl
  have h0 : 0 < ρ := by positivity
  have sep {y y'} (hy : y ∈ (pol a).roots) (hy' : y' ∈ (pol a).roots) (ne : y ≠ y') :
      64 * (n + 1) * ρ < ‖y - y'‖ := by
    exact lt_of_lt_of_le (mul_lt_mul_of_pos_right (by logs) h0) (separation a hn q hy hy' ne)
  have eq {y y'} (hy : y ∈ (pol a).roots) (hy' : y' ∈ (pol a).roots) (h : ‖y - y'‖ ≤ 4 * ρ) : y = y' :=
    by_contra fun ne => by nlinarith [sep hy hy' ne, mul_nonneg (Nat.cast_nonneg (α := ℝ) n) h0.le]
  set j := level a q + (2 * radius a).size + n + 2 with hj
  set l := (cells a j).map (center a j) with hl
  have hh : 4 * (n + 1) * (half a j : ℝ) ≤ ρ := half_le a _
  have hp : (0 : ℝ) < half a j := by exact_mod_cast half_pos a j
  have near (x : QI) : ∃ z, x ∈ l → z ∈ (pol a).roots ∧ ‖x.toC - z‖ ≤ ρ := by
    by_cases hx : x ∈ l
    · obtain ⟨p, hp', rfl⟩ := List.mem_map.1 hx
      obtain ⟨z, hz, h⟩ := exists_root a (j := j - 1) hp'
      exact ⟨z, fun _ => ⟨hz, (norm_sub_rev _ _).trans_le (h.trans (show 4 * n * (half a j : ℝ) ≤ ρ by linarith))⟩⟩
    · exact ⟨0, fun h => absurd h hx⟩
  choose g hg using near
  obtain ⟨h1, h2, h3⟩ :=
    representatives (l := l) (g := g) (r := fun x y => decide ((x - y).sq ≤ (2 / 2 ^ level a q) ^ 2))
    (m := approx a q) (fun x hx y hy => by
      rw [decide_eq_true_iff, QI.sq_le_iff (by positivity), map_sub]
      push_cast
      rw [div_eq_mul_inv, ← hρ]
      have := (hg x hx).2
      have := (hg y hy).2
      refine ⟨fun h => eq (hg x hx).1 (hg y hy).1 ?_, fun h => ?_⟩
      · simp only [← dist_eq_norm] at *
        linarith [dist_triangle4 (g x) x.toC y.toC (g y), dist_comm (g x) x.toC]
      · simp only [← dist_eq_norm, h] at *
        linarith [dist_triangle_right x.toC y.toC (g y)]) rfl
  have hz {z} : z ∈ (approx a q).map g ↔ z ∈ (pol a).roots := by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 h
      exact (hg x (h1 x hx)).1
    · obtain ⟨p, hp', hc⟩ := exists_cell a h j
      have hx : center a j p ∈ l := List.mem_map_of_mem hp'
      have hc := norm_le_of_cell hc.1 hc.2
      have := (hg _ hx).2
      rw [eq h (hg _ hx).1 ?_]
      · exact h3 _ hx
      · simp only [← dist_eq_norm] at *
        nlinarith [dist_triangle z (center a j p).toC (g (center a j p)), mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hp.le]
  refine ⟨(approx a q).map g, (Multiset.Nodup.ext (Multiset.coe_nodup.2 h2) hn).2 fun _ => hz, ?_,
    ?_, fun y hy y' hy' ne => ?_⟩
  · exact List.forall₂_map_right_iff.2 (List.forall₂_same.2 fun x hx => (hg x (h1 x hx)).2)
  · exact inv_anti₀ (by positivity) (pow_le_pow_right₀ one_le_two (by unfold level; omega))
  · linarith [sep (hz.1 hy) (hz.1 hy') ne]

end QL.Roots
