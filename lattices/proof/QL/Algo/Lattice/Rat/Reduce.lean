/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Algo.Lattice.Rat.Plane
import QL.Run.Inside.Det
import QL.Poly.Tactic.Enc.Derive
import QL.Data.Matrix.Det
import QL.Data.ZModule.Hermite
import QL.Data.Height.Integer
import QL.LinAlg.Positive.Factor
import QL.Analysis.Operator.Form
import QL.Comb.List.Split
import QL.LinAlg.Form.Integer

/-! # Polynomial time: the algorithm of [LLL82] -/

public section

namespace QL

open Matrix

variable {Γ : Ctx} {n : Γ.ι → ℕ}

namespace LLL

open Alg hiding pure bind

derive_enc Data

private theorem den_le {D q : ℚ} {m : ℕ} (int : ∃ z : ℤ, D = z) (one : 1 ≤ D) (le : D ≤ 2 ^ m)
    (h : ∃ z : ℤ, D * q = z) :
    q.den ≤ 2 ^ m := by
  obtain ⟨z, rfl⟩ := int
  lift z to ℕ using by exact_mod_cast zero_le_one.trans one
  exact (Nat.le_of_dvd (mod_cast one) (Rat.exists_int_mul_iff.1 (mod_cast h))).trans (mod_cast le)

theorem integral_leafCount {d : ℕ} {G : Matrix (Fin d) (Fin d) ℤ} (hG : (ratM G).PosDef) :
    Integral (ratM G) (2 ^ leafCount G) :=
  integral hG (fun i => mod_cast (le_abs_self _).trans (abs_entry_le_leafCount G i i)) (one_le_pow₀ one_le_two)

/-- The binary length `O(n log B)` of (1.26); three more lengths of `G` are for the coordinates of the `b_i`. -/
private def digits {d : ℕ} (G : Matrix (Fin d) (Fin d) ℤ) : ℕ := 3 * leafCount G + d * (leafCount G + 2)

section
variable {d : ℕ} {G : Matrix (Fin d) (Fin d) ℤ} (hG : (ratM G).PosDef) {s : Data d ℚ}
  (h : Occurs (ratM G) s)
include hG h

private theorem abs_b_le (tame : Tame (2 ^ leafCount G) s) (i j) : |s.b i j| ≤ 2 ^ digits G := by
  have form_le :
      quadZ (ratM G) (s.b i) ≤ (2 ^ leafCount G) ^ 2 * (4 * 2 ^ leafCount G) ^ d :=
    calc _ = rowsGram (ratM G) s.b i i := (rowsGram_apply_self ..).symm
      _ ≤ d ^ 2 * (4 * 2 ^ leafCount G) ^ d := (integral_leafCount hG).row_le_of_tame h tame i
      _ ≤ _ := by grw [rows_le_two_pow G]
  have coord_le : |(s.b i j : ℚ)| ≤ 2 ^ digits G :=
    (abs_intCast_le_mul hG (le_of_abs_le (IntMatrix.abs_inv_le G j j)) form_le).trans_eq (by
      rw [digits, show (4 : ℚ) = 2 ^ 2 by norm_num, ← pow_add, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
      congr 1
      ring)
  exact_mod_cast coord_le

private theorem den_le_of_minor {q : ℚ} {m} (hm : m ≤ d)
    (int : ∃ z : ℤ, (lead (rowsGram (ratM G) s.b) hm).det * q = z) :
    q.den ≤ 2 ^ digits G := by
  have hΓ := integral_leafCount hG
  obtain ⟨M, e⟩ := hΓ.exists_gram s.b
  refine den_le ⟨(lead M hm).det, e ▸ (Int.cast_det _).symm⟩ (hΓ.one_le_minor (hΓ.valid h) hm) ?_ int
  rw [digits]
  exact (hΓ.minor_le h hm).trans (pow_mul (2 : ℚ) .. ▸ pow_le_pow_right₀ one_le_two (by nlinarith))

private theorem μ_small (tame : Tame (2 ^ leafCount G) s) (i j) :
    (s.μ i j).den ≤ 2 ^ digits G ∧ |s.μ i j| ≤ 2 ^ digits G := by
  have valid := (integral_leafCount hG).valid h
  rcases lt_trichotomy j i with lt | rfl | lt
  · refine ⟨den_le_of_minor hG h _ ((integral_leafCount hG).exists_minor_mul_μ valid lt),
      abs_le_of_sq_le_sq ?_ (by positivity)⟩
    calc _ ≤ 4 ^ (d - 1) * (d * (2 ^ leafCount G) ^ (d - 1) : ℚ) := tame i j lt
      _ ≤ (2 ^ 2) ^ d * (2 ^ leafCount G * (2 ^ leafCount G) ^ d : ℚ) := by
        gcongr ?_ * (?_ * ?_)
        exacts [by rw [show (2 : ℚ) ^ 2 = 4 by norm_num]; gcongr; exacts [by norm_num, by omega], rows_le_two_pow G,
          pow_le_pow_right₀ (one_le_pow₀ one_le_two) (by omega)]
      _ = 2 ^ (leafCount G + d * (leafCount G + 2)) := by
        rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
        congr 1
        ring
      _ ≤ (2 ^ digits G) ^ 2 := pow_mul (2 : ℚ) .. ▸ pow_le_pow_right₀ one_le_two (by rw [digits]; omega)
  · rw [valid.diag]
    exact ⟨Nat.one_le_two_pow, abs_one.trans_le (one_le_pow₀ one_le_two)⟩
  · rw [valid.upper _ _ lt]
    exact ⟨Nat.one_le_two_pow, abs_zero.trans_le (by positivity)⟩

private theorem B_small (i) : (s.B i).den ≤ 2 ^ digits G ∧ |s.B i| ≤ 2 ^ digits G := by
  have valid := (integral_leafCount hG).valid h
  refine ⟨den_le_of_minor hG h _ ((integral_leafCount hG).exists_minor_mul_B valid i), ?_⟩
  rw [abs_of_pos (valid.pos i)]
  exact ((integral_leafCount hG).B_le h i).trans (pow_le_pow_right₀ one_le_two (by rw [digits]; omega))

end

/-- (1.30) at the end. -/
theorem abs_lllBasis_le {d : ℕ} {G : Matrix (Fin d) (Fin d) ℤ} (hG : (ratM G).PosDef) (i j) :
    |lllBasis G i j| ≤ 2 ^ (3 * leafCount G) := by
  have hΓ := integral_leafCount hG
  obtain ⟨s, occurs, e⟩ := exists_occurs_lllBasis hG
  have size := (e ▸ (lllBasis_spec hG).2).size
  have form_le : quadZ (ratM G) (s.b i) ≤ 2 ^ leafCount G * (1 * 2 ^ leafCount G) :=
    calc _ = rowsGram (ratM G) s.b i i := (rowsGram_apply_self ..).symm
      _ ≤ d * (1 * 2 ^ leafCount G) := hΓ.row_le occurs le_rfl fun l lt => by
        rw [sq_le_one_iff_abs_le_one, ← (hΓ.valid occurs).gsMu_eq lt]
        exact (size i l).trans (by norm_num)
      _ ≤ _ := by grw [rows_le_two_pow G]
  have coord_le : |(s.b i j : ℚ)| ≤ 2 ^ (3 * leafCount G) :=
    (abs_intCast_le_mul hG (le_of_abs_le (IntMatrix.abs_inv_le G j j)) form_le).trans_eq (by ring)
  exact e ▸ mod_cast coord_le

variable {G : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℤ} (hG : Poly Γ G) (hp : ∀ i, (ratM (G i)).PosDef)
  {S : Γ.ι → Interface} [∀ i, InterfaceCode (S i)] {ans : ∀ i, AllowedAnswers (S i)} {pace : Pace}

/-- The data that occur, with the bound for the `μ_ij`. -/
private def Seen {d : ℕ} (G : Matrix (Fin d) (Fin d) ℤ) (s : Data d ℚ) : Prop :=
  Occurs (ratM G) s ∧ Tame (2 ^ leafCount G) s

private theorem digits_bd (hG : Poly Γ G) : PBd Γ fun i => digits (G i) := by poly [digits]

include hG hp in
/-- [LLL82, (1.26)]: the numbers that appear have polynomially many digits. -/
private theorem small_seen : Small Γ (fun i => Data (n i) ℚ) fun i => Seen (G i) := by
  have bits := digits_bd hG
  refine ((Small.like hG (.int_abs_le_two_pow bits)).prod ((Small.like hG (.rat bits bits)).prod
    (.pi hG.enum_of_matrix (.rat bits bits)))).of_leafCount_le fun i s h => ⟨(s.b, s.μ, s.B), ?_, le_rfl⟩
  exact ⟨abs_b_le (hp i) h.1 h.2, μ_small (hp i) h.1 h.2, B_small (hp i) h.1⟩

derive_poly Data.Short given (K := ℚ)

section
variable {s : ∀ i, Data (n i) ℚ} {p k l : ∀ i, Fin (n i)} (hs : Poly Γ s)
include hG hp hs

private theorem poly_μ (h : ∀ i, Seen (G i) (s i)) :
    Poly (Γ.all fun i => Fin (n i) × Fin (n i)) fun p => (s p.1).μ p.2.1.1 p.2.1.2 :=
  .resize_small (by poly) (Small.rat (digits_bd hG) (digits_bd hG)).weaken fun p => μ_small (hp _) (h _).1 (h _).2 ..

private theorem poly_b (h : ∀ i, Seen (G i) (s i)) :
    Poly (Γ.all fun i => Fin (n i) × Fin (n i)) fun p => (s p.1).b p.2.1.1 p.2.1.2 :=
  .resize_small (by poly) (Small.int_abs_le_two_pow (digits_bd hG)).weaken fun p => abs_b_le (hp _) (h _).1 (h _).2 ..

private theorem poly_reduce (h : ∀ i, Seen (G i) (s i)) (hk : Poly Γ k) (hl : Poly Γ l)
    (h' : ∀ i, Seen (G i) ((s i).reduce (k i) (l i))) : Poly Γ fun i => (s i).reduce (k i) (l i) := by
  have indices := hG.enum_of_matrix
  have coefficients := poly_μ hG hp hs h
  have coordinates := poly_b hG hp hs h
  refine .resize_small ?_ (small_seen hG hp) h'
  simp only [Data.reduce, Pi.sub_def, Pi.smul_apply, smul_eq_mul]
  poly

private theorem poly_exchange (h : ∀ i, Seen (G i) (s i)) (hp' : Poly Γ p) (hk : Poly Γ k)
    (h' : ∀ i, Seen (G i) ((s i).exchange (p i) (k i))) : Poly Γ fun i => (s i).exchange (p i) (k i) := by
  have indices := hG.enum_of_matrix
  have coefficients := poly_μ hG hp hs h
  have coordinates := poly_b hG hp hs h
  have norms : Poly (Γ.all fun i => Fin (n i)) fun p => (s p.1).B p.2.1 :=
    .resize_small (by poly) (Small.rat (digits_bd hG) (digits_bd hG)).weaken fun p => B_small (hp _) (h _).1 _
  refine .resize_small (Data.poly_of (.matrix_ext indices indices ?_) (.matrix_ext indices indices ?_)
    (.lam indices ?_)) (small_seen hG hp) h' <;> simp only [Data.exchange, submatrix_apply, of_apply, id] <;> poly

end

/-! ### The initialization -/

section
variable {d : ℕ} (G : Matrix (Fin d) (Fin d) ℤ)

/-- The states of the initialization. -/
private def Staged (s : Initial d ℚ) : Prop := ∃ r m, s = stage (ratM G) r m

/-- A sum of at most `d + 1` quotients of minors. -/
private def FewTerms (q : ℚ) : Prop := ∃ u : List ℚ, (u.length ≤ d + 1 ∧
  ∀ x ∈ u, leafCount x ≤ leafCount (1 : ℚ) * (24 * (8 * leafCount (ratM G)) + 36)) ∧ q = u.sum

private theorem unit_small (m : ℕ) {q : ℚ} (h : q = 1 ∨ q = 0) : q.den ≤ 2 ^ m ∧ |q| ≤ 2 ^ m := by
  obtain rfl | rfl := h <;> simp [one_le_pow₀]

variable {G} (pos : (ratM G).PosDef) {s : Initial d ℚ}
include pos

private theorem Staged.vector (h : Staged G s) (k l : Fin d) : FewTerms G (s.1 k l) := by
  obtain ⟨r, m, rfl⟩ := h
  have h0 := gsSq_ne_zero pos
  have unit {q : ℚ} (h : q = 1 ∨ q = 0) := (HtOn.one.or_one_or_zero.of_le
    (Nat.zero_le (8 * leafCount (ratM G)))).leafCount_le ⟨1, rfl, .inr h⟩
  let term (j : Fin d) := if j.1 < known r m k then -(gsMu (ratM G) k j * gsCoef (ratM G) j l : ℚ) else 0
  refine ⟨Pi.single (M := fun _ => ℚ) k 1 l :: List.ofFn term,
    ⟨by simp, List.forall_mem_cons.2 ⟨unit ?_, List.forall_mem_ofFn_iff.2 fun j => ?_⟩⟩, ?_⟩
  · rw [Pi.single_apply]
    split <;> simp
  · simp only [term]
    split
    · exact (((HtOn.gsMu h0 j).mul (.gsCoef h0 j)).neg.of_le (by omega)).leafCount_le
        ⟨_, ⟨_, _, ⟨k, rfl⟩, ⟨l, rfl⟩, rfl⟩, rfl⟩
    · exact unit (.inr rfl)
  · simp [stage, term, List.sum_ofFn, Finset.sum_filter, sub_eq_add_neg, ← Finset.sum_neg_distrib, apply_ite,
      ite_apply]

private theorem Staged.coefficient (h : Staged G s) (k j : Fin d) :
    (s.2.μ k j).den ≤ 2 ^ digits G ∧ |s.2.μ k j| ≤ 2 ^ digits G := by
  obtain ⟨r, m, rfl⟩ := h
  have hΓ := integral_leafCount pos
  simp only [stage, Matrix.add_apply, of_apply]
  split
  · exact μ_small pos .start (hΓ.tame_of_sized (x := (_, 1)) .start hΓ.sized_start) k j
  · rw [add_zero, Matrix.one_apply]
    exact unit_small _ (by split <;> simp)

private theorem Staged.length (h : Staged G s) (k : Fin d) :
    (s.2.B k).den ≤ 2 ^ digits G ∧ |s.2.B k| ≤ 2 ^ digits G := by
  obtain ⟨r, m, rfl⟩ := h
  simp only [stage]
  split
  exacts [B_small pos .start k, unit_small _ (.inr rfl)]

omit pos in
private theorem Staged.basis (h : Staged G s) (k j : Fin d) : |s.2.b k j| ≤ 2 ^ 0 := by
  obtain ⟨r, m, rfl⟩ := h
  simp only [stage, Matrix.one_apply]
  split <;> simp

end

include hG in
private theorem small_fewTerms : Small Γ (fun _ => ℚ) fun i => FewTerms (G i) := by
  have form : Poly Γ fun i => ratM (G i) := by poly
  have terms : Small Γ (fun _ => ℚ) fun i q =>
      leafCount q ≤ leafCount (1 : ℚ) * (24 * (8 * leafCount (ratM (G i))) + 36) :=
    .of_le (by poly) fun _ _ => id
  exact (terms.list (n := fun i => n i + 1) (by poly)).image (f := fun _ u => u.sum) (.list_sum (.const 1) .var)

include hG hp in
private theorem small_staged : Small Γ (fun i => Initial (n i) ℚ) fun i => Staged (G i) := by
  have bits := digits_bd hG
  refine ((Small.like hG (small_fewTerms hG)).prod ((Small.like hG (.int_abs_le_two_pow (.const 0))).prod
    ((Small.like hG (.rat bits bits)).prod (.pi hG.enum_of_matrix (.rat bits bits))))).of_leafCount_le fun i s h => ?_
  exact ⟨(s.1, s.2.b, s.2.μ, s.2.B), ⟨h.vector (hp i), h.basis, h.coefficient (hp i), h.length (hp i)⟩, le_rfl⟩

section
variable {s : ∀ i, Initial (n i) ℚ} {k l : ∀ i, Fin (n i)} (hs : Poly Γ s) (hk : Poly Γ k)
include hG hp hs hk

/-- A vector `b_k^*` that is finished has coordinates of linear size. -/
private theorem poly_finished (done : ∀ i, (s i).1 (k i) = gsCoef (ratM (G i)) (k i)) :
    Poly Γ fun i => (s i).1 (k i) := by
  have form : Poly Γ fun i => ratM (G i) := by poly
  have twice := (PBd.const 2).mul form.leafCount
  exact .resize_small (by poly) (.pi hG.enum_of_matrix (.htOn (.const 1) (twice.add twice) fun i =>
    .gsCoef (gsSq_ne_zero (hp i)) (k i))) fun i l => ⟨l, congrFun (done i) l⟩

private theorem poly_project (hl : Poly Γ l) (done : ∀ i, (s i).1 (l i) = gsCoef (ratM (G i)) (l i)) :
    Poly Γ fun i => project (ratM (G i)) (k i) (s i) (l i) := by
  have indices := hG.enum_of_matrix
  have earlier := poly_finished hG hp hs hl done
  poly [project]

private theorem poly_measure (done : ∀ i, (s i).1 (k i) = gsCoef (ratM (G i)) (k i)) :
    Poly Γ fun i => measure (ratM (G i)) (k i) (s i) := by
  have current := poly_finished hG hp hs hk done
  poly [measure]

private theorem feas_orthogonalize (h : ∀ i, s i = stage (ratM (G i)) (k i) 0) :
    Feas Γ ans fun i => orthogonalize (ratM (G i)) (k i) (s i) := by
  have indices := hG.enum_of_matrix
  have next i {u v : List (Fin (n i))} {j} (split : (List.finRange (n i)).take (k i) = u ++ j :: v) :
      project (ratM (G i)) (k i) (stage (ratM (G i)) (k i) u.length) j =
        stage (ratM (G i)) (k i) (u.length + 1) := by
    obtain ⟨index, lt⟩ := index_of_take split
    rw [← index, project_stage (hp i) lt]
  refine .bind (.forEach (fun i u t => t = stage (ratM (G i)) (k i) u.length) h ?_
    ((small_staged hG hp).mono fun _ _ ⟨_, _, _, e⟩ => ⟨_, _, e⟩) (by poly) hs
    (.step _ (poly_project hG.weaken (fun _ => hp _) Poly.var.snd hk.weaken Poly.var.fst ?_)))
    (.step _ (poly_measure hG.weaken (fun _ => hp _) .var hk.weaken ?_))
  · rintro i u j v _ split rfl
    exact .step (by simpa using next i split)
  · rintro ⟨i, _, u, v, split, e⟩
    exact (congrFun (congrArg Prod.fst e) _).trans (stage_row (ite_eq_left (index_of_take split).2))
  · rintro ⟨i, t, o⟩
    obtain rfl := out_forEach_step.1 o
    dsimp only
    rw [h, foldl_project (hp i) (List.append_nil _).symm]
    exact stage_row (by simp [known])

end

include hG hp in
private theorem feas_initial : Feas Γ ans fun i => initial (ratM (G i)) := by
  have indices := hG.enum_of_matrix
  have first i : ((1, ⟨1, 1, 0⟩) : Initial (n i) ℚ) = stage (ratM (G i)) 0 0 :=
    foldl_round (hp i) (List.nil_append _).symm
  refine .bind (.forEach (fun i u t => t = stage (ratM (G i)) u.length 0) first ?_
    ((small_staged hG hp).mono fun _ _ ⟨_, _, _, e⟩ => ⟨_, _, e⟩) (by poly) (by poly)
    (feas_orthogonalize hG.weaken (fun _ => hp _) Poly.var.snd Poly.var.fst ?_)) (.pure Poly.var.snd)
  · rintro i u k v _ split rfl _ o
    rw [out_orthogonalize.1 o, List.length_append, List.finRange_eq_append_cons split, round_stage (hp i)]
    rfl
  · rintro ⟨i, _, u, v, split, e⟩
    exact e.trans (by rw [← List.finRange_eq_append_cons split])

/-- The situations of a run. -/
private structure Met {d : ℕ} (G : Matrix (Fin d) (Fin d) ℤ) (x : Data d ℚ × ℕ) : Prop where
  reached : Reached (ratM G) x
  sized : Sized (ratM G) (2 ^ leafCount G) x
  le : x.2 ≤ d + 1

private theorem Met.seen {d : ℕ} {G : Matrix (Fin d) (Fin d) ℤ} (hG : (ratM G).PosDef) {x}
    (h : Met G x) : Seen G x.1 := ⟨h.reached.occurs, (integral_leafCount hG).tame_of_sized h.reached.occurs h.sized⟩

private theorem Met.pass {d : ℕ} {G : Matrix (Fin d) (Fin d) ℤ} (hG : (ratM G).PosDef) {x y}
    (h : Met G x) (pass : Pass x y) : Met G y :=
  have hΓ := integral_leafCount hG
  ⟨h.reached.pass hΓ.posDef pass, hΓ.sized pass h.reached.occurs h.reached.situation h.sized, by
    cases pass <;> simp only <;> omega⟩

include hG hp

private theorem feas_cases {s : ∀ i, Data (n i) ℚ} {p k : ∀ i, Fin (n i)} (hs : Poly Γ s) (hp' : Poly Γ p)
    (hk : Poly Γ k) (next : ∀ i, (k i : ℕ) = p i + 1) (h : ∀ i, Met (G i) (s i, k i)) :
    Feas Γ ans fun i => cases (s i) (p i) (k i) := by
  have hΓ i := integral_leafCount (hp i)
  have seen i {u v} (split : below (n i) (p i) = u ++ v) : Seen (G i) (((s i).reduce (k i) (p i)).sweep (k i) u) := by
    have lt (l) (hl : l ∈ u) : l < k i := by
      have := lt_of_mem_below (split ▸ List.mem_append_left v hl)
      have := next i
      omega
    have length : u.length ≤ p i := le_trans (by simp [split]) (length_below_le (d := n i))
    exact ⟨((h i).reached.occurs.reduce (Fin.lt_def.2 (by have := next i; omega))).sweep lt,
      (hΓ i).tame_sweep (h i).reached.occurs (h i).reached.situation (h i).sized (next i) lt length⟩
  have reduced : Poly Γ fun i => (s i).reduce (k i) (p i) :=
    poly_reduce hG hp hs (fun i => (h i).seen (hp i)) hk hp' fun i => seen i (u := []) rfl
  have indices := hG.enum_of_matrix
  refine .bind (.step _ reduced) (.bind (by poly) (.ite (by poly) (.bind (.step _ ?_) (by poly)) (.bind ?_ (by poly))))
  · refine poly_exchange hG.weaken.weaken.weakenSub (fun _ => hp _) (by poly) ?_ (by poly) (by poly) ?_ <;>
      rintro ⟨⟨⟨i, _, first⟩, _, test⟩, short⟩ <;> obtain rfl := out_step.1 first
    · exact seen i (u := []) rfl
    · exact ((h i).pass (hp i) (.one (next i) (of_decide_eq_true ((out_step.1 test).symm.trans short)))).seen (hp i)
  · refine .forEach (fun p u t => t = p.1.1.2.1.sweep (k p.1.1.1) u) (fun _ => rfl) ?_
      ((small_seen hG hp).weaken.weaken.weakenSub.mono ?_) (by poly) (by poly)
      (.step _ (poly_reduce hG.weaken.weaken.weakenSub.weaken (fun _ => hp _) (by poly) ?_ (by poly) (by poly) ?_))
    · rintro p u l v _ - rfl
      exact .step (by simp)
    · rintro p _ ⟨u, v, split, rfl⟩
      exact out_step.1 p.1.1.2.2 ▸ seen _ split
    all_goals
      intro q
      obtain ⟨u, v, split, e⟩ := q.2.2
      rw [e, out_step.1 q.1.1.1.2.2]
    · exact seen _ split
    · simpa using seen _ (split.trans (List.append_cons ..))

private theorem feas_pass {x : ∀ i, Data (n i) ℚ × ℕ} (hx : Poly Γ x) (h : ∀ i, Met (G i) (x i)) :
    Feas Γ ans fun i => pass (x i) := by
  have := hG.enum_of_matrix
  refine .bind (.step _ hx) (.dite (by poly) (.ite (by poly) (by poly) (.bind ?_ (by poly))) (by poly))
  refine feas_cases hG.weaken.weakenSub.weakenSub (fun _ => hp _) (by poly) (by poly) (by poly) (fun p => ?_) ?_
  · exact (Nat.succ_pred_eq_of_ne_zero p.2).symm
  · rintro ⟨⟨⟨i, _, first⟩, _⟩, _⟩
    obtain rfl := out_step.1 first
    exact h i

/-- [LLL82, Proposition (1.26)] -/
theorem feas_run : Feas Γ ans fun i => run (ratM (G i)) := by
  have hΓ i := integral_leafCount (hp i)
  have hn := hG.enum_of_matrix.un
  have started i {s} (o : (initial (ratM (G i))).Out (ans i) s) : s = start (ratM (G i)) :=
    (out_initial_start (hΓ i).posDef).1 o
  have first : Feas Γ ans fun i => initial (ratM (G i)) := feas_initial hG hp
  have states : Small Γ (fun i => Data (n i) ℚ × ℕ) fun i => Met (G i) :=
    ((small_seen hG hp).prod (.nat_le (n := fun i => n i + 1) (by poly))).mono fun i x h => ⟨h.seen (hp i), h.le⟩
  have passes : PBd Γ fun i => passesLeft (ratM (G i)) 1 (start (ratM (G i)), 1) :=
    .of_le (n := fun i => 2 * (3 * (leafCount (G i) * leafCount (G i)) + 1) + n i) (by poly) fun i => by
      have cells : n i * n i ≤ leafCount (G i) := by simpa using card_mul_card_le (G i)
      grw [(hΓ i).passesLeft_start le_rfl, mul_assoc, cells]
  refine .bind first (.loop_measure (fun p => Met (G p.1))
    (fun p => passesLeft ((G p.1).map (↑)) (1 : ℚ))
    (by poly) (feas_pass hG.weaken.weaken (fun _ => hp _) .var fun p => p.2.2) states.weaken
    (passes.weaken.of_le ?_) ?_ fun p x y h o => ?_)
  · exact fun p => started _ p.2.2 ▸ le_rfl
  · exact fun p => started _ p.2.2 ▸ ⟨reached_start, (hΓ _).sized_start, Nat.le_add_left ..⟩
  · have valid := (hΓ p.1).valid h.reached.occurs
    exact ⟨h.pass (hp _) (out_pass_inl.1 o), (out_pass_inl.1 o).passesLeft_lt valid one_pos ((hΓ _).one_le_pot valid)⟩

@[poly] theorem _root_.QL.feas_lllTextInt (cells : Known (PBd.cells hG) := by poly) :
    Feas Γ ans fun i => lllTextInt (G i) :=
  have outputs : Small Γ (fun i => Matrix _ _ ℤ) fun i B => ∀ j k, |B j k| ≤ 2 ^ (3 * leafCount (G i)) :=
    .like hG (.int_abs_le_two_pow (by poly)) cells
  .resize_sure (.bind (feas_run hG hp) (by poly)) outputs fun i _ o =>
    (out_lllTextInt (hp i)).1 o ▸ abs_lllBasis_le (hp i)

end LLL

section
variable {S : Γ.ι → Interface} [∀ i, InterfaceCode (S i)] {ans : ∀ i, AllowedAnswers (S i)} {pace : Pace}
  {Q : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℚ} (hQ : Poly Γ Q) (hp : ∀ i, (Q i).PosDef)
include hQ hp

@[poly] theorem feas_lllText (cells : Known (PBd.cells hQ) := by poly) : Feas Γ ans fun i => lllText (Q i) :=
  .bind (.step _ (hQ.matrix_num cells))
    (feas_lllTextInt .var (fun p => Alg.out_step.1 p.2.2 ▸ posDef_map_num (hp _)) (PBd.weaken cells))

end

namespace Poly

variable {G : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℚ}

@[poly] theorem lllBasis {G : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℤ} (hG : Poly Γ G)
    (hp : ∀ i, (ratM (G i)).PosDef) (cells : Known (PBd.cells hG) := by poly) : Poly Γ fun i => lllBasis (G i) :=
  Feas.poly_of_brisk (ans := fun _ => ⊤) (feas_lllTextInt hG hp cells) fun i _ => (out_lllTextInt (hp i)).1

@[poly] theorem lllRat (hG : Poly Γ G) (hp : ∀ i, (G i).PosDef) (cells : Known (PBd.cells hG) := by poly)
    (low : Known (Low.of_poly hG) := by poly) : Poly Γ fun i => lllRat (G i) :=
  (hG.matrix_num cells low).lllBasis (fun i => posDef_map_num (hp i)) cells

end Poly

end QL
