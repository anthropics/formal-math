/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.Text.Five.Four
public import QL.P01.Stab.Conversion.EchelonOp
import QL.LinAlg.Echelon.Reduced
import QL.LinAlg.Field.Rank
import QL.Num.ZMod.Basic

/-! # Systems of equations modulo two and four (Section 37.4): the mathematics -/

public section

namespace QL.Four

open Matrix QL.Sieve F2

section Bits
variable {ι κ : Type}

/-- PAPER. Definition 37.9: the vector of most significant bits of `v` is the `s` with `v - 2 s ∈ {0, 1}^ι`. -/
theorem msb_eq_iff {v : ι → ZMod 4} {s : ι → ZMod 2} :
    msb v = s ↔ ∀ t, v t - 2 * ((s t).val : ZMod 4) = 0 ∨ v t - 2 * ((s t).val : ZMod 4) = 1 := by
  have key : ∀ (x : ZMod 4) (b : ZMod 2), ((x.val / 2 : ℕ) : ZMod 2) = b ↔
      x - 2 * (b.val : ZMod 4) = 0 ∨ x - 2 * (b.val : ZMod 4) = 1 := by decide
  simp only [funext_iff, msb, key]

/-- `lsb` as an additive map. -/
@[expose] def lsbHom (ι : Type) : (ι → ZMod 4) →+ ι → ZMod 2 :=
  .mk' lsb fun u v => funext fun t => (by decide : ∀ x y : ZMod 4, ((x + y).val : ZMod 2) = x.val + y.val) (u t) (v t)

theorem lsb_eq (v : ι → ZMod 4) : lsb v = lsbHom ι v := rfl

theorem lsb_sum_smul [Fintype κ] (a : κ → ZMod 2) (w : κ → ι → ZMod 4) :
    lsb (∑ p, (a p).val • w p) = (of fun t p => lsb (w p) t) *ᵥ a := by
  simp only [lsb_eq, map_sum, map_nsmul]
  ext t
  simp only [Finset.sum_apply, Pi.smul_apply, mulVec, dotProduct, of_apply]
  simp [mul_comm]

theorem lsb_val (s : ι → ZMod 2) : lsb (fun t => (s t).val) = s :=
  funext fun t => (by decide : ∀ x : ZMod 2, ((x.val : ZMod 4).val : ZMod 2) = x) _

/-- The map `b ↦ 2 b`. -/
@[expose] def dbl : ZMod 2 →+ ZMod 4 := ⟨⟨fun b => 2 * (b.val : ZMod 4), by decide⟩, by decide⟩

theorem dbl_msb {v : ι → ZMod 4} (h : lsb v = 0) (t : ι) : dbl (msb v t) = v t :=
  (by decide : ∀ x : ZMod 4, (x.val : ZMod 2) = 0 → dbl (x.val / 2 : ℕ) = x) _ (congrFun h t)

end Bits

variable {n n' n'' a b : ℕ}

private theorem le_finrank_perpBasis (o : List (V n)) :
    n - o.length ≤ Module.finrank (ZMod 2) (Submodule.span (ZMod 2) {b | b ∈ perpBasis n o}) := by
  have e := (Matrix.of o.get).mulVecLin.finrank_range_add_finrank_ker
  have := Submodule.finrank_le (LinearMap.range (Matrix.of o.get).mulVecLin)
  rw [span_perpBasis, ← Set.range_list_get,
    show Submodule.perp (.span _ (Set.range o.get)) = _ from Submodule.perp_span_row (Matrix.of o.get)]
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at e this
  exact Nat.sub_le_of_le_add (e.ge.trans (by rw [add_comm]; gcongr))

/-- The vectors `u_1, …, u_j` of Step 2 of the proof of Lemma 37.10. -/
@[expose]
noncomputable def picks (A : Matrix (Fin a) (Fin n) (ZMod 2)) (E : Matrix (Fin b) (Fin n) (ZMod 2)) : ℕ → List (V n)
  | 0 => []
  | j + 1 => picks A E j ++ [firstOutside (pairBasis A E (picks A E j)) (picks A E j)]

/-- The basis `u_1, …, u_m` of `U`. -/
@[expose] noncomputable def System.u (s : System n n' n'') (m : ℕ) (i : Fin m) : V n := (picks s.LE s.E m).getD i 0

section Picks
variable {A : Matrix (Fin a) (Fin n) (ZMod 2)} {E : Matrix (Fin b) (Fin n) (ZMod 2)}

theorem length_picks (j : ℕ) : (picks A E j).length = j := by
  induction j <;> simp [picks, *]

theorem map_range_eq_picks (j : ℕ) :
    (List.range j).map (fun k => firstOutside (pairBasis A E (picks A E k)) (picks A E k)) = picks A E j := by
  induction j <;> simp [picks, List.range_succ, *]

/-- The new vector lies in `D_j`. It lies outside the span of `u_1, …, u_j` as long as `dim D - n'' j > j`; here `D` is
given by `a` equations, and `n'' = b`. -/
private theorem exists_picks_succ (j : ℕ) : ∃ x, picks A E (j + 1) = picks A E j ++ [x] ∧ A *ᵥ x = 0 ∧
    (∀ u ∈ picks A E j, ∀ k, ∑ t, u t * x t * E k t = 0) ∧
    (a + b * j + j < n → x ∉ Submodule.span (ZMod 2) {x | x ∈ picks A E j}) := by
  refine ⟨_, rfl, ?_⟩
  rw [firstOutside, pairBasis]
  generalize hx : Option.getD _ (0 : V n) = x
  have orth : ∀ u ∈ List.ofFn A ++ pairEqs E (picks A E j), u ⬝ᵥ x = 0 := by
    refine Submodule.mem_perp_span.1 ((span_perpBasis _).le (hx ▸ ?_))
    cases h : List.find? _ _
    exacts [zero_mem _, Submodule.subset_span (List.mem_of_find?_eq_some h)]
  simp only [pairEqs, List.forall_mem_append, List.forall_mem_flatMap, List.forall_mem_ofFn_iff] at orth
  refine ⟨funext (List.forall_mem_ofFn_iff.1 orth.1), fun u hu k => ?_, fun hj => hx ▸ ?_⟩
  · simpa only [dotProduct, mul_right_comm] using orth.2 u hu k
  · cases h : List.find? _ _ with
    | some x => simpa using List.find?_some h
    | none =>
      let Dj := Submodule.span (ZMod 2) {b | b ∈ perpBasis n (List.ofFn A ++ pairEqs E (picks A E j))}
      have inside : Dj ≤ Submodule.span (ZMod 2) {x | x ∈ picks A E j} :=
        Submodule.span_le.2 fun u hu => by simpa using List.find?_eq_none.1 h u hu
      have equations : (List.ofFn A ++ pairEqs E (picks A E j)).length = a + b * j := by
        rw [List.length_append, show (List.ofFn A).length = a from List.length_ofFn]
        simp [pairEqs, List.length_flatMap, length_picks, mul_comm]
      have dim_Dj : n - (a + b * j) ≤ Module.finrank (ZMod 2) Dj := equations ▸ le_finrank_perpBasis _
      have dim_span : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) {x | x ∈ picks A E j}) ≤ j := by
        have spanned := finrank_range_le_card (R := ZMod 2) (picks A E j).get
        rwa [Set.range_list_get, Fintype.card_fin, length_picks] at spanned
      have := dim_Dj.trans ((Submodule.finrank_mono inside).trans dim_span)
      omega

/-- `D_j` contains `u_1, …, u_j`, because `B(z, z) = E z = 0` on `D`. -/
private theorem picks_spec (hE : ∀ x, A *ᵥ x = 0 → E *ᵥ x = 0) (j : ℕ) :
    ∀ u ∈ picks A E j, A *ᵥ u = 0 ∧ ∀ w ∈ picks A E j, ∀ k, ∑ t, u t * w t * E k t = 0 := by
  have sq (c e : ZMod 2) : c * c * e = e * c := by revert c e; decide
  induction j with
  | zero => simp [picks]
  | succ j ih =>
    obtain ⟨x, e, hA, hB, -⟩ := exists_picks_succ (A := A) (E := E) j
    simp only [e, List.forall_mem_append, List.forall_mem_singleton]
    exact ⟨fun u hu => ⟨(ih u hu).1, (ih u hu).2, hB u hu⟩, hA, fun w hw k => by simpa only [mul_comm] using hB w hw k,
      fun k => by simp only [sq]; exact congrFun (hE x hA) k⟩

private theorem linearIndependent_picks {j : ℕ} (hj : a + (b + 1) * j ≤ n) :
    LinearIndependent (ZMod 2) fun i : Fin j => (picks A E j).getD i 0 := by
  induction j with
  | zero => exact linearIndependent_empty_type
  | succ j ih =>
    obtain ⟨x, e, -, -, h⟩ := exists_picks_succ (A := A) (E := E) j
    have len := length_picks (A := A) (E := E) j
    convert linearIndependent_finSnoc.2 ⟨ih (by nlinarith), fun h' => h (by nlinarith) (Submodule.span_mono ?_ h')⟩
      using 2 with i
    · cases i using Fin.lastCases <;> simp [e, len]
    · rintro _ ⟨i, rfl⟩
      simp [len]

end Picks

namespace System

variable (s : System n n' n'')

/-- The system has full rank modulo `2`. -/
@[expose] def FullRank : Prop := LinearIndependent (ZMod 2) s.LE.row

/-- `B(y, z) = ∑ y_t z_t (v_t mod 2)` -/
@[expose] def B (y z : V n) : V n'' := fun k => ∑ t, y t * z t * s.E k t

/-- The matrix of `M_y = γ + B(y, ·)` in the basis `u` of `U`. -/
@[expose] def M {m : ℕ} (u : Fin m → V n) (y : V n) : Matrix (Fin n'') (Fin m) (ZMod 2) :=
  .of fun k i => msb (s.g (u i)) k + s.B y (u i) k

theorem shiftMatrix_eq {m : ℕ} (u : Fin m → V n) (y : V n) : s.shiftMatrix s.E u y = s.M u y := rfl

/-- `y` is a solution of the system. -/
@[expose] def IsSol (y : V n) : Prop := s.L *ᵥ y = s.l₀ ∧ s.f y = 0

/-- The element of `U` with the coordinates `c`. -/
@[expose] noncomputable def emb {m : ℕ} (c : V m) : V n := ∑ i, c i • s.u m i

/-- The number `n(y)` of the `z ∈ U` with `f(y ⊕ z) = 0`. -/
@[expose] noncomputable def count (m : ℕ) (y : V n) : ℕ := Nat.card {c : V m // s.f (y + s.emb c) = 0}

/-- The number of elements of `W`. -/
@[expose] noncomputable def cardW : ℕ := Nat.card {y : V n // s.LE *ᵥ y = s.rhs}

open Classical in
/-- The numbers `r(y)` of Lemma 37.10. -/
@[expose] noncomputable def r (d : ℕ) (y : V n) : ℝ :=
  if s.FullRank ∧ s.IsSol y then 2 ^ (n'' + d) / (s.cardW * s.count (n'' + d) y) else 0

/-! ## Step 1: translations -/

/-- `g(z ⊕ z') = g(z) + g(z') + 2 B(z, z')`, as `(z ⊕ z')_t = z_t + z'_t - 2 z_t z'_t` and `-2 v_t = 2 (v_t mod 2)`. -/
theorem g_add (z z' : V n) : s.g (z + z') = s.g z + s.g z' + fun k => 2 * ((s.B z z' k).val : ZMod 4) := by
  have integers : ∀ a b : ZMod 2, ((a + b).val : ℤ) = a.val + b.val - 2 * (a * b).val := by decide
  have twice : ∀ (a : ZMod 2) (x : ZMod 4), -(2 * a.val : ℤ) • x = dbl (a * (x.val : ZMod 2)) := by decide
  have key (a b : ZMod 2) (x : ZMod 4) :
      (a + b).val • x = a.val • x + b.val • x + dbl (a * b * (x.val : ZMod 2)) := by
    rw [← twice, ← natCast_zsmul, integers, sub_eq_add_neg, add_smul, add_smul, natCast_zsmul, natCast_zsmul]
  ext k
  simp only [g, B, E, lsb, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, of_apply, key, Finset.sum_add_distrib,
    ← map_sum]
  rfl

/-- `f(y ⊕ z) = f(y) + g(z) + 2 B(y, z)` -/
theorem f_add (y z : V n) : s.f (y + z) = s.f y + s.g z + fun k => 2 * ((s.B y z k).val : ZMod 4) := by
  simp only [f, g_add, add_assoc]

private theorem lsb_g (z : V n) : lsb (s.g z) = s.E *ᵥ z := lsb_sum_smul ..

private theorem LE_mulVec (y : V n) : s.LE *ᵥ y = Fin.append (s.L *ᵥ y) (s.E *ᵥ y) := by
  ext k
  cases k using Fin.addCases
  · exact (congrArg (· ⬝ᵥ y) (Fin.append_left ..)).trans (Fin.append_left (s.L *ᵥ y) ..).symm
  · exact (congrArg (· ⬝ᵥ y) (Fin.append_right ..)).trans (Fin.append_right _ (s.E *ᵥ y) _).symm

/-- For `y ∈ W` we have `f(y) ∈ 2 (ℤ/4)^n''`. -/
theorem mem_W_iff {y : V n} : s.LE *ᵥ y = s.rhs ↔ s.L *ᵥ y = s.l₀ ∧ lsb (s.f y) = 0 := by
  have : lsb (s.f y) = lsb s.f₀ + s.E *ᵥ y := s.lsb_g y ▸ (lsbHom _).map_add ..
  rw [this, add_comm (lsb _), add_eq_zero_iff_eq_neg, ZModModule.neg_eq_self, LE_mulVec, rhs]
  simp [funext_iff, Fin.forall_fin_add]

/-! ## Step 2: a subspace on which `γ` is linear -/

variable {s} {d : ℕ}

private theorem LE_mulVec_eq_zero {x : V n} (h : s.LE *ᵥ x = 0) : s.L *ᵥ x = 0 ∧ s.E *ᵥ x = 0 :=
  ⟨funext fun k => by simpa [LE_mulVec] using congrFun h (.castAdd _ k),
    funext fun k => by simpa [LE_mulVec] using congrFun h (.natAdd _ k)⟩

private theorem u_mem (m : ℕ) (i : Fin m) : s.u m i ∈ picks s.LE s.E m := by
  simp [u, length_picks]

theorem LE_mulVec_u (m : ℕ) (i : Fin m) : s.LE *ᵥ s.u m i = 0 :=
  (picks_spec (fun _ h => (LE_mulVec_eq_zero h).2) m _ (u_mem m i)).1

theorem B_u (m : ℕ) (i j : Fin m) : s.B (s.u m i) (s.u m j) = 0 :=
  funext ((picks_spec (fun _ h => (LE_mulVec_eq_zero h).2) m _ (u_mem m i)).2 _ (u_mem m j))

/-- The vector `u_(j+1)` exists for `j < n'' + d`, as `dim D ≥ n - n' - n'' ≥ (n'' + 1)(n'' + d)`. -/
theorem linearIndependent_u (hn : n' + n'' + (n'' + 1) * (n'' + d) ≤ n) :
    LinearIndependent (ZMod 2) (s.u (n'' + d)) :=
  linearIndependent_picks hn

/-- If the system has full rank modulo `2`, then `W` is an affine space of dimension `n - n' - n''`. -/
theorem FullRank.cardW (h : s.FullRank) : s.cardW = 2 ^ (n - (n' + n'')) := by
  have rk : s.LE.rank = n' + n'' := by simpa using LinearIndependent.rank_matrix h
  obtain ⟨x, hx⟩ := LinearMap.range_eq_top.1
    (Submodule.eq_top_of_finrank_eq (S := LinearMap.range s.LE.mulVecLin) (rk.trans (by simp))) s.rhs
  rw [System.cardW, natCard_solutions ⟨x, hx⟩, Nat.card_zmod, Fintype.card_fin, rk]

private theorem emb_add {m : ℕ} (c c' : V m) : s.emb (c + c') = s.emb c + s.emb c' := by
  simp [emb, add_smul, Finset.sum_add_distrib]

theorem LE_mulVec_emb {m : ℕ} (c : V m) : s.LE *ᵥ s.emb c = 0 := by
  simp [emb, mulVec_sum, mulVec_smul, LE_mulVec_u]

private theorem B_emb {m : ℕ} (y : V n) (c : V m) (k : Fin n'') :
    s.B y (s.emb c) k = ∑ i, s.B y (s.u m i) k * c i := by
  simp only [B, emb, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)

private theorem B_comm (y z : V n) : s.B y z = s.B z y := by
  simp only [funext_iff, B, mul_comm, implies_true]

/-- Step 1: on `D` we have `g = 2 γ`, … -/
private theorem g_eq_dbl {z : V n} (hz : s.LE *ᵥ z = 0) (k : Fin n'') : s.g z k = dbl (msb (s.g z) k) :=
  (dbl_msb ((s.lsb_g _).trans (LE_mulVec_eq_zero hz).2) k).symm

/-- … with `γ(z ⊕ z') = γ(z) + γ(z') + B(z, z')`. -/
private theorem γ_add {z z' : V n} (hz : s.LE *ᵥ z = 0) (hz' : s.LE *ᵥ z' = 0) (k : Fin n'') :
    msb (s.g (z + z')) k = msb (s.g z) k + msb (s.g z') k + s.B z z' k := by
  have key : ∀ a b c : ZMod 2, (((dbl a + dbl b + 2 * (c.val : ZMod 4)).val / 2 : ℕ) : ZMod 2) = a + b + c := by decide
  rw [← key, ← g_eq_dbl hz, ← g_eq_dbl hz', g_add]
  rfl

/-- `B` vanishes on `U × U`; … -/
private theorem B_emb_emb {m : ℕ} (c c' : V m) (k : Fin n'') : s.B (s.emb c) (s.emb c') k = 0 := by
  simp [B_emb, B_comm (s.emb c), B_u]

/-- … hence `γ` is linear on `U`. -/
private theorem γ_emb {m : ℕ} (c : V m) (k : Fin n'') : msb (s.g (s.emb c)) k = ∑ i, msb (s.g (s.u m i)) k * c i := by
  induction c using Pi.single_induction with
  | zero => simp [emb, g, msb]
  | add c c' h h' =>
    simp [emb_add, γ_add (LE_mulVec_emb c) (LE_mulVec_emb c'), h, h', B_emb_emb, mul_add, Finset.sum_add_distrib]
  | single i a =>
    obtain rfl | rfl := a.two_cases
    · simp [emb, g, msb]
    · simp [emb, Pi.single_apply]

private theorem g_emb {m : ℕ} (c : V m) (k : Fin n'') :
    s.g (s.emb c) k = dbl (∑ i, msb (s.g (s.u m i)) k * c i) := by
  rw [g_eq_dbl (LE_mulVec_emb c), γ_emb]

/-- For `y ∈ W` the `z ∈ U` with `f(y ⊕ z) = 0` are the solutions of `M_y z = f(y) / 2`. -/
theorem f_add_emb_eq_zero_iff {m : ℕ} {y : V n} (hy : s.LE *ᵥ y = s.rhs) (c : V m) :
    s.f (y + s.emb c) = 0 ↔ s.M (s.u m) y *ᵥ c = msb (s.f y) := by
  have key : ∀ (x : ZMod 4) (a b : ZMod 2), (x.val : ZMod 2) = 0 →
      (x + dbl a + 2 * (b.val : ZMod 4) = 0 ↔ a + b = (x.val / 2 : ℕ)) := by decide
  simp only [funext_iff, f_add, Pi.add_apply, Pi.zero_apply, g_emb, B_emb, M, mulVec, dotProduct, of_apply, add_mul,
    Finset.sum_add_distrib]
  exact forall_congr' fun k => key _ _ _ (congrFun (s.mem_W_iff.1 hy).2 k)

/-- `n(y ⊕ u) = n(y)` for `u ∈ U`. -/
theorem count_add_emb {m : ℕ} (y : V n) (c : V m) : s.count m (y + s.emb c) = s.count m y :=
  Nat.card_congr ((Equiv.addLeft c).subtypeEquiv fun c' => by simp [emb_add, add_assoc])

/-- For `y ∈ W` the number `n(y)` is `0` or `|ker M_y| ≥ 2^d`. -/
private theorem count_eq {y : V n} (hy : s.LE *ᵥ y = s.rhs) : (s.count (n'' + d) y = 0 ∨
    s.count (n'' + d) y = Nat.card {c // s.M (s.u (n'' + d)) y *ᵥ c = 0}) ∧
      2 ^ d ≤ Nat.card {c // s.M (s.u (n'' + d)) y *ᵥ c = 0} := by
  have := (s.M (s.u (n'' + d)) y).rank_le_height
  simp only [count, f_add_emb_eq_zero_iff hy, natCard_solutions ⟨0, mulVec_zero _⟩,
    Nat.card_zmod, Fintype.card_fin]
  refine ⟨or_iff_not_imp_left.2 fun ne => ?_, Nat.pow_le_pow_right two_pos (by omega)⟩
  obtain ⟨⟨c, hc⟩⟩ := (Nat.card_ne_zero.1 ne).1
  rw [natCard_solutions ⟨_, hc⟩, Nat.card_zmod, Fintype.card_fin]

theorem le_count {y : V n} (hy : s.IsSol y) : 2 ^ d ≤ s.count (n'' + d) y := by
  obtain ⟨e, le⟩ := count_eq (d := d) (s.mem_W_iff.2 ⟨hy.1, by rw [hy.2]; rfl⟩)
  have : Nonempty {c : V (n'' + d) // s.f (y + s.emb c) = 0} := ⟨0, by simpa [emb] using hy.2⟩
  exact le.trans (e.resolve_left Nat.card_pos.ne').ge

/-! ## The numbers `r(y)` -/

/-- 37.10 (a), for the solutions: `r(y) = 2^(n''+d) / (|W| n(y)) ≤ 2^n'' / |W| = 2^(n' + 2n'' - n)`. -/
theorem r_bound (hn : n' + n'' + (n'' + 1) * (n'' + d) ≤ n) {y : V n} (hy : s.IsSol y) :
    0 ≤ s.r d y ∧ s.r d y ≤ 2 ^ ((n' + 2 * n'' : ℤ) - n) := by
  unfold r
  split_ifs with h
  · have : n' + n'' ≤ n := by omega
    have le : (2 : ℝ) ^ d ≤ s.count (n'' + d) y := by exact_mod_cast le_count hy
    refine ⟨by positivity, ?_⟩
    calc _ ≤ (2 : ℝ) ^ (n'' + d) / (s.cardW * 2 ^ d) := by
          rw [h.1.cardW]
          gcongr
      _ = 2 ^ n'' / s.cardW := by rw [pow_add, mul_div_mul_right _ _ (by positivity)]
      _ = _ := by
          rw [h.1.cardW, Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast, ← zpow_natCast, ← zpow_sub₀ two_ne_zero]
          congr 1
          omega
  · exact ⟨le_rfl, by positivity⟩

/-- 37.10 (a), for the other `y`. -/
theorem r_eq_zero {y : V n} (hy : ¬ s.IsSol y) : s.r d y = 0 := ite_eq_right fun h => hy h.2

theorem r_nonneg (y : V n) : 0 ≤ s.r d y := by
  unfold r; split <;> positivity

/-- `∑ r(y)` is the proportion of the `y₁ ∈ W` with `n(y₁) ≠ 0`. -/
theorem sum_r (h : s.FullRank) :
    ∑ y, s.r d y = (Nat.card {y : V n // s.LE *ᵥ y = s.rhs ∧ s.count (n'' + d) y ≠ 0} : ℝ) / s.cardW := by
  classical
  have sol (y : V n) (c : V (n'' + d)) : s.IsSol (y + s.emb c) ↔ s.LE *ᵥ y = s.rhs ∧ s.f (y + s.emb c) = 0 := by
    rw [← add_zero (s.LE *ᵥ y), ← LE_mulVec_emb c, ← mulVec_add, mem_W_iff]
    exact ⟨fun h => ⟨⟨h.1, by rw [h.2]; rfl⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩
  calc ∑ y, s.r d y
      = ∑ c : V (n'' + d), ∑ y, if s.IsSol y then ((s.cardW : ℝ) * s.count (n'' + d) y)⁻¹ else 0 := by
        simp [r, h, Finset.mul_sum, div_eq_mul_inv]
    _ = ∑ c : V (n'' + d), ∑ y, if s.LE *ᵥ y = s.rhs ∧ s.f (y + s.emb c) = 0 then
          ((s.cardW : ℝ) * s.count (n'' + d) y)⁻¹ else 0 :=
        Finset.sum_congr rfl fun c _ => by
          rw [← Equiv.sum_comp (Equiv.addRight (s.emb c))]
          simp only [Equiv.coe_addRight, sol, count_add_emb]
    _ = ∑ y, if s.LE *ᵥ y = s.rhs ∧ s.count (n'' + d) y ≠ 0 then (s.cardW : ℝ)⁻¹ else 0 := by
        refine Finset.sum_comm.trans (Finset.sum_congr rfl fun y _ => ?_)
        have e : (Finset.univ.filter fun c : V (n'' + d) => s.f (y + s.emb c) = 0).card = s.count (n'' + d) y := by
          rw [count, Nat.card_eq_fintype_card, Fintype.card_subtype]
        by_cases hy : s.LE *ᵥ y = s.rhs
        · by_cases h0 : s.count (n'' + d) y = 0
          · simp [h0]
          · simp [hy, h0, ← Finset.sum_filter, e]
        · simp [hy]
    _ = _ := by simp [← Finset.sum_filter, Fintype.card_subtype, div_eq_mul_inv]

theorem sum_r_le_one : ∑ y, s.r d y ≤ 1 := by
  by_cases h : s.FullRank
  · rw [sum_r h]
    refine div_le_one_of_le₀ (Nat.cast_le.2 ?_) (by positivity)
    exact Nat.card_le_card_of_injective _ (Subtype.impEmbedding _ _ fun _ h => h.1).injective
  · simp [r, h]

/-- The system with the columns `(l_t, v_t)` and the vectors `l₀`, `f₀`. -/
@[expose] def ofCols (c : Fin n → V n' × (Fin n'' → ZMod 4)) (l₀ : V n') (f₀ : Fin n'' → ZMod 4) : System n n' n'' :=
  ⟨.of fun k t => (c t).1 k, l₀, fun t => (c t).2, f₀⟩

end System

end QL.Four
