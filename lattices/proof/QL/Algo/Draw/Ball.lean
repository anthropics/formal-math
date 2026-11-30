/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Text.Alg.Value.Always
import QL.Prob.Distance.Rules
import QL.Comb.List.Basic
public import QL.Run.Texts.Draw
import QL.Comb.List.Split

/-! # A uniform integer point of a ball, drawn coordinate by coordinate by means of a table -/

public section

namespace QL.Draw

open Alg

/-! ## The table and the law -/

/-- The integer points `v` with `|v|² ≤ υ`. -/
@[expose] def ballPoints (l υ : ℕ) : Finset (Fin l → ℤ) :=
  (Fintype.piFinset fun _ => Finset.Icc (-υ : ℤ) υ).filter fun v => ∑ i, v i ^ 2 ≤ υ

/-- The numbers `#{v ∈ ℤ^l : |v|² ≤ υ}`, by recursion on `l`. -/
@[expose] def ballCount : ℕ → ℕ → ℕ
  | 0, _ => 1
  | l + 1, υ => ((window υ).map fun x => ballCount l (υ - x.natAbs ^ 2)).sum

/-- The law of the point if numbers below `a` are drawn with the law `U a`: the first coordinate `x` is chosen with a
weight that is the number of ways to go on. -/
@[expose] noncomputable def ballLaw (U : ℕ → PMF ℕ) : (l : ℕ) → ℕ → PMF (Fin l → ℤ)
  | 0, _ => PMF.pure Fin.elim0
  | l + 1, υ => (U (ballCount (l + 1) υ)).bind fun r =>
    (ballLaw U l (υ - (coordAt (ballCount l) υ r).natAbs ^ 2)).map (Fin.cons (coordAt (ballCount l) υ r))

theorem mem_window_iff {υ : ℕ} {x : ℤ} : x ∈ window υ ↔ x.natAbs ^ 2 ≤ υ := by
  rw [← Nat.le_sqrt', window, List.mem_map]
  exact ⟨fun ⟨i, hi, e⟩ => by rw [List.mem_range] at hi; omega,
    fun h => ⟨(x + υ.sqrt).toNat, List.mem_range.2 (by omega), by omega⟩⟩

theorem nodup_window (υ : ℕ) : (window υ).Nodup := List.nodup_range.map fun _ _ h => by simpa using h

/-- Each member is picked by as many numbers as its weight says. -/
theorem sum_pick {α M : Type} [AddCommMonoid M] (d : α) (f : α → M) (L : List (α × ℕ)) :
    ∑ r ∈ Finset.range (L.map Prod.snd).sum, f (pick d L r) = (L.map fun x => x.2 • f x.1).sum := by
  induction L with
  | nil => simp
  | cons x L ih =>
    rw [List.map_cons, List.sum_cons, Finset.sum_range_add, List.map_cons, List.sum_cons, ← ih,
      Finset.sum_congr rfl fun r hr => show _ = f x.1 by simp [pick, Finset.mem_range.1 hr]]
    simp [pick]

theorem ballCount_pos (l υ : ℕ) : 0 < ballCount l υ := by
  induction l generalizing υ with
  | zero => exact one_pos
  | succ l ih => exact (ih υ).trans_le (List.single_le_sum (by simp) _
      (List.mem_map.2 ⟨0, mem_window_iff.2 (by simp), by simp⟩))

instance (l υ : ℕ) : NeZero (ballCount l υ) := ⟨(ballCount_pos l υ).ne'⟩

theorem mem_ballPoints {l υ : ℕ} {v : Fin l → ℤ} : v ∈ ballPoints l υ ↔ ∑ i, v i ^ 2 ≤ υ := by
  rw [ballPoints, Finset.mem_filter, and_iff_right_iff_imp, Fintype.mem_piFinset]
  refine fun h i => Finset.mem_Icc.2 (abs_le.1 ?_)
  calc |v i| ≤ v i ^ 2 := by rw [← sq_abs]; exact Int.le_self_sq _
    _ ≤ ∑ i, v i ^ 2 := Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    _ ≤ υ := h

theorem zero_mem_ballPoints (l υ : ℕ) : 0 ∈ ballPoints l υ := mem_ballPoints.2 (by simp)

private theorem mem_ballPoints_succ {l υ : ℕ} (v : Fin (l + 1) → ℤ) : v ∈ ballPoints (l + 1) υ ↔
    (v 0).natAbs ^ 2 ≤ υ ∧ Fin.tail v ∈ ballPoints l (υ - (v 0).natAbs ^ 2) := by
  have tail_nonneg : 0 ≤ ∑ i, Fin.tail v i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have split : ∑ i, v i ^ 2 = ((v 0).natAbs ^ 2 : ℕ) + ∑ i, Fin.tail v i ^ 2 := by simp [Fin.sum_univ_succ, Fin.tail]
  rw [mem_ballPoints, mem_ballPoints]
  omega

private theorem ballLaw_apply (l υ : ℕ) (v : Fin l → ℤ) :
    ballLaw uniformBelow l υ v = if v ∈ ballPoints l υ then (ballCount l υ : ENNReal)⁻¹ else 0 := by
  induction l generalizing υ with
  | zero => simp [ballLaw, ballCount, mem_ballPoints, Subsingleton.elim v Fin.elim0]
  | succ l ih =>
    have first (x : ℤ) : ((ballLaw uniformBelow l (υ - x.natAbs ^ 2)).map (Fin.cons (α := fun _ => ℤ) x)) v =
        if x = v 0 then ballLaw uniformBelow l (υ - x.natAbs ^ 2) (Fin.tail v) else 0 := by
      rw [PMF.map_apply, tsum_eq_single (Fin.tail v) fun w hw => ?_]
      · have : v = Fin.cons (α := fun _ => ℤ) x (Fin.tail v) ↔ x = v 0 :=
          ⟨fun h => by rw [h]; simp, fun h => by simp [h]⟩
        simp only [this]
      · rw [ite_eq_right fun h => hw (by simp [h])]
    have weights := sum_pick 0 (fun x : ℤ => if x = v 0 then ballLaw uniformBelow l (υ - x.natAbs ^ 2) (Fin.tail v)
      else 0)
      ((window υ).map fun x => (x, ballCount l (υ - x.natAbs ^ 2)))
    rw [List.map_map, List.map_map, ← Fin.sum_univ_eq_sum_range,
      ← List.sum_toFinset (M := ENNReal) _ (nodup_window υ)] at weights
    rw [ballLaw, uniformBelow_eq, PMF.bind_map]
    simp only [PMF.bind_apply, tsum_fintype, PMF.uniformOfFintype_apply, Fintype.card_fin, Function.comp, first,
      ← Finset.mul_sum]
    refine (congrArg ((ballCount (l + 1) υ : ENNReal)⁻¹ * ·) weights).trans ?_
    simp only [Function.comp, smul_ite, smul_zero, Finset.sum_ite_eq', List.mem_toFinset, mem_window_iff, ih,
      mem_ballPoints_succ v, ite_and, nsmul_eq_mul]
    split_ifs <;> simp [ENNReal.mul_inv_cancel, (ballCount_pos _ _).ne']

/-- With uniform numbers the point is uniform. -/
theorem ballLaw_uniformBelow (l υ : ℕ) :
    ballLaw uniformBelow l υ = .uniformOfFinset (ballPoints l υ) ⟨0, zero_mem_ballPoints l υ⟩ :=
  PMF.eq_uniformOfFinset _ (fun _ h => (ballLaw_apply ..).trans (ite_eq_left h))
    fun _ h => (ballLaw_apply ..).trans (ite_eq_right h)

/-- The recursion gives the numbers of points. -/
private theorem ballCount_eq (l υ : ℕ) : ballCount l υ = (ballPoints l υ).card := by
  have weight := ballLaw_apply l υ 0
  rw [ballLaw_uniformBelow, ite_eq_left (zero_mem_ballPoints l υ)] at weight
  exact_mod_cast inv_injective (weight.symm.trans (PMF.uniformOfFinset_apply_of_mem _ (zero_mem_ballPoints l υ)))

/-- The errors of the `l` numbers add up. -/
theorem tv_ballLaw {U U' : ℕ → PMF ℕ} {ε : ℝ} (h : ∀ a, 1 ≤ a → (U a).totalVariation (U' a) ≤ ε) (l υ : ℕ) :
    (ballLaw U l υ).totalVariation (ballLaw U' l υ) ≤ l * ε := by
  induction l generalizing υ with
  | zero => simp [ballLaw]
  | succ l ih =>
    refine (PMF.tv_bind_bind_le (h _ (ballCount_pos ..)) fun r _ => (PMF.tv_map_le ..).trans (ih _)).trans_eq ?_
    push_cast
    ring

/-! ## Rules for the text, over any way `draw a` to draw a number below `a` -/

/-- The row `l` of the table. -/
private def countRow (W l : ℕ) : List ℕ := (List.range (W + 1)).map (ballCount l)

/-- The table: the rows `0, …, m`. -/
def ballCounts (m W : ℕ) : List (List ℕ) := (List.range (m + 1)).map (countRow W)

private theorem nextBallRow_countRow (W l : ℕ) : nextBallRow W (countRow W l) = countRow W (l + 1) := by
  refine List.map_congr_left fun υ hυ => congrArg _ (List.map_congr_left fun x _ => ?_)
  have : υ - x.natAbs ^ 2 < W + 1 := (Nat.sub_le ..).trans_lt (List.mem_range.1 hυ)
  simp [countRow, this]

private theorem counts_succ (m W : ℕ) :
    ballCounts m W ++ [nextBallRow W ((ballCounts m W).getD m [])] = ballCounts (m + 1) W := by
  simp [ballCounts, List.range_succ (n := m + 1), nextBallRow_countRow]

private theorem counts_zero (W : ℕ) : [List.replicate (W + 1) 1] = ballCounts 0 W :=
  congrArg (fun row => [row]) (List.ext_getElem (by simp [countRow]) (by simp [countRow, ballCount]))

private theorem tableEntry_counts {m W l υ : ℕ} (hl : l ≤ m) (hυ : υ ≤ W) :
    tableEntry (ballCounts m W) l υ = ballCount l υ := by
  simp [tableEntry, ballCounts, countRow, Nat.lt_succ_of_le hl, Nat.lt_succ_of_le hυ]

private theorem coordAt_counts {m W l υ : ℕ} (hl : l ≤ m) (hυ : υ ≤ W) (r : ℕ) :
    coordAt (tableEntry (ballCounts m W) l) υ r = coordAt (ballCount l) υ r := by
  simp only [coordAt, tableEntry_counts hl ((Nat.sub_le ..).trans hυ)]

section
variable {S : Interface} {draw : ℕ → Alg S ℕ} {L : Laws S} {U : ℕ → PMF ℕ} {ans : AllowedAnswers S} {m υ W : ℕ}

theorem always_ballTable : Always (ballTable m W : Alg S _) (ballCounts m W) := by
  refine .step_bind (.congr (.forEach (g := fun T l => T ++ [nextBallRow W (T.getD l [])])
    fun _ _ => .step_bind .pure) ?_)
  induction m with
  | zero => exact counts_zero W
  | succ m ih => rw [List.range_succ, List.foldl_append, ih, List.foldl_cons, List.foldl_nil, counts_succ]

/-- GUARD. The table, computed by recursion on `l`, holds the numbers `#{v ∈ ℤ^l : |v|² ≤ υ}`. -/
theorem sure_ballTable : (ballTable m W : Alg S _).Sure ans fun T =>
    ∀ l ≤ m, ∀ υ ≤ W, tableEntry T l υ = {v : Fin l → ℤ | ∑ i, v i ^ 2 ≤ υ}.ncard := fun T out l hl υ hυ => by
  rw [always_ballTable.sure ans T out, tableEntry_counts hl hυ, ballCount_eq, ← Set.ncard_coe_finset]
  exact congrArg _ (Set.ext fun _ => mem_ballPoints)

private theorem wp_steps (h : ∀ a, (draw a).Dist L (U a)) (g : List ℤ → ENNReal) {l : ℕ} (hl : l ≤ m) (hυ : υ ≤ W)
    (acc : List ℤ) :
    (forEach (List.range l).reverse (υ, acc) (ballStep draw (ballCounts m W))).wp (L.fn 0) 0 (fun s => g s.2) =
      𝔼⁻ v ← ballLaw U l υ, g (acc ++ List.ofFn v) := by
  induction l generalizing υ acc with
  | zero => rw [ballLaw, PMF.tsum_pure_mul]; simp [wp_forEach_nil (Laws.good _ 0)]
  | succ l ih =>
    have rest {x} acc := ih (υ := υ - x) (Nat.le_of_succ_le hl) ((Nat.sub_le ..).trans hυ) acc
    rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
      wp_forEach_cons (Laws.good _ 0), zero_add]
    refine (h _ _).trans ?_
    simp only [Bind.bind, Pure.pure, wp_bind, wp_step, wp_pure, rest, ballLaw, PMF.tsum_bind_mul, PMF.tsum_map_mul,
      List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, List.append_assoc, List.singleton_append,
      tableEntry_counts hl hυ, coordAt_counts (Nat.le_of_succ_le hl) hυ]

theorem dist_ballFrom (h : ∀ a, (draw a).Dist L (U a)) :
    (ballFrom draw (ballCounts m υ) m υ).Dist L (ballLaw U m υ) := fun f => by
  refine (wp_steps h (fun l => f fun i => l.getD i 0) le_rfl le_rfl _).trans
    (PMF.tsum_mul_congr fun v _ => congrArg f ?_)
  exact funext fun i => by simp

private theorem pick_mem {γ : Type} (d : γ) (L : List (γ × ℕ)) (r : ℕ) :
    pick d L r = d ∨ pick d L r ∈ L.map Prod.fst := by
  induction L generalizing r with
  | nil => exact .inl rfl
  | cons x L ih =>
    rw [pick]
    split_ifs
    exacts [.inr (by simp), (ih _).imp_right fun h => List.mem_cons_of_mem _ h]

private theorem coordAt_le (count : ℕ → ℕ) (υ r : ℕ) : (coordAt count υ r).natAbs ^ 2 ≤ υ := by
  rcases pick_mem 0 ((window υ).map fun x => (x, count (υ - x.natAbs ^ 2))) r with h | h
  · simp [coordAt, h]
  · exact mem_window_iff.1 (by simpa [coordAt] using h)

/-- After the coordinates in `u`: one number for each, and their squares add up with what is left to `υ`. -/
private def Reached (υ : ℕ) (u : List ℕ) (s : ℕ × List ℤ) : Prop :=
  s.2.length = u.length ∧ s.1 + (s.2.map fun x => x.natAbs ^ 2).sum = υ

private theorem sure_step {T l} {u : List ℕ} {s : ℕ × List ℤ} (h : Reached υ u s) :
    (ballStep draw T l s).Sure ans (Reached υ (u ++ [l])) := by
  rintro _ ⟨r, -, _, ⟨_, -, rfl⟩, rfl⟩
  have := coordAt_le (tableEntry T l) s.1 r
  have := h.2
  simp [Reached, h.1]
  omega

theorem sure_ballFrom {T} : (ballFrom draw T m υ).Sure ans (· ∈ ballPoints m υ) := by
  refine (Sure.forEach (Reached υ) ⟨rfl, by simp⟩ fun _ _ _ _ _ => sure_step).bind fun ⟨left, l⟩ ⟨len, sum⟩ => .pure ?_
  obtain rfl : l.length = m := by simpa using len
  have squares : ∑ i : Fin l.length, l.getD i 0 ^ 2 = ((l.map fun x => x.natAbs ^ 2).sum : ℕ) := by
    simp [← Fin.sum_univ_fun_getElem]
  rw [mem_ballPoints, squares]
  dsimp only at sum
  omega

end

/-! ## Time -/

variable {Γ : Ctx} {l υ r : Γ.ι → ℕ}

derive_poly window

private theorem ballCount_le {U : ℕ} (l υ : ℕ) (h : υ ≤ U) : ballCount l υ ≤ 2 ^ (l * (U + 2)) := by
  induction l generalizing υ with
  | zero => simp [ballCount]
  | succ l ih =>
    refine (List.sum_le_length_nsmul _ (2 ^ (l * (U + 2))) (List.forall_mem_map.2 fun x _ => ih _ (by omega))).trans ?_
    rw [add_mul, one_mul, pow_add, smul_eq_mul, List.length_map, window, List.length_map, List.length_range, mul_comm,
      pow_add 2 U]
    have := υ.sqrt_le_self
    have := U.lt_two_pow_self
    gcongr; omega

private theorem poly_nextBallRow {row : Γ.ι → List ℕ} (hυ : PolyU Γ υ) (h : Poly Γ row) :
    Poly Γ fun i => nextBallRow (υ i) (row i) := by poly [nextBallRow]

private theorem small_counts (hl : PolyU Γ l) (hυ : PolyU Γ υ) :
    Small Γ (fun _ => List (List ℕ)) fun i T => ∃ j ≤ l i, T = ballCounts j (υ i) := by
  refine (((Small.nat_le_two_pow (hl.bd.mul (hυ.bd.add (.const 2)))).list hυ.un_succ.bd).list hl.un_succ.bd).mono ?_
  rintro i _ ⟨j, hj, rfl⟩
  refine ⟨by simpa [ballCounts] using hj, List.forall_mem_map.2 fun k hk => ⟨by simp [countRow], ?_⟩⟩
  have : k ≤ l i := (Nat.le_of_lt_succ (List.mem_range.1 hk)).trans hj
  exact List.forall_mem_map.2 fun y hy => (ballCount_le k y (Nat.le_of_lt_succ (List.mem_range.1 hy))).trans (by gcongr)

private def pickStep (s : ℤ ⊕ ℕ) (x : ℤ × ℕ) : ℤ ⊕ ℕ :=
  s.elim .inl fun r => if r < x.2 then .inl x.1 else .inr (r - x.2)

private theorem pick_eq (L : List (ℤ × ℕ)) (r : ℕ) : (L.foldl pickStep (.inr r)).elim id (fun _ => 0) = pick 0 L r := by
  have e (a) (L : List (ℤ × ℕ)) : L.foldl pickStep (.inl a) = .inl a := by induction L <;> simp [pickStep, *]
  induction L generalizing r with
  | nil => rfl
  | cons x L ih => rw [pick, List.foldl_cons, pickStep, Sum.elim_inr]; split_ifs <;> simp [e, ih]

private theorem poly_pick {L : Γ.ι → List (ℤ × ℕ)} (hL : Poly Γ L) (hr : Poly Γ r) :
    Poly Γ fun i => pick 0 (L i) (r i) := by
  have h : Poly Γ fun i => (L i).foldl pickStep (.inr (r i)) :=
    .foldl_inv (fun i _ s => Sum.elim (· ∈ (L i).map Prod.fst) (· ≤ r i) s) hL (by poly) (fun _ => le_rfl) ?_
      (((Small.mem (by poly)).sum (.nat_le hr)).mono fun _ _ ⟨_, _, h⟩ => h) (by poly [pickStep])
  · exact Poly.congr (by poly) fun i => pick_eq ..
  · rintro i u y v (a | a) e h
    · exact h
    · rw [pickStep, Sum.elim_inr]
      split_ifs
      exacts [by simp [e], (Nat.sub_le ..).trans h]

private theorem poly_coordAt {T : Γ.ι → List (List ℕ)} (hT : Poly Γ T) (hl : Poly Γ l) (hυ : PolyU Γ υ)
    (hr : Poly Γ r) : Poly Γ fun i => coordAt (tableEntry (T i) (l i)) (υ i) (r i) := by
  poly [poly_pick, coordAt, tableEntry]

variable {pace : Pace} {S : Γ.ι → Interface} [∀ i, InterfaceCode (S i)] {ans : ∀ i, AllowedAnswers (S i)}

theorem feas_ballTable (hl : PolyU Γ l) (hυ : PolyU Γ υ) : Feas Γ ans fun i => ballTable (l i) (υ i) := by
  refine .bind (.step _ (by poly)) (.forEach (fun p u T => T = ballCounts u.length (υ p.1)) (fun p => ?_) ?_
    ((small_counts hl hυ).weaken.mono ?_) (by poly) (by poly)
    (.bind (by poly [poly_nextBallRow]) (.pure (by poly))))
  · rw [out_step.1 p.2.2]
    exact counts_zero _
  · rintro p u j v _ e rfl
    obtain rfl : u.length = j := (List.range_eq_append_cons e).1.symm
    exact .step_bind (.pure (by rw [counts_succ, List.length_append, List.length_singleton]))
  · rintro p _ ⟨u, v, e, rfl⟩
    exact ⟨_, by simpa using (congrArg List.length e).ge.trans' (by simp), rfl⟩

variable {draw : ∀ i, ℕ → Alg (S i) ℕ} (h : Feas (Γ.all fun _ => ℕ) (fun p => ans p.1) fun p => draw p.1 p.2.1)
include h

theorem feas_ballFrom {T : Γ.ι → List (List ℕ)} (hT : Poly Γ T) (hl : PolyU Γ l) (hυ : PolyU Γ υ) :
    Feas Γ ans fun i => ballFrom (draw i) (T i) (l i) (υ i) := by
  have bound := hυ.toPoly
  refine .bind (.forEach (fun i => Reached (υ i)) (fun _ => ⟨rfl, by simp⟩) (fun _ _ _ _ _ _ => sure_step)
    (((Small.nat_le bound).prod ((Small.natAbs_le bound).list hl.bd)).mono ?_) (by poly) (by poly) ?_) (.pure (by poly))
  · rintro i ⟨left, xs⟩ ⟨u, v, e, len, sum⟩
    have := congrArg List.length e
    refine ⟨by dsimp only at *; omega, by simp at *; omega, fun x hx => ?_⟩
    have := List.single_le_sum (by simp) _ (List.mem_map_of_mem (f := fun x : ℤ => x.natAbs ^ 2) hx)
    have := Nat.le_self_pow two_ne_zero x.natAbs
    dsimp only at *
    omega
  let Δ := Γ.ext (fun _ => ℕ × ℕ × List ℤ)
    fun i q => ∃ u v, (List.range (l i)).reverse = u ++ q.1 :: v ∧ Reached (υ i) u q.2
  have left : PolyU Δ fun p => p.2.1.2.1 := .of_le (by poly) hυ.weaken fun ⟨_, _, _, _, _, h⟩ => Nat.le.intro h.2
  have number : Feas Δ (fun p => ans p.1) fun p => draw p.1 (tableEntry (T p.1) (p.2.1.1 + 1) p.2.1.2.1) :=
    h.le (Ctx.Le.refl.ext.cut (by poly [tableEntry]) fun _ => trivial)
  poly [poly_coordAt, ballStep, tableEntry]

end QL.Draw
