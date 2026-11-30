/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Routines.Basic
public import QL.Run.Texts.Course
import QL.LinAlg.Integer.Content

/-! # The extended Euclidean algorithm for several integers -/

public section

namespace QL

variable {m : ℕ} {z : Fin m → ℤ}

/-! ## Two numbers -/

namespace Remainder

variable {p q : Remainder × Remainder} {M : ℕ}

/-- The result from the state `p` on. -/
private def last (p : Remainder × Remainder) : Remainder := p.1.1.xgcdAux p.1.2.1 p.1.2.2 p.2.1 p.2.2.1 p.2.2.2

private theorem last_eq (p : Remainder × Remainder) : last p = (divide p).elim last id := by
  unfold divide
  split_ifs with zero
  · simp [last, zero]
  · simp [last, Nat.xgcdAux_rec (Nat.pos_of_ne_zero zero)]

/-- Consecutive coefficients `c`, `c'` have opposite signs, so that `|c| r' + |c'| r` does not change. -/
private structure Alternate (M r r' : ℕ) (c c' : ℤ) : Prop where
  sign : c * c' ≤ 0
  sum : |c| * r' + |c'| * r ≤ M
  left : |c| ≤ M
  right : |c'| ≤ M

private theorem Alternate.divide {r r' : ℕ} {c c' : ℤ} (h : Alternate M r r' c c') (ne : r ≠ 0) :
    Alternate M (r' % r) r (c' - (r' / r : ℕ) • c) c := by
  have division : (r' : ℤ) = (r' / r : ℕ) * r + (r' % r : ℕ) := mod_cast (Nat.div_add_mod' r' r).symm
  have sum := h.sum
  rw [nsmul_eq_mul]
  generalize r' / r = k at *
  have triangle : |c' - k * c| ≤ |c'| + k * |c| := (abs_sub ..).trans_eq (by rw [abs_mul, Nat.abs_cast])
  have same : |c' - k * c| * r + |c| * (r' % r : ℕ) ≤ M := by
    rw [division] at sum
    nlinarith [Int.natCast_nonneg r]
  refine ⟨by nlinarith [h.sign, mul_self_nonneg c, Int.natCast_nonneg k], same, le_trans ?_ same, h.left⟩
  exact (le_mul_of_one_le_right (abs_nonneg _) (by omega)).trans (le_add_of_nonneg_right (by positivity))

/-- All numbers of the state are at most `M`. -/
private structure Bounded (M : ℕ) (p : Remainder × Remainder) : Prop where
  left : p.1.1 ≤ M
  right : p.2.1 ≤ M
  first : Alternate M p.1.1 p.2.1 p.1.2.1 p.2.2.1
  second : Alternate M p.1.1 p.2.1 p.1.2.2 p.2.2.2

private theorem bounded_start (a : ℤ) (g : ℕ) : Bounded (a.natAbs + g + 1) ((a.natAbs, a.sign, 0), (g, 0, 1)) := by
  have sign : |a.sign| ≤ 1 := by rcases a.sign_trichotomy with e | e | e <;> simp [e]
  refine ⟨by simp only; omega, by simp only; omega, ⟨by simp, ?_, ?_, by positivity⟩, by simp, ?_, by positivity, ?_⟩
  all_goals simp only [abs_zero, abs_one]; push_cast; nlinarith [abs_nonneg a, Int.natCast_nonneg g]

/-- The digits of the remainders, and one for a first round that only exchanges them. -/
private def digits (p : Remainder × Remainder) : ℕ := p.1.1.size + p.2.1.size + if p.2.1 < p.1.1 then 1 else 0

private theorem Bounded.divide (h : Bounded M p) (next : divide p = .inl q) : Bounded M q ∧ digits q < digits p := by
  unfold Remainder.divide at next
  split_ifs at next with zero
  cases next
  exact ⟨⟨(Nat.mod_le ..).trans h.right, h.left, h.first.divide zero, h.second.divide zero⟩,
    Nat.euclid_measure_lt zero _⟩

end Remainder

/-! ## Several integers -/

/-- The output of `Alg.gcdWith`. -/
@[expose] def gcdStep (a : ℤ) (r : ℕ × List ℤ) : ℕ × List ℤ := (a.gcd r.1, a.gcdA r.1 :: r.2.map (a.gcdB r.1 * ·))

private theorem last_start (a : ℤ) (g : ℕ) :
    Remainder.last ((a.natAbs, a.sign, 0), (g, 0, 1)) = (a.gcd g, a.gcdA g, a.gcdB g) := by
  rw [Remainder.last, Nat.xgcdAux_eq]
  rcases a with (_ | a) | a <;> simp [Int.gcdA, Int.gcdB, Int.gcd, Int.sign, Int.natAbs]

/-- Coefficients `u` with `∑ u_j z_j = gcd(z)`. -/
@[expose] def gcdCoef (z : Fin m → ℤ) (j : Fin m) : ℤ := ((List.ofFn z).foldr gcdStep (0, [])).2.getD j 0

private theorem fst_foldr (z : Fin m → ℤ) : ((List.ofFn z).foldr gcdStep (0, [])).1 = content z := by
  induction m with
  | zero => rfl
  | succ m ih => simp [gcdStep, ih, content_eq_foldr, Int.gcd]

private theorem gcdCoef_succ (z : Fin (m + 1) → ℤ) : gcdCoef z = Fin.cons ((z 0).gcdA (content (Fin.tail z)))
    ((z 0).gcdB (content (Fin.tail z)) • gcdCoef (Fin.tail z)) := by
  ext j
  rw [gcdCoef, List.ofFn_succ, List.foldr_cons, gcdStep, fst_foldr]
  induction j using Fin.cases with
  | zero => rfl
  | succ j =>
    have scaled (c : ℤ) (o : Option ℤ) : (o.map (c * ·)).getD 0 = c * o.getD 0 := by cases o <;> simp
    simp [gcdCoef, List.getD, scaled, Fin.tail_def]

theorem gcdCoef_dotProduct (z : Fin m → ℤ) : gcdCoef z ⬝ᵥ z = content z := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have gcd : (content z : ℤ) = (z 0).gcd (content (Fin.tail z)) := by simp [content_eq_foldr, Int.gcd, Fin.tail]
    rw [gcdCoef_succ, gcd, Int.gcd_eq_gcd_ab, ← ih]
    simp [dotProduct, Fin.sum_univ_succ, Finset.sum_mul, Fin.tail, mul_comm, mul_assoc]

private theorem natAbs_gcdA_gcdB (a b : ℤ) :
    (a.gcdA b).natAbs ≤ max b.natAbs 1 ∧ (a.gcdB b).natAbs ≤ max a.natAbs 1 := by
  have unsigned := Nat.natAbs_gcdA_gcdB a.natAbs b.natAbs
  constructor
  · cases a <;> simpa [Int.gcdA] using unsigned.1
  · cases b <;> simpa [Int.gcdB] using unsigned.2

/-- The numbers stay small. -/
private theorem foldr_le {l : List ℤ} {A : ℕ} (hA : 1 ≤ A) (h : ∀ a ∈ l, a.natAbs ≤ A) :
    (l.foldr gcdStep (0, [])).1 ≤ A ∧ (l.foldr gcdStep (0, [])).2.length = l.length ∧
      ∀ u ∈ (l.foldr gcdStep (0, [])).2, u.natAbs ≤ A ^ l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨ha, hl⟩ := List.forall_mem_cons.1 h
    obtain ⟨gcd_le, length_eq, entry_le⟩ := ih hl
    rw [List.foldr_cons]
    generalize l.foldr gcdStep (0, []) = r at *
    obtain ⟨first, second⟩ := natAbs_gcdA_gcdB a r.1
    refine ⟨?_, by simp [gcdStep, length_eq], List.forall_mem_cons.2 ⟨?_, List.forall_mem_map.2 fun u hu => ?_⟩⟩
    · obtain rfl | ne := eq_or_ne a 0
      · simpa [gcdStep] using gcd_le
      · exact (Nat.gcd_le_left _ (Int.natAbs_pos.2 ne)).trans ha
    · exact (first.trans (max_le gcd_le hA)).trans (Nat.le_self_pow l.length.succ_ne_zero A)
    · rw [Int.natAbs_mul, List.length_cons, pow_succ']
      exact Nat.mul_le_mul (second.trans (max_le ha hA)) (entry_le u hu)

private theorem abides_gcdWith {S : Interface} {ans : AllowedAnswers S} {ok} {line : List ℕ} (a : ℤ) (r : ℕ × List ℤ) :
    (Alg.gcdWith line a r).Abides ans ok (· = gcdStep a r) := by
  refine (Alg.Abides.loop (P := (· = (a.gcd r.1, a.gcdA r.1, a.gcdB r.1))) (Remainder.last · = _) (last_start a r.1)
    fun p same => .step ?_).bind ?_
  · rw [← same, Remainder.last_eq]
    cases Remainder.divide p <;> rfl
  · rintro _ rfl
    exact .step rfl

theorem Alg.abides_euclid {S : Interface} {ans : AllowedAnswers S} {ok} {line : List ℕ} :
    (Alg.euclid line z).Abides ans ok (· = gcdCoef z) := by
  refine (Alg.Abides.forEach (fun done r => r = done.reverse.foldr gcdStep (0, [])) rfl ?_).bind ?_
  · rintro done x _ _ - rfl
    exact (abides_gcdWith ..).imp fun _ same => by simpa using same
  · rintro _ rfl
    exact .pure (by rw [List.reverse_reverse]; rfl)

variable {Γ : Ctx} {m k : Γ.ι → ℕ} {z : ∀ i, Fin (m i) → ℤ} {S : Γ.ι → Interface} [∀ i, InterfaceCode (S i)]
  {ans : ∀ i, AllowedAnswers (S i)} {ok : ∀ i, (S i).Query → Prop} {w : ∀ i, (S i).Query → ℕ}

private theorem small_gcdSteps (hz : Poly Γ z) : Small Γ (fun _ => ℕ × List ℤ) fun i r =>
    ∃ v, v <:+ List.ofFn (z i) ∧ r = v.foldr gcdStep (0, []) := by
  have hm := hz.enum_of_fun
  have hl := hz.ofFn_fun
  have hA : Poly Γ fun i => 2 ^ leafCount (List.ofFn (z i)) := (Poly.const 2).nat_pow hl.un_leafCount
  refine ((Small.nat_le hA).prod ((Small.natAbs_le (hA.nat_pow hm.un)).list hm.un.bd)).mono ?_
  rintro i _ ⟨v, suffix, rfl⟩
  have short : v.length ≤ m i := by simpa using suffix.length_le
  obtain ⟨gcd_le, length_eq, entry_le⟩ := foldr_le (l := v) Nat.one_le_two_pow fun a ha =>
    natAbs_le_of_leafCount (leafCount_le_of_mem (suffix.subset ha))
  exact ⟨gcd_le, length_eq.trans_le short, fun x hx =>
    (entry_le x hx).trans (Nat.pow_le_pow_right Nat.one_le_two_pow short)⟩

private theorem poly_divide {p : Γ.ι → Remainder × Remainder} (hp : Poly Γ p) :
    Poly Γ fun i => Remainder.divide (p i) := by
  refine .ite' (by poly) (by poly) (.inl ((hp.snd.fst.nat_div hp.fst.fst).let_ (f := fun i (k : ℕ) =>
    ((((p i).2.1 % (p i).1.1, (p i).2.2.1 - k * (p i).1.2.1, (p i).2.2.2 - k * (p i).1.2.2), (p i).1))) (by poly)
    |>.congr fun i => by simp [Prod.ext_iff]))

private theorem course_gcdWith {line : List ℕ} {a : Γ.ι → ℤ} {r : Γ.ι → ℕ × List ℤ} (ha : Poly Γ a) (hr : Poly Γ r) :
    Course Γ ans ok w (fun i => .gcdWith line (a i) (r i)) (fun i => gcdStep (a i) (r i)) fun _ => 0 := by
  have bound : Poly Γ fun i => (a i).natAbs + (r i).1 + 1 := by poly
  have number := Small.nat_le bound
  have coefficient := Small.int_abs_le bound.int_natCast
  have remainder := number.prod (coefficient.prod coefficient)
  have rounds : PBd Γ fun i => (a i).natAbs.size + (r i).1.size + 1 := by poly
  have divisions := Course.loop (ans := ans) (ok := ok) (w := w) (c := fun _ => 0)
    (body := fun _ p => .step (line ++ [1]) (Remainder.divide p))
    (a := fun i => (((a i).natAbs, (a i).sign, 0), ((r i).1, 0, 1)))
    (fun _ => Remainder.last) (fun i => Remainder.Bounded ((a i).natAbs + (r i).1 + 1)) (fun _ => Remainder.digits)
    (by poly) ((remainder.prod remainder).mono fun _ _ h =>
      ⟨⟨h.left, h.first.left, h.second.left⟩, h.right, h.first.right, h.second.right⟩)
    (rounds.of_le fun _ => Nat.add_le_add_left (by split <;> simp) _) (fun _ => Remainder.bounded_start ..)
    (fun _ _ _ h => h.divide) (fun _ p _ => Remainder.last_eq p) (.step (poly_divide .var))
  refine (divisions.congr fun i => last_start ..).first fun found => .step ?_
  have coefficients := found.snd
  poly [gcdStep]

theorem course_euclid {line : List ℕ} {a : ∀ i, Fin (k i) → ℤ} (ha : Poly Γ a) :
    Course Γ ans ok w (fun i => .euclid line (a i)) (fun i => gcdCoef (a i)) fun _ => 0 := by
  have hk := ha.enum_of_fun
  have small : Small Γ (fun _ => ℕ × List ℤ) fun i r =>
      ∃ u, u <+: (List.ofFn (a i)).reverse ∧ r = u.foldl (fun r x => gcdStep x r) (0, []) :=
    (small_gcdSteps ha).mono fun i r ⟨u, hu, e⟩ =>
      ⟨u.reverse, by simpa using List.reverse_suffix.2 hu, by rw [e, List.foldr_reverse]⟩
  have read {Δ : Ctx} {k : Δ.ι → ℕ} {r : Δ.ι → ℕ × List ℤ} (hk : PolyU Δ k) (hr : Poly Δ r) :
      Poly Δ fun p (i : Fin (k p)) => (r p).2.getD i 0 := by poly
  refine (Course.forEach (by poly) (.mk (.const 0) .nil) small (course_gcdWith (by poly) (by poly))).first fun hr => ?_
  simp only [List.foldl_reverse] at hr ⊢
  exact .pure (read hk.un.weaken hr)

end QL
