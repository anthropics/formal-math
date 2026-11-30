/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Algo.Field.Order.Idems
public import QL.Algo.Field.Order.Reduce
import QL.LinAlg.Matrix.Denominator
import QL.Num.Logs.Basic
import QL.Data.Algebra.Table
public import QL.Data.Arith.Primes
import QL.Poly.Tactic.Reuse.Keep
import QL.LinAlg.Matrix.Dot
import QL.LinAlg.Det.Entries
public import QL.Num.Prime.Count

/-! # Computing the minimal prime ideals of a reduced order

For a primitive idempotent `e` modulo `p`, the short vectors of the ideal `(p ^ T, (1 - e) ^ T)` lie in the minimal
prime ideal below it (compare LS19, Proposition 8.5). -/

public section

namespace QL.LS

open Matrix Module

/-! ## The primitive idempotents of `A ⊗ ℚ` for a reduced order `A`

They are multiplied by the discriminant `D`, so that they lie in `A`. -/

section Math

variable {A : Type} [CommRing A] {n : ℕ}

/-- `η = D e` for a primitive idempotent `e` of `A ⊗ ℚ`; the annihilator of `η` is a minimal prime ideal. -/
structure IsAtom (D : ℤ) (η : A) : Prop where
  sq : η * η = D * η
  prime : (Ideal.torsionOf A A η).IsPrime

/-- A bound for the coordinates of the atoms. -/
@[expose] def atomBd (t : Tab n n) : ℕ := (n + 1) ^ (n + 2) * height t ^ (2 * n + 1)

variable (b : Basis (Fin n) ℤ A)

include b in
theorem intCast_notMem {N : ℤ} (hN : N ≠ 0) {P : Ideal A} (hP : P ∈ minimalPrimes A) : (N : A) ∉ P := fun mem =>
  notMem_nonZeroDivisors_of_mem_mem_minimalPrimes mem hP
    (mem_nonZeroDivisors_iff_left.2 fun _ => eq_zero_of_intCast_mul b hN)

private theorem eq_zero_of_mem [IsReduced A] {x : A} (h : ∀ P ∈ minimalPrimes A, x ∈ P) : x = 0 :=
  IsNilpotent.eq_zero (mem_nilradical.1 ((Ideal.sInf_minimalPrimes (I := ⊥)).le (Submodule.mem_sInf.2 h)))

/-- An element that is `D` modulo the minimal prime ideal `P` and lies in all the others. -/
private theorem exists_component [IsReduced A] (finite : (minimalPrimes A).Finite) {P : Ideal A}
    (hP : P ∈ minimalPrimes A) : ∃ η : A, η - disc (tab b) ∈ P ∧ ∀ Q ∈ minimalPrimes A, Q ≠ P → η ∈ Q := by
  obtain ⟨x, others, notMem⟩ := SetLike.not_le_iff_exists.1 fun le : (finite.toFinset.erase P).inf id ≤ P => by
    obtain ⟨Q, hQ, le⟩ := hP.1.1.inf_le'.1 le
    rw [Finset.mem_erase, finite.mem_toFinset] at hQ
    exact hQ.1 (le.antisymm (hP.2 hQ.2.1 le))
  obtain ⟨N, w, hN, hw⟩ := exists_quasi b x
  obtain ⟨η, hη⟩ := dvd_disc_mul fun k => dvd_trace_of_sq b hN (a := x * w) (by linear_combination w * hw) (b k)
  have cancel {Q} (hQ : Q ∈ minimalPrimes A) {y : A} (h : N * y ∈ Q) : y ∈ Q :=
    (hQ.1.1.mem_or_mem h).resolve_left (intCast_notMem b hN hQ)
  refine ⟨η, cancel hP ((hP.1.1.mem_or_mem_of_mul_eq_zero ?_).resolve_left notMem), fun Q hQ ne => cancel hQ ?_⟩
  · linear_combination disc (tab b) * hw - x * hη
  · have le : (finite.toFinset.erase P).inf id ≤ Q := Finset.inf_le (f := id) (by simp [hQ, ne])
    exact hη ▸ Q.mul_mem_left _ (Q.mul_mem_right _ (le others))

private theorem IsAtom.mul_eq {D : ℤ} {η ζ : A} (h : IsAtom D η) (hζ : ζ * ζ = D * ζ) (ne : ζ * η ≠ 0) :
    ζ * η = D * η := by
  have := h.prime.mem_or_mem (x := ζ) (y := ζ - D) (by
    rw [Ideal.mem_torsionOf_iff, smul_eq_mul]; linear_combination η * hζ)
  simp only [Ideal.mem_torsionOf_iff, smul_eq_mul] at this
  linear_combination this.resolve_left ne

/-- The atoms have the sum `D`, and their annihilators are the minimal prime ideals. -/
theorem exists_atoms [IsReduced A] :
    ∃ s : Finset A, (∀ η, η ∈ s ↔ IsAtom (disc (tab b)) η) ∧ ∑ η ∈ s, η = disc (tab b) ∧
    ∀ P, P ∈ minimalPrimes A ↔ ∃ η ∈ s, Ideal.torsionOf A A η = P := by
  classical
  have hD : disc (tab b) ≠ 0 := disc_ne_zero
  have := Module.Finite.of_basis b
  have : IsNoetherianRing A := .of_finite ℤ A
  have finite := minimalPrimes.finite_of_isNoetherianRing A
  choose! part near others using fun P => exists_component b finite (P := P)
  have ann (P) (hP : P ∈ minimalPrimes A) : Ideal.torsionOf A A (part P) = P := Ideal.ext fun y => by
    rw [Ideal.mem_torsionOf_iff, smul_eq_mul]
    refine ⟨fun h => (hP.1.1.mem_or_mem ?_).resolve_left (intCast_notMem b hD hP), fun hy => ?_⟩
    · convert P.mul_mem_left (-y) (near P hP) using 1
      linear_combination h
    · exact eq_zero_of_mem fun Q hQ =>
        if same : Q = P then same ▸ Q.mul_mem_right _ (same ▸ hy) else Q.mul_mem_left _ (others P hP Q hQ same)
  have atom (P) (hP : P ∈ minimalPrimes A) : IsAtom (disc (tab b)) (part P) :=
    ⟨sub_eq_zero.1 ((sub_mul ..).symm.trans ((ann P hP).ge (near P hP))), (ann P hP).symm ▸ hP.1.1⟩
  have sum : ∑ P ∈ finite.toFinset, part P = disc (tab b) := sub_eq_zero.1 (eq_zero_of_mem fun Q hQ => by
    rw [← Finset.add_sum_erase _ _ (finite.mem_toFinset.2 hQ), add_sub_right_comm]
    refine Q.add_mem (near Q hQ) (Q.sum_mem fun P hP => ?_)
    exact others P (by simpa using Finset.mem_of_mem_erase hP) Q hQ (Finset.ne_of_mem_erase hP).symm)
  have inj : Set.InjOn part finite.toFinset := fun P hP Q hQ same => by
    rw [← ann P (by simpa using hP), same, ann Q (by simpa using hQ)]
  refine ⟨finite.toFinset.image part, fun η => ?_, (Finset.sum_image inj).trans sum, fun P => ?_⟩
  all_goals simp only [Finset.mem_image, finite.mem_toFinset, exists_exists_and_eq_and]
  swap
  · exact ⟨fun hP => ⟨P, hP, ann P hP⟩, fun ⟨Q, hQ, same⟩ => same ▸ (ann Q hQ).symm ▸ hQ⟩
  refine ⟨fun ⟨P, hP, same⟩ => same ▸ atom P hP, fun hη => ?_⟩
  obtain ⟨P, hP, ne⟩ : ∃ P ∈ finite.toFinset, part P * η ≠ 0 := by
    by_contra! h
    have zero : η = 0 := eq_zero_of_intCast_mul b hD (by rw [← sum, Finset.sum_mul, Finset.sum_eq_zero h])
    exact hη.prime.ne_top (by simp [zero])
  rw [finite.mem_toFinset] at hP
  have h1 := hη.mul_eq (atom P hP).sq ne
  have h2 := (atom P hP).mul_eq hη.sq (by rwa [mul_comm])
  exact ⟨P, hP, sub_eq_zero.1 (eq_zero_of_intCast_mul b hD (by linear_combination h1 - h2))⟩

variable {b}

private theorem abs_traceMat_le (t : Tab n n) (i j) : |traceMat t i j| ≤ (height t : ℤ) ^ 2 := by
  have h2 : ∑ k, ∑ l, |t i k l| ≤ height t := by simpa using Int.ofNat_le.2 (sum_lt_height t i).le
  calc |traceMat t i j| = |∑ k, ∑ l, t i k l * t j l k| := by simp [traceMat, Matrix.trace, Matrix.mul_apply]
    _ ≤ ∑ k, ∑ l, |t i k l| * height t := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => ?_)
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (abs_le_height t j l k).le (abs_nonneg _)
    _ ≤ _ := by
        simp only [← Finset.sum_mul, sq]
        exact mul_le_mul_of_nonneg_right h2 (by positivity)

/-- The coordinates solve the system of the trace form. -/
private theorem abs_le_atomBd_mul [IsReduced A] {x : Vec n} {s : ℕ}
    (h : ∀ ψ : A →+* ℂ, ‖ψ (el b x)‖ ≤ (|disc (tab b)| * s : ℤ)) (i) : |x i| ≤ atomBd (tab b) * s := by
  have one_le : (1 : ℤ) ≤ height (tab b) := mod_cast Nat.le_add_left ..
  have traces (k) := (traceMat_mulVec (b := b) k).symm ▸ abs_trace_mul_le h k
  have cofactors := abs_adjugate_le_pow (one_le_pow₀ one_le) (abs_traceMat_le (tab b)) i
  have cramer : disc (tab b) * x i = ((traceMat (tab b)).adjugate *ᵥ traceMat (tab b) *ᵥ x) i := by
    simp [mulVec_mulVec, adjugate_mul, disc]
  refine le_of_mul_le_mul_left ?_ (abs_pos.2 (disc_ne_zero (b := b)))
  calc _ ≤ _ := (abs_mul ..).ge.trans ((congrArg _ cramer).trans_le (abs_dotProduct_le_card_mul cofactors traces))
    _ = |disc (tab b)| * ((n : ℤ) ^ (n + 2) * height (tab b) ^ (2 * n + 1) * s) := by rw [Fintype.card_fin]; ring
    _ ≤ _ := by
        push_cast [atomBd]
        gcongr
        omega

theorem IsAtom.abs_le [IsReduced A] {x : Vec n} (h : IsAtom (disc (tab b)) (el b x)) (i) : |x i| ≤ atomBd (tab b) := by
  simpa using abs_le_atomBd_mul (s := 1) (by simpa using norm_map_le_of_sq h.sq) i

private theorem coprime_cast {p : ℕ} {D : ℤ} (hp : p.Prime) (hD : ¬(p : ℤ) ∣ D) : IsCoprime (p : A) (D : A) := by
  simpa using ((Nat.prime_iff_prime_int.1 hp).irreducible.coprime_iff_not_dvd.2 hD).map (Int.castRingHom A)

/-- An atom `η = p η₁` would have `η = p u η`, and so be divisible by all powers of `p`. -/
theorem IsAtom.not_dvd {η : A} (h : IsAtom (disc (tab b)) η) {p : ℕ} (hp : p.Prime) (hD : ¬(p : ℤ) ∣ disc (tab b)) :
    ¬(p : A) ∣ η := by
  rintro ⟨η₁, e⟩
  obtain ⟨a, c, bezout⟩ := coprime_cast (A := A) hp hD
  have fixed : p * (a + c * η₁) * η = η := by linear_combination η * bezout + c * h.sq - c * η * e
  obtain ⟨x, rfl⟩ := (el b).surjective η
  have power (j : ℕ) : (((p : ℤ) ^ j : ℤ) : A) ∣ el b x := by
    rw [← Function.iterate_fixed (f := (p * (a + c * η₁) * ·)) fixed j, mul_left_iterate]
    simp [mul_pow, mul_assoc]
  have zero : x = 0 := funext fun i => Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (dvd_el_iff.1 (power (x i).natAbs) i)
    (by simpa [Int.natAbs_pow] using Nat.lt_pow_self hp.one_lt)
  exact h.prime.ne_top (by simp [zero])

end Math

/-! ## The ideal `(p ^ T, (1 - e) ^ T)` of a primitive idempotent `e` modulo `p` and the atom that belongs to it -/

section Ideal

variable {A : Type} [CommRing A] {n : ℕ} {b : Basis (Fin n) ℤ A} {p T : ℕ} {e η : A}

local notation "[" e "]ₚ" => Ideal.Quotient.mk (Ideal.span {(p : A)}) e

/-- Modulo `p`, the atom divided by `D` is an idempotent, so it acts on `e` as zero or one. -/
private theorem dvd_or_dvd {D : ℤ} (hp : p.Prime) (hD : ¬(p : ℤ) ∣ D) (he : IsPrimIdem [e]ₚ) (hη : IsAtom D η) :
    (p : A) ∣ e * η ∨ (p : A) ∣ e * η - D * e := by
  obtain ⟨a, c, bezout⟩ := coprime_cast (A := A) hp hD
  have idem : (p : A) ∣ c * η * (c * η) - c * η :=
    ⟨-(a * c * η), by linear_combination c * c * hη.sq + c * η * bezout⟩
  rcases (mul_comm [c * η]ₚ _ ▸ he.prim [c * η]ₚ (mk_eq.2 idem)).imp mk_eq_zero.1 mk_eq.1 with ⟨k, hk⟩ | ⟨k, hk⟩
  · exact .inl ⟨a * e * η + D * k, by linear_combination D * hk - e * η * bezout⟩
  · exact .inr ⟨a * e * η + D * k, by linear_combination D * hk - e * η * bezout⟩

/-- The annihilator of the atom lies in the ideal. -/
theorem mem_span_of_ann (hp : p.Prime) (hD : ¬(p : ℤ) ∣ disc (tab b)) (h : (p : A) ∣ e * η - disc (tab b) * e)
    {x : A} (hx : η * x = 0) : x ∈ Ideal.span {(p : A) ^ T, (1 - e) ^ T} := by
  generalize disc (tab b) = D at *
  set I := Ideal.span {(p : A) ^ T, (1 - e) ^ T}
  have p_mem : (p : A) ^ T ∈ I := Ideal.subset_span (by simp)
  have e_mem : (1 - e) ^ T ∈ I := Ideal.subset_span (by simp)
  have compl_mem : (D - η) ^ (T + T) ∈ I := by
    obtain ⟨k, hk⟩ := h
    have compl_eq : D - η = (p : A) * -k + (1 - e) * (D - η) := by linear_combination -hk
    rw [compl_eq]
    refine Ideal.add_pow_mem_of_pow_mem_of_le _ (m := T) (n := T) ?_ ?_ (by omega) <;> rw [mul_pow]
    exacts [I.mul_mem_right _ p_mem, I.mul_mem_right _ e_mem]
  have compl_acts (j : ℕ) : (D - η) ^ j * x = (D : A) ^ j * x := by
    induction j with
    | zero => simp
    | succ j ih => linear_combination (D - η) * ih - (D : A) ^ j * hx
  obtain ⟨a, c, bezout⟩ := (coprime_cast (A := A) hp hD).pow (m := T) (n := T + T)
  have x_eq : x = a * x * (p : A) ^ T + c * x * (D - η) ^ (T + T) := by
    linear_combination -x * bezout - c * compl_acts (T + T)
  rw [x_eq]
  exact I.add_mem (I.mul_mem_left _ p_mem) (I.mul_mem_left _ compl_mem)

/-- The integers in the ideal are multiples of `p ^ T`. -/
private theorem pow_dvd_of_mem (b : Basis (Fin n) ℤ A) (hp : p.Prime) (he : IsPrimIdem [e]ₚ) (hT : T ≠ 0) {z : ℤ}
    (hz : (z : A) ∈ Ideal.span {(p : A) ^ T, (1 - e) ^ T}) : (p : ℤ) ^ T ∣ z := by
  obtain ⟨a, c, z_eq⟩ := Ideal.mem_span_pair.1 hz
  obtain ⟨k, hk⟩ : (p : A) ∣ e * e - e := mk_eq.1 he.idem
  have orth : (1 - e) * e = p * -k := by linear_combination -hk
  have dvd_mul : (p : A) ^ T ∣ z * e ^ T :=
    ⟨a * e ^ T + c * (-k) ^ T, by rw [← z_eq, add_mul, mul_assoc c, ← mul_pow, orth]; ring⟩
  obtain ⟨x, hx⟩ := (el b).surjective (e ^ T)
  obtain ⟨i, not_dvd⟩ : ∃ i, ¬(p : ℤ) ∣ x i := by
    rw [← not_forall, ← dvd_el_iff (b := b), hx, Int.cast_natCast, ← mk_eq_zero, map_pow, he.idem.pow_eq hT]
    exact he.ne_zero
  have dvd_coord : (p : ℤ) ^ T ∣ (z • x) i := by
    refine (dvd_el_iff (b := b)).1 ?_ i
    rw [map_smul, hx, zsmul_eq_mul]
    exact_mod_cast dvd_mul
  exact (Nat.prime_iff_prime_int.1 hp).pow_dvd_of_dvd_mul_right T not_dvd dvd_coord

variable [IsReduced A]

/-- To a primitive idempotent `e` modulo `p` belongs an atom `η` with `e η ≡ D e` modulo `p`. -/
theorem exists_atom (hp : p.Prime) (hD : ¬(p : ℤ) ∣ disc (tab b)) (he : IsPrimIdem [e]ₚ) :
    ∃ η : A, IsAtom (disc (tab b)) η ∧ (p : A) ∣ e * η - disc (tab b) * e := by
  obtain ⟨s, hs, sum, -⟩ := exists_atoms b
  by_contra! none
  refine he.ne_zero (mk_eq_zero.2 ((coprime_cast hp hD).dvd_of_dvd_mul_right ?_))
  rw [← sum, Finset.mul_sum]
  exact Finset.dvd_sum fun η h => (dvd_or_dvd hp hD he ((hs η).1 h)).resolve_right (none η ((hs η).1 h))

/-- Every atom belongs to one of the primitive idempotents modulo `p` that are computed. -/
theorem IsAtom.exists_idem [Nontrivial A] (hp : p.Prime) (hD : ¬(p : ℤ) ∣ disc (tab b)) (hη : IsAtom (disc (tab b)) η) :
    ∃ e ∈ idems (tab b) p, (p : A) ∣ el b e * η - disc (tab b) * el b e := by
  by_contra! none
  have sum_kills : (p : A) ∣ ((idems (tab b) p).map (el b)).sum * η := by
    rw [← List.sum_map_mul_right]
    refine List.dvd_sum fun x hx => ?_
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
    exact (dvd_or_dvd hp hD (isPrimIdem_idems hp he) hη).resolve_right (none e he)
  refine hη.not_dvd hp hD ?_
  simpa [sub_mul] using dvd_sub sum_kills ((sum_idems (b := b) hp).mul_right η)

/-- The element that is `D x` on the part of the atom and `D` elsewhere is no zero divisor. -/
private theorem IsAtom.eq_zero_of_mul (hη : IsAtom (disc (tab b)) η) {x : A} (hx : η * x ≠ 0) (w : A)
    (hw : (η * x + (disc (tab b) - η)) * w = 0) : w = 0 := by
  have cancel {u : A} : disc (tab b) * u = 0 → u = 0 := eq_zero_of_intCast_mul b disc_ne_zero
  have on_part : η * x * w = 0 := cancel (by linear_combination η * hw + (w - x * w) * hη.sq)
  have product_mem : x * w ∈ Ideal.torsionOf A A η := by
    rw [Ideal.mem_torsionOf_iff, smul_eq_mul]
    linear_combination on_part
  rcases hη.prime.mem_or_mem product_mem with killed | killed <;> rw [Ideal.mem_torsionOf_iff, smul_eq_mul] at killed
  · exact absurd (by linear_combination killed) hx
  · exact cancel (by linear_combination hw - on_part + killed)

/-- An element of the ideal outside the annihilator of the atom gives a large determinant. -/
theorem pow_le_det (hp : p.Prime) (hD : ¬(p : ℤ) ∣ disc (tab b)) (h : (p : A) ∣ e * η - disc (tab b) * e)
    (he : IsPrimIdem [e]ₚ) (hη : IsAtom (disc (tab b)) η) (hT : T ≠ 0) {x : A}
    (hx : x ∈ Ideal.span {(p : A) ^ T, (1 - e) ^ T}) (hx' : η * x ≠ 0) :
    (p : ℤ) ^ T ≤ |(Algebra.leftMulMatrix b (η * x + (disc (tab b) - η))).det| := by
  set y := η * x + (disc (tab b) - η)
  have y_mem : y ∈ Ideal.span {(p : A) ^ T, (1 - e) ^ T} :=
    Ideal.add_mem _ (Ideal.mul_mem_left _ _ hx) (mem_span_of_ann hp hD h (by linear_combination -hη.sq))
  have det_ne : (Algebra.leftMulMatrix b y).det ≠ 0 :=
    det_ne_zero_of_mul (el_leftMulMatrix_mulVec y) (hη.eq_zero_of_mul hx')
  have det_mem : ((Algebra.leftMulMatrix b y).det : A) ∈ Ideal.span {(p : A) ^ T, (1 - e) ^ T} :=
    Ideal.mem_of_dvd _ (dvd_det_of_mul (el_leftMulMatrix_mulVec y)) y_mem
  exact Int.le_of_dvd (abs_pos.2 det_ne) ((dvd_abs _ _).2 (pow_dvd_of_mem b hp he hT det_mem))

end Ideal

/-! ## Computing the minimal prime ideals of a reduced order -/

variable {n : ℕ}

/-- The minimal prime ideals are spanned over `ℚ` by vectors whose squared length is at most this number. -/
@[expose] def shortBd (t : Tab n n) : ℕ := (n + 1) * ((n + 1) * height t * (height t * (disc t).natAbs + atomBd t)) ^ 2

/-- The exponent `T`. -/
@[expose] def atomExp (t : Tab n n) : ℕ := (n + 1) * (8 * (n + 1) + 4 * (shortBd t).size)

/-- A basis of the ideal `(p ^ T, (1 - e) ^ T)`, as rows. -/
@[expose] noncomputable def idealRows (t : Tab n n) (p : ℕ) (e : Vec n) : Mat n n :=
  of (rankBasis n (colSpan (((p ^ atomExp t : ℕ) : ℤ) • (1 : Mat n n)) ⊔
    colSpan (comb t (powV t (p ^ atomExp t) (oneV t - e) (atomExp t)))))

/-- The short vectors of a reduced basis of the lattice with the basis `B`; the other rows are zero. -/
@[expose] noncomputable def shortRows (X : ℕ) (B : Mat n n) : Mat n n :=
  of fun j => if (lll (B * Bᵀ) * B) j ⬝ᵥ (lll (B * Bᵀ) * B) j ≤ n * 2 ^ n * X then (lll (B * Bᵀ) * B) j else 0

/-- The element `D - u`, where `u` is in the span over `ℚ` of the rows `w` of `W` and `u w = D w` for all of them. -/
@[expose] noncomputable def atomOfRows (t : Tab n n) (W : Mat n n) : Vec n :=
  disc t • oneV t - numV (solve (of fun (k : Fin n × Fin n) j => (mulV t (W j) (W k.1) k.2 : ℚ))
    (fun k => (disc t * W k.1 k.2 : ℤ)) ᵥ* ratM W)

/-- The least prime that does not divide `q`, if `q ≠ 0`. -/
@[expose] def primeNotDvd (q : ℕ) : ℕ := (List.range (4 * (q.size + 2) ^ 2)).findIdx fun p => p.Prime ∧ ¬p ∣ q

/-- The least prime that does not divide the discriminant. -/
@[expose] def atomPrime (t : Tab n n) : ℕ := primeNotDvd (disc t).natAbs

/-- The atoms. -/
@[expose] noncomputable def atoms (t : Tab n n) : List (Vec n) :=
  if n = 0 then [] else
    ((idems t (atomPrime t)).map fun e => atomOfRows t (shortRows (shortBd t) (idealRows t (atomPrime t) e))).dedup

variable {A : Type} [CommRing A] [IsReduced A] {b : Basis (Fin n) ℤ A}

omit [IsReduced A] in
private theorem el_vecMul (a : Vec n) (W : Mat n n) : el b (a ᵥ* W) = ∑ j, a j • el b (W j) := by
  simp only [vecMul_eq_sum, map_sum, map_smul]

omit [IsReduced A] in
private theorem system_iff {W : Mat n n} {a : Vec n} {N D : ℤ} (hN : N ≠ 0) :
    (of fun (k : Fin n × Fin n) j => (mulV (tab b) (W j) (W k.1) k.2 : ℚ)) *ᵥ ((N : ℚ)⁻¹ • ratV a) =
      (fun k => ((D * W k.1 k.2 : ℤ) : ℚ)) ↔ ∀ k, el b (a ᵥ* W) * el b (W k) = (N * D) • el b (W k) := by
  have hN' : (N : ℚ) ≠ 0 := by exact_mod_cast hN
  have h (k) : el b (a ᵥ* W) * el b (W k) = el b (∑ j, a j • mulV (tab b) (W j) (W k)) := by
    simp only [el_vecMul, map_sum, map_smul, el_mulV, Finset.sum_mul, smul_mul_assoc]
  simp only [h, ← map_smul, (el b).injective.eq_iff, mulVec_smul, inv_smul_eq_iff₀ hN', funext_iff, Prod.forall]
  refine forall₂_congr fun k l => ?_
  simp only [mulVec, dotProduct, of_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, castVec_apply, eq_intCast]
  norm_cast
  simp only [mul_comm (a _), mul_assoc]

/-- The solution `u'` that is found and `u = D - η` both lie in the span of the rows and act on them as `D`; so the
square of their difference is zero. -/
private theorem atomOfRows_spec {η : A} {W : Mat n n} (killed : ∀ j, η * el b (W j) = 0) {u a₀ : Vec n}
    (hu : el b u = disc (tab b) - η) (spanned : a₀ ᵥ* W = u) : el b (atomOfRows (tab b) W) = η := by
  have acts (N : ℤ) (k) : el b (N • u) * el b (W k) = (N * disc (tab b)) • el b (W k) := by
    rw [map_smul, hu, zsmul_eq_mul, zsmul_eq_mul, Int.cast_mul]
    linear_combination -(N : A) * killed k
  have solves := mulVec_solve ⟨_, (system_iff (b := b) (W := W) (D := disc (tab b)) (a := a₀) one_ne_zero).2 fun k => by
    simpa [spanned] using acts 1 k⟩
  rw [atomOfRows]
  generalize solve (κ := Fin n × Fin n) (ι := Fin n) (K := ℚ) _ _ = c at solves ⊢
  obtain ⟨N, a, pos, ha⟩ := Rat.exists_clear_den c
  have ne : (N : ℚ) ≠ 0 := by positivity
  obtain rfl : c = ((N : ℤ) : ℚ)⁻¹ • ratV a := funext fun j => by simp [ha, ne]
  rw [system_iff (by positivity)] at solves
  have same : a ᵥ* W = (N : ℤ) • u := by
    refine sub_eq_zero.1 ((el b).map_eq_zero_iff.1 (IsNilpotent.eq_zero ⟨2, ?_⟩))
    nth_rw 1 [sq, ← spanned, ← smul_vecMul, ← sub_vecMul, el_vecMul, Finset.sum_mul]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [smul_mul_assoc, mul_comm, map_sub, sub_mul, solves, acts, sub_self, smul_zero]
  have value : numV ((((N : ℤ) : ℚ)⁻¹ • ratV a) ᵥ* ratM W) = u := funext fun l => by
    simp [numV, smul_vecMul, ← (castVec_vecMul _), same, ne]
  rw [value, map_sub, map_smul, el_oneV, hu, zsmul_one, sub_sub_cancel]

private theorem isForm_gram {B : Mat n n} (hB : LinearIndependent ℤ B.row) : Matrix.PosDef (B * Bᵀ) := by
  rw [← posDef_map_intCast_iff, Matrix.map_mul, transpose_map]
  simpa only [rowsGram_eq, Matrix.mul_one] using posDef_rowsGram_of_indep (F := ℚ) .one hB

private theorem shortRows_mem {B : Mat n n} {X : ℕ} {R : Submodule ℤ (Vec n)}
    (h : ∀ x ∈ Submodule.span ℤ (Set.range B.row), x ⬝ᵥ x ≤ n * 2 ^ n * X → x ∈ R) (j) : shortRows X B j ∈ R := by
  change ite _ _ _ ∈ R
  split_ifs with short
  exacts [h _ (range_vecMulLinear B ▸ ⟨lll (B * Bᵀ) j, rfl⟩) short, R.zero_mem]

private theorem mem_span_shortRows {B : Mat n n} (hB : LinearIndependent ℤ B.row) {X : ℕ} {w : Vec n}
    (mem : w ∈ Submodule.span ℤ (Set.range B.row)) (short : w ⬝ᵥ w ≤ X) :
    w ∈ Submodule.span ℤ (Set.range (shortRows X B).row) := by
  have norm (c : Vec n) : c ⬝ᵥ (B * Bᵀ) *ᵥ c = c ᵥ* B ⬝ᵥ c ᵥ* B := by
    rw [← mulVec_mulVec, dotProduct_mulVec, mulVec_transpose]
  obtain ⟨c, rfl⟩ := range_vecMulLinear B ▸ mem
  have coords := Submodule.mem_map_of_mem (f := B.vecMulLinear)
    (mem_span_short_rows (isForm_gram hB) ((norm c).trans_le short))
  refine Submodule.span_mono ?_ (Submodule.map_span B.vecMulLinear _ ▸ coords)
  rintro _ ⟨_, ⟨j, rfl, hj⟩, rfl⟩
  exact ⟨j, ite_eq_left (show _ ⬝ᵥ _ ≤ _ from (norm _).symm.trans_le hj)⟩

private theorem abs_le_dot (x : Vec n) (k) : |x k| ≤ x ⬝ᵥ x :=
  ((Int.natCast_natAbs _).ge.trans ((Int.natAbs_le_self_sq _).trans_eq (sq _))).trans
    (Finset.single_le_sum (fun l _ => mul_self_nonneg (x l)) (Finset.mem_univ k))

private theorem pow_lt_two_pow (n X : ℕ) :
    (n * (X * (n * (n * 2 ^ n * X) + 1))) ^ n < 2 ^ ((n + 1) * (8 * (n + 1) + 4 * X.size)) := by
  have base : n * (X * (n * (n * 2 ^ n * X) + 1)) ≤ 2 ^ (8 * (n + 1) + 4 * X.size) := by
    logs [n ≤ 2 ^ n, X ≤ 2 ^ X.size]
  grw [base, ← pow_mul]
  exact Nat.pow_lt_pow_right one_lt_two (by nlinarith)

omit [IsReduced A] in
private theorem sq_le_shortBd (t : Tab n n) : (n + 1) * (atomBd t * height t) ^ 2 ≤ shortBd t := by
  rw [shortBd, mul_comm (atomBd t)]
  gcongr
  exacts [Nat.le_mul_of_pos_left _ n.succ_pos, Nat.le_add_left ..]

/-- The values of `y = η x + D - η` are `D` and the numbers `D ψ(x)`. -/
private theorem abs_entry_le {η : A} (hη : IsAtom (disc (tab b)) η) {x : Vec n} {s : ℕ} (hx : ∀ k, |x k| ≤ s) (i j) :
    |Algebra.leftMulMatrix b (η * el b x + (disc (tab b) - η)) i j| ≤
      atomBd (tab b) * ((n * s * height (tab b) + 1) * height (tab b) : ℕ) := by
  rw [Algebra.leftMulMatrix_eq_repr_mul]
  refine abs_le_atomBd_mul (fun ψ => ?_) i
  have value : ‖ψ (el b x)‖ ≤ n * s * height (tab b) := by
    rw [el, Basis.equivFun_symm_apply, map_sum]
    refine (norm_sum_le ..).trans ((Finset.sum_le_card_nsmul _ _ (s * height (tab b) : ℝ) fun k _ => ?_).trans_eq
      (by simp [mul_assoc]))
    grw [map_zsmul, norm_zsmul ℂ, Complex.norm_intCast, norm_le_height, show |(x k : ℝ)| ≤ s from mod_cast hx k]
  push_cast
  rw [el_repr, map_mul, norm_mul, ← mul_assoc, map_add, map_mul, map_sub, map_intCast]
  obtain e | e := map_eq_of_sq hη.sq ψ <;> grw [e, norm_le_height] <;> gcongr
  · simpa using le_mul_of_one_le_right (abs_nonneg _) (le_add_of_nonneg_left (by positivity))
  · grw [sub_self, add_zero, norm_mul, value, Complex.norm_intCast, ← le_add_of_nonneg_right zero_le_one]

private theorem det_lt {η : A} (hη : IsAtom (disc (tab b)) η) {x : Vec n}
    (hx : x ⬝ᵥ x ≤ n * 2 ^ n * shortBd (tab b)) :
    |(Algebra.leftMulMatrix b (η * el b x + (disc (tab b) - η))).det| < 2 ^ atomExp (tab b) := by
  refine (abs_det_le_pow (abs_entry_le hη (s := n * 2 ^ n * shortBd (tab b))
    fun k => (abs_le_dot x k).trans (mod_cast hx))).trans_lt ?_
  rw [Fintype.card_fin]
  norm_cast
  refine lt_of_le_of_lt (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ ?_) _) (pow_lt_two_pow n (shortBd (tab b)))
  have one_le : 1 ≤ height (tab b) := Nat.le_add_left ..
  have square : atomBd (tab b) * height (tab b) ^ 2 ≤ shortBd (tab b) := by
    grw [← sq_le_shortBd, ← Nat.le_mul_of_pos_left _ n.succ_pos, mul_pow, ← Nat.le_self_pow two_ne_zero (atomBd _)]
  generalize n * (n * 2 ^ n * shortBd (tab b)) = m
  grw [← square, one_le]
  exact le_of_eq (by ring)

/-- The element `D - η` is a combination of the short elements `(D - η) b_k` of the annihilator of `η`. -/
private theorem compl_mem_span {η : A} (hη : IsAtom (disc (tab b)) η) {u : Vec n} (hu : el b u = disc (tab b) - η) :
    u ∈ Submodule.span ℤ {w | η * el b w = 0 ∧ w ⬝ᵥ w ≤ shortBd (tab b)} := by
  have combination : u = ∑ k, oneV (tab b) k • ⇑(b.repr (el b u * b k)) := (el b).injective (by
    simp only [map_sum, map_smul, el_repr, ← mul_smul_comm, ← Finset.mul_sum, ← b.equivFun_symm_apply]
    exact (mul_one _).symm.trans (congrArg _ el_oneV.symm))
  refine combination ▸ Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨?_, ?_⟩)
  · rw [el_repr, hu]
    linear_combination -b k * hη.sq
  have entry (i) : |b.repr (el b u * b k) i| ≤ atomBd (tab b) * height (tab b) := by
    simpa [Algebra.leftMulMatrix_eq_repr_mul, hu] using abs_entry_le hη (x := 0) (s := 0) (by simp) i k
  grw [le_abs_self (_ ⬝ᵥ _), abs_dotProduct_le_card_mul entry entry, ← sq_le_shortBd, Fintype.card_fin, ← sq]
  exact_mod_cast Nat.mul_le_mul_right _ n.le_succ

private theorem idealRows_spec {p : ℕ} (hp : p ≠ 0) (e : Vec n) :
    LinearIndependent ℤ (idealRows (tab b) p e).row ∧
      ∀ x, x ∈ Submodule.span ℤ (Set.range (idealRows (tab b) p e).row) ↔
      el b x ∈ Ideal.span {(p : A) ^ atomExp (tab b), (1 - el b e) ^ atomExp (tab b)} := by
  unfold idealRows
  generalize atomExp (tab b) = T
  have col : ∀ x, x ∈ colSpan (((p ^ T : ℕ) : ℤ) • (1 : Mat n n)) ↔ ∃ y, ((p ^ T : ℕ) : ℤ) • y = x := fun x => by
    simp only [colSpan, LinearMap.mem_range, mulVecLin_apply, smul_mulVec, one_mulVec]
  have rank : finrank ℤ ↥(colSpan (((p ^ T : ℕ) : ℤ) • (1 : Mat n n)) ⊔
      colSpan (comb (tab b) (powV (tab b) (p ^ T) (oneV (tab b) - e) T))) = n := by
    refine le_antisymm ((Submodule.finrank_le _).trans_eq (by simp)) (le_trans ?_ (Submodule.finrank_mono le_sup_left))
    rw [colSpan, LinearMap.finrank_range_of_inj fun x y h => ?_]
    · simp
    · simp only [mulVecLin_apply, smul_mulVec, one_mulVec] at h
      exact smul_right_injective _ (by positivity) h
  refine ⟨linearIndependent_rankBasis (Submodule.FG.of_finite) rank, fun x => ?_⟩
  obtain ⟨c, hc⟩ := dvd_el_powV (b := b) (x := oneV (tab b) - e) (p ^ T) T
  rw [map_sub, el_oneV, Nat.cast_pow] at hc
  rw [of_row, span_rankBasis (Submodule.FG.of_finite) rank.le, Submodule.mem_sup, Ideal.mem_span_pair]
  constructor
  · rintro ⟨_, hy, _, ⟨z, rfl⟩, rfl⟩
    obtain ⟨y, rfl⟩ := (col _).1 hy
    refine ⟨el b y + c * el b z, el b z, ?_⟩
    rw [map_add, map_smul, mulVecLin_apply, ← mulV, el_mulV, zsmul_eq_mul]
    push_cast
    linear_combination -el b z * hc
  · rintro ⟨u, w, h⟩
    refine ⟨_, (col _).2 ⟨(el b).symm (u - c * w), rfl⟩, _, ⟨(el b).symm w, rfl⟩, (el b).injective ?_⟩
    rw [map_add, map_smul, mulVecLin_apply, ← mulV, el_mulV, zsmul_eq_mul]
    simp only [LinearEquiv.apply_symm_apply]
    push_cast
    linear_combination h + w * hc

private theorem atomPrime_spec : (atomPrime (tab b)).Prime ∧ ¬(atomPrime (tab b) : ℤ) ∣ disc (tab b) := by
  have ne := Int.natAbs_ne_zero.2 (disc_ne_zero (b := b))
  obtain ⟨p, small, notMem⟩ := Finset.exists_mem_notMem_of_card_lt_card
    ((Nat.lt_size.2 (Nat.two_pow_card_primeFactors_le ne)).trans_le (Nat.le_card_primes le_rfl))
  have found : atomPrime (tab b) < _ := List.findIdx_lt_length_of_exists ⟨p, by simp_all, by simp_all⟩
  simpa [Int.natCast_dvd, atomPrime, primeNotDvd] using List.findIdx_getElem (w := found)

private theorem el_atomOfRows {p : ℕ} (hp : p.Prime) (hD : ¬(p : ℤ) ∣ disc (tab b)) {e : Vec n}
    (he : IsPrimIdem (Ideal.Quotient.mk (.span {(p : A)}) (el b e))) {η : A} (hη : IsAtom (disc (tab b)) η)
    (h : (p : A) ∣ el b e * η - disc (tab b) * el b e) :
    el b (atomOfRows (tab b) (shortRows (shortBd (tab b)) (idealRows (tab b) p e))) = η := by
  obtain ⟨ind, mem⟩ := idealRows_spec (b := b) hp.ne_zero e
  obtain ⟨u, hu⟩ := (el b).surjective (disc (tab b) - η)
  have spanned := Submodule.span_le.2 (fun w hw => mem_span_shortRows ind ((mem w).2 (mem_span_of_ann hp hD h hw.1))
    hw.2) (compl_mem_span hη hu)
  obtain ⟨a₀, ha₀⟩ := (range_vecMulLinear _).ge spanned
  refine atomOfRows_spec (shortRows_mem (R := LinearMap.ker (LinearMap.mul ℤ A η ∘ₗ (el b).toLinearMap))
    fun x hx short => by_contra fun ne => ?_) hu ha₀
  have large := pow_le_det hp hD h he hη (by unfold atomExp; positivity) ((mem x).1 hx) ne
  exact (large.trans_lt (det_lt hη short)).not_ge (pow_le_pow_left₀ zero_le_two (mod_cast hp.two_le) _)

theorem mem_atoms {x : Vec n} : x ∈ atoms (tab b) ↔ IsAtom (disc (tab b)) (el b x) := by
  unfold atoms
  split_ifs with hn
  · subst hn
    have : Subsingleton A := (el b).symm.injective.subsingleton
    exact iff_of_false List.not_mem_nil fun h => h.prime.ne_top (Subsingleton.elim _ _)
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have : Nontrivial A := (el b).injective.nontrivial
  obtain ⟨hp, hD⟩ := atomPrime_spec (b := b)
  rw [List.mem_dedup, List.mem_map]
  constructor
  · rintro ⟨e, he, rfl⟩
    obtain ⟨η, hη, h⟩ := exists_atom hp hD (isPrimIdem_idems hp he)
    rwa [el_atomOfRows hp hD (isPrimIdem_idems hp he) hη h]
  · intro hη
    obtain ⟨e, he, h⟩ := hη.exists_idem hp hD
    exact ⟨e, he, (el b).injective (el_atomOfRows hp hD (isPrimIdem_idems hp he) hη h)⟩

theorem nodup_atoms (t : Tab n n) : (atoms t).Nodup := by
  unfold atoms
  split_ifs
  exacts [List.nodup_nil, List.nodup_dedup _]

theorem length_atoms (t : Tab n n) : (atoms t).length ≤ n + 1 := by
  unfold atoms
  split_ifs
  · simp
  · exact (List.dedup_sublist _).length_le.trans ((List.length_map _).trans_le (length_idems _ _))

theorem sum_atoms : ((atoms (tab b)).map (el b)).sum = disc (tab b) := by
  classical
  obtain ⟨s, hs, sum, -⟩ := exists_atoms b
  rw [← sum, ← List.map_id (List.map _ _), ← List.sum_toFinset _ ((nodup_atoms _).map (el b).injective)]
  refine Finset.sum_congr (Finset.ext fun η => ?_) fun _ _ => rfl
  obtain ⟨x, rfl⟩ := (el b).surjective η
  rw [List.mem_toFinset, List.mem_map_of_injective (el b).injective, mem_atoms, hs]

section Field

variable {K : Type} [CommRing K] [Algebra ℚ K] {A : Subring K}

theorem IsAtom.isPrimIdem (den : ∀ x : K, ∃ N : ℕ, 0 < N ∧ N * x ∈ A) {D : ℤ} (hD : D ≠ 0) {η : A} (h : IsAtom D η) :
    IsPrimIdem ((D : ℚ)⁻¹ • (η : K)) := by
  have hD' : (D : ℚ) ≠ 0 := Int.cast_ne_zero.2 hD
  refine ⟨?_, fun h0 => h.prime.ne_top ?_, fun f hf => ?_⟩
  · have := congrArg Subtype.val h.sq
    rw [Subring.coe_mul, Subring.coe_mul, Subring.coe_intCast, ← zsmul_eq_mul, ← Int.cast_smul_eq_zsmul ℚ] at this
    rw [IsIdempotentElem, smul_mul_smul_comm, this, smul_smul, mul_assoc, inv_mul_cancel₀ hD', mul_one]
  · rw [smul_eq_zero_iff_right (inv_ne_zero hD')] at h0
    rw [show η = 0 from Subtype.ext h0, Ideal.torsionOf_zero]
  · obtain ⟨N, hN, m⟩ := den f
    have hN' : (N : ℚ) ≠ 0 := by positivity
    have cast (x : K) : N * x = (N : ℚ) • x := by rw [Nat.cast_smul_eq_nsmul, nsmul_eq_mul]
    have := h.prime.mem_or_mem_of_mul_eq_zero (x := ⟨_, m⟩) (y := N - ⟨_, m⟩) (Subtype.ext (by
      push_cast; linear_combination (-(N : K) ^ 2) * hf.eq))
    simp only [Ideal.mem_torsionOf_iff, smul_eq_mul, Subtype.ext_iff] at this
    push_cast at this
    rw [mul_assoc, cast, sub_mul, mul_assoc, ← mul_sub, cast, smul_eq_zero_iff_right hN', smul_eq_zero_iff_right hN',
      sub_eq_zero] at this
    rw [mul_smul_comm]
    exact this.imp (fun h => by rw [h, smul_zero]) fun h => by rw [← h]

theorem sum_smul_atoms [IsReduced A] (b : Basis (Fin n) ℤ A) :
    ((atoms (tab b)).map fun x => (disc (tab b) : ℚ)⁻¹ • (el b x : K)).sum = 1 := by
  have := congrArg (fun a : A => (disc (tab b) : ℚ)⁻¹ • A.subtype a) (sum_atoms (b := b))
  simp only [map_list_sum, List.smul_sum, List.map_map, map_intCast] at this
  refine this.trans ?_
  rw [← zsmul_one (R := K), ← Int.cast_smul_eq_zsmul ℚ, inv_smul_smul₀ (Int.cast_ne_zero.2 disc_ne_zero)]

end Field

section poly

variable {Γ : Ctx} {n p X : Γ.ι → ℕ} {t : ∀ i, Tab (n i) (n i)} {B : ∀ i, Mat (n i) (n i)} {e : ∀ i, Vec (n i)}

private derive_poly shortBd [atomBd] given (disc t)

private derive_poly unary atomExp given (shortBd t)

attribute [local poly_side] pow_ne_zero

section
variable (ht : Poly Γ t)
include ht

private theorem poly_shortRows (hX : Poly Γ X) (hB : Poly Γ B) : Poly Γ fun i => shortRows (X i) (B i) := by
  have hn := ht.enum_of_fun
  refine .resize_shape (by poly [shortRows]) hB (.int_abs_le (a := fun i => n i * 2 ^ n i * X i) (by poly))
    fun i j k => ?_
  rw [shortRows, of_apply]
  split_ifs with short
  · exact (abs_le_dot _ k).trans short
  · simp only [Pi.zero_apply, abs_zero]
    positivity

variable (one : Poly Γ fun i => oneV (t i)) (discriminant : Poly Γ fun i => disc (t i))
include one discriminant

private theorem poly_atomOfRows (hB : Poly Γ B) : Poly Γ fun i => atomOfRows (t i) (B i) := by
  have hn := ht.enum_of_fun
  have products : Low Γ fun i => of fun (k : Fin (n i) × Fin (n i)) j => mulV (t i) (B i j) (B i k.1) k.2 := by
    refine ⟨_, ((PBd.const 4).mul hB.leafCount).add ht.leafCount, fun i => ht_int.2 fun k j => ?_⟩
    obtain ⟨_, -, -, tame⟩ := htOn_mulV (t i) (B i j) (B i k.1)
    have rows l : leafCount (B i l) ≤ leafCount (B i) := leafCount_apply_le (δ := fun _ => Vec (n i)) (B i) l
    refine (tame_int.1 (tame _ ⟨k.2, rfl⟩)).trans (mod_cast Nat.pow_le_pow_right two_pos ?_)
    grw [rows, rows]
    omega
  have system : Poly Γ fun i => of fun (k : Fin (n i) × Fin (n i)) j => (mulV (t i) (B i j) (B i k.1) k.2 : ℚ) :=
    products.intCast.resize (.const 1) (hn.prod hn) hn (by poly) (ht.leafCount.of_le fun i => by
      simpa [Enumeration.card_eq, mul_assoc] using mul_mul_le_leafCount (t i))
  poly [atomOfRows]

private theorem poly_atom (bound : Poly Γ fun i => shortBd (t i)) (exponent : PolyU Γ fun i => atomExp (t i))
    (modulus : Poly Γ fun i => p i ^ atomExp (t i))
    (multiples : Poly Γ fun i => colSpan (((p i ^ atomExp (t i) : ℕ) : ℤ) • (1 : Mat (n i) (n i))))
    (he : Poly Γ e) (h0 : ∀ i, p i ≠ 0) :
    Poly Γ fun i => atomOfRows (t i) (shortRows (shortBd (t i)) (idealRows (t i) (p i) (e i))) := by
  refine poly_atomOfRows ht one discriminant (poly_shortRows ht bound ?_)
  have power : Poly Γ fun i => powV (t i) (p i ^ atomExp (t i)) (oneV (t i) - e i) (atomExp (t i)) := by poly
  have products := poly_colSpan (Poly.resize_ht (.const 1) ht.enum_of_fun ht.enum_of_fun (by poly)
    (fun i => ht_comb (t i) _) (poly_comb ht power ht.enum_of_fun) (bd_matCells ht)) ht.enum_of_fun
  have lattice := Poly.zsup multiples products (fun _ => Submodule.FG.of_finite) fun _ => Submodule.FG.of_finite
  have hn := ht.enum_of_fun
  exact .resize_small (by poly [idealRows]) (.matrix hn hn (.int_abs_le modulus.int_natCast) (bd_matCells ht)) fun i =>
    have := h0 i
    abs_rankBasis_le (by positivity) fun z => Submodule.mem_sup_left (smul_mem_colSpan _ z)

end

private derive_poly primeNotDvd

private theorem polyU_atomPrime (discriminant : Poly Γ fun i => disc (t i)) : PolyU Γ fun i => atomPrime (t i) :=
  .of_le (by poly [atomPrime]) (n := fun i => 4 * ((disc (t i)).natAbs.size + 2) ^ 2) (by poly)
    fun _ => List.findIdx_le_length.trans_eq List.length_range

private theorem atomPrime_ne {n : ℕ} (t : Tab n n) : atomPrime t ≠ 0 := by
  rw [atomPrime, primeNotDvd, Ne, List.findIdx_eq (by simp)]
  simp [Nat.not_prime_zero]

@[poly] theorem atoms.poly (ht : Poly Γ t) (one : Poly Γ fun i => oneV (t i))
    (discriminant : Poly Γ fun i => disc (t i)) : Poly Γ fun i => atoms (t i) := by
  refine (polyU_atomPrime discriminant).share ?_
  keep prime : PolyU Γ fun i => atomPrime (t i)
  have bound := shortBd.poly ht discriminant
  refine (atomExp.polyU ht bound).share ?_
  keep exponent : PolyU Γ fun i => atomExp (t i)
  have digits := prime.toPoly
  have modulus := digits.nat_pow exponent
  have multiples := poly_colSpan_smul ht modulus.int_natCast fun i => by have := atomPrime_ne (t i); positivity
  have idems := poly_idems_of_digits ht one prime digits fun i => atomPrime_ne (t i)
  refine .ite' (ht.enum_of_fun.un.toPoly.eq (.const 0)) .nil (.list_dedup (idems.list_map ?_))
  enter e he idem
  exact poly_atom ht one discriminant bound exponent modulus multiples he fun i => atomPrime_ne (t i)

/-- For the table of a reduced ring, the atoms have their true size. -/
@[poly high] theorem poly_atoms_tab {A : Γ.ι → Type} [∀ i, CommRing (A i)] [∀ i, IsReduced (A i)]
    {b : ∀ i, Basis (Fin (n i)) ℤ (A i)} (ht : Poly Γ fun i => tab (b i)) (one : Poly Γ fun i => oneV (tab (b i)))
    (discriminant : Poly Γ fun i => disc (tab (b i))) : Poly Γ fun i => atoms (tab (b i)) := by
  have bound : Poly Γ fun i => (atomBd (tab (b i)) : ℤ) := by poly [atomBd]
  have number : PBd Γ fun i => n i + 1 := by poly
  refine (atoms.poly ht one discriminant).resize_small ((Small.pi ht.enum_of_fun (.int_abs_le bound)).list number)
    fun i => ?_
  exact ⟨length_atoms _, fun _ hx => (mem_atoms.1 hx).abs_le⟩

end poly

end QL.LS
