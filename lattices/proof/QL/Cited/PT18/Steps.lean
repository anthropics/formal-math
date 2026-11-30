/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.Cited.PT18.Alg
import QL.Poly.Tactic.Enc.Derive
import QL.Data.Arith.Primes
import QL.Data.Real.LogFloor
public import QL.Quantum.Staged.Long.StreamSolve
public import QL.Cited.PT18.Hurwitz
public import QL.Data.Ring.GaussInt

/-! # The algorithm of [PT18], Section 4: polynomial time; what an execution does -/

public section

open Quaternion

namespace QL.Lagrange

/-! ## The algorithm of [PT18], Section 4, takes polynomial time between its random choices -/

section Poly

local notation "ℤ[i]" => GaussianInt

variable {Γ : Ctx} {l r p s n N : Γ.ι → ℕ} {primes : Γ.ι → List ℕ} {W : Γ.ι → List (ℕ × ℤ[i])}

/-- Euclid's algorithm takes polynomial time: the norms `ν` do not grow, and that of the divisor is halved. -/
private theorem feas_euclid {R : Type} [Zero R] [Enc R] {line} {rem : R → R → R} {α β : Γ.ι → R}
    {I : Γ.ι → R → R → Prop} (ν : R → ℕ) (hα : Poly Γ α) (hβ : Poly Γ β) (start : ∀ i, I i (α i) (β i))
    (step : ∀ i a b, I i a b → b ≠ 0 → I i b (rem a b) ∧ ν (rem a b) ≤ ν b / 2 ∧ ν b ≠ 0)
    (digits : PBd Γ fun i => (ν (β i)).size) (small : Small Γ (fun _ => R × R) fun i q =>
      I i q.1 q.2 ∧ ν q.1 ≤ max (ν (α i)) (ν (β i)) ∧ ν q.2 ≤ max (ν (α i)) (ν (β i)))
    (test : ∀ {Δ : Ctx} {a : Δ.ι → R}, Poly Δ a → Poly Δ fun i => a i = 0)
    (divide : ∀ {Δ : Ctx} {a b : Δ.ι → R}, Poly Δ a → Poly Δ b → Poly Δ fun i => rem (a i) (b i)) :
    Feas Γ (S := fun _ => coinSig) (fun _ => ⊤) fun i => euclid line rem (α i) (β i) := by
  classical
  refine .loop_measure _ (fun _ q => (ν q.2).size) (hα.mk hβ) (.bind (.step _ .var) (.pure (by poly [test, divide])))
    small digits (fun i => ⟨start i, le_max_left .., le_max_right ..⟩) ?_
  rintro i q q' ⟨inv, -, bound⟩ ⟨_, recorded, next⟩
  obtain rfl := Alg.out_step.1 recorded
  have next := Alg.out_pure.1 next
  split_ifs at next with zero
  obtain rfl := Sum.inl.inj next
  obtain ⟨inv, half, ne⟩ := step i _ _ inv zero
  exact ⟨⟨inv, bound, half.trans ((Nat.div_le_self ..).trans bound)⟩,
    (Nat.lt_succ_of_le (Nat.size_le_size half)).trans_eq (Nat.size_div_two ne)⟩

/-! ### Gaussian integers -/

section
variable {y z : Γ.ι → ℤ[i]}

@[poly] private theorem poly_norm (h : Poly Γ z) : Poly Γ fun i => (z i).norm.natAbs :=
  h.let_ (f := fun _ x => x.norm.natAbs) (by simp only [GaussianInt.natAbs_norm_eq]; poly)

private theorem small_norm (h : Poly Γ r) : Small Γ (fun _ => ℤ[i]) fun i x => x.norm.natAbs ≤ r i := by
  obtain ⟨m, hm, parts⟩ := (Small.natAbs_le h).prod (.natAbs_le h)
  refine ⟨m, hm, fun i x hx => parts i (x.re, x.im) ?_⟩
  simp only [GaussianInt.natAbs_norm_eq] at hx
  exact ⟨(Nat.le_mul_self _).trans (le_of_add_le_left hx), (Nat.le_mul_self _).trans (le_of_add_le_right hx)⟩

@[poly] theorem poly_gauss_mod (hy : Poly Γ y) (hz : Poly Γ z) : Poly Γ fun i => y i % z i := by
  refine (hy.mk hz).let_ (f := fun _ x => x.1 % x.2) (GaussianInt.poly_of ?_ ?_) <;>
    simp only [GaussianInt.mod_def, GaussianInt.div_def, Zsqrtd.re_sub, Zsqrtd.im_sub, Zsqrtd.re_mul, Zsqrtd.im_mul,
      Zsqrtd.re_star, Zsqrtd.im_star, Zsqrtd.norm_def] <;> poly

theorem feas_gaussRoot (hp : Poly Γ p) (hs : Poly Γ s) : Feas Γ (fun _ => ⊤) fun i => gaussRoot (p i) (s i) := by
  have root : Poly Γ fun i => (⟨s i, 1⟩ : ℤ[i]) := by poly
  have prime : Poly Γ fun i => (p i : ℤ[i]) := by poly
  have entries := small_norm ((poly_norm root).nat_max (poly_norm prime))
  have gcd : Feas Γ (S := fun _ => coinSig) (fun _ => ⊤) fun i =>
      euclid [39, 3, 2, 11] (· % ·) (⟨s i, 1⟩ : ℤ[i]) (p i) :=
    feas_euclid (I := fun i x y => Ideal.span {x, y} = Ideal.span {⟨s i, 1⟩, (p i : ℤ[i])}) (fun z => z.norm.natAbs)
      root prime (fun _ => rfl) (fun _ => euclid_step) (.size (poly_norm prime))
      ((entries.prod entries).mono fun _ _ h => h.2)
      (fun hz => (poly_norm hz).nat_eq_zero.congr_iff fun _ => by simp) poly_gauss_mod
  exact .ite (by poly) (by poly) (by poly)

end

derive_poly sums factored part gaussPart

/-! ### Quaternions -/

attribute [fields] encQuaternion

section
variable {R : Γ.ι → Type} [∀ i, CommRing (R i)] [∀ i, Enc (R i)] [PRing R] {x y : ∀ i, ℍ[R i]}

@[poly] theorem poly_quat_mul (hx : Poly Γ x) (hy : Poly Γ y) : Poly Γ fun i => x i * y i := by
  refine (hx.mk hy).let_ (f := fun _ x => x.1 * x.2) (QuaternionAlgebra.poly_of ?_ ?_ ?_ ?_) <;>
    simp only [re_mul, imI_mul, imJ_mul, imK_mul] <;> poly

@[poly] theorem poly_quat_sub (hx : Poly Γ x) (hy : Poly Γ y) : Poly Γ fun i => x i - y i := by
  refine (hx.mk hy).let_ (f := fun _ x => x.1 - x.2) (QuaternionAlgebra.poly_of ?_ ?_ ?_ ?_) <;>
    simp only [re_sub, imI_sub, imJ_sub, imK_sub] <;> poly

@[poly] theorem poly_normSq (hx : Poly Γ x) : Poly Γ fun i => normSq (x i) :=
  hx.let_ (f := fun _ x => normSq x) (by simp only [normSq_def', sq]; poly)

end

section
variable {x : Γ.ι → ℍ[ℤ]} {α β : Γ.ι → ℍ[ℚ]}

@[poly] theorem poly_equivTuple (hx : Poly Γ x) : Poly Γ fun i => equivTuple ℤ (x i) := by
  simp only [equivTuple_apply]
  poly

derive_poly ratQ

@[poly] theorem poly_quat_natCast (hn : Poly Γ n) : Poly Γ fun i => (n i : ℍ[ℚ]) :=
  .congr (a := fun i => ⟨n i, 0, 0, 0⟩) (by poly) fun _ => by ext <;> simp

@[poly] theorem poly_quat_inv (hα : Poly Γ α) : Poly Γ fun i => (α i)⁻¹ := by
  refine hα.let_ (f := fun _ x => x⁻¹) (QuaternionAlgebra.poly_of ?_ ?_ ?_ ?_) <;>
    simp only [Quaternion.inv_def, re_smul, imI_smul, imJ_smul, imK_smul, re_star, imI_star, imJ_star, imK_star] <;>
    refine .field_qsmul ?_ ?_ <;> poly

@[poly] theorem poly_nearest (hα : Poly Γ α) : Poly Γ fun i => nearest (α i) :=
  hα.let_ (f := fun _ => nearest) (by poly [nearest])

@[poly] theorem poly_rem (hα : Poly Γ α) (hβ : Poly Γ β) : Poly Γ fun i => rem (α i) (β i) :=
  (hα.mk hβ).let_ (f := fun _ (x : _ × _) => rem x.1 x.2) (by poly [rem])

/-- The components of an integral quaternion are halves of integers, and the norm bounds them. -/
private theorem small_hurwitz {B : Γ.ι → ℚ} (hB : PBd Γ fun i => leafCount (B i + 1)) :
    Small Γ (fun _ => ℍ[ℚ]) fun i z => z ∈ hurwitz ∧ normSq z ≤ B i := by
  have part := Small.rat (.const 1) hB
  obtain ⟨m, hm, parts⟩ := part.prod (part.prod (part.prod part))
  have den_le (a : ℤ) : (a / 2 : ℚ).den ≤ 2 ^ 1 := by
    rw [← Int.cast_ofNat, ← Rat.divInt_eq_div]
    exact_mod_cast Int.le_of_dvd two_pos (Rat.den_dvd a 2)
  have abs_le {i} {t : ℚ} (ht : t ^ 2 ≤ B i) : |t| ≤ 2 ^ leafCount (B i + 1) :=
    calc |t| ≤ B i + 1 := by nlinarith [sq_abs t, sq_nonneg (|t| - 1)]
      _ ≤ _ := (le_abs_self _).trans (rat_abs_lt_two_pow_leafCount _).le
  refine ⟨m, hm, fun i z ⟨mem, norm_le⟩ => parts i (z.re, z.imI, z.imJ, z.imK) ?_⟩
  rw [normSq_def'] at norm_le
  obtain ⟨a, b, c, d, -, -, -, rfl⟩ := mem
  refine ⟨⟨den_le _, abs_le ?_⟩, ⟨den_le _, abs_le ?_⟩, ⟨den_le _, abs_le ?_⟩, den_le _, abs_le ?_⟩ <;>
    linarith [sq_nonneg (a / 2 : ℚ), sq_nonneg (b / 2 : ℚ), sq_nonneg (c / 2 : ℚ), sq_nonneg (d / 2 : ℚ)]

theorem feas_gcrd {line} (hα : Poly Γ α) (hβ : Poly Γ β) (h : ∀ i, α i ∈ hurwitz) (h' : ∀ i, β i ∈ hurwitz) :
    Feas Γ (S := fun _ => coinSig) (fun _ => ⊤) fun i => euclid line rem (α i) (β i) := by
  have first := (poly_normSq hα).rat_natFloor
  have second := (poly_normSq hβ).rat_natFloor
  have entries := small_hurwitz (B := fun i => (max ⌊normSq (α i)⌋₊ ⌊normSq (β i)⌋₊ : ℕ)) (by poly)
  have short {x : ℍ[ℚ]} {m : ℕ} (mem : x ∈ hurwitz) (le : ⌊normSq x⌋₊ ≤ m) : x ∈ hurwitz ∧ normSq x ≤ m := by
    obtain ⟨k, hk⟩ := exists_normSq mem
    exact ⟨mem, hk ▸ Nat.cast_le.2 (by simpa [hk] using le)⟩
  exact feas_euclid (fun x => ⌊normSq x⌋₊) hα hβ (fun i => ⟨h i, h' i, rfl⟩) (fun _ => euclid_step_quat) (.size second)
    ((entries.prod entries).mono fun _ _ ⟨inv, left, right⟩ => ⟨short inv.1 left, short inv.2.1 right⟩)
    (fun hx => ((poly_normSq hx).eq (.const 0)).congr_iff fun _ => normSq_eq_zero) poly_rem

@[poly] theorem poly_integral (hα : Poly Γ α) : Poly Γ fun i => integral (α i) :=
  hα.let_ (f := fun _ => integral) (by poly [integral, halfSign])

end

/-! ### The algorithm -/

@[fields] instance : Enc Victory := ⟨fun v => enc (v.x, v.y, v.r, v.p, v.s, v.factors)⟩

private theorem poly_range {x : Γ.ι → ℕ} (hn : Poly Γ n) (hx : Poly Γ x) :
    Poly Γ fun i => if 1 ≤ x i ∧ x i ≤ n i then some (x i) else none := by
  poly

@[poly] theorem feas_pick (hn : Poly Γ n) : Feas Γ (fun _ => ⊤) fun i => pick (n i) :=
  .resize (.retry (.bind (.coin hn.un_size) (.pure (poly_range hn.weaken (.nat_ofBits (.ofFn_fun .var))))))
    ((Small.nat_le hn).mono fun _ _ out => by
      obtain ⟨_, -, accepted⟩ := Alg.out_retry.1 out
      grind [Alg.out_pure.1 accepted])

@[poly] theorem poly_residue {x y : Γ.ι → ℕ} (hN : Poly Γ N) (hx : Poly Γ x) (hy : Poly Γ y) :
    Poly Γ fun i => residue (N i) (x i) (y i) := by
  refine .resize_small (by poly [residue]) (Small.nat_le hN) fun i => Int.toNat_le.2 ?_
  obtain zero | pos := (N i).eq_zero_or_pos
  · simp only [zero, Nat.cast_zero, Int.emod_zero, Left.neg_nonpos_iff]
    positivity
  · exact (Int.emod_lt_of_pos _ (mod_cast pos)).le

/-- The end of the trial, after `p` has been computed. -/
private theorem feas_root {x y : Γ.ι → ℕ} {F : Γ.ι → List Power} (hx : Poly Γ x) (hy : Poly Γ y) (hr : Poly Γ r)
    (hp : Poly Γ p) (hF : Poly Γ F) (pos : ∀ i, 0 < p i) : Feas Γ (fun _ => ⊤) fun i =>
      if p i = 1 then .pure (some ⟨x i, y i, r i, p i, 0, F i⟩) else (pick (p i - 1)).bind fun u =>
        (Alg.step [39, 3, 2, 9] (u ^ ((p i - 1) / 4) % p i)).bind fun s =>
          .pure (if p i ∣ s ^ 2 + 1 then some (⟨x i, y i, r i, p i, s, F i⟩ : Victory) else none) :=
  .ite (by poly) (by poly) <| .bind (by poly) <|
    .bind (.step _ (.nat_pow_mod .var (by poly) (by poly) fun _ => (pos _).ne')) (by poly)

private theorem feas_trial (hN : Poly Γ N) (hW : Poly Γ W) (primes : ∀ i, Primes (W i)) :
    Feas Γ (fun _ => ⊤) fun i => trial (N i) (W i) := by
  refine .bind (by poly) <| .bind (by poly) <| .bind (by poly) <| .ite (by poly) ?_ (by poly)
  refine .bind (by poly) <| .bind (by poly) <| feas_root (by poly) (by poly) (by poly) .var (by poly) ?_
  rintro ⟨⟨⟨r, test⟩, F, factors⟩, p, cofactor⟩
  obtain rfl := Alg.out_step.1 factors
  obtain rfl := Alg.out_step.1 cofactor
  exact (primes _).cofactor_pos test.1

@[poly] theorem poly_primesUpTo {L : Γ.ι → ℕ} (hL : PolyU Γ L) : Poly Γ fun i => primesUpTo (L i) := by
  poly [primesUpTo]

derive_poly search recorded

private theorem Recorded.natAbs_norm_le {W : List (ℕ × ℤ[i])} (h : Recorded W) {r : ℕ} (hr : 0 < r) :
    (gaussPart (factored W r)).norm.natAbs ≤ r := by
  rw [norm_gaussPart h.norm, Int.natAbs_natCast]
  exact Nat.le_of_dvd hr (h.part_dvd r)

private theorem feas_afterReduction (hp : Poly Γ primes) (hW : Poly Γ W) (hn : Poly Γ n)
    (pairs : ∀ i T, Recorded ((W i).filter fun w => w.1 ≤ T ∧ w.1 % 4 = 1)) :
    Feas Γ (fun _ => ⊤) fun i => afterReduction (primes i) (W i) (n i) := by
  refine .ite (by poly) (by poly) <| .bind (by poly) <| .bind (by poly) <| .bind (by poly) <| .bind (by poly) <|
    .bind (.retry (feas_trial (by poly) (by poly) fun p => Alg.out_step.1 p.2.2 ▸ (pairs ..).toPrimes)) ?_
  refine .bind (.step _ (.resize_small (by poly) (small_norm (Victory.poly_r .var)) fun p => ?_)) <|
    .bind (feas_gaussRoot (by poly) (by poly)) <| .bind (by poly) <| .bind ?_ (by poly)
  · have victory := sure_trial _ (Alg.out_retry.1 p.2.2)
    exact victory.factors ▸ Recorded.natAbs_norm_le (Alg.out_step.1 p.1.2.2 ▸ pairs ..)
      (Nat.pos_of_ne_zero fun zero => by simpa [zero] using victory.mod)
  refine feas_gcrd ?_ ?_ (fun _ => ratQ_mem _) fun _ => natCast_mem _ _ <;> poly

/-- The reduction to `n'`, after the pairs have been recorded. -/
private theorem feas_reduction (hp : Poly Γ primes) (hW : Poly Γ W) (hn : Poly Γ n)
    (pairs : ∀ i T, Recorded ((W i).filter fun w => w.1 ≤ T ∧ w.1 % 4 = 1)) : Feas Γ (fun _ => ⊤) fun i =>
      (Alg.step [39, 3, 2, 3, 1] (factored (W i) (n i))).bind fun F =>
      (Alg.step [39, 3, 2, 3, 2] (n i / part F)).bind fun n' => (afterReduction (primes i) (W i) n').bind fun x =>
      (Alg.step [39, 3, 2, 15] (gaussPart F)).bind fun z => .step [39, 3, 2, 16] (x * ⟨z.re, z.im, 0, 0⟩) :=
  .bind (by poly) <| .bind (by poly) <| .bind (feas_afterReduction (by poly) (by poly) .var fun _ => pairs _) (by poly)

theorem feas_fourSquares (hn : Poly Γ n) : Feas Γ (fun _ => ⊤) fun i => fourSquares (n i) := by
  refine .ite (by poly) (by poly) <| .bind (by poly) <| .bind (by poly) <| .bind (by poly) <| .bind (by poly) <|
    feas_reduction (by poly) .var (by poly) ?_
  rintro ⟨⟨⟨⟨i, L, -⟩, primes, out_primes⟩, T, out_sums⟩, W, out_pairs⟩ bound
  obtain rfl := Alg.out_step.1 out_primes
  obtain rfl := Alg.out_step.1 out_sums
  obtain rfl := Alg.out_step.1 out_pairs
  exact recorded_filter bound

end Poly

/-! ## What an execution does (P01, proof of Proposition 39.3) -/

/-- One execution returns four squares with the sum `n` or, with probability at most `1 / 2`, "failure". -/
@[expose] def squaresTask : Task squaresSig where
  Valid := ⊤
  Ok n o := ∀ x ∈ o, normSq x = (n : ℤ)
  Good _ o := o ≠ none
  eps _ := 1 / 2

end QL.Lagrange
