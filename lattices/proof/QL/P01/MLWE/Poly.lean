/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.MLWE.Basis
public import QL.P01.MLWE.Data
public import QL.Algo.Lattice.Data.Words
public import QL.Data.Algebra.Negacyclic
import QL.Data.Number.Root
import QL.P01.Decode.Trusted

/-! The data of Section 12 are computed in polynomial time. -/

namespace QL

open MLWE Matrix Negacyclic

/-- The entries of `expand M` are coefficients of entries of `M`, up to sign. -/
theorem ht_expand {n c : ℕ} [NeZero n] {ι κ ι' κ' : Type} {M : Matrix ι κ (Negacyclic ℤ n)}
    (h : ∀ i k j, |(M i k).coefficients j| ≤ 2 ^ c) (f : ι' → _) (g : κ' → _) :
    Ht c ((expand (M.map toRat)).submatrix f g) := by
  rw [expand_map]
  refine Ht.intCast (B := (expand M).submatrix f g) fun p l => ?_
  rw [submatrix_apply, expand_apply, rot_apply]
  split_ifs
  exacts [h .., (abs_neg _).trans_le (h ..)]

theorem abs_coef_natCast_le {n : ℕ} [NeZero n] (q : ℕ) (j) : |(q : Negacyclic ℤ n).coefficients j| ≤ q := by
  rw [← mul_one (q : Negacyclic ℤ n), coefficients_natCast_mul, coefficients_one, Pi.single_apply]
  split_ifs <;> simp

/-- The matrix of `ζ` in a basis of monomials. -/
public theorem ht_expand_zeta {n : ℕ} [NeZero n] {ι ι' κ' : Type} [Fintype ι] [DecidableEq ι] (f : ι' → _)
    (g : κ' → _) : Ht 0 ((expand (scalar ι (zeta ℚ n))).submatrix f g) := by
  have e : scalar ι (zeta ℚ n) = (scalar _ (zeta ℤ n)).map toRat := by simp [diagonal_map]
  rw [e]
  refine ht_expand (fun i k j => ?_) _ _
  rw [scalar_apply, diagonal_apply]
  split_ifs
  · rw [← mul_one (zeta ℤ n), coefficients_zeta_mul, coefficients_one]
    split_ifs <;> rw [Pi.single_apply] <;> split_ifs <;> simp
  · simp

theorem ht_basisQ {n q d m c : ℕ} [NeZero n] {A : Matrix (Fin m) (Fin d) (NegacyclicMod n q)} (hq : q ≤ 2 ^ c)
    (hA : ∀ a b j, ((A a b).coefficients j).val ≤ 2 ^ c) : Ht c (basisQ A) := by
  have h (x : ℕ) (hx : x ≤ 2 ^ c) (j) : |(x : Negacyclic ℤ n).coefficients j| ≤ 2 ^ c :=
    (abs_coef_natCast_le x j).trans (by exact_mod_cast hx)
  refine ht_expand ?_ _ _
  rintro (a | a) (b | b) j <;> simp only [basisR, MLWE.basisOf, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
    fromBlocks_apply₂₁, fromBlocks_apply₂₂, one_apply, Matrix.zero_apply, diagonal_apply, map_apply]
  · split_ifs; exacts [by simpa using h 1 Nat.one_le_two_pow j, by simp]
  · simp
  · rw [liftQ, coefficients_ofCoefficients, Nat.abs_cast]; exact_mod_cast hA a b j
  · split_ifs; exacts [h q hq j, by simp]

theorem ht_basisQ' {n q d m : ℕ} [NeZero n] (A : Matrix (Fin m) (Fin d) (NegacyclicMod n q)) :
    Ht (leafCount A + leafCount q) (basisQ A) :=
  ht_basisQ (le_of_leafCount (Nat.le_add_left ..)) fun a b j => by
    have := (Nat.le_add_left _ (leafCount q) : leafCount (((A a b).coefficients j).cast : ℤ) ≤ _).trans
      ((leafCount_apply_le (A a b).coefficients j).trans (leafCount_entry_le A a b))
    have e (x : ZMod q) : x.val = (x.cast : ℤ).natAbs := by cases q; exacts [rfl, by simp [← ZMod.natCast_val]]
    rw [e]
    exact natAbs_le_of_leafCount (this.trans (Nat.le_add_right ..))

theorem ht_weights {n d m : ℕ} (w : ℚ) : Ht (leafCount w + 0) (Matrix.diagonal fun p : (Fin d ⊕ Fin m) × Fin n =>
    Sum.elim (fun _ => w) (fun _ => 1) p.1) :=
  (HtOn.union (Ht.const (μ := Unit) (ν := Unit) w) (Ht.one (μ := Bool))).ht fun j k => by
    rw [diagonal_apply]; split_ifs
    exacts [j.1.casesOn (fun _ => .inl ⟨(), (), rfl⟩) fun _ => .inr ⟨true, true, rfl⟩, .inr ⟨true, false, rfl⟩]

theorem ht_gramA_of {n q d m c : ℕ} [NeZero n] {A : Matrix (Fin m) (Fin d) (NegacyclicMod n q)} (h : Ht c (basisQ A))
    (w : ℚ) :
    Ht (c + leafCount w + (d + m) * n + c + (d + m) * n) (gramA (basisQ A) w) :=
  ((h.transpose.mul (ht_weights w)).mul h).mono (by simp)

public theorem ht_gramA {n q d m : ℕ} [NeZero n] [NeZero q] (A : Matrix (Fin m) (Fin d) (NegacyclicMod n q)) (w : ℚ) :
    Ht (leafCount q + leafCount w + (d + m) * n + leafCount q + (d + m) * n) (gramA (basisQ A) w) :=
  ht_gramA_of (ht_basisQ (lt_two_pow_leafCount q).le fun _ _ _ => ((ZMod.val_lt _).trans (lt_two_pow_leafCount q)).le) w

/-- The coordinates of `t` are fractions `c / q` with `0 ≤ c < q`. -/
theorem target_le {n q d m : ℕ} [NeZero n] (u : Fin m → NegacyclicMod n q) (l) :
    (target d u l).den ≤ 2 ^ leafCount q ∧ |target d u l| ≤ 2 ^ 0 := by
  rw [target]
  rcases (ix d m n l).1 with i | i
  · simpa using Nat.one_le_two_pow
  obtain rfl | hq := q.eq_zero_or_pos
  · simpa using Nat.one_le_two_pow
  have := NeZero.of_pos hq
  simp only [Sum.elim_inr, liftQ, coefficients_ofCoefficients, Int.cast_natCast]
  refine ⟨(Rat.den_le_of_mul_eq hq (z := ((u i).coefficients (ix d m n l).2).val)
    (mul_div_cancel₀ _ (mod_cast hq.ne'))).trans
    (lt_two_pow_leafCount q).le, ?_⟩
  rw [abs_of_nonneg (by positivity), pow_zero, div_le_one (mod_cast hq)]
  exact mod_cast (ZMod.val_lt _).le

namespace Poly

variable {Γ : Ctx} {n q d m : Γ.ι → ℕ}

/-- The further object, with its type named. -/
theorem idx (J : Γ.ι → Type) [∀ i, Enc (J i)] : Poly (Γ.all J) fun p => p.2.1 := var

@[poly] public theorem radiusSq {ωsq γ₀ η : Γ.ι → ℚ} (hq : Poly Γ q) (hd : PolyU Γ d) (hm : PolyU Γ m) (hω : Poly Γ ωsq)
    (hγ : Poly Γ γ₀) (hη : Poly Γ η) : Poly Γ fun i => radiusSq (q i) (d i) (m i) (ωsq i) (γ₀ i) (η i) := by
  poly [MLWE.radiusSq]

theorem ix {l : ∀ i, Fin ((d i + m i) * n i)} (hn : Poly Γ n) (hd : Poly Γ d) (hl : Poly Γ l) :
    Poly Γ fun i => ix (d i) (m i) (n i) (l i) := by
  have h := (fin_divNat hn hl).fin_val
  refine mk ((ite' (h.nat_lt hd) (inl (β := fun _ => ℕ) h) (inr (h.nat_sub hd))).of_enc fun i => ?_) (fin_modNat hn hl)
  change _ = Enc.enc (finSumFinEquiv.symm (l i).divNat)
  refine Fin.addCases (fun j => ?_) (fun j => ?_) (l i).divNat <;> simp <;> rfl

variable [∀ i, NeZero (n i)]

@[poly] public theorem liftQ {x : ∀ i, NegacyclicMod (n i) (q i)} (h : Poly Γ x) : Poly Γ fun i => liftQ (x i) :=
  cyc_ofCoef (h.cyc_coef.fun_map (φ := fun i (z : ZMod (q i)) => (z.val : ℤ)) var.zmod_val.int_natCast)

@[poly] public theorem modQ {z : ∀ i, Fin (m i) → Negacyclic ℤ (n i)} (hq : Poly Γ q) (h : Poly Γ z) :
    Poly Γ fun i => reduceVector (q i) (z i) :=
  fun_map (φ := fun i => Negacyclic.reduceCoefficients (q i)) h (cyc_red hq.weaken var)

@[poly] public theorem matOfRows {A : ∀ i, Matrix (Fin (m i * d i)) (Fin (n i)) ℤ} (hq : Poly Γ q) (hd : PolyU Γ d)
    (hm : PolyU Γ m) (h : Poly Γ A) : Poly Γ fun i => matOfRows (q i) (A i) := by
  have h' := idx (Γ := Γ) fun i => Fin (m i) × Fin (d i)
  exact matrix_ext (.fin hm) (.fin hd) <| cyc_red hq.weaken <| cyc_ofCoef <| h.weaken.matrix_app <|
    h'.snd.fin_val.nat_add (by poly)

@[poly] public theorem zetaMat (hn : PolyU Γ n) (hd : PolyU Γ d) (hm : PolyU Γ m) :
    Poly Γ fun i => zetaMat (d i) (m i) (n i) :=
  have hJ := PolyEnum.sum (.fin hd) (.fin hm)
  have he := PolyEnum.fin ((hd.un_add hm).un_mul hn)
  have hr := ((hd.un_add hm).un_mul hn).bd
  have hix := ix hn.toPoly.weaken hd.toPoly.weaken (idx fun i => Fin ((d i + m i) * n i))
  have hζ := diagonal (fun_const hJ (cyc_zeta hn (const (1 : ℚ)))) (cyc_one hn (const 1)).ring_zero
  resize_ratHt (submatrix he he (cyc_expand hn hJ hζ) hix hix) hr hr (.const 0) fun _ => ht_expand_zeta _ _

variable {A : ∀ i, Matrix (Fin (m i)) (Fin (d i)) (NegacyclicMod (n i) (q i))}
  {u : ∀ i, Fin (m i) → NegacyclicMod (n i) (q i)}

theorem basisR (hn : PolyU Γ n) (hq : Poly Γ q) (hd : PolyU Γ d) (hm : PolyU Γ m) (hA : Poly Γ A) :
    Poly Γ fun i => basisR (A i) :=
  have h₁ := cyc_one hn (const (1 : ℤ))
  fromBlocks (matrix_one h₁ (.fin hd)) (matrix_zero (.fin hd) (.fin hm) h₁.ring_zero) (hA.matrix_map (liftQ var))
    (diagonal (fun_const (.fin hm) (h₁.ring_natCast hq)) h₁.ring_zero)

public theorem basisQ (hn : PolyU Γ n) (hq : Poly Γ q) (hd : PolyU Γ d) (hm : PolyU Γ m) (hA : Poly Γ A) :
    Poly Γ fun i => basisQ (A i) :=
  have hJ := PolyEnum.sum (.fin hd) (.fin hm)
  have hK := PolyEnum.fin ((hd.un_add hm).un_mul hn)
  have hB := cyc_expand hn hJ ((basisR hn hq hd hm hA).matrix_map (φ := fun _ => toRat) var.cyc_intCast_rat)
  resize_small (submatrix_cols hK hB (ix hn.toPoly.weaken hd.toPoly.weaken var))
    (.ht (.const 1) (.prod hJ (.fin hn)) hK (hA.leafCount.add hq.leafCount)) fun _ => ht_basisQ' _

@[poly] public theorem gramA {ωsq : Γ.ι → ℚ} (hn : PolyU Γ n) (hq : Poly Γ q) (hd : PolyU Γ d) (hm : PolyU Γ m)
    (hω : Poly Γ ωsq) (hA : Poly Γ A) (hB : Poly Γ fun i => MLWE.basisQ (A i)) :
    Poly Γ fun i => gramA (MLWE.basisQ (A i)) (ωsq i) :=
  have he := PolyEnum.fin ((hd.un_add hm).un_mul hn)
  have hr := ((hd.un_add hm).un_mul hn).bd
  have hJ := PolyEnum.prod (.sum (.fin hd) (.fin hm)) (.fin hn)
  have hb := hA.leafCount.add hq.leafCount
  have hD := hω.leafCount.add (.const 0)
  (matrix_mul (const _) he ((matrix_mul (const _) hJ ((transpose he hB).resize_small (.ht (.const 1) he hJ hb)
      fun _ => (ht_basisQ' _).transpose) ((diagonal (lam hJ (((fun_const (.fin hd) hω).fun_sum_elim
        (fun_const (.fin hm) (const 1))).weaken.app var.fst)) (const _)).resize_small (.ht (.const 1) hJ hJ hD)
      fun _ => ht_weights _)).resize_small (.ht (.const 1) he hJ ((hb.add hD).add hr))
      fun i => ((ht_basisQ' _).transpose.mul (ht_weights _)).mono (by simp)) hB).resize_ratHt hr hr
    ((((hb.add hω.leafCount).add hr).add hb).add hr) fun _ => ht_gramA_of (ht_basisQ' _) _

@[poly] public theorem target (hn : PolyU Γ n) (hq : Poly Γ q) (hd : PolyU Γ d) (hm : PolyU Γ m) (hu : Poly Γ u) :
    Poly Γ fun i => target (d i) (u i) := by
  have h := idx (Γ := Γ) fun i => Fin ((d i + m i) * n i)
  have h := ix hn.toPoly.weaken hd.toPoly.weaken h
  have hr := (hd.un_add hm).un_mul hn
  exact (lam (.fin hr) <| sum_elim h.fst (const _) <| ((hu.weaken.weaken.app var).liftQ.cyc_coef.app
    h.snd.weaken).rat_intCast.rat_div hq.rat_natCast.weaken⁺).resize_small
    (.finPi hr.bd (.rat hq.leafCount (.const 0))) fun _ => target_le _

variable {B : ∀ i, Matrix ((Fin (d i) ⊕ Fin (m i)) × Fin (n i)) (Fin ((d i + m i) * n i)) ℚ}
  {x : ∀ i, Fin ((d i + m i) * n i) → ℤ}

/-- One product of the basis with the coordinates gives all coefficients. -/
public theorem pointOf (hn : PolyU Γ n) (hd : PolyU Γ d) (hm : PolyU Γ m) (hB : Poly Γ B) (hx : Poly Γ x) :
    Poly Γ fun i => pointOf (B i) (x i) :=
  (mulVec (const _) hB (hx.fun_map (φ := fun _ (z : ℤ) => (z : ℚ)) var.rat_intCast)).share fun product =>
    lam (.sum (.fin hd.weaken) (.fin hm.weaken)) <| cyc_ofCoef <|
      lam (.fin hn.weaken⁺) (product.weaken.weaken.app (var.weaken.mk var)).rat_num

@[poly] public theorem solutionOf (hn : PolyU Γ n) (hd : PolyU Γ d) (hm : PolyU Γ m) (hB : Poly Γ B) (hu : Poly Γ u)
    (hx : Poly Γ x) : Poly Γ fun i => solutionOf (B i) (u i) (x i) := by
  exact (pointOf hn hd hm hB hx).let_
    (f := fun i y => (fun j => y (.inl j), fun k => MLWE.liftQ (u i k) - y (.inr k))) (by poly)

public theorem basisPairs {W : ∀ i, Submodule ℤ (Fin ((d i + m i) * n i) → ℤ)} (hn : PolyU Γ n) (hd : PolyU Γ d)
    (hm : PolyU Γ m) (hB : Poly Γ B) (hW : Poly Γ W) : Poly Γ fun i => basisPairs (B i) (W i) :=
  hW.basisRows.list_map ((pointOf hn.weaken hd.weaken hm.weaken hB.weaken var).let_
    (f := fun _ y => (fun j => y (.inl j), fun k => y (.inr k))) (by poly))

end Poly

end QL
