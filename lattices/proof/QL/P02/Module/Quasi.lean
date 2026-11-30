/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P02.PartOne
import QL.Algo.Lattice.Given.Basic
import QL.Num.Logs.Basic
import QL.P02.PartOne.ModuleEnd
import QL.Algo.Lattice.Basis.Solve
import QL.P02.ModuleTrial.Frame
import QL.Host.Device.Formats
public import PaperDetails.Common.Sublattices
public import QL.Algebra.Negacyclic.Mod

/-! # Paper 2, Remark 10.3, from Theorems B (b) and D (a) of paper 1 -/

public section

namespace QL.P02

open Common End Real Matrix Crypto Euclid

private theorem phi_le {x : ℝ} (h : 1 ≤ x) : (√x + 7) ^ 2 / (2 * π) ≤ 11 * x := by
  logs [show √x + 7 ≤ 8 * √x by linarith [one_le_sqrt.2 h]]

private theorem exponent_le {C j a k c : ℕ} (h : k ≤ (a + 2) ^ (c + 1)) :
    C ^ j * (k ^ 2 * (a + 1) + k ^ 4) ^ 2 ≤ (a + 2) ^ (j * C + 8 * c + 12) := by
  have constant : C ≤ (a + 2) ^ C := C.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by omega) _)
  have square : k ^ 2 ≤ k ^ 4 := (Nat.le_self_pow two_ne_zero _).trans_eq (by ring)
  calc _ ≤ ((a + 2) ^ C) ^ j * (k ^ 4 * (a + 1) + k ^ 4) ^ 2 := by gcongr
    _ = ((a + 2) ^ C) ^ j * (k ^ 4 * (a + 2)) ^ 2 := by ring
    _ ≤ _ := by logs

private theorem steps_le {C a d c κ e : ℕ} (h : d ≤ (a + 2) ^ c) (he : 3 * C + 8 * c + 12 ≤ e) :
    ModuleLattices.steps C (2 ^ a) (d + 1) κ ≤ 2 ^ (a + 2) ^ e * (64 * κ) ^ C := by
  have rank : d + 1 ≤ (a + 2) ^ (c + 1) := by logs
  have exponent : C ^ 3 * ((d + 1) ^ 2 * (a + 1) + (d + 1) ^ 4) ^ 2 ≤ (a + 2) ^ e :=
    (exponent_le rank).trans (Nat.pow_le_pow_right (by omega) he)
  have log_eq : log (ModuleLattices.samplingRank C (2 ^ a) (d + 1)) =
      (C * ((d + 1) ^ 2 * (a + 1) + (d + 1) ^ 4) : ℕ) *
      log 2 := by
    rw [ModuleLattices.samplingRank, ← pow_succ', ← pow_mul, ← pow_add, Nat.cast_pow, log_pow]
    congr 2
    ring
  have log_sq : log 2 ^ 2 ≤ 1 := pow_le_one₀ (log_nonneg one_le_two) (by linarith [log_two_lt_d9])
  rw [ModuleLattices.steps, ← rpow_natCast 2 (_ ^ e), log_eq]
  gcongr
  · norm_num
  · refine le_trans ?_ (Nat.cast_le.2 exponent)
    grw [mul_pow, log_sq]
    exact le_of_eq (by push_cast; ring)

private theorem exists_zeta {N n : ℕ} (hN : 0 < N) (hn : N ∣ n) {B : RatMatrix n n}
    (hB : Common.HasIndependentColumns B) (hM : IsModuleLattice N B) :
    let b j := toSpace (B.col j)
    ∃ ζ : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n),
      (∀ x, ζ (rationalPoint b x) = rationalPoint b ((B⁻¹ * xMatrix N n * B) *ᵥ x)) ∧
      ζ '' spannedLattice b = spannedLattice b ∧ ∀ x ∈ spannedLattice b, ζ^[N] x = -x := by
  have root : IsRoot N (xMatrix N n) := isRoot_xMatrix hN hn
  have closed : IsMod (xMatrix N n) (Common.latticeOf B) := lat_eq_latL B ▸ isMod_of_isModule hN hn hM
  have unit : IsUnit B.det := (isUnit_iff_isUnit_det B).1 (linearIndependent_cols_iff_isUnit.1 hB)
  let f : EuclideanSpace ℝ (Fin n) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) := ⟨lin (matR (xMatrix N n)), root.norm_act⟩
  have iterate (j y) : f^[j] y = lin (matR (xMatrix N n ^ j)) y := by
    induction j with
    | zero => simp [matR]
    | succ j ih =>
      rw [Function.iterate_succ_apply', ih, pow_succ' _ j, matR, matR, Matrix.map_mul, lin_mul]
      rfl
  refine ⟨f.toLinearIsometryEquiv rfl, fun x => ?_, congrArg SetLike.coe closed, fun x _ => (iterate _ x).trans ?_⟩
  · have point (x) : rationalPoint (fun j => toSpace (B.col j)) x = toSpace (B *ᵥ x) := (pt_mulVec ..).symm
    rw [point, point, mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, mul_nonsing_inv _ unit,
      Matrix.one_mul, ← mulVec_mulVec]
    exact (vecR_mulVec ..).symm
  · ext i
    simp [root.pow, matR, one_apply, apply_ite, mulVec, dotProduct]

private theorem isGram {n : ℕ} {B : RatMatrix n n} (hB : Common.HasIndependentColumns B) :
    IsGram (Bᵀ * B) fun j => toSpace (B.col j) :=
  ⟨by ext i j; simp [gram_apply, inner_toSpace, mul_apply, dotProduct], linearIndependent_pt.2 hB⟩

private theorem valid {a d : ℕ} {B : RatMatrix (d * 2 ^ a) (d * 2 ^ a)} (hB : Common.HasIndependentColumns B)
    (hM : IsModuleLattice (2 ^ a) B) : (⟨Bᵀ * B, B⁻¹ * xMatrix (2 ^ a) _ * B⟩ : Given _).Valid (2 ^ a) d :=
  have ⟨ζ, acts, closed, root⟩ := exists_zeta (by positivity) (Dvd.intro_left _ rfl) hB hM
  have pow (m x) : (ζ ^ m) x = ζ^[m] x := by induction m generalizing x <;> simp [pow_succ, *]
  Given.Realizes.valid ⟨isGram hB, latOf_top, fun x => (acts x).symm⟩
    ⟨⟨a, rfl⟩, latOf_top (b := fun j => toSpace (B.col j)) ▸ (isGram hB).isLat ⊤,
      (isBasis_spannedLattice (isGram hB).linearIndependent).latticeRank_eq, SetLike.coe_injective closed,
      fun x hx => (pow _ x).trans (root x hx)⟩

/-- A module lattice of paper 2 is one of paper 1. -/
private noncomputable def toModule {a d : ℕ} (hd : 1 ≤ d) {B : RatMatrix (d * 2 ^ a) (d * 2 ^ a)}
    (hB : Common.HasIndependentColumns B) (hM : IsModuleLattice (2 ^ a) B) : ModuleLattices.ModuleLattice where
  n := 2 ^ a
  k := d
  r := d * 2 ^ a
  b j := toSpace (B.col j)
  G := Bᵀ * B
  Z := B⁻¹ * xMatrix (2 ^ a) _ * B
  pow_two := ⟨a, rfl⟩
  one_le := hd
  rank := rfl
  isGram := isGram hB
  integral := (valid hB hM).int
  isometry := (valid hB hM).iso
  root := (valid hB hM).pow

private theorem sol_of_list {n : ℕ} (hn : 1 ≤ n) {B : RatMatrix n n} (hB : Common.HasIndependentColumns B)
    {y : List (Fin n → ℤ)} (len : y.length = n)
    (indep : LinearIndependent ℝ fun j : Fin y.length => latticePoint (fun j => toSpace (B.col j)) y[j])
    (short : ∀ j : Fin y.length,
      ‖latticePoint (fun j => toSpace (B.col j)) y[j]‖ ≤
        ModuleLattices.Phi n * successiveMinimum (Common.latticeOf B) (j + 1)) :
    ∃ z : Fin n → Fin n → ℤ, y = .ofFn z ∧ let v i := B *ᵥ fun j => (z i j : ℚ)
      (SMP n (11 * n)).IsSolution B v ∧ (SIVP n (11 * n)).IsSolution B v ∧ ∀ i,
        i.1 = 0 → (SVP n (11 * n)).IsSolution B (v i) := by
  have point (x) : latticePoint (fun j => toSpace (B.col j)) x = toSpace (B *ᵥ fun j => (x j : ℚ)) := by
    simp only [pt_mulVec, latticePoint_eq_sum_cast ℝ, Rat.cast_intCast]
  simp only [point] at indep short
  let z (i : Fin n) : Fin n → ℤ := y[i.cast len.symm]
  have full : Common.AreIndependentLatticeVectors B fun i => B *ᵥ fun j => (z i j : ℚ) :=
    ⟨fun i => mulVec_mem_latP B _, linearIndependent_pt.1 (indep.comp _ (Fin.cast_injective len.symm))⟩
  have minima : (SMP n (11 * n)).IsSolution B fun i => B *ᵥ fun j => (z i j : ℚ) := ⟨full, fun i =>
    (short (i.cast len.symm)).trans (mul_le_mul_of_nonneg_right (phi_le (mod_cast hn)) (lam_nonneg ..))⟩
  refine ⟨z, List.ext_getElem (by simpa using len) fun _ _ _ => by simp [z], minima,
    (sub_SIVP_SMP (by positivity) B hB).2 _ minima, fun i e => ?_⟩
  exact ⟨full.1 i, full.2.ne_zero i, (minima.2 i).trans_eq (by rw [e])⟩

theorem moduleMinima {P : Prog Empty Empty} {C c e : ℕ} (h : ModuleLattices.SIVP P C) (he : 3 * C + 8 * c + 12 ≤ e) :
    ModuleMinima P C c e :=
  fun _ _ κ _ hd le hκ hB hM => (h (toModule hd hB hM) κ hκ).mono (steps_le le he) fun _ ⟨⟨len, indep⟩, short⟩ =>
    sol_of_list (Nat.mul_pos hd (by positivity)) hB len indep fun j => (short j).1.trans (short j).2

/-- A short solution in the sense of paper 1 solves the instance of Module-SIS. -/
private theorem sol_of_isShortSolution {a d m q : ℕ} {β : ℝ} {A : Matrix (Fin (d * m)) (Fin (2 ^ a)) ℤ} {y}
    (hm : 1 ≤ m) (hβ : 11 * 2 ^ a * m * (q : ℝ) ^ (d / m : ℝ) ≤ β) (short : IsShortSolution (q : ℤ) A y) :
    (ModuleSIS (2 ^ a) d m q β).IsSolution (fun i k j => A (finProdFinEquiv (k, i)) j) y := by
  refine ⟨short.ne_zero, fun k => ?_, short.two_le.trans (le_trans ?_ hβ)⟩
  · have kernel := RingHom.mem_ker.1
      (Negacyclic.ker_reduce.ge (Int.cast_natCast (R := Negacyclic ℤ _) q ▸ short.kernel k))
    simpa [Negacyclic.reduceCoefficients, map_sum, Negacyclic.map_ofCoefficients, mul_comm] using kernel
  · have dimension : (1 : ℝ) ≤ m * (2 ^ a : ℕ) := mod_cast Nat.mul_pos hm (by positivity)
    rw [ModuleLattices.Phi, Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right ((phi_le dimension).trans_eq (by push_cast; ring)) (by positivity)

theorem moduleSolutions {P : Prog Empty Empty} {T₀ C c e} (h : QL.ModuleSIS P T₀ C) (he : C + 8 * c + 12 ≤ e) :
    ModuleSolutions P T₀ C c e := by
  intro a κ d m T hκ hd lt le hT
  refine ⟨(h.fast a κ d m hκ hd lt).trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right two_pos ?_)),
    h.halts a κ d m T hκ hd lt hT, fun x q β modulus hq hβ => ?_⟩
  · refine le_trans ?_ (Nat.pow_le_pow_right (by omega) he)
    simpa using exponent_le (C := C) (j := 1) (le.trans (Nat.pow_le_pow_right (by omega) c.le_succ))
  · have finds := h.finds a κ d m T hκ hd lt hT x (by omega)
    have sol (y : MatrixInMemory (κ + m * 2 ^ a) m (2 ^ a)) (short : IsShortSolution (x.1.mat 0 0) x.2.mat y.mat) :
        (ModuleSIS (2 ^ a) d m q β).IsSolution (fun i k j => x.2.mat (finProdFinEquiv (k, i)) j) y.mat :=
      sol_of_isShortSolution (by omega) hβ (modulus ▸ short)
    exact finds.mono sol

theorem manyRows : ManyRows := fun a d m q β A i j le hq hβ => by
  set z : Fin m → Fin (2 ^ a) → ℤ := Pi.single i (Pi.single j q) with hz
  have residue (l) : (fun t => (z l t : ZMod q)) = 0 := funext fun t => by
    by_cases e : l = i <;> by_cases e' : t = j <;> simp [hz, e, e']
  have norm_sq : ∑ l, ∑ t, z l t ^ 2 = q ^ 2 := by
    rw [Finset.sum_eq_single i (fun l _ e => by simp [hz, e]) (by simp)]
    simp [hz, Pi.single_apply]
  refine ⟨fun zero => ?_, fun k => Finset.sum_eq_zero fun l _ => ?_, le_trans ?_ hβ⟩
  · simpa [hz, show q ≠ 0 by omega] using congrFun₂ zero i j
  · rw [residue, map_zero, zero_mul]
  · rw [norm_sq, Int.cast_pow, Int.cast_natCast, sqrt_sq (by positivity)]
    logs [i.pos, (1 : ℝ) ≤ d / m]

/-- P02 Remark 10.3, from Theorems B (b) and D (a) of paper 1. -/
theorem smallRanks {P P' : Prog Empty Empty} {T₀ C C'} (h : ModuleLattices.SIVP P C) (h' : QL.ModuleSIS P' T₀ C') :
    SmallRanks P P' T₀ C C' :=
  ⟨fun c => ⟨3 * C + C' + 8 * c + 12, moduleMinima h (by omega), moduleSolutions h' (by omega)⟩, manyRows⟩

end QL.P02
