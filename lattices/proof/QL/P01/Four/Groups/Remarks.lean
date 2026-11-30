/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.P01.Four.Groups.Rows
public import QL.P01.Four.Stage.Apx
public import QL.Quantum.Ops.Typed.Basic
public import QL.Quantum.GateSets.Elementary
import Mathlib.GroupTheory.NoncommCoprod
import QL.Ket.Operator.Fourier
import QL.Quantum.Stages.Rules.Forms

/-! # Claims in the running text of Section 37 -/

public section

namespace QL.Four

open Crypto Matrix QL.Ket QL.Stab QL.Pair
open scoped Pointwise Kronecker

/-! ## The group `V / V₁` -/

/-- `φ` induces an isomorphism of `(ℤ/4)^J` onto `V / V₁`. -/
theorem Quad.Valid.exists_mulEquiv_upper {Γ J J' : Type} [Group Γ] {q : Quad Γ J J'} {H : Subgroup Γ} (h : q.Valid H) :
    have := h.upper.normal'
    ∃ e : Multiplicative (J → ZMod 4) ≃* q.V ⧸ q.V₁.subgroupOf q.V,
      ∀ u, e (.ofAdd (low u.1)) = QuotientGroup.mk ⟨q.φ u, h.mem u⟩ := by
  intro
  have le := h.lower.le.trans h.le
  have cov : Covers q.V q.V₁ q.φ :=
    ⟨h.upper.normal', h.upper.le, h.mem, fun u u' => le (h.hom u u'), fun v hv => (h.onto v hv).imp fun _ e => le e⟩
  let g : Multiplicative (Sg J J') →* Multiplicative (J → ZMod 4) :=
    ((lowHom J).comp (AddMonoidHom.fst ..)).toMultiplicative
  have hg : Function.Surjective g := fun v => ⟨.ofAdd (fun t => (v.toAdd t).val, 0), funext fun t =>
    (by decide : ∀ x : ZMod 4, (((x.val : ZMod 16)).val : ZMod 4) = x) _⟩
  have ker : g.ker = cov.induced.ker := Subgroup.ext fun u =>
    ((QuotientGroup.eq_one_iff (⟨_, h.mem _⟩ : q.V)).trans (h.mem₁ u.toAdd)).symm
  let e := (QuotientGroup.quotientMulEquivOfEq ker).trans
    (QuotientGroup.quotientKerEquivOfSurjective _ cov.induced_surjective)
  exact ⟨(QuotientGroup.quotientKerEquivOfSurjective g hg).symm.trans e, fun u => congrArg e
    ((QuotientGroup.quotientKerEquivOfSurjective g hg).symm_apply_apply (QuotientGroup.mk (.ofAdd u)))⟩

/-- PAPER. Section 37.1: for `3 ≤ i ≤ κ - 4` the group `Γ(2^i 𝔠 + 2^(i+2) 𝔟) / Γ(2^(i+2) 𝔯)` is isomorphic to
`(ℤ/4)^μ_c` and lies in the center of `Γ(2𝔯) / Γ(2^(i+2) 𝔯)`. -/
theorem Rows.upper {ι : Type} [Fintype ι] [DecidableEq ι] {c b κ i : ℕ} {S : Matrix ι ι ℚ} {L N : Submodule ℤ (ι → ℚ)}
    {Ω : EndStr ι} {x : Fin c → Matrix ι ι ℚ} {x' : Fin b → Matrix ι ι ℚ} (h : Rows S L N Ω κ x x') (hi : 3 ≤ i)
    (hi' : i + 4 ≤ κ) :
    let V := gamA L N Ω κ x x' i (i + 2)
    let V₁ := gamSub L N Ω κ ((2 ^ (i + 2) : ℤ) • rr L N Ω)
    ∃ h' : CentralOver V V₁, have := h'.normal'; Nonempty (Multiplicative (Fin c → ZMod 4) ≃* V ⧸ V₁.subgroupOf V) :=
  ⟨(h.valid_quad hi hi').upper, (h.valid_quad hi hi').exists_mulEquiv_upper.nonempty⟩

/-! ## Phase estimation -/

open Staged in
/-- PAPER. After Definition 37.4: as in (32.2), phase estimation maps `|0⟩ ⊗ Ξ` to `∑ |η⟩ ⊗ P_η Ξ`, for every vector `Ξ`
that `Δ(V₃)` fixes. -/
theorem Quad.Valid.estimation {Γ J J' Y : Type} [Group Γ] [Finite Γ] [Fintype J] [DecidableEq J] [Fintype J']
    [DecidableEq J'] [Fintype Y] [DecidableEq Y] {q : Quad Γ J J'} {H : Subgroup Γ} (h : q.Valid H)
    (Δ : Sieve.Representation Γ Y) {Ξ : Y → ℂ} (fixed : ∀ v ∈ q.V₃, Δ.act v *ᵥ Ξ = Ξ) {η χ} (named : q.Names η χ)
    (y : Y) :
    let circuit : Staged Y (Sg J J' × Y) := map (0, ·) ⨾ (onFst fun _ => step (hadS J J')) ⨾
      (onSnd fun u => step (Δ.act (q.φ u))) ⨾ onFst fun _ => step (dftS J J')
    (circuit.mat *ᵥ Ξ) (η, y) = (proj Δ χ.1 *ᵥ Ξ) y := by
  intro circuit
  have operator : circuit.mat *ᵥ Ξ = phaseOp Δ q.φ *ᵥ tensorOfTwo (ket 0) Ξ := by
    simp only [circuit, mat_seq, mat_map, mat_onFst_const, mat_onSnd, mat_step, phaseOp, ket_tensorOfTwo,
      ← mulVec_mulVec]
  rw [operator, (isSplit_iff.1 (h.isSplit Δ)).2 Ξ fixed, h.names_iff.1 named]
  simp [tensorOfTwo_apply, Pi.single_apply]

/-! ## The preimages `𝔠̃` and `∇(Z, Z')` -/

/-- The ideal `2 R` of a ring `R`, which need not have a unit. -/
private def twice (R : Type) [NonUnitalRing R] : TwoSidedIdeal R :=
  .mk' (Set.range ((2 : ℤ) • ·)) ⟨0, smul_zero _⟩ (by rintro _ _ ⟨X, rfl⟩ ⟨Y, rfl⟩; exact ⟨X + Y, smul_add ..⟩)
    (by rintro _ ⟨X, rfl⟩; exact ⟨-X, smul_neg ..⟩) (by rintro X _ ⟨Y, rfl⟩; exact ⟨X * Y, (mul_smul_comm ..).symm⟩)
    (by rintro _ Y ⟨X, rfl⟩; exact ⟨X * Y, (smul_mul_assoc ..).symm⟩)

private theorem span_twice (R : Type) [NonUnitalRing R] : .span (Set.range ((2 : ℤ) • ·)) = twice R :=
  le_antisymm (TwoSidedIdeal.span_le.2 fun _ h => (TwoSidedIdeal.mem_mk' ..).2 h)
    fun _ h => TwoSidedIdeal.subset_span ((TwoSidedIdeal.mem_mk' ..).1 h)

/-- PAPER. Definition 37.1: `𝔠̃` is the preimage of the two-sided annihilator of the ring `𝔯 / 2𝔯`. -/
theorem mem_ctilde_iff {A : Type} [Ring A] (r : NonUnitalSubring A) (X : r) :
    ↑X ∈ ctilde r.toAddSubgroup.toIntSubmodule ↔
      ∀ y : (TwoSidedIdeal.span (Set.range fun Y : r => (2 : ℤ) • Y)).ringCon.Quotient, ↑X * y = 0 ∧ y * ↑X = 0 := by
  rw [span_twice]
  have zero (Z : r) : (Z : (twice r).ringCon.Quotient) = 0 ↔ ↑Z ∈ (2 : ℤ) • r.toAddSubgroup.toIntSubmodule := by
    rw [← RingCon.coe_zero, RingCon.eq, ← TwoSidedIdeal.mem_iff]
    exact (TwoSidedIdeal.mem_mk' ..).trans ⟨fun ⟨Y, e⟩ => ⟨Y, Y.2, congrArg Subtype.val e⟩, fun ⟨Y, hY, e⟩ =>
      ⟨⟨Y, hY⟩, Subtype.ext e⟩⟩
  refine (and_iff_right X.2).trans ⟨fun h y => ?_, fun h Y hY => ?_⟩
  · obtain ⟨Y, rfl⟩ := Quot.exists_rep y
    exact ⟨(zero (X * Y)).2 (h Y Y.2).1, (zero (Y * X)).2 (h Y Y.2).2⟩
  · let Y' : r := ⟨Y, hY⟩
    exact ⟨(zero (X * Y')).1 (h Y').1, (zero (Y' * X)).1 (h Y').2⟩

/-- PAPER. After Definition 37.7: `∇(Z, Z')` is the preimage of the antidiagonal of `(Z / Z')²`, that is, of the kernel
of the multiplication `(Z / Z')² → Z / Z'`. -/
theorem nabla_eq_comap {Γ : Type} [Group Γ] {Z Z' : Subgroup Γ} (h : CentralOver Z Z') :
    have := h.normal'
    ∃ m : (Z ⧸ Z'.subgroupOf Z) × (Z ⧸ Z'.subgroupOf Z) →* Z ⧸ Z'.subgroupOf Z, (∀ a b, m (a, b) = a * b) ∧
      nabla h = (m.ker.comap ((QuotientGroup.mk' _).prodMap (QuotientGroup.mk' _))).map
        (Z.subtype.prodMap Z.subtype) := by
  intro
  have comm (a b : Z ⧸ Z'.subgroupOf Z) : Commute a b := by
    induction a using QuotientGroup.induction_on with | H a => ?_
    induction b using QuotientGroup.induction_on with | H b => ?_
    exact commutatorElement_eq_one_iff_commute.1 ((QuotientGroup.eq_one_iff (a * b * a⁻¹ * b⁻¹)).2 (h.central _ _ b.2))
  refine ⟨(MonoidHom.id _).noncommCoprod (.id _) comm, fun _ _ => rfl, Subgroup.ext fun z => ⟨fun hz => ?_, ?_⟩⟩
  · exact ⟨(⟨_, hz.1⟩, ⟨_, hz.2.1⟩), (QuotientGroup.eq_one_iff (_ * _ : Z)).2 hz.2.2, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨z.1.2, z.2.2, (QuotientGroup.eq_one_iff (z.1 * z.2)).1 hz⟩

/-! ## The last column of Table 37.1 -/

namespace Fam

open Pos Function

variable {c b d : ℕ} {η : Fam c b d}

private theorem sum_update {W : (Regs c b d → ZMod 2) → Regs c b d × ZMod 2 → Bool}
    (hW : ∀ o p j, W o (p, j) = W (fun _ => o p) (p, j)) (o p) : η.sum (W (update o p 1)) = η.sum (W (update o p 0)) +
      ∑ j, ((if W (fun _ => 1) (p, j) then η.at (p, j) else 0) - if W (fun _ => 0) (p, j) then η.at (p, j) else 0) := by
  have split (a) : η.sum (W (update o p a)) = ∑ j, (if W (fun _ => a) (p, j) then η.at (p, j) else 0) +
      ∑ p' ∈ .erase .univ p, ∑ j, if W o (p', j) then η.at (p', j) else 0 := by
    rw [sum, Finset.sum_filter, Fintype.sum_prod_type, ← Finset.add_sum_erase _ _ (Finset.mem_univ p)]
    simp only [hW (update o p a), update_self]
    exact congrArg _ (Finset.sum_congr rfl fun p' hp => by simp only [update_of_ne (Finset.ne_of_mem_erase hp), ← hW])
  rw [split, split, Finset.sum_sub_distrib]
  abel

/-- PAPER. Table 37.1, last column: if `o_p` changes from `0` to `1`, then `η'(A) - η'(B)` changes by `4 δ_p` for
`p ∈ Y` and by `8 δ_p` for `p ∈ X`; modulo `4`, `η'(A)` changes by `τ_p` for `p ∈ A₁` and by `2 τ_p` for `p ∈ A₂`, and
so does `η'(B)` for `p ∈ B₁` and `p ∈ B₂`. -/
theorem Matched.effect (h : η.Matched) (o : Regs c b d → ZMod 2) :
    let A p a := (η.sum (inA (update o p a))).1
    let B p a := (η.sum (inB (update o p a))).1
    let δ p (t : Fin c) := ((η.δ p t).val : ZMod 16)
    (∀ p, A (Y p) 1 - B (Y p) 1 = A (Y p) 0 - B (Y p) 0 + 4 • δ (Y p)) ∧
    (∀ p, A (X p) 1 - B (X p) 1 = A (X p) 0 - B (X p) 0 + 8 • δ (X p)) ∧
    (∀ p, low (A (A₁ p) 1) = low (A (A₁ p) 0) + η.τ (A₁ p)) ∧
    (∀ p, low (A (A₂ p) 1) = low (A (A₂ p) 0) + 2 • η.τ (A₂ p)) ∧
    (∀ p, low (B (B₁ p) 1) = low (B (B₁ p) 0) + η.τ (B₁ p)) ∧
    ∀ p, low (B (B₂ p) 1) = low (B (B₂ p) 0) + 2 • η.τ (B₂ p) := by
  intro A B δ
  have two {M : Type} [AddCommMonoid M] (f : ZMod 2 → M) : ∑ j, f j = f 0 + f 1 := Fin.sum_univ_two f
  have a := sum_update (η := η) (W := inA) (by rintro o (_ | _ | _ | _ | _ | _) j <;> rfl) o
  have b := sum_update (η := η) (W := inB) (by rintro o (_ | _ | _ | _ | _ | _) j <;> rfl) o
  have times_four (p) : 4 • δ p = (η.at (p, 1)).1 - (η.at (p, 0)).1 := by
    rw [← h.fourHom_δ]
    exact funext fun t => (by decide : ∀ x : ZMod 4, 4 • (x.val : ZMod 16) = 4 * (x.val : ZMod 16)) _
  have times_eight (p) : 8 • δ p = 2 • ((η.at (p, 1)).1 - (η.at (p, 0)).1) := by
    rw [← times_four, ← mul_nsmul']
  have four (p) : 4 * ((η.at (p, 0)).1 - (η.at (p, 1)).1) = 0 := by
    rw [← neg_sub, ← h.fourHom_δ]
    exact funext fun t => (by decide : ∀ x : ZMod 4, 4 * -(4 * (x.val : ZMod 16)) = 0) _
  clear_value δ
  refine ⟨fun p => ?_, fun p => ?_, fun p => ?_, fun p => ?_, fun p => ?_, fun p => ?_⟩
  all_goals simp only [A, B, a, b, two, times_four, times_eight, Prod.fst_add, low_eq, map_add]
  all_goals simp [inA, inB, ← low_eq, h.low_at, two_mul]
  exacts [by ring1, by linear_combination four (X p), rfl, rfl]

end Fam

/-! ## The Fourier transform of `S` by the gates of Definition A.8 -/

section Gates

open Part1 Function

variable {ι κ J J' : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype J] [DecidableEq J]
  [Fintype J'] [DecidableEq J'] {𝒢 : Set QGate} {n n' l : ℕ}

/-- The number with the binary digits `x`, the lowest first. -/
private def ofDigits (l : ℕ) (x : Fin l → Bool) : ZMod (2 ^ l) := ∑ a, if x a then 2 ^ (a : ℕ) else 0

/-- The element of `S` that a register of four qubits for each `t ∈ J` and two qubits for each `t ∈ J'` holds. -/
private def Sg.ofBits (x : J × Fin 4 ⊕ J' × Fin 2 → Bool) : Sg J J' :=
  (fun t => ofDigits 4 fun a => x (.inl (t, a)), fun t => ofDigits 2 fun a => x (.inr (t, a)))

/-- `U` is a product of at most `n` gates. -/
private def Made (𝒢 : Set QGate) (n : ℕ) (U : Matrix (ι → Bool) (ι → Bool) ℂ) : Prop :=
  ∃ l : List (Elem 𝒢 ι), (∀ o ∈ l, o.measured = none) ∧ l.length ≤ n ∧ Elem.prod l = U

namespace Made

variable {U U' : Matrix (ι → Bool) (ι → Bool) ℂ}

private theorem one : Made 𝒢 0 (1 : Matrix (ι → Bool) _ ℂ) := ⟨[], nofun, le_rfl, rfl⟩

private theorem congr (h : Made 𝒢 n U) (le : n ≤ n') (e : U = U') : Made 𝒢 n' U' :=
  h.imp fun _ h => ⟨h.1, h.2.1.trans le, h.2.2.trans e⟩

private theorem mul (h : Made 𝒢 n U) (h' : Made 𝒢 n' U') : Made 𝒢 (n + n') (U * U') := by
  obtain ⟨l, m, len, rfl⟩ := h
  obtain ⟨l', m', len', rfl⟩ := h'
  exact ⟨l' ++ l, List.forall_mem_append.2 ⟨m', m⟩, by rw [List.length_append]; omega, Elem.prod_append ..⟩

private theorem gate {g : QGate} (hg : g ∈ 𝒢) (e : Fin g.k ↪ ι) : Made 𝒢 1 (g.on e) :=
  ⟨[.gate ⟨g, hg⟩ e], List.forall_mem_singleton.2 rfl, le_rfl, Matrix.one_mul _⟩

private theorem lift {U : Matrix (κ → Bool) (κ → Bool) ℂ} (h : Made 𝒢 n U) (e : κ ↪ ι) :
    Made 𝒢 n ((qubits e).lift U) := by
  obtain ⟨l, m, len, rfl⟩ := h
  refine ⟨l.map (.map e), List.forall_mem_map.2 fun o ho => ?_, by simpa, Elem.prod_map ..⟩
  rw [Elem.measured_map, m o ho, Option.map_none]

private theorem kron (h : Made 𝒢 n U) :
    Made 𝒢 (Fintype.card J * n) ((piKron fun _ : J => U).submatrix curry curry) := by
  have (s : Finset J) :
      Made 𝒢 (s.card * n) ((Crypto.piKron fun t => if t ∈ s then U else 1).submatrix curry curry) := by
    induction s using Finset.induction_on with
    | empty => exact one.congr (by simp) ((submatrix_one_equiv (Equiv.curry ..)).symm.trans (by rw [← piKron_one]; rfl))
    | insert t s ht ih =>
      refine ((h.lift ⟨(t, ·), Prod.mk_right_injective t⟩).mul ih).congr
        (by rw [Finset.card_insert_of_notMem ht, Nat.succ_mul, add_comm]) ?_
      have : (fun t' => if t' ∈ insert t s then U else 1) = Pi.mulSingle t U * fun t' => if t' ∈ s then U else 1 :=
        funext fun t' => by obtain rfl | e := eq_or_ne t' t <;> simp [*]
      rw [this, piKron_mul, ← lift_coord, ← submatrix_mul_equiv _ _ _ (Equiv.curry ..)]
      congr 1
      ext y x
      refine (lift_qubits_apply ..).trans (if_congr ?_ rfl rfl)
      simp [Lens.coord, eq_update_iff, funext_iff (α := ι), eq_comm (a := t)]
      exact forall_congr' fun _ => forall_comm
  simpa using this .univ

private theorem kronecker {U' : Matrix (κ → Bool) (κ → Bool) ℂ} (h : Made 𝒢 n U) (h' : Made 𝒢 n' U') :
    Made 𝒢 (n + n') ((U ⊗ₖ U').submatrix (Equiv.sumArrowEquivProdArrow ..) (Equiv.sumArrowEquivProdArrow ..)) := by
  refine ((h.lift .inl).mul (h'.lift .inr)).congr le_rfl ?_
  rw [← Matrix.mul_one U, ← Matrix.one_mul U', mul_kronecker_mul,
    ← submatrix_mul_equiv _ _ _ (Equiv.sumArrowEquivProdArrow ..)]
  congr 1 <;> ext y x <;> simp [lift_qubits_apply, one_apply, funext_iff] <;> rfl

private theorem prodRev {X : Type} [Fintype X] [DecidableEq X] (E : (ι → Bool) ≃ X) {A : Fin l → Matrix X X ℂ}
    {n : Fin l → ℕ} (h : ∀ i, Made 𝒢 (n i) ((A i).submatrix E E)) : Made 𝒢 (∑ i, n i) ((prodRev A).submatrix E E) := by
  induction l with
  | zero => exact one.congr (by simp) (submatrix_one_equiv E).symm
  | succ l ih =>
    exact ((ih fun _ => h _).mul (h 0)).congr (by rw [Fin.sum_univ_succ, add_comm])
      (by rw [prodRev_succ, submatrix_mul_equiv])

/-- The gates on numbered qubits. -/
private theorem exists_placed {G : Type} [Gates G] [Gates.Matrices G] {w : ℕ}
    {U : Matrix (Fin w → Bool) (Fin w → Bool) ℂ} (h : Made (gateSet G) n U) :
    ∃ C : List (Placed w G), C.length ≤ n ∧ circuitOperator C = U.submatrix (bitsEquiv _) (bitsEquiv _) := by
  obtain ⟨l, m, len, rfl⟩ := h
  induction l generalizing n with
  | nil => exact ⟨[], len, (submatrix_one_equiv (bitsEquiv w)).symm⟩
  | cons o l ih =>
    obtain ⟨C, short, op⟩ := ih (fun o ho => m o (.tail _ ho)) le_rfl
    obtain ⟨⟨_, g, rfl⟩, e⟩ | i := o
    · refine ⟨⟨g, e, e.injective⟩ :: C, (Nat.succ_le_succ short).trans len, ?_⟩
      have gate :=
        congrArg (·.submatrix (bitsEquiv w) (bitsEquiv w)) (on_gateOf (Gates.Matrices.mat g) e)
      simp only [submatrix_submatrix, Equiv.symm_comp_self, submatrix_id_id] at gate
      rw [circuitOperator, op]
      exact (congrArg _ gate.symm).trans (submatrix_mul_equiv _ _ _ (bitsEquiv w) _)
    · cases m _ (.head _)

variable {𝒢 : GateSet} (h𝒢 : 𝒢.Elementary)
include h𝒢

private theorem cnot (a b : ι) (ne : a ≠ b := by decide) :
    Made (gateSet 𝒢.Gate) 1 (funMatrix fun x => update x b (x b ^^ x a)) :=
  (gate (gateOf_cnot ▸ GateSet.has_iff_mem.1 (h𝒢.basic .cnot (by simp))) (qubitPair ne)).congr le_rfl (QGate.on_cnot _)

private def bits (l : ℕ) : (Fin l → Bool) ≃ (Fin l → Unit → ZMod 2) where
  toFun x a _ := if x a then 1 else 0
  invFun y a := y a () = 1
  left_inv x := funext fun a => by cases h : x a <;> simp [h]
  right_inv y := funext₂ fun a _ => (by decide : ∀ z : ZMod 2, (if decide (z = 1) then 1 else 0) = z) _

variable {N : Type} [Fintype N] [DecidableEq N] (G : ZMod 2 → Staged N N)

omit [Fintype N] [DecidableEq N] in
/-- The inverse of the gate `diag(1, 1, 1, exp(2πi/16))`. -/
private theorem phase {a b : Fin l} (ne : a ≠ b) :
    Made (gateSet 𝒢.Gate) 1 ((gateApx G fun x => x a () * x b ()).adj.ideal.submatrix (bits l) (bits l)) := by
  refine (gate (GateSet.has_iff_mem.1 (h𝒢.adjoint h𝒢.phase16)) (qubitPair ne)).congr le_rfl ?_
  simp only [QGate.on, gateOf, GateSet.phase16, diagonal_conjTranspose, submatrix_diagonal_equiv, Lens.lift_diagonal]
  rw [Apx.adj, gateApx, diagonal_conjTranspose, submatrix_diagonal_equiv]
  refine congrArg _ (funext fun x => ?_)
  change star (if (bitsEquiv 2).symm ![x a, x b] = 3 then _ else _) = _
  cases ha : x a <;> cases hb : x b <;>
    simp +decide [bits, ha, hb, ZMod.val_one, ← Complex.exp_conj, div_eq_mul_inv, map_ofNat, -ZMod.natCast_val]

private theorem round (hl : l ≤ 4) (c : Fin l) :
    Made (gateSet 𝒢.Gate) 8 ((ByBits.fourierRound (J := Unit) (powersApx G) c).ideal.submatrix (bits l) (bits l)) := by
  have count : ∑ _ : Fin (Enumeration.card Unit), ∑ b : Fin c, ∑ _ : Fin (2 ^ (3 + b - c : ℕ)), 1 ≤ 7 := by
    interval_cases l <;> revert c <;> decide +kernel
  have shifts := prodRev (bits l) fun t : Fin (Enumeration.card Unit) => prodRev (bits l) fun b : Fin c =>
    prodRev (bits l) fun _ : Fin (2 ^ (3 + b - c : ℕ)) => phase h𝒢 G (a := c) (b := b.castLE c.2.le) (Fin.ne_of_gt b.2)
  refine (shifts.mul (gate (gateOf_h ▸ GateSet.has_iff_mem.1 (h𝒢.basic .h (by simp))) (qubit c))).congr
    (Nat.succ_le_succ count) (.trans (congrArg₂ (· * ·) rfl ?_) (submatrix_mul_equiv _ _ _ (bits l) _))
  ext y x
  have (u v : Bool) : had (if u then 1 else 0) (if v then 1 else 0) = (√2 : ℂ)⁻¹ * if u && v then -1 else 1 := by
    cases u <;> cases v <;> simp [had]
  have inj (u v : Bool) : (if u then 1 else 0 : ZMod 2) = (if v then 1 else 0) ↔ u = v := by revert u v; decide
  rw [QGate.on_hadamard]
  simp [Apx.conj, Apx.exact, Crypto.piKron, bits, one_apply, funext_iff, this, inj]

/-- The gates of `fourierS` for one coordinate; the reversal of the digits consists of controlled-NOT gates. -/
private theorem dft₁ (hl : l ≤ 4) (rev : Made (gateSet 𝒢.Gate) 6 (funMatrix fun x : Fin l → Bool => x ∘ Fin.rev)) :
    Made (gateSet 𝒢.Gate) 38 ((dft₁ (2 ^ l)).submatrix (ofDigits l) (ofDigits l)) := by
  refine (rev.mul (prodRev (bits l) fun s => round h𝒢 (phaseGate Unit) hl s.rev)).congr (by simp; omega) ?_
  have e : (digits l Unit).symm ∘ bits l = fun x _ => ofDigits l x := by
    ext x
    simp [digits, bits, Bits.val, ofDigits, apply_ite ZMod.val, ZMod.val_one, -ZMod.natCast_val]
  calc _ = (ByBits.fourierOf (powersApx (phaseGate Unit))).ideal.submatrix ((digits l Unit).symm ∘ bits l)
          ((digits l Unit).symm ∘ bits l) := by
        have : (funMatrix fun x : Fin l → Bool => x ∘ Fin.rev) =
            (funMatrix fun x => x ∘ Fin.rev).submatrix (bits l) (bits l) :=
          Matrix.ext fun _ _ => if_congr (bits l).injective.eq_iff.symm rfl rfl
        rw [this, submatrix_mul_equiv]
        simp only [ByBits.fourierOf, Apx.conj, submatrix_submatrix, ← comp_assoc, Equiv.self_comp_symm, id_comp]
        rfl
    _ = _ := by
      ext
      simp [ByBits.ideal_fourierOf (twiddles_powersApx _ hl), e, fourierMatrix_eq_piKron, Crypto.piKron]

end Made

/-- PAPER. After Definition 37.4: the quantum Fourier transform of `S` is a product of a bounded number of gates for
each coordinate. The binary digit `a` of the coordinate `t` stands on the qubit `place (t, a)`. -/
theorem exists_circuit_dftS {𝒢 : GateSet} (h𝒢 : 𝒢.Elementary) {w : ℕ} (place : J × Fin 4 ⊕ J' × Fin 2 ≃ Fin w) :
    let read (x : BitVec w) : Sg J J' := (fun t => ∑ a : Fin 4, if x[place (.inl (t, a))] then 2 ^ (a : ℕ) else 0,
      fun t => ∑ a : Fin 2, if x[place (.inr (t, a))] then 2 ^ (a : ℕ) else 0)
    ∃ C : List (Placed w 𝒢.Gate), C.length ≤ 38 * (Fintype.card J + Fintype.card J') ∧
      circuitOperator C = (dftS J J').submatrix read read := by
  have c {l} := @Made.cnot (Fin l) _ _ _ h𝒢
  have four := Made.dft₁ h𝒢 (l := 4) le_rfl <| ((((((c 0 3).mul (c 3 0)).mul (c 0 3)).mul (c 1 2)).mul (c 2 1)).mul
    (c 1 2)).congr le_rfl (by simp only [funMatrix_mul]; exact congrArg _ (funext (by decide +kernel)))
  have two := Made.dft₁ h𝒢 (l := 2) (by omega) <| (((c 0 1).mul (c 1 0)).mul (c 0 1)).congr (by omega)
    (by simp only [funMatrix_mul]; exact congrArg _ (funext (by decide +kernel)))
  have all := ((four.kron (J := J)).kronecker (two.kron (J := J'))).congr le_rfl
    (U' := (dftS J J').submatrix Sg.ofBits Sg.ofBits)
    (by rw [dftS_eq, fourierMatrix_eq_piKron, fourierMatrix_eq_piKron]; rfl)
  obtain ⟨C, len, op⟩ := (all.lift place.toEmbedding).exists_placed
  refine ⟨C, len.trans_eq (by ring), op.trans (Matrix.ext fun y x => ?_)⟩
  exact (lift_qubits_apply ..).trans (ite_eq_left fun j hj => (hj (place.surjective j)).elim)

end Gates

end QL.Four
