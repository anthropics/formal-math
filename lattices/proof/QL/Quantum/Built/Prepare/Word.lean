/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.Quantum.Uniform.Rules
public import QL.Data.Real.Trig
public import QL.Quantum.GateSets.Solovay.Net
public import QL.Quantum.GateSets.Solovay.Reduction
import QL.Data.Real.Complex
public import QL.Quantum.Uniform.Op
import QL.Num.ZMod.Basic

/-! # The Solovay-Kitaev algorithm for one qubit of the machine

The algorithm of [vMW12] Theorem 4.3 for the gates H, T and T⁻¹, with the explicit net; its output as a circuit. -/

public section

namespace QL

open Crypto Matrix Ket Real VMW12
open scoped Matrix.Norms.L2Operator

theorem Poly.only {Γ : Ctx} {α : Type} [Enc α] {x : Γ.ι → Fin 1 → α} (h : Poly Γ x) : Poly Γ fun i => x i 0 :=
  h.app (j := fun _ => 0) (.const _)

theorem Poly.single {Γ : Ctx} {α : Type} [Enc α] {a : Γ.ι → α} (h : Poly Γ a) :
    Poly Γ fun i (_ : Fin 1) => a i := by poly

namespace OneQubit

/-- `exp (2πi θ)` within `2 · 2^(-k)`. -/
@[expose] noncomputable def phaseQ (k : ℕ) (θ : ℚ) : QI := ⟨cosQ k θ, sinQ k θ⟩

/-- The gates within `2^(-p)`. -/
@[expose] noncomputable def Letter.approx (p : ℕ) : Letter → Mat (Fin 2)
  | .h => (sqrtQ (p + 2) (1 / 2) : QI) • !![1, 1; 1, -1]
  | .t => !![1, 0; 0, phaseQ (p + 2) (1 / 8)]
  | .tInv => !![1, 0; 0, phaseQ (p + 2) (-1 / 8)]

/-- The number of binary places that the algorithm needs for the error `2^(-n)`. -/
@[expose] def places (n : ℕ) : ℕ := phaseBits 2 longest n

/-- What the algorithm is given on the gates; `ε*` is `ε₀ - 3 ε₀ / c`, the largest value that [vMW12] Claim 4.12
admits. -/
@[expose] noncomputable def kit (n : ℕ) : PhaseKit (Fin 2) Letter where
  frame := ⟨Fin.val, 0, !![1, 1; 1, -1]⟩
  labels := [.h, .t, .tInv]
  net := net
  bound := longest
  radius := 61 / 32768
  adj := Letter.inv
  gate := Letter.approx (places n)

/-- The word for the operator that `A` approximates, with the error `2^(-n)` up to a phase. -/
@[expose] noncomputable def compile (n : ℕ) (A : Mat (Fin 2)) : List Letter := (kit n).compile n A

theorem longest_eq : longest = 193546 := by rw [longest, steps_def]

theorem norm_phaseQ_sub_le (k : ℕ) (θ : ℚ) : ‖(phaseQ k θ).toC - ee θ‖ ≤ 2 * 2⁻¹ ^ k :=
  calc _ ≤ |cosQ k θ - cos (2 * π * θ)| + |sinQ k θ - sin (2 * π * θ)| := by
        simpa [phaseQ, ee_re, ee_im] using Complex.norm_le_abs_re_add_abs_im ((phaseQ k θ).toC - ee θ)
    _ ≤ 2⁻¹ ^ k + 2⁻¹ ^ k := add_le_add (abs_cosQ_sub_le ..) (abs_sinQ_sub_le ..)
    _ = 2 * 2⁻¹ ^ k := (two_mul _).symm

theorem norm_val_sub_le {p : ℕ} {A : Mat (Fin 2)} {U : Op}
    (h : ∀ j k, ‖(A j k).toC - U j k‖ ≤ 2 * 2⁻¹ ^ (p + 2)) : ‖val A - U‖ ≤ 2⁻¹ ^ p := by
  refine (norm_le_card_mul (by positivity) h).trans_eq ?_
  rw [Fintype.card_fin, pow_add]
  push_cast
  ring

private theorem norm_approx_sub_le (p : ℕ) (g : Letter) : ‖val (g.approx p) - g.mat‖ ≤ 2⁻¹ ^ p := by
  have root : ‖(sqrtQ (p + 2) (1 / 2) : ℂ) - (√2 : ℂ)⁻¹‖ ≤ 2 * 2⁻¹ ^ (p + 2) := by
    have near : |sqrtQ (p + 2) (1 / 2) - (√2)⁻¹| ≤ 2⁻¹ ^ (p + 2) := by simpa using abs_sqrtQ_sub_le (p + 2) (1 / 2)
    exact_mod_cast near.trans (le_mul_of_one_le_left (by positivity) one_le_two)
  have eighth : ee (1 / 8 : ℚ) = Lang.ω₈ := (congrArg Complex.exp (by push_cast; ring)).trans exp_eighth
  have back : ee (-1 / 8 : ℚ) = star Lang.ω₈ := by
    rw [← eighth, Complex.star_def, conj_ee]
    congr 1
    push_cast
    ring
  have forth := eighth ▸ norm_phaseQ_sub_le (p + 2) (1 / 8)
  have back := back ▸ norm_phaseQ_sub_le (p + 2) (-1 / 8)
  refine norm_val_sub_le fun j k => ?_
  cases g <;> fin_cases j <;> fin_cases k <;>
    simp_all [Letter.approx, Letter.mat, had, tee, neg_add_eq_sub, norm_sub_rev (√2 : ℂ)⁻¹]

private theorem valid_kit (n : ℕ) : (kit n).Valid Letter.mat where
  frame := ⟨Fin.val_injective, fun j => by simpa [kit] using j.2, by simp only [kit]; decide +kernel,
    by simp only [kit]; decide +kernel⟩
  all g := by cases g <;> simp [kit]
  adj := Letter.mat_inv
  ne_nil := ne_nil_of_mem_net
  short := length_le_of_mem_net
  dense := by simpa [kit] using netUpToPhase_net
  radius := by norm_num [kit, epsZero, cConst, lgDim]

theorem near_compile {n : ℕ} {A : Mat (Fin 2)} {U : unitaryGroup (Fin 2) ℂ} (h : ‖val A - U‖ ≤ 2⁻¹ ^ places n) :
    NearUpToPhase (2⁻¹ ^ n) U (wordProd Letter.mat (compile n A)).1 :=
  PhaseKit.near_compile (valid_kit n) (norm_approx_sub_le _) h

/-- The length of the word is polynomial in `n`. -/
theorem length_compile_le (n : ℕ) (A : Mat (Fin 2)) : (compile n A).length ≤ 9 * (n + 1) ^ 6 * 193546 :=
  longest_eq ▸ PhaseKit.length_compile_le length_le_of_mem_net

section
variable {Γ : Ctx} {n : Γ.ι → ℕ}

theorem polyU_places (hn : PolyU Γ n) : PolyU Γ fun i => places (n i) := un_phaseBits (.un_const 2) poly_longest hn

derive_poly phaseQ given unary k

private derive_poly Letter.approx given unary p

private instance : Enc.Injective Letter := ⟨fun g g' => by cases g <;> cases g' <;> decide⟩

/-- The word is computed in polynomial time. -/
theorem poly_compile (hn : PolyU Γ n) {A : Γ.ι → Mat (Fin 2)} (hA : Poly Γ A) {U : Γ.ι → unitaryGroup (Fin 2) ℂ}
    (near : ∀ i, ‖val (A i) - U i‖ ≤ 2⁻¹ ^ places (n i)) : Poly Γ fun i => compile (n i) (A i) := by
  have hp := polyU_places hn
  have given : PhaseKit.Given Γ fun i => kit (n i) :=
    { frame := .const _, labels := .const _, net := poly_net, bound := poly_longest,
      radius := .const _, adj := by poly [kit], gate := by poly [kit] }
  have short (i) := length_compile_le (n i) (A i)
  have small : PBd Γ fun i => leafCount (compile (n i) (A i)) := by size
  exact (PhaseKit.poly_compile given hn hA (fun _ => valid_kit _) (fun _ => norm_approx_sub_le _) near).resize small

end

attribute [irreducible] compile

/-- The gates of the machine for a letter. -/
@[expose] def Letter.circ : Letter → Circ (Fin 1)
  | .h => [.h 0]
  | .t => [.t 0]
  | .tInv => .replicate 7 (.t 0)

theorem wf_flatMap_circ [Extra] (w : List Letter) : Circ.WF (w.flatMap Letter.circ) :=
  .flatMap fun g _ => by cases g <;> simp [Letter.circ, Circ.WF, Gate.WF]

/-- The basis states of one qubit. -/
@[expose] def qubitBasis : ZMod 2 ≃ (Fin 1 → Bool) := (finTwoEquiv : ZMod 2 ≃ Bool).trans (Equiv.funUnique ..).symm

private theorem Letter.op_eq (g : Letter) : g.op = g.mat.1 := by
  have inverse : Complex.exp (-(π / 4 * .I)) = star Lang.ω₈ := by simp [← exp_eighth, ← Complex.exp_conj, map_ofNat]
  have adjoint : star !![1, 0; 0, Lang.ω₈] = !![1, 0; 0, star Lang.ω₈] := by
    ext x y
    fin_cases x <;> fin_cases y <;> simp
  ext x y
  cases g <;> obtain rfl | rfl := ZMod.two_cases x <;> obtain rfl | rfl := ZMod.two_cases y <;>
    simp [Letter.op, Letter.mat, had, tee, Ket.had, exp_eighth, inverse, adjoint] <;> rfl

theorem wordOp_eq (w : List Letter) : wordOp w = (wordProd Letter.mat w).1 :=
  ((wordProd_eq_foldl ..).symm.trans (congrArg (wordProd · w) (funext Letter.op_eq))).trans
    (map_wordProd Letter.mat (F := Subtype.val) rfl (fun _ _ => rfl) w).symm

theorem isUnitary_wordOp (w : List Letter) : IsUnitary (wordOp w) := wordOp_eq w ▸ (wordProd Letter.mat w).2.1

private theorem gatesOp_circ [Extra] (g : Letter) : (gatesOp g.circ).submatrix qubitBasis qubitBasis = wordOp [g] := by
  have inverse : star !![1, 0; 0, Lang.ω₈] = !![1, 0; 0, Lang.ω₈ ^ 7] := by
    ext x y
    fin_cases x <;> fin_cases y <;> simp [← star_ω₈]
  ext x y
  cases g <;> obtain rfl | rfl := ZMod.two_cases x <;> obtain rfl | rfl := ZMod.two_cases y <;>
    simp [Letter.circ, gatesOp, Gate.op, diagonal_pow, qubitBasis, finTwoEquiv, wordOp_eq, wordProd, inverse,
      Letter.mat, had, tee, -List.reduceReplicate] <;> rfl

theorem gatesOp_flatMap_circ [Extra] (w : List Letter) :
    (gatesOp (w.flatMap Letter.circ)).submatrix qubitBasis qubitBasis = wordOp w := by
  rw [gatesOp, wordProd_flatMap, submatrix_wordProd]
  exact (congrArg (wordProd · w) (funext fun g => (gatesOp_circ g).trans (mul_one _))).trans (wordProd_eq_foldl ..)

/-- A word that is computed from the parameters is written out. -/
theorem qop_wordOp [Extra] {Q : QCtx} (hQ : Q.Ok) {w : Q.par.ι → List Letter} (hw : Poly Q.par w) :
    QOp Q fun j => wordOp (w (Q.π j)) := by
  have gates : Poly Q.par fun i => (w i).flatMap Letter.circ := by poly [Letter.circ]
  exact ((QOp.gates hQ (.un_const 1) gates fun _ => wf_flatMap_circ _).conj (.zmod (.const 2))
    (e := fun _ => qubitBasis) Poly.var.bitEquiv.single Poly.var.only.bitEquiv_symm).congr
    fun _ => gatesOp_flatMap_circ _

end OneQubit

end QL
