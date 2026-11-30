/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Data.Basic.Enc
import QL.Data.Matrix.Det
import QL.Num.Round.Powers
import QL.P01.DecoderCircuit.Sizes
import QL.Data.Height.Integer
import QL.Data.ZModule.Hermite
import QL.Data.Arith.Digits
import QL.Algo.Lattice.Rat.Plane
public import QL.P01.Decoder.Lattices
import QL.Analysis.Operator.Form

/-! # The classical computations of the decoder take polynomial time (Propositions 6.3 and 27.1, Steps 1 and 2) -/

public section

namespace QL.Poly

open Matrix QL.Decoder

variable {Γ : Ctx} {m : Γ.ι → ℕ} {G W : ∀ i, Matrix (Fin (m i)) (Fin (m i)) ℤ} {t : ∀ i, Fin (m i) → ℚ}
  {j q : Γ.ι → ℕ} {τ : Γ.ι → ℚ}

private theorem den (hm : PolyU Γ m) : Poly Γ fun i => den (m i) := by poly [Decoder.den]

@[poly] theorem un_den (hm : PolyU Γ m) : PolyU Γ fun i => Decoder.den (m i) :=
  .of_bd (den hm) ((((PBd.const 48).mul (hm.bd.mul hm.bd)).add (.const 1)).of_le fun i => den_le_succ (m i))

@[poly] theorem un_runs {ε : Γ.ι → ℚ} (hε : Poly Γ ε) : PolyU Γ fun i => Decoder.runs (ε i) :=
  .resize_un (un_clog (const 4) hε.rat_inv.rat_natCeil)
    ((Brief.of_poly hε).inv.ceilLog.of_le fun _ =>
      (Nat.clog_anti_left one_lt_two (by decide)).trans_eq (ceilLog_eq _).symm)

@[poly] theorem generator {P : ∀ i, Submodule ℤ (Fin (m i + 1) → ℤ)} (hP : Poly Γ P) :
    Poly Γ fun i => generator (P i) := by
  unfold Decoder.generator
  have row : Poly Γ fun i => QL.hnfBasis 1 (P i) 0 := by poly
  poly

theorem firstError {l : ∀ i, List (Fin (m i) → ℚ)} (hG : Poly Γ G) (hl : Poly Γ l) :
    Poly Γ fun i => firstError (G i) (l i) :=
  hG.matrix_intCast.share fun hG => list_find? hl.weaken ((hG.weaken.quad var).rat_lt (const _)).decide

private theorem border {n : Γ.ι → ℤ} {p p' : ∀ i, Fin (m i) → ℤ} (hn : Poly Γ n) (hp : Poly Γ p) (hp' : Poly Γ p')
    (hG : Poly Γ G) : Poly Γ fun i => border (n i) (p i) (p' i) (G i) :=
  (hn.vecCons hp).vecCons (fun_map₂ (g := G) (φ := fun _ => Matrix.vecCons) hp' hG (var.fst.vecCons var.snd))

private theorem entry (hq : Poly Γ q) : Small Γ (fun _ => ℤ) fun i z => |z| ≤ q i := .int_abs_le hq.int_natCast

theorem kernelForm {p : ∀ i, Fin (m i) → ℤ} (hm : PolyU Γ m) (hq : Poly Γ q) (pos : ∀ i, 0 < q i)
    (hG : Poly Γ G) (hp : Poly Γ p) : Poly Γ fun i => kernelForm (q i) (p i) :=
  have e := PolyEnum.fin (un_succ hm)
  (hnf e (hq.int_natCast.border (pi_zero (.fin hm) (const 0)) hp (((const 1).matrix_one (.fin hm)).resize_small
    (Small.like hG (.int_abs_le (const 1))) fun _ j k => by rw [one_apply]; split <;> simp))).resize_small
    (.finPi (un_succ hm).bd (.finPi (un_succ hm).bd (entry hq)))
    fun i => abs_kernelForm_le (pos i) _

theorem planeRound {μ : ∀ i, Matrix (Fin (m i)) (Fin (m i)) ℚ} {v : ∀ i, Fin (m i) → ℤ} {k : ∀ i, Fin (m i)}
    (hμ : Poly Γ μ) (ht : Poly Γ t) (hv : Poly Γ v) (hk : Poly Γ k) :
    Poly Γ fun i => planeRound (μ i) (t i) (v i) (k i) := by
  have index := hμ.enum_of_matrix
  poly [QL.planeRound]

/-- The data of the nearest plane algorithm. -/
theorem plane_data (hm : PolyU Γ m) (hq : Poly Γ q) (hG : Poly Γ G) (hW : Poly Γ W) (ht : Poly Γ t)
    (inverse : Poly Γ fun i => (ratM (G i))⁻¹) (form : ∀ i, Matrix.PosDef (G i)) (det : ∀ i, (W i).det ≠ 0) :
    (Poly Γ fun i => ratM (W i) * (ratM (G i))⁻¹ * (ratM (W i))ᵀ) ∧
      (∀ i k, gsSq (ratM (W i) * (ratM (G i))⁻¹ * (ratM (W i))ᵀ) k ≠ 0) ∧
      Poly Γ fun i => (q i : ℚ) • (ratM (G i) *ᵥ t i) ᵥ* (ratM (W i))⁻¹ :=
  have h1 : Poly Γ fun _ => (1 : ℚ) := const 1
  have e := PolyEnum.fin hm
  have hb := (hq.rat_natCast.leafCount.add
    ((((hG.leafCount.add ht.leafCount).add hm.bd).add hW.leafCount).add hm.bd)).add
    (.const 1)
  have gram : Poly Γ fun i => ratM (W i) * (ratM (G i))⁻¹ * (ratM (W i))ᵀ :=
    h1.matrix_mul e (h1.matrix_mul e hW.matrix_intCast inverse) (transpose e hW.matrix_intCast)
  have coords : Poly Γ fun i => (ratM (G i) *ᵥ t i) ᵥ* (ratM (W i))⁻¹ :=
    h1.vecMul e (h1.mulVec hG.matrix_intCast ht) hW.matrix_intCast.matrix_inv
  ⟨gram.resize_small
      (.matrix e e (.rat hG.leafCount ((hG.leafCount.add hW.leafCount).add hW.leafCount))) fun i j k => by
        rw [conj_apply]
        exact ⟨IntMatrix.den_bilin_inv_le .., (IntMatrix.abs_bilin_inv_le ..).trans (pow_le_pow_right₀ one_le_two (by
          gcongr <;> exact leafCount_apply_le ..))⟩,
    fun i => gsSq_ne_zero (rowsGram_eq (ratM (G i))⁻¹ (W i) ▸ posDef_rowsGram (form i).map_intCast.inv (det i)),
    (coords.pi_scale hq.rat_natCast).resize_small (.finPi hm.bd (.rat hb hb))
      fun _ _ => target_bits ..⟩

theorem reduced (ht : Poly Γ t) : Poly Γ fun i => reduced (t i) :=
  (ht.fun_map (φ := fun _ => Int.fract) var.rat_fract).resize
    ((ht.leafCount.mul (.const 7)).of_le fun _ => leafCount_reduced_le _)

namespace Choice

variable {C : ∀ i, Choice (m i)} (hm : PolyU Γ m) (hG : Poly Γ G) (hW : Poly Γ W) (hj : Poly Γ j)
  (hq : Poly Γ fun i => (C i).q) (hp : Poly Γ fun i => (C i).B *ᵥ (C i).p (W i))
  (hs : Poly Γ fun i => (C i).B *ᵥ G i *ᵥ (C i).v)
  (hB : Poly Γ fun i => (C i).B) (hv : Poly Γ fun i => (C i).v)
  (ht' : Poly Γ fun i => (C i).t' (G i) (W i)) (hx : Poly Γ fun i => (C i).x (G i) (W i) (j i))

include hj hv in
private theorem smul : Poly Γ fun i => (j i : ℤ) • (C i).v :=
  hj.int_natCast.share fun hj => hv.weaken.pi_smul (hj.weaken.int_mul var)

include hj hv ht' in
private theorem x : Poly Γ fun i => (C i).x (G i) (W i) (j i) :=
  ht'.pi_sub (Choice.smul hj hv).fun_intCast (var.fst.rat_sub var.snd)

include hq hj hp hs in
private theorem edge : Poly Γ fun i => (C i).edge (G i) (W i) (j i) :=
  fun_map₂ (φ := fun i (a b : ℤ) => a / (C i).q - j i * b) hp hs
    ((var.fst.int_div hq.int_natCast.weaken).int_sub (hj.int_natCast.weaken.int_mul var.snd))

include hq hj hp hs in
private theorem gram (hc : Poly Γ fun i => (C i).corner (G i) (W i) (j i))
    (block : Poly Γ fun i => (C i).B * G i * (C i).Bᵀ) : Poly Γ fun i => (C i).gram (G i) (W i) (j i) :=
  (Choice.edge hj hq hp hs).share fun he => hc.weaken.border he he block.weaken

include hm hW hx in
private theorem dual (block : Poly Γ fun i => W i * (C i).Bᵀ) : Poly Γ fun i => (C i).dual (G i) (W i) (j i) :=
  (const 1).border (pi_zero (.fin hm) (const 0))
    (((const 1).mulVec hW.matrix_intCast hx).fun_map (φ := fun _ => round) var.rat_round) block

include hm hB ht' hx in
private theorem cand {u : ∀ i, Fin (m i + 1) → ℤ} (ht : Poly Γ fun i => (C i).t) (hu : Poly Γ u) :
    Poly Γ fun i => (C i).cand (G i) (W i) (j i) (u i) :=
  have sum : Poly (Γ.all fun _ => ℚ × ℚ) fun p => p.2.1.1 + p.2.1.2 := var.fst.rat_add var.snd
  ((hx.pi_add ((const 1).vecMul (.fin hm) hu.fin_tail hB).fun_intCast sum).pi_add ht sum).pi_sub ht'
    (var.fst.rat_sub var.snd)

variable {p : ∀ i, Fin (m i) → ℤ} (hq' : Poly Γ q) (pos : ∀ i, 0 < q i)
  (hT : Poly Γ fun i => Decoder.kernelForm (q i) (p i))
include hq' pos hT

include hm hG in
private theorem B : Poly Γ fun i => (Decoder.kernelForm (q i) (p i)).submatrix Fin.succ Fin.succ :=
  (submatrix (.fin hm) (.fin hm) hT var.fin_succ var.fin_succ).resize_small (Small.like hG (entry hq'))
    fun i _ _ => abs_kernelForm_le (pos i) ..

include hm in
private theorem v : Poly Γ fun i => vecTail (Decoder.kernelForm (q i) (p i) 0) :=
  (hT.matrix_app fin_zero).fin_tail.resize_small (.finPi hm.bd (entry hq')) fun i _ => abs_kernelForm_le (pos i) ..

end Choice

variable (Γ G W) in
/-- The choices of Step 1 are at hand. -/
structure _root_.QL.Decoder.Choice.Known (C : ∀ i, Choice (m i)) : Prop where
  q : Poly Γ fun i => (C i).q
  τ : Poly Γ fun i => (C i).τ
  t : Poly Γ fun i => (C i).t
  B : Poly Γ fun i => (C i).B
  v : Poly Γ fun i => (C i).v
  t' : Poly Γ fun i => (C i).t' (G i) (W i)
  gram : Poly Γ fun i => (C i).B * G i * (C i).Bᵀ
  dual : Poly Γ fun i => W i * (C i).Bᵀ
  target : Poly Γ fun i => (C i).B *ᵥ (C i).p (W i)
  shift : Poly Γ fun i => (C i).B *ᵥ G i *ᵥ (C i).v

section
variable {C : ∀ i, Choice (m i)} (h : Choice.Known Γ G W C)
include h

local_rules [weaken] Decoder.Choice.Known

/-- The point `x_j`. -/
theorem _root_.QL.Decoder.Choice.Known.point (hj : Poly Γ j) : Poly Γ fun i => (C i).x (G i) (W i) (j i) :=
  Choice.x hj h.v h.t'

/-- The integer `b(x_j, x_j) + ϑ_j`. -/
theorem _root_.QL.Decoder.Choice.Known.corner (hG : Poly Γ G) (hx : Poly Γ fun i => (C i).x (G i) (W i) (j i)) :
    Poly Γ fun i => (C i).corner (G i) (W i) (j i) :=
  ((hG.matrix_intCast.quad hx).rat_add h.τ).rat_ceil

/-- The lattice `J_j` and its full-rank set, given a bound for their bit length. -/
theorem _root_.QL.Decoder.Choice.Known.lattice (hm : PolyU Γ m) (hW : Poly Γ W) (hj : Poly Γ j)
    (hx : Poly Γ fun i => (C i).x (G i) (W i) (j i)) (hc : Poly Γ fun i => (C i).corner (G i) (W i) (j i))
    {b : Γ.ι → ℕ} (hb : PBd Γ b)
    (le : ∀ i, leafCount ((C i).gram (G i) (W i) (j i), (C i).dual (G i) (W i) (j i)) ≤ b i) :
    Poly Γ fun i => ((C i).gram (G i) (W i) (j i), (C i).dual (G i) (W i) (j i)) :=
  ((Choice.gram hj h.q h.target h.shift hc h.gram).resize
    (hb.of_le fun i => (Nat.le_add_right ..).trans (le i))).mk
    ((Choice.dual hm hW hx h.dual).resize (hb.of_le fun i => (Nat.le_add_left ..).trans (le i)))

/-- The points `z = x + t - t'`, from `x_j` and the generators. -/
theorem _root_.QL.Decoder.Choice.Known.pointsAt (hm : PolyU Γ m) (hx : Poly Γ fun i => (C i).x (G i) (W i) (j i))
    {l : ∀ i, List (Fin (m i + 1) → ℤ)} (hl : Poly Γ l) : Poly Γ fun i => (l i).map ((C i).cand (G i) (W i) (j i)) :=
  .list_map hl (Choice.cand hm.weaken h.B.weaken h.t'.weaken hx.weaken h.t.weaken var)

end

variable (hm : PolyU Γ m) (hq : Poly Γ q) (hτ : Poly Γ τ) (hG : Poly Γ G) (hW : Poly Γ W) (ht : Poly Γ t)
  (pos : ∀ i, 0 < q i) (form : ∀ i, Matrix.PosDef (G i)) (det : ∀ i, (W i).det ≠ 0)

private theorem le_pow (q b : ℕ) : q ≤ 2 ^ (2 * (b + q.size) + 6) :=
  q.lt_size_self.le.trans (Nat.pow_le_pow_right two_pos (by omega))

include hm hq hG hW ht pos form det

/-- The integers `b(q t', e_i)`, from the coefficients of `q t'`. -/
theorem choice_p (hn : Poly Γ fun i => Decoder.plane (q i) (G i) (W i) (Decoder.reduced (t i))) :
    Poly Γ fun i => Decoder.plane (q i) (G i) (W i) (Decoder.reduced (t i)) ᵥ* W i :=
  have hb := (hG.mk (hW.mk ht)).leafCount.add (.size hq)
  ((const 1).vecMul (.fin hm) (hn.resize_small (.finPi hm.bd (.int_abs_le_two_pow (by poly)))
    fun i => plane_bits (form i) (det i) (Nat.le_add_right ..) (pos i) (le_pow ..)) hW).resize_small
    (.finPi hm.bd (.int_abs_le_two_pow (by poly)))
    fun i k => (choice_bits (τ := 0) (form i) (det i) (Nat.le_add_right ..) (pos i) (le_pow ..) k).1

/-- The point `t'`. -/
theorem choice_t' (inverse : Poly Γ fun i => (ratM (G i))⁻¹)
    (hp : Poly Γ fun i => Decoder.plane (q i) (G i) (W i) (Decoder.reduced (t i)) ᵥ* W i) :
    Poly Γ fun i => (q i : ℚ)⁻¹ • (ratM (G i))⁻¹ *ᵥ ratV
      (Decoder.plane (q i) (G i) (W i) (Decoder.reduced (t i)) ᵥ* W i) :=
  have h := (PBd.const 3).mul ((hG.mk (hW.mk ht)).leafCount.add (.size hq))
  (hq.rat_natCast.rat_inv.share fun hq =>
    ((const 1).mulVec inverse hp.fun_intCast).weaken.pi_scale hq).resize_small
    (.finPi hm.bd (.rat (h.add (.const 6)) (h.add (.const 2))))
    fun i k => (choice_bits (τ := 0) (form i) (det i) (Nat.le_add_right ..) (pos i) (le_pow ..) k).2

omit ht form det in
/-- The products of the basis of `Λ'` with itself, the `χ_i`, `q t'` and `v`. -/
theorem choice_blocks {p : ∀ i, Fin (m i) → ℤ} (hp : Poly Γ p) (hT : Poly Γ fun i => Decoder.kernelForm (q i) (p i)) :
    let B i := (Decoder.kernelForm (q i) (p i)).submatrix Fin.succ Fin.succ
    let v i := vecTail (Decoder.kernelForm (q i) (p i) 0)
    Poly Γ fun i => (B i * G i * (B i)ᵀ, W i * (B i)ᵀ, B i *ᵥ p i, B i *ᵥ G i *ᵥ v i) := by
  intro B v
  have basis : Poly Γ B := Choice.B hm hG hq pos hT
  have e := PolyEnum.fin hm
  have one : Poly Γ fun _ => (1 : ℤ) := const 1
  have generator : Poly Γ v := Choice.v hm hq pos hT
  have columns := transpose e basis
  have products := one.mulVec hG generator
  exact (one.matrix_mul e (one.matrix_mul e basis hG) columns).mk ((one.matrix_mul e hW columns).mk
    ((one.mulVec basis hp).mk (one.mulVec basis products)))

omit hW ht form det in
include hτ in
/-- The choices, from the values that Step 1 computes. -/
theorem known_choice (ht₀ : Poly Γ fun i => Decoder.reduced (t i))
    (hT : Poly Γ fun i => Decoder.kernelForm (q i) ((choice (q i) (τ i) (G i) (W i) (t i)).p (W i)))
    (held : let C i := choice (q i) (τ i) (G i) (W i) (t i)
      Poly Γ fun i => ((C i).t' (G i) (W i), (C i).B * G i * (C i).Bᵀ, W i * (C i).Bᵀ, (C i).B *ᵥ (C i).p (W i),
        (C i).B *ᵥ G i *ᵥ (C i).v)) :
    Choice.Known Γ G W fun i => choice (q i) (τ i) (G i) (W i) (t i) :=
  have blocks := held.snd
  ⟨hq, hτ, ht₀, Choice.B hm hG hq pos hT, Choice.v hm hq pos hT, held.fst, blocks.fst, blocks.snd.fst,
    blocks.snd.snd.fst, blocks.snd.snd.snd⟩

end QL.Poly
