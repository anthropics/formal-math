/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P02.QWords
public import QL.Quantum.Texts.Gates.Kit
import Batteries.Data.BitVec.Lemmas
import QL.Close.Party.Code

/-! # The controlled rotations and phase shifts over a set of gates for which a kit fits

With nets, the algorithm of vMW12 Theorem 4.3 is applied to the gate on two qubits. -/

public section

namespace QL

open Crypto Quantum Matrix Ket Real Gates VMW12
open scoped Kronecker Matrix.Norms.L2Operator

namespace P02

/-- The controlled rotation or (`shift`) the controlled phase shift by `2π angle`. -/
private structure Turn : Type where
  shift : Bool
  angle : ℚ

namespace Turn

@[fields] private instance : Enc Turn := ⟨fun g => enc (g.shift, g.angle)⟩

private instance : Gates Turn := ⟨fun _ => 2, fun _ _ => false⟩

private noncomputable def ideal (g : Turn) : Matrix Two Two ℂ :=
  bif g.shift then diagonal fun x => if x = (1, 1) then Complex.exp ((2 * π * g.angle : ℝ) * .I) else 1
  else Ket.ctl fun c => if c = 1 then ByBits.rotBy (2 * π * g.angle) else 1

/-- The bit `0` is the control. -/
@[expose] def bits : BitVec 2 ≃ Two where
  toFun x := (if x[0] then 1 else 0, if x[1] then 1 else 0)
  invFun x := .ofFnLE ![(finTwoEquiv : ZMod 2 ≃ Bool) x.1, (finTwoEquiv : ZMod 2 ≃ Bool) x.2]
  left_inv := by decide
  right_inv := by decide

private noncomputable instance : Gates.Matrices Turn := ⟨fun g => g.ideal.submatrix bits bits⟩

private theorem isUnitary_ideal (g : Turn) : IsUnitary g.ideal := by
  obtain ⟨_ | _, θ⟩ := g <;> simp only [ideal, cond]
  · refine isUnitary_ctl fun c => ?_
    split
    exacts [ByBits.isUnitary_rotBy _, .one]
  · refine isUnitary_diagonal fun x => ?_
    split
    exacts [Complex.norm_exp_ofReal_mul_I _, norm_one]

private instance : Lawful Turn :=
  ⟨fun g => Matrix.mem_unitaryGroup_iff'.2 (g.isUnitary_ideal.submatrix _), nofun⟩

/-- The real and imaginary part of an entry, for the cosine `c` and the sine `s` of the angle. -/
private def entry {K : Type} [Ring K] (shift : Bool) (c s : K) (x y : ℕ) : K × K :=
  if x = 3 ∧ y = 3 then (c, if shift then s else 0) else if shift then (if x = y then 1 else 0, 0)
  else if x = 1 ∧ y = 1 then (c, 0) else if x = 3 ∧ y = 1 then (s, 0) else if x = 1 ∧ y = 3 then (-s, 0)
  else (if x = y then 1 else 0, 0)

private noncomputable def digits (i : Entry Turn) : ℚ × ℚ :=
  entry i.1.1.shift (cosQ (i.2 + 1) i.1.1.angle) (sinQ (i.2 + 1) i.1.1.angle) i.1.2.1.toNat i.1.2.2.toNat

private def inv (g : Turn) : Turn := ⟨g.shift, -g.angle⟩

/-- There are four strings of two bits. -/
private theorem four (x : BitVec 2) : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by decide +revert

/-- The entries of the gate, by the cosine and the sine of its angle. -/
private theorem ideal_bits (g : Turn) (x y : BitVec 2) : g.ideal (bits x) (bits y) =
    ⟨(entry g.shift (cos (2 * π * g.angle)) (sin (2 * π * g.angle)) x.toNat y.toNat).1,
      (entry g.shift (cos (2 * π * g.angle)) (sin (2 * π * g.angle)) x.toNat y.toNat).2⟩ := by
  obtain ⟨_ | _, θ⟩ := g <;> obtain rfl | rfl | rfl | rfl := four x <;> obtain rfl | rfl | rfl | rfl := four y <;>
    first
    | exact rfl
    | exact (Complex.ofReal_neg _).symm
    | exact Complex.ext (Complex.exp_ofReal_mul_I_re _) (Complex.exp_ofReal_mul_I_im _)

/-- An entry changes by no more than the cosine and the sine do. -/
private theorem entry_near {c s ε : ℝ} {c' s' : ℚ} (cosine : |c - c'| ≤ ε) (sine : |s - s'| ≤ ε) (shift x y) :
    |(entry shift c s x y).1 - (entry shift c' s' x y).1| ≤ ε ∧
      |(entry shift c s x y).2 - (entry shift c' s' x y).2| ≤ ε := by
  have nonneg : 0 ≤ ε := (abs_nonneg _).trans cosine
  have opposite : |-s + s'| ≤ ε := by rwa [neg_add_eq_sub, abs_sub_comm]
  unfold entry
  split_ifs <;> simp [cosine, sine, nonneg, opposite]

private theorem describes : Describes digits inv := by
  refine ⟨fun g x y j => ?_, fun _ => rfl, fun ⟨shift, θ⟩ x y => ?_⟩
  · have cosine := (abs_sub_comm ..).trans_le (abs_cosQ_sub_le (j + 1) g.angle)
    have sine := (abs_sub_comm ..).trans_le (abs_sinQ_sub_le (j + 1) g.angle)
    have near := entry_near cosine sine g.shift (BitVec.toNat x) (BitVec.toNat y)
    refine (Complex.norm_le_abs_re_add_abs_im _).trans (le_of_le_of_eq (b := 2⁻¹ ^ (j + 1) + 2⁻¹ ^ (j + 1)) ?_
      (by ring))
    change |(ideal _ (bits x) (bits y) - _).re| + |(ideal _ (bits x) (bits y) - _).im| ≤ _
    rw [ideal_bits]
    exact add_le_add near.1 near.2
  · change ideal _ (bits x) (bits y) = star (ideal _ (bits y) (bits x))
    rw [ideal_bits, ideal_bits]
    simp only [inv, Rat.cast_neg, mul_neg, cos_neg, sin_neg]
    generalize cos _ = c
    generalize sin _ = s
    cases shift <;> obtain rfl | rfl | rfl | rfl := four x <;> obtain rfl | rfl | rfl | rfl := four y <;>
      first
      | exact Complex.ext rfl neg_zero.symm
      | exact Complex.ext (neg_neg _) neg_zero.symm
      | exact rfl

private theorem effective : Effective digits inv := by
  constructor
  · let Γ := Ctx.given fun i : Entry Turn => (i.1.1, i.1.2.1.toNat, i.1.2.2.toNat, UnaryNumber.mk i.2)
    have given : Poly Γ fun i : Entry Turn => (i.1.1, i.1.2.1.toNat, i.1.2.2.toNat, UnaryNumber.mk i.2) := .given
    have places : PolyU Γ fun i : Entry Turn => i.2 + 1 := Poly.un_succ given.snd.snd.snd
    have shift := poly_shift given.fst
    have cosine := Poly.cosQ places (poly_angle given.fst)
    have sine := Poly.sinQ places (poly_angle given.fst)
    unfold digits entry
    poly
  · have given : Poly (.given fun g : Turn => g) fun g : Turn => g := .given
    exact ((poly_shift given).mk (poly_angle given).rat_neg).of_enc fun _ => rfl

/-- The gate on the first two of `s + 2` qubits. -/
private def onFirst (s : ℕ) (g : Turn) : Placed (s + 2) Turn :=
  ⟨g, Fin.castLE (Nat.le_add_left 2 s), Fin.castLE_injective _⟩

private theorem op_onFirst (s : ℕ) (g : Turn) :
    let e := (turnWires s).trans (bitsEquiv _).symm
    (onFirst s g).operator.submatrix e e = g.ideal ⊗ₖ 1 := by
  intro e
  have picked x : bits (pick (onFirst s g).qubit (e x)) = x.1 := by
    have read (b : ZMod 2) : (if (finTwoEquiv : ZMod 2 ≃ Bool) b then 1 else 0) = b := by decide +revert
    simp [bits, onFirst, e, pick, turnWires, bitsEquiv, BitVec.getElem_ofFnLE, read]
  have agree x y : AgreeOff (onFirst s g).qubit (e x) (e y) ↔ x.2 = y.2 := by
    simp only [AgreeOff, Fin.forall_fin_succ (n := s + 1), Fin.forall_fin_succ (n := s), funext_iff]
    have bit (z : Two × Bits s) (i : Fin s) : (e z)[i.succ.succ] = (finTwoEquiv : ZMod 2 ≃ Bool) (z.2 i) :=
      BitVec.getElem_ofFnLE ..
    have later (i : Fin s) (j : Fin 2) : (onFirst s g).qubit j ≠ i.succ.succ :=
      Fin.ne_of_val_ne (j.2.trans_le (Nat.le_add_left 2 i)).ne
    simp only [bit]
    exact ⟨fun h i => finTwoEquiv.injective (h.2.2 i (later i)), fun h =>
      ⟨fun off => (off (0 : Fin 2) rfl).elim, fun off => (off (1 : Fin 2) rfl).elim, fun i _ => congrArg _ (h i)⟩⟩
  ext x y
  change (if _ then ideal g (bits _) (bits _) else 0) = _
  simp [picked, agree, one_apply]

end Turn

open Turn

private theorem approximates_of_near {A N B : Type} [Fintype A] [DecidableEq A] [Fintype N] [DecidableEq N] [Zero N]
    [Fintype B] [DecidableEq B] {U V : Matrix B B ℂ} {U₀ : Matrix A A ℂ} {ε : ℝ} (near : NearUpToPhase ε U V)
    (unitary : IsUnitary V) (e : A × N ≃ B) (same : U.submatrix e e = U₀ ⊗ₖ 1) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ Approximates (V.submatrix e e) (z • U₀) ε := by
  obtain ⟨z, hz, near⟩ := same ▸ near.symm.submatrix e.injective e.injective
  refine ⟨z, hz, approximates_iff.2 ⟨unitary.submatrix _, fun φ => ?_⟩⟩
  simpa [sub_mulVec, ← smul_kronecker, kronecker_mulVec_tensorOfTwo, knorm, -mulVec_single]
    using knorm_le_of_norm_le near (tensorOfTwo φ (ket 0))

/-- The nets give the words in one step. -/
private theorem Turns.exists_compiled {G : Type} [Gates G] [Gates.Matrices G] [Lawful G] [Enc G] [Enc.Injective G]
    [Spelling G] {E : HEnv} [Spelling.Sound G E] [Spelling.Polys G] [HMode] [Phase] [Hosts G] {s n : ℕ}
    (wires : s + 2 = n) {N : Net n G} {f inv} {h : Describes f inv} (valid : N.Valid h) (fast : Effective f inv)
    (known : Poly.Constant N) (hs : PolyU.Constant s) :
    ∃ (_ : Turns) (W : _), Turns.Worded E W := by
  subst wires
  let gate (k : Bool) (d : ℕ) : Turn := ⟨k, (bif k then -1 else 1) / 2 ^ d⟩
  let word k e d := N.compile h Turn.digits e (onFirst s (gate k d))
  let W k e d : HCirc (Fin (s + 2)) (Fin 0) := .of ((word k e d).flatMap Placed.hgates)
  let U k e d := ((W k e d).op E).submatrix (turnWires s) (turnWires s)
  have near k e d : ∃ z : ℂ, ‖z‖ = 1 ∧ Approximates (U k e d) (z • (gate k d).ideal) (2⁻¹ ^ e) := by
    simpa only [U, W, HCirc.op_hgates, submatrix_submatrix] using! approximates_of_near
      (valid.near_compile describes e (onFirst s (gate k d))) (circuitOp_isUnitary _) _ (op_onFirst s _)
  have rot d : (gate false d).ideal = ctlRot d := by simp [gate, ideal, ctlRot_eq, div_eq_mul_inv]
  have shift d : (gate true d).ideal = ctlShift d := by
    refine congrArg diagonal (funext fun x => if_congr .rfl (congrArg _ ?_) rfl)
    simp [gate]
    ring
  let τ : Turns := ⟨s, U false, U true, fun e d => rot d ▸ near false e d, fun e d => shift d ▸ near true e d⟩
  refine ⟨τ, W, hs, fun {Γ k e d} hk he hd => ?_, fun _ _ _ _ _ => ?_, fun _ _ => rfl, fun _ _ => rfl⟩
  · have angle : Poly Γ fun i => ((bif k i then -1 else 1) / 2 ^ d i : ℚ) :=
      (hk.cond_bool (.const _) (.const _)).rat_div ((Poly.const 2).rat_pow hd)
    have target : Poly Γ fun i => onFirst s (gate (k i) (d i)) :=
      ((hk.mk angle).mk (.const ([0, 1] : List ℕ))).of_enc fun _ => rfl
    have gates : Poly Γ fun i => (word (k i) (e i) (d i)).flatMap (Placed.hgates (ρ := Fin 0)) :=
      (Net.poly_compile fast describes effective (fun _ => valid) known he target).list_flatMap Poly.var.placed_hgates
    exact ⟨gates.hcirc_of, gates.cost_of⟩
  · exact HCirc.all_of.2 (List.forall_mem_flatMap.2 fun _ _ _ => Hosts.wf)

end P02

open P02

/-- With exact words the T gates of the circuits over the gates of the machine are replaced without an error. -/
private theorem GateSet.Table.Compiler.worded {𝒢 : GateSet} {T : 𝒢.Table} {v : BinaryTree} {digits}
    (h : T.Compiler v digits) (known : Poly.Constant T) [Letters 𝒢.Gate] [Equipped 𝒢.Gate] :
    ∃ (_ : Turns) (W : _),
      Turns.Worded (mode := HMode.plain.gates 𝒢.Gate) (ph := .none) (Letters.env 𝒢.Gate) W := by
  let _ := HMode.plain.gates 𝒢.Gate
  let _ := Phase.none
  rcases digits with _ | ⟨P, P₀⟩
  · exact Turns.exists_worded _
  obtain ⟨N, f, f₀, valid, written, fast, -⟩ := h
  have nets : Poly.Constant N := (Poly.const v).of_enc fun _ => written.symm
  exact Turns.exists_compiled (s := N.s - 1) (by have := valid.two; omega) valid.down
    ⟨fast.poly, (Table.poly_inv known).app .given⟩ (Nets.poly_down nets) ((Nets.polyU_s nets).un_sub (.un_const 1))

theorem Kit.Fits.turned {kit : Kit} {𝒢 : GateSet} (fits : kit.Fits 𝒢) :
    ∃ _ : Letters 𝒢.Gate, Equipped 𝒢.Gate ∧ ∃ (_ : Turns) (W : _),
      Turns.Worded (mode := HMode.plain.gates 𝒢.Gate) (ph := .none) (Letters.env 𝒢.Gate) W := by
  obtain ⟨letters, equipped⟩ := fits.equipped
  obtain ⟨T, -, written, compiler⟩ := fits
  exact ⟨letters, equipped, compiler.worded ((Poly.const kit.table.hd).of_enc fun _ => written.symm)⟩

/-- A set of gates with words for the controlled rotations and phase shifts. -/
class Gates.Turned (G : Type) [Gates G] [Gates.Matrices G] [Lawful G] [Enc G] : Prop where
  exists_words : ∃ _ : Letters G, Equipped G ∧ ∃ (_ : Turns) (W : _),
    Turns.Worded (mode := HMode.plain.gates G) (ph := .none) (Letters.env G) W

instance Gates.Turned.kitted {G : Type} [Gates G] [Gates.Matrices G] [Lawful G] [Enc G] [Turned G] : Kitted G :=
  have ⟨letters, equipped, _⟩ := exists_words (G := G)
  ⟨letters, equipped⟩

theorem Kit.Fits.turning {kit : Kit} {𝒢 : GateSet} (fits : kit.Fits 𝒢) : Turned 𝒢.Gate := ⟨fits.turned⟩

end QL
