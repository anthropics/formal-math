/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.Four.Stage.Apx
public import QL.P01.Four.Groups.Rows
import QL.P01.Four.Groups.Conversion
public import QL.P01.Stab.Sieve
import QL.P01.Four.Groups.Core
import QL.P01.Four.Stage.PolyStage
import QL.Num.Logs.Basic

/-! # The preparation circuits of Theorem 37.13: Steps 2 to 4 of the proof -/

public section

namespace QL.Four

open Crypto Crypto.Quantum Matrix QL.Ket QL.Sieve F2 QL.Stab Staged

set_option synthInstance.maxSize 1024

variable {Γ N : Type} [Group Γ] [Fintype N] [DecidableEq N] [Zero N] {c b d n κ : ℕ}

/-! ## The operations on the distinguished registers -/

section
open scoped Kronecker
variable {G A B W : Type} [Group G] [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype W]
  [DecidableEq W] {K : Subgroup G} {δ : ℝ}

/-- Ancillas in the state `|0⟩` are put beside the first register. -/
private theorem within_ancillas {Δ : Representation G B} {θ : B × W → ℂ} (h : Stab.Within (Δ.beside W) K δ θ) :
    Stab.Within ((Δ.beside N).beside W) K δ fun x => tensorOfTwo (fun b => θ (b, x.2)) (ket 0) x.1 := by
  obtain ⟨unit, Φ, hΦ, le⟩ := h
  have beside : Stab.Within ((Δ.beside W).beside N) K δ (tensorOfTwo θ (ket 0)) :=
    ⟨by simp [unit], _, hΦ.beside (nsq_ket 0), by simpa [knorm_tensorOfTwo_sub, knorm_eq_sqrt (ket _)] using le⟩
  refine beside.regroup ⟨fun x => ((x.1.1, x.2), x.1.2), fun x => ((x.1.1, x.2), x.1.2), fun _ => rfl, fun _ => rfl⟩
    fun g => ?_
  exact Matrix.ext fun _ _ => mul_right_comm ..

variable {A' : Type} [Fintype A'] [DecidableEq A'] {E : A × W ≃ A'}

/-- From `W_i` on registers `A'` that consist of the registers `A`, on which the groups act, and of further qubits `W`,
to `W_i` on `A`. -/
private theorem within_stageOp {φ : Sg (Fin c) (Fin b) → Γ} {K : Subgroup (Γ × Γ)}
    {Δ' : Representation (Regs c b d → Γ × Γ) A'} {Δ : Representation (Regs c b d → Γ × Γ) A}
    (act : ∀ z g, Embeds (fun a => E (a, z)) (Δ'.act g) (Δ.act g)) {Φ : A' → ℂ}
    (stage : Stab.Within (stageRep Δ') K δ (stageOp d φ Δ' *ᵥ funMatrix (fun y => pad (0, y)) *ᵥ Φ)) :
    Stab.Within ((stageRep Δ).beside W) K δ fun x =>
      (stageOp d φ Δ *ᵥ funMatrix (fun y => pad (0, y)) *ᵥ fun y => Φ (E (y, x.2))) x.1 := by
  let whole : StageReg c b d A × W ≃ StageReg c b d A' :=
    (Equiv.prodAssoc ..).trans (.prodCongr (.refl _) ((Equiv.prodAssoc ..).trans (.prodCongr (.refl _) E)))
  have acts z g : Embeds (fun a => whole (a, z)) ((stageRep Δ').act g) ((stageRep Δ).act g) := embeds_stageRep (act z) g
  convert stage.regroup (Δ' := (stageRep Δ).beside W) whole fun g => Intertwines.submatrix_eq (acts · g) using 1
  ext x
  have seen := (embeds_stageOp (act x.2) φ).inv (Fam.isUnitary_stageOp ..) (Fam.isUnitary_stageOp ..)
  refine .trans ?_ (congrFun (seen.pull _) x.1).symm
  refine congrFun (congrArg _ (funext fun a => ?_)) _
  simp [mulVec, dotProduct, funMatrix_apply, pad, ← E.sum_comp, Fintype.sum_prod_type, Prod.ext_iff, ← and_assoc,
    ite_and]

end

variable {e : Γ ≃ V n} {F F' : Staged (Fam c b d × N) (Fam c b d × N)} {ε ε₁ : ℝ}

/-- The circuit `F` approximates the Fourier transform within `ε`, and contains no copy of a named circuit. -/
structure Transforms (F : Staged (Fam c b d × N) (Fam c b d × N)) (ε : ℝ) : Prop where
  near : (Apx.mk F.mat (dftS _ _)).Good ε
  plain : ∀ a, F.count a = 0

/-- The errors of the gates add up. -/
theorem IsGate.transforms {G : ZMod 2 → Staged N N} (hG : IsGate G ε) : Transforms (c := c) (b := b) (d := d)
    (fourierS G _ _) (48 * (2 * Enumeration.card (Regs c b d) * (c + b) : ℕ) * ε) := by
  refine ⟨(good_fourierS hG).mono (le_of_eq ?_), fun a => ?_⟩
  · simp only [Enumeration.card_eq, Fintype.card_prod, ZMod.card, Fintype.card_fin]
    push_cast
    ring
  have transform (l : ℕ) (J : Type) [Fintype J] [Enumeration J] :
      (ByBits.fourierBy (l := l) (J := J) (gatePowers G)).count a = 0 := by
    rw [ByBits.fourierBy, count_through, count_seq, count_map, add_zero]
    refine count_rounds_eq_zero fun _ => ?_
    simp only [ByBits.fourierDigit, count_seq, count_onFst, count_through, count_onSnd, count_step, ENat.iSup_zero,
      zero_add]
    exact count_rounds_eq_zero fun _ => count_rounds_eq_zero fun _ => count_rounds_eq_zero fun _ => by simp [hG.plain]
  simp [fourierS, transform, -exists_const]

/-- The circuit of Definition 37.4 carries the Fourier transform out exactly. -/
theorem transforms_printed : Transforms (c := c) (b := b) (d := d) (fourierS (phaseGate N) _ _) 0 :=
  mul_zero (48 * _ : ℝ) ▸ isGate_phaseGate.transforms

/-- After the proof of Theorem 37.13: with what stands for the gate, the two transforms in `W_i` together have an error
of at most `2^(-d) / h`. -/
theorem transforms_gate [Extra] [Sixteenth] [Sixteenth.Ok] (hd : 1 ≤ d) : Transforms (c := c) (b := b) (d := d)
    (fourierS (Sixteenth.gate (gateBits c b d κ)) _ _) (2⁻¹ ^ d / hh c b d κ / 2) := by
  obtain ⟨good, plain⟩ := (Sixteenth.Ok.isGate (gateBits c b d κ)).transforms (c := c) (b := b) (d := d)
  refine ⟨good.mono ?_, plain⟩
  have copies_pos : (0 : ℝ) < hh c b d κ := mod_cast hh_pos hd
  rw [gateBits, Enumeration.card_eq, card_regs]
  logs

private theorem enumCard_regs : Enumeration.card (Regs c b d) = wW c b d := (Enumeration.card_eq _).trans (card_regs ..)

/-- Fresh qubits are put beside the registers. -/
private noncomputable abbrev load {R : Type} (x : Fin (Enumeration.card (Regs c b d)) → R) :
    StageReg c b d (Regs c b d → R) :=
  (0, 0, x ∘ (Enumeration.equiv _).symm)

private theorem load_injective {R : Type} : (load (c := c) (b := b) (d := d) (R := R)).Injective :=
  fun _ _ h => ((Enumeration.equiv _).arrowCongr (.refl _)).injective (congrArg (·.2.2) h)

variable (e F) in
/-- The circuit `W_i` on fresh qubits and the registers, and the embedding. -/
private noncomputable abbrev stageStep (φ : Sg (Fin c) (Fin b) → Γ) :
    Staged (Fin (Enumeration.card (Regs c b d)) → V (n + n))
    (V (n + n) × StageReg c b d (Regs c b d → V (n + n)) × N) :=
  map (fun x => (load x, 0)) ⨾ stageCircuit F (fun u => e (φ u)) (fun _ => (square (.of e)).regular) ⨾
    embedding ((stageAction (e 1) fun _ => (square (.of e)).regular).beside N)

private theorem mat_stageStep (φ : Sg (Fin c) (Fin b) → Γ) :
    (stageStep e F φ).mat =
      embed (pairCode e e) ((stageRep (Representation.pi fun _ => regular (pairCode e e))).beside N) *
      ((stageCircuit F (fun u => e (φ u)) fun _ => (square (.of e)).regular).mat * funMatrix (·, (0 : N)) *
        funMatrix load) := by
  rw [stageStep, square_of, mat_seq, mat_seq, mat_map, Matrix.mul_assoc, Matrix.mul_assoc, funMatrix_mul,
    (Action.Is.stageAction fun _ => .regular (pairCode e e)).beside.mat_embedding]

private theorem Transforms.stage (hF : Transforms F ε) (φ : Sg (Fin c) (Fin b) → Γ) :
    (Apx.mk (stageCircuit F (fun u => e (φ u)) fun _ => (square (.of e)).regular).mat
      (stageOp d φ (Representation.pi fun _ => regular (pairCode e e)))).Good (2 * ε) :=
  Action.Is.good_stage (fun _ => .regular (pairCode e e)) hF.near φ

private theorem isometry_stageStep (hF : Transforms F ε) (φ : Sg (Fin c) (Fin b) → Γ) :
    (stageStep e F φ).matᴴ * (stageStep e F φ).mat = 1 :=
  mat_stageStep (F := F) φ ▸ mul_isometry (embed_isometry ..) (mul_isometry (mul_isometry (hF.stage φ).op
    (funMatrix_isometry (Prod.mk_left_injective _))) (funMatrix_isometry load_injective))

private theorem close_stageStep (hF : Transforms F 0) (hF' : Transforms F' ε) (φ : Sg (Fin c) (Fin b) → Γ) :
    Close (stageStep e F φ).mat (stageStep e F' φ).mat (2 * ε) := by
  refine ⟨isometry_stageStep hF φ, isometry_stageStep hF' φ, (hF'.stage (e := e) φ).nonneg, fun ψ => ?_⟩
  simp only [mat_stageStep, ← mulVec_mulVec, ← tensorOfTwo_ket]
  rw [← mulVec_sub, knorm_mulVec_of_isometry _ (embed_isometry ..), ((hF.stage φ).near.mono (mul_zero 2).le).eq,
    ← knorm_neg, neg_sub, ← knorm_mulVec_of_isometry _ (funMatrix_isometry load_injective) ψ]
  exact (hF'.stage φ).near _

section
variable {Z : Type} [Fintype Z] [DecidableEq Z] {δ : ℝ}

/-- Two registers are read as a pair, and the embedding. -/
private noncomputable abbrev pairStep (S : Strings n) :=
  map (fun x : Fin 2 → V n => (x 0, x 1)) ⨾ embedding (onBoth S.regular)

private theorem mat_pairStep : (pairStep (.of e)).mat =
    embed (pairCode e e) ((regular e).prod (regular e)) * funMatrix (finTwoArrowEquiv _) := by
  rw [mat_seq, (Action.Is.regular e).onBoth.mat_embedding, mat_map]
  rfl

private theorem isometry_pairStep : (pairStep (.of e)).matᴴ * (pairStep (.of e)).mat = 1 :=
  mat_pairStep (e := e) ▸ mul_isometry (embed_isometry ..) (funMatrix_isometry (finTwoArrowEquiv _).injective)

/-- Two group registers for `Γ` give one for `Γ × Γ` (Lemma 32.4 (b), Lemma 32.11). -/
private theorem within_pair {K : Subgroup Γ} {θ : V n × Z → ℂ} (hθ : Stab.Within ((regular e).beside Z) K δ θ) :
    Stab.Within ((regular (pairCode e e)).beside _) (K.prod K) (2 * δ)
      (onFirst (pairStep (.of e)).mat (gather fun _ => θ)) := by
  refine (Within.step (G := fun _ : Fin 2 => Γ) (fun _ => hθ) isometry_pairStep (δ' := 0)
    fun Φ hΦ => mat_pairStep (e := e) ▸ Within.embed _ ?_).mono (by simp)
  convert ((hΦ 0).prod (hΦ 1)).within.regroup
    (((Equiv.refl _).prodCongr (finTwoArrowEquiv Z)).trans (Equiv.prodProdProdComm ..)) fun g => ?_ using 1
  · ext x
    rw [funMatrix_mulVec (finTwoArrowEquiv _).symm_apply_apply fun _ => rfl]
    simp [gather, tensorOfTwo_apply]
  · ext
    simp [Representation.prod, Representation.beside, one_apply, funext_iff]
    grind

/-- The circuit `W_i` and the embedding; `convert` is Proposition 37.12. -/
private theorem within_stage {φ : Sg (Fin c) (Fin b) → Γ} (transform : Transforms F 0)
    {K K' : Subgroup (Γ × Γ)} (convert : ∀ Φ : Regs c b d → V (n + n) × Z → ℂ,
      (∀ p, Hides ((regular (pairCode e e)).beside Z) K' (Φ p)) →
        Stab.Within (stageRep (Representation.pi fun _ => (regular (pairCode e e)).beside Z)) K (delta d)
          (stageOp d φ (Representation.pi fun _ => (regular (pairCode e e)).beside Z)
            *ᵥ funMatrix (fun y => pad (0, y)) *ᵥ
            tensorOfFamily Φ))
    {θ : V (n + n) × Z → ℂ} (hθ : Stab.Within ((regular (pairCode e e)).beside Z) K' δ θ) :
    Stab.Within ((regular (pairCode e e)).beside _) K (Enumeration.card (Regs c b d) * δ + delta d)
      (onFirst (stageStep e F φ).mat (gather fun _ => θ)) := by
  let number := Enumeration.equiv (Regs c b d)
  let u := number.arrowCongr (.refl (V (n + n)))
  refine (Within.step (G := fun _ : Fin (Enumeration.card (Regs c b d)) => Γ × Γ) (fun _ => hθ)
    (isometry_stageStep transform φ) (δ' := delta d) fun Φ hΦ => mat_stageStep (F := F) φ ▸ Within.embed _ ?_).mono
      (by simp)
  let E : (Regs c b d → V (n + n)) × (Fin (Enumeration.card (Regs c b d)) → Z) ≃ (Regs c b d → V (n + n) × Z) :=
    ((Equiv.refl _).prodCongr (number.arrowCongr (.refl Z))).trans (Equiv.arrowProdEquivProdArrow ..).symm
  have act (z g) : Embeds (fun a => E (a, z)) ((Representation.pi fun _ => (regular (pairCode e e)).beside Z).act g)
      ((Representation.pi fun _ => regular (pairCode e e)).act g) :=
    Intertwines.piKron (f := fun p => (·, z (number.symm p))) (g := fun p => (·, z (number.symm p))) fun _ => .beside ..
  refine (congrArg (Stab.Within _ _ _) (funext fun x => Eq.symm ?_)).mp
    (within_ancillas (within_stageOp act (convert (fun p => Φ (number.symm p)) fun _ => hΦ _)))
  have state : (fun y => tensorOfFamily (fun p => Φ (number.symm p)) (E (y, x.2))) =
      funMatrix u *ᵥ fun a => gather Φ (a, x.2) := by
    rw [funMatrix_mulVec u.symm_apply_apply u.apply_symm_apply]
    exact funext fun y => (Finset.prod_congr rfl fun p _ => by simp [E, u]).trans (number.symm.prod_comp _)
  simp only [← mulVec_mulVec, ← tensorOfTwo_ket]
  rw [((transform.stage φ).near.mono (mul_zero 2).le).eq, state, mulVec_mulVec _ _ (funMatrix u), funMatrix_mul]
  rfl

end

/-! ## Circuits that contain no copy of `Prep` -/

section
variable {a : ℕ}

private theorem count_flag (C : Prop) : (flag C).count a = 0 := count_writes ..

private theorem count_selection (η : Fam c b d) : η.selection.count a = 0 := by
  simp [-exists_const, Fam.selection, System.circuit, System.choose, Staged.givenBy, Staged.andThen, count_flag,
    count_tensor_eq_zero, count_appending_eq_zero]

private theorem count_onAll (S : Strings (n + n)) (g : Regs c b d × ZMod 2 → V n) :
    (onAll (fun _ => S.regular) g).count a = 0 :=
  count_eachOf_eq_zero fun _ => by simp

end

/-! ## The numbers of applications of `Prep` (Step 3 of the proof of Theorem 37.13) -/

section
variable [Enc N] {start : Preparation (V n)} {h' i j : ℕ} {S : Strings n} {elt : (Fin (c + b) → ℕ) → V n}
omit [Fintype N] [DecidableEq N]

private theorem repeats_converted {P : Preparation (V n)} (hp : P.Repeats start h') {lo μ : ℕ} :
    (converted S elt P S.regular lo μ i).Repeats start ((μ + 1) * h') :=
  hp.node fun _ => count_conversion (count_regular _) ..

private theorem repeats_top : ∀ t, (top S elt κ start t).Repeats start ((c + b + 1) ^ t)
  | 0 => .refl
  | t + 1 => pow_succ' (c + b + 1) t ▸ repeats_converted (repeats_top t)

variable (plain : ∀ a, F.count a = 0)
include plain

omit [Enc N] in
/-- The circuit `W_i` and the embedding do not apply `Prep`. -/
private theorem count_stage (φ : Sg (Fin c) (Fin b) → V n) (a : ℕ) :
    (map (fun x => (load x, 0)) ⨾ stageCircuit F φ (fun _ => (square S).regular) ⨾
      embedding ((stageAction S.one fun _ => (square S).regular).beside N)).count a = 0 := by
  simp [-exists_const, stageCircuit, estimateAll, Staged.andThen, count_embedding, Action.beside, stageAction,
    count_onAll, count_selection, plain]

/-- `𝒰²(i)` applies `𝒰(2^κ 𝔯)` exactly `p(i)` times. -/
private theorem repeats_double {i : ℕ} (hi : i + 2 ≤ κ) :
    (double S elt F κ start i).Repeats start (pairCount c b d (κ - 2 - i)) := by
  rw [double]
  split
  · rw [show κ - 2 - i = κ - 2 - (i + 2) + 2 by omega, pairCount, ← enumCard_regs]
    exact (repeats_double (i := i + 2) (by omega)).node (count_stage plain _)
  · have first : (converted S elt start S.regular 0 c (κ - 1)).Repeats start _ := repeats_converted .refl
    have upper : (converted S elt _ S.regular 0 c (κ - 2)).Repeats start _ := repeats_converted first
    have both a : (pairStep S).count a = 0 := by simp [count_embedding, onBoth, count_tensor_eq_zero]
    unfold bottom
    split
    · convert upper.node both using 1
      simp [*, pairCount, sq]
    · convert (repeats_converted (repeats_converted upper)).node both using 1
      rw [show κ - 2 - i = 1 by omega, pairCount]
      ring
termination_by κ - i

/-- For `3 ≤ j ≤ κ - 4` the number is `(μ_b + 1)² (μ_c + 1) p(j)`. -/
private theorem repeats_middle (hj : j + 4 ≤ κ) :
    (middle S elt F κ start j).Repeats start ((b + 1) ^ 2 * (c + 1) * pairCount c b d (κ - 2 - j)) := by
  have single : (converted S elt (double S elt F κ start j) (onDiagonal (square S).regular) 0 c j).Repeats start _ :=
    (repeats_double plain (by omega)).node fun _ => count_conversion (fun _ => by simp [onDiagonal]) ..
  rw [show (b + 1) ^ 2 * (c + 1) * pairCount c b d (κ - 2 - j) =
    (b + 1) * ((b + 1) * ((c + 1) * pairCount c b d (κ - 2 - j))) by ring]
  exact repeats_converted (repeats_converted single)

theorem repeats_preparation (hκ : 7 ≤ κ) (hj : 2 ≤ j) :
    (preparation S elt F κ start j).Repeats start (singleCount c b d κ j) := by
  unfold preparation singleCount
  split_ifs <;> try omega
  · exact repeats_top _
  · rw [max_eq_left ‹_›, one_mul]
    exact repeats_middle plain (by omega)
  · obtain rfl : j = 2 := by omega
    exact repeats_converted (repeats_middle plain (by omega))

end

/-! ## The factors by which a conversion multiplies the number of copies (Section 37.1) -/

section
variable {R R' C : Type} [Enc C] {a : ℕ}

private instance (P : Preparation R) [Nonempty P.Z] [Nonempty C] (w : ℕ) (V : Staged (Fin w → R) (R' × C)) :
    Nonempty (P.node w V).Z := inferInstanceAs (Nonempty (C × (Fin w → P.Z)))

private theorem count_node [Nonempty R] (P : Preparation R) [Nonempty P.Z] {w : ℕ} {V : Staged (Fin w → R) (R' × C)}
    (plain : V.count a = 0) : (P.node w V).circuit.count a = w * P.circuit.count a := by
  simp [Preparation.node, count_each, plain]

/-- PAPER. Section 37.1: in Theorem 32.16, for a central series with `D` generators in each step, a conversion
multiplies the number of copies by `D + 1`. -/
theorem count_tower {ℓ D : ℕ} (S : Strings n) (φ : ℕ → V D → V n) (start : Preparation (V n)) [Nonempty start.Z]
    (h : ℕ) : let copies h := (S.tower ℓ (μ := fun _ => D) φ true 1 start h).circuit.count a
      copies (h + 1) = (D + 1) * copies h := by
  have inhabited (h : ℕ) : Nonempty (S.tower ℓ (μ := fun _ => D) φ true 1 start h).Z := by
    induction h with
    | zero => assumption
    | succ h ih => unfold Strings.tower; infer_instance
  exact (count_node _ (count_conversion (count_regular _) ..)).trans (by norm_cast)

omit [Fintype N] [DecidableEq N] in
private theorem nonempty_double [Enc N] (S : Strings n) (elt : (Fin (c + b) → ℕ) → V n) (start : Preparation (V n))
    [Nonempty start.Z] (i : ℕ) : Nonempty (double S elt F κ start i).Z := by
  rw [double]
  split
  · have := nonempty_double S elt start (i + 2)
    infer_instance
  · have : Nonempty (bottom S elt κ start i).Z := by
      unfold bottom converted
      split <;> infer_instance
    infer_instance
termination_by κ - i

/-- PAPER. Section 37.1: the conversion from the index `i + 2` to the index `i` multiplies the number of copies by
`w_W`. Its error is that of Proposition 37.12. -/
theorem count_double (S : Strings n) (elt : (Fin (c + b) → ℕ) → V n) (start : Preparation (V n)) [Nonempty start.Z]
    {i : ℕ} (hi : i + 4 ≤ κ) :
    let copies i := (double (d := d) S elt (fourierS (phaseGate Spare) _ _) κ start i).circuit.count a
    copies i = wW c b d * copies (i + 2) := by
  have := nonempty_double (F := fourierS (phaseGate Spare) _ _) (d := d) (κ := κ) S elt start (i + 2)
  intro copies
  unfold copies
  rw [double, ite_eq_left hi, ← enumCard_regs]
  exact count_node _ (count_stage transforms_printed.plain _ a)

end

/-! ## The prepared states -/

section
variable {G G' R R' C : Type} [Group G] [Group G'] [Fintype R] [DecidableEq R] [Fintype R'] [DecidableEq R']
  [Fintype C] [DecidableEq C] {P P' : Preparation R} {Δ : Representation G R} {Δ' : Representation G' R'}
  {K : Subgroup G} {K' : Subgroup G'} {h' t' : ℕ}

variable (d ε ε₁ P P' Δ K h' t') in
/-- The circuit `P` of the paper, with `h'` applications of `𝒰(2^κ 𝔯)` and `t' < h'` applications of circuits `W_i`,
prepares a state within `h' ε₁ + t' δ` of a state that hides `K`. The circuit `P'` carries each `W_i` out within `ε`. -/
private def Yields : Prop := t' < h' ∧ P.Near Δ K (h' * ε₁ + t' * delta d) ∧ P.Apart P' (t' * ε)

/-- `w ≥ 2` applications of `P`, then `V`, which contains `s ≤ 1` circuits `W_i`: the results of the `P` may be replaced
by the hiding states, which changes the result by at most the sum of their distances. -/
private theorem Yields.node [Enc C] (hp : Yields d ε ε₁ P P' Δ K h' t') {w s : ℕ} (two : 2 ≤ w) (few : s ≤ 1)
    {V V' : Staged (Fin w → R) (R' × C)} (close : Close V.mat V'.mat (s * ε))
    (step : ∀ {Z : Type} [Fintype Z] [DecidableEq Z] {θ : R × Z → ℂ} {δ}, Stab.Within (Δ.beside Z) K δ θ →
      Stab.Within (Δ'.beside (C × (Fin w → Z))) K' (w * δ + s * delta d) (onFirst V.mat (gather fun _ => θ))) :
    Yields d ε ε₁ (P.node w V) (P'.node w V') Δ' K' (w * h') (w * t' + s) := by
  obtain ⟨fewer, near, apart⟩ := hp
  have stages : w * t' + s < w * h' := calc
    w * t' + s ≤ w * t' + 1 := by gcongr
    _ ≤ w * (h' - 1) + 1 := by gcongr; omega
    _ < w * (h' - 1 + 1) := Nat.add_lt_add_left two _
    _ = w * h' := by rw [Nat.sub_add_cancel (by omega)]
  exact ⟨stages, (near.node step).mono (le_of_eq (by push_cast; ring)),
    (apart.node close).mono (le_of_eq (by push_cast; ring))⟩

/-- (2): conversion along a central elementary abelian subquotient. -/
private theorem Yields.converted [Enc R] {Δ : Representation Γ R} {H A A' : Subgroup Γ}
    (hp : Yields d ε ε₁ P P' Δ (H ⊔ A') h' t') {T : Action (V n) R} (hT : T.Is e Δ) {elt : (Fin (c + b) → ℕ) → Γ}
    {lo μ i : ℕ} (pos : 1 ≤ μ) (layer : IsLayer A A' (window elt lo μ i) ∧ Central A A') :
    Yields d ε ε₁ (converted (.of e) (fun a => e (elt a)) P T lo μ i)
      (converted (.of e) (fun a => e (elt a)) P' T lo μ i) (regular e) (H ⊔ A) ((μ + 1) * h') ((μ + 1) * t') := by
  have operator := hT.mat_conversion true 1 (window elt lo μ i)
  refine hp.node (s := 0) (Nat.succ_le_succ pos) zero_le_one
    ((Close.refl (operator ▸ convertOp_isometry ..)).mono (by simp)) fun hθ => ?_
  have after := hθ.convert e (central := true) le_rfl layer.1 le_sup_right fun _ => ⟨layer.2, rfl⟩
  rw [sup_assoc, sup_eq_right.2 layer.1.le, stepError, ite_eq_left rfl, convert, ← operator] at after
  rw [Nat.cast_zero, zero_mul]
  exact after

end

section
variable {X : Type} {g g' : (Fin (c + b) → ℕ) → X} (even : ∀ a, (∀ t, 2 ∣ a t) → g a = g' a) {i : ℕ} (hi : 1 ≤ i)
include even hi

/-- Only even coordinates occur. -/
theorem window_congr (lo m : ℕ) : window g lo m i = window g' lo m i := funext fun _ => even _ fun _ => by
  split
  exacts [(dvd_pow_self 2 (by omega)).mul_right _, dvd_zero _]

private theorem quadMap_congr : quadMap g i = quadMap g' i := funext fun _ => even _ fun t =>
  t.addCases (fun _ => by rw [Fin.append_left]; exact (dvd_pow_self 2 (by omega)).mul_right _)
    fun _ => by rw [Fin.append_right]; exact (dvd_pow_self 2 (by omega)).mul_right _

end

/-- The number `t'` of applications of circuits `W_i` in `𝒰²(i)`, for `i = κ - 2 - h`. -/
private def pairStages (c b d : ℕ) : ℕ → ℕ
  | 0 | 1 => 0
  | h + 2 => wW c b d * pairStages c b d h + 1

/-- The number `t'` for `𝒰(2^j 𝔯)`. -/
private def singleStages (c b d κ j : ℕ) : ℕ :=
  if κ - 3 ≤ j then 0
  else (if j = 2 then c + b + 1 else 1) * ((b + 1) ^ 2 * (c + 1) * pairStages c b d (κ - 2 - max j 3))

namespace Rows

variable [Enc N] {ι : Type} [Fintype ι] [DecidableEq ι] {S : Matrix ι ι ℚ} {L N' : Submodule ℤ (ι → ℚ)}
  {Ω : Pair.EndStr ι} {x : Fin c → Matrix ι ι ℚ} {x' : Fin b → Matrix ι ι ℚ} {e : GamTwo L N' Ω κ ≃ V n}
  {start : Preparation (V n)} (h : Rows S L N' Ω κ x x') (hd : 1 ≤ d)
  (hF : Transforms F 0) (hF' : Transforms F' (ε / 2))
  (first : start.Near (regular e) h.H ε₁) {g : (Fin (c + b) → ℕ) → GamTwo L N' Ω κ}
  (even : ∀ a, (∀ t, 2 ∣ a t) → g a = elt L N' Ω κ x x' a)
include even

local notation "Γ𝔞" => gamA L N' Ω κ x x'
local notation "strings" => fun a => e (g a)

section
variable {P P' : Preparation (V n)} {i i' j j' h' t' : ℕ}

private theorem conv_c (hp : Yields d ε ε₁ P P' (regular e) (h.H ⊔ Γ𝔞 i' j) h' t')
    (hi : i' = i + 1 ∧ 1 ≤ i ∧ i < κ ∧ i ≤ j ∧ j ≤ min (i + 2) κ := by omega) : Yields d ε ε₁
      (converted (.of e) strings P (Strings.of e).regular 0 c i)
      (converted (.of e) strings P' (Strings.of e).regular 0 c i) (regular e) (h.H ⊔ Γ𝔞 i j) ((c + 1) * h')
      ((c + 1) * t') :=
  (hi.1 ▸ hp).converted (.regular e) h.core.one_le_c
    (window_congr even hi.2.1 .. ▸ h.layer_c hi.2.1 hi.2.2.1 hi.2.2.2.1 hi.2.2.2.2)

private theorem conv_b (hp : Yields d ε ε₁ P P' (regular e) (h.H ⊔ Γ𝔞 i j') h' t')
    (hi : j' = j + 1 ∧ 1 ≤ i ∧ i ≤ j ∧ j ≤ min (i + 1) (κ - 1) := by omega) : Yields d ε ε₁
      (converted (.of e) strings P (Strings.of e).regular c b j)
      (converted (.of e) strings P' (Strings.of e).regular c b j) (regular e) (h.H ⊔ Γ𝔞 i j) ((b + 1) * h')
      ((b + 1) * t') :=
  (hi.1 ▸ hp).converted (.regular e) h.core.one_le_b
    (window_congr even (hi.2.1.trans hi.2.2.1) .. ▸ h.layer_b hi.2.1 hi.2.2.1 hi.2.2.2)

/-- A conversion along the series of Definition 35.4, which is central by Proposition 35.3 (b). -/
private theorem conv_series (hp : Yields d ε ε₁ P P' (regular e) (h.H ⊔ Γ𝔞 (j + 1) (j + 1)) h' t')
    (hj : 1 ≤ j ∧ j < κ := by omega) : Yields d ε ε₁
      (converted (.of e) strings P (Strings.of e).regular 0 (c + b) j)
      (converted (.of e) strings P' (Strings.of e).regular 0 (c + b) j) (regular e) (h.H ⊔ Γ𝔞 j j)
        ((c + b + 1) * h') ((c + b + 1) * t') := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hj.1
  exact hp.converted (.regular e) (le_add_right h.core.one_le_c)
    ⟨window_congr even j.succ_pos .. ▸ h.series.1.layer j (by omega), h.series.2 j (by omega)⟩

include first

omit even in
/-- (1): `𝒰(2^κ 𝔯)`. -/
private theorem yields_start : Yields d ε ε₁ start start (regular e) (h.H ⊔ Γ𝔞 κ κ) 1 0 := by
  rw [gamA, h.core.aa_self, gamSub, h.setup.sub_smul, sup_bot_eq]
  exact ⟨one_pos, first.mono (by simp), first.apart.mono (by simp)⟩

omit [Fintype N] [DecidableEq N] in
/-- (3): `𝒰²(i)` for `i ≥ κ - 3`. -/
private theorem yields_double_bottom (hi : i + 2 = κ ∨ i + 3 = κ) :
    Yields d ε ε₁ (double (.of e) strings F κ start i) (double (.of e) strings F' κ start i)
      (regular (pairCode e e)) ((h.H ⊔ Γ𝔞 i (i + 2)).prod (h.H ⊔ Γ𝔞 i (i + 2))) (pairCount c b d (κ - 2 - i))
      (pairStages c b d (κ - 2 - i)) := by
  have := h.seven_le
  have upper := h.conv_c even (i := κ - 2) (h.conv_c even (i := κ - 1) (h.yields_start (d := d) (ε := ε) first))
  have twice {h'} (hp : Yields d ε ε₁ (bottom (.of e) strings κ start i) (bottom (.of e) strings κ start i)
      (regular e) (h.H ⊔ Γ𝔞 i (i + 2)) h' 0) :
      Yields d ε ε₁ (double (.of e) strings F κ start i) (double (.of e) strings F' κ start i)
        (regular (pairCode e e)) ((h.H ⊔ Γ𝔞 i (i + 2)).prod (h.H ⊔ Γ𝔞 i (i + 2))) (2 * h') 0 := by
    rw [double, ite_eq_right (by omega), double, ite_eq_right (by omega)]
    exact hp.node (s := 0) le_rfl zero_le_one ((Close.refl isometry_pairStep).mono (by simp))
      fun hθ => (within_pair hθ).mono (by simp)
  unfold bottom at twice
  obtain rfl | rfl := hi
  · rw [ite_eq_left (by omega)] at twice
    convert twice upper using 1 <;> simp [pairCount, pairStages, sq]
  · rw [ite_eq_right (by omega)] at twice
    rw [show i + 3 - 2 - i = 1 by omega]
    convert twice (h.conv_c even (i := i) (h.conv_b even (j := i + 2) upper)) using 1
    · rw [pairCount]
      ring
    · rw [pairStages]

/-- (6), for `j ≥ κ - 3`. -/
private theorem yields_top : ∀ t < κ, Yields d ε ε₁ (top (.of e) strings κ start t)
    (top (.of e) strings κ start t) (regular e) (h.H ⊔ Γ𝔞 (κ - t) (κ - t)) ((c + b + 1) ^ t) 0
  | 0, _ => h.yields_start first
  | t + 1, ht => by
    have ih := yields_top t (by omega)
    rw [show κ - t = κ - 1 - t + 1 by omega] at ih
    rw [top, pow_succ', show κ - (t + 1) = κ - 1 - t by omega]
    exact h.conv_series even ih

end

include hd hF hF' first

/-- (4): `𝒰²(i)` for `i ≤ κ - 4`. -/
private theorem yields_double {i : ℕ} (hi : 3 ≤ i) (hi' : i + 4 ≤ κ) :
    Yields d ε ε₁ (double (.of e) strings F κ start i) (double (.of e) strings F' κ start i)
      (regular (pairCode e e)) (h.H.prod h.H ⊔ nabla (h.valid_quad hi hi').upper) (pairCount c b d (κ - 2 - i))
      (pairStages c b d (κ - 2 - i)) := by
  have map : (quad L N' Ω κ x x' i).φ = quadMap g i := (quad_φ i).trans (quadMap_congr even (by omega)).symm
  have two : 2 ≤ Enumeration.card (Regs c b d) := by rw [enumCard_regs, wW_eq]; omega
  have acts {Z : Type} [Fintype Z] [DecidableEq Z] (_ : Regs c b d) :=
    (Action.Is.regular (pairCode e e)).beside (Z := Z)
  have close := (close_stageStep (e := e) hF hF' (quadMap g i)).mono (η' := (1 : ℕ) * ε) (le_of_eq (by push_cast; ring))
  rw [double, ite_eq_left hi', double.eq_def _ _ F', ite_eq_left hi',
    show κ - 2 - i = κ - 2 - (i + 2) + 2 by omega, pairCount, pairStages, ← enumCard_regs]
  by_cases up : i + 2 + 4 ≤ κ
  · exact (yields_double (by omega) up).node two le_rfl close fun hθ => (within_stage (φ := quadMap g i) hF
      (fun _ hΦ => map ▸ h.within_of_conversion hi hi' hd acts (.inl hΦ)) hθ).mono (by simp)
  · exact (h.yields_double_bottom first even (by omega)).node two le_rfl close fun hθ =>
      (within_stage (φ := quadMap g i) hF
        (fun _ hΦ => map ▸ h.within_of_conversion hi hi' hd acts (.inr hΦ)) hθ).mono (by simp)
termination_by κ - i

/-- (5) and (6), for `3 ≤ j ≤ κ - 4`. -/
private theorem yields_middle {j : ℕ} (hj : 3 ≤ j) (hj' : j + 4 ≤ κ) :
    Yields d ε ε₁ (middle (.of e) strings F κ start j) (middle (.of e) strings F' κ start j) (regular e)
      (h.H ⊔ Γ𝔞 j j) ((b + 1) ^ 2 * (c + 1) * pairCount c b d (κ - 2 - j))
      ((b + 1) ^ 2 * (c + 1) * pairStages c b d (κ - 2 - j)) := by
  obtain ⟨fewer, near, apart⟩ := h.yields_double hd hF hF' first even hj hj'
  have single := Yields.converted ⟨fewer, near.restrict (h.hides_diag hj hj'), apart⟩
    (Action.Is.regular (pairCode e e)).onDiagonal h.core.one_le_c
    (window_congr even (by omega : 1 ≤ j) .. ▸ h.layer_c (j := j + 2) (by omega) (by omega) (by omega) (by omega))
  have factors (m : ℕ) : (b + 1) ^ 2 * (c + 1) * m = (b + 1) * ((b + 1) * ((c + 1) * m)) := by ring
  rw [factors, factors]
  exact h.conv_b even (j := j) (h.conv_b even (j := j + 1) single)

/-- Steps 2 and 3 for `𝒰(2^j 𝔯)`. -/
private theorem yields {j : ℕ} (hj : 2 ≤ j) (hj' : j ≤ κ) : Yields d ε ε₁ (preparation (.of e) strings F κ start j)
    (preparation (.of e) strings F' κ start j) (regular e) (h.H ⊔ Γ𝔞 j j) (singleCount c b d κ j)
    (singleStages c b d κ j) := by
  have := h.seven_le
  unfold preparation singleCount singleStages
  split_ifs <;> try omega
  · simpa only [Nat.sub_sub_self hj'] using h.yields_top first even (κ - j) (by omega)
  · rw [max_eq_left ‹_›, one_mul, one_mul]
    exact h.yields_middle hd hF hF' first even ‹_› (by omega)
  · obtain rfl : j = 2 := by omega
    exact h.conv_series even (h.yields_middle hd hF hF' first even le_rfl (by omega))

/-- `𝒰(2^j 𝔯)` has an error of at most `h ε₁ + (h - 1) δ`, as `t' < h' ≤ h`; it is carried out within `h ε`. -/
theorem prepares {j : ℕ} (hj : 2 ≤ j) (hj' : j ≤ κ) :
    let 𝒰 F := preparation (d := d) (N := N) (.of e) strings F κ start j
    (𝒰 F).Near (regular e) (h.H ⊔ Γ𝔞 j j) (hh c b d κ * ε₁ + (hh c b d κ - 1) * delta d) ∧
      (𝒰 F).Apart (𝒰 F') (hh c b d κ * ε) := by
  obtain ⟨fewer, near, apart⟩ := h.yields hd hF hF' first even hj hj'
  have delta_nonneg : 0 ≤ delta d := by unfold delta; positivity
  have gate_nonneg : 0 ≤ ε := by linarith [hF'.near.nonneg]
  have copies : singleCount c b d κ j ≤ hh c b d κ := singleCount_le hd
  have stages : (singleStages c b d κ j : ℝ) ≤ hh c b d κ - 1 := le_sub_iff_add_le.2 (mod_cast fewer.trans_le copies)
  exact ⟨near.mono (by gcongr), apart.mono (by gcongr; linarith)⟩

end Rows

theorem muBelow_const (D j : ℕ) : muBelow (fun _ => D) j = j * D := by simp [muBelow]

theorem muBar_const (hκ : 7 ≤ κ) (D : ℕ) : muBar (κ - 1) (fun _ => D) = muBar₂ D κ := by
  rw [muBar, muBelow_const, Finset.sup_const ⟨0, by simp; omega⟩, muBar₂]

/-- `μ̄ ∑ (1 + μ_(<i)) h ≤ 𝖲` -/
theorem sum_le_sz₂ (hκ : 7 ≤ κ) : ∑ j ∈ Finset.range (κ - 1),
    muBar (κ - 1) (fun _ => c + b) * (1 + muBelow (fun _ => c + b) j) * hh c b d κ ≤ sz₂ c b d κ :=
  (sum_lists_le fun _ _ => le_rfl).trans_eq (by rw [muBar_const hκ, muBelow_const, sz₂])

theorem prepCount₂_le (hd : 1 ≤ d) : prepCount₂ c b d κ ≤ sz₂ c b d κ := by
  simpa only [prepCount₂, sz₂, muBelow_const] using
    sum_lists_le (μ := fun _ => c + b) (a := muBar₂ (c + b) κ) fun j _ => singleCount_le (j := j + 2) hd

end QL.Four

/-! ## Size and space (Step 4) -/

namespace QL

open Crypto Matrix Ket Sieve F2 Stab Four
open scoped Staged

variable {Q : QCtx} {c b d n κ : Q.par.ι → ℕ} {G N : Q.all.ι → Type} [∀ j, Group (G j)] [∀ j, Enc (N j)]
  [∀ j, Zero (N j)] {e : ∀ j, G j ≃ V (n (Q.π j))}
  {elt : ∀ j, (Fin (c (Q.π j) + b (Q.π j)) → ℕ) → G j}
  {F : ∀ j, Staged (Fam (c (Q.π j)) (b (Q.π j)) (d (Q.π j)) × N j) (Fam (c (Q.π j)) (b (Q.π j)) (d (Q.π j)) × N j)}

variable [Extra] [Sockets]

/-- The given algorithms and circuits: products and inverses, the elements `1 + ∑ a_t x̄_t` for even `a_t < 2^(κ+4)`,
and the Fourier transform. -/
structure Four.Given (Q : QCtx) {c b d n : Q.par.ι → ℕ} (κ : Q.par.ι → ℕ) {G N : Q.all.ι → Type} [∀ j, Group (G j)]
    [∀ j, Enc (N j)] [∀ j, Zero (N j)] (e : ∀ j, G j ≃ V (n (Q.π j)))
    (elt : ∀ j, (Fin (c (Q.π j) + b (Q.π j)) → ℕ) → G j)
    (F : ∀ j, Staged (Fam (c (Q.π j)) (b (Q.π j)) (d (Q.π j)) × N j) (Fam (c (Q.π j)) (b (Q.π j)) (d (Q.π j)) × N j)) :
    Prop where
  coded : Stab.Coded Q e
  hc : PolyU Q.par c
  hb : PolyU Q.par b
  hd : PolyU Q.par d
  hκ : PolyU Q.par κ
  reg : Q.Reg N
  zero : Poly Q.all fun j => (0 : N j)
  elt : Poly (Q.all.ext (fun j => Fin (c (Q.π j) + b (Q.π j)) → ℕ) fun j a => ∀ t, 2 ∣ a t ∧ a t < 2 ^ (κ (Q.π j) + 4))
    fun p => e p.1 (elt p.1 p.2.1)
  fourier : QStg Q True ⊤ ⊤ F

variable (h : Four.Given Q κ e elt F)
include h

theorem Four.Given.weakenPar {α : Q.par.ι → Type} [∀ i, Enc (α i)] {P : ∀ i, α i → Prop} :
    Four.Given (Q.extPar α P) (c := fun p => c p.1) (b := fun p => b p.1) (d := fun p => d p.1) (n := fun p => n p.1)
      (fun p => κ p.1) (fun p => e p.1) (fun p => elt p.1) fun p => F p.1 :=
  ⟨h.coded.weakenPar, h.hc.weaken, h.hb.weaken, h.hd.weaken, h.hκ.weaken, h.reg.extPar, h.zero.weaken,
    h.elt.le Ctx.Le.refl.ext.under, h.fourier.weakenPar⟩

theorem Four.Given.congr {g : ∀ j, (Fin (c (Q.π j) + b (Q.π j)) → ℕ) → G j}
    (even : ∀ j a, (∀ t, 2 ∣ a t) → g j a = elt j a) : Four.Given Q κ e g F :=
  { h with elt := h.elt.congr fun p => congrArg _ (even _ _ fun t => (p.2.2 t).1).symm }

theorem Four.Given.window {lo m i : Q.par.ι → ℕ} (hlo : Poly Q.par lo) (hm : PolyU Q.par m) (hi : PolyU Q.par i)
    (bd : ∀ p, 1 ≤ i p ∧ i p ≤ κ p) : Poly (Q.on fun j => V (m (Q.π j)))
      fun p => e p.1 (window (elt p.1) (lo (Q.π p.1)) (m (Q.π p.1)) (i (Q.π p.1)) p.2.1) := by
  refine h.elt.feed (f := fun j a => e j (elt j a)) Ctx.Le.refl.ext (by poly) fun p t => ?_
  split
  · exact ⟨(dvd_pow_self 2 (Nat.ne_of_gt (bd _).1)).mul_right _, (Nat.mul_le_mul_left _ (Nat.le_of_lt_succ
      (ZMod.val_lt (n := 2) _))).trans_lt ((mul_one _).trans_lt (Nat.pow_lt_pow_right one_lt_two
        (by have := bd (Q.π p.1); omega)))⟩
  · exact ⟨dvd_zero _, Nat.two_pow_pos _⟩

/-- The series is computable. -/
theorem Four.Given.computable : Computable Q e (fun i => κ i - 1) (μ := fun i _ => c i + b i)
    fun j l => Four.window (elt j) 0 (c (Q.π j) + b (Q.π j)) (l + 1) :=
  have hD := (h.hc.un_add h.hb).weaken (α := fun _ => UnaryNumber) (P := fun i l => l.n < κ i - 1)
  have tests := h.weakenPar.window (.const 0) hD (i := fun p => p.2.1.n + 1) (by exact Poly.un_succ Poly.var.un_n)
    fun p => by have : p.2.1.n < κ p.1 - 1 := p.2.2; omega
  ⟨h.coded, h.hκ.un_sub (.const (UnaryNumber.mk 1)), hD, tests.congr fun _ => rfl⟩

namespace Four.Given

variable {h' k : Q.par.ι → ℕ} {start : ∀ j, Preparation (V (n (Q.π j)))}

local notation "strings" j => fun a => e j (elt j a)

private theorem pairs : Acting Q True ⊤ fun j => (square (.of (e j))).regular :=
  have ⟨hQ, hn, one, mul, inv, _⟩ := h.coded
  have length := hQ.poly (hn.un_add hn)
  .regular ⟨hQ, hn.un_add hn, one.fin_append one, .fitVec length.weaken (by staged [square, Poly.fstOf, Poly.sndOf]),
    .fitVec length.weaken (by staged [square, Poly.fstOf, Poly.sndOf]), fun _ => by rw [square_of]; simp [Strings.of]⟩

private theorem onDiagonal : Acting Q True ⊤ fun j => onDiagonal (square (.of (e j))).regular :=
  ⟨h.coded.ok, h.coded.reg, h.pairs.occ, (h.pairs.weaken h.coded.reg).given (Poly.var.fin_append .var)⟩

private theorem onBoth : Acting Q True ⊤ fun j => onBoth (Strings.of (e j)).regular :=
  have single := (Acting.regular (rev := True) h.coded).weaken h.pairs.elt
  have length := (h.coded.ok.poly h.coded.len).weaken
  ⟨h.coded.ok, h.pairs.elt, .of_small (h.coded.reg.prod h.coded.reg),
    (single.given (.fstOf length .var)).tensor_all (single.given (.sndOf length .var))⟩

private theorem conversion [Extra.Had] {R : Q.all.ι → Type} [∀ j, Enc (R j)] [∀ j, Enc.Injective (R j)]
    {T : ∀ j, Action (V (n (Q.π j))) (R j)} (hT : Acting Q True ⊤ T)
    {lo μ i : Q.par.ι → ℕ} (hlo : Poly Q.par lo) (hμ : PolyU Q.par μ) (hi : PolyU Q.par i)
    (bd : ∀ p, 1 ≤ i p ∧ i p ≤ κ p) : QStg Q False ⊤ ⊤ fun j =>
      conversion (e j 1) true 1 (Four.window (strings j) (lo (Q.π j)) (μ (Q.π j)) (i (Q.π j))) (T j) :=
  hT.conversion h.coded.len hμ (d := fun _ => 1) (.const (UnaryNumber.mk 1)) h.coded.one (c := fun _ => true)
    (.const true)
    (h.window hlo hμ hi bd)

private theorem converted [Extra.Had] {R : Q.all.ι → Type} [∀ j, Enc (R j)] [∀ j, Enc.Injective (R j)]
    {P : ∀ j, Preparation (R j)}
    (hP : CNested Q start h' k P) {T : ∀ j, Action (V (n (Q.π j))) (R j)} (hT : Acting Q True ⊤ T)
    {lo μ i : Q.par.ι → ℕ} (hlo : Poly Q.par lo) (hμ : PolyU Q.par μ) (one : ∀ p, 1 ≤ μ p) (hi : PolyU Q.par i)
    (bd : ∀ p, 1 ≤ i p ∧ i p ≤ κ p) : CNested Q start (fun p => (μ p + 1) * h' p) (fun p => k p + 1)
      fun j => converted (.of (e j)) (strings j) (P j) (T j) (lo (Q.π j)) (μ (Q.π j)) (i (Q.π j)) :=
  have operations := h.conversion hT hlo hμ hi bd
  hP.node hμ.un_succ (fun p => Nat.succ_le_succ (one p)) h.coded.reg (Small.snd operations.tgt.small fun _ => 0)
    operations

variable [∀ j, Enc.Injective (N j)]

/-- The circuit `W_i` on fresh qubits and the registers, and the embedding. -/
private theorem stage [Extra.Had] {i : Q.par.ι → ℕ} (hi : PolyU Q.par i) (bd : ∀ p, 1 ≤ i p ∧ i p ≤ κ p) :
    QStg Q False ⊤ ⊤ fun j => stageStep (e j) (F j) (quadMap (elt j) (i (Q.π j))) := by
  have hQ := h.coded.ok
  have hc : PolyU Q.all fun j => c (Q.π j) := hQ.poly h.hc
  have hb : PolyU Q.all fun j => b (Q.π j) := hQ.poly h.hb
  have hd : PolyU Q.all fun j => d (Q.π j) := hQ.poly h.hd
  have hJ := PolyEnum.regs hc hb hd
  have hI := hJ.prod .bit
  have circuit := QStg.stageCircuit h.hc h.hb h.hd h.pairs h.reg h.fourier
    (φ := fun j => quadMap (strings j) (i (Q.π j)))
    (h.elt.feed (f := fun j a => e j (elt j a)) Ctx.Le.refl.ext (by poly) fun p s => ?_)
  · have unknowns := (Poly.pi_zero (.fin (n₀.polyU hc hb hd)) (.const (0 : ZMod 2))).mk (.const (0 : ZMod 2))
    have selected := (Poly.pi_zero hJ (.const (0 : ZMod 2))).mk ((unknowns.mk unknowns).mk (.const (0 : ZMod 2)))
    have family := (Poly.pi_zero (hI.prod (.fin hc)) (.const (0 : ZMod 16))).mk
      (Poly.pi_zero (hI.prod (.fin hb)) (.const (0 : ZMod 4)))
    have embed := ((h.pairs.stageAction hQ h.hc h.hb h.hd h.coded.one).beside h.reg).embedding
      (h.coded.len.un_add h.coded.len)
    exact (QStg.injection (f := fun _ x => ((0, 0, x ∘ (Enumeration.equiv _).symm), 0))
      (fun _ y => y.1.2.2 ∘ Enumeration.equiv _)
      (fun _ x => funext fun _ => by simp) (.mk (selected.weaken.mk (family.weaken.mk (by poly))) h.zero.weaken)
      (by poly) hQ (.pi (.fin hJ.enumCard) h.pairs.elt) circuit.src.small).seq (circuit.drop.seq embed)
  obtain ⟨one, le⟩ := bd (Q.π p.1)
  have key {k v w : ℕ} (hv : v < w) (hw : 2 ^ k * w = 16) :
      2 ∣ 2 ^ (i (Q.π p.1) + k) * v ∧ 2 ^ (i (Q.π p.1) + k) * v < 2 ^ (κ (Q.π p.1) + 4) := by
    refine ⟨(dvd_pow_self 2 (by omega)).mul_right _, (Nat.mul_lt_mul_of_pos_left hv (Nat.two_pow_pos _)).trans_le ?_⟩
    rw [pow_add, mul_assoc, hw, pow_add]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right two_pos le)
  refine s.addCases (fun s => ?_) fun s => ?_
  · rw [Fin.append_left]; exact key (k := 0) (ZMod.val_lt _) rfl
  · rw [Fin.append_right]; exact key (ZMod.val_lt _) rfl

variable (first : CPrep Q (fun _ => 0) (fun _ => 0) start) (pos : ∀ i, 7 ≤ κ i ∧ 1 ≤ d i)
  (core : ∀ i, 1 ≤ c i ∧ 1 ≤ b i)
include first pos core

omit [∀ j, Enc.Injective (N j)] in
private theorem bottom [Extra.Had] {i : Q.par.ι → ℕ} (hi : Poly Q.par i) :
    CNested Q start (fun p => if i p = κ p - 2 then (c p + 1) ^ 2 else (c p + 1) ^ 3 * (b p + 1)) (fun _ => 4)
      fun j => bottom (.of (e j)) (strings j) (κ (Q.π j)) (start j) (i (Q.π j)) := by
  have regular := Acting.regular (rev := True) h.coded
  have index (t : ℕ) : PolyU Q.par fun p => κ p - t := h.hκ.un_sub (.const (UnaryNumber.mk t))
  have bd {t : ℕ} (small : t ≤ 3) (p) : 1 ≤ κ p - t ∧ κ p - t ≤ κ p := by have := pos p; omega
  have along_c {h' k P} (hP : CNested Q start h' k P) {t : ℕ} (small : t ≤ 3) :=
    h.converted hP regular (lo := fun _ => 0) (.const 0) h.hc (core · |>.1) (index t) (bd small)
  have upper := along_c (along_c (.refl first) (t := 1) (by omega)) (t := 2) (by omega)
  have lower := along_c (h.converted upper regular h.hc.toPoly h.hb (core · |>.2) (index 1) (bd (by omega)))
    (t := 3) le_rfl
  exact (CNested.ite (T := fun p => i p = κ p - 2) (hi.eq (index 2).toPoly)
    (upper.mono (.const 4) fun _ => by omega) lower).congr (fun _ => by split <;> ring) fun _ => rfl

private theorem double [Extra.Had] {i : Q.par.ι → ℕ} (hi : PolyU Q.par i) (bd : ∀ p, 3 ≤ i p ∧ i p + 4 ≤ κ p) :
    CNested Q start (fun p => pairCount (c p) (b p) (d p) (κ p - 2 - i p)) (fun p => 5 + (κ p - i p - 2) / 2)
      fun j => double (.of (e j)) (strings j) (F j) (κ (Q.π j)) (start j) (i (Q.π j)) := by
  have hQ := h.coded.ok
  let k p := (κ p - i p - 2) / 2
  have levels p : k p = (κ p - i p - 2) / 2 := rfl
  have hk : PolyU Q.par k := .of_le (by have := h.hκ; poly [k]) h.hκ fun p => by have := levels p; omega
  have two p : 2 ≤ Enumeration.card (Regs (c p) (b p) (d p)) := by
    have := pos p
    rw [enumCard_regs, wW_eq]
    omega
  have hw := (PolyEnum.regs h.hc h.hb h.hd).enumCard
  have twice := (QStg.injection (f := fun j (x : Fin 2 → V (n (Q.π j))) => (x 0, x 1)) (fun _ y => ![y.1, y.2])
    (fun _ x => by ext1 s; fin_cases s <;> rfl) (hA := .pi .const h.coded.reg) (hB := h.onBoth.occ.small)).seq
    (h.onBoth.embedding (h.coded.len.un_add h.coded.len))
  have base := (h.bottom first pos core (i := fun p => i p + 2 * k p) (by poly)).node (w := fun _ => 2)
    (.const (UnaryNumber.mk 2)) (fun _ => le_rfl) h.pairs.elt (h.coded.reg.prod h.coded.reg) twice
  have stage := h.weakenPar.stage (Q := Q.round k) (i := fun p => i p.1 + 2 * (k p.1 - (p.2.1.n + 1)))
    (.of_le (hi.toPoly.weaken.nat_add ((Poly.const 2).nat_mul (by poly)))
      h.hκ.weaken fun p => by have := bd p.1; have := levels p.1; omega)
    fun p => by
      have := bd p.1
      have := levels p.1
      omega
  have rest := Small.snd stage.tgt.small fun _ => 0
  refine (CNested.levels (w := fun p _ => Enumeration.card (Regs (c p) (b p) (d p)))
    (V := fun j l => stageStep (e j) (F j) (quadMap (elt j) (i (Q.π j) + 2 * (k (Q.π j) - (l + 1)))))
    (P := fun j l => Four.double (.of (e j)) (strings j) (F j) (κ (Q.π j)) (start j)
      (i (Q.π j) + 2 * (k (Q.π j) - l)))
    hk hw hw.weaken (fun p _ _ => ⟨two p, le_rfl⟩) (base.congr (fun _ => rfl) fun j => ?_) stage rest
    fun j l hl => ?_).congr (fun p => ?_) fun j => by simp
  · have := bd (Q.π j)
    have := levels (Q.π j)
    rw [Four.double, ite_eq_right (by omega)]
    rfl
  · have := bd (Q.π j)
    have := levels (Q.π j)
    rw [Four.double, ite_eq_left (by omega),
      show i (Q.π j) + 2 * (k (Q.π j) - (l + 1)) + 2 = i (Q.π j) + 2 * (k (Q.π j) - l) by omega]
    rfl
  · have := bd p
    have := levels p
    rw [Finset.prod_const, Finset.card_range, enumCard_regs]
    split
    · rw [show κ p - 2 - i p = 0 + 2 * k p by omega, pairCount_add, pairCount]
    · rw [show κ p - 2 - i p = 1 + 2 * k p by omega, pairCount_add, pairCount]

private theorem middle [Extra.Had] {i : Q.par.ι → ℕ} (hi : PolyU Q.par i) (bd : ∀ p, 3 ≤ i p ∧ i p + 4 ≤ κ p) :
    CNested Q start (fun p => (b p + 1) ^ 2 * (c p + 1) * pairCount (c p) (b p) (d p) (κ p - 2 - i p))
      (fun p => 5 + (κ p - i p - 2) / 2 + 3)
      fun j => middle (.of (e j)) (strings j) (F j) (κ (Q.π j)) (start j) (i (Q.π j)) :=
  have regular := Acting.regular (rev := True) h.coded
  have inside p : 1 ≤ i p ∧ i p ≤ κ p := by have := bd p; omega
  have single := h.converted (h.double first pos core hi bd) h.onDiagonal (.const 0) h.hc (core · |>.1) hi inside
  have next := h.converted single regular h.hc.toPoly h.hb (core · |>.2) hi.un_succ fun p => by have := bd p; omega
  (h.converted next regular h.hc.toPoly h.hb (core · |>.2) hi inside).congr (fun _ => by ring) fun _ => rfl

omit [∀ j, Enc.Injective (N j)] in
private theorem top [Extra.Had] {t : Q.par.ι → ℕ} (ht : PolyU Q.par t) (bd : ∀ p, t p ≤ 3) :
    CNested Q start (fun p => (c p + b p + 1) ^ t p) (fun p => 0 + t p)
      fun j => top (.of (e j)) (strings j) (κ (Q.π j)) (start j) (t (Q.π j)) := by
  have hD := h.hc.un_add h.hb
  have operations := h.weakenPar.conversion (Q := Q.round t) (Acting.regular (rev := True) h.coded).weakenPar (.const 0)
    hD.weaken (i := fun p => κ p.1 - 1 - p.2.1.n)
      ((h.hκ.weaken.un_sub (.const (UnaryNumber.mk 1))).un_sub Poly.var.un_n)
    fun p => by
      have := pos p.1
      have := bd p.1
      have : p.2.1.n < t p.1 := p.2.2
      omega
  refine (CNested.levels (w := fun p _ => c p + b p + 1)
    (P := fun j => Four.top (.of (e j)) (strings j) (κ (Q.π j)) (start j))
    ht hD.un_succ hD.un_succ.weaken (fun p _ _ => ⟨by have := core p; omega, le_rfl⟩) (.refl first) operations
    (Small.snd operations.tgt.small fun _ => 0) fun _ _ _ => rfl).congr (fun p => ?_) fun _ => rfl
  rw [Finset.prod_const, Finset.card_range, mul_one]

/-- Proof of Theorem 37.13, Step 4: every preparation circuit but `𝒰(2^κ 𝔯)` applies at least two preparation circuits,
which `CNested.node` and `CNested.levels` ask; so there are fewer than `2 h'` applications of them in `𝒰(2^j 𝔯)`, which
`CNested` asserts. They are nested to a depth of at most `2 ℓ`. -/
theorem preparation [Extra.Had] {i : Q.par.ι → ℕ} (hi : PolyU Q.par i) (two : ∀ p, 2 ≤ i p) :
    CNested Q start (fun p => singleCount (c p) (b p) (d p) (κ p) (i p)) (fun p => 2 * (κ p - 1))
      fun j => preparation (.of (e j)) (strings j) (F j) (κ (Q.π j)) (start j) (i (Q.π j)) := by
  have hκ := h.hκ
  have depth : Poly Q.par fun p => 2 * (κ p - 1) := by poly
  refine .cases (T := fun p => κ p ≤ i p + 3) first.fine (by poly) depth h.coded.reg ?_ ?_
  · have top := h.weakenPar.top (first.weakenPar (T := fun p (_ : Unit) => κ p ≤ i p + 3)) (pos ·.1) (core ·.1)
      (t := fun p => κ p.1 - i p.1) (hκ.un_sub hi).weaken fun p => by have : κ p.1 ≤ i p.1 + 3 := p.2.2; omega
    exact (top.mono depth.weaken fun p => by have := two p.1; omega).congr
      (fun p => (ite_eq_left (Nat.sub_le_iff_le_add.2 p.2.2)).symm) fun p => (ite_eq_left p.2.2).symm
  · have middle := h.weakenPar.middle (first.weakenPar (T := fun p (_ : Unit) => ¬κ p ≤ i p + 3)) (pos ·.1) (core ·.1)
      (i := fun p => max (i p.1) 3) (hi.weaken.un_max (.const (UnaryNumber.mk 3))) fun p => by
        have := pos p.1
        have : ¬κ p.1 ≤ i p.1 + 3 := p.2.2
        omega
    have last := h.weakenPar.converted middle (Acting.regular (rev := True) h.coded).weakenPar (.const 0)
      (h.hc.un_add h.hb).weaken (fun p => le_add_right (core p.1).1) (i := fun _ => 2) (.const (UnaryNumber.mk 2))
      fun p => by have := pos p.1; omega
    refine (CNested.ite ((Poly.const 3).nat_le hi.toPoly.weaken)
      (middle.mono depth.weaken fun p => by have := pos p.1; omega)
      (last.mono depth.weaken fun p => by have := pos p.1; omega)).congr (fun p => ?_) fun p => ?_
    · have := two p.1
      rw [singleCount, ite_eq_right (mt Nat.sub_le_iff_le_add.1 p.2.2)]
      split
      · rw [ite_eq_right (by omega), one_mul]
      · rw [ite_eq_left (by omega)]
    · refine .trans ?_ (ite_eq_right p.2.2).symm
      change (if 3 ≤ i (Q.π p.1) then Four.middle _ _ _ _ _ (max (i (Q.π p.1)) 3) else
        Four.converted _ _ (Four.middle _ _ _ _ _ (max (i (Q.π p.1)) 3)) _ _ _ _) = _
      split
      · rw [max_eq_left ‹_›]
      · rw [max_eq_right (by omega)]

end Four.Given

end QL
