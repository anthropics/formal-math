/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.Counts.RankTwo

/-! # Theorem 14.1 (Section 23.4)

The parts (a) to (c) hold by Theorem 17.16; (d) and (e) are derived from Proposition D.4, Proposition 23.5 (b) and
Lemma 23.3. -/

public section

open scoped ENNReal

namespace QL

open Real Alg Approx RankTwo
open Part3 (mStarOver)

/-- On computed queries of at most `m` bits, RankTwo_N is a Las Vegas algorithm with the factor `2^(a log² 2N) m^j`, by
Proposition 23.5. -/
theorem RankTwo.vegas_of_planes {cs a b s : ℕ} {e : Expo ℕ} {d : BinaryTree} (plane : ∀ k, Planes cs a b s e d k)
    {Γ : Ctx} {k m : Γ.ι → ℕ} {q : ∀ i, Query (EN (k i))} (hq : Poly Γ q) (hm : PBd Γ m)
    (large : ∀ i, (2 * 2 ^ k i) ^ Const.CPlane ≤ m i) (le : ∀ i, (q i).bits ≤ m i) :
    Vegas Γ (fun _ => gaussian cs) (fun i => rankTwo _ (q i)) (fun i => (q i).Correct (a0 (2 ^ k i)))
      fun i => quasiR a (2 ^ k i) * m i ^ e.steps := by
  have degree_le (i j l) : (2 * 2 ^ k i) ^ j * m i ^ l ≤ m i ^ (j / Const.CPlane + 1 + l) := by
    have exponent_pos : 0 < Const.CPlane := by
      unfold Const.CPlane Const.CD
      omega
    rw [pow_add _ _ l]
    refine Nat.mul_le_mul_right _
      ((Nat.pow_le_pow_right (by positivity) (Nat.lt_mul_div_succ j exponent_pos).le).trans ?_)
    rw [pow_mul]
    exact Nat.pow_le_pow_left (large i) _
  obtain ⟨z, hz, answer_le⟩ := Small.correct hq.query_degree hq
    (Poly.num_a0 hq.query_degree.toPoly fun _ => Nat.one_le_two_pow)
  refine .of_program (R := d) hq.1 (.const 1) ((hm.pow (b / Const.CPlane + 1 + e.calls)).add (.const 3)) hz
    (hm.pow (s / Const.CPlane + 1 + e.space)) (fun i => ?_) fun i => ?_
  · exact one_le_mul one_le_quasiR (one_le_pow₀ (mod_cast (Nat.pow_pos (by positivity)).trans_le (large i)))
  · obtain ⟨calls, steps⟩ := (plane _).cost (q i) _ (le i)
    exact ⟨steps.mono (by simp), calls.mono fun I fits => (fits.1.mono le_rfl (degree_le ..) I).size_le I,
      steps.sure.mono (answer_le i), ((plane _).space _ _ (le i)).mono (degree_le ..)⟩

namespace Approx

section
variable {k δ : ℕ} (U : LatData (EN k) (Fin δ)) {η : ℚ} (h : ParOk (2 ^ k, δ, η))
include h

/-- Theorem 14.1 (a) to (c), by Theorem 17.16, for answers of any length. -/
theorem approxN_sure : (approxN k δ U η).Sure ⊤ (Part3.Approximates Const.CR U η) :=
  .answer (ans' := ⊤) (fun _ _ _ => trivial) ((approx_spec h U).mono fun _ => And.left).of_top

/-- Proof of Theorem 14.1: every `m ≥ mDim`, such as `m_*` (`ParOk.mDim_le`), is an upper bound for the dimensions in
Proposition D.4 and for the bit lengths of the inputs of the rank-two oracle. -/
theorem approx_asks_mDim [Part3.Apps] {m : ℕ} (hm : mDim (2 ^ k) δ η ≤ m) :
    (approx U η).Asks ⊤ (Sum.elim (OnInstance m) fun q => q.bits ≤ m) := by
  have dim_le : 2 ^ k * (2 * DOf (2 ^ k) δ η + 1) ^ δ ^ 2 ≤ m := (setting h).mul_pow_le_mDim.trans hm
  refine (approx_asks_le h U).mono ?_
  rintro (q | q) hq
  · exact OnInstance.mono dim_le q hq
  · exact hq.trans ((queryBits_le h).trans dim_le)

/-- Theorem 14.1 (d): the dimensions of the sampling instances. -/
theorem approxN_asks_of_le [Part3.Apps] {m : ℕ} (hm : mDim (2 ^ k) δ η ≤ m) (plane : mDim (2 ^ k) 4 1 ≤ m) :
    (approxN k δ U η).Asks ⊤ (OnInstance m) :=
  .answer (ans' := ⊤) (fun _ _ _ => trivial) (approx_asks_mDim U h hm).of_top fun q _ =>
    (rankTwo_asks_mDim q).mono (OnInstance.mono plane)

/-- Proof of Theorem 14.1: m_* is an upper bound for the dimensions in Proposition 23.5 (b). -/
theorem ParOk.pow_CPlane_le : (2 * 2 ^ k) ^ Const.CPlane ≤ mStarOver Const.CR k δ η :=
  have ⟨_, hδ, η_pos, η_le⟩ := h
  Part3.pow_CPlane_le_mStarOver η_pos η_le hδ

/-- The same dimensions in terms of `mDim`; the executions of Approx in RankTwo_N have the rank four. -/
theorem approxN_asks [Part3.Apps] : (approxN k δ U η).Asks ⊤ (OnInstance (mDim (2 ^ k) (max δ 4) η)) :=
  have one_le : (1 : ℝ) ≤ 2 * (2 ^ k : ℕ) := mod_cast by have := h.1; omega
  have base : (2 * (2 ^ k : ℕ) / 1 : ℝ) ≤ 2 * (2 ^ k : ℕ) / η := by gcongr; exacts [h.cast_pos, h.cast_le_one]
  have one_le_base := (one_le.trans_eq (div_one _).symm).trans base
  approxN_asks_of_le U h (mDim_mono h.cast_pos le_rfl one_le_base (le_max_left ..))
    (mDim_mono one_pos base one_le_base (le_max_right ..))

end

/-! An `Approx.Input` is a lattice `U` of rank `δ ≥ 2` over `𝒪_N`, `N = 2 ^ k`, whose metric is defined over `E_N`, and
a rational number `0 < η ≤ 1`. -/

namespace Input

variable (x : Input)

theorem two_le : 2 ≤ x.δ := x.ok.2.1

theorem η_pos : 0 < x.η := have ⟨_, _, pos, _⟩ := x.ok; pos

theorem η_le : x.η ≤ 1 := have ⟨_, _, _, le⟩ := x.ok; le

end Input

end Approx

/-- Theorem 14.1 for the constant `c_s` and the tree program `R`. The numbers `m_*`, `m_♯` and the bound in (c) are
formed with `C₀`, the exponents in (d) and (e) are `a` and `e`; in the paper all these are one constant `C`. The input
is given, and its bit length is measured, as in Definition C.2. -/
@[expose] def TheoremR (cs C₀ a : ℕ) (e : Expo (ℕ × ℕ)) (R : BinaryTree) : Prop :=
  ∀ (x : Input) (β : ℕ), bits (x.U, x.η) ≤ β → SamplesIn cs R (enc (x.U, x.η)) (approxN x.k x.δ x.U x.η)
    (Part3.Approximates C₀ x.U x.η) (quasiR a (2 ^ x.k)) (mStarOver C₀ x.k x.δ x.η) β e

/-- The proof of Theorem 14.1 (Section 23.4) for the tree programs (trusted form: `Part3.TheoremR`). The exponents
in (d) and (e) may depend on `c_s`, the constant `Const.CR` in `m_*`, `m_♯` and (c) does not. Bit lengths of calls and
steps are bounded by Proposition D.4, Proposition 23.5 (b) and Lemma 23.3; (a) to (c) for answers of any length are
`approxN_sure`. -/
theorem theoremR (cs : ℕ) : ∃ᵈ (a : ℕ) (e : Expo (ℕ × ℕ)) (R : BinaryTree), TheoremR cs Const.CR a e R := by
  obtain ⟨-, -, programs⟩ := planes
  obtain ⟨d, a, b, s, e₀, plane⟩ := programs cs
  let m (x : Input) := mStarOver Const.CR x.k x.δ x.η
  have input : Poly (printedInputs m) fun x => (x.U, x.η) := poly_printed
  have hm : PBd (printedInputs m) m := pbd_printed
  have large (x : Input) : (2 * 2 ^ x.k) ^ Const.CPlane ≤ m x := x.ok.pow_CPlane_le
  have whole : Vegas (printedInputs m) (fun _ => gaussian cs) (fun x => approxN x.k x.δ x.U x.η)
      (fun x => Part3.Approximates Const.CR x.U x.η) fun x => quasiR a (2 ^ x.k) * m x ^ e₀.steps := by
    refine (Vegas.approx Input.ok input.fst input.snd (hm.of_le fun x => mul_pow_le_mStarOver x.ok)).correct.answer
      (vegas_of_planes plane .var hm.weaken (fun p => large p.1) ?_) fun x =>
        one_le_mul one_le_quasiR (one_le_pow₀ (mod_cast Part3.mStarOver_pos x.η_pos))
    rintro ⟨x, q, asked⟩
    exact (approx_asks_mDim _ x.ok x.ok.mDim_le).of_top _ asked
  obtain ⟨R, e, cost⟩ := whole.samples
    (fun x => (approxN_asks_of_le x.U x.ok x.ok.mDim_le ((mDim_plane_le Nat.one_le_two_pow).trans (large x))).of_top)
    (by unfold Const.CPlane Const.CD; omega)
    (fun x => (pow_le_pow_left' (Nat.le_mul_of_pos_right 2 (pow_pos two_pos _)) _).trans (large x))
    fun x => two_pos.trans_le x.two_le_bits
  exact ⟨a, { e with steps := (e₀.steps + e.steps.1, e.steps.2) }, R, fun x β hβ => (cost x β hβ).absorb⟩

/-- Theorem 14.1 (d), (e), for a family of inputs. -/
theorem TheoremR.vegas {cs a : ℕ} {e : Expo (ℕ × ℕ)} {R : BinaryTree} (h : TheoremR cs Const.CR a e R) {Γ : Ctx}
    {k δ : Γ.ι → ℕ} {U : ∀ i, LatData (EN (k i)) (Fin (δ i))} {η : Γ.ι → ℚ} (ok : ∀ i, ParOk (2 ^ k i, δ i, η i))
    (hU : Poly Γ U) (hη : Poly Γ η) (hm : PBd Γ fun i => mStarOver Const.CR (k i) (δ i) (η i)) :
    Vegas Γ (fun _ => gaussian cs) (fun i => approxN (k i) (δ i) (U i) (η i))
      (fun i => Part3.Approximates Const.CR (U i) (η i)) fun i => quasiR a (2 ^ k i) :=
  have input : Poly Γ fun i => (U i, η i) := hU.mk hη
  SamplesIn.vegas input.1 hm input.bits_bd fun i => h ⟨k i, δ i, U i, η i, ok i⟩ _ le_rfl

end QL
