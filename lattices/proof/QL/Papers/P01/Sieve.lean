/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDetails.P01.PartOne
public import QLStatement.P01.Lemmas.Circuits.Boxed
import QL.P01.Part1.Written.Lifting
import QL.P01.Stab.GivenPair
import QL.P01.Part1.Written.BoxCount
import QL.Papers.P01.Circuits
import QL.Papers.P01.Hiding
import QL.Quantum.Listing.Written.Counted
import QL.Quantum.Texts.Calls.Trusted
import QL.Quantum.Built.Applied
import QL.Papers.P01.Hermite
public import QLStatement.Base.Model.Lawful

/-! # Paper 1: Theorem 4.11 in its minimal form -/

public section

namespace QL.P01

open Crypto Matrix Common Sieve F2 QL.BinaryTree

variable {r k : ℕ} {G : Square r}

private theorem hiddenSubgroup_eq (hG : Matrix.PosDef G) : hiddenSubgroup G k = Gamma.hidden k hG :=
  Set.ext fun _ => hiddenSubgroup_iff hG

private theorem generateHidden_of (hG : Matrix.PosDef G) {L : Fin r → Gamma G k}
    (h : Subgroup.closure (Set.range L) = Gamma.hidden k hG) : GenerateHidden L := by
  rw [GenerateHidden, hiddenSubgroup_eq hG, ← h]
  refine ⟨fun l => Subgroup.subset_closure ⟨l, rfl⟩, fun S one members closed g hg => ?_⟩
  have : Finite (Gamma G k) := Nat.finite_of_card_ne_zero (card_gamma.trans_ne (by positivity))
  have mem : g ∈ (Subgroup.closure (Set.range L)).toSubmonoid := hg
  rw [Subgroup.closure_toSubmonoid_of_finite] at mem
  exact Submonoid.closure_induction (motive := fun x _ => x ∈ S) (by rintro _ ⟨l, rfl⟩; exact members l) one
    (fun _ _ _ _ hx hy => closed _ hx _ hy) mem

private theorem enc_mat (L : Fin r → Gamma G k) : enc (fun l => (L l).mat) = enc L := by
  change enc (List.map (fun l => (⟨l, (L l).mat⟩ : Σ _, _)) _) = enc (List.map (fun l => (⟨l, L l⟩ : Σ _, _)) _)
  simp only [enc_eq_list, List.map_map]
  rfl

/-- Theorem 4.11, from the form with `Prep` as one further gate. -/
theorem theorem_4_11_of [method : Elimination] (h : ∀ 𝒢 : GateSet, 𝒢.Elementary → ∃ P C, LiftBoxed 𝒢 P C) :
    Theorem_4_11 := by
  refine ⟨method, fun 𝒢 elementary => ?_⟩
  obtain ⟨P, C, lifts⟩ := h 𝒢 elementary
  refine ⟨P, C, fun r k Q a m w V gates => ?_⟩
  intro D N hr rQ hk kQ wf wf' size size' ⟨G₀, x₀, Δ₀, ε₀, first⟩
  let D₀ : Circuits (r * r * k) 𝒢.Gate := ⟨a, m, w, [], gates⟩
  obtain ⟨listed, counted⟩ := lifts r k Q D₀ V ⟨⟨hr, rQ⟩, ⟨hk, kQ⟩, ⟨wf, wf'⟩, size, size'⟩
  have each G x Δ ε₁ (ok : PreparesHidingState D G x Δ ε₁) : ∃ 𝒞 : Common.QuantumCircuit (𝒢.adjoin V).Gate,
      𝒞.IsUniform P (UnaryNumber.mk r, UnaryNumber.mk Q, UnaryNumber.mk k, D₀.boxed V) ((Q + 2) ^ C) ∧
        (𝒞.WellFormed ∧ 𝒞.size ≤ N * (Q + 2) ^ C ∧ 𝒞.uses (𝒢.box V) ≤ N ∧ 𝒞.uses (𝒢.boxInv V) = 0) ∧
      let input := bitsOf ((G.map (↑) : Square r (ZMod (2 ^ k))), x)
      let law (method : Elimination) : PMF (Fin r → Gamma G k) := liftLaw Δ (D.state x) method.basis (k - 1)
      input.length ≤ 𝒞.inputQubits ∧ (∀ S, circuitProbability 𝒞 input (bitsOf '' S) = (law method).prob S) ∧
        ∀ method, 1 - 1 / 16 - N * ε₁ ≤ (law method).prob {L | GenerateHidden L} := by
    obtain ⟨form, applies, Θ, hides, near⟩ := ok
    replace form := form.posDef
    let U : Representation (Gamma G k) (Fin m → Bool) := ⟨Δ, hides.neutral, hides.multiplicative, hides.unitary⟩
    have hidden : Hides U (Gamma.hidden k form) Θ :=
      ⟨fun g hg => hides.one g (hiddenSubgroup_eq form ▸ hg), fun g hg => hides.zero g (hiddenSubgroup_eq form ▸ hg)⟩
    have state : D.state x = (((D₀.boxed V).prepare x).mat · ()) := D.state_eq x
    have source : (D₀.boxed V).Source x Gamma.bits U (.closure (Gamma.signs G k)) ε₁ :=
      ⟨(D.applies_iff x).1 applies, Θ, closure_signs form ▸ hidden, state ▸ near⟩
    let situation : LiftData r k (D₀.boxed V) := ⟨G, x, form, U, ε₁, source⟩
    obtain ⟨𝒞, lists, -, small, carries⟩ := listed {situation} (Set.injOn_singleton ..) ⟨⟨situation, rfl⟩⟩
    have unit := Circuits.nsq_prepare (D := D₀.boxed V) (x := x) ⟨wf, wf'⟩
    have law := (situation.hasLaw ⟨wf, wf'⟩ source).map fun L l => (L l).mat
    refine ⟨𝒞, lists, ⟨carries.1, mod_cast small, (counted situation).1 𝒞 lists⟩, carries.2.1 ⟨situation, rfl⟩,
      fun S => ?_, fun method => (thm_sieve.generates hk (method.spec _ _) hidden (state ▸ unit) near).trans
        (PMF.pr_mono _ fun L => generateHidden_of form)⟩
    have read := Consistency.pr_law_eq carries (x := ⟨situation, rfl⟩) law (enc '' S)
    rw [PMF.pr_map, ← state] at read
    refine (congrArg (PMF.prob _) (Set.ext fun y => ?_)).trans (read.trans (congrArg _ (Set.ext fun L => ?_)))
    · simp [bitsOf]
    · exact (congrArg (· ∈ enc '' S) (enc_mat L)).to_iff.trans Enc.Injective.inj.mem_set_image
  obtain ⟨𝒞, lists, ⟨wf, small, boxes, free⟩, -⟩ := each G₀ x₀ Δ₀ ε₀ first
  refine ⟨𝒞, wf, lists, small, boxes, free, fun G x Δ ε₁ ok => ?_⟩
  obtain ⟨_, lists', -, good⟩ := each G x Δ ε₁ ok
  exact lists'.unique lists ▸ good

/-- The hypotheses can be met: for `J = ℤ` and `κ = 2` we have `H = Γ`, which the state of an empty register hides. -/
example (𝒢 : GateSet) : ∃ (V : unitaryGroup (BitVec (0 + 0 + 0)) ℂ) (G : Square 1) (Δ : Gamma G 1 → _),
    let D : GivenCircuits (1 * 1 * 1) (𝒢.adjoin V).Gate := ⟨0, 0, 0, [⟨⟨0, Nat.succ_pos _⟩, id, fun _ _ => id⟩], []⟩
    D.prep.WellFormed ∧ D.action.WellFormed ∧ PreparesHidingState D G nofun Δ 0 := by
  have all (g : Gamma (1 : Square 1) 1) : g ∈ hiddenSubgroup 1 1 := by
    have bit : ∀ a : ZMod (2 ^ 1), (a.val : ℤ) * a.val = a.val ∧ a = (-(a.val : ℤ) : ℤ) := by decide
    refine ⟨-g.mat.map fun a => (a.val : ℤ), ⟨?_, ?_, _, (neg_mul ..).symm⟩, ?_⟩ <;> ext a b
    · simpa [mul_apply, Subsingleton.elim a 0, Subsingleton.elim b 0] using (bit (g.mat 0 0)).1
    · simp [Subsingleton.elim a b]
    · exact (bit _).2
  refine ⟨1, 1, fun _ => 1, ⟨fun _ _ q => q.elim0, by simp⟩, ⟨nofun, .nil⟩, by simpa [IsGramMatrix] using PosDef.one,
    fun g y z y' => ?_, fun _ => 1,
    ⟨rfl, fun _ _ => (one_mul _).symm, fun _ => by simp, fun _ _ => by simp [dotProduct],
      fun g off => (off (all g)).elim⟩, ?_⟩
  · simp [circuitOperator, one_apply, Subsingleton.elim y y', Subsingleton.elim z 0]
  · have state y : GivenCircuits.state (n := 1 * 1 * 1) (G := (𝒢.adjoin 1).Gate)
        ⟨0, 0, 0, [⟨⟨0, Nat.succ_pos _⟩, id, fun _ _ => id⟩], []⟩ nofun y = 1 :=
      (congrFun₂ ((Matrix.one_mul _).trans (onQubits_id 1)) _ _).trans
        ((congrArg _ (Subsingleton.elim (α := BitVec 0) ..)).trans (one_apply_eq _))
    exact (congrArg (stateDistance · fun _ => 1) (funext state)).trans_le (by simp [stateDistance, stateNorm])

end QL.P01
