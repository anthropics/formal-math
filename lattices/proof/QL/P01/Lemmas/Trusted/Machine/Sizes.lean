/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Tie.Run.Composition
import QL.Text.Alg.Vegas.Composition
public import QL.P01.Zero.Trusted.Finder

/-! # Tree programs with a sampling oracle and a rank-two oracle: Proposition D.4, Step 1 of the proof of Lemma 23.6 -/

public section

namespace QL.Part3

open Alg Machine Approx ModuleLattices _root_.QL.RankTwo

variable {k cs ca : ℕ} {a₀ : ℚ}

theorem isA0_a0 (k : ℕ) : IsA0 k (a0 (2 ^ k)) := near_a0 Nat.one_le_two_pow

open scoped MatrixOrder in
private theorem IsA0.correct (h : IsA0 k a₀) {q : Query (EN k)} : ∀ {y}, q.Correct a₀ y → q.Correct (4 * a0 (2 ^ k)) y
  | .inr _, line => line
  | .inl _, form => ⟨form.integral, form.lower, totLe_smul_iff.2 fun v => (totLe_smul_iff.1 form.upper v).trans <| by
      have le : (a₀ : ℝ) ≤ 4 * a0 (2 ^ k) := h.le_four.trans (mul_le_mul_of_nonneg_left (isA0_a0 k).le zero_le_four)
      have x_nonneg : (0 : ℝ) ≤ q.x := q.x_pow.pos.le
      exact smul_le_smul_of_nonneg_right (by push_cast; gcongr) (totPos_gram q.r_pos q.t v).posSemidef.nonneg⟩

/-- The exponent `ca` bounds the lengths of the correct answers and of the zero form. -/
@[expose] def ShortAnswers (ca : ℕ) : Prop := ∀ k a₀, IsA0 k a₀ → ∀ (q : Query (EN k)) y,
  q.Correct a₀ y ∨ y = .inl 0 → 2 * leafCount y ≤ (2 * leafCount q) ^ ca

theorem poly_zero {Γ : Ctx} {k : Γ.ι → ℕ} {q : ∀ i, Query (EN (k i))} (hq : Poly Γ q) :
    Poly Γ fun i => (.inl 0 : Answer (EN (k i))) :=
  have degree := hq.query_degree
  by poly

/-- Correct answers have polynomially many bits. -/
theorem exists_shortAnswers : ∃ᵈ ca : ℕ, ShortAnswers ca := by
  let Γ : Ctx := ⟨Σ k, Query (EN k), fun p => enc p.2, fun p => 2 * leafCount p.2⟩
  have hq : Poly Γ fun p => p.2 := ⟨.inp, PBd.sz.of_le fun _ => Nat.le_mul_of_pos_left _ two_pos⟩
  obtain ⟨_, bound, short⟩ := Small.correct hq.query_degree hq
    ((Poly.const 4).rat_mul (Poly.num_a0 hq.query_degree.toPoly fun _ => Nat.one_le_two_pow))
  obtain ⟨c, le⟩ := ((PBd.const 2).mul (bound.max (poly_zero hq).leafCount)).exists_le_pow
    fun p => Nat.le_mul_of_pos_right 2 (BinaryTree.size_pos _)
  refine ⟨c, fun k _ near q y hy => (Nat.mul_le_mul_left 2 ?_).trans (le ⟨k, q⟩)⟩
  obtain correct | rfl := hy
  exacts [le_max_of_le_left (short ⟨k, q⟩ y (near.correct correct)), le_max_right ..]

theorem ShortAnswers.planeAns (short : ShortAnswers ca) (near : IsA0 k a₀) {q : Query (EN k)} {y}
    (h : planeAns ca a₀ q y) : 2 * leafCount y ≤ (2 * leafCount q) ^ ca := h.elim (short k a₀ near q y <| .inl ·) id

/-- The oracles of the texts. -/
noncomputable abbrev both (cs ca k : ℕ) (a₀ : ℚ) : Oracles (Two (EN k)) := twoOracles (2 * cs) ca a₀

/-- With the oracles for `c_s` and `ca` the tree program `R` carries out `t` on `x`; the number `z` bounds the expected
number of steps, all lengths and the space. -/
structure RunsTwo (cs ca z : ℕ) (a₀ : ℚ) (R x : BinaryTree) {β : Type} [Enc β] (t : Alg (Two (EN k)) β) : Prop where
  size : x.size ≤ z
  runs : RunsIn (both cs ca k a₀) R x t ⊤ 1 z z z z
  answers : t.Asks (both cs ca k a₀).ans fun q => ∀ a, (both cs ca k a₀).ans q a → leafCount a ≤ z

section
variable {ι : Type} {α β : ι → Type} [∀ i, Enc (α i)] [∀ i, Enc (β i)] {k : ι → ℕ} (a₀ : ι → ℚ) (u : ι → ℕ)
  (x : ∀ i, α i) (t : ∀ i, Alg (Two (EN (k i))) (β i)) (R : BinaryTree)

/-- The same for a family, with the `A`-th power of `u β` as the bound. -/
@[expose] def AllRunTwo (cs ca A : ℕ) : Prop :=
  ∀ i, RunsTwo cs ca ((u i * leafCount (x i)) ^ A) (a₀ i) R (enc (x i)) (t i)

variable {a₀ u x t R} (two : ∀ i, 2 ≤ u i) (near : ∀ i, IsA0 (k i) (a₀ i)) (short : ShortAnswers ca)
include two near short

theorem exists_allRunTwo {P}
    (vegas : Vegas ⟨ι, fun i => enc (x i), fun i => u i * leafCount (x i)⟩ (fun i => both cs ca (k i) (a₀ i)) t P 1) :
    ∃ᵈ (R : BinaryTree) (A₀ : ℕ), ∀ A ≥ A₀, AllRunTwo a₀ u x t R cs ca A := by
  obtain ⟨R, Y, Q, O, Z, hY, hQ, hO, hZ, runs⟩ := vegas.runs
  obtain ⟨r, hr, samples⟩ := exists_answers (2 * cs) hQ
  have large i : 2 ≤ u i * leafCount (x i) := (two i).trans (Nat.le_mul_of_pos_right _ (BinaryTree.size_pos _))
  obtain ⟨A₀, bound⟩ := ((((((hY.add hQ).add hO).add hZ).add hr).add (((PBd.const 2).mul hQ).pow ca)).add
    .sz).exists_le_pow large
  refine ⟨R, A₀, fun A hA i => ?_⟩
  have le : Y i + Q i + O i + Z i + r i + (2 * Q i) ^ ca + u i * leafCount (x i) ≤ (u i * leafCount (x i)) ^ A :=
    (bound i).trans (Nat.pow_le_pow_right (two_pos.trans_le (large i)) hA)
  have input : (enc (x i)).size ≤ u i * leafCount (x i) := Nat.le_mul_of_pos_left _ (two_pos.trans_le (two i))
  have run := (runs i).mono (t' := 1) (Y' := (u i * leafCount (x i)) ^ A) (Q' := (u i * leafCount (x i)) ^ A)
    (O' := (u i * leafCount (x i)) ^ A) (Z' := (u i * leafCount (x i)) ^ A)
    (mul_le_mul_right (Nat.cast_le.2 (by omega)) _) (by omega) (by omega) (by omega)
  refine ⟨by omega, { run with solves := { run.solves with sure := fun _ _ => trivial } }, (runs i).asks.mono ?_⟩
  rintro (q | q) size a ha
  · exact (samples i q ((Nat.le_add_left ..).trans size) a ha).trans (by omega)
  replace size : leafCount q ≤ Q i := (Nat.le_add_left ..).trans size
  exact (Nat.le_mul_of_pos_left _ two_pos).trans ((short.planeAns (near i) ha).trans
    ((Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 size) ca).trans (by omega)))

end

/-! ## Proposition D.4 and Step 1 of the proof of Lemma 23.6 -/

/-- Proposition D.4 (a). -/
private theorem exists_shortValues (cs : ℕ) : ∃ᵈ c : ℕ, ∀ C ≥ c, ShortValues cs C := by
  obtain ⟨h, _, _, sizes⟩ := sizes (2 * cs) 0
  refine ⟨h, fun C hC k δ U η β h₁ h₂ h₃ hβ v noted => ?_⟩
  have heard q (asked : (approx U η).Asked (twoAns (2 * cs) 0 (a0 (2 ^ k))) q) a
      (brief : ((IsBrief cs).add ⊤ : AllowedAnswers SamplingAndCoins).add (correct (a0 (2 ^ k))) q a) :
      twoAns (2 * cs) 0 (a0 (2 ^ k)) q a := by
    have posed := (approx_asks U ⟨Nat.one_le_two_pow, h₁, h₂, h₃⟩).of_top q asked
    obtain (I | n) | q := q
    exacts [sampAns_of_bitSize_le (brief posed.1 posed.2.1), trivial, .inl brief]
  have two : 2 ≤ β := (Input.two_le_bits ⟨k, δ, U, η, Nat.one_le_two_pow, h₁, h₂, h₃⟩).trans hβ
  exact ((sizes k δ U η _ ⟨Nat.one_le_two_pow, h₁, h₂, h₃⟩ hβ).bits.2.1 v (noted.mono_of_asked heard)).trans
    (Nat.pow_le_pow_right (by positivity) hC)

theorem two_le_room (x : Input) : 2 ≤ x.room := by
  have := four_le_DOf x.ok
  exact le_trans (by omega) ((Nat.le_self_pow (pow_pos (two_pos.trans_le x.two_le) 2).ne' _).trans
    (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)))

/-- The tree program `R` carries out Approx over a rank-two oracle, and the values are short. -/
@[expose] def ApproxRuns (R : BinaryTree) (cs ca A : ℕ) : Prop :=
  AllRunTwo (fun x => a0 (2 ^ x.k)) Input.room (fun x => (x.U, x.η)) (fun x => approx x.U x.η) R cs ca A ∧
    ∀ C ≥ A, ShortValues cs C

theorem exists_approxRuns (cs ca : ℕ) (short : ShortAnswers ca) :
    ∃ᵈ (R : BinaryTree) (A : ℕ), ApproxRuns R cs ca A := by
  let Γ : Ctx := ⟨Input, fun x => enc (x.U, x.η), fun x => x.room * leafCount (x.U, x.η)⟩
  have hx : Poly Γ fun x => (x.U, x.η) :=
    ⟨.inp, PBd.sz.of_le fun x => Nat.le_mul_of_pos_left _ (two_pos.trans_le (two_le_room x))⟩
  have hX : PBd Γ Input.room := PBd.sz.of_le fun _ => Nat.le_mul_of_pos_right _ (BinaryTree.size_pos _)
  obtain ⟨R, A, runs⟩ := exists_allRunTwo (cs := cs) (x := fun x : Input => (x.U, x.η)) two_le_room
    (fun _ => isA0_a0 _) short (Vegas.approx Input.ok hx.fst hx.snd hX)
  obtain ⟨h, values⟩ := exists_shortValues cs
  exact ⟨R, max A h, runs _ (le_max_left ..), fun C hC => values C ((le_max_right ..).trans hC)⟩

/-- The tree program `R` carries out RankTwo_N over a rank-two oracle. -/
@[expose] def StepRuns (R : BinaryTree) (cs ca A : ℕ) : Prop :=
  AllRunTwo (fun p : Σ k, Query (EN (k + 1)) => a0 (2 ^ p.1)) (fun p => 2 * 2 ^ (p.1 + 1)) (·.2)
    (fun p => step p.1 p.2) R cs ca A

theorem exists_stepRuns (cs ca : ℕ) (short : ShortAnswers ca) : ∃ᵈ (R : BinaryTree) (A : ℕ), StepRuns R cs ca A := by
  let Γ : Ctx := ⟨upper.ι, fun p => enc p.2, fun p => 2 * 2 ^ (p.1 + 1) * leafCount p.2⟩
  have hq : Poly Γ fun p => p.2 := ⟨.inp, PBd.sz.of_le fun _ => Nat.le_mul_of_pos_left _ (by positivity)⟩
  have hN : PBd Γ fun p => 2 * 2 ^ (p.1 + 1) - 1 :=
    PBd.sz.of_le fun _ => (Nat.sub_le ..).trans (Nat.le_mul_of_pos_right _ (BinaryTree.size_pos _))
  obtain ⟨R, A, runs⟩ := exists_allRunTwo (cs := cs) (x := fun p : upper.ι => p.2)
    (u := fun p => 2 * 2 ^ (p.1 + 1)) (fun _ => Nat.le_mul_of_pos_right 2 (Nat.two_pow_pos _)) (fun _ => isA0_a0 _)
    short ((vegas_step (2 * cs) ca).le (Δ := Γ) (φ := id) (.of_two .inp hN (Query.pbd_bits hq)))
  exact ⟨R, A, runs _ le_rfl⟩

end QL.Part3
