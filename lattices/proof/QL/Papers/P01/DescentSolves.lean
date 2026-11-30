/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.Lemmas.Trusted.Machine.Programs
public import QL.P01.Desk.Host
import QL.P01.RankTwoQueryBits
import QL.P01.Data.Invariants

/-! # Theorem 22.4 without the text: what the program of the improvement procedure does, for all oracles -/

public section

namespace QL.Part3

open Alg Common Descent ModuleLattices Real Shape _root_.QL.RankTwo

variable {x : Scene} {c : MForm (EN x.k) x.I} {y : ℚ}
  {forms : ∀ α : Pset x.δ x.g x.j, MForm (EN x.k) (SST (nuOf x.g (2 * x.j) α.1))}

variable (x y) in
/-- The outputs in (Improvement) of Proposition 17.9. -/
@[expose] def Descended : Result x.k x.I (Fin x.δ) → Prop := Sum.elim
  (fun c' => (x.U.weylN _).IsMajorized c' ∧ Normalized (x.U.weylN _) c' ∧ c'.logBound ≤ log y + 22 * log x.P.Θ)
  fun S => moduleRank (x.U.lat.saturatedCut S).1 = x.g ∧
    log y ≤ 2 * (2 * x.j : ℕ) * x.U.lat.metric.degree (x.U.lat.saturatedCut S).1

/-- These outputs are short: Lemma 17.4 and Lemma C.6 (c). -/
theorem exists_short {ι : Type} {α : ι → Type} [∀ i, Enc (α i)] {w : ι → ToDescend} {given : ∀ i, α i}
    (data : Poly (ToDescend.inputs w given) fun i => (w i).data) :
    ∃ e, ∀ i o, Descended (w i).x (w i).y o → bitSize o < ((w i).x.factor * bitSize (given i)) ^ e := by
  let Γ := ToDescend.inputs w given
  have power : PBd Γ fun z => (1 + 2 * (w z).x.j) ^ (w z).x.δ ^ 2 := PBd.sz.of_le fun z => (Nat.le_mul_of_pos_right _
    (Nat.ceil_pos.2 (one_pos.trans_le (w z).x.P.one_le))).trans (Nat.le_mul_of_pos_right _ (BinaryTree.size_pos _))
  have lattice := data.fst.fst
  have degree := lattice.lat_degree fun z => (w z).x.mem.1.trans (w z).x.mem.2
  have columns : Poly Γ fun z => 2 * (w z).x.j := (Poly.const 2).nat_mul data.fst.snd.snd.snd
  have flags := Flags.power lattice.lat_rank data.fst.snd.snd.fst columns
    (power.room_two_mul fun z => by have := (w z).x.four_le; omega) fun _ => by omega
  obtain ⟨d, small, hd⟩ := PLog.ratCast data.snd.snd.snd
  obtain ⟨t, few, ht⟩ := PLog.ratCast (Par.poly_Θ data.fst.snd.fst)
  have (z : Γ.ι) : Nonempty (w z).x.I := ⟨ssTop _⟩
  obtain ⟨b, bound, short⟩ := (Small.neat (ι := fun z : Γ.ι => (w z).x.I) degree (flags.weylN degree lattice)
    (fun z => (w z).x.U.orbits_weylN _) (MForm.poly_φ data.snd.fst).enum_of_matrix
    ((PBd.const 2).mul (small.add ((PBd.const 22).mul few)))).sum
      (Small.sat_sub degree (.fin lattice.lat_rank) lattice small)
  have two (z : ι) : 2 ≤ (w z).x.factor * leafCount (given z) := by
    have rank : (w z).x.δ ^ 2 ≠ 0 := (Nat.pow_pos ((w z).x.mem.1.trans (w z).x.mem.2)).ne'
    have four := (w z).x.four_le
    exact ((le_trans (by omega) (Nat.le_self_pow rank _)).trans (Nat.le_mul_of_pos_right _
      (Nat.ceil_pos.2 (one_pos.trans_le (w z).x.P.one_le)))).trans (Nat.le_mul_of_pos_right _ (BinaryTree.size_pos _))
  obtain ⟨e, le⟩ := (((PBd.const 2).mul bound).exists_le_pow two).exists
  refine ⟨e, fun z o good => (Nat.lt_succ_self _).trans_le ((length_bitsOf o).trans_le ((Nat.mul_le_mul_left 2 ?_).trans
    ((le z).trans (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (leafCount_le_length_bitsOf _)) e))))⟩
  obtain c' | S := o
  · refine short z (.inl c') ⟨good.2.1.tidy, good.1, ?_⟩
    have logs : log c'.s ≤ log (2 ^ (2 * (d z + 22 * t z))) := by
      rw [log_pow]
      push_cast
      nlinarith [good.2.2, le_of_abs_le (hd z), le_of_abs_le (ht z), log_two_gt_d9, (d z).cast_nonneg (α := ℝ),
        (t z).cast_nonneg (α := ℝ), show c'.logBound = log c'.s from rfl]
    exact_mod_cast (log_le_log_iff (mod_cast good.1.s_pos) (by positivity)).1 logs
  · have four : (4 : ℝ) ≤ (2 * (w z).x.j : ℕ) := mod_cast (w z).x.four_le
    have slope : log (w z).y ≤ 2 * (2 * (w z).x.j : ℕ) * (w z).x.U.lat.metric.degree ((w z).x.U.lat.intersection S) :=
      good.2
    refine short z (.inr S) (show -(d z : ℝ) ≤ (w z).x.U.lat.metric.degree ((w z).x.U.lat.intersection S) from ?_)
    nlinarith [neg_abs_le (log (w z).y), abs_nonneg (log (w z).y), hd z]

/-- For every sampling oracle and every rank-two oracle the queries and the outputs are as printed; with a correct
rank-two oracle the queries are short, and with a Gaussian oracle beside it the program is Las Vegas. -/
theorem Consults.descends {α : Type} [Enc α] {F cs b w} {given : α} (input : Input x.U x.D x.g x.j c forms y)
    {good} (run : Consults F cs x.P.a₀ given (descentOn x.U x.P x.g x.j c forms y) good
      (2 ^ x.k * (1 + 2 * x.D) ^ (x.δ * (x.δ - 1) / 2)) b b b) (short : ∀ o, Descended x y o → bitSize o < w) :
    ∃ u : Query (EN x.k) → ℕ, (∀ q a, q.Correct x.P.a₀ a → bitSize a ≤ u q) ∧
      SolvesByLetters F given (bothLaws (.on (IsBrief cs)) (.on ⊤))
        (bothLaws (gaussOn (IsBrief cs)) (.on (correct x.P.a₀))) (Sum.elim (bitSize · ^ cs) u)
        (Sum.elim (fun I => I.Valid ∧ 1 ≤ I.D ∧ I.D ≤ 2 ^ x.k * (1 + 2 * x.D) ^ (x.δ * (x.δ - 1) / 2)) fun q =>
          q.r = x.P.Θ ^ 11 ∧ q.x = x.P.Θ ^ 4 ∧ (q.bits : ℝ) ≤ 2 ^ 10 * 2 ^ x.k * (2 ^ x.k + 22 * log x.P.Θ))
        (Descended x y) b ∧
      SolvesByLetters F given (bothLaws (.on (IsBrief cs)) (.on (correct x.P.a₀)))
        (bothLaws (gaussOn (IsBrief cs)) (.on (correct x.P.a₀))) (Sum.elim (bitSize · ^ cs) u)
        (Sum.elim (bitSize · ≤ b) (bitSize · ≤ b)) (Descended x y) b := by
  obtain ⟨u, room, steps, -⟩ := run.steps
  have calls := input.descentOn_asks_bits x.numbers
  have fewer : ∀ q, bothLaws (.on (IsBrief cs)) (.on (correct (E := EN x.k) x.P.a₀)) q ⊆
      bothLaws (.on (IsBrief cs)) (.on ⊤) q
    | .inl _ => le_rfl
    | .inr _ => Set.image_mono fun _ _ _ _ => trivial
  have spoken_sure (q : (Two (EN x.k)).Query) :
      (spokenTwo q).Sure (Letter.possible (bothLaws (.on (IsBrief cs)) (.on (correct x.P.a₀))))
        ((((IsBrief cs).add ⊤ : AllowedAnswers SamplingAndCoins).add (correct x.P.a₀)) q) := by
    obtain (I | n) | q := q
    case inl.inr => exact fun _ _ => trivial
    all_goals
      rintro _ ⟨_, ⟨_, ⟨μ, mem, rfl⟩, drawn⟩, rfl⟩
      obtain ⟨y, occurs, rfl⟩ := (PMF.mem_support_map_iff ..).1 drawn
      exact mem y occurs
  refine ⟨u, room, .of_text run.classical run.executes run.begun
    (Asks.subst_asked (ans := ⊤) (fun _ _ _ _ => trivial) ?_)
    ((input.descentOn_sure x.numbers).subst_asked fun _ _ _ _ => trivial) steps short,
    .of_text run.classical (fun m => (run.executes m).mono fun l o _ shown said =>
      ⟨o, Behavior.to_loose (shown.imp_right (.imp_right fun lost n kept => lost n (kept.mono fewer))), said⟩)
    (fun O T r hr ⟨n, kept⟩ => run.begun O T r hr ⟨n, kept.mono fewer⟩) (Asks.subst_asked (fun q _ => spoken_sure q) ?_)
    ((input.descentOn_sure x.numbers).subst_asked fun _ _ _ _ => trivial) steps short⟩
  all_goals rintro ((I | n) | q) asked
  exacts [.bind (.ask (run.instances _ asked)) fun _ _ => .pure, .ask trivial,
    .bind (.ask (calls _ asked)) fun _ _ => .pure, .bind (.ask (run.lengths _ asked)) fun _ _ => .pure, .ask trivial,
    .bind (.ask (run.lengths _ asked)) fun _ _ => .pure]

end QL.Part3
