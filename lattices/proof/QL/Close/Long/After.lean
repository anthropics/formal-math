/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Close.Long.Hosted
import QL.Run.Long.Library.Prefix
import QL.Text.Alg.Course.Plain
import QL.Close.Short.ToPoly
import QL.Run.Long.Library.Beads.Sort
import QL.Run.Long.Library.Lists.Tables
import QL.Run.Long.Rules.Loops
import QL.Run.Long.Rules.Shared
import QL.Run.Long.Rules.Texts
import QL.Run.Long.Rules.Trees

/-! # A function of the output of a given program, whose length is not told

The given program is run again and again, with twice the room for its output, until the output fits. -/

public section

namespace QL

open Alg Tape Crypto
open scoped ENNReal

namespace Tape

/-- The calls of `A`, with the room for its output. -/
private abbrev roomSig : Interface := noInterface ⊞ progSig BinaryTree BinaryTree

/-- The tree that is read off the room, if `A` writes `y`: it is `y` if one of the two fits. -/
private def roomAns (y : BinaryTree) : AllowedAnswers roomSig := AllowedAnswers.add ⊤ fun q (o : BinaryTree) =>
  leafCount o ≤ 128 * (2 * q.2.n + 1) ∧ (min (bitSize o) (bitSize y) < 64 * (2 * q.2.n + 1) → o = y)

/-- The beginning of what `A` has written. -/
private abbrev Begun (y : BinaryTree) (_ : Unit) (a : List Bool) : Prop := (true :: y.prefixCode).take a.length <+: a

/-- Whatever lies in the room is read as a tree. -/
private noncomputable def roomServe : ∀ q, Alg (rawSig Unit) (roomSig.Answer q) :=
  Sum.rec nofun fun q => progRead () true id q

/-- One run, with room for `2 k + 1` words; `N` pays for the query and the answer. -/
private def attempt (N : ℕ) (q : BinaryTree) (k : ℕ) : Alg roomSig (ℕ ⊕ BinaryTree) :=
  (callBig N (q, UnaryNumber.mk k) fun _ => N).bind fun o : BinaryTree =>
    charge N (if bitSize o < 64 * (2 * k + 1) then .inr o else .inl (2 * k + 1))

/-- The queries, if `A` writes `y`. -/
private def Posed (q y : BinaryTree) : roomSig.Query → Prop :=
  Sum.elim ⊤ fun z : BinaryTree × UnaryNumber => ∃ k ≤ bitSize y, z = (q, UnaryNumber.mk k)

variable {N P : ℕ} {q y : BinaryTree}

private theorem costs_after {α : Type} {t : Alg roomSig α} {r R}
    (h : Costs (roomAns y) (Posed q y) (fun _ => P) 1 t r R) :
    Costs (roomAns y) (Posed q y) (fun _ => P) 1 (after N t) (N + 1 + r) R :=
  ⟨⟨fun a o => h.sure a (out_after.1 o), fun z o => h.asks z (asked_after.1 o)⟩,
    (wp_after _).trans_le (by simpa using h.cost)⟩

/-- How often the room can still be doubled. -/
private abbrev doublings (y : BinaryTree) (k : ℕ) : ℕ := (bitSize y + 1).log2 - (k + 1).log2

private theorem costs_attempt {k : ℕ} (hk : k ≤ bitSize y) :
    Costs (roomAns y) (Posed q y) (fun _ => P) 1 (attempt N q k) (3 * (N + 1) + P)
      (Sum.elim (fun k' => k' ≤ bitSize y ∧ doublings y k' < doublings y k) (· = y)) := by
  have call := costs_after (N := N) <| (Spends.call (ans := roomAns y) (ok := Posed q y) (p := fun _ => P) (τ := 1)
    (q := .inr (q, UnaryNumber.mk k)) ⟨k, hk, rfl⟩).bind fun o reply => costs_after (N := N) (.pure (r := 0) reply)
  refine (call.bind fun (o : BinaryTree) ⟨_, same⟩ => costs_after (N := N) (.pure (r := 0) ?_)).le (by omega)
  split_ifs with fits
  · exact same (min_lt_of_left_lt fits)
  have long : 64 * (2 * k + 1) ≤ bitSize y := not_lt.1 fun short => fits (same (min_lt_of_right_lt short) ▸ short)
  have twice : (2 * k + 1 + 1).log2 = (k + 1).log2 + 1 := Nat.log2_two_mul k.succ_ne_zero
  have below : (2 * k + 1 + 1).log2 ≤ (bitSize y + 1).log2 := Nat.log2_mono (by omega)
  exact ⟨by omega, by unfold doublings; omega⟩

private theorem costs_loop : Costs (roomAns y) (Posed q y) (fun _ => P) 1 (.loop (attempt N q) 0)
    (((bitSize y + 1).log2 + 1) * (3 * (N + 1) + P + 1)) (· = y) :=
  .loop_measure (· ≤ bitSize y) (doublings y) (Nat.zero_le _) fun _ => costs_attempt

private theorem big_loop {Γ : Ctx} {N : Γ.ι → ℕ} {q y : Γ.ι → BinaryTree} (hq : Poly Γ q)
    (size : Fit Γ (fun i => N i) fun i => bitSize (y i)) (lg : PBd Γ fun i => (N i).log2) :
    Big Γ (fun _ => []) (fun _ => ⊤) (fun i => roomAns (y i)) fun i => after 0 (.loop (attempt (N i) (q i)) 0) := by
  let I i := Reach (roomAns (y i)) (attempt (N i) (q i)) 0
  have bound i k (reach : I i k) : k ≤ bitSize (y i) :=
    reach.inv (I := (· ≤ bitSize (y i))) (Nat.zero_le _) fun _ _ hk o => ((costs_attempt (P := 0) hk).sure _ o).1
  have small : Small Γ (fun _ => ℕ) I := (Small.nat_le_of_log2 (size.log2 lg)).mono bound
  refine .loop (.const 0) (.unhide (V := fun _ => []) (M := fun _ => ⊤) (ans := fun i => roomAns (y i))
    (f := fun i => attempt (N i) (q i)) small ?_)
  let Δ := Γ.ext (fun _ => ℕ) I
  have front : Fit Δ (fun p => N p.1) fun p => p.2.1 := size.weaken.of_le fun p => bound _ _ p.2.2
  have room : Fit Δ (fun p => N p.1) fun p => 128 * (2 * p.2.1 + 1) := (front.mul (.const 2)).succ.mul (.const 128)
  have query : Lng Δ (fun _ => []) (fun p => N p.1) (fun _ => ⊤) fun p => (q p.1, UnaryNumber.mk p.2.1) :=
    .mk (.small hq.weaken) (.un .var front .top)
  have call := Big.call_of_fit (ans := fun p : Δ.ι => roomAns (y p.1)) (size := fun p _ => N p.1) query
    (room.weaken.of_le fun p => p.2.2.1) .top
  refine call.bind (.long ?_)
  let Θ := Δ.hid (fun _ => BinaryTree) fun p => (callBig (N p.1) (q p.1, UnaryNumber.mk p.2.1) fun _ => N p.1).Out
    (roomAns (y p.1))
  have reply : Lng Θ (fun p => [enc p.2.1.val]) (fun p => N p.1.1) (fun _ => ⊤) fun p => p.2.1.val :=
    .var (room.weaken.of_le fun p => (out_callBig p.2.2).1) .top
  have digits := reply.prefixCode.log2_length lg.weaken⁺
  have fits := (reply.prefixCode.length digits).app (f := fun (p : Θ.ι) n => n < 64 * (2 * p.1.2.1 + 1))
    (digits.leafCount_of_log2 fun _ => le_rfl) (by poly)
  exact .either (fits.congr fun _ => by rw [bitSize_eq]) reply.inr (.inl (.small (by poly)))

/-- The tree that is read off the beginning of what `A` has written. -/
private theorem Begun.read {z : BinaryTree × UnaryNumber} {a : List Bool} (h : Begun y () a)
    (len : a.length = 64 * (progCall true z).2.1) : roomAns y (.inr z) (BinaryTree.parse a.tail) := by
  rw [show (progCall true z).2.1 = _ from length_prefixCode_tag _] at len
  have size := BinaryTree.size_parse_le a.tail
  have rest : a.tail.length + 1 = 64 * (2 * z.2.n + 1) := by rw [List.length_tail]; omega
  replace h : y.prefixCode.take a.tail.length <+: a.tail := by
    cases a
    exacts [List.nil_prefix, (List.cons_prefix_cons.1 h).2]
  refine ⟨size.trans (by omega), fun short => ?_⟩
  simp only [bitSize_eq, enc_val] at short
  by_cases fits : y.prefixCode.length ≤ a.tail.length
  · exact BinaryTree.parse_eq_of_prefix (List.take_of_length_le fits ▸ h)
  have whole := h.eq_of_length (List.length_take_of_le (by omega))
  have inside := List.prefix_of_prefix_length_le (BinaryTree.prefixCode_parse_prefix a.tail) (List.prefix_append ..)
    (by omega)
  have both := inside.trans (whole ▸ List.take_prefix ..)
  exact (BinaryTree.parse_eq_of_prefix both).symm.trans (BinaryTree.parse_eq_of_prefix List.prefix_rfl)

private theorem sure_roomServe : ∀ z, (roomServe z).Sure (rawAns (Begun y)) (roomAns y z)
  | .inr _, _, o => have ⟨_, ⟨len, begun⟩, o⟩ := out_bind.1 (out_after.1 o); out_charge.1 o ▸ begun.read len

/-- A call costs the time of `A`, counted `u` times. -/
private theorem worth_roomServe {A : Prog Empty Empty} {γ : Type} {t : Alg roomSig γ}
    (run : DeterministicTime A q N (· = y)) (asks : t.Asks (roomAns y) (Posed q y)) (u : ℕ) (τ : ℝ≥0∞) :
    Worth ((given A noOracle N N (fun _ => .done []) False).stretch u) (worst _) τ (roomAns y) t roomServe
      (rawAns (Begun y)) 1100 ((Laws.on (roomAns y)).fn (τ • fun _ => ((u * N : ℕ) : ℝ≥0∞))).toT := by
  refine ⟨(good_on ..).toT, rawVal _ _ τ ⊤ (Begun y), good_rawVal good_worst, le_rawVal good_worst, fun x hx => ?_⟩
  rintro (z | z) o f ⟨⟩
  · exact z.elim
  obtain ⟨k, -, rfl⟩ := asks _ o
  obtain ⟨fuel, out, all⟩ := TimeWithOracles.exists_out run
  have ret := returns_treeOn (n := (progCall true (q, UnaryNumber.mk k)).2.1) run.1 (all.mono fun _ _ h => h.2.2)
  obtain ⟨ok, same, time⟩ := (wordsOf_eq q ▸ ret).given (coins := fun _ => .done []) (c := False) le_rfl
  refine (call_le (g := ()) good_worst hx trivial ok (Nat.mul_le_mul_left u time)
    (F := fun a => f (BinaryTree.parse a.tail))
    (fun a μ _ => ?_) ()).trans (add_le_add_right (add_le_add_right ?_ _) _)
  · exact (wp_charge_apply ..).trans_le (by rw [Nat.cast_succ]; rfl)
  refine val_worst_le fun _ ws path => ?_
  obtain ⟨l, inner, rfl⟩ := ITree.path_map.1 (same ▸ path :)
  obtain ⟨rfl, spelt, -⟩ := all.path inner
  have begun : Begun (out l) () (unpack (readWords l.1.mem (l.1.aregs 0) (progCall true (q, UnaryNumber.mk k)).2.1)) :=
    ((bitsOf_eq (out l) ▸ shows_of_says spelt).prefix (List.take_prefix ..)).prefix_unpack (by simp)
  exact (iInf₂_le (length_readWords ..) begun).trans
    ((zero_add _).ge.trans ((Laws.le_fn_on (p := 0) (f := (f · ())) (begun.read (by simp))).trans_eq (zero_add _)))

end Tape

/-- Closing. A given program `A` writes `y i` in `N i` steps, and `f i` is computed from `y i`. The host is not told
`N i`. -/
theorem Lng.exists_dtime_after {ι : Type} {α β : ι → Type} [∀ i, Enc (α i)] [∀ i, Enc (β i)] {x : ∀ i, α i}
    {sz N : ι → ℕ} {q y : ι → BinaryTree} {f : ∀ i, β i} (h : Lng (shown x sz) (fun i => [y i]) N (fun _ => ⊤) f)
    (short : PBd (bare sz) fun i => leafCount (x i)) (hq : Poly (shown x sz) q)
    (size : Fit (bare sz) (fun i => N i) fun i => bitSize (y i)) (lg : PBd (bare sz) fun i => (N i).log2) :
    ∃ᵈ (s : Tape.Source) (C : ℕ), ∀ i A, DeterministicTime A (q i) (N i) (· = y i) →
      DeterministicTime (s.detWith A) (x i) ((N i + 1) * (sz i + 2) ^ C : ℕ)
      (· = f i) := by
  let text i := (after 0 (.loop (attempt (N i) (q i)) 0)).bind fun _ => charge (N i) (f i)
  let total i := 0 + 1 + ((bitSize (y i) + 1).log2 + 1) * (3 * (N i + 1) + (N i + 1) + 1) + (N i + 1 + 0)
  have costs i : Costs (roomAns (y i)) (Posed (q i) (y i)) (fun _ => N i + 1) 1 (text i) (total i) (· = f i) :=
    (costs_after costs_loop).bind fun _ _ => costs_after (.pure rfl)
  have big : Big (shown x sz) (fun _ => []) (fun _ => ⊤) (fun i => roomAns (y i)) text :=
    have ⟨K, hK, size⟩ := size
    (big_loop hq ⟨K, hK, size⟩ lg).bind (.long (h.weaken.congrV fun p => by
      rw [(costs_after (costs_loop (P := 0))).sure _ p.2.2]; rfl))
  have server {ok} : Server (bare sz) ok (fun i => rawAns (Begun (y i))) fun _ => roomServe := by
    refine .add .none (.read true (fun _ _ _ _ h => h.1) (.head ?_ ?_))
    all_goals exact (Fit.refl.mul (.const 256)).of_le fun p => p.2.2
  obtain ⟨s, C, host⟩ := (big.given short).exists_served (.const 1100) server fun _ z _ => sure_roomServe z
  have events : Fit (bare sz) (fun i => N i) total := ((Fit.const _).add (((Fit.refl.succ.mul (.const 3)).add
    Fit.refl.succ).succ.mul ((size.succ.log2 lg).add (.const 1)))).add Fit.refl.succ
  obtain ⟨D, bound⟩ := (((events.add (.of_bd short.bitSize)).add (Fit.refl.mul (.const 5))).succ.mul_right
    ((PBd.const 3).mul (PBd.sz.roundsAt C))).exists_pow
  refine ⟨s, D, fun i A run => ?_⟩
  have code : A.length ≤ N i := Nat.cast_le.1 run.length_le
  have cost {p : ℝ≥0∞} (le : p ≤ (N i + 1 : ℕ)) : (text i).wp ((Laws.on (roomAns (y i))).fn fun _ => p) 1 0 ≤
      total i := by
    simpa using (costs i).wp_le (Nat.castRingHom _) (x := 1) (τ' := 1) (fun _ _ => by simpa using le) (by simp)
  obtain ⟨_, _, _, rates, valued, -⟩ := host i _ _ _ _ _ (total i) _ _ _ (fun _ => (1 * N i : ℕ))
    (lends_given_det A (N i) (N i)) (length_extDet_tame A) time_given (fun _ => by simp)
    (worth_roomServe run (costs i).asks 0 1) (.inr (cost (by simp)))
  have worth τ := worth_roomServe run (costs i).asks 1 τ
  rw [Outside.stretch_one] at worth
  have priced := (valued _ _ good_worst worth).time (fun _ _ h => h) rates.round_le (fun _ => by simp [add_comm])
    (cost le_rfl)
  refine (priced.timeWith (s.classical_detWith A) (p := 0) nofun (wt_length_wordsOf_le _)).mono (Nat.cast_le.2 ?_)
    (Nat.cast_le.2 (rates.space.trans ((ownSpace_le (by omega)).trans (bound i)))) (costs i).sure
  exact (le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ one_le_two) _) (rates.time_le (total i))).trans
    ((Nat.mul_le_mul (by omega) (Nat.le_mul_of_pos_left _ three_pos)).trans (bound i))

end QL
