/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Host.Device.Record
public import QL.Quantum.Player.Round
public import Crypto.Machine.ClassicalRun
import QL.Tactic.Kernel.Le

/-! # The player as a device: one short text, whose measures are linear in the number of orders and of cells -/

public section

namespace QL.Long

open Crypto Crypto.Lang Machine
open Asm (addendOps addendOps_def addendOps_le)

/-- The loop over the orders of a stream with the bound `R`. -/
abbrev coreOf (M R T K : ℕ) : WalkStmt noOracle M (R + 1) ((R + 1) * 3) T (K + 1) :=
  player noOracle M (R + 1) T (K + 1) R.succ_pos K.succ_pos

/-- The handler for streams with the bound `R`, of `T` orders on `K + 1` cells. -/
@[expose] def host (L M R T K : ℕ) : MainHandler noOracle 0 L M R T K :=
  hostOf L M R T K (coreOf M R T K)

theorem code_host (L M R T K : ℕ) : (host L M R T K).code = (host 0 0 0 0 0).code := by
  have loop : (coreOf M R T K).code = (coreOf 0 0 0 0).code :=
    congr(walkCode _ _ _ _ $(by same_code) $(by same_code) $(by same_code) $(by same_code))
  unfold host hostOf
  generalize coreOf M R T K = U, coreOf 0 0 0 0 = U' at *
  same_code

theorem short_host : Handlers.Short (Θ := fun _ => noOracle) host := by kernel_le

section Measures

variable {R W : Lang.Ctx} {Q : List Shape} {M n T K x k k' a a' : ℕ}

/-- `k` units of work for each of `T` acts and `K` cells; `k` units of stack; `k` units of qubits and `a` more. -/
private abbrev Linear (S : Stmt noOracle R W Q) (k x T K a : ℕ) : Prop :=
  S.Measured (k * (2 ^ 46 * (x ^ 9 * (T + K + 1)))) (k * (2 ^ 41 * (x ^ 6 * (T + 1))))
    (k * (2 ^ 65 * (x ^ 3 * (T + K + 1)))) (k * (2 ^ 24 * x ^ 3)) (k * (2 ^ 24 * x ^ 3) + a)

private theorem le_mul_succ (y N : ℕ) : y ≤ y * (N + 1) := Nat.le_mul_of_pos_right _ N.succ_pos

private theorem linear_of_tame {S : Stmt noOracle R W Q} (h : Machine.Tame S x) : Linear S 1 x T K 0 := by
  refine h.mono ?_ ?_ ?_ (by omega) (by omega)
  · grw [← le_mul_succ]; omega
  · grw [← le_mul_succ]; omega
  · grw [← le_mul_succ]; omega

/-- The bookkeeping: `S` is `U` with the part `P` in the place of a `skip`. -/
private theorem Linear.within {R' W' Q' e} {P : Stmt noOracle R' W' Q'} {S U : Stmt noOracle R W Q}
    (part : Linear P k x T K a)
    (place : ∀ {o c p s a}, Stmt.Within 1 o c p s a P.code P .skip → Stmt.Within 1 o c p s a e S U)
    (rest : Linear U k' x T K a') :
    Linear S (k' + k) x T K (a' + a) := by
  refine ((place (.hole part)).measured rest).mono ?_ ?_ ?_ ?_ ?_ <;> exact le_of_eq (by ring)

private theorem Linear.light {S : Stmt noOracle R W Q} (h : Linear S 16 x T (K + 1) a)
    (ha : a ≤ 24 * x * (K + 1)) : Light S x T K := by
  have cells : T + (K + 1) + 1 ≤ 2 * (T + K + 1) := by omega
  have le_cube : x ≤ x ^ 3 := Nat.le_self_pow (by decide) x
  refine h.mono ?_ ?_ ?_ (by omega) (by omega)
  · grw [cells]
    ring_nf
    omega
  · rw [mul_assoc]; omega
  · grw [cells]
    ring_nf
    omega

/-- The bound `X + 1` on the length of a cell. -/
local notation "X₁" => NatPoly.ofList [1, 1]

/-- Its triple. -/
local notation "X₃" => NatPoly.ofList [3, 3]

variable (hM : M ≤ x) (hn : n ≤ x + 1) (hx : 1 ≤ x)
include hn

private theorem le_eval_bound : n ≤ (X₁).eval x := by simp [NatPoly.ofList, NatPoly.eval]; omega

private theorem le_eval_triple : n * 3 ≤ (X₃).eval x := by simp [NatPoly.ofList, NatPoly.eval]; omega

include hx

/-- The sizes that the loops over acts and cells handle. -/
private theorem sizes_le (j : ℕ) (hj : j ≠ 0 := by decide) : T + K * n + K + n + 1 ≤ 3 * (x ^ j * (T + K + 1)) :=
  calc T + K * n + K + n + 1 ≤ (n + 1) * (T + K + 1) := by ring_nf; omega
    _ ≤ 3 * x * (T + K + 1) := by gcongr; omega
    _ ≤ 3 * x ^ j * (T + K + 1) := by gcongr; exact Nat.le_self_pow hj x
    _ = 3 * (x ^ j * (T + K + 1)) := mul_assoc ..

/-- What only computes addresses is linear in the sizes. -/
private theorem linear_of_sizes {S : Stmt noOracle R W Q}
    (h : S.Measured (1000 * (T + K * n + K + n + 1)) 0 (3 * (T + K * n + K + n + 1)) 0 a) : Linear S 1 x T K a := by
  refine h.mono ?_ (Nat.zero_le _) ?_ (Nat.zero_le _) (Nat.le_add_left ..)
  · grw [sizes_le hn hx 9]; omega
  · grw [sizes_le hn hx 3]; omega

/-- A tame part `P` for each of `K` cells. -/
private theorem linear_each {R' W' Q'} {P : Stmt noOracle R' W' Q'} {S U : Stmt noOracle R W Q}
    (tame : Machine.Tame P x)
    (calls : P.calls 1 = 0) {e}
    (place : ∀ {o c p s a}, Stmt.Within 1 o c p s a P.code P .skip → Stmt.Within 1 (K * o) (K * c) p s a e S U)
    (rest : U.Measured (1000 * (T + K * n + K + n + 1)) 0 (3 * (T + K * n + K + n + 1)) 0 0) : Linear S 2 x T K 0 := by
  refine ((place (.hole { tame with calls := calls.le })).measured
    (linear_of_sizes (T := T) hn hx rest)).mono ?_ ?_ ?_ ?_ ?_
  · ring_nf; omega
  · omega
  · have le_peak : x ^ 3 ≤ x ^ 3 * (T + K + 1) := le_mul_succ ..
    omega
  · omega
  · omega

private theorem linear_skimTape : Linear (skimTape K (n * 3)) 2 x T K 0 := by
  refine linear_each hn hx (P := skim (n * 3)) (.of_growth hx ⟨[X₃], []⟩ (by simp [le_eval_triple hn]) (by simp)
    (by kernel_rfl)) (by simp only [static]) (fun h => .each (.invoke h)) ?_
  have addend : K * addendOps (n * 3) ≤ K * (n * 3 + 1) := Nat.mul_le_mul_left K (addendOps_le _)
  have := addendOps_le (n * 3)
  have := addendOps_le K
  have := addendOps_le (K * (n * 3))
  constructor <;> simp only [static]
  · norm_cast
    simp only [Nat.mul_add K, Nat.mul_left_comm K _ (addendOps _), ← Nat.mul_assoc K n] at *
    omega
  all_goals omega

private theorem linear_sumUp : Linear (sumUp n K) 2 x T K 0 := by
  refine linear_each hn hx (P := addUp n) (.of_growth hx ⟨[X₁, 0, 0], [0]⟩ (by simp [le_eval_bound hn]) (by simp)
    (by kernel_rfl)) (by simp only [static]) (fun h => .each (.invoke h)) ?_
  have := addendOps_le K
  constructor <;> simp only [static]
  · norm_cast
    omega
  all_goals omega

private theorem linear_closing (cells) : Linear (closing M n (n * 3) T K cells) (1 + 2 + 2) x T K (0 + 0 + 0) := by
  have clear : Linear (skimTape K (n * 3)) 2 x T K 0 := linear_skimTape hn hx
  apply clear.within fun h => .right <| .left <| .invoke h
  apply clear.within fun h => .right <| .right <| .invoke h
  exact linear_of_tame <| .of_growth hx ⟨[.C M, X₁, X₃, .C T, .C K, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
    (by simp [le_eval_bound hn, le_eval_triple hn]) (by simp) (by kernel_rfl)

private theorem linear_opening (pos) : Linear (opening M n (n * 3) T K pos) (1 + 2) x T K (0 + 0) := by
  apply (linear_sumUp hn hx).within fun h => .invoke <| .letW <| .letW <| .letW <| .letW <| .right <| .right <|
    .right <|
    .right <| .right <| .right <| .left <| .invoke h
  exact linear_of_tame <| .of_growth hx ⟨[.C M, X₁, X₃, .C T, .C K, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
    (by simp [le_eval_bound hn, le_eval_triple hn]) (by simp) (by kernel_rfl)

include hM in
private theorem linear_acts (cells pos) :
    Linear (player noOracle M n T K pos cells) 13 x T K (numQubits (Rings K (n * 3))) := by
  have first := linear_opening (M := M) (T := T) (K := K) hn hx pos
  have last := linear_closing (M := M) (T := T) (K := K) hn hx cells
  have place : Machine.Tame (locate M n (n * 3) T K (compile (Θ := noOracle) M stepEx)) (2 * x) :=
    .of_growth (by omega) ⟨[.X, .X, .C (n * 3), .C T, .C K, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
      (by simp; omega) (by simp)
      (by kernel_rfl)
  have act : Machine.Tame (obey (Θ := noOracle) M n (n * 3) T K pos) (2 * x) :=
    .of_growth (by omega) ⟨[.X, .X, .C (n * 3), .C T, .C K, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
      (by simp; omega) (by simp)
      (by kernel_rfl)
  have round : 10 * (n + 1) + (2 ^ 37 * (2 * x) ^ 9 + 2 ^ 37 * (2 * x) ^ 9) ≤ 3 * 2 ^ 46 * x ^ 9 := by
    have le_pow : x ≤ x ^ 9 := Nat.le_self_pow (by decide) x
    rw [mul_pow]; omega
  have setup : T + K * n + K + n + 1 ≤ 3 * (x ^ 9 * (T + K + 1)) := sizes_le hn hx 9
  have range : T + K * n + K + n + 1 ≤ 3 * (x ^ 3 * (T + K + 1)) := sizes_le hn hx 3
  have wires : numQubits (Rings K (n * 3)) = 6 * (K * n) := by rw [numQubits_rings]; ring
  refine ⟨(ops_walk ..).trans_le ?_, ?_, max_le (by omega) (max_le (max_le ?_ ?_) (max_le ?_ ?_)),
    max_le (max_le ?_ ?_) (max_le ?_ ?_), (Nat.add_comm ..).trans_le (Nat.add_le_add_right
      (max_le (max_le ?_ ?_) (max_le ?_ ?_)) _)⟩
  · grw [first.ops, last.ops, place.ops, act.ops]
    norm_cast
    grw [round]
    ring_nf at setup ⊢
    omega
  · change _ + _ + T * (_ + _) ≤ _
    grw [first.calls, last.calls, place.calls, act.calls]
    ring_nf; omega
  map_tacs [grw [first.peak]; grw [last.peak]; grw [place.peak, ← le_mul_succ]; grw [act.peak, ← le_mul_succ];
    grw [first.stack]; grw [last.stack]; grw [place.stack]; grw [act.stack];
    grw [first.ancillas]; grw [last.ancillas]; grw [place.ancillas]; grw [act.ancillas]]
  all_goals ring_nf; omega

include hM in
private theorem Linear.sample {P : WalkStmt noOracle M n (n * 3) T K} (h : Linear P k x T K a) :
    Linear (sample M n T K P) (1 + k) x T K (0 + a) := by
  apply h.within fun h => .letR <| .letW <| .letW <| .letW <| .letW <| .letW <| .letW <| .letW <| .invoke h
  exact linear_of_tame <| .of_growth hx ⟨[.X, X₁, .C T, .C K, 0, 0, 0, 0, 0], [0, 0, 0]⟩
    (by simp [le_eval_bound hn, hM]) (by simp) (by kernel_rfl)

include hM in
private theorem Linear.hostWith {P : WalkStmt noOracle M n (n * 3) T K} (h : Linear (Long.sample M n T K P) k x T K a) :
    Linear (hostWith M n T K P) (1 + k) x T K (0 + a) := by
  apply h.within fun h => .letW <| .letW <| .letW <| .letW <| .letW <| .letW <| .letW <| .letW <|
    .right <| .right <| .right <| .right <| .right <| .right <| .right <| .right <| .right <| .left <| .invoke h
  exact linear_of_tame <| .of_growth hx ⟨[.X, X₁, .C T, .C K, 0], [0, 0, 0, 0]⟩
    (by simp [le_eval_bound hn, hM]) (by simp) (by kernel_rfl)

end Measures

theorem light_host {L M R T K x : ℕ} (hM : M ≤ x) (hR : R ≤ x) (hx : 1 ≤ x) : Light (host L M R T K) x T K := by
  have hn : R + 1 ≤ x + 1 := by omega
  have host := ((linear_acts (T := T) hM hn hx K.succ_pos R.succ_pos).sample hM hn hx).hostWith hM hn hx
  refine (host.within (S := hostOf L M R T K _) (fun h => .letR (.letR (.invoke h)))
    (linear_of_sizes (a := 0) hn hx ?_)).light ?_
  · constructor <;> simp only [static]
    · norm_cast; omega
    all_goals omega
  · simp [Lang.numQubits]
    nlinarith

/-! ## The device for long circuits -/

/-- The device that runs streams. -/
@[expose] def device : Device Empty where
  ar _ := .empty
  H := host
  prices _ := Subsingleton.elim ..
  uniform := by exact code_host
  light := by exact fun _ _ _ hM hR hx => light_host hM hR hx
  short := by exact short_host

/-- The same with the recorder. -/
abbrev noting : Device (Adjoin Empty) := device.noting true

end QL.Long
