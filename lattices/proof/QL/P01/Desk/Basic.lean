/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.Desk.Text
public import QL.Machine.Runs.Bounded
import QL.Close.Long.Raw
import QL.Machine.Compose.Deferred
import QL.Tree.Bits

/-! # A program on letters, some of whose messages are answered by another one: the host and its value -/

public section

open scoped ENNReal

namespace QL.Machine.Desk

open Crypto Tape Alg Common Common.Letter
open Prog (Store)

local notation "𝓐" => oracleAndCoin (64 * 1)

/-- The registers with the widths of the coin and of the oracle. -/
abbrev widths : Names → ℕ × ℕ := (·.elim (11, 10) fun _ => (10, 10))

/-- The calls of the host: `R` at the start, then the oracle and `B`. -/
@[expose] def calls (R : Prog Empty Empty) (B : Prog Names Empty) : Occasion → Ext Names
  | .start, true => nativeC { wid := nofun, names o := .inl o.elim } R
  | .call, false => .call (some none) (.reg 11)
  | .call, true => nativeC { wid := widths, names o := .inl o } B
  | _, _ => .skip

/-- THE HOST: the coin is handed on, the oracle of `G` is answered. -/
@[expose] def host (s : HostSource) (e : ℕ) (R : Prog Empty Empty) (G B : Prog Names Empty) : Prog Names Empty :=
  s.prog (calls R B) .skip widths (·.elim (some none) fun _ => none) G e

variable {ω ω' : Type} {E : FnT (callSig (𝓐).qsig) ω} {τ x y z : ℝ≥0∞} {μ : ω} {s : HostSource} {e : ℕ}
  {R₀ : Prog Empty Empty} {G B : Prog Names Empty}

private theorem tame_calls : ∀ a b, Tape.Tame 20 (calls R₀ B a b)
  | .start, true | .call, true => tame_nativeC
  | .call, false => .of_check rfl
  | .start, false | .port, _ | .finish, _ => .skip

theorem classical_host (hR : R₀.Classical) (hG : G.Classical) (hB : B.Classical) : (host s e R₀ G B).Classical :=
  HostSource.classical_prog (fun
    | .start, true => avoids_nativeC (fun _ => hR) fun _ _ _ => id
    | .call, false => id
    | .call, true => avoids_nativeC (fun _ => hB) fun _ _ _ => id
    | .start, false | .port, _ | .finish, _ => trivial) trivial hG

theorem plugged_outer (R₀ : Prog Empty Empty) : Plugged (host s e R₀ · B) :=
  have ⟨H, _, plug⟩ := HostSource.isHost_guest (Ω' := Names)
  ⟨H, fun A _ => plug A⟩

theorem plugged_inner (R₀ : Prog Empty Empty) (G : Prog Names Empty) : Plugged (host s e R₀ G) :=
  have ⟨H, _, plug⟩ := isHost_serving (Ωm := Names) (Ξm := Empty) (xc := calls R₀) fun
    | .call, true => sited_nativeC
    | .start, true | .start, false | .call, false | .port, _ | .finish, _ => .const
  ⟨H, fun A _ => plug A⟩

/-! ## What covers the work of the host -/

variable (E x) in
/-- The bits are sent, each for the price `x`. -/
@[expose] noncomputable def sends (after : ω → ℝ≥0∞) : List Bool → ω → ℝ≥0∞
  | [], μ => after μ
  | b :: s, μ => x + E ⟨some none, wordOf (some b)⟩ (fun _ => sends after s) μ

private theorem sends_mono (hE : E.Good ⊤) {f g : ω → ℝ≥0∞} (le : ∀ μ, f μ ≤ g μ) {s μ} :
    sends E x f s μ ≤ sends E x g s μ := by
  induction s generalizing μ with
  | nil => exact le μ
  | cons b s ih => exact add_le_add_right (hE.mono_apply ⟨some none, _⟩ (fun _ _ _ => ih) μ) x

variable (E x) in
/-- Letters are fetched, after the bits `l`, until the message ends. -/
@[expose] noncomputable def fetches (after : List Bool → ω → ℝ≥0∞) (l : List Bool) (μ : ω) : ℝ≥0∞ :=
  ⨅ (X : List Bool → ω → ℝ≥0∞) (_ : ∀ l μ,
    x + E ⟨some none, wordOf none⟩ (fun a => (bit a).elim (after l) fun b => X (l ++ [b])) μ ≤ X l μ), X l μ

/-- The first letter of `l` is handed out. -/
@[expose] noncomputable def handed (g : BitVec (64 * 1) → Tray → ℝ≥0∞) (sent l : List Bool) : ℝ≥0∞ :=
  g (wordOf l.head?) (.after sent l)

variable (E τ) in
/-- The answer to the message `sent` is worth at most `z`; `t` steps are paid for each letter that is exchanged and for
each word of the result of `B`. -/
@[expose] def Obtains (B : Prog Names Empty) (e t : ℕ) (sent : List Bool) (after : List Bool → ω → ℝ≥0∞) (μ : ω)
    (z : ℝ≥0∞) : Prop :=
  (∃ s, sent = true :: false :: s ∧ sends E (τ * t) (fetches E (τ * t) after []) s μ ≤ z) ∨
  ∃ (s : List Bool) (good : BitVec (64 * room e sent.length) → ω → Prop) (g c : ℝ≥0∞),
    sent = true :: true :: false :: false :: s ∧
      Bounded B [(pack s).length] (pack s) good (𝓐).qsig E τ μ g ∧ τ * (t * room e sent.length : ℕ) + (g + c) ≤ z ∧
        ∀ r μ', good r μ' → ∃ v : BinaryTree, Says r v ∧ after v.prefixCode μ' ≤ c

/-- The worst that the state `ν` of the guest may be, given the tray and the state of the host. -/
@[expose] noncomputable def seen {k : ℕ} (R : ω' → Tray → ω → Prop) (Y : BitVec k → ω' → ℝ≥0∞) (a : BitVec k)
    (tray : Tray) (μ : ω) : ℝ≥0∞ := ⨅ (ν) (_ : R ν tray μ), Y a ν

/-- What has been saved is added. -/
noncomputable abbrev saved {k : ℕ} (φ : ω' → ℝ≥0∞) (Y : BitVec k → ω' → ℝ≥0∞) (a : BitVec k) (ν : ω') : ℝ≥0∞ :=
  φ ν + Y a ν

variable (E τ) in
/-- What a call of `G` is worth under `EG`, the savings `φ` and `w` steps for each letter cover what the host does; `R`
ties the state of `G` to the tray and the state of the host. For each bit of a message whose answer is obtained `t`
steps are paid. -/
structure Covers (EG : FnT (callSig (𝓐).qsig) ω') (R : ω' → Tray → ω → Prop) (φ : ω' → ℝ≥0∞) (B : Prog Names Empty)
    (e t w : ℕ) : Prop where
  good : E.Good ⊤ ∧ EG.Good ⊤
  defers : Defers τ E ∧ Defers τ EG
  coin : ∀ q Y ν tray μ, R ν tray μ →
    E ⟨none, q⟩ (fun a => seen R (saved φ Y) a tray) μ ≤ φ ν + (τ * w + EG ⟨none, q⟩ Y ν)
  send : ∀ q Y ν sent rest μ c, R ν (sent, rest) μ → bit q = some c →
    seen R (saved φ Y) (wordOf none) (sent ++ [c], none) μ ≤ φ ν + (τ * w + EG ⟨some none, q⟩ Y ν)
  hand : ∀ q Y ν sent l μ, R ν (sent, some l) μ → bit q = none →
    handed (seen R (saved φ Y) · · μ) sent l ≤ φ ν + (τ * w + EG ⟨some none, q⟩ Y ν)
  first : ∀ q Y ν sent μ, R ν (sent, none) μ → bit q = none → EG ⟨some none, q⟩ Y ν = ⊤ ∨
    ∃ z, Obtains E τ B e t sent (fun l μ => handed (seen R (saved φ Y) · · μ) sent l) μ z ∧
      τ * (t * sent.length : ℕ) + z ≤ φ ν + (τ * w + EG ⟨some none, q⟩ Y ν)

/-! ## The calls of the host -/

/-- A bound on the run bounds the run as a guest. -/
private theorem goes_of_bounded {m ps input good g c} {P : Prog Names Empty} (hE : E.Good ⊤) (defers : Defers τ E)
    (h : Bounded (m := m) P ps input good (𝓐).qsig E (τ * y) μ g) {X : Store → ω → ℝ≥0∞}
    (le : ∀ (D : Store) μ, good (D.result m) μ → X D μ ≤ c) :
    Goes (byCalls E) (τ * y) X ⊤ 0 P (Store.start ps input).forget μ (g + c) :=
  fun _ _ m _ => (defers.byCalls.runValue_le (good_byCalls hE) ..).trans (h.guest m le)

variable (E τ R₀ B) in
/-- What the calls are worth. -/
private noncomputable def worth : Occasion → Raw → (List Word → ω → ℝ≥0∞) → ω → ℝ≥0∞
  | .start, (true, n, q), Y, μ => ran (Θ' := noOracle) (fun q => q.1.elim) τ ⊤ Eq R₀ (pack q) n Y μ
  | .call, (false, n, q), Y, μ => ⨅ _ : n = 1 ∧ q.length = 64, E ⟨some none, word 64 q⟩ (fun a => Y (toWords a)) μ
  | .call, (true, n, q), Y, μ => ran E τ ⊤ Eq B (pack q) n Y μ
  | _, _, _, _ => ⊤

private theorem narrow : Narrow (𝓐).qsig widths :=
  ⟨fun _ ten zero => by rintro (_ | _ | ⟨⟨⟩⟩); exacts [⟨zero, ten⟩, ⟨ten, ten⟩],
    by rintro (_ | _ | ⟨⟨⟩⟩) <;> decide, by decide⟩

private theorem serves (hE : E.Good ⊤) (a) :
    Serves (calls R₀ B a) .skip (byCalls E) τ (callsOnly (worth E τ R₀ B a)) 0 ⊤ 1 := by
  have none : Fn.Good (S := callSig noOracle) (V := ω → ℝ≥0∞) (fun q => q.1.elim) ⊤ := .of_apply fun q => q.1.elim
  refine .of_gives (tame_calls a) (fun (b, n, q) Y Y' c le μ => ?_) fun Z b q n wide space => ?_
  · cases a <;> cases b <;> simp only [worth, le_add_self, ENNReal.add_iInf]
    exacts [ran_le none le μ,
      iInf_mono fun _ => hE.le_apply ⟨some .none, _⟩ _ _ c (fun _ _ _ => le ..) μ, ran_le hE le μ]
  replace space := le_of_add_le_right space
  obtain _ | _ | _ | _ := a
  · cases b
    · exact fun _ _ _ _ _ _ _ _ _ _ _ _ => .le .top (le_add_left le_rfl)
    exact Narrow.gives ⟨fun _ _ _ => nofun, nofun, by decide⟩ (good_byCalls hE) none wide space nofun
  · cases b
    · exact gives_word (good_byCalls hE) rfl rfl
    refine narrow.gives (good_byCalls hE) hE wide space ?_
    rintro o _ ⟨⟩ _ _ _ F i Y rfl
    exact (add_le_add_right (hE.mono_apply ⟨o, _⟩ (fun _ _ ν => by exact iInf₂_le_of_le ν rfl (zero_add _).le) _)
      _).trans_eq (zero_add _).symm
  all_goals exact fun _ _ _ _ _ _ _ _ _ _ _ _ => .le .top (le_add_left le_rfl)

/-! ## The texts of the host -/

private noncomputable abbrev rawE (E : FnT (callSig (𝓐).qsig) ω) (τ x y : ℝ≥0∞) (R₀ : Prog Empty Empty)
    (B : Prog Names Empty) := (calledIf (callsOnly (worth E τ R₀ B .call)) x ⊤
      fun (g : Bool) a => g = true → ∃ v : BinaryTree, true :: v.prefixCode <+: a).price y

section
variable (hE : E.Good ⊤) (le : x ≤ y)
include hE le

private theorem wp_letter (c f) : (letter c).wp (rawE E τ x y R₀ B) y f μ ≤
    131 * y + E ⟨some none, wordOf c⟩ (fun a => f (bit a)) μ := by
  rw [wp_shortCall, show (131 : ℝ≥0∞) * y = y + (y * (1 + 64 * 1 + (bitList (wordOf c)).length : ℕ) + y) by
    rw [length_bitList]; push_cast; ring, add_assoc, add_assoc]
  refine add_le_add_right ((iInf_le _ trivial).trans (add_le_add (mul_le_mul_left le _)
    ((iInf_le _ ⟨rfl, length_bitList _⟩).trans ?_))) _
  rw [show word 64 (bitList (wordOf c)) = wordOf c from List.append_nil (bitList _) ▸ word_bitList _ []]
  refine hE.le_apply ⟨some none, _⟩ _ _ y (fun a _ μ => ?_) μ
  exact iInf₂_le_of_le (length_toWords_mul a) (by simp)
    (congrArg (y + f · μ) ((congrArg heard (unpack_toWords a)).trans (heard_bitList a))).le

private theorem wp_send (dear : 134 * y ≤ z) (f s) :
    (loop (sendOne letter) ⟨s⟩).wp (rawE E τ x y R₀ B) y f μ ≤ 2 * y + sends E z (f ()) s μ := by
  refine wp_loop_le_apply (fun (r : Hid (List Bool)) μ => 2 * y + sends E z (f ()) r.val μ) ?_ _ _
  rintro ⟨_ | ⟨b, r⟩⟩ μ <;> rw [sendOne, wp_after_apply]
  · exact le_of_eq (by simp [sends]; ring)
  · simp only [List.head?_cons, Option.elim, wp_bind, List.tail_cons, sends]
    grw [wp_letter hE le, hE.le_apply ⟨some none, _⟩ _ (fun _ => sends E z (f ()) r) (3 * y) (fun _ _ μ => le_of_eq (by
      rw [wp_charge_apply]; simp; ring)) μ, ← dear]
    exact le_of_eq (by simp; ring)

private theorem wp_fetch (dear : 134 * y ≤ z) (f : List Bool → ω → ℝ≥0∞) :
    ((loop (fetchOne letter) ⟨[]⟩).bind fun l => charge l.val.length l).wp (rawE E τ x y R₀ B) y (f ·.val) μ ≤
      fetches E z f [] μ := by
  refine le_iInf₂ fun X step => (wp_loop_le_apply (fun (l : Hid (List Bool)) μ => l.val.length * y + X l.val μ)
      (fun l μ => ?_) _ _).trans
    (by simp)
  rw [fetchOne, wp_bind]
  grw [wp_letter hE le, hE.le_apply ⟨some none, _⟩ _ (fun a => (bit a).elim (f l.val) fun b => X (l.val ++ [b]))
    ((l.val.length + 2) * y) (fun a _ μ => le_of_eq (by
      cases bit a <;> simp [wp_charge_apply] <;> ring)) μ, ← step, ← dear]
  exact le_of_eq (by ring)

omit hE in
private theorem wp_consult {β n s} (k : List Bool → Alg (rawSig Bool) β) (f) :
    ((ask (rawQ true (true, n, s))).bind k).wp (rawE E τ x y R₀ B) y f μ ≤ y + (y * (1 + 64 * n + s.length : ℕ) +
      ran E τ ⊤ Eq B (pack s) n
          (fun ws μ => ⨅ (_ : ws.length = n) (_ : true = true → ∃ v : BinaryTree,
        true :: v.prefixCode <+: unpack ws), (k (unpack ws)).wp (rawE E τ x y R₀ B) y f μ) μ) :=
  add_le_add_right ((iInf_le _ trivial).trans (add_le_add_left (mul_le_mul_left le _) _)) y

private theorem wp_obtain (defers : Defers τ E) {t : ℕ} {sent after} (dear : 400 * y ≤ τ * t)
    (h : Obtains E τ B e t sent after μ z) :
    (obtain e sent).wp (rawE E τ x y R₀ B) y (after ·.val) μ ≤ τ * (t * sent.length : ℕ) + z := by
  have paid {k m : ℕ} (few : k ≤ 400 * m) : k * y ≤ τ * (t * m : ℕ) := by
    rw [Nat.cast_mul, ← mul_assoc]
    exact (mul_le_mul_left (Nat.cast_le.2 few) y).trans (by grw [← dear]; exact le_of_eq (by push_cast; ring))
  replace dear : 134 * y ≤ τ * t := le_trans (by gcongr; norm_num) dear
  rw [obtain, wp_after_apply]
  obtain ⟨s, rfl, h⟩ | ⟨s, good, g, c, rfl, run, h, ends⟩ := h
  · simp only [List.tail_cons, List.headD_cons, Bool.cond_false, List.drop_succ_cons, List.drop_zero, exchange]
    rw [wp_bind, show (fun _ : Unit => _) = fun _ => _ from rfl]
    grw [wp_send hE le dear, ← paid (k := (true :: false :: s).length + 3) (by simp; omega), ← h,
      sends_mono hE (fun μ => wp_fetch hE le dear after)]
    exact le_of_eq (by push_cast; ring)
  · generalize room e _ = n at *
    simp only [List.tail_cons, List.headD_cons, Bool.cond_true, List.drop_succ_cons, List.drop_zero, consult]
    have run := goes_of_bounded (y := 1) (c := (n + 1) * y + c) (X := fun D ν => ⨆ (μ) (_ : ν = μ), ⨅
      (_ : (readWords D.mem (D.aregs 0) n).length = n) (_ : true = true → ∃ v : BinaryTree, true :: v.prefixCode <+:
        unpack (readWords D.mem (D.aregs 0) n)), (n + 1) * y + after
            (spelling (unpack (readWords D.mem (D.aregs 0) n))) μ)
      hE defers ((mul_one τ).symm ▸ run) fun D μ isGood => iSup₂_le <| by
        rintro _ rfl
        obtain ⟨v, shows, worth⟩ := ends _ _ isGood
        replace shows : true :: v.prefixCode <+: unpack (readWords D.mem (D.aregs 0) n) := by
          rw [← Prog.toWords_readBits_words, unpack_toWords]
          simpa [Says, bitsOf_eq, enc_val, bitList] using shows
        exact iInf₂_le_of_le (length_readWords ..) (fun _ => ⟨v, shows⟩) (by rw [spelling_eq shows]; gcongr)
    rw [wp_after_apply]
    refine (add_le_add_right (add_le_add_right ((wp_consult le _ _).trans (add_le_add_right (add_le_add_right
      (Goes.ran_le (ν := μ) rfl (Goes.of_le (good_byCalls hE) (x := 0) (mul_one τ ▸ run :) (fun _ _ => ?_) le_rfl)) _)
          _)) _) _).trans ?_
    · simp only [wp_charge_apply, zero_add, le_refl]
    · grw [← h, ← add_assoc (τ * _), ← mul_add, ← Nat.cast_add, ← mul_add,
        ← paid (k := (true :: true :: false :: false :: s).length + 2 * s.length + 66 * n + 5) (by simp; omega)]
      exact le_of_eq (by push_cast; ring)

end

/-- The steps for a letter, for a bit of a message, for a word of the result of the second program. -/
abbrev toll (C : ℕ) : ℕ := 400 * 2 ^ C

/-- The steps of the host itself. -/
abbrev fare (C w e κ n : ℕ) : ℕ := 400 * (e + n + κ + (κ + 2) ^ e + 2) ^ (C + 1) * (1 + w + toll C)

private theorem le_fare {C w e κ n : ℕ} : (e + n + κ + (κ + 2) ^ e + 2) ^ C * (64 * κ + e + 200) + 4 * 2 ^ C +
    (e + n + κ + (κ + 2) ^ e + 2) ^ C * (5 + 64 * (κ + 2) ^ e + 64 * κ) +
    2 ^ C * (1 + w + toll C) * (64 * κ + 64 * n + 1) + (128 * n + 1) * 2 ^ C ≤ fare C w e κ n := by
  have small : 2 ^ C ≤ (e + n + κ + (κ + 2) ^ e + 2) ^ C := Nat.pow_le_pow_left (Nat.le_add_left ..) C
  rw [fare, pow_succ, add_assoc 1]
  generalize (e + n + κ + (κ + 2) ^ e + 2) ^ C = a at *
  generalize (κ + 2) ^ e = b, w + toll C = k, 2 ^ C = d at *
  nlinarith [Nat.mul_le_mul_right (k * (64 * κ + 64 * n + 1)) small, Nat.mul_le_mul_right n small,
    Nat.mul_le_mul_right κ small, Nat.zero_le (a * k * (e + n + κ + b + 2)), Nat.zero_le (a * e), Nat.zero_le (a * b),
    Nat.zero_le (a * n), Nat.zero_le (a * κ)]

private theorem spends_opening {α : Type} [Enc α] {a : α} {n t S : ℕ} (hE : E.Good ⊤) (le : x ≤ y)
    (bound : DeterministicTime R₀ a t (space := S) (· = n)) (short : bitSize n < 64 * ((wordsOf a).length + 2) ^ e)
      (f) :
    Spends (callsOnly (worth E τ R₀ B .start)) x y numbered (opening e n (wordsOf a)) f μ
      (y * (5 + 64 * ((wordsOf a).length + 2) ^ e + 64 * (wordsOf a).length : ℕ) + (τ * t + f ⟨(.replicate 64 false,
        (lay e ([], none) ([], [])).put 0 (commission (unpack (wordsOf a)) n))⟩ μ)) := by
  have good := (serves (τ := τ) (R₀ := R₀) (B := B) hE .start).good
  refine ⟨_, good_calledIf (P := ⊤) good, le_calledIf good, ?_⟩
  rw [opening, wp_after_apply, wp_bind, wp_shortCall]
  simp only [wp_charge_apply, Nat.cast_zero, zero_add, one_mul]
  generalize (⟨(.replicate 64 false, _)⟩ : Hid (List Bool × St)) = b
  have told : ran (Θ' := noOracle) (fun q => q.1.elim) τ ⊤ Eq R₀ (pack (unpack (wordsOf a)))
      (((wordsOf a).length + 2) ^ e) (fun ws μ => ⨅ (_ : ws.length = ((wordsOf a).length + 2) ^ e)
        (_ : true :: bitsOf n <+: unpack ws), y + (y + f b μ)) μ ≤ τ * t + (y + (y + f b μ)) := by
    rw [pack_unpack]
    refine Goes.ran_le (ν := μ) rfl (Goes.of_runs (X := fun _ μ => y + (y + f b μ))
      (good_byCalls (.of_apply fun q => q.1.elim)) (bound.runs_guest.mono fun _ D k ran _ =>
        ⟨le_top, 0, by omega, fun μ' => iSup₂_le ?_⟩))
    rintro _ rfl
    exact le_add_left (iInf₂_le_of_le (length_readWords ..) (ran.1.prefix_unpack short) le_rfl)
  refine (add_le_add_right (add_le_add_right ((iInf_le _ trivial).trans
    (add_le_add (mul_le_mul_left le _) told)) _) _).trans (le_of_eq ?_)
  rw [length_unpack]
  push_cast
  ring

private theorem spends_answer {EG : FnT (callSig (𝓐).qsig) ω'} {R φ t w ν tray} (covers : Covers E τ EG R φ B e t w)
    (le : x ≤ y) (dear : 400 * y ≤ τ * t) (same : R ν tray μ) (j) (q : BitVec 64) (Y) : EG ⟨some none, q⟩ Y ν = ⊤ ∨
      (heard (bitList q) = none → tray.2 = none → Addressed tray.1) ∧
        Spends (callsOnly (worth E τ R₀ B .call)) x y spelt (after 0 (answer e tray j (heard (bitList q))))
          (replied 1 (fun ν σ μ => ∃ tray j, R ν tray μ ∧ σ = lay e tray j) φ fun l => Y (word _ l)) μ
          (φ ν + (τ * w + 2 * y + EG ⟨some none, q⟩ Y ν)) := by
  obtain ⟨sent, rest⟩ := tray
  have good := (serves (τ := τ) (R₀ := R₀) (B := B) covers.good.1 .call).good
  let f := replied 1 (fun ν σ μ => ∃ tray j, R ν tray μ ∧ σ = lay e tray j) φ fun l => Y (word _ l)
  have back {o p j' μ} : (charge 0 ⟨(bitList o, lay e p j')⟩ : Alg _ (Hid _)).wp (rawE E τ x y R₀ B) y f μ ≤
      y + seen R (saved φ Y) o p μ := (wp_charge_apply ..).trans_le <| add_le_add (by simp) <|
    iInf_le_of_le (length_bitList o) <| iInf_mono fun ν => iInf_mono' fun same =>
      ⟨⟨p, j', same, rfl⟩, (congrArg (φ ν + Y · ν) (List.append_nil (bitList o) ▸ word_bitList o [] :)).le⟩
  rw [heard_bitList]
  suffices EG ⟨some none, q⟩ Y ν = ⊤ ∨ (bit q = none → rest = none → Addressed sent) ∧
      (answer e (sent, rest) j (bit q)).wp (rawE E τ x y R₀ B) y f μ ≤ y + (φ ν + (τ * w + EG ⟨some none, q⟩ Y ν)) from
    this.imp_right fun ⟨addressed, le⟩ => ⟨addressed, _, good_calledIf good, le_calledIf good,
      (wp_after_apply ..).trans_le ((add_le_add_right le _).trans_eq (by push_cast; ring))⟩
  obtain hq | ⟨b, hq⟩ := Option.eq_none_or_eq_some (bit q) <;> rw [hq]
  · obtain _ | l := rest
    · refine (covers.first q Y ν sent μ same hq).imp_right fun ⟨_, obtains, paid⟩ => ⟨fun _ _ => obtains.imp
        (fun ⟨s, e, _⟩ => ⟨s, e⟩) fun ⟨s, _, _, _, e, _⟩ => ⟨s, e⟩, ?_⟩
      exact (wp_le_apply ((good_calledIf good).price _) le_rfl (fun _ _ _ _ => le_rfl) (fun l _ μ => back) μ).trans
        (add_le_add_right ((wp_obtain covers.good.1 le covers.defers.1 dear obtains).trans paid) _)
    · exact .inr ⟨nofun, back.trans (add_le_add_right (covers.hand q Y ν sent l μ same hq) _)⟩
  · exact .inr ⟨nofun, back.trans (add_le_add_right (covers.send q Y ν sent rest μ b same hq) _)⟩

/-- THE HOST: if the calls of `G` cover the work of the host, a bound for `G` gives a bound for the host. -/
@[expose] def Hosts (s : HostSource) (C : ℕ) : Prop :=
  ∀ {ω ω' : Type} {E : FnT (callSig (𝓐).qsig) ω} {EG : FnT (callSig (𝓐).qsig) ω'} {τ g : ℝ≥0∞} {R φ B e w μ ν}
    {α : Type} [Enc α] {y : α} {R₀ G} {n t S m : ℕ} {goodG : BitVec (64 * n) → ω' → Prop} {good : BitVec m → ω → Prop},
    Covers E τ EG R φ B e (toll C) w → DeterministicTime R₀ y t (space := S) (· = n) →
    bitSize n < 64 * ((wordsOf y).length + 2) ^ e → R ν ([], none) μ →
    Bounded G [(wordsOf y).length] (wordsOf y) goodG (𝓐).qsig EG (τ * (1 + w + toll C : ℕ)) ν g →
    (∀ ν tray μ (D : Store), R ν tray μ → goodG (D.result _) ν → good (D.result m) μ) →
    Bounded (host s e R₀ G B) [(wordsOf y).length] (wordsOf y) good (𝓐).qsig E τ μ
      (τ * (t + fare C w e (wordsOf y).length n : ℕ) + (φ ν + g))

private structure Call : Type where
  e : ℕ
  tray : Tray
  junk : List Sym × List Sym
  a : BitVec 64
  addressed : heard (bitList a) = none → tray.2 = none → Addressed tray.1

theorem exists_desk : ∃ᵈ (s : HostSource) (C : ℕ), Hosts s C ∧ ∀ e R G B,
    (host s e R G B).length ≤ R.length + G.length + B.length + 3 ^ C * (e + 70) := by
  obtain ⟨s, C, host⟩ := exists_host (ι₁ := (ℕ × ℕ × List Word) × Call)
    (ι₂ := (ℕ × ℕ × List Word) × {σ : St // σ 0 = [none]} × List Bool × List Sym)
    (sz := fun | .start => fun i => i.1 + i.2.1 + i.2.2.length + (i.2.2.length + 2) ^ i.1 | _ => fun _ => 0)
    (π₁ := (·.1)) (π₂ := (·.1)) (inFrame_opening.le .refl) (inFrame_answer (e := fun p : _ × Call => p.2.e)
      (j := fun p : _ × Call => p.2.junk) (fun p : _ × Call => (length_bitList p.2.a).le) fun p => p.2.addressed)
    (inFrame_closing (l := fun p : _ × _ × _ × _ => p.2.2.1) (x := fun p : _ × _ × _ × _ => p.2.2.2)
      fun p : _ × {σ : St // σ 0 = [none]} × _ => p.2.1.2)
  let z (i : ℕ × ℕ × List Word) : Occasion → ℕ
    | .start => (i.1 + i.2.1 + i.2.2.length + (i.2.2.length + 2) ^ i.1 + 2) ^ C
    | _ => 2 ^ C
  replace host i := host i (z i) (fun a => by cases a <;> exact le_rfl) rfl
  refine ⟨s, C, ?_, fun e R G B => ?_⟩
  swap
  · have text := HostSource.length_prog (xc := calls R B) (wid := widths) (names := (·.elim (some none) fun _ => none))
      (G := G) (m := e) tame_calls .skip zero_le (host (0, 0, [])).1 (host (0, 0, [])).2.1
    have two : 2 ^ C ≤ 3 ^ C := Nat.pow_le_pow_left (by decide) C
    have := Nat.mul_le_mul_right e two
    have := Nat.one_le_two_pow (n := C)
    simp only [z, calls, length_nativeC, Asm.Code.length, Fintype.sum_option, Option.elim, mul_add] at text
    simp at text
    exact text.trans (by rw [mul_add]; omega)
  intro ω ω' E EG τ g R φ B e w μ ν α _ y R₀ G n t S m goodG good covers bound short first guest ends fuel X c hX
  obtain ⟨hE, hEG⟩ := covers.good
  obtain ⟨-, -, ρ, rate, run⟩ := host (e, n, wordsOf y)
  set l := wordsOf y
  have hV := good_byCalls hE
  have cheap a : τ * ρ a ≤ z (e, n, l) a * τ := (mul_comm ..).trans_le (mul_le_mul_left (Nat.cast_le.2 (rate a).2) τ)
  have dear : 400 * ((2 ^ C : ℕ) * τ) ≤ τ * toll C := le_of_eq (by push_cast; ring)
  let tied ν σ μ := ∃ tray j, R ν tray μ ∧ σ = lay e tray j
  let y₀ := z (e, n, l) .start * τ
  let left l ν := ⨅ (r : BitVec (64 * n)) (_ : l = bitList r ∧ goodG r ν), (128 * n + 1 : ℕ) * ((2 ^ C : ℕ) * τ) + c
  have started : Goes (byCalls EG) (τ * (1 + w + toll C : ℕ)) (fun D => left (unpack (readWords D.mem (D.aregs 0) n)))
      ⊤ 0 G
      (Store.start [(pack (unpack l)).length] (pack (unpack l))).forget ν
          (g + ((128 * n + 1 : ℕ) * ((2 ^ C : ℕ) * τ) + c)) := by
    rw [pack_unpack]
    refine goes_of_bounded hEG covers.defers.2 guest fun D ν isGood => iInf₂_le_of_le (D.result _) ⟨?_, isGood⟩ le_rfl
    rw [← Prog.toWords_readBits_words, unpack_toWords]
  have main := run Names Names ω ω' inferInstance inferInstance _ _ (calls R₀ B) .skip widths
      (·.elim (some none) fun _ => none) G inferInstance
    (byCalls E) (fun a => callsOnly (worth E τ R₀ B a)) EG tied φ left
    (fun l μ => ⨅ (ν) (tray) (_ : R ν tray μ) (r) (_ : l = bitList r ∧ goodG r ν), c) τ (τ * (1 + w + toll C : ℕ))
    (τ * w + 2 * ((2 ^ C : ℕ) * τ))
    (y₀ * (5 + 64 * (l.length + 2) ^ e + 64 * l.length : ℕ) + (τ * t + ((2 ^ C : ℕ) * (τ * (1 + w + toll C : ℕ)) *
      (64 * l.length + 64 * n + 1 : ℕ) + (φ ν + (g + ((128 * n + 1 : ℕ) * ((2 ^ C : ℕ) * τ) + c)))))) μ 0 1 hV hEG
          narrow
    .skip (fun a => ⟨serves hE a, fun _ _ _ => le_rfl⟩) ?dear (by rintro _ _ _ ⟨_, _, -, rfl⟩; rfl) ?coin ?first
    ?serve ?last
  · refine (val_ptree_le_runValue hV).trans (((main.of_le hV (x := 0) (fun D μ => le_add_left (le_iInf₂ fun _ shows =>
      le_iInf fun ν => le_iInf₂ fun tray tied => le_iInf₂ fun r ⟨e, isGood⟩ => hX D μ (ends ν tray μ D tied ?_)))
      le_rfl) _ le_top _ fuel.lt_succ_self).trans ?_)
    · rwa [show D.result (64 * n) = r from BitVec.eq_of_getLsbD_eq fun i hi => by
        rw [Store.result, shows.getLsbD_eq hi (by simpa [e] using hi), e, ← List.append_nil (bitList r),
          getD_bitList_append, ite_eq_left hi]]
    · grw [← le_fare]
      exact le_of_eq (by simp only [y₀, z]; push_cast; ring)
  case dear =>
    grw [Nat.cast_add, mul_add, ← dear, show (400 : ℝ≥0∞) = 202 + 198 by norm_num, add_mul,
        ← le_self_add (b := 198 * _)]
    exact le_of_eq (by simp only [z]; push_cast; ring)
  case coin =>
    rintro (_ | _) _ ⟨⟩ ν _ μ F i Y ⟨tray, j, same, rfl⟩
    have one : (1 : ℝ≥0∞) ≤ (𝓐).qsig.callSteps (.inl none) := by exact_mod_cast Nat.le_add_left ..
    refine (add_le_add_right ((hE.mono_apply ⟨none, _⟩ (fun _ _ _ => iInf_mono fun _ => iInf_mono' fun same =>
      ⟨⟨tray, j, same, rfl⟩, le_rfl⟩) μ).trans (covers.coin _ (fun a => Y (F.answered i _ a)) ν tray μ same)) _).trans
          ?_
    rw [add_left_comm, ← add_assoc (τ * _)]
    refine add_le_add_right (add_le_add_left ?_ _) _
    push_cast
    grw [mul_add, mul_add, add_mul, add_mul, mul_one, ← le_self_add, ← le_mul_of_one_le_right' (a := τ * w) one]
  case first =>
    refine (spends_opening hE (cheap _) bound short _).mono (add_le_add_right (add_le_add_right ?_ _) _)
    exact iInf_le_of_le List.length_replicate <| iInf_le_of_le ν <| iInf_le_of_le _ <| iInf₂_le_of_le (unpack l) n <|
      iInf_le_of_le ⟨rfl, _, _, first, rfl⟩ <| iInf₂_le_of_le _ started (by rw [length_unpack])
  case serve =>
    rintro (_ | _ | ⟨⟨⟩⟩) q a ν _ μ Y ⟨⟩ asked ⟨tray, j, same, rfl⟩
    obtain rfl : q = a := List.singleton_injective ((toWords_single q ▸ asked).eq_of_length rfl)
    obtain top | ⟨addressed, spends⟩ := spends_answer (R₀ := R₀) covers (cheap .call) dear same j q Y
    exacts [.inl top, .inr ⟨((e, n, l), ⟨e, tray, j, q, addressed⟩), rfl, rfl, spends⟩]
  case last =>
    rintro l' a ν _ μ ⟨tray, j, same, rfl⟩
    refine ⟨((e, n, l), ⟨lay e tray j, rfl⟩, l', laid (bitList a) ++ [none]), rfl, rfl,
      (Spends.charge (serves hE .finish).good).mono (le_add_left (le_iInf₂ ?_))⟩
    rintro r ⟨rfl, isGood⟩
    grw [iInf_le _ ν, iInf₂_le tray same, iInf₂_le r ⟨rfl, isGood⟩]
    exact le_of_eq (by simp only [z, length_bitList]; push_cast; ring)

end QL.Machine.Desk
