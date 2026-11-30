/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Close.Texts.Bits
import QL.Text.Alg.Hosted.Basic
public import QL.Text.Alg.Hosted.Kernel
import QL.Data.Basic.Prefix
import QL.Text.Alg.Value.Always

/-! # Texts with a stateful oracle -/

public section

open scoped ENNReal

namespace QL

namespace Common

open Alg

variable {I α β ω : Type} {O : I → Type} [∀ x, Enc (O x)] {bd : I → ℕ}

/-- Fair bits, and an oracle that answers as `st m` in the state `m`. Coins do not change the oracle. -/
@[expose] noncomputable def stateFn (bd : I → ℕ) (st : ω → RandomFunction I O) : FnT (Ask I O) ω
  | .inl n => fun f m => ∑' a, PMF.uniformOfFintype (Fin n → Bool) a * ⨆ (m') (_ : st m' = st m), f a m'
  | .inr x => fun f m => ∑' o, (st m).clip bd x o * ⨆ m', f o m'

private theorem askAns_of_clip (𝒪 : RandomFunction I O) {x o} (h : o ∈ (𝒪.clip bd x).support) : askAns bd (.inr x) o :=
  askAns_of_laws (L := 𝒪.spec) (.inr x) o ⟨_, ⟨_, rfl, rfl⟩, h⟩

theorem good_stateFn (st : ω → RandomFunction I O) : (stateFn bd st).Good (askAns bd) := by
  refine .of_apply ?_
  rintro (n | x) f g c h m
  · refine PMF.tsum_mul_le_add fun a _ => iSup₂_le fun m' e => (h a trivial m').trans ?_
    gcongr
    exact le_iSup₂_of_le m' e le_rfl
  · exact PMF.tsum_mul_le_add fun o ho => iSup_le fun m' =>
      (h o (askAns_of_clip _ ho) m').trans (add_le_add_right (le_iSup _ m') _)

/-- The law `μ` is possible for the output of `t` with an oracle whose states are members of `𝒮`. -/
@[expose] def BelowIn (t : Alg (Ask I O) α) (bd : I → ℕ) (𝒮 : Set (RandomFunction I O)) (μ : PMF α) : Prop :=
  ∃ (ω : Type) (st : ω → RandomFunction I O) (m : ω), (∀ m, st m ∈ 𝒮) ∧ ∀ f : α → ℝ≥0∞,
    ∑' a, μ a * f a ≤ t.wp (stateFn bd st) 0 (fun a _ => f a) m

/-- A text whose run depends on the state at its start only: it makes at most one query. -/
@[expose] def OneState (bd : I → ℕ) (t : Alg (Ask I O) α) : Prop := ∀ (ω : Type) (st : ω → RandomFunction I O) f m,
  t.wp (stateFn bd st) 0 f m ≤ t.wp ((askLaws bd (st m).spec).fn 0) 0 fun a => ⨆ m', f a m'

variable {t : Alg (Ask I O) α}

private theorem wp_le_of_noQuery (h : t.Asks (askAns bd) (Sum.elim ⊤ ⊥)) (st : ω → RandomFunction I O) (f m) :
    t.wp (stateFn bd st) 0 f m ≤ t.wp ((askLaws bd (st m).spec).fn 0) 0 fun a => ⨆ (m') (_ : st m' = st m), f a m' := by
  refine wp_le_of_inv (st · = st m) (good_askLaws _ 0) ?_ (fun a _ m' e => le_iSup₂_of_le m' e le_rfl) rfl
  rintro (n | x) o f m' e
  · refine le_trans ?_ (Laws.le_fn (L := askLaws bd (st m).spec) (q := .inl n) rfl)
    simp only [stateFn, e, Pi.zero_apply, zero_add]; rfl
  · exact (h _ o).elim

namespace OneState

theorem query (x : I) : OneState bd (query (O := O) x) := fun _ st f m =>
  le_trans (zero_add _).ge (Laws.le_fn (L := askLaws bd (st m).spec) (p := 0) (q := .inr x) (f := fun a => ⨆ m', f a m')
    ⟨st m x, rfl, rfl⟩)

theorem map (h : OneState bd t) (g : α → β) : OneState bd (t.bind fun a => .pure (g a)) :=
  fun ω st f => h ω st fun a => f (g a)

theorem bind {k : α → Alg (Ask I O) β} (h : t.Asks (askAns bd) (Sum.elim ⊤ ⊥)) (hk : ∀ a, OneState bd (k a)) :
    OneState bd (t.bind k) := fun ω st f m => (wp_le_of_noQuery h st _ m).trans
  (wp_mono (good_askLaws _ 0) fun a _ => iSup₂_le fun m' e => e ▸ hk a ω st f m')

end OneState

/-- Each call is answered by a text that makes one query; its law in every state is one of `L`. -/
theorem BelowIn.subst {S : Interface} {t : Alg S α} {k : α → β} {h : ∀ q, Alg (Ask I O) (S.Answer q)}
    {𝒮 : Set (RandomFunction I O)} {μ} {L : Laws S} (hμ : BelowIn ((t.subst h).bind fun a => .pure (k a)) bd 𝒮 μ)
    (one : ∀ q, OneState bd (h q)) (law : ∀ q, t.Asked L.ans q → ∀ 𝒪 ∈ 𝒮, ∃ ν ∈ L q, (h q).Dist (askLaws bd 𝒪.spec) ν) :
    Below (t.bind fun a => .pure (k a)) L μ := fun f => by
  obtain ⟨ω, st, m, mem, le⟩ := hμ
  refine (le f).trans (wp_subst_le_laws (fun q o m => ?_) (fun a => f (k a)) m)
  obtain ⟨ν, hν, dist⟩ := law q o _ (mem m)
  exact ⟨ν, hν, fun g => (one q ω st g m).trans_eq (dist _)⟩

/-- Coins on words are fair, whatever the transcript; the tosses keep the invariant `J`. -/
private theorem wp_flips_le {W n : ℕ} {κ : AnswerLaw W} (J : Crypto.Transcript (oracleAndCoin W) → Prop)
    (coin : ∀ x a, J x → J (⟨none, (0 : BitVec 0), a⟩ :: x)) {f} {g : (Fin n → Bool) → ℝ≥0∞}
    (h : ∀ a x, J x → f a x ≤ g a) {x} (hx : J x) :
    (flips n).wp (Machine.bitFn κ) 0 f x ≤ ∑' a, PMF.uniformOfFintype (Fin n → Bool) a * g a := by
  refine le_trans (wp_le_of_inv (E' := (bitLaws (W := W) ⊤).fn 0) J (Laws.good _ 0) (fun q o F y hy => ?_)
    (fun a _ => h a) hx) ((wp_flips n _).trans (by simp [Laws.fn, Laws.fair]))
  obtain rfl : q = none := asks_flips q o
  refine le_trans ?_ (Laws.le_fn (L := bitLaws (W := W) ⊤) (q := none) rfl)
  rw [PMF.tsum_map_mul, Pi.zero_apply, zero_add]
  refine ENNReal.tsum_le_tsum fun a : BitVec 64 => mul_le_mul_right ?_ _
  exact le_iSup₂_of_le (f := fun y (_ : J y) => F (bitList a) y) _ (coin y a hy) le_rfl

/-- Expectations, for the calls on words. -/
theorem wp_inWords_state [Enc I] [∀ x, Dec (O x)] {W : ℕ} {κ : AnswerLaw W}
    {st : Crypto.Transcript (oracleAndCoin W) → RandomFunction I O} {t : Alg (Ask I O) α}
    (coin : ∀ x a, st (⟨none, (0 : BitVec 0), a⟩ :: x) = st x)
    (h : ∀ y, t.Asked (askAns bd) (.inr y) → ∀ x, (κ x (Common.word W (enc y).prefixCode)).map
      (fun a => readUp (bd y) (bitList a)) = (st x).clip bd y) (f x) :
    (t.subst (inWords bd)).wp (Machine.bitFn κ) 0 f x ≤ t.wp (stateFn bd st) 0 f x := by
  rw [wp_subst]
  refine wp_mono_fn_apply (good_stateFn st) le_rfl ?_ x
  rintro (n | y) o f x
  · exact wp_flips_le (st · = st x) (fun y a e => (coin y a).trans e) (fun a y e => le_iSup₂_of_le y e le_rfl) rfl
  · simp only [stateFn, ← h y o x, PMF.tsum_map_mul]
    exact ENNReal.tsum_le_tsum fun a => mul_le_mul_right (le_iSup_of_le _ le_rfl) _

/-! ## Oracles that see their queries and answers only -/

/-- Fair bits, and an oracle that draws its answer and its next state from `step m x` in the state `m`. -/
@[expose] noncomputable def logKernel (step : ω → ∀ x : I, PMF (Option (O x) × ω)) :
    ∀ p : (Ask I O).Query × ω, PMF ((Ask I O).Answer p.1 × ω)
  | (.inl n, m) => (PMF.uniformOfFintype (Fin n → Bool)).map (·, m)
  | (.inr x, m) => step m x

@[inherit_doc logKernel]
noncomputable abbrev logFn (step : ω → ∀ x : I, PMF (Option (O x) × ω)) : FnT (Ask I O) ω := .ofKernel (logKernel step)

omit [∀ x, Enc (O x)] in
theorem logFn_inl (step : ω → ∀ x : I, PMF (Option (O x) × ω)) (n f m) :
    logFn step (.inl n) f m = ∑' a, PMF.uniformOfFintype (Fin n → Bool) a * f a m := PMF.tsum_map_mul ..

/-- In every state the answers are those of a member of `𝒮`, read up to `bd`. -/
@[expose] def StepsIn (bd : I → ℕ) (𝒮 : Set (RandomFunction I O)) (step : ω → ∀ x : I, PMF (Option (O x) × ω)) : Prop :=
  ∀ m, ∃ 𝒪 ∈ 𝒮, ∀ x, (step m x).map (·.1) = 𝒪.clip bd x

theorem StepsIn.good {𝒮 : Set (RandomFunction I O)} {step : ω → ∀ x : I, PMF (Option (O x) × ω)}
    (h : StepsIn bd 𝒮 step) :
    (logFn step).Good (askAns bd) := by
  refine good_ofKernel ?_
  rintro (n | x) m z hz
  · trivial
  · obtain ⟨𝒪, -, law⟩ := h m
    exact askAns_of_clip 𝒪 (law x ▸ (PMF.mem_support_map_iff ..).2 ⟨z, hz, rfl⟩)

/-- The law `μ` is possible for the output of `t` with such an oracle. -/
@[expose] def BelowLog (t : Alg (Ask I O) α) (bd : I → ℕ) (𝒮 : Set (RandomFunction I O)) (μ : PMF α) : Prop :=
  ∃ (ω : Type) (step : ω → ∀ x : I, PMF (Option (O x) × ω)) (m : ω), StepsIn bd 𝒮 step ∧ ∀ f : α → ℝ≥0∞,
    ∑' a, μ a * f a ≤ t.wp (logFn step) 0 (fun a _ => f a) m

/-- Expectations, for the calls on words. -/
theorem wp_inWords_log [Enc I] [∀ x, Dec (O x)] {W : ℕ} {κ : AnswerLaw W} {𝒮 : Set (RandomFunction I O)}
    {step : List (BitVec W × BitVec W) → ∀ x : I, PMF (Option (O x) × List (BitVec W × BitVec W))}
    (hs : StepsIn bd 𝒮 step) (h : ∀ y, t.Asked (askAns bd) (.inr y) → ∀ x : Crypto.Transcript (oracleAndCoin W),
      step x.base.log y = (κ x (Common.word W (enc y).prefixCode)).map fun a =>
        (readUp (bd y) (bitList a), (Common.word W (enc y).prefixCode, a) :: x.base.log))
    (f : α → ℝ≥0∞) (x) : (t.subst (inWords bd)).wp (Machine.bitFn κ) 0 (fun a _ => f a) x ≤
      t.wp (logFn step) 0 (fun a _ => f a) x.base.log := by
  rw [wp_subst]
  refine wp_le_map (τ := 0) (τ' := 0) (φ := fun X (x : Crypto.Transcript (oracleAndCoin W)) => X x.base.log)
    (g := fun a _ => f a) hs.good (fun _ _ le _ => le _) (fun _ => le_rfl) ?_ (fun _ _ => le_rfl) x
  rintro (n | y) o f F le x
  · exact (wp_flips_le (·.base.log = x.base.log) (fun _ _ e => e) (fun a y e => e ▸ le a trivial y) rfl).trans_eq
      (logFn_inl ..).symm
  · change _ ≤ ∑' z, step x.base.log y z * F z.1 z.2
    rw [h y o x, PMF.tsum_map_mul]
    exact ENNReal.tsum_le_tsum fun a => mul_le_mul_right (le _ leafCount_le_of_readUp _) _

/-- The oracle `F`, whose state is the list of the earlier queries and answers. -/
@[expose] noncomputable def recalled (F : List (Σ x, O x) → ∀ x, PMF (O x)) (l : List (Σ x, O x)) (x : I) :
    PMF (Option (O x) × List (Σ x, O x)) := (F l x).map fun y => (some y, ⟨x, y⟩ :: l)

/-- Expectations, for the calls on words to an oracle that recalls its queries and answers. -/
theorem wp_inWords_recalled [Enc I] [∀ x, Dec (O x)] {W : ℕ} {κ : AnswerLaw W} {F : List (Σ x, O x) → ∀ x, PMF (O x)}
    (hκ : Recalls κ F) (short : ∀ x (y : O x), leafCount y ≤ bd x)
    (wide : ∀ y, t.Asked (askAns bd) (.inr y) → 2 * leafCount y ≤ W ∧ 2 * bd y ≤ W) (f : α → ℝ≥0∞) :
    (t.subst (inWords bd)).wp (Machine.bitFn κ) 0 (fun a _ => f a) [] ≤
      t.wp (logFn (recalled F)) 0 (fun a _ => f a) [] := by
  let R (x : Crypto.Transcript (oracleAndCoin W)) (l : List (Σ x, O x)) : Prop :=
    List.Forall₂ (fun e p => IsQuery e.1 p.1 ∧ Holds e.2 p.2) x.base.log l
  have good : (logFn (recalled F)).Good (askAns bd) := by
    refine good_ofKernel ?_
    rintro (n | x) l z hz
    · trivial
    · obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hz
      rintro _ ⟨rfl⟩
      exact short x y
  rw [wp_subst]
  let φ (X : List (Σ x, O x) → ℝ≥0∞) (x : Crypto.Transcript (oracleAndCoin W)) : ℝ≥0∞ := ⨅ (l) (_ : R x l), X l
  refine (wp_le_map (τ := 0) (τ' := 0) (φ := φ) (g := fun a _ => f a) good (fun _ _ le _ => iInf₂_mono fun l _ => le l)
    (fun _ _ => by simp [Payoff.zero_add]) ?_ (fun _ _ _ => le_iInf₂ fun _ _ => le_rfl) []).trans (iInf₂_le [] .nil)
  rintro (n | y) o g G le x <;> refine le_iInf₂ fun l related => ?_
  · rw [logFn_inl]
    exact wp_flips_le (R · l) (fun _ _ e => e) (fun a z e => (le a trivial z).trans (iInf₂_le l e)) related
  · obtain ⟨fits, read⟩ := wide y o
    have law : (κ x (Common.word W (enc y).prefixCode)).map (fun a => readUp (bd y) (bitList a)) =
        (F l y).map some := by
      have answers z hz := (hκ x l related _ y (isQuery_word fits) z hz).trans
        ((F l y).map_apply_of_injective (Option.some_injective _) z).symm
      rw [map_readUp_eq read answers, PMF.map_comp]
      exact congrArg (PMF.map · _) (funext fun z => by simp [clip, short])
    let next (o : Option (O y)) : ℝ≥0∞ := o.elim ⊤ fun z => G (some z) (⟨y, z⟩ :: l)
    calc _ ≤ ∑' a, κ x (Common.word W (enc y).prefixCode) a * next (readUp (bd y) (bitList a)) := by
          refine ENNReal.tsum_le_tsum fun a => mul_le_mul_right ?_ _
          cases e : (readUp (bd y) (bitList a) : Option (O y)) with
          | none => exact le_top
          | some z =>
            have held : Holds a z := by simpa [Holds, bitsOf_eq, bitList] using (readUp_eq_some.1 e).1
            refine (le _ (fun _ _ => short ..) _).trans ((iInf₂_le (⟨y, z⟩ :: l) ?_).trans_eq (congrArg (G · _) e))
            exact List.Forall₂.cons ⟨isQuery_word fits, held⟩ related
      _ = ∑' z, recalled F l y z * G z.1 z.2 := by
          rw [← PMF.tsum_map_mul, law, recalled, PMF.tsum_map_mul, PMF.tsum_map_mul]
          rfl

end Common

end QL
