/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Run.Party.Texts.AsText
public import QL.Close.Words.Classical

/-! # Efficient parties with one oracle, and efficient samplers, as programs of the trusted machine -/

public section

namespace QL

open Cryptography Common

namespace Cryptography

variable {I α γ : Type} {O : I → Type} [∀ x, Enc (O x)]

/-- The answers of the oracles of `L`, read up to `bd`. -/
@[expose]
def clipped (bd : I → ℕ) (L : OracleClass I O) : AllowedAnswers (askSig I O) :=
  fun x o => ∃ μ ∈ L x, ∃ o' ∈ μ.support, o = clip (bd x) o'

variable {bd : I → ℕ} {L : OracleClass I O} {𝒪 : RandomFunction I O}

theorem clipped.short {x o} (h : clipped bd L x o) : shortAns bd x o := by
  obtain ⟨-, -, o, -, rfl⟩ := h
  exact fun y hy => by simpa using (Option.mem_filter_iff.1 hy).2

theorem clipped_spec {x o} : clipped bd 𝒪.spec x o ↔ o ∈ (𝒪.clip bd x).support := by
  simp [clipped, RandomFunction.spec, RandomFunction.clip, eq_comm]

/-- An oracle whose answers are short is read whole. -/
theorem clip_eq (h : ∀ x, ∀ o ∈ (𝒪 x).support, shortAns bd x o) : 𝒪.clip bd = 𝒪 := funext fun x => by
  classical
  have e o (ho : 𝒪 x o ≠ 0) : clip (bd x) o = o := by
    cases o with
    | none => rfl
    | some y => simp [clip, h x _ ho y rfl]
  ext o
  rw [RandomFunction.clip, PMF.map_apply, tsum_eq_single o fun o' ne => ?_]
  · by_cases ho : 𝒪 x o = 0 <;> simp [ho, e]
  · by_cases ho : 𝒪 x o' = 0 <;> simp [ho, e, ne.symm]

theorem ans_le : ∀ q a, (askLaws bd L).ans q a → AllowedAnswers.add (S := coinSig) ⊤ (clipped bd L) q a
  | .inl _, _, _ => trivial
  | .inr _, _, ⟨_, ⟨μ, hμ, e⟩, h⟩ => by
    obtain ⟨o, ho, clipped⟩ := (PMF.mem_support_map_iff ..).1 (e ▸ h :)
    exact ⟨μ, hμ, o, ho, clipped.symm⟩

theorem laws_spec : askLaws bd 𝒪.spec = Laws.fair.add (.one (S := askSig I O) (𝒪.clip bd)) := by
  funext q
  cases q
  exacts [rfl, Set.image_singleton]

/-- The text `s` with coins and one oracle carries out the party `t` within `ε`, for all oracles read up to `bd`. -/
structure Enacts (bd : I → ℕ) (ε : ℝ) (s : Alg (Ask I O) α) (t : Process (askSig I O) α) : Prop where
  asked : ∀ L x, s.Asked (askLaws bd L).ans (.inr x) → t.Asked (clipped bd L) x
  costs : ∀ L (p : I → ℕ) (n : ℕ), t.CostsOn (clipped bd L) p n →
    s.wp ((Laws.on (askLaws bd L).ans).fn (Sum.elim 0 fun y => p y)) 0 0 ≤ n
  out : ∀ L μ, Alg.Below s (askLaws bd L) μ → ∀ a ∈ μ.support, t.CanReturn (clipped bd L) a
  law : ∀ (𝒪 : RandomFunction I O) μ, Alg.Below s (askLaws bd 𝒪.spec) μ → μ.totalVariation (t.call (𝒪.clip bd)) ≤ ε

variable [Enc α] [Enc γ] [Enc I]

/-- The program `P`, told `u` and given `x`, carries out the party `t` within `ε`, for all oracles read up to `bd`. -/
structure Performs (P : PolyOracleProgram) (u : ℕ) (x : α) (bd : I → ℕ) (ε : ℝ) (t : Process (askSig I O) (Option γ)) :
    Prop where
  runs : ∀ (𝒪 : RandomFunction I O) (ok : I → Prop) (Q : ℕ∞), (∀ y, t.Asked (clipped bd 𝒪.spec) y → ok y) →
    (∀ n : ℕ, Q = n → t.CallsOn (clipped bd 𝒪.spec) n) → ∀ Φ : PMF (Option γ) → Prop,
    (∀ μ, μ.support ⊆ (t.call (𝒪.clip bd)).support → μ.totalVariation (t.call (𝒪.clip bd)) ≤ ε → Φ μ) →
      P.Runs u x 𝒪.spec ok Q Φ
  sure : ∀ (L : OracleClass I O) [L.Total] (ok : I → Prop) (Q : ℕ∞), (∀ y, t.Asked (clipped bd L) y → ok y) →
    (∀ n : ℕ, Q = n → t.CallsOn (clipped bd L) n) → ∀ Φ : PMF (Option γ) → Prop,
    (∀ μ, (∀ a ∈ μ.support, t.CanReturn (clipped bd L) a) → Φ μ) → P.Runs u x L ok Q Φ
  spends : ∀ (L : OracleClass I O) (p : I → ℕ) (Q : ℕ), t.CostsOn (clipped bd L) p Q → P.Spends u x L p Q

theorem Enacts.performs {P u} {x : α} {ε} {s : Alg (Ask I O) (Option γ)} {t} (h : Enacts bd ε s t)
    (H : Common.Carries P u x bd s) : Performs P u x bd ε t := by
  have runs (L : OracleClass I O) [L.Total] (ok : I → Prop) (Q : ℕ∞) (hok : ∀ y, t.Asked (clipped bd L) y → ok y)
      (hQ : ∀ n : ℕ, Q = n → t.CallsOn (clipped bd L) n) (Φ : PMF (Option γ) → Prop)
      (hΦ : ∀ μ, Alg.Below s (askLaws bd L) μ → Φ μ) : P.Runs u x L ok Q Φ := by
    refine H.runs L ok Q Φ (fun | .inl _, _ => trivial | .inr y, o => hok y (h.asked L y o)) ?_ hΦ
    cases Q with
    | top => exact le_top
    | coe n => simpa [queryPrice, Pi.one_def] using h.costs L _ n (hQ n rfl)
  refine ⟨fun 𝒪 ok Q hok hQ Φ hΦ => runs _ ok Q hok hQ Φ fun μ below => hΦ μ (fun a ha => ?_) (h.law 𝒪 μ below),
    fun L _ ok Q hok hQ Φ hΦ => runs L ok Q hok hQ Φ fun μ below => hΦ μ (h.out L μ below),
    fun L p Q costs => H.spends L p Q (h.costs L p Q costs)⟩
  exact Process.mem_support_call.2 ((h.out _ μ below a ha).mono fun _ _ => clipped_spec.1)

end Cryptography

section
variable {Γ : Ctx} {I β : Γ.ι → Type} {O : ∀ i, I i → Type} [∀ i, Enc (I i)] [∀ i x, Enc (O i x)] [∀ i x, Dec (O i x)]
  [∀ i, Enc (β i)] {bd : ∀ i, I i → ℕ}

theorem dec_mono {P P' : ∀ i, I i → Prop} (h : Poly ((Γ.ext I P).ext (fun _ => BinaryTree) fun _ _ => True)
      fun p => (dec p.2.1 : O p.1.1 p.1.2.1)) (e : ∀ i x, P' i x → P i x) :
    Poly ((Γ.ext I P').ext (fun _ => BinaryTree) fun _ _ => True) fun p => (dec p.2.1 : O p.1.1 p.1.2.1) :=
  h.le ((Ctx.Le.refl.ext.ext.cut Poly.var.weaken fun p => e _ _ p.1.2.2).cut .var fun _ => trivial)

omit [∀ i, Enc (I i)] [∀ i x, Dec (O i x)] [∀ i, Enc (β i)] in
theorem small_shortAns {y : ∀ i, I i} (bound : PBd Γ fun i => bd i (y i)) :
    Small Γ (fun i => Option (O i (y i))) fun i => shortAns (bd i) (y i) := by
  refine .of_le ((PBd.const 2).add bound) ?_
  rintro p (_ | y) short
  exacts [le_self_add, add_le_add_right (short y rfl) 2]

omit [∀ i x, Dec (O i x)] [∀ i, Enc (β i)] in
theorem small_short {P : ∀ i, I i → Prop} (bound : PolyU (Γ.ext I P) fun p => bd p.1 p.2.1) :
    Small (Γ.query (fun i => askSig (I i) (O i)) P) (fun p => Option (O p.1 p.2.1)) fun p =>
      shortAns (bd p.1) p.2.1 :=
  small_shortAns (O := fun p : (Γ.ext I P).ι => O p.1) (bd := fun p => bd p.1) bound.bd

/-- An efficient text that carries out a party with one oracle is `Fast`. -/
theorem Brisk.fast_of_carries {t : ∀ i, Process (askSig (I i) (O i)) (β i)} {s : ∀ i, Alg (Ask (I i) (O i)) (β i)}
    {ε : Γ.ι → ℝ} (hs : Brisk Γ (fun i => askAns (bd i)) s)
    (carries : ∀ i ans, (∀ q a, ans q a → shortAns (bd i) q a) → Carries ans (ε i) (s i) (t i))
    (bound : PolyU (Γ.ext I fun i x => (t i).Asked (shortAns (bd i)) x) fun p => bd p.1 p.2.1)
    (dec : Poly ((Γ.ext I fun i x => (t i).Asked (shortAns (bd i)) x).ext (fun _ => BinaryTree) fun _ _ => True)
      fun p => (dec p.2.1 : O p.1.1 p.1.2.1)) : Fast Γ bd s ∧ ∀ i, Enacts (bd i) (ε i) (s i) (t i) := by
  have asked i x : (s i).Asked (askAns (bd i)) (.inr x) → (t i).Asked (shortAns (bd i)) x :=
    (carries i _ fun _ _ => id).asked x
  refine ⟨⟨hs, bound.le (.extMono asked), dec_mono dec asked⟩, fun i => ?_⟩
  have H L := carries i (clipped (bd i) L) fun _ _ => clipped.short
  refine ⟨fun L x o => (H L).asked x (o.mono ans_le), fun L p n costs => ?_,
    fun L μ below a ha => (H L).out a ((below.out ha).mono ans_le), fun 𝒪 μ below => ?_⟩
  · exact le_trans (Alg.wp_mono_laws (fun q μ hμ a ha => ans_le q a (hμ a ha)) le_rfl le_rfl) ((H L).costs p n costs)
  · obtain ⟨ν, hν, close⟩ := (H 𝒪.spec).dist (𝒪.clip (bd i)) fun _ _ _ => clipped_spec.2
    rw [laws_spec] at below
    exact below.eq_of_dist hν ▸ close

end

variable {ι : Type} {u : ι → ℕ} {α γ : ι → Type} [∀ i, Enc (α i)] [∀ i, Enc (γ i)] [∀ i, Enc.Injective (γ i)]
  {x : ∀ i, α i} {ex : ι → Bool} {L : ι → ℕ}
/-- Closing for a sampler; `none` is «no output». -/
theorem Eff.exists_returns {K : ∀ i, PMF (Option (γ i))} (h : Eff (told u x) ex K) (hL : PolyU (told u x) L) :
    ∃ᵈ s : Made, ∀ i (Φ : PMF (Option (γ i)) → Prop),
      (∀ μ, μ.support ⊆ (K i).support → μ.totalVariation (K i) ≤ err (ex i) (L i) → Φ μ) →
        s.oalg.Returns (u i) (x i) Φ :=
  have ⟨_, _, ht, H⟩ := h.exists_text hL
  have ⟨_, hE, events⟩ := ht.events
  (Common.exists_returns ht.feas hE events).imp fun _ returns i Φ hΦ => returns i Φ fun μ below =>
    have ⟨dist, support, close⟩ := H i
    hΦ μ (fun a ha => support a ((below.out ha).mono fun _ _ _ => trivial)) (below.eq_of_dist dist ▸ close)

end QL
