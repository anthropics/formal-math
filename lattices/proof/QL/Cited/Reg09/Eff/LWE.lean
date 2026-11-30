/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Cited.Reg09.Classical.Routines
public import QL.Cited.Reg09.Classical.Verify
import QL.Algo.Draw.Laws
import QL.Run.Party.Texts.Lines
import QL.Data.Real.Fun
public import QL.Crypto.Game

/-! # Reg09: the algorithms of Lemmas 3.6 and 3.7 are efficient -/

public section

namespace QL

open Common Cryptography Process Reg09

variable {Γ : Ctx} {S : Γ.ι → Interface} [∀ i, InterfaceCode (S i)] {β J V V' : Γ.ι → Type} [∀ i, Enc (β i)]
  {ex : Γ.ι → Bool} {ans : ∀ i, AllowedAnswers (S i)} {n m q p P κ k : Γ.ι → ℕ} {a : Γ.ι → ℚ}

/-- A rounded Gaussian whose width `2^p √γ` may be zero. -/
@[poly high] theorem Eff.floorLaw_sqrt {γ c : Γ.ι → ℚ} (hp : PolyU Γ p) (hγ : Poly Γ γ) (hc : Poly Γ c) :
    Eff Γ (fun _ => false) fun i => Common.floorLaw (2 ^ p i * √(γ i)) (c i) := by
  refine (ite (R := fun i => 0 < γ i) (K := fun i => Common.floorLaw (2 ^ p i * √(γ i)) (c i))
    (K' := fun i => .pure ⌊c i⌋)
    (by poly) (floorLaw (by poly) (by poly) (by poly) fun i => ?_) (by poly)).congr fun i => ?_
  · have : (0 : ℝ) < γ i.1 := mod_cast i.2
    positivity
  · split
    · rfl
    · rw [Real.sqrt_eq_zero'.2 (mod_cast not_lt.1 ‹_›), mul_zero, floorLaw_zero, Rat.floor_cast]

private theorem next_mem {J V : Type} [DecidableEq J] {x ξ : J → List V} [Zero V] (hx : ∀ j, x j ⊆ ξ j) (j : J) :
    ((x j).headD 0 = 0 ∨ ∃ j', (x j).headD 0 ∈ ξ j') ∧ ∀ j', Function.update x j (x j).tail j' ⊆ ξ j' := by
  refine ⟨?_, fun j' => ?_⟩
  · have := hx j
    generalize x j = l at *
    cases l
    exacts [.inl rfl, .inr ⟨j, this List.mem_cons_self⟩]
  · rcases eq_or_ne j' j with rfl | ne
    · simpa using List.Subset.trans (List.tail_subset _) (hx j')
    · simpa [ne] using hx j'

private theorem leafCount_update_tail_le {J V : Type} [DecidableEq J] [Enumeration J] [Enc J] [Enc V] (x : J → List V)
    (j : J) :
    leafCount (Function.update x j (x j).tail) ≤ leafCount x := by
  refine leafCount_fun_mono _ fun j' => ?_
  rcases eq_or_ne j' j with rfl | ne
  · simpa using leafCount_le_of_sublist (List.tail_sublist _)
  · simp [ne]

/-- The answers are the members of the lists, or zero. -/
theorem EffI.fed [∀ i, Enc (V i)] [Γ.Metered] [∀ i, Enc (J i)] [∀ i, Enc.Injective (J i)] [∀ i, Enumeration (J i)]
    [∀ i, DecidableEq (J i)]
    [∀ i, Zero (V i)] {t : ∀ i, Text (S i ⊞ functionInterface (J i) (V i)) (β i)} {ξ : ∀ i, J i → List (V i)}
    (hξ : Poly Γ ξ) (h0 : Poly Γ fun i => (0 : V i))
    (small : Small (Γ.query S fun _ _ => True) (fun p => (S p.1).Answer p.2.1) fun p => ans p.1 p.2.1)
    (h : EffT Γ ex
      (fun i => AllowedAnswers.add (S' := functionInterface (J i) (V i)) (ans i) fun _ v => v = 0 ∨ ∃ j, v ∈ ξ i j) t) :
    EffT Γ ex ans fun i => (t i).fed (ξ i) := by
  refine .bind (HandlingOn.served (ok := fun _ _ => True) (I := fun i ξ' => ∀ j, ξ' j ⊆ ξ i j) ⟨?_, _, .const 0, ?_⟩ h
    (fun _ _ _ => trivial) ?_ hξ fun _ _ => .refl _) (by poly)
  · split_query
    · exact .bind (.put (Poly.query.le Ctx.Le.refl.ext) small.weaken) (by poly)
    · have hj : Poly (Γ.query (fun i => functionInterface (J i) (V i)) fun _ _ => True) (β := fun p => J p.1) fun p =>
          p.2.1 := .var
      refine .ret ?_
      poly
  · rintro ⟨i, q | j, _⟩ x hx r hr
    · obtain ⟨a, -, rfl⟩ := out_bind.1 hr
      exact ⟨hx, le_rfl⟩
    · obtain rfl := hr
      exact ⟨(next_mem hx j).2, leafCount_update_tail_le x j⟩
  · rintro i (q | j) - a ⟨x, y, hx, hr⟩
    · obtain ⟨_, ha, ⟨⟩⟩ := out_bind.1 hr
      exact out_put.1 ha
    · cases hr
      exact (next_mem hx j).1

theorem EffI.transformed [∀ i, Enc (V i)] [Γ.Metered] [∀ i, Enc (V' i)] {line}
    {t : ∀ i, Text (S i ⊞ functionInterface Unit (V i)) (β i)} {f : ∀ i, V' i → PMF (V i)} {G : ∀ i, V' i → Prop}
    (small : Small (Γ.query S fun _ _ => True) (fun p => (S p.1).Answer p.2.1) fun p => ans p.1 p.2.1)
    (small' : Small Γ V' G) (hf : Eff (Γ.all V') (fun p => ex p.1) fun p => f p.1 p.2.1)
    (h : EffT Γ ex (fun i => AllowedAnswers.add (S' := functionInterface Unit (V i)) (ans i) ⊤) t) :
    EffT Γ ex (fun i => AllowedAnswers.add (S' := functionInterface Unit (V' i)) (ans i) fun _ => G i) fun i =>
      (t i).transformed line (f i) := by
  refine h.answered (fun _ _ => True) (fun _ _ _ => trivial) (fun i q _ a o => ?_) ?_
  · cases q
    exacts [out_put.1 o, trivial]
  · split_query
    · exact .put (Poly.sigEnc_inl Poly.query) small
    · exact .bind (by poly) (.sample (hf.le Ctx.Le.refl.ext.all))

namespace Reg09

derive_poly cosTurn given fixed k
derive_poly remainder

@[poly] theorem poly_pack {R T : Γ.ι → Type} [∀ i, Enc (R i)] [∀ i, Enc (T i)] [∀ i, Zero (R i)] [∀ i, Zero (T i)]
    {l : ∀ i, List ((Fin (n i) → R i) × T i)} (hn : PolyU Γ n) (hm : PolyU Γ m) (hR : Poly Γ fun i => (0 : R i))
    (hT : Poly Γ fun i => (0 : T i)) (hl : Poly Γ l) : Poly Γ fun i => pack (m i) (l i) := by
  have : Poly Γ fun i => (0 : (Fin (n i) → R i) × T i) := (Poly.pi_zero (.fin hn) hR).mk hT
  poly [pack]

theorem small_secret [∀ i, NeZero (q i)] (hn : PolyU Γ n) (hq : Poly Γ q) :
    Small Γ (fun i => Secret (n i) (q i)) fun _ _ => True :=
  ((Small.zmod hq).pi (.fin hn)).mono fun _ _ _ _ => trivial

theorem small_option {α : Γ.ι → Type} [∀ i, Enc (α i)] (h : Small Γ α fun _ _ => True) :
    Small Γ (fun i => Option (α i)) fun _ _ => True :=
  ((h.image (f := fun _ => some) Poly.var.some).or
    (.of_le Poly.none.leafCount (P := fun _ o => o = none) fun _ _ e => (congrArg leafCount e).le)).mono
    (by rintro i (_ | a) -; exacts [.inr rfl, .inl ⟨a, trivial, rfl⟩])

theorem small_sample [∀ i, NeZero (q i)] (hn : PolyU Γ n) (hq : Poly Γ q) (hP : PolyU Γ P) :
    Small Γ (fun i => Sample (n i) (q i) (P i)) fun _ _ => True :=
  ((small_secret hn hq).prod (Small.zmod (by poly))).mono fun _ _ _ => ⟨trivial, trivial⟩

derive_poly addNoise as Eff false

variable [∀ i, NeZero (q i)] (hn : PolyU Γ n) (hq : Poly Γ q)
include hn hq

/-- Reg09 Lemma 3.6, the running time. -/
theorem effT_verify {s : ∀ i, Secret (n i) (q i)} (hP : PolyU Γ P) (hk : PolyU Γ k) (hs : Poly Γ s) :
    EffT Γ (S := fun i => sampleSig (n i) (q i) (P i)) ex (fun _ => ⊤) fun i => verifyText (k i) (s i) :=
  .bind (.times hk (.put Poly.unit (small_sample hn hq hP))) (by poly)

theorem effT_fresh (hP : PolyU Γ P) :
    EffT Γ (S := fun i => lweSig (n i) (m i) (q i) (p i) ⊞ sampleSig (n i) (q i) (P i)) (fun _ => false)
      (fun _ => ⊤) fun i => put (S := lweSig (n i) (m i) (q i) (p i) ⊞ sampleSig (n i) (q i) (P i)) (.inr ()) :=
  .put ((PolyT.const _).cons Poly.unit) (small_sample hn hq hP)

variable [Γ.Metered]

theorem effT_checked (line) {l : ∀ i, List (Sample (n i) (q i) (p i))} (hm : PolyU Γ m) (hp : PolyU Γ p)
    (hP : PolyU Γ P) (hk : PolyU Γ k) (hl : Poly Γ l) :
    EffT Γ (S := fun i => lweSig (n i) (m i) (q i) (p i) ⊞ sampleSig (n i) (q i) (P i)) (fun _ => false) (fun _ => ⊤)
      fun i => checkedText line (k i) (l i) := by
  have check : EffT (Γ.all fun i => Secret (n i) (q i))
      (S := fun i => lweSig (n i.1) (m i.1) (q i.1) (p i.1) ⊞ sampleSig (n i.1) (q i.1) (P i.1)) (fun _ => false)
      (fun _ => ⊤) fun i => (verifyText (k i.1) i.2.1).answered fun u =>
        put (S := lweSig (n i.1) (m i.1) (q i.1) (p i.1) ⊞ sampleSig (n i.1) (q i.1) (P i.1)) (.inr u) :=
    .answered (fun _ _ => True) (effT_verify hn.weaken hq.weaken hP.weaken hk.weaken .var) (fun _ _ _ => trivial)
      (fun _ _ _ _ _ => trivial) (effT_fresh hn hq hP).weaken⁺
  refine .bind (α := fun i => Option (Secret (n i) (q i))) (.put ((PolyT.const _).cons
    (poly_pack hn hm hq.zmod_zero (by poly) hl)) (small_option (small_secret hn hq))) ?_
  poly

private theorem effT_attempt (hm : PolyU Γ m) (hp : PolyU Γ p) (hP : PolyU Γ P) (hk : PolyU Γ k) (ha : Poly Γ a) :
    EffT Γ (S := fun i => lweSig (n i) (m i) (q i) (p i) ⊞ sampleSig (n i) (q i) (P i)) (fun _ => false) (fun _ => ⊤)
      fun i => attemptText (k i) (a i) :=
  .bind (.times hm (.bind (effT_fresh hn hq hP) (by poly)))
    (effT_checked hn.weaken hq.weaken _ hm.weaken hp.weaken hP.weaken hk.weaken .var)

/-- Reg09 Lemma 3.7, the running time. -/
theorem effT_anyRate (hm : PolyU Γ m) (hp : PolyU Γ p) (hP : PolyU Γ P) (hk : PolyU Γ k) (hκ : PolyU Γ κ)
    (ha : Poly Γ a) :
    EffT Γ (S := fun i => lweSig (n i) (m i) (q i) (p i) ⊞ sampleSig (n i) (q i) (P i)) (fun _ => false) (fun _ => ⊤)
      fun i => anyRateText (k i) (κ i) (a i) := by
  have hg : PolyU Γ fun i => grid (m i) := (hm.un_add (.const (UnaryNumber.mk 12))).un_pow 2
  have attempt := effT_attempt (Γ := Γ.all fun _ => ℚ) hn.weaken hq.weaken hm.weaken hp.weaken hP.weaken hk.weaken .var
  refine .iter (by poly [rateCalls]) .none (by poly) ((small_option (small_secret hn hq)).mono fun _ _ _ => trivial)

end Reg09

end QL
