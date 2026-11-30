/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Crypto.Lang.Compile.Slots
public import Crypto.Lang.Sound.Access
import CryptoMeta.IndexBound

/-! # The registers of arguments, before a call and along a loop -/

namespace Crypto.Lang

open Asm
open Prog (Store)

variable {S S' : Set Cell} {C D D' : Store} {E : Env} {nd na td ta d t e n T K : ℕ} {N : ℕ × ℕ} {V : Store → Prop}
  {s : Slot} {l : List Slot} {f : Bool → ℕ}

public theorem getElem?_mapSlots {β : Type} (g : ℕ → ℕ → Slot → β) (i : ℕ) :
    (mapSlots g d t l)[i]? = l[i]?.map (g (d + i) (t + i)) := by
  induction l generalizing d t i with
  | nil => rfl
  | cons s l ih => cases i <;> simp [mapSlots, ih, Nat.add_assoc, Nat.add_comm 1]

/-- `P` holds of each slot with its registers. -/
@[expose] public def AllSlots (P : ℕ → ℕ → Slot → Prop) (d t : ℕ) (l : List Slot) : Prop :=
  ∀ i s, l[i]? = some s → P (d + i) (t + i) s

/-- The registers of `m` slots. -/
@[expose] public def slotRegs (d t m : ℕ) : Set Cell := temps d t \ temps (d + m) (t + m)

namespace Slot

/-- The slot can be evaluated at `C` for `n` rounds, its stride at any store in `V`; the addends are at most `N.1`
before the first round and `N.2` in each round. -/
@[expose] public def Valid (S : Set Cell) (nd na T : ℕ) (N : ℕ × ℕ) (C : Store) (n : ℕ) (V : Store → Prop) : Slot → Prop
  | fixed a => a.Valid S nd na T N.1 C 0 T
  | walk _ _ a z len => (∃ b, a.loc = .mem b) ∧ (∃ K K', K + K' ≤ N.1 ∧ a.Valid S nd na T K C (n * z.eval C) T ∧
      Evaluates len nd na T K' true C (n * z.eval C)) ∧ ∀ D, V D → Evaluates z nd na T N.2 true D (z.eval C)
  | count _ c => Evaluates c nd na T N.1 false C n ∧ n < 2 ^ wordBits

/-- In `D` the slot's register is at position `f up`, addresses being those computed at `C`. -/
@[expose] public def At (C : Store) (f : Bool → ℕ) (D : Store) (d t : ℕ) : Slot → Prop
  | fixed a => ∀ j, (a.bind t 0 0).2.site D j = a.site C j
  | walk _ up a z _ => D.aregs t = a.addr.eval C + f up * z.eval C
  | count up _ => (D.regs d).toNat = f up

public theorem bind_stable {a : Access} (h : a.loc.Stable S) (ht : (.addr, t) ∉ S) : (a.bind t td ta).2.Stable S := by
  obtain ⟨-, -, e | ⟨_, _, _, e⟩⟩ | ⟨_, _, e⟩ := a.bind_cases t td ta <;> rw [e]
  · exact h
  · exact nofun
  · rintro _ ⟨⟩; exact ht

public theorem At.congr (h : s.At C f D d t) (hs : s.Valid S nd na T N C n V) (hS : S' ⊆ S) (hd : (.data, d) ∉ S')
    (ht : (.addr, t) ∉ S') (hD : Agree S' D D') : s.At C f D' d t := by
  cases s with
  | fixed a => exact fun j => ((bind_stable (hs.stable.mono hS) ht).site hD j).trans (h j)
  | walk => exact (hD.aregs t ht).trans h
  | count => exact (congrArg _ (hD.regs d hd)).trans h

/-- The position before round `i`. -/
public abbrev between (n i : ℕ) : Bool → ℕ := fun up => if up then i else n - i

/-- The position during round `i`. -/
public abbrev during (n i : ℕ) : Bool → ℕ := fun up => if up then i else n - (i + 1)

/-- Binding an access at a store that differs from `C` in temporaries. -/
public theorem exec_bind {a : Access} {m hi : ℕ} (h : a.Valid S nd na T K C m hi) (hD : Agree (temps nd na) C D)
    (hd : nd ≤ td) (ht : na ≤ t) (ht' : t < ta) :
    ∃ D', Exec (a.bind t td ta).1 (insert (.addr, t) (temps td ta)) T D D' K ∧
      ∀ j, (a.bind t td ta).2.site D' j = a.site C j := by
  obtain ⟨e, sites, -⟩ | ⟨b, hb, e⟩ := a.bind_cases t td ta <;> rw [e]
  · exact ⟨D, .nil, fun j => (sites D j).trans ((h.congr hD).2 j)⟩
  · obtain ⟨D', x, val⟩ := (((h.addr hb).congr hD).mono hd).exec_toA ht ht'
    obtain ⟨_, _⟩ := a; subst hb
    exact ⟨D', x, fun j => by simp [Loc.site, Access.site, val]⟩

variable (hs : s.Valid S nd na T N C n V) (hd : nd ≤ d) (hd' : d < td) (ht : na ≤ t) (ht' : t < ta)
include hs hd hd' ht ht'

theorem exec_setup (hD : Agree (temps nd na) C D) :
    ∃ D', Exec (s.setup d t td ta) (insert (.data, d) (insert (.addr, t) (temps td ta))) T D D' N.1 ∧
      s.At C (between n 0) D' d t := by
  cases s with
  | fixed a =>
    obtain ⟨D', x, sites⟩ := exec_bind hs hD (hd.trans hd'.le) ht ht'
    exact ⟨D', x.enlarge (Set.subset_insert ..), fun j => a.bind_snd t td ta ▸ sites j⟩
  | walk _ up a z len =>
    obtain ⟨⟨b, hb⟩, ⟨_, _, le, ha, hl⟩, -⟩ := hs
    have : Evaluates (if up then a else a.shift len).addr nd na T N.1 false C
        (a.addr.eval C + between n 0 up * z.eval C) := by
      cases up
      · exact (((ha.shift (n' := 0) (fun _ _ => hl) le_rfl).mono le).addr hb).cast
          (by simp [Access.shift, hl.eval, (ha.addr hb).eval, Nat.add_assoc])
      · exact ((ha.mono (le_of_add_le_left le)).addr hb).cast (by simp [(ha.addr hb).eval])
    obtain ⟨D', x, val⟩ := ((this.congr hD).mono (hd.trans hd'.le)).exec_toA ht ht'
    exact ⟨D', x.enlarge (Set.subset_insert ..), val⟩
  | count up c =>
    have : Evaluates (if up then .lit 0 else c) nd na T N.1 false C (between n 0 up) := by
      cases up
      exacts [hs.1, .zero]
    obtain ⟨D', x, val⟩ := ((this.congr hD).mono (hd.trans hd'.le) (ht.trans ht'.le)).exec_toD hd'
    exact ⟨D', x.enlarge (Set.insert_subset_insert (Set.subset_insert ..)),
      (congrArg BitVec.toNat val).trans (Nat.mod_eq_of_lt (by have := hs.2; unfold between; split <;> index_bound))⟩

public theorem exec_before {i : ℕ} (hi : i < n) (hV : V D) (h : s.At C (between n i) D d t) :
    ∃ D', Exec (s.before d t td ta) (insert (.data, d) (insert (.addr, t) (temps td ta))) T D D' N.2 ∧
      s.At C (during n i) D' d t := by
  rcases s with _ | ⟨_, _ | _, a, z, len⟩ | ⟨_ | _, c⟩ <;> try exact ⟨D, .nil, h⟩
  · obtain ⟨⟨b, hb⟩, ⟨_, _, -, ha, -⟩, hz⟩ := hs
    simp only [At, between, during, Bool.false_eq_true, ite_false, (ha.addr hb).eval] at h ⊢
    obtain ⟨D', x, val⟩ := ((hz D hV).mono (hd.trans hd'.le) le_rfl).exec_subFrom ht ht'
    refine ⟨D', x.enlarge (Set.subset_insert ..), ?_⟩
    rw [val, h, show n - i = n - (i + 1) + 1 by index_bound, Nat.add_mul]; index_bound
  · refine ⟨_, .atom (.inl rfl) le_rfl, ?_⟩
    have := hs.2
    simp only [At, between, during, Bool.false_eq_true, ite_false, wordBits] at h this ⊢
    simp [Op.eval, BitVec.toNat_sub, h]; index_bound

public theorem exec_after {i : ℕ} (hi : i < n) (hV : V D) (h : s.At C (during n i) D d t) :
    ∃ D', Exec (s.after d t td ta) (insert (.data, d) (insert (.addr, t) (temps td ta))) T D D' N.2 ∧
      s.At C (between n (i + 1)) D' d t := by
  rcases s with _ | ⟨_, _ | _, a, z, len⟩ | ⟨_ | _, c⟩ <;> try exact ⟨D, .nil, h⟩
  · obtain ⟨⟨b, hb⟩, ⟨_, _, -, ha, -⟩, hz⟩ := hs
    simp only [At, between, during, ite_true, (ha.addr hb).eval, Nat.succ_mul] at h ⊢
    obtain ⟨D', x, val⟩ := ((hz D hV).mono (hd.trans hd'.le)).exec_addTo ht ht'
    exact ⟨D', x.enlarge (Set.subset_insert ..), by rw [val, h, Nat.add_assoc]⟩
  · refine ⟨_, .atom (.inl rfl) le_rfl, ?_⟩
    have := hs.2
    simp only [At, between, during, ite_true, wordBits] at h this ⊢
    simp [Op.eval, BitVec.toNat_add, h]; index_bound

omit hd' ht ht' hd in
theorem exec_exit {x : Block × Test} (hx : s.exit d t td ta e = some x) (hD : Agree (temps nd na) C D) (hd : nd ≤ td)
    (he : na ≤ e) (he' : e < ta) : ∃ D', Exec x.1 (insert (.addr, e) (temps td ta)) T D D' N.1 ∧
      ∀ F, Agree (S \ {(.addr, e)}) D' F → (x.2 = .zero d ∨ ∃ b, x.2 = .eq (.reg t) b ∧ b.eval F.aregs ≤ T) ∧
        ∀ i ≤ n, s.At C (between n i) F d t → (x.2.Holds F ↔ i = n) := by
  unfold exit at hx
  split at hx <;> cases hx
  · rename_i up a k len
    obtain ⟨⟨b, hb⟩, ⟨_, _, hN, ha, hl⟩, -⟩ := hs
    have le := (ha.off b hb).2
    have ha' : (if up then a.shift len else a).Valid S nd na T N.1 C 0 T := by
      cases up
      exacts [ha.mono (le_of_add_le_left hN) (Nat.zero_le _), (ha.shift (fun _ _ => hl) le_rfl).mono hN]
    obtain ⟨D', x, sites⟩ := exec_bind ha' hD hd he he'
    refine ⟨D', x, fun F hF => ?_⟩
    have stop := ((bind_stable (td := td) (ta := ta) (ha'.stable.mono Set.sdiff_subset) (by simp)).site hF 0).trans
      (sites 0)
    have : ((if up then a.shift len else a).bind e td ta).2.base.eval F.aregs =
        a.addr.eval C + between n n up * (k + 1) := by
      obtain ⟨_, _⟩ := a; subst hb
      cases up <;> exact (Loc.base_of_site stop).trans
        (by simp [Access.addr, Loc.base, hl.eval, Arith.eval, Nat.add_assoc])
    have b₂ := Nat.mul_le_mul_right (k + 1) (show between n n up ≤ n by unfold between; split <;> index_bound)
    simp only [Arith.eval, (ha.addr hb).eval, Nat.succ_eq_add_one] at this le
    refine ⟨.inr ⟨_, rfl, this.trans_le (by index_bound)⟩, fun i hi h => ?_⟩
    simp only [At, Arith.eval, (ha.addr hb).eval, Nat.succ_eq_add_one] at h
    rw [Test.Holds, this, Operand.eval, h, Nat.add_left_cancel_iff, Nat.mul_left_inj (Nat.succ_ne_zero k)]
    unfold between; split <;> index_bound
  · refine ⟨D, .nil, fun F _ => ⟨.inl rfl, fun i hi h => ?_⟩⟩
    simp only [At, between, Bool.false_eq_true, ite_false] at h
    rw [Test.Holds, BitVec.toNat_eq, h]; simp; index_bound

end Slot

/-- One piece of code for each slot, each taking its own registers from `P` to `P'`. -/
theorem exec_mapSlots {g : ℕ → ℕ → Slot → Block} {P P' : Store → ℕ → ℕ → Slot → Prop}
    (hV : ∀ D D', V D → Agree (temps nd na) D D' → V D')
    (congr : ∀ s ∈ l, ∀ S' ⊆ temps nd na, ∀ d t D D', (.data, d) ∉ S' → (.addr, t) ∉ S' → Agree S' D D' →
      (P D d t s → P D' d t s) ∧ (P' D d t s → P' D' d t s))
    (step : ∀ s ∈ l, ∀ d t D, nd ≤ d → d < td → na ≤ t → t < ta → V D → P D d t s →
      ∃ D', Exec (g d t s) (insert (.data, d) (insert (.addr, t) (temps td ta))) T D D' K ∧ P' D' d t s)
    (hd : nd ≤ d) (hd' : d + l.length ≤ td) (ht : na ≤ t) (ht' : t + l.length ≤ ta) (hD : V D)
    (h : AllSlots (P D) d t l) :
    ∃ D', Exec (mapSlots g d t l).flatten (slotRegs d t l.length ∪ temps td ta) T D D' K ∧ AllSlots (P' D') d t l := by
  induction l generalizing d t D with
  | nil => exact ⟨D, .nil, fun _ _ => nofun⟩
  | cons s l ih =>
    rw [List.length_cons] at hd' ht'
    obtain ⟨D₁, x₁, h₁⟩ := step s (.head _) d t D hd (by index_bound) ht (by omega) hD (h 0 s rfl)
    have sub₁ : insert (.data, d) (insert (.addr, t) (temps td ta)) ⊆ temps nd na := by
      rintro _ (rfl | rfl | h)
      exacts [hd, ht, temps_mono (by omega) (by omega) h]
    obtain ⟨D₂, x₂, h₂⟩ := ih (fun s hs => congr s (.tail _ hs)) (fun s hs => step s (.tail _ hs)) (d := d + 1)
      (t := t + 1) (by omega) (by omega) (by omega) (by omega) (hV _ _ hD (x₁.agree.mono sub₁)) fun i s' e => by
        have hi := (List.getElem?_eq_some_iff.1 e).1
        refine (congr s' (.tail _ (List.mem_of_getElem? e)) _ sub₁ _ _ _ _ ?_ ?_ x₁.agree).1
          (by simpa [Nat.add_assoc, Nat.add_comm 1] using h (i + 1) s' e) <;> simp <;> index_bound
    refine ⟨D₂, (x₁.enlarge ?_).append (x₂.enlarge (Set.union_subset_union_left _ ?_)), fun i s' e => ?_⟩
    · rintro _ (rfl | rfl | h)
      exacts [.inl (by simp [slotRegs]), .inl (by simp [slotRegs]), .inr h]
    · rintro ⟨_ | _ | _, _⟩ <;> simp [slotRegs] <;> index_bound
    · cases i with
      | zero =>
        cases e
        refine (congr s (.head _) _ ?_ _ _ _ _ ?_ ?_ x₂.agree).2 h₁
        · exact Set.union_subset (Set.sdiff_subset.trans (temps_mono (by omega) (by omega)))
            (temps_mono (by omega) (by omega))
        all_goals simp [slotRegs]; index_bound
      | succ i => simpa [Nat.add_assoc, Nat.add_comm 1] using h₂ i s' e

namespace Slots

variable {σ : Slots} (hσ : ∀ s ∈ σ.all, s.Valid S E.nd E.na T N C n V) (hS : temps E.nd E.na ⊆ S)
  (hV : ∀ D D', V D → Agree (temps E.nd E.na) D D' → V D')

public theorem block_subset : slotRegs E.nd E.na σ.all.length ∪ temps (σ.env E).nd (σ.env E).na ⊆
    temps E.nd E.na \ {(.addr, E.na + σ.all.length)} := by
  rintro ⟨_ | _ | _, _⟩ <;> simp [slotRegs, env] <;> index_bound

include hσ hS

/-- The code before a call or the first round. -/
public theorem exec_setup : ∃ D, Exec (σ.block E Slot.setup) (temps E.nd E.na) T C D N.1 ∧
    AllSlots (Slot.At C (Slot.between n 0) D) E.nd E.na σ.all :=
  have ⟨D, x, h⟩ := exec_mapSlots (V := Agree (temps E.nd E.na) C) (P := fun _ _ _ _ => True) (fun _ _ => .trans)
    (fun s hs _ h _ _ _ _ hd ht hD => ⟨id, fun h' => h'.congr (hσ s hs) (h.trans hS) hd ht hD⟩)
    (fun s hs _ _ _ hd hd' ht ht' hD _ => Slot.exec_setup (hσ s hs) hd hd' ht ht' hD) le_rfl le_rfl le_rfl
    (Nat.le_succ _) (.refl _ C) fun _ _ _ => trivial
  ⟨D, x.enlarge (block_subset.trans Set.sdiff_subset), h⟩

omit hS in
public theorem at_congr (h : AllSlots (Slot.At C f D) E.nd E.na σ.all) (hS' : S' ⊆ S)
    (out : Disjoint S' (slotRegs E.nd E.na σ.all.length)) (hD : Agree S' D D') :
    AllSlots (Slot.At C f D') E.nd E.na σ.all := fun i s e =>
  have hi := (List.getElem?_eq_some_iff.1 e).1
  (h i s e).congr (hσ s (List.mem_of_getElem? e)) hS'
    (fun hx => Set.disjoint_left.1 out hx (by simp [slotRegs, hi]))
    (fun hx => Set.disjoint_left.1 out hx (by simp [slotRegs, hi])) hD

/-- The code before the first round prepares the test for the end of the loop. -/
public theorem exec_start {x : Block × Test} (hx : σ.exit E = some x) :
    ∃ D j, Exec (σ.block E Slot.setup ++ x.1) (temps E.nd E.na) T C D N.1 ∧
      AllSlots (Slot.At C (Slot.between n 0) D) E.nd E.na σ.all ∧ ∀ F, Agree (S \ {(.addr, E.na + σ.all.length)}) D F →
        (x.2 = .zero (E.nd + j) ∨ ∃ b, x.2 = .eq (.reg (E.na + j)) b ∧ b.eval F.aregs ≤ T) ∧
        ∀ i ≤ n, AllSlots (Slot.At C (Slot.between n i) F) E.nd E.na σ.all →
          (x.2.Holds F ↔ i = n) := by
  obtain ⟨_, hmem, hx'⟩ := List.exists_of_findSome?_eq_some hx
  obtain ⟨j, hj⟩ := List.getElem?_of_mem hmem
  obtain ⟨s, hs, rfl⟩ := Option.map_eq_some_iff.1 (getElem?_mapSlots _ j ▸ hj)
  obtain ⟨C₁, x₁, at₁⟩ := exec_setup hσ hS
  obtain ⟨C₂, x₂, test⟩ := Slot.exec_exit (hσ s (List.mem_of_getElem? hs)) hx' x₁.agree
    (Nat.le_add_right ..) (Nat.le_add_right ..) (Nat.lt_succ_self _)
  have sub : insert (.addr, E.na + σ.all.length) (temps (σ.env E).nd (σ.env E).na) ⊆ temps E.nd E.na := by
    rintro ⟨_ | _ | _, _⟩ <;> simp [env] <;> index_bound
  exact ⟨C₂, j, x₁.append (x₂.enlarge sub), at_congr hσ at₁ (sub.trans hS) (Set.disjoint_left.2 <| by
    rintro ⟨_ | _ | _, _⟩ <;> simp [slotRegs, env] <;> index_bound) x₂.agree,
    fun F hF => (test F hF).imp_right fun h i hi hat => h i hi (hat j s hs)⟩

include hV

public theorem exec_step {g : (d t td ta : ℕ) → Slot → Block} {f f' : Bool → ℕ}
    (step : ∀ s ∈ σ.all, ∀ d t D, E.nd ≤ d → d < (σ.env E).nd → E.na ≤ t → t < (σ.env E).na → V D → s.At C f D d t →
      ∃ D', Exec (g d t (σ.env E).nd (σ.env E).na s)
        (insert (.data, d) (insert (.addr, t) (temps (σ.env E).nd (σ.env E).na))) T D D' K ∧ s.At C f' D' d t)
    (hD : V D) (h : AllSlots (Slot.At C f D) E.nd E.na σ.all) :
    ∃ D', Exec (σ.block E g) (temps E.nd E.na \ {(.addr, E.na + σ.all.length)}) T D D' K ∧
      AllSlots (Slot.At C f' D') E.nd E.na σ.all :=
  have ⟨D, x, h⟩ := exec_mapSlots hV (fun s hs _ h _ _ _ _ hd ht hD =>
    ⟨fun h' => h'.congr (hσ s hs) (h.trans hS) hd ht hD, fun h' => h'.congr (hσ s hs) (h.trans hS) hd ht hD⟩)
    step le_rfl le_rfl le_rfl (Nat.le_succ _) hD h
  ⟨D, x.enlarge block_subset, h⟩

end Slots

end Crypto.Lang
