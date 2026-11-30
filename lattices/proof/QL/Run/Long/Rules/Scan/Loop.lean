/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Run.Long.Rules.Scan.Moves

/-! # Long data: the loop over two lists -/

public section

namespace QL

open QL.BinaryTree Alg Tape

namespace Alg

variable {S : Interface} {α β γ σ ρ : Type}

/-- The rounds of `pass` pay for its output. -/
theorem Pays.pass [SigBig S] [Enc γ] [Enc σ] [Enc ρ]
    {step : Option α → Option β → σ → Alg S ((σ × List γ × Orders) ⊕ ρ)} {ans : AllowedAnswers S} {l l' s} {K N : ℕ}
    (h : ∀ p, Reach ans (passStep step) (l, l', s, []) p → (step p.1.head? p.2.1.head? p.2.2.1).Pays ans K leafCount) :
    (after N (pass step l l' s)).Pays ans (K + 1) leafCount := by
  have grows (p : ScanSt α β σ γ) (r : (σ × List γ × Orders) ⊕ ρ) :
      (passNext p r).elim (fun p => leafCount p.2.2.2) leafCount ≤ leafCount p.2.2.2 + leafCount r := by
    obtain ⟨l, l', s, o⟩ := p
    obtain ⟨s', o', φ⟩ | y := r
    · have output := leafCount_append o o'
      cases e : φ.clear <;> simp [passNext, leafCount, e] at * <;> omega
    · simp [passNext, leafCount]
  have round p (r : Reach ans (passStep step) (l, l', s, []) p) : (passStep step p).Credit ans
      (leafCount p.2.2.2 + (K + 1)) (K + 1) (Sum.elim (fun p => leafCount p.2.2.2) leafCount) :=
    (((h p r).credit.of_le fun r _ => grows p r).bind fun _ _ => .pure le_rfl).mono (by omega) (by omega)
  exact (Credit.loop _ round).after (Nat.mul_pos K.succ_pos (N + 1).succ_pos)

end Alg

namespace Big

variable {Γ : Ctx} {V : Γ.ι → List BinaryTree} {M : Γ.ι → ℕ∞} {N : Γ.ι → ℕ} {S : Γ.ι → Interface}
  [∀ i, InterfaceCode (S i)] [∀ i, SigBig (S i)] {α β γ σ ρ : Γ.ι → Type} [∀ i, Enc (α i)] [∀ i, Enc (β i)]
  [∀ i, Enc (γ i)] [∀ i, Enc (σ i)] [∀ i, Enc (ρ i)] {ans : ∀ i, AllowedAnswers (S i)}
  {step : ∀ i, Option (α i) → Option (β i) → σ i → Alg (S i) ((σ i × List (γ i) × Orders) ⊕ ρ i)}
  {l : ∀ i, List (α i)} {l' : ∀ i, List (β i)} {s : ∀ i, σ i}

/-- The lists and the state are computed and laid out. -/
private theorem pass_start (hl : Lng Γ V N M l) (hl' : Lng Γ V N M l') (hs : Lng Γ V N M s) :
    Errand Γ V M (fun _ => tab []) (fun i => passLay (l i, l' i, s i, ([] : List (γ i)))) N fun _ => () := by
  have low₁ := Shallow.nil.putSeg 4 hl.sizeM
  have low₂ := low₁.putSeg 5 hl'.sizeM
  have low₃ := low₂.putSeg 6 hs.sizeM
  exact (hl.onto 4 .nil).seq <| (hl'.onto 5 low₁).seq <| (hs.onto 6 low₂).seq <|
    (Errand.passStart.within low₃ (hl.sizeM.add hl'.sizeM).succ).fit (hl.size.add hl'.size).succ

/-- One round, from states that fit into the memory. -/
private theorem pass_round {J : ∀ i, ScanSt (α i) (β i) (σ i) (γ i) → Prop} (fits : FitAll Γ M _ J)
    (hb : Big (Γ.hid _ J) (fun p => enc p.2.1.val.1.head? :: enc p.2.1.val.2.1.head? :: enc p.2.1.val.2.2.1 :: V p.1)
      (fun p => M p.1) (fun p => ans p.1) fun p => step p.1 p.2.1.val.1.head? p.2.1.val.2.1.head? p.2.1.val.2.2.1) :
    InFrame (Γ.hid _ J) (fun p => V p.1) (fun p => M p.1) (fun p => passLay p.2.1.val) (fun p => ans p.1)
      (fun _ => passEnd) fun p => (step p.1 p.2.1.val.1.head? p.2.1.val.2.1.head? p.2.1.val.2.2.1).bind fun r =>
        charge (passWork p.2.1.val r) ((passNext p.2.1.val r).map Hid.mk Hid.mk) := by
  have low : Shallow (Γ.hid _ J) (fun p => M p.1) fun p => passLay p.2.1.val :=
    ⟨_, fits.var.mul (.const 2), fun p => length_passLay _⟩
  have result := hb.fitAll.var
  have work := ((result.mul (.const 11)).add (fits.var.weaken.mul (.const 3))).add (.const 2)
  have stepped := hb.onto (W := fun _ => [_, _, _]) [4, 5, 6] 0 (fun _ => .cons rfl (.cons rfl (.cons rfl .nil))) low
  exact stepped.thenHid ((Errand.passRound).within (low.weaken.putSeg 0 result)
    (work.of_le fun _ => passWork_le ..))

/-- The loop along two lists. `I` holds of what is left of the lists, the state and the output so far. -/
theorem pass (I : ∀ i, ScanSt (α i) (β i) (σ i) (γ i) → Prop)
    (hl : Lng Γ V N M l) (hl' : Lng Γ V N M l') (hs : Lng Γ V N M s) (h₀ : ∀ i, I i (l i, l' i, s i, []))
    (hI : ∀ i p p', I i p → (passStep (step i) p).Out (ans i) (.inl p') → I i p')
    (hb : Big (Γ.hid _ I) (fun p => enc p.2.1.val.1.head? :: enc p.2.1.val.2.1.head? :: enc p.2.1.val.2.2.1 :: V p.1)
      (fun p => M p.1) (fun p => ans p.1) fun p => step p.1 p.2.1.val.1.head? p.2.1.val.2.1.head? p.2.1.val.2.2.1)
    (room : FitAll Γ M (fun i => List (γ i)) fun i o => ∃ p, I i p ∧ o = p.2.2.2) :
    Big Γ V M ans fun i => after (N i) (Alg.pass (step i) (l i) (l' i) (s i)) := by
  obtain ⟨K, hK, pays⟩ := hb.pays_ext .hid
  obtain ⟨Z, hZ, results⟩ := FitAll.of_ext (Γ := Γ) (β := fun i => (σ i × List (γ i) × Orders) ⊕ ρ i) hb.fitAll .hid
  replace results i p (hp : I i p) r out := results i r ⟨⟨p⟩, hp, out⟩
  obtain ⟨O, hO, room⟩ := room
  obtain ⟨C, hC, start⟩ := ((((hl.size.add hl'.size).add hs.size).mul (.const 3)).add (.const 3)).exists_nat
  let J i (p : ScanSt (α i) (β i) (σ i) (γ i)) :=
    I i p ∧ leafCount p.1 ≤ leafCount (l i) ∧ leafCount p.2.1 ≤ leafCount (l' i) ∧
    (leafCount p.2.2.1 : ℕ∞) ≤ leafCount (s i) + Z i * (M i + 1)
  have reach i p (r : Reach (ans i) (passStep (step i)) (l i, l' i, s i, []) p) : J i p := by
    refine r.inv ⟨h₀ i, le_rfl, le_rfl, le_self_add⟩ ?_
    rintro p _ ⟨hp, left, right, -⟩ ⟨⟨s', o, _, x, y⟩ | y, out, ⟨⟩⟩
    refine ⟨hI i p _ hp ⟨_, out, rfl⟩, ?_, ?_, le_add_left (le_trans (Nat.cast_le.2 ?_) (results i p hp _ out))⟩
    · cases x
      exacts [left, (leafCount_tail_le _).trans left]
    · cases y
      exacts [right, (leafCount_tail_le _).trans right]
    · simp [leafCount]
      omega
  have fits : FitAll Γ M _ J := by
    refine .of_fitM (.add hl.sizeM (.add hl'.sizeM ((FitM.add hs.sizeM (.scale hZ)).add (.scale hO)))) ?_
    rintro i p ⟨hp, left, right, state⟩
    have output := room i _ ⟨p, hp, rfl⟩
    rw [show leafCount p = leafCount p.1 + (leafCount p.2.1 + (leafCount p.2.2.1 + leafCount p.2.2.2)) from rfl]
    push_cast
    gcongr
  have round := pass_round fits (hb.le (Ctx.Le.refl.ext.hide (Δ := Γ.hid _ J) (·.2.1.val) (·.2.2.1)))
  let machine i (p : Hid (ScanSt (α i) (β i) (σ i) (γ i))) := (step i p.val.1.head? p.val.2.1.head? p.val.2.2.1).bind
    fun r => charge (passWork p.val r) ((passNext p.val r).map Hid.mk Hid.mk)
  have rounds : InFrame Γ V M (fun i => passLay (l i, l' i, s i, ([] : List (γ i)))) ans
      (fun _ b => tab [laid (enc b.val).prefixCode]) fun i => .loop (machine i) ⟨l i, l' i, s i, []⟩ := by
    let Δ := Γ.ext _ fun i => Reach (ans i) (machine i) ⟨l i, l' i, s i, []⟩
    have reached :=
      round.le (Ctx.Le.refl.ext.hide (Δ := Δ) (fun p => p.2.1.val) fun p => reach _ _ (Reach.of_work p.2.2))
    exact .loop (La := fun _ p => passLay p.val) .hid (fun _ => rfl) reached .hid
  have paid i : Alg.Refines (ans i) ((10 + 1) * K i + 1 + C i + 1)
      (after (N i) (.loop (machine i) ⟨l i, l' i, s i, []⟩))
      (after (N i) (Alg.pass (step i) (l i) (l' i) (s i))) Hid.mk := by
    refine Pays.refines_rounds (c := 10) (K := K i) (L := C i) (next := passNext)
      (b := fun p => step i p.1.head? p.2.1.head? p.2.2.1) passWork passStore ?_
      (fun p r => pays i ⟨p⟩ (reach i p r).1) passWork_paid
    have stores := And.intro (listStore_le (l i)) (listStore_le (l' i))
    have first := start i
    simp only [passStore, show leafCount ([] : List (γ i)) = 1 from rfl]
    omega
  have factor : PBd Γ fun i => (10 + 1) * K i + 1 + C i + 1 :=
    ((((PBd.const (10 + 1)).mul hK).add (.const 1)).add hC).add (.const 1)
  have whole := InFrame.after (pass_start hl hl' hs) rounds
  refine ⟨whole.refineHid (fun _ b => b) factor fun i ω _ E x f => paid i ω _ E x f,
    ⟨_, hK.add (.const 1), fun i => .pass fun p r => pays i ⟨p⟩ (reach i p r).1⟩, ⟨_, hO.add hZ, fun i b o => ?_⟩,
    (hb.asks_ext .hid).imp fun i _ asks q o => ?_⟩
  · obtain ⟨p, r, x | y, out, ⟨⟩⟩ := out_after.1 o
    have both := add_le_add (room i _ ⟨p, (reach i p r).1, rfl⟩) (results i p (reach i p r).1 _ out)
    rw [scale_add, ← Nat.cast_add] at both
    exact le_trans (Nat.cast_le.2 (by simp [leafCount])) both
  · obtain ⟨p, r, o | ⟨_, _, ⟨⟩⟩⟩ := asked_after.1 o
    exact asks ⟨p⟩ (reach i p r).1 q o

end Big

end QL
