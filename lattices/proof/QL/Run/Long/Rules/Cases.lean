/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.Run.Long.Rules.Shared
public import QL.Run.Long.Rules.Scan.Loop
import QL.Run.Long.Rules.Det

/-! # Long data: cases and loops for values -/

public section

namespace QL

open Alg

/-- An object of which `e` is stored. -/
structure Tape.As {δ : Type} (e : δ → BinaryTree) : Type where
  val : δ

instance {δ : Type} {e : δ → BinaryTree} : Enc (Tape.As e) := ⟨fun x => e x.val⟩

variable {Γ : Ctx} {V : Γ.ι → List BinaryTree} {M : Γ.ι → ℕ∞} {T n : Γ.ι → ℕ}
  {α β γ σ : Γ.ι → Type} [∀ i, Enc (α i)] [∀ i, Enc (β i)] [∀ i, Enc (γ i)] [∀ i, Enc (σ i)]
  {R : Γ.ι → Prop} {a a' : ∀ i, α i} {b : ∀ i, β i} {c : ∀ i, γ i} {l : ∀ i, List (α i)} {s : ∀ i, σ i}

long_rules Lng from Big

namespace Lng

/-! ## Cases -/

theorem once₂ (ha : Lng Γ V T M a) (hb : Lng Γ V T M b)
    (h : Lng Γ (fun i => enc (b i) :: enc (a i) :: V i) T M a → Lng Γ (fun i => enc (b i) :: enc (a i) :: V i) T M b →
      Lng Γ (fun i => enc (b i) :: enc (a i) :: V i) T M c) : Lng Γ V T M c :=
  ha.once fun ha => hb.tail.once fun hb => h ha.tail hb

theorem either [∀ i, Decidable (R i)] (h : Lng Γ V T M R) (ha : Lng Γ V T M a) (ha' : Lng Γ V T M a') :
    Lng Γ V T M fun i => if R i then a i else a' i := h.ite ha.weakenSub ha'.weakenSub

theorem option_elim {x : ∀ i, Option (α i)} {f : ∀ i, α i → β i} (h : Lng Γ V T M x)
    (hn : Lng (Γ.sub fun i => x i = .none) (fun p => V p.1) (fun p => T p.1) (fun p => M p.1) fun p => b p.1)
    (hf : Lng (Γ.hid α fun i a => x i = .some a) (fun p => enc p.2.1.val :: V p.1) (fun p => T p.1) (fun p => M p.1)
      fun p => f p.1 p.2.1.val) : Lng Γ V T M fun i => (x i).elim (b i) (f i) :=
  optionSplit (F := fun i o => o.elim (b i) (f i)) h hn hf

/-- The content of an option, once it is stored. -/
theorem option_content {x : ∀ i, Option (α i)} (h : Lng Γ V T M x) :
    Lng (Γ.hid α fun i a => x i = .some a) (fun p => enc p.2.1.val :: V p.1) (fun p => T p.1) (fun p => M p.1)
      fun p => p.2.1.val :=
  have fits {A} (h : Fit Γ A fun i => leafCount (x i)) :
      Fit (Γ.hid α fun i a => x i = .some a) (fun p => A p.1) fun p => leafCount p.2.1.val :=
    h.weaken.of_le fun p => by rw [p.2.2]; exact Nat.le_add_left ..
  var (fits h.size) (fits h.sizeM)

/-- Cases on a long sum; the part that is present may be read. -/
theorem sumElim {x : ∀ i, α i ⊕ β i} {f : ∀ i, α i → γ i} {g : ∀ i, β i → γ i} (h : Lng Γ V T M x)
    (hf : Lng (Γ.hid α fun i a => x i = .inl a) (fun p => enc p.2.1.val :: V p.1) (fun p => T p.1) (fun p => M p.1)
      (fun p => p.2.1.val) → Lng (Γ.hid α fun i a => x i = .inl a) (fun p => enc p.2.1.val :: V p.1) (fun p => T p.1)
        (fun p => M p.1) fun p => f p.1 p.2.1.val)
    (hg : Lng (Γ.hid β fun i a => x i = .inr a) (fun p => enc p.2.1.val :: V p.1) (fun p => T p.1) (fun p => M p.1)
      (fun p => p.2.1.val) → Lng (Γ.hid β fun i a => x i = .inr a) (fun p => enc p.2.1.val :: V p.1) (fun p => T p.1)
        (fun p => M p.1) fun p => g p.1 p.2.1.val) : Lng Γ V T M fun i => (x i).elim (f i) (g i) :=
  sumSplit (F := fun i y => y.elim (f i) (g i)) h
    (hf (h.weaken.var_of_le fun p => by rw [p.2.2]; exact Nat.le_add_left ..))
    (hg (h.weaken.var_of_le fun p => by rw [p.2.2]; exact Nat.le_add_left ..))

/-! ## Loops -/

/-- The deterministic loop. A round is named by `g`, which the program does not see: it finds the lists, the state and
the output `view g`, and returns `x g` in time `c g`. The potential `X` pays for the rounds to come. -/
theorem scan {ρ G : Γ.ι → Type} [∀ i, Enc (ρ i)] {r : ∀ i, List (γ i) × ρ i} {g : ∀ i, G i}
    (view : ∀ i, G i → ScanSt (α i) (β i) (σ i) (γ i))
    (x : ∀ i, G i → (σ i × List (γ i) × Orders) ⊕ ρ i) (next : ∀ i, G i → σ i × List (γ i) × Orders → G i)
    (I : ∀ i, G i → Prop) (c X : ∀ i, G i → ℕ) (hl : Lng Γ V T M fun i => (view i (g i)).1)
    (hl' : Lng Γ V T M fun i => (view i (g i)).2.1) (hs : Lng Γ V T M fun i => (view i (g i)).2.2.1)
    (h₀ : ∀ i, I i (g i) ∧ (view i (g i)).2.2.2 = [])
    (more : ∀ i g z, I i g → x i g = .inl z →
      I i (next i g z) ∧ X i (next i g z) + c i g < X i g ∧ passOn (view i g) z = view i (next i g z))
    (stop : ∀ i g y, I i g → x i g = .inr y → ((view i g).2.2.2, y) = r i ∧ c i g ≤ X i g)
    (hb : Lng (Γ.hid G I) (fun p => enc (view _ p.2.1.val).1.head? :: enc (view _ p.2.1.val).2.1.head? ::
      enc (view _ p.2.1.val).2.2.1 :: V p.1) (fun p => c p.1 p.2.1.val) (fun p => M p.1) fun p => x p.1 p.2.1.val)
    (hT : Fit Γ (fun i => T i) fun i => X i (g i))
    (room : FitAll Γ M (fun i => List (γ i)) fun i o => ∃ g, I i g ∧ o = (view i g).2.2.2) : Lng Γ V T M r := by
  let Ghost i := Tape.As fun g : G i => enc (view i g).2.2.1
  let step i (g : Ghost i) : (Ghost i × List (γ i) × Orders) ⊕ ρ i :=
    (x i g.val).map (fun z => (⟨next i g.val z⟩, z.2)) id
  let Config i := List (α i) × List (β i) × Ghost i × List (γ i)
  let config i (g : G i) : Config i := ((view i g).1, (view i g).2.1, ⟨g⟩, (view i g).2.2.2)
  let ghost i (p : Config i) := p.2.2.1.val
  let J i (p : Config i) := I i (ghost i p) ∧ p = config i (ghost i p)
  let after i (p : Config i) : Config i ⊕ List (γ i) × ρ i := (step i p.2.2.1).map (passOn p) fun y => (p.2.2.2, y)
  let body i := passStep (α := α i) (β := β i) fun _ _ g => charge (S := noInterface) (c i g.val) (step i g)
  have out i p : (body i p).Sure ⊤ (· = after i p) := by
    rintro _ ⟨_, o, rfl⟩
    obtain rfl := out_charge.1 o
    simp only [after]
    cases step i p.2.2.1 <;> rfl
  have cost i p : (body i p).events (.on ⊤) ≤ (c i (ghost i p) + 1 : ℕ) := by simp [body, passStep, events, ghost]
  have round i p (h : J i p) : (after i p).elim
      (fun p' => J i p' ∧ c i (ghost i p) + X i (ghost i p') < X i (ghost i p))
      fun y => y = r i ∧ c i (ghost i p) ≤ X i (ghost i p) := by
    obtain ⟨h, e⟩ := h
    generalize ghost i p = g at *
    subst e
    cases e : x i g <;> simp only [after, step, config, e]
    exacts [⟨⟨(more i g _ h e).1, by simp [ghost, config, ← (more i g _ h e).2.2]⟩,
        (add_comm ..).trans_lt (more i g _ h e).2.1⟩,
      stop i g _ h e]
  have start i : J i ((view i (g i)).1, (view i (g i)).2.1, ⟨g i⟩, []) := ⟨(h₀ i).1, by rw [← (h₀ i).2]⟩
  have run i := loop_of_steps (J i) (fun p => c i (ghost i p)) (fun p => X i (ghost i p)) (start i) (out i) (cost i)
    (fun p _ h e => by simpa only [e, Sum.elim_inl] using round i p h)
    fun p _ h e => by simpa only [e, Sum.elim_inr] using round i p h
  have hb' : Lng (Γ.hid _ J) (fun p => enc p.2.1.val.1.head? :: enc p.2.1.val.2.1.head? :: enc p.2.1.val.2.2.1 :: V p.1)
      (fun p => c p.1 (ghost _ p.2.1.val)) (fun p => M p.1) fun p => step p.1 p.2.1.val.2.2.1 := by
    have body := hb.le (Ctx.Le.refl.ext.hide (Δ := Γ.hid _ J) (fun p => ghost _ p.2.1.val) fun p => p.2.2.1)
    refine of_enc (congrV body fun p => ?_) fun p => ?_
    · conv_rhs => rw [p.2.2.2]
      rfl
    · obtain ⟨z, e⟩ | ⟨_, e⟩ := Sum.exists.1 ⟨_, (rfl : x p.1 p.2.1.val.2.2.1.val = _)⟩ <;> simp only [step, ghost, e]
      exacts [congrArg (fun v => enc (false, v.2.2.1, z.2)) (more _ _ _ p.2.2.1 e).2.2, rfl]
  have keeps i p p' (h : J i p) (o : (body i p).Out ⊤ (.inl p')) : J i p' := by
    have := round i p h
    rw [← out i p _ o] at this
    exact this.1
  have program := Big.pass (σ := Ghost) (step := fun i _ _ g => charge (c i g.val) (step i g)) (s := fun i => ⟨g i⟩)
    J hl hl' (hs.of_enc fun _ => rfl) start keeps hb'.big (room.mono fun i o ⟨p, h, e⟩ => ⟨_, h.1, by rw [e, h.2]⟩)
  refine of_sure program (fun i y o => (run i).1 y (out_after.1 o)) (fun _ => rfl)
    (fun i => T i + 1 + (2 * X i (g i) + 2)) (fun i => ?_)
    (Fit.refl.succ.add ((hT.mul (.const 2)).add (.const 2))) fun _ => Unmarked.silent (by simp [Alg.pass, passStep])
  rw [events, wp_after, Nat.cast_add, Nat.cast_succ, mul_one]
  exact add_le_add_right (run i).2 _

end Lng

end QL
