/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Run.Long.Paced.Calls
import QL.Run.Long.Rules.Trees
import QL.Run.Long.Rules.Texts
import QL.Run.Long.Rules.Loops
import QL.Run.Long.Rules.Cases
import QL.Run.Long.Rules.Shared
public import QL.Text.Alg.Loops.Counter

/-! # Long data: loops in texts without costs -/

public section

namespace QL

open Alg Tape

variable {Γ : Ctx} {V : Γ.ι → List BinaryTree} {M : Γ.ι → ℕ∞} {T n D : Γ.ι → ℕ} {S : Γ.ι → Interface}
  [∀ i, InterfaceCode (S i)] [∀ i, SigBig (S i)] {α β γ σ ρ : Γ.ι → Type} [∀ i, Enc (α i)] [∀ i, Enc (β i)]
  [∀ i, Enc (γ i)] [∀ i, Enc (σ i)] [∀ i, Enc (ρ i)] {ans : ∀ i, AllowedAnswers (S i)} {l : ∀ i, List (α i)}
  {s : ∀ i, σ i}

namespace Paced

/-- A text whose short output is not used, then another. -/
theorem seq {t : ∀ i, Alg (S i) (α i)} {t' : ∀ i, Alg (S i) (β i)} (h : Paced Γ V T M ans t)
    (small : Small Γ α fun i => (t i).Out (ans i)) (h' : Paced Γ V T M ans t') :
    Paced Γ V T M ans fun i => (t i).bind fun _ => t' i := h.bindSmall small h'.weaken

/-- The loop `b'` does round by round what `b` does; its result is `φ` of the result of `b`. -/
private theorem simulate {σ τ : Γ.ι → Type} {s : ∀ i, σ i} {b : ∀ i, σ i → Alg (S i) (σ i ⊕ β i)}
    {b' : ∀ i, τ i → Alg (S i) (τ i ⊕ γ i)} (h : Paced Γ V T M ans fun i => .loop (b i) (s i))
    (χ : ∀ i, σ i → τ i) (φ : ∀ i, β i → γ i)
    (hφ : ∀ {Δ : Ctx} {ψ : Δ.ι → Γ.ι} {W T M} {y : ∀ j, β (ψ j)}, Lng Δ W T M y → Lng Δ W T M fun j => φ _ (y j))
    (round : ∀ i x, Same (ans i) (b' i (χ i x)) ((b i x).bind fun r => .pure (r.map (χ i) (φ i)))) :
    Paced Γ V T M ans fun i => .loop (b' i) (χ i (s i)) :=
  (h.map (hφ h.var)).same fun i => (Same.loop (χ i) (φ i) fun x _ => round i x).symm

/-! ## Loops without a list. The round from `x` takes the time `c i x`; the potential `X` pays for the rounds to
come. -/

private theorem paid {K c x y : ℕ} (h : y + c < x) : (K + 1) * y + K * (c + 1) < (K + 1) * x := by nlinarith

theorem loop {b : ∀ i, σ i → Alg (S i) (σ i ⊕ β i)} (I : ∀ i, σ i → Prop) (c X : ∀ i, σ i → ℕ) (hs : Lng Γ V T M s)
    (h₀ : ∀ i, I i (s i)) (more : ∀ i x y, I i x → (b i x).Out (ans i) (.inl y) → I i y ∧ X i y + c i x < X i x)
    (last : ∀ i x, I i x → c i x < X i x)
    (hb : Paced (Γ.hid σ I) (fun p => enc p.2.1.val :: V p.1) (fun p => c p.1 p.2.1.val) (fun p => M p.1)
      (fun p => ans p.1) fun p => b p.1 p.2.1.val)
    (hT : Fit Γ (fun i => T i) fun i => X i (s i)) : Paced Γ V T M ans fun i => .loop (b i) (s i) := by
  obtain ⟨k, K, big, hK, costed⟩ := of_hid (β := fun i _ => σ i ⊕ β i) (f := b) (D := c) hb
  have inv i x (r : Reach (ans i) (k i) (s i) x) : I i x :=
    r.inv (h₀ i) fun x y h o => (more i x y h ((costed i x h).out.1 o)).1
  exact ⟨_, _, .loop (b := k) hs (big.le (Ctx.Le.refl.ext.hide _ fun p => inv _ _ p.2.2)),
    Fit.refl.succ.add (hT.mul (hK.add (.const 1))), fun i => .after _ (.loop (I i) _ (fun x => (K i + 1) * X i x) (h₀ i)
      (costed i) (fun x y h o => (more i x y h o).imp_right paid) fun x h => by
        simpa using paid (y := 0) (by simpa using last i x h))⟩

/-- The states are short. -/
theorem loopSmall {b : ∀ i, σ i → Alg (S i) (σ i ⊕ β i)} (I : ∀ i, σ i → Prop) (c X : ∀ i, σ i → ℕ) (hs : Poly Γ s)
    (small : Small Γ σ I) (h₀ : ∀ i, I i (s i))
    (more : ∀ i x y, I i x → (b i x).Out (ans i) (.inl y) → I i y ∧ X i y + c i x < X i x)
    (last : ∀ i x, I i x → c i x < X i x)
    (hb : Paced (Γ.ext σ I) (fun p => V p.1) (fun p => c p.1 p.2.1) (fun p => M p.1) (fun p => ans p.1)
      fun p => b p.1 p.2.1)
    (hT : Fit Γ (fun i => T i) fun i => X i (s i)) : Paced Γ V T M ans fun i => .loop (b i) (s i) :=
  loop I c X (.small hs) h₀ more last (unhide (f := b) (D := c) small hb) hT

/-- The rounds append to an output. -/
theorem emit {b : ∀ i, σ i → Alg (S i) ((σ i × List (γ i)) ⊕ ρ i)} (I : ∀ i, σ i → List (γ i) → Prop)
    (c X : ∀ i, σ i → ℕ) (hs : Lng Γ V T M s) (h₀ : ∀ i, I i (s i) [])
    (more : ∀ i x o y, I i x o → (b i x).Out (ans i) (.inl y) → I i y.1 (o ++ y.2) ∧ X i y.1 + c i x < X i x)
    (last : ∀ i x o, I i x o → c i x < X i x)
    (hb : Paced (Γ.hid σ fun i x => ∃ o, I i x o) (fun p => enc p.2.1.val :: V p.1) (fun p => c p.1 p.2.1.val)
      (fun p => M p.1) (fun p => ans p.1) fun p => b p.1 p.2.1.val)
    (hT : Fit Γ (fun i => T i) fun i => X i (s i)) (room : FitAll Γ M (fun i => List (γ i)) fun i o => ∃ x, I i x o) :
    Paced Γ V T M ans fun i => emit (b i) (s i) := by
  obtain ⟨k, K, big, hK, costed⟩ := of_hid (β := fun i _ => (σ i × List (γ i)) ⊕ ρ i) (f := b) (D := c) hb
  refine ⟨_, _, .emit (b := k) I h₀ (fun i x o y h out => (more i x o y h ((costed i x ⟨o, h⟩).out.1 out)).1) hs
    big room, Fit.refl.succ.add (hT.mul (hK.add (.const 1))),
      fun i => .after _ (.loop (σ := σ i × List (γ i)) (fun p => I i p.1 p.2)
      (fun p => K i * (c i p.1 + 1)) (fun p => (K i + 1) * X i p.1) (h₀ i) (fun p h => (costed i _ ⟨_, h⟩).map _) ?_
      fun p h => by simpa using paid (y := 0) (by simpa using last i _ _ h))⟩
  rintro p _ h ⟨y | y, o, ⟨⟩⟩
  exact (more i _ _ y h o).imp_right paid

/-! ## Loops over a long list. The round for the member `x` takes the time `c i x`. -/

/-- The time of the rounds for the members of `l`. -/
private theorem fit_rounds {δ : Γ.ι → Type} {l : ∀ i, List (δ i)} {c : ∀ i, δ i → ℕ} {K : Γ.ι → ℕ} (hK : PBd Γ K)
    (hT : Fit Γ (fun i => T i) fun i => ((l i).map (c i · + 1)).sum) :
    Fit Γ (fun i => T i) fun i => T i + 1 + (((l i).map fun x => K i * (c i x + 1) + 1).sum + 1) := by
  refine Fit.refl.succ.add ((hT.mul (hK.add (.const 1))).of_le fun i => ?_).succ
  rw [← List.sum_map_mul_left]
  exact List.sum_le_sum fun x _ => by nlinarith

/-- A list that has been written pays for one step for each member. -/
private theorem fit_succ {c : ∀ i, α i → ℕ} (hl : Lng Γ V T M l)
    (hT : Fit Γ (fun i => T i) fun i => ((l i).map (c i)).sum) :
    Fit Γ (fun i => T i) fun i => ((l i).map (c i · + 1)).sum :=
  (hT.add hl.size).of_le fun i => by simpa [List.sum_map_add] using (length_lt_leafCount (l i)).le

/-- A long state, and an output to which the rounds append. -/
theorem gatherUntil {f : ∀ i, α i → σ i → Alg (S i) ((σ i × List (γ i)) ⊕ ρ i)}
    (I : ∀ i, List (α i) → σ i × List (γ i) → Prop) (c : ∀ i, α i → ℕ) (h₀ : ∀ i, I i [] (s i, []))
    (hI : ∀ i u x v p y, l i = u ++ x :: v → I i u p → (f i x p.1).Out (ans i) (.inl y) →
      I i (u ++ [x]) (y.1, p.2 ++ y.2))
    (hl : Lng Γ V T M l) (hs : Lng Γ V T M s)
    (hf : Paced (Γ.hid (fun i => α i × σ i) fun i p => ∃ u v o, l i = u ++ p.1 :: v ∧ I i u (p.2, o))
      (fun p => enc p.2.1.val.1 :: enc p.2.1.val.2 :: V p.1) (fun p => c p.1 p.2.1.val.1) (fun p => M p.1)
      (fun p => ans p.1) fun p => f p.1 p.2.1.val.1 p.2.1.val.2)
    (hT : Fit Γ (fun i => T i) fun i => ((l i).map (c i)).sum)
    (room : FitAll Γ M (fun i => List (γ i)) fun i o => ∃ u x, u <+: l i ∧ I i u (x, o)) :
    Paced Γ V T M ans fun i => forEachUntil (l i) (s i, []) fun x p => appUntil (f i x p.1) p.2 := by
  obtain ⟨k, K, big, hK, costed⟩ := of_hid (α := fun i => α i × σ i) (β := fun i _ => (σ i × List (γ i)) ⊕ ρ i)
    (f := fun i p => f i p.1 p.2) (D := fun i p => c i p.1) hf
  refine ⟨_, _, .gatherUntil (f := fun i x y => k i (x, y)) I h₀
    (fun i u x v p y e h o => hI i u x v p y e h ((costed i (x, p.1) ⟨u, v, _, e, h⟩).out.1 o)) hl hs big.after room,
    fit_rounds hK (fit_succ hl hT), fun i => .after _ (.forEachUntil (I i) _ (h₀ i) ?_
      fun u x v p e h => (costed i (x, p.1) ⟨u, v, _, e, h⟩).appUntil _)⟩
  rintro u x v p _ e h ⟨y | y, o, ⟨⟩⟩
  exact hI i u x v p y e h o

section
variable (I : ∀ i, List (α i) → σ i → Prop) (c : ∀ i, α i → ℕ) (h₀ : ∀ i, I i [] (s i))
include h₀

theorem forEach {f : ∀ i, α i → σ i → Alg (S i) (σ i)}
    (hI : ∀ i u x v y, l i = u ++ x :: v → I i u y → (f i x y).Sure (ans i) (I i (u ++ [x]))) (hl : Lng Γ V T M l)
    (hs : Lng Γ V T M s)
    (hf : Paced (Γ.hid (fun i => α i × σ i) fun i p => ∃ u v, l i = u ++ p.1 :: v ∧ I i u p.2)
      (fun p => enc p.2.1.val.1 :: enc p.2.1.val.2 :: V p.1) (fun p => c p.1 p.2.1.val.1) (fun p => M p.1)
      (fun p => ans p.1) fun p => f p.1 p.2.1.val.1 p.2.1.val.2)
    (hT : Fit Γ (fun i => T i) fun i => ((l i).map (c i)).sum) :
    Paced Γ V T M ans fun i => forEach (l i) (s i) (f i) := by
  obtain ⟨k, K, big, hK, costed⟩ := of_hid (α := fun i => α i × σ i) (β := fun i _ => σ i)
    (f := fun i p => f i p.1 p.2) (D := fun i p => c i p.1) hf
  exact ⟨_, _, .forEach (f := fun i x y => k i (x, y)) I h₀
    (fun i u x v y e h => (costed i (x, y) ⟨u, v, e, h⟩).mimics.sure (hI i u x v y e h)) hl hs big,
    fit_rounds hK (fit_succ hl hT),
    fun i => .after _ (.forEach (I i) _ (h₀ i) (hI i) fun u x v y e h => costed i (x, y) ⟨u, v, e, h⟩)⟩

/-- Short members and a short state. -/
theorem forEachSmall {f : ∀ i, α i → σ i → Alg (S i) (σ i)}
    (hI : ∀ i u x v y, l i = u ++ x :: v → I i u y → (f i x y).Sure (ans i) (I i (u ++ [x]))) (hl : Lng Γ V T M l)
    (hs : Poly Γ s) (small : Small Γ (fun i => α i × σ i) fun i p => ∃ u v, l i = u ++ p.1 :: v ∧ I i u p.2)
    (hf : Paced (Γ.ext (fun i => α i × σ i) fun i p => ∃ u v, l i = u ++ p.1 :: v ∧ I i u p.2) (fun p => V p.1)
      (fun p => c p.1 p.2.1.1) (fun p => M p.1) (fun p => ans p.1) fun p => f p.1 p.2.1.1 p.2.1.2)
    (hT : Fit Γ (fun i => T i) fun i => ((l i).map (c i)).sum) :
    Paced Γ V T M ans fun i => Alg.forEach (l i) (s i) (f i) := by
  obtain ⟨k, K, big, hK, costed⟩ := of_ext (α := fun i => α i × σ i) (β := fun i _ => σ i)
    (f := fun i p => f i p.1 p.2) (D := fun i p => c i p.1) hf small
  exact ⟨_, _, .forEachSmall (f := fun i x y => k i (x, y)) I h₀
    (fun i u x v y e h => (costed i (x, y) ⟨u, v, e, h⟩).mimics.sure (hI i u x v y e h)) hl hs small big,
    fit_rounds hK (fit_succ hl hT),
    fun i => .after _ (.forEach (I i) _ (h₀ i) (hI i) fun u x v y e h => costed i (x, y) ⟨u, v, e, h⟩)⟩

end

/-! ## Loops with a binary counter. The round with the number `j` takes the time `c i j`. -/

/-- One family of texts with costs for the rounds, which are given their number and a long state. -/
private theorem of_round {δ : Γ.ι → Type} [∀ i, Enc (δ i)] {I : ∀ i, ℕ → σ i → Prop} {c : Γ.ι → ℕ → ℕ}
    {f : ∀ i, ℕ → σ i → Alg (S i) (δ i)} (hn : Poly Γ n)
    (hf : Paced ((Γ.ext (fun _ => ℕ) fun i j => j < n i).hid (fun p => σ p.1) fun p => I p.1 p.2.1)
      (fun p => enc p.2.1.val :: V p.1.1) (fun p => c p.1.1 p.1.2.1) (fun p => M p.1.1) (fun p => ans p.1.1)
      fun p => f p.1.1 p.1.2.1 p.2.1.val) :
    ∃ (k : ∀ i, ℕ → σ i → Alg (S i) (δ i)) (K : Γ.ι → ℕ),
      Big ((Γ.ext (fun _ => ℕ) fun i j => j < n i).hid (fun p => σ p.1) fun p => I p.1 p.2.1)
        (fun p => enc p.2.1.val :: V p.1.1) (fun p => M p.1.1) (fun p => ans p.1.1)
        (fun p => k p.1.1 p.1.2.1 p.2.1.val) ∧
      PBd Γ K ∧ ∀ i, ∀ j < n i, ∀ x, I i j x → Costed (ans i) (k i j x) (f i j x) (K i * (c i j + 1)) := by
  obtain ⟨k, _, big, hK, costed⟩ := of_hid (Γ := Γ.ext (fun _ => ℕ) fun i j => j < n i) (β := fun p _ => δ p.1)
    (ans := fun p => ans p.1) (f := fun p => f p.1 p.2.1) (D := fun p _ => c p.1 p.2.1) hf
  obtain ⟨K, hK, le⟩ := hK.of_ext ((Small.nat_le hn).mono fun _ _ => le_of_lt)
  obtain ⟨k, rfl⟩ := Ctx.exists_curry f k
  exact ⟨k, K, big, hK, fun i j lt x h => (costed ⟨i, j, lt⟩ x h).mono (Nat.mul_le_mul_right _ (le ..))⟩

/-- Every round takes the time `D`. -/
theorem collect {f : ∀ i, ℕ → Alg (S i) (β i)} (hn : Poly Γ n)
    (hf : Paced (Γ.ext (fun _ => ℕ) fun i j => j < n i) (fun p => V p.1) (fun p => D p.1) (fun p => M p.1)
      (fun p => ans p.1) fun p => f p.1 p.2.1)
    (hT : Fit Γ (fun i => T i) fun i => n i * (D i + 1))
    (room : FitAll Γ M (fun i => List (β i)) fun i o => o.length ≤ n i ∧ ∀ y ∈ o, ∃ j < n i, (f i j).Out (ans i) y) :
    Paced Γ V T M ans fun i => collect (n i) (f i) := by
  obtain ⟨k, K, big, hK, costed⟩ := of_ext (β := fun i _ => β i) (f := f) (D := fun i _ => D i) hf
    ((Small.nat_le hn).mono fun _ _ => le_of_lt)
  refine ⟨_, _, .collect (f := k) hn big (room.mono fun i o h => ⟨h.1, fun y hy => ?_⟩),
    ((hT.mul (hK.add (.const 1))).of_le fun i => ?_).succ, fun i => .collect (costed i)⟩
  · exact (h.2 y hy).imp fun j h => ⟨h.1, (costed i j h.1).out.1 h.2⟩
  · nlinarith [Nat.zero_le (n i * D i)]

variable (c : Γ.ι → ℕ → ℕ) (hT : Fit Γ (fun i => T i) fun i => ((List.range (n i)).map (c i · + 1)).sum)
include hT

theorem timesUntil {f : ∀ i, ℕ → σ i → Alg (S i) (σ i ⊕ ρ i)} (I : ∀ i, ℕ → σ i → Prop) (h₀ : ∀ i, I i 0 (s i))
    (hI : ∀ i, ∀ j < n i, ∀ x y, I i j x → (f i j x).Out (ans i) (.inl y) → I i (j + 1) y) (hn : Poly Γ n)
    (hs : Lng Γ V T M s)
    (hf : Paced ((Γ.ext (fun _ => ℕ) fun i j => j < n i).hid (fun p => σ p.1) fun p => I p.1 p.2.1)
      (fun p => enc p.2.1.val :: V p.1.1) (fun p => c p.1.1 p.1.2.1) (fun p => M p.1.1) (fun p => ans p.1.1)
      fun p => f p.1.1 p.1.2.1 p.2.1.val) : Paced Γ V T M ans fun i => timesUntil (n i) (s i) (f i) :=
  have ⟨k, _, big, hK, costed⟩ := of_round (V := V) (M := M) (ans := ans) (I := I) (c := c) (f := f) hn hf
  ⟨_, _, .timesUntil (f := k) I h₀ (fun i j lt x y h o => hI i j lt x y h ((costed i j lt x h).out.1 o)) hn hs big,
    fit_rounds hK hT, fun i => .after _ (.timesUntil (I i) _ (h₀ i) (hI i) (costed i))⟩

section
variable {f : ∀ i, ℕ → σ i → Alg (S i) (σ i)} (I : ∀ i, ℕ → σ i → Prop) (h₀ : ∀ i, I i 0 (s i))
  (hI : ∀ i, ∀ j < n i, ∀ x, I i j x → (f i j x).Sure (ans i) (I i (j + 1))) (hn : Poly Γ n) (hs : Lng Γ V T M s)
  (hf : Paced ((Γ.ext (fun _ => ℕ) fun i j => j < n i).hid (fun p => σ p.1) fun p => I p.1 p.2.1)
    (fun p => enc p.2.1.val :: V p.1.1) (fun p => c p.1.1 p.1.2.1) (fun p => M p.1.1) (fun p => ans p.1.1)
    fun p => f p.1.1 p.1.2.1 p.2.1.val)
include h₀ hI hn hs hf

theorem times : Paced Γ V T M ans fun i => times (n i) (s i) (f i) := by
  refine (timesUntil c hT (f := fun i j x => (f i j x).bind fun y => .pure (.inl y : _ ⊕ σ i)) I h₀ ?_ hn hs
    (hf.map hf.var.inl)).simulate (fun _ x => x) (fun _ => Sum.elim id id) (·.sumElim id id)
    fun i p _ _ _ _ _ _ _ => by split_ifs <;> rfl
  rintro i j lt x y h ⟨_, out, ⟨⟩⟩
  exact hI i j lt x h _ out

theorem forRange : Paced Γ V T M ans fun i => Alg.forEach (.range (n i)) (s i) (f i) :=
  (times c hT I h₀ hI hn hs hf).same fun _ => .times

end

end Paced

end QL
