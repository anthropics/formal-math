/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.Logic.Function.Defs
public import Mathlib.Data.Nat.Notation

/-! # Placements: where the qubits of a computation go -/

namespace Crypto.Comp

/-- Names below `w` go to `win 0, …, win (w - 1)`, the others to `top, top + 1, …`. -/
@[expose] public def placement (win : ℕ → ℕ) (w top : ℕ) : ℕ → ℕ := fun j => if j < w then win j else j - w + top

/-- `ρ` is one-to-one from `[0, w)` into `[0, top)` and sends `w + i` to `top + i`. -/
public structure IsPlacement (w top : ℕ) (ρ : ℕ → ℕ) : Prop where
  inj : ∀ i < w, ∀ j < w, ρ i = ρ j → i = j
  lt : ∀ i < w, ρ i < top
  above : ∀ i, ρ (w + i) = top + i

@[simp] public theorem placement_of_lt {win : ℕ → ℕ} {w top j : ℕ} (h : j < w) : placement win w top j = win j :=
  ite_eq_left h

@[simp] public theorem placement_add (win : ℕ → ℕ) (w top i : ℕ) : placement win w top (w + i) = top + i := by
  rw [placement, ite_eq_right (by omega), Nat.add_sub_cancel_left, Nat.add_comm]

@[simp] public theorem placement_zero (win : ℕ → ℕ) : placement win 0 0 = id := by
  funext j; simp [placement]

@[simp] public theorem placement_id (w : ℕ) : placement id w w = id := by
  funext j; simp only [placement, id]; split <;> omega

public theorem placement_congr {win win' : ℕ → ℕ} {w : ℕ} (h : ∀ j < w, win j = win' j) (top : ℕ) :
    placement win w top = placement win' w top := by
  funext j; unfold placement; split <;> simp [*]

public theorem comp_placement {ρ : ℕ → ℕ} {top top' : ℕ} (h : ∀ i, ρ (top + i) = top' + i) (win : ℕ → ℕ) (w : ℕ) :
    ρ ∘ placement win w top = placement (ρ ∘ win) w top' := by
  funext j; simp only [placement, Function.comp]; split
  · rfl
  · rw [Nat.add_comm, h, Nat.add_comm]

public theorem isPlacement_placement {win : ℕ → ℕ} {w top : ℕ} (inj : ∀ i < w, ∀ j < w, win i = win j → i = j)
    (lt : ∀ i < w, win i < top) : IsPlacement w top (placement win w top) :=
  ⟨fun i hi j hj => by simpa [hi, hj] using inj i hi j hj, fun i hi => by simpa [hi] using lt i hi,
    placement_add win w top⟩

public theorem isPlacement_id (w : ℕ) : IsPlacement w w id := ⟨fun _ _ _ _ => id, fun _ => id, fun _ => rfl⟩

public theorem isPlacement_above (w d : ℕ) : IsPlacement w (d + w) (d + ·) :=
  ⟨fun _ _ _ _ => Nat.add_left_cancel, fun _ h => Nat.add_lt_add_left h d, fun _ => (Nat.add_assoc ..).symm⟩

/-- The first `k` qubits and the next `n` change places. -/
@[expose] public def exchange (n k : ℕ) : ℕ → ℕ := fun j => if j < k then n + j else if j < k + n then j - k else j

@[simp] public theorem exchange_zero (n : ℕ) : exchange n 0 = id := by
  funext j; grind [exchange]

@[simp] public theorem zero_exchange (k : ℕ) : exchange 0 k = id := by
  funext j; grind [exchange]

public theorem isPlacement_exchange {w top n k : ℕ} (e : w = top := by omega) (le : k + n ≤ w := by omega) :
    IsPlacement w top (exchange n k) :=
  ⟨by grind [exchange], by grind [exchange], by grind [exchange]⟩

public theorem IsPlacement.injective {w top : ℕ} {ρ : ℕ → ℕ} (h : IsPlacement w top ρ) : Function.Injective ρ := by
  intro i j e
  rcases Nat.lt_or_ge i w with hi | hi <;> rcases Nat.lt_or_ge j w with hj | hj
  · exact h.inj i hi j hj e
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hj; have := h.lt i hi; rw [h.above] at e; omega
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hi; have := h.lt j hj; rw [h.above] at e; omega
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hi; obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hj
    rw [h.above, h.above] at e; omega

/-- With `d` qubits allocated on both sides, names in use go to positions in use. -/
public theorem IsPlacement.lt_add {w top d j : ℕ} {ρ : ℕ → ℕ} (h : IsPlacement w top ρ) (hj : j < w + d) :
    ρ j < top + d := by
  rcases Nat.lt_or_ge j w with hi | hi
  · have := h.lt j hi; omega
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hi; rw [h.above]; omega

public theorem IsPlacement.add {w top : ℕ} {ρ : ℕ → ℕ} (h : IsPlacement w top ρ) (d : ℕ) :
    IsPlacement (w + d) (top + d) ρ :=
  ⟨fun _ _ _ _ e => h.injective e, fun _ => h.lt_add, fun i => by rw [Nat.add_assoc, h.above, Nat.add_assoc]⟩

public theorem IsPlacement.comp {w w' top : ℕ} {ρ σ : ℕ → ℕ} (hρ : IsPlacement w' top ρ) (hσ : IsPlacement w w' σ) :
    IsPlacement w top (ρ ∘ σ) :=
  ⟨fun _ _ _ _ e => hσ.injective (hρ.injective e), fun i hi => hρ.lt _ (hσ.lt i hi),
    fun i => by simp [hσ.above, hρ.above]⟩

/-! ## Above qubits that stay -/

/-- `ρ` above `own` fixed qubits. -/
@[expose] public def liftAbove (own : ℕ) (ρ : ℕ → ℕ) : ℕ → ℕ := fun j => if j < own then j else ρ (j - own) + own

@[simp] public theorem liftAbove_add (own : ℕ) (ρ : ℕ → ℕ) (j : ℕ) : liftAbove own ρ (j + own) = ρ j + own := by
  rw [liftAbove, ite_eq_right (by omega), Nat.add_sub_cancel]

public theorem liftAbove_comp_placement {top top' : ℕ} {ρ : ℕ → ℕ} (hρ : ∀ i, ρ (top + i) = top' + i) (own : ℕ)
    (win : ℕ → ℕ) (w : ℕ) :
    liftAbove own ρ ∘ placement win w (top + own) = placement (liftAbove own ρ ∘ win) w (top' + own) :=
  comp_placement (fun i => by rw [Nat.add_right_comm, liftAbove_add, hρ, Nat.add_right_comm]) win w

public theorem IsPlacement.liftAbove {w top : ℕ} {ρ : ℕ → ℕ} (h : IsPlacement w top ρ) (k : ℕ) :
    IsPlacement (k + w) (k + top) (liftAbove k ρ) := by
  refine ⟨fun i _ j _ e => ?_, fun i hi => ?_,
    fun i => by rw [Nat.add_assoc, Nat.add_comm k, liftAbove_add, h.above]; omega⟩
  · unfold Comp.liftAbove at e
    split at e <;> split at e <;> try omega
    have := h.injective (Nat.add_right_cancel e); omega
  · unfold Comp.liftAbove; split
    · omega
    · have := h.lt (i - k) (by omega); omega

/-- A computation on the first `b` qubits does not see where the next `w` are placed. -/
public theorem liftAbove_comp_block (b w top : ℕ) (win : ℕ → ℕ) :
    placement (liftAbove b win) (b + w) (b + top) ∘ placement id b (b + w) = placement id b (b + top) := by
  funext j; simp only [placement, liftAbove, Function.comp, id]; grind

public theorem placement_eq_liftAbove {f g : ℕ → ℕ} {k w top : ℕ} (low : ∀ j < k, f j = j)
    (high : ∀ j < w, f (k + j) = placement g w top j + k) :
    placement f (k + w) (k + top) = liftAbove k (placement g w top) := by
  funext j
  rcases Nat.lt_or_ge j k with hj | hj
  · rw [placement_of_lt (by omega), low j hj, liftAbove, ite_eq_left hj]
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [Nat.add_comm k j, liftAbove_add, Nat.add_comm j k]
  by_cases hw : j < w
  · rw [placement_of_lt (by omega), high j hw]
  · simp only [placement, Nat.add_lt_add_iff_left, hw, ite_false]; omega

/-- New qubits numbered first go above those in use, before a placement as after it. -/
public theorem IsPlacement.exchange_comp {w top : ℕ} {ρ : ℕ → ℕ} (h : IsPlacement w top ρ) (k : ℕ) :
    exchange top k ∘ Comp.liftAbove k ρ = ρ ∘ exchange w k := by
  funext j
  rcases Nat.lt_or_ge j k with hj | hj
  · simp [exchange, Comp.liftAbove, hj, h.above]
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hj
  have high (i) : ¬i + k < k := by omega
  simp only [Function.comp, liftAbove_add, exchange, high, ite_false, Nat.add_sub_cancel, Nat.add_comm k,
    Nat.add_lt_add_iff_right]
  rcases Nat.lt_or_ge j w with hw | hw
  · rw [ite_eq_left hw, ite_eq_left (h.lt j hw)]
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hw
    simp [h.above, Nat.add_assoc, Nat.not_lt.2 (Nat.le_add_right _ j)]

/-- The window of a coherent answer: the positions `q`, shifted by `own`, then the `own` qubits. -/
@[expose] public def blockWindow {b : ℕ} (q : Fin b → ℕ) (own : ℕ) : ℕ → ℕ :=
  fun j => if h : j < b then q ⟨j, h⟩ + own else j - b

public theorem blockWindow_cast {b b' : ℕ} (h : b' = b) (q : Fin b → ℕ) (own : ℕ) :
    blockWindow (fun j => q (j.cast h)) own = blockWindow q own := by
  subst h; rfl

public theorem isPlacement_own (own top : ℕ) : IsPlacement own (top + own) (placement id own (top + own)) :=
  isPlacement_placement (fun _ _ _ _ => id) fun _ h => Nat.lt_add_left _ h

public theorem isPlacement_blockWindow {b top : ℕ} {q : Fin b → ℕ} (lt : ∀ j, q j < top) (inj : Function.Injective q)
    (own : ℕ) : IsPlacement (b + own) (top + own) (placement (blockWindow q own) (b + own) (top + own)) := by
  refine isPlacement_placement (fun i hi j hj e => ?_) fun i hi => ?_ <;> unfold blockWindow at *
  · split at e <;> split at e <;> try omega
    exact congrArg Fin.val (inj (Nat.add_right_cancel e))
  · split
    · exact Nat.add_lt_add_right (lt _) _
    · omega

public theorem placement_blockWindow {win win' : ℕ → ℕ} {b j w : ℕ} (e : ∀ i < b, win' (j + i) = win (j + i) + w)
    (top : ℕ) :
    placement (blockWindow (fun i : Fin b => win (j + i)) w) (b + w) top =
      placement (fun i => if i < b then win' (j + i) else i - b) (b + w) top :=
  placement_congr (fun i _ => by unfold blockWindow; split <;> simp [*]) top

end Crypto.Comp
