/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Crypto.Comp.Eval
public import Crypto.Comp.Trace

/-! # Loops

`forM` runs a computation for each index and passes a state along; without effects it is `Fin.foldl`. -/

namespace Crypto

open ITree

variable {S : Sig} {α β σ τ : Type} {n : ℕ}

/-- `f 0`, then `f 1`, …, passing a state along. -/
@[expose] public def forM (f : Fin n → σ → ITree S σ) (s : σ) : ITree S σ :=
  (List.finRange n).foldr (fun i k s => (f i s).bind k) .done s

@[simp] public theorem forM_zero (f : Fin 0 → σ → ITree S σ) (s : σ) : forM f s = .done s := rfl

public theorem forM_succ (f : Fin (n + 1) → σ → ITree S σ) (s : σ) :
    forM f s = (f 0 s).bind (forM fun i => f i.succ) := by
  simp only [forM, List.finRange_succ, List.foldr_cons, List.foldr_map]; rfl

public theorem forM_succ_last (f : Fin (n + 1) → σ → ITree S σ) (s : σ) :
    forM f s = (forM (fun i => f i.castSucc) s).bind (f (.last n)) := by
  induction n generalizing s with
  | zero => simp [forM_succ, funext (forM_zero _)]
  | succ n ih => rw [forM_succ, forM_succ (fun i => f i.castSucc), bind_assoc]; exact congrArg _ (funext (ih _))

@[simp] public theorem forM_done (f : Fin n → σ → σ) (s : σ) :
    forM (S := S) (fun i s => .done (f i s)) s = .done (Fin.foldl n (fun s i => f i s) s) := by
  induction n generalizing s with
  | zero => simp
  | succ n ih => rw [forM_succ, done_bind, ih, Fin.foldl_succ]

variable {f : Fin n → σ → ITree S σ} {s : σ}

/-- The invariant rule: `I i` holds of the events and the state before round `i`. -/
public theorem all_forM (I : ℕ → List (Event S) → σ → Prop) (start : I 0 [] s)
    (round : ∀ (i : Fin n) es s, I i es s → (f i s).All fun es' => I (i + 1) (es ++ es')) : (forM f s).All (I n) := by
  induction n with
  | zero => exact .done start
  | succ n ih =>
    rw [forM_succ_last, all_bind]
    exact (ih fun i => round i.castSucc).mono (round (.last n))

/-- A loop on states of the form `e t` that each round keeps. -/
public theorem forM_map {g : Fin n → τ → ITree S τ} (e : τ → σ) (h : ∀ i t, f i (e t) = (g i t).map e) (t : τ) :
    forM f (e t) = (forM g t).map e := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih => simp [forM_succ, h, funext (ih fun i => h i.succ)]

/-- The invariant rule for a loop whose rounds have no effect where the invariant holds. -/
public theorem forM_inv (I : ℕ → σ → Prop) (start : I 0 s)
    (round : ∀ (i : Fin n) s, I i s → ∃ s', f i s = .done s' ∧ I (i + 1) s') : ∃ s', forM f s = .done s' ∧ I n s' := by
  induction n with
  | zero => exact ⟨s, rfl, start⟩
  | succ n ih =>
    obtain ⟨s', e, h⟩ := ih fun i => round i.castSucc
    rw [forM_succ_last, e]; exact round (.last n) s' h

/-- A loop whose rounds have no effect on the states `g i` it passes through. -/
public theorem forM_eq (g : ℕ → σ) {t : σ} (start : s = g 0) (round : ∀ i : Fin n, f i (g i) = .done (g (i + 1)))
    (finish : g n = t) : forM f s = .done t :=
  have ⟨_, e, h⟩ := forM_inv (fun i s => s = g i) start fun i _ h => ⟨_, h ▸ round i, rfl⟩
  finish ▸ h ▸ e

/-- A pass over a vector `z` kept in the state `e z i`: round `i` replaces `x i` by `y i`. -/
public theorem forM_pass {x y : Fin n → α} (e : (Fin n → α) → ℕ → σ) (start : s = e x 0)
    (round : ∀ i z, z i = x i → f i (e z i) = .done (e (Function.update z i (y i)) (i + 1))) :
    forM f s = .done (e y n) :=
  forM_eq (fun k => e (fun j => if j < k then y j else x j) k) (by simpa using start)
    (fun i => by rw [round _ _ (by simp)]; congr 2; funext j; grind) (by simp)

/-! ## Loops that end early -/

section Until

variable {c : Fin n → σ → Prop}

open Classical in
/-- `forM f` up to the first round `i` before which `c i` holds. -/
@[expose] public noncomputable def forUntil (c : Fin n → σ → Prop) (f : Fin n → σ → ITree S σ) (s : σ) : ITree S σ :=
  (List.finRange n).foldr (fun i k s => if c i s then .done s else (f i s).bind k) .done s

public theorem forUntil_succ (c : Fin (n + 1) → σ → Prop) (f : Fin (n + 1) → σ → ITree S σ) (s : σ)
    [Decidable (c 0 s)] : forUntil c f s =
      if c 0 s then .done s else (f 0 s).bind (forUntil (fun i => c i.succ) fun i => f i.succ) := by
  simp only [forUntil, List.finRange_succ, List.foldr_cons, List.foldr_map]; congr

/-- If the condition, once met, is met in the later rounds, these rounds may as well be skipped. -/
public theorem forUntil_eq_forM [∀ i s, Decidable (c i s)] (mono : ∀ i j s, i ≤ j → c i s → c j s) :
    forUntil c f s = forM (fun i s => if ¬c i s then f i s else .done s) s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [forUntil_succ, forM_succ]
    by_cases h : c 0 s <;> simp only [h, ite_true, ite_false, not_true, not_false_eq_true, done_bind]
    · exact (forM_eq (fun _ => s) rfl (fun i => ite_eq_right (not_not_intro (mono 0 _ s i.succ.zero_le h))) rfl).symm
    · exact congrArg _ (funext fun _ => ih fun i j s h => mono _ _ s (Fin.succ_le_succ_iff.2 h))

public theorem forUntil_const (c : σ → Prop) [DecidablePred c] :
    forUntil (fun _ => c) f s = forM (fun i s => if ¬c s then f i s else .done s) s :=
  forUntil_eq_forM fun _ _ _ _ => id

end Until

/-! ## Loops that end on a condition -/

section While

variable {c : σ → Bool} {f : σ → ITree S σ} {N : ℕ}

/-- Run `f` while `c` holds, at most `N` times. -/
@[expose] public def whileM (c : σ → Bool) (f : σ → ITree S σ) : (N : ℕ) → σ → ITree S σ
  | 0, s => .done s
  | N + 1, s => if c s then (f s).bind (whileM c f N) else .done s

/-- The loop ends by its condition within `N` rounds. -/
public abbrev EndsWithin (c : σ → Bool) (f : σ → ITree S σ) (N : ℕ) (s : σ) : Prop :=
  (whileM c f N s).All fun _ s' => c s' = false

public theorem whileM_of_false (h : c s = false) : whileM c f N s = .done s := by cases N <;> simp [whileM, h]

public theorem whileM_succ (h : c s = true) : whileM c f (N + 1) s = (f s).bind (whileM c f N) := by simp [whileM, h]

public theorem whileM_eq_forUntil : whileM c f N s = forUntil (n := N) (fun _ s => ¬c s) (fun _ => f) s := by
  induction N generalizing s with
  | zero => rfl
  | succ N ih => rw [whileM, forUntil_succ, ite_not, funext @ih]

/-- The invariant rule with a variant. -/
public theorem all_whileM (I : List (Event S) → σ → Prop) (v : σ → ℕ)
    (round : ∀ es s, I es s → c s → (f s).All fun es' s' => I (es ++ es') s' ∧ v s' < v s) {es : List (Event S)}
    (start : I es s) (hv : v s ≤ N) : (whileM c f N s).All fun es' s' => I (es ++ es') s' ∧ c s' = false := by
  induction N generalizing es s with
  | zero =>
    refine .done ⟨by simpa using start, Bool.eq_false_iff.2 fun hc => ?_⟩
    obtain ⟨_, _, hp⟩ := (round es s start hc).exists_path
    have := ((round es s start hc).path hp).2; omega
  | succ N ih =>
    rw [whileM]; split
    · exact all_bind.2 <| (round es s start ‹_›).mono fun _ _ h => by
        simpa only [List.append_assoc] using ih h.1 (by omega)
    · exact .done ⟨by simpa using start, by simp [*]⟩

/-- A decreasing variant bounds the number of rounds. -/
public theorem EndsWithin.of_variant (v : σ → ℕ) (round : ∀ s, c s → (f s).All fun _ s' => v s' < v s)
    (hv : v s ≤ N) : EndsWithin c f N s :=
  (all_whileM (fun _ _ => True) v (fun _ s _ h => (round s h).mono fun _ _ h => ⟨trivial, h⟩) (es := []) trivial
    hv).mono fun _ _ h => h.2

public theorem EndsWithin.step {s' es} (h : EndsWithin c f (N + 1) s) (hc : c s = true) (hp : (f s).Path es s') :
    EndsWithin c f N s' := by
  rw [EndsWithin, whileM_succ hc, all_bind] at h; exact h.path hp

end While

/-! ## Repetition -/

/-- `t` run `n` times, the results in order. -/
@[expose] public def replicateM (t : ITree S α) : (n : ℕ) → ITree S (Fin n → α)
  | 0 => .done nofun
  | n + 1 => (replicateM t n).bind fun x => t.map (Fin.snoc x)

public theorem forM_update (t : ITree S α) (f : α → β) (y : Fin n → β) :
    forM (fun i (s : (Fin n → β) × Unit) => t.map fun r => (Function.update s.1 i (f r), s.2)) (y, ()) =
      (replicateM t n).map fun r => (fun i => f (r i), ()) := by
  induction n with
  | zero => exact congrArg ITree.done (Subsingleton.elim ..)
  | succ n ih =>
    rw [forM_succ_last, ← Fin.snoc_init_self y]
    refine (congrArg (ITree.bind · _) (forM_map (fun s => (Fin.snoc (α := fun _ => β) s.1 (y (.last n)), s.2))
      (g := fun i (s : (Fin n → β) × Unit) => t.map fun r => (Function.update s.1 i (f r), s.2))
      (fun _ _ => ?_) (Fin.init y, ()))).trans ?_
    · simp
    · simp [ih, replicateM, Fin.comp_snoc, ← Function.comp_def f, Fin.update_snoc_last (α := fun _ => β)]

/-! ## Loops of computations -/

namespace Comp

variable {Ω Ξ : Type} {Θ : QSig Ω Ξ} {f : Fin n → σ → Comp Θ σ}

/-- What commutes with returning and sequencing commutes with loops. -/
theorem forUntil_hom {Ω' Ξ' : Type} {Θ' : QSig Ω' Ξ'} {F : Comp Θ σ → Comp Θ' σ} (done : ∀ s, F (.done s) = .done s)
    (bind : ∀ t k, F (t.bind k) = (F t).bind fun s => F (k s)) (c : Fin n → σ → Prop) (s : σ) :
    F (forUntil c f s) = forUntil c (fun i s => F (f i s)) s := by
  classical
  induction n generalizing s with
  | zero => exact done s
  | succ n ih => simp only [forUntil_succ, apply_ite F, bind, done, ih]

public theorem mapNames_forUntil {Ω' Ξ' : Type} {Θ' : QSig Ω' Ξ'} (φ : Θ.Hom Θ') (c : Fin n → σ → Prop) (s : σ) :
    mapNames φ (forUntil c f s) = forUntil c (fun i s => mapNames φ (f i s)) s :=
  forUntil_hom (fun _ => rfl) (mapNames_bind φ) c s

public theorem mapNames_forM {Ω' Ξ' : Type} {Θ' : QSig Ω' Ξ'} (φ : Θ.Hom Θ') (s : σ) :
    mapNames φ (forM f s) = forM (fun i s => mapNames φ (f i s)) s := by
  simpa [forUntil_const] using mapNames_forUntil (f := f) φ (fun _ _ => False) s

public theorem rename_forUntil (ρ : ℕ → ℕ) (c : Fin n → σ → Prop) (s : σ) :
    rename ρ (forUntil c f s) = forUntil c (fun i s => rename ρ (f i s)) s :=
  forUntil_hom (fun _ => rfl) (rename_bind ρ) c s

public theorem rename_whileM (ρ : ℕ → ℕ) (c : σ → Bool) (f : σ → Comp Θ σ) (N : ℕ) (s : σ) :
    rename ρ (whileM c f N s) = whileM c (fun s => rename ρ (f s)) N s := by
  simp only [whileM_eq_forUntil, rename_forUntil]

public theorem _root_.Crypto.EndsWithin.rename {c : σ → Bool} {f : σ → Comp Θ σ} {N : ℕ} {s : σ}
    (h : EndsWithin c f N s) (ρ : ℕ → ℕ) : EndsWithin c (fun s => rename ρ (f s)) N s := by
  rw [EndsWithin, ← rename_whileM]; exact all_rename.2 h

/-- A loop is simulated round by round. -/
public theorem simulate_forM {Ω' Ξ' τ : Type} {Θ' : QSig Ω' Ξ'} (H : Handler Θ Θ' τ) {w : ℕ}
    (h : ∀ i s, (f i s).Scoped w) (s : σ) (u : τ) :
    simulate H w (forM f s) u = forM (fun i x => simulate H w (f i x.1) x.2) (s, u) := by
  induction n generalizing s u with
  | zero => rfl
  | succ n ih => simp only [forM_succ, simulate_bind (h 0 s), ih fun i => h i.succ]

/-- A simulation of a loop by a fold. -/
public theorem eval_forM_rel {τ : Type} {O} {g : τ → Fin n → τ} (I : ℕ → σ → τ → Prop)
    (round : ∀ (i : Fin n) s s' u, I i s u → (f i s).eval O = some s' → I (i + 1) s' (g u i)) {s s' u} (start : I 0 s u)
    (h : eval O (forM f s) = some s') : I n s' (Fin.foldl n g u) := by
  induction n generalizing I s u with
  | zero => cases h; simpa using start
  | succ n ih =>
    rw [forM_succ, eval_bind, Option.bind_eq_some_iff] at h
    obtain ⟨s₁, h₁, h⟩ := h
    rw [Fin.foldl_succ]
    exact ih (fun i => I (i + 1)) (fun i => round i.succ) (round 0 _ _ _ start h₁) h

public theorem classical_replicateM {t : Comp Θ α} (ht : t.Classical) (n : ℕ) : Classical (replicateM t n) := by
  induction n with
  | zero => trivial
  | succ n ih => exact ih.bind fun _ => classical_map.2 ht

end Comp

end Crypto
