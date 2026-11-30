/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Crypto.Lang.Syntax.Args

/-! # Places as intervals of cells

A value of a context is determined by its cells; a place reads and writes an interval of the cells of its variable. -/

namespace Crypto.Lang

variable {α : Type} {f g : ℕ → α} {d : α} {R W Γ : Ctx} {r : R.Val} {w : W.Val} {s t : Shape} {k : Kind}

/-! ## Steps -/

namespace Step

variable (st : Step R W s t)

public theorem offset_add_le : st.offset r w + t.size ≤ s.size := by
  cases st with
  | fst | snd | sized => simp
  | elem i => simpa [Nat.add_mul] using Nat.mul_le_mul_right t.size (Nat.succ_le_of_lt (i.ok r w).2)
  | slice l o => simpa [Nat.add_mul] using Nat.mul_le_mul_right _ (o.ok r w).2
  | iso e => simp [e.size_eq]

theorem get_read (a : ℕ) : st.get r w (s.read f a) = t.read f (a + st.offset r w) := by
  cases st with
  | slice => funext j; simp [Lang.slice, Nat.add_mul, Nat.add_assoc]
  | iso e => exact e.hom_read f a
  | _ => rfl

theorem put_read (a : ℕ)
    (h : ∀ j < s.size, ¬(st.offset r w ≤ j ∧ j < st.offset r w + t.size) → g (a + j) = f (a + j)) :
    st.put r w (s.read f a) (t.read g (a + st.offset r w)) = s.read g a := by
  cases st with
  | fst =>
    exact Prod.ext rfl (Shape.read_congr fun j hj => by
      simpa [Nat.add_assoc] using (h _ (Nat.add_lt_add_left hj _) (by simp)).symm)
  | snd => exact Prod.ext (Shape.read_congr fun j hj => (h _ (Nat.lt_add_right _ hj) (by simp; omega)).symm) rfl
  | elem i =>
    funext i'
    obtain rfl | e := eq_or_ne i' (i.val r w)
    · simp
    · simp only [put, Function.update_of_ne e, Shape.read]
      refine Shape.read_congr fun j hj => ?_
      rw [Nat.add_assoc, h _ (mul_add_lt i'.2 hj) fun ⟨h₁, h₂⟩ => e (Fin.ext ?_)]
      simp only [offset] at h₁ h₂
      have := Nat.lt_of_mul_lt_mul_right (a := t.size) (show i' * t.size < (i.e.eval r w + 1) * t.size by
        rw [Nat.add_mul]; omega)
      have := Nat.lt_of_mul_lt_mul_right (a := t.size) (show i.e.eval r w * t.size < (i' + 1) * t.size by
        rw [Nat.add_mul]; omega)
      simp; omega
  | @slice n s l o =>
    funext i
    simp only [put, splice, Shape.read, offset]
    split
    · congr 1; rw [Nat.add_assoc, ← Nat.add_mul]; congr 2; omega
    · refine Shape.read_congr fun j hj => ?_
      rw [Nat.add_assoc, h _ (mul_add_lt i.2 hj) fun ⟨h₁, h₂⟩ => ‹¬_› ?_]
      simp only [offset, Shape.size, ← Nat.add_mul] at h₁ h₂
      have := Nat.lt_of_mul_lt_mul_right (a := s.size) (show i * s.size < (o.e.eval r w + l) * s.size by omega)
      have := Nat.lt_of_mul_lt_mul_right (a := s.size) (show o.e.eval r w * s.size < (i + 1) * s.size by
        rw [Nat.add_mul]; omega)
      omega
  | iso e =>
    exact e.inv_read g a
  | sized => rfl

public theorem flat_get (x : s.Val α) {j : ℕ} (h : j < t.size) :
    t.flat d (st.get r w x) j = s.flat d x (st.offset r w + j) := by
  conv_lhs => rw [← Shape.read_flat (d := d) x, get_read, Shape.flat_read h, Nat.zero_add]

public theorem flat_put (x : s.Val α) (y : t.Val α) {j : ℕ} (h : j < s.size) :
    s.flat d (st.put r w x y) j =
      if st.offset r w ≤ j ∧ j < st.offset r w + t.size then t.flat d y (j - st.offset r w) else s.flat d x j := by
  let g j := if st.offset r w ≤ j ∧ j < st.offset r w + t.size then t.flat d y (j - st.offset r w) else s.flat d x j
  have hy : t.read g (0 + st.offset r w) = y :=
    (Shape.read_congr fun j hj => by simp [g, hj]).trans (Shape.read_flat (d := d) y)
  conv_lhs => rw [← Shape.read_flat (d := d) x, ← hy,
    st.put_read 0 fun j _ hj => by simp only [g, Nat.zero_add, ite_eq_right hj], Shape.flat_read h, Nat.zero_add]

end Step

/-! ## Paths

`φ` reads the cells of a value, those of data through `c`. -/

namespace Path

variable {β : Type} {k₀ : Kind} (p : Path R W k₀ k) {φ : ∀ k : Kind, k.ValOf α → ℕ → β} {c : α → β}
  (hφ : ∀ s x j, φ (.data s) x j = c (s.flat d x j))

public theorem offset_add_le : p.offset r w + k.size ≤ k₀.size := by
  induction p with
  | nil => simp
  | snoc p st ih => have := st.offset_add_le (r := r) (w := w); simp only [offset, Kind.size] at ih ⊢; omega

include hφ

public theorem flat_get (x : k₀.ValOf α) {j : ℕ} (h : j < k.size) :
    φ k (p.get r w x) j = φ k₀ x (p.offset r w + j) := by
  induction p generalizing j with
  | nil => simp
  | snoc p st ih =>
    have := st.offset_add_le (r := r) (w := w)
    rw [get, hφ, st.flat_get _ h, ← hφ, ih (by simp only [Kind.size] at h ⊢; omega), offset, Nat.add_assoc]

public theorem flat_put (x : k₀.ValOf α) (y : k.ValOf α) {j : ℕ} (h : j < k₀.size) : φ k₀ (p.put r w x y) j =
    if p.offset r w ≤ j ∧ j < p.offset r w + k.size then φ k y (j - p.offset r w) else φ k₀ x j := by
  induction p with
  | nil => exact (ite_eq_left ⟨Nat.zero_le _, (Nat.zero_add _).symm ▸ h⟩).symm
  | snoc p st ih =>
    have := st.offset_add_le (r := r) (w := w)
    rw [put, ih, offset, Kind.size, Kind.size]
    split
    · rw [hφ, st.flat_put _ _ (by omega)]
      split
      · rw [ite_eq_left (by omega), hφ, Nat.sub_sub]
      · rw [ite_eq_right (by omega), ← hφ, p.flat_get hφ _ (by rw [Kind.size]; omega)]; congr 1; omega
    · rw [ite_eq_right (by omega)]

end Path

section
variable {k₀ k₁ : Kind} (p : Path R W k₀ k) (q : Path R W k₁ k₀) (x : k₁.ValOf α)

public theorem Path.offset_after : (p.after q).offset r w = q.offset r w + p.offset r w := by
  induction p <;> simp [Nat.add_assoc, *]

public theorem Path.get_after : (p.after q).get r w x = p.get r w (q.get r w x) := by induction p <;> simp [*]

public theorem Path.put_after (y) : (p.after q).put r w x y = q.put r w x (p.put r w (q.get r w x) y) := by
  induction p <;> simp [get_after, *]

end

/-! ## Variables and places -/

/-- The number that cell `j` of a variable holds. -/
@[expose] public def Kind.flat : (k : Kind) → k.Val → ℕ → ℕ
  | data s, x, j => (s.flat (0 : Word) x j).toNat
  | idx _, x, _ => x.1
  | nat k, _, _ => k

/-- The number that cell `j` of variable `i` holds. -/
@[expose] public def Ctx.flat : {Γ : Ctx} → Γ.Val → (i j : ℕ) → ℕ
  | [], _, _, _ => 0
  | k :: _, g, 0, j => k.flat g.1 j
  | _ :: _, g, i + 1, j => Ctx.flat g.2 i j

/-- The number of cells of variable `i`. -/
@[expose] public def Ctx.sizeAt : Ctx → ℕ → ℕ
  | [], _ => 0
  | k :: _, 0 => k.size
  | _ :: Γ, i + 1 => Ctx.sizeAt Γ i

public theorem Kind.ext_flat {x y : k.Val} (h : ∀ j < k.size, k.flat x j = k.flat y j) : x = y := by
  cases k with
  | data s => exact Shape.ext_flat 0 fun j hj => BitVec.eq_of_toNat_eq (h j hj)
  | idx => exact Fin.ext (h 0 Nat.one_pos)
  | nat => rfl

public theorem Ctx.ext_flat {x y : Γ.Val} (h : ∀ i, ∀ j < Γ.sizeAt i, flat x i j = flat y i j) : x = y := by
  induction Γ with
  | nil => rfl
  | cons k Γ ih => exact Prod.ext (Kind.ext_flat (h 0)) (ih fun i => h (i + 1))

public theorem Var.flat_get (v : Var Γ k) (x : Γ.Val) (j : ℕ) : k.flat (v.get x) j = Ctx.flat x v.ix j := by
  induction v with
  | z => rfl
  | s _ ih => exact ih _

public theorem Var.sizeAt_ix (v : Var Γ k) : Γ.sizeAt v.ix = k.size := by
  induction v with
  | z => rfl
  | s _ ih => exact ih

theorem Var.flat_set (v : Var Γ k) (x : Γ.Val) (y : k.Val) (i j : ℕ) :
    Ctx.flat (v.set x y) i j = if i = v.ix then k.flat y j else Ctx.flat x i j := by
  induction v generalizing i with
  | z => cases i <;> simp [Ctx.flat]
  | s _ ih => cases i <;> simp [Ctx.flat, ih]

public theorem Ctx.exists_var {i j : ℕ} (h : j < Γ.sizeAt i) : ∃ k, ∃ v : Var Γ k, v.ix = i ∧ j < k.size := by
  induction Γ generalizing i with
  | nil => cases h
  | cons k Γ ih =>
    cases i with
    | zero => exact ⟨k, .z, rfl, h⟩
    | succ i => obtain ⟨_, v, e⟩ := ih h; exact ⟨_, .s v, e.imp_left (congrArg (· + 1))⟩

namespace Place

variable (p : Place R W Γ k)

public theorem offset_add_le : p.path.offset r w + k.size ≤ Γ.sizeAt p.v.ix :=
  p.path.offset_add_le.trans_eq p.v.sizeAt_ix.symm

public theorem flat_get (x : Γ.Val) {j : ℕ} (h : j < k.size) :
    k.flat (p.get r w x) j = Ctx.flat x p.v.ix (p.path.offset r w + j) :=
  (p.path.flat_get (c := BitVec.toNat) (d := 0) (fun _ _ _ => rfl) _ h).trans (p.v.flat_get x _)

public theorem flat_put (x : Γ.Val) (y : k.Val) {i j : ℕ} (h : j < Γ.sizeAt i) : Ctx.flat (p.put r w x y) i j =
    if i = p.v.ix ∧ p.path.offset r w ≤ j ∧ j < p.path.offset r w + k.size then k.flat y (j - p.path.offset r w)
    else Ctx.flat x i j := by
  rw [put, Var.flat_set]
  obtain rfl | ne := eq_or_ne i p.v.ix
  · simp only [p.path.flat_put (φ := Kind.flat) (c := BitVec.toNat) (d := 0) (fun _ _ _ => rfl) _ _
      (h.trans_eq p.v.sizeAt_ix), p.v.flat_get, true_and, ite_true]
  · simp [ne]

theorem lt_sizeAt {j : ℕ} (h : j < k.size) : p.path.offset r w + j < Γ.sizeAt p.v.ix := by
  have := p.offset_add_le (r := r) (w := w); omega

public theorem get_congr {g g' : Γ.Val}
    (h : ∀ i, ∀ j < Γ.sizeAt i, (p.span r w).Has i j → Ctx.flat g i j = Ctx.flat g' i j) :
    p.get r w g = p.get r w g' :=
  Kind.ext_flat fun j hj => by
    rw [p.flat_get _ hj, p.flat_get _ hj]
    exact h _ _ (p.lt_sizeAt hj) ⟨rfl, Nat.le_add_right .., Nat.add_lt_add_left hj _⟩

public theorem get_put (g : Γ.Val) (x : k.Val) : p.get r w (p.put r w g x) = x :=
  Kind.ext_flat fun j hj => by rw [p.flat_get _ hj, p.flat_put _ _ (p.lt_sizeAt hj),
    ite_eq_left (by omega), Nat.add_sub_cancel_left]

end Place

/-! ## Arguments written back -/

/-- The cells of `y` with `x` written back are those of `x` at `σ` and those of `y` elsewhere. -/
public theorem Args.flat_put {W' : Ctx} (σ : Args (Place R W W) W') (x : W'.Val) (y : W.Val) {F : ℕ → ℕ → ℕ}
    (inside : ∀ k (v : Var W' k), ∀ j < k.size,
      F (σ.get v).v.ix ((σ.get v).path.offset r w + j) = k.flat (v.get x) j)
    {i j : ℕ} (hj : j < W.sizeAt i)
    (outside : F i j = Ctx.flat y i j ∨ ∃ k, ∃ v : Var W' k, ∃ j' < k.size, i = (σ.get v).v.ix ∧
      j = (σ.get v).path.offset r w + j') : F i j = Ctx.flat (σ.put r w x y) i j := by
  induction σ generalizing y with
  | nil => exact outside.resolve_right fun ⟨_, v, _⟩ => nomatch v
  | cons p σ ih =>
    refine ih x.2 _ (fun k v => inside k (.s v)) ?_
    rw [p.flat_put _ _ hj]
    split
    · rename_i h
      exact .inl (by simpa [h.1, h.2.1] using inside _ .z (j - p.path.offset r w) (by omega))
    · rename_i h
      refine outside.imp_right fun ⟨_, v, j', hj', e⟩ => ?_
      cases v with
      | z => exact (h (by simp at e; omega)).elim
      | s v => exact ⟨_, v, j', hj', e⟩

public theorem Args.flat_put_outside {W' : Ctx} (σ : Args (Place R W W) W') (x : W'.Val) (y : W.Val) {i j : ℕ}
    (hj : j < W.sizeAt i) (h : ∀ k (v : Var W' k), ¬((σ.get v).span r w).Has i j) :
    Ctx.flat (σ.put r w x y) i j = Ctx.flat y i j := by
  induction σ generalizing y with
  | nil => rfl
  | cons p σ ih => rw [put, ih _ _ fun k v => h k (.s v), p.flat_put _ _ hj]; exact ite_eq_right (h _ .z)

public theorem Args.get_put {W' : Ctx} (σ : Args (Place R W W) W') (h : (σ.toList (Place.span r w)).Pairwise Span.Apart)
    (x : W'.Val) (y : W.Val) (v : Var W' k) : (σ.get v).get r w (σ.put r w x y) = v.get x := by
  induction σ generalizing y with
  | nil => cases v
  | cons p σ ih =>
    rw [toList, List.pairwise_cons] at h
    cases v with
    | s v => exact ih h.2 _ _ v
    | z =>
      refine (p.get_congr fun i j hj has => σ.flat_put_outside _ _ hj fun _ v hv => ?_).trans (p.get_put _ _)
      have := h.1 _ (σ.mem_toList.2 ⟨_, v, rfl⟩)
      simp only [Span.Apart, Span.Has] at this hv has; omega

end Crypto.Lang
