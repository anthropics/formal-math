/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.Stages.Rules.Hom

/-! # Segments taken apart and put together; deferred measurements -/

public section

namespace QL

open Matrix Staged Function

namespace Acts

variable {G Λ ι Θ X X₀ : Type} {O : Acts G Λ ι} {rev strict : Prop} {l : List G} {A B : X → Type} {A₀ B₀ : X₀ → Type}
  {φ : X₀ → X} {e : ∀ x, A₀ x → A (φ x)} {e' : ∀ x, B₀ x → B (φ x)} {E : ∀ x, Staged (A x) (B x)}
  {lay : Layout (Θ × Λ) A} {lay' : Layout (Θ × Λ) B}

/-- Some of the controls and basis states, under other names. -/
theorem Applies.narrow {U : ∀ x, Matrix (B x) (A x) ℂ} {U₀ : ∀ x, Matrix (B₀ x) (A₀ x) ℂ}
    (h : O.Applies l U lay lay' strict) (tgt : Injective (Sigma.map φ e'))
    (eq : ∀ x a b, U (φ x) (e' x b) (e x a) = U₀ x b a)
    (out : ∀ x a b, b ∉ Set.range (e' x) → U (φ x) b (e x a) = 0) :
    O.Applies l U₀ (fun a => lay (a.map φ e)) (fun b => lay' (b.map φ e')) strict := by
  refine ⟨h.apart.comp tgt, fun x a y hy => ?_, fun s _ => h.plain s _⟩
  obtain ⟨F, z, supp, mem, run⟩ := h.run (φ x) (e x a) y hy
  refine ⟨F.preimage (e' x) (tgt.of_sigma_map x).injOn, fun b => z (e' x b),
    fun b hb => Finset.mem_preimage.2 (supp _ (eq x a b ▸ hb)), fun b hb => mem _ (Finset.mem_preimage.1 hb), ?_⟩
  simp only [run, ← eq]
  exact (Finset.sum_preimage _ _ _ (fun b => U (φ x) b (e x a) • Amp.ket (z b)) fun b _ off => by
    rw [out x a b off, zero_smul]).symm

open Classical in
theorem Applies.narrow_one {lay' : Layout (Θ × Λ) A} (h : O.Applies l (fun _ => 1) lay lay' strict)
    (inj : Injective (Sigma.map φ e)) :
    O.Applies l (fun _ => 1) (fun a => lay (a.map φ e)) (fun b => lay' (b.map φ e)) strict :=
  h.narrow inj (fun x _ _ => by simp [one_apply, (inj.of_sigma_map x).eq_iff])
    fun _ a _ off => one_apply_ne fun same => off ⟨a, same.symm⟩

theorem _root_.QL.Compiles.of_isEmpty (h : IsEmpty X := by infer_instance) : Compiles (O.hardware Θ rev) l E lay lay' :=
  Subsingleton.elim (fun x => step (0 : Matrix (B x) (A x) ℂ)) E ▸
    .step ⟨⟨fun b => isEmptyElim b.1, isEmptyElim, fun _ a => isEmptyElim a.1⟩,
      fun _ => ⟨fun b => isEmptyElim b.1, isEmptyElim, fun _ b => isEmptyElim b.1⟩⟩

/-- A layout for the controls `φ x`; the other controls do not occur. -/
private theorem exists_extend (inj : φ.Injective) (part : Layout (Θ × Λ) fun x => A (φ x)) :
    ∃ all : Layout (Θ × Λ) A, (fun a : Σ x, A (φ x) => all ⟨φ a.1, a.2⟩) = part ∧
      ∀ a, a.1 ∉ Set.range φ → all a = none :=
  ⟨extend (fun a : Σ x, A (φ x) => ⟨φ a.1, a.2⟩) part fun _ => none, extend_comp (sigma_injective inj) ..,
    fun _ off => extend_apply' _ _ _ fun ⟨u, same⟩ => off ⟨u.1, congrArg Sigma.fst same⟩⟩

theorem _root_.QL.Compiles.of_seq (h : Compiles (O.hardware Θ rev) l E lay lay') {M : X → Type}
    {D : ∀ x, Staged (A x) (M x)} {D' : ∀ x, Staged (M x) (B x)} (same : ∀ x, E x = D x ⨾ D' x) :
    ∃ l₁ l₂ mid, l = l₁ ++ l₂ ∧
      Compiles (O.hardware Θ rev) l₁ D lay mid ∧ Compiles (O.hardware Θ rev) l₂ D' mid lay' := by
  induction h with
  | step | holds | only | measured | ctl | named | guarded | settled =>
    exact ⟨_, [], fun _ => none, (List.append_nil _).symm, .of_isEmpty ⟨fun x => by cases same x⟩,
      .of_isEmpty ⟨fun x => by cases same x⟩⟩
  | @seq _ _ _ _ M₀ _ first second _ _ _ h h' =>
    obtain rfl : M₀ = M := funext fun x => by injection same x
    obtain rfl : first = D := funext fun x => by injection same x
    obtain rfl : second = D' := funext fun x => by injection same x
    exact ⟨_, _, _, rfl, h, h'⟩
  | before h _ ih =>
    obtain ⟨_, _, _, rfl, h₁, h₂⟩ := ih same
    exact ⟨_, _, _, (List.append_assoc ..).symm, .before h h₁, h₂⟩
  | after _ h ih =>
    obtain ⟨_, _, _, rfl, h₁, h₂⟩ := ih same
    exact ⟨_, _, _, List.append_assoc .., h₁, .after h₂ h⟩
  | occurring φ inj _ src tgt ih =>
    obtain ⟨_, _, part, rfl, h₁, h₂⟩ := ih fun x => same (φ x)
    obtain ⟨mid, rfl, off⟩ := exists_extend inj part
    exact ⟨_, _, mid, rfl, .occurring φ inj h₁ src off, .occurring φ inj h₂ off tgt⟩

private theorem _root_.QL.Staged.Single.adj {A B : Type} {C : Staged A B} (h : C.Single) : C.adj.Single := by
  cases C <;> exact h

/-- The segments for one step, or for a value that is held, are put together. -/
theorem of_step (twice : ∀ l, O.run (O.adj (O.adj l)) = O.run l) (h : Compiles (O.hardware Θ rev) l E lay lay')
    (same : ∀ x, (E x).Single) (forth : ∀ x a, ∃ b, (E x).mat b a ≠ 0)
    (back : rev → ∀ x b, ∃ a, (E x).mat b a ≠ 0) :
    (O.hardware Θ rev).applies l (fun x => (E x).mat) lay lay' := by
  have one {rev X} {A B : X → Type} {l} {E : ∀ x, Staged (A x) (B x)} {lay lay'}
      (h : Compiles (O.hardware Θ rev) l E lay lay')
      (same : ∀ x, (E x).Single) (alive : ∀ x a, ∃ b, (E x).mat b a ≠ 0) :
      O.Applies l (fun x => (E x).mat) lay lay' := by
    refine ⟨(fuse_forward h).apart, (fuse_forward h).run, ?_⟩
    induction h with
    | only | measured | seq | ctl | named | guarded | settled => exact fun _ a => (same a.1).elim
    | holds h => exact h.1 ▸ fun _ _ _ => nofun
    | step h => exact h.1.plain
    | before h c ih =>
      exact (h.1.append ⟨(fuse_forward c).apart, (fuse_forward c).run, ih same alive⟩ fun _ _ a => ⟨a, by simp⟩).plain
    | after c h ih =>
      exact (Applies.append ⟨(fuse_forward c).apart, (fuse_forward c).run, ih same alive⟩ h.1
        fun _ => alive).plain
    | occurring φ _ _ src _ ih =>
      rintro s ⟨x, a⟩ occ
      obtain ⟨u, rfl⟩ : x ∈ Set.range φ := by_contra fun n => by simp [src ⟨x, a⟩ n] at occ
      exact ih (fun x => same (φ x)) (fun x => alive (φ x)) s ⟨u, a⟩ occ
  refine ⟨one h same forth, fun r => ?_⟩
  simpa using one ((h.forget fun _ => r).adj twice) (fun x => (same x).adj) (by simpa using back r)

/-- The controlled circuits, or the value that is held. -/
private def parts : {A B : Type} → Staged A B →
    Option ((Σ (K : Type) (S T : K → Type), ∀ k, Staged (S k) (T k)) ⊕ Σ A : Type, ULift.{1} (A → BinaryTree))
  | _, _, .ctl C => some (.inl ⟨_, _, _, C⟩)
  | _, _, .holds v => some (.inr ⟨_, ⟨v⟩⟩)
  | _, _, _ => none

private theorem parts_eq {A B A' B' : Type} {C : Staged A B} {C' : Staged A' B'} (hA : A = A') (hB : B = B')
    (same : C ≍ C') : parts C = parts C' := by
  subst hA hB
  rw [eq_of_heq same]

theorem of_ctl (h : Compiles (O.hardware Θ False) l E lay lay') {K : X → Type} {S T : ∀ x, K x → Type}
    {D : ∀ x k, Staged (S x k) (T x k)} (hA : A = fun x => Σ k, S x k) (hB : B = fun x => Σ k, T x k)
    (same : ∀ x, E x ≍ ctl (D x)) {lay₁ : Layout (Θ × Λ) fun x => Σ k, S x k}
    {lay₁' : Layout (Θ × Λ) fun x => Σ k, T x k} (src : lay ≍ lay₁) (tgt : lay' ≍ lay₁') :
    Compiles (O.hardware Θ False) l (fun y : Σ x, K x => D y.1 y.2) (fun a => lay₁ ⟨a.1.1, a.1.2, a.2⟩)
      fun b => lay₁' ⟨b.1.1, b.1.2, b.2⟩ := by
  have inj {X : Type} {K : X → Type} {S : ∀ x, K x → Type} :
      Injective (Sigma.map (β₂ := fun x => Σ k, S x k) Sigma.fst fun (y : Σ x, K x) (a : S y.1 y.2) => ⟨y.2, a⟩) := by
    rintro ⟨⟨_, _⟩, _⟩ ⟨⟨_, _⟩, _⟩ ⟨⟩
    rfl
  induction h with
  | step | holds | only | measured | named | guarded | seq | settled =>
    exact .of_isEmpty ⟨fun y => nomatch parts_eq (congrFun hA y.1) (congrFun hB y.1) (same y.1)⟩
  | @ctl _ _ K₀ S₀ T₀ C _ _ h =>
    have data x : (⟨_, _, _, C x⟩ : Σ (K : Type) (S T : K → Type), ∀ k, Staged (S k) (T k)) = ⟨_, _, _, D x⟩ :=
      Sum.inl.inj (Option.some.inj (parts_eq (congrFun hA x) (congrFun hB x) (same x)))
    obtain rfl : K₀ = K := funext fun x => congrArg Sigma.fst (data x)
    obtain rfl : S₀ = S := funext fun x => congrArg Sigma.fst (eq_of_heq (Sigma.mk.inj (data x)).2)
    obtain rfl : T₀ = T := funext fun x =>
      congrArg Sigma.fst (eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj (data x)).2)).2)
    obtain rfl : C = D := funext fun x => by injection eq_of_heq (same x)
    exact eq_of_heq src ▸ eq_of_heq tgt ▸ h
  | before h _ ih =>
    subst hA hB
    exact eq_of_heq src ▸ .before ⟨h.1.narrow_one inj, False.elim⟩ (ih rfl rfl same .rfl tgt)
  | after _ h ih =>
    subst hA hB
    exact eq_of_heq tgt ▸ .after (ih rfl rfl same src .rfl) ⟨h.1.narrow_one inj, False.elim⟩
  | occurring φ inj' _ none none' ih =>
    subst hA hB
    obtain rfl := eq_of_heq src
    obtain rfl := eq_of_heq tgt
    refine .occurring (fun y : Σ x, K (φ x) => ⟨φ y.1, y.2⟩) (sigma_injective inj')
      (ih rfl rfl (fun x => same (φ x)) .rfl .rfl) (fun a off => none _ ?_) fun a off => none' _ ?_
    all_goals
      obtain ⟨⟨_, k⟩, _⟩ := a
      rintro ⟨x, rfl⟩
      exact off ⟨⟨x, k⟩, rfl⟩

end Acts

namespace Compiles

variable {G Λ ι Θ : Type} {O : Acts G Λ ι} {rev : Prop} {l : List G} {X : Type} {A B C : X → Type}
  {lay : Layout (Θ × Λ) A} {lay' : Layout (Θ × Λ) B}

/-- The measurements are deferred. -/
theorem defer {O' : Acts G Λ ι} [O'.Plain] [O'.Defers] {C : ∀ x, Staged (A x) (B x)}
    (h : Compiles (O.hardware Θ False) l C lay lay') (act : O.act = O'.act := by rfl)
    (row : O.row = O'.row := by rfl) (bit : O.bit = O'.bit := by rfl) (rest : O.rest = O'.rest := by rfl)
    (writes : O'.writes = none ∨ O.writes = O'.writes := by first | exact .inr rfl | exact .inl rfl) :
    Compiles (O'.hardware Θ False) l C lay lay' :=
  h.same (.lax (.same bit.symm row.symm rest.symm) (fun _ _ _ _ => by simp [act, Acts.run]) nofun fun c hc =>
    writes.elim (fun blind => nomatch blind ▸ hc) fun same => ⟨c, same ▸ hc, fun _ _ => by simp⟩)

open Classical in
/-- The segments for a stage that does nothing are put together. -/
theorem of_idle (twice : ∀ l, O.run (O.adj (O.adj l)) = O.run l) {lay' : Layout (Θ × Λ) A}
    {D : ∀ x, Staged (A x) (A x)} (h : Compiles (O.hardware Θ rev) l D lay lay') (single : ∀ x, (D x).Single)
    (idle : ∀ x, (D x).mat = 1) : (O.hardware Θ rev).applies l (fun _ => 1) lay lay' := by
  simpa only [idle] using Acts.of_step twice h single (fun _ a => ⟨a, by simp [idle]⟩) fun _ _ a => ⟨a, by simp [idle]⟩

/-- Brackets do not matter. -/
theorem assoc {E : X → Type} {lay' : Layout (Θ × Λ) E} {D : ∀ x, Staged (A x) (B x)}
    {D' : ∀ x, Staged (B x) (C x)} {D'' : ∀ x, Staged (C x) (E x)}
    (h : Compiles (O.hardware Θ rev) l (fun x => D x ⨾ D' x ⨾ D'' x) lay lay') :
    Compiles (O.hardware Θ rev) l (fun x => (D x ⨾ D' x) ⨾ D'' x) lay lay' := by
  obtain ⟨_, _, _, rfl, h₁, h⟩ := h.of_seq fun _ => rfl
  obtain ⟨_, _, _, rfl, h₂, h₃⟩ := h.of_seq fun _ => rfl
  exact List.append_assoc .. ▸ (h₁.seq h₂).seq h₃

end Compiles

end QL
