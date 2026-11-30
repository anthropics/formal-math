/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.Quantum.Stages.Rules.Mat
public import QL.Quantum.Stages.Rules.Basic

/-! # A circuit on some of the basis states of its registers -/

public section

namespace QL

open Matrix Function Staged

/-- `U₀` is `U` on the basis states `e a`, which it maps into the span of the `e' b`; no other basis state reaches
them. -/
structure Restricts {A₀ B₀ A B : Type} (e : A₀ → A) (e' : B₀ → B) (U₀ : Matrix B₀ A₀ ℂ)
    (U : Matrix B A ℂ) : Prop where
  src : e.Injective
  tgt : e'.Injective
  eq : ∀ b a, U (e' b) (e a) = U₀ b a
  out : ∀ b a, b ∉ Set.range e' → U b (e a) = 0
  into : ∀ b a, a ∉ Set.range e → U (e' b) a = 0

/-- `C₀` is `C`, stage by stage, on the basis states `e a`. -/
inductive Staged.Along : {A₀ B₀ A B : Type} → (A₀ → A) → (B₀ → B) → Staged A₀ B₀ → Staged A B → Prop
  | step {A₀ B₀ A B} {e : A₀ → A} {e' : B₀ → B} {U₀ U} : Restricts e e' U₀ U → Along e e' (step U₀) (step U)
  | holds {A₀ A} {e : A₀ → A} {v₀ v} : e.Injective → (∀ a, v (e a) = v₀ a) → Along e e (holds v₀) (holds v)
  | only {A₀ A} {e : A₀ → A} {v₀ v alike₀ alike} : e.Injective → (∀ a, v (e a) = v₀ a) →
      (∀ a a', alike (e a) (e a') ↔ alike₀ a a') → Along e e (only v₀ alike₀) (only v alike)
  | measured {A₀ A} {e : A₀ → A} {v₀ v} : e.Injective → (∀ a, v (e a) = v₀ a) → Along e e (measured v₀) (measured v)
  | seq {A₀ B₀ C₀ A B C} {e : A₀ → A} {e' : B₀ → B} {e'' : C₀ → C} {first₀ second₀ first second} :
      Along e e' first₀ first → Along e' e'' second₀ second → Along e e'' (first₀ ⨾ second₀) (first ⨾ second)
  | ctl {K₀ K} {A₀ B₀ : K₀ → Type} {A B : K → Type} {φ : K₀ → K} {e : ∀ k, A₀ k → A (φ k)} {e' : ∀ k, B₀ k → B (φ k)}
      {C₀ : ∀ k, Staged (A₀ k) (B₀ k)} {C : ∀ k, Staged (A k) (B k)} : φ.Injective →
      (∀ k, Along (e k) (e' k) (C₀ k) (C (φ k))) → Along (Sigma.map φ e) (Sigma.map φ e') (ctl C₀) (ctl C)
  | named {A₀ B₀ A B} {e : A₀ → A} {e' : B₀ → B} {n C₀ C} : Along e e' C₀ C → Along e e' (named n C₀) (named n C)
  | guarded {A₀ B₀ A B} {e : A₀ → A} {e' : B₀ → B} {v₀ v₀' v v' C₀ C} : (∀ a, v (e a) = v₀ a) →
      (∀ b, v' (e' b) = v₀' b) → Along e e' C₀ C → Along e e' (guarded v₀ v₀' C₀) (guarded v v' C)
  | settled {A₀ B₀ A B} {e : A₀ → A} {e' : B₀ → B} {C₀ C} : Along e e' C₀ C → Along e e' (settled C₀) (settled C)

variable {A₀ B₀ A B A₀' B₀' A' B' K₀ K : Type} {e : A₀ → A} {e' : B₀ → B} {d : A₀' → A'} {d' : B₀' → B'}

theorem Restricts.adj {U₀ U} (h : Restricts e e' U₀ U) : Restricts e' e U₀ᴴ Uᴴ :=
  ⟨h.tgt, h.src, fun a b => congrArg star (h.eq b a), fun a b ha => star_eq_zero.2 (h.into b a ha),
    fun a b hb => star_eq_zero.2 (h.out b a hb)⟩

open Classical in
theorem Restricts.one (inj : e.Injective) : Restricts e e 1 1 :=
  ⟨inj, inj, fun _ _ => by simp [one_apply, inj.eq_iff], fun _ a h => one_apply_ne fun eq => h ⟨a, eq.symm⟩,
    fun b _ h => one_apply_ne fun eq => h ⟨b, eq⟩⟩

private theorem finsum_eq_finsum_range {f : A → ℂ} (off : ∀ a ∉ Set.range e, f a = 0) (inj : e.Injective) :
    ∑ᶠ a, f a = ∑ᶠ a, f (e a) := by
  have sub : support f ⊆ Set.range e := fun a ha => by_contra fun out => ha (off a out)
  rw [← finsum_mem_range inj, ← finsum_mem_inter_support, Set.inter_eq_right.2 sub, finsum_mem_support]

namespace Staged.Along

variable {C₀ : Staged A₀ B₀} {C : Staged A B}

/-- The operators are related in the same way. -/
theorem mat (h : Along e e' C₀ C) : Restricts e e' C₀.mat C.mat := by
  classical
  induction h with
  | step h => exact h
  | holds inj | only inj | measured inj => simpa only [mat_holds, mat_only, mat_measured] using Restricts.one inj
  | @seq _ _ _ _ _ _ _ d _ _ _ _ _ _ _ ih ih' =>
    refine ⟨ih.src, ih'.tgt, fun c a => ?_, fun c a hc => finsum_eq_zero_of_forall_eq_zero fun b => ?_,
      fun c a ha => finsum_eq_zero_of_forall_eq_zero fun b => ?_⟩
    · refine (finsum_eq_finsum_range (fun b hb => mul_eq_zero_of_right _ (ih.out b a hb)) ih.tgt).trans ?_
      exact finsum_congr fun b => by rw [ih.eq, ih'.eq]
    · by_cases mem : b ∈ Set.range d
      · obtain ⟨b, rfl⟩ := mem
        exact mul_eq_zero_of_left (ih'.out c b hc) _
      · exact mul_eq_zero_of_right _ (ih.out b a mem)
    · by_cases mem : b ∈ Set.range d
      · obtain ⟨b, rfl⟩ := mem
        exact mul_eq_zero_of_right _ (ih.into b a ha)
      · exact mul_eq_zero_of_left (ih'.into c b mem) _
  | ctl inj _ ih =>
    simp only [mat_ctl]
    refine ⟨inj.sigma_map fun k => (ih k).src, inj.sigma_map fun k => (ih k).tgt, fun ⟨k', b⟩ ⟨k, a⟩ => ?_,
      fun ⟨k', b⟩ ⟨k, a⟩ hb => ?_, fun ⟨k', b⟩ ⟨k, a⟩ ha => ?_⟩
    · obtain rfl | ne := eq_or_ne k' k
      · exact (blockDiagonal'_apply_eq ..).trans (((ih _).eq b a).trans (by rw [blockDiagonal'_apply_eq]))
      · exact (blockDiagonal'_apply_ne _ _ _ (inj.ne ne)).trans (blockDiagonal'_apply_ne _ _ _ ne).symm
    · by_contra ne
      obtain rfl := by_contra fun differ => ne (blockDiagonal'_apply_ne _ _ _ differ)
      exact ne ((blockDiagonal'_apply_eq ..).trans ((ih k).out b a fun ⟨b₀, eq⟩ => hb ⟨⟨k, b₀⟩, eq ▸ rfl⟩))
    · by_contra ne
      obtain rfl := by_contra fun differ => ne (blockDiagonal'_apply_ne _ _ _ differ)
      exact ne ((blockDiagonal'_apply_eq ..).trans ((ih k').into b a fun ⟨a₀, eq⟩ => ha ⟨⟨k', a₀⟩, eq ▸ rfl⟩))
  | named _ ih | guarded _ _ _ ih | settled _ ih => exact ih

theorem src (h : Along e e' C₀ C) : e.Injective := h.mat.src

theorem tgt (h : Along e e' C₀ C) : e'.Injective := h.mat.tgt

theorem refl (C : Staged A B) : Along id id C C := by
  induction C with
  | step U => exact .step ⟨injective_id, injective_id, fun _ _ => rfl, by simp, by simp⟩
  | holds v => exact .holds injective_id fun _ => rfl
  | measured v => exact .measured injective_id fun _ => rfl
  | only => exact .only injective_id (fun _ => rfl) fun _ _ => .rfl
  | seq _ _ ih ih' => exact ih.seq ih'
  | ctl _ ih => exact Along.ctl (φ := id) injective_id ih
  | named _ _ ih => exact ih.named
  | guarded _ _ _ ih => exact ih.guarded (fun _ => rfl) fun _ => rfl
  | settled _ ih => exact ih.settled

theorem adj (h : Along e e' C₀ C) : Along e' e C₀.adj C.adj := by
  induction h with
  | step h => exact .step h.adj
  | holds inj eq => exact .holds inj eq
  | measured inj eq => exact .measured inj eq
  | only inj eq near => exact .only inj eq near
  | seq _ _ ih ih' => exact ih'.seq ih
  | ctl inj _ ih => exact .ctl inj ih
  | named _ ih => exact ih.named
  | guarded src tgt _ ih => exact ih.guarded tgt src
  | settled _ ih => exact ih.settled

theorem map {f₀ : A₀ → B₀} {f : A → B} (inj : e.Injective) (inj' : e'.Injective) (eq : ∀ a, f (e a) = e' (f₀ a))
    (into : ∀ a, f a ∈ Set.range e' → a ∈ Set.range e) : Along e e' (map f₀) (map f) :=
  .step ⟨inj, inj', fun _ a => by rw [of_apply, of_apply, eq, inj'.eq_iff], fun _ a h =>
    ite_eq_right fun same => h ⟨_, (eq a ▸ same).symm⟩,
    fun b a h => ite_eq_right fun same => h (into a ⟨b, same⟩)⟩

theorem onSnd {φ : K₀ → K} {C₀ : K₀ → Staged A₀ B₀} {C : K → Staged A B} (inj : φ.Injective) (src : e.Injective)
    (tgt : e'.Injective) (h : ∀ k, Along e e' (C₀ k) (C (φ k))) :
    Along (Prod.map φ e) (Prod.map φ e') (onSnd C₀) (onSnd C) := by
  refine (map (inj.prodMap src) (inj.sigma_map fun _ => src) (fun _ => rfl) ?_).seq ((ctl inj h).seq
    (map (inj.sigma_map fun _ => tgt) (inj.prodMap tgt) (fun _ => rfl) ?_))
  · rintro ⟨k, a⟩ ⟨p, same⟩
    cases same
    exact ⟨(p.1, p.2), rfl⟩
  · rintro ⟨k, b⟩ ⟨p, same⟩
    cases same
    exact ⟨⟨p.1, p.2⟩, rfl⟩

theorem onFst {φ : K₀ → K} {C₀ : K₀ → Staged A₀ B₀} {C : K → Staged A B} (inj : φ.Injective) (src : e.Injective)
    (tgt : e'.Injective) (h : ∀ k, Along e e' (C₀ k) (C (φ k))) :
    Along (Prod.map e φ) (Prod.map e' φ) (onFst C₀) (onFst C) := by
  refine (map (src.prodMap inj) (inj.sigma_map fun _ => src) (fun _ => rfl) ?_).seq ((ctl inj h).seq
    (map (inj.sigma_map fun _ => tgt) (tgt.prodMap inj) (fun _ => rfl) ?_))
  · rintro ⟨a, k⟩ ⟨p, same⟩
    cases same
    exact ⟨(p.2, p.1), rfl⟩
  · rintro ⟨k, b⟩ ⟨p, same⟩
    cases same
    exact ⟨⟨p.2, p.1⟩, rfl⟩

theorem tensor {D₀ : Staged A₀' B₀'} {D : Staged A' B'} (h : Along e e' C₀ C) (h' : Along d d' D₀ D) :
    Along (Prod.map e d) (Prod.map e' d') (C₀.tensor D₀) (C.tensor D) :=
  (onFst h'.src h.src h.tgt fun _ => h).seq (onSnd h.tgt h'.src h'.tgt fun _ => h')

theorem each (src : e.Injective) (tgt : e'.Injective) {n : ℕ} {C₀ : Fin n → Staged A₀ B₀} {C : Fin n → Staged A B}
    (h : ∀ k, Along e e' (C₀ k) (C k)) : Along (e ∘ ·) (e' ∘ ·) (each n C₀) (each n C) := by
  induction n with
  | zero =>
    exact map src.comp_left tgt.comp_left (fun _ => Subsingleton.elim ..) fun _ _ => ⟨nofun, Subsingleton.elim ..⟩
  | succ n ih =>
    refine (map src.comp_left (src.prodMap src.comp_left) (fun _ => rfl) ?_).seq (((h 0).tensor (ih fun k => h _)).seq
      (map (tgt.prodMap tgt.comp_left) tgt.comp_left (fun p => (Fin.comp_cons e' p.1 p.2).symm) ?_))
    · rintro x ⟨p, same⟩
      refine ⟨Fin.cons p.1 p.2, (Fin.comp_cons ..).trans ?_⟩
      exact (congrArg (fun p : A × (Fin n → A) => (Fin.cons p.1 p.2 : Fin (n + 1) → A)) same).trans
        (Fin.cons_self_tail x)
    · rintro p ⟨x, same⟩
      exact ⟨(x 0, Fin.tail x), Prod.ext (congrFun same 0) (congrArg Fin.tail same)⟩

end Staged.Along

/-! ## Compilation -/

section
variable {Λ X : Type} {A₀ A : X → Type} {e : ∀ x, A₀ x → A x}

/-- The basis state `e x a` lies where `a` lies, and the others do not occur. -/
structure Layout.Along (e : ∀ x, A₀ x → A x) (lay₀ : Layout Λ A₀) (lay : Layout Λ A) : Prop where
  eq : ∀ x a, lay ⟨x, e x a⟩ = lay₀ ⟨x, a⟩
  none : ∀ x a, a ∉ Set.range (e x) → lay ⟨x, a⟩ = none

theorem Layout.exists_along (inj : ∀ x, (e x).Injective) (lay₀ : Layout Λ A₀) : ∃ lay, Layout.Along e lay₀ lay :=
  ⟨fun a => extend (e a.1) (fun a₀ => lay₀ ⟨a.1, a₀⟩) (fun _ => none) a.2, fun x _ => (inj x).extend_apply ..,
    fun _ _ => extend_apply' _ _ _⟩

theorem Layout.Along.exists_of_some {lay₀ : Layout Λ A₀} {lay : Layout Λ A} (h : Layout.Along e lay₀ lay) {x a l}
    (ha : lay ⟨x, a⟩ = some l) : ∃ a₀, e x a₀ = a ∧ lay₀ ⟨x, a₀⟩ = some l := by
  obtain ⟨a₀, rfl⟩ : a ∈ Set.range (e x) := by_contra fun ne => by simp [h.none x a ne] at ha
  exact ⟨a₀, rfl, h.eq x a₀ ▸ ha⟩

private theorem Layout.Along.inside {lay₀ : Layout Λ A₀} {lay : Layout Λ A} (h : Layout.Along e lay₀ lay) (a l)
    (ha : lay a = some l) : ∃ a₀, Sigma.map id e a₀ = a ∧ lay₀ a₀ = some l :=
  have ⟨a₀, eq, ha₀⟩ := h.exists_of_some (x := a.1) (a := a.2) ha; ⟨⟨a.1, a₀⟩, congrArg (Sigma.mk a.1) eq, ha₀⟩

private theorem Layout.Along.eq_or_none {part₀ lay₀ : Layout Λ A₀} {part lay : Layout Λ A}
    (h : Layout.Along e part₀ part) (h' : Layout.Along e lay₀ lay) (le : ∀ a, part₀ a = lay₀ a ∨ part₀ a = .none) (a) :
    part a = lay a ∨ part a = .none := by
  obtain ⟨x, a⟩ := a
  by_cases mem : a ∈ Set.range (e x)
  · obtain ⟨a, rfl⟩ := mem
    rw [h.eq, h'.eq]
    exact le _
  · exact .inr (h.none x a mem)

private theorem Layout.Along.unique {lay₀ : Layout Λ A₀} {lay lay' : Layout Λ A} (h : Layout.Along e lay₀ lay)
    (h' : Layout.Along e lay₀ lay') : lay' = lay := funext fun ⟨x, a⟩ => by
  by_cases mem : a ∈ Set.range (e x)
  · obtain ⟨a, rfl⟩ := mem
    rw [h.eq, h'.eq]
  · rw [h.none x a mem, h'.none x a mem]

private theorem Layout.Along.none_outside {lay₀ : Layout Λ A₀} {lay : Layout Λ A} (h : Layout.Along e lay₀ lay)
    {S : Set X} (outside : ∀ a, a.1 ∉ S → lay₀ a = .none) (a) (ha : a.1 ∉ S) : lay a = .none :=
  Option.eq_none_iff_forall_ne_some.2 fun _ eq =>
    have ⟨a₀, _, eq₀⟩ := h.exists_of_some eq
    nomatch (outside ⟨a.1, a₀⟩ ha).symm.trans eq₀

private theorem mk_notMem_range_sigma_map {K₀ K : Type} {S₀ : K₀ → Type} {S : K → Type} {φ : K₀ → K}
    (inj : φ.Injective) {d : ∀ k, S₀ k → S (φ k)} {k} {a : S (φ k)} (ha : a ∉ Set.range (d k)) :
    (⟨φ k, a⟩ : Σ k, S k) ∉ Set.range (Sigma.map φ d) := by
  rintro ⟨⟨k', a'⟩, eq⟩
  obtain rfl : k' = k := inj (congrArg Sigma.fst eq)
  exact ha ⟨a', eq_of_heq (Sigma.mk.inj eq).2⟩

private theorem Layout.Along.onward {B₀ B : X → Type} {e' : ∀ x, B₀ x → B x} {U₀ U} {lay₀ : Layout Λ A₀} {lay}
    {lay₀' : Layout Λ B₀} {lay'} (src : Layout.Along e lay₀ lay) (tgt : Layout.Along e' lay₀' lay')
    (hU : ∀ x, Restricts (e x) (e' x) (U₀ x) (U x)) (h : Layout.Onward U₀ lay₀ lay₀') : Layout.Onward U lay lay' := by
  intro x a b ne
  by_cases mem : a ∈ Set.range (e x)
  · obtain ⟨a, rfl⟩ := mem
    obtain ⟨b, rfl⟩ : b ∈ Set.range (e' x) := by_contra fun off => ne ((hU x).out b a off)
    rw [src.eq, tgt.eq]
    exact h x a b ((hU x).eq b a ▸ ne)
  · simp [src.none x a mem]

variable {K₀ K : X → Type} {S₀ : ∀ x, K₀ x → Type} {S : ∀ x, K x → Type} {φ : ∀ x, K₀ x → K x}
  {d : ∀ x k, S₀ x k → S x (φ x k)} {lay₀ : Layout Λ fun x => Σ k, S₀ x k} {lay : Layout Λ fun x => Σ k, S x k}
  (h : Layout.Along (fun x => Sigma.map (φ x) (d x)) lay₀ lay)
include h

/-- The control becomes a part of the index. -/
private theorem Layout.Along.ctl (inj : ∀ x, (φ x).Injective) :
    Layout.Along (fun y : Σ x, K₀ x => d y.1 y.2) (fun a => lay₀ ⟨a.1.1, a.1.2, a.2⟩)
      fun a => lay ⟨a.1.1, φ _ a.1.2, a.2⟩ :=
  ⟨fun y a => h.eq y.1 ⟨y.2, a⟩, fun _ _ ha => h.none _ _ (mk_notMem_range_sigma_map (inj _) ha)⟩

private theorem Layout.Along.none_ctl (a : Σ y : Σ x, K x, S y.1 y.2) (ha : a.1 ∉ Set.range (Sigma.map id φ)) :
    lay ⟨a.1.1, a.1.2, a.2⟩ = .none :=
  h.none _ _ fun ⟨k, eq⟩ => ha ⟨⟨a.1.1, k.1⟩, Sigma.ext rfl (heq_of_eq (congrArg Sigma.fst eq))⟩

end

universe u

/-- Basis states that do not occur play no part. -/
structure Hardware.Ignores {P : Type u} {Λ : Type} (H : Hardware P Λ) : Prop where
  applies : ∀ {p X} {A₀ B₀ A B : X → Type} {e : ∀ x, A₀ x → A x} {e' : ∀ x, B₀ x → B x} {U₀ U lay₀ lay₀' lay lay'},
    (∀ x, Restricts (e x) (e' x) (U₀ x) (U x)) → Layout.Along e lay₀ lay → Layout.Along e' lay₀' lay' →
      H.applies p U₀ lay₀ lay₀' → H.applies p U lay lay'
  shows : ∀ {p} {A₀ A : Type} (e : A₀ → A) {v₀ : A₀ → BinaryTree} {v : A → BinaryTree} {lay₀ lay},
    (∀ a, v (e a) = v₀ a) →
    (∀ a l, lay a = some l → ∃ a₀, e a₀ = a ∧ lay₀ a₀ = some l) → H.shows p v₀ lay₀ → H.shows p v lay
  leaves : ∀ {p} {A₀ A : Type} (e : A₀ → A) {v₀ v alike₀ alike lay₀ lay}, (∀ a, v (e a) = v₀ a) →
    (∀ a a', alike (e a) (e a') → alike₀ a a') → (∀ a l, lay a = some l → ∃ a₀, e a₀ = a ∧ lay₀ a₀ = some l) →
      H.leaves p v₀ alike₀ lay₀ → H.leaves p v alike lay
  measures : H.DeferOr H (∀ {p X} {A₀ A : X → Type} {e : ∀ x, A₀ x → A x} {v₀ v lay₀ lay₀' lay lay'},
    (∀ x, (e x).Injective) → (∀ x a, v x (e x a) = v₀ x a) → Layout.Along e lay₀ lay → Layout.Along e lay₀' lay' →
      H.measures p v₀ lay₀ lay₀' → H.measures p v lay lay') := by deferred
  guards : ∀ {p} {A₀ A : Type} (e : A₀ → A) {v₀ : A₀ → BinaryTree} {v : A → BinaryTree} {lay₀ lay},
    (∀ a, v (e a) = v₀ a) →
    (∀ a l, lay a = some l → ∃ a₀, e a₀ = a ∧ lay₀ a₀ = some l) → H.guards p v₀ lay₀ → H.guards p v lay := by unguarded

theorem Sole.along {A₀ A Λ ι : Type} {bit : Λ → ι → Bool} {rest} {e : A₀ → A} {v₀ v alike₀ alike lay₀ lay}
    (h : Sole bit rest v₀ alike₀ lay₀) (same : ∀ a, v (e a) = v₀ a) (near : ∀ a a', alike (e a) (e a') → alike₀ a a')
    (mem : ∀ a l, lay a = some l → ∃ a₀, e a₀ = a ∧ lay₀ a₀ = some l) : Sole bit rest v alike lay :=
  h.comap (R := fun a a₀ => e a₀ = a)
    (fun a y hy => have ⟨a₀, eq, at₀⟩ := mem a y hy; ⟨a₀, eq, eq ▸ (same a₀).symm, at₀⟩)
    fun _ _ _ _ eq eq' h => near _ _ (eq.symm ▸ eq'.symm ▸ h)

/-- A combination of the places `z b₀` is a combination of places of the `e' b₀`. -/
private theorem Restricts.exists_sum {Λ : Type} {U₀ U} (h : Restricts e e' U₀ U) {a} {F : Finset B₀}
    (supp : ∀ b, U₀ b a ≠ 0 → b ∈ F) (z : B₀ → Λ) (y : Λ) : ∃ (F' : Finset B) (z' : B → Λ),
      (∀ b, U b (e a) ≠ 0 → b ∈ F') ∧ (∀ b ∈ F', ∃ b₀ ∈ F, e' b₀ = b ∧ z b₀ = z' b) ∧
        ∀ ket : Λ → Λ → ℂ, ∑ b ∈ F, U₀ b a • ket (z b) = ∑ b ∈ F', U b (e a) • ket (z' b) := by
  have read b : z b = extend e' z (fun _ => y) (e' b) := (h.tgt.extend_apply ..).symm
  refine ⟨F.map ⟨_, h.tgt⟩, extend e' z fun _ => y, fun b hb => ?_, fun b hb => ?_, fun ket => ?_⟩
  · obtain ⟨b, rfl⟩ : b ∈ Set.range e' := by_contra fun off => hb (h.out b a off)
    exact Finset.mem_map_of_mem _ (supp b (h.eq b a ▸ hb))
  · obtain ⟨b, inside, rfl⟩ := Finset.mem_map.1 hb
    exact ⟨b, inside, rfl, read b⟩
  · rw [Finset.sum_map]
    exact Finset.sum_congr rfl fun b _ => by rw [read, ← h.eq]; rfl

theorem Holding.along {A₀ A Λ : Type} {n : ℕ} {bits : Λ → BitVec n} {e : A₀ → A} {v₀ v spared} {lay₀ : A₀ → Option Λ}
    {lay : A → Option Λ} (h : Holding v₀ (fun x => (lay₀ x).map bits) spared) (same : ∀ a, v (e a) = v₀ a)
    (mem : ∀ a l, lay a = some l → ∃ a₀, e a₀ = a ∧ lay₀ a₀ = some l) :
    Holding v (fun x => (lay x).map bits) spared := by
  obtain ⟨a, d, len, path, pos, row, read⟩ := h
  refine ⟨a, d, len, path, pos, row, fun u _ hs => ?_⟩
  obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 hs
  obtain ⟨u, rfl, at₀⟩ := mem u y hy
  exact same u ▸ read u _ (congrArg (Option.map bits) at₀)

theorem Hardware.ignores_inOrder {G Λ : Type} {n : ℕ} [DecidableEq Λ] {run : G → (Λ → ℂ) → Λ → ℂ}
    {bits : Λ → BitVec n} {T} : (inOrder run bits T).Ignores where
  applies hU src tgt h := ⟨Apart.along h.1 tgt.inside, fun x a y hy => by
    obtain ⟨a, rfl, at₀⟩ := src.exists_of_some hy
    obtain ⟨F, z, supp, mem, run⟩ := h.2 x a y at₀
    obtain ⟨F', z', supp', old, sum⟩ := (hU x).exists_sum supp z y
    refine ⟨F', z', supp', fun b hb => ?_, run.trans (sum (Pi.single · 1))⟩
    obtain ⟨b, inside, rfl, same⟩ := old b hb
    exact (tgt.eq x b).trans (same ▸ mem b inside)⟩
  shows _ _ _ _ _ same mem h := ⟨h.1, h.2.along same mem⟩
  guards _ _ _ _ _ same mem h T hT := (h T hT).along same mem
  leaves _ _ _ _ _ _ _ same near mem h := ⟨h.1, (h.2.sole.along same near mem).only⟩

private theorem Acts.Applies.along {G Λ ι Γ X : Type} {O : Acts G Λ ι} {l} {A₀ B₀ A B : X → Type} {e : ∀ x, A₀ x → A x}
    {e' : ∀ x, B₀ x → B x} {U₀ U} {lay₀ lay₀' lay lay' strict} (hU : ∀ x, Restricts (e x) (e' x) (U₀ x) (U x))
    (src : Layout.Along e lay₀ lay) (tgt : Layout.Along e' lay₀' lay')
    (h : O.Applies (Θ := Γ) l U₀ lay₀ lay₀' strict) : O.Applies l U lay lay' strict := by
  refine ⟨h.apart.along tgt.inside, fun x a y hy => ?_, fun s a occ => ?_⟩
  · obtain ⟨a, rfl, at₀⟩ := src.exists_of_some hy
    obtain ⟨F, z, supp, mem, run⟩ := h.run x a y at₀
    obtain ⟨F', z', supp', old, sum⟩ := (hU x).exists_sum supp z y.2
    refine ⟨F', z', supp', fun b hb => ?_, run.trans (sum Amp.ket)⟩
    obtain ⟨b, inside, rfl, same⟩ := old b hb
    exact (tgt.eq x b).trans (same ▸ mem b inside)
  · obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 occ
    obtain ⟨a, -, at₀⟩ := src.inside a y hy
    exact h.plain s _ (Option.isSome_of_mem at₀)

theorem Acts.ignores {G Λ ι : Type} (O : Acts G Λ ι) (Γ : Type) (rev : Prop) : (O.hardware Γ rev).Ignores where
  applies hU src tgt h := ⟨h.1.along hU src tgt, fun r => (h.2 r).along (fun x => (hU x).adj) tgt src⟩
  shows e _ _ _ _ same mem := by
    rintro ⟨rfl, apart, r, path, row, apart', read⟩
    refine ⟨rfl, apart.along mem, r, path, row, apart', fun a y hy => ?_⟩
    obtain ⟨a, rfl, at₀⟩ := mem a y hy
    exact same a ▸ read a y at₀
  guards _ _ _ _ _ same mem h c hc := (h c hc).comap (fun _ => id) fun a y hy =>
    have ⟨a₀, eq, at₀⟩ := mem a y hy; ⟨a₀, y, at₀, eq ▸ (same a₀).symm, rfl⟩
  leaves e _ _ _ _ _ _ same near mem h := ⟨h.1, h.2.1.along mem, h.2.2.along same near mem⟩
  measures := .inr fun inj same src tgt => by
    refine .imp (.imp_right fun h => ⟨h.1.along (fun x => .one (inj x)) src tgt,
      fun r => (h.2 r).along (fun x => (Restricts.one (inj x)).adj) tgt src⟩) fun ⟨forth, idle, r, row, read⟩ =>
        ⟨forth, idle.along (fun x => .one (inj x)) src tgt, r, row, fun ⟨x, a⟩ y hy => ?_⟩
    obtain ⟨a, rfl, at₀⟩ := tgt.exists_of_some hy
    exact same x a ▸ read ⟨x, a⟩ y at₀

/-- What `Along` says of `C`, for each form of `C₀`. -/
private def Staged.Along.Shape : {A₀ B₀ : Type} → Staged A₀ B₀ → {A B : Type} → (A₀ → A) → (B₀ → B) → Staged A B → Prop
  | _, _, .step U₀, _, _, e, e', C => ∃ U, C = .step U ∧ Restricts e e' U₀ U
  | _, _, .holds v₀, A, B, e, e', C => B = A ∧ e' ≍ e ∧ ∃ v : A → BinaryTree, C ≍ Staged.holds v ∧ ∀ a, v (e a) = v₀ a
  | _, _, .measured v₀, A, B, e, e', C => B = A ∧ e' ≍ e ∧ ∃ v : A → BinaryTree, C ≍ Staged.measured v ∧
    ∀ a, v (e a) = v₀ a
  | _, _, .only v₀ alike₀, A, B, e, e', C => B = A ∧ e' ≍ e ∧ ∃ (v : A → _) (alike : A → A → Prop),
      C ≍ Staged.only v alike ∧ (∀ a, v (e a) = v₀ a) ∧ ∀ a a', alike (e a) (e a') ↔ alike₀ a a'
  | _, _, .seq first₀ second₀, A, B, e, e', C => ∃ (M : Type) (d : _ → M) (first : Staged A M) (second : Staged M B),
      C = first ⨾ second ∧ Along e d first₀ first ∧ Along d e' second₀ second
  | _, _, .ctl (A := A₀) (B := B₀) C₀, A, B, e, e', C => ∃ (K : Type) (S T : K → Type) (φ : _ → K)
      (d : ∀ k, A₀ k → S (φ k)) (d' : ∀ k, B₀ k → T (φ k)) (D : ∀ k, Staged (S k) (T k)),
      A = (Σ k, S k) ∧ B = (Σ k, T k) ∧ e ≍ Sigma.map φ d ∧ e' ≍ Sigma.map φ d' ∧ C ≍ Staged.ctl D ∧ φ.Injective ∧
        ∀ k, Along (d k) (d' k) (C₀ k) (D (φ k))
  | _, _, .named n C₀, _, _, e, e', C => ∃ D, C = .named n D ∧ Along e e' C₀ D
  | _, _, .guarded v₀ v₀' C₀, _, _, e, e', C => ∃ v v' D, C = .guarded v v' D ∧ (∀ a, v (e a) = v₀ a) ∧
      (∀ b, v' (e' b) = v₀' b) ∧ Along e e' C₀ D
  | _, _, .settled C₀, _, _, e, e', C => ∃ D, C = .settled D ∧ Along e e' C₀ D

private theorem Staged.Along.shape {C₀ : Staged A₀ B₀} {C : Staged A B} (h : Along e e' C₀ C) : Shape C₀ e e' C := by
  cases h with
  | step h => exact ⟨_, rfl, h⟩
  | holds _ eq | measured _ eq => exact ⟨rfl, .rfl, _, .rfl, eq⟩
  | only _ eq near => exact ⟨rfl, .rfl, _, _, .rfl, eq, near⟩
  | seq h h' => exact ⟨_, _, _, _, rfl, h, h'⟩
  | ctl inj h => exact ⟨_, _, _, _, _, _, _, rfl, rfl, .rfl, .rfl, .rfl, inj, h⟩
  | named h | settled h => exact ⟨_, rfl, h⟩
  | guarded src tgt h => exact ⟨_, _, _, rfl, src, tgt, h⟩

/-- The segments that carry out `C₀` carry out `C` on the basis states that occur. -/
theorem Compiles.along {P : Type u} {Λ : Type} {H : Hardware P Λ} (hH : H.Ignores) {p X} {A₀ B₀ : X → Type}
    {C₀ : ∀ x, Staged (A₀ x) (B₀ x)} {lay₀ lay₀'} (h : Compiles H p C₀ lay₀ lay₀') {A B : X → Type}
    {e : ∀ x, A₀ x → A x} {e' : ∀ x, B₀ x → B x} {C : ∀ x, Staged (A x) (B x)}
    (hC : ∀ x, Along (e x) (e' x) (C₀ x) (C x)) {lay lay'} (src : Layout.Along e lay₀ lay)
    (tgt : Layout.Along e' lay₀' lay') : Compiles H p C lay lay' := by
  induction h with
  | step h =>
    choose U eq hU using fun x => (hC x).shape
    obtain rfl := funext eq
    exact .step (hH.applies hU src tgt h)
  | holds h =>
    choose types same v eq hv using fun x => (hC x).shape
    obtain rfl : B = A := funext types
    obtain rfl : e' = e := funext fun x => eq_of_heq (same x)
    obtain rfl := funext fun x => eq_of_heq (eq x)
    obtain rfl : lay' = lay := src.unique tgt
    exact .holds (hH.shows (Sigma.map id e') (fun a => hv a.1 a.2) src.inside h)
  | only h =>
    choose types same v alike eq hv near using fun x => (hC x).shape
    obtain rfl : B = A := funext types
    obtain rfl : e' = e := funext fun x => eq_of_heq (same x)
    obtain rfl := funext fun x => eq_of_heq (eq x)
    obtain rfl : lay' = lay := src.unique tgt
    refine .only (hH.leaves (Sigma.map id e') (fun a => hv a.1 a.2) ?_ src.inside h)
    rintro ⟨x, a⟩ ⟨_, a'⟩ (⟨_, _, ⟨⟩⟩ | ⟨_, _, h⟩)
    exact .right a a' ((near x a a').1 h)
  | measured h =>
    have inj x := (hC x).src
    choose types same v eq hv using fun x => (hC x).shape
    obtain rfl : B = A := funext types
    obtain rfl : e' = e := funext fun x => eq_of_heq (same x)
    obtain rfl := funext fun x => eq_of_heq (eq x)
    exact .measured
      (hH.measures.elim (fun ⟨⟨idle⟩, ⟨defer⟩⟩ => defer (hH.applies (fun x => .one (inj x)) src tgt (idle h)))
      (· inj hv src tgt h))
  | seq _ _ ih ih' =>
    choose M d first second eq h₁ h₂ using fun x => (hC x).shape
    obtain rfl := funext eq
    obtain ⟨_, mid⟩ := Layout.exists_along (fun x => (h₁ x).tgt) _
    exact (ih h₁ src mid).seq (ih' h₂ mid tgt)
  | ctl _ ih =>
    choose K S T φ d d' D types types' same same' eq inj hD using fun x => (hC x).shape
    obtain rfl := funext types
    obtain rfl := funext types'
    obtain rfl := funext fun x => eq_of_heq (same x)
    obtain rfl := funext fun x => eq_of_heq (same' x)
    obtain rfl := funext fun x => eq_of_heq (eq x)
    exact .ctl (.occurring (Sigma.map id φ) (injective_id.sigma_map inj)
      (ih (fun y => hD y.1 y.2) (src.ctl inj) (tgt.ctl inj)) src.none_ctl tgt.none_ctl)
  | named _ ih =>
    choose D eq hD using fun x => (hC x).shape
    obtain rfl := funext eq
    exact .named (ih hD src tgt)
  | guarded _ first last ih =>
    choose v v' D eq hv hv' hD using fun x => (hC x).shape
    obtain rfl := funext eq
    exact .guarded (ih hD src tgt) (hH.guards (Sigma.map id e) (fun a => hv a.1 a.2) src.inside first)
      (hH.guards (Sigma.map id e') (fun b => hv' b.1 b.2) tgt.inside last)
  | settled may _ part part' reached ih =>
    choose D eq hD using fun x => (hC x).shape
    obtain rfl := funext eq
    obtain ⟨_, all⟩ := Layout.exists_along (fun x => (hD x).src) _
    obtain ⟨_, all'⟩ := Layout.exists_along (fun x => (hD x).tgt) _
    exact .settled may (ih hD all all') (src.eq_or_none all part) (tgt.eq_or_none all' part')
      (src.onward tgt (fun x => (hD x).mat) reached)
  | before h _ ih =>
    obtain ⟨_, mid⟩ := Layout.exists_along (fun x => (hC x).src) _
    exact .before (hH.applies (fun x => .one (hC x).src) src mid h) (ih hC mid tgt)
  | after _ h ih =>
    obtain ⟨_, mid⟩ := Layout.exists_along (fun x => (hC x).tgt) _
    exact .after (ih hC src mid) (hH.applies (fun x => .one (hC x).tgt) mid tgt h)
  | occurring φ inj _ h h' ih =>
    exact .occurring φ inj (ih (fun x => hC (φ x)) ⟨fun x => src.eq (φ x), fun x => src.none (φ x)⟩
      ⟨fun x => tgt.eq (φ x), fun x => tgt.none (φ x)⟩) (src.none_outside h) (tgt.none_outside h')

end QL
