/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.Quantum.Stages.Rules.Family
public import QL.Quantum.Stages.Rules.Acts

/-! # Compilation: finitely many wires; the unitary circuit on all wires -/

public section

namespace QL

open Matrix Staged

variable {X : Type} {A B : X → Type} {C : ∀ x, Staged (A x) (B x)}

/-! ## The wires that the gates use -/

section Inside

variable [Extra] {ι κ Γ : Type} {e : ι → κ} {D : Circ ι} {lay : Layout (Ops.Place Γ κ) A}
  {lay' : Layout (Ops.Place Γ κ) B} {defers : Prop} {kept : κ → Prop}

/-- The place on the wires `e i`, if the other wires are blank. -/
@[expose] noncomputable def Ops.Place.inside (e : ι → κ) : Ops.Place Γ κ → Option (Ops.Place Γ ι) :=
  Acts.within (Function.extend e · fun _ => false)

variable (he : e.Injective)
include he

omit [Extra] in
theorem Ops.Place.inside_eq_some {y : Ops.Place Γ κ} {u} :
    y.inside e = some u ↔ y = (u.1, Function.extend e u.2 fun _ => false) :=
  (Acts.bind_within (u := some y) (Function.extend_injective he _)).trans Option.some_inj

/-- Gates that use the wires `e i` only, the others being blank. -/
theorem Compiles.inside [DecidableEq ι] [DecidableEq κ] [Lined ι] [Lined κ]
    (h : Compiles ((Gate.ops κ defers kept).hardware Γ False) (D.on e) C lay lay') {c : ℕ} (closed : Lined.Closed e c) :
    Compiles ((Gate.ops ι defers fun w => kept (e w)).hardware Γ False) D C (fun a => (lay a).bind (Ops.Place.inside e))
      fun b => (lay' b).bind (Ops.Place.inside e) := by
  refine Acts.restrict (Function.extend_injective he _) (fun g => Circ.act_on_push he [g] _) he
    (fun y => he.extend_apply y fun _ => false) (fun y => Function.extend_apply' y fun _ => false)
    (fun _ row => Lined.Straight.comap row he closed) (fun _ _ => id) h
    (fun γ plain w hw => plain _ (γ.probed_map e ▸ List.mem_map_of_mem hw)) id ?_
    (by rintro _ ⟨⟩; exact ⟨_, rfl, fun γ w hw => γ.targets_map e ▸ List.mem_map_of_mem hw⟩)
  rintro _ _ ⟨l, ws, cut, plain, ne, marked, rfl⟩
  obtain ⟨l, _, rfl, rfl, last⟩ := List.map_eq_append_iff.1 cut
  obtain ⟨γ, rfl, probe⟩ := List.map_eq_singleton_iff.1 last
  obtain ⟨ws, rfl, rfl⟩ : ∃ ws', γ = .probe ws' ∧ ws = ws'.map e := by
    clear * - probe
    cases γ <;> simp_all [Gate.map, Gate.probe]
  refine ⟨_, ⟨l, ws, rfl, fun γ hγ => ?_, by simpa using ne, by simpa using marked, rfl⟩,
    funext fun _ => List.getElem?_map⟩
  simpa [Gate.probed_map] using plain _ (List.mem_map_of_mem hγ)

end Inside

/-! ## The unitary circuit on all wires -/

/-- Some value is read off a row among finitely many wires. -/
theorem Apart.exists_readOff {ι : Type} [Finite ι] {r : ℕ → Option ι} (h : Apart r) (way) (y : ι → Bool) :
    ∃ v : BinaryTree, v.ReadOff (fun i => (r i).elim false y) way := by
  obtain ⟨n, hn⟩ := (Set.Finite.of_finite_image (s := {i | r i ≠ none}) (f := r) (Set.toFinite _) fun i hi j _ e =>
    have ⟨_, hw⟩ := Option.ne_none_iff_exists'.1 hi; h _ _ _ hw (e ▸ hw)).bddAbove
  cases way
  exacts [BinaryTree.exists_prefixCode (n + 1) fun i le => by rw [not_not.1 (mt (@hn i) (by omega))]; rfl, ⟨_, rfl⟩]

section Unitaries

variable {K K' W : Type} [Fintype W] [DecidableEq W] {V : K → Staged W W} {lay : Layout (K × W) A}
  {lay' : Layout (K × W) B}

theorem Compiles.pull_unitaries {X' : Type} (h : Compiles (unitaries K W) V C lay lay') {φ : X' → X}
    (hφ : φ.Injective) :
    Compiles (unitaries K W) V (fun x => C (φ x)) (fun a => lay ⟨φ a.1, a.2⟩) fun b => lay' ⟨φ b.1, b.2⟩ :=
  h.part (H := unitaries K W) (fun inj ⟨V, e, un, apart, h⟩ =>
    ⟨V, e, un, Apart.comp apart (sigma_injective inj), fun _ => h _⟩)
    (fun _ ⟨g, e, h⟩ => ⟨g, e, fun _ => h _⟩)
    (fun _ le ⟨g, r, e, h, near⟩ => ⟨g, r, e, (h.sole.comp le).only, fun _ _ k w w' h => near _ _ k w w' (le _ _ h)⟩) hφ

theorem onward_unitaries : (unitaries K W).Onward :=
  have step {p X} {A B : X → Type} {U : ∀ x, Matrix (B x) (A x) ℂ} {lay lay'}
      (h : (unitaries K W).applies p U lay lay') : Layout.Onward U lay lay' := fun x a b ne occurs =>
    have ⟨_, _, _, _, h⟩ := h
    have ⟨⟨k, w⟩, e⟩ := Option.isSome_iff_exists.1 occurs
    Option.isSome_of_eq_some ((h x a k w e).1 b ne).choose_spec
  ⟨step, step⟩

/-- The list applies `M k` to the basis states `place k w`, which stand for `(k, w)`. -/
theorem Acts.Applies.unitaries {G Λ ι Θ : Type} {O : Acts G Λ ι} {l} {U : ∀ x, Matrix (B x) (A x) ℂ}
    {whole whole' strict} (h : O.Applies l U whole whole' strict) {tag : K → Θ} {place : K → W → Λ}
    (inj : ∀ k, (place k).Injective) {M : K → Matrix W W ℂ} (unitary : ∀ k, Ket.IsUnitary (M k))
    (act : ∀ k w, O.run l (Amp.ket (place k w)) = Acts.push (place k) (M k · w))
    (seen : ∀ {a k w}, lay a = some (k, w) → whole a = some (tag k, place k w))
    (seen' : ∀ {b k w}, lay' b = some (k, w) ↔ whole' b = some (tag k, place k w)) :
    (unitaries K W).applies (fun k => step (M k)) U lay lay' := by
  classical
  refine ⟨M, rfl, unitary, fun _ _ ⟨k, w⟩ e e' => h.apart _ _ _ (seen'.1 e) (seen'.1 e'), fun x a k w e => ?_⟩
  obtain ⟨F, z, supp, places, run⟩ := h.run x a _ (seen e)
  have : Nonempty W := ⟨w⟩
  obtain ⟨v, inside, column⟩ := Acts.exists_of_push_eq_sum (inj k) (h.apart.injOn places) ((act k w).symm.trans run)
  have placed b (hb : b ∈ F.filter (U x · a ≠ 0)) : whole' ⟨x, b⟩ = some (tag k, place k (v b)) :=
    inside b hb ▸ places b (Finset.mem_filter.1 hb).1
  have entry w' : M k w' w = ∑ b ∈ F.filter (U x · a ≠ 0), if w' = v b then U x b a else 0 := by
    simpa [Finset.sum_apply, Amp.ket, Pi.single_apply] using congrFun column w'
  refine ⟨fun b ne => ⟨_, seen'.2 (placed b (by simp [ne, supp b ne]))⟩, fun b w' e' => ?_, fun w' ne => ?_⟩
  · have only b' (hb' : b' ∈ F.filter (U x · a ≠ 0)) : w' = v b' ↔ b = b' :=
      ⟨fun same => sigma_mk_injective (h.apart _ _ _ (seen'.1 e') (same ▸ placed b' hb')), fun same =>
        inj k (Prod.mk.inj (Option.some.inj ((same ▸ seen'.1 e').symm.trans (placed b' hb')))).2⟩
    rw [entry, Finset.sum_congr rfl fun b' hb' => if_congr (only b' hb') rfl rfl, Finset.sum_ite_eq]
    exact ite_eq_left_iff.2 fun off => by_contra fun ne => off (by simp [Ne.symm ne, supp b (Ne.symm ne)])
  · obtain ⟨b, hb, term⟩ := Finset.exists_ne_zero_of_sum_ne_zero (entry w' ▸ ne)
    exact ⟨b, seen'.2 ((ite_ne_right_iff.1 term).1 ▸ placed b hb)⟩

/-- Some of the values of the control. -/
theorem Compiles.controls (h : Compiles (unitaries K W) V C lay lay') {g : K' → K} (hg : g.Injective) :
    Compiles (unitaries K' W) (fun k => V (g k)) C
      (fun a => (lay a).bind fun y => (Function.partialInv g y.1).map (·, y.2))
      fun b => (lay' b).bind fun y => (Function.partialInv g y.1).map (·, y.2) := by
  have seen {o : Option (K × W)} {k w} :
      (o.bind fun y => (Function.partialInv g y.1).map (·, y.2)) = some (k, w) ↔ o = some (g k, w) := by
    obtain _ | ⟨k', w'⟩ := o <;> simp [hg.isPartialInv _ _, eq_comm]
  refine h.divide (H := unitaries K W) (H' := unitaries K' W) (R := fun _ V V' => V' = fun k => V (g k))
    (next := fun _ _ => ()) (see := fun _ => (·.bind fun y => (Function.partialInv g y.1).map (·, y.2)))
    (fun _ _ _ => rfl) id onward_unitaries (fun _ _ _ => rfl) (by rintro _ _ _ _ rfl; exact ⟨_, rfl, rfl⟩)
    (by rintro _ _ _ _ rfl; exact ⟨_, _, rfl, rfl, rfl⟩) ?_ ?_ ?_ (s := ()) rfl
  · rintro _ _ _ _ _ _ U lay lay' rfl ⟨V, rfl, un, apart, h⟩
    exact ⟨fun k => V (g k), rfl, fun _ => un _, fun b b' ⟨k, w⟩ e e' => apart _ _ _ (seen.1 e) (seen.1 e'),
      fun x a k w e => by simpa only [seen] using h x a _ w (seen.1 e)⟩
  · rintro _ _ _ _ v lay rfl ⟨f, rfl, h⟩
    exact ⟨rfl, fun k => f (g k), rfl, fun a k w e => h a _ w (seen.1 e)⟩
  · rintro _ _ _ _ v alike lay rfl ⟨f, r, rfl, h, near⟩
    refine ⟨rfl, fun k => f (g k), fun k => r (g k), rfl, (h.sole.view (rest' := ⊤)
      (V := fun y z => y = (g z.1, z.2)) (fun _ _ e => ⟨_, seen.1 e, rfl⟩) (fun p => .inl ⟨p, ?_⟩)
      fun _ _ _ _ _ _ _ => trivial).only, fun a a' k w w' h e e' => near a a' _ w w' h (seen.1 e) (seen.1 e')⟩
    rintro _ _ rfl
    rfl

end Unitaries

end QL
