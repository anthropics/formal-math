/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Cited.Text.Groups.HBD17
import QL.Cited.HBD17.Basic
public import QL.Algo.Group.Poly

/-! # Methods for aligning (Section 5.3 of [HBD17])

The automorphisms of a structure on `Γ`, and a permutation that aligns one structure with another, are explicit
permutations of `Γ`. -/

public noncomputable section

namespace QL.Bab16

open Finset Equiv PermGroup
open scoped Pointwise Sets

namespace Lift

/-! ## Aligning two colorings -/

section
variable {V L : Type} [DecidableEq V] {l l' : List V} {a : V}

theorem along_eq (len : l.length = l'.length) (ha : a ∈ l) :
    along l l' a = l'[l.idxOf a]'(len ▸ List.idxOf_lt_length_iff.2 ha) := by
  simp [along, len ▸ List.idxOf_lt_length_iff.2 ha]

theorem along_mem (len : l.length = l'.length) (ha : a ∈ l) : along l l' a ∈ l' := along_eq len ha ▸ List.getElem_mem _

theorem along_along (len : l.length = l'.length) (nodup : l'.Nodup) (ha : a ∈ l) : along l' l (along l l' a) = a := by
  rw [along_eq len.symm (along_mem len ha)]
  simp only [along_eq len ha, nodup.idxOf_getElem, List.getElem_idxOf]

theorem along_injOn [Enc V] [Enc.Injective V] {s s' : Finset V} (len : (elems s).length = (elems s').length) :
    Set.InjOn (along (elems s) (elems s')) s := fun _ ha _ hb e => by
  rw [← along_along len nodup_elems (mem_elems.2 ha), e, along_along len nodup_elems (mem_elems.2 hb)]

variable [Enumeration V] [Enc L]

/-- The points, sorted by their colors. -/
@[expose] def sorted (f : V → L) : List V := (Enumeration.list : List V).insertionSort fun a b => encLe (f a) (f b)

omit [DecidableEq V] in
theorem sorted_perm (f : V → L) : (sorted f).Perm Enumeration.list := List.perm_insertionSort ..

/-- A permutation that aligns the coloring `f` with the coloring `f'`, if there is one. -/
@[expose] def align (f f' : V → L) : Perm V where
  toFun := along (sorted f) (sorted f')
  invFun := along (sorted f') (sorted f)
  left_inv _ := along_along ((sorted_perm f).trans (sorted_perm f').symm).length_eq
    ((sorted_perm f').nodup_iff.2 Enumeration.nodup) ((sorted_perm f).mem_iff.2 (Enumeration.complete _))
  right_inv _ := along_along ((sorted_perm f').trans (sorted_perm f).symm).length_eq
    ((sorted_perm f).nodup_iff.2 Enumeration.nodup) ((sorted_perm f').mem_iff.2 (Enumeration.complete _))

theorem align_spec [Enc.Injective L] {f f' : V → L} (π : Perm V) (h : ∀ a, f' (π a) = f a) (a : V) :
    f' (align f f' a) = f a := by
  have sort (f : V → L) : ((sorted f).map f).Pairwise encLe :=
    have transitive : IsTrans V fun a b => encLe (f a) (f b) := ⟨fun _ _ _ => IsTrans.trans _ _ _⟩
    have total : Std.Total fun a b => encLe (f a) (f b) := ⟨fun _ _ => Std.Total.total _ _⟩
    List.pairwise_map.2 (List.pairwise_insertionSort ..)
  have p : ((Enumeration.list : List V).map π).Perm Enumeration.list :=
    (List.perm_ext_iff_of_nodup (Enumeration.nodup.map π.injective) Enumeration.nodup).2 fun j => by
      simpa using π.surjective j
  have e : (sorted f).map f = (sorted f').map f' := by
    refine List.Perm.eq_of_pairwise' (sort f) (sort f') (((sorted_perm f).map f).trans
      (.trans ?_ ((p.trans (sorted_perm f').symm).map f')))
    rw [List.map_map, show f' ∘ π = f from funext h]
  have ha := (sorted_perm f).mem_iff.2 (Enumeration.complete a)
  have len := ((sorted_perm f).trans (sorted_perm f').symm).length_eq
  refine (congrArg f' (along_eq len ha)).trans ?_
  have := List.getElem_of_eq e (i := (sorted f).idxOf a) (by simpa using List.idxOf_lt_length_iff.2 ha)
  simp only [List.getElem_map, List.getElem_idxOf] at this
  exact this.symm

end

/-! ## The automorphisms of a structure among the permutations of `Γ` -/

variable {Ω : Type} [DecidableEq Ω]

/-- A map of `top` acts on the labels. -/
@[expose] def move (σ : Finset Ω → Finset Ω) (l : ℕ × Finset (Finset Ω)) : ℕ × Finset (Finset Ω) := (l.1, l.2.image σ)

section
variable {Γ : Finset (Finset Ω)} {g : Perm Ω} {π : Perm Γ} {X : Shape Ω} {σ τ : Finset Ω → Finset Ω}
  {lab : Finset Ω → ℕ × Finset (Finset Ω)}

theorem move_move (l : ℕ × Finset (Finset Ω)) : move σ (move τ l) = move (σ ∘ τ) l := by simp [move, image_image]

theorem move_congr {l : ℕ × Finset (Finset Ω)} (h : ∀ B ∈ l.2, σ B = τ B) : move σ l = move τ l :=
  Prod.ext rfl (image_congr h)

@[simp] theorem move_id (l : ℕ × Finset (Finset Ω)) : move id l = l := by simp [move]

/-- Every injective map of `top` to itself comes from a permutation of `Γ`. -/
theorem exists_perm (hX : X.Labels Γ lab) (inj : Set.InjOn σ X.top) (maps : X.top.image σ = X.top) :
    ∃ π : Perm Γ, ∀ a, lab (π a) = move σ (lab a) := by
  have key (l : ℕ × Finset (Finset Ω)) : #(Γ.filter fun a => move σ (lab a) = l) = #(Γ.filter fun a => lab a = l) := by
    by_cases hl : l.2 ⊆ X.top
    · obtain ⟨A, hA, e⟩ := subset_image_iff.1 (maps ▸ hl)
      rw [← hX.sym l.1 A hA l.2 hl (by rw [← e, card_image_of_injOn (inj.mono hA)])]
      refine congrArg _ (filter_congr fun a ha => ?_)
      rw [Prod.ext_iff, Prod.ext_iff, move, ← e, image_eq_image_iff_of_injOn inj (hX.sub a ha) hA]
    · rw [filter_false_of_mem, filter_false_of_mem]
      · rintro a ha rfl; exact hl (hX.sub a ha)
      · rintro a ha rfl; exact hl (maps ▸ image_subset_image (hX.sub a ha))
  refine ⟨_, ofFiberEquiv_map (f := fun a : Γ => move σ (lab a)) (g := fun a : Γ => lab a) fun l =>
    Fintype.equivOfCardEq ?_⟩
  have (p : Finset Ω → Prop) [DecidablePred p] : Fintype.card {a : Γ // p a} = #(Γ.filter p) := by
    rw [Fintype.card_subtype, univ_eq_attach, filter_attach, card_map, card_attach]
  exact ((this fun a => move σ (lab a) = l).trans (key l)).trans (this fun a => lab a = l).symm

theorem smul_eq (hX : X.Labels Γ lab) (over : Over g π) (inj : Set.InjOn σ X.top) (maps : X.top.image σ = X.top)
    (h : ∀ a, lab (π a) = move σ (lab a)) : g • X = X := by
  have key (B) (hB : B ∈ X.top) : g • B = σ B := by
    have (a : Γ) : lab (π a) = (2, {σ B}) ↔ lab a = (2, {B}) := by
      rw [h, Prod.ext_iff, Prod.ext_iff, move, ← image_singleton,
        image_eq_image_iff_of_injOn inj (hX.sub a a.2) (by simpa)]
    rw [hX.union (σ B) (maps ▸ mem_image_of_mem σ hB)]
    conv_lhs => rw [hX.union B hB]
    ext x
    simp only [← inv_smul_mem_iff, mem_sup, mem_filter, id]
    constructor
    · rintro ⟨a, ⟨ha, e⟩, hx⟩
      exact ⟨_, ⟨(π ⟨a, ha⟩).2, (this _).2 e⟩, over _ ▸ inv_smul_mem_iff.1 hx⟩
    · rintro ⟨b, ⟨hb, e⟩, hx⟩
      obtain ⟨a, e'⟩ := π.surjective ⟨b, hb⟩
      obtain rfl : (π a : Finset Ω) = b := congrArg Subtype.val e'
      exact ⟨a, ⟨a.2, (this a).1 e⟩, inv_smul_mem_iff.2 ((over a).symm ▸ hx)⟩
  have family : g • Γ = Γ := eq_of_subset_of_card_le (image_subset_iff.2 fun a ha => over ⟨a, ha⟩ ▸ (π ⟨a, ha⟩).2)
    (card_smul_finset ..).ge
  have top : g • X.top = X.top := (image_congr key).trans maps
  rw [hX.eq, ← Shape.smul_of (lab' := lab) g fun a ha => ?_, family, top]
  rw [over ⟨a, ha⟩, h]
  exact Prod.ext rfl (image_congr fun B hB => (key B (hX.sub a ha hB)).symm)

end

private theorem image_swap {s : Finset (Finset Ω)} {B B' : Finset Ω} (h : B ∈ s) (h' : B' ∈ s) :
    s.image (swap B B') = s :=
  eq_of_subset_of_card_le (image_subset_iff.2 fun _ _ => by grind)
    (card_image_of_injective _ (swap B B').injective).ge

variable [Enc Ω] [Enc.Injective Ω]

/-- The label of `a` in `X`. -/
@[expose] def label (X : Shape Ω) (a : Finset Ω) : ℕ × Finset (Finset Ω) :=
  ((first? (X.cells.filter (·.1 = a))).map (·.2)).getD (0, ∅)

/-- Generators of the automorphisms of `X` in `Sym(Γ)`: transpositions of members with the same label, and one lift of
each transposition of `top`. -/
@[expose] def autGens (Γ : Finset (Finset Ω)) (X : Shape Ω) : List (Perm Γ) :=
  (((Enumeration.list : List Γ) ×ˢ (Enumeration.list : List Γ)).filter fun p => label X p.1 = label X p.2).map
    (fun p => swap p.1 p.2) ++
    (elems X.top ×ˢ elems X.top).map fun p =>
      align (fun a : Γ => move (swap p.1 p.2) (label X a)) fun a => label X a

section
variable {Γ : Finset (Finset Ω)} {g : Perm Ω} {π : Perm Γ} {X : Shape Ω} {σ : Finset Ω → Finset Ω}
  {lab : Finset Ω → ℕ × Finset (Finset Ω)}

omit [Enc.Injective Ω] in
private theorem label_of {top} {a : Finset Ω} (ha : a ∈ Γ) : label (.of Γ top lab) a = lab a := by
  obtain ⟨_, hp, e⟩ := exists_first? (s := (Shape.of Γ top lab).cells.filter (·.1 = a))
    ⟨_, mem_filter.2 ⟨mem_image_of_mem _ ha, rfl⟩⟩
  obtain ⟨⟨b, -, rfl⟩, rfl⟩ := (mem_filter.1 hp).imp_left mem_image.1
  rw [label, e]; rfl

omit [Enc.Injective Ω] in
theorem label_of_labels (hX : X.Labels Γ lab) (a : Γ) : label X a = lab a := hX.eq ▸ label_of a.2

omit [Enc.Injective Ω] in
theorem label_smul (hX : X.Labels Γ lab) (g : Perm Ω) (a : Γ) : label (g • X) (g • a) = move (g • ·) (lab a) := by
  rw [hX.eq, ← Shape.smul_of (lab' := fun b => move (g • ·) (lab (g⁻¹ • b))) g fun _ _ => by rw [inv_smul_smul]; rfl,
    label_of (smul_mem_smul_finset a.2), inv_smul_smul]

private theorem align_swap (hX : X.Labels Γ lab) {B B' : Finset Ω} (h : B ∈ X.top) (h' : B' ∈ X.top) (a : Γ) :
    lab (align (fun a : Γ => move (swap B B') (label X a)) (fun a => label X a) a) = move (swap B B') (lab a) := by
  obtain ⟨π, e⟩ := exists_perm hX (swap B B').injective.injOn (image_swap h h')
  simp only [label_of_labels hX]
  exact align_spec (f' := fun a : Γ => lab a) π e a

theorem of_mem_autGens (hX : X.Labels Γ lab) (h : π ∈ gen (autGens Γ X)) :
    ∃ σ : Perm (Finset Ω), X.top.image σ = X.top ∧ ∀ a, lab (π a) = move σ (lab a) := by
  induction h using Subgroup.closure_induction with
  | mem π h =>
    obtain h | h := List.mem_append.1 h <;> obtain ⟨p, hp, rfl⟩ := List.mem_map.1 h
    · have : lab p.1 = lab p.2 := by simpa [label_of_labels hX] using (List.mem_filter.1 hp).2
      exact ⟨1, by simp, fun a => by simp only [Perm.coe_one, move_id]; grind⟩
    · have ⟨h, h'⟩ : p.1 ∈ X.top ∧ p.2 ∈ X.top := by simpa using (List.mem_product (a := p.1) (b := p.2)).1 hp
      exact ⟨_, image_swap h h', align_swap hX h h'⟩
  | one => exact ⟨1, by simp, by simp⟩
  | mul π ρ _ _ ih ih' =>
    obtain ⟨σ, hσ, e⟩ := ih
    obtain ⟨τ, hτ, e'⟩ := ih'
    exact ⟨σ * τ, by rw [Perm.coe_mul, ← image_image, hτ, hσ], fun a => by rw [Perm.mul_apply, e, e', move_move]; rfl⟩
  | inv π _ ih =>
    obtain ⟨σ, hσ, e⟩ := ih
    refine ⟨σ⁻¹, by conv_lhs => rw [← hσ, image_image]; simp, fun a => ?_⟩
    conv_rhs => rw [← π.apply_symm_apply a, e, move_move]
    simp

theorem mem_autGens (hX : X.Labels Γ lab) (inj : Set.InjOn σ X.top) (maps : X.top.image σ = X.top)
    (h : ∀ a, lab (π a) = move σ (lab a)) : π ∈ gen (autGens Γ X) := by
  have key (τ : Perm X.top) : ∀ π : Perm Γ, (∀ a, lab (π a) = move (Perm.ofSubtype τ) (lab a)) →
      π ∈ gen (autGens Γ X) := by
    induction τ using Perm.swap_induction_on with
    | one =>
      intro π h
      refine Subgroup.closure_mono ?_
        (mem_closure_swaps (r := fun a b : Γ => lab a = lab b) (Set.toFinite _) (by simp [h]))
      rintro _ ⟨a, b, -, e, rfl⟩
      exact List.mem_append_left _ (List.mem_map.2 ⟨(a, b), by simpa [label_of_labels hX], rfl⟩)
    | swap_mul τ B B' _ ih =>
      intro π h
      have mem : align (fun a : Γ => move (swap B.1 B'.1) (label X a)) (fun a => label X a) ∈ gen (autGens Γ X) :=
        mem_gen (List.mem_append_right _ (List.mem_map.2 ⟨(B, B'), by simp, rfl⟩))
      refine (Subgroup.mul_mem_cancel_left _ mem).1 (ih _ fun a => ?_)
      rw [Perm.mul_apply, align_swap hX B.2 B'.2, h, move_move, map_mul, Perm.ofSubtype_swap_eq, ← Perm.coe_mul,
        swap_mul_self_mul]
  refine key (.ofBijective (fun B => ⟨σ B, maps.le (mem_image_of_mem σ B.2)⟩) (Finite.injective_iff_bijective.1
    fun B B' e => Subtype.ext (inj B.2 B'.2 (congrArg Subtype.val e)))) π fun a =>
      (h a).trans (move_congr fun B hB => ?_)
  rw [Perm.ofSubtype_apply_of_mem _ (hX.sub a a.2 hB)]; rfl

/-- The stabilizer of `X` is the preimage of the group of these automorphisms. -/
theorem smul_eq_iff (hX : X.Labels Γ lab) (over : Over g π) : g • X = X ↔ π ∈ gen (autGens Γ X) := by
  refine ⟨fun h => mem_autGens hX (MulAction.injective g).injOn (congrArg Shape.top h) fun a => ?_, fun h => ?_⟩
  · rw [← label_smul hX, h, over, label_of_labels hX]
  · obtain ⟨σ, hσ, e⟩ := of_mem_autGens hX h
    exact smul_eq hX over σ.injective.injOn hσ e

end

/-- The labels of `X` are moved along a bijection of the two tops and aligned with the labels of `Y`. -/
@[expose] def alignShapes (Γ : Finset (Finset Ω)) (X Y : Shape Ω) : Perm Γ :=
  align (fun a : Γ => move (along (elems X.top) (elems Y.top)) (label X a)) fun a => label Y a

theorem alignShapes_spec {Γ : Finset (Finset Ω)} {X : Shape Ω} {g : Perm Ω} {ρ : Perm Γ} {lab} (hX : X.Labels Γ lab)
    (e : Over g ρ) : ρ⁻¹ * alignShapes Γ X (g • X) ∈ gen (autGens Γ X) := by
  set σ := along (elems X.top) (elems (g • X).top)
  have len : (elems X.top).length = (elems (g • X).top).length := by simp [Shape.smul_def]
  have inj : Set.InjOn ((g⁻¹ • ·) ∘ σ) X.top := (MulAction.injective g⁻¹).comp_injOn (along_injOn len)
  have maps : X.top.image ((g⁻¹ • ·) ∘ σ) = X.top := eq_of_subset_of_card_le (image_subset_iff.2 fun B hB =>
    inv_smul_mem_iff.2 (mem_elems.1 (along_mem len (mem_elems.2 hB)))) (card_image_of_injOn inj).ge
  have lab' (a : Γ) : label (g • X) (ρ a) = move (g • ·) (lab a) := by rw [← e, label_smul hX]
  obtain ⟨π', e'⟩ := exists_perm hX inj maps
  have hπ (a : Γ) : label (g • X) (alignShapes Γ X (g • X) a) = move σ (label X a) :=
    align_spec (f' := fun a : Γ => label (g • X) a) (ρ * π') (fun a => by
      simp [lab', e', move_move, label_of_labels hX, Function.comp_def, σ]) a
  refine mem_autGens hX inj maps fun a => ?_
  rw [← move_move, ← label_of_labels hX a, ← hπ, ← ρ.apply_symm_apply (alignShapes Γ X (g • X) a), lab', move_move]
  simp [Function.comp_def, move]

/-! ## Time -/

instance {ι : Type} {Ω : ι → Type} [∀ i, DecidableEq (Ω i)] [∀ i, Enumeration (Ω i)] [∀ i, Enc (Ω i)]
    [∀ i, Enc.Injective (Ω i)] :
    PSMul (fun i => Perm (Ω i)) fun i => Shape (Ω i) where
  smul := by
    have pair : Poly (.fam fun i => Perm (Ω i) × Shape (Ω i)) fun p => p.2 := Poly.famVar
    poly [Shape.smul_def]

derive_poly along sorted move label

variable {Θ : Ctx} {V L : Θ.ι → Type} [∀ i, DecidableEq (V i)] [∀ i, Enumeration (V i)] [∀ i, Enc (V i)]
  [∀ i, Enc.Injective (V i)]

@[poly] private theorem poly_align [∀ i, Enc (L i)] {f f' : ∀ i, V i → L i} (hf : Poly Θ f)
    (target : Poly Θ fun i => sorted (f' i)) : Poly Θ fun i => align (f i) (f' i) :=
  .equiv_of_coe <|
    have source := Lift.sorted.poly hf; .lam hf.enum_of_fun (Lift.along.poly source.weaken target.weaken .var)

@[poly] private theorem poly_swap {a b : ∀ i, V i} (hV : PolyEnum Θ V) (ha : Poly Θ a) (hb : Poly Θ b) :
    Poly Θ fun i => swap (a i) (b i) := .equiv_of_coe (by poly)

@[poly] theorem autGens.poly {Ω : Θ.ι → Type} [∀ i, DecidableEq (Ω i)] [∀ i, Enc (Ω i)] [∀ i, Enc.Injective (Ω i)]
    {Γ : ∀ i, Finset (Finset (Ω i))} {X : ∀ i, Shape (Ω i)} (hΓ : Poly Θ Γ) (hX : Poly Θ X) :
    Poly Θ fun i => autGens (Γ i) (X i) := by
  have labels : Poly Θ fun i (a : Γ i) => label (X i) a := by poly
  refine (Lift.sorted.poly labels).share ?_
  keep target
  poly [autGens]

derive_poly alignShapes

end Lift

/-! ## The methods -/

/-- The tasks are carried out by the algorithms above. -/
instance methods : Methods where
  shapeAuts := Lift.autGens
  shapeAuts_spec := fun ⟨_, hX⟩ => Lift.smul_eq_iff hX
  shapeAlign := Lift.alignShapes
  shapeAlign_spec := fun ⟨_, hX⟩ => Lift.alignShapes_spec hX

variable {Θ : Ctx} {Ω : Θ.ι → Type} [∀ i, Enc (Ω i)] [∀ i, Enc.Injective (Ω i)] [∀ i, DecidableEq (Ω i)]
  {Γ : ∀ i, Finset (Finset (Ω i))} {X Y : ∀ i, Shape (Ω i)} (hΓ : Poly Θ Γ) (hX : Poly Θ X)
include hΓ hX

@[poly] theorem poly_shapeAuts : Poly Θ fun i => shapeAuts (Γ i) (X i) := Lift.autGens.poly hΓ hX

@[poly] theorem poly_shapeAlign (hY : Poly Θ Y) : Poly Θ fun i => shapeAlign (Γ i) (X i) (Y i) :=
  Lift.alignShapes.poly hΓ hX hY

end QL.Bab16
