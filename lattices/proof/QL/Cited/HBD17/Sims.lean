/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Cited.Text.Groups.HBD17Tools
public import QL.Cited.HBD17.Basic
public import QL.Algo.Group.Poly

/-! # The routines for groups of permutations of `Ω` ([HBD17], Exercises 2.1 and B.2, Section 6.1.1): values and time -/

public noncomputable section

namespace QL.Bab16

open Equiv PermGroup

/-! ## The values: the methods of `PermGroup` on the list of all points -/

variable {Ω U : Type} [Enumeration Ω] [MulAction (Perm Ω) U] {S : List (Perm Ω)} {H K : Subgroup (Perm Ω)} {g : Perm Ω}

/-- The value of `Text.tidy`. -/
abbrev tidy (S : List (Perm Ω)) : List (Perm Ω) := strongGens (Enumeration.list : List Ω) S

/-- The value of `Text.describe`. -/
abbrev describe (H : Subgroup (Perm Ω)) (S : List (Perm Ω)) : List (Perm Ω) × List (Perm Ω) :=
  PermGroup.describe (Enumeration.list : List Ω) H S

/-- The value of `Text.through`. -/
abbrev through [Enc U] (T : Finset U) (S : List (Perm Ω)) : List (List (Perm Ω)) :=
  chain (union (elems T) (Enumeration.list : List Ω)) S

/-- The value of `Text.fixGens`. -/
@[expose] def fixGens [Enc U] (S : List (Perm Ω)) (T : Finset U) : List (Perm Ω) := ((through T S).drop T.card).flatten

private theorem fixGens_eq [Enc U] {T : Finset U} : fixGens S T = stab (Enumeration.list : List Ω) S (elems T) := by
  simp [fixGens, stab]

/-- An element that carries `y` to `z` is found among the representatives for the stabilizer of `y`. -/
theorem exists_smul_eq {y : U} (hg : g ∈ gen S) : ∃ σ ∈ (describe (MulAction.stabilizer _ y) S).1, σ • y = g • y := by
  obtain ⟨σ, hσ, mem⟩ := exists_mem_describe (H := MulAction.stabilizer _ y) (acts_perm _) hg
  rw [gen_describe (acts_perm _), Subgroup.mem_inf, MulAction.mem_stabilizer_iff, mul_smul, inv_smul_eq_iff] at mem
  exact ⟨σ, hσ, mem.2.symm⟩

section
variable [Fintype Ω]

private theorem length_list : (Enumeration.list : List Ω).length = Fintype.card Ω := Enumeration.card_eq Ω

theorem length_tidy_le : (tidy S).length ≤ Fintype.card Ω ^ 2 :=
  length_list (Ω := Ω) ▸ length_strongGens_le (acts_perm _)

theorem length_describe_le : (describe H S).2.length ≤ Fintype.card Ω ^ 2 :=
  length_list (Ω := Ω) ▸ PermGroup.length_describe_le (acts_perm _)

theorem length_fixGens_le [Enc U] {T : Finset U} : (fixGens S T).length ≤ Fintype.card Ω ^ 2 := by
  rw [fixGens_eq, ← length_list]
  exact length_stab_le (acts_perm _)

end

section
variable [Enc U] {T : Finset U}

theorem gen_fixGens : gen (fixGens S T) = fixer (gen S) T :=
  Subgroup.ext fun _ => by simp [fixGens_eq, mem_gen_stab (acts_perm _), mem_fixer]

variable [DecidableEq U] {π : U → U}

theorem compose_spec :
    (∀ g ∈ compose (through T S) ((elems T).map fun a => (a, π a)), g ∈ gen S ∧ ∀ a ∈ T, g • a = π a) ∧
      ((∃ g ∈ gen S, ∀ a ∈ T, g • a = π a) → (compose (through T S) ((elems T).map fun a => (a, π a))).isSome) := by
  simpa [lift, Function.comp_def] using lift_spec (f := (elems T).map fun a => (a, π a)) (acts_perm (gen S))

theorem above_spec {π : Perm T} : (∀ g ∈ above (through T S) π, g ∈ gen S ∧ Over g π) ∧
    (π ∈ induced (gen S) T → (above (through T S) π).isSome) := by
  have pairs : above (through T S) π = compose (through T S) ((elems T).map fun a => (a, π.ofSubtype a)) := by
    simp only [above, ← Sets.map_val_list, List.map_map, Function.comp_def, Perm.ofSubtype_apply_coe]
  have over (g : Perm Ω) : (∀ a ∈ T, g • a = π.ofSubtype a) ↔ Over g π := by
    simp only [Over, ← Perm.ofSubtype_apply_coe, Subtype.forall]
  simpa only [pairs, over] using! compose_spec (T := T) (S := S) (π := π.ofSubtype)

theorem isSome_above {π : Perm T} : (above (through T S) π).isSome ↔ π ∈ induced (gen S) T :=
  ⟨fun h => (Option.isSome_iff_exists.1 h).imp above_spec.1, above_spec.2⟩

end

/-! ## The time of the tasks -/

section
variable {Θ : Ctx} {Ω U : Θ.ι → Type} [∀ i, Enumeration (Ω i)] [∀ i, Enc (Ω i)] {X : Θ.ι → Interface}
  [∀ i, InterfaceCode (X i)] {ans : ∀ i, AllowedAnswers (X i)} {ok w} {n : Θ.ι → ℕ} {S : ∀ i, List (Perm (Ω i))}
  [∀ i, MulAction (Perm (Ω i)) (U i)] [∀ i, Enc (U i)] [∀ i, Enc.Injective (U i)] [PSMul (fun i => Perm (Ω i)) U]
  (hΩ : PolyEnum Θ Ω)
include hΩ

open scoped Sets in
@[poly] theorem poly_above [∀ i, Enc.Injective (Ω i)] [∀ i, DecidableEq (U i)] {C : ∀ i, List (List (Perm (Ω i)))}
    {T : ∀ i, Finset (U i)}
    {π : ∀ i, Perm (T i)} (hC : Poly Θ C) (hπ : Poly Θ π) : Poly Θ fun i => above (C i) (π i) := by
  poly [above]

variable [∀ i, Enc.Injective (Ω i)] [∀ i, Fintype (Ω i)] (hS : Poly Θ S)
include hS

theorem course_tidy : Course Θ ans ok w (fun i => Text.tidy (S i)) (fun i => tidy (S i)) n := by
  simp only [Text.tidy, ← length_list]
  exact (course_chain hΩ hS hΩ (fun _ => (acts_perm _).faithful) (.length hΩ)
    fun _ _ => encard_orbit_le (acts_perm _).maps).first fun table => .step table.list_flatten

theorem course_describe {H : ∀ i, Subgroup (Perm (Ω i))} (hH : Poly (Θ.all fun i => Perm (Ω i)) fun p => p.2.1 ∈ H p.1)
    (few : PBd Θ fun i => (H i).relIndex (gen (S i))) :
    Course Θ ans ok w (fun i => Text.describe (H i) (S i)) (fun i => describe (H i) (S i)) n := by
  simp only [Text.describe, ← length_list]
  exact (course_prepend hΩ hS hΩ (fun _ => acts_perm _) hH few).first fun table => .step (by poly)

variable {T V : ∀ i, Finset (U i)} (hT : Poly Θ T) (keeps : ∀ i, Keeps (gen (S i)) (V i)) (sub : ∀ i, T i ⊆ V i)
  (card : ∀ i, (V i).card ≤ Fintype.card (Ω i))
include hT keeps sub card

/-- `T` is a part of an invariant set of at most `|Ω|` points. -/
theorem course_through : Course Θ ans ok w (fun i => Text.through (T i) (S i)) (fun i => through (T i) (S i)) n := by
  refine (course_chain hΩ hS (union.poly hT.finset_elems hΩ) (fun _ _ => (acts_perm _).faithful_union)
    (hΩ.card.bd.add (.const 1)) fun i => encard_orbit_union_le
      (fun a ha => (keeps i).encard_orbit_le (sub i (mem_elems.1 ha)) (card i))
      fun a _ => keeps_univ.encard_orbit_le (Finset.mem_univ a) le_rfl).congr_text fun i => ?_
  simp [Text.through, length_union, length_list]

theorem course_fixGens : Course Θ ans ok w (fun i => Text.fixGens (S i) (T i)) (fun i => fixGens (S i) (T i)) n :=
  (course_through hΩ hS hT keeps sub card).first fun table => .step (by poly)

end

section
open scoped Pointwise
variable {Θ : Ctx} {Ω : Θ.ι → Type} [∀ i, Fintype (Ω i)] [∀ i, Enumeration (Ω i)] [∀ i, Enc (Ω i)]
  [∀ i, Enc.Injective (Ω i)] [∀ i, DecidableEq (Ω i)] {X : Θ.ι → Interface} [∀ i, InterfaceCode (X i)]
  {ans : ∀ i, AllowedAnswers (X i)} {ok w} {n : Θ.ι → ℕ} {S : ∀ i, List (Perm (Ω i))} {T : ∀ i, Finset (Finset (Ω i))}
  (hΩ : PolyEnum Θ Ω) (hS : Poly Θ S) (hT : Poly Θ T) (keeps : ∀ i, Keeps (gen (S i)) (T i))
  (card : ∀ i, (T i).card ≤ Fintype.card (Ω i))
include hΩ hS hT keeps card

open Classical in
theorem course_isGiant :
    Course Θ ans ok w (fun i => Text.isGiant (S i) (T i)) (fun i => decide (Giant (gen (S i)) (T i))) n := by
  refine (course_through hΩ hS hT keeps (fun _ => subset_rfl) card).first fun table =>
    .congr (.step (by poly)) fun p => ?_
  have realized (π : Finset (Ω p.1) → Finset (Ω p.1)) :
      (compose (through (T p.1) (S p.1)) ((elems (T p.1)).map fun z => (z, π z))).isSome ↔
        ∃ g ∈ gen (S p.1), ∀ z ∈ T p.1, g • z = π z :=
    ⟨fun h => (Option.isSome_iff_exists.1 h).imp fun g => compose_spec.1 g, compose_spec.2⟩
  simp only [realized, giant_iff]

/-- The test whether `⟨S⟩` acts on `T` as a giant, then one of two texts. -/
theorem briskCosts_ifGiant {β : Θ.ι → Type} [∀ i, Enc (β i)] {t t' : ∀ i, Alg (X i) (β i)} {P : ∀ i, β i → Prop}
    (ht : BriskCosts (Θ.sub fun i => Giant (gen (S i)) (T i)) (fun q => ans q.1) (fun q => ok q.1) (fun q => w q.1)
      (fun q => n q.1) (fun q => P q.1) fun q => t q.1)
    (ht' : BriskCosts (Θ.sub fun i => ¬Giant (gen (S i)) (T i)) (fun q => ans q.1) (fun q => ok q.1) (fun q => w q.1)
      (fun q => n q.1) (fun q => P q.1) fun q => t' q.1) :
    BriskCosts Θ ans ok w n P fun i => (Text.isGiant (S i) (T i)).bind fun x => if x then t i else t' i :=
  .first (course_isGiant hΩ hS hT keeps card) fun known => .ite known.eq_true
    (ht.le (Ctx.Le.refl.ext.sub.toSub fun q => by simpa using q.2))
    (ht'.le (Ctx.Le.refl.ext.sub.toSub fun q => by simpa using q.2))

end

/-! ## Orbits -/

section
open Finset
variable {G U : Type} [Group G] [MulAction G U] {K : Subgroup G} {A : List G} {V : Finset U} {a : U}

section
open scoped Pointwise
variable [DecidableEq U] {p : ℕ → Prop} [DecidablePred p]

private theorem ofSize_orbits : ofSize (orbits K V) p = V.filter fun a => p #(orbitIn K V a) := by
  ext b
  simp only [ofSize, orbits, mem_biUnion, mem_filter, mem_image, id]
  refine ⟨?_, fun ⟨hb, size⟩ => ⟨_, ⟨⟨b, hb, rfl⟩, size⟩, self_mem_orbitIn hb⟩⟩
  rintro ⟨_, ⟨⟨a, -, rfl⟩, size⟩, hb⟩
  exact ⟨orbitIn_subset hb, orbitIn_eq hb ▸ size⟩

theorem mem_ofSize_orbits : a ∈ ofSize (orbits K V) p ↔ a ∈ V ∧ p #(orbitIn K V a) := by rw [ofSize_orbits, mem_filter]

theorem ofSize_orbits_subset : ofSize (orbits K V) p ⊆ V := fun _ h => (mem_ofSize_orbits.1 h).1

/-- A set that is defined by the lengths of the orbits is canonical. -/
theorem ofSize_conj {g : G} (hV : g • V = V) : ofSize (orbits (MulAut.conj g • K) V) p = g • ofSize (orbits K V) p := by
  rw [ofSize_orbits, ofSize_orbits]
  conv_lhs => rw [← hV]
  exact filter_smul g fun a _ => by rw [orbitIn_conj, card_smul_finset]

theorem Keeps.ofSize (keeps : Keeps K V) : Keeps K (ofSize (orbits K V) p) := .of_smul_eq fun g hg => by
  rw [← ofSize_conj (keeps.smul_eq hg), Subgroup.conj_smul_eq_self_of_mem hg]

/-- The points whose orbits are long form one orbit. -/
theorem ofSize_orbits_eq (long : ∀ n, p n → #V < 2 * n) (ha : a ∈ ofSize (orbits K V) p) :
    ofSize (orbits K V) p = orbitIn K V a :=
  ofSize_orbits.trans (filter_large_eq (fun _ => orbitIn_subset) (fun _ => self_mem_orbitIn) (fun _ _ _ => orbitIn_eq)
    long (mem_ofSize_orbits.1 ha).1 (mem_ofSize_orbits.1 ha).2)

end

/-- The state of the search for the orbit of `a`: the points that are found, and those that are not yet examined. -/
private structure Found (A : List G) (V : Finset U) (a : U) (s : Finset U × Finset U) : Prop where
  start : a ∈ s.1
  inside : s.1 ⊆ orbitIn (gen A) V a
  waiting : s.2 ⊆ s.1
  examined : ∀ g ∈ A, ∀ x ∈ s.1, x ∉ s.2 → g • x ∈ s.1

private theorem Found.stop {O : Finset U} (h : Found A V a (O, ∅)) : O = orbitIn (gen A) V a :=
  h.inside.antisymm fun _ hb => by
    obtain ⟨-, g, hg, rfl⟩ := mem_orbitIn.1 hb
    exact maps_of_gens O.finite_toSet (fun g hg x hx => h.examined g hg x hx (notMem_empty x)) hg a h.start

private theorem Found.more [DecidableEq U] {s : Finset U × Finset U} {x : U} (keeps : Keeps (gen A) V)
    (h : Found A V a s) (hx : x ∈ s.2) {new} (e : new = (A.map (· • x)).toFinset \ s.1) :
    Found A V a (s.1 ∪ new, s.2.erase x ∪ new) ∧ #V - #(s.1 ∪ new) + #(s.2.erase x ∪ new) < #V - #s.1 + #s.2 := by
  have mem {y} : y ∈ new ↔ (∃ g ∈ A, g • x = y) ∧ y ∉ s.1 := by simp [e]
  have inside : s.1 ∪ new ⊆ orbitIn (gen A) V a := union_subset h.inside fun y hy => by
    obtain ⟨⟨g, hg, rfl⟩, -⟩ := mem.1 hy
    exact keeps_orbitIn keeps g (mem_gen hg) x (h.inside (h.waiting hx))
  refine ⟨⟨mem_union_left _ h.start, inside, union_subset_union_left ((erase_subset ..).trans h.waiting),
    fun g hg y hy done => ?_⟩, ?_⟩
  · have := h.examined g hg y
    grind
  · have total := card_le_card (inside.trans orbitIn_subset)
    have left := card_erase_add_one hx
    have added := card_union_le (s.2.erase x) new
    rw [card_union_of_disjoint (e ▸ disjoint_sdiff)] at total ⊢
    omega

/-- A point is passed over if its orbit is known. -/
private theorem foldl_orbits [DecidableEq U] {s : Finset U} (l : List U) (hs : s ⊆ V) (hl : ∀ x ∈ l, x ∈ V) :
    l.foldl (fun found x => if ∃ O ∈ found, x ∈ O then found else insert (orbitIn K V x) found)
      (s.image (orbitIn K V)) = (s ∪ l.toFinset).image (orbitIn K V) := by
  induction l generalizing s with
  | nil => simp
  | cons x l ih =>
    have step : (if ∃ O ∈ s.image (orbitIn K V), x ∈ O then s.image (orbitIn K V)
        else insert (orbitIn K V x) (s.image (orbitIn K V))) = (insert x s).image (orbitIn K V) := by
      rw [image_insert]
      split_ifs with known
      · obtain ⟨y, hy, hx⟩ := exists_mem_image.1 known
        rw [orbitIn_eq hx, insert_eq_of_mem (mem_image_of_mem _ hy)]
      · rfl
    rw [List.foldl_cons, step, ih (insert_subset (hl x (by simp)) hs) fun y hy => hl y (by simp [hy])]
    simp

end

open Finset
variable {Θ : Ctx} {Ω U : Θ.ι → Type} [∀ i, Enumeration (Ω i)] [∀ i, Enc (Ω i)]
  {X : Θ.ι → Interface} [∀ i, InterfaceCode (X i)] {ans : ∀ i, AllowedAnswers (X i)} {ok w} {n : Θ.ι → ℕ}
  {S : ∀ i, List (Perm (Ω i))} [∀ i, MulAction (Perm (Ω i)) (U i)] [∀ i, DecidableEq (U i)] [∀ i, Enc (U i)]
  [∀ i, Enc.Injective (U i)] [PSMul (fun i => Perm (Ω i)) U] {V : ∀ i, Finset (U i)} (hS : Poly Θ S) (hV : Poly Θ V)
  (keeps : ∀ i, Keeps (gen (S i)) (V i))
include hS hV keeps

theorem course_orbit {a : ∀ i, U i} (ha : Poly Θ a) (mem : ∀ i, a i ∈ V i) :
    Course Θ ans ok w (fun i => Text.orbit (S i) (a i)) (fun i => orbitIn (gen (S i)) (V i) (a i)) n := by
  let new i (s : Finset (U i) × Finset (U i)) (x : U i) := ((S i).map (· • x)).toFinset \ s.1
  refine .loop (v := fun i s => (first? s.2).elim (.inr s.1) fun x => .inl (s.1 ∪ new i s x, s.2.erase x ∪ new i s x))
    (fun i _ => orbitIn (gen (S i)) (V i) (a i)) (fun i => Found (S i) (V i) (a i)) (fun i s => #(V i) - #s.1 + #s.2)
    (by poly) ?small (((PBd.card hV).add (.const 1)).of_le fun _ => by simp) ?start ?more ?value ?round
  case small =>
    exact ((Small.subset hV).prod (.subset hV)).mono fun _ _ h =>
      ⟨h.inside.trans orbitIn_subset, h.waiting.trans (h.inside.trans orbitIn_subset)⟩
  case start => exact fun i => ⟨by simp, by simpa using self_mem_orbitIn (mem i), Subset.rfl, by simp +contextual⟩
  case more =>
    intro i s s' h e
    rcases first : first? s.2 with _ | x <;> rw [first] at e <;> cases e
    exact h.more (keeps i) (mem_of_first? first) rfl
  case value =>
    intro i ⟨O, rest⟩ h
    obtain rfl | ne := rest.eq_empty_or_nonempty
    · simpa [first?] using h.stop.symm
    · obtain ⟨x, -, first⟩ := exists_first? ne
      simp [first]
  case round =>
    enter s hs found
    refine .step_share hs ?_
    keep hs
    refine .option_elim (by poly) (.pure (by poly)) ?_
    enter x hx first
    refine .step_share (a := fun i => new i (s i) (x i)) (by poly [new]) ?_
    keep added
    exact .pure (by poly)

theorem course_orbits :
    Course Θ ans ok w (fun i => Text.orbits (S i) (V i)) (fun i => orbits (gen (S i)) (V i)) n := by
  let visit i (found : Finset (Finset (U i))) (x : U i) :=
    if ∃ O ∈ found, x ∈ O then found else insert (orbitIn (gen (S i)) (V i) x) found
  have value i (l : List (U i)) (hl : l <+: elems (V i)) :
      l.foldl (visit i) ∅ = l.toFinset.image (orbitIn (gen (S i)) (V i)) := by
    simpa using foldl_orbits (K := gen (S i)) l (empty_subset (V i)) fun x hx => mem_elems.1 (hl.subset hx)
  refine .congr (.forEach (v := visit) hV.finset_elems .finset_empty ?small ?round) fun i => ?value
  case small =>
    refine ((Small.subset hV).finset (.card hV)).mono ?_
    rintro i _ ⟨l, hl, rfl⟩
    rw [value i l hl]
    refine ⟨card_image_le.trans (card_le_card fun x hx => mem_elems.1 (hl.subset (List.mem_toFinset.1 hx))), ?_⟩
    exact forall_mem_image.2 fun _ _ => orbitIn_subset
  case round =>
    enter q hq reached
    refine .step_share hq.fst ?_
    keep hx
    refine .ite (by poly) (.pure (by poly)) ?_
    enter unknown
    exact .map _ (course_orbit hS hV keeps hx fun i => (reached i).elim fun _ ⟨_, e, _⟩ => mem_elems.1 (by simp [e]))
      fun found => by poly
  case value =>
    rw [value i _ (List.prefix_refl _), orbits]
    congr
    ext
    simp

end QL.Bab16
