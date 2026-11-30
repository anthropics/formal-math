/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Cited.HBD17.Lift
public import QL.Cited.HBD17.Sims

/-! # Cosets of isomorphisms, and the basic algorithms (Sections 2.1 and 2.2 of [HBD17]) -/

public noncomputable section

namespace QL.Bab16

open Finset Equiv PermGroup
open scoped Pointwise Sets

/-! ## Isomorphisms of strings -/

section
variable {Ω A : Type} {G : Subgroup (Perm Ω)} {W : Finset Ω} {x y z : Ω → A} {g h τ : Perm Ω}

/-- `Iso_K^W(x, y)` (Definition 2.2), for actions on the left. -/
@[expose] def iso (K : Subgroup (Perm Ω)) (W : Finset Ω) (x y : Ω → A) : Set (Perm Ω) :=
  {g | g ∈ K ∧ ∀ ω ∈ W, y (g ω) = x ω}

theorem mul_mem_iso (keeps : Keeps G W) (hh : h ∈ iso G W y z) (hg : g ∈ iso G W x y) : h * g ∈ iso G W x z :=
  ⟨mul_mem hh.1 hg.1, fun ω hω => (hh.2 _ (keeps g hg.1 ω hω)).trans (hg.2 ω hω)⟩

theorem inv_mem_iso (keeps : Keeps G W) (hg : g ∈ iso G W x y) : g⁻¹ ∈ iso G W y x :=
  ⟨inv_mem hg.1, fun ω hω => by simpa using (hg.2 _ (keeps _ (inv_mem hg.1) ω hω)).symm⟩

/-- Equation (1): the isomorphisms in the coset `τ K`. -/
theorem inv_mul_mem_iso {K : Subgroup (Perm Ω)} :
    τ⁻¹ * g ∈ iso K W x (y ∘ τ) ↔ τ⁻¹ * g ∈ K ∧ ∀ ω ∈ W, y (g ω) = x ω := by
  simp [iso]

/-- `Aut_K^W(x)` -/
@[expose] def aut (K : Subgroup (Perm Ω)) (W : Finset Ω) (x : Ω → A) : Subgroup (Perm Ω) where
  carrier := {g | (∀ ω, g • ω ∈ W ↔ ω ∈ W) ∧ g ∈ iso K W x x}
  one_mem' := ⟨by simp, one_mem _, fun _ _ => rfl⟩
  mul_mem' := by
    rintro a b ⟨keeps_a, mem_a, fix_a⟩ ⟨keeps_b, mem_b, fix_b⟩
    refine ⟨fun ω => (keeps_a _).trans (keeps_b ω), mul_mem mem_a mem_b, fun ω hω => ?_⟩
    exact (fix_a (b ω) ((keeps_b ω).2 hω)).trans (fix_b ω hω)
  inv_mem' := by
    rintro a ⟨keeps, mem, fix⟩
    have keeps_inv (ω : Ω) : a⁻¹ • ω ∈ W ↔ ω ∈ W := by rw [← keeps, smul_inv_smul]
    exact ⟨keeps_inv, inv_mem mem, fun ω hω => by simpa using (fix _ ((keeps_inv ω).2 hω)).symm⟩

theorem mem_aut (keeps : Keeps G W) : g ∈ aut G W x ↔ g ∈ iso G W x x :=
  and_iff_right_of_imp fun h _ => keeps.smul_mem_iff h.1

theorem aut_le : aut G W x ≤ G := fun _ ⟨_, mem, _⟩ => mem

/-- `Iso` is empty or a coset of `Aut`. -/
theorem mem_iso_iff (keeps : Keeps G W) (hτ : τ ∈ iso G W x y) : g ∈ iso G W x y ↔ τ⁻¹ * g ∈ aut G W x := by
  rw [mem_aut keeps]
  exact ⟨mul_mem_iso keeps (inv_mem_iso keeps hτ), fun hg => by simpa using mul_mem_iso keeps hτ hg⟩

end

/-! ## Descriptions of cosets -/

namespace Res

variable {Ω A : Type} {r : Res Ω} {p : Coset Ω} {s : Set (Perm Ω)} {g : Perm Ω}

/-- The set that is described. -/
@[expose] def set : Res Ω → Set (Perm Ω)
  | none => ∅
  | some p => {g | p.rep⁻¹ * g ∈ gen p.gens}

@[simp] theorem set_none : set (none : Res Ω) = ∅ := rfl

@[simp] theorem mem_set_some : g ∈ set (some p) ↔ p.rep⁻¹ * g ∈ gen p.gens := .rfl

variable [Fintype Ω]

/-- `r` describes `s` with at most `|Ω|²` generators. -/
structure Is (r : Res Ω) (s : Set (Perm Ω)) : Prop where
  set : r.set = s
  length : ∀ p ∈ r, p.gens.length ≤ Fintype.card Ω ^ 2

theorem is_none (empty : ∀ g, g ∉ s) : Is none s := ⟨(Set.eq_empty_of_forall_notMem empty).symm, nofun⟩

theorem is_some (length : p.gens.length ≤ Fintype.card Ω ^ 2) (mem : ∀ g, g ∈ s ↔ p.rep⁻¹ * g ∈ gen p.gens) :
    Is (some p) s :=
  ⟨(Set.ext mem).symm, fun _ e => Option.some_inj.1 e ▸ length⟩

theorem Is.notMem (h : Is none s) : g ∉ s := by simp [← h.set]

theorem Is.mem_iff (h : Is (some p) s) : g ∈ s ↔ p.rep⁻¹ * g ∈ gen p.gens := by simp [← h.set]

theorem Is.rep_mem (h : Is (some p) s) : p.rep ∈ s := by simp [h.mem_iff]

theorem Is.shift (h : r.Is s) (σ : Perm Ω) : (r.shift σ).Is {g | σ⁻¹ * g ∈ s} := by
  cases r with
  | none => exact is_none fun _ => h.notMem
  | some p => exact is_some (h.length p rfl) fun g => by simp [h.mem_iff, mul_assoc]

/-- If `s` is a coset of `K`, a description of `s` contains generators of `K`. -/
theorem Is.gen_eq {K : Subgroup (Perm Ω)} (h : Is (some p) s) (coset : ∀ g, g ∈ s ↔ p.rep⁻¹ * g ∈ K) :
    gen p.gens = K := by
  ext g
  simpa [h.mem_iff] using coset (p.rep * g)

/-- A description of `Iso` contains generators of `Aut`. -/
theorem Is.gen_eq_aut {G : Subgroup (Perm Ω)} {W : Finset Ω} {x y : Ω → A} (keeps : Keeps G W)
    (h : Is (some p) (iso G W x y)) : gen p.gens = aut G W x :=
  h.gen_eq fun _ => mem_iso_iff keeps h.rep_mem

end Res

/-! ## Calls of the main procedure -/

derive_enc Coset Call

section
variable {Ω A : Type} [Fintype Ω] [DecidableEq Ω] {ν m : ℕ} {S : List (Perm Ω)} {Δ : Finset Ω} {Γ : Finset (Finset Ω)}

/-- The invariants of a call, for the reference length `ν`. -/
structure Call.Valid (ν : ℕ) (c : Call Ω A) : Prop where
  length : c.S.length ≤ Fintype.card Ω ^ 2
  keepsW : Keeps (gen c.S) c.W
  keepsΓ : Keeps (gen c.S) c.Γ
  apart : Apart c.Γ
  card : #c.W ≤ ν
  ne_one : #c.W ≤ 1 ∨ #c.Γ ≠ 1
  ctrl : Ctrl (gen c.S) c.Γ c.W ν

/-- The calls that the transitive case makes, for the window `Δ` and `|Γ| = m`. -/
structure Call.Fits (ν : ℕ) (Δ : Finset Ω) (m : ℕ) (c : Call Ω A) : Prop extends c.Valid ν where
  sub : c.W ⊆ Δ
  small : 3 * #c.Γ ≤ 2 * m

theorem Call.Fits.strings {c : Call Ω A} (h : c.Fits ν Δ m) (y : Ω → A) : Call.Fits ν Δ m { c with y } := { h with }

/-- A call with the empty family fits if the group has no long orbit on the window. -/
theorem Call.Fits.of_short {W : Finset Ω} {x y : Ω → A} (length : S.length ≤ Fintype.card Ω ^ 2)
    (keeps : Keeps (gen S) W) (sub : W ⊆ Δ) (card : #Δ ≤ ν) (short : Short (gen S) W ν) :
    Call.Fits ν Δ m ⟨S, W, ∅, x, y⟩ where
  length := length
  keepsW := keeps
  keepsΓ := by simp [Keeps]
  apart := by simp [apart_iff]
  card := (card_le_card sub).trans card
  ne_one := .inr (by simp)
  ctrl _ le _ := short.mono le Subset.rfl
  sub := sub
  small := by simp

/-- The set that a call asks for. -/
abbrev Call.isos {Ω A : Type} (c : Call Ω A) : Set (Perm Ω) := iso (gen c.S) c.W c.x c.y

/-- What the transitive case knows: `⟨S⟩` keeps the window `Δ`, `|Δ| ≤ ν`, and the family `Γ`, which controls `Δ`. -/
structure Scene (ν : ℕ) (S : List (Perm Ω)) (Δ : Finset Ω) (Γ : Finset (Finset Ω)) : Prop where
  keepsΔ : Keeps (gen S) Δ
  keepsΓ : Keeps (gen S) Γ
  tiles : Tiles Γ
  card : #Δ ≤ ν
  two_le : 2 ≤ #Γ
  ctrl : Ctrl (gen S) Γ Δ ν

theorem Scene.card_le (sc : Scene ν S Δ Γ) : #Γ ≤ Fintype.card Ω := sc.tiles.toApart.card_le

theorem Scene.card_pos (sc : Scene ν S Δ Γ) : 0 < Fintype.card Ω := (zero_lt_two.trans_le sc.two_le).trans_le sc.card_le

theorem Scene.lt_two_pow (sc : Scene ν S Δ Γ) : #Γ < 2 ^ Crypto.bitLen (Fintype.card Ω) :=
  sc.card_le.trans_lt (Crypto.lt_two_pow_bitLen _)

/-- The call for a subgroup that keeps a good structure. -/
theorem Scene.fits (sc : Scene ν S Δ Γ) {X : Shape Ω} (hX : X.Good Γ) {K : List (Perm Ω)} {x y : Ω → A}
    (length : K.length ≤ Fintype.card Ω ^ 2) (hK : gen K ≤ gen S ⊓ MulAction.stabilizer (Perm Ω) X) :
    Call.Fits ν Δ #Γ ⟨K, Δ, X.top, x, y⟩ where
  length := length
  keepsW := sc.keepsΔ.mono (hK.trans inf_le_left)
  keepsΓ := .of_smul_eq fun _ hg => congrArg Shape.top (hK hg).2
  apart := hX.apart
  card := sc.card
  ne_one := .inr hX.ne_one
  ctrl L le short := sc.ctrl L (le.trans (hK.trans inf_le_left)) (hX.ctrl L (fun _ hg => (hK (le hg)).2) short)
  sub := Subset.rfl
  small := hX.small

end

/-! ## Aligning and lifting -/

section
variable {Ω : Type} [DecidableEq Ω] [Enumeration Ω] [Enc Ω] [Methods]

/-- Representatives of the cosets of `Aut(X) ∩ φ(G)` in `Aut(X)`, and generators of `Aut(X) ∩ φ(G)`. -/
@[expose] def inducedAuts (S : List (Perm Ω)) (Γ : Finset (Finset Ω)) (X : Shape Ω) : List (Perm Γ) × List (Perm Γ) :=
  describe (induced (gen S) Γ) (shapeAuts Γ X)

/-- Generators of the stabilizer of `X` in `⟨S⟩`. -/
@[expose] def shapeGroup (S : List (Perm Ω)) (Γ : Finset (Finset Ω)) (X : Shape Ω) : List (Perm Ω) :=
  tidy ((inducedAuts S Γ X).2.filterMap (above (through Γ S)) ++ fixGens S Γ)

/-- An element of `⟨S⟩` that aligns `X` with `Y`, if there is one. -/
@[expose] def shapeCarry (S : List (Perm Ω)) (Γ : Finset (Finset Ω)) (X Y : Shape Ω) : Option (Perm Ω) :=
  ((inducedAuts S Γ X).1.filterMap fun c => above (through Γ S) (shapeAlign Γ X Y * c)).find? (· • X = Y)

variable {S : List (Perm Ω)} {Γ : Finset (Finset Ω)} {g : Perm Ω} {X Y : Shape Ω}

theorem shapeCarry_spec (h : shapeCarry S Γ X Y = some g) : g ∈ gen S ∧ g • X = Y :=
  have ⟨_, _, e⟩ := List.mem_filterMap.1 (List.mem_of_find?_eq_some h)
  ⟨(above_spec.1 g e).1, by simpa using List.find?_some h⟩

variable [Enc.Injective Ω] (keeps : Keeps (gen S) Γ) (hX : X.Good Γ)
include keeps hX

theorem gen_shapeGroup : gen (shapeGroup S Γ X) = gen S ⊓ MulAction.stabilizer (Perm Ω) X := by
  have both : gen (inducedAuts S Γ X).2 = gen (shapeAuts Γ X) ⊓ induced (gen S) Γ := gen_describe (acts_perm _)
  have fixes {g π} (over : Over g π) := Methods.shapeAuts_spec hX.labels over
  set R := (inducedAuts S Γ X).2.filterMap (above (through Γ S))
  have lifts (h) (hh : h ∈ R) : h ∈ gen S ⊓ MulAction.stabilizer (Perm Ω) X := by
    obtain ⟨π, hπ, e⟩ := List.mem_filterMap.1 hh
    exact ⟨(above_spec.1 h e).1, (fixes (above_spec.1 h e).2).2 (both.le (mem_gen hπ)).1⟩
  rw [shapeGroup, gen_strongGens (acts_perm _), gen_append, gen_fixGens]
  refine le_antisymm (sup_le (gen_le.2 lifts) fun g hg => ?_) fun g hg => ?_
  · have ⟨mem, trivial⟩ := mem_fixer.1 hg
    exact ⟨mem, (fixes (π := 1) fun a => trivial a a.2).2 (one_mem _)⟩
  · have over := keeps.over ⟨g, hg.1⟩
    have onto : gen (inducedAuts S Γ X).2 ≤ induced (gen R) Γ := gen_le.2 fun ρ hρ =>
      have ⟨h, e⟩ := Option.isSome_iff_exists.1 (above_spec.2 (both.le (mem_gen hρ)).2)
      ⟨h, mem_gen (List.mem_filterMap.2 ⟨ρ, hρ, e⟩), (above_spec.1 h e).2⟩
    obtain ⟨h, hh, over'⟩ := onto (both.ge ⟨(fixes over).1 hg.2, g, hg.1, over⟩)
    rw [← mul_inv_cancel_left h g]
    exact Subgroup.mul_mem_sup hh (mem_fixer.2 ⟨mul_mem (inv_mem (gen_le.2 lifts hh).1) hg.1, fun a ha => by
      simpa using over'.inv.mul over ⟨a, ha⟩⟩)

theorem shapeCarry_isSome (hg : g ∈ gen S) : (shapeCarry S Γ X (g • X)).isSome := by
  obtain ⟨ρ, over⟩ : ∃ ρ, Over g ρ := ⟨_, keeps.over ⟨g, hg⟩⟩
  have aligns := Methods.shapeAlign_spec hX.labels over
  obtain ⟨c, hc, mem⟩ := exists_mem_describe (H := induced (gen S) Γ) (acts_perm _) (inv_mem aligns)
  have lifts : shapeAlign Γ X (g • X) * c ∈ induced (gen S) Γ := by
    simpa [mul_assoc] using mul_mem (show ρ ∈ induced (gen S) Γ from ⟨g, hg, over⟩)
      (inv_mem ((gen_describe (acts_perm _)).le mem).2)
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 (above_spec.2 lifts)
  refine List.find?_isSome.2 ⟨k, List.mem_filterMap.2 ⟨c, hc, hk⟩, decide_eq_true ?_⟩
  rw [← inv_smul_eq_iff, ← mul_smul, Methods.shapeAuts_spec hX.labels (over.inv.mul (above_spec.1 k hk).2), ← mul_assoc]
  exact mul_mem aligns (mem_of_mem_describe (acts_perm _) hc)

end

/-- A giant has index at most two. -/
theorem Giant.relIndex_le {H U : Type} [Group H] [MulAction H U] [DecidableEq U] {G : Subgroup H} {s : Finset U}
    (giant : Giant G s) (K : Subgroup (Perm s)) : (induced G s).relIndex K ≤ 2 := by
  have le : (Perm.sign : Perm s →* ℤˣ).ker ≤ induced G s := giant
  refine (Subgroup.relIndex_le_of_le_right le_top (by simp [Subgroup.index_ne_zero_of_finite])).trans ?_
  grw [Subgroup.relIndex_top_right, Subgroup.index_antitone le, Subgroup.index_ker]
  simpa using Nat.card_le_card_of_injective _ (Perm.sign : Perm s →* ℤˣ).range.subtype_injective

section
variable {Ω A : Type} [DecidableEq Ω] [Fintype Ω] {S F K σs : List (Perm Ω)} {Γ : Finset (Finset Ω)}

/-- The call for the pointwise stabilizer of more than half of `Γ`. -/
theorem Scene.fits_fixer {ν : ℕ} {Δ : Finset Ω} {Φ : Finset (Finset Ω)} {x y : Ω → A} (sc : Scene ν S Δ Γ)
    (hΦ : Φ ⊆ Γ) (large : #Γ < 2 * #Φ) (kernel : gen K = fixer (gen S) Φ) (length : K.length ≤ Fintype.card Ω ^ 2) :
    Call.Fits ν Δ #Γ ⟨K, Δ, ∅, x, y⟩ := by
  have le : fixer (gen S) Φ ≤ gen S := inf_le_left
  refine .of_short length (sc.keepsΔ.mono (kernel.trans_le le)) Subset.rfl sc.card ?_
  rw [kernel]
  refine sc.ctrl _ le fun a ha => ?_
  by_cases mem : a ∈ Φ
  · have keeps : Keeps (fixer (gen S) Φ) {a} := fun g hg => by simp [(mem_fixer.1 hg).2 a mem]
    grw [keeps.orbitIn_subset (mem_singleton_self a), card_singleton, ← sc.two_le]
    decide
  · grw [((sc.keepsΓ.mono le).sdiff keeps_fixer).orbitIn_subset (mem_sdiff.2 ⟨ha, mem⟩), card_sdiff_of_subset hΦ]
    omega

/-! ## Unions of cosets -/

variable [Enumeration Ω] {W : Finset Ω} {x y : Ω → A} {G : Subgroup (Perm Ω)}

/-- The coset that contains the cosets `parts` of one group and is closed under `F`. -/
@[expose] def glue (F : List (Perm Ω)) (parts : List (Coset Ω)) : Res Ω :=
  parts.head?.elim none fun p => some ⟨tidy (F ++ p.gens ++ parts.map fun q => p.rep⁻¹ * q.rep), p.rep⟩

omit [DecidableEq Ω] in
private theorem glue_spec {parts : List (Coset Ω)} {H : Subgroup (Perm Ω)} (keeps : Keeps G W) (hF : gen F ≤ aut G W x)
    (hH : H ≤ aut G W x) (rep : ∀ q ∈ parts, q.rep ∈ iso G W x y) (gens : ∀ q ∈ parts, gen q.gens = H)
    (cover : ∀ g ∈ iso G W x y, ∃ q ∈ parts, ∃ f ∈ gen F, q.rep⁻¹ * (g * f⁻¹) ∈ H) :
    (glue F parts).Is (iso G W x y) := by
  rcases parts with _ | ⟨p, rest⟩
  · exact Res.is_none fun g hg => by simpa using cover g hg
  have hp : p ∈ p :: rest := List.mem_cons_self
  refine Res.is_some length_tidy_le fun g => ?_
  rw [gen_strongGens (acts_perm _), gen_append, gen_append, gens p hp]
  set D := gen ((p :: rest).map fun q => p.rep⁻¹ * q.rep)
  constructor
  · intro hg
    obtain ⟨q, hq, f, hf, mem⟩ := cover g hg
    have step : p.rep⁻¹ * q.rep ∈ D := mem_gen (List.mem_map_of_mem hq)
    have factors : p.rep⁻¹ * g = p.rep⁻¹ * q.rep * (q.rep⁻¹ * (g * f⁻¹)) * f := by group
    rw [factors]
    refine mul_mem (mul_mem (Subgroup.mem_sup_right step) ?_) ?_
    · exact Subgroup.mem_sup_left (Subgroup.mem_sup_right mem)
    · exact Subgroup.mem_sup_left (Subgroup.mem_sup_left hf)
  · have steps : D ≤ aut G W x :=
      gen_le.2 (List.forall_mem_map.2 fun q hq => (mem_iso_iff keeps (rep p hp)).1 (rep q hq))
    exact fun hg => (mem_iso_iff keeps (rep p hp)).2 (sup_le (sup_le hF hH) steps hg)

/-- The isomorphisms lie in the cosets `σ K`, `σ ∈ σs`, up to the known automorphisms `F`. -/
structure Covers {Ω A : Type} (G : Subgroup (Perm Ω)) (W : Finset Ω) (x y : Ω → A) (F K σs : List (Perm Ω)) : Prop where
  keeps : Keeps G W
  le : gen K ≤ G
  known : gen F ≤ aut G W x
  mem : ∀ σ ∈ σs, σ ∈ G
  cover : ∀ g ∈ iso G W x y, ∃ σ ∈ σs, ∃ f ∈ gen F, σ⁻¹ * g * f⁻¹ ∈ gen K

omit [DecidableEq Ω] in
/-- The union (4) of the cosets `Iso_(σ K)`, `σ ∈ σs`. -/
private theorem Covers.glue (h : Covers G W x y F K σs) {parts : List (Res Ω)}
    (answers : List.Forall₂ (fun σ r => r.Is {g | σ⁻¹ * g ∈ iso (gen K) W x (y ∘ σ)}) σs parts) :
    (glue F (parts.filterMap id)).Is (iso G W x y) := by
  have part (q : Coset Ω) (hq : q ∈ parts.filterMap id) : q.rep ∈ iso G W x y ∧ gen q.gens = aut (gen K) W x := by
    obtain ⟨σ, mem, is⟩ := Crypto.forall₂_mem_right answers (by simpa using hq)
    obtain ⟨inK, maps⟩ := inv_mul_mem_iso.1 is.rep_mem
    refine ⟨⟨by simpa using mul_mem (h.mem σ mem) (h.le inK), maps⟩, is.gen_eq fun g => ?_⟩
    exact (mem_iso_iff (h.keeps.mono h.le) is.rep_mem).trans (by simp [mul_assoc])
  have le_aut : aut (gen K) W x ≤ aut G W x := fun _ ⟨keeps, mem, fix⟩ => ⟨keeps, h.le mem, fix⟩
  refine glue_spec h.keeps h.known le_aut (fun q hq => (part q hq).1) (fun q hq => (part q hq).2) fun g hg => ?_
  obtain ⟨σ, mem, f, hf, inK⟩ := h.cover g hg
  have isIso : g * f⁻¹ ∈ iso G W x y := mul_mem_iso h.keeps hg ((mem_aut h.keeps).1 (h.known (inv_mem hf)))
  have inCoset : σ⁻¹ * (g * f⁻¹) ∈ iso (gen K) W x (y ∘ σ) := inv_mul_mem_iso.2 ⟨mul_assoc σ⁻¹ g _ ▸ inK, isIso.2⟩
  obtain ⟨_ | q, found, is⟩ := Crypto.forall₂_mem_left answers mem
  · exact absurd inCoset is.notMem
  · exact ⟨q, by simpa using found, f, hf, (part q (by simpa using found)).2 ▸ is.mem_iff.1 inCoset⟩

omit [DecidableEq Ω] [Fintype Ω] [Enumeration Ω] in
/-- No automorphism is known. -/
theorem Covers.nil (keeps : Keeps G W) (le : gen K ≤ G) (mem : ∀ σ ∈ σs, σ ∈ G)
    (cover : ∀ g ∈ iso G W x y, ∃ σ ∈ σs, σ⁻¹ * g ∈ gen K) : Covers G W x y [] K σs :=
  ⟨keeps, le, by simp, mem, by simpa using cover⟩

variable {T : Finset (Finset Ω)}

omit [Fintype Ω] in
theorem gen_kernel : gen (describe (fixer ⊤ T) S).2 = fixer (gen S) T := by
  rw [gen_describe (acts_perm _), fixer, top_inf_eq, fixer]

omit [Enumeration Ω] in
/-- There are at most `|T|!` cosets of the kernel. -/
theorem relIndex_fixer_le (keeps : Keeps G T) : (fixer ⊤ T).relIndex G ≤ (#T).factorial := by
  have kernel : (fixer ⊤ T).subgroupOf G = keeps.hom.ker := by
    ext g
    simp [Subgroup.mem_subgroupOf, mem_fixer, Perm.ext_iff, Subtype.ext_iff, ← keeps.over g _]
  rw [Subgroup.relIndex, kernel, Subgroup.index_ker]
  simpa [Fintype.card_perm] using Nat.card_le_card_of_injective _ keeps.hom.range.subtype_injective

end

/-! ## Time -/

derive_poly unary testSize

section
variable {Θ : Ctx} {Ω : Θ.ι → Type} [∀ i, Enumeration (Ω i)] [∀ i, Enc (Ω i)] {Γ : ∀ i, Finset (Finset (Ω i))}

theorem small_res [∀ i, Fintype (Ω i)] (hΩ : PolyEnum Θ Ω) : Small Θ (fun i => Res (Ω i)) fun _ r => ∃ s, r.Is s :=
  have perms := Small.perm hΩ
  (by size : Small Θ (fun i => Res (Ω i)) fun i r => ∀ p ∈ r, p.gens.length ≤ Fintype.card (Ω i) ^ 2).mono
    fun _ _ ⟨_, h⟩ => h.length

variable [∀ i, Enc.Injective (Ω i)]

derive_poly Res.shift

theorem poly_mem_fixer [∀ i, DecidableEq (Ω i)] (hΩ : PolyEnum Θ Ω) (hΓ : Poly Θ Γ) :
    Poly (Θ.all fun i => Perm (Ω i)) fun p => p.2.1 ∈ fixer ⊤ (Γ p.1) :=
  have test : Poly (Θ.all fun i => Perm (Ω i)) fun p => ∀ a ∈ Γ p.1, p.2.1 • a = a := by poly
  test.congr fun _ => by simp [mem_fixer]

end

/-! ## The number of calls -/

variable (Θ : Ctx) {Ω A : Θ.ι → Type} [∀ i, Fintype (Ω i)] [∀ i, DecidableEq (Ω i)] [∀ i, Enumeration (Ω i)]
  [∀ i, Enc (Ω i)] (ν : Θ.ι → ℕ)

/-- The setting of the counts of calls: a scene whose parts are computed. -/
structure Stage (S : ∀ i, List (Perm (Ω i))) (Δ : ∀ i, Finset (Ω i)) (Γ : ∀ i, Finset (Finset (Ω i))) : Prop where
  enum : PolyEnum Θ Ω
  big : PBd Θ fun i => big (Fintype.card (Ω i))
  low : PBd Θ fun i => low (Fintype.card (Ω i))
  gens : Poly Θ S
  window : Poly Θ Δ
  family : Poly Θ Γ
  scene : ∀ i, Scene (ν i) (S i) (Δ i) (Γ i)

/-- The text `t` is carried out in polynomial time and its output has the property `P`, with at most `n` calls, which
fit and are answered correctly. -/
abbrev Counts [∀ i, Enc (A i)] (Δ : ∀ i, Finset (Ω i)) (Γ : ∀ i, Finset (Finset (Ω i))) (n : Θ.ι → ℕ) {α : Θ.ι → Type}
    [∀ i, Enc (α i)] (P : ∀ i, α i → Prop) (t : ∀ i, Alg (callSig (Ω i) (A i)) (α i)) : Prop :=
  BriskCosts Θ (S := fun i => callSig (Ω i) (A i)) (fun _ c r => r.Is c.isos) (fun i c => c.Fits (ν i) (Δ i) #(Γ i))
    (fun _ _ => 1) n P t

variable {Θ ν} {S F K σs : ∀ i, List (Perm (Ω i))} {Δ W : ∀ i, Finset (Ω i)} {Γ Φ : ∀ i, Finset (Finset (Ω i))}
  {x y : ∀ i, Ω i → A i}

local_rules Stage

variable [∀ i, Enc (A i)] (st : Stage Θ ν S Δ Γ) (hW : Poly Θ W) (hx : Poly Θ x) (hy : Poly Θ y)
include st

/-- One call. -/
theorem counts_ask {c : ∀ i, Call (Ω i) (A i)} (hc : Poly Θ c) (fits : ∀ i, (c i).Fits (ν i) (Δ i) #(Γ i)) :
    Counts Θ ν Δ Γ (fun _ => 1) (fun i r => Res.Is r (c i).isos) fun i => .ask (S := callSig (Ω i) (A i)) (c i) :=
  .ask hc fits ((small_res st.enum).mono fun _ _ h => ⟨_, h⟩)

include hW hx hy

theorem counts_join [∀ i, Enc.Injective (Ω i)] {G : ∀ i, Subgroup (Perm (Ω i))} (hF : Poly Θ F) (hK : Poly Θ K)
    (hσ : Poly Θ σs) (hΦ : Poly Θ Φ) (fits : ∀ i, Call.Fits (ν i) (Δ i) #(Γ i) ⟨K i, W i, Φ i, x i, y i⟩)
    (covers : ∀ i, Covers (G i) (W i) (x i) (y i) (F i) (K i) (σs i)) :
    Counts Θ ν Δ Γ (fun i => (σs i).length) (fun i r => r.Is (iso (G i) (W i) (x i) (y i)))
      fun i => Text.join (F i) (K i) (σs i) (W i) (Φ i) (x i) (y i) := by
  have member := (Small.perm st.enum).var (P := fun i σ => σ ∈ σs i) fun _ _ _ => trivial
  have string : Poly (Θ.ext _ fun i σ => σ ∈ σs i) fun p => y p.1 ∘ p.2.1 :=
    .lam st.enum.weaken (hy.weaken.weaken.app (member.weaken.equiv_apply .var))
  refine .mono (.last (.mapA (c := fun _ => 1) (P := fun i (σ : Perm (Ω i)) r =>
    Res.Is r {g | σ⁻¹ * g ∈ iso (gen (K i)) (W i) (x i) (y i ∘ σ)}) hσ ?_) ?_) fun _ => (mul_one _).le
  · exact .last (counts_ask st.weaken (by poly) fun p => (fits p.1).strings (y p.1 ∘ p.2.1))
      (.step (Res.shift.poly member.weaken .var) fun p => Res.Is.shift p.2.2 _)
  enter parts hp answers
  refine Course.briskCosts (.option_elim (by poly) (.pure .none) ?_) fun i => (covers i).glue (answers i)
  exact .first (course_tidy st.enum.weaken (by poly)) fun gens => .step (by poly)

/-- The reduction to the subgroup `⟨K⟩ ∩ H`. -/
theorem counts_toSubgroup [∀ i, Enc.Injective (Ω i)] {H : ∀ i, Subgroup (Perm (Ω i))} {N : Θ.ι → ℕ} (hK : Poly Θ K)
    (hΦ : Poly Θ Φ) (hH : Poly (Θ.all fun i => Perm (Ω i)) fun p => p.2.1 ∈ H p.1) (hN : PBd Θ N)
    (index : ∀ i, (H i).relIndex (gen (K i)) ≤ N i) (keeps : ∀ i, Keeps (gen (K i)) (W i))
    (fits : ∀ i, Call.Fits (ν i) (Δ i) #(Γ i) ⟨(describe (H i) (K i)).2, W i, Φ i, x i, y i⟩) :
    Counts Θ ν Δ Γ N (fun i r => r.Is (iso (gen (K i)) (W i) (x i) (y i)))
      fun i => Text.toSubgroup (K i) (H i) (W i) (Φ i) (x i) (y i) := by
  keep described ← course_describe st.enum hK hH (hN.of_le index)
  exact (counts_join st hW hx hy .nil described.snd described.fst hΦ fits fun i => .nil (keeps i)
    ((gen_describe (acts_perm _)).trans_le inf_le_left) (fun _ => mem_of_mem_describe (acts_perm _))
    fun _ hg => exists_mem_describe (acts_perm _) hg.1).mono
      fun i => (length_reps (acts_perm _)).trans_le (index i)

end QL.Bab16
