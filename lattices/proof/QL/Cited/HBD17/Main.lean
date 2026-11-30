/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Cited.HBD17.Aggregate
import QL.Cited.HBD17.Classical
import QL.Cited.HBD17.Shapes
import QL.Cited.HBD17.Groups

/-! # The main procedure (Section 3 of [HBD17]): correctness and time -/

public noncomputable section

namespace QL.Bab16

open Finset Equiv PermGroup
open scoped Pointwise

/-! ## The procedure -/

derive_enc State

section
variable {Ω A : Type}

/-- A window with at most one point. -/
private theorem mem_isos_iff_of_card_le_one {c : Call Ω A} (keeps : Keeps (gen c.S) c.W) (small : #c.W ≤ 1)
    {g : Perm Ω} :
    g ∈ c.isos ↔ g ∈ gen c.S ∧ ∀ ω ∈ c.W, c.y ω = c.x ω := by
  refine and_congr_right fun hg => forall₂_congr fun ω hω => ?_
  rw [card_le_one.1 small (g ω) (keeps g hg ω hω) ω hω]

variable [DecidableEq Ω] {s : State Ω A} {c : Call Ω A}

@[simp] theorem State.window_next : (s.next c).call.W = c.W := by unfold next; split <;> rfl

@[simp] theorem State.isos_next : (s.next c).call.isos = c.isos := by unfold next; split <;> rfl

/-- The orbit of more than `2|Γ|/3` points. -/
@[expose] def dominant (S : List (Perm Ω)) (Γ : Finset (Finset Ω)) : Finset (Finset Ω) :=
  ofSize (orbits (gen S) Γ) (2 * #Γ < 3 * ·)

/-- The value of `Text.blocks`. -/
@[expose] def blocks [Enc Ω] (S : List (Perm Ω)) (Γ : Finset (Finset Ω)) : Option (Shape Ω) :=
  (elems Γ.offDiag).findSome? fun p => blockShape Γ (orbitIn (gen S) Γ.offDiag p)

variable [Fintype Ω]

/-- The bound for the number of costly descents that remain. -/
@[expose] def State.height (s : State Ω A) : ℕ := Bab16.height (Fintype.card Ω) s.length #s.call.Γ

/-- A number that drops in each call. -/
@[expose] def State.rank (s : State Ω A) : ℕ := s.height * (Fintype.card Ω + 1) + #s.call.W

/-- The first state, for the group with the generators `S`. -/
@[expose] def State.start [Enumeration Ω] (S : List (Perm Ω)) (x y : Ω → A) : State Ω A :=
  .fresh ⟨tidy S, univ, ∅, x, y⟩

end

attribute [local irreducible] testSize

/-! ## The transitive case -/

section
variable {Ω A : Type} [DecidableEq Ω] {S : List (Perm Ω)} {Δ : Finset Ω} {Γ : Finset (Finset Ω)} {x y : Ω → A} {ν : ℕ}
  {c : Call Ω A}

private theorem dominant_subset : dominant S Γ ⊆ Γ := ofSize_orbits_subset

/-- A subgroup without long orbits on the dominant orbit has none on `Γ`. -/
private theorem short_of_dominant {K : Subgroup (Perm Ω)} (le : K ≤ gen S) (keeps : Keeps K (dominant S Γ))
    (short : Short K (dominant S Γ) #(dominant S Γ)) : Short K Γ #Γ := by
  intro b hb
  by_cases mem : b ∈ dominant S Γ
  · have inside : orbitIn K Γ b ⊆ orbitIn K (dominant S Γ) b := fun d hd => by
      obtain ⟨-, g, hg, rfl⟩ := mem_orbitIn.1 hd
      exact mem_orbitIn.2 ⟨keeps g hg b mem, g, hg, rfl⟩
    calc 3 * #(orbitIn K Γ b) ≤ 3 * #(orbitIn K (dominant S Γ) b) := by gcongr
      _ ≤ 2 * #(dominant S Γ) := short b mem
      _ ≤ 2 * #Γ := by grw [dominant_subset]
  · calc 3 * #(orbitIn K Γ b) ≤ 3 * #(orbitIn (gen S) Γ b) := by grw [orbitIn_mono le Subset.rfl]
      _ ≤ 2 * #Γ := not_lt.1 fun long => mem (mem_ofSize_orbits.2 ⟨hb, long⟩)

/-- The orbit of one of the structures consists of such structures. -/
private theorem encard_orbit_shape {l k : ℕ} {X : Shape Ω} (sc : Scene ν S Δ Γ) (hl : #Γ < 2 ^ l)
    (hX : X ∈ groupShapes l k Γ (gen S) Γ) : (MulAction.orbit (gen S) X).encard ≤ groupBound #Γ l k + 1 := by
  refine Keeps.encard_orbit_le (fun g hg Y hY => ?_) hX (card_groupShapes_le sc.tiles hl Subset.rfl)
  rw [← sc.keepsΓ.smul_eq hg, ← Subgroup.conj_smul_eq_self_of_mem hg, groupShapes_smul]
  exact smul_mem_smul_finset hY

variable [Fintype Ω]

/-- The group is transitive on the window, which has more than `2ν/3` points. -/
private structure Call.Transitive (ν : ℕ) (c : Call Ω A) : Prop extends c.Valid ν where
  large : 2 * ν < 3 * #c.W
  two : 1 < #c.W
  orbit : ∃ ω, orbitIn (gen c.S) c.W ω = c.W

/-- In the transitive case there is a dominant orbit on `Γ`. -/
private theorem Call.Transitive.exists_dominant (h : c.Transitive ν) :
    ∃ a ∈ c.Γ, dominant c.S c.Γ = orbitIn (gen c.S) c.Γ a ∧ 2 * #c.Γ < 3 * #(orbitIn (gen c.S) c.Γ a) := by
  obtain ⟨a, ha, long⟩ : ∃ a ∈ c.Γ, 2 * #c.Γ < 3 * #(orbitIn (gen c.S) c.Γ a) := by
    by_contra! short
    obtain ⟨ω, whole⟩ := h.orbit
    obtain ⟨b, hb⟩ := card_pos.1 (zero_lt_one.trans h.two)
    have short_on_window := h.ctrl _ le_rfl short b hb
    rw [orbitIn_eq (whole.ge hb), whole] at short_on_window
    exact h.large.not_ge short_on_window
  exact ⟨a, ha, ofSize_orbits_eq (fun _ _ => by omega) (mem_ofSize_orbits.2 ⟨ha, long⟩), long⟩

private theorem Call.Transitive.scene (h : c.Transitive ν) : Scene ν c.S c.W (dominant c.S c.Γ) := by
  obtain ⟨a, ha, orbit, long⟩ := h.exists_dominant
  have keeps : Keeps (gen c.S) (dominant c.S c.Γ) := orbit ▸ keeps_orbitIn h.keepsΓ
  have size : ∀ b ∈ dominant c.S c.Γ, #b = #a := fun b hb => by
    obtain ⟨-, g, -, rfl⟩ := mem_orbitIn.1 (orbit ▸ hb)
    exact card_smul_finset g a
  have pos : 0 < #c.Γ := card_pos.2 ⟨a, ha⟩
  have ne_one : #c.Γ ≠ 1 := h.ne_one.resolve_left h.two.not_ge
  exact {
    keepsΔ := h.keepsW
    keepsΓ := keeps
    tiles := ⟨h.apart.mono dominant_subset, fun b hb d hd => (size b hb).trans (size d hd).symm⟩
    card := h.card
    two_le := by rw [orbit]; omega
    ctrl K le short := h.ctrl K le (short_of_dominant le (keeps.mono le) short) }

/-- The calls of the reduction to the kernel fit. -/
private theorem Scene.fits_kernel [Enumeration Ω] (sc : Scene ν S Δ Γ) :
    Call.Fits ν Δ #Γ ⟨(describe (fixer ⊤ Γ) S).2, Δ, ∅, x, y⟩ :=
  sc.fits_fixer Subset.rfl (by have := sc.two_le; omega) gen_kernel length_describe_le

/-- The group keeps the system of blocks, so that the call for the blocks fits. -/
private theorem Scene.fits_blocks [Enc Ω] {X : Shape Ω} (sc : Scene ν S Δ Γ) (length : S.length ≤ Fintype.card Ω ^ 2)
    (found : blocks S Γ = some X) : X.Good Γ ∧ Call.Fits ν Δ #Γ ⟨S, Δ, X.top, x, y⟩ := by
  obtain ⟨p, -, first⟩ := List.exists_of_findSome?_eq_some found
  have mem := mem_of_first? first
  have good : X.Good Γ := good_partsOpt sc.tiles mem
  refine ⟨good, sc.fits good length (le_inf le_rfl fun g hg => ?_)⟩
  let color (u v : Finset Ω) : ℕ := if (u, v) ∈ orbitIn (gen S) Γ.offDiag p then 1 else 0
  have invariant (u v : Finset Ω) : color (g • u) (g • v) = color u v :=
    if_congr ((keeps_orbitIn sc.keepsΓ.offDiag).smul_mem_iff (a := (u, v)) hg) rfl rfl
  have moved : g • X ∈ g • partsOpt Γ (parts Γ color 1) := smul_mem_smul_finset mem
  rw [← partsOpt_smul, ← funext₂ invariant, ← parts_smul, sc.keepsΓ.smul_eq hg] at moved
  exact card_le_one.1 card_opt_le _ moved _ mem

end

/-! ## The chain rule -/

section
variable {Ω A : Type} [Fintype Ω] [DecidableEq Ω] {ν : ℕ} {c : Call Ω A} {O : Finset Ω} {p : Coset Ω}

/-- `c'` is a call on a smaller window, with the same family. -/
private structure Call.Part (ν : ℕ) (c c' : Call Ω A) : Prop extends c'.Valid ν where
  family : c'.Γ = c.Γ
  lt : #c'.W < #c.W

/-- `O` is an invariant part of the window, neither empty nor all of it. -/
private structure Call.Cut (ν : ℕ) (c : Call Ω A) (O : Finset Ω) : Prop extends c.Valid ν where
  keeps : Keeps (gen c.S) O
  nonempty : O.Nonempty
  ssubset : O ⊂ c.W

private theorem Call.Valid.cut {ω : Ω} (valid : c.Valid ν) (mem : ω ∈ c.W) (ne : orbitIn (gen c.S) c.W ω ≠ c.W) :
    c.Cut ν (orbitIn (gen c.S) c.W ω) :=
  ⟨valid, keeps_orbitIn valid.keepsW, ⟨ω, self_mem_orbitIn mem⟩, orbitIn_subset.ssubset_of_ne ne⟩

/-- A call for a subgroup on a smaller invariant window. -/
private theorem Call.Cut.part {S : List (Perm Ω)} {W : Finset Ω} {y : Ω → A} (h : c.Cut ν O)
    (length : S.length ≤ Fintype.card Ω ^ 2) (le : gen S ≤ gen c.S) (keeps : Keeps (gen c.S) W) (lt : W ⊂ c.W) :
    c.Part ν ⟨S, W, c.Γ, c.x, y⟩ where
  length := length
  keepsW := keeps.mono le
  keepsΓ := h.keepsΓ.mono le
  apart := h.apart
  card := (card_le_card lt.subset).trans h.card
  ne_one := .inr (h.ne_one.resolve_left (lt_of_le_of_lt h.nonempty.card_pos (card_lt_card h.ssubset)).not_ge)
  ctrl K le' short := (h.ctrl K (le'.trans le) short).mono le_rfl lt.subset
  family := rfl
  lt := card_lt_card lt

/-- The first call of the chain rule. -/
private theorem Call.Cut.first (h : c.Cut ν O) : c.Part ν { c with W := O } := h.part h.length le_rfl h.keeps h.ssubset

/-- The second call of the chain rule. -/
private theorem Call.Cut.second (h : c.Cut ν O) (hp : Res.Is (some p) (iso (gen c.S) O c.x c.y)) :
    c.Part ν (c.rest O p) :=
  h.part (hp.length p rfl) ((hp.gen_eq_aut h.keeps).trans_le aut_le) (h.keepsW.sdiff h.keeps)
    (sdiff_ssubset h.ssubset.subset h.nonempty)

/-- Equation (3). -/
private theorem Call.Cut.is_shift {r : Res Ω} (h : c.Cut ν O) (first : Res.Is (some p) (iso (gen c.S) O c.x c.y))
    (second : r.Is (c.rest O p).isos) : (r.shift p.rep).Is c.isos := by
  convert second.shift p.rep using 1
  ext g
  rw [Call.isos, ← union_sdiff_of_subset h.ssubset.subset]
  simp only [iso, Set.mem_ofPred_eq, forall_mem_union, ← and_assoc]
  exact (and_congr_left' first.mem_iff).trans inv_mul_mem_iso.symm

end

/-! ## The recursion -/

private theorem card_singletons {Ω : Type} [DecidableEq Ω] {W : Finset Ω} :
    #(singletons W) = #W := card_image_of_injective _ singleton_injective

private theorem short_of_singletons {Ω : Type} [DecidableEq Ω] {W : Finset Ω} {K : Subgroup (Perm Ω)}
    (short : Short K (singletons W) #(singletons W)) : Short K W #W := by
  intro ω hω
  have orbit : singletons (orbitIn K W ω) ⊆ orbitIn K (singletons W) {ω} := by
    refine image_subset_iff.2 fun ω' hω' => ?_
    obtain ⟨mem, g, hg, rfl⟩ := mem_orbitIn.1 hω'
    exact mem_orbitIn.2 ⟨mem_image_of_mem _ mem, g, hg, by simp⟩
  calc 3 * #(orbitIn K W ω) = 3 * #(singletons (orbitIn K W ω)) := by rw [card_singletons]
    _ ≤ 3 * #(orbitIn K (singletons W) {ω}) := by gcongr
    _ ≤ 2 * #(singletons W) := short _ (mem_image_of_mem _ hω)
    _ = 2 * #W := by rw [card_singletons]

section
variable {Ω A : Type} [Fintype Ω] [DecidableEq Ω] {s : State Ω A} {c : Call Ω A} {m ν : ℕ}

/-- The invariants of the recursion. -/
private structure State.Ok (s : State Ω A) : Prop where
  valid : s.call.Valid s.length
  le : s.length ≤ Fintype.card Ω
  large : 2 * s.length < 3 * #s.call.W ∨ s.call.W = ∅

private theorem height_fresh_lt (small : 3 * #c.W ≤ 2 * ν) (pos : 0 < ν) :
    (State.fresh c).height < height (Fintype.card Ω) ν m := by
  have window : descents #c.W + 1 ≤ descents ν := descents_lt small pos
  have family : descents #(singletons c.W) ≤ descents (Fintype.card Ω) :=
    descents_mono (card_singletons.trans_le (card_le_univ c.W))
  calc (State.fresh c).height < descents #c.W * (descents (Fintype.card Ω) + 1) + (descents (Fintype.card Ω) + 1) :=
        Nat.add_lt_add_left (Nat.lt_succ_of_le family) _
    _ = (descents #c.W + 1) * (descents (Fintype.card Ω) + 1) := by ring
    _ ≤ descents ν * (descents (Fintype.card Ω) + 1) + descents m := by grw [window, ← le_self_add]

private theorem ok_fresh (length : c.S.length ≤ Fintype.card Ω ^ 2) (keeps : Keeps (gen c.S) c.W) :
    (State.fresh c).Ok := by
  have keepsΓ : Keeps (gen c.S) (singletons c.W) := fun g hg =>
    forall_mem_image.2 fun ω hω => mem_image.2 ⟨_, keeps g hg ω hω, by simp⟩
  have apart : Apart (singletons c.W) := ⟨by simp [singletons], by simp +contextual [singletons, eq_comm]⟩
  have ne_one : #c.W ≤ 1 ∨ #(singletons c.W) ≠ 1 := by
    rw [card_singletons]
    omega
  refine ⟨⟨length, keeps, keepsΓ, apart, le_rfl, ne_one, fun _ _ => short_of_singletons⟩, card_le_univ _, ?_⟩
  exact c.W.eq_empty_or_nonempty.symm.imp_left fun ne => Nat.mul_lt_mul_of_pos_right (by decide) ne.card_pos

/-- `s'` is a state in which `s` may call the main procedure. -/
private structure State.Below (s' s : State Ω A) : Prop extends s'.Ok where
  rank_lt : s'.rank < s.rank

private theorem State.Ok.next (h : s.Ok) (valid : c.Valid s.length) : (s.next c).Ok := by
  unfold State.next
  split_ifs with small
  · exact ok_fresh valid.length valid.keepsW
  · exact ⟨valid, h.le, .inl (not_le.1 small)⟩

private theorem State.Ok.height_part (h : s.Ok) (part : s.call.Part s.length c) : (s.next c).height ≤ s.height := by
  unfold State.next
  split
  · exact (height_fresh_lt ‹_› ((Nat.zero_lt_of_lt part.lt).trans_le h.valid.card)).le
  · simp [State.height, part.family]

/-- A call on a smaller window. -/
private theorem State.Ok.part (h : s.Ok) (part : s.call.Part s.length c) : (s.next c).Below s := by
  refine ⟨h.next part.toValid, ?_⟩
  rw [State.rank, State.window_next]
  exact Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right _ (h.height_part part)) part.lt

private theorem State.Ok.transitive (h : s.Ok) (two : 1 < #s.call.W) {ω : Ω}
    (whole : orbitIn (gen s.call.S) s.call.W ω = s.call.W) : s.call.Transitive s.length :=
  ⟨h.valid, h.large.resolve_right fun empty => by simp [empty] at two, two, ω, whole⟩

private theorem height_fits (trans : s.call.Transitive s.length)
    (fits : c.Fits s.length s.call.W #(dominant s.call.S s.call.Γ)) : (s.next c).height < s.height := by
  have le : #(dominant s.call.S s.call.Γ) ≤ #s.call.Γ := card_le_card dominant_subset
  unfold State.next
  split
  · exact height_fresh_lt ‹_› ((Nat.zero_lt_of_lt trans.two).trans_le trans.card)
  · refine Nat.add_lt_add_left (descents_lt (fits.small.trans (by gcongr)) ?_) _
    exact (zero_lt_two.trans_le trans.scene.two_le).trans_le le

omit [DecidableEq Ω] in
private theorem State.rank_lt (s : State Ω A) : s.rank < (s.height + 1) * (Fintype.card Ω + 1) := by
  rw [State.rank, add_one_mul]
  exact Nat.add_lt_add_left (Nat.lt_succ_of_le (card_le_univ _)) _

/-- A call of the transitive case. -/
private theorem State.Ok.fits (h : s.Ok) (trans : s.call.Transitive s.length)
    (fits : c.Fits s.length s.call.W #(dominant s.call.S s.call.Γ)) : (s.next c).Below s := by
  refine ⟨h.next fits.toValid, (s.next c).rank_lt.trans_le ?_⟩
  grw [State.rank, Nat.add_one_le_iff.2 (height_fits trans fits), ← le_self_add]

variable [Enumeration Ω] {S : List (Perm Ω)} {x y : Ω → A}

private theorem height_start :
    (State.start S x y).height = height (Fintype.card Ω) (Fintype.card Ω) (Fintype.card Ω) := by
  simp [State.start, State.fresh, State.height, card_singletons]

private theorem ok_start : (State.start S x y).Ok := ok_fresh length_tidy_le keeps_univ

end

/-! ## Edge-colored graphs (Section 1 of [HBD17]) -/

theorem place_eq_iff {I A : Type} [Enumeration I] [DecidableEq A] {x : I → A} {v : A} {p : I} :
    place x v = place x (x p) ↔ v = x p := by
  refine ⟨fun same => ?_, fun h => h ▸ rfl⟩
  have found {w q} (h : place x w = some q) : x q = w := by simpa using List.find?_some h
  obtain ⟨q, hq⟩ : ∃ q, place x (x p) = some q :=
    Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨p, Enumeration.complete p, decide_eq_true rfl⟩)
  rw [← found (same.trans hq), found hq]

section
variable {I A : Type} [Fintype I] [DecidableEq I] [Enumeration I] [DecidableEq A]

theorem mem_gen_pairGens {g : Perm (I × I)} : g ∈ gen (pairGens I) ↔ ∃ τ : Perm I, g = prodCongr τ τ := by
  let diagonal : Perm I →* Perm (I × I) := .mk' (fun τ => prodCongr τ τ) fun _ _ => rfl
  have image : pairGens I = (Enumeration.list.map fun p : I × I => swap p.1 p.2).map diagonal := by
    rw [List.map_map]
    rfl
  rw [image, gen_map, gen_swaps Enumeration.complete]
  exact ⟨fun ⟨τ, _, e⟩ => ⟨τ, e.symm⟩, fun ⟨τ, e⟩ => ⟨τ, trivial, e.symm⟩⟩

/-- `o` is an isomorphism of two colorings of `I × I`, or there is none. -/
@[expose] def IsoAnswer (c c' : I → I → A) (o : Option (I → I)) : Prop :=
  (o = none ∧ ∀ τ : Perm I, ¬∀ a b, c' (τ a) (τ b) = c a b) ∨
    ∃ τ : Perm I, (∀ a b, c' (τ a) (τ b) = c a b) ∧ o = some ⇑τ

private theorem isoAnswer_map {c c' : I → I → A} {r : Res (I × I)}
    (is : r.Is (iso (gen (pairGens I)) univ (renamed c c) (renamed c c'))) :
    IsoAnswer c c' (r.map fun r i => (r.rep (i, i)).1) := by
  have iso_iff (τ : Perm I) :
      (∀ p ∈ univ, renamed c c' (prodCongr τ τ p) = renamed c c p) ↔ ∀ a b, c' (τ a) (τ b) = c a b := by
    simpa using! forall₂_congr fun a b => place_eq_iff (x := Function.uncurry c) (p := (a, b))
  obtain _ | ⟨S, g⟩ := r
  · exact .inl ⟨rfl, fun τ iso => is.notMem ⟨mem_gen_pairGens.2 ⟨τ, rfl⟩, (iso_iff τ).2 iso⟩⟩
  · obtain ⟨mem, iso⟩ := is.rep_mem
    obtain ⟨τ, rfl⟩ := mem_gen_pairGens.1 mem
    exact .inr ⟨τ, (iso_iff τ).1 iso, rfl⟩

end

/-! ## The time of the main procedure (Appendix A of [HBD17]) -/

private derive_poly singletons
private derive_poly State.fresh State.next Call.rest given [Enumeration Ω]

/-- The number in which the time is polynomial. -/
@[expose] def effort (n : ℕ) : ℕ := 2 ^ (reach n * Crypto.bitLen n ^ 3)

/-- The quasi-polynomial bound. -/
@[expose] def quasi (n : ℕ) : ℕ := 2 ^ Crypto.bitLen n ^ 6

section
variable {n m : ℕ}

theorem effort_le_quasi : effort n ≤ quasi n ^ 4096 := by
  rw [effort, quasi, ← pow_mul]
  refine Nat.pow_le_pow_right two_pos ((Nat.mul_le_mul_right _ (min_le_left ..)).trans_eq ?_)
  rw [testSize]
  ring

private theorem binLen_pos : 0 < Crypto.bitLen n := Nat.succ_pos _

private theorem factorial_le (small : m ≤ 8 * testSize n) (le : m ≤ n) : m.factorial ≤ big n ^ 8 :=
  calc m.factorial ≤ m ^ m := m.factorial_le_pow
    _ ≤ (n + 1) ^ (8 * reach n) := by unfold reach; gcongr <;> omega
    _ = big n ^ 8 := by rw [big, ← pow_mul, mul_comm]

private theorem succ_le_pow {a e : ℕ} (pos : 0 < n) (le : a ≤ big n ^ e) (lt : e < 10) : a + 1 ≤ big n ^ 10 :=
  le.trans_lt (Nat.pow_lt_pow_right ((Nat.succ_lt_succ pos).trans_le (succ_le_big n)) lt)

private theorem big_le : big n ≤ 2 ^ (Crypto.bitLen n * reach n) :=
  (Nat.pow_le_pow_left (Crypto.lt_two_pow_bitLen n) _).trans_eq (pow_mul ..).symm

private theorem big_le_effort : big n ≤ effort n :=
  big_le.trans (Nat.pow_le_pow_right two_pos
    ((mul_comm ..).trans_le (Nat.mul_le_mul_left _ (Nat.le_self_pow three_ne_zero _))))

private theorem low_le_effort : low n ≤ effort n ^ 3 := by
  have base : n + Crypto.bitLen n + 2 ≤ 2 ^ (Crypto.bitLen n + 2) := by
    have := Crypto.lt_two_pow_bitLen n
    have := (Crypto.bitLen n).lt_two_pow_self
    rw [pow_add]
    omega
  have cube : Crypto.bitLen n ^ 3 ≤ reach n * Crypto.bitLen n ^ 3 := Nat.le_mul_of_pos_left _ (reach_pos n)
  have square : Crypto.bitLen n ^ 2 ≤ Crypto.bitLen n ^ 3 := Nat.pow_le_pow_right binLen_pos (by decide)
  calc low n ≤ (2 ^ (Crypto.bitLen n + 2)) ^ Crypto.bitLen n ^ 2 := Nat.pow_le_pow_left base _
    _ = 2 ^ (Crypto.bitLen n ^ 3 + 2 * Crypto.bitLen n ^ 2) := by
      rw [← pow_mul]
      ring_nf
    _ ≤ 2 ^ (reach n * Crypto.bitLen n ^ 3 * 3) := Nat.pow_le_pow_right two_pos (by omega)
    _ = effort n ^ 3 := pow_mul ..

/-- One more than the number of calls that the transitive case makes. -/
private def branching (n : ℕ) : ℕ := big n ^ 10 + 1

@[sign] private theorem branching_pos : 0 < branching n := Nat.succ_pos _

/-- The bound for the number of calls (Appendix A.2). -/
private theorem branching_pow_le : branching n ^ height n n n ≤ effort n ^ 88 := by
  have one_le : 1 ≤ Crypto.bitLen n := binLen_pos
  have branching_le : big n ^ 10 < 2 ^ (11 * (Crypto.bitLen n * reach n)) :=
    calc big n ^ 10 ≤ (2 ^ (Crypto.bitLen n * reach n)) ^ 10 := by grw [big_le]
      _ = 2 ^ (10 * (Crypto.bitLen n * reach n)) := by rw [← pow_mul, mul_comm]
      _ < 2 ^ (11 * (Crypto.bitLen n * reach n)) := by
        have := Nat.mul_pos one_le (reach_pos n)
        exact Nat.pow_lt_pow_right one_lt_two (by omega)
  have height_le : height n n n ≤ 8 * Crypto.bitLen n ^ 2 := by
    grw [height, descents_le (Crypto.lt_two_pow_bitLen n)]
    nlinarith
  calc branching n ^ height n n n ≤ (2 ^ (11 * (Crypto.bitLen n * reach n))) ^ (8 * Crypto.bitLen n ^ 2) := by
        grw [height_le, branching, Nat.add_one_le_iff.2 branching_le]
    _ = effort n ^ 88 := by
        rw [effort, ← pow_mul, ← pow_mul]
        ring_nf

end

section
variable {Ω A : Type} [Fintype Ω] {s : State Ω A} {c : Call Ω A}

/-- A bound for the number of nodes of a tree of calls, for a window of `w ≥ 1` points and the height `h`. -/
private def nodes (n w h : ℕ) : ℕ := (2 * w - 1) * branching n ^ h

/-- A bound for the number of nodes of the tree of calls. -/
private def weight (s : State Ω A) : ℕ := max 1 (nodes (Fintype.card Ω) #s.call.W s.height)

private theorem nodes_pos {n w h : ℕ} (pos : 0 < w) : 0 < nodes n w h :=
  Nat.mul_pos (by omega) (Nat.pow_pos branching_pos)

/-- The two calls of the chain rule. -/
private theorem nodes_add_lt {n v w h : ℕ} (hv : 0 < v) (hw : 0 < w) :
    nodes n v h + nodes n w h < nodes n (v + w) h := by
  rw [nodes, nodes, ← add_mul]
  exact Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pow_pos branching_pos)

/-- The calls of the transitive case. -/
private theorem mul_nodes_lt {n w h : ℕ} (hw : 0 < w) (hh : 0 < h) : big n ^ 10 * nodes n w (h - 1) < nodes n w h :=
  calc big n ^ 10 * nodes n w (h - 1) < branching n * nodes n w (h - 1) :=
        Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (nodes_pos hw)
    _ = nodes n w (h - 1 + 1) := by
        unfold nodes
        ring
    _ = nodes n w h := by rw [Nat.sub_add_cancel hh]

private theorem weight_next_le [DecidableEq Ω] {w h : ℕ} (pos : 0 < w) (card : #c.W ≤ w) (le : (s.next c).height ≤ h) :
    weight (s.next c) ≤ nodes (Fintype.card Ω) w h := by
  refine max_le (nodes_pos pos) ?_
  rw [State.window_next]
  exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right branching_pos le)

end

variable {Θ : Ctx} {Ω A : Θ.ι → Type} [∀ i, Fintype (Ω i)] [∀ i, DecidableEq (Ω i)] [∀ i, Enumeration (Ω i)]
  [∀ i, Enc (Ω i)] [∀ i, Enc (A i)] {S : ∀ i, List (Perm (Ω i))} {x y : ∀ i, Ω i → A i}

private theorem small_state (hΩ : PolyEnum Θ Ω) (hA : Small Θ A fun _ _ => True) :
    Small Θ (fun i => State (Ω i) (A i)) fun _ => State.Ok := by
  have perms : Small Θ (fun i => Perm (Ω i)) fun _ _ => True := Small.perm hΩ
  have bounds (i) (t : State (Ω i) (A i)) (h : t.Ok) : t.length ≤ Fintype.card (Ω i) ∧
      t.call.S.length ≤ Fintype.card (Ω i) ^ 2 ∧ #t.call.Γ ≤ Fintype.card (Ω i) :=
    ⟨h.le, h.valid.length, h.valid.apart.card_le⟩
  refine Small.mono ?_ bounds
  size

variable [∀ i, Enc.Injective (Ω i)]

section
variable {ν : Θ.ι → ℕ} {Δ : ∀ i, Finset (Ω i)} {Γ : ∀ i, Finset (Finset (Ω i))} (st : Stage Θ ν S Δ Γ) (hx : Poly Θ x)
  (hy : Poly Θ y) (trans : ∀ i, ∀ a ∈ Γ i, orbitIn (gen (S i)) (Γ i) a = Γ i)
include st hx hy trans

private theorem counts_primitiveCase : Counts Θ ν Δ Γ (fun i => big (Fintype.card (Ω i)) ^ 10)
    (fun i r => r.Is (iso (gen (S i)) (Δ i) (x i) (y i)))
    fun i => Text.primitiveCase (S i) (Δ i) (Γ i) (x i) (y i) := by
  have sc := st.scene
  refine .ite (by poly) ?_ ?_
  · enter small
    have few i := factorial_le (small i) (sc i).card_le
    refine (counts_toSubgroup st st.window hx hy st.gens .finset_empty (poly_mem_fixer st.enum st.family)
      ((st.big.pow 8).of_le few) (fun i => relIndex_fixer_le (sc i).keepsΓ) (fun i => (sc i).keepsΔ)
      fun i => (sc i).fits_kernel).mono fun i => ?_
    exact (Nat.le_succ _).trans (succ_le_pow (sc _).card_pos (few i) (by decide))
  enter notSmall
  have large i := not_le.1 (notSmall i)
  refine briskCosts_ifGiant st.enum st.gens st.family (fun i => (sc i).keepsΓ) (fun i => (sc i).card_le) ?_ ?_
  · enter giant
    exact counts_giantCase st large hx hy giant
  enter notGiant
  keep structures ← course_stageShapes st large st.gens st.family (fun _ => Subset.rfl) fun i => (sc i).keepsΓ
  refine .first? structures (fun i => groupShapes_nonempty (sc i).tiles Subset.rfl (by have := (sc i).two_le; omega)
    (large i) (sc i).keepsΓ (trans i) (notGiant i)) ?_
  enter X hX mem
  have good i : (X i).Good (Γ i) := good_groupShapes (sc i).tiles (sc i).lt_two_pow Subset.rfl (mem i)
  replace hX := hX.resize_small (small_good st.family) good
  refine (counts_toSubgroup st st.window hx hy st.gens (Shape.poly_top hX)
    ((poly_perm_smul st.enum.weaken .var hX.weaken).eq hX.weaken) ((bd_groupBound st large).add (.const 1))
    (fun i => relIndex_stabilizer_le (encard_orbit_shape (sc i) (sc i).lt_two_pow (mem i))) (fun i => (sc i).keepsΔ)
    fun i => (sc i).fits (good i) length_describe_le (gen_describe (acts_perm _)).le).mono fun i => ?_
  exact succ_le_pow (sc i).card_pos (groupBound_le (sc i).card_le (large i)) (by decide)

private theorem counts_transCase (length : ∀ i, (S i).length ≤ Fintype.card (Ω i) ^ 2) :
    Counts Θ ν Δ Γ (fun i => big (Fintype.card (Ω i)) ^ 10) (fun i r => r.Is (iso (gen (S i)) (Δ i) (x i) (y i)))
      fun i => Text.transCase (S i) (Δ i) (Γ i) (x i) (y i) := by
  have pairs (i) : Keeps (gen (S i)) (Γ i).offDiag := (st.scene i).keepsΓ.offDiag
  refine .first (b := fun i => blocks (S i) (Γ i)) (.firstSome (by poly) ?_) ?_
  · enter p hp mem
    exact (course_orbit st.gens st.family.finset_offDiag pairs hp fun i => mem_elems.1 (mem i)).first
      fun edges => .step (by poly [blockShape])
  keep system
  refine .option_elim system (counts_primitiveCase st.weakenSub (by poly) (by poly) (trans ·.1)) ?_
  enter X hX found
  have fits i := (st.scene i).fits_blocks (x := x i) (y := y i) (length i) (found i)
  replace hX := hX.resize_small (small_good st.family) fun i => (fits i).1
  exact (counts_ask st (Call.poly_of st.gens st.window (Shape.poly_top hX) hx hy) fun i => (fits i).2).mono
    fun p => Nat.pow_pos ((Nat.succ_pos _).trans_le (succ_le_big _))

end

variable {X : Θ.ι → Interface} [∀ i, InterfaceCode (X i)] {ans : ∀ i, AllowedAnswers (X i)}

variable (Θ ans) in
/-- The text `t` answers the call of `s`, and it calls the main procedure in states below `s` of a smaller total
weight. -/
private abbrev Descends (s : ∀ i, State (Ω i) (A i)) (t : ∀ i, Alg (X i ⊞ stateSig (Ω i) (A i)) (Res (Ω i))) : Prop :=
  BriskCosts Θ (fun i => (ans i).add (S' := stateSig (Ω i) (A i)) fun s' r => Res.Is r s'.call.isos)
    (fun i => Sum.elim (fun _ => False) fun s' => s'.Ok ∧ s'.rank < (s i).rank) (fun _ => Sum.elim 0 weight)
    (fun i => weight (s i) - 1) (fun i r => r.Is (s i).call.isos) t

section
variable {s : ∀ i, State (Ω i) (A i)} (hΩ : PolyEnum Θ Ω) (hs : Poly Θ s)
include hΩ hs

/-- The calls of a part `t` of the algorithm are made in states below `s`. -/
private theorem descends_subst {good : ∀ i, Call (Ω i) (A i) → Prop} {v : ∀ i, Call (Ω i) (A i) → ℕ}
    {t : ∀ i, Alg (callSig (Ω i) (A i)) (Res (Ω i))}
    (part : BriskCosts Θ (S := fun i => callSig (Ω i) (A i)) (fun _ c r => r.Is c.isos) good v
      (fun i => weight (s i) - 1) (fun i r => r.Is (s i).call.isos) t)
    (below : ∀ i c, good i c → ((s i).next c).Below (s i)) (light : ∀ i c, good i c → weight ((s i).next c) ≤ v i c) :
    Descends Θ ans s fun i => (t i).subst fun c => .ask (S := X i ⊞ stateSig (Ω i) (A i)) (.inr ((s i).next c)) := by
  have state : Poly (Θ.ext _ good) fun p => (s p.1).next p.2.1 := by poly
  refine .subst part ?_ fun _ _ => trivial
  refine .imp ?_ fun p r (is : Res.Is r ((s p.1).next p.2.1).call.isos) => (s p.1).isos_next ▸ is
  exact .mono (.ask (Γ := Θ.ext _ good) (S := fun p => X p.1 ⊞ stateSig (Ω p.1) (A p.1))
    (q := fun p => .inr ((s p.1).next p.2.1)) (state.inr (α := fun _ => Unit))
    (fun p => ⟨(below _ _ p.2.2).toOk, (below _ _ p.2.2).rank_lt⟩)
    ((small_res hΩ.weaken).mono fun _ _ is => ⟨_, is⟩)) fun p => light _ _ p.2.2

private theorem descends_transCase (h : ∀ i, (s i).Ok) (hq : PBd Θ fun i => effort (Fintype.card (Ω i)))
    (trans : ∀ i, (s i).call.Transitive (s i).length) (family : Poly Θ fun i => dominant (s i).call.S (s i).call.Γ) :
    Descends Θ ans s fun i => (Text.transCase (s i).call.S (s i).call.W (dominant (s i).call.S (s i).call.Γ)
      (s i).call.x (s i).call.y).subst fun c => .ask (S := X i ⊞ stateSig (Ω i) (A i)) (.inr ((s i).next c)) := by
  have pos (i) : 0 < #(s i).call.W := Nat.zero_lt_of_lt (trans i).two
  have stage : Stage Θ (fun i => (s i).length) (fun i => (s i).call.S) (fun i => (s i).call.W)
      fun i => dominant (s i).call.S (s i).call.Γ :=
    ⟨hΩ, hq.of_le fun _ => big_le_effort, (hq.pow 3).of_le fun _ => low_le_effort, by poly, by poly, family,
      fun i => (trans i).scene⟩
  refine descends_subst hΩ hs (((counts_transCase stage (by poly) (by poly) (fun i => ?_)
    fun i => (trans i).length).scale (c' := fun i => nodes (Fintype.card (Ω i)) #(s i).call.W ((s i).height - 1))).mono
      fun i => ?_) (fun i c fits => (h i).fits (trans i) fits) fun i c fits =>
        weight_next_le (pos i) (card_le_card fits.sub) (Nat.le_sub_one_of_lt (height_fits (trans i) fits))
  · obtain ⟨a, -, orbit, -⟩ := (trans i).exists_dominant
    exact orbit ▸ fun _ => orbitIn_orbitIn
  · refine Nat.le_sub_one_of_lt (lt_max_of_lt_right (mul_nodes_lt (pos i) (Nat.add_pos_left ?_ _)))
    exact Nat.mul_pos (descents_lt (m' := 0) (Nat.zero_le _) ((pos i).trans_le (trans i).card)) (Nat.succ_pos _)

/-- The chain rule (3), for the invariant part `O` of the window. -/
private theorem descends_chain (h : ∀ i, (s i).Ok) {O : ∀ i, Finset (Ω i)} (hO : Poly Θ O)
    (cut : ∀ i, (s i).call.Cut (s i).length (O i)) :
    Descends Θ ans s fun i => (Text.chain (s i).call (O i)).subst
      fun c => .ask (S := X i ⊞ stateSig (Ω i) (A i)) (.inr ((s i).next c)) := by
  have pos (i) : 0 < #(O i) := (cut i).nonempty.card_pos
  have pos_rest (i) : 0 < #((s i).call.W \ O i) := (sdiff_nonempty.2 (cut i).ssubset.not_subset).card_pos
  refine descends_subst hΩ hs (good := fun i => (s i).call.Part (s i).length) (v := fun i c => weight ((s i).next c))
    (.mono (.bind (c' := fun i => nodes (Fintype.card (Ω i)) #((s i).call.W \ O i) (s i).height)
      (.ask (by poly) (fun i => (cut i).first) ((small_res hΩ).mono fun _ _ is => ⟨_, is⟩)) ?_) fun i => ?_)
    (fun i _ => (h i).part) fun _ _ _ => le_rfl
  · enter first hf is
    refine .option_elim hf (.pure .none fun q => Res.is_none fun g hg => (q.2 ▸ is q.1 : Res.Is none _).notMem
      (.intro hg.1 fun ω hω => hg.2 ω ((cut _).ssubset.subset hω))) ?_
    enter p hp found
    replace is (i) : Res.Is (some (p i)) _ := found i ▸ is i
    have second (i) := (cut i).second (is i)
    exact .last (.mono (.ask (by poly) second ((small_res hΩ).mono fun _ _ is => ⟨_, is⟩))
      fun i => weight_next_le (pos_rest i) le_rfl ((h i).height_part (second i)))
      (.step (Res.shift.poly (by poly) .var) fun q => (cut _).is_shift (is _) q.2.2)
  · refine Nat.le_sub_one_of_lt (lt_max_of_lt_right ?_)
    grw [weight_next_le (c := { (s i).call with W := O i }) (pos i) le_rfl ((h i).height_part (cut i).first)]
    rw [← card_sdiff_add_card_eq_card (cut i).ssubset.subset, add_comm #(_ \ _)]
    exact nodes_add_lt (pos i) (pos_rest i)

/-- One level of the recursion. -/
private theorem descends_body [∀ i, DecidableEq (A i)] [∀ i, Enc.Injective (A i)] (h : ∀ i, (s i).Ok)
    (hq : PBd Θ fun i => effort (Fintype.card (Ω i))) : Descends Θ ans s fun i => Text.body (s i) := by
  have keeps (i) : Keeps (gen (s i).call.S) (s i).call.W := (h i).valid.keepsW
  have keepsΓ (i) : Keeps (gen (s i).call.S) (s i).call.Γ := (h i).valid.keepsΓ
  keep hs
  refine .ite (by poly) (.step (by poly) fun ⟨i, small⟩ => ?_)
    (.first? (by poly) (fun q => card_pos.1 (Nat.zero_lt_of_lt (not_le.1 q.2))) ?_)
  · have mem {g} := mem_isos_iff_of_card_le_one (keeps i) small (g := g)
    split_ifs with same
    exacts [Res.is_some (h i).valid.length fun g => by simp [mem, and_iff_left same],
      Res.is_none fun g hg => same (mem.1 hg).2]
  enter large, ω hω mem
  keep orbit ← course_orbit (V := fun i => (s i).call.W) (by poly) (by poly) keeps hω mem
  refine .ite (by poly) ?_ ?_
  · enter whole
    keep found ← course_orbits (V := fun i => (s i).call.Γ) (by poly) (by poly) keepsΓ
    keep family : Poly Θ fun i => dominant (s i).call.S (s i).call.Γ := by poly [dominant, ofSize]
    exact (descends_transCase hΩ hs h hq (fun i => (h i).transitive (not_le.1 (large i)) (whole i)) family).last
      (.step .var (·.2.2))
  · enter part
    exact descends_chain hΩ hs h orbit fun i => (h i).valid.cut (mem i) (part i)

end

variable [∀ i, DecidableEq (A i)] [∀ i, Enc.Injective (A i)]

/-- [HBD17, Theorem 1.1], [Bab16, Theorem 1.1.1]: the output describes the isomorphisms, and the time is polynomial in
`effort n ≤ (2 ^ (log n + 1) ^ 6) ^ 4096` and the length of the input. -/
theorem briskCosts_stringIso {ok w n} (hΩ : PolyEnum Θ Ω) (hA : Small Θ A fun _ _ => True) (hS : Poly Θ S)
    (hx : Poly Θ x) (hy : Poly Θ y) (hq : PBd Θ fun i => effort (Fintype.card (Ω i))) :
    BriskCosts Θ ans ok w n (fun i r => r.Is (iso (gen (S i)) univ (x i) (y i)))
      fun i => Text.stringIso (S i) (x i) (y i) := by
  keep generators ← course_tidy hΩ hS
  have start : Poly Θ fun i => State.fresh ⟨tidy (S i), univ, ∅, x i, y i⟩ := by poly
  obtain ⟨_, states, small⟩ := small_state hΩ hA
  have points := hΩ.card_bd
  refine .resize (.imp (.recurse (R := fun i => stateSig (Ω i) (A i)) (good := fun _ => State.Ok)
    (cor := fun _ s r => Res.Is r s.call.isos) (x := fun i => State.start (S i) (x i) (y i)) (fun _ => State.rank)
    (fun _ => weight) (fun _ s => weight s - 1) (descends_body hΩ.weaken .var (fun p => p.2.2) hq.weaken)
    (fun _ _ _ => Nat.sub_one_lt (lt_max_of_lt_left one_pos).ne') states small start (fun _ => ok_start) ?depth ?deep
    ?weight) fun i _ is => gen_strongGens (S := S i) (acts_perm _) ▸ is) ((small_res hΩ).mono fun _ _ is => ⟨_, is⟩)
  case depth => exact PolyU.bd (by poly [height, descents])
  case deep => exact fun _ => (State.rank_lt _).trans_eq (by rw [height_start])
  case weight =>
    have bound : PBd Θ fun i => max 1 (2 * Fintype.card (Ω i) * effort (Fintype.card (Ω i)) ^ 88) :=
      (PBd.const 1).max (((PBd.const 2).mul points).mul (hq.pow 88))
    refine bound.of_le fun i => max_le_max le_rfl ?_
    rw [height_start]
    exact Nat.mul_le_mul (Nat.sub_le ..) branching_pow_le

theorem briskCosts_graphIso {I A : Θ.ι → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)] [∀ i, Enumeration (I i)]
    [∀ i, Enc (I i)] [∀ i, Enc.Injective (I i)] [∀ i, DecidableEq (A i)] [∀ i, Enc (A i)] [∀ i, Enc.Injective (A i)]
    {ok w n} {c c' : ∀ i, I i → I i → A i} (hI : PolyEnum Θ I) (hc : Poly Θ c) (hc' : Poly Θ c')
    (hq : PBd Θ fun i => effort (Fintype.card (I i × I i))) :
    BriskCosts Θ ans ok w n (fun i => IsoAnswer (c i) (c' i)) fun i => Text.graphIso (c i) (c' i) := by
  have hII : PolyEnum Θ fun i => I i × I i := by poly
  have letters : Small Θ (fun i => Option (I i × I i)) fun _ _ => True :=
    (Small.mem hII.option).mono fun _ _ _ => Enumeration.complete _
  keep strings := by poly [renamed, place, Function.uncurry]
  keep generators := hII.list_map (.equiv_of_coe (.lam hII.weaken
    ((Poly.var.weaken.fst.equiv_swap Poly.var.weaken.snd Poly.var.fst).mk
      (Poly.var.weaken.fst.equiv_swap Poly.var.weaken.snd Poly.var.snd))))
  exact (briskCosts_stringIso hII letters generators strings.fst strings.snd hq).last
    (.step (by poly) fun q => isoAnswer_map q.2.2)

section
variable {I A : Type} [Fintype I] [DecidableEq I] [Enumeration I] [Enc I] [DecidableEq A] (c c' : I → I → A)

/-- What the text returns. -/
@[expose] def graphIso : Option (I → I) := (Text.graphIso c c').val

theorem yields_graphIso [Enc.Injective I] [Enc A] [Enc.Injective A] :
    Alg.Yields (S := noInterface) ⊤ ⊤ 0 (Text.graphIso c c') (graphIso c c') 0 ∧ IsoAnswer c c' (graphIso c c') :=
  (briskCosts_graphIso (Θ := ⟨Unit, fun _ => .nil, fun _ => 0⟩) (w := 0) (n := 0) .const (.const c) (.const c')
    (.const _)).value (ok := ⊤) (w' := 0) (c' := 0) |>.imp (·.yields ()) (· ())

end

end QL.Bab16
