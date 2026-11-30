/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Cited.HBD17.Tools
import QL.Cited.HBD17.Groups

/-! # Local certificates (Section 6.1 of [HBD17]) -/

public noncomputable section

namespace QL.Bab16

open Finset Equiv PermGroup
open scoped Pointwise

variable {Ω A : Type} [Fintype Ω] [DecidableEq Ω]

open Classical in
/-- The points that are affected by `K` (Definition 4.2). -/
@[expose] def affected (K : Subgroup (Perm Ω)) (T : Finset (Finset Ω)) : Finset Ω :=
  univ.filter fun ω => ¬Giant (fixer K {ω}) T

/-- The window `W` of `K`: the affected points in `Δ`. -/
@[expose] def window (K : Subgroup (Perm Ω)) (T : Finset (Finset Ω)) (Δ : Finset Ω) : Finset Ω := affected K T ∩ Δ

section
variable {K : Subgroup (Perm Ω)} {T : Finset (Finset Ω)} {Δ : Finset Ω} {h : Perm Ω} {ω : Ω}

private theorem mem_affected : ω ∈ affected K T ↔ ¬Giant (fixer K {ω}) T := by simp [affected]

private theorem window_subset : window K T Δ ⊆ Δ := inter_subset_right

/-- The set of affected points is canonical. -/
private theorem affected_conj : affected (MulAut.conj h • K) (h • T) = h • affected K T := by
  ext ω
  obtain ⟨ω, rfl⟩ := MulAction.surjective h ω
  rw [smul_mem_smul_finset_iff, mem_affected, mem_affected, ← smul_finset_singleton, fixer_conj, giant_conj]

private theorem Keeps.affected (hT : Keeps K T) : Keeps K (affected K T) :=
  .of_smul_eq fun _ hg => by rw [← affected_conj, Subgroup.conj_smul_eq_self_of_mem hg, hT.smul_eq hg]

private theorem Keeps.window (hT : Keeps K T) (hΔ : Keeps K Δ) : Keeps K (window K T Δ) := fun g hg ω hω =>
  mem_inter.2 ⟨hT.affected g hg ω (mem_inter.1 hω).1, hΔ g hg ω (mem_inter.1 hω).2⟩

end

/-! ## The groups `A(W)` and the certificates -/

section
variable (G : Subgroup (Perm Ω)) (Δ : Finset Ω) (x z : Ω → A) (T T' : Finset (Finset Ω))

open Classical in
/-- The group `A(W)` after `i` iterations, for the string `x` in the window `Δ`. -/
@[expose] def certGroup : ℕ → Subgroup (Perm Ω)
  | 0 => G ⊓ MulAction.stabilizer (Perm Ω) T
  | i + 1 => if Giant (certGroup i) T then aut (certGroup i) (window (certGroup i) T Δ) x else certGroup i

/-- `g` sends `x` to `z` in the window of iteration `i`, if this iteration takes place. -/
@[expose] def Matches (i : ℕ) (g : Perm Ω) : Prop :=
  Giant (certGroup G Δ x T i) T → ∀ ω ∈ window (certGroup G Δ x T i) T Δ, z (g ω) = x ω

/-- The set (10) after `i` iterations: the elements of `G` that send `T` to `T'` and `x` to `z`, as far as the windows
of `T` show. -/
@[expose] def certSet : ℕ → Set (Perm Ω)
  | 0 => {g | g ∈ G ∧ g • T = T'}
  | i + 1 => {g | g ∈ certSet i ∧ Matches G Δ x z T i g}

/-- The last group `A(W)`. -/
@[expose] def lastGroup : Subgroup (Perm Ω) := certGroup G Δ x T (Fintype.card Ω + 1)

/-- `T` has a certificate of fullness. -/
@[expose] def Full : Prop := Giant (lastGroup G Δ x T) T

/-- The certificate `K(T)`. -/
@[expose] def fullGroup : Subgroup (Perm Ω) := fixer (lastGroup G Δ x T) (affected (lastGroup G Δ x T) T)ᶜ

end

variable {G : Subgroup (Perm Ω)} {Δ : Finset Ω} {x y z : Ω → A} {T T' : Finset (Finset Ω)} {g h : Perm Ω} {i : ℕ}

private theorem certGroup_succ_le : certGroup G Δ x T (i + 1) ≤ certGroup G Δ x T i := by
  rw [certGroup]
  split
  exacts [aut_le, le_rfl]

theorem certGroup_le : certGroup G Δ x T i ≤ G ⊓ MulAction.stabilizer (Perm Ω) T := by
  induction i with
  | zero => rfl
  | succ i ih => exact certGroup_succ_le.trans ih

theorem keeps_certGroup : Keeps (certGroup G Δ x T i) T := .of_smul_eq fun _ hg => (certGroup_le hg).2

theorem of_mem_certSet (hg : g ∈ certSet G Δ x z T T' i) : g ∈ G ∧ g • T = T' := by
  induction i with
  | zero => exact hg
  | succ i ih => exact ih hg.1

private theorem window_subset_succ :
    window (certGroup G Δ x T i) T Δ ⊆ window (certGroup G Δ x T (i + 1)) T Δ :=
  inter_subset_inter_right fun _ hω => mem_affected.2 fun giant =>
    mem_affected.1 hω (giant.mono (inf_le_inf_right _ certGroup_succ_le))

section
variable (keeps : Keeps G Δ)
include keeps

/-- The window `W` is invariant under `A(W⁻)`. -/
private theorem keeps_window : Keeps (certGroup G Δ x T i) (window (certGroup G Δ x T i) T Δ) :=
  keeps_certGroup.window (keeps.mono (certGroup_le.trans inf_le_left))

private theorem mem_certGroup_succ :
    g ∈ certGroup G Δ x T (i + 1) ↔ g ∈ certGroup G Δ x T i ∧ Matches G Δ x x T i g := by
  rw [certGroup, Matches]
  split_ifs with giant
  · simp [mem_aut (keeps_window keeps), iso, giant]
  · simp [giant]

theorem certSet_self : certSet G Δ x x T T i = certGroup G Δ x T i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    ext g
    rw [SetLike.mem_coe, mem_certGroup_succ keeps, certSet, ih]
    rfl

/-- The set (10) is empty or a coset of `A(W)`. -/
theorem mem_certSet_iff (hh : h ∈ certSet G Δ x z T T' i) :
    g ∈ certSet G Δ x z T T' i ↔ h⁻¹ * g ∈ certGroup G Δ x T i := by
  obtain ⟨a, rfl⟩ : ∃ a, g = h * a := ⟨h⁻¹ * g, by simp⟩
  rw [inv_mul_cancel_left]
  induction i with
  | zero =>
    obtain ⟨mem, rfl⟩ := hh
    simp [certSet, certGroup, G.mul_mem_cancel_left mem, mul_smul]
  | succ i ih =>
    obtain ⟨before, matching⟩ := hh
    rw [mem_certGroup_succ keeps, ← ih before]
    refine and_congr_right fun ha => forall_congr' fun giant => forall₂_congr fun ω hω => ?_
    rw [Perm.mul_apply, matching giant (a ω) (keeps_window keeps a ((ih before).1 ha) ω hω)]

/-- An iteration that does not change the set (10) is followed by no iteration that does. -/
private theorem certSet_add (matching : ∀ g ∈ certSet G Δ x z T T' i, Matches G Δ x z T i g) (j : ℕ) :
    certSet G Δ x z T T' (i + j) = certSet G Δ x z T T' i := by
  have next : certSet G Δ x z T T' (i + 1) = certSet G Δ x z T T' i := Set.sep_eq_self_iff_mem_true.2 matching
  have group {h} (hh : h ∈ certSet G Δ x z T T' i) (j : ℕ) : certGroup G Δ x T (i + j) = certGroup G Δ x T i := by
    have once : certGroup G Δ x T (i + 1) = certGroup G Δ x T i := Subgroup.ext fun a => by
      rw [← inv_mul_cancel_left h a, ← mem_certSet_iff keeps (next ▸ hh), next, mem_certSet_iff keeps hh]
    induction j with
    | zero => rfl
    | succ j ih => rw [← add_assoc, certGroup, ih, ← certGroup, once]
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [← add_assoc, certSet, ih]
    exact Set.sep_eq_self_iff_mem_true.2 fun g hg => by simpa only [Matches, group hg j] using matching g hg

/-- The comparison of certificates respects isomorphisms. -/
theorem mul_mem_certSet (hh : h ∈ iso G Δ y z) : h * g ∈ certSet G Δ x z T (h • T') i ↔ g ∈ certSet G Δ x y T T' i := by
  induction i with
  | zero => simp [certSet, G.mul_mem_cancel_left hh.1, mul_smul]
  | succ i ih =>
    refine (and_congr_left' ih).trans (and_congr_right fun hg => forall_congr' fun _ => forall₂_congr fun ω hω => ?_)
    rw [Perm.mul_apply, hh.2 (g ω) (keeps g (of_mem_certSet hg).1 ω (window_subset hω))]

/-- The certificates are canonical. -/
theorem certGroup_smul (hh : h ∈ iso G Δ x y) : certGroup G Δ y (h • T) i = MulAut.conj h • certGroup G Δ x T i := by
  induction i with
  | zero =>
    ext a
    simp [mem_conj, certGroup, G.mul_mem_cancel_right hh.1, G.mul_mem_cancel_left (inv_mem hh.1), mul_smul,
      inv_smul_eq_iff]
  | succ i conj =>
    ext b
    obtain ⟨a, rfl⟩ := (MulAut.conj h).surjective b
    have moved : window (certGroup G Δ y (h • T) i) (h • T) Δ = h • window (certGroup G Δ x T i) T Δ := by
      rw [window, window, conj, affected_conj, smul_finset_inter, keeps.smul_eq hh.1]
    rw [← MulAut.smul_def, Subgroup.smul_mem_pointwise_smul_iff, mem_certGroup_succ keeps, mem_certGroup_succ keeps,
      Matches, Matches, moved, conj, Subgroup.smul_mem_pointwise_smul_iff, giant_conj, forall_smul]
    refine and_congr_right fun ha => forall_congr' fun _ => forall₂_congr fun ω hω => ?_
    simp [hh.2 ω (window_subset hω), hh.2 (a ω) (keeps a (certGroup_le ha).1 ω (window_subset hω))]

theorem full_smul (hh : h ∈ iso G Δ x y) : Full G Δ y (h • T) ↔ Full G Δ x T :=
  (congrArg (Giant · _) (certGroup_smul keeps hh)).to_iff.trans giant_conj

theorem fullGroup_smul (hh : h ∈ iso G Δ x y) : fullGroup G Δ y (h • T) = MulAut.conj h • fullGroup G Δ x T := by
  have conj : lastGroup G Δ y (h • T) = MulAut.conj h • lastGroup G Δ x T := certGroup_smul keeps hh
  have compl (s : Finset Ω) : (h • s)ᶜ = h • sᶜ := by
    ext
    simp [← inv_smul_mem_iff]
  rw [fullGroup, fullGroup, conj, affected_conj, compl, fixer_conj]

/-- The window grows in each iteration until it does not grow anymore. -/
private theorem matches_or_le_card_window (giant : Giant (certGroup G Δ x T i) T) :
    (∀ g ∈ certGroup G Δ x T i, Matches G Δ x x T i g) ∨ i ≤ #(window (certGroup G Δ x T i) T Δ) := by
  induction i with
  | zero => exact .inr (Nat.zero_le _)
  | succ i ih =>
    have before := giant.mono certGroup_succ_le
    obtain matching | le := ih before
    · have stable : certGroup G Δ x T (i + 1) = certGroup G Δ x T i :=
        certGroup_succ_le.antisymm fun g hg => (mem_certGroup_succ keeps).2 ⟨hg, matching g hg⟩
      simpa only [Matches, stable] using .inl matching
    · obtain same | lt := (window_subset_succ (G := G) (Δ := Δ) (x := x) (T := T) (i := i)).eq_or_ssubset
      · exact .inl fun g hg _ => same ▸ ((mem_certGroup_succ keeps).1 hg).2 before
      · exact .inr (le.trans_lt (card_lt_card lt))

/-- `K(T)` consists of automorphisms. -/
theorem fullGroup_le_aut (full : Full G Δ x T) : fullGroup G Δ x T ≤ aut G Δ x := by
  intro g hg
  obtain ⟨mem, fixes⟩ := mem_fixer.1 hg
  have matching : ∀ g ∈ lastGroup G Δ x T, Matches G Δ x x T (Fintype.card Ω + 1) g :=
    (matches_or_le_card_window keeps full).resolve_right (Nat.lt_succ_of_le (card_le_univ _)).not_ge
  refine (mem_aut keeps).2 ⟨(certGroup_le mem).1, fun ω hω => ?_⟩
  by_cases hit : ω ∈ affected (lastGroup G Δ x T) T
  · exact matching g mem full ω (mem_inter.2 ⟨hit, hω⟩)
  · exact congrArg x (fixes ω (mem_compl.2 hit))

end

/-- `K(T)` acts on `T` as a giant. -/
theorem giant_fullGroup (hk : testSize (Fintype.card Ω) ≤ #T) (full : Full G Δ x T) : Giant (fullGroup G Δ x T) T := by
  have keeps : Keeps (lastGroup G Δ x T) T := keeps_certGroup
  refine giant_fixer keeps hk full ?_ fun ω hω => not_not.1 (mem_affected.not.1 (mem_compl.1 hω))
  rw [compl_eq_univ_sdiff]
  exact keeps_univ.sdiff keeps.affected

/-- A description of the set (10) contains generators of `A(W)`. -/
theorem Res.Is.gen_eq_certGroup {p : Coset Ω} (keeps : Keeps G Δ) (h : Res.Is (some p) (certSet G Δ x z T T' i)) :
    gen p.gens = certGroup G Δ x T i :=
  h.gen_eq fun _ => mem_certSet_iff keeps h.rep_mem

/-! ## The procedure -/

section
variable [Enumeration Ω] {S : List (Perm Ω)} {Γ : Finset (Finset Ω)} {ν : ℕ}

/-- The orbits of the kernel `N` in the window are short (Proposition 4.4 (b)). -/
private theorem fits_window {L : List (Perm Ω)} (sc : Scene ν S Δ Γ)
    (hL : gen L = certGroup (gen S) Δ x T i) (giant : Giant (gen L) T) :
    Call.Fits ν Δ #Γ ⟨(describe (fixer ⊤ T) L).2, window (gen L) T Δ, ∅, x, y⟩ := by
  have keepsT : Keeps (gen L) T := hL ▸ keeps_certGroup
  have keepsΔ : Keeps (gen L) Δ := sc.keepsΔ.mono (hL ▸ certGroup_le.trans inf_le_left)
  refine .of_short length_describe_le ((keepsT.window keepsΔ).mono (gen_kernel.trans_le inf_le_left)) window_subset
    sc.card fun ω hω => ?_
  rw [gen_kernel]
  have half : 2 * #(orbitIn (fixer (gen L) T) (window (gen L) T Δ) ω) ≤ ν :=
    calc 2 * #(orbitIn (fixer (gen L) T) (window (gen L) T Δ) ω) ≤ 2 * #(orbitIn (fixer (gen L) T) univ ω) := by
          grw [orbitIn_mono le_rfl (subset_univ _)]
      _ ≤ #(orbitIn (gen L) univ ω) := two_mul_card_orbitIn_le giant (mem_affected.1 (mem_inter.1 hω).1)
      _ ≤ #Δ := card_le_card (keepsΔ.orbitIn_subset (window_subset hω))
      _ ≤ ν := sc.card
  omega

/-- The state `s` before iteration `i`: the old window, on which the members of the set (10) send `x` to `z`, and a
description of this set. -/
private structure Reached (G : Subgroup (Perm Ω)) (Δ : Finset Ω) (x z : Ω → A) (T T' : Finset (Finset Ω)) (i : ℕ)
    (s : Finset Ω × Res Ω) : Prop where
  is : s.2.Is (certSet G Δ x z T T' i)
  le : i ≤ #s.1
  sub : s.1 ⊆ window (certGroup G Δ x T i) T Δ
  maps : ∀ g ∈ certSet G Δ x z T T' i, ∀ ω ∈ s.1, z (g ω) = x ω

variable (sc : Scene ν S Δ Γ) {s : Finset Ω × Res Ω} {p : Coset Ω}
include sc

/-- The elements that send `T` to `T'`. -/
private theorem Reached.start : Reached (gen S) Δ x z T T' 0 (∅, ((describe (MulAction.stabilizer _ T) S).1.find?
    (· • T = T')).map fun τ => ⟨(describe (MulAction.stabilizer _ T) S).2, τ⟩) := by
  refine ⟨?_, le_rfl, empty_subset _, by simp⟩
  rcases found : (describe (MulAction.stabilizer _ T) S).1.find? (· • T = T') with _ | τ
  · refine Res.is_none fun g hg => ?_
    obtain ⟨σ, hσ, same⟩ := exists_smul_eq (y := T) hg.1
    simpa [same, hg.2] using List.find?_eq_none.1 found σ hσ
  · have start : τ ∈ certSet (gen S) Δ x z T T' 0 :=
      ⟨mem_of_mem_describe (acts_perm _) (List.mem_of_find?_eq_some found), by simpa using List.find?_some found⟩
    exact Res.is_some length_describe_le fun g => by
      rw [mem_certSet_iff sc.keepsΔ start, certGroup, gen_describe (acts_perm _)]

omit [Enumeration Ω] in
/-- The set (10) is final when the iteration stops. -/
private theorem Reached.stop (h : Reached (gen S) Δ x z T T' i s)
    (stop : ∀ p ∈ s.2, Giant (gen p.gens) T → window (gen p.gens) T Δ = s.1) :
    s.2.Is (certSet (gen S) Δ x z T T' (Fintype.card Ω + 1)) := by
  obtain ⟨j, sum⟩ : ∃ j, Fintype.card Ω + 1 = i + j :=
    Nat.exists_eq_add_of_le (Nat.le_succ_of_le (h.le.trans (card_le_univ _)))
  rw [sum, certSet_add sc.keepsΔ fun g hg giant => ?_]
  · exact h.is
  obtain ⟨W, _ | p⟩ := s
  · exact absurd hg h.is.notMem
  have group : gen p.gens = certGroup (gen S) Δ x T i := h.is.gen_eq_certGroup sc.keepsΔ
  exact group ▸ stop p rfl (group ▸ giant) ▸ h.maps g hg

omit [Enumeration Ω] in
/-- Equations (9) and (11); the window grows. -/
private theorem Reached.round (h : Reached (gen S) Δ x z T T' i s) (found : s.2 = some p) (giant : Giant (gen p.gens) T)
    (ne : window (gen p.gens) T Δ ≠ s.1) {r : Res Ω}
    (update : r.Is (iso (gen p.gens) (window (gen p.gens) T Δ) x (z ∘ p.rep))) :
    (∃ j, Reached (gen S) Δ x z T T' j (window (gen p.gens) T Δ, r.shift p.rep)) ∧
      Fintype.card Ω - #(window (gen p.gens) T Δ) < Fintype.card Ω - #s.1 := by
  have is : Res.Is (some p) _ := found ▸ h.is
  have group : gen p.gens = certGroup (gen S) Δ x T i := is.gen_eq_certGroup sc.keepsΔ
  have grows : #s.1 < #(window (gen p.gens) T Δ) := card_lt_card (ssubset_of_ne_of_subset ne.symm (group ▸ h.sub))
  refine ⟨⟨i + 1, ?_, h.le.trans_lt grows, group ▸ window_subset_succ, fun g hg => group ▸ hg.2 (group ▸ giant)⟩,
    Nat.sub_lt_sub_left (grows.trans_le (card_le_univ _)) grows⟩
  convert update.shift p.rep using 1
  ext g
  simp [certSet, Matches, inv_mul_mem_iso, is.mem_iff, ← group, giant]

end

open Classical in
/-- The end of the iterations: a description of the set `s`, with the affected points if `T` is full. -/
structure Last.Is (last : Last Ω) (s : Set (Perm Ω)) (T : Finset (Finset Ω)) : Prop where
  is : Res.Is (last.map Prod.fst) s
  points : ∀ p ∈ last, p.2 = if Giant (gen p.1.gens) T then some (affected (gen p.1.gens) T) else none

theorem Last.Is.gen_eq {last : Last Ω} (keeps : Keeps G Δ) {p} (found : last = some p)
    (h : last.Is (certSet G Δ x z T T' (Fintype.card Ω + 1)) T) : gen p.1.gens = lastGroup G Δ x T :=
  Res.Is.gen_eq_certGroup keeps (found ▸ h).is

/-! ## Time -/

/-- The number of calls for one comparison. -/
@[expose] def certCalls (n k : ℕ) : ℕ := (n + 1) * (k.factorial + 1)

variable {Θ : Ctx} {Ω A : Θ.ι → Type} [∀ i, Fintype (Ω i)] [∀ i, DecidableEq (Ω i)] [∀ i, Enumeration (Ω i)]
  [∀ i, Enc (Ω i)] [∀ i, Enc.Injective (Ω i)] {S L : ∀ i, List (Perm (Ω i))} {Δ : ∀ i, Finset (Ω i)}
  {Γ T T' : ∀ i, Finset (Finset (Ω i))}

private theorem course_affected {X : Θ.ι → Interface} [∀ i, InterfaceCode (X i)] {ans : ∀ i, AllowedAnswers (X i)}
    {ok w n} (hΩ : PolyEnum Θ Ω) (hL : Poly Θ L) (hT : Poly Θ T) (keeps : ∀ i, Keeps (gen (L i)) (T i))
    (card : ∀ i, #(T i) ≤ Fintype.card (Ω i)) :
    Course Θ ans ok w (fun i => Text.affected (L i) (T i)) (fun i => affected (gen (L i)) (T i)) n := by
  classical
  refine (Course.unionOver (v := fun i ω => if decide (Giant (gen (fixGens (L i) {ω})) (T i)) then ∅ else {ω})
    (d := fun _ _ => 0) hΩ ?_ fun i ω => ?_).mono (by simp)
  · enter ω hω mem
    keep stabilizer ← course_fixGens hΩ hL (by poly) (fun _ => keeps_univ) (fun _ => subset_univ _) fun _ => le_rfl
    keep giant ← course_isGiant hΩ stabilizer hT (fun i => (keeps i).mono (gen_fixGens.trans_le inf_le_left)) card
    exact .ite giant.eq_true (.pure (by poly)) (.pure (by poly))
  · simp only [mem_affected, gen_fixGens, Enumeration.complete, true_and]
    refine ⟨fun h => ⟨ω, by simp [h]⟩, fun ⟨ω', h⟩ => ?_⟩
    split_ifs at h with giant <;> simp_all

variable [∀ i, Enc (A i)] {ν : Θ.ι → ℕ} {x z : ∀ i, Ω i → A i} (st : Stage Θ ν S Δ Γ) (hx : Poly Θ x) (hT : Poly Θ T)
  (hTΓ : ∀ i, T i ⊆ Γ i) (card : ∀ i, #(T i) ≤ testSize (Fintype.card (Ω i)))
include st hx hT hTΓ card

private theorem counts_certRound (hz : Poly Θ z) {s : ∀ i, Finset (Ω i) × Res (Ω i)} (hs : Poly Θ s)
    (reached : ∀ i, ∃ j, Reached (gen (S i)) (Δ i) (x i) (z i) (T i) (T' i) j (s i)) :
    Counts Θ ν Δ Γ (fun i => (testSize (Fintype.card (Ω i))).factorial + 1)
      (fun i => Sum.elim (fun s' => (∃ j, Reached (gen (S i)) (Δ i) (x i) (z i) (T i) (T' i) j s') ∧
          Fintype.card (Ω i) - #s'.1 < Fintype.card (Ω i) - #(s i).1)
        (Last.Is · (certSet (gen (S i)) (Δ i) (x i) (z i) (T i) (T' i) (Fintype.card (Ω i) + 1)) (T i)))
      fun i => Text.certRound (Δ i) (x i) (z i) (T i) (s i) := by
  choose j reached using reached
  have points (i) : #(T i) ≤ Fintype.card (Ω i) := (card_le_card (hTΓ i)).trans (st.scene i).card_le
  have few (i) : (#(T i)).factorial ≤ big (Fintype.card (Ω i)) :=
    (Nat.factorial_le_pow _).trans (pow_le_big (Nat.le_succ_of_le (points i)) (card i) (points i))
  have stop (i) {r} (e : (s i).2 = r) := e ▸ (reached i).stop (st.scene i)
  keep hs
  refine .option_elim hs.snd (.pure (by poly) fun q => ⟨stop q.1 q.2 nofun, nofun⟩) ?_
  enter p hp found
  have group (i) : gen (p i).gens = certGroup (gen (S i)) (Δ i) (x i) (T i) (j i) :=
    Res.Is.gen_eq_certGroup (st.scene i).keepsΔ (found i ▸ (reached i).is)
  have keeps (i) : Keeps (gen (p i).gens) (T i) := group i ▸ keeps_certGroup
  refine briskCosts_ifGiant st.enum (by poly) hT keeps points ?_
    (.pure (by poly) fun q => ⟨stop q.1 (found _) (by simp [q.2]), by simp [q.2]⟩)
  enter giant
  keep hit ← course_affected st.enum (by poly) hT keeps points
  keep hW : Poly Θ fun i => window (gen (p i).gens) (T i) (Δ i) := hit.finset_inter st.window
  refine .ite (hW.eq hs.fst) (.pure (by poly) fun q => ⟨stop q.1 (found _) (by simp [window, q.2]), by simp [giant]⟩)
    ?_
  enter grows
  have update := counts_toSubgroup (y := fun i => z i ∘ (p i).rep) st hW hx (by poly) (by poly) .finset_empty
    (poly_mem_fixer st.enum hT) (st.big.of_le few) (fun i => relIndex_fixer_le (keeps i))
    (fun i => group i ▸ keeps_window (st.scene i).keepsΔ) fun i => fits_window (st.scene i) (group i) (giant i)
  exact (update.mono fun i => (Nat.factorial_le (card i)).trans (Nat.le_succ _)).last
    (.pure (by poly) fun q => (reached _).round (st.scene _) (found _) (giant _) (grows _) q.2.2)

theorem counts_cert (hz : Poly Θ z) (hT' : Poly Θ T') :
    Counts Θ ν Δ Γ (fun i => certCalls (Fintype.card (Ω i)) (testSize (Fintype.card (Ω i))))
      (fun i => (Last.Is · (certSet (gen (S i)) (Δ i) (x i) (z i) (T i) (T' i) (Fintype.card (Ω i) + 1)) (T i)))
      fun i => Text.cert (S i) (Δ i) (x i) (z i) (T i) (T' i) := by
  have index (i) : (MulAction.stabilizer _ (T i)).relIndex (gen (S i)) ≤ big (Fintype.card (Ω i)) + 1 := by
    have subsets : Keeps (gen (S i)) ((Γ i).powersetCard #(T i)) := fun g hg U hU => by
      rw [← (st.scene i).keepsΓ.smul_eq hg, powersetCard_smul]
      exact smul_mem_smul_finset hU
    refine relIndex_stabilizer_le (subsets.encard_orbit_le (mem_powersetCard.2 ⟨hTΓ i, rfl⟩) ?_)
    grw [card_powersetCard, Nat.choose_le_pow, (st.scene i).card_le]
    exact pow_le_big (Nat.le_succ _) (card i) ((card_le_card (hTΓ i)).trans (st.scene i).card_le)
  keep described ← course_describe st.enum st.gens ((poly_perm_smul st.enum.weaken .var hT.weaken).eq hT.weaken)
    ((st.big.add (.const 1)).of_le index)
  keep start := by poly
  refine .loop (fun i s => ∃ j, Reached (gen (S i)) (Δ i) (x i) (z i) (T i) (T' i) j s)
    (fun i s => Fintype.card (Ω i) - #s.1) (by poly) (((Small.finset_enum st.enum).prod (small_res st.enum)).mono
      fun _ _ ⟨_, h⟩ => ⟨trivial, _, h.is⟩) (st.enum.card.bd.of_le fun _ => Nat.sub_le ..)
    (fun i => ⟨0, .start (st.scene i)⟩) ?_
  enter s hs reached
  exact counts_certRound st hx hT hTΓ card hz hs reached

/-- Generators of `K(T)` if `T` is full. -/
theorem counts_fullGens :
    Counts Θ ν Δ Γ (fun i => certCalls (Fintype.card (Ω i)) (testSize (Fintype.card (Ω i))))
      (fun i L => gen L = ⨆ _ : Full (gen (S i)) (Δ i) (x i) (T i), fullGroup (gen (S i)) (Δ i) (x i) (T i))
      fun i => Text.fullGens (S i) (Δ i) (x i) (T i) := by
  refine (counts_cert st hx hT hTΓ card hx hT).last ?_
  enter last hl is
  refine .option_elim hl (.pure .nil fun q => ?_) ?_
  · exact absurd ((certSet_self (st.scene _).keepsΔ).ge (one_mem (certGroup ..))) (q.2 ▸ is q.1).is.notMem
  enter p hp found
  have group (i) := (is i).gen_eq (st.scene i).keepsΔ (found i)
  have points (i) := (is i).points _ (found i)
  refine .option_elim hp.snd (.pure .nil fun q => ?_) ?_
  · rw [gen_nil, iSup_neg (by simpa [Full, ← group, q.2] using points q.1)]
  enter hit hh full
  refine (course_fixGens st.enum (by poly) (by poly) (fun _ => keeps_univ) (fun _ => subset_univ _)
    fun _ => le_rfl).briskCosts fun i => ?_
  obtain ⟨giant, affected⟩ := Option.ite_none_right_eq_some.1 ((points i).symm.trans (full i))
  rw [gen_fixGens, Full, fullGroup, ← group, iSup_pos giant, Option.some_inj.1 affected]

end QL.Bab16
