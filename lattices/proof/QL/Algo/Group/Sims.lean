/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Routines.Sims
public import QL.Algo.Group.Cosets

/-! # The algorithm of Schreier and Sims ([HBD17], Algorithm 1): what it computes -/

public noncomputable section

namespace QL.PermGroup.Sims

variable {G : Type} [Group G] {L : ℕ → Subgroup G} {K : Subgroup G} {C : List (List G)} {c A : List G} {g γ : G}
  {i d : ℕ} {P : G → Prop}

/-! ## Tables of representatives -/

/-- The chain without its first member. -/
abbrev next (L : ℕ → Subgroup G) (i : ℕ) : Subgroup G := L (i + 1)

/-- The group `G_d` of the chain that starts with `K`. -/
@[expose] def term : ℕ → (ℕ → Subgroup G) → Subgroup G → Subgroup G
  | 0, _, K => K
  | d + 1, L, K => term d (next L) (K ⊓ L 0)

/-- The sum of the indices `[G_i : G_(i+1)]`, `i < d`. -/
@[expose] def room : ℕ → (ℕ → Subgroup G) → Subgroup G → ℕ
  | 0, _, _ => 0
  | d + 1, L, K => (L 0).relIndex K + room d (next L) (K ⊓ L 0)

/-- What Filter requires: `e ∈ C_i ⊆ G_i`, and `C_i → G_i / G_(i+1)` is injective. The chain ends with `{e}`. -/
@[expose] def Sound : List (List G) → (ℕ → Subgroup G) → Subgroup G → Prop
  | [], _, K => K = ⊥
  | c :: C, L, K => (∀ h ∈ c, h ∈ K) ∧ 1 ∈ c ∧ c.Pairwise (fun a b => a⁻¹ * b ∉ L 0) ∧ Sound C (next L) (K ⊓ L 0)

/-- `g ∈ C₀ C₁ ⋯` -/
@[expose] def Product : List (List G) → G → Prop
  | [], g => g = 1
  | c :: C, g => ∃ h ∈ c, Product C (h⁻¹ * g)

/-- `P` holds of the products `b a` with `a ∈ C_j`, `b ∈ C_k`, `j ≤ k`. -/
@[expose] def Closed (P : G → Prop) : List (List G) → Prop
  | [] => True
  | c :: C => (∀ a ∈ c, ∀ b ∈ (c :: C).flatten, P (b * a)) ∧ Closed P C

private theorem Sound.mem (h : Sound (c :: C) L K) : ∀ a ∈ c, a ∈ K := h.1

private theorem Sound.one_mem (h : Sound (c :: C) L K) : 1 ∈ c := h.2.1

private theorem Sound.apart (h : Sound (c :: C) L K) : c.Pairwise fun a b => a⁻¹ * b ∉ L 0 := h.2.2.1

private theorem Sound.tail (h : Sound (c :: C) L K) : Sound C (next L) (K ⊓ L 0) := h.2.2.2

theorem sound_start (ends : term d L K = ⊥) : Sound (.replicate d [1]) L K := by
  induction d generalizing L K with
  | zero => exact ends
  | succ d ih => exact ⟨by simp, by simp, by simp, ih ends⟩

theorem Sound.gen_le (h : Sound C L K) : gen C.flatten ≤ K := by
  induction C generalizing L K with
  | nil => simp
  | cons c C ih => exact gen_append.trans_le (sup_le (PermGroup.gen_le.2 h.mem) ((ih h.tail).trans inf_le_left))

theorem Sound.product_one (h : Sound C L K) : Product C 1 := by
  induction C generalizing L K with
  | nil => rfl
  | cons c C ih => exact ⟨1, h.one_mem, by simpa using ih h.tail⟩

theorem Product.mem_gen (h : Product C g) : g ∈ gen C.flatten := by
  induction C generalizing g with
  | nil => exact h ▸ one_mem _
  | cons c C ih =>
    obtain ⟨a, ha, rest⟩ := h
    rw [← mul_inv_cancel_left a g]
    exact mul_mem (PermGroup.mem_gen (by simp [ha])) (gen_mono (by simp) (ih rest))

/-- A product that lies in `G₁` begins with `e`. -/
theorem Product.tail (h : Product (c :: C) g) (sound : Sound (c :: C) L K) (mem : g ∈ L 0) : Product C g := by
  obtain ⟨a, ha, rest⟩ := h
  have lower : a⁻¹ * g ∈ L 0 := (sound.tail.gen_le rest.mem_gen).2
  have inside : a⁻¹ * 1 ∈ L 0 := by simpa using mul_mem lower (inv_mem mem)
  have symm : Std.Symm fun a b : G => a⁻¹ * b ∉ L 0 := ⟨fun _ _ h h' => h (by simpa using inv_mem h')⟩
  obtain rfl : a = 1 := by_contra fun ne => sound.apart.forall ha sound.one_mem ne inside
  simpa using rest

theorem Product.modify (h : Product C g) : Product (C.modify i (· ++ [γ])) g := by
  induction C generalizing g i with
  | nil => simpa using h
  | cons c C ih =>
    obtain ⟨a, ha, rest⟩ := h
    cases i
    exacts [⟨a, by simp [ha], rest⟩, ⟨a, ha, ih rest⟩]

omit [Group G] in
theorem mem_flatten_modify (h : g ∈ (C.modify i (· ++ [γ])).flatten) : g ∈ C.flatten ∨ g = γ := by
  induction C generalizing i with
  | nil => simp at h
  | cons c C ih => cases i <;> simp at h ih ⊢ <;> grind

theorem Closed.mono (h : Closed P C) {P' : G → Prop} (le : ∀ g, P g → P' g) : Closed P' C := by
  induction C with
  | nil => trivial
  | cons c C ih => exact ⟨fun a ha b hb => le _ (h.1 a ha b hb), ih h.2⟩

theorem closed_start (one : P 1) : Closed P (.replicate d [1]) := by
  induction d with
  | zero => trivial
  | succ d ih => exact ⟨by simp [one], ih⟩

/-- Line 9 lists the new products. -/
theorem Closed.modify (h : Closed P C) (left : ∀ a ∈ ((C.modify i (· ++ [γ])).take (i + 1)).flatten, P (γ * a))
    (right : ∀ b ∈ ((C.modify i (· ++ [γ])).drop i).flatten, P (b * γ)) : Closed P (C.modify i (· ++ [γ])) := by
  induction C generalizing i with
  | nil => simp [Closed]
  | cons c C ih =>
    cases i with
    | zero =>
      refine ⟨fun a ha b hb => ?_, h.2⟩
      obtain old | rfl : a ∈ c ∨ a = γ := by simpa using ha
      · obtain old' | rfl := mem_flatten_modify (C := c :: C) (i := 0) hb
        exacts [h.1 a old b old', left a (by simp [old])]
      · exact right b hb
    | succ i =>
      refine ⟨fun a ha b hb => ?_, ih h.2 (fun a ha => left a (List.mem_append_right _ ha)) right⟩
      obtain old | rfl := mem_flatten_modify (C := c :: C) (i := i + 1) hb
      exacts [h.1 a ha b old, left a (List.mem_append_left _ ha)]

instance [Finite K] {H : Subgroup G} : Finite ↥(K ⊓ H) := .of_injective _ (Subgroup.inclusion_injective inf_le_left)

section
variable [Finite K]

/-- If the products of line 9 pass through the filter, so does the group that the representatives generate. -/
theorem Closed.product (h : Closed P C) (sound : Sound C L K) (pass : ∀ g ∈ K, P g → Product C g)
    (hg : g ∈ gen C.flatten) : Product C g := by
  induction C generalizing L K g with
  | nil => simpa [Product] using hg
  | cons c C ih =>
    have lower {x} : x ∈ gen C.flatten → Product C x :=
      ih h.2 sound.tail fun x hx px => (pass x hx.1 px).tail sound hx.2
    replace hg : g ∈ Submonoid.closure {g | g ∈ (c :: C).flatten} :=
      (Subgroup.closure_toSubmonoid_of_isOfFinOrder fun x hx =>
        (K.subtype.isOfFinOrder (isOfFinOrder_of_finite ⟨x, sound.gen_le (mem_gen hx)⟩) :)).le hg
    induction hg using Submonoid.closure_induction_left with
    | one => exact sound.product_one
    | mul_left b hb x _ hx =>
      obtain ⟨a, ha, rest⟩ := hx
      obtain ⟨a', ha', rest'⟩ := pass _ (mul_mem (sound.gen_le (mem_gen hb)) (sound.mem a ha)) (h.1 a ha b hb)
      exact ⟨a', ha', lower (by simpa [mul_assoc] using mul_mem rest'.mem_gen rest.mem_gen)⟩

omit [Finite K] in
private theorem Sound.ncard_head (h : Sound (c :: C) L K) :
    {x | x ∈ c.map (QuotientGroup.mk : G → G ⧸ L 0)}.ncard = c.length := by
  classical rw [← List.coe_toFinset, Set.ncard_coe_finset,
    List.toFinset_card_of_nodup (List.pairwise_map.2 (h.apart.imp (QuotientGroup.eq.not.2 ·))), List.length_map]

omit [Finite K] in
private theorem Sound.head_subset (h : Sound (c :: C) L K) :
    {x | x ∈ c.map QuotientGroup.mk} ⊆ MulAction.orbit K ((1 : G) : G ⧸ L 0) := fun x hx => by
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
  exact ⟨⟨a, h.mem a ha⟩, by simp [Subgroup.smul_def]⟩

theorem Sound.length_head_le (h : Sound (c :: C) L K) : c.length ≤ (L 0).relIndex K := by
  rw [← MulAction.stabilizer_quotient (L 0), relIndex_stabilizer, ← h.ncard_head]
  exact Set.ncard_le_ncard h.head_subset (Set.finite_range _)

theorem Sound.length_le (h : Sound C L K) : C.flatten.length ≤ room C.length L K := by
  induction C generalizing L K with
  | nil => simp
  | cons c C ih => exact List.length_append.trans_le (add_le_add h.length_head_le (ih h.tail))

end

/-- What Algorithm 1 ensures. -/
structure Complete (C : List (List G)) (L : ℕ → Subgroup G) (K : Subgroup G) : Prop where
  sound : Sound C L K
  product : ∀ g ∈ K, Product C g

theorem Complete.gen_eq (h : Complete C L K) : gen C.flatten = K :=
  h.sound.gen_le.antisymm fun g hg => (h.product g hg).mem_gen

theorem Complete.tail (h : Complete (c :: C) L K) : Complete C (next L) (K ⊓ L 0) :=
  ⟨h.sound.tail, fun g hg => (h.product g hg.1).tail h.sound hg.2⟩

theorem Complete.exists_mem (h : Complete (c :: C) L K) (hg : g ∈ K) : ∃ a ∈ c, a⁻¹ * g ∈ L 0 :=
  have ⟨a, ha, rest⟩ := h.product g hg
  ⟨a, ha, (h.sound.tail.gen_le rest.mem_gen).2⟩

theorem Complete.mem_head (h : Complete (c :: C) L K) : ∀ a ∈ c, a ∈ K := h.sound.mem

theorem Complete.length_head (h : Complete (c :: C) L K) : c.length = (L 0).relIndex K := by
  rw [← MulAction.stabilizer_quotient (L 0), relIndex_stabilizer, ← h.sound.ncard_head]
  refine congrArg _ (h.sound.head_subset.antisymm ?_)
  rintro _ ⟨g, rfl⟩
  obtain ⟨a, ha, e⟩ := h.exists_mem g.2
  exact List.mem_map.2 ⟨a, ha, by simpa [Subgroup.smul_def, QuotientGroup.eq] using e⟩

theorem Complete.drop (h : Complete C L K) (le : i ≤ C.length) :
    Complete (C.drop i) (fun j => L (j + i)) (term i L K) := by
  induction i generalizing C L K with
  | zero => exact h
  | succ i ih =>
    obtain _ | ⟨c, C⟩ := C
    · cases le
    · exact ih h.tail (Nat.le_of_succ_le_succ le)

/-! ## Filter -/

open Classical in
/-- The value of Filter at the levels `i, i + 1, …`, whose sets are `C`. -/
@[expose] def sift (L : ℕ → Subgroup G) : List (List G) → ℕ → G → ℕ × G
  | [], i, _ => (i, 1)
  | c :: C, i, g => (c.find? fun h => h⁻¹ * g ∈ L i).elim (i, g) fun h => sift L C (i + 1) (h⁻¹ * g)

theorem sift_succ : sift L C (i + 1) g = (sift (next L) C i g).map (· + 1) id := by
  induction C generalizing i g with
  | nil => rfl
  | cons c C ih =>
    simp only [sift, ih]
    cases c.find? _ <;> rfl

/-- What Filter ensures: `g` is a product, or it becomes one when `γ` is added to `C_i`. -/
theorem sift_spec (h : Sound C L K) (hg : g ∈ K) {p} (e : sift L C 0 g = p) :
    (p.2 = 1 → Product C g) ∧ (p.2 ≠ 1 → p.2 ∈ K ∧ Sound (C.modify p.1 (· ++ [p.2])) L K ∧
      Product (C.modify p.1 (· ++ [p.2])) g ∧ (C.modify p.1 (· ++ [p.2])).flatten.length = C.flatten.length + 1) := by
  classical
  induction C generalizing L K g p with
  | nil => exact e ▸ ⟨fun _ => h.le hg, fun ne => absurd rfl ne⟩
  | cons c C ih =>
    rw [sift] at e
    rcases found : c.find? fun h => h⁻¹ * g ∈ L 0 with _ | a <;> rw [found] at e <;> subst e
    · have new (a) (ha : a ∈ c) : a⁻¹ * g ∉ L 0 := by simpa using List.find?_eq_none.1 found a ha
      refine ⟨fun one => (new 1 h.one_mem (by simp [show g = 1 from one])).elim, fun _ => ⟨hg, ⟨?_, by simp [h.one_mem],
        ?_, h.tail⟩, ⟨g, by simp, by simpa using h.tail.product_one⟩, by simp; omega⟩⟩
      · simpa [or_imp, forall_and, hg] using h.mem
      · exact List.pairwise_append.2 ⟨h.apart, by simp, by simpa using new⟩
    · have ha := List.mem_of_find?_eq_some found
      have lower : a⁻¹ * g ∈ K ⊓ L 0 :=
        Subgroup.mem_inf.2 ⟨mul_mem (inv_mem (h.mem a ha)) hg, by simpa using List.find?_some found⟩
      obtain ⟨done, grows⟩ := ih h.tail lower rfl
      rw [Option.elim_some, sift_succ]
      refine ⟨fun one => ⟨a, ha, done one⟩, fun ne => ?_⟩
      obtain ⟨mem, sound, product, length⟩ := grows ne
      exact ⟨mem.1, ⟨h.mem, h.one_mem, h.apart, sound⟩, ⟨a, ha, product⟩, by simp at length ⊢; omega⟩

/-! ## The main loop -/

variable {s s' : List (List G) × List G}

open Classical in
/-- One round from `((C_i), B)`. -/
@[expose] def round (L : ℕ → Subgroup G) (s : List (List G) × List G) : (List (List G) × List G) ⊕ List (List G) :=
  s.2.head?.elim (.inr s.1) fun g =>
    let p := sift L s.1 0 g
    let C := s.1.modify p.1 (· ++ [p.2])
    if p.2 = 1 then .inl (s.1, s.2.tail)
    else .inl (C, s.2.tail ++ (C.take (p.1 + 1)).flatten.map (p.2 * ·) ++ (C.drop p.1).flatten.map (· * p.2))

/-- A number that drops in each round, if there are at most `T` representatives. -/
@[expose] def weight (T : ℕ) (s : List (List G) × List G) : ℕ := (T - s.1.flatten.length) * (2 * T + 1) + s.2.length

/-- The rounds from `s` on. -/
def run (L : ℕ → Subgroup G) (T : ℕ) (s : List (List G) × List G) : List (List G) :=
  (round L s).elim (fun s' => if weight T s' < weight T s then run L T s' else []) id
termination_by weight T s

/-- The output of Algorithm 1. -/
@[expose] def table (L : ℕ → Subgroup G) (d : ℕ) (A : List G) : List (List G) :=
  run L (room d L (gen A)) (.replicate d [1], A)

/-- The generators and the products of line 9 wait in `B` or pass through the filter. -/
structure Reached (L : ℕ → Subgroup G) (d : ℕ) (A : List G) (s : List (List G) × List G) : Prop where
  length : s.1.length = d
  sound : Sound s.1 L (gen A)
  mem : ∀ g ∈ s.2, g ∈ gen A
  gens : ∀ g ∈ A, g ∈ s.2 ∨ Product s.1 g
  closed : Closed (fun g => g ∈ s.2 ∨ Product s.1 g) s.1

theorem Reached.start (ends : term d L (gen A) = ⊥) : Reached L d A (.replicate d [1], A) :=
  ⟨by simp, sound_start ends, fun _ => mem_gen, fun _ => .inl, closed_start (.inr (sound_start ends).product_one)⟩

section
variable [Finite (gen A)]

theorem Reached.stop (h : Reached L d A s) (stop : round L s = .inr C) : C.length = d ∧ Complete C L (gen A) := by
  obtain ⟨C, _ | ⟨g, B⟩⟩ := s
  · obtain rfl := Sum.inr.inj stop
    have gens : gen A ≤ gen C.flatten := gen_le.2 fun g hg => ((h.gens g hg).resolve_left (by simp)).mem_gen
    exact ⟨h.length, h.sound, fun g hg => h.closed.product h.sound (by simp) (gens hg)⟩
  · simp only [round, List.head?_cons, Option.elim_some] at stop
    split_ifs at stop

theorem Reached.more (h : Reached L d A s) (more : round L s = .inl s') :
    Reached L d A s' ∧ weight (room d L (gen A)) s' < weight (room d L (gen A)) s := by
  obtain ⟨C, _ | ⟨g, B⟩⟩ := s
  · cases more
  obtain ⟨passes, grows⟩ := sift_spec (C := C) h.sound (h.mem g (by simp)) rfl
  simp only [round, List.head?_cons, Option.elim_some, List.tail_cons] at more
  split_ifs at more with one <;> obtain rfl := Sum.inl.inj more
  · have kept (x) (hx : x ∈ g :: B ∨ Product C x) : x ∈ B ∨ Product C x := by grind
    exact ⟨⟨h.length, h.sound, fun x hx => h.mem x (by simp [hx]), fun x hx => kept x (h.gens x hx),
      h.closed.mono kept⟩, by simp [weight]⟩
  obtain ⟨new, sound, product, count⟩ := grows one
  generalize sift L C 0 g = p at *
  set C' := C.modify p.1 (· ++ [p.2])
  have length : C'.length = d := (List.length_modify ..).trans h.length
  have upper : (C'.take (p.1 + 1)).flatten.Sublist C'.flatten := (List.take_sublist ..).flatten
  have lower : (C'.drop p.1).flatten.Sublist C'.flatten := (List.drop_sublist ..).flatten
  have old {x} (hx : x ∈ C'.flatten) : x ∈ gen A := sound.gen_le (mem_gen hx)
  have kept (B') (x) (hx : x ∈ g :: B ∨ Product C x) : x ∈ B ++ B' ∨ Product C' x := by
    have := @Product.modify _ _ C x p.2 p.1
    grind
  rw [List.append_assoc]
  refine ⟨⟨length, sound, ?_, fun x hx => kept _ x (h.gens x hx), (h.closed.mono (kept _)).modify
    (fun a ha => .inl ?_) fun b hb => .inl ?_⟩, ?_⟩
  · exact List.forall_mem_append.2 ⟨fun x hx => h.mem x (by simp [hx]), List.forall_mem_append.2
      ⟨List.forall_mem_map.2 fun a ha => mul_mem new (old (upper.subset ha)),
        List.forall_mem_map.2 fun b hb => mul_mem (old (lower.subset hb)) new⟩⟩
  · exact List.mem_append_right _ (List.mem_append_left _ (List.mem_map_of_mem ha))
  · exact List.mem_append_right _ (List.mem_append_right _ (List.mem_map_of_mem hb))
  · have fits : C'.flatten.length ≤ room d L (gen A) := length ▸ sound.length_le
    obtain ⟨r, left⟩ := Nat.exists_eq_add_of_le fits
    have := upper.length_le
    have := lower.length_le
    simp only [weight, List.length_append, List.length_map, List.length_cons]
    rw [show room d L (gen A) - C.flatten.length = r + 1 by omega,
      show room d L (gen A) - C'.flatten.length = r by omega, add_one_mul]
    omega

theorem Reached.run_eq (h : Reached L d A s) :
    run L (room d L (gen A)) s = (round L s).elim (run L (room d L (gen A))) id := by
  rw [run]
  rcases e : round L s with s' | r
  exacts [ite_eq_left (h.more e).2, rfl]

theorem Reached.run_spec (h : Reached L d A s) :
    (run L (room d L (gen A)) s).length = d ∧ Complete (run L (room d L (gen A)) s) L (gen A) := by
  induction left : weight (room d L (gen A)) s using Nat.strong_induction_on generalizing s with | _ _ ih
  rw [h.run_eq]
  rcases e : round L s with s' | r
  exacts [ih _ (left ▸ (h.more e).2) (h.more e).1 rfl, h.stop e]

theorem length_table (ends : term d L (gen A) = ⊥) : (table L d A).length = d := (Reached.start ends).run_spec.1

/-- Algorithm 1 is correct. -/
theorem complete_table (ends : term d L (gen A) = ⊥) : Complete (table L d A) L (gen A) :=
  (Reached.start ends).run_spec.2

end

/-! ## Chains of stabilizers -/

variable {U : Type} [MulAction G U] {a : U} {x : List U} {M : ℕ}

theorem stabilizers_zero : stabilizers (a :: x) 0 = MulAction.stabilizer G a := by simp [stabilizers]

theorem stabilizers_drop (k : ℕ) : (fun j => stabilizers x (j + k) : ℕ → Subgroup G) = stabilizers (x.drop k) :=
  funext fun j => by simp [stabilizers, add_comm]

theorem mem_term (le : d ≤ x.length) : g ∈ term d (stabilizers x) K ↔ g ∈ K ∧ ∀ a ∈ x.take d, g • a = a := by
  induction d generalizing x K with
  | zero => simp [term]
  | succ d ih =>
    obtain _ | ⟨a, x⟩ := x
    · cases le
    · exact (ih (x := x) (Nat.le_of_succ_le_succ le)).trans (by simp [stabilizers_zero, and_assoc])

theorem term_le : term d L K ≤ K := by
  induction d generalizing L K with
  | zero => rfl
  | succ d ih => exact ih.trans inf_le_left

theorem term_eq_bot (faithful : ∀ g ∈ K, (∀ a ∈ x, g • a = a) → g = 1) : term x.length (stabilizers x) K = ⊥ :=
  le_bot_iff.1 fun g hg => have ⟨mem, fixes⟩ := (mem_term le_rfl).1 hg; faithful g mem (by simpa using fixes)

theorem room_le (short : ∀ a ∈ x, (MulAction.orbit K a).encard ≤ M) :
    room x.length (stabilizers x) K ≤ x.length * M := by
  induction x generalizing K with
  | nil => exact Nat.zero_le _
  | cons a x ih =>
    have first : (stabilizers (a :: x) 0).relIndex K ≤ M :=
      (congrArg (·.relIndex K) stabilizers_zero).trans_le (relIndex_stabilizer_le (short a (by simp)))
    have rest := ih (K := K ⊓ stabilizers (a :: x) 0) fun b hb => (Set.encard_le_encard (by
      rintro _ ⟨g, rfl⟩
      exact ⟨⟨g, g.2.1⟩, rfl⟩)).trans (short b (by simp [hb]))
    rw [List.length_cons, add_one_mul, add_comm _ M]
    exact add_le_add first rest

/-- Exercise 2.1 (c), for a product that starts with `g`. -/
private theorem compose_from [DecidableEq U] {f : List (U × U)} (h : Complete C L K) (le : f.length ≤ C.length)
    (points : ∀ i (hi : i < f.length), L i = MulAction.stabilizer G f[i].1) {r}
    (e : (C.zip f).foldl (fun found p => found.bind fun g =>
      (p.1.find? fun h => (g * h) • p.2.1 = p.2.2).map (g * ·)) (some g) = r) :
    (∀ k ∈ r, g⁻¹ * k ∈ K ∧ ∀ p ∈ f, k • p.1 = p.2) ∧ ((∃ k ∈ K, ∀ p ∈ f, (g * k) • p.1 = p.2) → r.isSome) := by
  induction f generalizing C L K g with
  | nil => simp [← e]
  | cons p f ih =>
    obtain _ | ⟨c, C⟩ := C
    · cases le
    have first : L 0 = MulAction.stabilizer G p.1 := points 0 (by simp)
    rw [List.zip_cons_cons, List.foldl_cons, Option.bind_some] at e
    rcases found : c.find? fun h => (g * h) • p.1 = p.2 with _ | a <;> rw [found] at e
    · obtain rfl : none = r := (List.foldl_fixed' (fun _ => rfl) _).symm.trans e
      refine ⟨nofun, fun ⟨k, hk, maps⟩ => ?_⟩
      obtain ⟨a, ha, same⟩ := h.exists_mem hk
      rw [first, MulAction.mem_stabilizer_iff, mul_smul, inv_smul_eq_iff] at same
      simpa [mul_smul, ← same, ← maps p (by simp)] using List.find?_eq_none.1 found a ha
    · have mem := h.sound.mem a (List.mem_of_find?_eq_some found)
      have sends : (g * a) • p.1 = p.2 := by simpa using List.find?_some found
      obtain ⟨right, complete⟩ := ih h.tail (Nat.le_of_succ_le_succ le) (fun i hi => points (i + 1) (by simpa)) e
      refine ⟨fun k hk => ?_, fun ⟨k, hk, maps⟩ => complete ⟨a⁻¹ * k, ?_, fun q hq => ?_⟩⟩
      · obtain ⟨lower, rest⟩ := right k hk
        rw [first, Subgroup.mem_inf, MulAction.mem_stabilizer_iff, mul_smul, inv_smul_eq_iff, sends] at lower
        exact ⟨by simpa [mul_assoc] using mul_mem mem lower.1, List.forall_mem_cons.2 ⟨lower.2, rest⟩⟩
      · rw [first, Subgroup.mem_inf, MulAction.mem_stabilizer_iff, mul_smul, inv_smul_eq_iff]
        refine ⟨mul_mem (inv_mem mem) hk, MulAction.injective g ?_⟩
        simp only [← mul_smul, sends, maps p (by simp)]
      · simpa [mul_assoc] using maps q (by simp [hq])

/-- Exercise 2.1 (c): the chain begins with the stabilizers of the first points of the pairs. -/
theorem Complete.compose [DecidableEq U] {f : List (U × U)} (h : Complete C L K) (le : f.length ≤ C.length)
    (points : ∀ i (hi : i < f.length), L i = MulAction.stabilizer G f[i].1) :
    (∀ k ∈ compose C f, k ∈ K ∧ ∀ p ∈ f, k • p.1 = p.2) ∧
      ((∃ k ∈ K, ∀ p ∈ f, k • p.1 = p.2) → (compose C f).isSome) := by
  simpa [PermGroup.compose] using compose_from (g := 1) h le points rfl

end QL.PermGroup.Sims
