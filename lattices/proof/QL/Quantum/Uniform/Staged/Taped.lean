/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.Stages.Rules.Family
public import QL.Quantum.Uniform.Runs
public import QL.Poly.Given.Held
public import QL.Poly.Tactic.Reuse.Keep

/-! # Uniform lists of operations on tapes carry out staged circuits

The judgment is stated once, for any language whose basis states are the contents of the tapes and a hidden part. How
the lists are computed, and at what cost, is the argument `made`. -/

public section

namespace QL

open Staged Function QL.BinaryTree

/-- The contents of the tapes for the basis states that occur. -/
abbrev Contents {κ : Type} (A : κ → Type) : Type := Seats (ℕ → BinaryTree) A

/-- Codes for the basis states that occur. -/
abbrev Codes {E : Type 1} {κ : E → Type} (A : ∀ b, κ b → Type) : Type 1 := ∀ b k, A b k → Option BinaryTree

/-- The tapes hold `t k v`, where `v` is the code. -/
abbrev Codes.on {E : Type 1} {κ : E → Type} {A : ∀ b, κ b → Type} (α : Codes A)
    (t : ∀ b, κ b → BinaryTree → ℕ → BinaryTree) : ∀ b, Contents (A b) := fun b k u => (α b k u).map (t b k)

theorem Codes.apart_on {E : Type 1} {κ : E → Type} {A : ∀ b, κ b → Type} {α : Codes A} {key : ∀ b, κ b → BinaryTree}
    {t : ∀ b, κ b → BinaryTree → ℕ → BinaryTree} (inj : ∀ b k, Apart (α b k))
    (keys : ∀ b k v k' v', t b k v = t b k' v' → key b k = key b k') (codes : ∀ b k, Injective (t b k)) (b) :
    (α.on t b).Apart (key b) := by
  refine ⟨fun k u k' u' _ h h' => ?_, fun k u u' _ h h' => ?_⟩ <;>
    obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.1 h <;> obtain ⟨v', hv', same⟩ := Option.map_eq_some_iff.1 h'
  exacts [keys _ _ _ _ _ same.symm, inj _ _ _ _ _ hv (codes _ _ same ▸ hv')]

/-- Descriptions `P` of lists of operations; `E` says what stands in the calls, `I` are the parameters. -/
structure Taped [Extra] [Phase] (I : Type) : Type 2 where
  P : Type
  E : Type 1
  {G Λ W H : E → Type}
  good : E → I → Prop
  ops : ∀ b, I → Acts (G b) (Λ b) (W b)
  twice : ∀ b i l, (ops b i).run ((ops b i).adj ((ops b i).adj l)) = (ops b i).run l
  list : ∀ b, P → List (G b)
  append : P → P → P
  list_append : ∀ b D D', list b (append D D') = list b D ++ list b D'
  adj : P → P
  list_adj : ∀ b i D, list b (adj D) = (ops b i).adj (list b D)
  /-- the basis state with these bits on the tapes and this hidden part -/
  seat : ∀ b, (Wire → Bool) → H b → Λ b
  blank : ∀ b, H b
  seat_inj : ∀ b y h y' h', seat b y h = seat b y' h' → y = y' ∧ h = h'
  wire : ∀ b, Wire → W b
  wire_inj : ∀ b, (wire b).Injective
  bit : ∀ b i y h w, (ops b i).bit (seat b y h) (wire b w) = y w
  row : ∀ b i r, Lined.Straight r → (ops b i).row fun n => (r n).map (wire b)
  /-- a circuit on the tapes -/
  small : Circ Wire → P
  plain_small : ∀ b i M, ∀ g ∈ list b (small M), (ops b i).plain g
  run_small : ∀ b i {M y z}, M.WF → M.act (.ket y) = .ket z → ∀ h,
    (ops b i).run (list b (small M)) (Amp.ket (seat b y h)) = Amp.ket (seat b z h)
  undo_small : ∀ b i {M}, M.WF → ∀ ψ, (ops b i).run ((ops b i).adj (list b (small M)))
    ((ops b i).run (list b (small M)) ψ) = ψ
  /-- the list on other tapes -/
  moved : (ℕ → ℕ) → P → P
  hom_moved : ∀ b i rev {t}, t.Injective → ∃ (f : G b → List (G b)) (view : (Wire → Bool) → Λ b → Λ b) (w : W b → W b),
    (ops b i).Hom (ops b i) rev ⊤ f view w ∧ (∀ D, list b (moved t D) = (list b D).flatMap f) ∧
      ∀ θ y h, view θ (seat b y h) = seat b (extend (Wire.tapes t) y θ) h

/-- The first two tapes are now `s` and `t`, the others lie after the fourth; the remaining tapes hold `v`. -/
@[expose] def retaped (s t : ℕ) (v u : ℕ → BinaryTree) (n : ℕ) : BinaryTree :=
  if n = s then u 0 else if n = t then u 1 else if n < 4 then v n else u (n - 2)

private theorem extend_retape {s t : ℕ} (hst : s ≠ t ∧ s < 4 ∧ t < 4) (u v : ℕ → BinaryTree) :
    extend (retape s t) u v = retaped s t v u := by
  funext n
  unfold retaped
  by_cases hn : ∃ x, retape s t x = n
  · obtain ⟨x, rfl⟩ := hn
    rw [(retape_injective hst).extend_apply]
    rcases x with _ | _ | x <;> grind
  · rw [extend_apply' _ _ _ hn]
    have far : n < 4 := not_le.1 fun le => hn ⟨n - 2, by grind⟩
    rw [ite_eq_right fun e => hn ⟨0, e.symm⟩, ite_eq_right fun e => hn ⟨1, e.symm⟩, ite_eq_left far]

namespace Taped

variable {_ : Extra} {_ : Phase} {I J : Type} (L : Taped I)

/-- Other parameters. -/
@[expose, reducible] def comap (g : J → I) : Taped J :=
  { L with
    good b j := L.good b (g j)
    ops b j := L.ops b (g j)
    twice b j := L.twice b (g j)
    list_adj b j := L.list_adj b (g j)
    bit b j := L.bit b (g j)
    row b j := L.row b (g j)
    plain_small b j := L.plain_small b (g j)
    run_small b j := L.run_small b (g j)
    undo_small b j := L.undo_small b (g j)
    hom_moved b j := L.hom_moved b (g j) }

/-- The tapes hold `T`, and `η` is hidden. -/
@[expose] def seats {b : L.E} {κ : Type} {A : κ → Type} (T : Contents A) (η : ∀ k, A k → L.H b) : Seats (L.Λ b) A :=
  fun k a => (T k a).map fun t => L.seat b (lay t) (η k a)

/-- Lists with `made` carry out `C b k`, from the contents `T` of the tapes to `T'`, whatever stands in the calls. -/
@[expose, extract_unfold] def Stages (made : (I → L.P) → Prop) (rev : Prop) {κ : L.E → Type} (φ : ∀ b, κ b → I)
    (key : ∀ b, κ b → BinaryTree) {A B : ∀ b, κ b → Type} (C : ∀ b k, Staged (A b k) (B b k)) (T : ∀ b, Contents (A b))
    (η : ∀ b k, A b k → L.H b) (T' : ∀ b, Contents (B b)) (η' : ∀ b k, B b k → L.H b) : Prop :=
  ∃ D, made D ∧ ∀ b i, L.good b i → (L.ops b i).Enacts rev (L.list b (D i)) (X := {k // φ b k = i}) (key b ·) (C b ·)
    (L.seats (T b) (η b) ·) (L.seats (T' b) (η' b) ·)

/-- The tapes and the hidden part determine the key and the basis state. -/
abbrev Apart {b : L.E} {κ : Type} {A : κ → Type} (key : κ → BinaryTree) (T : Contents A) (η : ∀ k, A k → L.H b) :
    Prop := (L.seats T η).Apart key

variable {L}

section
variable {b : L.E} {κ : Type} {A : κ → Type} {key : κ → BinaryTree} {T T₀ : Contents A} {η : ∀ k, A k → L.H b}

private theorem seats_eq {k k' a a' y} (e : L.seats T η k a = some y) (e' : L.seats T η k' a' = some y) :
    ∃ t, T k a = some t ∧ T k' a' = some t ∧ η k a = η k' a' := by
  obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.1 e
  obtain ⟨t', ht', same⟩ := Option.map_eq_some_iff.1 e'
  obtain ⟨bits, hidden⟩ := L.seat_inj _ _ _ _ _ same
  exact ⟨t, ht, lay_injective bits ▸ ht', hidden.symm⟩

theorem Apart.intro (keys : ∀ k a k' a' t, T k a = some t → T k' a' = some t → key k = key k')
    (states : ∀ k a a' t, T k a = some t → T k a' = some t → η k a = η k a' → a = a') : L.Apart key T η :=
  ⟨fun _ _ _ _ _ e e' => have ⟨_, h, h', _⟩ := seats_eq e e'; keys _ _ _ _ _ h h',
    fun _ _ _ _ e e' => have ⟨_, h, h', same⟩ := seats_eq e e'; states _ _ _ _ h h' same⟩

/-- The contents `T` determine the contents `T₀`. -/
theorem Apart.of_map (h : L.Apart key T₀ η) (f : (ℕ → BinaryTree) → ℕ → BinaryTree)
    (le : ∀ k a t, T k a = some t → T₀ k a = some (f t)) : L.Apart key T η :=
  have both {k k' a a' y} (e : L.seats T η k a = some y) (e' : L.seats T η k' a' = some y) :
      ∃ z, L.seats T₀ η k a = some z ∧ L.seats T₀ η k' a' = some z :=
    have ⟨_, h, h', same⟩ := seats_eq e e'
    ⟨_, congrArg (Option.map _) (le _ _ _ h), (congrArg (Option.map _) (le _ _ _ h')).trans (same ▸ rfl)⟩
  ⟨fun _ _ _ _ _ e e' => have ⟨_, z, z'⟩ := both e e'; h.key _ _ _ _ _ z z',
    fun _ _ _ _ e e' => have ⟨_, z, z'⟩ := both e e'; h.state _ _ _ _ z z'⟩

end

theorem Apart.part {b : L.E} {κ : Type} {A : κ → Type} {key : κ → BinaryTree} {T : Contents A}
    {η : ∀ k, A k → L.H b} (h : L.Apart key T η) {p : κ → Prop} :
    Seats.Apart (X := {k // p k}) (key ·) (L.seats T η ·) := h.comp _

variable {made made' made'' : (I → L.P) → Prop} {rev rev' : Prop} {κ κ' : L.E → Type} {φ : ∀ b, κ b → I}
  {key key' : ∀ b, κ b → BinaryTree} {A B B' : ∀ b, κ b → Type} {C : ∀ b k, Staged (A b k) (B b k)}
  {C' : ∀ b k, Staged (B b k) (B' b k)} {T T₀ : ∀ b, Contents (A b)} {T' T₁ : ∀ b, Contents (B b)}
  {T'' : ∀ b, Contents (B' b)} {η : ∀ b k, A b k → L.H b} {η' : ∀ b k, B b k → L.H b} {η'' : ∀ b k, B' b k → L.H b}

variable (L φ key η rev) in
/-- The circuits `M` take the contents `T₀` of the tapes to `T`, and back if `rev` holds. -/
structure Shifts (M : I → Circ Wire) (T₀ T : ∀ b, Contents (A b)) : Prop where
  wf : ∀ i, (M i).WF
  run : ∀ b k a, ∀ v ∈ T₀ b k a, ∃ t, T b k a = some t ∧ (M (φ b k)).act (.ket (lay v)) = .ket (lay t)
  apart : ∀ b, L.Apart (key b) (T b) (η b)
  back : rev → ∀ b, L.Apart (key b) (T₀ b) (η b) ∧ ∀ k a, (T b k a).isSome → (T₀ b k a).isSome

private theorem Shifts.moves {M} (m : L.Shifts rev φ key η M T₀ T) (b i) :
    Seats.Moves (L.ops b i) rev (L.list b (L.small (M i))) (X := {k // φ b k = i}) (key b ·) (fun _ => id)
      (L.seats (T₀ b) (η b) ·) (L.seats (T b) (η b) ·) := by
  refine ⟨fun k a _ hy => ?_, L.plain_small b i _, (m.apart b).part, fun r => ⟨L.undo_small b i (m.wf i),
    (m.back r b).1.part, fun k a occurs => ⟨a, ?_, fun _ => .rfl⟩⟩⟩
  · obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.1 hy
    obtain ⟨t, ht, run⟩ := m.run b k a v hv
    exact ⟨_, congrArg (Option.map _) ht, L.run_small b i (m.wf i) (k.2 ▸ run) _⟩
  · simpa [seats] using (m.back r b).2 _ a (by simpa [seats] using occurs)

namespace Stages

/-- The same lists carry out something else. -/
theorem imp {A' B' : ∀ b, κ b → Type} {C' : ∀ b k, Staged (A' b k) (B' b k)} {T₀ : ∀ b, Contents (A' b)}
    {η₀ : ∀ b k, A' b k → L.H b} {T₁ : ∀ b, Contents (B' b)} {η₁ : ∀ b k, B' b k → L.H b}
    (h : L.Stages made rev φ key C T η T' η') (le : ∀ D, made D → made' D)
    (step : ∀ D b i, made D → (L.ops b i).Enacts rev (L.list b (D i)) (X := {k // φ b k = i}) (key b ·) (C b ·)
      (L.seats (T b) (η b) ·) (L.seats (T' b) (η' b) ·) →
      (L.ops b i).Enacts rev' (L.list b (D i)) (X := {k // φ b k = i}) (key' b ·) (C' b ·) (L.seats (T₀ b) (η₀ b) ·)
        (L.seats (T₁ b) (η₁ b) ·)) : L.Stages made' rev' φ key' C' T₀ η₀ T₁ η₁ :=
  have ⟨D, m, e⟩ := h; ⟨D, le D m, fun b i good => step D b i m (e b i good)⟩

theorem mono (h : L.Stages made rev φ key C T η T' η') (le : ∀ D, made D → made' D) :
    L.Stages made' rev φ key C T η T' η' := h.imp le fun _ _ _ _ => id

theorem contents (h : L.Stages made rev φ key C T η T' η') (e : ∀ b k a, T b k a = T₀ b k a)
    (e' : ∀ b k a, T' b k a = T₁ b k a) : L.Stages made rev φ key C T₀ η T₁ η' := funext₃ e ▸ funext₃ e' ▸ h

theorem forget (h : L.Stages made rev' φ key C T η T' η') (imp : rev → rev') : L.Stages made rev φ key C T η T' η' :=
  h.imp (fun _ => id) fun _ _ _ _ h => h.forget imp

theorem fuse (h : L.Stages made rev φ key C T η T' η') (plain : ∀ b i, (L.ops b i).Plain := by infer_instance) :
    L.Stages made rev φ key (fun b k => .step (C b k).mat) T η T' η' :=
  h.imp (fun _ => id) fun _ b i _ h => h.fuse (L.twice b i)

/-- Basis states of amplitude zero do not occur. -/
theorem settled (h : L.Stages made False φ key C T η T' η') (part : ∀ b k a, T₁ b k a = T' b k a ∨ T₁ b k a = none)
    (reached : ∀ b k a a', (T b k a).isSome → (C b k).mat a' a ≠ 0 → (T' b k a').isSome → (T₁ b k a').isSome) :
    L.Stages made False φ key (fun b k => .settled (C b k)) T η T₁ η' :=
  h.imp (fun _ => id) fun _ b _ _ h => h.settled
    (fun _ _ => (part ..).imp (congrArg (Option.map _)) (congrArg (Option.map _)))
    fun k a a' => by simpa [seats] using reached b k a a'

theorem seq (h : L.Stages made rev φ key C T η T' η') (h' : L.Stages made' rev φ key C' T' η' T'' η'')
    (join : ∀ D D', made D → made' D' → made'' fun i => L.append (D i) (D' i)) :
    L.Stages made'' rev φ key (fun b k => C b k ⨾ C' b k) T η T'' η'' :=
  have ⟨_, m, e⟩ := h; have ⟨_, m', e'⟩ := h'
  ⟨_, join _ _ m m', fun b i good => L.list_append .. ▸ (e b i good).seq (e' b i good)⟩

theorem adj (h : L.Stages made True φ key C T η T' η') (back : ∀ D, made D → made' fun i => L.adj (D i)) :
    L.Stages made' True φ key (fun b k => (C b k).adj) T' η' T η :=
  have ⟨_, m, e⟩ := h
  ⟨_, back _ m, fun b i good => L.list_adj b i _ ▸ (e b i good).adj (L.twice b i)⟩

theorem comp (h : L.Stages made rev φ key C T η T' η') (f : ∀ b, κ' b → κ b) :
    L.Stages made rev (fun b k => φ b (f b k)) (fun b k => key b (f b k)) (fun b k => C b (f b k))
      (fun b k => T b (f b k)) (fun b k => η b (f b k)) (fun b k => T' b (f b k)) fun b k => η' b (f b k) :=
  Exists.imp (fun _ h => ⟨h.1, fun b i good => (h.2 b i good).comp fun k : {k // φ b (f b k) = i} => ⟨f b k, k.2⟩⟩) h

/-- The parameters are computed from other parameters. -/
theorem via {g : J → I} {φ' : ∀ b, κ b → J} (h : L.Stages made rev φ key C T η T' η') (e : ∀ b k, φ b k = g (φ' b k))
    {made' : (J → L.P) → Prop} (le : ∀ D, made D → made' fun j => D (g j)) :
    (L.comap g).Stages made' rev φ' key C T η T' η' :=
  have ⟨_, m, run⟩ := h
  ⟨_, le _ m, fun b j good => (run b _ good).comp fun k : {k // φ' b k = j} => ⟨k, (e ..).trans (congrArg g k.2)⟩⟩

section
variable {D : I → L.P} (none : made D) (nil : ∀ b i, L.list b (D i) = [])
include none nil

/-- The second tape holds `v a` from the place `s` on. -/
theorem holds {v : ∀ b k, A b k → BinaryTree} (s : ℕ) (apart : ∀ b, L.Apart (key b) (T b) (η b))
    (h : ∀ b k a, ∀ u ∈ T b k a, (u 1).At s (v b k a)) :
    L.Stages made rev φ key (fun b k => .holds (v b k)) T η T η := by
  refine ⟨D, none, fun b i _ => nil b i ▸ .holds (L.row b i (fun n => some ⟨1, s + n⟩)
    (Lined.straight_of fun _ => ⟨rfl, rfl⟩)) (fun _ _ _ e e' => ?_) (apart b).part fun k a _ hy => ?_⟩
  · simpa using L.wire_inj b (Option.some.inj (e.trans e'.symm))
  · obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.1 hy
    simpa only [Option.map_some, Option.elim_some, L.bit] using! h _ _ _ u hu

/-- The registers are given other names. -/
theorem relabel (e : ∀ b k, A b k ≃ B b k) (apart : ∀ b, L.Apart (key b) (T b) (η b))
    (same : ∀ b k a, T' b k (e b k a) = T b k a ∧ η' b k (e b k a) = η b k a) :
    L.Stages made rev φ key (fun b k => .map (e b k)) T η T' η' :=
  ⟨D, none, fun b i _ => nil b i ▸ .relabel (fun k : {k // φ b k = i} => e b k) (apart b).part
    fun _ _ => by simp only [seats, same]⟩

end

/-- The registers on the tapes are moved before and after. -/
theorem around {M M'} (h : L.Stages made rev φ key C T η T' η') (first : L.Shifts rev φ key η M T₀ T)
    (last : L.Shifts rev φ key η' M' T' T₁)
    (wrap : ∀ D, made D → made' fun i => L.append (L.small (M i)) (L.append (D i) (L.small (M' i)))) :
    L.Stages made' rev φ key C T₀ η T₁ η' :=
  have ⟨_, m, e⟩ := h
  ⟨_, wrap _ m, fun b i good => by
    simpa only [L.list_append] using (e b i good).around (first.moves b i) (last.moves b i)⟩

/-- The list on other tapes; the remaining tapes hold `S k`, which contains the new key. -/
theorem onTapes (h : L.Stages made rev φ key C T η T' η') {s t : ℕ} (hst : s ≠ t ∧ s < 4 ∧ t < 4)
    {S : ∀ b, κ b → ℕ → BinaryTree}
    (hS : ∀ b k k', key b k = key b k' → (∀ n < 4, n ≠ s → n ≠ t → S b k n = S b k' n) → key' b k = key' b k')
    (shift : ∀ D, made D → made' fun i => L.moved (retape s t) (D i)) :
    L.Stages made' rev φ key' C (fun b k a => (T b k a).map (retaped s t (S b k))) η
      (fun b k a => (T' b k a).map (retaped s t (S b k))) η' := by
  obtain ⟨D, m, e⟩ := h
  refine ⟨_, shift D m, fun b i good => ?_⟩
  have inj := retape_injective hst
  obtain ⟨f, view, w, hom, listed, seat⟩ := L.hom_moved b i rev inj
  have moved {A : κ b → Type} (T : Contents A) (η : ∀ k, A k → L.H b) k a : (L.seats T η k a).map (view (lay (S b k))) =
      L.seats (fun k a => (T k a).map (retaped s t (S b k))) η k a := by
    simp only [seats, Option.map_map, comp_def, seat, extend_lay inj, extend_retape hst]
  refine listed _ ▸ ((e b i good).hom hom (fun _ _ => trivial) (fun k => lay (S b k)) fun k k' keys same =>
    hS b _ _ keys fun n hn hs ht => ?_).seats (fun _ => moved _ _ _) fun _ => moved _ _ _
  have := congrFun same (L.seat b (lay fun _ => nil) (L.blank b))
  simp only [seat, extend_lay inj, extend_retape hst] at this
  simpa [retaped, hn, hs, ht] using congrFun (lay_injective (L.seat_inj _ _ _ _ _ this).1) n

/-- P01 Convention A.9, Superposition: the control is a part of the key. -/
theorem ctl {K : ∀ b, κ b → Type} {A B : ∀ b k, K b k → Type} {C : ∀ b k c, Staged (A b k c) (B b k c)}
    {R : ∀ b k, K b k → Prop} {T : ∀ b, Contents fun k => Σ c, A b k c} {T' : ∀ b, Contents fun k => Σ c, B b k c}
    {η : ∀ b k, (Σ c, A b k c) → L.H b} {η' : ∀ b k, (Σ c, B b k c) → L.H b}
    {key' : ∀ b, (Σ k, {c // R b k c}) → BinaryTree}
    (h : L.Stages made rev (κ := fun b => Σ k, {c // R b k c}) (fun b p => φ b p.1) key' (fun b p => C b p.1 p.2)
      (fun b p a => T b p.1 ⟨p.2, a⟩) (fun b p a => η b p.1 ⟨p.2, a⟩) (fun b p a => T' b p.1 ⟨p.2, a⟩)
      fun b p a => η' b p.1 ⟨p.2, a⟩)
    (keys : ∀ b p p', key' b p = key' b p' → key b p.1 = key b p'.1)
    (ctls : ∀ b k c c', key' b ⟨k, c⟩ = key' b ⟨k, c'⟩ → c = c')
    (hT : ∀ b k c a, ¬R b k c → T b k ⟨c, a⟩ = none) (hT' : ∀ b k c a, ¬R b k c → T' b k ⟨c, a⟩ = none) :
    L.Stages made rev φ key (fun b k => .ctl (C b k)) T η T' η' :=
  Exists.imp (fun _ h => ⟨h.1, fun b i good => .ctl (R := fun k : {k // φ b k = i} => R b k) (key' := fun p => key' b
    ⟨p.1, p.2⟩)
    ((h.2 b i good).comp fun p : Σ k : {k // φ b k = i}, {c // R b k c} => ⟨⟨p.1, p.2⟩, p.1.2⟩)
    (fun _ _ => keys b _ _) (fun _ => ctls b _) (fun _ _ _ off => congrArg (Option.map _) (hT _ _ _ _ off))
    fun _ _ _ off => congrArg (Option.map _) (hT' _ _ _ _ off)⟩) h

/-- The lists of the rounds, after the lists `first`; `whole` puts them together. -/
theorem rounds {n : I → ℕ} {round : ∀ b, κ' b → Σ i, {l : UnaryNumber // l.n < n i}} {key' : ∀ b, κ' b → BinaryTree}
    {A' B' : ∀ b, κ' b → Type} {V : ∀ b k, Staged (A' b k) (B' b k)} {R : ∀ b, Contents (A' b)}
    {ζ : ∀ b k, A' b k → L.H b} {R' : ∀ b, Contents (B' b)} {ζ' : ∀ b k, B' b k → L.H b}
    {made : (_ → L.P) → Prop} (h : (L.comap Sigma.fst).Stages made rev round key' V R ζ R' ζ')
    {first : ∀ b, I → List (L.G b)} (join : ∀ G, made G → ∃ D, made' D ∧ ∀ b i, L.list b (D i) = first b i ++
      (List.range (n i)).flatMap fun l => if hl : l < n i then L.list b (G ⟨i, ⟨l⟩, hl⟩) else [])
    (whole : ∀ b i (G : ℕ → List (L.G b)), L.good b i → (∀ l (hl : l < n i), (L.ops b i).Enacts rev (G l)
      (X := {k // round b k = ⟨i, ⟨l⟩, hl⟩}) (key' b ·) (V b ·) (L.seats (R b) (ζ b) ·) (L.seats (R' b) (ζ' b) ·)) →
      (L.ops b i).Enacts rev (first b i ++ (List.range (n i)).flatMap G) (X := {k // φ b k = i}) (key b ·) (C b ·)
        (L.seats (T b) (η b) ·) (L.seats (T' b) (η' b) ·)) : L.Stages made' rev φ key C T η T' η' :=
  have ⟨G, m, e⟩ := h; have ⟨D, m', listed⟩ := join G m
  ⟨D, m', fun b i good => listed b i ▸ whole b i _ good fun l hl => by
    simpa only [hl, dite_true] using! e b ⟨i, ⟨l⟩, hl⟩ good⟩

/-- The lists for `V k 0`, `V k 1`, … follow the list for `W k 0`. -/
theorem chain {n : I → ℕ} {S : ∀ b, κ b → ℕ → Type} {W : ∀ b k l, Staged (A b k) (S b k l)}
    {V : ∀ b k l, Staged (S b k l) (S b k (l + 1))} (next : ∀ b k l, W b k (l + 1) = W b k l ⨾ V b k l)
    {σ : ∀ b k l, S b k l → Option (ℕ → BinaryTree)} {ζ : ∀ b k l, S b k l → L.H b}
    (h₀ : L.Stages made rev φ key (W · · 0) T η (σ · · 0) (ζ · · 0)) {made' : (_ → L.P) → Prop}
    (h : (L.comap Sigma.fst).Stages made' rev (κ := fun b => Σ k, {l : UnaryNumber // l.n < n (φ b k)})
      (fun b p => (⟨φ b p.1, p.2⟩ : Σ i, {l : UnaryNumber // l.n < n i})) (fun b p => key b p.1)
      (fun b p => V b p.1 p.2.1.n) (fun b p => σ b p.1 p.2.1.n) (fun b p => ζ b p.1 p.2.1.n)
      (fun b p => σ b p.1 (p.2.1.n + 1)) fun b p => ζ b p.1 (p.2.1.n + 1))
    (join : ∀ D₀ G, made D₀ → made' G → ∃ D, made'' D ∧ ∀ b i, L.list b (D i) = L.list b (D₀ i) ++
      (List.range (n i)).flatMap fun l => if hl : l < n i then L.list b (G ⟨i, ⟨l⟩, hl⟩) else []) :
    L.Stages made'' rev φ key (fun b k => W b k (n (φ b k))) T η (fun b k => σ b k (n (φ b k)))
      fun b k => ζ b k (n (φ b k)) :=
  have ⟨D₀, m₀, e₀⟩ := h₀
  h.rounds (join D₀ · m₀) fun b i _ good each => .chain (S := fun k : {k // φ b k = i} => S b k) (fun _ => next b _)
    (σ := fun k l a => L.seats (σ b · l) (ζ b · l) k a) (N := fun k => n (φ b k)) (fun k => congrArg n k.2)
    (e₀ b i good) fun l hl => (each l hl).comp fun k : {k // φ b k = i} =>
      ⟨⟨k, ⟨l⟩, k.2.symm ▸ hl⟩, by obtain ⟨k, rfl⟩ := k; rfl⟩

end Stages

end Taped

/-! ## Lists between circuits that move the registers -/

namespace Taped

variable {_ : Extra} {_ : Phase} {Γ : Ctx} {L : Taped Γ.ι} {made made' : (Γ.ι → L.P) → Prop} {rev : Prop}
    {κ : L.E → Type}
  {φ : ∀ b, κ b → Γ.ι} {key key' : ∀ b, κ b → BinaryTree} {A B : ∀ b, κ b → Type} {C : ∀ b k, Staged (A b k) (B b k)}
  {α α' : Codes A} {β : Codes B} {η : ∀ b k, A b k → L.H b} {η' : ∀ b k, B b k → L.H b}

variable (L made made') in
/-- Lists with `made` may be moved to other tapes; between two uniform circuits they have `made'`. -/
structure Wraps : Prop where
  moved {D s t} : s ≠ t ∧ s < 4 ∧ t < 4 → made D → made fun i => L.moved (retape s t) (D i)
  around {D M M'} : made D → Wired Γ M → (∀ i, (M i).WF) → Wired Γ M' → (∀ i, (M' i).WF) →
    made' fun i => L.append (L.small (M i)) (L.append (D i) (L.small (M' i)))
  /-- the circuit is written once -/
  undoing {D M} : made D → Wired Γ M → (∀ i, (M i).WF) →
    made' fun i => L.append (L.small (M i)) (L.append (D i) (L.small (M i).adj))

variable (L η) in
/-- Different basis states differ in their codes or in the hidden part. -/
abbrev Coded (α : Codes A) : Prop := ∀ b k a a' v, α b k a = some v → α b k a' = some v → η b k a = η b k a' → a = a'

theorem Coded.apart (inj : L.Coded η α) {t : ∀ b, κ b → BinaryTree → ℕ → BinaryTree}
    (keys : ∀ b k v k' v', t b k v = t b k' v' → key b k = key b k') (codes : ∀ b k, Injective (t b k)) (b) :
    L.Apart (key b) (α.on t b) (η b) := by
  refine .intro (fun k u k' u' _ h h' => ?_) (fun k u u' _ h h' => ?_) <;>
    obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.1 h <;> obtain ⟨v', hv', same⟩ := Option.map_eq_some_iff.1 h'
  exacts [keys _ _ _ _ _ same.symm, inj _ _ _ _ _ hv (codes _ _ same ▸ hv')]

/-- A circuit changes what the tapes hold, for all codes that occur. -/
theorem Shifts.of_codes {M : Γ.ι → Circ Wire} (wf : ∀ i, (M i).WF) {s t : ∀ b, κ b → BinaryTree → ℕ → BinaryTree}
    (run : ∀ b k a v, α b k a = some v →
      ∃ v', α' b k a = some v' ∧ (M (φ b k)).act (.ket (lay (s b k v))) = .ket (lay (t b k v')))
    (apart : ∀ b, L.Apart (key b) (α'.on t b) (η b))
    (back : rev → ∀ b, L.Apart (key b) (α.on s b) (η b) ∧ ∀ k a, (α' b k a).isSome → (α b k a).isSome) :
    L.Shifts rev φ key η M (α.on s) (α'.on t) := by
  refine ⟨wf, fun b k a _ h => ?_, apart, fun r b => ⟨(back r b).1, by simpa using (back r b).2⟩⟩
  obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨v', code, run⟩ := run b k a v hv
  exact ⟨_, congrArg (Option.map _) code, run⟩

variable (L rev φ key η) in
/-- Uniform circuits take the contents `T₀` of the tapes to `T`. -/
@[expose] def Shifting (T₀ T : ∀ b, Contents (A b)) : Prop := ∃ M, Wired Γ M ∧ L.Shifts rev φ key η M T₀ T

/-- `Shifts.of_codes` for a uniform circuit. -/
theorem Shifting.of_codes {J : Type} {par : J → Γ.ι} {s t : J → ℕ → BinaryTree}
    {s' t' : ∀ b, κ b → BinaryTree → ℕ → BinaryTree}
    (runs : Runs Γ par (fun j => .ket (lay (s j))) fun j => .ket (lay (t j)))
    (cover : ∀ b k a v, α b k a = some v →
      ∃ j v', par j = φ b k ∧ s j = s' b k v ∧ α' b k a = some v' ∧ t j = t' b k v')
    (apart : ∀ b, L.Apart (key b) (α'.on t' b) (η b))
    (back : rev → ∀ b, L.Apart (key b) (α.on s' b) (η b) ∧ ∀ k a, (α' b k a).isSome → (α b k a).isSome) :
    L.Shifting rev φ key η (α.on s') (α'.on t') :=
  runs.imp fun _ m => ⟨m.1, .of_codes m.2.1 (fun b k a v code =>
    have ⟨j, v', same, before, code, after⟩ := cover b k a v code; ⟨v', code, same ▸ before ▸ after ▸ m.2.2 j⟩) apart
      back⟩

/-- The registers on the tapes are moved before and after. -/
theorem Stages.shifted (wraps : L.Wraps made made') {T T₀ T' T₁} (h : L.Stages made rev φ key C T η T' η')
    (first : L.Shifting rev φ key η T₀ T) (last : L.Shifting rev φ key η' T' T₁) :
    L.Stages made' rev φ key C T₀ η T₁ η' :=
  have ⟨_, p, m⟩ := first; have ⟨_, p', m'⟩ := last
  h.around m m' fun _ made => wraps.around made p m.wf p' m'.wf

/-- What the first tape held is computed on the fourth tape, whatever the register holds, and erased afterward. -/
theorem Stages.wrap (wraps : L.Wraps made made') {J : Type} {par : J → Γ.ι} {x y w : J → BinaryTree}
    {j : ∀ b, κ b → J} (h : L.Stages made rev φ key C (α.on fun b k v => tapes [y (j b k), v]) η
      (β.on fun b k v => tapes [y (j b k), v]) η')
    (m : Runs Γ (κ := J × BinaryTree) (fun p => par p.1) (fun p => .ket (lay (tapes [x p.1, p.2])))
      fun p => .ket (lay (tapes [x p.1, p.2, w p.1, y p.1]))) (hj : ∀ b k, par (j b k) = φ b k)
    (keys : ∀ b k k', key b k = key b k' → x (j b k) = x (j b k') → key' b k = key' b k')
    (src : ∀ b, L.Apart (key' b) (α.on (fun b k v => tapes [x (j b k), v]) b) (η b))
    (tgt : ∀ b, L.Apart (key' b) (β.on (fun b k v => tapes [x (j b k), v]) b) (η' b)) :
    L.Stages made' rev φ key' C (α.on fun b k v => tapes [x (j b k), v]) η
      (β.on fun b k v => tapes [x (j b k), v]) η' := by
  obtain ⟨M, wired, wf, run⟩ := m
  have far := h.onTapes (s := 3) (t := 1) (by simp) (key' := key') (S := fun b k => tapes [x (j b k), nil, w (j b k)])
    (fun b k k' same e => keys b k k' same (e 0 (by simp) (by simp) (by simp))) fun _ => wraps.moved (by simp)
  have wide {A} {α : Codes A} {η : ∀ b k, A b k → L.H b}
      (a : ∀ b, L.Apart (key' b) (α.on (fun b k v => tapes [x (j b k), v]) b) (η b)) b :
      L.Apart (key' b) (α.on (fun b k v => tapes [x (j b k), v, w (j b k), y (j b k)]) b) (η b) :=
    (a b).of_map (fun u => tapes [u 0, u 1]) fun _ _ _ h =>
      have ⟨_, hv, e⟩ := Option.map_eq_some_iff.1 h; e ▸ congrArg (Option.map _) hv
  refine (far.contents (fun _ _ _ => ?_) fun _ _ _ => ?_).around
    (.of_codes wf (fun b k _ v h => ⟨v, h, hj b k ▸ run (j b k, v)⟩) (wide src) fun _ b => ⟨src b, fun _ _ => id⟩)
    (.of_codes (fun i => (wf i).adj) (fun b k _ v h =>
      ⟨v, h, hj b k ▸ (congrArg _ (run (j b k, v)).symm).trans ((wf _).act_adj_act _)⟩) tgt
      fun _ b => ⟨wide tgt b, fun _ _ => id⟩) fun _ m => wraps.undoing m wired wf
  all_goals exact (Option.map_map ..).trans (congrArg (Option.map · _) (funext fun _ => by unfold retaped; tapes_rfl))

/-- A part `c` of the input lies in the register, beside the part on which the list acts. -/
theorem Stages.beside {Q : QCtx} {L : Taped Q.par.ι} {made made' : (_ → L.P) → Prop} {κ : L.E → Type}
    {A B : ∀ b, κ b → Type} {C : ∀ b k, Staged (A b k) (B b k)} {α : Codes A} {β : Codes B}
    {η : ∀ b k, A b k → L.H b} {η' : ∀ b k, B b k → L.H b} {j : ∀ b, κ b → Q.all.ι} {c : ∀ b, κ b → BinaryTree}
    (wraps : L.Wraps made made') (hQ : Q.Ok) (inj : L.Coded η α) (inj' : L.Coded η' β)
    (small : Small Q.all (fun _ => BinaryTree) fun i v => ∃ b k a v', j b k = i ∧ α b k a = some v' ∧ c b k ⫶ v' = v)
    (small' : Small Q.all (fun _ => BinaryTree) fun i v => ∃ b k a v', j b k = i ∧ β b k a = some v' ∧ c b k ⫶ v' = v)
    (h : L.Stages made rev (fun b k => Q.π (j b k)) (fun b k => Q.all.inp (j b k) ⫶ c b k) C
      (α.on fun b k v => tapes [Q.all.inp (j b k) ⫶ c b k, v]) η
      (β.on fun b k v => tapes [Q.all.inp (j b k) ⫶ c b k, v]) η') :
    L.Stages made' rev (fun b k => Q.π (j b k)) (fun b k => Q.all.inp (j b k) ⫶ c b k) C
      (α.on fun b k v => tapes [Q.all.inp (j b k), c b k ⫶ v]) η
      (β.on fun b k v => tapes [Q.all.inp (j b k), c b k ⫶ v]) η' := by
  let key b k := Q.all.inp (j b k) ⫶ c b k
  have unpack {A : ∀ b, κ b → Type} {α : Codes A} (small : Small Q.all (fun _ => BinaryTree) fun i v =>
      ∃ b k a v', j b k = i ∧ α b k a = some v' ∧ c b k ⫶ v' = v) :=
    Moves.unpack (C := fun _ => BinaryTree) (A := fun _ _ => BinaryTree)
      (P := fun i p => ∃ b k a, j b k = i ∧ α b k a = some p.2 ∧ c b k = p.1) hQ
      (have ⟨_, hm, le⟩ := small; .of_le hm fun i _ ⟨b, k, a, at', code, e⟩ => le i _ ⟨b, k, a, _, at', code, e ▸ rfl⟩)
  have narrow {A} {α : Codes A} {η} (inj : L.Coded η α) := inj.apart (key := key)
    (t := fun b k v => tapes [Q.all.inp (j b k), c b k ⫶ v])
    (fun _ _ _ _ _ e => congrArg₂ cons (congrFun e 0) (cons.inj (congrFun e 1)).1) fun _ _ _ _ e =>
      (cons.inj (congrFun e 1)).2
  have wide {A} {α : Codes A} {η} (inj : L.Coded η α) := inj.apart (key := key)
    (t := fun b k v => tapes [Q.all.inp (j b k), nil, key b k, v]) (fun _ _ _ _ _ e => congrFun e 2)
    fun _ _ _ _ e => congrFun e 3
  have far := h.onTapes (s := 2) (t := 3) (by simp) (key' := key) (S := fun b k => tapes [Q.all.inp (j b k)])
    (fun _ _ _ e _ => e) fun _ => wraps.moved (by simp)
  refine (far.contents (fun _ _ _ => ?_) fun _ _ _ => ?_).shifted wraps
    (.of_codes (unpack small) (fun b k a v h => ⟨⟨_, ⟨c b k, v⟩, b, k, a, rfl, h, rfl⟩, v, rfl, rfl, h, rfl⟩) (wide inj)
      fun _ b => ⟨narrow inj b, fun _ _ => id⟩)
    (.of_codes (unpack small').symm (fun b k a v h => ⟨⟨_, ⟨c b k, v⟩, b, k, a, rfl, h, rfl⟩, v, rfl, rfl, h, rfl⟩)
      (narrow inj') fun _ b => ⟨wide inj' b, fun _ _ => id⟩)
  all_goals exact (Option.map_map ..).trans (congrArg (Option.map · _) (funext fun _ => by unfold retaped; tapes_rfl))

end Taped

end QL
