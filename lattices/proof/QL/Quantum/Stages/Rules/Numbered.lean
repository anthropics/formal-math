/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.Stages.Rules.Acts
public import QLStatement.Base.Tie.Circuit.Written
import QL.Comb.List.Basic

/-! # Lists of operations on numbered qubits, with measurements, are the trusted hardware -/

public section

namespace QL.Acts

open Function

variable {G Λ ι : Type}

/-- Operations on numbered qubits; values are read along straight rows, and `T g` are the qubits that `g` changes. -/
@[expose, reducible] def numbered {n : ℕ} (act : G → (Λ → ℂ) →ₗ[ℂ] Λ → ℂ) (bits : Λ → BitVec n)
    (T : Option (G → Set (Fin n)) := none) : Acts G Λ (Fin n) where
  act := act
  inv _ := []
  bit y i := (bits y)[i]
  row := Lined.Straight
  writes := T.map fun T g j => j ∈ T g
  writes_inv _ _ _ := nofun

instance {n act bits T} : (numbered (G := G) (Λ := Λ) (n := n) act bits T).Plain := ⟨fun _ => trivial⟩
instance {n act bits T} : (numbered (G := G) (Λ := Λ) (n := n) act bits T).Defers := ⟨trivial⟩

/-- The operations and the measurements of wires. -/
@[expose] def measuring (O : Acts G Λ ι) : Acts (G ⊕ ι) Λ ι where
  act := Sum.elim O.act fun _ => .id
  inv := Sum.elim (fun g => (O.inv g).map .inl) fun _ => []
  bit := O.bit
  row := O.row
  rest := O.rest
  plain s := s.isLeft
  plain_inv := by rintro (_ | _) <;> simp
  observes l r := ∃ (ops : List G) (ws : List ι), l = ops.map .inl ++ ws.map .inr ∧ r = (ws[·]?)
  defers := False
  writes := O.writes.map fun c => Sum.elim c ⊥
  writes_inv c hc := by
    obtain ⟨c, own, rfl⟩ := Option.map_eq_some_iff.1 hc
    rintro (g | _)
    exacts [List.forall_mem_map.2 (O.writes_inv c own g), nofun]

theorem run_measuring (O : Acts G Λ ι) (l : List (G ⊕ ι)) : O.measuring.run l = O.run (l.filterMap Sum.getLeft?) := by
  induction l with
  | nil => rfl
  | cons s l ih => cases s <;> exact LinearMap.ext fun _ => LinearMap.congr_fun ih _

section
variable {n : ℕ} [DecidableEq Λ] {act : G → (Λ → ℂ) →ₗ[ℂ] Λ → ℂ} {bits : Λ → BitVec n} {T} {X : Type} {A B : X → Type}

private theorem applies_inOrder {l} {U : ∀ x, Matrix (B x) (A x) ℂ} {lay : Layout (Unit × Λ) A} {lay'}
    (apart : Apart lay') (run : Spreads ((numbered act bits T).run l) U lay lay') :
    (Hardware.inOrder (act ·) bits T).applies l U (fun a => (lay a).map (·.2)) fun b => (lay' b).map (·.2) := by
  refine ⟨apart.map fun _ _ => Prod.ext rfl, fun x a _ hy => ?_⟩
  obtain ⟨y, hy', rfl⟩ := Option.map_eq_some_iff.1 hy
  obtain ⟨F, z, supp, places, run⟩ := run x a y hy'
  refine ⟨F, z, supp, fun b hb => congrArg (Option.map (·.2)) (places b hb), ?_⟩
  simpa only [run_eq_foldl, Amp.ket_eq, id] using run

omit [DecidableEq Λ] in
private theorem holding {A : Type} {v : A → BinaryTree} {lay : A → Option (Unit × Λ)}
    {r : ℕ → Option (Fin n)} {way} {spared : ℕ → Prop} (row : Lined.Straight r)
      (read : ∀ a, ∀ y ∈ lay a, (v a).ReadOff (fun i => (r i).elim false ((bits y.2)[·])) way)
    (free : ∀ i, ∀ j ∈ r i, spared j.1) : Holding v (fun x => ((lay x).map (·.2)).map bits) spared := by
  refine row.holding (way := way) (fun x _ hy => ?_) free
  obtain ⟨_, hy', rfl⟩ := Option.map_eq_some_iff.1 hy
  obtain ⟨y, hy'', rfl⟩ := Option.map_eq_some_iff.1 hy'
  exact read x y hy''

private theorem guards_inOrder {l} {A : Type} {v : A → BinaryTree} {lay}
    (h : ((numbered act bits T).hardware Unit False).guards l v lay) :
    (Hardware.inOrder (act ·) bits T).guards l v fun a => (lay a).map (·.2) := fun _ ht =>
  have ⟨_, _, row, _, wires, read⟩ := h _ (Option.mem_map_of_mem _ ht)
  holding row.1 read fun i j hj g hg _ hit same => wires i j hj g hg (Fin.ext same ▸ hit)

variable {D : ∀ x, Staged (A x) (B x)}

theorem compiles_inOrder {l lay lay'} (h : Compiles ((numbered act bits T).hardware Unit False) l D lay lay') :
    Compiles (Hardware.inOrder (act ·) bits T) l D (fun a => (lay a).map (·.2)) fun b => (lay' b).map (·.2) :=
  h.replace (H' := .inOrder (act ·) bits T) (f := id) (ok := ⊤) trivial (fun _ _ _ => ⟨trivial, trivial⟩)
    (fun _ _ => rfl) (fun _ h => applies_inOrder h.1.apart h.1.run)
    (fun ⟨e, _, _, _, row, _, read⟩ => ⟨e, holding row.1 read fun _ _ _ => trivial⟩)
    (fun ⟨e, _, h⟩ => ⟨e, h.words fun j => .inl ⟨j, fun _ => rfl⟩⟩) (fun _ => trivial)
    (guards := fun _ => guards_inOrder)

/-- A list that applies an operator contains no measurement if some basis state occurs, and this stays so. -/
theorem compiles_measuring (alive : ∀ g, Injective (act g)) {l lay lay'}
    (h : Compiles ((numbered act bits T).measuring.hardware Unit False) l D lay lay') (occurs : ∃ a, (lay a).isSome) :
    Compiles ((Hardware.inOrder (act ·) bits T).measuring bits) l D (fun a => (lay a).map (·.2))
      fun b => (lay' b).map (·.2) := by
  have left (ops : List G) : (ops.map (Sum.inl (β := Fin n))).filterMap Sum.getLeft? = ops :=
    (List.filterMap_map ..).trans (List.filterMap_some ..)
  refine (h.alive (ok := ⊤) (fun _ _ _ => ⟨trivial, trivial⟩) (fun _ _ => id) ?onward trivial occurs).replace
    (H' := (Hardware.inOrder (act ·) bits T).measuring bits) (f := id) (ok := ⊤) trivial
    (fun _ _ _ => ⟨trivial, trivial⟩) (fun _ _ => rfl) ?applies
    (fun ⟨e, _, _, _, row, _, read⟩ => ⟨e, rfl, holding row.1 read fun _ _ _ => trivial⟩)
    (fun ⟨e, _, h⟩ => ⟨e, rfl, h.words fun j => .inl ⟨j, fun _ => rfl⟩⟩) (fun _ => trivial) (.inr ?measured)
    (guards := fun _ h => guards_inOrder fun c hc => (h _ (Option.mem_map_of_mem _ hc)).comap
      (fun w free g hg => free (.inl g) (by simpa using hg)) fun a y hy => ⟨a, y, hy, rfl, rfl⟩)
  case applies =>
    rintro p _ _ _ U lay lay' - ⟨⟨a, occ⟩, h, -⟩
    obtain ⟨ops, rfl⟩ := List.exists_map_eq (f := Sum.inl) fun s hs => Sum.isLeft_iff.1 (h.plain trivial a occ s hs)
      |>.imp
      fun _ => Eq.symm
    exact ⟨ops, rfl, applies_inOrder h.apart (left ops ▸ run_measuring .. ▸ h.run)⟩
  case measured =>
    rintro _ _ _ v lay lay' - (⟨⟨⟩, -⟩ | ⟨-, still, _, ⟨ops, ws, rfl, rfl⟩, read⟩)
    have gates : (ops.map Sum.inl ++ ws.map Sum.inr).filterMap Sum.getLeft? = ops := by
      simp [List.filterMap_append, List.filterMap_map, left]
    refine .before ⟨ops, rfl, applies_inOrder still.apart (gates ▸ run_measuring .. ▸ still.run)⟩ (.measured
      ⟨applies_inOrder (l := []) still.apart (Applies.idle (O := numbered act bits T) (strict := False)
        still.apart).run, ws, rfl,
        fun a _ hz i => ?_⟩)
    obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 hz
    rw [← read a y hy i]
    cases found : ws[i]? <;> simp [found, measuring]
  case onward =>
    rintro p _ _ _ C lay lay' - c ⟨⟨x, a⟩, occ⟩
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 occ
    obtain ⟨F, z, -, places, run⟩ := (fuse_forward c).run x a y hy
    obtain rfl | ⟨b, hb⟩ := F.eq_empty_or_nonempty
    · have inj (l : List G) : Injective ((numbered act bits T).run l) := by
        induction l with
        | nil => exact injective_id
        | cons g l ih => exact ih.comp (alive g)
      have zero := congrFun (inj _ ((run_measuring .. ▸ run).trans (map_zero _).symm)) y.2
      simp [Amp.ket_apply] at zero
    · exact ⟨_, Option.isSome_of_mem (places b hb)⟩

end

end QL.Acts
