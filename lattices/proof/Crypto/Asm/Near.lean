/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Crypto.Asm.WriteSet
public import Crypto.Asm.Lower
public import Crypto.Asm.Subst
import Crypto.Util.Finsum
import Crypto.Words.WriteAt

/-! # Stores near the first one have a bounded footprint -/

namespace Crypto.Asm

open Prog (Store wt)

variable {Ω Ξ : Type} {p : Pool} {A : Set ℕ} {B D : Store}

/-- The register a machine instruction writes: data (left) or address (right). -/
@[expose] public def dest : Prog.Atom → Finset (ℕ ⊕ ℕ)
  | .const d _ | .op _ d _ _ | .aget d _ | .ld d _ => {.inl d}
  | .aset a _ | .aadd a _ | .asub a _ | .acopy a _ | .ald a _ _ => {.inr a}
  | .st .. => ∅

/-- The machine registers the code writes. -/
@[expose] public def Code.dests : {r : Role} → Code Ω Ξ r → Finset (ℕ ⊕ ℕ)
  | _, .atom u => dest u.lower
  | _, .measure d _ => {.inl (2 * d)}
  | _, .host (fΩ := _) (fΞ := _) (dΩ := _) (dΞ := _) _ _ _ h hq .. =>
      (Finset.univ.biUnion fun o => (h o).dests) ∪ Finset.univ.biUnion fun o => (hq o).dests
  | _, .seq c₁ c₂ | _, .ite _ c₁ c₂ => c₁.dests ∪ c₂.dests
  | _, .loop _ c _ | _, .code c => c.dests
  | _, _ => ∅

@[simp] public theorem Code.dests_mapNames {Ω' Ξ' : Type} (f : Ω → Ω') (g : Ξ → Ξ') {r} (c : Code Ω Ξ r) :
    (c.mapNames f g).dests = c.dests := by
  induction c <;> simp_all [mapNames, subst, dests]

/-- The machine registers that the assembled code writes. -/
@[expose] public def Code.written (c : Code Ω Ξ) : Finset (ℕ ⊕ ℕ) := c.pool.load.foldr (dest · ∪ ·) c.dests

public theorem Code.written_subset {c : Code Ω Ξ} {G : Finset (ℕ ⊕ ℕ)} :
    c.written ⊆ G ↔ c.dests ⊆ G ∧ ∀ u ∈ c.pool.load, dest u ⊆ G := by
  unfold written; induction c.pool.load <;> grind

/-- A bound on the space of the registers `G` (addresses at most `T`) and the memory cells `A`. -/
@[expose] public def spaceBound (G : Finset (ℕ ⊕ ℕ)) (T : ℕ) (A : Finset ℕ) : ℕ :=
  G.toLeft.card + G.toRight.card * wt T + A.card

@[gcongr] public theorem spaceBound_mono {T T' : ℕ} (hT : T ≤ T') (G : Finset (ℕ ⊕ ℕ)) (A : Finset ℕ) :
    spaceBound G T A ≤ spaceBound G T' A := by
  have := Prog.wt_mono hT; unfold spaceBound; gcongr

/-- `D` equals `B` outside the registers `G` and the cells `A`; its addresses are at most `T`. -/
public structure Near (G : Finset (ℕ ⊕ ℕ)) (A : Set ℕ) (B : Store) (T : ℕ∞) (D : Store) : Prop where
  regs : ∀ d, .inl d ∉ G → D.regs d = B.regs d
  aregs : ∀ a, .inr a ∉ G → D.aregs a = B.aregs a
  mem : ∀ v ∉ A, D.mem v = B.mem v
  bound : ∀ a, D.aregs a ≤ T
  input : D.input = B.input

public theorem Near.refl {G : Finset (ℕ ⊕ ℕ)} {T : ℕ∞} (bound : ∀ a, D.aregs a ≤ T) : Near G A D T D :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, bound, rfl⟩

/-- The instruction writes memory inside `A` only and loads no address above those held, if these have a bound `T`. -/
@[expose] public def Tame (A : Set ℕ) (T : ℕ∞) (D : Store) : Prog.Atom → Prop
  | .st a _ => D.aregs a ∈ A
  | .ald _ p l => (∃ j, wordsNum (readWords D.mem (D.aregs p) (D.aregs l)) ≤ D.aregs j) ∨ T = ⊤
  | _ => True

public theorem Pool.Loaded.tame (h : p.Loaded D) {u : Atom} (hp : u.pool ⊆ p) {M : WriteSet}
    (hu : u.WritesInside M (decode D)) {A : Set ℕ} (hM : M.mem ⊆ A) {T : ℕ∞} (hT : M.hosted = ⊤ → T = ⊤) :
    Tame A T D u.lower := by
  rcases u with ⟨_, _ | _⟩ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
    simp only [Atom.pool, Pool.union_subset] at hp <;> simp only [Atom.lower, Tame, h.aop, hp]
  exacts [hu.2.imp (fun ⟨j, hj⟩ => ⟨areg j, hj⟩) hT, hM hu]

namespace Near

variable {G : Finset (ℕ ⊕ ℕ)} {T T' : ℕ∞}

public theorem mono (h : Near G A B T D) (hT : T ≤ T') : Near G A B T' D :=
  ⟨h.regs, h.aregs, h.mem, fun a => (h.bound a).trans hT, h.input⟩

public theorem write (h : Near G A B T D) {v : ℕ} {ws : List Word} (hv : ∀ i < ws.length, v + i ∈ A) :
    Near G A B T (D.write v ws) :=
  { h with mem i hi := ((Agree.write (S := cells ∅ ∅ A) hv).mem i hi).trans (h.mem i hi) }

public theorem setReg (h : Near G A B T D) {d : ℕ} (hd : .inl d ∈ G) (w : Word) :
    Near G A B T { D with regs := writeAt D.regs d [w] } :=
  { h with regs r hr := (writeAt_single_ne _ (by rintro rfl; exact hr hd) _).trans (h.regs r hr) }

public theorem setAddr (h : Near G A B T D) {a v : ℕ} (ha : .inr a ∈ G) (hv : v ≤ T) :
    Near G A B T { D with aregs := writeAt D.aregs a [v] } :=
  ⟨h.regs, fun r hr => (writeAt_single_ne _ (by rintro rfl; exact hr ha) _).trans (h.aregs r hr), h.mem, fun r => by
    simp only [writeAt_single_ite]; split; exacts [hv, h.bound r], h.input⟩

public theorem atom (h : Near G A B T D) {u : Prog.Atom} (hu : dest u ⊆ G) (hm : Tame A T D u) :
    Near G A B (T + 2 ^ 64) (u.act D) := by
  have h' : Near G A B (T + 2 ^ 64) D := h.mono le_self_add
  have word (d : ℕ) : ((D.regs d).toNat : ℕ∞) ≤ 2 ^ 64 := by exact_mod_cast (D.regs d).isLt.le
  cases u <;> simp only [dest, Finset.singleton_subset_iff] at hu
  case st a d => exact h'.write (ws := [_]) (by simpa [Tame] using hm)
  case ald => exact h'.setAddr hu (hm.elim (fun ⟨j, hj⟩ => (Nat.cast_le.2 hj).trans (h'.bound j)) (by simp [·]))
  case aset => exact h'.setAddr hu ((word _).trans le_add_self)
  case aadd => exact h'.setAddr hu (by push_cast; exact add_le_add (h.bound _) (word _))
  case asub => exact h'.setAddr hu ((Nat.cast_le.2 (Nat.sub_le ..)).trans (h'.bound _))
  case acopy => exact h'.setAddr hu (h'.bound _)
  all_goals exact h'.setReg hu _

public theorem fp_le {A : Finset ℕ} {T : ℕ} (h : Near G A B T' D) (bound : ∀ a ∈ G.toRight, D.aregs a ≤ T) :
    D.fp ≤ B.fp + spaceBound G T A := by
  have h₁ : {a | D.mem a ≠ D.input a}.ncard ≤ {a | B.mem a ≠ B.input a}.ncard + A.card :=
    ncard_changes_le A fun i hi => by rw [h.mem i hi, h.input]
  have h₂ : {d | D.regs d ≠ 0}.ncard ≤ {d | B.regs d ≠ 0}.ncard + G.toLeft.card :=
    ncard_changes_le _ fun d hd => by rw [h.regs d (by simpa using hd)]
  have h₃ : ∑ᶠ a, (if D.aregs a ≠ 0 then wt (D.aregs a) else 0) ≤
      (∑ᶠ a, if B.aregs a ≠ 0 then wt (B.aregs a) else 0) + ∑ _ ∈ G.toRight, wt T :=
    finsum_changes_le _ (fun a ha => by rw [h.aregs a (by simpa using ha)]) fun a ha => by
      split; exacts [le_add_left (Prog.wt_mono (bound a ha)), Nat.zero_le _]
  rw [Finset.sum_const, smul_eq_mul] at h₃
  rw [Store.fp, Store.fp, spaceBound]; omega

public theorem fp_le_of_finite {A : Finset ℕ} {T : ℕ} (h : Near G A B T D) : D.fp ≤ B.fp + spaceBound G T A :=
  h.fp_le fun a _ => Nat.cast_le.1 (h.bound a)

end Near

end Crypto.Asm
