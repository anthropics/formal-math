/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Comb.List.Merge
import QL.Run.Long.Library.Lists.Tables
import QL.Run.Long.Rules.Trees
import QL.Run.Long.Rules.Shared
public import QL.Run.Long.Rules.Basic
public import QL.Data.Index.Choices
import QL.Comb.List.Fold

/-! # Short objects and long lists of short objects

`Bead Γ V T M a`: the short object `a i` is computed from long ones. `Beads Γ V T M l`: the list `l i` is long, its
members are short. The bodies of the rules are polynomial-time functions, or (`…Each`) long computations. -/

public section

namespace QL

variable {Γ : Ctx} {V : Γ.ι → List BinaryTree} {M M' : Γ.ι → ℕ∞} {T T' n : Γ.ι → ℕ} {α β : Γ.ι → Type}
  [∀ i, Enc (α i)] [∀ i, Enc (β i)] {P : ∀ i, α i → Prop}
  {R : Γ.ι → Prop} {a a' : ∀ i, α i} {b : ∀ i, β i} {l l' : ∀ i, List (α i)} {u : ∀ i, List (β i)}

theorem Small.of_leafCount (h : PBd Γ fun i => leafCount (a i)) : Small Γ α fun i x => x = a i :=
  .of_le h fun _ _ e => e ▸ le_rfl

/-- A short object that is computed in time `T` and memory `M`. -/
structure Bead (Γ : Ctx) (V : Γ.ι → List BinaryTree) (T : Γ.ι → ℕ) (M : Γ.ι → ℕ∞) {α : Γ.ι → Type} [∀ i, Enc (α i)]
    (a : ∀ i, α i) : Prop where
  /-- It is computed. -/
  lng : Lng Γ V T M a
  /-- It is short. -/
  short : PBd Γ fun i => leafCount (a i)

/-- A list of short members, with a length of polynomially many bits, that is computed in time `T` and memory `M`. -/
structure Beads (Γ : Ctx) (V : Γ.ι → List BinaryTree) (T : Γ.ι → ℕ) (M : Γ.ι → ℕ∞) {α : Γ.ι → Type} [∀ i, Enc (α i)]
    (l : ∀ i, List (α i)) : Prop where
  /-- It is computed. -/
  lng : Lng Γ V T M l
  /-- Its members are short. -/
  small : Small Γ α fun i x => x ∈ l i
  /-- Its length has polynomially many bits. -/
  lg : PBd Γ fun i => (l i).length.log2

theorem Lng.beads (h : Lng Γ V T M l) (small : Small Γ α fun i x => x ∈ l i) (lg : PBd Γ fun i => (T i).log2) :
    Beads Γ V T M l := ⟨h, small, h.log2_length lg⟩

namespace Bead

theorem of_poly (h : Poly Γ a) : Bead Γ V T M a := ⟨.small h, h.leafCount⟩

theorem of_small (h : Lng Γ V T M a) (small : Small Γ α P) (e : ∀ i, P i (a i)) : Bead Γ V T M a :=
  ⟨h, small.leafCount_le e⟩

theorem of_bool {c : Γ.ι → Bool} (h : Lng Γ V T M c) : Bead Γ V T M c := ⟨h, .leafCount_bool⟩

/-- The newest long object is short. -/
theorem var (short : PBd Γ fun i => leafCount (a i)) : Bead Γ (fun i => enc (a i) :: V i) T M a :=
  ⟨.var (.of_bd short) (.of_bd short), short⟩

section
variable (h : Bead Γ V T M a)
include h

theorem small : Small Γ α fun i x => x = a i := .of_leafCount h.short
theorem congr (e : ∀ i, a i = a' i) : Bead Γ V T M a' := funext e ▸ h
theorem mono (hT : Fit Γ (fun i => T' i) T) (hM : FitM Γ M' M) : Bead Γ V T' M' a := ⟨h.lng.mono hT hM, h.short⟩
theorem pair (h' : Bead Γ V T M b) : Bead Γ V T M fun i => (a i, b i) := ⟨h.lng.mk h'.lng, h.short.add h'.short⟩

/-- The object is handed to the small machine. -/
theorem given (hb : Poly (Γ.ext α fun i x => x = a i) (fun p => a p.1) →
    Lng (Γ.ext α fun i x => x = a i) (fun p => V p.1) (fun p => T p.1) (fun p => M p.1) fun p => b p.1) :
    Lng Γ V T M b :=
  h.lng.given h.short hb

@[inherit_doc given]
theorem givenBead (hb : Poly (Γ.ext α fun i x => x = a i) (fun p => a p.1) →
    Bead (Γ.ext α fun i x => x = a i) (fun p => V p.1) (fun p => T p.1) (fun p => M p.1) fun p => b p.1) :
    Bead Γ V T M b :=
  have ⟨_, hm, le⟩ := (hb (Poly.var.congr fun p => p.2.2)).short.of_ext h.small
  ⟨h.given fun ha => (hb ha).lng, hm.of_le fun i => le i _ rfl⟩

@[inherit_doc given]
theorem givenBeads (hu : Poly (Γ.ext α fun i x => x = a i) (fun p => a p.1) →
    Beads (Γ.ext α fun i x => x = a i) (fun p => V p.1) (fun p => T p.1) (fun p => M p.1) fun p => u p.1) :
    Beads Γ V T M u :=
  have H := hu (Poly.var.congr fun p => p.2.2)
  have ⟨_, hm, le⟩ := H.lg.of_ext h.small
  { lng := h.given fun ha => (hu ha).lng
    small := (h.small.bind H.small).mono fun i _ hy => ⟨a i, rfl, hy⟩
    lg := hm.of_le fun i => le i _ rfl }

/-- A polynomial-time function of the object. -/
theorem app {f : ∀ i, α i → β i} (hf : Poly (Γ.ext α fun i x => x = a i) fun p => f p.1 p.2.1) :
    Bead Γ V T M fun i => f i (a i) :=
  h.givenBead fun _ => of_poly (hf.congr fun p => congrArg (f p.1) p.2.2)

end

end Bead

namespace Beads

theorem of_poly (h : Poly Γ l) : Beads Γ V T M l := ⟨.small h, .mem h, (PBd.length h).log2⟩

/-- The newest long object is a list of at most `n` short members. -/
theorem var (small : Small Γ α P) (hT : Fit Γ (fun i => T i) n) (hM : Fit Γ M n) (lg : PBd Γ fun i => (n i).log2)
    (e : ∀ i, (l i).length ≤ n i ∧ ∀ x ∈ l i, P i x) : Beads Γ (fun i => enc (l i) :: V i) T M l :=
  ⟨.var (.list small hT e) (.list small hM e), small.mono fun i => (e i).2, lg.log2_mono fun i => (e i).1⟩

theorem range (hn : Poly Γ n) (hT : Fit Γ (fun i => T i) n) (hM : Fit Γ M n) :
    Beads Γ V T M fun i => List.range (n i) :=
  ⟨.range hn hT hM, (Small.nat_le hn).mono fun _ _ h => (List.mem_range.1 h).le,
    (PBd.log2_of_poly hn).log2_mono fun _ => List.length_range.le⟩

theorem finRange (hn : Poly Γ n) (hT : Fit Γ (fun i => T i) n) (hM : Fit Γ M n) :
    Beads Γ V T M fun i => List.finRange (n i) :=
  ⟨.finRange hn hT hM, .of_le ((PBd.const 2).mul hn.leafCount) fun _ x _ => leafCount_nat_mono x.2.le,
    (PBd.log2_of_poly hn).log2_mono fun _ => List.length_finRange.le⟩

theorem replicate (hn : Poly Γ n) (ha : Poly Γ a) (hT : Fit Γ (fun i => T i) n) (hM : Fit Γ M n) :
    Beads Γ V T M fun i => List.replicate (n i) (a i) :=
  ⟨.replicate_small hn ha hT hM, ha.small.mono fun _ _ => List.eq_of_mem_replicate,
    (PBd.log2_of_poly hn).log2_mono fun _ => List.length_replicate.le⟩

theorem ite [∀ i, Decidable (R i)] (h : Lng Γ V T M R)
    (hl : Beads (Γ.sub R) (fun p => V p.1) (fun p => T p.1) (fun p => M p.1) fun p => l p.1)
    (hl' : Beads (Γ.sub fun i => ¬R i) (fun p => V p.1) (fun p => T p.1) (fun p => M p.1) fun p => l' p.1) :
    Beads Γ V T M fun i => if R i then l i else l' i where
  lng := h.ite hl.lng hl'.lng
  small := ((hl.small.of_sub (P := fun i x => x ∈ l i)).or (hl'.small.of_sub (P := fun i x => x ∈ l' i))).mono
    fun i x => by by_cases e : R i <;> simp [e]
  lg := (hl.lg.of_sub.max hl'.lg.of_sub).of_le fun i => by by_cases e : R i <;> simp [e]

variable (h : Beads Γ V T M l)
include h

local_rules Beads

theorem tail {v : Γ.ι → BinaryTree} : Beads Γ (fun i => v i :: V i) T M l := ⟨h.lng.tail, h.small, h.lg⟩

/-- The list is stored, and read as often as `u` needs it. -/
theorem once (hu : Beads Γ (fun i => enc (l i) :: V i) T M l → Beads Γ (fun i => enc (l i) :: V i) T M u) :
    Beads Γ V T M u :=
  ⟨h.lng.once fun stored => (hu { h with lng := stored }).lng, (hu h.tail).small, (hu h.tail).lg⟩

theorem cond {c : Γ.ι → Bool} (hc : Poly Γ c) (h' : Beads Γ V T M l') :
    Beads Γ V T M fun i => bif c i then l i else l' i :=
  (ite (.small hc.eq_true) h.weakenSub h'.weakenSub).congr fun _ => (Bool.cond_eq_ite ..).symm

/-- A list that is no longer than `l` and has its members from `l`. -/
theorem of_subset (h' : Lng Γ V T M l') (sub : ∀ i, l' i ⊆ l i) (le : ∀ i, (l' i).length ≤ (l i).length) :
    Beads Γ V T M l' :=
  ⟨h', h.small.mono fun i _ hx => sub i hx, h.lg.log2_mono le⟩

theorem of_sublist (h' : Lng Γ V T M l') (sub : ∀ i, (l' i).Sublist (l i)) : Beads Γ V T M l' :=
  h.of_subset h' (fun i => (sub i).subset) fun i => (sub i).length_le

theorem reverse : Beads Γ V T M fun i => (l i).reverse :=
  h.of_subset h.lng.reverse (fun _ _ => List.mem_reverse.1) fun _ => List.length_reverse.le

theorem append (h' : Beads Γ V T M l') : Beads Γ V T M fun i => l i ++ l' i :=
  ⟨h.lng.append h'.lng, (h.small.or h'.small).mono fun _ _ => List.mem_append.1,
    (h.lg.log2_add h'.lg).log2_mono fun _ => List.length_append.le⟩

theorem cons (ha : Poly Γ a) : Beads Γ V T M fun i => a i :: l i := (of_poly (ha.cons .nil)).append h

theorem zip (h' : Beads Γ V T M u) : Beads Γ V T M fun i => (l i).zip (u i) :=
  ⟨h.lng.zip h'.lng, (h.small.prod h'.small).mono fun _ _ => List.of_mem_zip,
    h.lg.log2_mono fun _ => List.length_zip.trans_le (min_le_left ..)⟩

theorem zipIdx : Beads Γ V T M fun i => (l i).zipIdx where
  lng := h.lng.zipIdx h.lg (.const 0)
  small := (h.small.prod (.nat_le_of_log2 h.lg)).mono fun _ _ hx =>
    ⟨List.fst_mem_of_mem_zipIdx hx, (List.snd_lt_of_mem_zipIdx hx).le⟩
  lg := h.lg.log2_mono fun _ => List.length_zipIdx.le

/-! ### Polynomial-time functions of the members -/

theorem flatMap {f : ∀ i, α i → List (β i)} (hf : Poly (Γ.ext α fun i x => x ∈ l i) fun p => f p.1 p.2.1) :
    Beads Γ V T M fun i => (l i).flatMap (f i) := by
  obtain ⟨K, hK, le⟩ := (PBd.length hf).of_ext h.small
  refine ⟨h.lng.flatMap_small h.small hf, (h.small.bind (.mem hf)).mono fun _ _ hy => ?_,
    (h.lg.log2_mul hK.log2).log2_mono fun i => ?_⟩
  · obtain ⟨x, hx, hy⟩ := List.mem_flatMap.1 hy
    exact ⟨x, hx, hy⟩
  · rw [List.length_flatMap]
    simpa using List.sum_le_length_nsmul _ (K i) (List.forall_mem_map.2 (le i))

theorem map {f : ∀ i, α i → β i} (hf : Poly (Γ.ext α fun i x => x ∈ l i) fun p => f p.1 p.2.1) :
    Beads Γ V T M fun i => (l i).map (f i) :=
  (h.flatMap (f := fun i x => [f i x]) (hf.cons .nil)).congr fun _ => List.map_eq_flatMap.symm

theorem filterMap {f : ∀ i, α i → Option (β i)} (hf : Poly (Γ.ext α fun i x => x ∈ l i) fun p => f p.1 p.2.1) :
    Beads Γ V T M fun i => (l i).filterMap (f i) :=
  (h.flatMap (f := fun i x => (f i x).toList) hf.option_toList).congr fun _ =>
    (List.filterMap_eq_flatMap_toList ..).symm

theorem filter {q : ∀ i, α i → Bool} (hq : Poly (Γ.ext α fun i x => x ∈ l i) fun p => q p.1 p.2.1) :
    Beads Γ V T M fun i => (l i).filter (q i) :=
  h.of_sublist (h.lng.filter_small h.small hq) fun _ => List.filter_sublist

/-- A filter that reads a value `f x` for each member `x`. -/
theorem filterBy {f : ∀ i, α i → β i} {q : ∀ i, α i → β i → Bool}
    (hf : Beads Γ V T M fun i => (l i).map (f i))
    (hq : Poly (Γ.all fun i => α i × β i) fun p => q p.1 p.2.1.1 p.2.1.2) :
    Beads Γ V T M fun i => (l i).filter fun x => q i x (f i x) :=
  have kept := (h.zip hf).filter (q := fun i x => q i x.1 x.2) hq.ofAll
  (kept.map (f := fun _ => Prod.fst) Poly.var.fst).congr fun i => by induction l i <;> grind

/-! ### Long computations for the members, the one for `x` in time `c x` -/

theorem flatMapEach (c : ∀ i, α i → ℕ) {f : ∀ i, α i → List (β i)}
    (hf : Beads (Γ.ext α fun i x => x ∈ l i) (fun p => V p.1) (fun p => c p.1 p.2.1) (fun p => M p.1) fun p =>
      f p.1 p.2.1) (hT : Fit Γ (fun i => T i) fun i => ((l i).map (c i)).sum)
      (hM : Fit Γ M fun i => ((l i).flatMap (f i)).length) :
    Beads Γ V T M fun i => (l i).flatMap (f i) := by
  have small : Small Γ β fun i y => y ∈ (l i).flatMap (f i) := (h.small.bind hf.small).mono fun _ _ hy =>
    have ⟨x, hx, hy⟩ := List.mem_flatMap.1 hy; ⟨x, hx, hy⟩
  obtain ⟨K, hK, le⟩ := hf.lg.of_ext h.small
  have short i x (hx : x ∈ l i) : (f i x).length ≤ 2 ^ (K i + 1) :=
    Nat.lt_log2_self.le.trans (Nat.pow_le_pow_right two_pos (Nat.succ_le_succ (le i x hx)))
  have total i : ((l i).flatMap (f i)).length ≤ (l i).length * 2 ^ (K i + 1) := by
    rw [List.length_flatMap]
    simpa using List.sum_le_length_nsmul _ _ (List.forall_mem_map.2 (short i))
  exact { lng := h.lng.flatMap c (.unhide (f := f) h.small hf.lng) hT (.list small hM fun _ => ⟨le_rfl, fun _ => id⟩)
          small
          lg := (h.lg.log2_mul (hK.add (.const 1)).log2_two_pow).log2_mono total }

end Beads

end QL
