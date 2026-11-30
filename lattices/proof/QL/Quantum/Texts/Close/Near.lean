/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Close.Long.Basic
import QL.Close.Long.Hosted
import QL.Run.Long.Library.Dag
import QL.Run.Long.Rules.Shared
import QL.Run.Long.Rules.Trees
import QL.Run.Long.Rules.Texts
import QL.Run.Long.Library.Lists.Tables
public import QL.Quantum.Listing.Trusted.Template
public import QL.Quantum.Listing.Trusted.Trim
public import QL.Run.Long.Library.Beads.Sort

/-! # Unitary implementations are computed in quasi-linear time on the trusted machine -/

/-! ## A long circuit is read, resized and trimmed -/

public section

namespace QL.Lng

open Crypto Common Placed

variable {Γ : Ctx} {V : Γ.ι → List BinaryTree} {N a o w : Γ.ι → ℕ} {G : Type} [Gates G] [Enc G]
  {C : Γ.ι → Common.QuantumCircuit G}

section
variable (h : Lng Γ V N (fun _ => ⊤) C)
include h

theorem qcirc_a : Lng Γ V N (fun _ => ⊤) fun i => unary (C i).inputQubits :=
  h.toVal.val_hd.of_enc fun _ => rfl

theorem qcirc_o : Lng Γ V N (fun _ => ⊤) fun i => unary (C i).outputQubits :=
  h.toVal.val_tl.val_hd.of_enc fun _ => rfl

theorem qcirc_w : Lng Γ V N (fun _ => ⊤) fun i => unary (C i).otherQubits :=
  h.toVal.val_tl.val_tl.val_hd.of_enc fun _ => rfl

theorem qcirc_steps : Lng Γ V N (fun _ => ⊤) fun i => (C i).steps := h.toVal.val_tl.val_tl.val_tl.of_enc fun _ => rfl

theorem fit_qcirc : Fit Γ (fun i => N i) fun i => (C i).size := h.size.of_le fun i => (C i).size_le_leafCount

variable (lg : PBd Γ fun i => (N i).log2)
include lg

/-- The numbers of the qubits are short. -/
theorem small_qubit : Small Γ (fun _ => ℕ) fun i q => q ≤ (C i).inputQubits + (C i).outputQubits + (C i).otherQubits :=
  .of_le ((PBd.const 2).mul (.leafCount_of_log2 (h.fit_qcirc.log2 lg) fun _ => le_rfl)) fun _ _ hq =>
    leafCount_nat_mono (hq.trans (Nat.le_add_right ..))

section
variable [Gates.Bounded G]

private theorem small_placed :
    Small Γ (fun i => Placed ((C i).inputQubits + (C i).outputQubits + (C i).otherQubits) G) fun _ _ => True := by
  obtain ⟨m, hm, le⟩ := h.small_qubit lg
  obtain ⟨k, hk, gate⟩ := Gates.Bounded.exists_bound (G := G)
  refine .of_le (hk.add ((hk.mul hm).add (.const 1))) fun i ⟨g, q, _⟩ _ => add_le_add (gate g).2 ?_
  exact (leafCount_le_mul (u := List.ofFn q) fun s _ => le i s s.2.le).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ (List.length_ofFn.trans_le (gate g).1)) 1)

private theorem small_steps :
    Small Γ (fun i => Placed ((C i).inputQubits + (C i).outputQubits + (C i).otherQubits) G ⊕
      Fin ((C i).inputQubits + (C i).outputQubits + (C i).otherQubits)) fun _ _ => True :=
  have ⟨m, hm, le⟩ := h.small_qubit lg
  ((small_placed h lg).sum (Q := fun _ _ => True) (.of_le hm fun i (q : Fin _) _ => le i q q.2.le)).mono fun _ s _ => by
    cases s <;> trivial

theorem qcirc_gates : Beads Γ V N (fun _ => ⊤) fun i => (C i).gates :=
  (h.qcirc_steps.beads ((small_steps h lg).mono fun _ _ _ => trivial) lg).filterMap Poly.var.sum_getLeft?

end

/-- The numbers of input, output and further qubits are counted. -/
theorem qcirc_dims {β : Γ.ι → Type} [∀ i, Enc (β i)] {b : ∀ i, β i}
    (hb : ∀ P, Poly (Γ.ext (fun _ => ℕ × ℕ × ℕ) P) (fun p => (C p.1).inputQubits) →
      Poly (Γ.ext (fun _ => ℕ × ℕ × ℕ) P) (fun p => (C p.1).outputQubits) →
      Poly (Γ.ext (fun _ => ℕ × ℕ × ℕ) P) (fun p => (C p.1).otherQubits) →
      Lng (Γ.ext (fun _ => ℕ × ℕ × ℕ) P) (fun p => V p.1) (fun p => N p.1) (fun _ => ⊤) fun p => b p.1) :
    Lng Γ V N (fun _ => ⊤) b := by
  have len {n : Γ.ι → ℕ} (h : Lng Γ V N (fun _ => ⊤) fun i => unary (n i)) : Lng Γ V N (fun _ => ⊤) n :=
    (h.length (h.log2_length lg)).congr fun _ => List.length_replicate
  obtain ⟨m, hm, le⟩ := h.small_qubit lg
  exact ((len h.qcirc_a).mk ((len h.qcirc_o).mk (len h.qcirc_w))).given
    ((hm.add (hm.add hm)).of_le fun i =>
      add_le_add (le i _ (by omega))
        (add_le_add (le i (C i).outputQubits (by omega)) (le i (C i).otherQubits (by omega))))
    fun v => hb _ v.fst v.snd.fst v.snd.snd

end

theorem qcirc_mk {l : ∀ i, List (Placed (a i + o i + w i) G ⊕ Fin (a i + o i + w i))} (ha : Poly Γ a) (ho : Poly Γ o)
    (hw : Poly Γ w) (le : Fit Γ (fun i => N i) fun i => a i + o i + w i) (hl : Lng Γ V N (fun _ => ⊤) l) :
    Lng Γ V N (fun _ => ⊤) fun i => (⟨a i, o i, w i, l i⟩ : Common.QuantumCircuit G) :=
  have unary {n} (hn : Poly Γ n) (e : ∀ i, n i ≤ a i + o i + w i) :=
    (Beads.replicate hn (.const ()) (le.of_le e) .top).lng
  ((unary ha fun _ => by omega).mk ((unary ho fun _ => by omega).mk ((unary hw fun _ => by omega).mk hl))).of_enc
    fun _ => rfl

variable [Gates.Bounded G] (h : Lng Γ V N (fun _ => ⊤) C) (lg : PBd Γ fun i => (N i).log2)
include h lg

private theorem resize (ha : Poly Γ a) (ho : Poly Γ o) (le : Fit Γ (fun i => N i) fun i => a i + o i)
    (ha₀ : Poly Γ fun i => (C i).inputQubits) (ho₀ : Poly Γ fun i => (C i).outputQubits)
    (hw₀ : Poly Γ fun i => (C i).otherQubits) :
    Lng Γ V N (fun _ => ⊤) fun i => (C i).resize (a i) (o i) := by
  have steps := (h.qcirc_steps.beads ((small_steps h lg).mono fun _ _ _ => trivial) lg).map
    (f := fun _ => Sum.map numbered Fin.val) (Poly.var.of_enc fun _ => (enc_numbered_step _).symm)
  have moved :=
    steps.map (f := fun i =>
      Sum.map (fun g => (g.1, g.2.map (QuantumCircuit.moved (C i).inputQubits (C i).outputQubits (a i) (o i))))
    (QuantumCircuit.moved (C i).inputQubits (C i).outputQubits (a i) (o i))) (by poly [QuantumCircuit.moved])
  refine qcirc_mk ha ho ((ha₀.nat_add ho₀).nat_add hw₀) (le.add (h.fit_qcirc.of_le fun _ => Nat.le_add_right ..))
    (moved.lng.of_enc fun i => ?_)
  simp only [enc_eq_list, List.map_map]
  refine congrArg BinaryTree.list (List.map_congr_left fun s _ => .trans ?_ (enc_numbered_step _))
  cases s with
  | inl g => simp only [Function.comp, Sum.map_inl, numbered, List.map_ofFn]; rfl
  | inr => rfl

theorem qcirc_resize (ha : Poly Γ a) (ho : Poly Γ o) (le : Fit Γ (fun i => N i) fun i => a i + o i) :
    Lng Γ V N (fun _ => ⊤) fun i => (C i).resize (a i) (o i) :=
  h.once fun h => h.qcirc_dims lg fun _ => resize h.weaken lg.weaken ha.weaken ho.weaken le.weaken

private theorem trim (ha : Poly Γ fun i => (C i).inputQubits) (ho : Poly Γ fun i => (C i).outputQubits)
    (hw : Poly Γ fun i => (C i).otherQubits) :
    Lng Γ V N (fun _ => ⊤) fun i => (C i).trim := by
  have hn := ha.nat_add ho
  have fw : Fit Γ (fun i => N i) fun i => (C i).otherQubits :=
    h.fit_qcirc.of_le fun _ => (Nat.le_add_left ..).trans (Nat.le_add_right ..)
  have gates : Beads Γ V N (fun _ => ⊤) fun i => (C i).gates.map numbered :=
    (h.qcirc_gates lg).map (Poly.var.of_enc fun _ => (enc_numbered _).symm)
  have touched := gates.flatMap (f := fun _ g => g.2) Poly.var.snd
  have further := Beads.range (V := V) (T := N) (M := fun _ => ⊤) hw fw .top
  have acted :=
    (further.map (f := fun i j => (C i).inputQubits + (C i).outputQubits + j) (hn.weaken.nat_add .var)).occurs touched
  have used : Beads Γ V N (fun _ => ⊤) fun i => (C i).used :=
    (further.filterBy (q := fun _ _ found => found) (acted.congr fun _ => List.map_map) (by poly)).congr fun i => by
      simp [QuantumCircuit.used, QuantumCircuit.touched, List.flatMap_map, numbered]
  refine used.lng.once fun stored => ?_
  replace used := Beads.mk stored used.small used.lg
  have places := used.zipIdx.lookupD further.tail (.const 0)
  have hG := places.lng.map_getD_operands (d := fun _ => 0)
    (key := fun i q => q - ((C i).inputQubits + (C i).outputQubits))
    (f := fun i q r => if q < (C i).inputQubits + (C i).outputQubits then q
      else (C i).inputQubits + (C i).outputQubits + r) places.lg (.const 0)
    (places.small.or (Poly.const 0).small) touched.small (fun _ _ => .inl) (fun _ => .inr rfl)
      (Poly.var.nat_sub hn.weaken)
    (by poly) gates.lng.tail gates.lg gates.small fun i g hg b hb => List.mem_flatMap.2 ⟨g, hg, hb⟩
  have len i : (C i).used.length ≤ (C i).otherQubits := (List.length_filter_le ..).trans_eq List.length_range
  suffices H : Lng Γ (fun i => enc (C i).used :: V i) N (fun _ => ⊤) fun i => (C i).trimSteps from
    used.length.given fun v => qcirc_mk ha.weaken ho.weaken v
      (h.fit_qcirc.of_le fun i => (Nat.add_le_add_left (len i) _).trans (Nat.le_add_right ..)).weaken H.weaken
  refine (hG.map (f := fun _ g => (Sum.inl g : _ ⊕ Unit)) (fun _ => leafCount) (inl (var .refl .top))
    (hG.size.of_le fun _ => by rw [leafCount_list]; omega) .top).of_enc fun i => ?_
  conv_lhs => rw [← List.attach_map_subtype_val (C i).gates]
  simp only [enc_eq_list, QuantumCircuit.trimSteps, List.map_map]
  refine congrArg BinaryTree.list
    (List.map_congr_left fun g _ => congrArg (BinaryTree.cons .nil) (.trans ?_ (enc_numbered _)))
  simp only [Function.comp, numbered, List.map_ofFn]
  refine congrArg (fun u => enc (_, List.ofFn u)) (funext fun j => ?_)
  change _ = (C i).renumber (g.1.qubit j)
  simp only [Function.comp, QuantumCircuit.renumber]
  split_ifs with e
  · rfl
  · rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map, List.getElem_range,
      List.zipIdx_eq_zip_range', List.lookup_zip (QuantumCircuit.mem_used g.2 j e)]
    simp [List.idxOf_lt_length_of_mem (QuantumCircuit.mem_used g.2 j e)]

theorem qcirc_trim : Lng Γ V N (fun _ => ⊤) fun i => (C i).trim :=
  h.once fun h => h.qcirc_dims lg fun _ => trim h.weaken lg.weaken

end QL.Lng

end

/-! ## Copies of a long circuit are put in the place of the calls -/

namespace QL

open Crypto Common

variable {Γ : Ctx} {V : Γ.ι → List BinaryTree} {N a o a' o' : Γ.ι → ℕ} {α β ι κ ρ σ : Γ.ι → Type} [∀ i, Enc (α i)]
  [∀ i, Enc (β i)] [∀ i, Enc (ι i)] [∀ i, Enc (κ i)] [∀ i, Enc (ρ i)] [∀ i, Enc (σ i)] {P : ∀ i, β i → Prop}
  {l : ∀ i, List (α i)}

theorem Poly.allExt {f : ∀ i, α i → σ i} (h : Poly (Γ.all α) fun p => f p.1 p.2.1) :
    Poly ((Γ.ext β P).all fun p => α p.1) fun p => f p.1.1 p.2.1 := h.feed Ctx.Le.refl.ext.ext .var fun _ => trivial

theorem Poly.gateMap {g : ∀ i, HGate (ι i) (ρ i)} {e : ∀ i, ι i → κ i} {f : ∀ i, ρ i → σ i} (hg : Poly Γ g)
    (he : Poly (Γ.all ι) fun p => e p.1 p.2.1) (hf : Poly (Γ.all ρ) fun p => f p.1 p.2.1) :
    Poly Γ fun i => (g i).map (e i) (f i) :=
  hg.hgate_map (he.feed Ctx.Le.refl.ext var fun _ => trivial) (hf.feed Ctx.Le.refl.ext var fun _ => trivial)

theorem split {x : ∀ i, α i ⊕ β i} {f : ∀ i, α i → σ i} {g : ∀ i, β i → σ i} (h : Poly Γ x)
    (hf : Lng (Γ.ext α fun i a => x i = .inl a) (fun p => V p.1) (fun p => N p.1) (fun _ => ⊤) fun p => f p.1 p.2.1)
    (hg : Lng (Γ.ext β fun i b => x i = .inr b) (fun p => V p.1) (fun p => N p.1) (fun _ => ⊤) fun p => g p.1 p.2.1) :
    Lng Γ V N (fun _ => ⊤) fun i => (x i).elim (f i) (g i) :=
  Big.sumSplit (F := fun i x => .charge (N i) (x.elim (f i) (g i))) h hf hg

public theorem Beads.on {l : ∀ i, List (HGate (ι i) (ρ i))} {e : ∀ i, ι i → κ i} {f : ∀ i, ρ i → σ i}
    (h : Beads Γ V N (fun _ => ⊤) l) (he : Poly (Γ.all ι) fun p => e p.1 p.2.1)
    (hf : Poly (Γ.all ρ) fun p => f p.1 p.2.1) :
    Beads Γ V N (fun _ => ⊤) fun i => (l i).map (HGate.map (e i) (f i)) :=
  h.map (Poly.var.gateMap he.allExt hf.allExt)

/-- The gates of the unit are a long list of short members, and its wires and registers are counted within `N`. -/
public structure LongUnit (Γ : Ctx) (V : Γ.ι → List BinaryTree) (N : Γ.ι → ℕ) {a o : Γ.ι → ℕ}
    (U : ∀ i, HUnit (a i) (o i)) :
    Prop where
  gates : Beads Γ V N (fun _ => ⊤) fun i => (U i).gates.unroll
  w : Poly Γ fun i => (U i).w
  r : Poly Γ fun i => (U i).r
  le : Fit Γ (fun i => N i) fun i => (U i).w + (U i).r

namespace LongUnit

variable {U : ∀ i, HUnit (a i) (o i)} (h : LongUnit Γ V N U)

theorem gate {g : ∀ i, Gate (ι i)} (hg : Poly Γ g) :
    Beads Γ V N (fun _ => ⊤) fun i => ((U i).piece (.gate (g i) : HGate _ (ρ i))).unroll :=
  have moved := (HGate.poly_gate (ρ := fun i => ρ i × Fin (U i).r) hg).gateMap
    (e := fun i => (.inl : _ → ι i ⊕ ρ i × (U i).Hid)) (f := fun _ j => j) Poly.var.inl .var
  (Beads.of_poly (moved.cons .nil)).congr fun _ => HCirc.unroll_of.symm

include h

local_rules [weaken] LongUnit

theorem wires : Beads Γ V N (fun _ => ⊤) fun i => List.finRange ((U i).w + (U i).r) :=
  .finRange (h.w.nat_add h.r) h.le .top

theorem regs : Beads Γ V N (fun _ => ⊤) fun i => List.finRange (U i).r :=
  .finRange h.r (h.le.of_le fun _ => Nat.le_add_left ..) .top

theorem tests : Beads Γ V N (fun _ => ⊤) fun i => (U i).tests :=
  (h.regs.flatMap (by poly)).append ((h.wires.flatMap (by poly)).cons (by poly))

theorem call {b : Γ.ι → Bool} {ins outs : ∀ i, List (ι i)} {r : ∀ i, ρ i} (hb : Poly Γ b) (hi : Poly Γ ins)
    (ho : Poly Γ outs) (hr : Poly Γ r) :
    Beads Γ V N (fun _ => ⊤) fun i => ((U i).piece (.call (b i) (ins i) (outs i) (r i))).unroll := by
  have d : Poly Γ fun i => (.inr (r i, .inr 0) : ι i ⊕ ρ i × (U i).Hid) := (hr.mk Poly.fin_zero.inr).inr
  have L {l : ∀ i, List (ι i)} (h : Poly Γ l) : Poly Γ fun i => (l i).map (.inl : _ → ι i ⊕ ρ i × (U i).Hid) :=
    h.list_map Poly.var.inl
  refine (((h.gates.reverse.flatMap (f := fun _ => HGate.inv) Poly.var.hgate_inv).cond hb h.gates).on
    (e := fun i => (U i).place (ins i) (outs i) (r i))
    (f := fun i j => (r i, j)) (Poly.var.sum_elim (.list_getD (L hi).weaken⁺ Poly.var.fin_val d.weaken⁺)
      (Poly.var.sum_elim (.list_getD (L ho).weaken⁺ Poly.var.fin_val d.weaken⁺)
      (hr.weaken.weaken.weaken.mk Poly.var.fin_castAdd.inl).inr)) (hr.weaken.mk .var)).congr fun i => ?_
  cases b i <;> simp only [HUnit.piece, HCirc.unroll_on, HCirc.unroll_adj, Bool.cond_true, Bool.cond_false]

theorem zero {r : ∀ i, ρ i} {t : ∀ i, ι i} (hr : Poly Γ r) (ht : Poly Γ t) :
    Beads Γ V N (fun _ => ⊤) fun i => ((U i).piece (.zero (r i) (t i))).unroll :=
  have on {l : ∀ i, List (HGate (U i).Hid (Fin (U i).r))} (h : Beads Γ V N (fun _ => ⊤) l) := h.on
    (e := fun i k => (.inr (r i, k) : ι i ⊕ ρ i × (U i).Hid)) (f := fun i j => (r i, j)) (hr.weaken.mk .var).inr
      (hr.weaken.mk .var)
  ((on h.tests).append ((on h.tests.reverse).cons
    (HGate.poly_ccx ((hr.mk (Poly.fin_last (h.w.nat_add h.r)).inr).inr.cons .nil) ht.inl))).congr fun _ =>
      HCirc.unroll_of.symm

theorem swap {c : ∀ i, ι i} {r r' : ∀ i, ρ i} (hc : Poly Γ c) (hr : Poly Γ r) (hr' : Poly Γ r') :
    Beads Γ V N (fun _ => ⊤) fun i => ((U i).piece (.swap (c i) (r i) (r' i))).unroll :=
  ((h.wires.flatMap (by poly)).append (h.regs.map (by poly))).congr fun _ => HCirc.unroll_of.symm

public theorem piece {g : ∀ i, HGate (ι i) (ρ i)}
    {k : ∀ i, HGate (ι i ⊕ ρ i × (U i).Hid) (ρ i × Fin (U i).r) → List (β i)}
    (hg : Poly Γ g)
    (hk : Poly (Γ.all fun i => HGate (ι i ⊕ ρ i × (U i).Hid) (ρ i × Fin (U i).r)) fun p => k p.1 p.2.1) :
    Lng Γ V N (fun _ => ⊤) fun i => ((U i).piece (g i)).unroll.flatMap (k i) := by
  let F i (g : HGate (ι i) (ρ i)) := ((U i).piece g).unroll.flatMap (k i)
  let F₃ i := Sum.elim (fun x : ρ i × ι i => F i (.zero x.1 x.2)) fun x : ι i × ρ i × ρ i => F i (.swap x.1 x.2.1 x.2.2)
  let F₂ i := Sum.elim (fun x : Bool × List (ι i) × List (ι i) × ρ i => F i (.call x.1 x.2.1 x.2.2.1 x.2.2.2)) (F₃ i)
  refine Lng.congr (a := fun i => (g i).view.elim (fun x => F i (.gate x)) (F₂ i)) ?_ fun i => by cases g i <;> rfl
  refine split hg.hgate_view ?_ (split .var ?_ (split .var ?_ ?_))
  · exact ((gate .var).flatMap (hk.feed (f := k) Ctx.Le.refl.ext.ext .var fun _ => trivial)).lng
  · exact ((h.weaken.weaken.call Poly.var.fst Poly.var.snd.fst Poly.var.snd.snd.fst Poly.var.snd.snd.snd).flatMap
      (hk.feed (f := k) Ctx.Le.refl.ext⁺ .var fun _ => trivial)).lng
  · exact ((h.weaken.weaken.weaken.zero Poly.var.fst Poly.var.snd).flatMap
      (hk.feed (f := k) Ctx.Le.refl.ext⁺ .var fun _ => trivial)).lng
  · exact ((h.weaken.weaken.weaken.swap Poly.var.fst Poly.var.snd.fst Poly.var.snd.snd).flatMap
      (hk.feed (f := k) Ctx.Le.refl.ext⁺ .var fun _ => trivial)).lng

end LongUnit

variable {G : Type} [Gates G] [Spelling G] {C : Γ.ι → Common.QuantumCircuit G} {T : ∀ i, HUnit (a' i) (o' i)}

/-- A gate of a copy of `U`, as steps of the circuit that has copies of `U` in the place of the calls of `T`. -/
public abbrev HUnit.placing (G : Type) [Gates G] [Spelling G] {a o a' o' : ℕ} (U : HUnit a o) (T : HUnit a' o')
    (g : HGate ((Fin a' ⊕ Fin o' ⊕ Fin T.w) ⊕ Fin T.r × U.Hid) (Fin T.r × Fin U.r)) :
    List (Placed (a' + o' + (T.fill U).w) G ⊕ Fin (a' + o' + (T.fill U).w)) :=
  (((g.map U.wire' finProdFinEquiv).map (Hole.wires _ _ _) id).placed G).map .inl

theorem steps_fill {a' o' : ℕ} (T : HUnit a' o') (C : Common.QuantumCircuit G) :
    ((T.fill C.unit).placed G).map (.inl : _ → _ ⊕ Fin (a' + o' + (T.fill C.unit).w)) =
    T.gates.flatMap fun b =>
      (List.replicate (bif b.2.isEmpty then 0 else b.1)
        (b.2.flatMap fun g => (C.unit.piece g).unroll.flatMap (C.unit.placing G T))).flatten := by
  have rep {α β : Type} (k) (l : List α) (f : α → List β) :
      (List.replicate k l).flatten.flatMap f =
        (List.replicate (bif l.isEmpty then 0 else k) (l.flatMap f)).flatten := by
    cases l
    exacts [by simp, (Hole.flatten_replicate_flatMap ..).symm]
  simp only [HUnit.placed, HUnit.fill, HCirc.unroll_on, HCirc.unroll_fill, List.flatMap_map, List.flatMap_assoc,
    List.map_flatMap]
  exact List.flatMap_assoc.trans (List.flatMap_congr fun _ _ => rep ..)

public theorem Lng.flatMap_short {f : ∀ i, α i → List (β i)} (hl : Poly Γ l)
    (hf : Lng (Γ.ext α fun i x => x ∈ l i) (fun p => V p.1) (fun p => N p.1) (fun _ => ⊤) fun p => f p.1 p.2.1) :
    Lng Γ V N (fun _ => ⊤) fun i => (l i).flatMap (f i) :=
  .flatMap (fun i _ => N i) (.small hl) (.unhide (V := V) (M := fun _ => ⊤) (c := fun i _ => N i) (f := f) (.mem hl) hf)
    ((Fit.refl.mul (.length hl)).of_le fun _ => by simp) .top

variable [Enc G] [Spelling.Polys G]

public theorem LongUnit.poly_placing {U : ∀ i, HUnit (a i) (o i)} (h : LongUnit Γ V N U) (ha : Poly Γ a')
    (ho : Poly Γ o') (hw : Poly Γ fun i => (T i).w) :
    Poly (Γ.all fun i => HGate ((Fin (a' i) ⊕ Fin (o' i) ⊕ Fin (T i).w) ⊕ Fin (T i).r × (U i).Hid)
      (Fin (T i).r × Fin (U i).r)) fun p => (U p.1).placing G (T p.1) p.2.1 := by
  have n := h.w.nat_add h.r
  have wire {Δ : Ctx} {φ : Δ.ι → Γ.ι} (hφ : Δ.Le _ φ) {k : ∀ j, Fin (T (φ j)).w ⊕ Fin (T (φ j)).r × (U (φ j)).Hid}
      (hk : Poly Δ k) : Poly Δ fun j => (U (φ j)).wire (k j) :=
    .fin_sumEquiv (hw.le hφ) (hk.sum_map .var (.fin_prodEquiv ((n.nat_add n.nat_succ).le hφ).weaken
      (Poly.var.fst.mk (.fin_sumEquiv (n.le hφ).weaken Poly.var.snd))))
  have L := Ctx.Le.refl (Γ := Γ)
  exact (((Poly.var.gateMap (Poly.var.sum_elim (Poly.var.sum_map .var (Poly.var.sum_map .var
    (wire L.ext⁺ Poly.var.inl))) (wire L.ext⁺ Poly.var.inr).inr.inr)
    (.fin_prodEquiv h.r.weaken⁺ .var)).gateMap (f := fun _ => id)
    (.hole_wires ha.weaken⁺ ho.weaken⁺ .var) .var).hgate_placed).list_map Poly.var.inl

public theorem Beads.unit_gates (h : Beads Γ V N (fun _ => ⊤) fun i => (C i).gates)
    (ha : Poly Γ fun i => (C i).inputQubits) (ho : Poly Γ fun i => (C i).outputQubits) :
    Beads Γ V N (fun _ => ⊤) fun i => (C i).unit.gates.unroll :=
  ((h.flatMap (f := fun _ => Placed.hgates) Poly.var.placed_hgates).on (f := fun _ => id)
    (.hole_wires_symm ha.weaken ho.weaken .var) .var).congr fun _ =>
      ((HCirc.unroll_on ..).trans (congrArg _ HCirc.unroll_of)).symm

variable [Gates.Bounded G]

/-- A short object is computed once; the bound for its size is kept. -/
public theorem Lng.held {M : Γ.ι → ℕ∞} {x : ∀ i, α i} {y : ∀ i, β i} (hx : Poly Γ x)
    (hy : Poly (Γ.ext α fun i v => v = x i) (fun p => x p.1) →
      Lng (Γ.ext α fun i v => v = x i) (fun p => V p.1) (fun p => N p.1) (fun p => M p.1) fun p => y p.1) :
    Lng Γ V N M y :=
  ((hy ((Poly.var.congr fun p => p.2.2).resize hx.leafCount.weaken)).le
    (Ctx.Le.refl.cut (P := fun i v => v = x i) hx fun _ => rfl) :)

private theorem Lng.fill_held {N' : Γ.ι → ℕ} (hE : Poly Γ T) (h : Lng Γ V N (fun _ => ⊤) C)
    (lg : PBd Γ fun i => (N i).log2) (hN : Fit Γ (fun i => N' i) fun i => ((T i).gates.unroll.length + 1) * (N i + 1))
    (lg' : PBd Γ fun i => (N' i).log2) :
    Lng Γ V N' (fun _ => ⊤) fun i =>
      (⟨a' i, o' i, ((T i).fill (C i).unit).w, (((T i).fill (C i).unit).placed G).map .inl⟩ : Common.QuantumCircuit
        G) := by
  have up : Fit Γ (fun i => N' i) N :=
    hN.of_le fun _ => (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  have fit : Fit Γ (fun i => N i) fun i => (C i).otherQubits := h.fit_qcirc.of_le fun i => by
    rw [Common.QuantumCircuit.size]
    omega
  have gates : Beads Γ V N (fun _ => ⊤) fun i => (C i).gates := h.qcirc_gates lg
  refine (h.monoT up).qcirc_dims lg' fun P ha ho hw => ?_
  have U : LongUnit _ _ _ fun p : (Γ.ext _ P).ι => (C p.1).unit :=
    ⟨gates.weaken.unit_gates ha ho, hw, .const 0, fit.weaken⟩
  have a := hE.hunit_a.toPoly.weaken (P := P)
  have o := hE.hunit_o.toPoly.weaken (P := P)
  have w := (HUnit.polyU_w hE).toPoly.weaken (P := P)
  have r := (HUnit.polyU_r hE).toPoly.weaken (P := P)
  have n := U.w.nat_add U.r
  have le := (Fit.of_bd (hE.hunit_a.bd.add hE.hunit_o.bd).weaken).add ((Fit.of_bd (HUnit.polyU_w hE).bd.weaken).add
    ((U.le.add U.le.succ).mul (HUnit.polyU_r hE).bd.weaken))
  have placing := U.poly_placing (G := G) (T := fun p : (Γ.ext _ P).ι => T p.1) a o w
  refine qcirc_mk a o (w.nat_add (r.nat_mul (n.nat_add n.nat_succ))) (le.trans up.weaken)
    ((Lng.flatMap_short hE.hunit_gates.weaken ?_).congr fun p => (steps_fill (T p.1) (C p.1)).symm)
  have X := Lng.flatMap_short (Γ := (Γ.ext _ P).ext _ fun p b => b ∈ (T p.1).gates) (V := fun p => V p.1.1)
    (N := fun p => N p.1.1)
    (f := fun p g => ((C p.1.1).unit.piece g).unroll.flatMap ((C p.1.1).unit.placing G (T p.1.1))) Poly.var.snd
    (U.weaken.weaken.piece .var (placing.feed (f := fun p : (Γ.ext _ P).ι => (C p.1).unit.placing G (T p.1))
      Ctx.Le.refl.ext.ext.ext .var fun _ => trivial))
  obtain ⟨K, hK, size⟩ := X.size.exists_nat
  refine (Lng.replicate (Poly.var.snd.list_isEmpty.cond_bool (.const 0) (by exact Poly.var.weakenSub.fst))
    (X.monoT up.weaken.weaken)
    ((hN.weaken.weaken.mul hK).of_le fun p => ?_) .top).flatten
  have : (bif p.2.1.2.isEmpty then 0 else p.2.1.1) ≤ (T p.1.1).gates.unroll.length := by
    refine le_trans ?_ (List.sublist_flatten_of_mem
      (List.mem_map_of_mem (f := fun b : ℕ × List _ => (List.replicate b.1 b.2).flatten) p.2.2)).length_le
    cases p.2.1.2 <;> simp [Nat.mul_succ]
  exact (Nat.mul_le_mul (this.trans (Nat.le_succ _)) (size p)).trans_eq (mul_left_comm ..)

/-- The blocks of the unit are short; the circuit is long, and so are the numbers of repetitions. -/
public theorem Lng.hunit_fill {N' : Γ.ι → ℕ} (hE : Poly Γ T) (h : Lng Γ V N (fun _ => ⊤) C)
    (lg : PBd Γ fun i => (N i).log2) (hN : Fit Γ (fun i => N' i) fun i => ((T i).gates.unroll.length + 1) * (N i + 1))
    (lg' : PBd Γ fun i => (N' i).log2) :
    Lng Γ V N' (fun _ => ⊤) fun i =>
      (⟨a' i, o' i, ((T i).fill (C i).unit).w, (((T i).fill (C i).unit).placed G).map .inl⟩ : Common.QuantumCircuit
        G) :=
  .held hE fun hE => fill_held hE h.weaken lg.weaken hN.weaken lg'.weaken

/-- The unit is short, the circuit is long. -/
public theorem Lng.hunit_circuit (hT : Poly Γ T) (hc : PBd Γ fun i => (T i).cost) (h : Lng Γ V N (fun _ => ⊤) C)
    (lg : PBd Γ fun i => (N i).log2) : Lng Γ V N (fun _ => ⊤) fun i => (T i).circuit (C i) :=
  have gates : PBd Γ fun i => (T i).expand.gates.unroll.length := ((PBd.const 3).mul hc).of_le fun _ =>
    HCirc.length_unroll_le.trans ((Nat.le_add_left ..).trans HUnit.cost_expand_le)
  h.once fun h => h.hunit_fill hT.hunit_expand lg (.scale (gates.add (.const 1))) lg

end QL

/-! ## Long inputs on the trusted machine -/

public section

namespace QL

open Crypto Common Tape

variable {ι : Type} {α δ : ι → Type} [∀ i, Enc (α i)] [∀ i, Enc (δ i)]

/-- The input `x i` is long; its part `y i` and the logarithm of its length are short. -/
abbrev Ctx.near (x : ∀ i, α i) (y : ∀ i, δ i) : Ctx := Tape.bare fun i => leafCount (y i) + (leafCount (x i)).log2

/-- `f i` is computed from `x i` in time `|x i| · poly (|y i|, log |x i|)`. -/
abbrev NearLng (x : ∀ i, α i) (y : ∀ i, δ i) {β : ι → Type} [∀ i, Enc (β i)] (f : ∀ i, β i) : Prop :=
  Lng (.near x y) (fun i => [enc (x i)]) (fun i => leafCount (x i)) (fun _ => ⊤) f

/-- The string of a circuit has quasi-linear length in the number of qubits, gates and measurements. -/
theorem Common.QuantumCircuit.leafCount_le_of_gates {G : Type} [Gates G] [Enc G] {c : ℕ} (hc : 3 ≤ c)
    (C : QuantumCircuit G) (hG : ∀ g : G, Gates.arity g ≤ C.size → 4 * Gates.arity g + leafCount g + 2 ≤ 2 * c) :
    leafCount C ≤ c * (C.size + 1) * (C.size.log2 + 2) := by
  have fin (q : Fin (C.inputQubits + C.outputQubits + C.otherQubits)) : leafCount q ≤ 2 * (C.size.log2 + 1) + 1 :=
    leafCount_nat_le_of_lt ((q.2.trans_le (Nat.le_add_right ..)).trans Nat.lt_log2_self)
  have step (s : Placed (C.inputQubits + C.outputQubits + C.otherQubits) G ⊕
      Fin (C.inputQubits + C.outputQubits + C.otherQubits)) : leafCount s ≤ c * (C.size.log2 + 2) := by
    rcases s with ⟨g, q, distinct⟩ | q
    · have qubits := leafCount_le_mul (u := List.ofFn q) fun s _ => fin s
      have short := hG g (le_trans (by simpa using Fintype.card_le_of_injective _ distinct) (Nat.le_add_right ..))
      have arity_le : 2 * Gates.arity g * C.size.log2 ≤ c * C.size.log2 := Nat.mul_le_mul_right _ (by omega)
      rw [List.length_ofFn] at qubits
      change 1 + (leafCount g + leafCount (List.ofFn q)) ≤ _
      linarith [Nat.zero_le (Gates.arity g)]
    · have : 3 * (C.size.log2 + 2) ≤ c * (C.size.log2 + 2) := Nat.mul_le_mul_right _ hc
      have := fin q
      change 2 + leafCount q ≤ _
      omega
  have steps := leafCount_le_mul (u := C.steps) fun s _ => step s
  have long : 6 ≤ c * (C.size.log2 + 2) := Nat.mul_le_mul hc (Nat.le_add_left 2 _)
  change leafCount (unary C.inputQubits) +
    (leafCount (unary C.outputQubits) + (leafCount (unary C.otherQubits) +
    leafCount C.steps)) ≤ _
  rw [leafCount_unary, leafCount_unary, leafCount_unary, mul_right_comm]
  generalize c * (C.size.log2 + 2) = m at *
  rw [size]
  nlinarith [Nat.mul_le_mul_right (C.inputQubits + C.outputQubits + C.otherQubits) long]

theorem Common.QuantumCircuit.exists_leafCount_le {G : Type} [Gates G] [Enc G] [Gates.Bounded G] :
    ∃ c, PBd.Constant c ∧
    ∀ C : QuantumCircuit G, leafCount C ≤ c * (C.size + 1) * (C.size.log2 + 2) :=
  have ⟨k, hk, gate⟩ := Gates.Bounded.exists_bound (G := G)
  ⟨3 * k + 3, ((PBd.const 3).mul hk).add (.const 3),
    fun C => C.leafCount_le_of_gates (by omega) fun g _ => by have := gate g; omega⟩

namespace NearLng

variable {x : ∀ i, α i} {y : ∀ i, δ i} {β : ι → Type} [∀ i, Enc (β i)] {f : ∀ i, β i}

theorem self : NearLng x y x := .var .refl .top

theorem lg : PBd (.near x y) fun i => (leafCount (x i)).log2 := PBd.sz.of_le fun _ => Nat.le_add_left ..

/-- The short part is handed to the small machine. -/
theorem load (hy : NearLng x y y)
    (h : ∀ P, ((Ctx.near x y).ext δ P).Le (.given y) (·.1) →
      Lng ((Ctx.near x y).ext δ P) (fun p => [enc (x p.1)]) (fun p => leafCount (x p.1)) (fun _ => ⊤) fun p => f p.1) :
      NearLng x y f :=
  Lng.given hy (PBd.sz.of_le fun _ => Nat.le_add_right ..) fun v => h _ v.le_given

/-- A polynomial-time function of the short part. -/
theorem poly (hy : NearLng x y y) (h : Poly (.given y) f) : NearLng x y f := hy.load fun _ le => .small (h.le le)

/-- A number that is computed from a short part `f` of the input is written in unary. -/
theorem unary_of {n : ι → ℕ} (hf : NearLng x y f) (short : ∀ i, leafCount (f i) ≤ leafCount (y i))
    (hn : Poly (.given f) f → Poly (.given f) n) (le : ∀ i, n i ≤ leafCount (y i)) :
    NearLng x y fun i => unary (n i) :=
  have size : PBd (.near x y) fun i => leafCount (y i) := PBd.sz.of_le fun _ => Nat.le_add_right ..
  Lng.given hf (size.of_le short) fun part =>
    .small (.unary (.of_bd ((hn .given).le part.le_given) (size.of_le le).weaken))

section
variable {a o : ι → ℕ} {G : Type} [Gates G] [Enc G] [Gates.Bounded G] {V : ι → Common.QuantumCircuit G}

theorem trim (h : NearLng x y V) : NearLng x y fun i => (V i).trim := h.qcirc_trim lg

theorem resize (hy : NearLng x y y) (ha : PolyU (.given y) a) (ho : PolyU (.given y) o) (h : NearLng x y V) :
    NearLng x y fun i => (V i).resize (a i) (o i) :=
  hy.load fun _ le => h.weaken.qcirc_resize lg.weaken (ha.toPoly.le le) (ho.toPoly.le le)
    (.of_bd ((ha.bd.add ho.bd).le le))

variable [Spelling G] [Spelling.Polys G]
  {T : ∀ i, HUnit (a i) (o i)} (hy : NearLng x y y) (hT : Poly (.given y) T)
  (hc : PBd (.given y) fun i => (T i).cost) (h : NearLng x y V)
include hy hT hc h

/-- The copies of the long circuit are put in the place of the calls. -/
theorem hunit_circuit : NearLng x y fun i => (T i).circuit (V i) :=
  hy.load fun _ le => h.weaken.hunit_circuit (hT.le le) (hc.le le) lg.weaken

theorem hunit_circuit_trim : NearLng x y fun i => (T i).circuit (V i).trim := hy.hunit_circuit hT hc h.trim

theorem hunit_circuit_resize {a' o' : ι → ℕ} (ha : PolyU (.given y) a') (ho : PolyU (.given y) o') :
    NearLng x y fun i => (T i).circuit ((V i).resize (a' i) (o' i)).trim :=
  hy.hunit_circuit_trim hT hc (hy.resize ha ho h)

end

/-- Time and memory `(|x| + 1) (|y| + log |x| + 2)^C`. -/
theorem exists_dtime [∀ i, Enc.Injective (β i)] (h : NearLng x y f) : ∃ᵈ (s : Tape.Source) (C : ℕ), ∀ i,
    DeterministicTime s.det (x i) ((bitSize (x i) + 1) * (leafCount (y i) + (bitSize (x i)).log2 + 2) ^ C : ℕ)
      (· = f i) := by
  obtain ⟨s, C, H⟩ := Lng.exists_dtime_fit .refl h
  refine ⟨s, C, fun i => ?_⟩
  have len : leafCount (x i) ≤ bitSize (x i) := leafCount_le_length_bitsOf _
  have le : (leafCount (x i) + 1) * (leafCount (y i) + (leafCount (x i)).log2 + 2) ^ C ≤
      (bitSize (x i) + 1) * (leafCount (y i) + (bitSize (x i)).log2 + 2) ^ C := by gcongr
  exact (H i).mono (Nat.cast_le.2 le) (Nat.cast_le.2 le) fun _ e => e

end NearLng

end QL
