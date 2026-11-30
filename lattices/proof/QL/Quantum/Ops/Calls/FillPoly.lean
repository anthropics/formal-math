/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.Ops.Calls.Fill
import QL.Comb.List.Blocks
import QL.Poly.Tactic.Reuse.Keep
public import Crypto.Util.List

/-! # The templates with copies of a unit are computed in polynomial time -/

public section

namespace QL

variable {ι ρ : Type} {a' o' : ℕ}

/-! ## The mass of the template with the copies -/

section
variable (T : HUnit a' o')

/-- A bound for the mass of a copy of `T` or of its inverse, of a test for zero and of an exchange. -/
@[expose] def HUnit.bulk : ℕ := 7 * T.gates.mass + 1032 * (1 + T.w + T.r)

private abbrev HGate.mass (g : HGate ι ρ) : ℕ := leafCount (g.map (fun _ => ()) fun _ => ())

private theorem HGate.mass_pos (g : HGate ι ρ) : 0 < g.mass := BinaryTree.size_pos _

private theorem HCirc.mass_eq (C : HCirc ι ρ) :
    C.mass = (C.map fun b => leafCount b.1 + ((b.2.map HGate.mass).sum + 1)).sum + 1 := by
  rw [mass, HCirc.on, leafCount_list, List.map_map]
  refine congrArg (·.sum + 1) (List.map_congr_left fun b _ => ?_)
  rw [← show (b.2.map _).map leafCount = b.2.map HGate.mass from List.map_map, ← leafCount_list]
  rfl

private theorem HGate.mass_inv_le (g : HGate ι ρ) : (g.inv.map HGate.mass).sum ≤ 7 * g.mass := by
  rcases g with (_ | _ | _ | ⟨_, _ | _, _⟩ | _) | ⟨_ | _, _⟩ | _ | _ <;>
    simp [HGate.inv, Gate.inv, HGate.mass, HGate.map, Gate.map, leafCount, enc, BinaryTree.bit] <;> omega

private theorem HCirc.mass_adj_le (C : HCirc ι ρ) : C.adj.mass ≤ 7 * C.mass := by
  rw [mass_eq, mass_eq, adj, List.map_map, List.map_reverse, List.sum_reverse, mul_add, ← List.sum_map_mul_left]
  refine add_le_add (List.sum_le_sum fun b _ => ?_) (by omega)
  have := sum_inv_le HGate.mass_inv_le b.2
  simp only [Function.comp_apply]
  omega

private theorem HUnit.mass_tests : ∀ g ∈ T.tests, g.mass ≤ 128 := by
  simp only [tests, List.forall_mem_append, List.forall_mem_cons, List.forall_mem_flatMap]
  refine ⟨fun _ _ => ⟨?_, ?_, nofun⟩, ?_, fun _ _ => ⟨?_, ?_, nofun⟩⟩ <;> simp
    [HGate.mass, HGate.map, Gate.map, leafCount, enc]

private theorem HUnit.mass_piece_le (g : HGate ι ρ) : (T.piece g).mass ≤ g.mass * T.bulk := by
  have one : leafCount (1 : ℕ) ≤ 3 := by decide
  have alone {g' : HGate (ι ⊕ ρ × T.Hid) (ρ × Fin T.r)} (e : g'.mass = g.mass) :
      (HCirc.of [g']).mass ≤ g.mass * T.bulk := by
    have pos := g.mass_pos
    have : g.mass * 8 ≤ g.mass * T.bulk := Nat.mul_le_mul_left _ (by unfold bulk; omega)
    simp only [HCirc.mass_eq, HCirc.of, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, e]
    omega
  have copy {D : HCirc (ι ⊕ ρ × T.Hid) (ρ × Fin T.r)} (le : D.mass ≤ T.bulk) : D.mass ≤ g.mass * T.bulk :=
    le.trans (Nat.le_mul_of_pos_left _ g.mass_pos)
  have light {l : List (HGate (ι ⊕ ρ × T.Hid) (ρ × Fin T.r))} (len : (HCirc.of l).unroll.length ≤ 8 * (1 + T.w + T.r))
      (le : ∀ g' ∈ l, g'.mass ≤ 128) : (HCirc.of l).mass ≤ T.bulk := by
    have sum := List.sum_le_length_nsmul (l.map HGate.mass) 128 (List.forall_mem_map.2 le)
    rw [HCirc.unroll_of] at len
    simp only [HCirc.mass_eq, HCirc.of, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, bulk,
      List.length_map, smul_eq_mul] at sum ⊢
    omega
  have call {b ins outs r} : ((bif b then T.gates.adj else T.gates).on (T.place (ι := ι) (ρ := ρ) ins outs r)
      (r, ·)).mass ≤ T.bulk := by
    have := T.gates.mass_adj_le
    cases b <;> simp only [HCirc.mass_on, bulk, Bool.cond_true, Bool.cond_false] <;> omega
  have tests {r : ρ} (g') (hg : g' ∈ T.tests) :
      (g'.map (fun k => (.inr (r, k) : ι ⊕ ρ × T.Hid)) (r, ·)).mass ≤ 128 := by
    simpa only [HGate.mass, HGate.map_map] using T.mass_tests g' hg
  rcases g with g | ⟨b, ins, outs, r⟩ | ⟨r, t⟩ | ⟨t, r, r'⟩
  · exact alone (by cases g <;> simp [HGate.mass, HGate.map, Gate.map, Function.comp_def])
  · exact copy call
  · refine copy (light (length_piece_of_flag (g := .zero r t) rfl) ?_)
    simp only [List.forall_mem_append, List.forall_mem_cons, List.forall_mem_map, List.mem_reverse]
    exact ⟨tests, by simp [HGate.mass, HGate.map, Gate.map, leafCount, enc], tests⟩
  · refine copy (light (length_piece_of_flag (g := .swap t r r') rfl) ?_)
    simp only [List.forall_mem_append, List.forall_mem_cons, List.forall_mem_map, List.forall_mem_flatMap]
    refine ⟨fun _ _ => ⟨?_, ?_, ?_, nofun⟩, fun _ _ => ?_⟩ <;> simp
      [HGate.mass, HGate.map, Gate.map, leafCount, enc]

private theorem HCirc.mass_flatMap_le {α : Type} (l : List α) (f : α → HCirc ι ρ) :
    HCirc.mass (l.flatMap f) ≤ (l.map fun x => (f x).mass).sum + 1 := by
  induction l with
  | nil => simp [mass_eq]
  | cons x l ih =>
    simp only [mass_eq, List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons] at ih ⊢
    omega

private theorem HCirc.mass_unroll_le (C : HCirc ι ρ) : (C.unroll.map HGate.mass).sum ≤ C.unroll.length * C.mass := by
  rw [← List.length_map (f := HGate.mass)]
  refine List.sum_le_length_nsmul _ _ (List.forall_mem_map.2 (All.unroll fun b hb g hg => ?_))
  have gate := List.le_sum_of_mem (List.mem_map_of_mem (f := HGate.mass) hg)
  have block := List.le_sum_of_mem
    (List.mem_map_of_mem (f := fun b : ℕ × List (HGate ι ρ) => leafCount b.1 + ((b.2.map HGate.mass).sum + 1)) hb)
  rw [mass_eq]
  omega

/-- The mass of the template with the copies is linear in the mass of the template. -/
theorem HCirc.mass_fill_le (C : HCirc ι ρ) {m : ℕ}
    (le : ∀ b ∈ C, b.1 ≠ 1 → ∀ g ∈ b.2, (T.piece g).unroll.length ≤ m) :
    (C.fill T).mass ≤ C.mass * ((m + 1) * T.bulk) := by
  have bulk : 8 ≤ T.bulk := by unfold HUnit.bulk; omega
  have factor : T.bulk ≤ (m + 1) * T.bulk := Nat.le_mul_of_pos_left _ m.succ_pos
  have pieces (l : List (HGate ι ρ)) {f : HGate ι ρ → ℕ} (h : ∀ g ∈ l, f g ≤ g.mass * ((m + 1) * T.bulk)) :
      (l.map f).sum ≤ (l.map HGate.mass).sum * ((m + 1) * T.bulk) := by
    rw [← List.sum_map_mul_right]
    exact List.sum_le_sum h
  refine (mass_flatMap_le ..).trans ?_
  rw [mass_eq C, add_mul, ← List.sum_map_mul_right]
  refine add_le_add (List.sum_le_sum fun b hb => ?_) (by omega)
  have count : leafCount b.1 ≤ leafCount b.1 * ((m + 1) * T.bulk) := Nat.le_mul_of_pos_right _ (by omega)
  rw [add_mul (leafCount b.1), add_one_mul (b.2.map HGate.mass).sum]
  split
  · have := pieces b.2 fun g _ => (T.mass_piece_le g).trans (Nat.mul_le_mul_left _ factor)
    have := mass_flatMap_le b.2 T.piece
    omega
  · have := pieces b.2 fun g hg => (mass_unroll_le _).trans ((Nat.mul_le_mul ((le b hb ‹_› g hg).trans m.le_succ)
      (T.mass_piece_le g)).trans_eq (mul_left_comm ..))
    simp only [mass_eq, rep, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, unroll_flatMap,
      Crypto.sum_map_flatMap]
    omega

end

/-! ## The programs -/

namespace Poly

variable {Γ : Ctx} {a' o' a'' o'' n : Γ.ι → ℕ} {J : Γ.ι → HJob} {S : ∀ i, HUnit (a'' i) (o'' i)}
  {T : ∀ i, HUnit (a' i) (o' i)}

section
variable {ι ρ : Γ.ι → Type} [∀ i, Enc (ι i)] [∀ i, Enc (ρ i)]

private theorem tests (hw : PolyU Γ fun i => (T i).w) (hr : PolyU Γ fun i => (T i).r) :
    Poly Γ fun i => (T i).tests := by poly [HUnit.tests]

private theorem place {ins outs : ∀ i, List (ι i)} {r : ∀ i, ρ i} {k : ∀ i, Fin (a' i) ⊕ Fin (o' i) ⊕ Fin (T i).w}
    (h : Poly Γ ins) (h' : Poly Γ outs) (hr : Poly Γ r) (hk : Poly Γ k) :
    Poly Γ fun i => (T i).place (ins i) (outs i) (r i) (k i) := by poly [HUnit.place]

private theorem piece_call {b : Γ.ι → Bool} {ins outs : ∀ i, List (ι i)} {r : ∀ i, ρ i}
    (hG : Poly Γ fun i => (T i).gates) (hb : Poly Γ b) (h : Poly Γ ins) (h' : Poly Γ outs) (hr : Poly Γ r) :
    Poly Γ fun i => (T i).piece (.call (b i) (ins i) (outs i) (r i)) := by
  poly [place, hcirc_on, hcirc_adj, HUnit.piece]

private theorem piece_swap {c : ∀ i, ι i} {r r' : ∀ i, ρ i} (hT : Poly Γ T) (hc : Poly Γ c) (h : Poly Γ r)
    (h' : Poly Γ r') :
    Poly Γ fun i => (T i).piece (.swap (c i) (r i) (r' i)) := by poly [hcirc_of, HUnit.piece]

private theorem tests_on {r : ∀ i, ρ i} (hT : Poly Γ T) (h : Poly Γ r) : Poly Γ fun i =>
    (T i).tests.map (HGate.map (fun k => (.inr (r i, k) : ι i ⊕ ρ i × (T i).Hid)) (r i, ·)) :=
  PolyT.tl (PolyT.hd (hcirc_on (hcirc_of (tests (HUnit.polyU_w hT) (HUnit.polyU_r hT))) (h.weaken.mk var).inr
    (h.weaken.mk var)))

private theorem piece_zero {r : ∀ i, ρ i} {t : ∀ i, ι i} (hT : Poly Γ T) (h : Poly Γ r) (ht : Poly Γ t) :
    Poly Γ fun i => (T i).piece (.zero (r i) (t i)) :=
  (tests_on hT h).once fun tests => hcirc_of (tests.list_append ((HGate.poly_ccx (by poly)
    ht.weaken.inl).cons (tests.list_reverse.congr fun _ => List.map_reverse.symm)))

private theorem piece_gate {g : ∀ i, Gate (ι i)} (h : Poly Γ g) :
    Poly Γ fun i => (T i).piece (.gate (g i) : HGate _ (ρ i)) :=
  hcirc_small (circ_on (C := fun i => [g i]) (e := fun _ => Sum.inl) (h.cons nil) var.inl)

theorem piece {g : ∀ i, HGate (ι i) (ρ i)} (hT : Poly Γ T) (hG : Poly Γ fun i => (T i).gates) (h : Poly Γ g) :
    Poly Γ fun i => (T i).piece (g i) := by
  refine HGate.polySplit (F := fun i g => (T i).piece g) h (piece_gate var) ?_ ?_ ?_
  · exact piece_call hG.weaken var.fst var.snd.fst var.snd.snd.fst var.snd.snd.snd.fst
  · exact piece_zero hT.weaken var.fst var.snd
  · exact piece_swap hT.weaken var.fst var.snd.fst var.snd.snd

private theorem fill {C : ∀ i, HCirc (ι i) (ρ i)} (hC : Poly Γ C) (hT : Poly Γ T)
    (hG : Poly Γ fun i => (T i).gates) {m} (hm : PBd Γ m)
    (le : ∀ i, ∀ b ∈ C i, b.1 ≠ 1 → ∀ g ∈ b.2, ((T i).piece g).unroll.length ≤ m i) :
    Poly Γ fun i => (C i).fill (T i) := by
  refine hG.once ?_
  keep hG
  have P : Poly (Γ.ext (fun i => ℕ × List (HGate (ι i) (ρ i))) fun i b => b ∈ C i) fun p =>
      p.2.1.2.flatMap (T p.1).piece := by poly [piece]
  have k : Poly (Γ.ext (fun i => ℕ × List (HGate (ι i) (ρ i))) fun i b => b ∈ C i) fun p => p.2.1.1 := var.fst
  refine hC.list_flatMap ((k.eq (const 1)).ite P.weakenSub (hcirc_rep k.weakenSub P.weakenSub
    (((PBd.length var.snd).mul hm.weaken).weakenSub.of_le fun p => ?_)))
  rw [HCirc.unroll_flatMap]
  exact List.length_flatMap_le_mul (le _ _ p.1.2.2 p.2)

omit [∀ i, Enc (ι i)] [∀ i, Enc (ρ i)] in
private theorem mass_fill {C : ∀ i, HCirc (ι i) (ρ i)} (outer : PBd Γ fun i => (C i).mass) (hT : Poly Γ T)
    (mass : PBd Γ fun i => (T i).gates.mass) {m} (hm : PBd Γ m)
    (le : ∀ i, ∀ b ∈ C i, b.1 ≠ 1 → ∀ g ∈ b.2, ((T i).piece g).unroll.length ≤ m i) :
    PBd Γ fun i => ((C i).fill (T i)).mass :=
  have wires := ((PBd.const 1).add (HUnit.polyU_w hT).bd).add (HUnit.polyU_r hT).bd
  (outer.mul (by poly [HUnit.bulk])).of_le fun i =>
    (C i).mass_fill_le _ (le i)

private theorem wire {w r : Γ.ι → ℕ} {k : ∀ i, Fin (w i) ⊕ Fin (r i) × (T i).Hid} (hT : Poly Γ T) (hw : PolyU Γ w)
    (hk : Poly Γ k) : Poly Γ fun i => (T i).wire (k i) := by poly [HUnit.wire]

end

private theorem job_fill (h : Poly Γ J) (hT : Poly Γ T) (hC : Poly Γ fun i => (J i).gates.fill (T i))
    (mass : PBd Γ fun i => ((J i).gates.fill (T i)).mass) (wires : PBd Γ fun i => (J i).w + (J i).r) :
    Poly Γ fun i => (J i).fill (T i) :=
  have hn := (HUnit.polyU_w hT).un_add (HUnit.polyU_r hT)
  have hw : PolyU Γ fun i => (J i).w := (HJob.polyU_w h).resize (wires.of_le fun _ => Nat.le_add_right ..).leafCount_un
  have hr : PolyU Γ fun i => (J i).r := (HJob.polyU_r h).resize (wires.of_le fun _ => Nat.le_add_left ..).leafCount_un
  hjob_mk (by poly) (hr.un_mul (HUnit.polyU_r hT)) (by poly [wire, hcirc_on])
    (mass.of_le fun _ => (HCirc.mass_on ..).le)

theorem hunit_wires (h : Poly Γ S) : PBd Γ fun i => a'' i + o'' i + (S i).w + (S i).r :=
  ((h.hunit_a.bd.add h.hunit_o.bd).add (HUnit.polyU_w h).bd).add (HUnit.polyU_r h).bd

theorem unit_pieces
    {D : ∀ i, HCirc ((Fin (a'' i) ⊕ Fin (o'' i) ⊕ Fin (S i).w) ⊕ Fin (S i).r × (T i).Hid) (Fin (S i).r × Fin (T i).r)}
    (h : Poly Γ S) (hT : Poly Γ T) (hC : Poly Γ D) (mass : PBd Γ fun i => (D i).mass := hC.hcirc_mass)
    (wires : PBd Γ fun i => a'' i + o'' i + (S i).w + (S i).r := h.hunit_wires) :
    Poly Γ fun i => (.mk _ _ ((D i).on (T i).wire' finProdFinEquiv) : HUnit (a'' i) (o'' i)) :=
  have hn := (HUnit.polyU_w hT).un_add (HUnit.polyU_r hT)
  have ha : PolyU Γ a'' := h.hunit_a.resize (wires.of_le fun _ => by omega).leafCount_un
  have ho : PolyU Γ o'' := h.hunit_o.resize (wires.of_le fun _ => by omega).leafCount_un
  have hw : PolyU Γ fun i => (S i).w := (HUnit.polyU_w h).resize (wires.of_le fun _ => by omega).leafCount_un
  have hr : PolyU Γ fun i => (S i).r := (HUnit.polyU_r h).resize (wires.of_le fun _ => by omega).leafCount_un
  hunit_mk ha ho (hw.un_add (hr.un_mul (hn.un_add hn.un_succ))) (hr.un_mul (HUnit.polyU_r hT))
    (hcirc_on hC (sum_elim var (sum_map var var (sum_map var var (wire hT.weaken⁺ hw.weaken⁺ var.inl)))
      (wire hT.weaken⁺ hw.weaken⁺ var.inr).inr.inr) (fin_prodEquiv (HUnit.polyU_r hT).toPoly.weaken var))
    (mass.of_le fun _ => (HCirc.mass_on ..).le)

private theorem bd_loose (hT : Poly Γ T) : PBd Γ fun i => 8 * (1 + (T i).w + (T i).r) := by poly

theorem hjob_flat (h : Poly Γ J) (hc : PBd Γ fun i => (J i).cost) : Poly Γ fun i => (J i).flat :=
  h.once fun h => hjob_mk (HJob.polyU_w h) (HJob.polyU_r h) (hcirc_of (hcirc_unroll h.hjob_gates
    (hc.weaken.of_le fun _ => HCirc.length_unroll_le.trans (Nat.le_add_left ..))))

/-- The copies in repeated blocks are written out. -/
theorem hjob_fill (h : Poly Γ J) (hT : Poly Γ T) (hc : PBd Γ fun i => (T i).cost)
    (mass : PBd Γ fun i => (T i).gates.mass := hT.hunit_mass)
    (wires : PBd Γ fun i => (J i).w + (J i).r := (HJob.polyU_w h).bd.add (HJob.polyU_r h).bd) :
    Poly Γ fun i => (J i).fill (T i) :=
  have length := (PBd.const 8).mul ((PBd.const 1).add hc)
  have filled := mass_fill h.hjob_mass hT mass length fun _ _ _ _ _ _ => HUnit.length_piece
  h.once fun h => hT.weaken.once fun hT => job_fill h.weaken hT
    (fill h.weaken.hjob_gates hT (hT.hunit_gates mass.weaken⁺) length.weaken⁺ fun _ _ _ _ _ _ => HUnit.length_piece)
    filled.weaken⁺ wires.weaken⁺

/-- The copies stay as they are written. -/
theorem hjob_fill_loose (h : Poly Γ J) (hT : Poly Γ T) (hc : ∀ i, (J i).gates.Loose)
    (wires : PBd Γ fun i => (J i).w + (J i).r := (HJob.polyU_w h).bd.add (HJob.polyU_r h).bd) :
    Poly Γ fun i => (J i).fill (T i) :=
  have short i b hb e g hg := HUnit.length_piece_of_flag (T := T i) ((hc i b hb).resolve_left e g hg)
  have filled := mass_fill h.hjob_mass hT hT.hunit_mass hT.bd_loose short
  h.once fun h => hT.weaken.once fun hT => job_fill h.weaken hT
    (fill h.weaken.hjob_gates hT hT.hunit_gates hT.bd_loose fun _ => short _) filled.weaken⁺ wires.weaken⁺

theorem hunit_fill (h : Poly Γ S) (hT : Poly Γ T) (hc : PBd Γ fun i => (T i).cost)
    (mass : PBd Γ fun i => (T i).gates.mass := hT.hunit_mass)
    (mass' : PBd Γ fun i => (S i).gates.mass := h.hunit_mass)
    (wires : PBd Γ fun i => a'' i + o'' i + (S i).w + (S i).r := h.hunit_wires) :
    Poly Γ fun i => (S i).fill (T i) :=
  have length := (PBd.const 8).mul ((PBd.const 1).add hc)
  have filled := mass_fill mass' hT mass length fun _ _ _ _ _ _ => HUnit.length_piece
  h.once fun h => hT.weaken.once fun hT => unit_pieces h.weaken hT
    (fill (h.weaken.hunit_gates mass'.weaken⁺) hT (hT.hunit_gates mass.weaken⁺) length.weaken⁺
      fun _ _ _ _ _ _ => HUnit.length_piece) filled.weaken⁺ wires.weaken⁺

theorem hunit_fill_mass (hT : Poly Γ T) (hc : PBd Γ fun i => (T i).cost)
    (mass : PBd Γ fun i => (T i).gates.mass) (mass' : PBd Γ fun i => (S i).gates.mass) :
    PBd Γ fun i => ((S i).fill (T i)).gates.mass :=
  (mass_fill mass' hT mass (by poly) fun _ _ _ _ _ _ => HUnit.length_piece).of_le
    fun _ => (HCirc.mass_on ..).le

theorem hunit_fix {T : ∀ i, HUnit (n i + a' i) (o' i)} {x : ∀ i, Fin (n i) → Bool} (h : Poly Γ T) (hx : Poly Γ x) :
    Poly Γ fun i => (T i).fix (x i) := by
  refine h.once ?_
  keep h
  refine hx.once ?_
  keep hx
  have hn : PolyU Γ n := hx.ofFn_fun.un_length.congr fun _ => by simp
  have set : Poly Γ fun i => ((List.finRange (n i)).filter (x i)).map fun k =>
      (.inr (.inr (k.castAdd (T i).w)) : Fin (a' i) ⊕ Fin (o' i) ⊕ Fin _) :=
    ((list_finRange hn).list_filter (by poly)).list_map (by poly)
  have moved := hcirc_on (e := fun i => Hole.fixWire (n i) (a' i) (o' i) (T i).w) (f := fun _ => id) h.hunit_gates
    (sum_elim var (sum_elim (fin_sumEquiv_symm hn.toPoly.weaken⁺ var) var.fin_castAdd.inr.inr var.inl)
      (sum_map var var (hn.toPoly.weaken.weaken.weaken.fin_natAdd var)).inr) var
  exact hunit_mk ((h.hunit_a.un_sub hn).congr fun _ => by simp) h.hunit_o (hn.un_add (HUnit.polyU_w h))
    (HUnit.polyU_r h) ((hcirc_of (set.list_map (f := fun _ => .ccx []) (HGate.poly_ccx nil var))).list_append moved)

end Poly

end QL
