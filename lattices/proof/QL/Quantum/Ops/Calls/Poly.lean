/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.Ops.Calls.Act
import QL.Data.Sizes.Rules
import QL.Poly.Tactic.Reuse.Keep

/-! # Templates, jobs and units are constructed in polynomial time -/

public section

namespace QL

open QL.BinaryTree

section
variable {ι κ ρ σ : Type} [Enc ι] [Enc κ] [Enc ρ] [Enc σ] {e : ι → κ} {f : ρ → σ}

private theorem HGate.enc_map_of_enc_eq (he : ∀ x, enc (e x) = enc x) (hf : ∀ x, enc (f x) = enc x) (g : HGate ι ρ) :
    enc (g.map e f) = enc g := by
  rcases g with (_ | _ | _ | _ | _) | _ | _ | _
  · exact congrArg (_ ⫶ _ ⫶ ·) (he _)
  · exact congrArg (_ ⫶ _ ⫶ ·) (he _)
  iterate 2 exact congrArg₂ (_ ⫶ _ ⫶ _ ⫶ _ ⫶ · ⫶ ·) (enc_map_same he _) (enc_map_same he _)
  · exact congrArg₂ (_ ⫶ _ ⫶ _ ⫶ _ ⫶ · ⫶ ·) (enc_map_same he _) (enc_map_same he [_])
  all_goals simp only [map, enc]; simp only [List.map_map, Function.comp_def, he, hf]

private theorem HCirc.enc_on_of_enc_eq (he : ∀ x, enc (e x) = enc x) (hf : ∀ x, enc (f x) = enc x) (C : HCirc ι ρ) :
    enc (C.on e f) = enc C :=
  enc_map_same (fun _ => congrArg (_ ⫶ ·) (enc_map_same (HGate.enc_map_of_enc_eq he hf) _)) _

end

derive_enc HGate

@[poly] theorem HGate.poly_ccx {Γ : Ctx} {ι ρ : Γ.ι → Type} [∀ i, Enc (ι i)] [∀ i, Enc (ρ i)] {cs : ∀ i, List (ι i)}
    {t : ∀ i, ι i} (hc : Poly Γ cs) (ht : Poly Γ t) : Poly Γ fun i => (ccx (cs i) (t i) : HGate _ (ρ i)) :=
  poly_gate (hc.gate_ccx ht)

theorem HGate.leafCount_named {ι ρ : Type} [Enc ι] [Enc ρ] {g : HGate ι ρ} {w} (h : w ∈ g.named) :
    leafCount w ≤ leafCount g := by
  cases g <;> simp only [named, List.mem_append, List.mem_singleton] at h
  · exact (Gate.leafCount_le_of_mem_wires h).trans (Nat.le_add_left ..)
  all_goals grind [leafCount_call, leafCount_zero, leafCount_swap, → leafCount_le_of_mem]

theorem Gate.cost_le_leafCount {ι : Type} [Enc ι] (g : Gate ι) : g.cost ≤ xorCost (leafCount g) := by
  cases g with
  | xor c fuel ins outs =>
    have parts :
        leafCount (xor c fuel ins outs) = _ + (c.size + ((ofUnary fuel).size + (leafCount ins + leafCount outs))) := rfl
    have := length_lt_leafCount ins
    have := length_lt_leafCount outs
    have := size_ofUnary fuel
    exact xorCost_mono (by omega)
  | _ => exact (Nat.le_add_left 1 _).trans (add_two_le_xorCost _)

theorem HGate.leafCount_regs {ι ρ : Type} [Enc ι] [Enc ρ] {g : HGate ι ρ} {k} (h : k ∈ g.regs) :
    leafCount k ≤ leafCount g := by
  cases g <;> simp only [regs, List.mem_cons, List.not_mem_nil, or_false] at h
  all_goals grind [leafCount_call, leafCount_zero, leafCount_swap]

section
variable {ι κ ρ σ : Type}

/-- The size of a template without the names of its wires and registers. -/
@[expose] def HCirc.mass (C : HCirc ι ρ) : ℕ := leafCount (C.on (fun _ => ()) fun _ => ())

@[simp] theorem HCirc.mass_on (C : HCirc ι ρ) (e : ι → κ) (f : ρ → σ) : (C.on e f).mass = C.mass := by
  rw [mass, on_on]; rfl

variable [Enc κ] [Enc σ] {e : ι → κ} {f : ρ → σ} {k : ℕ}

private theorem HGate.leafCount_map_le {ι' ρ' : Type} [Enc ι'] [Enc ρ'] {e' : ι → ι'} {f' : ρ → ρ'} (hk : 1 ≤ k)
    {g : HGate ι ρ} (he : ∀ w ∈ g.named, leafCount (e w) ≤ leafCount (e' w) * k)
    (hf : ∀ r ∈ g.regs, leafCount (f r) ≤ leafCount (f' r) * k) :
    leafCount (g.map e f) ≤ leafCount (g.map e' f') * k := by
  have same (v : BinaryTree) : v.size ≤ v.size * k := Nat.le_mul_of_pos_right _ hk
  have pair {u v u' v' : BinaryTree} (h : u.size ≤ u'.size * k) (h' : v.size ≤ v'.size * k) :
      (u ⫶ v).size ≤ (u' ⫶ v').size * k := by
    rw [size_cons, size_cons, add_mul]; omega
  have left {l l' : List ι} (h : ∀ w ∈ l ++ l', leafCount (e w) ≤ leafCount (e' w) * k) :=
    leafCount_map_le_mul hk fun w hw => h w (List.mem_append_left l' hw)
  have right {l l' : List ι} (h : ∀ w ∈ l ++ l', leafCount (e w) ≤ leafCount (e' w) * k) :=
    leafCount_map_le_mul hk fun w hw => h w (List.mem_append_right l hw)
  rcases g with (i | i | ⟨c, fuel, ins, outs⟩ | ⟨c, b, ins, outs⟩ | ⟨cs, t⟩) | ⟨b, ins, outs, r⟩ | ⟨r, t⟩ | ⟨t, r, r'⟩
  · exact pair (same _) (pair (same _) (he i (.head _)))
  · exact pair (same _) (pair (same _) (he i (.head _)))
  iterate 3 exact pair (same _) (pair (same _) (pair (same _) (pair (same _) (pair (left he) (right he)))))
  · exact pair (same _) (pair (same _) (pair (left he) (pair (right he) (pair (hf r (.head _)) (same _)))))
  · exact pair (same _) (pair (hf r (.head _)) (he t (.head _)))
  · exact pair (same _) (pair (he t (.head _)) (pair (hf r (.head _)) (hf r' (.tail _ (.head _)))))

private theorem HCirc.leafCount_on_le_mul {ι' ρ' : Type} [Enc ι'] [Enc ρ'] {e' : ι → ι'} {f' : ρ → ρ'} (hk : 1 ≤ k)
    (C : HCirc ι ρ) (he : ∀ w, leafCount (e w) ≤ leafCount (e' w) * k)
    (hf : ∀ r, leafCount (f r) ≤ leafCount (f' r) * k) :
    leafCount (C.on e f) ≤ leafCount (C.on e' f') * k :=
  leafCount_map_le_mul hk fun b _ => by
    have gates := leafCount_map_le_mul (l := b.2) hk fun g _ => g.leafCount_map_le hk (fun w _ => he w) fun r _ => hf r
    have count : leafCount b.1 ≤ leafCount b.1 * k := Nat.le_mul_of_pos_right _ hk
    have := add_le_add count gates
    rwa [← add_mul] at this

theorem HCirc.leafCount_on_le (C : HCirc ι ρ) (he : ∀ w, leafCount (e w) ≤ k + 1) (hf : ∀ r, leafCount (f r) ≤ k + 1) :
    leafCount (C.on e f) ≤ C.mass * (k + 1) :=
  C.leafCount_on_le_mul k.succ_pos (fun w => (he w).trans_eq (one_mul _).symm) fun r => (hf r).trans_eq (one_mul _).symm

theorem HCirc.mass_le_leafCount_on (C : HCirc ι ρ) : C.mass ≤ leafCount (C.on e f) :=
  have unit {α : Type} [Enc α] (x : α) : leafCount () ≤ leafCount x * 1 := (size_pos (enc x)).trans_le (mul_one _).ge
  (C.leafCount_on_le_mul le_rfl (fun w => unit (e w)) fun r => unit (f r)).trans_eq (mul_one _)

end

namespace Poly

variable {Γ : Ctx} {ι κ ρ σ : Γ.ι → Type} [∀ i, Enc (ι i)] [∀ i, Enc (ρ i)] {C : ∀ i, HCirc (ι i) (ρ i)}

/-- A gate as a member of a sum of products, for case distinctions; the calls of both subroutines look alike. -/
@[expose] def _root_.QL.HGate.view {ι ρ : Type} : HGate ι ρ →
    Gate ι ⊕ (Bool × List ι × List ι × ρ) ⊕ (ρ × ι) ⊕ ι × ρ × ρ
  | .gate g => .inl g
  | .call b ins outs r _ => .inr (.inl (b, ins, outs, r))
  | .zero r t => .inr (.inr (.inl (r, t)))
  | .swap c r r' => .inr (.inr (.inr (c, r, r')))

theorem hgate_view {g : ∀ i, HGate (ι i) (ρ i)} (hg : Poly Γ g) : Poly Γ fun i => (g i).view := by poly [HGate.view]

derive_poly HGate.flag HGate.second

theorem hcirc_of {l : ∀ i, List (HGate (ι i) (ρ i))} (h : Poly Γ l) : Poly Γ fun i => HCirc.of (l i) :=
  ((const 1).mk h).cons nil

theorem hcirc_small {C : ∀ i, Circ (ι i)} (h : Poly Γ C) : Poly Γ fun i => (HCirc.small (C i) : HCirc _ (ρ i)) := by
  poly [hcirc_of, HCirc.small]

@[local poly] private theorem gate_map [∀ i, Enc (κ i)] {g : ∀ i, Gate (ι i)} {e : ∀ i, ι i → κ i} (hg : Poly Γ g)
    (he : Poly (Γ.ext ι fun i w => w ∈ (g i).wires) fun p => e p.1 p.2.1) : Poly Γ fun i => (g i).map (e i) :=
  PolyT.hd (circ_on (hg.cons nil) (he.extMono fun _ _ h => by simpa [Circ.wires] using h))

theorem hgate_map [∀ i, Enc (κ i)] [∀ i, Enc (σ i)] {g : ∀ i, HGate (ι i) (ρ i)} {e : ∀ i, ι i → κ i}
    {f : ∀ i, ρ i → σ i} (hg : Poly Γ g) (he : Poly (Γ.ext ι fun i w => w ∈ (g i).named) fun p => e p.1 p.2.1)
    (hf : Poly (Γ.ext ρ fun i k => k ∈ (g i).regs) fun p => f p.1 p.2.1) :
    Poly Γ fun i => (g i).map (e i) (f i) := by
  poly [HGate.map]
  all_goals
    first | rintro ⟨⟨⟨_, _, _⟩, _, _⟩, _, _⟩ | rintro ⟨⟨_, _, _⟩, _, _⟩ | rintro ⟨_, _, _⟩
    simp_all [HGate.named, HGate.regs]

theorem hcirc_on [∀ i, Enc (κ i)] [∀ i, Enc (σ i)] {e : ∀ i, ι i → κ i} {f : ∀ i, ρ i → σ i} (hC : Poly Γ C)
    (he : Poly (Γ.ext ι fun i w => leafCount w ≤ leafCount (C i)) fun p => e p.1 p.2.1)
    (hf : Poly (Γ.ext ρ fun i w => leafCount w ≤ leafCount (C i)) fun p => f p.1 p.2.1) :
    Poly Γ fun i => (C i).on (e i) (f i) := by
  have le {i} {b : ℕ × List (HGate (ι i) (ρ i))} {g} (hb : b ∈ C i) (hg : g ∈ b.2) :
      QL.leafCount g ≤ QL.leafCount (C i) :=
    (leafCount_le_of_mem hg).trans ((Nat.le_add_left ..).trans (leafCount_le_of_mem hb))
  exact hC.list_map (var.fst.mk (var.snd.list_map (hgate_map var
    (he.feed Ctx.Le.refl.ext⁺ var fun p => (HGate.leafCount_named p.2.2).trans (le p.1.1.2.2 p.1.2.2))
    (hf.feed Ctx.Le.refl.ext⁺ var fun p => (HGate.leafCount_regs p.2.2).trans (le p.1.1.2.2 p.1.2.2)))))

@[local poly] private theorem gate_inv {g : ∀ i, Gate (ι i)} (hg : Poly Γ g) : Poly Γ fun i => (g i).inv :=
  (circ_adj (hg.cons nil)).congr fun _ => by simp [Circ.adj]

theorem hgate_inv {g : ∀ i, HGate (ι i) (ρ i)} (hg : Poly Γ g) : Poly Γ fun i => (g i).inv := by poly [HGate.inv]

theorem hcirc_adj (hC : Poly Γ C) : Poly Γ fun i => (C i).adj := by poly [hgate_inv, HCirc.adj]

/-- A list is repeated a number of times that is given in binary. -/
theorem list_repeat {l : ∀ i, List (ι i)} {k : Γ.ι → ℕ} (hk : Poly Γ k) (hl : Poly Γ l)
    (h : PBd Γ fun i => (List.replicate (k i) (l i)).flatten.length) :
    Poly Γ fun i => (List.replicate (k i) (l i)).flatten := by
  refine (list_flatten (list_replicate (n := fun i => if l i = [] then 0 else k i)
    (.of_bd (by poly) (h.of_le fun i => ?_)) hl)).congr fun i => ?_
  · split_ifs with e
    · exact Nat.zero_le _
    · simpa using Nat.le_mul_of_pos_right _ (List.length_pos_iff.2 e)
  · split_ifs with e <;> simp [*]

theorem hcirc_unroll (hC : Poly Γ C) (h : PBd Γ fun i => (C i).unroll.length) : Poly Γ fun i => (C i).unroll :=
  hC.list_flatMap (list_repeat var.fst var.snd (h.weaken.of_le fun p => (List.sublist_flatten_of_mem
    (List.mem_map_of_mem (f := fun b : ℕ × List _ => (List.replicate b.1 b.2).flatten) p.2.2)).length_le))

theorem hcirc_rep {k : Γ.ι → ℕ} (hk : Poly Γ k) (hC : Poly Γ C) (h : PBd Γ fun i => (C i).unroll.length) :
    Poly Γ fun i => (C i).rep (k i) :=
  (hk.mk (hcirc_unroll hC h)).cons nil

/-- A list of gates takes polynomially many steps. -/
theorem cost_of {l : ∀ i, List (HGate (ι i) (ρ i))} (h : Poly Γ l) :
    PBd Γ fun i => (HCirc.of (l i)).cost := by
  refine (PBd.sum_mem (l := l) (n := fun _ g => xorCost (QL.leafCount g)) PBd.var.xorCost h.leafCount).of_le fun i => ?_
  rw [HCirc.cost, HCirc.unroll_of]
  refine List.sum_le_sum fun g _ => ?_
  rcases g with g | ⟨b, ins, outs, r⟩ | _ | _
  case gate => exact le_trans (by cases g <;> rfl) (g.cost_le_leafCount.trans (xorCost_mono (Nat.le_add_left ..)))
  case call =>
    refine le_trans ?_ (add_two_le_xorCost _)
    change _ + _ + 1 ≤ _ + (_ + (QL.leafCount ins + (QL.leafCount outs + _))) + 2
    have := length_lt_leafCount ins; have := length_lt_leafCount outs
    omega
  all_goals exact (Nat.le_add_left 1 _).trans (add_two_le_xorCost _)

theorem hgate_lift {g : ∀ i, HGate (ι i) (ρ i)} {f : ∀ i, Gate (ι i) → Circ (ι i)} (hg : Poly Γ g)
    (hf : Poly (Γ.ext _ fun i γ => (g i).view = .inl γ) fun p => f p.1 p.2.1) : Poly Γ fun i => (g i).lift (f i) :=
  (sum_elim (f := fun i γ => (f i γ).map .gate) (g := fun i _ => [g i]) hg.hgate_view
    (hf.list_map (HGate.poly_gate var)) (hg.cons nil).weaken).congr fun i => by cases g i <;> rfl

omit [∀ i, Enc (ρ i)] in
theorem circ_cost {C : ∀ i, Circ (ι i)} (h : Poly Γ C) : PBd Γ fun i => (C i).cost :=
  (cost_of (ρ := fun _ => Unit) (h.list_map (f := fun _ => .gate) (HGate.poly_gate var))).of_le fun _ =>
    (HCirc.cost_small _).ge

omit [∀ i, Enc (ρ i)] in
theorem cost_small {C : ∀ i, Circ (ι i)} (h : Poly Γ C) : PBd Γ fun i => (HCirc.small (C i) : HCirc _ (ρ i)).cost :=
  h.circ_cost.of_le fun _ => (HCirc.cost_small _).le

/-- The object is computed once; the bound for its size is kept. -/
theorem once {α β : Γ.ι → Type} [∀ i, Enc (α i)] [∀ i, Enc (β i)] {x : ∀ i, α i} {y : ∀ i, β i} (hx : Poly Γ x)
    (hy : Poly (Γ.ext α fun i v => v = x i) (fun p => x p.1) → Poly (Γ.ext α fun i v => v = x i) fun p => y p.1) :
    Poly Γ y := hx.share fun kept => hy (kept.resize hx.leafCount.weaken)

theorem hjob_ofJob {J : Γ.ι → Job} (h : Poly Γ J) : Poly Γ fun i => HJob.ofJob (J i) := by
  refine h.once ?_
  keep h
  have h' : Poly Γ fun i => (UnaryNumber.mk (J i).w, Circ.on (J i).gates fun i => UnaryNumber.mk i) :=
    h.of_enc fun i => Job.raw_eq _
  refine (h'.fst.mk ((const (UnaryNumber.mk 0)).mk (hcirc_small (ρ := fun _ => UnaryNumber) h'.snd))).of_enc fun i => ?_
  refine congrArg (fun C : HCirc UnaryNumber UnaryNumber => QL.enc (UnaryNumber.mk (J i).w, UnaryNumber.mk 0, C)) ?_
  simp [HJob.ofJob, HCirc.small, HCirc.of, HCirc.on, Circ.on, HGate.map, Function.comp_def]

theorem hjob_once {o : Γ.ι → ℕ} {x : Γ.ι → List Bool} (ho : PolyU Γ o) (hx : Poly Γ x) :
    Poly Γ fun i => HJob.once (o i) (x i) := by
  refine hx.once ?_
  keep hx
  refine once ho ?_
  keep ho : PolyU Γ o
  have hn := hx.un_length
  have flips : Poly Γ fun i => ((List.range (x i).length).map fun k =>
      if (x i)[k]? = .some true then [(HGate.ccx [] (UnaryNumber.mk (o i + k)) : HGate UnaryNumber UnaryNumber)]
        else []).flatten :=
    (map_range hn (((hx.weaken.list_getElem?_un var).eq (const _)).ite' (by poly) nil)).list_flatten
  refine ((ho.un_add hn).mk ((const (UnaryNumber.mk 1)).mk (hcirc_of (flips.list_append ((HGate.poly_call (const false)
    (map_range (f := fun i k => UnaryNumber.mk (o i + k)) hn (ho.weaken.un_add var)) ho.un_range
      (const (UnaryNumber.mk 0)) (const false)).cons nil))))).of_enc fun i => ?_
  refine congrArg (fun C : HCirc UnaryNumber UnaryNumber =>
    QL.enc (UnaryNumber.mk (o i + (x i).length), UnaryNumber.mk 1, C)) ?_
  have e {α β : Type} (l : List α) (q : α → Bool) (f : α → β) :
      (l.map fun a => if q a = true then [f a] else []).flatten = (l.filter q).map f := by
    induction l with
    | nil => rfl
    | cons a l ih => cases h : q a <;> simp [h, ih]
  simp [HJob.once, HCirc.of, HCirc.on, HGate.map, Gate.map, Function.comp_def, ← List.map_coe_finRange_eq_range, e]

variable {a o w r : Γ.ι → ℕ} {J : Γ.ι → HJob} {T : ∀ i, HUnit (a i) (o i)}

theorem hjob_mass (h : Poly Γ J) : PBd Γ fun i => (J i).gates.mass :=
  (PolyT.tl (PolyT.tl h)).2.of_le fun _ => HCirc.mass_le_leafCount_on _

theorem hunit_mass (h : Poly Γ T) : PBd Γ fun i => (T i).gates.mass :=
  (PolyT.tl (PolyT.tl (PolyT.tl (PolyT.tl h)))).2.of_le fun _ => HCirc.mass_le_leafCount_on _

theorem hcirc_mass (h : Poly Γ C) : PBd Γ fun i => (C i).mass :=
  h.leafCount.of_le fun _ => (HCirc.mass_le_leafCount_on _).trans_eq (congrArg QL.leafCount (HCirc.on_id _))

private theorem leafCount_fin_le {n k : ℕ} (x : Fin n) (h : n ≤ k) : QL.leafCount x ≤ 2 * k.size + 1 :=
  (leafCount_nat_le x.1).trans (by gcongr; exact Nat.size_le_size (x.2.le.trans h))

private theorem leafCount_un_le {n k : ℕ} (x : Fin n) (h : n ≤ k) : QL.leafCount (UnaryNumber.mk x) ≤ k :=
  (size_ofUnary _).trans_le (x.2.trans_le h)

/-- The gates of a job, the wires in binary. -/
@[extract_inline, extract_light]
theorem hjob_gates (h : Poly Γ J) (mass : PBd Γ fun i => (J i).gates.mass := h.hjob_mass) :
    Poly Γ fun i => (J i).gates := by
  have names := ((PBd.const 2).mul ((HJob.polyU_w h).bd.add (HJob.polyU_r h).bd).lg).add (.const 1)
  have binary : Poly Γ fun i => (J i).gates :=
    (hcirc_on (C := fun i => (J i).gates.on (fun k => UnaryNumber.mk k) fun k => UnaryNumber.mk k)
      (e := fun _ => UnaryNumber.n)
      (f := fun _ => UnaryNumber.n) (PolyT.tl (PolyT.tl h)) var.nat_of_un var.nat_of_un).of_enc fun _ => by
        rw [HCirc.on_on]; apply HCirc.enc_on_of_enc_eq <;> exact fun _ => rfl
  refine binary.resize ((binary.leafCount.min (mass.mul names)).of_le fun i => le_min le_rfl ?_)
  exact (congrArg QL.leafCount (HCirc.on_id _)).ge.trans
    (HCirc.leafCount_on_le _ (leafCount_fin_le · (Nat.le_add_right ..)) (leafCount_fin_le · (Nat.le_add_left ..)))

theorem hjob_mk {C : ∀ i, HCirc (Fin (w i)) (Fin (r i))} (hw : PolyU Γ w) (hr : PolyU Γ r) (h : Poly Γ C)
    (mass : PBd Γ fun i => (C i).mass := h.hcirc_mass) : Poly Γ fun i => (⟨w i, r i, C i⟩ : HJob) :=
  hw.mk (hr.mk ((hcirc_on h (var.un_fin_val hw.bd.weaken) (var.un_fin_val hr.bd.weaken)).resize
    ((mass.mul ((hw.bd.add hr.bd).add (.const 1))).of_le fun _ =>
      HCirc.leafCount_on_le _ (leafCount_un_le · (by omega)) (leafCount_un_le · (by omega)))))

theorem hunit_a (h : Poly Γ T) : PolyU Γ a := PolyT.hd h

theorem hunit_o (h : Poly Γ T) : PolyU Γ o := PolyT.hd (PolyT.tl h)

/-- The gates of a unit, the wires in binary. -/
@[extract_inline, extract_light]
theorem hunit_gates (h : Poly Γ T) (mass : PBd Γ fun i => (T i).gates.mass := h.hunit_mass) :
    Poly Γ fun i => (T i).gates := by
  have all := ((h.hunit_a.bd.add h.hunit_o.bd).add (HUnit.polyU_w h).bd).add (HUnit.polyU_r h).bd
  have binary : Poly Γ fun i => (T i).gates :=
    (hcirc_on (C := fun i => (T i).gates.on
        (Sum.map (fun k => UnaryNumber.mk k) (Sum.map (fun k => UnaryNumber.mk k) fun k => UnaryNumber.mk k)) fun k =>
          UnaryNumber.mk k)
      (e := fun _ => Sum.map UnaryNumber.n (Sum.map UnaryNumber.n UnaryNumber.n)) (f := fun _ => UnaryNumber.n)
        (by poly)
      (by poly) var.nat_of_un).of_enc fun _ => by
        rw [HCirc.on_on]; apply HCirc.enc_on_of_enc_eq
        exacts [by rintro (_ | _ | _) <;> rfl, fun _ => rfl]
  have names := ((PBd.const 2).mul all.lg).add (.const 5)
  refine binary.resize ((binary.leafCount.min (mass.mul names)).of_le fun i => le_min le_rfl ?_)
  refine (congrArg QL.leafCount (HCirc.on_id _)).ge.trans (HCirc.leafCount_on_le _ ?_ fun k => ?_)
  · rintro (k | k | k) <;> have := leafCount_fin_le (k := a i + o i + (T i).w + (T i).r) k (by omega) <;>
      simp only [QL.leafCount, enc_inl, enc_inr, size_cons, size_nil] at this ⊢ <;> omega
  · exact (leafCount_fin_le (k := a i + o i + (T i).w + (T i).r) k (by omega)).trans (by omega)

theorem hunit_mk {C : ∀ i, HCirc (Fin (a i) ⊕ Fin (o i) ⊕ Fin (w i)) (Fin (r i))} (ha : PolyU Γ a) (ho : PolyU Γ o)
    (hw : PolyU Γ w) (hr : PolyU Γ r) (h : Poly Γ C) (mass : PBd Γ fun i => (C i).mass := h.hcirc_mass) :
    Poly Γ fun i => (⟨w i, r i, C i⟩ : HUnit (a i) (o i)) := by
  refine ha.mk (ho.mk (hw.mk (hr.mk ((hcirc_on h (by poly) (var.un_fin_val hr.bd.weaken)).resize
      ((mass.mul ((((ha.bd.add ho.bd).add hw.bd).add hr.bd).add (.const 5))).of_le fun i =>
        HCirc.leafCount_on_le _ ?_ (leafCount_un_le · (by omega)))))))
  rintro (k | k | k) <;> have := leafCount_un_le (k := a i + o i + w i) k (by omega) <;>
    simp only [QL.leafCount, Sum.map_inl, Sum.map_inr, enc_inl, enc_inr, size_cons, size_nil] at this ⊢ <;> omega

theorem hole_wires {x : ∀ i, Fin (a i) ⊕ Fin (o i) ⊕ Fin (w i)} (ha : Poly Γ a) (ho : Poly Γ o) (h : Poly Γ x) :
    Poly Γ fun i => Hole.wires (a i) (o i) (w i) (x i) :=
  (sum_elim (f := fun _ j => j.1) (g := fun i => Sum.elim (fun j => a i + j.1) fun j => a i + o i + j.1) h var.fin_val
    (by poly)).of_enc
    fun i => by rcases x i with _ | _ | _ <;> rfl

theorem hole_wires_symm {x : ∀ i, Fin (a i + o i + w i)} (ha : Poly Γ a) (ho : Poly Γ o) (h : Poly Γ x) :
    Poly Γ fun i => (Hole.wires (a i) (o i) (w i)).symm (x i) :=
  ((h.fin_val.nat_lt ha).ite' (h.fin_val.inl (β := fun _ => ℕ ⊕ ℕ)) ((h.fin_val.nat_lt (ha.nat_add ho)).ite'
    (h.fin_val.nat_sub ha).inl.inr (h.fin_val.nat_sub (ha.nat_add ho)).inr.inr)).of_enc fun i => by
      simp only [Hole.wires, Equiv.coe_fn_symm_mk]; split_ifs <;> rfl

theorem hjob_unit (h : Poly Γ J) : Poly Γ fun i => (J i).unit := by
  refine h.once ?_
  keep h
  have gates := hcirc_on (C := fun i => (J i).gates.on (fun k => UnaryNumber.mk k) fun k => UnaryNumber.mk k)
    (e := fun _ k => (.inr (.inl k) : UnaryNumber ⊕ UnaryNumber ⊕ UnaryNumber)) (f := fun _ => id)
      (PolyT.tl (PolyT.tl h)) var.inl.inr var
  refine ((const (UnaryNumber.mk 0)).mk
    ((HJob.polyU_w h).mk ((const (UnaryNumber.mk 0)).mk ((HJob.polyU_r h).mk gates)))).of_enc
    fun _ => congrArg (fun C : HCirc (UnaryNumber ⊕ UnaryNumber ⊕ UnaryNumber) UnaryNumber =>
      QL.enc (UnaryNumber.mk 0, UnaryNumber.mk _, UnaryNumber.mk 0, UnaryNumber.mk _, C)) ?_
  simp only [HCirc.on_on, HJob.unit]
  rfl

theorem hunit_job (h : Poly Γ T) (mass : PBd Γ fun i => (T i).gates.mass := h.hunit_mass) :
    Poly Γ fun i => (T i).job :=
  h.once fun h => hjob_mk ((h.hunit_a.un_add h.hunit_o).un_add (HUnit.polyU_w h)) (HUnit.polyU_r h)
    ((h.hunit_gates mass.weaken).hcirc_on (hole_wires h.hunit_a.toPoly.weaken h.hunit_o.toPoly.weaken var) var)
    (mass.weaken.of_le fun _ => (HCirc.mass_on ..).le)

end Poly

end QL
