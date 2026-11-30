/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.Registers.Poly
import QL.Data.Sizes.Unary

/-! # Tapes that hold raw bit strings

A list of gates on `n` qubits is applied to a register by spreading its bits over a tape; conversely, the wires of a
circuit on tapes are numbered. -/

public section

namespace QL

open Matrix QL.BinaryTree

/-- A function of bit strings that is computed in polynomial time is the answer of a program. -/
theorem Poly.exists_answer {Γ : Ctx} {κ : Type} {x y : κ → List Bool} {φ : κ → Γ.ι} {m : Γ.ι → ℕ} (hm : PolyU Γ m)
    (le : ∀ k, (x k).length ≤ m (φ k)) (h : Poly ⟨κ, fun k => QL.enc (x k), fun k => QL.leafCount (x k)⟩ x →
      Poly ⟨κ, fun k => QL.enc (x k), fun k => QL.leafCount (x k)⟩ y) : ∃ (c : Γ.ι → BinaryTree) (f : Γ.ι → ℕ),
    Poly Γ c ∧ PolyU Γ f ∧ ∀ k, answer (c (φ k)) (f (φ k)) (x k) = y k := by
  obtain ⟨c, t, ht, h⟩ := (h ⟨.inp, .sz⟩).1
  obtain ⟨f, hf, le⟩ := ht.exists_un (φ := φ) ((hm.un_mul (const (UnaryNumber.mk 2))).un_succ) fun k =>
    (leafCount_bits_le (x k)).trans (by have := le k; omega)
  refine ⟨fun _ => c, f, const c, hf, fun k => ?_⟩
  have h := (h k).mono (le k)
  simp only [enc_bits] at h
  rw [h.answer_eq, unbits_bits]

theorem Poly.tapeRow {Γ : Ctx} {n : Γ.ι → ℕ} (t : ℕ) (hn : PolyU Γ n) : Poly Γ fun i => tapeRow t (n i) :=
  map_range hn (wire_mk (const _) var)

theorem wf_tapeRow [Extra] [Phase] {c fuel s t L L'} (h : s ≠ t) :
    (Gate.xor c fuel (tapeRow s L) (tapeRow t L')).WF :=
  ⟨nodup_tapeRow t L', by simp [tapeRow, List.disjoint_left]; grind⟩

/-- The wires are few and lie on few tapes, at bounded positions. -/
@[expose] def InBox (Γ : Ctx) (W : Γ.ι → List Wire) : Prop :=
  ∃ T P N, PBd Γ T ∧ PBd Γ P ∧ PBd Γ N ∧ ∀ i, (∀ w ∈ W i, w.tape < T i ∧ w.pos < P i) ∧ (W i).length ≤ N i

namespace InBox

variable {Γ : Ctx} {V W : Γ.ι → List Wire}

theorem mono (h : InBox Γ W) (c : ℕ) (e : ∀ i, (∀ w ∈ V i, w ∈ W i) ∧ (V i).length ≤ c * (W i).length) : InBox Γ V :=
  have ⟨T, P, _, hT, hP, hN, h⟩ := h
  ⟨T, P, _, hT, hP, (PBd.const c).mul hN, fun i =>
    ⟨fun w hw => (h i).1 w ((e i).1 w hw), (e i).2.trans (Nat.mul_le_mul_left _ (h i).2)⟩⟩

theorem append (h : InBox Γ V) (h' : InBox Γ W) : InBox Γ fun i => V i ++ W i :=
  have ⟨_, _, _, hT, hP, hN, h⟩ := h; have ⟨_, _, _, hT', hP', hN', h'⟩ := h'
  ⟨_, _, _, hT.max hT', hP.max hP', hN.add hN', fun i => ⟨fun w hw => (List.mem_append.1 hw).elim
    (fun o => ⟨lt_max_of_lt_left ((h i).1 w o).1, lt_max_of_lt_left ((h i).1 w o).2⟩)
    fun o => ⟨lt_max_of_lt_right ((h' i).1 w o).1, lt_max_of_lt_right ((h' i).1 w o).2⟩,
    List.length_append.trans_le (Nat.add_le_add (h i).2 (h' i).2)⟩⟩

local_rules [le] InBox

theorem rows {L N : Γ.ι → ℕ} (t : ℕ) (hL : PBd Γ L) (hN : PBd Γ N)
    (e : ∀ i, (∀ w ∈ W i, w.tape < t ∧ w.pos < L i) ∧ (W i).length ≤ N i) : InBox Γ W :=
  ⟨_, _, _, .const t, hL, hN, e⟩

theorem row {L : Γ.ι → ℕ} (t : ℕ) (hL : PBd Γ L) : InBox Γ fun i => tapeRow t (L i) :=
  rows (t + 1) hL hL fun i => by simp [tapeRow]

end InBox

/-- The circuits are constructed in polynomial time, and their wires are bounded. -/
structure Wired (Γ : Ctx) (C : Γ.ι → Circ Wire) : Prop where
  poly : Poly Γ C
  box : InBox Γ fun i => (C i).wires

theorem Circ.wires_append {ι : Type} (C D : Circ ι) : (C ++ D).wires = C.wires ++ D.wires := List.flatMap_append

theorem Circ.mem_wires_append {ι : Type} {C D : Circ ι} {w : ι} : w ∈ (C ++ D).wires ↔ w ∈ C.wires ∨ w ∈ D.wires := by
  simp [wires]

theorem Circ.length_wires_adj {ι : Type} (C : Circ ι) : C.adj.wires.length ≤ 7 * C.wires.length := by
  induction C with
  | nil => exact le_rfl
  | cons g C ih =>
    have : (wires g.inv).length ≤ 7 * g.wires.length := by cases g <;> simp [wires, Gate.inv, Gate.wires] <;> omega
    rw [adj_cons, wires_append, show wires (g :: C) = g.wires ++ wires C from rfl, List.length_append,
      List.length_append]
    omega

theorem Circ.length_wires_on {ι κ : Type} (C : Circ ι) (e : ι → κ) : (C.on e).wires.length = C.wires.length := by
  rw [wires_on, List.length_map]

theorem Circ.length_wires_le {ι : Type} [Enc ι] (C : Circ ι) : C.wires.length ≤ leafCount C := by
  induction C with
  | nil => exact Nat.zero_le _
  | cons g C ih =>
    have : g.wires.length ≤ leafCount g := by
      cases g with
      | xor _ _ ins outs | ext _ _ ins outs =>
        have read := length_lt_leafCount ins
        have written := length_lt_leafCount outs
        change (ins ++ outs).length ≤ _ + (_ + (_ + (leafCount ins + leafCount outs)))
        rw [List.length_append]
        omega
      | ccx cs t =>
        have read := length_lt_leafCount cs
        change (cs ++ [t]).length ≤ _ + (_ + (_ + (leafCount cs + _)))
        rw [List.length_append, List.length_singleton]
        omega
      | _ => exact BinaryTree.size_pos _
    change (g.wires ++ wires C).length ≤ leafCount g + leafCount C
    rw [List.length_append]
    omega

/-- The size of a circuit on other wires. -/
theorem Circ.leafCount_on_le {ι κ : Type} [Enc ι] [Enc κ] {C : Circ ι} {e : ι → κ} {m : ℕ}
    (h : ∀ w ∈ C.wires, leafCount (e w) ≤ m) : leafCount (C.on e) ≤ leafCount C + C.wires.length * m := by
  induction C with
  | nil => exact Nat.le_add_right ..
  | cons g C ih =>
    obtain ⟨first, rest⟩ := List.forall_mem_append.1 (show ∀ w ∈ g.wires ++ wires C, leafCount (e w) ≤ m from h)
    have list (u : List ι) (hu : ∀ w ∈ u, leafCount (e w) ≤ m) : leafCount (u.map e) ≤ leafCount u + u.length * m :=
      (leafCount_le_mul (List.forall_mem_map.2 hu)).trans
        (by have := length_lt_leafCount u; rw [List.length_map]; omega)
    have gate : leafCount (g.map e) ≤ leafCount g + g.wires.length * m := by
      cases g with
      | xor _ _ ins outs | ext _ _ ins outs =>
        rw [Gate.wires, List.forall_mem_append] at first
        have read := list ins first.1
        have written := list outs first.2
        change _ + (_ + (_ + (leafCount (ins.map e) + leafCount (outs.map e)))) ≤
          _ + (_ + (_ + (leafCount ins + leafCount outs))) + (ins ++ outs).length * m
        rw [List.length_append, add_mul]; omega
      | ccx cs t =>
        rw [Gate.wires, List.forall_mem_append] at first
        have read := list cs first.1
        have written := list [t] first.2
        change _ + (_ + (_ + (leafCount (cs.map e) + leafCount ([t].map e)))) ≤
          _ + (_ + (_ + (leafCount cs + leafCount [t]))) + (cs ++ [t]).length * m
        rw [List.length_append, add_mul]; omega
      | h i | t i =>
        have wire := first i (.head _)
        change _ + leafCount (e i) ≤ _ + leafCount i + 1 * m
        omega
    have others := ih rest
    change leafCount (g.map e) + leafCount (on C e) ≤ leafCount g + leafCount C + (g.wires ++ wires C).length * m
    rw [List.length_append, add_mul]; omega

theorem Circ.mem_wires_adj {ι : Type} {C : Circ ι} {w : ι} (h : w ∈ C.adj.wires) : w ∈ C.wires := by
  induction C with
  | nil => exact h
  | cons g C ih =>
    rw [adj_cons, mem_wires_append] at h
    refine List.mem_append.2 (h.symm.imp (fun h => ?_) ih)
    cases g <;> simpa [wires, Gate.inv, Gate.wires] using h

namespace Wired

variable {Γ : Ctx} {C D : Γ.ι → Circ Wire}

theorem append (h : Wired Γ C) (h' : Wired Γ D) : Wired Γ fun i => C i ++ D i :=
  ⟨h.1.list_append h'.1, by simpa only [Circ.wires_append] using h.2.append h'.2⟩

theorem adj (h : Wired Γ C) : Wired Γ fun i => (C i).adj :=
  ⟨h.1.circ_adj, h.2.mono 7 fun _ => ⟨fun _ => Circ.mem_wires_adj, Circ.length_wires_adj _⟩⟩

/-- The inverse of `C`, then `D`, then `C`, which is written once. -/
theorem around (h : Wired Γ C) (h' : Wired Γ D) : Wired Γ fun i => (C i).adj ++ (D i ++ C i) :=
  have written : Poly Γ fun i => (C i).adj ++ (D i ++ C i) := h.1.share fun held =>
    have held := held.resize h.1.leafCount.weaken
    held.circ_adj.list_append (h'.1.weaken.list_append held)
  ⟨written, (h.adj.append (h'.append h)).2⟩

/-- `C`, which is written once, then `D`, then the inverse of `C`. -/
theorem undoing (h : Wired Γ C) (h' : Wired Γ D) : Wired Γ fun i => C i ++ (D i ++ (C i).adj) :=
  have written : Poly Γ fun i => C i ++ (D i ++ (C i).adj) := h.1.share fun held =>
    have held := held.resize h.1.leafCount.weaken
    held.list_append (h'.1.weaken.list_append held.circ_adj)
  ⟨written, (h.append (h'.append h.adj)).2⟩

local_rules [le] Wired

theorem tapes (h : Wired Γ C) {s t : ℕ} (hs : s < 4) (ht : t < 4) :
    Wired Γ fun i => (C i).on (Wire.tapes (retape s t)) :=
  have ⟨_, _, _, hT, hP, hN, e⟩ := h.2
  ⟨h.1.circ_retape s t, _, _, _, hT.add (.const 4), hP, hN, fun i => ⟨fun w hw => by
    simp only [Circ.wires_on, List.mem_map] at hw
    obtain ⟨v, hv, rfl⟩ := hw
    have := (e i).1 v hv
    simp only [Wire.tapes, retape]; split_ifs <;> omega, (Circ.length_wires_on ..).trans_le (e i).2⟩⟩

end Wired

theorem mem_wires_tapeGate {c fuel L s s' t w} (h : w ∈ Circ.wires [tapeGate c fuel L s s' t]) :
    w.tape < s + s' + t + 1 ∧ w.pos < L := by
  simp [Circ.wires, tapeGate, Gate.wires] at h
  obtain ⟨_, _, rfl | rfl⟩ | ⟨_, _, rfl⟩ := h <;> dsimp only <;> omega

theorem InBox.tapeGate {Γ : Ctx} {c : Γ.ι → BinaryTree} {fuel L : Γ.ι → ℕ} {s s' t : ℕ} (hL : PBd Γ L) :
    InBox Γ fun i => Circ.wires [tapeGate (c i) (fuel i) (L i) s s' t] :=
  rows _ hL (hL.mul (.const 3)) fun _ =>
    ⟨fun _ => mem_wires_tapeGate, by simp [Circ.wires, QL.tapeGate, Gate.wires]; omega⟩

/-- The basis state in which the first three tapes hold these strings. -/
@[expose] def rawTapes (x a b : List Bool) : Wire → Bool := fun w => ([x, a, b].getD w.tape []).getD w.pos false

theorem lay_eq_raw (x v : BinaryTree) : lay (tapes [x, v]) = rawTapes x.prefixCode v.prefixCode [] := by
  funext ⟨t, k⟩
  rcases t with _ | _ | _ | t <;> cases k <;> simp [lay, tapes, rawTapes, prefixCode]

theorem extend_raw {n : ℕ} (x : List Bool) (u : Fin n → Bool) :
    Function.extend (fun i : Fin n => Wire.mk 2 i) u (rawTapes x [] []) = rawTapes x [] (List.ofFn u) := by
  funext ⟨t, k⟩
  by_cases h : ∃ i : Fin n, Wire.mk 2 i = ⟨t, k⟩
  · obtain ⟨i, h⟩ := h
    rw [← h, Function.Injective.extend_apply fun _ _ e => Fin.ext (congrArg Wire.pos e)]
    simp [rawTapes]
  · rw [Function.extend_apply' _ _ _ h]
    rcases t with _ | _ | _ | t <;> simp [rawTapes]
    rw [dite_eq_right fun hk => h ⟨⟨k, hk⟩, rfl⟩]; rfl

/-- The bits that are encoded on the tape `s` are spread over the tape `t`. -/
theorem exists_unpack [Extra] [Phase] {Γ : Ctx} {n : Γ.ι → ℕ} (hn : PolyU Γ n)
    (hR : PBd Γ fun i => leafCount (List.finRange (n i))) {s t : ℕ} (hst : s ≠ t) {δ : Type} [Enc δ]
    {e : δ ≃ Bool} (b : ℕ) (hb : ∀ y : δ, leafCount y ≤ b) (he : Poly (.of δ) fun y => e y)
    (he' : Poly (.of Bool) fun y => e.symm y) :
    ∃ G : Γ.ι → Circ Wire, Wired Γ G ∧ (∀ i, (G i).WF) ∧ ∀ i (u : Fin (n i) → δ) (T : ℕ → List Bool),
      T s = (enc u).prefixCode → T t = [] → (G i).act (.ket fun w => (T w.tape).getD w.pos false) = .ket fun w =>
        (Function.update (Function.update T t (.ofFn fun k => e (u k))) s [] w.tape).getD w.pos false := by
  let L i := 2 * (leafCount (Enumeration.list : List (Fin (n i))) + n i * b)
  have hL : PolyU Γ L :=
    (Poly.const _).un_mul (((PolyEnum.fin hn).resize hR).un_leafCount.un_add (hn.un_mul (.const _)))
  have fit (i) (u : Fin (n i) → δ) : 2 * leafCount u ≤ L i + 1 := by
    have := leafCount_fun_le u fun j => hb (u j)
    simp only [Enumeration.card_fin, L] at *; omega
  obtain ⟨c, f, hc, hf, spreads⟩ := Poly.exists_answer (κ := Σ i, Fin (n i) → δ) (x := fun k => pad (L k.1) (enc k.2))
    (y := fun k => List.ofFn fun j => e (k.2 j)) (φ := (·.1)) hL (by simp [pad]) fun hl => by
      exact ((Poly.ofFn_fun (hl.val_parse.of_enc fun k => parse_pad (fit k.1 k.2))).list_map (f := fun _ y => e y)
        (he.call .var)).congr fun _ => List.map_ofFn
  obtain ⟨c', f', hc', hf', encodes⟩ := Poly.exists_answer (κ := Σ i, Fin (n i) → δ)
    (x := fun k => List.ofFn fun j => e (k.2 j)) (y := fun k => (enc k.2).prefixCode) (φ := (·.1))
      hn (by simp) fun hl => by
      exact .val_prefixCode (Poly.of_ofFn' (hl.un_length.congr fun _ => congrArg _ List.length_ofFn)
        ((hl.list_map (f := fun _ y => e.symm y) (he'.call .var)).congr fun _ => by simp [Function.comp_def]))
  refine ⟨fun i => [.xor (c i) (f i) (tapeRow s (L i)) (tapeRow t (n i)),
    .xor (c' i) (f' i) (tapeRow t (n i)) (tapeRow s (L i))], ⟨by poly [Poly.tapeRow],
        ((InBox.row s hL.bd).append (.row t hn.bd)).mono 2 fun i => by
          simp +contextual [Circ.wires, Gate.wires, or_imp]; omega⟩,
    fun i => by simp [wf_tapeRow hst, wf_tapeRow hst.symm], fun i u T hs ht => ?_⟩
  have len := length_prefixCode (enc u)
  have fits := fit i u
  rw [Circ.act_cons, Circ.act_cons, Circ.act_nil, Gate.act_xor_ket (wf_tapeRow hst),
    flip_tapeRow (y := .ofFn fun k => e (u k)) _ (by simp), Gate.act_xor_ket (wf_tapeRow hst.symm),
    flip_tapeRow (y := (enc u).prefixCode) _ (by unfold leafCount at fits; omega)]
  · congr; funext ⟨x, k⟩
    by_cases source : x = s
    · simp [source, hs, hst]
    · by_cases target : x = t <;> simp [source, target, ht, hst.symm]
  · rw [← encodes ⟨i, u⟩]
    congr 1
    exact List.ext_getElem (by simp [tapeRow]) fun k h h' => by simp [tapeRow, ht, show k < n i by simpa using h']
  · rw [← spreads ⟨i, u⟩]
    congr 1
    simp [tapeRow, pad, hs]

/-- The bits on the third tape, to which those on the wires `S i` have been added, are packed into the code of a
register. -/
theorem exists_pack [Extra] [Phase] {Γ : Ctx} {n : Γ.ι → ℕ} (hn : PolyU Γ n)
    (hR : PBd Γ fun i => leafCount (List.finRange (n i)))
    {S : Γ.ι → List Wire} (hS : Poly Γ S) (box : InBox Γ S) (hS' : ∀ i, (S i).length ≤ n i ∧ ∀ w ∈ S i, w.tape ≠ 2)
    {δ : Type} [Enc δ] {e : δ ≃ Bool} (b : ℕ) (hb : ∀ y : δ, leafCount y ≤ b) (he : Poly (.of δ) fun y => e y)
    (he' : Poly (.of Bool) fun y => e.symm y) :
    ∃ K : Γ.ι → Circ Wire, Wired Γ K ∧ (∀ i, (K i).WF) ∧ ∀ i x (u : Fin (n i) → δ),
      (K i).act (.ket (rawTapes x.prefixCode []
      (List.ofFn fun k => ((S i).map (lay (tapes [x]))).getD k false ^^ e (u k)))) =
        .ket (rawTapes x.prefixCode (enc u).prefixCode []) := by
  obtain ⟨G, hG, wG, spread⟩ := exists_unpack hn hR (s := 1) (t := 2) nofun b hb he he'
  let M i : Gate Wire := .xor .id 1 (S i) (tapeRow 2 (n i))
  have wM i : (M i).WF := ⟨nodup_tapeRow .., fun _ h h' => by
    obtain ⟨_, -, rfl⟩ := List.mem_map.1 h'; exact (hS' i).2 _ h rfl⟩
  have hM : Wired Γ fun i => [M i] := ⟨by poly [Poly.tapeRow],
    (box.append (.row 2 hn.bd)).mono 1 fun i => by simp [Circ.wires, M, Gate.wires]⟩
  refine ⟨_, hM.append hG.adj, fun i => Circ.wf_cons.2 ⟨wM i, (wG i).adj⟩, fun i x u => ?_⟩
  have unpacked : (G i).act (.ket (rawTapes x.prefixCode (enc u).prefixCode [])) =
      .ket (rawTapes x.prefixCode [] (.ofFn fun k => e (u k))) :=
    (spread i u ([x.prefixCode, (enc u).prefixCode, []].getD · []) rfl rfl).trans (congrArg _ (funext fun ⟨t, k⟩ => by
      rcases t with _ | _ | _ | t <;> simp [rawTapes]))
  rw [List.singleton_append, Circ.act_cons, Gate.act_xor_ket (wM i),
    flip_tapeRow (y := (S i).map (lay (tapes [x]))) _ (by simp [(hS' i).1]),
    ← (wG i).act_adj_act (.ket (rawTapes _ (enc u).prefixCode [])), unpacked]
  · congr; funext ⟨t, k⟩
    have := (hS' i).1
    rcases t with _ | _ | _ | t <;> simp [rawTapes]
    grind
  · rw [Eval.id.answer_eq, unbits_bits]
    refine List.map_congr_left fun ⟨t, k⟩ h => ?_
    have other : t ≠ 2 := (hS' i).2 _ h
    rcases t with _ | _ | _ | t <;> cases k <;> simp [rawTapes, lay, tapes, prefixCode] at other ⊢

theorem Wired.third {Γ : Ctx} {n : Γ.ι → ℕ} (hn : PolyU Γ n) {D : ∀ i, Circ (Fin (n i))}
    (hD : Poly Γ fun i => (D i).on fun k => UnaryNumber.mk k) (few : PBd Γ fun i => (D i).wires.length) :
    Wired Γ fun i => (D i).on fun k => ⟨2, k⟩ :=
  ⟨(hD.circ_on (e := fun _ k => Wire.mk 2 k.n) (by poly)).congr fun _ =>
    Circ.on_on .., .rows 3 hn.bd few fun i => ⟨fun w hw => by
      obtain ⟨k, -, rfl⟩ := List.mem_map.1 (Circ.wires_on .. ▸ hw)
      exact ⟨by simp, k.2⟩, (Circ.length_wires_on ..).le⟩⟩

theorem third_injective (n : ℕ) : Function.Injective fun i : Fin n => Wire.mk 2 i :=
  fun _ _ e => Fin.ext (congrArg Wire.pos e)

/-- Any list of gates on a register of qubits; the bits on the wires `S i` are added before and after. -/
theorem exists_impl_gates [Extra] [Phase] {Γ : Ctx} {n : Γ.ι → ℕ} (hn : PolyU Γ n) {D : ∀ i, Circ (Fin (n i))}
    (hR : PBd Γ fun i => leafCount (List.finRange (n i))) (hD : Poly Γ fun i => (D i).on fun k => UnaryNumber.mk k)
    (wf : ∀ i, (D i).WF) {S : Γ.ι → List Wire} (hS : Poly Γ S) (box : InBox Γ S)
    (few : PBd Γ fun i => (D i).wires.length) (hS' : ∀ i, (S i).length ≤ n i ∧ ∀ w ∈ S i, w.tape ≠ 2) {δ : Type} [Enc δ]
    [Fintype δ] {e : δ ≃ Bool} (b : ℕ) (hb : ∀ y : δ, leafCount y ≤ b) (he : Poly (.of δ) fun y => e y)
    (he' : Poly (.of Bool) fun y => e.symm y) :
    ∃ C : Γ.ι → Circ Wire, Wired Γ C ∧ (∀ i, (C i).WF) ∧ ∀ i x (E : (Fin (n i) → δ) ≃ (Fin (n i) → Bool)),
      (∀ u k, E u k = (((S i).map (lay (tapes [x]))).getD k false ^^ e (u k))) →
      Impl (C i) x ((gatesOp (D i)).submatrix E E) := by
  obtain ⟨K, hK, wK, key⟩ := exists_pack hn hR hS box hS' b hb he he'
  refine ⟨_, hK.around (.third hn hD few),
    fun i => by simp [(wK i).adj, (wf i).on (third_injective _), wK], fun i x E hE u => ?_⟩
  have key (u) := (funext (hE u) : E u = _) ▸ key i x u
  simp only [lay_eq_raw, Circ.act_append, ← key u, (wK i).act_adj_act]
  rw [← extend_raw, (wf i).act_on_ket (third_injective _), ← E.sum_comp]
  simp only [extend_raw, map_sum, map_smul, key, submatrix_apply]

/-! ## The wires are numbered -/

/-- The first `P` wires of the second tape, of the first tape, and of `T` further tapes. -/
@[expose]
def wireRow (T P : ℕ) : List Wire := tapeRow 1 P ++ (tapeRow 0 P ++ (List.range T).flatMap fun t => tapeRow (t + 2) P)

theorem mem_wireRow {T P : ℕ} {w : Wire} : w ∈ wireRow T P ↔ w.tape < T + 2 ∧ w.pos < P := by
  obtain ⟨_ | _ | t, k⟩ := w <;> simp [wireRow, tapeRow]

theorem nodup_wireRow (T P : ℕ) : (wireRow T P).Nodup :=
  (nodup_tapeRow 1 P).append ((nodup_tapeRow 0 P).append (List.nodup_flatMap.2 ⟨fun _ _ => nodup_tapeRow ..,
      List.nodup_range.imp fun h => (wf_tapeRow (c := nil) (fuel := 0) (by omega)).2⟩)
    (by simp +contextual [tapeRow, List.disjoint_left])) (by simp +contextual [tapeRow, List.disjoint_left])

theorem length_wireRow (T P : ℕ) : (wireRow T P).length = (T + 2) * P := by simp [wireRow, tapeRow]; ring

/-- The place of the first wire of each tape. -/
@[expose] def offsets (T P : ℕ) : List UnaryNumber := ⟨P⟩ :: ⟨0⟩ :: (List.range T).map fun t => ⟨(t + 2) * P⟩

/-- The place of a wire. -/
@[expose] def wireIdx (T P : ℕ) (w : Wire) : ℕ := w.pos + ((offsets T P)[w.tape]?.getD ⟨0⟩).n

theorem getElem?_wireIdx {T P : ℕ} {w : Wire} (h : w.tape < T + 2 ∧ w.pos < P) :
    (wireRow T P)[wireIdx T P w]? = some w := by
  obtain ⟨_ | _ | t, k⟩ := w
  · simp [wireRow, wireIdx, offsets, tapeRow, List.getElem?_append, h.2]
  · simp [wireRow, wireIdx, offsets, tapeRow, List.getElem?_append, h.2]
  have ht : t < T := by have : t + 1 + 1 < T + 2 := h.1; omega
  have hk : k < P := h.2
  have key : ∀ T, t < T → ((List.range T).flatMap fun t => tapeRow (t + 2) P)[k + t * P]? = some ⟨t + 2, k⟩ := by
    intro T hT
    induction T with
    | zero => omega
    | succ T ih =>
      have len : ((List.range T).flatMap fun t => tapeRow (t + 2) P).length = T * P := by simp [tapeRow]
      rw [List.range_succ, List.flatMap_append]
      obtain h | rfl := Nat.lt_succ_iff_lt_or_eq.1 hT
      · rw [List.getElem?_append_left (by rw [len]; nlinarith), ih h]
      · rw [List.getElem?_append_right (by omega), len]; simp [tapeRow, hk]
  have place : wireIdx T P ⟨t + 1 + 1, k⟩ = P + (P + (k + t * P)) := by simp [wireIdx, offsets, ht]; ring
  have len s : (tapeRow s P).length = P := by simp [tapeRow]
  rw [place, wireRow, List.getElem?_append_right (by simp [len]), len, Nat.add_sub_cancel_left,
    List.getElem?_append_right (by simp [len]), len, Nat.add_sub_cancel_left, key T ht]

theorem Poly.wireRow {Γ : Ctx} {T P : Γ.ι → ℕ} (hT : PolyU Γ T) (hP : PolyU Γ P) :
    Poly Γ fun i => wireRow (T i) (P i) :=
  have further := map_range (f := fun i t => QL.tapeRow (t + 2) (P i)) hT
    (map_range hP.weaken (wire_mk (un_succ (un_succ (un_n var.weaken))) var))
  (hP.tapeRow 1).list_append ((hP.tapeRow 0).list_append (further.list_flatten.congr fun _ => List.flatMap_def.symm))

/-- The contents of some wires when the input register holds `x`. -/
theorem Poly.map_lay {Γ : Ctx} {S : Γ.ι → List Wire} {x : Γ.ι → BinaryTree} (hS : Poly Γ S) (hx : Poly Γ x) :
    Poly Γ fun i => (S i).map (lay (tapes [x i])) := by
  have content (x : BinaryTree) (w : Wire) :
      (if enc (UnaryNumber.mk w.tape) = .nil then x.prefixCode[w.pos]?.getD false else false) =
      lay (tapes [x]) w := by
    rcases w with ⟨_ | _, _ | _⟩ <;> simp [lay, tapes, ofUnary_zero, ofUnary_succ, prefixCode]
  refine (hx.val_prefixCode.let_ (β := fun _ => List Bool) (f := fun i l => (S i).map fun w =>
    if enc (UnaryNumber.mk w.tape) = .nil then l[w.pos]?.getD false else false) (hS.weaken.list_map ?_)).congr
    fun _ => List.map_congr_left fun _ _ => content ..
  exact ((Wire.polyU_tape var).enc.val_eq_nil.ite' ((var.weaken.list_getElem?_un (Wire.polyU_pos var)).option_getD
    (const _)) (const _)).bool_small

theorem lay_eq_extend (T : ℕ) {b : ℕ} (x : BinaryTree) {v : BinaryTree} (hv : 2 * v.size ≤ b + 1) : lay (tapes [x, v]) =
    Function.extend (wireRow T b).get (fun i => lay (tapes [x]) ((wireRow T b).get i) ^^ v.prefixCode.getD i false)
    (lay (tapes [x])) := by
  have len := length_prefixCode v
  have out {k} (h : b ≤ k) : v.prefixCode.getD k false = false := by simp [show v.prefixCode.length ≤ k by omega]
  have same (w : Wire) (h : w.tape ≠ 1 ∨ b ≤ w.pos) : lay (tapes [x, v]) w = lay (tapes [x]) w := by
    obtain ⟨_ | _ | t, k⟩ := w
    exacts [rfl, (out (by simpa using h)).trans (getD_prefixCode_nil k).symm, rfl]
  funext w
  by_cases h : ∃ i, (wireRow T b).get i = w
  · obtain ⟨⟨i, hi'⟩, rfl⟩ := h
    rw [(List.nodup_iff_injective_get.1 (nodup_wireRow T b)).extend_apply]
    rcases lt_or_ge i b with hi | hi
    · have : (wireRow T b).get ⟨i, hi'⟩ = ⟨1, i⟩ := by simp [wireRow, tapeRow, hi]
      rw [this]
      exact ((congrArg (· ^^ v.prefixCode.getD i false) (getD_prefixCode_nil i)).trans (Bool.false_xor _)).symm
    · rw [out hi, Bool.xor_false]
      refine same _ ?_
      have : (wireRow T b).get ⟨i, hi'⟩ ∈ tapeRow 0 b ++ (List.range T).flatMap fun t => tapeRow (t + 2) b := by
        simp only [wireRow, List.get_eq_getElem]
        rw [List.getElem_append_right (by simpa [tapeRow])]; exact List.getElem_mem _
      generalize (wireRow T b).get _ = w at this
      simp only [tapeRow, List.mem_append, List.mem_flatMap, List.mem_map] at this
      obtain ⟨_, -, rfl⟩ | ⟨_, -, _, -, rfl⟩ := this <;> simp
  · rw [Function.extend_apply' _ _ _ h]
    exact same _ (by_contra fun c => h (List.mem_iff_get.1 (mem_wireRow.2 (by omega))))

/-- A circuit on some of the wires, seen on these wires alone. -/
theorem Circ.act_of_on [Extra] {ι κ B : Type} [DecidableEq ι] [DecidableEq κ] [Fintype B] {C : Circ ι}
    {e : ι → κ} (he : e.Injective) {u : ι → Bool} {y : κ → Bool} {c : B → ℂ} {v : B → ι → Bool}
    (h : (C.on e).act (.ket (Function.extend e u y)) = ∑ b, c b • .ket (Function.extend e (v b) y)) :
    C.act (.ket u) = ∑ b, c b • .ket (v b) := by
  funext z
  simpa [act_on_extend he, Amp.ket_extend he, congrFun (Amp.ket_extend he _ y)] using congrFun h (Function.extend e z y)

/-- A circuit on tapes is a circuit on numbered wires. -/
theorem Poly.exists_flat [Extra] [Phase] {Γ : Ctx} {C : Γ.ι → Circ Wire} (hC : Poly Γ C) (wf : ∀ i, (C i).WF)
    {T P : Γ.ι → ℕ} (hT : PolyU Γ T) (hP : PolyU Γ P) (pos : ∀ i, 0 < P i) (few : PBd Γ fun i => (C i).wires.length)
    (box : ∀ i, ∀ w ∈ (C i).wires, w.tape < T i + 2 ∧ w.pos < P i) :
    ∃ D : ∀ i, Circ (Fin (QL.wireRow (T i) (P i)).length),
      PolyU Γ (fun i => (QL.wireRow (T i) (P i)).length) ∧ (Poly Γ fun i => (D i).on fun k => UnaryNumber.mk k) ∧
      (∀ i, (D i).WF) ∧ (∀ i, (D i).wires.length = (C i).wires.length) ∧
      ∀ i, (D i).on (QL.wireRow (T i) (P i)).get = C i := by
  have hN : PolyU Γ fun i => (QL.wireRow (T i) (P i)).length :=
    (hT.un_succ.un_succ.un_mul hP).congr fun i => congrArg _ (length_wireRow ..).symm
  have nonempty : ∀ i, NeZero (QL.wireRow (T i) (P i)).length := fun i =>
    ⟨by rw [length_wireRow]; exact (Nat.mul_pos (Nat.succ_pos _) (pos i)).ne'⟩
  have get {i w} (hw : w ∈ (C i).wires) := List.getElem?_eq_some_iff.1 (getElem?_wireIdx (box i w hw))
  have key i : ∀ w ∈ (C i).wires, (QL.wireRow (T i) (P i)).get (.ofNat _ (wireIdx (T i) (P i) w)) = w := fun w hw => by
    simpa [Fin.ofNat, Nat.mod_eq_of_lt (get hw).1] using (get hw).2
  have hO : Poly Γ fun i => offsets (T i) (P i) := cons hP ((const _).cons
    (map_range (f := fun i t => UnaryNumber.mk ((t + 2) * P i)) hT (var.un_n.un_succ.un_succ.un_mul hP.weaken)))
  let number i (l : List UnaryNumber) (w : Wire) : UnaryNumber :=
    ⟨(w.pos + (l[w.tape]?.getD ⟨0⟩).n) % (QL.wireRow (T i) (P i)).length⟩
  have numbered : Poly Γ fun i => (C i).on (number i (offsets (T i) (P i))) := by
    refine hO.let_ (β := fun _ => Circ UnaryNumber) (f := fun i l => (C i).on (number i l)) (hC.weaken.circ_on ?_)
    refine (un_add (Wire.polyU_pos var)
      (un_n ((var.weaken.list_getElem?_un (Wire.polyU_tape var)).option_getD (const ⟨0⟩)))).congr fun p => ?_
    beta_reduce
    rw [p.1.2.2]
    exact congrArg _ (Nat.mod_eq_of_lt (get p.2.2).1).symm
  have short : PBd Γ fun i => QL.leafCount ((C i).on (number i (offsets (T i) (P i)))) :=
    (hC.leafCount.add (few.mul hN.bd)).of_le fun i =>
      Circ.leafCount_on_le fun w _ => (size_ofUnary _).trans_le (Nat.mod_lt _ (NeZero.pos _))
  exact ⟨fun i => (C i).on fun w => .ofNat _ (wireIdx (T i) (P i) w), hN,
    (numbered.resize short).congr fun i => by rw [Circ.on_on]; rfl,
    fun i => (wf i).on_of_wires (key i), fun i => Circ.length_wires_on .., fun i => Circ.on_on_of_wires (key i)⟩

end QL
