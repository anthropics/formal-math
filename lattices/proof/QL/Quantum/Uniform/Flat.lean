/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.Uniform.Runs

/-! # A circuit that prepares a state, on numbered wires and as a job; short trees as a register -/

public section

namespace QL

open Crypto Matrix QL.BinaryTree

/-- The list `S i` names the wires of `D i` that may hold a part of the input. -/
structure InputWires (Γ : Ctx) {n : Γ.ι → ℕ} (D : ∀ i, Circ (Fin (n i))) (S : Γ.ι → List Wire) : Prop where
  poly : Poly Γ S
  box : InBox Γ S
  few : PBd Γ fun i => (D i).wires.length
  short : PBd Γ fun i => leafCount (List.finRange (n i))
  fits : ∀ i, (S i).length ≤ n i ∧ ∀ w ∈ S i, w.tape ≠ 2

theorem filled_tapeRow {t L : ℕ} : Lined.Filled (tapeRow t L) := by
  rintro d ⟨t', k⟩ j u hu ⟨tape, pos⟩
  simp only [tapeRow, List.getElem?_map, Option.map_eq_some_iff, List.getElem?_eq_some_iff, List.getElem_range,
    List.length_range] at hu ⊢
  obtain ⟨_, ⟨lt, rfl⟩, rfl⟩ := hu
  obtain rfl : t = t' := tape
  obtain rfl : j = k + d := pos
  exact ⟨by omega, _, ⟨by omega, rfl⟩, by simp⟩

theorem filled_wireRow {T P : ℕ} : Lined.Filled (wireRow T P) :=
  filled_tapeRow.append (filled_tapeRow.append (.flatMap (fun _ => filled_tapeRow) _))

/-- A circuit on tapes, on the wires `e i 0`, `e i 1`, …: these begin with `b i + 1` wires of the second tape and
contain as many of the first. -/
theorem QCtx.Ok.flat [Extra] [Phase] {Q : QCtx} (hQ : Q.Ok) {C : Q.par.ι → Circ Wire} (h : Wired Q.par C)
    (wf : ∀ i, (C i).WF) {b : Q.all.ι → ℕ} (hb : PBd Q.all b) :
    ∃ (n : Q.par.ι → ℕ) (D : ∀ i, Circ (Fin (n i))) (e : ∀ i, Fin (n i) → Wire),
      PolyU Q.par n ∧ (Poly Q.par fun i => (D i).on fun k => UnaryNumber.mk k) ∧ (∀ i, (D i).WF) ∧
      (∃ S, InputWires Q.par D S ∧ ∀ i x, List.ofFn (lay (tapes [x]) ∘ e i) = (S i).map (lay (tapes [x]))) ∧
      (∀ i, (e i).Injective ∧ (D i).on (e i) = C i) ∧ (∀ i, Lined.Closed (e i)) ∧ ∀ j, 2 * b j ≤ n (Q.π j) + 1 ∧
        (∀ k < 2 * b j, ⟨0, k⟩ ∈ Set.range (e (Q.π j))) ∧ ∀ x v : BinaryTree, v.size ≤ b j → lay (tapes [x, v]) =
          Function.extend (e _) (fun k => lay (tapes [x]) (e (Q.π j) k) ^^ v.prefixCode.getD k false)
          (lay (tapes [x])) := by
  obtain ⟨hC, _, _, _, hT, hP, few, box⟩ := h
  obtain ⟨T, hT, leT⟩ := hQ.unary _ hT
  obtain ⟨_, hb, le⟩ := hQ.exists_bd ((PBd.const 2).mul hb)
  obtain ⟨b', hb', leP⟩ := hQ.unary _ (hP.max hb)
  replace few := few.of_le fun i => (box i).2
  obtain ⟨D, hN, hD, wf, len, on⟩ := hC.exists_flat wf hT hb'.un_succ (fun _ => Nat.succ_pos _) few fun i w hw => by
    have inside := (box i).1 w hw
    have tapes := leT i
    have positions := leP i
    omega
  obtain ⟨l, hl, lg⟩ := hQ.exists_lg hN.bd
  have hW := Poly.wireRow hT hb'.un_succ
  have fit j : 2 * b j ≤ b' (Q.π j) := by
    have register := le j
    have positions := leP (Q.π j)
    omega
  let S i := (wireRow (T i) (b' i + 1)).map fun w => if enc (UnaryNumber.mk w.tape) = nil then w else ⟨1, 0⟩
  have box : InBox Q.par S := by
    refine .rows 2 hb'.un_succ.bd hN.bd fun i => ⟨List.forall_mem_map.2 fun w hw => ?_, by simp [S]⟩
    have := mem_wireRow.1 hw
    rcases w with ⟨_ | _, _⟩ <;> simp [ofUnary_zero, ofUnary_succ] at this ⊢
    omega
  have short : PBd Q.par fun i => leafCount (List.finRange (wireRow (T i) (b' i + 1)).length) :=
    ((hN.bd.mul (((PBd.const 2).mul hl).add (.const 1))).add (.const 1)).of_le fun i =>
      (leafCount_le_mul (u := List.finRange _) fun k _ => leafCount_nat_le_of_lt (k.2.trans (lg i))).trans_eq
        (by rw [List.length_finRange])
  have input : InputWires Q.par D S :=
    { poly := hW.list_map ((Wire.polyU_tape .var).enc.val_eq_nil.ite' .var (.const _)), box, short
      few := few.of_le fun i => (len i).le
      fits i := ⟨by simp [S], List.forall_mem_map.2 fun w _ =>
        by rcases w with ⟨_ | _, _⟩ <;> simp [ofUnary_zero, ofUnary_succ]⟩ }
  refine ⟨_, D, fun _ => List.get _, hN, hD, wf, ⟨S, input, fun i x => ?_⟩,
    fun i => ⟨List.nodup_iff_injective_get.1 (nodup_wireRow ..), on i⟩, fun _ => filled_wireRow.closed,
    fun j => ⟨(fit j).trans (by simp [wireRow, tapeRow]; omega), fun k hk => List.mem_iff_get.1 (mem_wireRow.2 ?_),
      fun x v hv => lay_eq_extend _ _ (by have := fit j; omega)⟩⟩
  · rw [List.map_map, ← List.ofFn_getElem_eq_map]
    refine congrArg _ (funext fun k => ?_)
    change lay _ (List.get _ k) = lay _ (if enc (UnaryNumber.mk (List.get _ k).tape) = nil then List.get _ k else _)
    rcases List.get _ k with ⟨_ | _, _ | _⟩ <;> simp [ofUnary_zero, ofUnary_succ, lay, tapes, prefixCode]
  · have := fit j
    exact ⟨Nat.succ_pos _, by dsimp only; omega⟩

theorem parse_ofFn {n : ℕ} {v : BinaryTree} (h : 2 * v.size ≤ n + 1) :
    parse (List.ofFn fun i : Fin n => v.prefixCode.getD i false) = v :=
  (congrArg parse (List.ext_getElem (by simp [pad]) (by simp [pad]))).trans (parse_pad h)

theorem prefixCode_injective {W : Type} [Enc W] [Enc.Injective W] {n : ℕ} (h : ∀ w : W, 2 * leafCount w ≤ n + 1) :
    Function.Injective fun (w : W) (i : Fin n) => (enc w).prefixCode.getD i false := fun w w' e =>
  Enc.Injective.inj
    ((parse_ofFn (h w)).symm.trans ((congrArg (fun u => parse (List.ofFn u)) e).trans (parse_ofFn (h w'))))

theorem prefixCode_injective_of_fit {W : Type} [Enc W] [Enc.Injective W] {n : ℕ} (h : ∀ w : W, 2 * leafCount w ≤ n + 1)
    {m : Fin n → Bool} : Function.Injective fun (w : W) (i : Fin n) => m i ^^ (enc w).prefixCode.getD i false :=
  fun _ _ e => prefixCode_injective h (funext fun i => Bool.xor_right_inj.1 (congrFun e i))

/-- The gate that adds a given string to all wires. -/
theorem flip_quote {n : ℕ} (m : Fin n → Bool) :
    Gate.flip (quote (enc (List.ofFn m))) 1 [] (List.finRange n) = fun u i => u i ^^ m i := by
  funext u i
  rw [Gate.flip, Eval.quote.answer_eq, enc_bits, unbits_bits]
  simp

/-- The trees of size at most `n + 1`. -/
abbrev Trees (n : ℕ) : Type := {v : BinaryTree // v.size ≤ n + 1}

noncomputable instance {n : ℕ} : Fintype (Trees n) :=
  have := Finite.of_injective (fun v : Trees n => store (2 * n + 1) v.1) fun v w e => Subtype.ext
    ((load_store (by have := v.2; omega)).symm.trans ((congrArg load e).trans (load_store (by have := w.2; omega))))
  .ofFinite _

/-- A gate writes the content `m j` of the wires at the beginning, and erases it at the end. -/
theorem exists_job [Phase] {Q : QCtx} (hQ : Q.Ok) {n : Q.par.ι → ℕ} {D : ∀ i, Circ (Fin (n i))}
    {m : ∀ j, Fin (n (Q.π j)) → Bool} (hn : PolyU Q.par n) (hD : Poly Q.par fun i => (D i).on fun k => UnaryNumber.mk k)
    {S : Q.par.ι → List Wire} (hS : Poly Q.par S)
    (hm : ∀ j, List.ofFn (m j) = (S (Q.π j)).map (lay (tapes [Q.all.inp j]))) :
    ∃ G : ∀ j, Gate (Fin (n (Q.π j))), (Poly Q.all fun j => Job.mk _ (G j :: D _ ++ [G j])) ∧
      ∀ j, (G j).WF ∧ (G j).op = funMatrix fun u i => u i ^^ m j i := by
  have hn' : PolyU Q.all _ := hQ.poly hn
  let G j : Gate (Fin (n (Q.π j))) := .xor (.quote (enc (List.ofFn (m j)))) 1 [] (List.finRange _)
  have hm := ((hQ.poly hS).map_lay ⟨.inp, hQ.inp⟩).congr fun j => (hm j).symm
  have hG : Poly Q.all fun j => (G j).map fun k => UnaryNumber.mk k.1 :=
    (Poly.gate_xor (v := fun j => .quote (enc (List.ofFn (m j)))) (PolyT.cons (.const _) hm)
      (.const (UnaryNumber.mk 1)) .nil
      hn'.un_range).congr fun _ => by simp [G, Gate.map, ← List.map_coe_finRange_eq_range]
  exact ⟨G, (hn'.mk (((hG.cons (hQ.poly hD)).list_append (hG.cons .nil)).congr fun _ => by simp [Circ.on])).of_enc
    fun j => (Job.raw_eq ⟨_, G j :: D _ ++ [G j]⟩).symm,
    fun j => ⟨⟨List.nodup_finRange _, List.disjoint_nil_left _⟩, congrArg funMatrix (flip_quote _)⟩⟩

end QL
