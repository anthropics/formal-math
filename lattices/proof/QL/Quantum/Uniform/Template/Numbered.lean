/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.Uniform.Holes.Op
public import QL.Quantum.Ops.Calls.Law
import QL.Quantum.Uniform.Rules
public import QL.Comb.List.Basic

/-! # A uniform template on numbered wires -/

public section

namespace QL

open Crypto Matrix Ket QL.BinaryTree

/-- The number of wires, which are laid out in rows of length `B.2`. -/
@[expose] def Hole.area (B : UnaryNumber × UnaryNumber) : ℕ := B.1.n

/-- The number of full rows. -/
@[expose] def Hole.rows (B : UnaryNumber × UnaryNumber) : ℕ := B.1.n / B.2.n

private theorem Hole.le_area {B : UnaryNumber × UnaryNumber} {t : ℕ} (ht : t < rows B) : B.2.n * t + B.2.n ≤ area B :=
  (Nat.mul_le_mul_left _ ht).trans (Nat.mul_div_le ..)

theorem Poly.hole_area {Γ : Ctx} {B : Γ.ι → UnaryNumber × UnaryNumber} (hB : Poly Γ B) :
    PolyU Γ fun i => Hole.area (B i) :=
  hB.fst.un_n

/-- The content of these tapes at the beginning: the input is on the second tape. -/
@[expose] def Hole.seed (B : UnaryNumber × UnaryNumber) (x : BinaryTree) : Fin (Hole.area B) → Bool :=
  fun k => lay (tapes [nil, x]) ⟨k / B.2.n, k % B.2.n⟩

theorem Poly.hole_seed_list {Γ : Ctx} {B : Γ.ι → UnaryNumber × UnaryNumber} {x : Γ.ι → BinaryTree} (hB : Poly Γ B)
    (hx : Poly Γ x) :
    Poly Γ fun i => List.ofFn (Hole.seed (B i) (x i)) := by
  refine resize ?_ ((((PBd.const 2).mul hB.hole_area.bd).add (.const 1)).of_le fun _ =>
    (leafCount_bits_le _).trans (by simp))
  refine (list_pad hB.hole_area ((list_replicate hB.snd.un_n (const false)).list_append
    (list_take_un hB.snd.un_n hx.val_prefixCode)) (const false)).congr fun i => congrArg _ (funext fun k => ?_)
  change _ = lay _ ⟨k / (B i).2.n, k % (B i).2.n⟩
  obtain zero | pos := (B i).2.n.eq_zero_or_pos
  · rw [zero, Nat.div_zero]
    exact .trans (by simp) (getD_prefixCode_nil _).symm
  have lt := Nat.mod_lt k pos
  have e := Nat.div_add_mod k (B i).2.n
  generalize (k : ℕ) / (B i).2.n = t, (k : ℕ) % (B i).2.n = s at *
  rw [← e]
  rcases t with _ | _ | t
  · exact .trans (by simp [List.getElem?_append_left, lt]) (getD_prefixCode_nil s).symm
  · simp [lay, tapes, List.getElem?_append_right, lt]
  · refine .trans ?_ (getD_prefixCode_nil s).symm
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp [mul_add]; omega)]; rfl

@[extract_inline, extract_light]
theorem Poly.hole_seed {Γ : Ctx} {B : Γ.ι → UnaryNumber × UnaryNumber} {x : Γ.ι → BinaryTree} (hB : Poly Γ B)
    (hx : Poly Γ x) :
    Poly Γ fun i => Hole.seed (B i) (x i) :=
  (of_ofFn' hB.hole_area (hB.hole_seed_list hx)).resize
    (((PolyEnum.fin hB.hole_area).leafCount.add (hB.hole_area.bd.mul (.const 2))).of_le fun i => by
      simpa using leafCount_fun_le (b := 2) (Hole.seed (B i) (x i)) fun j => by cases Hole.seed _ _ j <;>
        simp [QL.leafCount])

/-- Templates on `n` wires and `r` registers, with `c` calls and `(N + 1) · poly` steps. -/
structure HFlat (Γ : Ctx) [mode : HMode] [ph : Phase] (a o N c r n : Γ.ι → ℕ) (D : ∀ i, HCirc (Fin (n i)) (Fin (r i))) :
    Prop where
  wires : PolyU Γ n
  regs : PolyU Γ r
  poly : Poly Γ fun i => (D i).on (fun k => UnaryNumber.mk k) fun k => UnaryNumber.mk k
  cost : Γ.Bdd fun i m => (D i).cost ≤ (N i + 1) * m
  wf : ∀ i, (D i).WF (a i) (o i)
  calls : ∀ i, (D i).calls ≤ c i

section Grid

open Hole

variable {ι κ ρ σ : Type} {a o : ℕ}

private theorem HGate.exists_map {g : HGate κ σ} {e : ι → κ} {f : ρ → σ} (he : ∀ w ∈ g.named, ∃ i, e i = w)
    (hf : ∀ k ∈ g.regs, ∃ s, f s = k) : ∃ g', map e f g' = g := by
  have two {l l' : List κ} (h : ∀ w ∈ l ++ l', ∃ i, e i = w) :
      (∃ u : List ι, u.map e = l) ∧ ∃ u : List ι, u.map e = l' :=
    (List.forall_mem_append.1 h).imp List.exists_map_eq List.exists_map_eq
  rcases g with (i | i | ⟨c, fuel, ins, outs⟩ | ⟨x, b, ins, outs⟩ | ⟨cs, t⟩) | ⟨b, ins, outs, r, k⟩ | ⟨r, t⟩ |
    ⟨t, r, r'⟩
  · obtain ⟨i, rfl⟩ := he i (.head _); exact ⟨gate (.h i), rfl⟩
  · obtain ⟨i, rfl⟩ := he i (.head _); exact ⟨gate (.t i), rfl⟩
  · obtain ⟨⟨u, rfl⟩, v, rfl⟩ := two he; exact ⟨gate (.xor c fuel u v), rfl⟩
  · obtain ⟨⟨u, rfl⟩, v, rfl⟩ := two he; exact ⟨gate (.ext x b u v), rfl⟩
  · obtain ⟨u, rfl⟩ := (two he).1
    obtain ⟨i, rfl⟩ := he t (by simp [named, Gate.wires])
    exact ⟨ccx u i, rfl⟩
  · obtain ⟨⟨u, rfl⟩, v, rfl⟩ := two he
    obtain ⟨s, rfl⟩ := hf r (.head _)
    exact ⟨call b u v s k, rfl⟩
  · obtain ⟨i, rfl⟩ := he t (.head _)
    obtain ⟨s, rfl⟩ := hf r (.head _)
    exact ⟨zero s i, rfl⟩
  · obtain ⟨i, rfl⟩ := he t (.head _)
    obtain ⟨s, rfl⟩ := hf r (.head _)
    obtain ⟨s', rfl⟩ := hf r' (.tail _ (.head _))
    exact ⟨swap i s s', rfl⟩

theorem HCirc.WF.of_on [HMode] [Phase] {C : HCirc ι ρ} {e : ι → κ} {f : ρ → σ} (h : (C.on e f).WF a o) :
    C.WF a o := fun b hb g hg => by
  have := h _ (List.mem_map_of_mem hb) _ (List.mem_map_of_mem hg)
  have dis {l l' : List ι} (h : (l.map e).Disjoint (l'.map e)) : l.Disjoint l' :=
    fun _ m m' => h (List.mem_map_of_mem m) (List.mem_map_of_mem m')
  rcases g with g | ⟨b, ins, outs, r⟩ | ⟨r, t⟩ | ⟨t, r, r'⟩
  · exact Circ.WF.of_on (C := [g]) (List.forall_mem_singleton.2 this) g (.head _)
  · obtain ⟨allowed, hi, ho, ins, outs, disjoint⟩ := this
    exact ⟨allowed, by simpa using hi, by simpa using ho, .of_map e ins, .of_map e outs, dis disjoint⟩
  · exact this
  · exact ⟨this.1, fun h => this.2 (congrArg f h)⟩

/-- The first `B.2` wires of the first tapes. -/
@[expose] def Hole.grid (B : UnaryNumber × UnaryNumber) (k : Fin (Hole.area B)) : Wire := ⟨k / B.2.n, k % B.2.n⟩

theorem Hole.grid_injective (B : UnaryNumber × UnaryNumber) : (grid B).Injective := fun k l e => Fin.ext <| by
  rw [← Nat.div_add_mod k B.2.n, ← Nat.div_add_mod l B.2.n]
  exact congrArg (fun w : Wire => B.2.n * w.tape + w.pos) e

theorem Hole.grid_mk {B : UnaryNumber × UnaryNumber} {t k : ℕ} (ht : t < rows B) (hk : k < B.2.n) :
    ∃ h, grid B ⟨B.2.n * t + k, h⟩ = ⟨t, k⟩ :=
  ⟨(Nat.add_lt_add_left hk _).trans_le (le_area ht), by
    simp [grid, Nat.mul_add_div (show 0 < B.2.n by omega), Nat.div_eq_of_lt hk, Nat.mod_eq_of_lt hk]⟩

theorem HCirc.exists_grid {C : HCirc Wire UnaryNumber} {B : UnaryNumber × UnaryNumber} {r : ℕ}
    (hB : C.All fun g => ∀ w ∈ g.named, w.tape < Hole.rows B ∧ w.pos < B.2.n)
    (hr : C.All fun g => ∀ k ∈ g.regs, k.n < r) :
    ∃ D : HCirc (Fin (Hole.area B)) (Fin r), D.on (grid B) (fun k => UnaryNumber.mk k) = C := by
  refine List.exists_map_eq fun b hb => ?_
  refine (List.exists_map_eq (l := b.2) fun g hg =>
    HGate.exists_map (e := grid B) (f := fun k : Fin r => UnaryNumber.mk k)
    (fun w hw => ?_) fun k hk => ⟨⟨k.n, hr b hb g hg k hk⟩, rfl⟩).elim fun l e => ⟨(b.1, l), Prod.ext rfl e⟩
  exact ⟨_, (grid_mk (hB b hb g hg w hw).1 (hB b hb g hg w hw).2).2⟩

theorem Hole.prefixCode_prefix_grid {B : UnaryNumber × UnaryNumber} {t : ℕ} (ht : t < rows B) {T : ℕ → BinaryTree}
    (h : 2 * (T t).size ≤ B.2.n) :
    (T t).prefixCode <+: (List.ofFn fun k => lay T (grid B k)).drop (B.2.n * t) := by
  have := length_prefixCode (T t)
  have le := le_area ht
  refine List.prefix_iff_getElem.2 ⟨by simp; omega, fun k hk => ?_⟩
  obtain ⟨_, e⟩ := grid_mk ht (show k < B.2.n by omega)
  simp [e, lay, hk]

end Grid

variable {Q : QCtx} {a o N c r : Q.par.ι → ℕ}

/-! ## Uniform templates as units -/

open Hole

private theorem cost_small_on {ι κ ρ : Type} (C : Circ ι) (e : ι → κ) :
    (HCirc.small C : HCirc ι ρ).cost = (HCirc.small (C.on e) : HCirc κ ρ).cost := by
  rw [← HCirc.small_on C e id, HCirc.cost_on]

/-- A function of a tree that is computed from the parameters and of a bit string is the answer of a program. -/
private theorem exists_answer {Γ : Ctx} {κ : Type} {x y : κ → List Bool} {φ : κ → Γ.ι} {m : Γ.ι → ℕ}
    {v : Γ.ι → BinaryTree} (hv : Poly Γ v) (hm : PolyU Γ m) (le : ∀ k, (x k).length ≤ m (φ k))
    (h : Poly ⟨κ, fun k => v (φ k) ⫶ enc (x k), fun k => (v (φ k) ⫶ enc (x k)).size⟩ (fun k => (v (φ k), x k)) →
      Poly ⟨κ, fun k => v (φ k) ⫶ enc (x k), fun k => (v (φ k) ⫶ enc (x k)).size⟩ y) :
    ∃ (c : Γ.ι → BinaryTree) (f : Γ.ι → ℕ), Poly Γ c ∧ PolyU Γ f ∧ ∀ k, answer (c (φ k)) (f (φ k)) (x k) = y k := by
  obtain ⟨c, t, ht, h⟩ := (h ⟨.inp, .sz⟩).1
  obtain ⟨f, hf, le⟩ :=
    ht.exists_un (φ := φ) (hv.un_leafCount.un_add (hm.un_mul (.const (UnaryNumber.mk 2))).un_succ) fun k =>
    Nat.add_le_add_left ((leafCount_bits_le (x k)).trans
      (by have := le k; omega)) _
  refine ⟨fun i => .comp (.pair (.quote (v i)) .id) c, fun i => f i + 6,
    (PolyT.const _).cons (by poly [BinaryTree.id, pair, quote]),
    hf.un_add (.const (UnaryNumber.mk 6)), fun k => ?_⟩
  have h := ((Eval.quote.pair .id).comp (h k)).mono (t := f (φ k) + 6) (by have := le k; omega)
  simp only [enc_bits] at h
  rw [h.answer_eq, BinaryTree.unbits_bits]

section
variable {a o a' o' n r : ℕ}

/-- The gate that computes the content of the further wires from the input. -/
@[expose] def Hole.gateIn (a' o' n : ℕ) (c : BinaryTree) (f : ℕ) : Gate (Fin a' ⊕ Fin o' ⊕ Fin n) :=
  .xor c f ((List.finRange a').map .inl) ((List.finRange n).map fun k => .inr (.inr k))

/-- The gate that computes the output from the content of the further wires. -/
@[expose] def Hole.gateOut (a' o' n : ℕ) (c : BinaryTree) (f : ℕ) : Gate (Fin a' ⊕ Fin o' ⊕ Fin n) :=
  .xor c f ((List.finRange n).map fun k => .inr (.inr k)) ((List.finRange o').map fun k => .inr (.inl k))

/-- The template between the two gates. -/
@[expose, reducible] def Hole.wrap (a' o' : ℕ) (D : HCirc (Fin n) (Fin r)) (c : BinaryTree) (f : ℕ) (c' : BinaryTree)
    (f' : ℕ) :
    HUnit a' o' :=
  ⟨n, r, .small [gateIn a' o' n c f] ++ D.on (fun k => .inr (.inr k)) id ++ .small [gateOut a' o' n c' f']⟩

variable {D : HCirc (Fin n) (Fin r)} {c c' : BinaryTree} {f f' : ℕ}

private theorem inj_rr : Function.Injective fun k : Fin n => (.inr (.inr k) : Fin a' ⊕ Fin o' ⊕ Fin n) :=
  Sum.inr_injective.comp Sum.inr_injective

private theorem inj_rl : Function.Injective fun k : Fin o' => (.inr (.inl k) : Fin a' ⊕ Fin o' ⊕ Fin n) :=
  Sum.inr_injective.comp Sum.inl_injective

theorem Hole.wf_in [Phase] :
    (gateIn a' o' n c f).WF := ⟨(List.nodup_finRange _).map inj_rr, by simp [List.disjoint_left]⟩

theorem Hole.wf_out [Phase] :
    (gateOut a' o' n c f).WF := ⟨(List.nodup_finRange _).map inj_rl, by simp [List.disjoint_left]⟩

private theorem wf_start [HMode] [Phase] (h : D.WF a o) :
    (HCirc.small [gateIn a' o' n c f] ++ D.on (fun k => Sum.inr (Sum.inr k)) id).WF a o :=
  HCirc.all_append.2 ⟨HCirc.WF.small (List.forall_mem_singleton.2 wf_in), h.on inj_rr Function.injective_id⟩

theorem Hole.wf_wrap [HMode] [Phase] (h : D.WF a o) : (wrap a' o' D c f c' f').WF a o := by
  refine ⟨HCirc.all_append.2 ⟨wf_start h, HCirc.WF.small (List.forall_mem_singleton.2 wf_out)⟩,
    HCirc.all_append.2 ⟨HCirc.all_append.2 ⟨?_, ?_⟩, ?_⟩⟩
  · simp [HCirc.small, gateIn, HGate.targets]
  · exact HCirc.Reads.on (S := fun _ => False) (fun _ _ _ _ _ _ => id) _ nofun
  · simp [HCirc.small, gateOut, HGate.targets]

variable {ins : List (Fin a' ⊕ Fin o' ⊕ Fin n)} {x : Fin a' → Bool} {y : Fin o' → Bool} {s : Fin n → Bool}

theorem Hole.flip_first {v} (h : answer c f (ins.map (Sum.elim x (Sum.elim y s))) = .ofFn v) :
    Gate.flip c f ins ((List.finRange o').map fun k => .inr (.inl k)) (Sum.elim x (Sum.elim y s)) =
      Sum.elim x (Sum.elim (fun t => y t ^^ v t) s) := funext fun j => by
  rw [Gate.flip, h]
  rcases j with j | j | j <;> simp [List.idxOf_map inj_rl]

theorem Hole.flip_second {v} (h : answer c f (ins.map (Sum.elim x (Sum.elim y s))) = .ofFn v) :
    Gate.flip c f ins ((List.finRange n).map fun k => .inr (.inr k)) (Sum.elim x (Sum.elim y s)) =
      Sum.elim x (Sum.elim y fun t => s t ^^ v t) := funext fun j => by
  rw [Gate.flip, h]
  rcases j with j | j | j <;> simp [List.idxOf_map inj_rr]

theorem Hole.flip_in (hs : answer c f (List.ofFn x) = List.ofFn s) :
    Gate.flip c f ((List.finRange a').map .inl) ((List.finRange n).map fun k => .inr (.inr k))
      (Sum.elim x fun _ => false : Fin a' ⊕ Fin o' ⊕ Fin n → Bool) = Sum.elim x (Sum.elim (fun _ => false) s) := by
  simpa using flip_second (x := x) (y := fun _ => false) (s := fun _ => false) (ins := (List.finRange a').map .inl)
    (by simpa [List.ofFn_eq_map] using hs)

theorem Hole.flip_out (hy : answer c f (List.ofFn s) = List.ofFn y) :
    Gate.flip c f ((List.finRange n).map fun k => .inr (.inr k)) ((List.finRange o').map fun k => .inr (.inl k))
      (Sum.elim x (Sum.elim (fun _ => false) s) : Fin a' ⊕ Fin o' ⊕ Fin n → Bool) = Sum.elim x (Sum.elim y s) :=
  (flip_first (by simpa [List.ofFn_eq_map, Function.comp_def] using hy)).trans (by simp)

end

/-- A first gate writes the parameters and the input on the further wires, a last gate reads the output off them. -/
theorem HFlat.exists_unit [HMode] [Phase] {Γ : Ctx} {a o N c r a' o' : Γ.ι → ℕ} {B : Γ.ι → UnaryNumber × UnaryNumber}
    {D : ∀ i, HCirc (Fin (area (B i))) (Fin (r i))} (hD : HFlat Γ a o N c r (fun i => area (B i)) D) (hB : Poly Γ B)
    (hΓ : (QCtx.of Γ).Ok) (ha' : PolyU Γ a') (ho' : PolyU Γ o') :
    ∃ (c₁ : Γ.ι → BinaryTree) (f₁ : Γ.ι → ℕ) (c₂ : Γ.ι → BinaryTree)
      (f₂ : Γ.ι → ℕ), Poly Γ (fun i => wrap (a' i) (o' i) (D i) (c₁ i) (f₁ i) (c₂ i) (f₂ i)) ∧
      (Γ.Bdd fun i m => (wrap (a' i) (o' i) (D i) (c₁ i) (f₁ i) (c₂ i) (f₂ i)).cost ≤ (N i + 1) * m) ∧
      (∀ i (x : Fin (a' i) → Bool), answer (c₁ i) (f₁ i) (.ofFn x) = .ofFn (seed (B i) (Γ.inp i ⫶ enc x))) ∧
      ∀ i (u : Fin (area (B i)) → Bool) (y : Fin (o' i) → Bool), BinaryTree.parse (.ofFn u) = enc y →
        answer (c₂ i) (f₂ i) (.ofFn u) = .ofFn y := by
  obtain ⟨m, hm, le⟩ := hD.cost
  have hn : PolyU Γ fun i => Hole.area (B i) := hD.wires
  obtain ⟨c₁, f₁, hc₁, hf₁, e₁⟩ := exists_answer (Γ := Γ) (κ := Σ i, Fin (a' i) → Bool) (x := fun k => List.ofFn k.2)
    (y := fun k => List.ofFn (Hole.seed (B k.1) (Γ.inp k.1 ⫶ enc k.2))) (φ := (·.1))
    (v := fun i => enc (B i) ⫶ Γ.inp i) (PolyT.cons hB ⟨.inp, hΓ.inp⟩) ha' (by simp) fun hl =>
      Poly.hole_seed_list (PolyT.hd hl.fst) (PolyT.cons (PolyT.tl hl.fst)
        (Poly.of_ofFn' (hl.snd.un_length.congr fun _ => congrArg _ List.length_ofFn) hl.snd))
  obtain ⟨c₂, f₂, hc₂, hf₂, e₂⟩ := Poly.exists_answer (Γ := Γ)
    (κ := Σ i, {p : (Fin (Hole.area (B i)) → Bool) × (Fin (o' i) → Bool) // BinaryTree.parse (List.ofFn p.1) = enc p.2})
    (x := fun k => List.ofFn k.2.1.1) (y := fun k => List.ofFn k.2.1.2) (φ := (·.1)) hn (by simp) fun hl =>
      Poly.ofFn_fun (hl.val_parse.of_enc fun k => k.2.2)
  let u i : Fin (a' i) ⊕ Fin (o' i) ⊕ Fin (Hole.area (B i)) → UnaryNumber ⊕ UnaryNumber ⊕ UnaryNumber :=
    Sum.map (fun i => UnaryNumber.mk i) (Sum.map (fun i => UnaryNumber.mk i) fun i => UnaryNumber.mk i)
  have hA : Poly Γ fun i =>
      ((List.range (a' i)).map UnaryNumber.mk).map (.inl : UnaryNumber → UnaryNumber ⊕ UnaryNumber ⊕ UnaryNumber) :=
    ha'.un_range.list_map Poly.var.inl
  have hO : Poly Γ fun i => ((List.range (o' i)).map UnaryNumber.mk).map fun k =>
      (.inr (.inl k) : UnaryNumber ⊕ UnaryNumber ⊕ UnaryNumber) :=
    ho'.un_range.list_map Poly.var.inl.inr
  have hW : Poly Γ fun i => ((List.range (Hole.area (B i))).map UnaryNumber.mk).map fun k =>
      (.inr (.inr k) : UnaryNumber ⊕ UnaryNumber ⊕ UnaryNumber) :=
    hn.un_range.list_map Poly.var.inr.inr
  have hG₁ : Poly Γ fun i => Circ.on [gateIn _ _ _ (c₁ i) (f₁ i)] (u i) :=
    ((Poly.gate_xor hc₁ hf₁ hA hW).cons .nil).congr fun _ => by
      simp [u, gateIn, Circ.on, Gate.map, ← List.map_coe_finRange_eq_range, Function.comp_def]
  have hG₂ : Poly Γ fun i => Circ.on [gateOut _ _ _ (c₂ i) (f₂ i)] (u i) :=
    ((Poly.gate_xor hc₂ hf₂ hW hO).cons .nil).congr fun _ => by
      simp [u, gateOut, Circ.on, Gate.map, ← List.map_coe_finRange_eq_range, Function.comp_def]
  have hD' : Poly Γ fun i => ((D i).on (fun k => UnaryNumber.mk k) fun k => UnaryNumber.mk k).on
      (fun k => (.inr (.inr k) : UnaryNumber ⊕ UnaryNumber ⊕ UnaryNumber)) fun k => k :=
        Poly.hcirc_on hD.poly Poly.var.inr.inr .var
  refine ⟨c₁, f₁, c₂, f₂, ?_,
    ⟨_, (((((ha'.bd.add ho'.bd).add hn.bd).add hD.regs.bd).add (hG₁.cost_small (ρ := fun i => Fin (r i)))).add
      (hG₂.cost_small (ρ := fun i => Fin (r i)))).add hm, fun i => ?_⟩,
    fun i x => e₁ ⟨i, x⟩, fun i u y e => e₂ ⟨i, (u, y), e⟩⟩
  · exact (ha'.mk (ho'.mk (hn.mk (hD.regs.mk (((hG₁.hcirc_small.list_append hD').list_append hG₂.hcirc_small).congr
      (a' := fun i => (wrap _ _ (D i) (c₁ i) (f₁ i) (c₂ i) (f₂ i)).gates.on (u i) fun k => UnaryNumber.mk k) fun i => by
        simp only [wrap, HCirc.on_append, HCirc.small_on, HCirc.on_on]; rfl))))).of_enc fun _ => rfl
  · have := le i
    rw [← cost_small_on, ← cost_small_on]
    simp only [HUnit.cost, wrap, HCirc.cost_append, HCirc.cost_on, mul_add, add_mul, one_mul] at *
    omega

end QL
