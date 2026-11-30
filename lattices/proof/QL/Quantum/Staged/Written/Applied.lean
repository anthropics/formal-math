/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.Staged.Written.Uniform
import QL.Comb.List.Blocks
public import QL.Ket.Distance.Gap

/-! # Unitary circuits that apply a staged circuit are written out; distances of states -/

public section

namespace QL

open Crypto Crypto.Quantum Matrix Ket Common

namespace StateNear

variable {S T Y Z N : Type} {δ : ℝ}

section
variable [Fintype S] [DecidableEq S] [Fintype Y] [Zero N] {emb : Y → S} {enc : Y → Z} {val : S → Z × N} {ψ : S → ℂ}
  {Φ : Z → ℂ}

omit [Fintype S] in
private theorem ideal (hemb : emb.Injective) (blank : ∀ y, val (emb y) = (enc y, 0))
    (onto : ∀ s, (val s).2 = 0 → s ∈ Set.range emb) (s : S) :
    besideZero Φ (val s) = (funMatrix emb *ᵥ (Φ ∘ enc)) s := by
  by_cases zero : (val s).2 = 0
  · obtain ⟨y, rfl⟩ := onto s zero
    simp [besideZero, blank, funMatrix_mulVec_apply hemb]
  · rw [besideZero, ite_eq_right zero, funMatrix_mulVec_of_ne]
    rintro y rfl
    exact zero (congrArg Prod.snd (blank y))

/-- The converse of `of_gap`. -/
theorem gap_le (h : StateNear val ψ (besideZero Φ) δ) (hemb : emb.Injective) (blank : ∀ y, val (emb y) = (enc y, 0))
    (onto : ∀ s, (val s).2 = 0 → s ∈ Set.range emb) : gap emb enc ψ Φ ≤ δ := by
  classical
  have nonneg : 0 ≤ δ := (Real.sqrt_nonneg _).trans (h.2 ∅)
  let missing (z : ((Set.range enc)ᶜ : Set Z)) : Z × N := (z, 0)
  have inj : missing.Injective := fun _ _ e => Subtype.ext (congrArg Prod.fst e)
  have outside z : missing z ∉ Set.range val := by
    rintro ⟨s, e⟩
    obtain ⟨y, rfl⟩ := onto s (congrArg Prod.snd e)
    exact z.2 ⟨y, congrArg Prod.fst ((blank y).symm.trans e)⟩
  have part (F : Finset ((Set.range enc)ᶜ : Set Z)) :
      ∑ z ∈ F, ‖Φ z‖ ^ 2 ≤ δ ^ 2 - nsq (ψ - funMatrix emb *ᵥ (Φ ∘ enc)) := by
    have bound := (Real.sqrt_le_left nonneg).1 (h.2 (Finset.univ.image val ∪ F.image missing))
    rw [Finset.sum_union (Finset.disjoint_right.2 fun p hp => by
      obtain ⟨z, -, rfl⟩ := Finset.mem_image.1 hp
      simpa using outside z), Finset.sum_image h.1.injOn, Finset.sum_image inj.injOn] at bound
    simp only [h.1.extend_apply, ideal hemb blank onto, Function.extend_apply' _ _ _ (outside _)] at bound
    simpa [besideZero, missing, nsq, le_sub_iff_add_le'] using bound
  exact (Real.sqrt_le_left nonneg).2 (le_sub_iff_add_le'.1 (tsum_le_of_sum_le' (by simpa using part ∅) part))

end

/-- The basis states `emb y`, in which the ancillas are zero, stand for `|enc y⟩ ⊗ |0⟩`. -/
theorem of_gap [Fintype S] [DecidableEq S] [Fintype Y] [Zero N] {emb : Y → S} {enc : Y → Z} {val : S → Z × N}
    {ψ : S → ℂ} {Φ : Z → ℂ} (h : gap emb enc ψ Φ ≤ δ) (inj : val.Injective) (hemb : emb.Injective)
    (blank : ∀ y, val (emb y) = (enc y, 0)) (onto : ∀ s, (val s).2 = 0 → s ∈ Set.range emb)
    (hΦ : Summable fun z => ‖Φ z‖ ^ 2) : StateNear val ψ (besideZero Φ) δ := by
  classical
  refine ⟨inj, fun F => (Real.sqrt_le_sqrt ?_).trans h⟩
  rw [← Finset.sum_filter_add_sum_filter_not F (· ∈ Set.range val)]
  refine add_le_add ?_ ?_
  · refine (Finset.sum_le_sum_of_subset_of_nonneg (t := Finset.univ.image val) (fun p hp => ?_)
      fun _ _ _ => sq_nonneg _).trans_eq ?_
    · simpa using (Finset.mem_filter.1 hp).2
    · simp only [Finset.sum_image inj.injOn, inj.extend_apply, ideal hemb blank onto, nsq, Pi.sub_apply]
  · let missing (z : ((Set.range enc)ᶜ : Set Z)) : Z × N := (z, 0)
    have inj' : missing.Injective := fun _ _ e => Subtype.ext (congrArg Prod.fst e)
    rw [← Finset.sum_preimage missing _ inj'.injOn _ fun p hp off => ?_]
    · refine (Finset.sum_congr rfl fun z hz => ?_).trans_le
        ((hΦ.subtype _).sum_le_tsum _ fun _ _ => sq_nonneg _)
      rw [Function.extend_apply' _ _ _ (Finset.mem_filter.1 (Finset.mem_preimage.1 hz)).2]
      simp [besideZero, missing]
    · have out := (Finset.mem_filter.1 hp).2
      have used : p.2 ≠ 0 := fun zero => off ⟨⟨p.1, fun ⟨y, e⟩ => out ⟨emb y, (blank y).trans (Prod.ext e zero.symm)⟩⟩,
        Prod.ext rfl zero.symm⟩
      simp [Function.extend_apply' _ _ _ out, besideZero, used]

/-- The ancillas are the second part of the register. -/
theorem of_gap_prod [Fintype Y] [DecidableEq Y] [Fintype N] [DecidableEq N] [Zero N] {enc : Y → Z} {ψ : Y × N → ℂ}
    {Φ : Z → ℂ} (h : gap (·, 0) enc ψ Φ ≤ δ) (inj : enc.Injective) (hΦ : Summable fun z => ‖Φ z‖ ^ 2) :
    StateNear (Prod.map enc id) ψ (besideZero Φ) δ :=
  of_gap h (inj.prodMap Function.injective_id) (Prod.mk_left_injective 0) (fun _ => rfl)
    (fun s zero => ⟨s.1, Prod.ext rfl (Eq.symm zero)⟩) hΦ

/-- Both vectors vanish outside the basis states `e s`. -/
theorem of_knorm [Fintype S] {e : S → T} {ψ φ : T → ℂ} (h : knorm (ψ ∘ e - φ ∘ e) ≤ δ) (inj : e.Injective)
    (hψ : ∀ t ∉ Set.range e, ψ t = 0) (hφ : ∀ t ∉ Set.range e, φ t = 0) : StateNear id ψ φ δ := by
  classical
  refine ⟨Function.injective_id, fun F => (Real.sqrt_le_sqrt ?_).trans h⟩
  rw [Function.extend_id]
  rw [← Finset.sum_subset (Finset.inter_subset_left (s₂ := Finset.univ.image e)) fun t mem off => ?_]
  · exact (Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun _ _ _ => sq_nonneg _).trans_eq
      (Finset.sum_image (g := e) (f := fun t => ‖ψ t - φ t‖ ^ 2) inj.injOn)
  · have out : t ∉ Set.range e := by simpa [mem] using off
    simp [hψ t out, hφ t out]

end StateNear

section
variable {G X X' : Type} [Gates G] [Gates.Matrices G] {A B : X → Type} {w : ℕ} {φ : X' → X}

private theorem applies_pull {U : ∀ x, Matrix (B x) (A x) ℂ} {l first final} (inj : φ.Injective)
    (h : (Placed.hardware w G).applies l U first final) :
    (Placed.hardware w G).applies l (fun x => U (φ x)) (fun a => first ⟨φ a.1, a.2⟩) fun b => final ⟨φ b.1, b.2⟩ :=
  ⟨Apart.comp h.1 (sigma_injective inj), fun _ => h.2 _⟩

private theorem Holding.comp {A A' : Type} {n : ℕ} {v : A → BinaryTree} {lay : A → Option (BitVec n)} {spared}
    (h : Holding v lay spared) (f : A' → A) : Holding (fun a => v (f a)) (fun a => lay (f a)) spared :=
  have ⟨a, d, len, path, pos, row, bits⟩ := h
  ⟨a, d, len, path, pos, row, fun _ => bits _⟩

variable {U : ∀ x, Staged (A x) (B x)}

/-- The gates carry out the circuits for a part of the inputs. -/
theorem Compiles.pull_placed {l first final} (h : Compiles (Placed.hardware w G) l U first final) (inj : φ.Injective) :
    Compiles (Placed.hardware w G) l (fun x => U (φ x)) (fun a => first ⟨φ a.1, a.2⟩) fun b => final ⟨φ b.1, b.2⟩ :=
  h.part (H := Placed.hardware ..) applies_pull
    (fun _ h => ⟨h.1, h.2.comp _⟩) (fun _ le h => ⟨h.1, (h.2.sole.comp le).only⟩) inj
    (guards := fun h T hT => (h T hT).comp _)

/-- … and so do gates and measurements. -/
theorem Compiles.pull_measuring {l first final} (h : Compiles (Placed.measuring w G) l U first final)
    (inj : φ.Injective) :
    Compiles (Placed.measuring w G) l (fun x => U (φ x)) (fun a => first ⟨φ a.1, a.2⟩) fun b => final ⟨φ b.1, b.2⟩ :=
  h.part (H := Placed.measuring ..) (fun inj ⟨l, e, h⟩ => ⟨l, e, applies_pull inj h⟩)
    (fun _ h => ⟨h.1, h.2.1, h.2.2.comp _⟩)
    (fun _ le h => ⟨h.1, h.2.1, (h.2.2.sole.comp le).only⟩) inj
    (.inr fun inj ⟨still, l, e, read⟩ => ⟨applies_pull inj still, l, e, fun _ => read _⟩) fun h T hT => (h T hT).comp _

end

private theorem Common.QuantumCircuit.AppliesOn.pull {G X X' : Type} [Gates G] [Gates.Matrices G] {A B : X → Type}
    {U : ∀ x, Staged (A x) (B x)} {C : Common.QuantumCircuit G} {input : X → List Bool} {src tgt}
    (h : C.AppliesOn input U src tgt) {φ : X' → X} (inj : φ.Injective) :
    C.AppliesOn (fun x => input (φ x)) (fun x => U (φ x)) (fun x => src (φ x)) fun x => tgt (φ x) :=
  have ⟨wf, unitary, fits, src, _, compiles, out⟩ := h
  ⟨wf, unitary, fun _ => fits _, fun _ => src _, _, compiles.pull_placed inj, fun _ => out _⟩

/-! ## Registers of many cells -/

/-- The work cells hold the strings `l`. -/
theorem Lay.Row.inCells {A : Type} {α : Lay A} {a : A} {l : List (List Bool)} {b : ℕ} (length : l.length = α.w)
    (bits : ∀ c < α.w, ∀ k, (l.getD c []).getD k false = α.work a c k) : α.Row b a (inCells b l) := by
  have cells : ∀ s ∈ l, (s.takeD b false).length = b := fun _ _ => List.takeD_length ..
  refine ⟨(List.length_flatMap_of_forall cells).trans_le (by simp [length]), fun c hc k hk => ?_⟩
  rw [Common.inCells, List.getD_eq_getElem?_getD, List.getElem?_flatMap_of_forall cells hk, ← bits c hc,
    ← List.getD_takeD hk]
  simp [length, hc]

/-- The work cells hold the strings `l a`, of at most `m` bits, and there is no trash. -/
structure Lay.Spelt {A : Type} (α : Lay A) (m : ℕ) (l : A → List (List Bool)) : Prop where
  clean : α.g = 0
  narrow : α.Narrow m
  length : ∀ a, (l a).length = α.w
  short : ∀ a, ∀ s ∈ l a, s.length ≤ m
  bits : ∀ a, ∀ c < α.w, ∀ k, ((l a).getD c []).getD k false = α.work a c k

namespace Lay.Spelt

variable {A B : Type} {α : Lay A} {β : Lay B} {m : ℕ} {l : A → List (List Bool)} {l' : B → List (List Bool)}

theorem unit : Lay.unit.Spelt m fun _ => [] := ⟨rfl, .unit, fun _ => rfl, nofun, nofun⟩

theorem cell [Enc A] (h : ∀ a : A, 2 * leafCount a ≤ m) : Lay.cell.Spelt m fun a : A => [bitsOf a] :=
  ⟨rfl, .cell h, fun _ => rfl,
    fun a => List.forall_mem_singleton.2 (((Nat.le_succ _).trans (BinaryTree.length_prefixCode _).le).trans (h a)),
    fun _ _ hc _ => by rw [Nat.lt_one_iff.1 hc]; rfl⟩

theorem blank : Lay.cell.Spelt m fun _ : Unit => [[]] :=
  have zero (k : ℕ) : Lay.code (enc ()) k = false := by rcases k with _ | _ <;> rfl
  ⟨rfl, fun _ _ k _ => ⟨zero k, rfl⟩, fun _ => rfl, by simp,
    fun _ _ hc k => by rw [Nat.lt_one_iff.1 hc]; exact (zero k).symm⟩

theorem comap (h : α.Spelt m l) (f : B → A) : (α.comap f).Spelt m fun b => l (f b) :=
  ⟨h.clean, h.narrow.comap f, fun _ => h.length _, fun _ => h.short _, fun _ => h.bits _⟩

theorem prod (h : α.Spelt m l) (h' : β.Spelt m l') : (α.prod β).Spelt m fun x => l x.1 ++ l' x.2 := by
  refine ⟨by simp [Lay.prod, h.clean, h'.clean], h.narrow.prod h'.narrow, by simp [Lay.prod, h.length, h'.length],
    fun x => List.forall_mem_append.2 ⟨h.short _, h'.short _⟩, fun x c hc k => ?_⟩
  obtain first | second := lt_or_ge c α.w
  · rw [List.getD_append _ _ _ _ (h.length _ ▸ first), h.bits _ c first]
    simp [Lay.prod, first]
  · rw [List.getD_append_right _ _ _ _ (h.length _ ▸ second), h.length,
      h'.bits _ _ ((Nat.sub_lt_iff_lt_add' second).2 hc)]
    simp [Lay.prod, second.not_gt]

theorem pi (h : α.Spelt m l) (n : ℕ) : (α.pi n).Spelt m fun x => (List.ofFn fun j => l (x j)).flatten := by
  have blocks (x : Fin n → A) : ∀ s ∈ List.ofFn fun j => l (x j), s.length = α.w :=
    List.forall_mem_ofFn_iff.2 fun _ => h.length _
  refine ⟨by simp [Lay.pi, h.clean], h.narrow.pi n,
    fun x => by simp [Lay.pi, h.length, List.length_flatten, Function.comp_def],
    fun x s hs => ?_, fun x c hc k => ?_⟩
  · obtain ⟨_, block, mem⟩ := List.mem_flatten.1 hs
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 block
    exact h.short _ s mem
  · have block : c / α.w < n := Nat.div_lt_of_lt_mul (mul_comm n _ ▸ hc)
    have inside : c % α.w < α.w := Nat.mod_lt _ (Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt hc))
    conv_lhs => rw [← Nat.div_add_mod' c α.w, List.flatten_eq_flatMap, List.getD_eq_getElem?_getD (i := _ + _),
      List.getElem?_flatMap_of_forall (f := id) (blocks x) inside]
    simp [Lay.pi, block, ← h.bits _ _ inside]

private theorem row (h : α.Spelt m l) (b : ℕ) (a : A) : α.Row b a (inCells b (l a)) :=
  .inCells (h.length a) (h.bits a)

end Lay.Spelt

/-! ## Registers of plain qubits -/

/-- The register of a short circuit lies on `n` qubits: it is packed into the code of its content, and spread again. -/
private theorem QStg.onQubits [Extra] {Q : QCtx} {A : Q.all.ι → Type} [∀ j, Enc (A j)] {U : ∀ j, Staged (A j) (A j)}
    (h : QStg Q False ⊤ ⊤ U) (fine : Q.Fine) {n : Q.par.ι → ℕ} (hn : PolyU Q.par n)
    {bits : ∀ j, A j ≃ Bits (n (Q.π j))} (spread : Poly (Q.on A) fun q => bits _ q.2.1)
    (pack : Poly (Q.on fun j => Bits (n (Q.π j))) fun q => (bits _).symm q.2.1) :
    LStg Q False (fun _ => 0) (fun _ => 0) (fun _ => 1) (fun j => (rawCell _).comap (bits j)) ⊤
      (fun j => (rawCell _).comap (bits j)) ⊤ U := by
  classical
  have string : Q.Occ (fun j => Bits (n (Q.π j))) ⊤ := .of_small (QCtx.Reg.bits (fine.ok.pbd hn.bd))
  have raw j : (rawCell (n (Q.π j))).InjOn ⊤ := (inj_rawCell _).injOn _
  have coded j : (Lay.cell (A := Bits (n (Q.π j)))).InjOn ⊤ := Lay.inj_cell.injOn _
  have plain j : ((rawCell _).comap (bits j)).InjOn ⊤ := ((inj_rawCell _).comap (bits j).injective).injOn _
  have toRaw := LStgX.move (rev := False) (P := ⊤) (LOp.rawCell fine hn)
  have ofRaw := LStgX.move (rev := False) (P := ⊤) ((LOp.rawCell fine hn).undo fun _ => rfl)
  have decode : QStg Q False ⊤ ⊤ fun j => .map (bits j).symm :=
    .equiv fine.ok string (fun j => bits j) h.src pack spread (by simp) (by simp)
  have encode : QStg Q False ⊤ ⊤ fun j => .map (bits j) :=
    .equiv fine.ok h.src (fun j => (bits j).symm) string spread pack (by simp) (by simp)
  have circuit := LStgX.small fine h
  refine (circuit.before ?packed).after ?spread
  case packed =>
    refine ((LStgX.small fine decode).before ofRaw).asMap (fun j => ⟨le_rfl, rfl, plain j⟩)
      (fun j => ⟨le_rfl, rfl, circuit.src_inj j⟩)
      (fun j a _ => ⟨trivial, bits j a, a, trivial, .comap .., .rfl, ?_⟩) nofun
    simp +contextual [funMatrix_apply]
  case spread =>
    refine ((LStgX.small fine encode).after toRaw).asMap (fun j => ⟨le_rfl, rfl, circuit.tgt_inj j⟩)
      (fun j => ⟨le_rfl, rfl, plain j⟩) (fun j a _ => ⟨trivial, a, bits j a, trivial, .rfl, .comap .., ?_⟩) nofun
    simp +contextual [funMatrix_apply]

/-! ## The programs that write the circuits -/

variable [Extra] {𝒢 : GateSet} [Extra.In 𝒢] {table : BinaryTree} (words : 𝒢.Worded table) {ι α : Type} [Enc α]
  {p : ι → α} {sz : ι → ℕ} {X : ι → Type} [∀ i, Enc (X i)] [∀ i, Enc.Injective (X i)] {A B : ∀ i, X i → Type}
  [∀ i x, Enc (A i x)] {U : ∀ i x, Staged (A i x) (B i x)} (short : PBd (Tape.bare sz) fun i => leafCount (p i))
include words short

omit [∀ i x, Enc (A i x)] in
/-- One program writes the circuits from the parameters; the register is one cell, of which `m` qubits are used. -/
private theorem LStg.exists_buildsOn {m S P'} {γ : ∀ i x, Lay (A i x)} {δ : ∀ i x, Lay (B i x)}
    {src : ∀ i x, A i x → List Bool} {tgt : ∀ i x, B i x → List Bool}
    (h : LStg ((QCtx.of (Tape.shown p sz)).reg X) False (fun _ => 0) S (fun _ => 1) (fun j => γ j.1 j.2.1) ⊤
      (fun j => δ j.1 j.2.1) P' fun j => U j.1 j.2.1) (hm : PBd (Tape.shown p sz) m)
    (first : ∀ i x, (γ i x).g = 0 ∧ (γ i x).Narrow (m i) ∧ ∀ b, m i ≤ b → ∀ a, (γ i x).Row b a (src i x a))
    (last : ∀ i x, (δ i x).g = 0 ∧ ∀ b, m i ≤ b → ∀ t, P' ⟨i, x, trivial⟩ t → (δ i x).Row b t (tgt i x t)) :
    ∃ᵈ (s : Tape.Source) (C : ℕ), ∀ i, BuildsOn 𝒢 s.det (p i) ((sz i + 2) ^ C) (U i) (src i) (tgt i) := by
  let Q := (QCtx.of (Tape.shown p sz)).reg X
  obtain ⟨C, b, q, hq, ⟨qubits, gates⟩, carried⟩ := LStg.appliedOn (Q := Q) (v := fun j => enc j.2.1) (.const 0) (by
    rintro ⟨i, x⟩ ⟨_, x'⟩ ⟨⟩ e
    exact congrArg _ (Subtype.ext (Enc.Injective.inj (BinaryTree.cons.inj e).2))) (fun _ => rfl) words h hm
    (fun j => ⟨(first ..).1, (first ..).2.1⟩) fun j => (last ..).1
  have size : PBd Q.occ fun i => (C i).size := ((PBd.const 2).mul hq).of_le fun i => (carried i).2.1
  have wide (i : Q.occ.ι) (j : Q.Over i) : m j.1.1 ≤ b i := (congrArg m j.2).trans_le (carried i).1.2
  have applies i := (carried i).2.2 _ _ (fun j => (first ..).2.2 _ (wide i j)) fun j => (last ..).2 _ (wide i j)
  have steps := gates.poly (size.of_le fun _ => Nat.le_add_left ..)
  have within i : (C i).inputQubits ≤ (C i).size ∧ (C i).outputQubits ≤ (C i).size ∧ (C i).otherQubits ≤
      (C i).size := by
    unfold Common.QuantumCircuit.size
    omega
  have written : Poly Q.occ C := qubits.share fun held =>
    have a := PolyU.of_bd held.fst (size.weaken.of_le fun i => (within i.1).1)
    have o := PolyU.of_bd held.snd.fst (size.weaken.of_le fun i => (within i.1).2.1)
    have w := PolyU.of_bd held.snd.snd (size.weaken.of_le fun i => (within i.1).2.2)
    (Poly.unary a).mk ((Poly.unary o).mk
      ((Poly.unary w).mk steps.weaken))
  have given : (Tape.shown (fun i : Q.occ.ι => p i.1) fun i => sz i.1).Le (Tape.shown p sz) (·.1) :=
    .of_sz (by exact .inp) .sz
  have told := given.toSub fun i => i.2
  obtain ⟨s, c, run⟩ := (written.le told).exists_dtime (short.via (fun i : Q.occ.ι => i.1) .sz)
  obtain ⟨d, hd⟩ := size.exists_le
  have more i {k} (hk : k ≤ max c d) : (((sz i + 2) ^ k : ℕ) : ℝ) ≤ (sz i + 2) ^ max c d := by
    exact_mod_cast Nat.pow_le_pow_right (Nat.succ_pos _) hk
  refine ⟨s, max c d, fun i ⟨x⟩ => (run ⟨i, ⟨i, x, trivial⟩, rfl⟩).mono (more i (le_max_left ..))
    (more i (le_max_left ..)) ?_⟩
  rintro _ rfl
  exact ⟨(Nat.cast_le.2 (hd _)).trans (more i (le_max_right ..)),
    (applies _).pull (φ := fun y : X i => ⟨⟨i, y, trivial⟩, rfl⟩) fun _ _ e => by cases e; rfl⟩

/-- One program writes short circuits from the parameters. -/
theorem QStg.exists_builds [∀ i x, Enc (B i x)] {P'} (fine : ((QCtx.of (Tape.shown p sz)).reg X).Fine)
    (h : QStg ((QCtx.of (Tape.shown p sz)).reg X) False ⊤ P' fun j => U j.1 j.2.1) :
    ∃ᵈ (s : Tape.Source) (C : ℕ), ∀ i, Builds 𝒢 s.det (p i) ((sz i + 2) ^ C) (U i) := by
  obtain ⟨_, hs, src⟩ := h.src.small
  obtain ⟨_, ht, tgt⟩ := h.tgt.small
  obtain ⟨m, hm, fits⟩ := fine.ok.exists_bd ((PBd.const 2).mul (hs.add ht))
  have first i x (a : A i x) : 2 * leafCount a ≤ m i :=
    le_trans (by have := src ⟨i, x, trivial⟩ a trivial; omega) (fits ⟨i, x, trivial⟩)
  have last i x (t : B i x) (occurs : P' ⟨i, x, trivial⟩ t) : 2 * leafCount t ≤ m i :=
    le_trans (by have := tgt ⟨i, x, trivial⟩ t occurs; omega) (fits ⟨i, x, trivial⟩)
  exact LStg.exists_buildsOn words short (LStgX.small fine h) hm
    (fun i x => ⟨rfl, .cell (first i x), fun _ wide a => .cell ((first i x a).trans wide)⟩)
    fun i x => ⟨rfl, fun _ wide t occurs => .cell ((last i x t occurs).trans wide)⟩

/-- The same for a register of `n` qubits, on which `a` stands as the string `bits a`. -/
theorem QStg.exists_buildsOn {U : ∀ i x, Staged (A i x) (A i x)} (fine : ((QCtx.of (Tape.shown p sz)).reg X).Fine)
    (h : QStg ((QCtx.of (Tape.shown p sz)).reg X) False ⊤ ⊤ fun j => U j.1 j.2.1) {n : ι → ℕ}
    (hn : PolyU (Tape.shown p sz) n) (bits : ∀ i x, A i x ≃ Bits (n i))
    (spread : Poly (((QCtx.of (Tape.shown p sz)).reg X).on fun j => A j.1 j.2.1) fun q => bits _ _ q.2.1)
    (pack : Poly (((QCtx.of (Tape.shown p sz)).reg X).on fun j => Bits (n j.1)) fun q => (bits _ q.1.2.1).symm q.2.1)
    {string : ∀ i x, A i x → List Bool} (spelt : ∀ i x a, string i x a = .ofFn fun k => bits i x a k = 1) :
    ∃ᵈ (s : Tape.Source) (C : ℕ), ∀ i, BuildsOn 𝒢 s.det (p i) ((sz i + 2) ^ C) (U i) (string i) (string i) := by
  have row i x b (wide : n i ≤ b) (a : A i x) : ((rawCell (n i)).comap (bits i x)).Row b a (string i x a) :=
    ⟨by simpa [spelt, Lay.comap, rawCell], fun c hc k _ => by
      obtain rfl : c = 0 := Nat.lt_one_iff.1 hc
      by_cases k < n i <;> simp [Lay.comap, rawCell, *]⟩
  have narrow i x : ((rawCell (n i)).comap (bits i x)).Narrow (n i) := fun _ _ _ far => ⟨dite_eq_right far.not_gt, rfl⟩
  exact LStg.exists_buildsOn words short (h.onQubits fine hn spread pack) hn.bd
    (fun i x => ⟨rfl, narrow i x, row i x⟩) fun i x => ⟨rfl, fun b wide t _ => row i x b wide t⟩

omit [Extra.In 𝒢] [∀ i x, Enc (A i x)] in
/-- One program computes the operations of long circuits on registers of many cells; the inverses of the
sockets do not occur. -/
theorem LStg.exists_listsAmong [Sockets] [Extra.In (al := Sockets.allowed) 𝒢] {N e m : ι → ℕ} {S}
    {γ : ∀ i x, Lay (A i x)}
    {δ : ∀ i x, Lay (B i x)}
    {src : ∀ i x, A i x → List (List Bool)} {tgt : ∀ i x, B i x → List (List Bool)}
    (h : LStg ((QCtx.of (Tape.shown p sz)).reg X) False N S e (fun j => γ j.1 j.2.1) ⊤ (fun j => δ j.1 j.2.1) ⊤
      fun j => U j.1 j.2.1) (hN : Poly (Tape.shown p sz) N) (hm : PBd (Tape.shown p sz) m)
    (first : ∀ i x, (γ i x).Spelt (m i) (src i x)) (last : ∀ i x, (δ i x).Spelt (m i) (tgt i x)) :
    ∃ᵈ (s : Tape.Source) (C : ℕ), ∀ i, Nonempty (X i) → ∃ 𝒞 ∈ 𝒢.forward table, ∃ b,
      𝒞.IsUniform s.det (p i) ((sz i + 2) ^ C) ∧ (𝒞.size : ℝ) ≤ (N i + e i + 1) * (sz i + 2) ^ C ∧
      (∀ x a, ∀ s ∈ src i x a, s.length ≤ b) ∧ (∀ x a, ∀ s ∈ tgt i x a, s.length ≤ b) ∧
      𝒞.AppliesOn bitsOf (U i) (fun x a => inCells b (src i x a)) fun x a => inCells b (tgt i x a) := by
  let Q := (QCtx.of (Tape.shown p sz)).reg X
  obtain ⟨C, b, q, hq, listed, applies⟩ := LStg.appliedOn (Q := Q) (v := fun j => enc j.2.1) hN (by
    rintro ⟨i, x⟩ ⟨_, x'⟩ ⟨⟩ e
    exact congrArg _ (Subtype.ext (Enc.Injective.inj (BinaryTree.cons.inj e).2))) (fun _ => rfl) words h hm
    (fun j => ⟨(first ..).clean, (first ..).narrow⟩) fun j => (last ..).clean
  have applied o := (applies o).2.2 _ _ (fun j a => (first ..).row _ a) fun j a _ => (last ..).row _ a
  have given : (Tape.shown (fun i : Q.occ.ι => p i.1) fun i => sz i.1).Le (Tape.shown p sz) (·.1) :=
    .of_sz (by exact .inp) .sz
  obtain ⟨s, c, lists⟩ := listed.exists_listedBy h.fine.short.weakenSub hq
    (given.toSub fun i => i.2) (short.via (fun i : Q.occ.ι => i.1) .sz)
  refine ⟨s, c, fun i ⟨x⟩ => ?_⟩
  let o : Q.occ.ι := ⟨i, ⟨i, x, trivial⟩, rfl⟩
  obtain ⟨⟨among, wide⟩, size, -⟩ := applies o
  obtain ⟨listed, factor⟩ := lists o
  exact ⟨C o, among, b o, mod_cast listed, mod_cast size.trans (Nat.mul_le_mul_left _ factor),
    fun x a s hs => ((first i x).short a s hs).trans wide,
    fun x a s hs => ((last i x).short a s hs).trans wide,
    (applied o).pull (φ := fun y : X i => ⟨⟨i, y, trivial⟩, rfl⟩) fun _ _ e => by cases e; rfl⟩

omit [∀ i x, Enc (A i x)] in
/-- The same without sockets. -/
theorem LStg.exists_listsOnCells {N e m : ι → ℕ} {S} {γ : ∀ i x, Lay (A i x)} {δ : ∀ i x, Lay (B i x)}
    {src : ∀ i x, A i x → List (List Bool)} {tgt : ∀ i x, B i x → List (List Bool)}
    (h : LStg ((QCtx.of (Tape.shown p sz)).reg X) False N S e (fun j => γ j.1 j.2.1) ⊤ (fun j => δ j.1 j.2.1) ⊤
      fun j => U j.1 j.2.1) (hN : Poly (Tape.shown p sz) N) (hm : PBd (Tape.shown p sz) m)
    (first : ∀ i x, (γ i x).Spelt (m i) (src i x)) (last : ∀ i x, (δ i x).Spelt (m i) (tgt i x)) :
    ∃ᵈ (s : Tape.Source) (C : ℕ), ∀ i, ListsOnCells 𝒢 s.det (p i) ((sz i + 2) ^ C) ((N i + e i + 1) * (sz i + 2) ^ C)
      (U i) (src i) (tgt i) :=
  have ⟨s, C, lists⟩ := LStg.exists_listsAmong words short h hN hm first last
  ⟨s, C, fun i x => (lists i x).imp fun _ => And.right⟩

end QL
