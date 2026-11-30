/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.Quantum.Uniform.Staged.QEach
import QL.Quantum.Stages.Rules.Forms
public import QL.Quantum.Stages.Rules.Along
public import QL.Quantum.Uniform.Rules
import QL.Quantum.Stages.Rules.Mat
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Data.Rat.Star
public import Mathlib.LinearAlgebra.Matrix.Echelon.Basic

/-! # Uniform staged circuits: computed controls, regrouped registers, rounds, case distinctions -/

public section

/-! ## Operators of these forms; the forms on some of the basis states -/

namespace QL

open Ket
open Crypto (piKron)
open scoped Kronecker

namespace Staged

variable {A B A' B' A₀ B₀ J K : Type}

@[simp] theorem adj_adj (C : Staged A B) : C.adj.adj = C := by
  induction C <;> simp [adj, *]

@[simp] theorem mat_cleanBut [Enc K] [DecidableEq A] (v : A → K) (rest : A → B) : (cleanBut v rest).mat = 1 :=
  mat_only ..

@[simp] theorem mat_each (n : ℕ) (C : Fin n → Staged A B) : (each n C).mat = piKron fun k => (C k).mat := by
  induction n with
  | zero => ext; simp [each, map, piKron, Subsingleton.elim _ (nofun : Fin 0 → B)]
  | succ n ih =>
    have last := mat_seq_equiv (tensor (C 0) (each n (Fin.tail C))) (Fin.consEquiv fun _ => B)
    rw [each, mat_map_seq]
    ext y x
    refine (congrFun₂ last y (x 0, Fin.tail x)).trans ?_
    simp [ih, piKron, Fin.prod_univ_succ, Fin.consEquiv, Fin.tail]

@[simp] theorem mat_eachOf [Enumeration J] [Fintype J] (C : J → Staged A B) :
    (eachOf C).mat = piKron fun j => (C j).mat := by
  have last := mat_seq_equiv (each _ fun k => C (Enumeration.equiv J k)) ((Enumeration.equiv J).arrowCongr (.refl B))
  rw [eachOf, mat_map_seq]
  ext y x
  refine (congrFun₂ last y fun k => x (Enumeration.equiv J k)).trans ?_
  simpa [piKron] using (Enumeration.equiv J).prod_comp fun j => (C j).mat (y j) (x j)

namespace Along

variable {e : A₀ → A} {e' : B₀ → B}

theorem controlled {K₀ : Type} [Enc K₀] [Enc K] {φ : K₀ → K} {C₀ : K₀ → Staged A₀ B₀} {C : K → Staged A B}
    (inj : φ.Injective) (same : ∀ k, enc (φ k) = enc k) (src : e.Injective) (tgt : e'.Injective)
    (h : ∀ k, Along e e' (C₀ k) (C (φ k))) : Along (Prod.map φ e) (Prod.map φ e') (controlled C₀) (controlled C) := by
  refine (map (inj.prodMap src) (inj.sigma_map fun _ => src) (fun _ => rfl) ?_).seq
    (((ctl inj h).guarded (fun ⟨k, _⟩ => same k) fun ⟨k, _⟩ => same k).seq
      (map (inj.sigma_map fun _ => tgt) (inj.prodMap tgt) (fun _ => rfl) ?_))
  · rintro ⟨k, a⟩ ⟨p, ⟨⟩⟩
    exact ⟨(p.1, p.2), rfl⟩
  · rintro ⟨k, b⟩ ⟨p, ⟨⟩⟩
    exact ⟨⟨p.1, p.2⟩, rfl⟩

/-- The value ranges over a smaller type `K₀`. -/
theorem givenOn {K₀ : Type} [Enc K₀] [Enc K] {φ : K₀ → K} (inj : φ.Injective) (same : ∀ k, enc (φ k) = enc k) {v : K₀}
    {C₀ : K₀ → Staged A₀ B₀} {C : K → Staged A B} (h : ∀ k, Along e e' (C₀ k) (C (φ k))) :
    Along e e' (given v C₀) (given (φ v) C) :=
  have fresh {A₀ A : Type} {e : A₀ → A} (src : e.Injective) : Along e (Prod.map φ e) (.map (v, ·)) (.map (φ v, ·)) :=
    map src (inj.prodMap src) (fun _ => rfl) fun _ ⟨p, same⟩ => ⟨p.2, congrArg Prod.snd same⟩
  (fresh (h v).src).seq ((holds (v := fun x => enc x.1) (inj.prodMap (h v).src) fun p => same p.1).seq
    ((controlled inj same (h v).src (h v).tgt h).seq ((holds (v := fun x => enc x.1) (inj.prodMap (h v).tgt)
      fun p => same p.1).seq (fresh (h v).tgt).adj)))

theorem given [Enc K] {v : K} {C₀ : K → Staged A₀ B₀} {C : K → Staged A B} (h : ∀ k, Along e e' (C₀ k) (C k)) :
    Along e e' (given v C₀) (given v C) := givenOn Function.injective_id (fun _ => rfl) h

theorem writes {K₀ : Type} [Enc K₀] [Enc K] {f₀ : A₀ → B₀} {f : A → B} {v₀ : B₀ → K₀} {v : B → K} (inj : e.Injective)
    (inj' : e'.Injective) (eq : ∀ a, f (e a) = e' (f₀ a)) (into : ∀ a, f a ∈ Set.range e' → a ∈ Set.range e)
    (same : ∀ b, enc (v (e' b)) = enc (v₀ b)) : Along e e' (writes f₀ v₀) (writes f v) :=
  (map inj inj' eq into).seq (holds inj' same)

theorem clean {v₀ : A₀ → BinaryTree} {v : A → BinaryTree} (inj : e.Injective) (same : ∀ a, v (e a) = v₀ a) :
    Along e e (clean v₀) (clean v) := only inj (fun a => congrArg BinaryTree.bitAt (same a)) fun _ _ => .rfl

theorem cleanBut {H₀ H : Type} [Enc K] {v₀ : A₀ → K} {v : A → K} {rest₀ : A₀ → H₀} {rest : A → H} {d : H₀ → H}
    (inj : e.Injective) (inj' : d.Injective) (same : ∀ a, v (e a) = v₀ a) (same' : ∀ a, rest (e a) = d (rest₀ a)) :
    Along e e (cleanBut v₀ rest₀) (cleanBut v rest) :=
  only inj (fun a => by rw [same]) fun a a' => by rw [same', same', inj'.eq_iff]

theorem tidy [Enc A₀] [Enc A] [Enc B₀] [Enc B] {C₀ : Staged A₀ B₀} {C : Staged A B} (h : Along e e' C₀ C)
    (same : ∀ a, enc (e a) = enc a) (same' : ∀ b, enc (e' b) = enc b) : Along e e' (tidy C₀) (tidy C) :=
  (clean h.src same).seq (h.seq (clean h.tgt same'))

end Along

end Staged

end QL

/-! ## The uniform circuits -/

namespace QL.QStg

variable {Q : QCtx} {rev : Prop} {A B K : Q.all.ι → Type} [∀ j, Enc (A j)] [∀ j, Enc (B j)] [∀ j, Enc (K j)]
  {P P₁ : ∀ j, A j → Prop} {P' P₁' : ∀ j, B j → Prop} {E E' : ∀ j, Staged (A j) (B j)} [Phase] [Extra]

/-- Before and after the circuit nothing is left but the encoding of the register. -/
theorem tidy (h : QStg Q rev P P' E) : QStg Q rev P P' fun j => .tidy (E j) := h.cleaned.fromClean

/-- The inverse is not needed. -/
theorem drop (h : QStg Q rev P P' E) : QStg Q False P P' E :=
  ⟨h.ok, h.src, h.tgt, h.built.forget nofun⟩

section
variable {R : ∀ j, K j → Prop}

/-- The circuit acts on the first register. -/
theorem first (h : QStg Q rev P P' E) (hK : Q.Occ K R) :
    QStg Q rev (fun j x => P j x.1 ∧ R j x.2) (fun j x => P' j x.1 ∧ R j x.2) fun j => .onFst fun _ => E j :=
  (onFst (P := fun j _ => P j) (P' := fun j _ => P' j) (E := fun j _ => E j) h.ok hK (h.weaken hK.small)).iff
    (fun _ _ => and_comm) fun _ _ => and_comm

/-- After the circuit nothing is left that was computed from the first register. -/
theorem released {K' : Q.all.ι → Type} [∀ j, Enc (K' j)] {R' : ∀ j, K' j → Prop} {E : ∀ j, Staged (A j) (K' j × K j)}
    (h : QStg Q rev P (fun j x => R' j x.1 ∧ R j x.2) E) (hK' : Q.Occ K' R') (hK : Q.Occ K R) :
    QStg Q rev P (fun j x => R' j x.1 ∧ R j x.2) fun j => (E j).seq (.onFst fun _ => .clean enc) :=
  h.seq ((clean h.ok hK' fun _ _ _ => rfl).first hK)

/-- The register consists of the parts `v a` and `rest a`, which are put on different tapes. -/
theorem cleanBut {H : Q.all.ι → Type} [∀ j, Enc (H j)] {S : ∀ j, H j → Prop} {v : ∀ j, A j → K j}
    {rest : ∀ j, A j → H j} (hQ : Q.Ok) (hA : Q.Occ A P) (hK : Q.Occ K R) (hH : Q.Occ H S) (g : ∀ j, H j × K j → A j)
    (hf : Poly (Q.all.ext A P) fun p => (rest p.1 p.2.1, v p.1 p.2.1))
    (hg : Poly (Q.all.ext (fun j => H j × K j) fun j b => ∃ a, P j a ∧ (rest j a, v j a) = b) fun p => g p.1 p.2.1)
    (gf : ∀ j a, P j a → g j (rest j a, v j a) = a) (maps : ∀ j a, P j a → S j (rest j a) ∧ R j (v j a)) :
    QStg Q rev P P fun j => .cleanBut (v j) (rest j) := by
  let parts j a := tapes [Q.all.inp j, .nil, .cons (Q.all.inp j) (enc (rest j a)), enc (v j a)]
  have apart : (Contents.when P parts).Apart Q.all.inp :=
    Contents.apart_when (fun _ _ _ _ e => congrFun e 0) fun j a a' p p' e => by
      rw [← gf j a p, hH.inj j _ _ (maps j a p).1 (maps j a' p').1 (BinaryTree.cons.inj (congrFun e 2)).2,
        hK.inj j _ _ (maps j a p).2 (maps j a' p').2 (congrFun e 3), gf j a' p']
  have regroup := Moves.of_inverse hQ hA.small (hH.prod hK).small g hf hg gf maps
  have split := Moves.unpack (A := fun j _ => K j) hQ (hH.sigma (P := fun j _ => R j) hK.weaken).small
  have move := (Runs.comp regroup fun p : Σ j, {a // P j a} => ⟨p.1, p.2⟩).trans
    (Runs.comp split fun p : Σ j, {a // P j a} => ⟨p.1, ⟨rest _ p.2, v _ p.2⟩, maps _ _ p.2.2⟩)
  refine ⟨hQ, hA, hA, (Staging.only 3 apart (fun _ _ _ hu => (Contents.when_eq_some.1 hu).2 ▸ rfl)
    fun j a a' near _ hu _ hu' => ?_).between move (fun m => ⟨m, m⟩) hA.apart apart apart hA.apart⟩
  rw [← (Contents.when_eq_some.1 hu).2, ← (Contents.when_eq_some.1 hu').2]
  rintro (_ | _ | _ | _ | _) other <;> simp_all [parts, tapes]

/-- The circuit acts on the second register. -/
theorem second (h : QStg Q rev P P' E) (hK : Q.Occ K R) :
    QStg Q rev (fun j x => R j x.1 ∧ P j x.2) (fun j x => R j x.1 ∧ P' j x.2) fun j => .onSnd fun _ => E j :=
  onSnd (P := fun j _ => P j) (P' := fun j _ => P' j) (E := fun j _ => E j) h.ok hK (h.weaken hK.small)

end

/-- `E j 0 ⊗ … ⊗ E j (n - 1)`; the index is a further parameter. -/
theorem eachFin {n : Q.par.ι → ℕ} (hQ : Q.Ok) (hn : PolyU Q.par n) (hA : Q.Occ A P) (hB : Q.Occ B P')
    {E : ∀ j, Fin (n (Q.π j)) → Staged (A j) (B j)}
    (h : QStg (Q.extPar (fun i => Fin (n i)) fun _ _ => True) rev (fun p => P p.1) (fun p => P' p.1)
      fun p => E p.1 p.2.1) :
    QStg Q rev (fun j x => ∀ i, P j (x i)) (fun j x => ∀ i, P' j (x i)) fun j => .each _ (E j) := by
  have index : Poly (Q.round n).par fun p => (⟨p.2.1.n, p.2.2⟩ : Fin (n p.1)) := PolyU.toPoly .var
  have round := h.via (hQ.round n) (φ₀ := fun p => ⟨p.1, ⟨p.2.1.n, p.2.2⟩, trivial⟩)
    ⟨fun _ => rfl, Ctx.Le.refl.ext.cut index fun _ => trivial,
      (Ctx.Le.refl (Γ := Q.all)).ext.cut ((hQ.round n).poly index) fun _ => trivial⟩
  refine (each (E := fun j l => if hl : l < n (Q.π j) then E j ⟨l, hl⟩ else .step 0) hQ hn hA hB
    (round.congr fun p => ?_)).congr fun j => by simp
  rw [dite_eq_left (c := p.2.1.n < n (Q.π p.1)) p.2.2]

/-- The same for a family of registers with the index set `J`. -/
theorem eachOf {J : Q.par.ι → Type} [∀ i, Enumeration (J i)] [∀ i, Enc (J i)] [∀ i, Enc.Injective (J i)] (hQ : Q.Ok)
    (hJ : PolyEnum Q.par J) (hA : Q.Occ A P) (hB : Q.Occ B P') {E : ∀ j, J (Q.π j) → Staged (A j) (B j)}
    (h : QStg (Q.extPar J fun _ _ => True) rev (fun p => P p.1) (fun p => P' p.1) fun p => E p.1 p.2.1) :
    QStg Q rev (fun j x => ∀ i, P j (x i)) (fun j x => ∀ i, P' j (x i)) fun j => .eachOf (E j) := by
  have hn := hJ.enumCard
  have index : Poly (Q.extPar (fun i => Fin (Enumeration.card (J i))) fun _ _ => True).par fun p =>
      Enumeration.equiv (J p.1) p.2.1 :=
    .enumEquiv hJ.weaken .var
  have numbered := h.via (hQ.extPar (fun i => Fin (Enumeration.card (J i))) fun _ _ => True)
    (φ₀ := fun p => ⟨p.1, Enumeration.equiv _ p.2.1, trivial⟩) (φ := fun p => ⟨p.1, Enumeration.equiv _ p.2.1, trivial⟩)
    ⟨fun _ => rfl, Ctx.Le.refl.ext.cut index fun _ => trivial,
      (Ctx.Le.refl (Γ := Q.all)).ext.cut ((hQ.extPar ..).poly index) fun _ => trivial⟩
  have middle := eachFin hQ hn hA hB (E := fun j k => E j (Enumeration.equiv _ k)) numbered
  have hJ' := hQ.poly hJ
  have all {S : Q.all.ι → Type} (R : ∀ j, S j → Prop) j (y : Fin (Enumeration.card (J (Q.π j))) → S j) :
      (∀ i, R j (y ((Enumeration.equiv _).symm i))) ↔ ∀ k, R j (y k) :=
    ((Enumeration.equiv _).symm.surjective.forall (p := fun k => R j (y k))).symm
  have all' {S : Q.all.ι → Type} (R : ∀ j, S j → Prop) j (x : J (Q.π j) → S j) :
      (∀ k, R j (x (Enumeration.equiv _ k))) ↔ ∀ i, R j (x i) :=
    ((Enumeration.equiv _).surjective.forall (p := fun i => R j (x i))).symm
  have number {S : Q.all.ι → Type} [∀ j, Enc (S j)] {R} :
      Poly (Q.all.ext (fun j => J (Q.π j) → S j) R) fun p k => p.2.1 (Enumeration.equiv _ k) :=
    .lam (.fin (hQ.poly hn).weaken) (by poly)
  have name {S : Q.all.ι → Type} [∀ j, Enc (S j)] {R} :
      Poly (Q.all.ext (fun j => Fin (Enumeration.card (J (Q.π j))) → S j) R) fun p i =>
        p.2.1 ((Enumeration.equiv _).symm i) :=
    .lam hJ'.weaken (by poly)
  have before := equiv (rev := rev) hQ (hA.family hQ hJ) (f := fun _ x k => x (Enumeration.equiv _ k))
    (fun _ y i => y ((Enumeration.equiv _).symm i))
    (middle.src.mono fun j y => (all P j y).1) number name (fun _ _ => by simp) fun _ _ => by simp
  have after := equiv (rev := rev) hQ middle.tgt (f := fun _ y i => y ((Enumeration.equiv _).symm i))
    (fun _ x k => x (Enumeration.equiv _ k))
    ((hB.family hQ hJ).mono fun j x => (all' P' j x).1) name number (fun _ _ => by simp) fun _ _ => by simp
  exact (before.iff (fun _ _ => .rfl) (all P)).seq (middle.seq (after.iff (fun _ _ => .rfl) (all' P')))

/-- `v` is computed into fresh qubits. -/
private theorem fresh [∀ j, Enc.Injective (K j)] (hQ : Q.Ok) (hA : Q.Occ A P) {v : ∀ j, K j} (hv : Poly Q.all v) :
    QStg Q rev P (fun j x => x.1 = v j ∧ P j x.2) fun j => .map (v j, ·) :=
  map hQ hA ((QCtx.Occ.of_small hv.small).prod hA) (fun _ => Prod.snd) (hv.weaken.mk .var) Poly.var.snd
    (fun _ _ _ => rfl) (fun _ _ o => ⟨rfl, o⟩) fun _ _ b o =>
      ⟨b.2, o.2, fun _ => ⟨fun e => congrArg Prod.snd e, fun e => Prod.ext o.1.symm e⟩⟩

/-- P01 Convention A.9, Classical computations: `v` is computed, controls the circuit, and is uncomputed. -/
theorem given [∀ j, Enc.Injective (K j)] {v : ∀ j, K j} {C : ∀ j, K j → Staged (A j) (B j)} (hQ : Q.Ok) (hA : Q.Occ A P)
    (hB : Q.Occ B P') (hv : Poly Q.all v)
    (h : QStg (Q.ext K fun j k => k = v j) rev (fun p => P p.1) (fun p => P' p.1) fun p => C p.1 p.2.1) :
    QStg Q rev P P' fun j => .given (v j) (C j) :=
  have first := fresh (rev := rev) hQ hA hv
  have last := fresh (rev := True) hQ hB hv
  have block := controlled (P := fun j _ => P j) (P' := fun j _ => P' j) hQ (.of_small hv.small) h
  first.seq ((holds hQ first.tgt [false] fun _ _ _ => rfl).seq
    (block.seq ((holds hQ last.tgt [false] fun _ _ _ => rfl).seq last.adj)))

/-- The circuit reads the value from the qubits that hold it. -/
theorem given_share [∀ j, Enc.Injective (K j)] {v : ∀ j, K j} {C : ∀ j, K j → Staged (A j) (B j)} (hQ : Q.Ok)
    (hv : Poly Q.all v) (h : Poly (Q.ext K fun j k => k = v j).all (fun p => v p.1) →
      QStg (Q.ext K fun j k => k = v j) rev (fun p => P p.1) (fun p => P' p.1) fun p => C p.1 (v p.1)) :
    QStg Q rev P P' fun j => .given (v j) (C j) :=
  have inner := h (Poly.var.congr fun p => p.2.2)
  have computed := Ctx.Le.refl.cut (P := fun j k => k = v j) hv fun _ => rfl
  given hQ (inner.src.le computed) (inner.tgt.le computed) hv (inner.congr fun p => by rw [p.2.2])

/-- A classical step and a part of its result. -/
theorem writes {f : ∀ j, A j → B j} {v : ∀ j, B j → K j} (h : QStg Q rev P P' fun j => .map (f j))
    (path : List Bool) (part : ∀ j b, P' j b → (enc b).part? path = some (enc (v j b)))
    (left : ∀ b ∈ path, b = false := by decide) : QStg Q rev P P' fun j => .writes (f j) (v j) :=
  h.seq (holds h.ok h.tgt path part left)

/-- … a part that stands at no fixed place. -/
theorem writesCopy {f : ∀ j, A j → B j} {v : ∀ j, B j → K j} (h : QStg Q rev P P' fun j => .map (f j))
    (hv : Poly (Q.all.ext B P') fun p => v p.1 p.2.1) : QStg Q rev P P' fun j => .writes (f j) (v j) :=
  h.seq (holdsCopy h.ok h.tgt hv)

/-- A value is computed from the register into fresh qubits. -/
theorem label {v : ∀ j, A j → K j} {R : ∀ j, K j → Prop} (hQ : Q.Ok) (hA : Q.Occ A P) (hK : Q.Occ K R)
    (hv : Poly (Q.all.ext A P) fun p => v p.1 p.2.1) (mem : ∀ j a, P j a → R j (v j a)) :
    QStg Q True P (fun j x => R j x.1 ∧ P j x.2 ∧ v j x.2 = x.1) fun j => .map fun a => (v j a, a) :=
  map hQ hA ((hK.prod hA).mono fun _ _ o => ⟨o.1, o.2.1⟩) (fun _ => Prod.snd) (hv.mk .var) Poly.var.snd
    (fun _ _ _ => rfl) (fun j a o => ⟨mem j a o, o, rfl⟩) fun _ _ x o =>
      ⟨x.2, o.2.1, fun _ => ⟨fun e => congrArg Prod.snd e, fun e => e ▸ Prod.ext o.2.2 rfl⟩⟩

/-- A value is computed from the register, controls the circuit, and is uncomputed from the result. -/
theorem computing {v : ∀ j, A j → K j} {v' : ∀ j, B j → K j} {R : ∀ j, K j → Prop}
    {C : ∀ j, K j → Staged (A j) (B j)} (hQ : Q.Ok) (hA : Q.Occ A P) (hB : Q.Occ B P') (hK : Q.Occ K R)
    (hv : Poly (Q.all.ext A P) fun p => v p.1 p.2.1) (hv' : Poly (Q.all.ext B P') fun p => v' p.1 p.2.1)
    (mem : ∀ j a, P j a → R j (v j a)) (mem' : ∀ j b, P' j b → R j (v' j b))
    (h : QStg (Q.ext K R) rev (fun p a => P p.1 a ∧ v p.1 a = p.2.1) (fun p b => P' p.1 b ∧ v' p.1 b = p.2.1)
      fun p => C p.1 p.2.1) : QStg Q rev P P' fun j => .computing (v j) (v' j) (C j) :=
  tidy <| ((label hQ hA hK hv mem).oneWay.writes (v := fun _ => Prod.fst) [false] fun _ _ _ => rfl).seq
    ((controlled (P := fun j k a => P j a ∧ v j a = k) (P' := fun j k b => P' j b ∧ v' j b = k) hQ hK h).seq
      ((label hQ hB hK hv' mem').writes (v := fun _ => Prod.fst) [false] fun _ _ _ => rfl).adj)

theorem through {f : ∀ j, A j → B j} {C : ∀ j, Staged (B j) (B j)} (hf : QStg Q True P P' fun j => .map (f j))
    (h : QStg Q rev P' P' C) : QStg Q rev P P fun j => .through (f j) (C j) :=
  hf.undoing h

theorem rounds {n : Q.par.ι → ℕ} {C : ∀ j, Fin (n (Q.π j)) → Staged (A j) (A j)} (hQ : Q.Ok) (hn : PolyU Q.par n)
    (hA : Q.Occ A P) (h : QStg (Q.round n) rev (fun p => P p.1) (fun p => P p.1) fun p => C p.1 ⟨p.2.1.n, p.2.2⟩) :
    QStg Q rev P P fun j => .rounds _ (C j) :=
  iter (S := fun j _ => A j) (P := fun j _ => P j) hQ hn hA
    (h.congr fun p => by rw [dite_eq_left (c := p.2.1.n < n (Q.π p.1)) p.2.2])

/-- The circuits `V j 0, …, V j (n - 1)` one after the other are the stages of `C j`. -/
theorem sequence {n : Q.par.ι → ℕ} {V : ∀ j, ℕ → Staged (A j) (A j)} {C : ∀ j, Staged (A j) (A j)} (hQ : Q.Ok)
    (hn : PolyU Q.par n) (hA : Q.Occ A P)
    (h : QStg (Q.round n) rev (fun p => P p.1) (fun p => P p.1) fun p => V p.1 p.2.1.n)
    (whole : ∀ i {X Θ : Type} (ψ : X → Q.all.ι) (lay : Layout (Ops.Place Θ Wire) fun x => A (ψ x)) (D : ℕ → Circ Wire),
      (∀ x, Q.π (ψ x) = i) →
        (∀ l < n i, Compiles ((Gate.ops Wire False).hardware Θ rev) (D l) (fun x => V (ψ x) l) lay lay) →
        Compiles ((Gate.ops Wire False).hardware Θ rev) ((List.range (n i)).flatMap D) (fun x => C (ψ x)) lay lay) :
    QStg Q rev P P C :=
  ⟨hQ, hA, hA, .rounds (h.built.wrap (x := fun p : (Q.round n).all.ι => Q.all.inp p.1)
    (w := fun p : (Q.round n).all.ι => enc p.2.1) (Moves.round h.ok) (fun _ _ _ => id) h.src.apart h.src.apart)
    (fun _ => Wired.Off.nil.rounds hn) fun _ i D _ hD X Θ ψ τ inj => whole i (ψ ·) _ D (fun x => (ψ x).2) fun l hl =>
      hD l hl X Θ (fun x => ⟨⟨ψ x, ⟨l⟩, hl.trans_eq (congrArg n (ψ x).2.symm)⟩, Sigma.subtype_ext (ψ x).2 rfl⟩) τ inj⟩

/-- One of two circuits, as the parameters say. -/
theorem ite {c : Q.par.ι → Prop} [DecidablePred c] (hc : Poly Q.par c) (h : QStg Q rev P P' E)
    (h' : QStg Q rev P P' E') : QStg Q rev P P' fun j => if c (Q.π j) then E j else E' j := by
  obtain ⟨D, wired, wf, built⟩ := h.built.exists_gates
  obtain ⟨D', wired', wf', built'⟩ := h'.built.exists_gates
  refine ⟨h.ok, h.src, h.tgt, Staging.of_gates (D := fun i => if c i then D i else D' i) ⟨.ite' hc wired.1 wired'.1,
    (wired.2.append wired'.2).mono 1 fun i => by split <;> simp +contextual⟩ (fun i => ?_) fun i X Θ ψ τ inj => ?_⟩
  · split
    exacts [wf i, wf' i]
  · simp only [(ψ _).2]
    split
    exacts [built i X Θ ψ τ inj, built' i X Θ ψ τ inj]

/-- Larger registers, of which only the former basis states occur. -/
theorem along {A₀ B₀ : Q.all.ι → Type} [∀ j, Enc (A₀ j)] [∀ j, Enc (B₀ j)] {P : ∀ j, A₀ j → Prop}
    {P' : ∀ j, B₀ j → Prop} {E₀ : ∀ j, Staged (A₀ j) (B₀ j)} (h : QStg Q rev P P' E₀) {e : ∀ j, A₀ j → A j}
    {e' : ∀ j, B₀ j → B j} (hE : ∀ j, (E₀ j).Along (e j) (e' j) (E j)) (same : ∀ j a, enc (e j a) = enc a)
    (same' : ∀ j b, enc (e' j b) = enc b) :
    QStg Q rev (fun j a => ∃ a₀, P j a₀ ∧ e j a₀ = a) (fun j b => ∃ b₀, P' j b₀ ∧ e' j b₀ = b) E := by
  have occ {S₀ S : Q.all.ι → Type} [∀ j, Enc (S₀ j)] [∀ j, Enc (S j)] {R : ∀ j, S₀ j → Prop} {d : ∀ j, S₀ j → S j}
      (o : Q.Occ S₀ R) (same : ∀ j a, enc (d j a) = enc a) : Q.Occ S fun j a => ∃ a₀, R j a₀ ∧ d j a₀ = a := by
    obtain ⟨_, bound, le⟩ := o.small
    refine ⟨.of_le bound ?_, ?_⟩
    · rintro j _ ⟨a, mem, rfl⟩
      exact (congrArg BinaryTree.size (same j a)).trans_le (le j a mem)
    · rintro j _ _ ⟨a, mem, rfl⟩ ⟨a', mem', rfl⟩ eq
      rw [o.inj j a a' mem mem' (by rw [← same, eq, same])]
  have places {S₀ S : Q.all.ι → Type} [∀ j, Enc (S₀ j)] [∀ j, Enc (S j)] {R : ∀ j, S₀ j → Prop} {d : ∀ j, S₀ j → S j}
      (inj : ∀ j, (d j).Injective) (same : ∀ j a, enc (d j a) = enc a) {X Θ : Type} (ψ : X → Q.all.ι) (τ : X → Θ) :
      Layout.Along (fun x => d (ψ x)) (Seats.places (fun k a => (Q.held R k a).map lay) ψ τ)
        (Seats.places (fun k a => (Q.held (fun j a => ∃ a₀, R j a₀ ∧ d j a₀ = a) k a).map lay) ψ τ) :=
    ⟨fun x a => congrArg (Option.map _ <| Option.map _ ·)
      (Contents.when_congr (by simp [(inj _).eq_iff]) (by rw [same])), fun x a off => Option.map_eq_none_iff.2
        (Option.map_eq_none_iff.2 (ite_eq_right fun ⟨a₀, _, eq⟩ => off ⟨a₀, eq⟩))⟩
  exact ⟨h.ok, occ h.src same, occ h.tgt same', h.built.imp (fun _ => id) fun _ _ _ _ built X Θ ψ τ inj =>
    (built X Θ ψ τ inj).along (Acts.ignores ..) (fun x => hE (ψ x)) (places (fun j => (hE j).src) same (ψ ·) τ)
      (places (fun j => (hE j).tgt) same' (ψ ·) τ)⟩

end QL.QStg
