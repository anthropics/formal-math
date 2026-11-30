/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Crypto.Circuit.Operator
public import Crypto.World.Close
import Batteries.Data.BitVec.Lemmas
import Crypto.Lang.Laws

/-! # A circuit applies its operator

`ActsOn F Q t K a` is `Comp.Acts` for a computation on the wires `Q` whose coherent calls are answered by `F`, with
operators on the basis states of `Q`. It has a rule for each way in which statements handle qubits. -/

namespace Crypto.Lang

open Matrix Quantum Crypto.Comp

variable {Ω Ξ α β ι : Type} [Fintype ι] {Θ : QSig Ω Ξ} {F : Θ.QOracle} {R W R' W' : Ctx} {Q Q' : List Shape} {s : Shape}

namespace Operator

public theorem toBits_lift {σ : Args (Wires R W Q) Q'} {r w} (h : σ.Distinct r w) (U : Operator Q') :
    toBits (h.lens.lift U) = onWires (toBits U) (fun j => σ.window r w j) (numQubits Q) := by
  have inj : Function.Injective fun j : Fin (numQubits Q') => σ.window r w j :=
    fun i j e => Fin.ext (h.window_inj i.2 j.2 e)
  have lt (j : Fin (numQubits Q')) : σ.window r w j < numQubits Q := σ.window_lt j.2
  have inj' : Function.Injective fun j => (⟨_, lt j⟩ : Fin _) := fun _ _ e => inj (Fin.mk.inj e)
  have get (x) : σ.getBits r w (Basis.equiv Q x) = Basis.equiv Q' (pick (fun j => ⟨_, lt j⟩) x) :=
    Basis.ext fun j hj => by simp [σ.bit_getBits _ hj, hj, σ.window_lt hj, pick]
  have put (x y) : σ.putBits r w (Basis.equiv Q x) (Basis.equiv Q' y) =
      Basis.equiv Q (setBits (fun j => ⟨_, lt j⟩) y x) :=
    Args.ext_window (fun i hi => by
        rw [h.bit_putBits _ _ hi, Basis.bit_equiv _ hi, Basis.bit_equiv _ (σ.window_lt hi),
          getElem_setBits_at inj' y x ⟨i, hi⟩ rfl])
      fun j hj off => by
        rw [σ.bit_putBits_of_ne _ _ off, Basis.bit_equiv _ hj, Basis.bit_equiv _ hj,
          getElem_setBits_off _ _ _ hj fun i => off i i.2]
  rw [onWires_eq_lift lt inj]
  ext; simp [toBits, Lens.lift_apply, wireLens, qubitLens, get, put]

/-- The action of a coherent call of `f` on the first variable. -/
public theorem toBits_query {a b : ℕ} (h : s.size = a + b) (f : BitVec a → BitVec b) :
    toBits (Q := s :: Q) (funMatrix fun q => (s.query f q.1, q.2)) = onWires (oracleU f) Fin.val _ := by
  rw [onWires_oracleU (by rw [numQubits]; omega)]
  refine toBits_funMatrix fun x => Prod.ext (Shape.read_congr fun j hj => ?_) (Basis.ext fun j hj => ?_)
  · have arg : (toBV fun i : Fin a => s.flat false (s.read x.getLsbD 0) i) = x.setWidth a := by
      ext i hi; simp [Shape.flat_read (show i < s.size by omega)]
    simp [Basis.equiv, arg, Shape.flat_read hj, Nat.lt_add_right _ hj, ← decide_not]
  · simp [Basis.equiv, Basis.bit_read hj, BitVec.getLsbD_of_ge _ (s.size + j - a) (show b ≤ _ by omega)]

end Operator

/-- The basis states of new and old wires as bit strings, the new wires on top. -/
theorem exists_equiv_fresh (s : Shape) (Q : List Shape) : ∃ e : BitVec (numQubits Q + s.size) ≃ Basis (s :: Q),
    (∀ y, funMatrix (glue · y) = (funMatrix fun q => (s.read y.getLsbD 0, q)).submatrix e (Basis.equiv Q)) ∧
      ∀ K : Operator (s :: Q), onWires K.toBits (fun j => exchange (numQubits Q) s.size j) _ = K.submatrix e e := by
  have hρ : IsPlacement (s.size + numQubits Q) (numQubits Q + s.size) (exchange (numQubits Q) s.size) :=
    isPlacement_exchange
  have lt (j : Fin (numQubits (s :: Q))) := hρ.lt j j.2
  have onto (x y) : AgreeOff (fun j => (⟨_, lt j⟩ : Fin _)) x y := fun p hp =>
    (hp ⟨if p < numQubits Q then s.size + p else p - numQubits Q, by rw [numQubits]; split <;> omega⟩ (Fin.ext <| by
      dsimp only [exchange]; split_ifs <;> index_bound)).elim
  have inj : Function.Injective (pick fun j => (⟨_, lt j⟩ : Fin _)) := fun x y e =>
    (setBits_pick (onto x x)).symm.trans (e ▸ setBits_pick (onto x y))
  have bij := (Fintype.bijective_iff_injective_and_card _).2 ⟨inj, by simp [numQubits, Nat.add_comm]⟩
  have parts (u y) : Basis.equiv (s :: Q) (pick (fun j => ⟨_, lt j⟩) (glue u y)) =
      (s.read y.getLsbD 0, Basis.equiv Q u) :=
    Prod.ext (Shape.read_congr fun j hj => by
      simp [pick, exchange, Nat.lt_add_right, hj, ← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_ofFnLE, getLsbD_glue])
      (Basis.ext fun j hj => by
        simp [Basis.equiv, Basis.bit_read, pick, exchange, hj, ← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_ofFnLE,
          getLsbD_glue])
  refine ⟨(Equiv.ofBijective _ bij).trans (Basis.equiv _), fun y => ?_, fun K => ?_⟩ <;> ext x u
  · exact if_congr ((((Basis.equiv _).injective.comp inj).eq_iff).symm.trans (iff_of_eq (congrArg _ (parts u y))))
      rfl rfl
  · exact (congrFun₂ (onWires_eq _ lt (hρ.injective.comp Fin.val_injective)) x u).trans (ite_eq_left (onto _ _))

public theorem Shape.read_zero (s : Shape) : s.read (0#s.size).getLsbD 0 = s.zero :=
  Shape.ext_flat false fun j hj => by simp [Shape.flat_read hj, Shape.flat_const _ hj]

/-- With calls answered by `F`, `t` applies `K i` to `Q` and returns `a i`, for an outcome `i`. -/
@[expose] public def ActsOn (F : Θ.QOracle) (Q : List Shape) (t : Comp Θ α) (K : ι → Operator Q) (a : ι → α) : Prop :=
  Acts (numQubits Q) (close F t) (fun i => (K i).toBits) a

/-- It applies `U` and returns `a`. -/
public abbrev AppliesOn (F : Θ.QOracle) (Q : List Shape) (t : Comp Θ α) (U : Operator Q) (a : α) : Prop :=
  ActsOn F Q t (fun _ : Unit => U) fun _ => a

variable {t : Comp Θ α} {K : ι → Operator Q} {a : ι → α}

namespace ActsOn

public theorem val_map (h : ActsOn F Q t K a) (f : α → ℝ) (ψ : Basis Q → ℂ) :
    val ((close F t).map f) (ψ ∘ Basis.equiv Q) = ∑ i, f (a i) * nsq (K i *ᵥ ψ) := by
  simp only [Acts.val_map h, Operator.toBits_mulVec, nsq, Function.comp,
    fun i => (Basis.equiv Q).sum_comp fun x => ‖(K i *ᵥ ψ) x‖ ^ 2]

public theorem done (a : α) : AppliesOn F Q (.done a) 1 a := by simpa [ActsOn] using Acts.done a

public theorem bind {ι' : ι → Type} [∀ i, Fintype (ι' i)] {f : α → Comp Θ β} {L : ∀ i, ι' i → Operator Q}
    {b : ∀ i, ι' i → β} (h : ActsOn F Q t K a) (hf : ∀ i, ActsOn F Q (f (a i)) (L i) (b i)) :
    ActsOn F Q (t.bind f) (fun p : Σ i, ι' i => L p.1 p.2 * K p.1) fun p => b p.1 p.2 := by
  simpa [ActsOn] using Acts.bind (f := fun a => close F (f a)) h hf

public theorem reindex {ι' : Type} [Fintype ι'] (h : ActsOn F Q t K a) (e : ι' ≃ ι) :
    ActsOn F Q t (fun i => K (e i)) fun i => a (e i) := Acts.reindex h e

public theorem congr {K' : ι → Operator Q} {a' : ι → α} (h : ActsOn F Q t K a) (hK : ∀ i, K i = K' i)
    (ha : ∀ i, a i = a' i) : ActsOn F Q t K' a' :=
  funext hK ▸ funext ha ▸ h

/-- A loop whose operators do not depend on the classical state, which stays in the range of `e`. -/
public theorem forM {σ τ : Type} {n : ℕ} (e : τ → σ) {f : Fin n → σ → Comp Θ σ} {K : Fin n → ι → Operator Q}
    {g : Fin n → τ → ι → τ} (h : ∀ i s, ActsOn F Q (f i (e s)) (K i) fun b => e (g i s b)) (s : τ) :
    ActsOn F Q (forM f (e s)) (fun z : Fin n → ι => prodRev fun i => K i (z i))
      fun z => e (Fin.foldl n (fun s i => g i s (z i)) s) := by
  induction n generalizing s with
  | zero => exact (done (e s)).reindex (Equiv.ofUnique ..)
  | succ n ih =>
    have := ((h 0 s).bind fun b => ih (fun i => h i.succ) (g 0 s b)).reindex
      ((Fin.consEquiv fun _ => ι).symm.trans (Equiv.sigmaEquivProd ..).symm)
    simpa [forM_succ, prodRev_succ, Fin.foldl_succ, Fin.tail] using this

end ActsOn

public theorem AppliesOn.bind {s : Comp Θ β} {U : Operator Q} {b : β} {f : β → Comp Θ α}
    (h : AppliesOn F Q s U b) (hf : ActsOn F Q (f b) K a) : ActsOn F Q (s.bind f) (fun i => K i * U) a :=
  (ActsOn.bind h fun _ => hf).reindex (Equiv.uniqueSigma _).symm

/-- A loop of operators applies their product. -/
public theorem AppliesOn.forM_prodRev {n : ℕ} {t : Fin n → Unit → Comp Θ Unit} {U : Fin n → Operator Q}
    (h : ∀ i, AppliesOn F Q (t i ()) (U i) ()) : AppliesOn F Q (forM t ()) (prodRev U) () :=
  (ActsOn.forM id (g := fun _ _ _ => ()) (fun i _ => h i) ()).reindex (Equiv.ofUnique ..)

namespace ActsOn

public theorem bind_applies {f : α → Comp Θ β} {U : ι → Operator Q} {b : ι → β} (h : ActsOn F Q t K a)
    (hf : ∀ i, AppliesOn F Q (f (a i)) (U i) (b i)) : ActsOn F Q (t.bind f) (fun i => U i * K i) b :=
  (h.bind hf).reindex (Equiv.sigmaUnique ..).symm

public theorem map (h : ActsOn F Q t K a) (f : α → β) : ActsOn F Q (t.map f) K fun i => f (a i) := by
  simpa [ActsOn] using Acts.map h f

public theorem place {σ : Args (Wires R W Q') Q} {r w} (hσ : σ.Distinct r w) (h : ActsOn F Q t K a) :
    ActsOn F Q' (place (σ.window r w) (numQubits Q) (numQubits Q') t) (fun i => hσ.lens.lift (K i)) a := by
  simpa [ActsOn, Operator.toBits_lift] using Acts.rename h hσ.isPlacement

/-- A procedure call. -/
public theorem run {σ : Actuals R W Q' R' W' Q} {d : R'.Val → W'.Val → Comp Θ W'.Val} {r w₀ w} {a : ι → W'.Val}
    (hσ : σ.Apart r w₀) (h : ActsOn F Q (d (σ.r.val (Src.get r w₀ w)) (σ.w.val (Place.get r w₀ w))) K a) :
    ActsOn F Q' (σ.run d r w₀ w) (fun i => (Args.Distinct.lens hσ.2.1).lift (K i)) fun i => σ.w.put r w₀ (a i) w :=
  (h.place hσ.2.1).map _

/-- The rule for `invoke`. -/
public theorem invoke {Q'} {σ : Actuals R W Q R' W' Q'} {a} {S : Stmt Θ R' W' Q'} {K : ι → Operator Q'}
    {b : ι → W'.Val} {r w} (h : ActsOn F Q' (⟦S⟧ (σ.r.val (Src.get r w w)) (σ.w.val (Place.get r w w))) K b) :
    ActsOn F Q (⟦.invoke σ a S⟧ r w) (fun i => (Args.Distinct.lens (a r w).2.1).lift (K i))
      fun i => σ.w.put r w (b i) w :=
  run (a r w) h

/-- The rule for `each`. -/
public theorem each {Q' n} {c : Sz R W n} {σ : LoopArgs R W Q n R' W' Q'} {a} {S : Stmt Θ R' W' Q'}
    {K : ι → Operator Q'} {g : R'.Val → W'.Val → ι → W'.Val} (h : ∀ r w, ActsOn F Q' (⟦S⟧ r w) K (g r w)) (r w) :
    ActsOn F Q (⟦.each c σ a S⟧ r w)
      (fun z : Fin n → ι => prodRev fun i => (Args.Distinct.lens (a r w i).2.1).lift (K (z i)))
      fun z => Fin.foldl n (fun y i => (σ.at i).w.put r w
        (g ((σ.at i).r.val (Src.get r w y)) ((σ.at i).w.val (Place.get r w y)) (z i)) y) w :=
  forM id (fun i _ => run (a r w i) (h _ _)) w

public theorem measure (p : Wires R W Q .one) (r w) (f : Bool → α) :
    ActsOn F Q (.ask .measure (p.first r w) fun b => .done (f b))
      (fun b => diagonal fun q => if p.get r w q = b then 1 else 0) f := by
  have lt : p.first r w < numQubits Q := p.first_add_le
  have e (x) : p.get r w (Basis.equiv Q x) = x.getLsbD (p.first r w) := by
    simpa [lt, Shape.flat] using p.flat_get (r := r) (w := w) (Basis.equiv Q x) Nat.one_pos
  rw [ActsOn,
    funext fun b => show Operator.toBits (diagonal fun q => if p.get r w q = b then 1 else 0) = measP (p.first r w) b by
    simp only [Operator.toBits, measP, submatrix_diagonal_equiv, Function.comp_def]
    exact congrArg _ (funext fun x => by rw [e])]
  exact Acts.measure lt f

/-- On new wires: the operators, with the new qubits on top. -/
public theorem exists_acts_fresh {K : ι → Operator (s :: Q)} (h : ActsOn F (s :: Q) t K a) :
    ∃ e : BitVec (numQubits Q + s.size) ≃ Basis (s :: Q),
      (∀ y, funMatrix (glue · y) = (funMatrix fun q => (s.read y.getLsbD 0, q)).submatrix e (Basis.equiv Q)) ∧
      Acts (numQubits Q + s.size) (rename (exchange (numQubits Q) s.size) (close F t))
        (fun i => (K i).submatrix e e) a :=
  have ⟨e, fill, place⟩ := exists_equiv_fresh s Q
  ⟨e, fill, (funext fun i => place (K i)) ▸ (Acts.rename h (isPlacement_exchange (Nat.add_comm ..) le_rfl) :)⟩

/-- New wires that end in the basis state `z i`. -/
public theorem withFresh {K : ι → Operator (s :: Q)} {L : ι → Operator Q} {z : ι → s.Val Bool}
    (h : ActsOn F (s :: Q) t K a) (hK : ∀ i, K i * s.alloc Q = funMatrix (fun q => (z i, q)) * L i) :
    ActsOn F Q (withFresh s.size (numQubits Q) t) L a := by
  obtain ⟨e, fill, acts⟩ := h.exists_acts_fresh
  have read (x) : s.read (toBV fun j : Fin s.size => s.flat false x j).getLsbD 0 = x :=
    Shape.ext_flat false fun j hj => by simp [Shape.flat_read, hj]
  rw [ActsOn, Lang.withFresh, close_withQubits, close_rename]
  refine acts.withQubits (z := fun i => toBV fun j => s.flat false (z i) j) fun i => ?_
  rw [fill, fill, read, s.read_zero, Operator.toBits, submatrix_mul_equiv, submatrix_mul_equiv, hK]

end ActsOn

namespace Circ

variable {C : Circ Θ R Q} {r : R.Val}

theorem appliesOn_gate (g : Gate) {q : Fin g.numQubits → ℕ} (hq : ∀ j, q j = j) :
    AppliesOn F g.wires (.ask (.gate g) q fun _ => .done ()) g.op () := by
  obtain rfl : q = Fin.val := funext hq
  have acts := Acts.gate (w := g.numQubits) g Fin.isLt Fin.val_injective ()
  rw [onWires_val] at acts
  have mat := Operator.toBits_gate g
  cases g <;> rw [← eq_of_heq mat] at acts <;> exact acts

theorem appliesOn_qcall (o : Ξ) (h : s.size = Θ.block o) : AppliesOn F [s] (.ask (.qcall o) Fin.val fun _ => .done ())
    (funMatrix fun q => (s.query (F o) q.1, q.2)) () := by
  have := Acts.qcall (w := numQubits [s]) (F o) (fun j => by simp [h]) Fin.val_injective ()
  rwa [← Operator.toBits_query h] at this

/-- A clean circuit applies its operator. -/
public theorem Clean.appliesOn (h : C.Clean F r) : AppliesOn F Q (⟦C.toStmt⟧ r ()) (C.op F r) () := by
  induction C with
  | skip => exact .done ()
  | seq _ _ ih ih' => exact (ih h.1).bind (ih' h.2)
  | gate g q inj =>
    rename_i r
    convert (appliesOn_gate g fun _ => rfl).place (Gate.distinct_args (inj r ())) using 1
    · refine congrArg (ITree.ask _ · _) (funext fun j => ?_)
      cases g <;> fin_cases j <;> simp [Gate.args, renameQuery]
      rfl
    · rfl
  | qcall o q size pos =>
    rename_i r
    convert (appliesOn_qcall o size).place (σ := .cons q .nil) (r := r) (w := ()) (List.pairwise_singleton ..) using 2
    · exact congrArg (ITree.ask _ · _) (funext fun j => by simp [renameQuery, size])
    · rw [Lens.lift_funMatrix]; rfl
  | ite c _ _ ih ih' => revert h; rw [toStmt, Stmt.den_ite, op, Clean]; split; exacts [ih, ih']
  | letR _ _ ih => exact ih h
  | invoke σ a _ ih => exact .run (a ..) (ih h)
  | each _ σ a _ ih => exact .forM_prodRev fun i => .run (a ..) (ih (h i))
  | anc s _ _ _ _ ih => exact .withFresh (z := fun _ => s.zero) (ih h.1) fun _ => mul_alloc_iff.2 h.2

/-- A reversible circuit permutes the basis states. -/
public theorem Reversible.appliesOn (h : C.Reversible F r) :
    AppliesOn F Q (⟦C.toStmt⟧ r ()) (funMatrix (C.perm F r)) () :=
  h.op_eq ▸ h.clean.appliesOn

/-- A call of a reversible circuit permutes the basis states. -/
public theorem Reversible.appliesOn_invoke {w : W.Val} {C : Circ Θ R' Q'} {ρ : Args (Src R W) R'}
    {q : Args (Wires R W Q) Q'} {h} (hC : C.Reversible F (ρ.val (Src.get r w w))) :
    AppliesOn F Q (⟦.invoke ⟨ρ, .nil, q⟩ h C.toStmt⟧ r w)
      (funMatrix fun x => q.putBits r w x (C.perm F (ρ.val (Src.get r w w)) (q.getBits r w x))) w := by
  have := ActsOn.run (σ := ⟨ρ, .nil, q⟩) (d := ⟦C.toStmt⟧) (w := w) (h r w) hC.clean.appliesOn
  rwa [hC.op_eq, Lens.lift_funMatrix] at this

@[simp] public theorem calls_toStmt_classical (C : Circ Θ R Q) : C.toStmt.calls (Sum.elim 1 0) = 0 := by
  induction C with
  | _ => simp [toStmt, Stmt.calls, *]

end Circ

end Crypto.Lang
