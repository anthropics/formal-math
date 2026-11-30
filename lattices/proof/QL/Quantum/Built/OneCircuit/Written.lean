/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.Built.OneCircuit.Cells
public import QL.Quantum.Built.OneCircuit.Shape
import QL.Quantum.Built.OneCircuit.Independence
import QL.Data.Sizes.Rules
import Batteries.Data.BitVec.Lemmas

/-! # The circuit of P01 Lemma 13.1 with numbered qubits

A circuit on typed qubits is written as a circuit of the trusted type: the input register comes first, the output
register second. The circuit for a classical control that acts on a stack of qubits is written in polynomial time. -/

public section

namespace QL.Deferred

open Gates Qubit
open Part1 hiding fresh

/-! ## The plan of the circuit of Lemma 13.1 is constructed in polynomial time -/

derive_enc Qubit

/-! ### The description of an operation -/

section
variable {G : Type} [Gates G] [DecidableEq G] {γ : List G} {K n : ℕ}

/-- The bits of a description: `(some (q, j), i)` says "gate number `q`, whose `j`-th cell is `i`", and `(none, i)` says
"measurement of the cell `i`". -/
private def places (s K n : ℕ) : List (Option (ℕ × ℕ) × ℕ) :=
  (none :: (List.range s ×ˢ List.range K).map some) ×ˢ List.range n

private theorem nodup_places {s K n : ℕ} : (places s K n).Nodup :=
  (List.nodup_cons.2 ⟨by simp, (List.nodup_range.product List.nodup_range).map (Option.some_injective _)⟩).product
    List.nodup_range

/-- The bit "gate number `q`, whose `j`-th cell is `k`" is a place when `q`, `j` and `k` are in range. -/
private theorem mem_places {s K n q j k : ℕ} (hq : q < s) (hj : j < K) (hk : k < n) :
    (some (q, j), k) ∈ places s K n := by simp [places, *]

/-- The bit "measurement of the cell `k`" is a place when `k` is in range. -/
private theorem none_mem_places {s K n k : ℕ} (hk : k < n) : (none, k) ∈ places s K n := by simp [places, *]

/-- The fresh qubits of round `j` are distinct, so are those from number `c` on, and these differ from the first `c`. -/
private theorem fresh_apart {j c : ℕ} :
    (fresh j).Injective ∧ (fun k => fresh j (c + k)).Injective ∧ ∀ a < c, ∀ k, fresh j a ≠ fresh j (c + k) :=
  ⟨fun _ _ h => (fresh.inj h).2, fun _ _ h => Nat.add_left_cancel (fresh.inj h).2,
    fun _ ha _ h => (Nat.lt_add_right _ ha).ne (fresh.inj h).2⟩

/-- The bit `z` of the description of a valid order. -/
private def tell (γ : List G) (o : Option (Order G)) (z : Option (ℕ × ℕ) × ℕ) : Bool :=
  o.elim false (Sum.elim (fun x => z.1.elim false fun y => γ.idxOf x.1 = y.1 ∧ x.2[y.2]? = some z.2)
    fun c => z.1.elim (c = z.2) fun _ => false)

/-- The value of instruction 1: the note in `e` bits, then the description of the order, if it is valid. -/
private def told (γ : List G) (K n e : ℕ) (w : Option (Order G) × List Bool) :
    Fin (e + (places γ.length K n).length) → Bool :=
  Fin.append (fun k => w.2.getD k false) fun k => tell γ (w.1.filter (·.valid n)) (places γ.length K n)[k]

variable [Matrices G] (complete : ∀ g, g ∈ γ)
include complete

private theorem getElem?_idxOf (g : G) :
    (γ.map fun g => (⟨_, Matrices.mat g⟩ : Operator))[γ.idxOf g]? = some ⟨_, Matrices.mat g⟩ := by
  simp [List.getElem?_idxOf (complete g)]

private theorem tells (arity_le : ∀ g : G, arity g ≤ K) (o : Option (Order G))
    {bit : Option (ℕ × ℕ) × ℕ → Bool} (h : ∀ z ∈ places γ.length K n, bit z = tell γ o z) :
    Tells n (γ.map fun g => ⟨_, Matrices.mat g⟩) (fun q j i => bit (some (q, j), i)) (fun i => bit (none, i))
      (o.map Order.operation) := by
  have number := getElem?_idxOf complete
  refine ⟨o.elim 0 (Sum.elim (γ.idxOf ·.1) 0), fun U cs e => ?_, fun i lt => ⟨?_, fun q U e j hj => ?_⟩⟩
  · obtain _ | ⟨g, l⟩ | _ := o <;> cases e
    exact number g
  · simp only [h (none, i) (by simp [places, lt])]
    obtain _ | _ | _ := o <;> simp [tell, Order.operation]
  · obtain ⟨g, named, rfl⟩ := Option.map_eq_some_iff.1 (List.getElem?_map ▸ e)
    simp only [h (some (q, j), i)
      (by simp [places, lt, (List.getElem?_eq_some_iff.1 named).1, hj.trans_le (arity_le g)])]
    obtain _ | ⟨g', l⟩ | _ := o <;> simp [tell, Order.operation, eq_comm (a := q)]
    rintro rfl -
    exact Sigma.mk.inj_iff.1 (Option.some.inj ((number g').symm.trans e))

/-- A bit that is set belongs to the description of a gate or of a measurement. -/
private theorem not_silent {o : Option (Order G)} {δ : Option (ℕ × ℕ) × ℕ → ℕ} {z} (hz : z ∈ places γ.length K n)
    (one : tell γ (o.filter (·.valid n)) z) :
    ¬Silent n (γ.map fun g => ⟨_, Matrices.mat g⟩) (fun q j i => δ (some (q, j), i)) (fun i => δ (none, i)) (δ z) := by
  intro silent
  obtain ⟨_ | ⟨q, j⟩, i⟩ := z
  · exact (silent i (by simpa [places] using hz)).1 rfl
  obtain ⟨g, l, valid, number, cell⟩ : ∃ g l, Order.valid n (.inl (g, l)) ∧ γ.idxOf g = q ∧ l[j]? = some i := by
    obtain _ | ⟨g, l⟩ | _ := o <;> grind [Option.filter, tell]
  have length : l.length = arity g := (of_decide_eq_true valid).1
  exact (silent i (by simp_all [places])).2 q _ (number ▸ getElem?_idxOf complete g) j
    ((List.getElem?_eq_some_iff.1 cell).1.trans_eq length) rfl

/-- What the fresh qubits `u` say if they hold the value of instruction 1 and the ancillas are zero. -/
private theorem reads_told (arity_le : ∀ g : G, arity g ≤ K) {e : ℕ} {w : Option (Order G) × List Bool} {u : ℕ → Bool}
    (short : w.2.length ≤ e) (value : ∀ k : Fin _, u k = told γ K n e w k)
    (ancillas : ∀ k, u (e + (places γ.length K n).length + k) = false) :
    let δ z := e + (places γ.length K n).idxOf z
    Tells n (γ.map fun g => ⟨_, Matrices.mat g⟩) (fun q j i => u (δ (some (q, j), i))) (fun i => u (δ (none, i)))
      ((w.1.filter (·.valid n)).map Order.operation) ∧
    ∀ k, k < w.2.length ∨ Silent n (γ.map fun g => ⟨_, Matrices.mat g⟩) (fun q j i => δ (some (q, j), i))
      (fun i => δ (none, i)) k → u k = w.2.getD k false := by
  intro δ
  have bit z (hz : z ∈ places γ.length K n) : u (δ z) = tell γ (w.1.filter (·.valid n)) z :=
    (value (.natAdd _ ⟨_, List.idxOf_lt_length_of_mem hz⟩)).trans
      ((Fin.append_right ..).trans (congrArg _ (List.getElem_idxOf _)))
  refine ⟨tells complete arity_le _ bit, fun k hk => ?_⟩
  obtain note | late := lt_or_ge k e
  · exact (value (.castAdd _ ⟨k, note⟩)).trans (Fin.append_left ..)
  have silent := hk.resolve_left (by omega)
  rw [List.getD_eq_default _ _ (short.trans late)]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le late
  obtain place | spare := lt_or_ge k (places γ.length K n).length
  · have at_place : δ (places γ.length K n)[k] = e + k := congrArg _ (nodup_places.idxOf_getElem k place)
    rw [← at_place] at silent ⊢
    exact (bit _ (List.getElem_mem _)).trans
      (Bool.eq_false_iff.2 fun one => not_silent complete (List.getElem_mem _) one silent)
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le spare
    exact add_assoc e _ k ▸ ancillas k

end

section

/-! ### The reversible computations -/

variable {Γ : Ctx} {β n m r b f B : Γ.ι → ℕ} {c : Γ.ι → BinaryTree}

variable (Γ β r) in
/-- An input and a record of at most `r` rounds are given. -/
abbrev recorded : Ctx := Γ.ext (fun i => (Fin (β i) → Bool) × List Bool) fun i x => x.2.length ≤ r i

/-- A function of the parameters, the input and the record is the answer of a program that is computed from the
parameters; `e` bounds the lengths of its values. -/
private theorem exists_program (hsz : PolyU Γ Γ.sz) (hinp : PolyT Γ Γ.inp) (hβ : PolyU Γ β) (hr : PolyU Γ r)
    {y : ∀ i, (Fin (β i) → Bool) → List Bool → List Bool} (h : Poly (recorded Γ β r) fun p => y p.1 p.2.1.1 p.2.1.2) :
    ∃ (c : Γ.ι → BinaryTree) (f e : Γ.ι → ℕ), Poly Γ c ∧ PolyU Γ f ∧ PolyU Γ e ∧ ∀ i t l, l.length ≤ r i →
      answer (c i) (f i) (.ofFn t ++ l) = y i t l ∧ (y i t l).length ≤ e i := by
  let Δ := (recorded Γ β r).pull (·) fun p => Γ.inp p.1 ⫶ enc (List.ofFn p.2.1.1 ++ p.2.1.2)
  have bits : Poly Δ fun p => List.ofFn p.2.1.1 ++ p.2.1.2 :=
    ⟨Computes.inp.tl, (Poly.var.fst.ofFn_fun.list_append Poly.var.snd).leafCount.pull _⟩
  have params : Δ.Le Γ (·.1) := .of_sz Computes.inp.hd (PBd.sz.weaken.pull _)
  have parts : Δ.Le (recorded Γ β r) (·) := params.cut
    ((Poly.of_ofFn' (hβ.le params) ((Poly.list_take_un (hβ.le params) bits).congr fun p => by simp)).mk
      ((Poly.list_drop_un (hβ.le params) bits).congr fun p => by simp)) (·.2.2)
  obtain ⟨c, t, ht, run⟩ := (h.le parts).1
  have records : Small Γ (fun i => (Fin (β i) → Bool) × List Bool) fun i x => x.2.length ≤ r i :=
    ((Small.pi (.fin hβ) .all_bool).prod (Small.all_bool.list hr.bd)).mono fun _ _ h => ⟨by simp, h, by simp⟩
  obtain ⟨_, bound, below⟩ := PBd.of_ext (PBd.max ht (.length h)) records
  obtain ⟨f, hf, above⟩ := bound.exists_un (φ := id) hsz fun _ => le_rfl
  refine ⟨_, fun i => f i + 6, f, hinp.beside c, hf.un_add (.const (UnaryNumber.mk 6)), hf, fun i x l short => ?_⟩
  obtain ⟨fast, few⟩ := max_le_iff.1 ((below i (x, l) short).trans (above i))
  exact ⟨((run ⟨i, (x, l), short⟩).mono fast).answer_beside le_rfl, few⟩

/-- The input and the outcomes, the qubits `out k` for the value, and the ancillas `spare k`. -/
private def lay (β : ℕ) (out spare : ℕ → Qubit) {a b c : ℕ} : (Fin a ⊕ Fin b) ⊕ Fin c → Qubit :=
  Sum.elim (Sum.elim (fun k => if k.1 < β then input k else outcome (k - β)) (out ·)) (spare ·)

private theorem lay_injective {β a b c : ℕ} {out spare : ℕ → Qubit}
    (apart : out.Injective ∧ spare.Injective ∧ ∀ j < b, ∀ k, out j ≠ spare k)
    (new : ∀ j k, (out j ≠ input k ∧ out j ≠ outcome k) ∧ spare j ≠ input k ∧ spare j ≠ outcome k) :
    (lay β out spare (a := a) (b := b) (c := c)).Injective := by
  rintro ((_ | _) | _) ((_ | _) | _) <;> simp only [lay, Sum.elim_inl, Sum.elim_inr] <;> grind [Function.Injective]

/-- The gates `L` read `β` bits of input and `r` outcomes, write the `b` bits that `c` answers on the qubits `out`, and
leave the ancillas `spare` at zero; `B` bounds the sizes. -/
private structure Evaluates (L : List Flip) (c : BinaryTree) (f β r b B : ℕ) (out spare : ℕ → Qubit) : Prop where
  few : L.length ≤ gateBound B
  wf : ∀ ok : Qubit → Prop, (∀ k < β, ok (input k)) → (∀ k < r, ok (outcome k)) → (∀ k < b, ok (out k)) →
    (∀ k < ancBound B, ok (spare k)) → Toff.WF L ∧ Reversible ok L
  runs : ∀ t l v (y : Fin b → Bool), l.length = r → Shows (β := β) v t l → answer c f (.ofFn t ++ l) = .ofFn y →
    (∀ k, flips L v (out k.1) = y k) ∧ ∀ k, flips L v (spare k) = false

/-- A program is evaluated reversibly, by Fact A.10 (a). -/
private theorem exists_flips (hf : PolyU Γ f) (hβ : PolyU Γ β) (hr : PolyU Γ r) (hb : PolyU Γ b) (hc : Poly Γ c)
    (hB : Poly Γ B) (le : ∀ i, (c i).size ≤ B i ∧ f i ≤ B i ∧ β i + r i ≤ B i ∧ b i ≤ B i)
    {out spare : Γ.ι → ℕ → Qubit} (ho : Poly (Γ.all fun _ => ℕ) fun p => out p.1 p.2.1)
    (hs : Poly (Γ.all fun _ => ℕ) fun p => spare p.1 p.2.1)
    (apart : ∀ i, (out i).Injective ∧ (spare i).Injective ∧ ∀ j < b i, ∀ k, out i j ≠ spare i k)
    (new : ∀ i j k, (out i j ≠ input k ∧ out i j ≠ outcome k) ∧ spare i j ≠ input k ∧ spare i j ≠ outcome k) :
    ∃ L : Γ.ι → List Flip, Poly Γ L ∧ ∀ i, Evaluates (L i) (c i) (f i) (β i) (r i) (b i) (B i) (out i) (spare i) := by
  obtain ⟨D, hD, spec⟩ := circ_reversible hf (hβ.un_add hr) hb hc hB le
  have place : Poly (Γ.all fun i => (Fin (β i + r i) ⊕ Fin (b i)) ⊕ Fin (ancBound (B i)))
      fun p => lay (β p.1) (out p.1) (spare p.1) p.2.1 := by poly [lay]
  refine ⟨fun i => (D i).on (lay (β i) (out i) (spare i)), by poly [Toff.on], fun i => ?_⟩
  obtain ⟨wf, few, reads, runs⟩ := spec i
  have inj := lay_injective (β := β i) (a := β i + r i) (c := ancBound (B i)) (apart i) (new i)
  refine ⟨(List.length_map _).trans_le few, fun ok given known value used => ⟨wf.on inj,
    List.forall_mem_map.2 fun g hg => ⟨by simpa using (wf g hg).1, fun k => ?_, ?_⟩⟩,
    fun t l v y length shows computes => ?_⟩
  · obtain ⟨_, (j | j) | j⟩ := g
    exacts [(reads _ hg j rfl).elim, (new i j k).1, (new i j k).2]
  · refine (List.forall_mem_map (l := g.2 :: g.1)).2 ?_
    rintro ((k | k) | k) -
    · exact iteInduction (given k) fun _ => known _ (by omega)
    exacts [value k k.2, used k k.2]
  · have start : v ∘ lay (β i) (out i) (spare i) =
        clean (ancBound (B i)) (Sum.elim (fun k : Fin (β i + r i) => (List.ofFn t ++ l).getD k false)
          fun _ : Fin (b i) => false) := by
      funext w
      obtain (k | k) | k := w
      · by_cases early : k.1 < β i
        · simpa [lay, early, List.getElem?_append_left] using shows.input ⟨k, early⟩
        · simpa [lay, early, List.getElem?_append_right, not_lt.1 early] using shows.outcome (k - β i) (by omega)
      exacts [shows.blank _ fun j => (new i k j).1, shows.blank _ fun j => (new i k j).2]
    have read : (List.ofFn fun k : Fin (β i + r i) => (List.ofFn t ++ l).getD k false) = List.ofFn t ++ l :=
      List.ext_getElem (by simp [length]) fun _ _ lt => by simp [List.getElem?_eq_getElem lt]
    have result := (Toff.run_on inj v).trans (start ▸ runs _ y (read.symm ▸ computes))
    refine ⟨fun k => congrFun result (.inl (.inr k)), fun k => ?_⟩
    by_cases used : k < ancBound (B i)
    · exact congrFun result (.inr ⟨k, used⟩)
    refine (Toff.run_of_ne (List.forall_mem_map.2 ?_)).trans (shows.blank _ fun j => (new i k j).2)
    rintro ⟨_, (j | j) | j⟩ hg
    exacts [(reads _ hg j rfl).elim, (apart i).2.2 j j.2 k, fun same => used ((apart i).2.1 same ▸ j.2)]

/-! ### The plan -/

/-- An object that is chosen and computed after a preparation. -/
private theorem exists_of_after {X : Type} {α : Γ.ι → Type} [∀ i, Enc (α i)] {a : X → ∀ i, α i} {b : X → Γ.ι → ℕ}
    {R : X → Prop} (h : Γ.After fun w => ∃ x, Poly (Γ.on w) (a x) ∧ PBd Γ (b x) ∧ R x) :
    ∃ x, Poly Γ (a x) ∧ PBd Γ (b x) ∧ R x :=
  have ⟨_, prepared, _, x, poly, rest⟩ := h
  ⟨x, poly.le prepared, rest⟩

variable {G : Γ.ι → Type} [∀ i, Gates (G i)] [∀ i, Enc (G i)] (arities : PolyU (Γ.all G) fun p => arity p.2.1)
include arities

/-- The order is kept if it is valid. -/
theorem poly_valid {o : ∀ i, Option (Order (G i))} (hn : PolyU Γ n) (ho : Poly Γ o) :
    Poly Γ fun i => (o i).filter (·.valid (n i)) := by
  simpa only [Bool.decide_eq_true] using
    @Poly.option_filter _ _ _ _ (fun i x => x.valid (n i)) (fun _ _ => inferInstance) ho (by poly [Order.valid])

private theorem poly_text {P : ∀ i, Sketch (G i) (β i) (n i) (m i)} (hn : PolyU Γ n) (hN : PolyU Γ fun i => (P i).N)
    (hγ : Poly Γ fun i => (P i).γ)
    (hδ : Poly (Γ.all fun _ => ℕ × ℕ × ℕ) fun p => (P p.1).δ p.2.1.1 p.2.1.2.1 p.2.1.2.2)
    (hδ' : Poly (Γ.all fun _ => ℕ) fun p => (P p.1).δ' p.2.1)
    (compute : Poly (Γ.ext (fun _ => UnaryNumber) fun i j => j.n < (P i).N) fun p => (P p.1).compute p.2.1.n)
    (finish : Poly Γ fun i => (P i).finish) {x cnot ccx : ∀ i, G i} (hx : Poly Γ x) (hc : Poly Γ cnot)
    (ht : Poly Γ ccx) : Poly Γ fun i => (P i).text (x i) (cnot i) (ccx i) := by
  refine .list_append ((Poly.map_range hN ?_).list_flatten.congr fun _ => List.flatMap_def.symm) (by poly [flipped])
  poly [flipped, swapped]

variable [∀ i, Enc.Injective (G i)] [∀ i, DecidableEq (G i)] {γ : ∀ i, List (G i)} (hγ : Poly Γ γ) {K : Γ.ι → ℕ}
  (hK : PolyU Γ K) (hsz : PolyU Γ Γ.sz) (hinp : PolyT Γ Γ.inp) (hβ : PolyU Γ β) (hn : PolyU Γ n) (hr : PolyU Γ r)
  {A : ∀ i, Adaptive (G i) (β i) (n i) (m i)}
  (next : Poly (recorded Γ β r) fun p => ((A p.1).order p.2.1.1 p.2.1.2, (A p.1).note p.2.1.1 p.2.1.2))
include hγ hK hsz hinp hβ hn hr next

/-- The program for instruction 1; the note has at most `e` bits. -/
private theorem exists_telling : ∃ (c : Γ.ι → BinaryTree) (f e : Γ.ι → ℕ), Poly Γ c ∧ PolyU Γ f ∧ PolyU Γ e ∧
    ∀ i t l, l.length ≤ r i → ((A i).note t l).length ≤ e i ∧ answer (c i) (f i) (.ofFn t ++ l) =
      .ofFn (told (γ i) (K i) (n i) (e i) ((A i).order t l, (A i).note t l)) := by
  obtain ⟨_, _, e, -, -, he, room⟩ := exists_program hsz hinp hβ hr (y := fun i => (A i).note) next.snd
  have listed : Poly Γ fun i => places (γ i).length (K i) (n i) := by poly [places]
  have written : Poly (Γ.all fun i => Option (Order (G i)) × List Bool) fun p => (List.ofFn fun k : Fin (e p.1) =>
      p.2.1.2.getD k false) ++ (places (γ p.1).length (K p.1) (n p.1)).map
        (tell (γ p.1) (p.2.1.1.filter (·.valid (n p.1)))) :=
    (poly_valid (Γ := Γ.all _) (arities.le Ctx.Le.refl.ext.all) hn.weaken Poly.var.fst).share fun valid => by
      poly [tell]
  obtain ⟨c, f, _, hc, hf, -, answers⟩ := exists_program hsz hinp hβ hr
    (y := fun i t l => List.ofFn (told (γ i) (K i) (n i) (e i) ((A i).order t l, (A i).note t l)))
    ((written.le (Ctx.Le.refl.ext.cut next fun _ => trivial)).congr fun _ => by simp [told, List.ofFn_fin_append])
  exact ⟨c, f, e, hc, hf, he, fun i t l short => ⟨(room i t l short).2, (answers i t l short).1⟩⟩

/-- Proof of 13.1, Step 2, with the construction of the circuit: if the next order, the note and the output are computed
from the parameters, the input and the record in polynomial time, then so are the qubits and the orders of the
circuit, and it has polynomially many elementary operations. -/
theorem exists_plan (complete : ∀ i g, g ∈ γ i) (nodup : ∀ i, (γ i).Nodup)
    (arity_le : ∀ i (g : G i), arity g ≤ K i) (hm : PolyU Γ m)
    (out : Poly (recorded Γ β r) fun p => (A p.1).out p.2.1.1 p.2.1.2)
    {x cnot ccx : ∀ i, G i} (hx : Poly Γ x) (hc : Poly Γ cnot) (ht : Poly Γ ccx) :
    ∃ P : ∀ i, Plan (G i) (β i) (n i) (m i), Poly Γ (fun i => ((P i).rest, (P i).text (x i) (cnot i) (ccx i))) ∧
      PBd Γ (fun i => ((P i).text (x i) (cnot i) (ccx i)).length) ∧
        ∀ i, (P i).N = r i ∧ ∀ [Matrices (G i)] t, (P i).Computes (A i) t := by
  obtain ⟨c, f, e, hc₁, hf, he, tells⟩ := exists_telling arities hγ hK hsz hinp hβ hn hr next
  obtain ⟨c', f', _, hc', hf', -, ends⟩ := exists_program hsz hinp hβ hr (y := fun i t l => .ofFn ((A i).out t l))
    out.ofFn_fun
  let Z i := places (γ i).length (K i) (n i)
  have hZ : Poly Γ Z := by poly [places]
  have hd := he.un_add hZ.un_length
  obtain ⟨B, hB, le⟩ : ∃ B, PolyU Γ B ∧
      ∀ i, (c i).size + (c' i).size + (f i + f' i) + (β i + r i) + (e i + (Z i).length) + m i = B i :=
    ⟨_, ((((hc₁.un_leafCount.un_add hc'.un_leafCount).un_add (hf.un_add hf')).un_add (hβ.un_add hr)).un_add hd).un_add
      hm,
      fun _ => rfl⟩
  -- the places, the two programs and their bounds are formed once
  refine exists_of_after (.next (hZ.mk ((hc₁.mk hc').mk ((hf.mk hf').mk (he.mk hB)))) fun w along held => .now ?_)
  replace ⟨hZ, hc₁, hc', hf, hf', he, hB⟩ : Poly (Γ.on w) Z ∧ Poly (Γ.on w) c ∧ Poly (Γ.on w) c' ∧ PolyU (Γ.on w) f ∧
      PolyU (Γ.on w) f' ∧ PolyU (Γ.on w) e ∧ PolyU (Γ.on w) B :=
    ⟨held.fst, held.snd.fst.fst, held.snd.fst.snd, held.snd.snd.fst.fst, held.snd.snd.fst.snd, held.snd.snd.snd.fst,
      held.snd.snd.snd.snd⟩
  replace ⟨hβ, hn, hr, hm, hγ, hx, hc, ht⟩ := And.intro (hβ.le along) <| And.intro (hn.le along) <|
    And.intro (hr.le along) <| And.intro (hm.le along) <| And.intro (hγ.le along) <| And.intro (hx.le along) <|
    And.intro (hc.le along) (ht.le along)
  replace arities : PolyU ((Γ.on w).all G) fun p => arity p.2.1 := arities.le along.all
  replace hd := he.un_add hZ.un_length
  obtain ⟨L, hL, step⟩ :=
    exists_flips (Γ := (Γ.on w).ext (fun _ => UnaryNumber) fun i j => j.n < r i) (r := fun p => p.2.1.n)
    hf.weaken hβ.weaken .var hd.weaken hc₁.weaken hB.toPoly.weaken
    (fun p => by have := le p.1; have := p.2.2; beta_reduce at *; omega) (out := fun p => fresh p.2.1.n)
    (spare := fun p k => fresh p.2.1.n (e p.1 + (Z p.1).length + k)) (by poly) (by poly)
    (fun _ => fresh_apart) (by simp)
  obtain ⟨L', hL', last⟩ := exists_flips hf' hβ hr hm hc' hB.toPoly (fun i => by have := le i; omega)
    (out := fun _ => output) (spare := fun _ => spare) (by poly) (by poly) (by simp [Function.Injective]) (by simp)
  have placed i z (hz : z ∈ Z i) : e i + (Z i).idxOf z < e i + (Z i).length + ancBound (B i) :=
    (Nat.add_lt_add_left (List.idxOf_lt_length_of_mem hz) _).trans_le le_self_add
  let P i : Plan (G i) (β i) (n i) (m i) :=
    { N := r i, K := K i, F := e i + (Z i).length + ancBound (B i), γ := γ i
      δ q j k := e i + (Z i).idxOf (some (q, j), k), δ' k := e i + (Z i).idxOf (none, k)
      compute j := if h : j < r i then L ⟨i, ⟨j⟩, h⟩ else [], finish := L' i
      arity_le := arity_le i, complete := complete i, nodup := nodup i
      δ_lt _ _ _ _ _ _ := placed i _ (mem_places ‹_› ‹_› ‹_›), δ'_lt _ _ := placed i _ (none_mem_places ‹_›)
      compute_wf j h := by
        rw [dite_eq_left h]
        exact (step ⟨i, ⟨j⟩, h⟩).wf _ (fun _ lt => ⟨trivial, lt⟩) (fun _ lt => ⟨lt, lt.trans h⟩)
          (fun _ lt => ⟨rfl, h, lt.trans_le le_self_add⟩) fun _ lt => ⟨rfl, h, Nat.add_lt_add_left lt _⟩
      finish_wf := (last i).wf _ (fun _ lt => ⟨trivial, lt⟩) (fun _ lt => ⟨trivial, lt⟩)
        (fun _ lt => ⟨trivial, lt⟩) fun _ h => ⟨trivial, h.trans_le le_add_self⟩ }
  have hF : PolyU (Γ.on w) fun i => e i + (Z i).length + ancBound (B i) := hd.un_add (by poly [ancBound])
  have rounds : Poly ((Γ.on w).ext (fun _ => UnaryNumber) fun i j => j.n < r i) fun p => (P p.1).compute p.2.1.n :=
    hL.congr fun ⟨i, j, h⟩ => .symm (dite_eq_left (show j.n < r i from h))
  have text := poly_text arities (P := fun i => (P i).toSketch) hn hr hγ (by poly [P]) (by poly [P]) rounds hL' hx hc ht
  have gates : PBd (Γ.on w) fun i => gateBound (B i) := (PBd.const _).mul ((hB.bd.add (.const 1)).pow 3)
  have short i j : ((P i).compute j).length ≤ gateBound (B i) := by
    dsimp only [P]
    split
    exacts [(step ⟨i, ⟨j⟩, ‹_›⟩).few, zero_le]
  have few : PBd (Γ.on w) fun i => ((P i).text (x i) (cnot i) (ccx i)).length :=
    .of_le (by size) fun i => (P i).length_text (x i) (cnot i) (ccx i) (short i) (last i).few
  refine ⟨P, .mk (by poly [Sketch.rest, P]) text, few, fun i => ⟨rfl, fun t => ?_⟩⟩
  refine ⟨fun j lt l length v shows => ?_, fun l length v shows => ?_⟩
  · obtain ⟨room, answers⟩ := tells i t l (length.trans_le lt.le)
    obtain ⟨value, ancillas⟩ := (step ⟨i, ⟨j⟩, lt⟩).runs t l v _ length shows answers
    rw [show (P i).compute j = L ⟨i, ⟨j⟩, lt⟩ from dite_eq_left lt]
    simp only [Plan.Describes, Adaptive.next, Order.map_elem]
    exact reads_told (complete i) (arity_le i) (w := (_, _)) (u := fun k => flips _ v (fresh j k)) room value ancillas
  · exact (last i).runs t l v _ length shows (ends i t l length.le).1

end

open Crypto hiding qubits
open Crypto.Quantum Matrix Ket Part1 ProgramTable

variable {G : Type} [Gates G]

/-! ## The registers of a circuit -/

section
variable {C : Common.QuantumCircuit G}

theorem getLsbD_join (x y u) {q : ℕ} (hq : q < C.inputQubits + C.outputQubits + C.otherQubits) :
    (C.join x y u).getLsbD q =
    if q < C.inputQubits then x.getD q false else if q < C.inputQubits + C.outputQubits then
      y.getD (q - C.inputQubits) false else
      u.getLsbD (q - (C.inputQubits + C.outputQubits)) := by simp [Common.QuantumCircuit.join, hq]

/-- The basis states with `y` in the output register. -/
theorem sum_join (y : Fin C.outputQubits → Bool) (f : BitVec (C.inputQubits + C.outputQubits + C.otherQubits) → ℝ) :
    ∑ u, ∑ x : Fin C.inputQubits → Bool, f (C.join (.ofFn x) (.ofFn y) u) =
      ∑ z, if ∀ k : Fin C.outputQubits, z.getLsbD (C.inputQubits + k) = y k then f z else 0 := by
  have bit x y u q hq := getLsbD_join (C := C) x y u (q := q) hq
  rw [← Fintype.sum_prod_type']
  refine Finset.sum_of_injOn (fun p => C.join (.ofFn p.2) (.ofFn y) p.1) (fun p _ p' _ same => Prod.ext ?_ ?_)
    (by simp) (fun z _ out => ite_eq_right fun reads => out ?_) fun p _ => ?_
  · refine BitVec.eq_of_getLsbD_eq fun j hj => ?_
    have := congrArg (·.getLsbD (C.inputQubits + C.outputQubits + j)) same
    simp only [bit _ _ _ _ (Nat.add_lt_add_left hj _)] at this
    simpa [show ¬C.inputQubits + C.outputQubits + j < C.inputQubits by omega] using this
  · funext j
    simpa [bit _ _ _ j.1 (by omega)] using congrArg (·.getLsbD j) same
  · refine ⟨(z.extractLsb' (C.inputQubits + C.outputQubits) C.otherQubits, (z.getLsbD ·)), by simp,
      BitVec.eq_of_getLsbD_eq fun q hq => ?_⟩
    rw [getLsbD_join _ _ _ hq]
    split_ifs with first second
    · simp [first]
    · simpa [show q - C.inputQubits < C.outputQubits by omega, show C.inputQubits + (q - C.inputQubits) = q by omega]
        using (reads ⟨q - C.inputQubits, by omega⟩).symm
    · simp [show q - (C.inputQubits + C.outputQubits) < C.otherQubits by omega,
        show C.inputQubits + C.outputQubits + (q - (C.inputQubits + C.outputQubits)) = q by omega]
  · rw [ite_eq_left fun k => by simp [bit _ _ _ (C.inputQubits + k.1) (by omega)]]

end

/-! ## Numbered qubits -/

section
variable {ι : Type} {w : ℕ}

private theorem housing_num (num : ι ↪ Fin w) : Housing (fun i => some (num i).1) w :=
  ⟨fun e => Option.some.inj e ▸ Fin.is_lt _, fun e e' => num.injective (Fin.ext (Option.some.inj (e.trans e'.symm)))⟩

/-- A gate of `G` on distinct qubits, or a qubit that is measured. -/
abbrev Named (G ι : Type) [Gates G] : Type := (Σ g : G, Fin (arity g) ↪ ι) ⊕ ι

/-- The step of a circuit whose qubits are numbered by `num`. -/
@[expose] def Named.step (num : ι ↪ Fin w) : Named G ι → Placed w G ⊕ Fin w :=
  Sum.map (fun x => ⟨x.1, num ∘ x.2, num.injective.comp x.2.injective⟩) num

variable [Matrices G]

/-- The elementary operation. -/
@[expose] def Named.elem : Named G ι → Elem (gateSet G) ι := Sum.elim (fun x => .gate ⟨_, x.1, rfl⟩ x.2) .measure

variable [Fintype ι] [DecidableEq ι]

/-- The circuit `D` is the circuit `C` with numbered qubits; `inp` and `outp` list the two registers. -/
structure Writes (C : Part1.Circuit (gateSet G) ι) (D : Common.QuantumCircuit G) (inp : Fin D.inputQubits ↪ ι)
    (outp : Fin D.outputQubits ↪ ι)
    (num : ι ↪ Fin (D.inputQubits + D.outputQubits + D.otherQubits)) : Prop where
  input : C.input = Finset.univ.map inp
  num_inp : ∀ k, (num (inp k)).1 = k
  num_outp : ∀ k, (num (outp k)).1 = D.inputQubits + k
  steps : ∃ l : List (Named G ι), C.ops = l.map Named.elem ∧ D.steps = l.map (Named.step num)

variable (G) in
/-- A qubit whose content a gate keeps is a control of the gate. -/
@[expose] def Tight : Prop := ∀ (g : G) j, (∀ x y, Matrices.mat g x y ≠ 0 → x[j] = y[j]) → control g j

private theorem Tight.not_mem_target (tight : Tight G) (num : ι ↪ Fin w) {o : Named G ι} {i : ι}
    (h : o.elem.Controls i) {p} (step : o.step num = .inl p) : num i ∉ Common.target p := by
  obtain ⟨g, e⟩ | _ := o <;> cases step
  rintro ⟨j, free, same⟩
  obtain rfl : e j = i := num.injective same
  refine Bool.false_ne_true (free.symm.trans (tight g j fun x y ne => not_not.1 fun differ => ne ?_))
  have entry := h ((qubits e).put (fun _ => false) (bitsEquiv _ x)) ((qubits e).put (fun _ => false) (bitsEquiv _ y))
    (by simpa [qubits, e.injective.extend_apply] using differ)
  simpa [QGate.on, Lens.lift_apply, gateOf] using entry

/-- The state of the typed qubits as a state of the numbered qubits. -/
private noncomputable abbrev placed (num : ι ↪ Fin w) (Φ : (ι → Bool) → ℂ) : Ket w :=
  slice (fun i => some (num i).1) w Φ fun _ => false

private theorem nsq_placed (num : ι ↪ Fin w) (Φ : (ι → Bool) → ℂ) : nsq (placed num Φ) = nsq Φ := by
  rw [← sum_nsq_slice (housing_num num), Finset.sum_eq_single (fun _ => false) (fun z _ ne => ?_) (by simp)]
  rw [slice_of_not_vacant fun vacant => ne (funext fun i => by simpa using vacant i), nsq_zero]

/-- The branches of the numbered circuit have the probabilities of the outcomes. -/
private theorem sum_branches (num : ι ↪ Fin w) (F : Ket w → ℝ) (l : List (Named G ι)) (Φ : (ι → Bool) → ℂ) :
    ((Common.QuantumCircuit.branches (l.map (Named.step num)) (placed num Φ)).map F).sum =
      Elem.total (l.map Named.elem) (fun _ Φ => F (placed num Φ)) Φ := by
  induction l generalizing Φ with
  | nil => simp [Elem.total, Common.QuantumCircuit.branches]
  | cons o l ih =>
    obtain ⟨g, e⟩ | i := o
    · have gate := onWires_slice (Φ := Φ) (z := fun _ => false) (housing_num num) (Matrices.mat g) (e := e) fun _ => rfl
      rw [onWires_eq _ (fun j => (num (e j)).2) fun _ _ same => e.injective (num.injective (Fin.ext same))] at gate
      exact (congrArg (fun ψ => ((Common.QuantumCircuit.branches _ ψ).map F).sum) gate).trans (ih _)
    · have cut (b) : (fun z => if z[num i] = b then placed num Φ z else 0) = placed num (sift (· i) b Φ) :=
        .trans (funext fun z => by simp [measP_mulVec]) (measP_slice (c := i) rfl b)
      refine .trans ?_ (Finset.sum_congr rfl fun b _ => ih (sift (· i) b Φ))
      simp [Named.step, Common.QuantumCircuit.branches, -Fin.getElem_fin, cut, add_comm]

variable {C : Part1.Circuit (gateSet G) ι} {D : Common.QuantumCircuit G} {inp outp num} (h : Writes C D inp outp num)
include h

theorem Writes.wf (tight : Tight G) : D.WellFormed := by
  obtain ⟨l, ops, steps⟩ := h.steps
  refine ⟨fun p hp q target => not_lt.1 fun lt => ?_, ?_⟩
  · obtain ⟨o, ho, step⟩ := List.mem_map.1 (steps ▸ hp)
    refine tight.not_mem_target num (C.input_control _ (ops ▸ List.mem_map_of_mem ho) (inp ⟨q, lt⟩) ?_) step ?_
    · simp [h.input]
    · rwa [show num (inp ⟨q, lt⟩) = q from Fin.ext (h.num_inp _)]
  · refine steps ▸ List.pairwise_map.2 ((List.pairwise_map.1 (ops ▸ C.measured_control)).imp ?_)
    rintro (_ | i) o' control _ p ⟨⟩ step
    exact tight.not_mem_target num (control i rfl) step

/-- The output of the numbered circuit has the distribution of the output of the circuit. -/
theorem Writes.prob {v : ι → Bool} {x : Fin D.inputQubits → Bool} (given : ∀ k, v (inp k) = x k)
    (blank : ∀ i, (∀ k, inp k ≠ i) → v i = false) (y : Fin D.outputQubits → Bool) :
    D.prob x y = Elem.total C.ops (fun _ Φ => weight Φ {z | z ∘ outp = y}) (ket v) := by
  classical
  obtain ⟨l, ops, steps⟩ := h.steps
  have start : Pi.single (D.join (.ofFn x) [] 0) 1 = placed num (ket v) := by
    have at_num (i) : (D.join (.ofFn x) [] 0).getLsbD (num i) = v i := by
      rw [getLsbD_join _ _ _ (num i).2]
      split
      · next lt =>
        obtain ⟨k, rfl⟩ : ∃ k, inp k = i := ⟨⟨_, lt⟩, num.injective (Fin.ext (h.num_inp _))⟩
        simp [given, h.num_inp]
      · next ge => simp [blank i fun k e => ge (e ▸ (h.num_inp k).trans_lt k.2)]
    have housed : Housed (fun i => some (num i).1) (D.join (.ofFn x) [] 0) := fun q one => by
      have lt : q < D.inputQubits :=
        not_le.1 fun ge => by simp [getLsbD_join _ _ _ (BitVec.lt_of_getLsbD one), ge.not_gt] at one
      exact ⟨inp ⟨q, lt⟩, congrArg _ (h.num_inp _)⟩
    funext z
    by_cases same : z = D.join (.ofFn x) [] 0
    · have content : assemble (fun i => some (num i).1) z (fun _ => false) = v := funext (same ▸ at_num)
      rw [placed, slice, ite_eq_left ⟨same ▸ housed, nofun⟩, content, same, Pi.single_eq_same, ket, Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne same]
      refine (ite_eq_right_iff.2 fun fits => ?_).symm
      refine Pi.single_eq_of_ne (M := fun _ => ℂ) (fun e => same ?_) 1
      refine BitVec.eq_of_getLsbD_eq fun q _ => ?_
      by_cases numbered : ∃ i, (num i).1 = q
      · obtain ⟨i, rfl⟩ := numbered
        exact (congrFun e i).trans (at_num i).symm
      · have blank (z : BitVec (D.inputQubits + D.outputQubits + D.otherQubits))
            (hz : Housed (fun i => some (num i).1) z) : z.getLsbD q = false :=
          Bool.eq_false_iff.2 fun one => numbered (by simpa using hz q one)
        rw [blank _ fits.1, blank _ housed]
  have final (Φ) : ∑ u, ∑ x' : Fin D.inputQubits → Bool, ‖placed num Φ (D.join (.ofFn x') (.ofFn y) u)‖ ^ 2 =
      weight Φ {z | z ∘ outp = y} := by
    have cut (z) : placed num (sift (fun z => decide (z ∘ outp = y)) true Φ) z =
        if ∀ k : Fin D.outputQubits, z.getLsbD (D.inputQubits + k) = y k then placed num Φ z else 0 := by
      simp [slice, sift, assemble, h.num_outp, ← ite_and, and_comm, funext_iff]
    rw [sum_join y fun z => ‖placed num Φ z‖ ^ 2, show {z : ι → Bool | z ∘ outp = y} =
      {z | decide (z ∘ outp = y) = true} by simp, ← nsq_sift, ← nsq_placed num, nsq]
    exact Finset.sum_congr rfl fun z _ => by rw [cut]; split <;> simp
  simp only [Common.QuantumCircuit.prob, steps, start, sum_branches, final, ops]

end

/-! ## The qubits of the circuit of Lemma 13.1 -/

/-- The step for a valid order on numbered qubits. -/
private def Order.place (w : ℕ) : Order G → Option (Placed w G ⊕ Fin w)
  | .inl (g, l) =>
    if h : l.length = arity g ∧ l.Nodup ∧ ∀ c ∈ l, c < w then
      some (.inl ⟨g, fun j => ⟨l[j.1]'(j.2.trans_eq h.1.symm), h.2.2 _ (List.getElem_mem _)⟩, fun _ _ e =>
        Fin.ext ((h.2.1.getElem_inj_iff).1 (congrArg Fin.val e))⟩)
    else none
  | .inr c => if h : c < w then some (.inr ⟨c, h⟩) else none

/-- Valid orders and their steps have the same code. -/
private theorem enc_place [Enc G] (w : ℕ) (l : List (Order G)) :
    enc (l.filter (·.valid w)) = enc (l.filterMap (·.place w)) := by
  induction l with
  | nil => rfl
  | cons o l ih =>
    obtain ⟨g, l⟩ | c := o <;> simp only [List.filter_cons, List.filterMap_cons, Order.place, Order.valid,
      Sum.elim_inl, Sum.elim_inr, decide_eq_true_eq] <;> split_ifs with fits <;> try exact ih
    · refine congrArg₂ _ (congrArg (fun v => _ ⫶ _ ⫶ v) ?_) ih
      rw [enc_eq_list, enc_eq_list, List.map_ofFn]
      exact congrArg _ (List.ext_getElem (by simp [fits.1]) fun _ _ _ => by simp; rfl)
    · exact congrArg _ ih

/-- The order on the numbers of its qubits. -/
private def Order.number {ι : Type} (num : ι → ℕ) : Order G ι → Order G := Sum.map (fun x => (x.1, x.2.map num)) num

variable [Matrices G]

/-- Orders that say what the operations do are placed as these. -/
private theorem exists_named {ι : Type} {w : ℕ} {num : ι ↪ Fin w} {label : ι → Qubit} {number : Qubit → ℕ}
    (numbered : ∀ i, number (label i) = num i) {ops : List (Elem (gateSet G) ι)} {text : List (Order G Qubit)}
    (same : ops.map (instruction label) = text.map Order.operation) : ∃ l : List (Named G ι), ops = l.map Named.elem ∧
      (text.map (Order.number number)).filterMap (·.place w) = l.map (Named.step num) := by
  induction ops generalizing text with
  | nil => exact ⟨[], rfl, by rw [List.map_eq_nil_iff.1 same.symm]; rfl⟩
  | cons o ops ih =>
    obtain ⟨d, text, rfl, first, rest⟩ := List.map_eq_cons_iff.1 same.symm
    obtain ⟨l, rfl, placed⟩ := ih rest.symm
    obtain ⟨⟨_, mem⟩, e⟩ | i := o <;> obtain ⟨g, qs⟩ | a := d <;> try cases first
    · obtain ⟨gate, rfl⟩ := Prod.mk.inj (Sum.inl.inj first)
      obtain rfl := operator_injective (gate.symm.trans (operator_gateOf _).symm)
      have wires : (List.ofFn (label ∘ e)).map number = List.ofFn fun j => (num (e j)).1 := by
        simp [List.map_ofFn, Function.comp_def, numbered]
      refine ⟨.inl ⟨g, e⟩ :: l, rfl, (List.filterMap_cons_some ?_).trans (congrArg _ placed)⟩
      simp only [Order.number, Sum.map_inl, wires, Order.place]
      rw [dite_eq_left ⟨List.length_ofFn, List.nodup_ofFn.2 (Fin.val_injective.comp (num.injective.comp e.injective)),
        List.forall_mem_ofFn_iff.2 fun _ => Fin.is_lt _⟩]
      simp only [List.getElem_ofFn]
      rfl
    · exact ⟨.inr i :: l, rfl,
        (List.filterMap_cons_some (by simp [Order.number, Order.place, numbered, Named.step])).trans
        (congrArg _ placed)⟩

namespace Plan

omit [Matrices G]

variable {β n m : ℕ} (P : Plan G β n m)

private theorem label_injective : P.label.Injective := by
  rintro (_ | ⟨_, used⟩) (_ | ⟨_, used'⟩) same
  exacts [by simpa [label, Fin.val_inj] using same, (by cases same; exact used'.elim),
    (by cases same; exact used.elim), congrArg _ (Subtype.ext same)]

/-- All qubits. -/
private abbrev qubits : List Qubit := P.rest ++ (List.range n).map .cell

private theorem label_mem (w) : P.label w ∈ P.qubits := by
  obtain i | w := w
  exacts [List.mem_append_right _ (by simp [label]), List.mem_append_left _ (Sketch.mem_rest.2 w.2)]

/-- A qubit is numbered by its place in the list. -/
private def number : P.Wire ↪ Fin (β + m + P.qubits.length) :=
  ⟨fun w => ⟨P.qubits.idxOf (P.label w), (List.idxOf_lt_length_of_mem (P.label_mem w)).trans_le le_add_self⟩,
    fun w _ same => P.label_injective ((List.idxOf_inj (P.label_mem w)).1 (congrArg Fin.val same))⟩

private theorem idxOf_register {f : ℕ → Qubit} (inj : f.Injective) {s : ℕ} (k : Fin s) :
    ((List.range s).map f).idxOf (f k) = k := by
  simpa using ((List.nodup_range (n := s)).map inj).idxOf_getElem k (by simp)

private theorem number_inp (k) : (P.number (P.inp k)).1 = k := by
  change List.idxOf (Qubit.input k) _ = _
  rw [qubits, Sketch.rest, List.append_assoc, List.idxOf_append_of_mem (by simp)]
  exact idxOf_register (fun _ _ => Qubit.input.inj) k

private theorem number_outp (k) : (P.number (P.outp k)).1 = β + k := by
  change List.idxOf (Qubit.output k) _ = _
  rw [qubits, Sketch.rest, List.append_assoc, List.idxOf_append_of_notMem (by simp), List.append_assoc,
    List.idxOf_append_of_mem (by simp), idxOf_register (fun _ _ => Qubit.output.inj) k]
  simp

end Plan

/-- Proof of 13.1, Step 2: `C` is the circuit with cells, controlled swaps and measured copies for `r` rounds of `A`. -/
@[expose] def Follows {n : ℕ} (C : Common.QuantumCircuit G) (A : Adaptive G C.inputQubits n C.outputQubits)
    (r : ℕ) : Prop :=
  ∃ (P : Plan G C.inputQubits n C.outputQubits) (h : QGate.reversible ⊆ gateSet G) (num : _),
    P.N = r ∧ (∀ t, P.Computes A t) ∧ Writes (P.circuit h) C P.inp P.outp num

section
variable {n r : ℕ} {C : Common.QuantumCircuit G} {A : Adaptive G C.inputQubits n C.outputQubits} (h : Follows C A r)
include h

theorem Follows.wf (tight : Tight G) : C.WellFormed :=
  have ⟨_, _, _, _, _, writes⟩ := h
  writes.wf tight

/-- Proof of 13.1, Step 3: the output of the circuit has the distribution of the output of the algorithm. -/
theorem Follows.prob [Lawful G] (x y) :
    C.prob x y = A.weight x (fun _ => (· = y)) r [] (ket fun _ => false) := by
  obtain ⟨P, basic, num, rfl, computes, writes⟩ := h
  have given (k) : Function.extend P.inp x (fun _ => false) (P.inp k) = x k := P.inp.injective.extend_apply ..
  have blank (w) (off : ∀ k, P.inp k ≠ w) := Function.extend_apply' x (fun _ => false) w (not_exists.2 off)
  exact (writes.prob given blank y).trans (Plan.total_circuit basic (computes x) (fun _ => (· = y)) given blank)

theorem Follows.swapping : Swapping C n r fun x l past y => A.Performs r x l y ∧ A.Notes r x l past := by
  obtain ⟨P, basic, num, rfl, computes, writes⟩ := h
  obtain ⟨l, ops, steps⟩ := writes.steps
  let name i := (Function.partialInv num i).map P.label
  have named w : name (num w) = some (P.label w) :=
    congrArg (Option.map P.label) (Function.partialInv_left num.injective w)
  have weaken {ok l} (h : Reversible (fun a => ok a ∧ P.Uses a) l) : Reversible ok l :=
    fun f hf => ⟨(h f hf).1, (h f hf).2.1, fun a ha => ((h f hf).2.2 a ha).1⟩
  refine ⟨name, P.operators, P.δ, P.δ', P.compute, P.finish, fun i i' a e e' => ?_,
    fun i => ⟨fun lt => ?_, fun k lt e => ?_⟩, ⟨P.γ, P.nodup, P.complete, rfl⟩,
    fun r lt => weaken (P.compute_wf r lt).2, weaken P.finish_wf.2, ?_, fun x l past y ⟨performs, notes⟩ =>
      have ⟨value, ancillas⟩ := (computes _).last _ List.length_ofFn _ (shows_known x l _)
      ⟨performs.length, performs.cells, fun k lt => (value ⟨k, lt⟩).trans (congrFun performs.out ⟨k, lt⟩), ancillas,
        fun r lt => ?_⟩⟩
  · obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.1 e
    obtain ⟨w', hw', same⟩ := Option.map_eq_some_iff.1 e'
    have inverse := Function.Injective.isPartialInv num.injective
    rw [← (inverse ..).1 hw, ← (inverse ..).1 hw', P.label_injective same]
  · rw [show i = num (P.inp ⟨i, lt⟩) from Fin.ext (writes.num_inp ⟨i, lt⟩).symm, named, writes.num_inp]
    rfl
  · rw [show i = num (P.outp ⟨k, lt⟩) from Fin.ext (e.trans (writes.num_outp ⟨k, lt⟩).symm), named]
    rfl
  · rw [← Plan.printed, ← P.map_ops basic, ops, steps]
    simp only [List.map_map, List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
    rintro (⟨g, e⟩ | w) -
    · exact ⟨operator_gateOf _, (congrArg List.ofFn (funext fun j => named (e j))).trans List.map_ofFn.symm⟩
    · exact named w
  · obtain ⟨describes, written⟩ := (computes _).step r lt (record l r) List.length_ofFn _ (shows_known x l r)
    obtain ⟨L, passed, noted⟩ := notes r lt
    exact ⟨performs.next r lt ▸ describes, L, passed, noted ▸ written⟩

end

/-! ## The control with a log -/

namespace Driver

variable {σ : Type} {β m : ℕ}

/-- The control with a log: after a step from `s` to `s'` the state `s'` is written down if `keep s s'` holds. -/
@[expose] def logged (D : Driver G σ) (keep : σ → σ → Bool) : Driver G (σ × List σ) where
  action s := D.action s.1
  next s b := (D.next s.1 b, if keep s.1 (D.next s.1 b) then s.2 ++ [D.next s.1 b] else s.2)

/-- The control with its log after at most `k` steps from `s`, on `w` qubits, with the record `l`. -/
@[expose] def reached (D : Driver G σ) (keep : σ → σ → Bool) (k : ℕ) (s : σ) (w : ℕ) (l : List Bool) :
    Held (σ × List σ) × List Bool × Bool :=
  replay (D.logged keep).cellOrder (D.logged keep).cellNext k ⟨(s, [s]), w, []⟩ l

/-- Proof of 13.1, Step 1: `k` steps of the control from `start t`, with `w` qubits and gates on at most `K` qubits, as
a sequence of operations on `K k` cells; the log is written down as `note` says. -/
@[expose] def adaptive (D : Driver G σ) (keep : σ → σ → Bool) (note : List σ → List Bool)
    (start : (Fin β → Bool) → σ) (out : σ → Fin m → Bool) (w K k : ℕ) : Adaptive G β (K * k) m where
  order t l := due (D.logged keep).cellOrder (D.reached keep k (start t) w l)
  out t l := out (D.reached keep k (start t) w l).1.state.1
  note t l := note (D.reached keep k (start t) w l).1.state.2

theorem weight_logged {D : Driver G σ} {keep good k n} {s : σ × List σ} (ψ : Ket n) :
    (D.logged keep).weight (fun s => good s.1) k s ψ = D.weight good k s.1 ψ := by
  induction k generalizing s n with
  | zero => rfl
  | succ k ih =>
    simp only [weight, logged] at ih ⊢
    split <;> simp only [ih]

theorem law_adaptive (D : Driver G σ) {keep note} (start : (Fin β → Bool) → σ) (out : σ → Fin m → Bool)
    {w K k : ℕ} (pos : 1 ≤ K) (arity_le : ∀ g : G, arity g ≤ K) (t y) :
    (D.adaptive keep note start out w K k).weight t (fun _ => (· = y)) k [] (ket fun _ => false) =
      D.weight (out · = y) k (start t) (Ket.zero w) := by
  rw [← weight_logged (keep := keep) (s := (start t, [start t])), ← cellWeight_eq pos arity_le, cellWeight,
    ← rounds_replay _ _ _ _ le_rfl]
  rfl

/-! ## The steps of the control take polynomial time -/

omit [Matrices G]

/-- At most `c` cells are in use, and the numbers of the qubits have at most `e` digits. -/
private structure Short (c e : ℕ) (h : Held σ) : Prop where
  top : h.top < 2 ^ e
  length : h.cells.length ≤ c
  cells : ∀ x ∈ h.cells, ∀ p, x = some p → p < 2 ^ e

private theorem Short.mono {h : Held σ} {c e c' e' : ℕ} (short : Short c e h) (hc : c ≤ c') (he : e ≤ e') :
    Short c' e' h :=
  have more {p} (lt : p < 2 ^ e) : p < 2 ^ e' := lt.trans_le (Nat.pow_le_pow_right two_pos he)
  ⟨more short.top, short.length.trans hc, fun x hx p e => more (short.cells x hx p e)⟩

section
variable {D : Driver G σ} {h : Held σ} {c e K : ℕ}

/-- The next operation touches at most `K` qubits, which are in use. -/
private theorem touched (pos : 1 ≤ K) (arity_le : ∀ g : G, arity g ≤ K) :
    ((D.order h).elim [] (Sum.elim (·.2) ([·]))).length ≤ K ∧
      ∀ q ∈ (D.order h).elim [] (Sum.elim (·.2) ([·])), q < h.top := by
  unfold order
  split
  · dsimp only
    split
    · next valid => exact ⟨by simpa using arity_le _, valid.2⟩
    · simp
  · split <;> simp [*]
  · simp

private theorem Short.length_housed (short : Short c e h) (pos : 1 ≤ K) (arity_le : ∀ g : G, arity g ≤ K) :
    (D.housed h).length ≤ c + K :=
  length_house.trans (add_le_add short.length (touched pos arity_le).1)

/-- The next operation names at most `K` cells, with numbers up to `c + K`. -/
private theorem Short.cellOrder (short : Short c e h) (pos : 1 ≤ K) (arity_le : ∀ g : G, arity g ≤ K) :
    ∀ x ∈ D.cellOrder h, x.elim (fun y => y.2.length ≤ K ∧ ∀ n ∈ y.2, n ≤ c + K) (· ≤ c + K) := by
  have number q : (D.housed h).idxOf (some q) ≤ c + K := List.idxOf_le_length.trans (short.length_housed pos arity_le)
  intro x hx
  obtain ⟨y | q, next, rfl⟩ := Option.map_eq_some_iff.1 hx
  · exact ⟨by simpa [next] using (touched (D := D) (h := h) pos arity_le).1, List.forall_mem_map.2 fun q _ => number q⟩
  · exact number q

private theorem Short.cellNext (short : Short c e h) (pos : 1 ≤ K)
    (arity_le : ∀ g : G, arity g ≤ K) (fresh : ∀ m, D.action h.state = some (.alloc m) → m ≤ 2 ^ e) (b : Bool) :
    Short (c + K) (e + 1) (D.cellNext h b) := by
  have more {p} (lt : p < 2 ^ e) : p < 2 ^ (e + 1) := lt.trans (Nat.pow_lt_pow_right one_lt_two e.lt_succ_self)
  unfold Driver.cellNext
  split
  · next m act =>
    exact ⟨by have := fresh m act; have := short.top; dsimp only; omega, le_add_right short.length,
      fun x hx p e => more (short.cells x hx p e)⟩
  · refine ⟨more ((Nat.sub_le ..).trans_lt short.top), by simpa using le_add_right short.length, fun x hx p e => ?_⟩
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    exact more (short.cells y hy p (Option.filter_eq_some_iff.1 e).1)
  · refine ⟨more short.top, short.length_housed pos arity_le, fun x hx p e => more ?_⟩
    obtain old | new := List.mem_append.1 hx
    · exact short.cells x old p e
    · exact ((touched pos arity_le).2 p (by simpa [e] using List.mem_of_mem_filter new)).trans short.top

end

variable {Γ : Ctx} {G σ : Γ.ι → Type} [∀ i, Enc (G i)] [∀ i, Enc (σ i)] {k K : Γ.ι → ℕ} {D : ∀ i, Driver (G i) (σ i)}
  {I : ∀ i, ℕ → σ i → Prop}

variable (Γ k) in
/-- Steps that take polynomial time; `I i j` holds of the states after `j` steps. -/
structure Quick {X : Γ.ι → Type} [∀ i, Enc (X i)] (action : ∀ i, σ i → X i) (next : ∀ i, σ i → Bool → σ i)
    (I : ∀ i, ℕ → σ i → Prop) : Prop where
  step : ∀ i, ∀ j < k i, ∀ s b, I i j s → I i (j + 1) (next i s b)
  small : Small Γ σ fun i s => ∃ j ≤ k i, I i j s
  action : Poly (Γ.ext σ fun i s => ∃ j ≤ k i, I i j s) fun p => action p.1 p.2.1
  next : Poly (Γ.ext (fun i => σ i × Bool) fun i x => ∃ j ≤ k i, I i j x.1) fun p => next p.1 p.2.1.1 p.2.1.2

local_rules [le] Quick

variable (Γ D k I) in
/-- The steps of the controls take polynomial time. -/
abbrev Fast : Prop := Quick Γ k (fun i => (D i).action) (fun i => (D i).next) I

theorem Fast.logged (h : Fast Γ k D I) (hk : PolyU Γ k) {keep : ∀ i, σ i → σ i → Bool}
    (hkeep : Poly (Γ.all fun i => σ i × σ i) fun p => keep p.1 p.2.1.1 p.2.1.2) :
    Fast Γ k (fun i => (D i).logged (keep i)) fun i j s =>
      I i j s.1 ∧ s.2.length ≤ j + 1 ∧ ∀ s' ∈ s.2, ∃ j ≤ k i, I i j s' := by
  have now {i s} {P : ℕ → Prop} (h : ∃ j ≤ k i, I i j s ∧ P j) : ∃ j ≤ k i, I i j s := h.imp fun _ h => ⟨h.1, h.2.1⟩
  refine ⟨fun i j hj s b ⟨now, short, past⟩ => ⟨h.step i j hj _ b now, ?_⟩, ?_,
    ?_, ?_⟩
  · dsimp only [Driver.logged]
    split
    · exact ⟨by simpa, List.forall_mem_append.2 ⟨past, List.forall_mem_singleton.2 ⟨_, hj, h.step i j hj _ b now⟩⟩⟩
    · exact ⟨short.trans (Nat.le_succ _), past⟩
  · exact (h.small.prod (h.small.list hk.un_succ.bd)).mono fun i s ⟨j, hj, now, short, past⟩ =>
      ⟨⟨j, hj, now⟩, short.trans (Nat.succ_le_succ hj), past⟩
  · exact h.action.feed (f := fun i => (D i).action) Ctx.Le.refl.ext
      (Poly.var.fst.resize_small h.small.weaken fun p => now p.2.2) fun p => now p.2.2
  · refine (h.next.feed (f := fun i (x : σ i × Bool) => (D i).next x.1 x.2) Ctx.Le.refl.ext
      ((Poly.var.fst.fst.resize_small h.small.weaken fun p => now p.2.2).mk Poly.var.snd)
        fun p => now p.2.2).share fun next => ?_
    have kept := hkeep.feed (f := fun i (x : σ i × σ i) => keep i x.1 x.2) Ctx.Le.refl.ext⁺
      (Poly.var.weaken.fst.fst.mk next) fun _ => trivial
    exact next.mk (.ite' kept.eq_true (Poly.var.weaken.fst.snd.list_append (next.cons .nil)) Poly.var.weaken.fst.snd)

variable [∀ i, Gates (G i)] (fast : Fast Γ k D I) (gates : Small Γ G fun _ _ => True)
  (arities : PolyU (Γ.all G) fun p => arity p.2.1) (hK : PolyU Γ K) (pos : ∀ i, 1 ≤ K i)
  (arity_le : ∀ i (g : G i), arity g ≤ K i) (hk : PolyU Γ k)
include fast gates arities hK pos arity_le hk

/-- The steps on cells take polynomial time. -/
theorem Fast.cells {w : Γ.ι → ℕ} (hw : Poly Γ w) :
    ∃ H, Quick Γ k (fun i => (D i).cellOrder) (fun i => (D i).cellNext) H ∧
      (∀ i s, I i 0 s → H i 0 ⟨s, w i, []⟩) ∧ ∀ i j h, H i j h → I i j h.state := by
  obtain ⟨B, hB, action_le⟩ := fast.action.leafCount.of_ext fast.small
  let H i j (h : Held (σ i)) : Prop := I i j h.state ∧ Short (j * K i) (leafCount (w i) + B i + 1 + j) h
  have parts {Δ : Ctx} {φ} (le : Δ.Le Γ φ) {h : ∀ p, Held (σ (φ p))} (hh : Poly Δ h)
      (inv : ∀ p, ∃ j ≤ k (φ p), H (φ p) j (h p)) :
      Poly Δ (fun p => (D (φ p)).cellOrder (h p)) ∧
        ∀ {b}, Poly Δ b → Poly Δ fun p => (D (φ p)).cellNext (h p) (b p) := by
    replace inv p : ∃ j ≤ k (φ p), I (φ p) j (h p).state := (inv p).imp fun _ => .imp_right (·.1)
    have state := (Held.poly_state hh).resize_small (fast.small.le le) inv
    have action := fast.action.feed (f := fun i => (D i).action) le state inv
    have order : Poly Δ fun p => (D (φ p)).order (h p) := by poly [Driver.order]
    have housed : Poly Δ fun p => (D (φ p)).housed (h p) := by poly [Driver.housed, house]
    refine ⟨by poly [cellOrder], fun hb => ?_⟩
    have next := fast.next.feed (f := fun i (x : σ i × Bool) => (D i).next x.1 x.2) le (state.mk hb) inv
    poly [cellNext, Poly.option_filter]
  refine ⟨H, ⟨fun i j hj h b ⟨inv, short⟩ => ⟨?_, ?_⟩, ?_, ?_,
    (parts Ctx.Le.refl.ext Poly.var.fst (·.2.2)).2 Poly.var.snd⟩, fun i s first => ⟨first,
      (lt_two_pow_leafCount (w i)).trans_le (Nat.pow_le_pow_right two_pos (by omega)), by simp, by simp⟩,
        fun _ _ _ h => h.1⟩
  · unfold cellNext
    split <;> exact fast.step i j hj _ _ inv
  · refine add_one_mul j (K i) ▸ short.cellNext (pos i) (arity_le i) (fun m act => le_of_leafCount ?_) b
    have : leafCount (some (Action.alloc (G := G i) m)) ≤ B i := act ▸ action_le i _ ⟨j, hj.le, inv⟩
    have : leafCount m ≤ leafCount (some (Action.alloc (G := G i) m)) :=
      (Nat.le_add_left ..).trans ((Action.leafCount_alloc m).ge.trans (Nat.le_add_left ..))
    omega
  · have states := fast.small
    refine (by size : Small Γ _ fun i (h : Held (σ i)) => (∃ j ≤ k i, I i j h.state) ∧
      Short (k i * K i) (leafCount (w i) + B i + 1 + k i) h).mono ?_
    rintro i h ⟨j, hj, inv, short⟩
    exact ⟨⟨j, hj, inv⟩, short.mono (by gcongr) (by omega)⟩
  · have numbers : Small Γ (fun _ => ℕ) fun i n => n ≤ k i * K i + K i := .nat_le (by poly)
    refine (parts Ctx.Le.refl.ext Poly.var (·.2.2)).1.resize_small
      ((gates.prod (numbers.list hK.bd)).sum numbers).option.weaken fun ⟨i, h, j, hj, _, short⟩ x hx => ?_
    have := (short.mono (Nat.mul_le_mul_right (K i) hj) le_rfl).cellOrder (pos i) (arity_le i) x hx
    cases x
    exacts [⟨trivial, this⟩, this]

/-- Proof of 13.1, Step 1: the computation of the next operation, stopped after `k` steps, takes polynomial time. -/
theorem Fast.poly_replay {s : ∀ i, σ i} {w : Γ.ι → ℕ} {l : Γ.ι → List Bool} (hs : Poly Γ s) (hw : Poly Γ w)
    (hl : Poly Γ l) (first : ∀ i, I i 0 (s i)) :
    Poly Γ fun i => let R := replay (D i).cellOrder (D i).cellNext (k i) ⟨s i, w i, []⟩ (l i)
      (due (D i).cellOrder R, R.1.state) := by
  obtain ⟨H, quick, begins, state⟩ := fast.cells gates arities hK pos arity_le hk hw
  let Reached i j (x : Held (σ i) × List Bool × Bool) : Prop := (∃ j' ≤ j, H i j' x.1) ∧ x.2.1 <:+ l i
  have step i (j) (hj : j < k i) x (h : Reached i j x) : Reached i (j + 1) (feed (D i).cellOrder (D i).cellNext x) := by
    obtain ⟨⟨j', le, inv⟩, rest⟩ := h
    have next (b) : ∃ j' ≤ j + 1, H i j' ((D i).cellNext x.1 b) :=
      ⟨j' + 1, by omega, quick.step i j' (by omega) _ b inv⟩
    unfold feed
    split_ifs
    exacts [⟨next _, rest⟩, ⟨⟨j', by omega, inv⟩, List.nil_suffix⟩, ⟨next _, (List.tail_suffix _).trans rest⟩]
  have start i : Reached i 0 (⟨s i, w i, []⟩, l i, false) := ⟨⟨0, le_rfl, begins i _ (first i)⟩, List.suffix_rfl⟩
  have reached i (j) (hj : j ≤ k i) : Reached i j (replay (D i).cellOrder (D i).cellNext j ⟨s i, w i, []⟩ (l i)) := by
    induction j with
    | zero => exact start i
    | succ j ih => exact (congrArg _ (Function.iterate_succ_apply' ..)).mpr (step i j hj _ (ih (by omega)))
  have run : Poly Γ fun i => replay (D i).cellOrder (D i).cellNext (k i) ⟨s i, w i, []⟩ (l i) := by
    refine .iterate_inv Reached hk (by poly) start step ?_ ?_
    · have states := quick.small
      refine (by size : Small Γ _ fun i (x : Held (σ i) × List Bool × Bool) => (∃ j ≤ k i, H i j x.1) ∧
        x.2.1 <:+ l i).mono ?_
      rintro i x ⟨j, hj, ⟨j', le, inv⟩, rest⟩
      exact ⟨⟨j', by omega, inv⟩, rest⟩
    · have inv (p : (Γ.ext _ fun i x => ∃ j < k i, Reached i j x).ι) : ∃ j ≤ k p.1, H p.1 j p.2.1.1 :=
        have ⟨j, hj, ⟨j', le, inv⟩, _⟩ := p.2.2; ⟨j', by omega, inv⟩
      have op := quick.action.feed (f := fun i => (D i).cellOrder) Ctx.Le.refl.ext Poly.var.fst inv
      have next {b} (hb : Poly _ b) := quick.next.feed (f := fun i (x : Held (σ i) × Bool) => (D i).cellNext x.1 x.2)
        Ctx.Le.refl.ext (Poly.var.fst.mk hb) inv
      poly [feed]
  refine run.share fun held => .mk ?_ ((Held.poly_state held.fst).resize_small fast.small.weaken
    fun p => (reached p.1 _ le_rfl).1.imp fun _ => .imp_right (state _ _ _))
  have last := quick.action.feed (f := fun i => (D i).cellOrder) Ctx.Le.refl.ext held.fst
    fun p => (reached p.1 _ le_rfl).1
  poly [due]

end Driver

/-! ## The construction of the circuit -/

omit [Matrices G] in
/-- A program knows the table `width` of the numbers of qubits of the gates. -/
theorem polyU_arity [Enc G] [Enc.Injective G] [Enumeration G] {width : G → ℕ} (arity_eq : ∀ g, arity g = width g) :
    PolyU (.of G) arity :=
  ((Poly.const fun g => UnaryNumber.mk (width g)).app .self).congr fun g => congrArg UnaryNumber.mk (arity_eq g).symm

/-- The orders are written on the places of their qubits in the list `U`. -/
private theorem poly_numbered {Γ : Ctx} {G : Γ.ι → Type} [∀ i, Gates (G i)] [∀ i, Enc (G i)]
    (arities : PolyU (Γ.all G) fun p => arity p.2.1) {β m : Γ.ι → ℕ} (hβ : PolyU Γ β) (hm : PolyU Γ m)
    {U : Γ.ι → List Qubit} {text : ∀ i, List (Order (G i) Qubit)} (hU : Poly Γ U) (ht : Poly Γ text) :
    Poly Γ fun i => (⟨β i, m i, (U i).length, ((text i).map (Order.number (U i).idxOf)).filterMap
      (·.place (β i + m i + (U i).length))⟩ : Common.QuantumCircuit (G i)) :=
  .of_enc (a := fun i => (unary (β i), unary (m i), unary (U i).length,
    ((text i).map (Order.number (U i).idxOf)).filter (·.valid (β i + m i + (U i).length))))
    (by poly [Order.number, Order.valid]) fun _ => congrArg (_ ⫶ _ ⫶ _ ⫶ ·) (enc_place ..)

/-- Proof of 13.1, Step 2: the circuit has polynomially many elementary operations and is constructed in polynomial
time, without the matrices of the gates `γ`. -/
theorem Driver.exists_follows {Γ : Ctx} {G σ : Γ.ι → Type} [∀ i, Gates (G i)] [∀ i, Enc (G i)]
    [∀ i, Enc.Injective (G i)] [∀ i, DecidableEq (G i)] [∀ i, Enc (σ i)] {D : ∀ i, Driver (G i) (σ i)}
    {x cnot ccx : ∀ i, G i} (hx : Poly Γ x) (hc : Poly Γ cnot) (ht : Poly Γ ccx) {γ : ∀ i, List (G i)} (hγ : Poly Γ γ)
    (complete : ∀ i g, g ∈ γ i) (nodup : ∀ i, (γ i).Nodup) (arities : PolyU (Γ.all G) fun p => arity p.2.1)
    {K : Γ.ι → ℕ} (hK : PolyU Γ K) (pos : ∀ i, 1 ≤ K i) (arity_le : ∀ i (g : G i), arity g ≤ K i) (hsz : PolyU Γ Γ.sz)
    (hinp : PolyT Γ Γ.inp) {β m w k : Γ.ι → ℕ} (hβ : PolyU Γ β) (hm : PolyU Γ m) (hw : Poly Γ w) (hk : PolyU Γ k)
    {start : ∀ i, (Fin (β i) → Bool) → σ i}
    {out : ∀ i, σ i → Fin (m i) → Bool} {I : ∀ p : (Γ.all fun i => Fin (β i) → Bool).ι, ℕ → σ p.1 → Prop}
    (fast : Fast (Γ.all fun i => Fin (β i) → Bool) (fun p => k p.1) (fun p => D p.1) I)
    (first : ∀ p, I p 0 (start p.1 p.2.1)) (hs : Poly (Γ.all fun i => Fin (β i) → Bool) fun p => start p.1 p.2.1)
    (ho : Poly (Γ.all σ) fun p => out p.1 p.2.1) {keep : ∀ i, σ i → σ i → Bool} {note : ∀ i, List (σ i) → List Bool}
    (hkeep : Poly (Γ.all fun i => σ i × σ i) fun p => keep p.1 p.2.1.1 p.2.1.2)
    (hnote : Poly (Γ.all fun i => List (σ i)) fun p => note p.1 p.2.1) :
    ∃ (v : Γ.ι → ℕ) (steps : ∀ i, List (Placed (β i + m i + v i) (G i) ⊕ Fin (β i + m i + v i))),
      Poly Γ (fun i => (⟨β i, m i, v i, steps i⟩ : Common.QuantumCircuit (G i))) ∧ PBd Γ (fun i => (steps i).length) ∧
      ∀ i [Matrices (G i)], Basic (x i) (cnot i) (ccx i) →
        Follows ⟨β i, m i, v i, steps i⟩ ((D i).adaptive (keep i) (note i) (start i) (out i) (w i) (K i) (k i))
        (k i) := by
  let Δ := recorded Γ β k
  have input : Δ.Le (Γ.all fun i => Fin (β i) → Bool) fun p => ⟨p.1, p.2.1.1, trivial⟩ :=
    Ctx.Le.refl.ext.cut Poly.var.fst fun _ => trivial
  have begin : Poly Δ fun p => (start p.1 p.2.1.1, [start p.1 p.2.1.1]) :=
    (hs.le input).share fun s => s.mk (s.cons .nil)
  have run := (Fast.logged (Γ := Δ) (D := fun p => D p.1) (fast.le input) hk.weaken (keep := fun p => keep p.1)
    (hkeep.le Ctx.Le.refl.ext.all)).poly_replay ((Small.mem hγ).weaken.mono fun _ g _ => complete _ g)
    (arities.le Ctx.Le.refl.ext.all) hK.weaken (fun _ => pos _) (fun _ => arity_le _) hk.weaken begin hw.weaken
    Poly.var.snd fun p => ⟨first _, le_rfl, fun _ h => ⟨0, zero_le, List.mem_singleton.1 h ▸ first _⟩⟩
  have cells := hK.un_mul hk
  obtain ⟨P, written, few, computes⟩ := exists_plan arities hγ hK hsz hinp hβ cells hk
    (A := fun i => (D i).adaptive (keep i) (note i) (start i) (out i) (w i) (K i) (k i))
    (run.share fun run => run.fst.mk (hnote.feed (f := note) Ctx.Le.refl.ext⁺ run.snd.snd fun _ => trivial))
    complete nodup arity_le hm (ho.feed (f := out) Ctx.Le.refl.ext run.snd.fst fun _ => trivial) hx hc ht
  have listed : Poly Γ fun i => ((P i).qubits, (P i).text (x i) (cnot i) (ccx i)) := written.share fun plan =>
    (plan.fst.list_append (cells.weaken.list_range.list_map (Qubit.poly_cell .var))).mk plan.snd
  have placed : PBd Γ fun i => ((((P i).text (x i) (cnot i) (ccx i)).map (Order.number (P i).qubits.idxOf)).filterMap
      (·.place (β i + m i + (P i).qubits.length))).length :=
    few.of_le fun _ => (List.length_filterMap_le ..).trans_eq (List.length_map _)
  refine ⟨_, _, listed.share fun listed => ?_, placed, fun i _ B => ⟨P i, B.reversible, (P i).number, (computes i).1,
    (computes i).2, rfl, (P i).number_inp, (P i).number_outp, exists_named (number := (P i).qubits.idxOf)
      (fun _ => rfl) (((P i).map_ops _).trans ((P i).map_text B).symm)⟩⟩
  exact poly_numbered (Γ := Γ.ext _ _) (arities.le Ctx.Le.refl.ext.all) hβ.weaken hm.weaken listed.fst listed.snd

end QL.Deferred
