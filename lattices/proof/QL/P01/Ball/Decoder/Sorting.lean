/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.P01.Ball.Decoder.Rows
import QL.Quantum.Staged.Long.CTrial
public import QL.P01.Ball.Decoder.Network

/-! # Lists in a row of cells: outputs side by side, visits, the sorting network

The number of places is given in binary; the two places of a step are found by their addresses. -/

public section

namespace QL

open Network
open scoped Staged

/-- The output is kept, also in its `n` places, as in `listing`. -/
@[expose] def Network.KeepsPlaces {α : Type} [Enc α] (n : ℕ) (R : Trial (List α)) : Prop :=
  ∀ t p, (enc (R.out t)).bitAt p = R.kept t (false :: false :: p.1, p.2) ∧
    (enc fun k : Fin n => inRow n (R.out t) k).bitAt p = R.kept t (false :: true :: false :: p.1, p.2)

theorem Network.keepsPlaces_listing {α β : Type} [Enc α] [Enc β] {n : ℕ} {R : Trial (ℕ → List β)}
    {work : Work R.T β → Work R.T α} : KeepsPlaces n (listing n R work) := fun _ _ => ⟨rfl, rfl⟩

theorem Network.KeepsPlaces.knowing {α K : Type} [Enc α] [Enc K] {n : ℕ} {v : K} {R : K → Trial (List α)}
    (h : KeepsPlaces n (R v)) : KeepsPlaces n (.knowing v R) := h

private theorem small_codes {Γ : Ctx} {Y : Γ.ι → Type} [∀ i, Enc (Y i)] {P : ∀ i, List (Y i) → Prop}
    (h : Small Γ _ P) : Small Γ (fun _ => BinaryTree) fun i v => ∃ l, P i l ∧ enc l = v :=
  have ⟨_, hb, le⟩ := h
  .of_le hb fun i _ ⟨l, hl, e⟩ => e ▸ le i l hl

private theorem poly_read {Γ : Ctx} {Y : Γ.ι → Type} [∀ i, Enc (Y i)] [∀ i, Enc.Injective (Y i)] {v : Γ.ι → BinaryTree}
    (hv : Poly Γ v) (code : ∀ i, ∃ l : List (Y i), enc l = v i) : Poly Γ fun i => (read (v i) : List (Y i)) :=
  hv.of_enc fun i => by
    obtain ⟨l, e⟩ := code i
    rw [← e, read_enc]
    rfl

variable [Extra] {Q : QCtx} {N W n c w p : Q.par.ι → ℕ} {Y : Q.all.ι → Type} [∀ j, Enc (Y j)]

namespace RTrial

/-- A list of polynomially many entries is spread over its places. -/
theorem spread [Sockets] [∀ j, Enc.Injective (Y j)] {R : ∀ j, Trial (List (Y j))} (h : CTrial Q N W R)
    (hn : PolyU Q.par n) :
    RTrial Q N W n R fun j => inRow (n (Q.π j)) :=
  have known : PolyU (Q.all.ext _ fun j => (R j).Occurs) fun p => n (Q.π p.1) := (h.fine.ok.poly hn).weaken
  h.toRow hn (.lam (.fin known) (.inRow known.weaken Poly.var.weaken Poly.var.fin_val))

/-- Polynomially many places are gathered in one cell. -/
theorem gather [∀ j, Enc.Injective (Y j)] {R : ∀ j, Trial (List (Y j))}
    (h : RTrial Q N W n R fun j => inRow (n (Q.π j))) (hp : PBd Q.par n)
    (short : ∀ j l, (R j).Occurs l → l.length ≤ n (Q.π j)) (kept : ∀ j, KeepsPlaces (n (Q.π j)) (R j)) :
    CTrial Q N W R := by
  obtain ⟨_, bound, le⟩ := h.fine.ok.unary _ hp
  have collected := (h.toCell (.of_le h.length bound le)).map (f := fun _ x => (List.ofFn x).flatten)
    Poly.var.ofFn_fun.list_flatten
  have out : Q.Kept R _ := .of_index (fun _ p => (false :: false :: p.1, p.2)) fun j t _ p => (kept j t p).1
  have places : Q.Kept R _ := .of_index (fun _ p => (false :: true :: false :: p.1, p.2)) fun j t _ p => (kept j t p).2
  refine (CTrial.reread (R := fun j => (R j).leaving fun t => Trial.both _ ((R j).kept t))
    (f := fun j l => (List.ofFn fun k : Fin (n (Q.π j)) => inRow (n (Q.π j)) l k).flatten) collected
    fun j l occurs => ?_).widen (.both out (.both places .refl))
  refine .trans ?_ (flatMap_inRow (short j l occurs))
  rw [List.ofFn_eq_map, List.flatMap_def, ← List.map_coe_finRange_eq_range, List.map_map]
  rfl

/-- `c` executions whose outputs have `w` places each. -/
theorem places {R : ∀ j, ℕ → Trial (List (Y j))} (hQ : Q.Fine) (hc : Poly Q.par c) (hw : Poly Q.par w)
    (hW : Poly Q.par W) (h : RTrial (Q.extPar (fun _ => ℕ) fun i l => l < c i) (fun p => N p.1) (fun p => W p.1)
      (fun p => w p.1) (fun p => R p.1 p.2.1) fun p => inRow (w (Q.π p.1))) :
    RTrial Q (fun i => c i * (N i + 1)) (fun i => W i + c i * w i) (fun i => c i * w i)
      (fun j => (Trial.each (c (Q.π j)) fun l => R j l).map (places (w (Q.π j)))) fun _ => id := by
  have blocks j : (fun y : Fin (c (Q.π j)) → List (Y j) => Row.blocks (w (Q.π j)) fun l => inRow (w (Q.π j)) (y l)) =
      Network.places (w (Q.π j)) := funext₂ fun y k => by
    rw [Row.blocks, Network.places]
    split_ifs with inside
    · simp [inside]
    · exact (List.eq_nil_iff_forall_not_mem.2 fun _ hy => by simpa [not_lt.1 inside] using mem_of_inRow hy).symm
  have rows := each (N := N) (R := R) (ρ := fun j => inRow (w (Q.π j))) hw hQ hc hW h
  rw [funext blocks] at rows
  exact map (ρ := fun _ => id) rows

end RTrial

variable {T : Q.all.ι → Type} {O : ∀ j, T j → Prop} {x : ∀ j, T j → ℕ → BinaryTree} {D : ∀ j, Work (T j) (Y j)}

variable (Q n O x D) in
/-- The operations `D` on `n` places, in a row that is continued by empty places. -/
structure Network.Worked : Prop where
  length : Poly Q.par n
  work : RWork Q (fun i => 3 * n i + 2) O x (fun j t k => enc ((D j).row t k)) fun j => (D j).circuit
  row : ∀ j t, O j t → IsRow (n (Q.π j)) ((D j).row t)

namespace Network.Worked

theorem start {R : ∀ j, Trial (ℕ → List (Y j))} (h : RTrial Q N W n R fun _ => id)
    (row : ∀ j x, (R j).Occurs x → IsRow (n (Q.π j)) x) :
    Worked Q n (fun j => ((R j).amp · ≠ 0)) (fun j t k => enc ((R j).out t k)) fun j => ⟨.map id, (R j).out⟩ := by
  refine ⟨h.length, .start h.fine (((Poly.const 3).nat_mul h.length).nat_add (.const 2))
    (((RTrial.coded.1 h).small.or (.of_le (.const 1) fun _ l (e : l = .nil) => e ▸ le_rfl)).mono ?_),
    fun j t ht => row j _ ⟨t, ht, rfl⟩⟩
  rintro j _ ⟨t, ht, k, rfl⟩
  exact (lt_or_ge k _).imp (⟨_, ⟨t, ht, rfl⟩, k, ·, rfl⟩) fun hk =>
    (congrArg enc ((row j _ ⟨t, ht, rfl⟩).beyond k hk)).trans enc_nil

variable (h : Worked Q n O x D)
include h

private theorem small :
    Small Q.all (fun j => List (Y j)) fun j l => ∃ t, O j t ∧ (l = [] ∨ ∃ k, (D j).row t k = l) := by
  obtain ⟨_, hb, le⟩ := h.work.small
  refine .of_le hb fun j l => ?_
  rintro ⟨t, ht, rfl | ⟨k, rfl⟩⟩
  exacts [le j _ ⟨t, ht, _, congrArg enc ((h.row j t ht).beyond _ le_rfl)⟩, le j _ ⟨t, ht, k, rfl⟩]

variable [∀ j, Enc.Injective (Y j)]

/-- An operation `G` that exchanges or empties, on `S` pairs of places that are computed from their numbers: the `s`-th
pair `pair s` begins at `i s` and has `o s` places in between; `p` bounds the number of pairs for each place. -/
private theorem sweep {S : Q.par.ι → ℕ} {i o : Q.par.ι → ℕ → ℕ} {pair : Q.par.ι → ℕ → ℕ × ℕ}
    {G : ∀ j, List (Y j) × List (Y j) → List (Y j) × List (Y j)} {f : ∀ j, (ℕ → List (Y j)) → ℕ × ℕ → ℕ → List (Y j)}
    (hf : ∀ j x p, p.1 < p.2 → f j x p = replaced (G j) p.1 p.2 x)
    (keeps : ∀ j d, (G j d).1 ∈ [[], d.1, d.2] ∧ (G j d).2 ∈ [[], d.1, d.2])
    (hG : ∀ {Γ : Ctx} {φ : Γ.ι → Q.all.ι} {d : ∀ p, List (Y (φ p)) × List (Y (φ p))}, Poly Γ d →
      Poly Γ fun p => G (φ p) (d p)) (hS : Poly Q.par S)
    (pairs : Poly (Q.par.ext (fun _ => ℕ) fun _ _ => True) fun p => pair p.1 p.2.1)
    (first : Poly (Q.par.ext (fun _ => ℕ) fun _ _ => True) fun p => i p.1 p.2.1)
    (gap : Poly (Q.par.ext (fun _ => ℕ) fun _ _ => True) fun p => o p.1 p.2.1)
    (places : ∀ p s, (pair p s).2 < n p → i p s = (pair p s).1 ∧ i p s + o p s + 1 = (pair p s).2)
    (lt : ∀ p, ∀ s < S p, i p s + o p s + 1 < 3 * n p + 2) (hp : PBd Q.par p) (cost : ∀ r, S r ≤ p r * (n r + 1)) :
    let D' j := Network.sweep (f j) (active (pair (Q.π j)) (n (Q.π j)) (S (Q.π j))) (D j)
    RWork Q (fun i => 3 * n i + 2) O x (fun j t k => enc ((D' j).row t k)) fun j => (D' j).circuit := by
  have ok := (h.work.fine.extPar (fun _ => ℕ) fun p s => s < S p).ok
  have inside : Poly (Q.extPar (fun _ => ℕ) fun p s => s < S p).par fun p => (pair p.1 p.2.1).2 < n p.1 :=
    (pairs.le Ctx.Le.refl.all).snd.nat_lt h.length.weaken
  have short j t (ht : O j t) s k : ∃ l, (∃ t, O j t ∧ (l = [] ∨ ∃ k, (D j).row t k = l)) ∧ enc l = evolve
      (fun s => onCodes (ifInside (n (Q.π j)) (G j) (pair (Q.π j)) s)) (i (Q.π j)) (o (Q.π j))
      (fun k => enc ((D j).row t k)) s k := by
    refine ⟨_, ⟨t, ht, evolve_ifInside (P := fun l => l = [] ∨ ∃ k, (D j).row t k = l) (fun d left right => ?_)
      (fun k => .inr ⟨k, rfl⟩) s k⟩, (congrFun (evolve_onCodes ..) k).symm⟩
    have := keeps j d
    grind
  have stepped := h.work.steps (F := fun j s => onCodes (ifInside (n (Q.π j)) (G j) (pair (Q.π j)) s))
    (fun p s => (pair p s).2 < n p) (fun p s => (pair p s).2 < n p) hS (small_codes h.small) first gap
    (okay := fun j _ d => (∃ l : List (Y j), enc l = d.1) ∧ ∃ l : List (Y j), enc l = d.2) ?_
    lt (fun j t ht s _ => short j t ht s)
    (fun j t ht s _ => ⟨(short j t ht s _).imp fun _ => And.right, (short j t ht s _).imp fun _ => And.right⟩) hp
    fun r => (cost r).trans (Nat.mul_le_mul_left _ (by omega))
  · simpa only [sweep_active (places _) (hf _), evolve_onCodes, seen_onCodes] using stepped
  · let Γ := (Q.extPar (fun _ => ℕ) fun p s => s < S p).all.ext (fun _ => BinaryTree × BinaryTree)
      fun j d => (∃ l : List (Y j.1), enc l = d.1) ∧ ∃ l : List (Y j.1), enc l = d.2
    have lists := (poly_read (Γ := Γ) Poly.var.fst fun p => p.2.2.1).mk (poly_read Poly.var.snd fun p => p.2.2.2)
    have applied := (ok.poly inside).weaken.ite' (hG lists) lists
    exact applied.fst.enc.mk applied.snd.enc

/-- The sorting network: `n poly(β)` comparisons. -/
private theorem network : Worked Q n O x fun j => Network.sweep exchange (pratt (n (Q.π j))) (D j) := by
  obtain ⟨p, hp, comparisons⟩ := h.length.exists_prattCount_le
  have hn := h.length.weaken (α := fun _ => ℕ) (P := fun _ _ => True)
  have sorted := h.sweep (fun _ x p _ => exchange_eq x p) (fun _ d => by grind [inOrder]) .inOrder h.length.prattCount
    (hn.prattAt .var) (hn.lower .var) (hn.between .var) (fun _ _ => lower_eq) (fun _ _ => lower_lt) hp
    fun r => by nlinarith [comparisons r]
  simp only [pratt_eq] at sorted
  exact ⟨h.length, sorted, fun j t ht => by rw [row_sweep]; exact (h.row j t ht).pratt⟩

/-- The comparisons of neighbors. -/
private theorem neighbors : Worked Q n O x fun j => Network.sweep clear (pass 1 (n (Q.π j) - 1)) (D j) := by
  have cleared := h.sweep (i := fun _ => id) (o := fun _ _ => 0) (pair := fun _ s => (s, s + 1)) (fun _ => clear_eq)
    (fun _ d => by grind [dropFirst]) .dropFirst h.length (by poly) .var (.const 0)
    (fun _ _ _ => ⟨rfl, rfl⟩) (fun _ _ _ => by simp only [id]; omega) (.const 1) fun _ => by omega
  simp only [neighbors_eq] at cleared
  exact ⟨h.length, cleared, fun j t ht => by rw [row_sweep]; exact (h.row j t ht).clear _⟩

/-- Each place is visited once. -/
theorem visit {Z : Q.all.ι → Type} [∀ j, Enc (Z j)] {f : ∀ j, ℕ → List (Y j) → List (Z j)}
    (hf : Poly ((Q.extPar (fun _ => ℕ) fun p s => s < n p).all.ext (fun j => List (Y j.1)) fun _ _ => True)
      fun p => f p.1.1 p.1.2.1 p.2.1) (short : ∀ j k l, (f j k l).length ≤ l.length) :
    Worked Q n O x fun j => visit (f j) (n (Q.π j)) (D j) := by
  obtain ⟨_, bound, after⟩ := Small.image (Γ := (Q.extPar (fun _ => ℕ) fun p s => s < n p).all)
    (f := fun p => f p.1 p.2.1) h.small.weaken (hf.le Ctx.Le.refl.all)
  obtain ⟨b, hb, uniform⟩ := bound.of_ext ((Small.nat_le (h.work.fine.ok.poly h.length)).mono fun _ _ => le_of_lt)
  refine ⟨h.length, ?_, fun j t ht => (h.row j t ht).visit (short j)⟩
  simp only [circuit_visit]
  refine (h.work.steps (F := fun j => onFirst (f j)) (i := fun _ => id) (o := fun _ _ => 0) (fun _ _ => true)
    (fun _ _ => false) h.length ((small_codes h.small).or (.of_le hb fun _ _ => id)) .var (.const 0)
    (okay := fun j _ d => ∃ l : List (Y j), enc l = d.1) ?_ (fun _ _ _ => by simp only [id]; omega)
    (fun j t ht s hs k => ?_)
    (fun j t ht s _ => ⟨_, ((evolve_onFirst ..).trans (ite_eq_right (lt_irrefl s))).symm⟩) (.const 1)
    fun _ => by omega).congr fun j t ht => funext fun k => ?_
  · let Γ := (Q.extPar (fun _ => ℕ) fun p s => s < n p).all.ext (fun _ => BinaryTree × BinaryTree)
      fun j d => ∃ l : List (Y j.1), enc l = d.1
    exact (hf.le (Ctx.Le.refl.ext.cut (poly_read (Γ := Γ) Poly.var.fst fun p => p.2.2) fun _ => trivial)).enc.mk
      Poly.var.snd
  · rw [evolve_onFirst]
    split_ifs with visited
    · exact .inr ((after ⟨j, k, visited.trans_le hs⟩ _ ⟨_, ⟨t, ht, .inr ⟨k, rfl⟩⟩, rfl⟩).trans (uniform ..))
    · exact .inl ⟨_, ⟨t, ht, .inr ⟨k, rfl⟩⟩, rfl⟩
  · simp only [evolve_onFirst, Network.visit]
    split_ifs with inside
    exacts [rfl, by rw [(h.row j t ht).beyond k (not_lt.1 inside), enc_nil, enc_nil]]

end Network.Worked

/-- Step 2 of Proposition 27.1 and of Corollary 27.2: after the operations `work`, which replace `x` by `f x`, the
sorted list without repetitions, in as many places. -/
theorem RTrial.sorting [∀ j, Enc.Injective (Y j)] {Z : Q.all.ι → Type} [∀ j, Enc (Z j)]
    {R : ∀ j, Trial (ℕ → List (Z j))} (h : RTrial Q N W n R fun _ => id)
    (row : ∀ j x, (R j).Occurs x → IsRow (n (Q.π j)) x) {work : ∀ j, Work (R j).T (Z j) → Work (R j).T (Y j)}
      (worked : Worked Q n (fun j => ((R j).amp · ≠ 0)) (fun j t k => enc ((R j).out t k)) fun j =>
        work j ⟨.map id, (R j).out⟩)
    (same : ∀ j, (work j ⟨.map id, (R j).out⟩).circuit.mat = (Staged.map id).mat)
    {f : ∀ j, (ℕ → List (Z j)) → ℕ → List (Y j)} (result : ∀ j, (work j ⟨.map id, (R j).out⟩).row = f j ∘ (R j).out) :
    RTrial Q N W n (fun j => listing (n (Q.π j)) (R j) fun D => sorting (n (Q.π j)) (work j D))
      fun j => inRow (n (Q.π j)) := by
  have fits j x : (R j).Occurs x → IsRow (n (Q.π j)) (f j x) := by
    rintro ⟨t, ht, rfl⟩
    simpa only [result, Function.comp_apply] using worked.row j t ht
  have sorted : RWork Q _ _ _ (fun j t k => enc ((Network.sorting (n (Q.π j)) _).row t k)) _ :=
    worked.network.neighbors.network.work
  simp only [row_sorting, result] at sorted
  let R' j := listing (n (Q.π j)) (R j) fun D => Network.sorting (n (Q.π j)) (work j D)
  have beyond j x (occurs : (R j).Occurs x) k (hk : n (Q.π j) ≤ k) :
      enc (x k) = BinaryTree.nil ∧ enc (tidied (n (Q.π j)) (f j x) k) = BinaryTree.nil :=
    ⟨(congrArg enc ((row j x occurs).beyond k hk)).trans enc_nil,
      (congrArg enc ((fits j x occurs).tidied.beyond k hk)).trans enc_nil⟩
  have undone := RTrial.coded.2 ((RTrial.coded.1 h).undone (σ := fun j x k => enc (tidied (n (Q.π j)) (f j x) k)) sorted
    (le := fun _ => by omega) (pos := fun _ => by omega) (hp := .const 3) (few := fun _ => by omega)
    (hb := .const BinaryTree.nil) (blank := fun _ => rfl) (same := fun j => mat_sorting.trans (same j))
      (beyond := beyond)
    (v := fun j => (R' j).kept) (hv := .right .refl)
    (hρ := BitsOf.entry (x := fun j t => (R j).out t) (.left (.part (fun _ => [true, true]) fun _ _ _ => rfl))))
  let C j := (Network.sorting (n (Q.π j)) (work j ⟨.map id, (R j).out⟩)).circuit
  have kept j x (occurs : Trial.Occurs ⟨_, (R j).circuit ⨾ C j ⨾ (C j).adj, (R j).out, (R' j).kept⟩ x) :=
    (fits j x (occurs.imp fun t => And.imp_left
      (mt (congrFun₂ (Staged.mat_seq_undone _ (mat_sorting.trans (same j))) t ()).trans))).inRow_tidied
  refine (map (f := fun j x => (List.range (n (Q.π j))).flatMap (tidied (n (Q.π j)) (f j x)))
    (ρ := fun j => inRow (n (Q.π j))) (undone.reread h.length (.const 1) (fun _ => by omega)
      (undone.small.mono fun j _ ⟨x, occurs, cell⟩ => ⟨x, occurs, kept j x occurs ▸ cell⟩)
      fun j x occurs k => by rw [kept j x occurs])).congr fun j => ?_
  refine congrArg (Trial.mk _ _ · _) ?_
  rw [row_sorting, result]
  rfl

end QL
