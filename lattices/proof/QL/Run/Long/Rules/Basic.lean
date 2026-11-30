/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.Run.Long.Stack.Moves.Trees
public import QL.Run.Long.Stack.Errand
import QL.Data.Index.List
public import QL.Text.Alg.Compare.Loops
public import QL.Run.Long.Credit.Queries

/-! # Long data: the basic rules

`Big Γ V M ans t`: one program carries out `t i` on long data. `Lng Γ V T M f`: `f i` is computed in time
`(T i + 1) · poly` and memory `(M i + 1) · poly`. -/

public section

namespace QL

open QL.BinaryTree Alg Tape

/-- ONE program carries out `t i` for all `i`, with polynomially many steps for each event and in memory
`(M i + 1) · poly`; the objects `V i`, the output, and queries and answers of `bigSig` may be long. The text pays for
its output and its long queries, which fit into the memory. -/
@[poly_atom]
structure Big (Γ : Ctx) (V : Γ.ι → List BinaryTree) (M : Γ.ι → ℕ∞) {S : Γ.ι → Interface} [∀ i, InterfaceCode (S i)]
    [∀ i, SigBig (S i)]
    {β : Γ.ι → Type} [∀ i, Enc (β i)] (ans : ∀ i, AllowedAnswers (S i)) (t : ∀ i, Alg (S i) (β i)) : Prop where
  run : InFrame Γ V M (fun _ => tab []) ans (fun i (b : Hid (β i)) => tab [laid (enc b.val).prefixCode])
    fun i => (t i).bind fun b => .pure ⟨b⟩
  pays : Γ.Bdd fun i K => (t i).Pays (ans i) K leafCount
  fitAll : FitAll Γ M β fun i => (t i).Out (ans i)
  asks : Γ.Bdd fun i K => (t i).Asks (ans i) (QueryFits K (M i))

/-- `f i` is computed in time `(T i + 1) · poly` and memory `(M i + 1) · poly` from the long objects `V i` and the short
input. -/
@[expose]
def Lng (Γ : Ctx) (V : Γ.ι → List BinaryTree) (T : Γ.ι → ℕ) (M : Γ.ι → ℕ∞) {β : Γ.ι → Type} [∀ i, Enc (β i)]
    (f : ∀ i, β i) :
    Prop := Big Γ V M (S := fun _ => noInterface) (fun _ => ⊤) fun i => charge (T i) (f i)

variable {Γ : Ctx} {V V' W : Γ.ι → List BinaryTree} {M M' : Γ.ι → ℕ∞} {T : Γ.ι → ℕ} {L : Γ.ι → St}
  {S : Γ.ι → Interface} [∀ i, InterfaceCode (S i)] [∀ i, SigBig (S i)] {α β γ : Γ.ι → Type} [∀ i, Enc (α i)]
  [∀ i, Enc (β i)] [∀ i, Enc (γ i)] {ans : ∀ i, AllowedAnswers (S i)} {t : ∀ i, Alg (S i) (β i)} {P : ∀ i, α i → Prop}
  {R R' : Γ.ι → Prop}

omit [∀ i, Enc (β i)] in
/-- The output of the first algorithm stays hidden. -/
theorem InFrame.bindHid {L' : ∀ i, Hid (β i) → St} {k : ∀ i, β i → Alg (S i) (γ i)} {L'' : ∀ i, γ i → St}
    (h : InFrame Γ V M L ans L' fun i => (t i).bind fun b => .pure ⟨b⟩)
    (hk : InFrame (Γ.hid β fun i => (t i).Out (ans i)) (fun p => V p.1) (fun p => M p.1) (fun p => L' p.1 p.2.1)
      (fun p => ans p.1) (fun p => L'' p.1) fun p => k p.1 p.2.1.val) :
    InFrame Γ V M L ans L'' fun i => (t i).bind (k i) := by
  let Δ := Γ.ext (fun i => Hid (β i)) fun i => ((t i).bind fun b => .pure (Hid.mk b)).Out (ans i)
  have out (p : Δ.ι) : (t p.1).Out (ans p.1) p.2.1.val := by
    obtain ⟨i, _, b, o, rfl⟩ := p
    exact o
  have second := hk.le (Δ := Δ) (Ctx.Le.refl.ext.hide (fun p => p.2.1.val) out)
  refine (h.bind (k := fun i b => k i b.val) second).refine (fun _ c => c) (.const 1)
    (fun _ => .of_le fun _ _ _ _ _ _ _ => le_rfl) (fun _ _ _ => ⟨rfl, rfl⟩) ?_
  rintro i c ⟨b, o, o'⟩
  exact ⟨⟨b⟩, ⟨b, o, rfl⟩, o'⟩

omit [∀ i, Enc (β i)] in
/-- An algorithm whose output stays hidden, then an errand. -/
theorem InFrame.thenHid {L' : ∀ i, Hid (β i) → St} {n : ∀ i, β i → ℕ} {f : ∀ i, β i → γ i}
    {L'' : ∀ i, γ i → St} (h : InFrame Γ V M L ans L' fun i => (t i).bind fun b => .pure ⟨b⟩)
    (h' : Errand (Γ.hid β fun i => (t i).Out (ans i)) (fun p => V p.1) (fun p => M p.1) (fun p => L' p.1 p.2.1)
      (fun p => L'' p.1 (f p.1 p.2.1.val)) (fun p => n p.1 p.2.1.val) fun p => f p.1 p.2.1.val) :
    InFrame Γ V M L ans L'' fun i => (t i).bind fun b => charge (n i b) (f i b) :=
  h.bindHid (h'.work.ends fun _ _ o => by rw [out_charge.1 o])

/-- An algorithm, then a short errand on its output. -/
theorem InFrame.last {L' : ∀ i, β i → St} {f : ∀ i, β i → γ i} {L'' : ∀ i, γ i → St} (h : InFrame Γ V M L ans L' t)
    (h' : Errand (Γ.ext β fun i => (t i).Out (ans i)) (fun p => V p.1) (fun p => M p.1) (fun p => L' p.1 p.2.1)
      (fun p => L'' p.1 (f p.1 p.2.1)) (fun _ => 0) fun p => f p.1 p.2.1) :
    InFrame Γ V M L ans L'' fun i => (t i).bind fun b => .pure (f i b) :=
  (h.andThen (n := fun _ _ => 0) h').refine (fun _ c => c) (.const (1 + 1))
    (fun _ => .bind .refl fun _ _ => .charge_pure one_pos)
    (fun _ _ _ => ⟨rfl, rfl⟩) fun _ _ ⟨b, o, e⟩ => ⟨b, o, out_charge.2 e⟩

namespace Big

section
variable {V : (Γ.ext α P).ι → List BinaryTree} {M : (Γ.ext α P).ι → ℕ∞} {S : (Γ.ext α P).ι → Interface}
  [∀ p, InterfaceCode (S p)] [∀ p, SigBig (S p)] {β : (Γ.ext α P).ι → Type} [∀ p, Enc (β p)]
  {ans : ∀ p, AllowedAnswers (S p)} {t : ∀ p, Alg (S p) (β p)} (h : Big (Γ.ext α P) V M ans t) (small : Small Γ α P)
include h small

/-- One factor serves for all values of a small object. -/
theorem pays_ext : Γ.Bdd fun i K => ∀ a ha, (t ⟨i, a, ha⟩).Pays (ans ⟨i, a, ha⟩) K leafCount :=
  h.pays.of_ext small fun _ _ _ le pays => pays.mono le

@[inherit_doc pays_ext]
theorem asks_ext : Γ.Bdd fun i K => ∀ a ha, (t ⟨i, a, ha⟩).Asks (ans ⟨i, a, ha⟩) (QueryFits K (M ⟨i, a, ha⟩)) :=
  h.asks.of_ext small fun _ _ _ le asks => asks.mono fun _ fits => fits.mono le

end

/-- An errand writes the result. -/
theorem of_errand {f : ∀ i, β i}
    (h : Errand Γ V M (fun _ => tab []) (fun i => tab [laid (enc (f i)).prefixCode]) T fun _ => ())
    (hT : Fit Γ (fun i => T i) fun i => leafCount (f i)) (hM : Fit Γ M fun i => leafCount (f i)) :
    Big Γ V M ans fun i => charge (T i) (f i) := by
  obtain ⟨K, hK, time⟩ := hT.exists_nat
  obtain ⟨K', hK', room⟩ := hM
  refine .mk (h.work.refineHid (fun _ _ => ()) (.const 1) (fun _ => .of_le fun _ _ _ _ _ _ _ => le_rfl) ?_)
    ⟨K, hK, fun i => .charge (time i)⟩ ⟨K', hK', fun i _ o => out_charge.1 o ▸ room i⟩
    ⟨_, .const 0, fun _ _ o => (not_asked_charge o).elim⟩
  rintro i _ ⟨_, o, rfl⟩
  exact ⟨rfl, by rw [out_charge.1 o]⟩

theorem mono (h : Big Γ V M ans t) (hM : FitM Γ M' M) : Big Γ V M' ans t :=
  ⟨h.run.mono hM, h.pays, h.fitAll.map₂ hM (fun _ _ _ fits le b o => (fits b o).trans (scale_scale le))
      fun hK hN => hK.mul (hN.add (.const 1)),
    h.asks.map₂ hM (fun _ _ _ asks le q o => (asks q o).memory le) fun hK hN => hK.mul (hN.add (.const 1))⟩

local_rules [le, weaken, weakenSub, congr, cond] Big

/-! ## The long objects in another order -/

theorem congrV (h : Big Γ V M ans t) (e : ∀ i, V i = V' i) : Big Γ V' M ans t := funext e ▸ h

private theorem poly_pick (ix : List ℕ) : Poly (Γ.frame V) fun p => ix.map (p.2.1.vars.getD · 0) :=
  (Poly.const ix).list_map (f := fun (p : (Γ.frame V).ι) j => p.2.1.vars.getD j 0)
    ((Frame.poly_vars (Γ := Γ.frame V) .var).weaken.list_getD .var (.const 0))

/-- Some of the long objects, in another order. -/
theorem pick (ix : List ℕ) (nodup : ix.Nodup) (h : Big Γ V M ans t)
    (e : ∀ i, List.Forall₂ (fun j v => (V' i)[j]? = some v) ix (V i)) : Big Γ V' M ans t :=
  { h with run := h.run.reframe (fun F => ix.map (F.getD · 0)) (poly_pick ix) fun i _ ok => ok.pick nodup (e i) }

/-- Of the `n` newest long objects of `V'` those with the numbers `ix` are used, in this order; the older ones stay. -/
theorem vars (ix : List ℕ) (n : ℕ) (h : Big Γ V M ans t)
    (e : ∀ i, V i = ix.map ((V' i).getD · nil) ++ (V' i).drop n := by exact fun _ => rfl)
    (le : ∀ i, n ≤ (V' i).length := by exact fun _ => Nat.le_add_left ..)
    (ok : ix.Nodup ∧ ∀ j ∈ ix, j < n := by decide) : Big Γ V' M ans t :=
  { h with
    run := h.run.reframe (fun F => ix.map (F.getD · 0) ++ F.drop n)
      ((poly_pick ix).list_append ((Poly.const n).list_drop (Frame.poly_vars Poly.var)))
      fun i _ holds => e i ▸ holds.pick_first ok.1 ok.2 (le i) }

/-- The newest long object is not used. -/
theorem tail {v : Γ.ι → BinaryTree} (h : Big Γ V M ans t) : Big Γ (fun i => v i :: V i) M ans t := h.vars [] 1

theorem weakenHid (h : Big Γ V M ans t) :
    Big (Γ.hid α P) (fun p => enc p.2.1.val :: V p.1) (fun p => M p.1) (fun p => ans p.1) fun p => t p.1 :=
  h.weaken.tail

/-! ## Long computations inside a frame -/

/-- The result is written on the stack `d`, above a new mark; further variables lie on the stacks `xs`. -/
theorem onto (h : Big Γ (fun i => W i ++ V i) M ans t) (xs : List ℕ) (d : ℕ)
    (holds : ∀ i, List.Forall₂ (fun c v => L i c = seg v) xs (W i)) (low : Shallow Γ M L)
    (apart : Distinct (1 :: d :: xs) := by decide) :
    InFrame Γ V M L ans (fun i (b : Hid (β i)) => (L i).put d (seg (enc b.val))) fun i =>
      (t i).bind fun b => .pure ⟨b⟩ := by
  have ne c (hc : c ∈ xs) : c ≠ d := fun e => (List.nodup_cons.1 apart.1.of_cons).1 (e ▸ hc)
  have marked := (Errand.mark d (apart.2 d (by simp))).within (V := V) low (.const 0)
  refine .first marked ((h.run.inner xs d (fun i => ?_) (low.put d (.const 1)) apart).ends fun _ _ _ => St.put_put)
  exact List.forall₂_iff_zip.2 ⟨(holds i).length_eq, fun m =>
    (St.put_ne (ne _ (List.of_mem_zip m).1)).trans ((List.forall₂_iff_zip.1 (holds i)).2 m)⟩

/-- A short result is handed to the small machine. -/
theorem toShort (h : Big Γ V M ans t) (small : Small Γ β fun i => (t i).Out (ans i)) :
    InFrame Γ V M (fun _ => tab []) ans (fun _ _ => tab []) t := by
  obtain ⟨m, hm, le⟩ := small
  let Δ := Γ.hid β fun i => (t i).Out (ans i)
  have short : PBd Δ fun p => (enc p.2.1.val).size := hm.weaken.of_le fun p => le _ _ p.2.2
  have read : Errand Δ (fun p => V p.1) (fun p => M p.1) (fun p => (tab []).put 2 (seg (enc p.2.1.val)))
      (fun _ => tab []) (fun _ => 0) fun p => p.2.1.val := by
    refine .within ?_ (.putSeg .nil 2 (.of_bd short)) (.const 0)
    exact .of_enc (.ends (.load 2 _ (r := fun _ => []) (fun _ => by simp [Tape.tab]) short) fun _ => by stacks [])
      fun _ => rfl
  have handed : InFrame Γ V M (fun _ => tab []) ans (fun _ _ => tab []) t :=
    ((h.onto (W := fun _ => []) [] 2 (fun _ => .nil) .nil).thenHid (f := fun _ b => b) read).refine
      (fun _ b => b) (.const 1) (fun _ => .tick (φ := fun b => b)) (fun _ _ _ => ⟨rfl, rfl⟩)
      fun _ b o => ⟨b, o, out_charge.2 rfl⟩
  obtain ⟨w, A, hA, run⟩ := handed
  exact ⟨w, A, hA, run.run, m ∘ (·.1), hm.weaken, fun p => le p.1⟩

/-! ## Algorithms -/

/-- Another type with the same encodings, another algorithm that pays for this one and has no further executions. -/
theorem refine {u : ∀ i, Alg (S i) (α i)} (h : Big Γ V M ans u) (φ : ∀ i, β i → α i) {K} (hK : PBd Γ K)
    (r : ∀ i, Alg.Refines (ans i) (K i) (u i) (t i) (φ i))
    (out : ∀ i b, (t i).Out (ans i) b → (u i).Out (ans i) (φ i b) ∧ enc (φ i b) = enc b)
    (asked : ∀ i q, (t i).Asked (ans i) q → (u i).Asked (ans i) q)
    (pays : Γ.Bdd fun i K => (t i).Pays (ans i) K leafCount) : Big Γ V M ans t := by
  refine .mk (h.run.refineHid (fun i b => ⟨φ i b.val⟩) hK (fun i ω _ E x f => r i ω _ E x fun a => f ⟨a⟩) ?_) pays
    (h.fitAll.imp fun i _ fits b o => ?_) (h.asks.imp fun i _ asks q o => asks q (asked i q o))
  · rintro i _ ⟨b, o, rfl⟩
    exact ⟨rfl, by rw [(out i b o).2]⟩
  · simpa only [leafCount, (out i b o).2] using fits _ (out i b o).1

/-- An algorithm on short data. -/
theorem feas (h : Feas Γ ans t) (small : ∀ i, (t i).Asks (ans i) SigBig.Small) : Big Γ V M ans t := by
  obtain ⟨m, hm, le⟩ := h.small
  obtain ⟨a, ha, asks⟩ := h.asks
  refine .mk ((InFrame.feas h small .nil).last ?_)
    ⟨m, hm, fun i => .of_bound (fun q o => by simp [(small i q o).1]) (le i)⟩
    ⟨m, hm, fun i b o => (Nat.cast_le.2 (le i b o)).trans (le_scale ..)⟩
    ⟨a, ha, fun i q o => ⟨asks i q o, by simp [(small i q o).1]⟩⟩
  have written := Errand.write (Γ := Γ.ext β fun i => (t i).Out (ans i)) (L := fun _ => tab []) (N := fun _ => 0) 0
    (v := fun p => enc p.2.1) .var
  exact .within (.of_enc (written.ends fun _ => by stacks []) fun _ => rfl) .nil (.const 0)

/-- The sizes in a sequence of two algorithms. -/
private theorem sequence {k : ∀ i, β i → Alg (S i) (γ i)} (h : Big Γ V M ans t)
    (run : InFrame Γ V M (fun _ => tab []) ans (fun i (c : Hid (γ i)) => tab [laid (enc c.val).prefixCode])
      fun i => ((t i).bind (k i)).bind fun c => .pure ⟨c⟩)
    {v : ∀ i, α i → β i} {W} (hk : Big (Γ.ext α P) W (fun p => M p.1) (fun p => ans p.1) fun p => k p.1 (v p.1 p.2.1))
    (small : Small Γ α P) (all : ∀ i b, (t i).Out (ans i) b → ∃ a, P i a ∧ v i a = b) :
    Big Γ V M ans fun i => (t i).bind (k i) := by
  refine ⟨run, h.pays.map₂ (g := fun _ => (· + ·)) (hk.pays_ext small)
    (fun i _ _ first second => first.bind fun b o => ?_) .add,
    (hk.fitAll.of_ext small).mono fun i c ⟨b, o, o'⟩ => ?_, h.asks.map₂ (g := fun _ => max) (hk.asks_ext small)
      (fun i _ _ first second => (first.mono fun _ fits => fits.mono (le_max_left ..)).bind fun b o => ?_) .max⟩
  all_goals obtain ⟨a, ha, rfl⟩ := all i b o
  exacts [second a ha, ⟨a, ha, o'⟩, (second a ha).mono fun _ fits => fits.mono (le_max_right ..)]

/-- The output of `t` is a long object. -/
theorem bind {k : ∀ i, β i → Alg (S i) (γ i)} (h : Big Γ V M ans t)
    (hk : Big (Γ.hid β fun i => (t i).Out (ans i)) (fun p => enc p.2.1.val :: V p.1) (fun p => M p.1) (fun p => ans p.1)
      fun p => k p.1 p.2.1.val) : Big Γ V M ans fun i => (t i).bind (k i) := by
  obtain ⟨K, hK, pays⟩ := h.pays
  let Δ := Γ.hid β fun i => (t i).Out (ans i)
  have low : Shallow Δ (fun p => M p.1) fun p => (tab []).put 2 (seg (enc p.2.1.val)) :=
    .putSeg .nil 2 h.fitAll.var
  have second := hk.run.inner (W := fun p : Δ.ι => [enc p.2.1.val]) [2] 0 (fun _ => .cons (by simp [Tape.tab]) .nil) low
  let Θ := Δ.hid _ fun p => (k p.1 p.2.1.val).Out (ans p.1)
  have clean : Errand Θ (fun p => V p.1.1) (fun p => M p.1.1)
      (fun p => ((tab []).put 2 (seg (enc p.1.2.1.val))).put 0 (laid (enc p.2.1.val).prefixCode))
      (fun p => tab [laid (enc p.2.1.val).prefixCode]) (fun p => leafCount p.1.2.1.val) fun p => p.2.1 := by
    refine .within ?_ (low.weaken.putLaid 0 hk.fitAll.var) h.fitAll.var.weaken
    exact .of_enc (.ends (.dropSeg 2 (fun p : Θ.ι => enc p.1.2.1.val) (fun _ => by simp [Tape.tab]) .refl)
      fun _ => by stacks []) fun _ => rfl
  have whole := (h.onto (W := fun _ => []) [] 2 (fun _ => .nil) .nil).bindHid
    (k := fun i a => (k i a).bind fun c => charge (leafCount a) (Hid.mk c))
      (L'' := fun _ c => tab [laid (enc c.val).prefixCode])
    (second.thenHid (Γ := Δ) (n := fun p _ => leafCount p.2.1.val) (f := fun _ => Hid.mk) clean)
  exact h.sequence (whole.refineHid (fun _ c => c) ((PBd.const 2).mul (hK.add (.const 2))) fun i =>
    (pays i).refines_cleanup (k := fun a => (k i a).bind fun c => .pure (Hid.mk c))) (v := fun _ => Hid.val) hk .hid
    fun _ b o => ⟨⟨b⟩, o, rfl⟩

/-- The output of `t` is a short object. -/
theorem bindSmall {k : ∀ i, β i → Alg (S i) (γ i)} (h : Big Γ V M ans t) (small : Small Γ β fun i => (t i).Out (ans i))
    (hk : Big (Γ.ext β fun i => (t i).Out (ans i)) (fun p => V p.1) (fun p => M p.1) (fun p => ans p.1)
      fun p => k p.1 p.2.1) : Big Γ V M ans fun i => (t i).bind (k i) := by
  have whole := (h.toShort small).bind (k := fun i a => (k i a).bind fun c => .pure (Hid.mk c))
    (L'' := fun _ c => tab [laid (enc c.val).prefixCode]) hk.run
  exact h.sequence (whole.refineHid (fun _ c => c) (.const 1) fun _ => .of_le fun _ _ _ _ _ _ _ => le_rfl)
    (v := fun _ b => b) hk small fun _ b o => ⟨b, o, rfl⟩

end Big

namespace Lng

variable {f : ∀ i, β i}

theorem big (h : Lng Γ V T M f) : Big Γ V M (S := fun _ => noInterface) (fun _ => ⊤) fun i => charge (T i) (f i) := h

/-- The result is not longer than the time. -/
theorem size (h : Lng Γ V T M f) : Fit Γ (fun i => T i) fun i => leafCount (f i) :=
  have ⟨_, hK, h⟩ := h.big.pays
  .of_nat (hK.mul (.const 2)) fun i => (h i).size_of_charge.trans (by rw [mul_assoc]; gcongr; omega)

/-- The result is not longer than the memory. -/
theorem sizeM (h : Lng Γ V T M f) : Fit Γ M fun i => leafCount (f i) := h.big.fitAll.fit fun _ => out_charge.2 rfl

/-- Better bounds for the length of the result. -/
theorem refit (h : Lng Γ V T M f) (time : Fit Γ (fun i => T i) fun i => leafCount (f i))
    (room : Fit Γ M fun i => leafCount (f i)) : Lng Γ V T M f :=
  have ⟨K, hK, le⟩ := time.exists_nat
  .mk h.big.run ⟨K, hK, fun i => .charge (le i)⟩ (.of_fit room fun _ _ o => out_charge.1 o ▸ le_rfl)
    ⟨_, .const 0, fun _ q => q.elim⟩

/-- The result is not longer than `a`. -/
theorem refit_le {a : ∀ i, α i} (h : Lng Γ V T M f) (ha : Lng Γ V' T M a)
    (le : ∀ i, leafCount (f i) ≤ leafCount (a i)) :
    Lng Γ V T M f := h.refit (ha.size.of_le le) (ha.sizeM.of_le le)

/-- The result is short. -/
theorem refit_short (h : Lng Γ V T M f) (short : PBd Γ fun i => leafCount (f i)) : Lng Γ V T M f :=
  h.refit (.of_bd short) (.of_bd short)

@[inherit_doc Big.vars]
theorem vars (ix : List ℕ) (n : ℕ) (h : Lng Γ V T M f)
    (e : ∀ i, V i = ix.map ((V' i).getD · nil) ++ (V' i).drop n := by exact fun _ => rfl)
    (le : ∀ i, n ≤ (V' i).length := by exact fun _ => Nat.le_add_left ..)
    (ok : ix.Nodup ∧ ∀ j ∈ ix, j < n := by decide) : Lng Γ V' T M f := Big.vars ix n h e le ok

omit [∀ i, Enc (β i)] in
private theorem errand {L' : ∀ i, Hid (β i) → St}
    (h : InFrame Γ V M L (S := fun _ => noInterface) (fun _ => ⊤) L' fun i =>
      (charge (T i) (f i)).bind fun b => .pure ⟨b⟩) :
    Errand Γ V M L (fun i => L' i ⟨f i⟩) T fun _ => () :=
  .of_enc (.of_work (h.refineHid (t := fun i => charge (T i) (Hid.mk (f i))) (fun _ b => b) (.const 1)
    fun _ => .of_le fun _ _ _ _ _ _ _ => le_rfl)) fun _ => rfl

/-- The word of the result is put on the stack `d`. -/
theorem write (h : Lng Γ V T M f) (d : ℕ) (low : Shallow Γ M L) (apart : Distinct [1, d] := by decide) :
    Errand Γ V M L (fun i => (L i).put d (laid (enc (f i)).prefixCode)) T fun _ => () :=
  errand (h.big.run.inner (W := fun _ => []) [] d (fun _ => .nil) low apart)

/-- The same above a new mark. -/
theorem onto (h : Lng Γ V T M f) (d : ℕ) (low : Shallow Γ M L) (apart : Distinct [1, d] := by decide) :
    Errand Γ V M L (fun i => (L i).put d (seg (enc (f i)))) T fun _ => () :=
  errand (h.big.onto (W := fun _ => []) [] d (fun _ => .nil) low apart)

/-- An object that is used several times is computed once. -/
theorem share {a : ∀ i, α i} (ha : Lng Γ V T M a) (hf : Lng Γ (fun i => enc (a i) :: V i) T M f) : Lng Γ V T M f := by
  have low : Shallow Γ M fun i => (tab []).put 2 (seg (enc (a i))) := .putSeg .nil 2 ha.sizeM
  have second := errand (hf.big.run.inner (W := fun i => [enc (a i)]) [2] 0
    (fun _ => .cons (by simp [Tape.tab]) .nil) low)
  have clean : Errand Γ V M (fun i => ((tab []).put 2 (seg (enc (a i)))).put 0 (laid (enc (f i)).prefixCode))
      (fun i => tab [laid (enc (f i)).prefixCode]) T fun _ => () := by
    refine .fit (.within ?_ (low.putLaid 0 hf.sizeM) ha.sizeM) ha.size
    exact .ends (.dropSeg 2 (fun i => enc (a i)) (fun _ => by simp [Tape.tab]) .refl) fun _ => by stacks []
  exact Big.of_errand ((ha.onto 2 .nil).seq (second.seq clean)) hf.size hf.sizeM

end Lng

theorem Big.long {f : ∀ i, β i} (h : Lng Γ V T M f) : Big Γ V M ans fun i => charge (T i) (f i) :=
  .of_errand ((h.write 0 .nil).ends fun _ => by stacks []) h.size h.sizeM

end QL
