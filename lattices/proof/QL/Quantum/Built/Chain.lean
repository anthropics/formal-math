/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.Ops.Calls.Chain
public import QL.Quantum.Built.Party.Control
import QL.Comb.List.Blocks
public import QLStatement.Base.Routines.Chain

/-! # From an algorithm that makes runs to a circuit without measurements (P02 Lemma 19.4) -/

public section

namespace QL

open QL.BinaryTree Hole.Chain Cryptography Process

/-! ## The circuit is computed in polynomial time -/

/-- The wires of the runs are numbered run by run; the scratch wires come last. -/
private def num (j a o ρ : ℕ) : (Fin j × Blk a o) ⊕ Fin ρ ≃ Fin (j * (a + (o + o)) + ρ) :=
  ((((Equiv.refl _).prodCongr (((Equiv.refl _).sumCongr finSumFinEquiv).trans finSumFinEquiv)).trans
    finProdFinEquiv).sumCongr (.refl _)).trans finSumFinEquiv

private theorem inRow_num {j a o ρ : ℕ} : InRow (num j a o ρ) :=
  ⟨⟨_, fun _ => rfl⟩, fun l => ⟨⟨(a + (o + o)) * l, fun _ => Nat.add_comm ..⟩,
    (a + (o + o)) * l + a + o, fun k => (Nat.add_comm ..).trans (by simp [Nat.add_assoc, Nat.add_comm o])⟩⟩

section
variable {Γ : Ctx} {a o j a' o' ρ f : Γ.ι → ℕ} {c : Γ.ι → ℕ → BinaryTree}

/-- The wires `s, .., s + n - 1` of the run `l`. -/
private def row (b s n l : ℕ) : List (UnaryNumber ⊕ UnaryNumber ⊕ UnaryNumber) :=
  (List.range n).map fun k => .inr (.inr ⟨s + k + b * l⟩)

private theorem poly_row {b s n l : Γ.ι → ℕ} (hb : PolyU Γ b) (hs : PolyU Γ s) (hn : PolyU Γ n) (hl : PolyU Γ l) :
    Poly Γ fun i => row (b i) (s i) (n i) (l i) := by poly [Poly.map_range, row]

/-- The input wires and the result wires of the first `n` runs, by their numbers. -/
private def rawIns (a o j a' n : ℕ) : List (UnaryNumber ⊕ UnaryNumber ⊕ UnaryNumber) :=
  (List.range a').map (fun k => .inl ⟨k⟩) ++ (((List.range j).map (row (a + (o + o)) (a + o) o)).take n).flatten

private theorem poly_copy {ι σ : Γ.ι → Type} [∀ i, Enc (ι i)] [∀ i, Enc (σ i)] {ins outs : ∀ i, List (ι i)}
    (hi : Poly Γ ins) (ho : Poly Γ outs) : Poly Γ fun i => (HGate.copy (ins i) (outs i) : List (HGate _ (σ i))) :=
  (hi.list_zip ho).list_map (HGate.poly_ccx (Poly.var.fst.cons .nil) Poly.var.snd)

/-- The gates of `block`, the wires given by their numbers. -/
private def rawBlock (c : BinaryTree) (f : ℕ) (ins spare outs : List (UnaryNumber ⊕ UnaryNumber ⊕ UnaryNumber)) :
    List (HGate (UnaryNumber ⊕ UnaryNumber ⊕ UnaryNumber) UnaryNumber) :=
  [.gate (.xor c f ins spare)] ++ HGate.copy spare outs ++ [.gate (.xor c f ins spare)]

private theorem poly_rawBlock {c : Γ.ι → BinaryTree} {ins spare outs} (hc : Poly Γ c) (hf : PolyU Γ f) (hi : Poly Γ ins)
    (hs : Poly Γ spare) (ho : Poly Γ outs) : Poly Γ fun i => rawBlock (c i) (f i) (ins i) (spare i) (outs i) :=
  ((HGate.poly_gate (ρ := fun _ => UnaryNumber) (.gate_xor hc hf hi hs)).cons .nil).once fun compute =>
    (compute.list_append (poly_copy hs.weaken ho.weaken)).list_append compute

private theorem poly_unit (ha : PolyU Γ a) (ho : PolyU Γ o) (hj : PolyU Γ j) (ha' : PolyU Γ a') (ho' : PolyU Γ o')
    (hρ : PolyU Γ ρ) (hf : PolyU Γ f)
    (hc : Poly (Γ.ext (fun _ => UnaryNumber) fun i l => l.n ≤ j i) fun p => c p.1 p.2.1.n) :
    (Poly Γ fun i => unit (a' i) (o' i) (num (j i) (a i) (o i) (ρ i)) (c i) (f i)) ∧
      PBd Γ fun i => (unit (a' i) (o' i) (num (j i) (a i) (o i) (ρ i)) (c i) (f i)).cost := by
  let b i := a i + (o i + o i)
  have hb : PolyU Γ b := ha.un_add (ho.un_add ho)
  have v : PolyU (Γ.ext (fun _ => UnaryNumber) fun i l => l.n ≤ j i) fun p => p.2.1.n := .var
  have hI : Poly (Γ.ext (fun _ => UnaryNumber) fun i l => l.n ≤ j i) fun p =>
      rawIns (a p.1) (o p.1) (j p.1) (a' p.1) p.2.1.n :=
    (Poly.map_range (f := fun _ k => (.inl ⟨k⟩ : UnaryNumber ⊕ UnaryNumber ⊕ UnaryNumber)) ha'
      Poly.var.inl).weaken.list_append
      (Poly.list_take_un v (Poly.map_range (f := fun i => row (b i) (a i + o i) (o i)) hj
        (poly_row hb.weaken (ha.un_add ho).weaken ho.weaken .var)).weaken).list_flatten
  let G i : List (HGate (UnaryNumber ⊕ UnaryNumber ⊕ UnaryNumber) UnaryNumber) := ((List.range (j i)).map fun l =>
    rawBlock (c i l) (f i) (rawIns (a i) (o i) (j i) (a' i) l) (row (b i) 0 (ρ i) (j i)) (row (b i) 0 (a i) l) ++
      [.call false (row (b i) 0 (a i) l) (row (b i) (a i) (o i) l) ⟨l⟩] ++
      HGate.copy (row (b i) (a i) (o i) l) (row (b i) (a i + o i) (o i) l)).flatten ++
    rawBlock (c i (j i)) (f i) (rawIns (a i) (o i) (j i) (a' i) (j i)) (row (b i) 0 (ρ i) (j i))
      ((List.range (o' i)).map fun k => .inr (.inl ⟨k⟩))
  have hG : Poly Γ G := by
    have c₁ : Poly Γ fun i => c i (j i) :=
      hc.feed (f := fun i (l : UnaryNumber) => c i l.n) .refl hj fun _ => Nat.le_refl _
    have I₁ : Poly Γ fun i => rawIns (a i) (o i) (j i) (a' i) (j i) :=
      hI.feed (f := fun i (l : UnaryNumber) => rawIns (a i) (o i) (j i) (a' i) l.n) .refl hj fun _ => Nat.le_refl _
    have spare := poly_row hb (.const (UnaryNumber.mk 0)) hρ hj
    have v := Poly.var (Γ := Γ) (α := fun _ => UnaryNumber) (P := fun i l => l.n < j i)
    have q := poly_row hb.weaken (.const (UnaryNumber.mk 0)) ha.weaken v
    have r := poly_row hb.weaken ha.weaken ho.weaken v
    have ask := poly_rawBlock (hc.extMono fun _ _ => le_of_lt) hf.weaken
      (hI.extMono fun _ _ => le_of_lt)
        spare.weaken q
    exact (Poly.map_range hj ((ask.list_append ((HGate.poly_call (.const false) q r v (.const false)).cons
      .nil)).list_append
      (poly_copy r (poly_row hb.weaken (ha.un_add ho).weaken ho.weaken v)))).list_flatten.list_append
      (poly_rawBlock c₁ hf I₁ spare
        (Poly.map_range (f := fun _ k => (.inr (.inl ⟨k⟩) : UnaryNumber ⊕ UnaryNumber ⊕ UnaryNumber)) ho'
        Poly.var.inl.inr))
  have copy {ι κ σ τ : Type} (e : ι → κ) (g : σ → τ) (ins outs : List ι) :
      (HGate.copy ins outs).map (HGate.map e g) = HGate.copy (ins.map e) (outs.map e) := by
    simp [HGate.copy, HGate.map, List.zip_map]
  have e i : (unit (a' i) (o' i) (num (j i) (a i) (o i) (ρ i)) (c i) (f i)).gates.on
      (Sum.map (fun k => UnaryNumber.mk k) (Sum.map (fun k => UnaryNumber.mk k) fun k => UnaryNumber.mk k))
        (fun k => UnaryNumber.mk k) = .of (G i) := by
    simp [G, b, HCirc.on, HCirc.of, HGate.map, Gate.map, link, block, rawBlock, copy, ins, wire, scratch, num, rawIns,
      row, ← List.map_coe_finRange_eq_range, List.ofFn_eq_map, List.flatMap_def, Function.comp_def, add_assoc,
      add_left_comm (o i), mul_comm (j i), add_comm (_ * j i)]
  have hw := (hj.un_mul hb).un_add hρ
  exact ⟨(ha'.mk (ho'.mk (hw.mk (hj.mk (hG.hcirc_of.congr fun i => (e i).symm))))).of_enc fun _ => rfl,
    ((((ha'.bd.add ho'.bd).add hw.bd).add hj.bd).add hG.cost_of).of_le fun i => by
      rw [← e, HCirc.cost_on]; rfl⟩

/-- The programs of the gates contain the parameters and the number of the run. -/
private theorem exists_answers (hΓ : (QCtx.of Γ).Ok) {κ : Type} {φ : κ → Γ.ι} {l : κ → ℕ} {x y : κ → List Bool}
    (h : Poly (Γ.pull φ fun k => Γ.inp (φ k) ⫶ ofUnary (l k) ⫶ enc (x k)) y) :
    ∃ (c : Γ.ι → ℕ → BinaryTree) (f : Γ.ι → ℕ),
      Poly (Γ.ext (fun _ => UnaryNumber) fun i l => l.n ≤ j i) (fun p => c p.1 p.2.1.n) ∧
      PolyU Γ f ∧ ∀ k, answer (c (φ k) (l k)) (f (φ k)) (x k) = y k := by
  obtain ⟨c, t, ht, h⟩ := h.1
  obtain ⟨m, hm, le⟩ := hΓ.exists_le_of ht
  have inp : Poly Γ Γ.inp := ⟨.inp, hΓ.inp⟩
  refine ⟨fun i l => .comp (.pair (.quote (Γ.inp i)) (.pair (.quote (enc (UnaryNumber.mk l))) .id)) c,
    fun i => m i + 10, by poly [BinaryTree.comp, BinaryTree.pair, BinaryTree.quote], hm.un_add (.const _), fun k => ?_⟩
  have h := ((Eval.quote.pair (Eval.quote.pair .id)).comp ((h k).mono (le k))).mono (t := m (φ k) + 10)
    (by dsimp only; omega)
  simp only [enc_bits] at h
  exact h.answer_eq.trans (unbits_bits _)

end

/-! ## The text is played on the answers so far -/

section
open P02.Chain
variable {a o o' j ρ : ℕ} {α : Type} {t : Alg runsSig α} {w : Text runsSig α} {u : List (List Bool)}

private theorem before_log (i : ℕ) : before i (w.log u) = w.log (u.take i) := by
  induction w using text_induction generalizing u i with
  | ret => cases i <;> rfl
  | put q k ih => cases u <;> cases i <;> simp [log, P02.Chain.before, ih]
  | record v k ih => cases i <;> simp [log, P02.Chain.before, ih]
  | draw μ k ih => exact ih ..

private theorem control_take {i} (hi : i < u.length) :
    (w.control (runsAns o) (u.take i)).getRight? = (w.called u)[i]?.map Prod.fst := by
  induction w using text_induction generalizing u i with
  | ret => rfl
  | put q k ih =>
    rcases u with _ | ⟨b, u⟩
    · cases hi
    cases i
    exacts [rfl, ih b (Nat.lt_of_succ_lt_succ hi)]
  | record v k ih => exact ih () hi
  | draw μ k ih => exact ih _ hi

private theorem fair_called (hu : ∀ b ∈ u, b.length = o) : ∀ e ∈ w.called u, runsAns o e.1 e.2 :=
  fun _ he => hu _ (called_prefix.subset (List.mem_map_of_mem he))

/-- The output after `j` runs; before that the next input, or zero if the algorithm has ended. Then the bits of the list
of the runs and records so far. -/
noncomputable def Hole.Chain.reply (a o j : ℕ) (w : Text runsSig α) (post : α → Fin o' → Bool) (u : List (List Bool)) :
    List Bool :=
  (if j ≤ u.length then (w.control (runsAns o) u).elim (.ofFn <| post ·) fun _ => []
    else .ofFn fun k : Fin a => ((w.control (runsAns o) u).getRight?.getD []).getD k false) ++
      (enc (w.log u)).prefixCode

/-- What stands on the scratch wires. -/
private theorem written {m} {v : Fin m → Bool} {l} {y : Fin ρ → Bool} (h : .ofFn v ++ l <+: List.ofFn y) :
    first m y = v ∧ l <+: (List.ofFn y).drop m := by
  obtain ⟨rest, all⟩ := h
  refine ⟨funext fun k => by simp [first, ← all, List.getElem?_append_left], rest, ?_⟩
  rw [← all, List.append_assoc, List.drop_left' List.length_ofFn]

variable (H : w.Unrolls (runsAns o) t)
include H

/-- Runs after the end do not change the output. -/
private theorem dist_runs {β : HBox a o} {input : List (List Bool) → Fin a → Bool}
    (h : ∀ u q, u.length < j → (∀ b ∈ u, b.length = o) → w.control (runsAns o) u = .inr q →
      input u = fun k : Fin a => List.getD q k false)
    {d : List (List Bool) → α} (hd : ∀ u ∈ (β.runs input j).support, w.control (runsAns o) u = .inl (d u)) :
    t.Dist (runsLaws β) ((β.runs input j).map d) := by
  refine H.dist (O := fun q => (β.law fun k => q.getD k false).map .ofFn) (fun _ _ h => ?_) fun f G hG => ?_
  · obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 h
    exact List.length_ofFn
  let value u := (w.control (runsAns o) u).elim f fun _ => G u
  have le {u} (hu : (w.control (runsAns o)).Seen u) : value u ≤ G u := by
    have := hG u hu
    cases e : w.control (runsAns o) u <;> simp_all [value]
  have step {u} (lt : u.length < j) (hu : ∀ y ∈ u, y.length = o) :
      ∑' y, β.law (input u) y * value (u ++ [.ofFn y]) ≤ value u := by
    cases e : w.control (runsAns o) u with
    | inl y =>
      simp only [value, e, (control_append e _).1, Sum.elim_inl]
      rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    | inr q =>
      have seen := seen_of_asks (fun _ => hu) e
      have := hG u seen
      simp only [e, Sum.elim_inr, PMF.tsum_map_mul] at this
      rw [h u q lt hu e, show value u = G u by simp [value, e]]
      exact (ENNReal.tsum_le_tsum fun y => mul_le_mul_right (le (seen.snoc e List.length_ofFn)) _).trans this
  have all l (hl : l ≤ j) : ∑' u, β.runs input l u * value u ≤ G [] := by
    induction l with
    | zero => exact (PMF.tsum_pure_mul ..).trans_le (le .nil)
    | succ l ih =>
      refine (PMF.tsum_bind_mul ..).trans_le ((PMF.tsum_mul_mono fun u hu => ?_).trans (ih (by omega)))
      exact (PMF.tsum_map_mul ..).trans_le (step ((HBox.mem_runs hu).1.trans_lt hl) (HBox.mem_runs hu).2)
  refine (PMF.tsum_map_mul ..).trans_le ((PMF.tsum_mul_mono fun u hu => ?_).trans (all j le_rfl))
  simp [value, hd u hu]

variable {post : α → Fin o' → Bool} {work : List (List Bool) → Fin ρ → Bool} (runs : t.total (runsAns o) 1 ≤ j)
  (computes : ∀ u, u.length ≤ j → (∀ b ∈ u, b.length = o) → reply a o j w post u <+: List.ofFn (work u))
include runs computes

/-- After `j` runs the algorithm has ended; the last computation gives the output and all events. -/
private theorem written_last (len : u.length = j) (hu : ∀ b ∈ u, b.length = o) :
    ∃ y, w.control (runsAns o) u = .inl y ∧ first o' (work u) = post y ∧
      (enc (w.log u)).prefixCode <+: (List.ofFn (work u)).drop o' := by
  cases e : w.control (runsAns o) u with
  | inl y => exact ⟨y, rfl, written (by simpa [reply, len, e] using computes u len.le hu)⟩
  | inr q =>
    have := (H.length_le ((seen_of_asks (fun _ => hu) e).snoc e (List.length_replicate (a := false)))).trans runs
    simpa [len] using Nat.cast_le.1 this

private theorem replays {back : _ → α} (sure : t.Sure (runsAns o) fun y => back (post y) = y) :
    Replays t j a o back work := by
  intro u len hu
  obtain ⟨y, ends, last, log⟩ := written_last H runs computes len hu
  have shown : t.Shown (.aloud (runsAns o)) (w.log u) (some y) := by simpa [ends] using H.shown (fair_called hu)
  refine ⟨w.log u, ?_, called_prefix, log, fun i lt => ?_⟩
  · rw [last, sure y (shown.out Display.answers_aloud)]
    exact .mono (D := .aloud _) (fun _ _ _ => Or.imp_right (.imp fun _ call => ⟨call.1, call.2.2⟩))
      (fun _ _ _ => id) shown
  · have now := computes (u.take i) ((List.length_take_le' ..).trans len.le) fun b hb => hu b (List.mem_of_mem_take hb)
    rw [reply, ite_eq_right (by simp [lt]), control_take (len ▸ lt), ← before_log] at now
    cases e : (w.called u)[i]? <;> simpa [e] using written now

private theorem law_runs {β : HBox a o} {μ} (hμ : t.Dist (runsLaws β) μ) :
    (β.runs (first a ∘ work) j).map (first o' ∘ work) = μ.map post := by
  have last u (hu : u ∈ (β.runs (first a ∘ work) j).support) :=
    written_last H runs computes (HBox.mem_runs hu).1 (HBox.mem_runs hu).2
  have : Nonempty α := ⟨μ.support_nonempty.some⟩
  choose! out ends output _ using last
  have law := dist_runs H (fun u q lt hu asks => ?_) ends
  · rw [← law.unique hμ, PMF.map_comp]
    exact PMF.bind_congr_support fun u hu => congrArg PMF.pure (output u hu)
  exact (written (by simpa [reply, lt.not_ge, asks] using computes u lt.le hu)).1

end

private theorem poly_reply {Γ : Ctx} {a o o' j : Γ.ι → ℕ} {α : Γ.ι → Type} [∀ i, Enc (α i)]
    {w : ∀ i, Text runsSig (α i)} {post : ∀ i, α i → Fin (o' i) → Bool} {u : Γ.ι → List (List Bool)} (ha : PolyU Γ a)
    (hj : PolyU Γ j) (len : PolyU Γ fun i => (u i).length) (hp : Poly (Γ.all α) fun p => post p.1 p.2.1)
    (played : Poly Γ fun i => ((w i).log (u i), (w i).control (runsAns (o i)) (u i))) :
    Poly Γ fun i => reply (a i) (o i) (j i) (w i) (post i) (u i) :=
  played.share fun played => ((hj.un_le len).weaken.ite'
    (played.snd.sum_elim (hp.feed (f := post) Ctx.Le.refl.ext.ext .var fun _ => trivial).ofFn_fun .nil)
    (.list_pad ha.weaken (played.snd.sum_getRight?.option_getD .nil) (.const false))).list_append
    played.fst.enc.val_prefixCode

/-- `T` is the circuit of P02 Lemma 19.4 with `j` runs for the algorithms `t x`, whose input is written as `code x` and
whose output is written by `post`. -/
structure HUnit.Reruns [HMode] [Phase] {a' o' : ℕ} (T : HUnit a' o') (a o j : ℕ) {I α : Type} (code : I → Fin a' → Bool)
    (t : I → Alg runsSig α) (post : α → Fin o' → Bool) : Prop where
  wf : T.WF a o
  chain : T.Chain j
  law wf (β : HBox a o) x μ : (t x).total (runsAns o) 1 ≤ j → (t x).Dist (runsLaws β) μ →
    (T.box wf β).law (code x) = μ.map post
  replays : ∃ (ρ w : ℕ) (ν : _ ≃ Fin w) (c : ℕ → BinaryTree) (f : ℕ),
    T = unit (a := a) (o := o) (j := j) (ρ := ρ) _ _ ν c f ∧ InRow ν ∧
    ∀ x (back : _ → α), (t x).total (runsAns o) 1 ≤ j → ((t x).Sure (runsAns o) fun y => back (post y) = y) →
      P02.Chain.Replays (t x) j a o back (work ρ c f (code x))

/-- The circuit of P02 Lemma 19.4 for a family of deterministic algorithms, whose input is read from the bits `code` of
the input register and the coins. -/
theorem Brisk.exists_chainUnit [HMode] [Phase] {Γ : Ctx} {a o j a' o' : Γ.ι → ℕ} {I α : Γ.ι → Type} [∀ i, Enc (I i)]
    [∀ i, Enc (α i)] {t : ∀ p : (Γ.all I).ι, Alg runsSig (α p.1)} {code : ∀ i, I i → Fin (a' i) → Bool}
    {post : ∀ i, α i → Fin (o' i) → Bool} (fast : Brisk (Γ.all I) (fun p => runsAns (o p.1)) t) (hΓ : (QCtx.of Γ).Ok)
    (small : Small Γ I fun _ _ => True) (ha : PolyU Γ a) (ho : PolyU Γ o) (hj : PolyU Γ j) (ha' : PolyU Γ a')
    (ho' : PolyU Γ o') (decode : ∀ {Δ : Ctx} {φ}, Δ.Le Γ φ → ∀ {x : ∀ k, I (φ k)},
      (Poly Δ fun k => code (φ k) (x k)) → Poly Δ x) (hp : Poly (Γ.all α) fun p => post p.1 p.2.1) :
    ∃ T : ∀ i, HUnit (a' i) (o' i), Poly Γ T ∧ (PBd Γ fun i => (T i).cost) ∧
      ∀ i, (T i).Reruns (a i) (o i) (j i) (code i) (fun x => t ⟨i, x, trivial⟩) (post i) := by
  have hQ := hΓ.ext small
  obtain ⟨w, save, unrolls, once⟩ := fast.exists_control (Γ := Γ.all I) (Q := List Bool) (A := List Bool)
    (fun p _ => ⟨List.replicate (o p.1) false, List.length_replicate⟩) hQ.inp hQ.all.unary
  let κ := Σ p : (Γ.all I).ι, {u : List (List Bool) // u.length ≤ j p.1 ∧ ∀ y ∈ u, y.length = o p.1}
  let bits (k : κ) := List.ofFn (code _ k.1.2.1) ++ k.2.1.flatten
  let Δ := Γ.pull (κ := κ) (·.1.1) fun k => Γ.inp k.1.1 ⫶ ofUnary k.2.1.length ⫶ enc (bits k)
  have L : Δ.Le Γ (·.1.1) := Ctx.Le.refl.pull Computes.inp.hd
  have hl : PolyU Δ fun k => k.2.1.length := ⟨Computes.inp.tl.hd, ((hj.bd.add (.const 1)).pull _).of_le fun k =>
    (size_ofUnary _).trans_le (Nat.succ_le_succ k.2.2.1)⟩
  have width (k : κ) : ∀ y ∈ k.2.1, y.length = o k.1.1 := k.2.2.2
  have len (k : κ) : k.2.1.flatten.length = k.2.1.length * o k.1.1 := by
    rw [List.length_flatten, List.map_congr_left (width k)]; simp
  have hb : Poly Δ bits := ⟨Computes.inp.tl.tl,
    ((((ha'.bd.add (hj.bd.mul ho.bd)).mul (.const 2)).add (.const 1)).pull _).of_le fun k =>
      (leafCount_bits_le _).trans (by
      rw [List.length_append, List.length_ofFn, len, mul_comm 2]; gcongr; exact k.2.2.1)⟩
  have hx : Poly Δ fun k => k.1.2.1 :=
    decode L (.of_ofFn' (ha'.le L) ((Poly.list_take_un (ha'.le L) hb).congr fun k => by simp [bits]))
  have hu : Poly Δ fun k => k.2.1 :=
    (Poly.map_range (Γ := Δ) (f := fun (k : κ) m => ((bits k).drop (a' k.1.1 + m * o k.1.1)).take (o k.1.1)) hl
      (Poly.list_take_un (ho.le L).weaken (Poly.list_drop_un ((ha'.le L).weaken.un_add (Poly.un_mul
        (m := fun p : (Δ.ext (fun _ => UnaryNumber) fun k m => m.n < k.2.1.length).ι => p.2.1.n) .var (ho.le L).weaken))
        hb.weaken))).congr fun k => by
      refine (List.map_congr_left fun m _ => ?_).trans (List.chunks_flatten (width k))
      rw [← List.drop_drop, List.drop_left' List.length_ofFn, List.chunk]
  have played : Poly Δ fun k => ((w k.1).log k.2.1, (w k.1).control (runsAns (o k.1.1)) k.2.1) :=
    hu.share fun hu => hx.weaken.share fun hx =>
      once.log (L.ext.ext.cut hx fun _ => trivial) fast.feas unrolls hu.weaken fun p _ => width p.1.1
  have replied : Poly Δ fun k => reply (a k.1.1) (o k.1.1) (j k.1.1) (w k.1) (post k.1.1) k.2.1 :=
    poly_reply (ha.le L) (hj.le L) hl (hp.le L.all) played
  obtain ⟨c, f, hc, hf, e⟩ := exists_answers (j := j) hΓ replied
  obtain ⟨ρ, hρ, room⟩ := hΓ.exists_le_of (.length replied)
  obtain ⟨hT, cost⟩ := poly_unit ha ho hj ha' ho' hρ hf hc
  have computes i x u (len : u.length ≤ j i) (hu : ∀ b ∈ u, b.length = o i) :
      reply (a i) (o i) (j i) (w ⟨i, x, trivial⟩) (post i) u <+: List.ofFn (work (ρ i) (c i) (f i) (code i x) u) := by
    have fits := room ⟨⟨i, x, trivial⟩, u, len, hu⟩
    refine List.prefix_iff_getElem.2 ⟨by simpa, fun k hk => ?_⟩
    rw [List.getElem_ofFn, work, e ⟨⟨i, x, trivial⟩, u, len, hu⟩]
    simp [hk]
  exact ⟨_, hT, cost, fun i => {
    wf := wf_unit
    chain := chain_unit
    law wf β x μ runs hμ := (law_unit ..).trans (law_runs (unrolls ⟨i, x, trivial⟩) runs (computes i x) hμ :)
    replays := ⟨_, _, _, c i, f i, rfl, inRow_num,
      fun x back runs sure => replays (unrolls ⟨i, x, trivial⟩) runs (computes i x) sure⟩ }⟩

end QL
