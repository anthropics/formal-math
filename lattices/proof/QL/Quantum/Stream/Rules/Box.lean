/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.Stream.Rules.Sem
import QL.Comb.Fun

/-! # A long circuit is a unitary matrix on the finitely many qubits that it touches -/

public section

namespace QL

open Crypto Matrix QL.BinaryTree

namespace Ins

/-- The step uses the local tapes below `T` and the positions below `b`. -/
@[expose] def Below (T b : ℕ) : Ins → Prop
  | gates C => ∀ w ∈ C.wires, w.tape < T ∧ w.pos < b
  | swap _ t => t < T
  | move _ | observe => True

/-- Only the moves are kept. -/
@[expose] def ghost : Ins → Ins
  | move f => move f
  | observe => observe
  | _ => gates []

theorem Below.mono {T b T' b' i} (h : Below T b i) (hT : T ≤ T') (hb : b ≤ b') : Below T' b' i := by
  cases i with
  | gates => exact fun w hw => (h w hw).imp (·.trans_le hT) (·.trans_le hb)
  | swap => exact h.trans_le hT
  | move | observe => trivial

private theorem next_ghost (i : Ins) : i.ghost.next = i.next := by cases i <;> rfl

theorem last_ghost (l : List Ins) (x) : last (l.map ghost) x = last l x := last_map next_ghost

theorem run_ghost [Extra] (l : List Ins) (x ψ) : run (l.map ghost) x ψ = ψ := by
  induction l generalizing x ψ with
  | nil => rfl
  | cons i l ih => cases i <;> exact ih ..

theorem Keeps.ghost [Extra] {e l x} (hl : Keeps e l x) : Keeps e (l.map ghost) x := by
  induction l generalizing x with
  | nil => trivial
  | cons i l ih => exact ⟨by cases i <;> first | exact Circ.wf_nil | exact hl.1, next_ghost i ▸ ih hl.2⟩

theorem adj_ghost (l : List Ins) : adj (l.map ghost) = (adj l).map ghost := by
  simp only [adj, List.map_reverse, List.map_map]
  exact congrArg _ (List.map_congr_left fun i _ => by cases i <;> rfl)

end Ins

namespace Tm

theorem Unf.all_below {τ b v d x u t l n} (h : Unf τ b v d x u t l n) : ∀ i ∈ l, i.Below (u + 2) v := by
  induction h with
  | gates low =>
    simp only [List.forall_mem_singleton]
    exact fun w hw => (low w hw).imp_left (·.trans_le (Nat.le_add_right ..))
  | swap => simp only [List.forall_mem_singleton, Ins.Below]; omega
  | move | observe => simp [Ins.Below]
  | seq _ _ ih ih' => exact List.forall_mem_append.2 ⟨ih, ih'⟩
  | adj _ ih =>
    simp only [Ins.adj, List.forall_mem_map, List.mem_reverse]
    intro i hi
    have := ih i hi
    cases i; exacts [fun w hw => this w (Circ.mem_wires_adj hw), this, this, this]
  | lift _ _ ih =>
    simp only [List.forall_mem_map]
    intro i hi
    have := ih i hi
    cases i with
    | gates C =>
      intro w hw
      rw [Circ.wires_on] at hw
      obtain ⟨w, hw', rfl⟩ := List.mem_map.1 hw
      exact (this w hw').imp_left (by simp only [Wire.tapes]; omega)
    | swap => simp only [Ins.onto, Ins.Below] at *; omega
    | move | observe => trivial
  | call _ _ _ _ ih => exact ih

/-- `f` if `t` gives `nil`, else `g`. -/
private def ifNil (t f g : BinaryTree) : BinaryTree := comp (pair t .id) (cond f g)

private theorem eval_pos {t f g x y s s'} (h : Eval t x nil s) (h' : Eval f x y s') :
    Eval (ifNil t f g) x y (s + s' + 6) :=
  ((h.pair .id).comp (.cond_nil h')).mono (by omega)

private theorem eval_neg {t f g x y a b s s'} (h : Eval t x (a ⫶ b) s) (h' : Eval g x y s') :
    Eval (ifNil t f g) x y (s + s' + 6) := ((h.pair .id).comp (.cond_cons h')).mono (by omega)

/-- On a program and a term, `nil` if the term is a list of gates or an exchange. -/
private def isGates : BinaryTree := comp snd (comp fst snd)

/-- … or else if it is a move or a measurement. -/
private def isMove : BinaryTree := comp isGates snd

/-- … or else if it is a sequence. -/
private def isSeq : BinaryTree := comp isMove snd

/-- … or else if it is an inverse. -/
private def isAdj : BinaryTree := comp isSeq snd

/-- … or else if it is a shift. -/
private def isLift : BinaryTree := comp isAdj snd

/-- What follows the tag of the term. -/
private def body : BinaryTree := comp snd snd

/-- The call of the program on the term that `a` gives. -/
private def again (a : BinaryTree) : BinaryTree := pair (quote (ofUnary 6)) (pair fst a)

/-- The program that replaces the outermost constructor of a term by what has the same moves. -/
def ghostCode : BinaryTree :=
  ifNil isGates (quote (gates []).raw) <| ifNil isMove snd <|
    ifNil isSeq (pair (quote (ofUnary 3)) (pair (again (comp body fst)) (again (comp body snd)))) <|
      ifNil isAdj (pair (comp snd fst) (again body)) <|
        ifNil isLift (again (comp body snd)) (again (comp (pair (comp body fst) body) apply))

private theorem eval_isGates (g k v) : Eval isGates (g ⫶ k ⫶ v) k.tl 5 := .comp .snd (.comp .fst .snd)
private theorem eval_isMove (g k v) : Eval isMove (g ⫶ k ⫶ v) k.tl.tl 7 := .comp (eval_isGates g k v) .snd
private theorem eval_isSeq (g k v) : Eval isSeq (g ⫶ k ⫶ v) k.tl.tl.tl 9 := .comp (eval_isMove g k v) .snd
private theorem eval_isAdj (g k v) : Eval isAdj (g ⫶ k ⫶ v) k.tl.tl.tl.tl 11 := .comp (eval_isSeq g k v) .snd
private theorem eval_isLift (g k v) : Eval isLift (g ⫶ k ⫶ v) k.tl.tl.tl.tl.tl 13 := .comp (eval_isAdj g k v) .snd
private theorem eval_body (g k v) : Eval body (g ⫶ k ⫶ v) v 3 := .comp .snd .snd
private theorem eval_again {a g x y s} (h : Eval a (g ⫶ x) y s) : Eval (again a) (g ⫶ x) (call g y).raw (s + 8) :=
  (Eval.quote.pair (Eval.fst.pair h)).mono (by omega)

private theorem leafCount_call (g x : BinaryTree) : leafCount (Tm.call g x) = 7 + (g.size + x.size) := by
  simp [leafCount, enc, raw]

/-- One run of `ghostCode` on `t` gives `t'`, which is unfolded next. -/
private theorem Unf.call_ghostCode {τ b v D D' X X' u n n' s} {t t' : Tm} {l}
    (e : Eval ghostCode (ghostCode ⫶ t.raw) (enc t') s) (hs : s ≤ τ) (ht' : leafCount t' ≤ b)
    (room : leafCount t' + X ≤ 7 + (ghostCode.size + leafCount t) + X') (h : Unf τ b v D X u t' l n) (hD : D < D')
    (hn : n < n') : Unf τ b v D' X' u (Tm.call ghostCode t.raw) l n' :=
  (Unf.call (e.mono hs) ht' (leafCount_call .. ▸ room) h).mono le_rfl le_rfl le_rfl hD le_rfl le_rfl hn

/-- The moves of a long circuit. -/
theorem Unf.ghost {τ b v d x u t l n} (h : Unf τ b v d x u t l n) (ht : leafCount t ≤ b) :
    Unf (τ + 120) (b + (2 * ghostCode.size + 100)) v (leafCount t + d * b)
      ((ghostCode.size + 8) * leafCount t + (ghostCode.size + 9) * x) u (Tm.call ghostCode t.raw) (l.map Ins.ghost)
      (2 * n) := by
  have size (k : ℕ) (v : BinaryTree) : (ofUnary k ⫶ v).size = k + 1 + v.size := by simp
  have raw (t : Tm) : t.raw.size = leafCount t := rfl
  have skip : leafCount (Tm.gates []) = 2 := rfl
  induction h with
  | gates | swap =>
    exact .call_ghostCode (t' := .gates []) (eval_pos (eval_isGates _ _ _) .quote) (by omega) (by omega) (by omega)
      (.skip (d := 0) (x := 0) (n := 0)) (Nat.lt_add_right _ (size_pos _)) (by omega)
  | move | observe =>
    exact .call_ghostCode (D := 0) (X := 0) (n := 1) (eval_neg (eval_isGates _ _ _) (eval_pos (eval_isMove _ _ _) .snd))
      (by omega)
      (ht.trans le_self_add) (by omega) (by constructor) (Nat.lt_add_right _ (size_pos _)) (by omega)
  | @seq d x _ s t _ _ _ _ _ _ ih ih' =>
    have whole : leafCount (Tm.seq s t) = 3 + 1 + (leafCount s + leafCount t) := size 3 _
    have : leafCount (Tm.seq (.call ghostCode s.raw) (.call ghostCode t.raw)) = 3 + 1 + (leafCount (Tm.call ..) +
      leafCount (Tm.call ..)) := size 3 _
    rw [leafCount_call, leafCount_call, raw, raw] at this
    rw [List.map_append]
    exact .call_ghostCode (t' := .seq (.call ghostCode s.raw) (.call ghostCode t.raw))
      (eval_neg (eval_isGates _ _ _) (eval_neg (eval_isMove _ _ _) (eval_pos (eval_isSeq _ _ _)
        (Eval.quote.pair
          ((eval_again ((eval_body _ _ _).comp .fst)).pair (eval_again ((eval_body _ _ _).comp .snd))))))) (by omega)
            (by omega)
      (by rw [this, whole, mul_add _ (3 + 1)]; omega) (.seq (d := leafCount s + leafCount t + d * b)
        (x := (ghostCode.size + 8) * (leafCount s + leafCount t) + (ghostCode.size + 9) * x)
        ((ih (by omega)).mono le_rfl le_rfl le_rfl (by omega) (by rw [mul_add _ (leafCount s)]; omega) le_rfl le_rfl)
        ((ih' (by omega)).mono le_rfl le_rfl le_rfl (by omega) (by rw [mul_add _ (leafCount s)]; omega) le_rfl le_rfl))
      (by omega) (by omega)
  | @adj d _ _ t _ _ _ ih =>
    have whole : leafCount (Tm.adj t) = 4 + 1 + leafCount t := size 4 _
    have : leafCount (Tm.adj (.call ghostCode t.raw)) = 4 + 1 + leafCount (Tm.call ..) := size 4 _
    rw [leafCount_call, raw] at this
    rw [← Ins.adj_ghost]
    exact .call_ghostCode (t' := .adj (.call ghostCode t.raw))
      (eval_neg (eval_isGates _ _ _)
        (eval_neg (eval_isMove _ _ _) (eval_neg (eval_isSeq _ _ _) (eval_pos (eval_isAdj _ _ _)
        ((Eval.snd.comp .fst).pair (eval_again (eval_body _ _ _))))))) (by omega) (by omega)
      (by rw [this, whole, mul_add _ _ (leafCount t)]; omega) (.adj (ih (by omega))) (by omega) (by omega)
  | @lift d _ _ k o t l _ _ _ ih =>
    have whole : leafCount (Tm.lift (⟨k⟩, o) t) = 5 + 1 + (leafCount (UnaryNumber.mk k, o) + leafCount t) := size 5 _
    rw [show (l.map (Ins.lift k o)).map Ins.ghost = l.map Ins.ghost by
      simp only [List.map_map]; exact List.map_congr_left fun i _ => by cases i <;> rfl]
    exact .call_ghostCode (t' := .call ghostCode t.raw)
      (eval_neg (eval_isGates _ _ _) (eval_neg (eval_isMove _ _ _) (eval_neg (eval_isSeq _ _ _)
        (eval_neg (eval_isAdj _ _ _) (eval_pos (eval_isLift _ _ _) (eval_again ((eval_body _ _ _).comp .snd)))))))
      (by omega) (by rw [leafCount_call, raw]; omega)
      (by rw [leafCount_call, raw, whole, mul_add _ (5 + 1), mul_add _ _ (leafCount t)]; omega)
      ((ih (by omega)).mono le_rfl le_rfl le_rfl le_rfl le_rfl le_self_add le_rfl) (by omega) (by omega)
  | @call d _ _ _ c x t _ _ ev s room _ ih =>
    have := leafCount_call c x
    have grown := Nat.mul_le_mul_left (ghostCode.size + 9) room
    exact .call_ghostCode (t' := .call ghostCode t.raw)
      (eval_neg (eval_isGates _ _ _)
        (eval_neg (eval_isMove _ _ _) (eval_neg (eval_isSeq _ _ _) (eval_neg (eval_isAdj _ _ _)
        (eval_neg (eval_isLift _ _ _)
          (eval_again ((((eval_body _ _ _).comp .fst).pair (eval_body _ _ _)).comp (.apply ev)))))))) (by omega)
      (by rw [leafCount_call, raw]; omega) (by rw [leafCount_call, raw]; simp only [mul_add, add_mul] at grown ⊢; omega)
      (ih s) (by rw [Nat.add_mul]; omega) (by omega)

end Tm

variable {ι : Type} {site : ι → Cell} {b : ℕ}

/-- The first `b` positions of the cells `site c`. -/
@[expose] def boxSite (site : ι → Cell) (b : ℕ) : ι × Fin b → Site := Prod.map site Fin.val

theorem boxSite_injective (inj : site.Injective) : (boxSite site b).Injective := inj.prodMap Fin.val_injective

namespace Op

variable (site b) in
/-- The operation is well formed and keeps to the box. -/
@[expose] def InBox [Extra] : Op → Prop
  | gates C => C.WF ∧ ∀ w ∈ C.wires, w ∈ Set.range (boxSite site b)
  | swap c c' => c ∈ Set.range site ∧ c' ∈ Set.range site
  | observe _ => True

theorem _root_.QL.Ins.Keeps.inBox [Extra] {T E G : ℕ} (hT : ∀ t < T, (Zone.loc, t) ∈ Set.range site)
    (hE : ∀ c < E, (Zone.work, c) ∈ Set.range site) (hG : ∀ c < G, (Zone.trash, c) ∈ Set.range site) {l x}
    (hl : Ins.Keeps E l x) (lo : ∀ i ∈ l, i.Below T b) (hx : x + l.length ≤ G) : ∀ o ∈ Ins.trace l x,
        o.InBox site b := by
  induction l generalizing x with
  | nil => nofun
  | cons i l ih =>
    obtain ⟨low, later⟩ := List.forall_mem_cons.1 lo
    have up : i.next x ≤ x + 1 := by rcases i with _ | _ | ⟨_ | _⟩ | _ <;> simp [Ins.next]; omega
    rw [List.length_cons] at hx
    refine List.forall_mem_cons.2 ⟨?_, ih hl.2 later (by omega)⟩
    rcases i with C | ⟨_ | c, t⟩ | _ | _
    · refine ⟨Circ.WF.on hl.1 Wire.loc_injective, fun _ hw => ?_⟩
      obtain ⟨w, used, rfl⟩ := List.mem_map.1 (Circ.wires_on _ ▸ hw)
      obtain ⟨c, hc⟩ := hT _ (low w used).1
      exact ⟨(c, ⟨_, (low w used).2⟩), Prod.ext hc rfl⟩
    exacts [⟨hT t low, hG x (by omega)⟩, ⟨hT t low, hE c (hl.1 c rfl)⟩, ⟨Circ.wf_nil, nofun⟩, trivial]

theorem InBox.run_adj_run [Extra] {q : List Op} (h : ∀ o ∈ q, o.InBox site b) (ψ) :
    ops.run (ops.adj q) (ops.run q ψ) = ψ := by
  refine Acts.run_adj_run _ (fun o ho ψ => ?_) ψ
  obtain C | _ | _ := o
  exacts [(h _ ho).1.act_adj_act ψ, funext fun y => congrArg ψ (funext fun s => by simp [Prod.map]), rfl]

variable [Fintype ι] [DecidableEq ι]

variable (site b) in
/-- The operations act on the box as the matrix `M`. -/
@[expose] def OnBox [Extra] (q : List Op) (M : Matrix (ι × Fin b → Bool) (ι × Fin b → Bool) ℂ) : Prop :=
  ∀ u, ops.run q (Amp.ket (Function.extend (boxSite site b) u fun _ => false)) =
    ∑ v, M v u • Amp.ket (Function.extend (boxSite site b) v fun _ => false)

private theorem InBox.exists_onBox [Extra] (inj : site.Injective) {o : Op} (h : o.InBox site b) :
    ∃ M, Ket.IsUnitary M ∧ OnBox site b [o] M := by
  have box := boxSite_injective (b := b) inj
  rcases o with C | ⟨c, c'⟩ | _
  · obtain ⟨D, rfl⟩ := Circ.exists_on h.2
    have wf : D.WF := .of_on h.1
    exact ⟨_, wf.isUnitary, fun u => wf.act_on_ket box _ _⟩
  · obtain ⟨⟨a, rfl⟩, c, rfl⟩ := h
    refine ⟨funMatrix (· ∘ Prod.map (Equiv.swap a c) id), funMatrix_isometry fun u v e => funext fun k => ?_,
      fun u => (act_swap_ket (defers := False) (watch := true) ..).trans ?_⟩
    · simpa [Prod.map] using congrFun e (Prod.map (Equiv.swap a c) id k)
    simp only [funMatrix_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    refine congrArg _ (.symm (box.extend_eq (fun ⟨d, k⟩ => ?_) fun ⟨w, k⟩ off => ?_))
    · exact (congrArg (fun z => Function.extend _ u _ (z, k.1)) (inj.swap_apply a c d)).trans
        (box.extend_apply u _ (Equiv.swap a c d, k))
    · refine Function.extend_apply' u (fun _ => false) _ ?_
      rintro ⟨⟨d, j⟩, e⟩
      obtain ⟨cell, rfl⟩ := Prod.mk.inj e
      exact off (Equiv.swap a c d, j) (Prod.ext ((inj.swap_apply a c d).symm.trans
          (by simp [show site d = _ from cell]))
        rfl)
  · exact ⟨1, .one, fun u => by simp [one_apply]; rfl⟩

theorem exists_onBox [Extra] (inj : site.Injective) {q : List Op} (h : ∀ o ∈ q, o.InBox site b) :
    ∃ M, Ket.IsUnitary M ∧ OnBox site b q M := by
  induction q with
  | nil => exact ⟨1, .one, fun u => by simp [one_apply]⟩
  | cons o q ih =>
    obtain ⟨now, later⟩ := List.forall_mem_cons.1 h
    obtain ⟨M, un, hM⟩ := now.exists_onBox inj
    obtain ⟨M', un', hM'⟩ := ih later
    refine ⟨M' * M, un'.mul un, fun u => ?_⟩
    rw [show o :: q = [o] ++ q from rfl, Acts.run_append, hM]
    simp only [map_sum, map_smul, hM' _, mul_apply, Finset.smul_sum, Finset.sum_smul, smul_smul, mul_comm (M _ _)]
    exact Finset.sum_comm

end Op

end QL
