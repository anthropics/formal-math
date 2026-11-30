/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Run.Short.Sim.World
public import QL.Text.Alg.Semantics.Event
public import QL.Prob.Coupling.Functional

/-! # A program of the tree machine carries out an algorithm, with stacks

The program is given the program `κ` that answers its calls. -/

public section

open scoped ENNReal

namespace QL

open QL.BinaryTree Alg

/-- The encoding determines the query. -/
class InterfaceCode.Inj (S : Interface) [InterfaceCode S] : Prop where
  inj : Function.Injective (InterfaceCode.q (S := S))

instance : InterfaceCode.Inj noInterface := ⟨nofun⟩

instance {S S' : Interface} [InterfaceCode S] [InterfaceCode S'] [InterfaceCode.Inj S] [InterfaceCode.Inj S'] :
    InterfaceCode.Inj (S ⊞ S') := ⟨by
  rintro (q | q) (q' | q') e
  exacts [congrArg Sum.inl (@InterfaceCode.Inj.inj S _ _ q q' (BinaryTree.cons.inj e).2),
    (nomatch (BinaryTree.cons.inj e).1), (nomatch (BinaryTree.cons.inj e).1),
    congrArg Sum.inr (@InterfaceCode.Inj.inj S' _ _ q q' (BinaryTree.cons.inj e).2)]⟩

/-- The program `c`, with a computation `z` of its input before it. -/
@[expose] def BinaryTree.before (z c : BinaryTree) : BinaryTree := comp (.pair fst (comp snd z)) c

/-- The program `c`, with a computation `w` on its input and its output after it. -/
@[expose] def BinaryTree.andThen (c w : BinaryTree) : BinaryTree :=
  comp (.pair .id c) (comp (.pair (comp fst snd) snd) w)

/-- The program `c`, then the program `d` on the input and the output of `c`. -/
@[expose] def BinaryTree.seq (c d : BinaryTree) : BinaryTree :=
  comp (.pair .id c) (comp (.pair (comp fst fst) (.pair (comp fst snd) snd)) d)

/-- `q ↦ d (κ ⫶ x ⫶ q)` -/
@[expose] def BinaryTree.call (κ x d : BinaryTree) : BinaryTree := comp (pair (quote κ) (pair (quote x) id)) d

theorem BinaryTree.steps_call (κ x d q k) : Steps 10 q (call κ x d ⫶ k) (κ ⫶ x ⫶ q) (d ⫶ k) :=
  (Eval.quote.pair (Eval.quote.pair .id)).andThen d k

open Tape

/-- The parts of queries and answers that are passed on the stack `0`. -/
class SigBig (S : Interface) where
  q : S.Query → List Sym
  a : ∀ q, S.Answer q → List Sym

/-- Nothing is passed on the stack. -/
@[instance_reducible] instance (priority := low) SigBig.none (S : Interface) : SigBig S := ⟨fun _ => [], fun _ _ => []⟩

@[instance_reducible] instance {S S' : Interface} [SigBig S] [SigBig S'] : SigBig (S ⊞ S') :=
  ⟨Sum.elim SigBig.q SigBig.q, fun | .inl q => SigBig.a q | .inr q => SigBig.a q⟩

/-- Nothing is passed on the stack in the call `q`. -/
@[expose] def SigBig.Small {S : Interface} [SigBig S] (q : S.Query) : Prop := SigBig.q q = [] ∧ ∀ a, SigBig.a q a = []

/-- The calls of the first kind. -/
@[expose, instance_reducible] def SigBig.left {S S' : Interface} (B : SigBig (S ⊞ S')) : SigBig S :=
  ⟨fun q => B.q (.inl q), fun q => B.a (.inl q)⟩

/-- The calls of the second kind. -/
@[expose, instance_reducible] def SigBig.right {S S' : Interface} (B : SigBig (S ⊞ S')) : SigBig S' :=
  ⟨fun q => B.q (.inr q), fun q => B.a (.inr q)⟩

namespace Tape

/-- The program `κ` answers the calls as the oracles of `E` do, if it has the room `ρ` and the stacks are not higher
than `H`. -/
@[expose] def Answers [Space] {S : Interface} [InterfaceCode S] [SigBig S] {ω : Type} (W : World ω) (κ : BinaryTree)
    (E : FnT S ω) (ρ : ℕ) (H : ℕ∞) : Prop :=
  ∀ q n k (σ : St) μ, W.Room (InterfaceCode.q q) (κ ⫶ k) ρ → (σ.put 0 (SigBig.q q)).Le H →
    W.T n (InterfaceCode.q q) (κ ⫶ k) (σ.put 0 (SigBig.q q)) μ ≤
      E q (fun a μ' => W.T n (enc a) k (σ.put 0 (SigBig.a q a)) μ') μ

/-- Started on `x` with the stacks `σ`, the program `c` carries out `t` with at most `K` steps at the start and `L` for
each event, in `16 Z` cells, on the first `w` stacks, which do not grow beyond `H`; when `t` returns `a` the stacks hold
`st a`. -/
@[expose] def SimA [Space] {S : Interface} [InterfaceCode S] [SigBig S] {α : Type} [Enc α] (ans : AllowedAnswers S)
    (c x : BinaryTree) (σ : St) (w : ℕ) (H : ℕ∞) (st : α → St) (t : Alg S α) (K L Z : ℕ) : Prop :=
  ∀ (ω : Type) (W : World ω) κ E ρ, E.Good ans → w ≤ W.width → H ≤ W.height → Answers W κ E ρ H → ∀ n k μ,
    W.Room (κ ⫶ x) (c ⫶ k) (16 * Z + ρ) →
    W.T n (κ ⫶ x) (c ⫶ k) σ μ ≤ K * W.τ + wp[W] t (E.price (L * W.τ)) (L * W.τ)
        (fun a μ' => W.T n (enc a) k (st a) μ') μ

/-- One bound for the steps at the start and for each event. -/
abbrev SimB [Space] {S : Interface} [InterfaceCode S] [SigBig S] {α : Type} [Enc α] (ans : AllowedAnswers S)
    (c x : BinaryTree) (σ : St) (w : ℕ) (H : ℕ∞) (st : α → St) (t : Alg S α) (K Z : ℕ) : Prop :=
  SimA ans c x σ w H st t K K Z

variable {space : Space} {S S' : Interface} [InterfaceCode S] {_ : SigBig S} [InterfaceCode S'] {_ : SigBig S'}
  {α β : Type} [Enc α] [Enc β] {ans ans₁ : AllowedAnswers S} {ans' : AllowedAnswers S'} {c c' d x x' : BinaryTree}
  {σ : St} {w w' K K' L L' Z Z' m s z : ℕ} {H H' : ℕ∞} {st : α → St} {t : Alg S α}

theorem Answers.mono {ω} {W : World ω} {κ} {E : FnT S ω} {ρ} (h : Answers W κ E ρ H') (le : H ≤ H') :
    Answers W κ E ρ H :=
  fun q n k σ μ r e => h q n k σ μ r (e.mono le)

namespace SimA

theorem le (h : SimA ans c x σ w H st t K L Z) (hL : L ≤ L') {ω} {W : World ω} {κ E ρ} (hE : Fn.Good E ans)
    (hw : w ≤ W.width) (hH : H ≤ W.height) (hκ : Answers W κ E ρ H) (n k μ)
    (r : W.Room (κ ⫶ x) (c ⫶ k) (16 * Z + ρ)) :
    W.T n (κ ⫶ x) (c ⫶ k) σ μ ≤
      K * W.τ + wp[W] t (E.price (L' * W.τ)) (L' * W.τ) (fun a μ' => W.T n (enc a) k (st a) μ') μ :=
  (h _ W κ E ρ hE hw hH hκ n k μ r).trans (add_le_add_right (wp_price_mono hE (by gcongr) μ) _)

theorem mono (h : SimA ans c x σ w H st t K L Z) (hK : K ≤ K') (hL : L ≤ L') (hZ : Z ≤ Z') :
    SimA ans c x σ w H st t K' L' Z' :=
  fun _ W _ _ _ hE hw hH hκ n k μ r => (h.le hL hE hw hH hκ n k μ (r.mono (by omega))).trans (by gcongr)

theorem wide (h : SimA ans c x σ w H st t K L Z) (hw : w ≤ w') (hH : H ≤ H') : SimA ans c x σ w' H' st t K L Z :=
  fun _ W κ E ρ hE ew eH hκ => h _ W κ E ρ hE (hw.trans ew) (hH.trans eH) (hκ.mono hH)

theorem anti (h : SimA ans c x σ w H st t K L Z) (e : ∀ q a, ans₁ q a → ans q a) : SimA ans₁ c x σ w H st t K L Z :=
  fun _ W κ E ρ hE => h _ W κ E ρ (hE.mono e)

/-- Other answers, which are among the old ones for the calls that are made. -/
theorem anti_asked (h : SimA ans c x σ w H st t K L Z) (e : ∀ q, t.Asked ans₁ q → ∀ a, ans₁ q a → ans q a) :
    SimA ans₁ c x σ w H st t K L Z := fun _ W κ E ρ hE hw hH hκ n k μ r => by
  refine (h _ W κ (E.restrict (t.Asked ans₁)) ρ ⟨fun q f g c le => ?_⟩ hw hH (fun q n k σ μ r le => ?_) n k μ r).trans
    (add_le_add_right (wp_mono_fn (hE.price _) le_rfl (fun q o f => Payoff.add_le_add_right (iInf_le _ o) _) μ) _)
  · by_cases o : t.Asked ans₁ q
    · simpa only [Fn.restrict, iInf_pos o] using hE.le q f g c fun a ha => le a (e q o a ha)
    · simp [Fn.restrict, o, Payoff.add_top]
  · rw [Fn.restrict, iInf_apply]
    exact le_iInf fun _ => hκ q n k σ μ r le

theorem congr {st' : α → St} (h : SimA ans c x σ w H st t K L Z) (e : ∀ a, t.Out ans a → st a = st' a) :
    SimA ans c x σ w H st' t K L Z := fun _ W κ E ρ hE hw hH hκ n k μ r =>
  (h _ W κ E ρ hE hw hH hκ n k μ r).trans (add_le_add_right (wp_mono (hE.price _) (fun a o μ => by rw [e a o]) μ) _)

theorem pre (h : SimA ans c' x' σ w H st t K L Z) (p : ∀ κ k, Steps s (κ ⫶ x) (c ⫶ k) (κ ⫶ x') (c' ⫶ k)) :
    SimA ans c x σ w H st t (s + K) L (s + Z) := fun _ W κ E ρ hE hw hH hκ n k μ r => by
  have rest := h _ W κ E ρ hE hw hH hκ n k μ (r.steps (p κ k) (by omega))
  grw [W.steps (p κ k) r (by omega) n, rest, ← add_assoc, ← add_mul, Nat.cast_add]

theorem via (e : Eval d x x' s) (h : SimA ans c x' σ w H st t K L Z) :
    SimA ans (d.before c) x σ w H st t (s + 7 + K) L (s + 7 + Z) :=
  h.pre fun _ _ => .tag ((Eval.pair .fst (.comp .snd e) _).mono (by omega))

theorem pure {a : α} (e : Eval c x (enc a) s) : SimA ans (comp snd c) x (st a) w H st (.pure a) (s + 2) L (s + 2) :=
  fun _ W _ _ _ _ _ _ _ n k μ r => W.steps ((Eval.comp .snd e k).mono (by omega)) r (by omega) n _ μ

theorem note {v : BinaryTree} (e : Eval c x (enc v.prefixCode) s) :
    SimA ans (comp (comp snd c) noteC) x σ w H (fun _ : Unit => σ)
    (.note v) (s + 3 + noteCost v) L (s + 3 + noteCost v) := by
  intro _ W κ _ _ _ _ _ _ n k μ r
  have p : Steps (s + 3) (κ ⫶ x) (comp (comp snd c) noteC ⫶ k) (enc v.prefixCode) (noteC ⫶ k) :=
    ((Eval.comp .snd e).andThen _ k).mono (by omega)
  have r' := r.steps p (n := noteCost v) (by omega)
  cases n with
  | zero => simp [W.zero]
  | succ n =>
    have later := W.marking.le v _ _ 0 fun μ => (W.mono n nil k σ μ).trans (zero_add _).ge
    grw [W.steps p r (by omega), W.note n v k σ μ (by exact_mod_cast r'.1) r'.2.1, later μ]
    exact le_of_eq (by push_cast; rw [← add_assoc, ← add_mul, Payoff.add_apply, zero_add]; rfl)

theorem push {j : ℕ} {y : Sym} (e : Eval c x (enc (j, y)) s) (lt : j < w) (room : ((σ j).length : ℕ∞) < H) :
    SimA ans (comp (comp snd c) pushC) x σ w H (fun _ : Unit => σ.put j [y]) (.pure ()) (s + 4) L (s + 4) := by
  intro _ W κ _ _ _ hw hH _ n k μ r
  have p : Steps (s + 3) (κ ⫶ x) (comp (comp snd c) pushC ⫶ k) (enc (j, y)) (pushC ⫶ k) :=
    ((Eval.comp .snd e).andThen _ k).mono (by omega)
  cases n with
  | zero => simp [W.zero]
  | succ n =>
    grw [W.steps p r (by omega), W.push n j y k σ μ (lt.trans_le hw) (room.trans_le hH)
        (r.steps p (n := 0) (by omega)).fits,
      W.mono n]
    exact le_of_eq (by push_cast; rw [← add_assoc, ← add_one_mul, add_assoc (s : ℝ≥0∞)]; norm_num; rfl)

theorem pop {j : ℕ} (e : Eval c x (enc j) s) (lt : j < w) :
    SimA ans (comp (comp snd c) popC) x σ w H (fun _ : Sym => σ.pop j) (.pure (σ.top j)) (s + 4) L (s + 4) := by
  intro _ W κ _ _ _ hw hH _ n k μ r
  have p : Steps (s + 3) (κ ⫶ x) (comp (comp snd c) popC ⫶ k) (enc j) (popC ⫶ k) :=
    ((Eval.comp .snd e).andThen _ k).mono (by omega)
  cases n with
  | zero => simp [W.zero]
  | succ n =>
    grw [W.steps p r (by omega), W.pop n j k σ μ (lt.trans_le hw) (r.steps p (n := 0) (by omega)).fits, W.mono n]
    exact le_of_eq (by push_cast; rw [← add_assoc, ← add_one_mul, add_assoc (s : ℝ≥0∞)]; norm_num)

theorem ask {q : S.Query} (e : Eval c x (InterfaceCode.q q) s) (le : (σ.put 0 (SigBig.q q)).Le H) :
    SimA ans (comp (pair fst (comp snd c)) apply) x (σ.put 0 (SigBig.q q)) w H (fun a => σ.put 0 (SigBig.a q a))
      (.ask q) (s + 8) L (s + 8) := fun _ W κ E _ _ _ _ hκ n k μ r =>
  have p : Steps (s + 8) (κ ⫶ x) (comp (pair fst (comp snd c)) apply ⫶ k) (InterfaceCode.q q) (κ ⫶ k) :=
    .tag (((Eval.pair .fst (.comp .snd e) _).trans (.tag (.refl (n := 0)))).mono (by omega))
  (W.steps p r (by omega) n _ μ).trans (add_le_add_right ((hκ q n k σ μ (r.steps p (by omega)) le).trans le_add_self) _)

/-- The input is kept beside the output, which has at most `z` cells of its own. -/
theorem keep (h : SimA ans c x σ w H st t K L Z) (hz : t.Sure ans fun a => Fresh x (enc a) z) {ω}
    {W : World ω} {κ E ρ} (hE : Fn.Good E ans) (hw : w ≤ W.width) (hH : H ≤ W.height) (hκ : Answers W κ E ρ H)
    {n k g} {u : ℕ}
    (r : W.Room (κ ⫶ x) (comp (pair id c) d ⫶ k) (16 * Z + ρ + z + u + 76))
    (hg : ∀ a, t.Out ans a → W.Room ((κ ⫶ x) ⫶ enc a) (d ⫶ k) (ρ + u) →
      ∀ μ, W.T n ((κ ⫶ x) ⫶ enc a) (d ⫶ k) (st a) μ ≤ m * W.τ + g a μ) (μ) :
    W.T n (κ ⫶ x) (comp (pair id c) d ⫶ k) σ μ ≤ (K + m + 5 : ℕ) * W.τ + wp[W] t (E.price (L * W.τ)) (L * W.τ) g μ := by
  have p : Steps 4 (κ ⫶ x) (comp (pair id c) d ⫶ k) (κ ⫶ x) (c ⫶ (ofUnary 6 ⫶ κ ⫶ x) ⫶ d ⫶ k) :=
    .tag (.tag (.tag (.tag .refl)))
  have r' := r.steps p (n := 16 * Z + ρ + z + u + 16) (by omega)
  have back a (o : t.Out ans a) μ :
      W.T n (enc a) ((ofUnary 6 ⫶ κ ⫶ x) ⫶ d ⫶ k) (st a) μ ≤ (1 : ℕ) * W.τ + m * W.τ + g a μ := by
    have r₁ := r'.fresh ((hz a o).imp fun e => (e.up (mem_left (mem_right (by simp)))).ret) (n := ρ + u + 15) (by omega)
    have q : Steps 1 (enc a) ((ofUnary 6 ⫶ κ ⫶ x) ⫶ d ⫶ k) ((κ ⫶ x) ⫶ enc a) (d ⫶ k) := .tag .refl
    grw [W.steps q r₁ (by omega) n, hg a o (r₁.steps q (by omega)) μ, add_assoc]
  grw [W.steps p r (by omega) n, h _ W κ E ρ hE hw hH hκ n _ μ (r'.mono (by omega)), wp_le_add_apply (hE.price _) back]
  exact le_of_eq (by push_cast; ring)

/-- A computation on the input and the output. -/
theorem map {f : α → β} {st' : β → St} (h : SimA ans c x σ w H st t K L Z)
    (hz : t.Sure ans fun a => Fresh x (enc a) z)
    (hd : ∀ a, t.Out ans a → Eval d (x ⫶ enc a) (enc (f a)) s ∧ st a = st' (f a)) :
    SimA ans (c.andThen d) x σ w H st' (t.bind fun a => .pure (f a)) (K + s + 20) L (Z + s + z + 20) := by
  intro _ W κ E ρ hE hw hH hκ n k μ r
  refine (h.keep (m := s + 15) (u := 14 * (s + 15)) hz hE hw hH hκ (r.mono (by omega))
    (fun a o r μ => ?_) μ).trans (add_le_add (mul_le_mul_left (Nat.cast_le.2 (by omega)) _) le_rfl)
  exact (hd a o).2 ▸ W.steps ((((Eval.pair (.comp .fst .snd) .snd).comp (hd a o).1) k).mono (by omega)) r (by omega) ..

theorem bind {k : α → Alg S β} {st' : β → St} (h : SimA ans c x σ w H st t K L Z)
    (hz : t.Sure ans fun a => Fresh x (enc a) z)
    (h' : ∀ a, t.Out ans a → SimA ans d (x ⫶ enc a) (st a) w H st' (k a) K' L Z') :
    SimA ans (c.seq d) x σ w H st' (t.bind k) (K + K' + 19) L (Z + Z' + z + 19) := by
  intro _ W κ E ρ hE hw hH hκ n l μ r
  refine (h.keep (m := 14 + K') (u := 16 * Z' + 210) hz hE hw hH hκ (r.mono (by omega))
    (fun a o r μ => ?_) μ).trans (add_le_add (mul_le_mul_left (Nat.cast_le.2 (by omega)) _) le_rfl)
  have p : Steps 14 ((κ ⫶ x) ⫶ enc a) (comp (pair (comp fst fst) (pair (comp fst snd) snd)) d ⫶ l) (κ ⫶ x ⫶ enc a)
      (d ⫶ l) := .tag (Eval.pair (.comp .fst .fst) (.pair (.comp .fst .snd) .snd) _)
  have rest := h' a o _ W κ E ρ hE hw hH hκ n l μ (r.steps p (by omega))
  grw [W.steps p r (by omega) n, rest, ← add_assoc, ← add_mul, ← Nat.cast_add]

theorem loop {b : β → Alg S (β ⊕ α)} {s : β} {sa : β → St} (hs : ∀ s', Reach ans b s s' → New (x ⫶ enc s) (enc s') z)
    (hz : ∀ s', Reach ans b s s' → (b s').Sure ans fun a => New (x ⫶ enc s') (enc a) z)
    (h : ∀ s', Reach ans b s s' → SimA ans c (x ⫶ enc s') (sa s') w H (Sum.elim sa st) (b s') K L Z)
    (round : K + 34 ≤ L) :
    SimA ans (comp (.loop (comp (pair id c) (pair (comp snd fst) (pair (comp fst fst)
      (pair (comp fst (comp snd fst)) (comp snd snd)))))) (comp snd snd)) (x ⫶ enc s) (sa s) w H st (.loop b s) 1 L
      (Z + z + 34) := by
  intro _ W κ E ρ hE hw hH hκ N k μ r₀
  generalize e : pair (comp snd fst) _ = re at r₀ ⊢
  have ev (s r) : Eval re ((κ ⫶ x ⫶ s) ⫶ r) (r.hd ⫶ κ ⫶ x ⫶ r.tl) 23 :=
    e ▸ .pair (.comp .snd .fst) (.pair (.comp .fst .fst) (.pair (.comp .fst (.comp .snd .fst)) (.comp .snd .snd)))
  have p : Steps 1 (κ ⫶ x ⫶ enc s) (comp (.loop (comp (pair id c) re)) (comp snd snd) ⫶ k) (κ ⫶ x ⫶ enc s)
      (.loop (comp (pair id c) re) ⫶ comp snd snd ⫶ k) := .tag .refl
  have r₁ := r₀.steps p (n := 16 * (Z + z) + ρ + 529) (by omega)
  suffices G : ∀ n ≤ N, ∀ s', Reach ans b s s' → ∀ μ,
      W.T n (κ ⫶ x ⫶ enc s') (.loop (comp (pair id c) re) ⫶ comp snd snd ⫶ k) (sa s') μ ≤
      wp[W] (Alg.loop b s') (E.price (L * W.τ)) (L * W.τ) (fun a => W.T N (enc a) k (st a)) μ from
    (W.steps p r₀ (by omega) N _ μ).trans (add_le_add_right (G N le_rfl s .refl μ) _)
  intro n hn s' r μ
  induction n generalizing s' μ with
  | zero => simp [W.zero]
  | succ n ih =>
    have r₂ : W.Room (κ ⫶ x ⫶ enc s') (.loop (comp (pair id c) re) ⫶ comp snd snd ⫶ k) (16 * Z + ρ + z + 526) :=
      have state := (New.mem (mem_left (mem_left (by simp)))).cons
        ((New.mem (mem_left (mem_right (mem_left (by simp))))).cons ((hs s' r).up (mem_left (mem_right (by simp)))))
      r₁.new (state.cons (.mem (mem_right (by simp)))) (by omega)
    let rest := Sum.elim (fun s'' => wp[W] (Alg.loop b s'') (E.price (L * W.τ)) (L * W.τ)
      fun a => W.T N (enc a) k (st a)) fun a => W.T N (enc a) k (st a)
    have enter := W.step n _ _ _ (sa s') μ ((op_ofUnary ..).trans_le (by decide)) rfl r₂.fits
    have body := (h s' r).keep (m := 28) (u := 435) (n := n) (g := rest)
      (fun a o => .inr (hz s' r a o)) hE hw hH hκ
      (r₂.new (New.step ..) (by omega)) ?leave μ
    case leave =>
      rintro (s'' | a) o r₃ μ
      · have again := W.steps ((ev ..).trans (.tag (.refl (n := 4)))) r₃ (by omega) n (sa s'') μ
        exact again.trans (add_le_add_right (ih (by omega) s'' (r.tail o) μ) _)
      · have out := W.steps ((ev ..).trans ((Eval.cond_cons .id _).trans (Eval.comp .snd .snd k))) r₃ (by omega) n
          (st a) μ
        exact out.trans (add_le_add_right (monotone_nat_of_le_succ (W.mono · _ k _ μ) (by omega)) _)
    have count : W.τ + (K + 28 + 5 : ℕ) * W.τ = (K + 34 : ℕ) * W.τ := by push_cast; ring
    refine enter.trans ((add_le_add_right body _).trans ?_)
    rw [← add_assoc, count]
    exact (add_le_add_left (mul_le_mul_left (Nat.cast_le.2 round) _) _).trans (le_wp_loop_apply (hE.price _) ..)

/-- `c'` builds the program `D κ`, which carries out `h q` on the query `q`, and runs `c` with it. -/
theorem subst {h : ∀ q : S.Query, Alg S' (S.Answer q)} {D : BinaryTree → BinaryTree} {u : ℕ}
    (ht : SimA ans c x σ w H' st t K L Z) (hc : ∀ κ k, Steps s (κ ⫶ x') (c' ⫶ k) (D κ ⫶ x) (c ⫶ k)) (hK : s + K < K')
    (hL : L ≤ L') (hZ : s + Z + u ≤ Z') (hH : H' ≤ H) (sure : ∀ q, t.Asked ans q → (h q).Sure ans' (ans q))
    (event : ∀ q, (h q).Event)
    (hD : ∀ ω (W : World ω) κ E ρ, Fn.Good E ans' → w ≤ W.width → H ≤ W.height → Answers W κ E ρ H →
      ∀ q, t.Asked ans q → ∀ n k (τ : St) μ,
      W.Room (InterfaceCode.q q) (D κ ⫶ k) (16 * u + ρ) → (τ.put 0 (SigBig.q q)).Le H' →
      L * W.τ + W.T n (InterfaceCode.q q) (D κ ⫶ k) (τ.put 0 (SigBig.q q)) μ ≤
        wp[W] (h q) (E.price (L' * W.τ)) (L' * W.τ) (fun a => W.T n (enc a) k (τ.put 0 (SigBig.a q a))) μ) :
    SimA ans' c' x' σ w H st (t.subst h) K' L' Z' := fun _ W κ E ρ hE ew eH hA n k μ r => by
  replace hL : (L : ℝ≥0∞) * W.τ ≤ L' * W.τ := by gcongr
  by_cases top : (L : ℝ≥0∞) * W.τ = ⊤
  · have step : W.τ = ⊤ := (ENNReal.mul_eq_top.1 top).elim (·.2) (by simp)
    exact le_top.trans_eq (by rw [step, ENNReal.mul_top (Nat.cast_ne_zero.2 (by omega)), top_add])
  have := ht _ W (D κ) (fun q f μ => ⨅ _ : t.Asked ans q, wp[W] (h q) (E.price (L' * W.τ)) (L' * W.τ) f μ - L * W.τ)
    (16 * u + ρ) ⟨fun q f g c e μ => ?_⟩ ew (hH.trans eH)
    (fun q n k τ μ r le =>
      le_iInf fun o => ENNReal.le_sub_of_add_le_left top (hD _ W κ E ρ hE ew eH hA q o n k τ μ r le))
    n k μ (r.steps (hc κ k) (by omega))
  · grw [W.steps (hc κ k) r (by omega), this, ← add_assoc, ← add_mul, ← Nat.cast_add, hK.le, wp_subst]
    refine add_le_add_right (wp_mono_fn ((hE.price _).subst h) hL (fun q o f μ => ?_) μ) _
    exact (add_le_add_right (iInf_le _ ((mono_of_asked sure).2 q o)) _).trans
      (add_tsub_cancel_of_le (hL.trans ((event q).le_wp_apply μ))).le
  · by_cases o : t.Asked ans q <;> simp only [Payoff.add_apply, o, iInf_pos, iInf_false, add_top, le_top]
    exact (tsub_le_tsub_right (wp_le_add (hE.price _) (fun a ha => e a (sure q o a ha)) μ) _).trans add_tsub_le_assoc

theorem answer {B : SigBig (S ⊞ S')} {t : Alg (S ⊞ S') α} {h : ∀ q : S'.Query, Alg S (S'.Answer q)}
    {D : BinaryTree → BinaryTree} {y : S'.Query → BinaryTree}
    (ht : @SimA _ _ _ B _ _ (ans.add ans') c x σ w H' st t K L Z)
    (hc : ∀ κ k, Steps s (κ ⫶ x) (c' ⫶ k) (cond κ (D κ) ⫶ x) (c ⫶ k))
    (hD : ∀ q κ k, Steps s (InterfaceCode.q q) (D κ ⫶ k) (κ ⫶ y q) (d ⫶ k)) (hH : H' ≤ H)
    (sure : ∀ q, t.Asked (ans.add ans') (.inr q) → (h q).Sure ans (ans' q))
    (hd : ∀ q, t.Asked (ans.add ans') (.inr q) → ∀ τ : St, (τ.put 0 (B.q (.inr q))).Le H' →
      @SimB _ _ _ B.left _ _ ans d (y q) (τ.put 0 (B.q (.inr q))) w H (fun a => τ.put 0 (B.a (.inr q) a)) (h q) K' Z') :
    @SimA _ _ _ B.left _ _ ans c' x σ w H st (t.answer h) (K + (s + 1)) (L + (s + 1) + K') (Z + (2 * s + 1) + Z') := by
  refine ht.subst (D := fun κ => cond κ (D κ)) (u := s + 1 + Z') hc (by omega) (by omega) (by omega) hH
    (sure_answer sure) (by rintro (q | q) <;> trivial) ?_
  rintro _ W κ E ρ hE ew eH hA (q | q) o n k τ μ r le
  · have p : Steps 1 (nil ⫶ InterfaceCode.q q) (cond κ (D κ) ⫶ k) (InterfaceCode.q q) (κ ⫶ k) := .tag .refl
    have passed := hA q n k τ μ (World.Room.steps r p (by omega)) (le.mono hH)
    have enter := (W.steps p r (by omega) n _ μ).trans (add_le_add_right passed _)
    refine (add_le_add_right enter _).trans ?_
    rw [← add_assoc, ← add_mul, ← Nat.cast_add]
    exact add_le_add_left (mul_le_mul_left (Nat.cast_le.2 (by omega)) _) _
  · have p : Steps (s + 1) ((nil ⫶ nil) ⫶ InterfaceCode.q q) (cond κ (D κ) ⫶ k) (κ ⫶ y q) (d ⫶ k) := .tag (hD q κ k)
    have served := hd q o τ le _ W κ E ρ hE ew eH hA n k μ (World.Room.steps r p (by omega))
    have enter := (W.steps p r (by omega) n _ μ).trans (add_le_add_right served _)
    refine (add_le_add_right enter _).trans (le_trans ?_ (le_wp_tick_apply μ))
    simp only [← add_assoc, ← add_mul, ← Nat.cast_add]
    exact add_le_add (mul_le_mul_left (Nat.cast_le.2 (by omega)) _) (wp_price_mono hE (by gcongr; omega) μ)

/-- A bound for the space need not be claimed. -/
theorem any {old : Space} (h : @SimA old _ _ _ _ _ ans c x σ w H st t K L Z) (le : old.free → space.free := by nofun) :
    @SimA space _ _ _ _ _ ans c x σ w H st t K L Z := fun _ W κ E ρ hE hw hH hκ n k μ r =>
  h _ W κ E ρ hE hw hH (fun q n k σ μ r' => hκ q n k σ μ ⟨r'.1, r'.2.1, r.2.2⟩) n k μ ⟨r.1, r.2.1, r.2.2 ∘ le⟩

/-- The oracles do not matter if they are not called. -/
theorem lift {u : Alg S' α} (h : SimA ans' c x σ w H st u K L Z)
    (e : ∀ ω (_ : Marking (ω → ℝ≥0∞)) (E : FnT S ω) (E' : FnT S' ω) y f μ, u.wp E' y f μ ≤ t.wp E y f μ) :
    SimA ans c x σ w H st t K L Z :=
  fun _ W κ _ ρ _ hw hH _ n k μ r =>
  (h _ W κ (fun _ _ _ => ⊤) ρ ⟨fun _ _ _ _ _ _ => le_add_self⟩ hw hH (fun _ _ _ _ _ _ _ => le_top) n k μ r).trans
    (add_le_add_right (e ..) _)

/-- A program without stacks leaves the stacks as they are. -/
theorem feas (h : @SimA _ S _ (.none S) α _ ans c x .nil 0 ⊤ (fun _ => .nil) t K L Z)
    (small : t.Asks ans SigBig.Small) (le : σ.Le H) : SimA ans c x σ w H (fun _ => σ) t K L Z := by
  intro ω W κ E ρ hE _ _ hκ n k μ r
  let W' : World ω := { W with
    T n v k _ := W.T n v k σ, width := 0, height := ⊤, zero v k _ := W.zero v k σ, mono n v k _ := W.mono n v k σ
    step n v c k _ := W.step n v c k σ, note n v k _ := W.note n v k σ, push := nofun, pop := nofun,
    stamp := nofun }
  refine (h _ W' κ (E.restrict SigBig.Small) ρ (hE.restrict _) le_rfl le_rfl (fun q n k _ μ r _ => ?_) n k μ r).trans
    (add_le_add_right (wp_mono_fn (hE.price _) le_rfl (fun q o f => Payoff.add_le_add_right (iInf_le _ (small q o)) _)
      μ) _)
  rw [Fn.restrict, iInf_apply]
  refine le_iInf fun o => ?_
  have answered := hκ q n k σ μ r (by rw [o.1, St.put_nil]; exact le)
  simp only [o.1, o.2, St.put_nil] at answered
  exact answered

end SimA

namespace SimB

theorem mono (h : SimB ans c x σ w H st t K Z) (hL : K ≤ L) (hZ : Z ≤ Z') : SimB ans c x σ w H st t L Z' :=
  SimA.mono h hL hL hZ

end SimB

end Tape

end QL
