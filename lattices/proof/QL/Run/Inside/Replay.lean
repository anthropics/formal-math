/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Run.Short.Basic
public import QL.Data.Sizes.Total
import QL.Text.Alg.Semantics.Walk

/-! # A program of the tree machine, run with a clock

`replay` is the text that makes a given number of steps from any configuration. It takes polynomial time whatever the
configuration and the answers are; if the program carries out a text in fewer steps, it is worth what this text is
worth. -/

public section

open scoped ENNReal

namespace QL

open QL.BinaryTree Alg Tape

/-- A loop on states of any size: a round finds a short object and computes the next state from it. -/
theorem Feas.loop_raw {Γ : Ctx} {S : Γ.ι → Interface} [∀ i, InterfaceCode (S i)] {σ γ β : Γ.ι → Type}
    [∀ i, Enc (σ i)] [∀ i, Enc (γ i)] [∀ i, Enc (β i)] {ans : ∀ i, AllowedAnswers (S i)}
    {b : ∀ i, σ i → Alg (S i) (γ i)} {u : ∀ i, σ i → γ i → σ i ⊕ β i} {s : ∀ i, σ i} (m : ∀ i, σ i → ℕ)
    (hs : Computes Γ fun i => enc (s i)) (hb : Brisk (Γ.raw σ ⊤) (fun p => ans p.1) fun p => b p.1 p.2.1)
    (hu : Computes ((Γ.raw σ ⊤).ext _ fun p => (b p.1 p.2.1).Out (ans p.1)) fun p => enc (u p.1.1 p.1.2.1 p.2.1))
    (hm : PBd Γ fun i => m i (s i)) (less : ∀ i x a x', u i x a = .inl x' → m i x' < m i x)
    (small : Small Γ β fun i y => ∃ x a, (b i x).Out (ans i) a ∧ u i x a = .inr y) :
    Brisk Γ ans fun i => .loop (fun x => (b i x).bind fun a => .pure (u i x a)) (s i) := by
  have all {Q : (Γ.raw σ ⊤).ι → ℕ → Prop} (h : (Γ.raw σ ⊤).Bdd Q)
      (up : ∀ i, Monotone (Q i) := by upward) :
      Γ.Bdd fun i n => ∀ x, Q ⟨i, x, trivial⟩ n :=
    have ⟨_, hn, h⟩ := h
    have ⟨n, hn, le⟩ := hn.of_pull
    ⟨n, hn, fun i x => up _ (le ⟨i, x, trivial⟩) (h _)⟩
  obtain ⟨c, _, _, hK, hZ, sim⟩ := hb.simZ
  obtain ⟨K, hK, steps⟩ := hK.of_pull
  obtain ⟨Z, hZ, cells⟩ := hZ.of_pull
  obtain ⟨z, hz, short⟩ := all hb.small
  obtain ⟨d, _, ht, ev⟩ := hu
  obtain ⟨t, ht, fast⟩ := all (ht.of_ext hb.small)
  obtain ⟨c₀, _, t₀, start⟩ := Computes.inp.cons hs
  obtain ⟨E, hE, few⟩ := all hb.events
  let g i := z i + (d.size + 14 * t i + 2) + 2
  have round i x : ((b i x).bind fun a => .pure (u i x a)).Sure (ans i) fun y =>
      New (Γ.inp i ⫶ enc x) (enc y) (g i) := by
    rintro _ ⟨a, o, rfl⟩
    exact ((New.refl.cons ((New.size ..).mono (short i x a o))).trans
      ((ev ⟨⟨i, x, trivial⟩, a, o⟩).mono (fast i x a o)).new).mono (by simp only [g]; omega)
  have state i x (r : Reach (ans i) (fun x => (b i x).bind fun a => .pure (u i x a)) (s i) x) :
      m i x ≤ m i (s i) ∧ New (Γ.inp i ⫶ enc (s i)) (enc x) ((m i (s i) - m i x) * (g i + 1)) := by
    induction r with
    | refl => exact ⟨le_rfl, (New.mem (mem_right (by simp))).mono zero_le⟩
    | @tail x y _ o ih =>
      have lt := (have ⟨a, _, e⟩ := o; less i x a y e.symm)
      refine ⟨by omega, ((((New.mem (mem_left (by simp))).cons ih.2).trans (round i x _ o)).trans
        (.mem (mem_right (by simp)))).mono ?_⟩
      rw [show m i (s i) - m i y = m i (s i) - m i x + (m i x - m i y - 1) + 1 by omega, add_mul, add_mul]
      omega
  have hg : PBd Γ g := (hz.add (((PBd.const _).add ((PBd.const 14).mul ht)).add (.const 2))).add (.const 2)
  have room := (hm.add (.const 1)).mul (hg.add (.const 1))
  obtain ⟨_, hq, asks⟩ := all hb.feas.asks
  refine (Feas.intro ((t₀.add (.const 7)).add (.const 1)) (((hK.add ht).add (.const 20)).add (.const 34))
    ((t₀.add (.const 7)).add (((((hZ.add ht).add hz).add (.const 20)).add room).add (.const 34)))
    (fun i => .via (start i) (SimY.loop (fun x r => (state i x r).2.mono (by gcongr; omega))
      (fun x _ y o => (round i x y o).mono (by nlinarith)) (fun x _ =>
        (((sim ⟨i, x, trivial⟩).mono (steps _) (cells _)).map (fun a o => .inr ((New.size ..).mono (short i x a o)))
          fun a o => ⟨(ev ⟨⟨i, x, trivial⟩, a, o⟩).mono (fast i x a o), rfl⟩).mono le_rfl
          (le_self_add.trans (le_self_add.trans le_self_add)) le_rfl) le_rfl))
    (small.mono fun _ _ ⟨x, _, a, o, e⟩ => ⟨x, a, o, e.symm⟩) hq (fun i q ⟨x, _, o⟩ => asks i x q ?_)
    ((all hb.feas.records).imp fun i _ le v ⟨x, _, o⟩ => le x v ?_)).brisk
    ⟨_, (hm.add (.const 1)).mul ((PBd.const 1).add hE), fun i => ?_⟩
  · exact o.elim id nofun
  · exact o.elim id nofun
  · push_cast
    exact wp_loop_measure (good_on ..) ⊤ (m i) trivial (fun x y _ ⟨a, _, e⟩ => ⟨trivial, less i x a y e.symm⟩)
      fun x _ => few i x

namespace Machine

/-- The steps that are left, the value and the stack. -/
abbrev Fueled : Type := UnaryNumber × BinaryTree × BinaryTree

section

variable {S : Interface} (serve : BinaryTree → Alg S BinaryTree) (m : ℕ)

/-- The record or the call that a step makes, or the result; values with more than `m` nodes are not read. -/
private def effect (s : Fueled) : Alg S BinaryTree :=
  if s.2.2 = nil ∨ s.1.n = 0 then .pure (clipTo m s.2.1)
  else if ¬s.2.2.hd.op ≤ 10 then serve (clipTo m s.2.1)
  else if s.2.2.hd.hd.hd = nil then .pure nil
  else (note (parse (dec (clipTo m s.2.1)))).bind fun _ => .pure nil

/-- The next configuration, if `a` was found; the result; or `none` if no step is left. -/
private def onward (s : Fueled) (a : BinaryTree) : Fueled ⊕ Option BinaryTree :=
  if s.2.2 = nil then .inr (some a) else if s.1.n = 0 then .inr none
  else if s.2.2.hd.op ≤ 10 then .inl (⟨s.1.n - 1⟩, next s.2.1 s.2.2.hd s.2.2.tl) else .inl (⟨s.1.n - 1⟩, a, s.2.2.tl)

/-- At most `n` steps from the value `v` and the stack `k`; `serve` answers a foreign instruction. -/
def replay (n : ℕ) (v k : BinaryTree) : Alg S (Option BinaryTree) :=
  .loop (fun s => (effect serve m s).bind fun a => .pure (onward s a)) (⟨n⟩, v, k)

variable {serve m} {n : ℕ} {v k : BinaryTree} {ans : AllowedAnswers S}

theorem asks_replay {ok} (h : ∀ v, (serve v).Asks ans ok) : (replay serve m n v k).Asks ans ok := by
  refine .loop_forall fun s => .bind ?_ fun _ _ => .pure
  unfold effect
  split_ifs
  exacts [.pure, .pure, .bind .note fun _ _ => .pure, h _]

variable [InterfaceCode S] {α ω : Type} [Enc α] {c x : BinaryTree} {t : Alg S α} {K : ℕ}
  [mark : Marking (ω → ℝ≥0∞)] {E : FnT S ω}
  (h : Sim ans c x t K) (wide : K ≤ m)
  (asks : t.Asks ans fun q =>
    (InterfaceCode.q q).size ≤ m ∧ serve (InterfaceCode.q q) = (ask q).bind fun a => .pure (enc a))
  (sure : t.Sure ans (leafCount · ≤ m))
include h wide asks sure

/-- Each step is charged `τ`, to pay for the stop. -/
private theorem wp_priced (hE : E.Good ans) {τ : ℝ≥0∞} {g : Option BinaryTree → ω → ℝ≥0∞} (stop : ∀ μ, g none μ ≤ n * τ)
    (μ) : (replay serve m n (circ ⫶ x) (c ⫶ nil)).wp E 0 g μ ≤
      K * τ + t.wp ((E.price τ).price (K * τ)) (K * τ) (fun a => g (some (enc a))) μ := by
  let T j v k μ := (replay serve m j v k).wp E 0 g μ - (n - j : ℕ) * τ
  have unfolded j v k μ : (replay serve m j v k).wp E 0 g μ = (effect serve m (⟨j⟩, v, k)).wp E 0 (fun a =>
      (onward (⟨j⟩, v, k) a).elim (fun s => (replay serve m s.1.n s.2.1 s.2.2).wp E 0 g) g) μ :=
    (wp_loop_eq_apply hE ..).trans (zero_add _)
  have zero v c k μ : T 0 v (c ⫶ k) μ = 0 := tsub_eq_zero_of_le (by simpa [unfolded, effect, onward] using stop μ)
  have charge {j : ℕ} {y z : ℝ≥0∞} (le : y ≤ (n - j : ℕ) * τ + z) : y - (n - (j + 1) : ℕ) * τ ≤ τ + z := by
    refine tsub_le_iff_left.2 (le.trans ?_)
    rw [← add_assoc, ← add_one_mul]
    gcongr
    exact_mod_cast (by omega)
  have back {j i v k μ} (lt : j < i) :
      (replay serve m j v k).wp E 0 g μ ≤ (n - j : ℕ) * τ + ⨆ j < i, T j v k μ :=
    le_add_tsub.trans (add_le_add_right (by exact le_iSup₂_of_le j lt le_rfl) _)
  let W : Tape.World ω :=
    { T i v k _ μ := ⨆ j < i, T j v k μ
      τ := τ
      most := m
      marking := mark
      zero := by simp
      mono i v k _ μ := biSup_mono fun j h => h.trans i.lt_succ_self
      step i v c k _ μ own plain _ := iSup₂_le fun
        | 0, _ => by simp [zero]
        | j + 1, hj => charge (by simpa [unfolded (j + 1), effect, onward, own, plain] using back (by omega))
      note i v k _ μ _ cheap := iSup₂_le fun
        | 0, _ => by simp [zero]
        | j + 1, hj => by
          have fits : (enc v.prefixCode).size ≤ m := le_trans (by
            have : (enc v.prefixCode).size ≤ _ := leafCount_bits_le v.prefixCode
            unfold noteCost; omega) (Nat.cast_le.1 cheap)
          refine (charge ?_).trans (add_le_add_left (le_mul_of_one_le_left' (Nat.one_le_cast.2 (by simp [noteCost]))) _)
          rw [unfolded, effect, ite_eq_right (by simp), ite_eq_right (not_not.2 (by exact (by decide : noteC.op ≤ 10))),
            ite_eq_right (by exact (by decide : ¬noteC.hd.hd = nil)), clipTo_eq fits, dec_enc, parse_prefixCode]
          exact mark.le v _ _ _ (fun _ => by exact back (j := j) (by omega)) μ }
  let ok (q : S.Query) :=
    (InterfaceCode.q q).size ≤ m ∧ serve (InterfaceCode.q q) = (ask q).bind fun a => .pure (enc a)
  have answers : W.Answers circ ((E.price τ).restrict ok) 0 := fun q i k _ μ _ => iSup₂_le fun
    | 0, _ => by simp [zero]
    | j + 1, hj => by
      rw [Fn.restrict, iInf_apply]
      refine le_iInf fun ⟨fits, same⟩ => charge ?_
      rw [unfolded, effect, ite_eq_right (by simp), ite_eq_left (by exact circ_op), clipTo_eq fits, same]
      exact hE.le_apply q _ _ _ (fun a _ μ => by simpa [onward, circ_op] using back (by omega)) μ
  refine le_trans (le_iSup₂_of_le n n.lt_succ_self (by simp [T])) ((h.run W ((hE.price τ).restrict ok) rfl rfl
    (Nat.cast_le.2 wide) answers (n + 1) nil .nil μ).trans (add_le_add_right ?_ _))
  refine (wp_le_apply (c := 0) ((hE.price _).price _) le_rfl (fun q o _ μ => ?_) (fun a o μ => ?_) μ).trans_eq
    (zero_add _)
  · exact add_le_add_right (iInf_le (fun _ : ok q => E.price τ q _) (asks q o) μ) _
  · refine iSup₂_le fun j _ => tsub_le_self.trans (le_of_eq ?_)
    simp [unfolded, effect, onward, clipTo_eq (sure a o)]

/-- If the steps suffice for the events of the text, the run is worth what the text is worth. -/
theorem _root_.QL.Sim.wp_replay (hE : E.Good ans) {N : ℕ} (events : t.events (.on ans) ≤ N)
    (hn : K + (K + 1) * N < n) (g : Option BinaryTree → ω → ℝ≥0∞) (μ) :
    (replay serve m n (circ ⫶ x) (c ⫶ nil)).wp E 0 g μ ≤ t.wp E 0 (fun a => g (some (enc a))) μ := by
  have ends : ¬(replay serve m n (circ ⫶ x) (c ⫶ nil)).Out ans none := fun o => by
    have run := wp_priced (n := n) (τ := 1) (E := ((Laws.on ans).fn 0).toT) (g := fun o _ => o.elim n 0) h wide asks
      sure (good_on ..).toT (fun _ => (mul_one _).ge) ()
    have paid : t.wp ((((Laws.on ans).fn 0).price 1).price (K * 1)) (K * 1) 0 ≤ (K + 1) * N :=
      (wp_le_mul (good_on ..) (by simp) fun q _ f => by simp [Fn.price, Laws.fn, add_assoc]).trans
        (mul_le_mul_right events _)
    have late : (n : ℝ≥0∞) ≤ K * 1 + (K + 1) * N :=
      calc _ ≤ _ := o.le_wp_on (f := fun o => o.elim n 0) (p := 0) (τ := 0)
        _ = _ := (wp_toT _ fun (o : Option BinaryTree) _ => o.elim (n : ℝ≥0∞) 0).symm
        _ ≤ _ := run
        _ ≤ _ := add_le_add_right ((wp_toT ((((Laws.on ans).fn 0).price 1).price (K * 1)) 0).trans_le paid) _
    rw [mul_one] at late
    exact hn.not_ge (by exact_mod_cast late)
  have run := wp_priced (n := n) (τ := 0) (g := fun o => o.elim 0 fun y => g (some y)) h wide asks sure hE
    (fun _ => zero_le) μ
  simp only [mul_zero, zero_add, Fn.price_zero] at run
  refine le_trans (wp_mono_apply hE ?_ μ) run
  rintro (_ | y) o
  exacts [(ends o).elim, fun _ => le_rfl]

end

/-- The clock makes the time polynomial, whatever the configuration is. -/
theorem brisk_replay {Γ : Ctx} {S : Γ.ι → Interface} [∀ i, InterfaceCode (S i)] {ans : ∀ i, AllowedAnswers (S i)}
    {serve : ∀ i, BinaryTree → Alg (S i) BinaryTree} {m n : Γ.ι → ℕ} {v k : Γ.ι → BinaryTree} (hm : PolyU Γ m)
    (hn : PolyU Γ n) (hv : Computes Γ v) (hk : Computes Γ k)
    (serves : Brisk (Γ.ext (fun _ => BinaryTree) fun i v => v.size ≤ m i + 1) (fun p => ans p.1) fun p =>
      serve p.1 p.2.1) :
    Brisk Γ ans fun i => replay (serve i) (m i) (n i) (v i) (k i) := by
  let Δ := Γ.raw (fun _ => Fueled) ⊤
  have le : Δ.Le Γ (·.1) := Ctx.Le.refl.raw
  have state : Computes Δ fun p => ofUnary p.2.1.1.n ⫶ p.2.1.2.1 ⫶ p.2.1.2.2 := Computes.inp.tl
  have fuel := state.hd
  have value := state.tl.hd
  have stack := state.tl.tl
  have clipped : Poly Δ fun p => clipTo (m p.1) p.2.1.2.1 := value.clipTo (hm.le le)
  have empty {n : ℕ} : ofUnary n = nil ↔ n = 0 := by cases n <;> simp [ofUnary_zero, ofUnary_succ]
  refine Feas.loop_raw (fun _ s => s.1.n) (hn.1.cons (hv.cons hk)) ?_ ?_ hn.bd ?_ ?_
  · unfold effect
    refine .ite (stack.eq_nil.or (fuel.eq_nil.congr fun _ => propext empty)) (.pure clipped.weakenSub)
      (.ite (stack.hd.foreign.eq_nil.congr fun _ => propext (foreign_eq_nil _)).not.weakenSub ?_
        (.ite stack.hd.hd.hd.eq_nil.weakenSub.weakenSub (.pure (.const _)) ?_))
    · exact serves.le ((le.sub.sub).cut clipped.weakenSub.weakenSub fun _ => size_clipTo ..)
    · exact .bind (.note ((PolyDec.list .bool).app clipped).val_parse.weakenSub.weakenSub.weakenSub) (.pure (.const _))
  · have found := (Computes.inp (Γ := Δ.ext _ fun p => (effect (serve p.1) (m p.1) p.2.1).Out (ans p.1))).tl
    have no := Computes.const (Γ := Δ.ext _ fun p => (effect (serve p.1) (m p.1) p.2.1).Out (ans p.1)) nil
    have yes := no.cons no
    refine (stack.weaken.ifNil (yes.cons (yes.cons found)) (fuel.weaken.ifNil (yes.cons yes)
      (stack.hd.foreign.weaken.ifNil (no.cons (fuel.tl.cons (value.next stack.hd stack.tl)).weaken)
        (no.cons (fuel.tl.weaken.cons (found.cons stack.tl.weaken)))))).congr fun ⟨⟨_, ⟨⟨⟨j⟩, _⟩, _⟩⟩, _⟩ => ?_
    simp only [onward, foreign_eq_nil]
    split_ifs <;> first | rfl | (cases j <;> first | rfl | contradiction)
  · intro _ s a s' e
    unfold onward at e
    split_ifs at e <;> cases e <;> dsimp only <;> omega
  · refine ⟨_, hm.bd.add (.const 3), fun i _ ⟨s, a, o, e⟩ => ?_⟩
    unfold onward at e
    split_ifs at e with done <;> cases e
    · rw [effect, ite_eq_left (.inl done)] at o
      obtain rfl := o
      have : (enc (clipTo (m i) s.2.1)).size ≤ _ := size_clipTo (m i) s.2.1
      simp [leafCount]; omega
    · simp [leafCount]

end Machine

end QL
