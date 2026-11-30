/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Run.Short.Coins
public import QL.Run.Short.Tactic
public import QL.Text.Alg.Ask.Task
public import QL.Text.Alg.Value.Output

/-! # The time of deterministic runs; general recursion

The calls of a text are answered by a function `O`. The output `t.value O` is computed in polynomial time if the text is
feasible, `O` is computed in polynomial time and the number of events is polynomial. A function that is the value of a
text which calls the function itself is computed in polynomial time if the number of events of all calls together is
polynomial. -/

public section

open scoped ENNReal

namespace QL

open QL.BinaryTree Alg

section
variable {S : Interface} {α : Type} {O : ∀ q, S.Answer q} {t : Alg S α} {a : α} {ans : AllowedAnswers S}

/-- The program `c` takes `x` to `y` in at most `t` steps, records included. -/
abbrev EvalLoose (c x y : BinaryTree) (t : ℕ) : Prop := ∀ k, Loose t x (c ⫶ k) y k

/-- The calls are answered by the program `κ`, the call `q` in `r q` steps. -/
theorem Sim.eval [InterfaceCode S] [Enc α] {c x κ : BinaryTree} {K B : ℕ} {r : S.Query → ℕ} (h : Sim ans c x t K)
    (hO : ∀ q, t.Asked (graph O) q → ans q (O q) ∧ EvalLoose κ (InterfaceCode.q q) (enc (O q)) (r q))
    (o : t.Out (graph O) a) (hB : t.wp (.det O fun q => K + r q) K 0 ≤ B) : EvalLoose c (κ ⫶ x) (enc a) (K + B) := by
  intro k
  let W := World.distance (enc a) k
  have good : (Fn.restrict (.det O fun q => r q) (t.Asked (graph O) ·)).Good ans := ⟨fun q f g c e => by
    by_cases o : t.Asked (graph O) q <;> simp only [Fn.restrict, o, iInf_pos, iInf_false, add_top, le_top]
    exact (add_le_add_right (e _ (hO q o).1) _).trans_eq (add_left_comm ..)⟩
  refine World.steps_of_distance ((h.quiet W κ _ good
    (fun q n l => le_iInf fun o => by simpa [W, World.distance] using W.loose ((hO q o).2 l) n) _ k).trans ?_)
  rw [show W.τ = 1 from rfl, mul_one, Nat.cast_add]
  refine add_le_add_right (le_trans ?_ hB) _
  refine (wp_le (c := 0) (g := 0) Fn.good_det le_rfl (fun q o f => ?_) fun b o' => ?_).trans_eq (zero_add _)
  · exact (add_le_add_right (iInf_le _ o) _).trans_eq (add_assoc ..).symm
  · obtain rfl := o'.det o
    exact (World.distance_self ..).trans zero_le

end

variable {Γ : Ctx} {S : Γ.ι → Interface} [∀ i, InterfaceCode (S i)] {β : Γ.ι → Type} [∀ i, Enc (β i)]
  {ans : ∀ i, AllowedAnswers (S i)} {t : ∀ i, Alg (S i) (β i)} {O : ∀ i, ∀ q : (S i).Query, (S i).Answer q}
  {B : Γ.ι → ℕ}

/-- A text without oracles that runs in polynomial time halts. -/
theorem Feas.halts {t : ∀ i, Alg noInterface (β i)} (h : Brisk Γ (fun _ => ⊤) t) (i) :
    (t i).Halts := .of_ne_top (h.events_ne_top i)

/-- The output of a feasible text whose calls are answered by a function that is computed in polynomial time. -/
theorem Feas.poly_of_sure {a : ∀ i, β i} (h : Feas Γ ans t) (hO : ∀ i q, (t i).Asked (graph (O i)) q → ans i q (O i q))
    (pO : Poly (Γ.query S fun i q => (t i).Asked (graph (O i)) q) fun p => O p.1 p.2.1) (hB : PBd Γ B)
    (ev : ∀ i, (t i).wp (.det (O i) 1) 1 0 ≤ B i) (ha : ∀ i, (t i).Sure (graph (O i)) (· = a i)) : Poly Γ a := by
  obtain ⟨c, K, hK, sim⟩ := h.sim
  obtain ⟨_, hm, asks⟩ := h.asks
  obtain ⟨_, hz, small⟩ := h.small
  have allowed i := mono_of_asked_both (t := t i) fun q o _ a (e : graph (O i) q a) => e ▸ hO i q o
  obtain ⟨d, _, hr, answer⟩ := pO.1
  obtain ⟨r, hr, le⟩ :=
    hr.of_ext ⟨_, hm, fun i q o => asks i q ((allowed i).2 q o)⟩
  obtain ⟨b, s, hs, start⟩ :
      ConstTime fun v => comp (.pair (quote v) .id) d ⫶ v := by build
  have out i : (t i).Out (graph (O i)) (a i) := (ha i).out_det (ev i)
  have oracle i q (o : (t i).Asked (graph (O i)) q) :
      Eval (comp (.pair (quote (Γ.inp i)) .id) d) (InterfaceCode.q q) (enc (O i q)) (r i + 6) :=
    ((Eval.quote.pair .id).comp ((answer ⟨i, q, o⟩).mono (le i q o))).mono (by omega)
  have cost i : (t i).wp (.det (O i) fun _ => K i + (r i + 6 : ℕ)) (K i) 0 ≤ ((K i + (r i + 6)) * B i : ℕ) := by
    rw [Nat.cast_mul]
    exact (wp_det_le_mul (by simp) fun _ => by simp).trans (mul_le_mul_right (ev i) _)
  exact ⟨.of_loose ⟨b, _, hs _, fun i => start _⟩ (.const (c ⫶ nil)) (hK.add ((hK.add (hr.add (.const 6))).mul hB))
    fun i => (sim i).eval (fun q o => ⟨hO i q o, fun k => (oracle i q o k).loose⟩) (out i) (cost i) nil,
    hz.of_le fun i => small i _ ((allowed i).1 _ (out i))⟩

/-- A text without oracles with polynomially many events. -/
theorem Feas.poly_of_silent {a : ∀ i, β i} (h : Feas Γ ans t) (silent : ∀ i, (S i).Query → Empty) (hB : PBd Γ B)
    (events : ∀ i, (t i).events (.on (ans i)) ≤ B i) (sure : ∀ i, (t i).Sure (ans i) (· = a i)) : Poly Γ a :=
  h.poly_of_sure (O := fun i q => (silent i q).elim) (fun i q => (silent i q).elim)
    ⟨⟨nil, _, .const 0, fun p => (silent _ p.2.1).elim⟩, (PBd.const 0).of_le fun p => (silent _ p.2.1).elim⟩ hB
    (fun i => (wp_det_le fun q => (silent i q).elim).trans (events i))
    fun i b o => sure i b (o.mono fun q => (silent i q).elim)

/-- The same for a text that runs in polynomial time. -/
theorem Feas.poly_of_brisk {ans : Γ.ι → AllowedAnswers noInterface}
    {t : ∀ i, Alg noInterface (β i)} {a : ∀ i, β i} (h : Brisk Γ ans t) (sure : ∀ i, (t i).Sure (ans i) (· = a i)) :
    Poly Γ a :=
  have ⟨_, hE, events⟩ := h.events
  h.feas.poly_of_silent (fun _ q => q) hE events sure

/-- The value of a text whose calls and events are bounded for all allowed answers. -/
theorem Feas.poly_value [∀ i, Nonempty (β i)] {ok : ∀ i, (S i).Query → Prop} (h : Feas Γ ans t)
    (asks : ∀ i, (t i).Asks (ans i) (ok i)) (hO : ∀ i q, ok i q → ans i q (O i q))
    (pO : Poly (Γ.query S ok) fun p => O p.1 p.2.1) (hB : PBd Γ B) (ev : ∀ i, (t i).events (.on (ans i)) ≤ B i) :
    Poly Γ fun i => (t i).value (O i) :=
  have hO' i q o := hO i q (asks i q o)
  have ok' i q (o : (t i).Asked (graph (O i)) q) : ok i q :=
    asks i q ((mono_of_asked fun q o a (e : graph (O i) q a) => e ▸ hO' i q o).2 q o)
  h.poly_of_sure (fun i q o => hO i q (ok' i q o))
    (pO.le (.query_mono ok')) hB
    (fun i => (wp_det_le (hO' i)).trans (ev i)) fun _ _ o => o.value_eq.symm

/-- General recursion. `f i q` is the output of the feasible text `body i q` whose calls are answered by `f i`; `T i q`
bounds the number of events of the call `q` together with all calls below it. -/
theorem Poly.of_rec {f : ∀ i, ∀ q : (S i).Query, (S i).Answer q}
    {body : ∀ i, ∀ q : (S i).Query, Alg (S i) ((S i).Answer q)} {ok : ∀ i, (S i).Query → Prop}
    (T : ∀ i, (S i).Query → ℕ) {m : Γ.ι → ℕ} (hb : Feas (Γ.query S ok) (fun p => ans p.1) fun p => body p.1 p.2.1)
    (hm : PBd Γ m) (small : ∀ i q, ok i q → (InterfaceCode.q q).size ≤ m i) (hf : ∀ i q, ok i q → ans i q (f i q))
    (sure : ∀ i q, ok i q → (body i q).Sure (graph (f i)) (· = f i q))
    (asks : ∀ i q, ok i q → (body i q).Asks (graph (f i)) (ok i))
    (cost : ∀ i q, ok i q → (body i q).wp (.det (f i) fun q' => 1 + T i q') 1 0 ≤ T i q)
    {x : ∀ i, (S i).Query} (hx : PolyT Γ fun i => InterfaceCode.q (x i)) (ox : ∀ i, ok i (x i))
    (hT : PBd Γ fun i => T i (x i)) :
    Poly Γ fun i => f i (x i) := by
  obtain ⟨c, _, hK, sim⟩ := hb.sim
  obtain ⟨K, hK, le⟩ := hK.of_ext ⟨_, hm, small⟩
  obtain ⟨_, hz, short⟩ := hb.small
  obtain ⟨z, hz, short_le⟩ := hz.of_ext ⟨_, hm, small⟩
  obtain ⟨b, s, hs, self⟩ :
      ConstTime fun v => BinaryTree.call v.hd v.tl.hd v.hd ⫶ v.tl := by build
  have out i q (h : ok i q) : (body i q).Out (graph (f i)) (f i q) := (sure i q h).out_det (cost i q h)
  let steps i q := s + (K i + (2 * K i + s + 11) * T i q) + 1
  have run i n : ∀ q, ok i q → T i q < n →
      EvalLoose (comp b c) (comp b c ⫶ Γ.inp i ⫶ InterfaceCode.q q) (enc (f i q)) (steps i q) := by
    induction n with
    | zero => exact fun _ _ h => absurd h (Nat.not_lt_zero _)
    | succ n ih =>
      intro q hq hn k
      have smaller q' (o : (body i q).Asked (graph (f i)) q') : T i q' < n := by
        have paid := o.le_wp_on.trans (Laws.fn_graph ▸ cost i q hq)
        norm_cast at paid
        omega
      refine (((self _).andThen c k).loose.trans (((sim ⟨i, q, hq⟩).mono (le i q hq)).eval
        (r := fun q' => steps i q' + 10) (B := (2 * K i + s + 11) * T i q)
        (fun q' o => ⟨hf i q' (asks i q hq q' o), fun k => (steps_call ..).loose.trans ?_⟩) (out i q hq) ?_ k)).mono
        (by simp only [steps]; omega)
      · exact ih q' (asks i q hq q' o) (smaller q' o) k
      · rw [Nat.cast_mul]
        refine (wp_det_le_mul (Nat.cast_le.2 (by omega)) fun q => le_of_eq ?_).trans (mul_le_mul_right (cost i q hq) _)
        simp only [steps]
        push_cast; ring
  have time : PBd Γ fun i => steps i (x i) :=
    ((hs _).add (hK.add (((((PBd.const 2).mul hK).add (hs _)).add (.const 11)).mul hT))).add (.const 1)
  refine ⟨.of_loose ((Computes.const (comp b c)).cons (Computes.inp.cons hx.1)) (.const (comp b c ⫶ .nil)) time
    fun i => run i _ _ (ox i) (Nat.lt_succ_self _) .nil, hz.of_le fun i => ?_⟩
  have allowed := (mono_of_asked_both fun q o _ a (e : graph (f i) q a) => e ▸ hf i q (asks i _ (ox i) q o)).1
  exact (short ⟨i, _, ox i⟩ _ (allowed _ (out i _ (ox i)))).trans (short_le ..)

end QL
