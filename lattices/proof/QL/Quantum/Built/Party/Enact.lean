/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Tie.Given.Inside
public import QL.Quantum.Uniform.Template.Calls
public import QL.Quantum.Built.Party.Control
import QL.Quantum.Built.Party.Around
import QL.Prob.Uniform.Coins
import QL.Quantum.Uniform.Rules
public import QL.Quantum.Texts.Calls.Serves
import QL.Text.Alg.Law.Weights

/-! # Classical parties and efficient texts inside a template -/

public section

namespace QL

open Cryptography Caller Crypto Quantum

theorem Caller.Enacts.mono {W α : Type} {S : Interface} [InterfaceCode S] [Enc α] {r r' : ℕ} {E : Caller W r' α}
    {t : Text S α} {ε ε' : ℝ} {R : ∀ q, Caller W r (S.Answer q)} (h : E.Enacts t ε R) (le : ε ≤ ε') : E.Enacts t ε' R :=
  have ⟨ans, m, n, u, d, z, taped, rest⟩ := h
  ⟨ans, m, n, u, d, z, taped.imp_right (·.mono le), rest⟩

/-- A text that ends, with a known value. -/
theorem Alg.Meets.dist {S : Interface} {α : Type} {O : ∀ q, PMF (S.Answer q)} {ok} {t : Alg S α} {c e} {a : α}
    (h : Meets (Laws.one O).ans ok t c e (· = a)) : t.Dist (.one O) (.pure a) := by
  obtain ⟨μ, law⟩ := h.exists_dist (O := O)
  refine law.congr ((μ.bind_pure).symm.trans ((PMF.bind_congr_support fun b hb => ?_).trans (μ.bind_const _)))
  rw [h.sure b (law.out hb)]

/-! ## A classical party inside a template: the law -/

/-- Enough exchanges carry the party out. -/
theorem Caller.HasLaw.party {W : Type} [Fintype W] {φ : W → ℂ} {S : Interface} {α : Type} {r : ℕ}
    {ans : AllowedAnswers S} {R : ∀ q, Caller W r (S.Answer q)} {K : ∀ q, PMF (S.Answer q)} {d : S.Query}
    [InterfaceCode S] [Enc α] {u : List Bool → Text S α} {tape : Caller W 0 (List Bool)} {μ : PMF (List Bool)}
    {n : ℕ} (one : nsq φ = 1) (htape : tape.HasLaw φ μ) (idle : (R d).HasLaw φ (K d))
    (certain : ∀ x ∈ μ.support, (u x).Certain) (calls : ∀ x ∈ μ.support, (u x).party.CallsOn ans n)
    (asked : ∀ x ∈ μ.support, ∀ q, (u x).party.Asked ans q → (R q).HasLaw φ (K q) ∧ ∀ a ∈ (K q).support, ans q a) :
    (party u tape n d R).HasLaw φ (μ.bind fun x => ((u x).party.call K).map .inr) := by
  let ν := walkLaw (exchangeLaw u d K) (μ.map (·, []))
  have query s (hs : s.1 ∈ μ.support ∧ Along ans u s) q (e : (next u s).2 = .inl q) :=
    asked _ hs.1 q (hs.2.asked (certain _ hs.1) e)
  have along l : ∀ s ∈ (ν l).support, s.1 ∈ μ.support ∧ Along ans u s := by
    induction l with
    | zero =>
      intro s hs
      obtain ⟨x, hx, rfl⟩ := (PMF.mem_support_map_iff ..).1 hs
      exact ⟨hx, trivial, nofun⟩
    | succ l ih =>
      intro s hs
      obtain ⟨s', hs', hs⟩ := (PMF.mem_support_bind_iff ..).1 hs
      obtain ⟨a, ha, rfl⟩ := (PMF.mem_support_map_iff ..).1 hs
      refine ⟨(ih s' hs').1, (ih s' hs').2.exchange fun left => ?_⟩
      obtain ⟨q, e⟩ := Sum.isLeft_iff.1 left
      have sure := (query s' (ih s' hs') q e).2
      clear hs
      revert a
      rw [e]
      exact fun a ha _ => sure a ha
  have rounds := iter (S := fun _ => List Bool × History S) (n := n) (μ := fun l _ => ν l)
    (L := fun _ s => (exchange u d R s).shown fun s => enc (next u s)) (ν := fun _ _ => exchangeLaw u d K)
    ((htape.map (·, [])).shown fun s => enc (next u s)) one (fun l _ s hs => .shown (.map ?_ _) _) fun _ _ => rfl
  · have law : (ν n).map (fun s => (next u s).2) = μ.bind fun x => ((u x).party.call K).map .inr := by
      same_draws [show ν n = _ from walkLaw_bind ..] with x
      exact map_walkLaw_exchange (certain x hx) (calls x hx) fun q o => (asked x hx q o).2
    exact law ▸ rounds.map _
  · rcases e : (next u s).2 with q | _
    exacts [(query s (along l s hs) q e).1, idle]

/-! ## A classical party inside a template: the template -/

section
variable {S : Interface} {α : Type} {ans : AllowedAnswers S} {u : List Bool → Text S α} {d : S.Query}
  {ok : S.Query → Prop} {s : List Bool × History S}

private theorem ok_next (idle : ok d) (asks : ∀ q, (next u s).2 = .inl q → ok q) :
    ok ((next u s).2.elim id fun _ => d) := by
  rcases e : (next u s).2 with q | _
  exacts [asks q e, idle]

/-- After an exchange the history can occur, is longer by at most one, and has queries in `ok`. -/
private theorem after_exchange {l : ℕ} (good : ok ((next u s).2.elim id fun _ => d)) (along : Along ans u s)
    (length : s.2.length ≤ l) (asked : ∀ e ∈ s.2, ok e.1) {a} (ha : ans ((next u s).2.elim id fun _ => d) a) :
    let s' : List Bool × History S := (s.1, if (next u s).2.isLeft then ⟨_, a⟩ :: s.2 else s.2)
    Along ans u s' ∧ s'.2.length ≤ l + 1 ∧ ∀ e ∈ s'.2, ok e.1 := by
  refine ⟨along.exchange fun _ => ha, ?_, ?_⟩ <;> dsimp only <;> split
  exacts [Nat.succ_le_succ length, length.trans l.le_succ, List.forall_mem_cons.2 ⟨good, asked⟩, asked]

end

/-- The objects of `Y`, written together with their values under `f`. -/
private abbrev Noted {Y Z : Type} (f : Y → Z) : Type := Logged fun y => (f y, y)

private theorem Poly.noted {Γ : Ctx} {Y Z : Γ.ι → Type} [∀ i, Enc (Y i)] [∀ i, Enc (Z i)] {f : ∀ i, Y i → Z i}
    {P : ∀ i, Y i → Prop} :
    Poly (Γ.ext (fun i => Noted (f i)) P) (β := fun p => Z p.1 × Y p.1) fun p => (f p.1 p.2.1, p.2.1) :=
  Poly.var.of_enc fun _ => rfl

private theorem QCtx.Occ.noted {Q : QCtx} {Y Z : Q.all.ι → Type} [∀ j, Enc (Y j)] [∀ j, Enc (Z j)]
    {P : ∀ j, Y j → Prop} (h : Q.Occ Y P) {f : ∀ j, Y j → Z j}
    (hf : PBd (Q.all.ext Y P) fun p => leafCount (f p.1 p.2.1)) :
    Q.Occ (fun j => Noted (f j)) P :=
  have ⟨m, hm, short⟩ := (hf.add Poly.var.leafCount).of_ext h.small
  ⟨⟨m, hm, short⟩, fun j y y' occurs occurs' e => h.inj j y y' occurs occurs' (BinaryTree.cons.inj e).2⟩

/-- The tapes in `P₀` and the queries in `ok` occur; `R` answers the latter within `ans`. The party is run once: beside
the exchanges the circuit keeps the records, the next message and what `save` says. -/
theorem HCalls.party [HMode] [Phase] {Q : QCtx} {a o N N₀ c c₀ r n : Q.par.ι → ℕ} {S : Q.all.ι → Interface}
    [∀ j, InterfaceCode (S j)] [∀ j, InterfaceCode.Inj (S j)] [∀ j q, Enc.Injective ((S j).Answer q)]
    {β : Q.all.ι → Type} [∀ j, Enc (β j)] [∀ j, Enc.Injective (β j)] {ans : ∀ j, AllowedAnswers (S j)}
    {u : ∀ j, List Bool → Text (S j) (β j)} {P₀ : Q.all.ι → List Bool → Prop}
    {tape : ∀ (𝓑 : Plug) (_ : Q.all.ι), Caller 𝓑.T 0 (List Bool)} {ok : ∀ j, (S j).Query → Prop} {d : ∀ j, (S j).Query}
    {R : ∀ (𝓑 : Plug) j q, Caller 𝓑.T (r (Q.π j)) ((S j).Answer q)} (hn : PolyU Q.par n)
    (htape : HCalls Q a o N₀ c₀ (fun _ => 0) P₀ tape) {save : ∀ _, _ → List (ℕ × ℕ) × ℕ}
    (once : Stepwise Q.all (fun j => Along (ans j) (u j)) (fun j => next (u j)) save)
    (hd : Poly Q.all d) (idle : ∀ j, ok j (d j))
    (asks : ∀ j s q, P₀ j s.1 → Along (ans j) (u j) s → (next (u j) s).2 = .inl q → ok j q)
    (short : Small Q.all (fun j => (S j).Query) ok)
    (hR : HCalls (Q.ext (fun j => (S j).Query) ok) a o N c r (fun p => ans p.1 p.2.1) fun 𝓑 p => R 𝓑 p.1 p.2.1) :
    HCalls Q a o (fun i => N₀ i + 3 + n i * (N i + 10) + 1) (fun i => c₀ i + n i * c i) (fun i => 0 + n i * r i)
      (fun j m => ∃ s, (P₀ j s.1 ∧ Along (ans j) (u j) s ∧ s.2.length ≤ n (Q.π j) ∧ ∀ e ∈ s.2, ok j e.1) ∧
        m = (next (u j) s).2)
      fun 𝓑 j => party (u j) (tape 𝓑 j) (n (Q.π j)) (d j) (R 𝓑 j) := by
  have hQ := htape.ok
  let P j l (s : List Bool × History (S j)) :=
    P₀ j s.1 ∧ Along (ans j) (u j) s ∧ s.2.length ≤ l ∧ ∀ e ∈ s.2, ok j e.1
  have taped {j l s} (h : P j l s) : P₀ j s.1 := h.1
  have along {j l s} (h : P j l s) : Along (ans j) (u j) s := h.2.1
  have exchanges : Small Q.all (fun j => Σ q, (S j).Answer q) fun j e => ok j e.1 ∧ ans j e.1 e.2 :=
    short.sigma hR.occ.small
  let kept j s := (next (u j) s, save j s)
  have states {Q' : QCtx} {φ} (le : Q'.all.Le Q.all φ) {l} (hl : PBd Q'.all l) :
      Q'.Occ (fun j => Noted (kept (φ j))) fun j => P (φ j) (l j) :=
    (QCtx.Occ.of_small (((htape.occ.small.le le).prod ((exchanges.le le).list hl)).mono
      fun j s ⟨tape, along, length, asked⟩ => ⟨tape, length, fun e he => ⟨asked e he, along.2 e he⟩⟩)).noted
      (once.short.le (le.ext.cut .var fun p => along p.2.2))
  have start := (htape.map (Z := fun j => Noted (kept j)) (f := fun j x => (x, []))
    (((once.first Ctx.Le.refl.ext .var fun _ => ⟨trivial, nofun⟩).mk (Poly.var.mk .nil)).of_enc fun _ => rfl)
    (states .refl (.const 0)) fun _ _ h => ⟨h, ⟨trivial, nofun⟩, le_rfl, nofun⟩).shown
    (v := fun j s => enc (next (u j) s)) [false, false] fun _ _ _ => rfl
  let Q' := (Q.round n).ext (fun p => Noted (kept p.1)) fun p => P p.1 p.2.1.n
  have round : PBd (Q.round n).all fun p => p.2.1.n := (hQ.pbd hn.bd).weaken.of_le fun p => p.2.2.le
  have hQ' : Q'.Ok := (hQ.round n).ext (states Ctx.Le.refl.ext round).small
  let q (p : Q'.all.ι) := (next (u p.1.1) p.2.1).2.elim id fun _ => d p.1.1
  have held : Poly Q'.all (β := fun p => _ × List Bool × History (S p.1.1)) fun p => (kept p.1.1 p.2.1, p.2.1) :=
    .noted
  have now : Poly Q'.all fun p => (next (u p.1.1) p.2.1).2 := held.fst.fst.snd
  have hq : Poly Q'.all q := now.sum_elim .var hd.weaken⁺
  have good p : ok p.1.1 (q p) := ok_next (idle _) fun q => asks _ _ q (taped p.2.2) (along p.2.2)
  have answer := hR.via hQ' (φ₀ := fun p => p.1) (φ := fun p => ⟨p.1.1, q p, good p⟩)
    ⟨fun _ => rfl, Ctx.Le.refl.ext, Ctx.Le.refl.ext.ext.cut hq good⟩ (R' := fun 𝓑 p => R 𝓑 p.1.1 (q p))
  have later := states (Q' := Q') Ctx.Le.refl.ext⁺ (round.weaken.add (.const 1))
  have step := (HCalls.map (Q := Q') answer (Z := fun p => Noted (kept p.1.1))
    (f := fun p a => (p.2.1.1, if (next (u p.1.1) p.2.1).2.isLeft then ⟨_, a⟩ :: p.2.1.2 else p.2.1.2)) ?_ later
    ?_).shown (v := fun p s => enc (next (u p.1.1) s)) [false, false] fun _ _ _ => rfl
  · have all := start.iter (P := P) (S := fun j _ => Noted (kept j)) (N' := fun i => N i + 2) (c' := c)
      (L := fun 𝓑 j _ s => (exchange (u j) (d j) (R 𝓑 j) s).shown fun s => enc (next (u j) s)) hn hR.regs step
      (states Ctx.Le.refl.ext (round.add (.const 1)))
    have message : Poly (Q.all.ext (fun j => Noted (kept j)) fun j => P j (n (Q.π j)))
        fun p => (next (u p.1) p.2.1).2 := (Poly.noted (f := kept)).fst.fst.snd
    have last := all.map (f := fun j s => (next (u j) s).2) message (.of_small (all.occ.small.image message))
      fun j s h => ⟨s, h, rfl⟩
    exact last.mono (.const 1) (fun i => by nlinarith) fun _ => le_rfl
  · let Δ := Q'.all.ext (fun p => (S p.1.1).Answer (q p)) fun p => ans p.1.1 (q p)
    let j (p : Δ.ι) : Q.all.ι := p.1.1.1
    let state (p : Δ.ι) : List Bool × History (S (j p)) := p.1.2.1
    let longer (p : Δ.ι) : List Bool × History (S (j p)) := ((state p).1, ⟨_, p.2.1⟩ :: (state p).2)
    let Asks (p : Δ.ι) := (next (u (j p)) (state p)).2.isLeft = true
    have asking : Poly Δ Asks := now.weaken.sum_isLeft.eq_true
    have before : Poly Δ (β := fun p => _ × List Bool × History (S (j p))) fun p => (kept (j p) (state p), state p) :=
      held.weaken
    have after : Poly Δ longer := before.snd.fst.mk ((Poly.exchange hq.weaken .var).cons before.snd.snd)
    have answered (p : Δ.ι) (asks : Asks p) : Along (ans (j p)) (u (j p)) (longer p) := by
      have exchanged := (along p.1.2.2).exchange fun _ => p.2.2
      rwa [ite_eq_left asks] at exchanged
    have resumed : Poly (Δ.sub Asks) fun p => kept (j p.1) (longer p.1) :=
      once.later Ctx.Le.refl.ext⁺ (fun p => answered p.1 p.2) before.fst.snd.weakenSub Poly.var.weakenSub
    exact (Poly.ite (Γ := Δ) asking (b := fun p => (kept (j p) (longer p), longer p)) (resumed.mk after.weakenSub)
      before.weakenSub).of_enc fun p => by split <;> rfl
  · intro p a ha
    obtain ⟨tape, along, length, asked⟩ := p.2.2
    exact ⟨tape, after_exchange (good p) along length asked ha⟩

/-! ## An efficient text inside a template, and as a unit -/

open Common Process

section
variable {W α : Type} {S : Interface} {ans : AllowedAnswers S}

/-- What each round preserves holds in all basis states. -/
private theorem out_iter {r r' : ℕ} {A : ℕ → Type} {R : Caller W r (A 0)} {L : ∀ l, A l → Caller W r' (A (l + 1))}
    (P : ∀ l, A l → Prop) (start : ∀ x, P 0 (R.out x)) (round : ∀ l s, P l s → ∀ x, P (l + 1) ((L l s).out x)) (n x) :
    P n ((R.iter L n).out x) := by
  induction n with
  | zero => exact start x
  | succ n ih => exact round n _ (ih x.1) x.2

/-- Records are answered at once. -/
private theorem call_party (t : Text S α) (K) :
    t.party.call K = t.call (S := S ⊞ markSig) (Sum.rec K fun _ => .pure ()) := by
  rw [party_eq_subst, call_subst]
  exact congrArg (call · t) (funext fun | .inl _ => call_query .. | .inr _ => rfl)

theorem Cryptography.Process.Taped.tv_call {t : Text S α} {ε m u} (h : t.Taped ans ε m u) {K : ∀ q, PMF (S.Answer q)}
    (sure : ∀ q, t.party.Asked ans q → ∀ a ∈ (K q).support, ans q a) :
    ((Cryptography.coins m).bind fun ω => (u ω).party.call K).totalVariation (t.party.call K) ≤ ε := by
  simp only [call_party, ← call_draw]
  refine h.2.call ?_
  rintro (q | v) asked a ha
  exacts [sure q (asked_party.2 asked) a ha, trivial]

/-- Whatever the basis state, the output is the message after a history that can occur. -/
private theorem exists_out_party [InterfaceCode S] [Enc α] {r : ℕ} {u : List Bool → Text S α} {d : S.Query}
    {R : ∀ q, Caller W r (S.Answer q)} {ok : S.Query → Prop} {m n : ℕ} (idle : ok d)
    (asks : ∀ s q, Along ans u s → (next u s).2 = .inl q → ok q) (sure : ∀ q, ok q → ∀ s, ans q ((R q).out s)) (x) :
    ∃ s, (s.1.length = m ∧ Along ans u s ∧ s.2.length ≤ n ∧ ∀ e ∈ s.2, ok e.1) ∧
      (Caller.party u ((Caller.of (.coins m)).map .ofFn) n d R).out x = (next u s).2 := by
  refine ⟨_, out_iter (A := fun _ => List Bool × History S)
    (fun l s => s.1.length = m ∧ Along ans u s ∧ s.2.length ≤ l ∧ ∀ e ∈ s.2, ok e.1)
    (fun _ => ?_) ?_ n x, rfl⟩
  · exact ⟨List.length_ofFn, ⟨trivial, nofun⟩, le_rfl, nofun⟩
  rintro l s ⟨tape, along, length, asked⟩ y
  have good := ok_next idle fun q => asks s q along
  exact ⟨tape, after_exchange good along length asked (sure _ good y)⟩

end

/-- The text `t`, which asks at most `k` times, is carried out by a template; the queries in `ok` are answered by `R`.
The tape, the number of exchanges and the set `P` of outputs do not depend on the circuits that answer. -/
theorem HCalls.enacts {Q : QCtx} {a o N c r : Q.par.ι → ℕ} {S : Q.all.ι → Interface} [∀ j, InterfaceCode (S j)]
    [∀ j, InterfaceCode.Inj (S j)] [∀ j q, Enc.Injective ((S j).Answer q)] {β : Q.all.ι → Type} [∀ j, Enc (β j)]
    [∀ j, Enc.Injective (β j)] {ex : Q.all.ι → Bool} {ans : ∀ j, AllowedAnswers (S j)} {t : ∀ j, Text (S j) (β j)}
    {L : Q.all.ι → ℕ} {ok : ∀ j, (S j).Query → Prop} {d : ∀ j, (S j).Query} {z : ∀ j, β j}
    {R : ∀ (𝓑 : Plug) j q, Caller 𝓑.T (r (Q.π j)) ((S j).Answer q)} [HMode] (hQ : Q.Ok) (ht : EffT Q.all ex ans t)
    (hL : PolyU Q.all L) (hd : Poly Q.all d)
    (hz : Poly Q.all z) (idle : ∀ j, ok j (d j)) (asks : ∀ j q, (t j).party.Asked (ans j) q → ok j q)
    (short : Small Q.all (fun j => (S j).Query) ok) (k : ℕ∞) (few : ∀ n : ℕ, k = n → ∀ j, (t j).party.CallsOn (ans j) n)
    (hR : HCalls (Q.ext (fun j => (S j).Query) ok) a o N c r (fun p => ans p.1 p.2.1) fun 𝓑 p => R 𝓑 p.1 p.2.1) :
    ∃ (m n : Q.par.ι → ℕ) (u : ∀ j, List Bool → Text (S j) (β j)) (P : ∀ j, β j → Prop), PolyU Q.par n ∧
      (∀ i, n i ≤ k) ∧ HCalls Q a o (fun i => 7 + n i * (N i + 10)) (fun i => n i * c i) (fun i => 0 + n i * r i) P
        (fun 𝓑 j => enact (u j) (m (Q.π j)) (n (Q.π j)) (d j) (z j) (R 𝓑 j)) ∧
      ∀ j (W : Type) (r : ℕ) (R : ∀ q, Caller W r ((S j).Answer q)),
        let E := enact (u j) (m (Q.π j)) (n (Q.π j)) (d j) (z j) R
        ((∀ q, ok j q → ∀ s, ans j q ((R q).out s)) → E.Enacts (t j) (err (ex j) (L j)) R ∧ ∀ s, P j (E.out s)) ∧
        ∀ [Fintype W] (φ : W → ℂ) (K : ∀ q, PMF ((S j).Answer q)), nsq φ = 1 →
          (∀ q, ok j q → (R q).HasLaw φ (K q) ∧ ∀ y ∈ (K q).support, ans j q y) →
            ∃ μ, E.HasLaw φ μ ∧ μ.totalVariation ((t j).party.call K) ≤ err (ex j) (L j) := by
  obtain ⟨bound, u, save, hbound, once, spec⟩ := ht.exists_taped hQ.inp
    (fun _ hn => have ⟨_, hm, le⟩ := hQ.exists_le hn; ⟨_, hQ.poly hm, le⟩) hL
  obtain ⟨m, hm, le⟩ := hQ.exists_le hbound
  have taped j : (t j).Taped (ans j) (err (ex j) (L j)) (m (Q.π j)) (u j) := (spec j).1 _ (le j)
  obtain ⟨n, hn, within, calls⟩ : ∃ n : Q.par.ι → ℕ, PolyU Q.par n ∧ (∀ i, n i ≤ k) ∧
      ∀ j ω, (u j ω).party.CallsOn (ans j) (n (Q.π j)) := by
    induction k with
    | top => exact ⟨m, hm, fun _ => le_top, fun j ω => ((spec j).2 ω).1.le (le j)⟩
    | coe n =>
      exact ⟨fun _ => n, .un_const n, fun _ => le_rfl, fun j ω => costsOn_iff_next.2 fun l q next =>
        costsOn_iff_next.1 (few n rfl j) l q (((spec j).2 ω).2 l _ next)⟩
  have known j ω q (o : (u j ω).party.Asked (ans j) q) : ok j q :=
    have ⟨l, o⟩ := asked_iff_next.1 o
    asks j q (asked_iff_next.2 ⟨l, ((spec j).2 ω).2 l _ o⟩)
  have next j s q (along : Along (ans j) (u j) s) e : ok j q := known j _ q (along.asked ((taped j).1 _) e)
  have bits : Small Q.all (fun j => Fin (m (Q.π j)) → Bool) ⊤ := QCtx.Reg.pi (.fin (hQ.poly hm)) .bool
  have tape := (HCalls.of (a := a) (o := o) (.coins hQ hm) (.of_small bits) fun _ _ _ => trivial).map
    (P' := fun j ω => ω.length = m (Q.π j)) (f := fun _ => List.ofFn) Poly.var.ofFn_fun
    (.of_small ((bits.image (f := fun _ => List.ofFn) Poly.var.ofFn_fun).mono fun j ω e =>
      ⟨padTo _ ω, trivial, by simp [ofFn_padTo e.le, e]⟩)) fun _ _ _ => List.length_ofFn
  have party := HCalls.party hn tape once hd idle (fun j s q _ => next j s q) short hR
  have output {P} : Poly (Q.all.ext (fun j => (S j).Query ⊕ β j) P) fun p => p.2.1.elim (fun _ => z p.1) id :=
    Poly.var.sum_elim hz.weaken⁺ .var
  refine ⟨m, n, u, _, hn, within,
    (party.map output (.of_small (party.occ.small.image output)) fun _ y hy => ⟨y, hy, rfl⟩).mono (.const 1)
    (fun i => by omega) fun i => by omega, fun j W r R => ⟨fun sure => ⟨⟨_, _, _, _, _, _, taped j,
      fun ω _ _ => (calls j ω).length_le, fun q o => sure q (asks j q o), rfl,
      .rfl⟩, fun s => ⟨_, exists_out_party (idle j) (next j) sure s, rfl⟩⟩, fun φ K one laws => ?_⟩⟩
  have fair : ((Caller.of (.coins (m (Q.π j))) : Caller W 0 _).map .ofFn).HasLaw φ (Cryptography.coins (m (Q.π j))) :=
    coins_eq_uniform _ ▸ (HasLaw.of (.coins _)).map _
  refine ⟨_, (HasLaw.party one fair (laws _ (idle j)).1 (fun ω _ => (taped j).1 ω) (fun ω _ => calls j ω)
    fun ω _ q o => laws q (known j ω q o)).map _, le_of_eq_of_le ?_
      ((taped j).tv_call fun q o => (laws q (asks j q o)).2)⟩
  simp only [PMF.map_bind, PMF.map_comp]
  exact congrArg (PMF.totalVariation · _) (congrArg _ (funext fun _ => PMF.map_id _))

/-! ### Queries to the given circuit -/

/-- The box as an oracle; `rd` reads the answer off the output bits. -/
@[expose]
noncomputable def HBox.answer {a o : ℕ} (β : HBox a o) {I O : Type} [Enc I] (rd : List Bool → Option O) (x : I) :
    PMF (Option O) :=
  if (bitsOf x).length ≤ a then (β.law (padTo a (bitsOf x))).map fun y => rd (.ofFn y) else .pure none

theorem Caller.HasLaw.answer {a o : ℕ} (β : HBox a o) {I O : Type} [Enc I] (rd : List Bool → Option O) (x : I) :
    (((Plug.single β).socket a o).answer rd x).HasLaw (W := β.W) β.adv (β.answer rd x) := by
  have law := (HasLaw.run β (padTo a (bitsOf x))).map fun y => if (bitsOf x).length ≤ a then rd (.ofFn y) else none
  unfold HBox.answer Socket.answer
  unfold padTo at *
  split
  · simpa only [‹_›, ite_true] using law
  · simpa only [‹¬_›, ite_false, PMF.map_const'] using law

/-- The answers that can be read off `o` bits. -/
@[expose] def Readable {O : Type} (o : ℕ) (rd : List Bool → Option O) (y : Option O) : Prop :=
  y = none ∨ ∃ l : Fin o → Bool, y = rd (.ofFn l)

theorem HCalls.answer [HMode] {Q : QCtx} {a o : Q.par.ι → ℕ} {I O : Q.all.ι → Type} [∀ j, Enc (I j)] [∀ j, Enc (O j)]
    [∀ j, Enc.Injective (O j)] {rd : ∀ j, List Bool → Option (O j)} {x : ∀ j, I j} (hQ : Q.Ok) (ha : PolyU Q.par a)
    (ho : PolyU Q.par o) (hrd : Poly (Q.all.all fun _ => List Bool) fun p => rd p.1 p.2.1) (hx : Poly Q.all x) :
    HCalls Q a o (fun _ => 4) (fun _ => 1) (fun _ => 1) (fun j => Readable (o (Q.π j)) (rd j))
      fun 𝓑 j => (𝓑.socket (a (Q.π j)) (o (Q.π j))).answer (rd j) (x j) := by
  have bits : Small Q.all (fun j => Fin (o (Q.π j)) → Bool) ⊤ := QCtx.Reg.pi (.fin (hQ.poly ho)) .bool
  have read : Poly (Q.all.ext (fun j => Fin (o (Q.π j)) → Bool) ⊤) fun p => rd p.1 (.ofFn p.2.1) :=
    hrd.feed (f := rd) Ctx.Le.refl.ext Poly.var.ofFn_fun fun _ => trivial
  refine (HCalls.run hQ ha ho (.pad_bits (hQ.poly ha) hx.bitsOf)).map
    (.ite (hx.bitsOf.list_length.nat_le (PolyU.toPoly (hQ.poly ha))).weaken read.weakenSub .none)
    (.of_small ((Poly.none.small.or (bits.image read)).mono fun _ _ => Or.imp_right fun ⟨l, e⟩ => ⟨l, trivial, e⟩))
    fun j y _ => ?_
  split
  exacts [.inr ⟨y, rfl⟩, .inl rfl]

/-! ### A text with queries to the given circuit, as a unit -/

variable [HMode] {Γ : Ctx} {a o b L : Γ.ι → ℕ} {I O X Y : Γ.ι → Type} [∀ i, Enc (I i)] [∀ i, Enc.Injective (I i)]
  [∀ i, Enc (O i)] [∀ i, Enc.Injective (O i)] [∀ i, Enc (X i)] [∀ i, Enc.Injective (X i)] [∀ i, Dec (X i)]
  [∀ i, Enc (Y i)] [∀ i, Enc.Injective (Y i)] {rd : ∀ i, List Bool → Option (O i)}
  {D : ∀ i, X i → Text (functionInterface (I i) (Option (O i))) (Y i)} {d : ∀ i, I i} {x₀ : ∀ i, X i} {z : ∀ i, Y i}
  (hΓ : (QCtx.of Γ).Ok) (ha : PolyU Γ a) (ho : PolyU Γ o) (hb : PolyU Γ b)
  (hL : PolyU Γ L) (hrd : Poly (Γ.all fun _ => List Bool) fun p => rd p.1 p.2.1)
include hΓ ha ho hb hL hrd

/-- The text `D i x`, whose queries are `ok`, as a unit for all inputs `x` of at most `b i` bits: the circuit with
measurements `R i 𝓢` enacts it, and the unit is its purification. The output `y` is written as `out i y` and read by
`back i`. If the text asks at most `k` times, there are at most `k` copies. -/
theorem exists_enactingOn {Z : Γ.ι → Type} [∀ i, Enc (Z i)] [∀ i, Enc.Injective (Z i)] {out : ∀ i, Y i → Option (Z i)}
    {back : ∀ i, List Bool → Y i} {ok : ∀ i, I i → Prop} {ex : Bool} (short : Small Γ I ok) (hd : Poly Γ d)
    (idle : ∀ i, ok i (d i)) (asks : ∀ i x ans q, (D i x).party.Asked ans q → ok i q) (dec : PolyDec Γ X)
    (hx₀ : Poly Γ x₀) (hz : Poly Γ z) (hout : Poly (Γ.all Y) fun p => out p.1 p.2.1)
    (inv : ∀ i y m, reading (.ofFn (writeOut m (out i y))) = out i y → back i (.ofFn (writeOut m (out i y))) = y)
    (hD : EffT (Γ.all X) (fun _ => ex) (fun p _ => Readable (o p.1) (rd p.1)) fun p => D p.1 p.2.1) (k : ℕ∞)
    (few : ∀ n : ℕ, k = n → ∀ i x, (D i x).party.Calls n) :
    ∃ (a' o' r : Γ.ι → ℕ) (R : ∀ i ⦃a o⦄ (𝓢 : Socket a o), (Fin (a' i) → Bool) → Caller 𝓢.W (r i) (Fin (o' i) → Bool))
      (U : ∀ i, HUnit (a' i) (o' i)), PolyU Γ a' ∧ PolyU Γ o' ∧ Poly Γ U ∧ PBd Γ (fun i => (U i).cost) ∧
      ∀ i, ∃ wf : (U i).WF (a i) (o i), Builds (a i) (o i) (purification (R i)) (U i) ∧
        ((U i).calls ≤ r i ∧ (U i).r = r i ∧ r i ≤ k) ∧
        (∀ x : X i, leafCount x ≤ b i → (bitsOf x).length ≤ a' i) ∧ ∀ x, leafCount x ≤ b i →
        (∀ 𝓢 : Socket (a i) (o i), Enacts ((R i 𝓢 (padTo (a' i) (bitsOf x))).map fun y =>
          back i (.ofFn y)) (D i x) (err ex (L i)) (𝓢.answer (rd i))) ∧
        ∀ β, ((((U i).box wf β).law (padTo (a' i) (bitsOf x))).map fun y => back i (.ofFn y)).totalVariation
          ((D i x).party.call (β.answer (rd i))) ≤ err ex (L i) := by
  let Q := (QCtx.of Γ).ext (fun i => Fin (2 * b i) → Bool) ⊤
  have ha' : PolyU Γ fun i => 2 * b i := (Poly.un_const 2).un_mul hb
  have hQ : Q.Ok := hΓ.ext (QCtx.Reg.pi (Q := .of Γ) (.fin ha') .bool)
  let input i (w : Fin (2 * b i) → Bool) : X i := (reading (true :: .ofFn w)).getD (x₀ i)
  have hinput : Poly Q.all fun p => input p.1 p.2.1 :=
    (Poly.reading dec.weaken ((Poly.const true).cons Poly.var.ofFn_fun)).option_getD hx₀.weaken
  have decodes i x (hx : leafCount x ≤ b i) : input i (padTo _ (bitsOf x)) = x := by
    have fits : (bitsOf x).length ≤ 2 * b i := by have := length_bitsOf x; omega
    simp only [input, ofFn_padTo fits]
    rw [(reading_eq_some (y := x)).2 ((List.prefix_cons_inj _).2 (List.prefix_append ..)), Option.getD_some]
  have queries i : InterfaceCode.Inj (functionInterface (I i) (Option (O i))) := ⟨Enc.Injective.inj (α := I i)⟩
  obtain ⟨tape, n, u, P, hn, within, calls, spec⟩ := HCalls.enacts
    (Q := (QCtx.of Γ).ext (fun i => Fin (2 * b i) → Bool) ⊤) (S := fun p => functionInterface (I p.1) (Option (O p.1)))
    (ans := fun p _ => Readable (o p.1) (rd p.1)) (ok := fun p => ok p.1) (a := a) (o := o) (r := fun _ => 1)
    (R := fun 𝓑 p => (𝓑.socket (a p.1) (o p.1)).answer (rd p.1)) hQ
    (hD.le (Ctx.Le.refl.ext.cut hinput fun _ => trivial)) hL.weaken hd.weaken hz.weaken (fun _ => idle _)
    (fun _ => asks _ _ _) short.weaken k
    (fun n e _ => (few n e ..).costsOn)
    (.answer (Q := Q.ext _ _) (rd := fun p => rd p.1.1) (hQ.ext short.weaken) ha ho
      (hrd.le Ctx.Le.refl.ext.ext.all) .var)
  have written : Poly (Q.all.ext (fun p => Y p.1) P) fun p => out p.1.1 p.2.1 := hout.le Ctx.Le.refl.ext.all
  have outputs : Small Q.all (fun p => Y p.1) P := calls.occ.small
  obtain ⟨m, hm, small⟩ := outputs.image (f := fun p : Q.all.ι => out p.1) written
  obtain ⟨s, hs, le⟩ := hQ.exists_le hm
  have ho' : PolyU Γ fun i => 2 * s i := (Poly.un_const 2).un_mul hs
  have reads (p : Q.all.ι) y (hy : P p y) : back p.1 (.ofFn (writeOut (2 * s p.1) (out p.1 y))) = y :=
    inv _ _ _ (reading_writeOut fun _ e => Nat.mul_le_mul_left 2
      ((Nat.le_add_left ..).trans ((small p _ ⟨y, hy, e.symm⟩).trans (le p))))
  let R i ⦃a o⦄ (𝓢 : Socket a o) (w : Fin (2 * b i) → Bool) :=
    (enact (u ⟨i, w, trivial⟩) (tape i) (n i) (d i) (z i) (𝓢.answer (rd i))).map fun y => writeOut (2 * s i) (out i y)
  obtain ⟨U, hU, ⟨m', hm', cost⟩, units⟩ := HCalls.purified (R := R) (calls.map (P' := ⊤)
    (.pad_bits ho'.weaken⁺ (written.option_elim .nil ((Poly.const true).cons (Poly.val_prefixCode Poly.var.enc))))
    (.of_small (QCtx.Reg.pi (Q := Q) (.fin ho'.weaken) .bool)) fun _ _ _ => trivial) hΓ ha' ho'
  refine ⟨_, _, _, R, U, ha', ho', hU, .of_le ?_ cost, fun i => ?_⟩
  · exact ((((PBd.const 7).add (hn.bd.mul (.const _))).add (.const 1)).add (.const 1)).mul hm'
  obtain ⟨wf, ⟨copies, registers⟩, builds, law⟩ := units i
  refine ⟨wf, builds, ⟨copies.trans (Nat.le_add_left ..), registers, by simpa using within i⟩,
    fun x hx => by have := length_bitsOf x; omega, fun x hx => ?_⟩
  have text := spec ⟨i, padTo _ (bitsOf x), trivial⟩
  dsimp only at text
  rw [decodes i x hx] at text
  have sure (𝓢 : Socket (a i) (o i)) := (text _ _ (𝓢.answer (rd i))).1 fun q _ s => by
    dsimp only [Socket.answer, Caller.map]
    split
    exacts [.inr ⟨_, rfl⟩, .inl rfl]
  have read (𝓢 : Socket (a i) (o i)) : ((R i 𝓢 (padTo _ (bitsOf x))).map fun y => back i (.ofFn y)) =
      enact (u ⟨i, padTo _ (bitsOf x), trivial⟩) (tape i) (n i) (d i) (z i) (𝓢.answer (rd i)) :=
    congrArg (Caller.mk _ _) (funext fun s => reads _ _ ((sure 𝓢).2 s))
  refine ⟨fun 𝓢 => read 𝓢 ▸ (sure 𝓢).1, fun β => ?_⟩
  obtain ⟨μ, enacted, near⟩ := (text β.W _ (((Plug.single β).socket (a i) (o i)).answer (rd i))).2 β.adv
    (β.answer (rd i)) β.nsq_adv fun q _ => ⟨.answer β _ q, fun y hy => by
      unfold HBox.answer at hy
      split at hy
      · exact have ⟨l, _, e⟩ := (PMF.mem_support_map_iff ..).1 hy; .inr ⟨l, e.symm⟩
      · exact .inl (by simpa using hy)⟩
  have spelt := enacted.map fun y => writeOut (2 * s i) (out i y)
  have recovered := spelt.map fun y => back i (.ofFn y)
  rw [law β _ _ spelt, recovered.unique (read _ ▸ enacted :)]
  exact near

/-- `exists_enactingOn` if all queries are short; the output is written as it is. -/
theorem exists_enacting (short : Small Γ I ⊤) (hd : Poly Γ d) (dec : PolyDec Γ X) (hx₀ : Poly Γ x₀) (hz : Poly Γ z)
    (hD : EffT (Γ.all X) (fun _ => false) (fun _ => ⊤) fun p => D p.1 p.2.1) (k : ℕ∞)
    (few : ∀ n : ℕ, k = n → ∀ i x, (D i x).party.Calls n) :
    ∃ (a' o' r : Γ.ι → ℕ) (R : ∀ i ⦃a o⦄ (𝓢 : Socket a o), (Fin (a' i) → Bool) → Caller 𝓢.W (r i) (Fin (o' i) → Bool))
      (U : ∀ i, HUnit (a' i) (o' i)), PolyU Γ a' ∧ PolyU Γ o' ∧ Poly Γ U ∧ PBd Γ (fun i => (U i).cost) ∧
      ∀ i, ∃ wf : (U i).WF (a i) (o i), Builds (a i) (o i) (purification (R i)) (U i) ∧
        ((U i).calls ≤ r i ∧ (U i).r = r i ∧ r i ≤ k) ∧
        (∀ x : X i, leafCount x ≤ b i → (bitsOf x).length ≤ a' i) ∧ ∀ x, leafCount x ≤ b i →
        (∀ 𝓢 : Socket (a i) (o i), Enacts ((R i 𝓢 (padTo (a' i) (bitsOf x))).map fun y =>
          (reading (.ofFn y)).getD (z i)) (D i x) (1 / 2 ^ L i) (𝓢.answer (rd i))) ∧
        ∀ β, ((((U i).box wf β).law (padTo (a' i) (bitsOf x))).map fun y =>
          (reading (.ofFn y)).getD (z i)).totalVariation
          ((D i x).party.call (β.answer (rd i))) ≤ 1 / 2 ^ L i :=
  exists_enactingOn hΓ ha ho hb hL hrd (out := fun _ => some) (back := fun i y => (reading y).getD (z i)) short hd
    (fun _ => trivial) (fun _ _ _ _ _ => trivial) dec hx₀ hz Poly.var.some (fun _ _ _ e => by rw [e]; rfl)
    (hD.anti fun _ y _ _ => by cases y <;> trivial) k few

end QL
