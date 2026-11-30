/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Crypto.Asm.Near
public import Crypto.Asm.Positions
public import Crypto.Asm.Runs
public import Crypto.Machine.Host
public import Mathlib.Data.ENat.Lattice
import Crypto.Words.Memory

/-! # Wherever code is emitted, the machine goes over it as the code runs -/

namespace Crypto.Asm

open Prog (Store hostCost)
open ITree Crypto.Comp

variable {Ω Ξ Ω' Ξ' : Type} {Θ : QSig Ω Ξ} {p : Prices Ω Ξ} {P rest : Prog Ω Ξ} {w pc : ℕ} {α β : Type} {tot : Prop}

/-- Fixed along a run: the pool, what is written, the first store and a bound on its addresses. -/
public structure Setting : Type where
  pool : Pool
  regs : Finset (ℕ ⊕ ℕ)
  cells : Set ℕ
  first : Store
  top : ℕ∞

namespace Setting

variable (X : Setting) {n₀ n m₀ m : ℕ} {h : ℕ∞} {D E : Store} {δ : Cost}

/-- The stores that `n` steps can reach. -/
public abbrev Near (n : ℕ) (D : Store) : Prop := Asm.Near X.regs X.cells X.first (X.top + 2 ^ 64 * n) D

/-- Their largest footprint. -/
@[expose] public noncomputable def peak (n : ℕ) : ℕ∞ := ⨆ D, ⨆ _ : X.Near n D, D.fp

variable {X}

public theorem Near.later (hD : X.Near n D) {n' : ℕ} (hn : n ≤ n') : X.Near n' D := hD.mono (by gcongr)

public theorem Near.add (hD : X.Near n D) {n' : ℕ} : X.Near (n + n') D := hD.later (Nat.le_add_right ..)

public theorem Near.fp_le (hD : X.Near n D) : D.fp ≤ X.peak n + h := le_add_right (le_iSup₂_of_le D hD le_rfl)

theorem peak_mono {n' : ℕ} (hn : n ≤ n') : X.peak n ≤ X.peak n' :=
  iSup₂_le fun D hD => le_iSup₂_of_le D (hD.later hn) le_rfl

public theorem peak_le {T k : ℕ} {A : Finset ℕ} (top : X.top ≤ T) (cells : X.cells ⊆ A) (hk : k ≤ n) :
    X.peak k ≤ (X.first.fp + spaceBound X.regs (T + 2 ^ 64 * n) A : ℕ) := by
  refine iSup₂_le fun D hD => Nat.cast_le.2 (Asm.Near.fp_le
    { hD with mem v hv := hD.mem v (mt (@cells v) hv) } fun a _ => Nat.cast_le.1 ((hD.bound a).trans ?_))
  push_cast
  gcongr
  norm_num

public theorem Near.atom (hD : X.Near n D) {u : Prog.Atom} (hu : dest u ⊆ X.regs)
    (hm : Tame X.cells (X.top + 2 ^ 64 * n) D u) : X.Near (n + u.cost D) (u.act D) := by
  have : X.Near (n + 1) (u.act D) := by simpa [Near, mul_add, add_assoc] using Asm.Near.atom hD hu hm
  exact this.later (by cases u <;> simp [Prog.Atom.cost, Prog.wt_eq])

variable (X)

/-- From time `n₀` the code took time `n` (`m - m₀` in prices); the machine spent `δ` up to `E`. -/
public structure Spent (n₀ m₀ : ℕ) (h : ℕ∞) (n m : ℕ) (δ : Cost) (E : Store) : Prop where
  loaded : X.pool.Loaded E
  near : X.Near (n₀ + n) E
  steps : δ.steps + m = m₀ + n
  space : δ.space ≤ X.peak (n₀ + n) + h

/-- The setting allows for the code `c` to run inside `M`. -/
public structure Allows (M : WriteSet) {r : Role} (c : Code Ω Ξ r) : Prop where
  cells : M.mem ⊆ X.cells
  top : M.hosted = ⊤ → X.top = ⊤
  pool : c.pool ⊆ X.pool
  regs : c.dests ⊆ X.regs

variable {X}

public theorem Spent.add {n' m' : ℕ} {δ' : Cost} (h₁ : X.Spent n₀ m₀ h n m δ D) (h₂ : X.Spent (n₀ + n) m h n' m' δ' E) :
    X.Spent n₀ m₀ h (n + n') m' (δ + δ') E :=
  ⟨h₂.loaded, Nat.add_assoc .. ▸ h₂.near, by have := h₁.steps; have := h₂.steps; simp; omega, by
    rw [Cost.add_space, Nat.mono_cast.map_max, ← Nat.add_assoc]
    exact max_le (h₁.space.trans (add_le_add_left (peak_mono (Nat.le_add_right ..)) _)) h₂.space⟩

/-- One instruction of `n` steps and price `c`, executed in `D`. -/
public theorem Spent.step (hD : X.Near n₀ D) (hl : X.pool.Loaded E) (c : ℕ) (hE : X.Near (n₀ + (n + c)) E) :
    X.Spent n₀ m₀ h (n + c) (m₀ + c) ⟨n, D.fp⟩ E :=
  ⟨hl, hE, by simp; omega, hD.add.fp_le⟩

/-- The run of an answer and its return. -/
theorem Spent.ret (hs : X.Spent n₀ m₀ h n m δ E) : X.Spent n₀ m₀ h (n + 1) m (δ + ⟨0, E.fp⟩ + ⟨1, 0⟩) E := by
  have := hs.add (.step (n := 1) (c := 0) hs.near hs.loaded hs.near.add)
  exact ⟨this.loaded, this.near, by simpa using this.steps, by simpa using this.space⟩

/-- A price is paid without a step. -/
theorem Spent.price (hl : X.pool.Loaded E) (hE : X.Near n₀ E) (c : ℕ) : X.Spent n₀ m₀ h c (m₀ + c) 0 E :=
  ⟨hl, hE.add, Nat.zero_add _, zero_le⟩

/-- Steps that were not taken are counted. -/
theorem Spent.later {n' : ℕ} (hs : X.Spent n₀ m₀ h n m δ E) (le : n ≤ n') :
    X.Spent n₀ m₀ h n' m (δ + ⟨n' - n, 0⟩) E :=
  ⟨hs.loaded, hs.near.later (by omega), by have := hs.steps; simp; omega,
    by simpa using hs.space.trans (add_le_add_left (peak_mono (by omega)) _)⟩

end Setting

open Setting

section
variable {D : Store} {t : Comp Θ β} {R : β → Store → Cost → Prop}

public theorem runs_done {c : Code Ω Ξ} (hP : P.drop pc = c.emit pc .nil) {b : β} (h : R b D ⟨0, D.fp⟩) :
    P.Runs Θ w (pc + c.size) D (.done b) R tot :=
  .done (by rw [Prog.at?_eq, drop_code hP]; rfl) h

end

/-- A jump. -/
theorem runs_test {X : Setting} {t : Test} {l n₀ : ℕ} {D : Store} (hP : P.drop pc = t.emit l rest)
    (hp : t.pool ⊆ X.pool) (hl : X.pool.Loaded D) (hD : X.Near n₀ D) (m₀ : ℕ) (h : ℕ∞) {s : Comp Θ β}
    {R : β → Store → Cost → Prop} (hk : ∀ δ pc', X.Spent n₀ m₀ h t.size m₀ δ D → (t.Holds (decode D) → pc' = l) →
      (¬t.Holds (decode D) → pc' = pc + t.size) → P.Partly Θ w pc' D s (after δ R)) : P.Partly Θ w pc D s R := by
  have spent (n : ℕ) : X.Spent n₀ m₀ h n m₀ ⟨n, D.fp⟩ D := .step (c := 0) hD hl hD.add
  cases t with
  | never => exact (hk _ pc (spent 0) False.elim fun _ => rfl).of_after
  | always => exact .jmp (Prog.at?_of_drop hP) (hk _ l (spent 1) (fun _ => rfl) fun h => (h trivial).elim)
  | zero d => exact .jz (Prog.at?_of_drop hP) (hk _ _ (spent 1) (ite_eq_left ·) (ite_eq_right ·))
  | eq a b =>
    simp only [Test.pool, Pool.union_subset] at hp
    simp only [Test.size, Test.Holds, ← hl.aop hp.1, ← hl.aop hp.2] at hk
    exact .aje (Prog.at?_of_drop hP) (hk _ _ (spent _) (ite_eq_left ·) (ite_eq_right ·))

/-- Wherever `c` is emitted, the machine goes over it as `s` and then follows a continuation from `Q`. -/
@[expose] public def Setting.Emits (X : Setting) (p : Prices Ω Ξ) (h : ℕ∞) (w : ℕ) (c : Code Ω Ξ) (C : Store)
    (s : Comp Θ α) (Q : α → Store → ℕ → Prop) : Prop :=
  ∀ ⦃P pc rest⦄, Prog.drop P pc = c.emit pc rest → ∀ ⦃D⦄, decode D = C → X.pool.Loaded D → ∀ ⦃n₀⦄, X.Near n₀ D →
    ∀ m₀ ⦃β : Type⦄ ⦃k : α × ℕ → Comp Θ β⦄ ⦃R⦄, (∀ a n m δ E, Q a (decode E) n → X.Spent n₀ m₀ h n m δ E →
      P.Partly Θ w (pc + c.size) E (k (a, m)) (after δ R)) → P.Partly Θ w pc D ((weigh (Eff.charge p) m₀ s).bind k) R

section

variable {X : Setting} {h : ℕ∞} {t t' : Test} {c c₁ c₂ : Code Ω Ξ} {C : Store} {s : Comp Θ α} {k : α → Comp Θ β}
  {S Q : α → Store → ℕ → Prop}

namespace Setting.Emits

/-- If `s` and the continuation end, so does the run. -/
public theorem runs (emits : X.Emits p h w c C s Q) (total : tot → s.Total) (hP : P.drop pc = c.emit pc rest) {D}
    (hC : decode D = C) (hl : X.pool.Loaded D) {n₀} (hD : X.Near n₀ D) (m₀) {k : α × ℕ → Comp Θ β} {R}
    (hk : ∀ a n m δ E, Q a (decode E) n → X.Spent n₀ m₀ h n m δ E →
      P.Runs Θ w (pc + c.size) E (k (a, m)) (after δ R) tot) :
    P.Runs Θ w pc D ((weigh (Eff.charge p) m₀ s).bind k) R tot := by
  refine ⟨fun e => all_bind.2 ((all_weigh.2 (total e)).of_path fun _ x path => ?_),
    (emits hP hC hl hD m₀ fun a n m δ E hQ spent => (hk a n m δ E hQ spent).partly).2⟩
  -- The code alone reaches a store on this path.
  obtain ⟨_, _, -, _, -, n, δ, hQ, spent⟩ := (Prog.Runs.of_bind_done (emits (pc := 0) (rest := .nil) rfl hC hl hD m₀
    (R := fun x E _ => ∃ n δ, Q x.1 (decode E) n ∧ X.Spent n₀ m₀ h n x.2 δ E)
    fun _ n _ δ _ hQ spent => runs_done rfl ⟨n, δ, hQ, spent⟩)).path path
  exact (hk _ _ _ _ _ hQ spent).1 e

theorem seq {Q : β → Store → ℕ → Prop} (h₁ : X.Emits p h w c₁ C s S)
    (h₂ : ∀ a D n, S a D n → X.Emits p h w c₂ D (k a) (after n Q)) : X.Emits p h w (.seq c₁ c₂) C (s.bind k) Q := by
  intro P pc rest hP D hC hl n₀ hD m₀ _ _ _ hk
  rw [weigh_bind, ITree.bind_assoc]
  exact h₁ hP hC hl hD m₀ fun a n m δ E hQ s₁ => h₂ a _ n hQ (drop_code hP) rfl s₁.loaded s₁.near m
    fun b n' m' δ' F hQ s₂ => Nat.add_assoc .. ▸ (hk b _ _ _ F hQ (s₁.add s₂)).after_after

theorem rel {s' : Comp Θ β} {T : α → β → Prop} {Q : β → Store → ℕ → Prop} (h₁ : X.Emits p h w c C s S)
    (related : Rel T s s') (hT : ∀ a b D n, T a b → S a D n → ∃ m, n ≤ m ∧ Q b D m) : X.Emits p h w c C s' Q := by
  intro P pc rest hP D hC hl n₀ hD m₀ _ k _ hk
  refine ⟨nofun, fun _ _ path => ?_⟩
  obtain ⟨_, y, _, first, rest, rfl⟩ := path_bind.1 path
  obtain ⟨x, first', hx, weight⟩ := (related.weigh m₀).flip.path first
  classical
  -- Only the result of this path is continued.
  refine (h₁ hP hC hl hD m₀ (k := fun x' => if x' = x then k y else abort) fun a n m δ E hS spent => ?_).path
    (path_bind.2 ⟨_, x, _, first', by simpa only [ite_true] using rest, rfl⟩)
  split
  · next e =>
    subst e
    obtain ⟨_, le, hQ⟩ := hT a y.1 _ n hx hS
    obtain rfl : m = y.2 := weight
    exact (hk y.1 _ y.2 _ E hQ (spent.later le)).after_after.of_after
  · exact Prog.Partly.abort

theorem ite_pos (hp : t.pool ⊆ X.pool) (ht : t.Holds C) (h₁ : X.Emits p h w c₁ C s (after t.size Q)) :
    X.Emits p h w (.ite t c₁ c₂) C s Q := by
  rintro P pc rest hP D rfl hl n₀ hD m₀ _ _ _ hk
  refine runs_test hP hp hl hD m₀ h fun δ _ s₁ e _ => e ht ▸ ?_
  exact h₁ ((P.drop_add _ 1).trans (congrArg (·.drop 1) (drop_code (drop_test hP)))) rfl hl s₁.near m₀
    fun a n m δ' E hQ s₂ => by simpa only [Code.size, Nat.add_assoc] using (hk a _ _ _ E hQ (s₁.add s₂)).after_after

theorem ite_neg (hp : t.pool ⊆ X.pool) (ht : ¬t.Holds C) (h₂ : X.Emits p h w c₂ C s (after (t.size + 1) Q)) :
    X.Emits p h w (.ite t c₁ c₂) C s Q := by
  rintro P pc rest hP D rfl hl n₀ hD m₀ _ _ _ hk
  refine runs_test hP hp hl hD m₀ h fun δ _ s₁ _ e => e ht ▸ ?_
  refine h₂ (drop_test hP) rfl hl s₁.near m₀ fun a n m δ' E hQ s₂ => ?_
  refine .jmp (Prog.at?_of_drop (drop_code (drop_test hP))) ?_
  have s₃ := (s₁.add s₂).add (.step (n := 1) (c := 0) (s₁.add s₂).near s₂.loaded (s₁.add s₂).near.add)
  have := hk a _ _ _ E (by simpa only [after, Nat.add_right_comm _ 1] using hQ) s₃
  rw [add_assoc δ] at this
  simpa only [Code.size, Nat.add_assoc, Nat.add_zero] using this.after_after.after_after

theorem loop_exit {a : α} (hp : t.pool ⊆ X.pool) (ht : t.Holds C) (hQ : Q a C t.size) :
    X.Emits (Θ := Θ) p h w (.loop t c t') C (.done a) Q := by
  rintro P pc rest hP D rfl hl n₀ hD m₀ _ _ _ hk
  exact runs_test hP hp hl hD m₀ _ fun δ _ s₁ e _ => by
    simpa only [e ht, Code.size, Nat.add_assoc, weigh_done, done_bind] using hk _ _ _ _ D hQ s₁

theorem loop_body {Q : β → Store → ℕ → Prop} (hp : t.pool ⊆ X.pool) (hp' : t'.pool ⊆ X.pool) (ht : ¬t.Holds C)
    (body : X.Emits p h w c C s S) (again : ∀ a D n, S a D n → t'.Holds D →
      X.Emits p h w (.loop t c t') D (k a) (after (t.size + n + t'.size) Q))
    (stop : ∀ a D n, S a D n → ¬t'.Holds D → ∃ b, k a = .done b ∧ Q b D (t.size + n + t'.size)) :
    X.Emits p h w (.loop t c t') C (s.bind k) Q := by
  rintro P pc rest hP D rfl hl n₀ hD m₀ _ _ _ hk
  rw [weigh_bind, ITree.bind_assoc]
  refine runs_test hP hp hl hD m₀ h fun δ _ s₁ _ e => e ht ▸ ?_
  refine body (drop_test hP) rfl hl s₁.near m₀ fun a n m δ' E hQ s₂ => ?_
  refine runs_test (drop_code (drop_test hP)) hp' s₂.loaded (s₁.add s₂).near m h fun δ'' pc' s₃ e₁ e₂ => ?_
  have s₄ := (s₁.add s₂).add s₃
  refine .after_after (.after_after (add_assoc δ .. ▸ ?_))
  by_cases ht' : t'.Holds (decode E)
  · exact e₁ ht' ▸ again a _ n hQ ht' hP rfl s₄.loaded s₄.near m fun b _ _ _ F hQ s₅ =>
      (hk b _ _ _ F hQ (s₄.add s₅)).after_after
  · obtain ⟨b, e, hQ⟩ := stop a _ n hQ ht'
    simpa only [e₂ ht', e, Code.size, Nat.add_assoc, weigh_done, done_bind] using hk b _ _ _ E hQ s₄

end Setting.Emits

end

/-- The return of a hosted program that cost `g`, its handlers having spent `δ`. -/
theorem Setting.Spent.host [Fintype Ω'] {Θ' : QSig Ω' Ξ'} {X : Setting} {n₀ m₀ n m v ℓ r k lv : ℕ}
    {h h' : ℕ∞} {g δ : Cost} {E : Store} {ws : List Word} (hs : X.Spent n₀ m₀ h n m δ E)
    (space : (hostCost Θ' v ℓ r k lv g 0).space + h ≤ h') (hw : ∀ i < ws.length, v + ℓ + i ∈ X.cells) :
    X.Spent n₀ m₀ h' ((hostCost Θ' v ℓ r k lv g 0).steps + n) m (hostCost Θ' v ℓ r k lv g δ) (E.write (v + ℓ) ws) := by
  have le := Nat.add_le_add_left (n.le_add_left (hostCost Θ' v ℓ r k lv g 0).steps) n₀
  refine ⟨hs.loaded.write, Asm.Near.write (hs.near.later le) hw, ?_, le_trans ?_ (add_le_add_right space _)⟩
  · have := hs.steps
    simp only [hostCost, Cost.zero_steps]; omega
  · rw [add_comm _ h, ← add_assoc]
    refine le_trans ?_ (add_le_add_left (hs.space.trans (add_le_add_left (peak_mono le) _)) _)
    rw [← Nat.cast_add, Nat.cast_le]
    simp only [hostCost, Cost.zero_space]; omega

/-- The registers of the operands hold the numbers of the call. -/
public theorem Frame.Enters.lower {wid : Ω' → AOp × AOp} {emb : Ξ' → Ω'} {fr : Frame} {b : AOp} {D : Store}
    {Θ' : QSig Ω' Ξ'} {v ℓ n k lv : ℕ} {q : Pool} (entry : fr.Enters wid emb b (decode D) Θ' v ℓ n k lv)
    (hl : q.Loaded D) (base : b.pool ⊆ q) (inWords : fr.inWords.pool ⊆ q) (outWords : fr.outWords.pool ⊆ q)
    (qubits : fr.qubitPool ⊆ q) (param : fr.param.pool ⊆ q) (widths : ∀ o, (wid o).1.pool ⊆ q ∧ (wid o).2.pool ⊆ q) :
    Prog.Enters (fun o => ((wid o).1.lower, (wid o).2.lower)) emb fr.lower b.lower D Θ' v ℓ n k lv where
  base := (hl.aop base).trans entry.base
  inWords := (hl.aop inWords).trans entry.inWords
  outWords := (hl.aop outWords).trans entry.outWords
  qubits := by
    rw [← entry.qubits, Frame.lower]; rw [Frame.qubitPool] at qubits
    split <;> rename_i e
    exacts [by simp [e], hl.aop (by split at qubits; exacts [(e ‹_›).elim, qubits])]
  param := (hl.aop param).trans entry.param
  widths := by simp only [← entry.widths, guestSig, fun o => hl.aop (widths o).1, fun o => hl.aop (widths o).2]

section Host
variable (X : Setting) (p) {Θ' : QSig Ω' Ξ'} {σ : Type} (h : ℕ∞) (H : Handler Θ' Θ σ)

/-- The emitted binding answers `q` as `H` does, to a continuation from `post`. -/
abbrev Setting.Answers (buf : ℕ) (o : Ω') (q : BitVec (Θ'.inW o)) (s : σ) (D : Store) (post : σ → Store → ℕ → Prop)
    (b : Code Ω Ξ (.binding false)) : Prop :=
  ∀ ⦃E⦄, decode E = D → X.pool.Loaded E → ∀ ⦃n₀⦄, X.Near n₀ E → ∀ m₀ ⦃next : σ × ℕ → Store → Cost → Prop⦄,
    (∀ s n m δ F, post s (decode F) n → X.Spent n₀ m₀ h n m δ F → next (s, m) F δ) →
    Prog.Serves (H.weigh (Eff.charge p)) buf o q (s, m₀) E next b.emit

/-- The same for a coherent name. -/
abbrev Setting.QAnswers (o : Ξ') (s : σ) (D : Store) (post idle : σ → Store → ℕ → Prop)
    (b : Code Ω Ξ (.binding true)) : Prop :=
  ∀ ⦃E⦄, decode E = D → X.pool.Loaded E → ∀ ⦃n₀⦄, X.Near n₀ E → ∀ m₀ ⦃next : σ × ℕ → Store → Cost → Prop⦄ ⦃idled⦄,
    (∀ s n m δ F, post s (decode F) n → X.Spent n₀ m₀ h n m δ F → next (s, m) F δ) →
    (∀ s n m, idle s D n → X.Spent n₀ m₀ h n m 0 E → idled (s, m)) →
    Prog.QServes (H.weigh (Eff.charge p)) o (s, m₀) E next idled b.emit

variable {X p H}

/-- The call of a text. -/
theorem Setting.Emits.host [Fintype Ω'] [Fintype Ξ'] [DecidableEq Ω'] [DecidableEq Ξ'] {wid} {emb : Ξ' → Ω'}
    {A : Prog Ω' Ξ'} {h hq} {fr : Frame} {b} {M N : WriteSet} {C : Store} {v ℓ n k lv : ℕ} {t : Comp Θ' α}
    {R : α → Store → Cost → Prop} {S : σ → Store → ℕ → Prop} {s₀} {Q : α × σ → Store → ℕ → Prop}
    (hM : M.mem ⊆ X.cells) (hp : (Code.host wid emb A h hq fr b).pool ⊆ X.pool)
    (frame : Hosting M N w C wid emb A fr b v ℓ n k lv t R H S s₀ Q)
    (call : ∀ o q s D m, S s D m → X.Answers p N.hosted H (v + ℓ + n) o q s D (after m S) (h o))
    (qcall : ∀ o s D m, S s D m → X.QAnswers p N.hosted H o s D (after m S) (after m S) (hq o)) :
    X.Emits p M.hosted w (.host wid emb A h hq fr b) C (withQubits k (simulate H k t s₀)) Q := by
  obtain ⟨entry, rfl, result, guest, start, -, space, post⟩ := frame
  rintro P pc rest hP D rfl hl n₀ hD m₀ γ k' R' cont
  simp only [Code.pool, Pool.union_subset, Pool.fold_subset, Finset.mem_univ, forall_const] at hp
  obtain ⟨⟨⟨⟨⟨⟨pv, pℓ⟩, pn⟩, pk⟩, plv⟩, ph⟩, -⟩ := hp
  have weighed := weigh_simulate (Eff.onNames_charge p) H k t s₀ m₀
  simp only [weigh_bind, weigh_alloc, weigh_free, weighed, ITree.bind_assoc, ITree.bind_map, weigh_done, done_bind]
  refine .callText (H := H.weigh _) (Prog.at?_of_drop hP) (entry.lower hl pv pℓ pn pk plv fun o => (ph o).1) rfl nofun
    (S := fun s E κ => ∃ n, S s.1 (decode E) n ∧ X.Spent n₀ m₀ N.hosted n s.2 κ E)
    guest ⟨0, start, .step (n := 0) (c := 0) hD hl hD⟩
    ⟨fun o q ⟨s, m⟩ E κ ⟨n, hS, s₁⟩ => call o q s _ n hS rfl s₁.loaded s₁.near m
        fun _ _ _ _ _ h s₂ => ⟨_, h, s₁.add s₂⟩,
      fun o ⟨s, m⟩ E κ ⟨n, hS, s₁⟩ => qcall o s _ n hS rfl s₁.loaded s₁.near m
        (fun _ _ _ _ _ h s₂ => ⟨_, h, s₁.add s₂⟩) fun _ _ _ h s₂ => ⟨_, h, add_zero κ ▸ s₁.add s₂⟩⟩
    fun a ⟨s, m⟩ G E κg κh _ sim hR ⟨n, hS, s₁⟩ => cont _ _ _ _ _
      (post a G κg s _ n _ (path_weigh.1 (weighed ▸ path_map.2 ⟨_, sim, rfl⟩)).1 hR hS)
      (s₁.host (space a G κg hR) fun i hi => hM (result i (by simpa [readWords] using hi)))

end Host

public theorem Code.Runs.emits {M : WriteSet} {c : Code Ω Ξ} {C : Store} {s : Comp Θ α} {Q : α → Store → ℕ → Prop}
    (h : Runs Θ p M w c C s Q tot) {X : Setting} (allows : X.Allows M c) : X.Emits p M.hosted w c C s Q := by
  induction h using Runs.rec
    (motive_2 := fun N _ _ _ _ H buf o q s D post b _ => X.Allows N b → X.Answers p N.hosted H buf o q s D post b)
    (motive_3 := fun N _ _ _ _ H o s D post idle b _ => X.Allows N b → X.QAnswers p N.hosted H o s D post idle b)
  case code query _ ih allows =>
    rintro E rfl hl n₀ hE m₀ _ next
    exact .code <| .map <| Prog.Runs.of_bind_done <| ih ⟨allows.1, allows.2, allows.3, allows.4⟩ (rest := .nil) rfl
      (by rfl) hl.write (Asm.Near.write hE fun i hi => allows.cells (query i (length_toWords _ ▸ hi))) m₀
      fun _ _ _ _ _ hQ spent => runs_done rfl ⟨hQ.1, next _ _ _ _ _ hQ.2 spent.ret⟩
  case same handed post _ =>
    rintro E rfl hl n₀ hE m₀ _ next
    exact .same (handed.weigh _) (next _ _ _ _ _ post (.price hl hE _))
  case never unanswered _ =>
    intro E _ _ _ _ _ _ _
    exact .code (by simp only [Handler.weigh, unanswered]; exact Prog.Partly.abort)
  case qcode silent post ih allows =>
    rintro E rfl hl n₀ hE m₀ _ _ next idled
    exact .code (Prog.Runs.of_bind_done <| ih ⟨allows.1, allows.2, allows.3, allows.4⟩ (rest := .nil) rfl rfl hl hE m₀
      fun _ _ _ _ _ hQ spent => runs_done rfl (next _ _ _ _ _ hQ spent.ret)) (congrArg (weigh _ m₀) silent)
      (idled _ _ _ post (.price hl hE 0))
  case qsame handed post post' _ =>
    rintro E rfl hl n₀ hE m₀ _ _ next idled
    exact .same (handed.weigh _) (next _ _ _ _ _ post (.price hl hE _)) (idled _ _ _ post' (.price hl hE _))
  case weaken ih => exact ih allows
  all_goals
    obtain ⟨hM, hT, hp, hG⟩ := allows
    try simp only [pool, dests, Pool.union_subset, Pool.fold_subset, Finset.union_subset_iff,
      Finset.biUnion_subset, Finset.singleton_subset_iff, Finset.mem_univ, forall_const] at hp hG
  case seq' ih₁ ih₂ => exact .seq (ih₁ ⟨hM, hT, hp.1, hG.1⟩) fun a D n h => ih₂ a D n h ⟨hM, hT, hp.2, hG.2⟩
  case rel related h ih => exact (ih ⟨hM, hT, hp, hG⟩).rel related h
  case host frame _ _ _ call qcall =>
    have le := frame.le
    have top e := hT (top_le_iff.1 (ge_of_eq e |>.trans le.hosted))
    exact .host hM
      (by simpa only [pool, Pool.union_subset, Pool.fold_subset, Finset.mem_univ, forall_const] using hp) frame
      (fun o q s D m hS => call o q s D m hS ⟨le.mem.trans hM, top, (hp.1.2 o).2, hG.1 o⟩)
      fun o s D m hS => qcall o s D m hS ⟨le.mem.trans hM, top, hp.2 o, hG.2 o⟩
  case ite_pos ht _ ih => exact .ite_pos hp.1.1 ht (ih ⟨hM, hT, hp.1.2, hG.1⟩)
  case ite_neg ht _ ih => exact .ite_neg hp.1.1 ht (ih ⟨hM, hT, hp.2, hG.2⟩)
  case loop_exit ht h => exact .loop_exit hp.1.1 ht h
  case loop_body' ht _ _ stop ih₁ ih₂ =>
    exact .loop_body hp.1.1 hp.2 ht (ih₁ ⟨hM, hT, hp.1.2, hG⟩)
      (fun a D n h h' => ih₂ a D n h h' ⟨hM, hT, by simp [pool, hp], hG⟩) stop
  all_goals intro P pc rest hP D hC hl n₀ hD m₀ γ k R hk
  case skip h => exact (hk _ _ _ _ D (hC ▸ h) (.step (n := 0) (c := 0) hD hl hD)).of_after
  case atom u _ _ _ _ _ hu h =>
    subst hC; obtain ⟨e₁, e₂, hl'⟩ := hl.atom hp
    exact .atom_le (Prog.at?_of_drop hP) e₂ (hk _ _ _ _ _ (e₁ ▸ h) (.step (c := 0) hD hl'
      ((hD.atom hG (hl.tame hp hu hM fun e => by simp [hT e])).later (Nat.add_le_add_left e₂ _))))
  case call hv hc h =>
    subst hC; obtain rfl := (hl.aop hp).trans hv
    exact .call (Prog.at?_of_drop hP) fun x => hk _ _ _ _ _ (h x) (.step hD hl.write _
      (Asm.Near.write hD.add fun i hi => hM (hc i (length_toWords x ▸ hi))))
  case qcall hv h0 hw h =>
    subst hC; obtain rfl := (hl.aop hp).trans hv
    exact .qcall (Prog.at?_of_drop hP) h0 hw (hk _ _ _ _ _ h (.step hD hl _ hD.add))
  case gate hq hw hi h =>
    subst hC; obtain rfl := funext fun j => (hq j).symm.trans (hl.aop (hp j)).symm
    exact .gate (Prog.at?_of_drop hP) hw hi (hk _ _ _ _ _ h (.step (c := 0) hD hl hD.add))
  case measure hv hw hd h =>
    subst hC; obtain rfl := (hl.aop hp).trans hv
    exact .measure (Prog.at?_of_drop hP) hw fun m => hk _ _ _ _ _ (decode_setReg .. ▸ h m)
      (.step (c := 0) hD (hl.setReg ..) (Asm.Near.setReg hD.add hG _))
  case abort => exact Prog.Partly.abort
  case restore h hm hh ih =>
    exact ih ⟨hm.trans hM, fun e => hT (top_le_iff.1 (e.ge.trans hh)), hp, hG⟩ hP hC hl hD m₀ fun a n m δ E hQ s₁ =>
      hk a n m δ E (h a _ n hQ).1 ⟨s₁.loaded, s₁.near, s₁.steps, s₁.space.trans (add_le_add_right hh _)⟩

end Crypto.Asm
