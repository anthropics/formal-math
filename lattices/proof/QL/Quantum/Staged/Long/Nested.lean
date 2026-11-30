/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.Quantum.Staged.Long.Held
public import QL.Quantum.Stages.Count
import QL.Quantum.Staged.Long.LAlong
import QL.Quantum.Staged.Long.CTrial
public import QL.Quantum.Staged.Long.CStg
public import QL.Quantum.Uniform.Calls.GivenBy

/-! # Loops whose states are uncomputed after the last round (paper 1, Convention A.9, Classical computations) -/

public section

namespace QL

open Staged

/-! ## Classical loops -/

section
variable {K σ Z : Type} (l : List K) (f : σ → K → σ) (s : σ) (n : ℕ)

/-- The state after the round `k`. -/
private abbrev after (k : ℕ) : σ := (l.take (k + 1)).foldl f s

private theorem last_after : ((List.range n).map (after l f s)).getLastD s = (l.take n).foldl f s := by
  cases n <;> simp [List.range_succ]

private theorem after_eq : l[n]?.elim ((l.take n).foldl f s) (f ((l.take n).foldl f s)) = after l f s n := by
  rw [after, List.take_add_one, List.foldl_append]
  cases l[n]? <;> rfl

/-- The round `k` of the loop writes the next state. -/
noncomputable abbrev Staged.folding [Enc σ] (k : ℕ) (states : List σ) : Staged Unit σ :=
  writes (fun _ => l[k]?.elim (states.getLastD s) (f (states.getLastD s))) id

/-- The circuit `C` reads the last state of the loop. -/
theorem Staged.Yields.fold [Enc σ] {C : σ → Staged Unit Z} {z} (h : (C ((l.take n).foldl f s)).Yields z) :
    (Staged.givenBy (.appending (folding l f s) n) fun states => C (states.getLastD s)).Yields z :=
  .givenBy (.appending (v := after l f s) (fun k => by rw [folding, last_after, after_eq]; exact .value _) n)
    (by rwa [last_after])

theorem Trial.HasLaw.fold [Enc σ] [Enc Z] (out : σ → Z) :
    (fold n l f s out).HasLaw (.pure (out ((l.take n).foldl f s))) :=
  (Yields.fold l f s n (C := fun x => writes (fun _ => out x) id) (.value _)).hasLaw

end

section
variable [Extra] [so : Sockets] {Q : QCtx} {n : Q.par.ι → ℕ} {K σ Z : Q.all.ι → Type} [∀ j, Enc (K j)] [∀ j, Enc (σ j)]
  [∀ j, Enc.Injective (σ j)] [∀ j, Enc (Z j)] {l : ∀ j, List (K j)} {f : ∀ j, σ j → K j → σ j} {s : ∀ j, σ j}
  (hn : PolyU Q.par n) (hl : Poly Q.all l) (hs : Poly Q.all s)
  (hf : Poly (Q.all.ext (fun j => σ j × K j) fun j p => ∃ u v, l j = u ++ p.2 :: v ∧ p.1 = u.foldl (f j) (s j))
    fun p => f p.1 p.2.1.1 p.2.1.2)
  (small : Small Q.all σ fun j x => ∃ u v, l j = u ++ v ∧ x = u.foldl (f j) (s j))
include hn hl hs hf small

omit so in
/-- `n` rounds of a loop whose states are small; the hypotheses on `l`, `f` and `s` are as in `Poly.foldl'`. The
circuit `C` reads the last state. -/
theorem QStg.fold (hQ : Q.Ok) {C : ∀ j, σ j → Staged Unit (Z j)} {P' : ∀ j, Z j → Prop}
    (rest : ∀ {P : ∀ j, List (σ j) → Prop}, Small Q.all _ P →
      Poly (Q.all.ext _ P) (fun p => ((l p.1).take (n (Q.π p.1))).foldl (f p.1) (s p.1)) →
      QStg (Q.ext _ P) False ⊤ (fun p => P' p.1) fun p => C p.1 (((l p.1).take (n (Q.π p.1))).foldl (f p.1) (s p.1))) :
    QStg Q False ⊤ P' fun j => .givenBy (.appending (folding (l j) (f j) (s j)) (n (Q.π j))) fun states =>
      C j (states.getLastD (s j)) := by
  have loop := QStg.appending (rev := True) (v := fun j => after (l j) (f j) (s j))
    (D := fun j => folding (l j) (f j) (s j)) hQ hn
    (small.mono fun _ _ ⟨_, _, e⟩ => ⟨_, _, (List.take_append_drop ..).symm, e⟩) fun states => by
    let Q' := (Q.round n).ext _ fun p e => e = (List.range p.2.1.n).map (after (l p.1) (f p.1) (s p.1))
    have index : PolyU (Q.round n).all fun p => p.2.1.n := Poly.var.un_n
    have last : Poly Q'.all fun p => ((l p.1.1).take p.1.2.1.n).foldl (f p.1.1) (s p.1.1) :=
      (Poly.var.list_getLastD hs.weaken⁺).congr fun p => by rw [p.2.2, last_after]
    have next : Poly Q'.all fun p => after (l p.1.1) (f p.1.1) (s p.1.1) p.1.2.1.n := by
      refine (Poly.option_elim (hl.weaken.weaken.list_getElem?_un index.weaken) last.weakenSub
        (hf.feed₂ Ctx.Le.refl.ext⁺ last.weaken .var fun p => ?_)).congr fun _ => after_eq ..
      obtain ⟨lt, entry⟩ := List.getElem?_eq_some_iff.1 p.2.2
      exact ⟨_, _, by rw [← entry, List.getElem_cons_drop, List.take_append_drop], rfl⟩
    refine (QStg.value ((hQ.round n).ext states) next).congr fun p => ?_
    rw [folding, p.2.2, last_after, after_eq]
  refine .givenBy loop fun held => ?_
  have last := held.list_getLastD hs.weaken
  simp only [last_after] at last ⊢
  exact rest loop.tgt.small last

/-- The output is computed from the last state. -/
theorem CTrial.fold [∀ j, Enc.Injective (Z j)] {N W : Q.par.ι → ℕ} {out : ∀ j, σ j → Z j} (hQ : Q.Fine)
    (hW : Poly Q.par W) (hout : ∀ {P : ∀ j, List (σ j) → Prop},
      Poly (Q.all.ext _ P) (fun p => ((l p.1).take (n (Q.π p.1))).foldl (f p.1) (s p.1)) →
      Poly (Q.all.ext _ P) fun p => out p.1 (((l p.1).take (n (Q.π p.1))).foldl (f p.1) (s p.1))) :
    CTrial Q N W fun j => .fold (n (Q.π j)) (l j) (f j) (s j) (out j) :=
  .register (P := fun j z => z = out j (((l j).take (n (Q.π j))).foldl (f j) (s j))) hQ hW
    (.fold hn hl hs hf small hQ.ok (C := fun j x => writes (fun _ => out j x) id) fun states last =>
      .value (hQ.ok.ext states) (hout last))

end

/-! ## Rounds with measurements -/

namespace Trial

variable {σ : Type} {O A : ℕ → Type} [Enc σ] [∀ l, Enc (A l)] {M : ∀ l, σ → Trial (O l)} {a : ∀ l, O l → A l}
  {f : ∀ l, σ → A l → σ} {n l c : ℕ} {s : σ}

theorem rounds_succ : rounds M a f (n + 1) l s =
    knowing s fun s => (M l s).bind fun o => knowing (a l o) fun x => rounds M a f n (l + 1) (f l s x) := rfl

theorem amp_rounds (x : (rounds M a f (n + 1) l s).T) : (rounds M a f (n + 1) l s).amp x ≠ 0 ↔
    (M l s).amp x.1 ≠ 0 ∧ (rounds M a f n (l + 1) (f l s (a l ((M l s).out x.1)))).amp x.2 ≠ 0 := by
  rw [← mul_ne_zero_iff, ← amp_knowing (a l ((M l s).out x.1)) fun x => rounds M a f n (l + 1) (f l s x)]
  exact ((congrFun (amp_knowing s fun s => (M l s).bind fun o => knowing (a l o) fun x =>
    rounds M a f n (l + 1) (f l s x)) x).trans (amp_bind (R := M l s)
      (L := fun o => knowing (a l o) fun x => rounds M a f n (l + 1) (f l s x)) x)).congr_left.not

/-- An invariant of the states. -/
theorem occurs_rounds {I : ℕ → σ → Prop} {m : ℕ}
    (keeps : ∀ l < m, ∀ s o, I l s → (M l s).Occurs o → I (l + 1) (f l s (a l o))) (le : l + n ≤ m) (start : I l s) {z}
    (h : (rounds M a f n l s).Occurs z) : I (l + n) z := by
  induction n generalizing l s with
  | zero => exact occurs_returning.1 h ▸ start
  | succ n ih =>
    rw [rounds_succ, occurs_knowing, occurs_bind] at h
    obtain ⟨o, first, rest⟩ := h
    rw [occurs_knowing] at rest
    exact Nat.add_right_comm l 1 n ▸ ih (by omega) (keeps l (by omega) s o start first) rest

/-- If `μ l` is the law of the state before the round `l`, then `μ (l + n)` is that of the output. -/
theorem exists_law_rounds {I : ℕ → σ → Prop} {m : ℕ} {ν : ∀ l, σ → PMF (O l)} {μ : ℕ → PMF σ}
    (keeps : ∀ l < m, ∀ s o, I l s → (M l s).Occurs o → I (l + 1) (f l s (a l o)))
    (law : ∀ l < m, ∀ s, I l s → (M l s).HasLaw (ν l s))
    (step : ∀ l < m, μ (l + 1) = (μ l).bind fun s => (ν l s).map fun o => f l s (a l o)) (le : l + n ≤ m) :
    ∃ κ : σ → PMF σ, (∀ s, I l s → (rounds M a f n l s).HasLaw (κ s)) ∧ (μ l).bind κ = μ (l + n) := by
  induction n generalizing l with
  | zero => exact ⟨.pure, fun s _ => .returning s, PMF.bind_pure _⟩
  | succ n ih =>
    obtain ⟨κ, rest, total⟩ := ih (l := l + 1) (by omega)
    refine ⟨fun s => (ν l s).bind fun o => κ (f l s (a l o)), fun s start => .knowing ((law l (by omega) s start).bind
      fun o first => .knowing (rest _ (keeps l (by omega) s o start first))), ?_⟩
    rw [← Nat.add_assoc, Nat.add_right_comm, ← total, step l (by omega), PMF.bind_bind]
    simp only [PMF.bind_map, Function.comp_def]

theorem applies_rounds {lo hi : ℕ → ℕ∞} (h : ∀ l s, (M l s).circuit.Applies c (lo l) (hi l)) :
    (rounds M a f n l s).circuit.Applies c (∑ i ∈ Finset.range n, lo (l + i)) (∑ i ∈ Finset.range n, hi (l + i)) := by
  induction n generalizing l s with
  | zero => exact .never rfl
  | succ n ih =>
    simp only [Finset.sum_range_succ', add_comm (∑ _ ∈ _, _), ← add_assoc, add_right_comm l _ 1]
    exact applies_knowing fun s => applies_bind (h l s) fun _ => applies_knowing fun _ => ih

/-- The last state is kept. -/
private theorem out_rounds (t p) : (enc ((rounds M a f n l s).out t)).bitAt p =
    (rounds M a f n l s).kept t (.replicate n true ++ false :: p.1, p.2) := by
  induction n generalizing l s with
  | zero => rfl
  | succ n ih => exact ih t.2

/-- The number of cells on the trash. -/
private def height (z : ℕ) (g : ℕ → ℕ) : (n l : ℕ) → ℕ
  | 0, _ => z
  | n + 1, l => g l + height z g n (l + 1) + 1

variable [∀ l, Enc (O l)]

variable (a f) in
/-- On the trash: the qubits of `M`, those of the later rounds, the output of `M`. -/
private noncomputable def trash (z : ℕ) (g : ℕ → ℕ) (ζ : σ → Lay Unit) (γ : ∀ l s, Lay (M l s).T) :
    ∀ n l s, Lay (rounds M a f n l s).T
  | 0, _, s => ζ s
  | n + 1, l, s => ((γ l s).pile (height z g n (l + 1)) fun t =>
      trash z g ζ γ n (l + 1) (f l s (a l ((M l s).out t)))).shed fun x => (M l s).out x.1

private theorem trash_fits {P : σ → Prop} {m z : ℕ} {g : ℕ → ℕ} {ζ : σ → Lay Unit} {γ : ∀ l s, Lay (M l s).T}
    (keeps : ∀ l < m, ∀ s o, P s → (M l s).Occurs o → P (f l s (a l o))) (hζ : ∀ s, P s → (ζ s).w = 0 ∧ (ζ s).g = z)
    (hγ : ∀ l < m, ∀ s, P s → (γ l s).w = 0 ∧ (γ l s).g = g l ∧ (γ l s).InjOn ((M l s).amp · ≠ 0)) (le : l + n ≤ m)
    (start : P s) : (trash a f z g ζ γ n l s).w = 0 ∧ (trash a f z g ζ γ n l s).g = height z g n l ∧
      (trash a f z g ζ γ n l s).InjOn ((rounds M a f n l s).amp · ≠ 0) := by
  induction n generalizing l s with
  | zero => exact ⟨(hζ s start).1, (hζ s start).2, fun _ _ _ _ => Subtype.ext rfl⟩
  | succ n ih =>
    obtain ⟨flat, tall, inj⟩ := hγ l (by omega) s start
    have later t (o : (M l s).amp t ≠ 0) := ih (l := l + 1) (by omega) (keeps l (by omega) s _ start ⟨t, o, rfl⟩)
    exact ⟨rfl, congrArg (· + _ + 1) tall, ((inj.pile flat later).shed _).mono fun x => (amp_rounds x).1⟩

private theorem tidy_trash {I J : Type} {π : J → I} {σ : J → Type} {O A : J → ℕ → Type} [∀ j, Enc (σ j)]
    [∀ j l, Enc (A j l)] [∀ j l, Enc (O j l)] {M : ∀ j l, σ j → Trial (O j l)} {a : ∀ j l, O j l → A j l}
    {f : ∀ j l, σ j → A j l → σ j} {P : ∀ j, σ j → Prop} {m z : I → ℕ} {g : I → ℕ → ℕ} {ζ : ∀ j, σ j → Lay Unit}
    {γ : ∀ j l s, Lay (M j l s).T}
    (keeps : ∀ j, ∀ l < m (π j), ∀ s o, P j s → (M j l s).Occurs o → P j (f j l s (a j l o)))
    (hζ : ∀ j s, P j s → (ζ j s).w = 0 ∧ (ζ j s).g = z (π j))
    (hγ : ∀ j, ∀ l < m (π j), ∀ s, P j s →
      (γ j l s).w = 0 ∧ (γ j l s).g = g (π j) l ∧ (γ j l s).InjOn ((M j l s).amp · ≠ 0))
    (last : Lay.Tidy (fun p : Σ j, σ j => π p.1) (fun p => ζ p.1 p.2) (fun p _ => P p.1 p.2)
      fun p => (returning p.2).kept)
    (out : ∀ l, BitsOf (fun p : Σ j, σ j => π p.1) (fun p t => l < m (π p.1) ∧ P p.1 p.2 ∧ (M p.1 l p.2).amp t ≠ 0)
      (fun p t => (enc ((M p.1 l p.2).out t)).bitAt) fun p => (M p.1 l p.2).kept)
    (each : ∀ l, Lay.Tidy (fun p : Σ j, σ j => π p.1) (fun p => γ p.1 l p.2)
      (fun p t => l < m (π p.1) ∧ P p.1 p.2 ∧ (M p.1 l p.2).amp t ≠ 0) fun p => (M p.1 l p.2).kept) (n l : ℕ) :
    Lay.Tidy (fun p : Σ j, σ j => π p.1)
      (fun p => trash (a p.1) (f p.1) (z (π p.1)) (g (π p.1)) (ζ p.1) (γ p.1) n l p.2)
      (fun p t => l + n ≤ m (π p.1) ∧ P p.1 p.2 ∧ (rounds (M p.1) (a p.1) (f p.1) n l p.2).amp t ≠ 0)
      fun p => (rounds (M p.1) (a p.1) (f p.1) n l p.2).kept := by
  induction n generalizing l with
  | zero => exact last.mono fun _ _ o => o.2.1
  | succ n ih =>
    have now {i} (le : l + (n + 1) ≤ m i) : l < m i ∧ l + 1 + n ≤ m i := by omega
    have kept (p : Σ j, σ j) x (o : l + (n + 1) ≤ m (π p.1) ∧ P p.1 p.2 ∧
        (rounds (M p.1) (a p.1) (f p.1) (n + 1) l p.2).amp x ≠ 0) :=
      keeps p.1 l (now o.1).1 _ _ o.2.1 ⟨x.1, ((amp_rounds x).1 o.2.2).1, rfl⟩
    exact .next (g := (g · l)) (g' := fun i => height (z i) (g i) n (l + 1)) (out l) (each l)
      ((ih (l + 1)).pull id fun p x o =>
        ⟨⟨p.1, f _ l p.2 (a _ l ((M _ l p.2).out x.1))⟩, x.2, rfl,
          ⟨(now o.1).2, kept p x o, ((amp_rounds x).1 o.2.2).2⟩, rfl, rfl⟩)
      (fun _ x o => ⟨(now o.1).1, o.2.1, ((amp_rounds x).1 o.2.2).1⟩) fun p x o =>
        ⟨(hγ _ l (now o.1).1 _ o.2.1).2.1, (trash_fits (keeps _) (hζ _) (hγ _) (now o.1).2 (kept p x o)).2.1⟩

end Trial

variable [Extra] [so : Sockets]

/-- One round; the later rounds `L` may be a call. -/
private theorem LStgX.oneRound {Q : QCtx} {Z S} {H N e g g' : Q.par.ι → ℕ} {σ O A Y : Q.all.ι → Type} [∀ j, Enc (σ j)]
    [∀ j, Enc (O j)] [∀ j, Enc.Injective (O j)] [∀ j, Enc (A j)] [∀ j, Enc (Y j)] [∀ j, Enc.Injective (Y j)]
    {s : ∀ j, σ j} {M : ∀ j, σ j → Trial (O j)} {a : ∀ j, O j → A j} {L : ∀ j, σ j → A j → Trial (Y j)}
    {γ : ∀ j, Lay (M j (s j)).T} {δ : ∀ j x, Lay (L j (s j) x).T} {P : ∀ j, Y j → Prop} (hQ : Q.Fine)
    (hs : Poly Q.all s) (hP : Small Q.all Y P)
    (hγ : ∀ j, (γ j).w = 0 ∧ (γ j).g = g (Q.π j) ∧ (γ j).InjOn ((M j (s j)).amp · ≠ 0))
    (hδ : ∀ j o, (M j (s j)).Occurs o → (∀ y, (L j (s j) (a j o)).Occurs y → P j y) ∧ (δ j (a j o)).w = 0 ∧
      (δ j (a j o)).g = g' (Q.π j) ∧ (δ j (a j o)).InjOn ((L j (s j) (a j o)).amp · ≠ 0)) :
    let Q₁ := Q.ext σ fun j k => k = s j
    let Q₂ := Q₁.ext (fun p => O p.1) fun p => (M p.1 (s p.1)).Occurs
    Small Q₁.all (fun p => O p.1) (fun p => (M p.1 (s p.1)).Occurs) → Poly Q₂.all (fun p => a p.1.1 p.2.1) →
    LStg Q₁ False N S e (fun _ => .unit) ⊤ (fun p => .mark (M p.1 (s p.1)).out (γ p.1))
      (fun p => ((M p.1 (s p.1)).amp · ≠ 0)) (fun p => (M p.1 (s p.1)).circuit) →
    LStgX (Q₂.ext (fun p => A p.1.1) fun p x => x = a p.1.1 p.2.1) False Z H N S e (fun _ => .unit) ⊤
      (fun p => .mark (L p.1.1.1 (s p.1.1.1) (a _ p.1.2.1)).out (δ p.1.1.1 (a _ p.1.2.1)))
      (fun p => ((L p.1.1.1 (s p.1.1.1) (a _ p.1.2.1)).amp · ≠ 0))
      (fun p => (L p.1.1.1 (s p.1.1.1) (a _ p.1.2.1)).circuit) →
    LStgX Q False Z H (fun i => N i + 1) S (fun i => e i + 1 + 1) (fun _ => .unit) ⊤
      (fun j => .mark (fun x : Σ t, (L j (s j) (a j ((M j (s j)).out t))).T => (L j (s j) _).out x.2)
        (((γ j).pile (g' (Q.π j)) fun t => δ j (a j ((M j (s j)).out t))).shed fun x => (M j (s j)).out x.1))
      (fun j x => (M j (s j)).amp x.1 ≠ 0 ∧ (L j (s j) _).amp x.2 ≠ 0)
      fun j => (Trial.knowing (s j) fun s => (M j s).bind fun o => .knowing (a j o) (L j s)).circuit := by
  intro Q₁ Q₂ outputs ha first rest
  have second := LStgX.extend (Q := Q₁) (κ := fun _ => .cell) (δ := fun p o => δ p.1 (a p.1 o))
    (o := fun p o => (L p.1 (s p.1) (a p.1 o)).out) (O' := fun p o => ((L p.1 (s p.1) (a p.1 o)).amp · ≠ 0))
    (C := fun p o => (Trial.knowing (a p.1 o) (L p.1 (s p.1))).circuit) (R' := fun p => P p.1) first.fine outputs
    (.const 1) (fun p => hP.finite p.1) (fun _ => ⟨rfl, rfl, Lay.inj_cell.injOn _⟩)
    (fun p => LStgX.exists_ne first p trivial) (fun _ t o => ⟨t, o, rfl⟩)
    (fun p o t occurs ne => (hδ p.1 o occurs).1 _ ⟨t, ne, rfl⟩)
    (LStgX.knowing (R := fun p : Q₂.all.ι => L p.1.1 (s p.1.1)) (first.fine.ext outputs) ha rest) (fun p => hγ p.1)
    fun p o occurs => (hδ p.1 o occurs).2
  have wider := ((first.slack (Q := Q₁) (Z := Z) (H := fun _ => 0)).mono (fun _ => le_rfl) (fun i => Nat.le_succ (N i))
    fun _ => le_rfl).widen second.win fun _ => Nat.le_add_right _ 2
  exact LStgX.knowing (R := fun j s => (M j s).bind fun o => .knowing (a j o) (L j s)) hQ hs
    ((LStgX.seq wider second).mono (fun _ => (Nat.zero_add _).le) (fun _ => le_rfl) fun _ => le_rfl)

variable {Q : QCtx} {n W : Q.par.ι → ℕ} {N : Q.par.ι → ℕ → ℕ} {σ : Q.all.ι → Type} {O A : Q.all.ι → ℕ → Type}
  [∀ j, Enc (σ j)] [∀ j, Enc.Injective (σ j)] [∀ j l, Enc (O j l)] [∀ j l, Enc.Injective (O j l)] [∀ j l, Enc (A j l)]
  {M : ∀ j l, σ j → Trial (O j l)} {a : ∀ j l, O j l → A j l} {f : ∀ j l, σ j → A j l → σ j} {P : ∀ j, σ j → Prop}

/-- The last `r` rounds, from the round `l` on; their trash lies as `δ` says. -/
private noncomputable abbrev Trial.roundsTask {σ : Type} {O A : ℕ → Type} [Enc σ] [∀ l, Enc (A l)]
    {M : ∀ l, σ → Trial (O l)} {a : ∀ l, O l → A l} {f : ∀ l, σ → A l → σ} (δ : ∀ r l s, Lay (rounds M a f r l s).T)
    (r l : ℕ) (s : σ) : CellTask :=
  ⟨.unit, ⊤, .mark (rounds M a f r l s).out (δ r l s), ((rounds M a f r l s).amp · ≠ 0), (rounds M a f r l s).circuit⟩

/-- The circuit for the last `r + 1` rounds calls that for the last `r` rounds, which needs two cells fewer. -/
private theorem LJob.rounds_succ (fine : (Q.ext σ P).Fine) (hn : PolyU Q.par n) (hP : Small Q.all σ P)
    (keeps : ∀ j, ∀ l < n (Q.π j), ∀ s o, P j s → (M j l s).Occurs o → P j (f j l s (a j l o)))
    {z w : Q.par.ι → ℕ} {g : Q.par.ι → ℕ → ℕ} {ζ : ∀ j, σ j → Lay Unit} {γ : ∀ j l s, Lay (M j l s).T}
    (hζ : ∀ j s, P j s → (ζ j s).w = 0 ∧ (ζ j s).g = z (Q.π j)) (hγ : ∀ j, ∀ l < n (Q.π j), ∀ s, P j s →
      (γ j l s).w = 0 ∧ (γ j l s).g = g (Q.π j) l ∧ (γ j l s).InjOn ((M j l s).amp · ≠ 0)) {S : Q.par.ι → ℕ∞}
    (he : Poly (Q.par.ext (fun _ => UnaryNumber) fun i l => l.n ≤ n i) fun p => w p.1 + 2 * p.2.1.n)
    (outputs : Small ((Q.ext σ P).round n).all _ fun p => (M p.1.1 p.2.1.n p.1.2.1).Occurs)
    (each : LStg ((Q.ext σ P).round n) False (fun p => N p.1 p.2.1.n) (fun p => S p.1) (fun p => w p.1)
      (fun _ => .unit) ⊤ (fun p => .mark (M p.1.1 p.2.1.n p.1.2.1).out (γ p.1.1 p.2.1.n p.1.2.1))
      (fun p => ((M p.1.1 p.2.1.n p.1.2.1).amp · ≠ 0)) fun p => (M p.1.1 p.2.1.n p.1.2.1).circuit)
    (ha : Poly (((Q.ext σ P).round n).all.ext _ fun p => (M p.1.1 p.2.1.n p.1.2.1).Occurs)
      fun p => a p.1.1.1 p.1.2.1.n p.2.1)
    (hf : Poly (((Q.ext σ P).round n).all.ext (fun p => A p.1.1 p.2.1.n) fun p x =>
      ∃ o, (M p.1.1 p.2.1.n p.1.2.1).Occurs o ∧ x = a p.1.1 p.2.1.n o) fun p => f p.1.1.1 p.1.2.1.n p.1.1.2.1 p.2.1) :
    let δ j := Trial.trash (a j) (f j) (z (Q.π j)) (g (Q.π j)) (ζ j) (γ j)
    let t (p : (Q.ext σ P).all.ι) r := Trial.roundsTask (δ p.1) r (n (Q.π p.1) - r) p.2.1
    let e i r := w i + 2 * r
    let Q' := QCtx.succ False (Q.ext σ P) n (fun i _ => S i) e t
    let x (i : Q'.par.ι) : Q.par.ι := i.1.1.1
    let r (i : Q'.par.ι) : ℕ := i.1.1.2.1.n
    let known (i : Q'.par.ι) : Reach × ℕ := i.1.2.2
    let input (p : Q'.all.ι) : (Q.ext σ P).all.ι := p.1.1.1
    LJob False Q' (fun i => (known i).1) (fun i => 1 * (known i).2) (fun i => N (x i) (n (x i) - (r i + 1)) + 1)
      (fun i => S (x i)) (fun i => e (x i) (r i + 1)) fun p => t (input p) (r (Q'.π p) + 1) := by
  intro δ t e Q' x r known input
  have fits j {r l s} (le : l + r ≤ n (Q.π j)) (start : P j s) :=
    Trial.trash_fits (a := a j) (f := f j) (keeps j) (hζ j) (hγ j) le start
  have fine' : Q'.Fine := (fine.round n).code ..
  have down : Q'.Hom ((Q.ext σ P).round n) _ _ := .weakenCode ..
  have base := down.trans (.weakenPar ..)
  let l i := n (x i) - (r i + 1)
  have left i : r i < n (x i) := i.1.1.2.2
  have lt i : l i < n (x i) := Nat.sub_lt (Nat.zero_lt_of_lt (left i)) (Nat.succ_pos _)
  have next i : l i + 1 = n (x i) - r i := by
    have := left i
    unfold l
    omega
  have hl : PolyU Q'.par l := (hn.le base.par).un_sub (Poly.var.un_n.un_succ.le down.par)
  have room i : l i + 1 + r i ≤ n (x i) := (next i ▸ Nat.sub_add_cancel (left i).le).le
  have later : Poly Q'.par fun i => e (x i) (r i) :=
    (he.le (base.par.cut (Poly.var.le down.par) fun i => (left i).le) :)
  let j p := (input p).1
  let s (p : Q'.all.ι) : σ (j p) := (input p).2.1
  have valid (p : Q'.all.ι) : P (j p) (s p) := (input p).2.2
  have state : Poly Q'.all s := Poly.var.le base.all
  have fine₁ := fine'.ext state.small
  have held : (Q'.ext _ fun p k => k = s p).Hom (Q.ext σ P) _ fun p => input p.1 :=
    ⟨fun _ => rfl, base.par, (base.all.trans Ctx.Le.refl.ext).ext.cut (x := fun p => s p.1)
      (Poly.var.congr fun p => p.2.2) fun p => valid p.1⟩
  have round := held.toExtPar fine₁.ok (P := fun i (k : UnaryNumber) => k.n < n i) hl lt
  have kept (p : Q'.all.ι) {o} := keeps (j p) _ (lt (Q'.π p)) (s p) o (valid p)
  have rest (p : Q'.all.ι) {o} (occurs : (M (j p) (l (Q'.π p)) (s p)).Occurs o) :=
    fits _ (room (Q'.π p)) (kept p occurs)
  refine ((LStgX.oneRound (Q := Q') (s := s) (M := fun p => M (j p) (l (Q'.π p))) (a := fun p => a (j p) (l (Q'.π p)))
    (L := fun p s x => .rounds (M (j p)) (a (j p)) (f (j p)) (r (Q'.π p)) (l (Q'.π p) + 1) (f (j p) _ s x))
    (γ := fun p => γ (j p) _ (s p)) (δ := fun p x => δ (j p) _ _ (f (j p) _ (s p) x))
    (g := fun i => g (x i) (l i)) (g' := fun i => Trial.height (z (x i)) (g (x i)) (r i) (l i + 1))
    (e := fun i => e (x i) (r i)) fine' state (hP.le (base.all.trans Ctx.Le.refl.ext))
    (fun p => hγ _ _ (lt (Q'.π p)) _ (valid p)) (fun p o occurs => ⟨fun _ => Trial.occurs_rounds (I := fun _ => P _)
      (keeps _) (room _) (kept p occurs), rest p occurs⟩) (outputs.le round.all)
    (ha.le round.all.under) ((each.via fine₁ round).widen later fun _ => Nat.le_add_right ..)
    ?_).mono (fun _ => (one_mul _).ge) (fun _ => le_rfl) fun _ => le_rfl).retask fun p => ?_
  · let o (p : Q'.all.ι) := (M (j p) (l (Q'.π p)) (s p)).Occurs
    let Q₂ := (Q'.ext _ fun p k => k = s p).ext (fun p => O (j p.1) (l (Q'.π p.1))) fun p => o p.1
    have value : Poly Q₂.all fun p => a (j p.1.1) _ p.2.1 := ha.le round.all.under
    have fine₃ := (fine₁.ext (outputs.le round.all)).ext value.small
    have updated : Poly (Q₂.all.ext _ fun p x => x = a (j p.1.1) _ p.2.1) fun p => f _ _ (s p.1.1.1) p.2.1 :=
      hf.le (round.all.ext.ext.cut .var fun p => ⟨_, p.1.2.2, p.2.2⟩)
    let Q₃ := Q₂.ext (fun p => A (j p.1.1) (l (Q'.π p.1.1))) fun p x => x = a (j p.1.1) _ p.2.1
    let ψ (p : Q₃.all.ι) : (Q.ext σ P).all.ι := ⟨j p.1.1.1, f _ _ (s p.1.1.1) (a _ _ p.1.2.1), kept _ p.1.2.2⟩
    have inside : Q₃.Hom Q' (fun i => i) fun p => p.1.1.1 := ⟨fun _ => rfl, .refl, Ctx.Le.refl.ext⁺⟩
    have computed : Q₃.all.Le (Q.ext σ P).all ψ := (base.all.trans Ctx.Le.refl.ext).ext.ext.ext.cut
      (x := fun p => (ψ p).2.1) (updated.congr fun p => congrArg (f _ _ _) p.2.2) fun p => (ψ p).2.2
    have call := LJob.pred (Q := Q.ext σ P) (S := fun i _ => S i) (e := e) (t := t) he fine₃ inside computed
      (fun _ => rfl) fine
    exact (call.mono (fun _ => le_rfl) (fun _ => zero_le) fun _ => le_rfl).retask
      fun p => congrArg (Trial.roundsTask _ _ · _) (next (Q'.π p.1.1.1)).symm
  · exact congrArg (CellTask.mk _ _ _ · _) (funext fun x => propext (Trial.amp_rounds x).symm)

/-- `n` rounds of the sizes `N i l`. The circuit for `r + 1` rounds calls that for `r` rounds while the output of `M`
lies in a cell, and the state and the value on local tapes. -/
theorem CTrial.rounds (hQ : Q.Fine) (hn : PolyU Q.par n) (hW : Poly Q.par W) (hP : Small Q.all σ P) {s : ∀ j, σ j}
    (hs : Poly Q.all s) (start : ∀ j, P j (s j))
    (keeps : ∀ j, ∀ l < n (Q.π j), ∀ s o, P j s → (M j l s).Occurs o → P j (f j l s (a j l o)))
    (hM : CTrial ((Q.ext σ P).round n) (fun p => N p.1 p.2.1.n) (fun p => W p.1) fun p => M p.1.1 p.2.1.n p.1.2.1)
    (ha : Poly (((Q.ext σ P).round n).all.ext _ fun p => (M p.1.1 p.2.1.n p.1.2.1).Occurs)
      fun p => a p.1.1.1 p.1.2.1.n p.2.1)
    (hf : Poly (((Q.ext σ P).round n).all.ext (fun p => A p.1.1 p.2.1.n) fun p x =>
      ∃ o, (M p.1.1 p.2.1.n p.1.2.1).Occurs o ∧ x = a p.1.1 p.2.1.n o) fun p => f p.1.1.1 p.1.2.1.n p.1.1.2.1 p.2.1) :
    CTrial Q (fun i => ∑ l ∈ Finset.range (n i), (N i l + 1)) W
      fun j => .rounds (M j) (a j) (f j) (n (Q.π j)) 0 (s j) := by
  classical
  have fine := hQ.ext hP
  obtain ⟨ζ₀, z, hζ, tidyζ, -, p, hp, last⟩ := (returning (N := fun _ => 0) fine hW .var).exists_lay
  obtain ⟨γ₀, g₀, hγ, tidyγ, each⟩ := hM.exists_lay
  obtain ⟨q, hq, le, each⟩ := each.unpar fine ((Small.un hn.bd).mono fun _ _ => le_of_lt) hp
  let ζ j s : Lay Unit := if h : P j s then ζ₀ ⟨j, s, h⟩ else .unit
  let γ j l s : Lay (M j l s).T :=
    if h : P j s ∧ l < n (Q.π j) then γ₀ ⟨⟨j, s, h.1⟩, ⟨l⟩, h.2⟩ else Lay.unit.comap fun _ => ()
  let g i l : ℕ := if h : l < n i then g₀ ⟨i, ⟨l⟩, h⟩ else 0
  have eζ p : ζ₀ p = ζ p.1 p.2.1 := (dite_eq_left p.2.2 : ζ p.1 p.2.1 = _).symm
  have eγ p : γ₀ p = γ p.1.1 p.2.1.n p.1.2.1 := (dite_eq_left ⟨p.1.2.2, p.2.2⟩ : γ p.1.1 p.2.1.n p.1.2.1 = _).symm
  have eg : g₀ = fun p => g p.1 p.2.1.n := funext fun p => (dite_eq_left p.2.2 : g p.1 p.2.1.n = _).symm
  rw [show ζ₀ = _ from funext eζ] at hζ tidyζ last
  rw [show γ₀ = _ from funext eγ] at hγ tidyγ each
  rw [eg] at hγ
  replace hζ j s (h : P j s) : (ζ j s).w = 0 ∧ (ζ j s).g = z (Q.π j) := (hζ ⟨j, s, h⟩).imp_right And.left
  replace hγ j l (hl : l < n (Q.π j)) s (h : P j s) : (γ j l s).w = 0 ∧ (γ j l s).g = g (Q.π j) l ∧
      (γ j l s).InjOn ((M j l s).amp · ≠ 0) := hγ ⟨⟨j, s, h⟩, ⟨l⟩, hl⟩
  let δ j := Trial.trash (a j) (f j) (z (Q.π j)) (g (Q.π j)) (ζ j) (γ j)
  have round {K : Type} {u : ∀ j l s, (M j l s).T → K → Bool}
      (h : ((Q.ext σ P).round n).Kept (fun p => M p.1.1 p.2.1.n p.1.2.1) fun p => u _ _ p.1.2.1) l :
      BitsOf (fun p : Σ j, σ j => Q.π p.1) (fun p t => l < n (Q.π p.1) ∧ P p.1 p.2 ∧ (M p.1 l p.2).amp t ≠ 0)
        (fun p => u p.1 l p.2) fun p => (M p.1 l p.2).kept :=
    h.pullOn (fun i hl => ⟨i, ⟨l⟩, hl⟩) fun p t o => ⟨o.1, ⟨⟨p.1, p.2, o.2.1⟩, ⟨l⟩, o.1⟩, t, rfl, o.2.2, rfl, rfl⟩
  have tidy r := Trial.tidy_trash (π := Q.π) (z := z) (g := g) keeps hζ hγ
    (tidyζ.pull id fun p t o => ⟨⟨p.1, p.2, o⟩, t, rfl, ((Trial.amp_shown ..).trans (Trial.amp_pure ..)).trans_ne
      one_ne_zero, rfl, rfl⟩)
    (round (u := fun j l s t => (enc ((M j l s).out t)).bitAt) hM.out) (round (u := fun j l s => (γ j l s).bits) tidyγ)
    r 0
  let w i := (q i + 2) * (W i + 1)
  have window : Poly Q.par w := (hq.toPoly.nat_add (.const 2)).nat_mul (hW.nat_add (.const 1))
  have he : Poly (Q.par.ext (fun _ => UnaryNumber) fun i l => l.n ≤ n i) fun p => w p.1 + 2 * p.2.1.n :=
    window.weaken.nat_add ((Poly.const 2).nat_mul Poly.var.un_n.toPoly)
  have step := LJob.rounds_succ (S := fun i => w i) fine hn hP keeps hζ hγ he hM.small each ha hf
  have all := LJob.natRec (rev := False) (Q := Q.ext σ P) (S := fun i _ => w i) (e := fun i r => w i + 2 * r)
    (t := fun p r => Trial.roundsTask (δ p.1) r (n (Q.π p.1) - r) p.2.1)
    (w := fun _ _ => 1) (N := fun i r => N i (n i - (r + 1)) + 1)
    (N' := fun i r => ∑ k ∈ Finset.range r, (N i (n i - 1 - k) + 2)) hn he
    ((CJob.widen (Q := Q.ext σ P) hW hq le last).mono (fun _ => le_rfl) (fun _ => zero_le) fun _ => le_rfl) step
    fun i r _ => by rw [Finset.sum_range_succ, Nat.sub_sub, add_comm 1 r]; omega
  have started := (all.via hQ (φ := fun j => ⟨j, s j, start j⟩) ⟨fun _ => rfl, .refl, Ctx.Le.refl.cut hs start⟩).retask
    (t' := fun j => Trial.roundsTask (δ j) (n (Q.π j)) 0 (s j)) fun j =>
      congrArg (Trial.roundsTask (δ j) _ · _) (Nat.sub_self _)
  have fits j := Trial.trash_fits (a := a j) (f := f j) (keeps j) (hζ j) (hγ j) (Nat.zero_add _).le (start j)
  refine ⟨hP.mono fun j _ => Trial.occurs_rounds (I := fun _ => P j) (keeps j) (Nat.zero_add _).le (start j),
    .of_index (fun i p => (.replicate (n i) true ++ false :: p.1, p.2)) fun _ t _ => Trial.out_rounds t,
    fun j => δ j _ 0 (s j), fun j => (fits j).imp_right And.right, .at_stage fun r => (tidy r).pull id
      fun j t o => ⟨⟨j, s j⟩, t, rfl, ⟨(Nat.zero_add _).trans_le o.1, start j, o.2⟩, rfl, rfl⟩,
    (started.absorb (.const 2) fun i => ?_).cjob hW ((hq.bd.add (.const 2)).add ((PBd.const 2).mul hn.bd))
      (fun i => Nat.cast_le.2 (Nat.mul_le_mul_right _ (Nat.le_add_right ..))) fun i => by unfold w; nlinarith⟩
  rw [Finset.sum_range_reflect (fun l => N i l + 2), mul_add, Finset.mul_sum]
  exact le_add_right (Finset.sum_le_sum fun _ _ => by omega)

end QL
