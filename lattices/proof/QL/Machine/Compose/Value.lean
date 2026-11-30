/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Machine.Guest.Behind
import QL.Machine.Text.Code
public import QL.Machine.Compose.Call
public import Crypto.Asm.Sound
import Crypto.Machine.Paths
import Crypto.Words.Memory
import Crypto.Asm.Lift
public import Crypto.Asm.Exec
public import QL.Text.Alg.Cost.Rounds

/-! # The value of structured code that need not halt

`c.Value Z V τ w C post μ B`: wherever `c` stands in a program, the run from a store that shows `C` is worth at most `B`
at every time, if the run after `c` is worth `post`. -/

public section

open scoped ENNReal

namespace QL.Tape

open Crypto Crypto.Comp Crypto.Asm ITree
open Prog (Store Control)

/-- What the stores of the machine keep between the parts of a code: the literals are loaded, the space is bounded. -/
structure Invariant : Type where
  pool : Pool
  space : ℕ∞
  Holds : Store → Prop
  loaded : ∀ D, Holds D → pool.Loaded D
  fits : ∀ D, Holds D → D.fp ≤ space

/-- Nothing is claimed of the space. -/
abbrev Invariant.anySpace (p : Pool) : Invariant := ⟨p, ⊤, p.Loaded, fun _ => id, fun _ _ => le_top⟩

variable {Ω Ξ ω : Type} {Θ : QSig Ω Ξ} {Z : Invariant} {V : FnT (effSig Θ) ω} {τ B : ℝ≥0∞} {w : ℕ}
  {c : Code Ω Ξ} {C : Store} {post : Store → ω → ℝ≥0∞} {μ : ω}

/-- The run of `c` from `C` is worth at most `B`, a step being worth `τ` and the last store `post`. -/
def _root_.Crypto.Asm.Code.Value [W : Watch] (c : Code Ω Ξ) (Z : Invariant) (V : FnT (effSig Θ) ω) (τ : ℝ≥0∞) (w : ℕ)
    (C : Store) (post : Store → ω → ℝ≥0∞) (μ : ω) (B : ℝ≥0∞) : Prop :=
  c.pool ⊆ Z.pool → ∀ ⦃P pc rest⦄, Prog.drop P pc = c.emit pc rest → ∀ ⦃D⦄, decode D = C → Z.Holds D →
    ∀ ⦃last⦄ ⦃n : ℕ⦄, n ≤ W.horizon → (∀ E μ, Z.Holds E →
      Upto V τ last Z.space w n (.root P (pc + c.size) id w E) μ (post (decode E) μ)) →
    Upto V τ last Z.space w n (.root P pc id w D) μ B

private theorem final_of_drop {P : Prog Ω Ξ} {pc} {E : Store} (h : P.drop pc = .nil) :
    (Control.root P pc id w E : Control Ω Ξ Unit).Final := Control.final_root.2 (by rw [Prog.at?_eq, h]; rfl)

private theorem size_text (c : Code Ω Ξ) : (c.emit 0 .nil).size = c.size := c.size_emit 0 .nil

/-- The text of a code stands wherever the code is emitted; its jumps, which stay inside it, are moved. -/
private theorem at?_emit {φ : ℕ → ℕ} {pc j i} (rest : Prog Ω Ξ) (moved : ∀ t ≤ c.size, φ t = pc + t)
    (hi : (c.emit 0 .nil).at? j = some i) : (c.emit pc rest).at? j = some (i.retarget φ) := by
  have inside {t} (e : i.target = some t) := moved t ((c.target_emit 0 hi e).2.trans_eq (Nat.zero_add _))
  have lt : j < (c.emit pc .nil).size := c.size_emit pc .nil ▸ size_text c ▸ Prog.at?_some_lt hi
  rw [show c.emit pc rest = _ from (c.append_emit pc .nil rest).symm, Prog.at?_append _ _ _ lt, c.emit_eq,
    Prog.at?_later, Code.text, hi]
  cases i <;> first | rfl | simp [Instr.later, Instr.retarget, inside rfl, Nat.add_comm]

end QL.Tape

namespace Crypto.Asm.Code.Value

open QL QL.Tape Crypto.Comp ITree
open Prog (Store Control)

variable {Ω Ξ ω : Type} {Θ : QSig Ω Ξ} {Z : Invariant} {V : FnT (effSig Θ) ω} {τ B B' : ℝ≥0∞} {w : ℕ}
  {c c₁ c₂ : Code Ω Ξ} {t t' : Test} {C : Store} {post post' : Store → ω → ℝ≥0∞} {μ : ω} {W : Watch}

theorem top : c.Value Z V τ w C post μ ⊤ := fun _ _ _ _ _ _ _ _ _ _ _ _ => .top

theorem mono (h : c.Value Z V τ w C post' μ B') (after : ∀ E μ, post E μ ≤ post' E μ) (hB : B' ≤ B) :
    c.Value Z V τ w C post μ B :=
  fun hp _ _ _ hP _ hC hD _ _ soon rest =>
    (h hp hP hC hD soon fun E μ hE => (rest E μ hE).mono le_rfl (after ..)).mono le_rfl hB

theorem le (h : c.Value Z V τ w C post μ B') (hB : B' ≤ B) : c.Value Z V τ w C post μ B := h.mono (fun _ _ => le_rfl) hB

theorem of_iInf {ι : Sort*} {b : ι → ℝ≥0∞} (h : ∀ i, c.Value Z V τ w C post μ (b i)) :
    c.Value Z V τ w C post μ (⨅ i, b i) :=
  fun hp _ _ _ hP _ hC hD _ _ soon rest m hm => le_iInf fun i => h i hp hP hC hD soon rest m hm

theorem of_iInf₂ {ι : Sort*} {κ : ι → Sort*} {b : ∀ i, κ i → ℝ≥0∞} (h : ∀ i j, c.Value Z V τ w C post μ (b i j)) :
    c.Value Z V τ w C post μ (⨅ (i) (j), b i j) := of_iInf fun i => of_iInf (h i)

theorem of_pool (h : c.pool ⊆ Z.pool → c.Value Z V τ w C post μ B) : c.Value Z V τ w C post μ B := fun hp => h hp hp

/-- The store of the machine may be assumed to keep the invariant. -/
theorem of_holds (h : ∀ D, decode D = C → Z.Holds D → c.Value Z V τ w C post μ B) : c.Value Z V τ w C post μ B :=
  fun hp _ _ _ hP D hC hD => h D hC hD hp hP hC hD

/-- A stronger invariant, chosen for the first store, may be kept during the run. -/
theorem of_stronger (h : ∀ D, Z.Holds D → ∃ (I : Store → Prop) (le : ∀ E, I E → Z.Holds E), I D ∧
    c.Value ⟨Z.pool, Z.space, I, fun E e => Z.loaded E (le E e), fun E e => Z.fits E (le E e)⟩ V τ w C post μ B) :
    c.Value Z V τ w C post μ B := fun hp _ _ _ hP D hC hD _ _ soon rest =>
  have ⟨_, le, first, value⟩ := h D hD
  value hp hP hC first soon fun E μ hE => rest E μ (le E hE)

theorem skip : Code.skip.Value Z V τ w C post μ (post C μ) := by
  rintro - P pc _ - D rfl hD _ _ - rest
  exact rest D μ hD

/-- `mid` is what the store between the two parts is worth. -/
theorem seq {mid : Store → ω → ℝ≥0∞} (h₁ : c₁.Value Z V τ w C mid μ B)
    (h₂ : ∀ E μ, c₂.Value Z V τ w E post μ (mid E μ)) : (c₁ ;; c₂).Value Z V τ w C post μ B := by
  intro hp P pc _ hP D hC hD _ _ soon rest
  obtain ⟨hp₁, hp₂⟩ := Pool.union_subset.1 hp
  exact h₁ hp₁ hP hC hD soon fun E μ hE =>
    h₂ _ μ hp₂ (drop_code hP) rfl hE soon fun F μ hF => Nat.add_assoc .. ▸ rest F μ hF

/-- The least bound. -/
noncomputable def least [Watch] (c : Code Ω Ξ) (Z : Invariant) (V : FnT (effSig Θ) ω) (τ : ℝ≥0∞) (w : ℕ)
    (post : Store → ω → ℝ≥0∞) (C : Store) (μ : ω) : ℝ≥0∞ := sInf {B | c.Value Z V τ w C post μ B}

theorem least_le (h : c.Value Z V τ w C post μ B) : least c Z V τ w post C μ ≤ B := sInf_le h

theorem value_least : c.Value Z V τ w C post μ (least c Z V τ w post C μ) :=
  fun hp _ _ _ hP _ hC hD _ _ soon rest m hm => le_sInf fun _ value => value hp hP hC hD soon rest m hm

/-- The store between the two parts is worth what the second part makes of it. -/
theorem seq_least (h : c₁.Value Z V τ w C (least c₂ Z V τ w post) μ B) : (c₁ ;; c₂).Value Z V τ w C post μ B :=
  h.seq fun _ _ => value_least

/-- The text, as a program of its own. -/
theorem goes_text (h : c.Value Z V τ w C post μ B) (hp : c.pool ⊆ Z.pool) {D} (hC : decode D = C) (hD : Z.Holds D)
    {last : Store → ω → ℝ≥0∞} (le : ∀ E μ, Z.Holds E → last E μ ≤ post (decode E) μ) :
    Goes V τ last Z.space w (c.emit 0 .nil) D μ B := fun _ soon =>
  h hp (rest := .nil) rfl hC hD soon fun E μ hE =>
    (Upto.final (final_of_drop (drop_code (pc := 0) rfl)) (Z.fits E hE)).mono le_rfl (le E μ hE)

variable (hV : V.Good ⊤)
include hV

/-- What holds of the text as a program of its own holds wherever the code stands. -/
theorem of_goes_text (h : c.pool ⊆ Z.pool → ∀ D, decode D = C → Z.Holds D → Goes V τ
    (fun E μ => ⨅ _ : Z.Holds E, post (decode E) μ) Z.space w (c.emit 0 .nil) D μ B) : c.Value Z V τ w C post μ B := by
  intro hp P pc rest hP D hC hD last n soon after
  have ended (E μ) : Upto V τ last Z.space w n (.root P (pc + c.size) id w E) μ
      (⨅ _ : Z.Holds E, post (decode E) μ) := fun m hm => le_iInf fun hE => after E μ hE m hm
  have inside {j i} (hi : (c.emit 0 .nil).at? j = some i) : j < c.size := size_text c ▸ Prog.at?_some_lt hi
  have moved {j i} (hi : (c.emit 0 .nil).at? j = some i) :
      P.at? (pc + min j c.size) = some (i.retarget fun j => pc + min j c.size) := by
    rw [min_eq_left (inside hi).le, Prog.at?_eq, Prog.drop_add, hP, ← Prog.at?_eq]
    exact at?_emit rest (fun t le => by rw [min_eq_left le]) hi
  obtain empty | pos := c.size.eq_zero_or_pos
  · obtain _ | n := n
    · exact nofun
    have run := h hp D hC hD _ soon 0 n.succ_pos
    rw [runValue_final (by simp [Control.Final, size_text, empty])] at run
    exact (empty ▸ ended D μ).mono le_rfl ((le_iInf fun _ => le_rfl).trans run)
  refine Upto.placed (φ := fun j => pc + min j c.size) (ψ := fun j => pc + min (j + 1) c.size - 1) (pc := 0) hV
    ⟨fun j i hi => ⟨moved hi, by have := inside hi; omega⟩, fun j => by omega⟩ (fun j lt => ?_)
    (fun j le E μ => by simpa only [min_eq_right (size_text c ▸ le)] using ended E μ) (h hp D hC hD n soon)
  obtain ⟨i, hi⟩ := Option.ne_none_iff_exists'.1 (mt Prog.at?_eq_none_iff.1 lt.not_ge)
  exact Prog.at?_some_lt (moved hi)

/-- What is paid after the end may be paid before. -/
theorem of_le (h : c.Value Z V τ w C post' μ B) {x : ℝ≥0∞} (le : ∀ E μ, post E μ ≤ x + post' E μ) :
    c.Value Z V τ w C post μ (x + B) :=
  of_goes_text hV fun hp _ hC hD => (h.goes_text hp hC hD (last := fun E μ => ⨅ _ : Z.Holds E, post' (decode E) μ)
    fun _ _ hE => iInf_le _ hE).of_le hV (fun _ _ => ENNReal.add_iInf ▸ iInf_mono fun _ => le ..) le_rfl

theorem later (h : c.Value Z V τ w C post μ B) (x : ℝ≥0∞) :
    c.Value Z V τ w C (fun E μ => τ * x + post E μ) μ (τ * x + B) := h.of_le hV fun _ _ => le_rfl

/-- A jump. -/
private theorem upto_test {P rest : Prog Ω Ξ} {pc l n : ℕ} {D last} (hP : P.drop pc = t.emit l rest)
    (hp : t.pool ⊆ Z.pool) (hD : Z.Holds D) {pc'} (taken : t.Holds (decode D) → pc' = l)
    (passed : ¬t.Holds (decode D) → pc' = pc + t.size)
    (h : Upto V τ last Z.space w n (.root P pc' id w D) μ B) :
    Upto V τ last Z.space w (n + t.size) (.root P pc id w D) μ (τ * t.size + B) := by
  have jump {i} (hi : P.at? pc = some i) (ne : ∀ a p l, i ≠ .atom (.ald a p l))
      (e : Prog.nextInstr Θ (.root P pc id w D) w i = .done (.root P pc' id w D, 1)) :
      Upto V τ last Z.space w (n + 1) (.root P pc id w D) μ (τ * (1 : ℕ) + B) :=
    h.silent hV (by simp [hi]) (Z.fits D hD) ((Control.next_of_some (c := .root P pc id w D) hi).trans e)
      (allowed_of_ne hi ne)
  cases t with
  | never => simpa [passed id] using h
  | always => exact jump (Prog.at?_of_drop hP) nofun (taken trivial ▸ rfl)
  | zero d =>
    refine jump (Prog.at?_of_drop hP) nofun ?_
    by_cases e : D.regs (2 * d) = 0
    · simp only [Prog.nextInstr, Control.root_C, e, taken e, ite_true]; rfl
    · simp only [Prog.nextInstr, Control.root_C, e, passed e, ite_false, Test.size]; rfl
  | eq a b =>
    simp only [Test.pool, Pool.union_subset] at hp
    simp only [Test.size, Test.Holds, ← (Z.loaded D hD).aop hp.1, ← (Z.loaded D hD).aop hp.2] at taken passed
    refine jump (Prog.at?_of_drop hP) nofun ?_
    by_cases e : D.aregs a.lower = D.aregs b.lower
    · simp only [Prog.nextInstr, Control.root_C, e, taken e, ite_true]; rfl
    · simp only [Prog.nextInstr, Control.root_C, e, passed e, ite_false]; rfl

theorem ite_pos (ht : t.Holds C) (h : c₁.Value Z V τ w C post μ B) :
    (ite t c₁ c₂).Value Z V τ w C post μ (τ * t.size + B) := by
  rintro hp P pc _ hP D rfl hD _ n soon rest
  simp only [Code.pool, Pool.union_subset] at hp
  refine (upto_test hV hP hp.1.1 hD (fun _ => rfl) (absurd ht) ?_).mono le_self_add le_rfl
  exact h hp.1.2 ((Prog.drop_add P _ 1).trans (congrArg (Prog.drop · 1) (drop_code (drop_test hP)))) rfl hD soon
    fun E μ hE => by simpa only [Code.size, Nat.add_assoc] using rest E μ hE

theorem ite_neg (ht : ¬t.Holds C) (h : c₂.Value Z V τ w C (fun E μ => τ + post E μ) μ B) :
    (ite t c₁ c₂).Value Z V τ w C post μ (τ * t.size + B) := by
  rintro hp P pc _ hP D rfl hD _ n soon rest
  simp only [Code.pool, Pool.union_subset] at hp
  refine (upto_test hV hP hp.1.1 hD (absurd · ht) (fun _ => rfl) ?_).mono le_self_add le_rfl
  refine h hp.2 (drop_test hP) rfl hD soon fun E μ hE => ?_
  simp only [Code.size, ← Nat.add_assoc] at rest
  exact (upto_test hV (t := .always) (drop_code (drop_test hP)) (Pool.empty_subset _) hE (fun _ => rfl)
    (absurd trivial) (rest E μ hE)).mono le_self_add (by simp)

open _root_.Classical in
/-- The loop, which need not end. `X k` bounds what the first `k` rounds are worth. -/
theorem loop (X : ℕ → Store → ω → ℝ≥0∞) (exit : ∀ k E μ, t.Holds E → τ * t.size + post E μ ≤ X (k + 1) E μ)
    (round : ∀ k E μ, ¬t.Holds E → ∃ x, τ * t.size + x ≤ X (k + 1) E μ ∧
      c.Value Z V τ w E (fun F μ => τ * t'.size + if t'.Holds F then X k F μ else post F μ) μ x)
    (hB : ∀ k : ℕ, k ≤ W.horizon → X k C μ ≤ B) : (loop t c t').Value Z V τ w C post μ B := by
  rintro hp P pc _ hP D rfl hD last n soon rest
  simp only [Code.pool, Pool.union_subset] at hp
  simp only [Code.size, ← Nat.add_assoc] at rest
  suffices ∀ k ≤ n, ∀ D μ, Z.Holds D → Upto V τ last Z.space w k (.root P pc id w D) μ (X k (decode D) μ) from
    (this n le_rfl D μ hD).mono le_rfl (hB n soon)
  intro k hk
  induction k with
  | zero => exact fun _ _ _ => nofun
  | succ k ih =>
    intro D μ hD
    by_cases ht : t.Holds (decode D)
    · exact (upto_test hV hP hp.1.1 hD (fun _ => rfl) (absurd ht) (rest D μ hD)).mono (le_add_right hk) (exit _ _ _ ht)
    obtain ⟨x, le, body⟩ := round k _ μ ht
    refine (upto_test hV hP hp.1.1 hD (absurd · ht) (fun _ => rfl)
      (body hp.1.2 (drop_test hP) rfl hD ((Nat.cast_le.2 hk).trans soon) fun E μ hE => ?_)).mono
        le_self_add le
    dsimp only
    split
    · next back =>
      refine (upto_test hV (drop_code (drop_test hP)) hp.2 hE (fun _ => rfl) (absurd back)
        (ih (by omega) E μ hE)).mono ?_ le_rfl
      cases t'
      exacts [back.elim, le_rfl, le_rfl, le_rfl]
    · next out =>
      exact (upto_test hV (drop_code (drop_test hP)) hp.2 hE (absurd · out) (fun _ => rfl)
        (rest E μ hE)).mono (le_add_right hk) le_rfl

theorem loop_exit (ht : t.Holds C) : (Code.loop t c t').Value Z V τ w C post μ (τ * t.size + post C μ) := by
  rintro hp P pc _ hP D rfl hD last n soon rest
  simp only [Code.pool, Pool.union_subset] at hp
  simp only [Code.size, ← Nat.add_assoc] at rest
  exact (upto_test hV hP hp.1.1 hD (fun _ => rfl) (absurd ht) (rest D μ hD)).mono le_self_add le_rfl

/-- One round, and then the loop again. -/
theorem loop_again (ht : ¬t.Holds C) (h : c.Value Z V τ w C (fun E μ => τ + least (whileNot t c) Z V τ w post E μ) μ
    B) :
    (whileNot t c).Value Z V τ w C post μ (τ * t.size + B) := by
  rintro whole P pc _ hP D rfl hD last n soon rest
  have hp := whole
  simp only [Code.pool, Pool.union_subset] at hp
  refine (upto_test hV hP hp.1.1 hD (absurd · ht) (fun _ => rfl) (h hp.1.2 (drop_test hP) rfl hD soon
    fun E μ hE => ?_)).mono le_self_add le_rfl
  exact (upto_test hV (drop_code (drop_test hP)) hp.2 hE (fun _ => rfl) (absurd trivial)
    (value_least whole hP rfl hE soon rest)).mono le_self_add (by simp [Test.size])

/-! ## Parts that halt -/

omit hV in
/-- The text of a code that halts, at the end of a program, from a store in which its literals are loaded. -/
theorem _root_.Crypto.Asm.Code.Runs.text {α : Type} {p F} {u : Comp Θ α} {Q : α → Store → ℕ → Prop} {q : Pool} {D}
    (h : c.Runs Θ p F w (decode D) u Q) (hp : c.pool ⊆ q) (hD : q.Loaded D) {P : Prog Ω Ξ} {pc}
    (hP : P.drop pc = c.emit pc .nil) :
    P.Runs Θ w pc D u fun a E κ => ∃ n, Q a (decode E) n ∧ κ.steps ≤ n ∧ q.Loaded E ∧
      Near c.dests F.mem D ⊤ E ∧ ∀ (T : ℕ) (A : Finset ℕ), (∀ a, D.aregs a ≤ T) → F.mem ⊆ A →
        κ.space ≤ (D.fp + spaceBound c.dests (T + 2 ^ 64 * n) A : ℕ) + F.hosted := by
  let X : Setting := { c.setting F D with pool := q, regs := c.dests }
  have top (a) : D.aregs a ≤ X.top := by
    dsimp only [X]
    split
    exacts [le_top, le_iSup (fun a => (D.aregs a : ℕ∞)) a]
  rw [← map_fst_weigh (p := Eff.charge p) 0 u]
  refine .map (.of_bind_done ((h.emits (X := X) ⟨le_rfl, (ite_eq_left ·), hp, le_rfl⟩).runs h.total hP rfl hD
    (n₀ := 0) (.refl fun a => le_add_right (top a)) 0 fun a n m δ E hQ hs => runs_done hP
      ⟨n, hQ, by have := hs.steps; simp; omega, hs.loaded, hs.near.mono le_top, fun T A hT hA => ?_⟩))
  obtain free | finite := eq_or_ne F.hosted ⊤
  · simp [free]
  rw [Cost.add_space, Nat.mono_cast.map_max]
  exact (max_le hs.space hs.near.fp_le).trans (add_le_add_left (Setting.peak_le
    ((ite_eq_right finite).trans_le (iSup_le fun a => Nat.cast_le.2 (hT a))) hA (zero_add n).le) _)

variable {p : Pool} {α : Type} {u : Comp Θ α} {X : α → ω → ℝ≥0∞} {N : ℕ} {F : WriteSet}

/-- A part that runs as `u` within `N` steps. -/
theorem of_runs (h : c.Runs Θ 0 F w C u fun a E n => n ≤ N ∧ ∀ μ, post E μ ≤ X a μ)
    (sparing : ∀ n D, Sparing Θ w n (.root (c.emit 0 .nil) 0 id w D) := by exact fun _ _ => sparing_idle) :
    c.Value (.anySpace p) V τ w C post μ (τ * N + val V u X μ) :=
  of_goes_text hV fun hp _ hC hD => .of_runs hV (((hC ▸ h).text hp hD rfl).mono
    fun _ _ _ ⟨_, ⟨few, worth⟩, steps, loaded, _⟩ _ =>
      ⟨le_top, 0, steps.trans few, fun μ => (iInf_le _ loaded).trans ((worth μ).trans le_add_self)⟩)
    fun _ _ => sparing ..

theorem atom_of_keeps (a : Atom) (keeps : ∀ D, decode D = C → Z.Holds D → Z.Holds (a.lower.act D))
    (loads : ∀ D, decode D = C → ∀ A : ℕ, W.own ≤ A → a.lower.Loads A D := by
      exact fun _ _ _ le => (Watch.not_idle_le le).elim) :
    (atom a).Value Z V τ w C post μ (τ * a.steps C + post (a.act C) μ) := by
  rintro hp P pc _ hP D rfl hD _ n - rest
  obtain ⟨shown, cost, -⟩ := (Z.loaded D hD).atom hp
  exact ((shown ▸ rest _ μ (keeps D rfl hD)).silent_le hV (by simp [Prog.at?_of_drop hP]) (Z.fits D hD)
    (Control.next_of_some (c := .root P pc id w D) (Prog.at?_of_drop hP)) cost fun A le _ hu => by
      cases (Prog.at?_of_drop hP).symm.trans hu
      exact loads D rfl A le).mono n.le_succ le_rfl

omit hV in
/-- Nothing is claimed of an instruction that is carried out when the run is no longer watched. -/
theorem atom_of_watched {a : Atom} (h : (∀ j, C.aregs j ≤ W.top) → (atom a : Code Ω Ξ).Value Z V τ w C post μ B) :
    (atom a : Code Ω Ξ).Value Z V τ w C post μ B := by
  rintro hp P pc _ hP D rfl hD last k soon rest
  by_cases seen : Watched (.root P pc id w D : Control Ω Ξ Unit)
  exacts [h (fun j => seen (areg j)) hp hP rfl hD soon rest,
    .unwatched (by simp [Prog.at?_of_drop hP]) (Z.fits D hD) seen]

/-- The name `o` is called. -/
theorem call_of_keeps {o b v} (hv : b.eval C.aregs = v)
    (keeps : ∀ D y, decode D = C → Z.Holds D → Z.Holds (D.answered v (Θ.inW o) (y : BitVec (Θ.outW o)))) :
    (call o b).Value Z V τ w C post μ
    (τ * Θ.callSteps (.inl o) +
      V ⟨.call o, readBits C.mem v _⟩ (fun y => post (C.answered v (Θ.inW o) y)) μ) := by
  rintro hp P pc _ hP D rfl hD _ n - rest
  obtain rfl := ((Z.loaded D hD).aop hp).trans hv
  exact (Upto.call hV (Prog.at?_of_drop hP) (Z.fits D hD) fun y μ =>
    rest (D.answered _ (Θ.inW o) y) μ (keeps _ _ rfl hD)).mono n.le_succ le_rfl

/-! ## The program -/

/-- The literals are loaded, then the code is run; `T` bounds the first addresses. -/
theorem assemble_within {D : Store} {last : Store → ω → ℝ≥0∞} {T : ℕ∞} (h : c.Value Z V τ w C post μ B)
    (hC : decode D = C) (hp : c.pool = Z.pool) (hT : ∀ a, D.aregs a ≤ T)
    (fits : ∀ E, Near c.written ∅ D (T + 2 ^ 64 * c.pool.length) E → E.fp ≤ Z.space)
    (holds : ∀ E, decode E = C → Near c.written ∅ D ⊤ E → c.pool.Loaded E → Z.Holds E)
    (le : ∀ E μ, Z.Holds E → last E μ ≤ post (decode E) μ) :
    Goes V τ last Z.space w c.assemble D μ (τ * c.pool.length + B) := by
  let X : Setting := ⟨c.pool, c.written, ∅, D, T⟩
  obtain ⟨shown, loaded, steps⟩ := c.pool.execAtoms_load D
  have tame := c.pool.forall_load (Φ := fun u => ∀ T E, Tame ∅ T E u) (fun _ _ _ _ _ => trivial)
    fun _ _ _ => ⟨fun _ _ => trivial, fun _ _ => trivial⟩
  have plain := c.pool.forall_load (Φ := fun u => ∀ a p l, u ≠ .ald a p l) (fun _ _ _ => nofun)
    fun _ _ _ => ⟨nofun, nofun⟩
  refine fun n soon => (prologue_induction (p := c.pool) (c := c) (rest := .nil) (D := D) (J := fun pc E m => ∀ k,
      X.Near k E → k + m ≤ c.pool.length → Upto V τ last Z.space w n (.root c.assemble pc id w E) μ (τ * m + B))
    (fun _ near _ => ?_) (fun pc u E m hu here ih k near few => ?_) 0 (.refl fun a => le_add_right (hT a))
    (by omega)).mono le_rfl (by gcongr)
  · have hP := c.drop_assembleWith c.pool .nil
    simpa [assemble] using h (hp ▸ c.pool.subset_refl) hP (shown.trans hC)
      (holds _ (shown.trans hC) (near.mono le_top) loaded) soon fun E μ hE =>
        (Upto.final (final_of_drop (drop_code hP)) (Z.fits E hE)).mono le_rfl (le E μ hE)
  · exact ((ih _ (near.atom ((written_subset.1 le_rfl).2 u hu) (tame u hu _ E)) (Nat.add_assoc .. ▸ few)).silent hV
      (by simp [assemble, here]) (fits E (near.later (le_of_add_le_left few)))
      (Control.next_of_some (c := .root c.assemble pc id w E) here)
      (allowed_of_ne here fun a p l e => plain u hu a p l (Instr.atom.inj e))).mono n.le_succ
      (by simp [mul_add, add_assoc])

theorem assemble {D : Store} {last : Store → ω → ℝ≥0∞} (h : c.Value (.anySpace c.pool) V τ w C post μ B)
    (hC : decode D = C) (le : ∀ E μ, last E μ ≤ post (decode E) μ) :
    Goes V τ last ⊤ w c.assemble D μ (τ * c.pool.length + B) :=
  h.assemble_within hV (T := ⊤) hC rfl (fun _ => le_top) (fun _ _ => le_top) (fun _ _ _ => id) fun E μ _ => le E μ

end Crypto.Asm.Code.Value

/-! ## A guest -/

namespace Crypto.Asm.Code.Value

open QL QL.Tape Crypto.Comp ITree
open Prog (Store Control)

variable {Ω Ω' Ξ Ξ' ω ω' : Type} [Fintype Ω'] [DecidableEq Ω'] [Fintype Ξ'] [DecidableEq Ξ'] {Θ : QSig Ω Ξ}
  {Θ' : QSig Ω' Ξ'} {Z Z' : Invariant}
  {V : FnT (effSig Θ) ω} {E : FnT (Tape.callSig Θ') ω'} {τ τ' B : ℝ≥0∞} {C : Store} {post : Store → ω → ℝ≥0∞}
  {X : Store → ω' → ℝ≥0∞} {μ : ω} {ν : ω'} {s : Site Ω Ξ Ω' Ξ'} {G : Prog Ω' Ξ'} {b : AOp} {w v ℓ n lv : ℕ}
  {S : ω' → Store → ω → Prop} {φ : ω' → ℝ≥0∞} {space : ℕ∞} {W : Watch}

/-- The call of a guest `G`; neither the guest nor the handlers need halt. `S` ties the state of `E` to the store of the
host and to the state of `V`. The handlers keep `Z'` and do what `E` says of the calls, as do the names that are handed
on; the difference of the prices `τ ≤ τ'` of a step and the savings `φ` pay for them. The end of the guest is worth
`X`. -/
theorem host (hV : V.Good ⊤) (entry : s.frame.Enters s.wid s.emb b C Θ' v ℓ n 0 lv) (pool : Z'.pool = Z.pool)
    (room : space + Z'.space + (Prog.frameWords Θ'.inW Θ'.outW v ℓ n + 2 : ℕ) ≤ Z.space)
    (enter : ∀ D, Z.Holds D → Z'.Holds D) (asked : ∀ o c, s.h o = .code c → ∀ D (q : BitVec (Θ'.inW o)), Z'.Holds D →
      Z'.Holds (D.write (v + ℓ + n) (toWords q)))
    (leave : ∀ D ws, ws.length = n → Z'.Holds D → Z.Holds (D.write (v + ℓ) ws)) (le : τ ≤ τ') (first : S ν C μ)
    (served : ∀ o c, s.h o = .code c → ∀ q ν D μ (Y : BitVec (Θ'.outW o) → ω' → ℝ≥0∞), S ν D μ → ∃ B,
      c.Value Z' V τ w (D.write (v + ℓ + n) (toWords q))
        (fun D' μ' => τ + ⨅ (ν') (_ : S ν' D' μ'), φ ν' + Y (D'.result _) ν') μ B ∧
      τ * Θ'.callSteps (.inl o) + B ≤ φ ν + (τ' * Θ'.callSteps (.inl o) + E ⟨o, q⟩ Y ν))
    (handed : ∀ o o₀, s.h o = .same o₀ → ∀ ν D μ (F : Store) i (Y : Store → ω' → ℝ≥0∞), S ν D μ →
      τ * Θ.callSteps (.inl o₀) + V ⟨.call o₀, readBits F.mem i _⟩
        (fun y μ' => ⨅ (ν') (_ : S ν' D μ'), φ ν' + Y (F.answered i (Θ.inW o₀) y) ν') μ ≤
      φ ν + (τ' * Θ'.callSteps (.inl o) + E ⟨o, readBits F.mem i _⟩ (fun y => Y (F.answered i (Θ'.inW o) y)) ν))
    (guest : Goes (W := W.foreign) (byCalls E) τ' (fun G ν => τ + X G ν) space 0 G (C.guest v ℓ lv) ν B)
    (back : ∀ ν D μ (G : Store), S ν D μ → post (D.write (v + ℓ) (readWords G.mem (G.aregs 0) n)) μ ≤ φ ν + X G ν) :
    (s.run G b).Value Z V τ w C post μ (τ * Prog.entryCost Θ'.inW Θ'.outW v ℓ n 0 lv + (φ ν + B)) := by
  rintro hp P pc _ hP D rfl hD last k soon rest
  simp only [Code.pool, Pool.union_subset, Pool.fold_subset, Finset.mem_univ, forall_const] at hp
  obtain ⟨⟨⟨⟨⟨⟨pb, pℓ⟩, pn⟩, pk⟩, plv⟩, ph⟩, -⟩ := hp
  have answers : BindingsBounded w V E τ τ' (fun ν D μ => Z'.Holds D ∧ S ν (decode D) μ) φ Z'.space
      (fun o => (s.h o).emit) (v + ℓ + n) := by
    refine ⟨le, fun o Q bound q ν D μ Y ⟨holds, tied⟩ => ?_, fun o o₀ bound ν D μ F i Y ⟨holds, tied⟩ => ?_⟩ <;>
      cases own : s.h o <;> rw [own] at bound <;> cases bound
    · refine (served o _ own q ν _ μ Y tied).imp fun B run =>
        ⟨run.1.goes_text (pool ▸ (own ▸ (ph o).2 :)) rfl (asked o _ own D q holds) fun E μ kept => ?_, run.2⟩
      exact add_le_add_right (iInf_mono fun _ => iInf_mono' fun tied => ⟨⟨kept, tied⟩, le_rfl⟩) τ
    · refine le_trans (add_le_add_right (hV.mono_apply _ (fun _ _ _ => ?_) μ) _) (handed o _ own ν _ μ F i Y tied)
      exact iInf_mono fun _ => iInf_mono' fun tied => ⟨⟨holds, tied⟩, le_rfl⟩
  exact Upto.host hV answers room
    (fun ν D μ G ⟨holds, tied⟩ _ => (rest _ μ (leave D _ (length_readWords ..) holds)).mono le_rfl (back ν _ μ G tied))
    (Prog.at?_of_drop hP) (entry.lower (Z.loaded D hD) pb pℓ pn pk plv fun o => (ph o).1) ⟨enter D hD, first⟩
    (Z'.fits D (enter D hD)) guest soon

end Crypto.Asm.Code.Value
