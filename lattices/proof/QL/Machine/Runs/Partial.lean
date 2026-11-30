/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Machine.Runs.Cut
public import QL.Machine.Runs.Watch
public import Crypto.Machine.Transition
import Crypto.Machine.Paths

/-! # Programs that need not halt

The value of a run from a store, given what the last store is worth. Rules: single transitions, two runs in step, a
program that halts on every path. -/

public section

open scoped ENNReal

namespace QL.Tape

open Crypto Crypto.Comp ITree
open Prog (Store Control Embedding)

variable {Ω Ξ ω : Type} {Θ : QSig Ω Ξ} {V : FnT (effSig Θ) ω} {τ B : ℝ≥0∞} {μ : ω} {post post' : Store → ω → ℝ≥0∞}
  {M M' : ℕ∞} {n k w : ℕ} {c c' : Control Ω Ξ Unit} {P : Prog Ω Ξ} {D : Store}

variable [W : Watch]

variable (V τ post M w) in
/-- The value of the run from `c` on the fuel `n`: `τ` for each step, paid when the step is made, and `post` of the last
store; infinite from a state on that takes more than `M` words or whose instruction is not allowed; nothing when the
run is no longer watched. -/
@[expose] noncomputable def runValue : (n : ℕ) → (c : Control Ω Ξ Unit) → ω → ℝ≥0∞
  | 0, c, μ => ⨅ _ : c.fp ≤ M, if c.Final then post c.C μ else 0
  | n + 1, c, μ => ⨅ _ : c.fp ≤ M, if c.Final then post c.C μ else ⨆ _ : Watched c, ⨅ _ : Allowed c,
      ⨅ (k : ℕ) (_ : (c.next Θ w).All fun _ r => r.2 ≤ k), τ * k + val V (c.next Θ w) (fun r => runValue n r.1) μ

variable {W}

theorem runValue_final (h : c.Final) : runValue V τ post M w n c μ = ⨅ _ : c.fp ≤ M, post c.C μ := by
  cases n <;> simp only [runValue, h, ite_true]

theorem runValue_zero (h : ¬c.Final) : runValue V τ post M w 0 c μ = ⨅ _ : c.fp ≤ M, 0 := by
  simp only [runValue, h, ite_false]

theorem runValue_succ (h : ¬c.Final) : runValue V τ post M w (n + 1) c μ =
    ⨅ _ : c.fp ≤ M, ⨆ _ : Watched c, ⨅ (_ : Allowed c) (k : ℕ) (_ : (c.next Θ w).All fun _ r => r.2 ≤ k),
      τ * k + val V (c.next Θ w) (fun r => runValue V τ post M w n r.1) μ := by
  simp only [runValue, h, ite_false]

/-- A transition of at most `k` steps. -/
theorem runValue_succ_le (h : ¬c.Final) (sp : c.fp ≤ M) (cheap : (c.next Θ w).All fun _ r => r.2 ≤ k)
    (ok : Watched c → Allowed c := by exact fun _ => allowed_idle) : runValue V τ post M w (n + 1) c μ ≤
      τ * k + val V (c.next Θ w) (fun r => runValue V τ post M w n r.1) μ :=
  (runValue_succ h).trans_le <| iInf_le_of_le sp <| iSup_le fun seen => iInf_le_of_le (ok seen) (iInf₂_le k cheap)

variable (V τ post M w) in
/-- On every fuel below `n` the value of the run from `c` is at most `B`. -/
@[expose] def Upto [Watch] (n : ℕ) (c : Control Ω Ξ Unit) (μ : ω) (B : ℝ≥0∞) : Prop :=
  ∀ m < n, runValue V τ post M w m c μ ≤ B

variable (V τ post M w) in
/-- The value of the run of `P` from the store `D` is at most `B` at every time that is watched. -/
@[expose] def Goes [W : Watch] (P : Prog Ω Ξ) (D : Store) (μ : ω) (B : ℝ≥0∞) : Prop :=
  ∀ n : ℕ, n ≤ W.horizon → Upto V τ post M w n (.root P 0 id w D) μ B

/-- Steps that are paid at the end of the run cost no more. -/
theorem val_ptree_le_runValue (hV : V.Good ⊤) :
    val V (ptree Θ w n c) (payOn M τ post) μ ≤ runValue (W := .idle) V τ post M w n c μ := by
  induction n generalizing c μ with
  | zero | succ n ih =>
    by_cases hc : c.Final
    · rw [ptree_final hc, runValue_final hc]
      exact iInf_mono fun _ => by simp
    first
    | rw [ptree_zero hc, runValue_zero hc]
      exact iInf_mono fun _ => by simp
    | rw [ptree_succ, runValue_succ hc, val_bind, iSup_pos watched_idle]
      refine le_iInf₂ fun sp _ => le_iInf₂ fun k cheap => val_le hV (fun _ r path μ => ?_) μ
      rw [val_map]
      refine (val_le hV (fun _ l _ μ => ?_) μ).trans (add_le_add_right ih _)
      simp only [payOn, ENNReal.add_iInf, Cost.add_space, Nat.mono_cast.map_max, max_le_iff]
      refine le_iInf fun sp' => iInf_le_of_le ⟨sp, sp'⟩ ?_
      rw [Cost.add_steps, Nat.cast_add, mul_add, add_assoc]
      gcongr
      exact cheap.path path

theorem Goes.priced {ps input F} (h : Goes (W := .idle) V τ (shownBy F) M w P (.start ps input) μ B) (hV : V.Good ⊤) :
    Priced P ps input M V τ F μ B w := fun n => (val_ptree_le_runValue hV).trans (h _ le_top n n.lt_succ_self)

/-- Two runs in step: `R` ties the states of the first to those of the second. -/
theorem runValue_le_of_rel {Ω' Ξ' : Type} {Θ' : QSig Ω' Ξ'} {V' : FnT (effSig Θ') ω} {x : ℝ≥0∞}
    {R : Control Ω' Ξ' Unit → Control Ω Ξ Unit → Prop}
    (space : ∀ c d, R c d → c.fp ≤ M' → d.fp ≤ M)
    (watch : ∀ c d, R c d → ¬c.Final → (Watched d → Watched c) ∧ (Allowed c → Allowed d))
    (final : ∀ c d, R c d → c.Final → c.fp ≤ M' → ∀ μ, Upto V τ post M w n d μ (x + post' c.C μ))
    (next : ∀ c d, R c d → ¬c.Final → ¬d.Final ∧
      (∀ k, ((c.next Θ' w).All fun _ r => r.2 ≤ k) → (d.next Θ w).All fun _ r => r.2 ≤ k) ∧
      ∀ g g' : _ → ω → ℝ≥0∞, (∀ c' d' μ, R c' d' → g d' μ ≤ x + g' c' μ) →
        ∀ μ, val V (d.next Θ w) (fun r => g r.1) μ ≤ x + val V' (c.next Θ' w) (fun r => g' r.1) μ)
    {m} (hm : m < n) {c d} (start : R c d) :
    runValue V τ post M w m d μ ≤ x + runValue V' τ post' M' w m c μ := by
  induction m generalizing c d μ with
  | zero | succ m ih =>
    by_cases hc : c.Final
    · simp only [runValue_final hc, ENNReal.add_iInf]
      exact le_iInf fun sp => final c d start hc sp μ _ hm
    obtain ⟨going, cheap, same⟩ := next c d start hc
    first
    | simp only [runValue_zero hc, runValue_zero going, ENNReal.add_iInf]
      exact le_iInf fun sp => iInf_le_of_le (space c d start sp) zero_le
    | rw [runValue_succ hc, runValue_succ going, ENNReal.add_iInf]
      refine le_iInf fun sp => iInf_le_of_le (space c d start sp) (iSup_le fun seen => ?_)
      simp only [iSup_pos ((watch c d start hc).1 seen), ENNReal.add_iInf, add_left_comm x]
      exact le_iInf fun ok => iInf_le_of_le ((watch c d start hc).2 ok) <| le_iInf₂ fun k le =>
        iInf₂_le_of_le k (cheap k le) <| add_le_add_right (same (runValue V τ post M w m) (runValue V' τ post' M' w m)
          (fun _ _ _ => ih (by omega)) μ) _

/-- Two runs in step: `f` maps the states of the first, which keep `I`, to those of the second. -/
theorem runValue_le_of_map {Ω' Ξ' : Type} {Θ' : QSig Ω' Ξ'} {V' : FnT (effSig Θ') ω} {x : ℝ≥0∞}
    {f : Control Ω' Ξ' Unit → Control Ω Ξ Unit} {I : Control Ω' Ξ' Unit → Prop} (hV' : V'.Good ⊤)
    (space : ∀ c, I c → c.fp ≤ M' → (f c).fp ≤ M)
    (watch : ∀ c, I c → ¬c.Final → (Watched (f c) → Watched c) ∧ (Allowed c → Allowed (f c)))
    (final : ∀ c, I c → c.Final → c.fp ≤ M' → ∀ μ, Upto V τ post M w n (f c) μ (x + post' c.C μ))
    (next : ∀ c, I c → ¬c.Final → ¬(f c).Final ∧ ((c.next Θ' w).All fun _ r => I r.1) ∧
      (∀ k, ((c.next Θ' w).All fun _ r => r.2 ≤ k) → ((f c).next Θ w).All fun _ r => r.2 ≤ k) ∧
      ∀ g : _ → ω → ℝ≥0∞, val V ((f c).next Θ w) (fun r => g r.1) = val V' (c.next Θ' w) fun r => g (f r.1))
    {m} (hm : m < n) {c} (start : I c) :
    runValue V τ post M w m (f c) μ ≤ x + runValue V' τ post' M' w m c μ :=
  runValue_le_of_rel (R := fun c d => I c ∧ f c = d) (by rintro c _ ⟨h, rfl⟩; exact space c h)
    (by rintro c _ ⟨h, rfl⟩; exact watch c h) (by rintro c _ ⟨h, rfl⟩; exact final c h)
    (by
      rintro c _ ⟨h, rfl⟩ hc
      obtain ⟨going, kept, cheap, same⟩ := next c h hc
      exact ⟨going, cheap, fun g g' le μ => same g ▸ val_le hV' (fun _ _ p μ => le _ _ μ ⟨kept.path p, rfl⟩) μ⟩)
    hm ⟨start, rfl⟩

/-- The transitions have the same shape, up to the names of the oracles, and lead to states that are tied. -/
theorem runValue_le_of_lockstep {Ω' Ξ' : Type} {Θ' : QSig Ω' Ξ'} {V' : FnT (effSig Θ') ω} {x : ℝ≥0∞}
    {R : Control Ω' Ξ' Unit → Control Ω Ξ Unit → Prop} (hV : V.Good ⊤)
    {φ : Prog.Transition Θ' → Comp Θ (Control Ω' Ξ' Unit × ℕ)} (worth : ∀ t g, val V (φ t) g = val V' t g)
    (all : ∀ t (Φ : _ → Prop), (t.All fun _ => Φ) → (φ t).All fun _ => Φ)
    (space : ∀ c d, R c d → c.fp ≤ M' → d.fp ≤ M)
    (watch : ∀ c d, R c d → (Watched d → Watched c) ∧ (Allowed c → Allowed d))
    (final : ∀ c d, R c d → c.Final → c.fp ≤ M' → ∀ μ, Upto V τ post M w n d μ (x + post' c.C μ))
    (next : ∀ c d, R c d → ¬c.Final → ¬d.Final ∧
      Rel (fun s r => R r.1 s.1 ∧ s.2 ≤ r.2) (d.next Θ w) (φ (c.next Θ' w)))
    {m} (hm : m < n) {c d} (start : R c d) :
    runValue V τ post M w m d μ ≤ x + runValue V' τ post' M' w m c μ :=
  runValue_le_of_rel space (fun c d h _ => watch c d h) final (fun c d h hc => have ⟨going, rel⟩ := next c d h hc
    ⟨going, fun _ cheap => (rel.all (all _ _ cheap)).mono fun _ _ ⟨_, h, le⟩ => h.2.trans le,
      fun _ _ le μ => worth .. ▸ val_le_add_of_rel hV (rel.mono fun _ _ h μ => le _ _ μ h.1) μ⟩) hm start

namespace Upto

theorem mono {n' : ℕ} {B' : ℝ≥0∞} (h : Upto V τ post M w n c μ B) (hn : n' ≤ n) (hB : B ≤ B') :
    Upto V τ post M w n' c μ B' := fun m hm => (h m (hm.trans_le hn)).trans hB

theorem top : Upto V τ post M w n c μ ⊤ := fun _ _ => le_top

theorem final (h : c.Final) (sp : c.fp ≤ M) : Upto V τ post M w n c μ (post c.C μ) := fun _ _ =>
  (runValue_final h).trans_le (iInf_le _ sp)

/-- A transition of at most `k` steps; what follows it is worth `Y`. -/
theorem step (hV : V.Good ⊤) (h : ¬c.Final) (sp : c.fp ≤ M) {Y : Control Ω Ξ Unit × ℕ → ω → ℝ≥0∞}
    (rest : (c.next Θ w).All fun _ r => r.2 ≤ k ∧ ∀ μ, Upto V τ post M w n r.1 μ (Y r μ))
    (ok : Allowed c := by exact allowed_idle) :
    Upto V τ post M w (n + 1) c μ (τ * k + val V (c.next Θ w) Y μ) := by
  rintro (_ | m) hm
  · exact (runValue_zero h).trans_le (iInf_le_of_le sp zero_le)
  exact (runValue_succ_le h sp (rest.mono fun _ _ => And.left) fun _ => ok).trans <|
    add_le_add_right (val_mono hV (fun _ _ path μ => (rest.path path).2 μ m (by omega)) μ) _

/-- A run that is no longer watched. -/
theorem unwatched (h : ¬c.Final) (sp : c.fp ≤ M) (over : ¬Watched c) : Upto V τ post M w n c μ B := by
  rintro (_ | m) -
  exacts [(runValue_zero h).trans_le (iInf_le_of_le sp zero_le),
    (runValue_succ h).trans_le (iInf_le_of_le sp (iSup_le (absurd · over)))]

/-- No fuel. -/
theorem one (h : ¬c.Final) (sp : c.fp ≤ M) : Upto V τ post M w 1 c μ B := fun _ hm => by
  rw [Nat.lt_one_iff.1 hm, runValue_zero h]
  exact iInf_le_of_le sp zero_le

theorem silent (hV : V.Good ⊤) (h : ¬c.Final) (sp : c.fp ≤ M) (e : c.next Θ w = .done (c', k))
    (rest : Upto V τ post M w n c' μ B) (ok : Allowed c := by exact allowed_idle) :
    Upto V τ post M w (n + 1) c μ (τ * k + B) := by
  refine (step (k := k) (Y := fun _ ν => ⨅ _ : ν = μ, B) hV h sp ?_ ok).mono le_rfl ?_ <;> rw [e]
  exacts [.done ⟨le_rfl, fun ν m hm => le_iInf fun same => same ▸ rest m hm⟩, add_le_add_right (iInf_le _ rfl) _]

/-- The name `o` is called; what follows the answer `y` is worth `Y y`. -/
theorem call (hV : V.Good ⊤) {pc o r} {Y : BitVec (Θ.outW o) → ω → ℝ≥0∞} (hi : P.at? pc = some (.call (.name o) r))
    (sp : D.fp ≤ M) (rest : ∀ y μ,
      Upto V τ post M w n (.root P (pc + 1) id w (D.answered (D.aregs r) (Θ.inW o) y)) μ (Y y μ)) :
    Upto V τ post M w (n + 1) (.root P pc id w D) μ
      (τ * Θ.callSteps (.inl o) + V ⟨.call o, readBits D.mem (D.aregs r) _⟩ Y μ) := by
  rintro (_ | m) hm
  · exact one (by simp [hi]) sp 0 one_pos
  refine (runValue_succ_le (k := Θ.callSteps (.inl o)) (by simp [hi]) sp ?_ fun _ => allowed_of_ne hi).trans ?_ <;>
    rw [Control.next_of_some (c := .root P pc id w D) hi]
  exacts [.ask ⟨0⟩ fun _ => .done le_rfl, add_le_add_right (hV.mono_apply _ (fun y _ μ => rest y μ m (by omega)) μ) _]

theorem silent_le {k' : ℕ} (hV : V.Good ⊤) (h : ¬c.Final) (sp : c.fp ≤ M) (e : c.next Θ w = .done (c', k'))
    (hk : k' ≤ k) (rest : Upto V τ post M w n c' μ B) (ok : Allowed c := by exact allowed_idle) :
    Upto V τ post M w (n + 1) c μ (τ * k + B) :=
  (silent hV h sp e rest ok).mono le_rfl (by gcongr)

/-- A run under the stack frames `st`, which hold the stores `l` and no qubits; what follows its end is worth
`post'`. -/
theorem under {σ : ℕ → ℕ} {st : List (Prog.StackFrame Ω Ξ)} {l : List Store} (hV : V.Good ⊤)
    (plain : (st.map (·.qubits)).sum = 0) (nf : st ≠ []) (room : M' + (Embedding.under id σ st l).held ≤ M)
    (rest : ∀ c : Control Ω Ξ Unit, c.Final → c.stores = [c.C] → c.fp ≤ M' → ∀ μ,
      Upto V τ post M w n ((Embedding.under id σ st l).control c) μ (post' c.C μ))
    (laid : c.WellFormed False w (w + c.qubits)) (h : Upto V τ post' M' w n c μ B) :
    Upto V τ post M w n ((Embedding.under id σ st l).control c) μ B := by
  refine fun m hm => ((runValue_le_of_rel (x := 0) (R := fun c d =>
    c.WellFormed False w (w + c.qubits) ∧ d = (Embedding.under id σ st l).control c) ?_ ?_ ?_ ?_ hm
      ⟨laid, rfl⟩).trans_eq (zero_add _)).trans (h m hm)
  · rintro c _ ⟨-, rfl⟩ sp
    rw [Embedding.fp_control, Nat.cast_add]
    exact (add_le_add_left sp _).trans room
  · rintro c _ ⟨-, rfl⟩ -
    refine ⟨fun seen j => (Embedding.under id σ st l).getD_stores c.stores 0 ▸ seen j, fun ok A le u hu => ?_⟩
    refine Embedding.control_C _ c ▸ ok A (le_of_eq_of_le ?_ le) u hu
    cases e : c.a.store <;> simp [Embedding.control, Embedding.number, Embedding.under, e]
  · rintro c _ ⟨hl, rfl⟩ hc sp μ
    exact (rest c hc (hl.final hc).1 sp μ).mono le_rfl le_add_self
  · rintro c _ ⟨hl, rfl⟩ hc
    rw [Prog.next_under (base := w) (fun _ => by simp [plain]) hl.balanced hc, rename_id]
    refine ⟨fun over => nf (List.append_eq_nil_iff.1 over.1).2, fun _ h => all_map.2 h, fun g g' le μ => ?_⟩
    rw [val_map, zero_add]
    exact val_mono hV (fun _ _ path μ => (le _ _ μ ⟨hl.of_path path, rfl⟩).trans_eq (zero_add _)) μ

end Upto

namespace Goes

theorem mono {B' : ℝ≥0∞} (h : Goes V τ post M w P D μ B) (hB : B ≤ B') : Goes V τ post M w P D μ B' :=
  fun n soon => (h n soon).mono le_rfl hB

/-- What is paid after the end may be paid before. -/
theorem of_le {x : ℝ≥0∞} (hV : V.Good ⊤) (h : Goes V τ post' M' w P D μ B) (le : ∀ D μ, post D μ ≤ x + post' D μ)
    (room : M' ≤ M) : Goes V τ post M w P D μ (x + B) := fun n soon m hm =>
  (runValue_le_of_map (I := ⊤) (f := id) hV (fun _ _ sp => sp.trans room) (fun _ _ _ => ⟨id, id⟩)
    (fun _ _ hc sp _ => (Upto.final hc (sp.trans room)).mono le_rfl (le ..))
    (fun _ _ hc => ⟨hc, (Control.steps_next hc).mono fun _ _ _ => trivial, fun _ => id, fun _ => rfl⟩)
    hm trivial).trans (add_le_add_right (h n soon m hm) x)

theorem anti (hV : V.Good ⊤) (h : Goes V τ post' M' w P D μ B) (le : ∀ D μ, post D μ ≤ post' D μ) (room : M' ≤ M) :
    Goes V τ post M w P D μ B := (h.of_le (x := 0) hV (by simpa using le) room).mono (zero_add B).le

/-- A program that runs as `u` within `N` steps; a run that leaves `e` steps may spend them on `post`. -/
theorem of_runs {γ : Type} {u : Comp Θ γ} {X : γ → ω → ℝ≥0∞} {N : ℕ} (hV : V.Good ⊤)
    (h : P.Runs Θ w 0 D u fun a D' κ => D'.fp ≤ κ.space →
      κ.space ≤ M ∧ ∃ e, κ.steps + e ≤ N ∧ ∀ μ, post D' μ ≤ τ * e + X a μ)
    (sparing : ∀ n : ℕ, n < W.horizon → Sparing Θ w n (.root P 0 id w D) := by exact fun _ _ => sparing_idle) :
    Goes V τ post M w P D μ (τ * N + val V u X μ) := by
  let Ends (N : ℕ) (l : Store × Cost) (a : γ) : Prop :=
    l.2.space ≤ M ∧ ∃ e, l.2.steps + e ≤ N ∧ ∀ μ, post l.1 μ ≤ τ * e + X a μ
  have run f (c : Control Ω Ξ Unit) N u m μ (hu : u.Total) (h : Rel (Ends N) (c.tree Θ w f) u)
      (ok : Sparing Θ w m c) : runValue V τ post M w m c μ ≤ τ * N + val V u X μ := by
    induction f generalizing c N u m μ with
    | zero | succ f ih =>
      by_cases hc : c.Final
      · rw [Control.tree_final hc] at h
        cases h with | done h =>
        obtain ⟨sp, e, he, rest⟩ := h
        refine (runValue_final hc).trans_le (iInf_le_of_le sp ((rest μ).trans ?_))
        gcongr
        exacts [le_add_self.trans he, le_rfl]
      first
      | exact (not_all_abort _ (Control.tree_zero hc ▸ h.total hu)).elim
      | obtain ⟨_, l, p⟩ := (h.total hu).exists_path
        obtain ⟨_, -, sp, e, he, -⟩ := h.path p
        replace sp := (Nat.cast_le.2 (Control.fp_le_space p).1).trans sp
        obtain _ | m := m
        · exact Upto.one hc sp 0 one_pos
        obtain ⟨k, same⟩ := Control.next_steps (Θ := Θ) (w := w) c
        rw [Control.tree_succ hc] at h p
        obtain ⟨_, r₀, _, first, p, -⟩ := path_bind.1 p
        obtain ⟨_, -, rfl⟩ := path_map.1 p
        obtain ⟨N, rfl⟩ := Nat.exists_eq_add_of_le
          (show k ≤ N from same.path first ▸ le_self_add.trans (le_self_add.trans he))
        have rest {r : Control Ω Ξ Unit × ℕ} (e : r.2 = k) {u} (hu : Total u)
            (h : Rel (Ends (k + N)) ((r.1.tree Θ w f).map fun l => (l.1, ⟨r.2, c.fp⟩ + l.2)) u)
            (ok : Sparing Θ w m r.1) (μ) : runValue V τ post M w m r.1 μ ≤ τ * N + val V u X μ :=
          ih _ _ _ _ μ hu ((rel_map_left.1 h).mono fun _ _ ⟨sp, e', he, h⟩ =>
            ⟨(Nat.cast_le.2 (le_max_right ..)).trans sp, e', by simp only [Cost.add_steps] at he; omega, h⟩) ok
        rw [runValue_succ hc, Nat.cast_add, mul_add, add_assoc]
        refine iInf_le_of_le sp <| iSup_le fun seen => iInf_le_of_le (ok seen).1
          (iInf₂_le_of_le k (same.mono fun _ _ => le_of_eq) (add_le_add_right ?_ _))
        replace ok := (ok seen).2
        rcases c.next_shape (Θ := Θ) (base := w) with ⟨r, e⟩ | ⟨o, q, r, -, e⟩ <;> rw [e] at h same ok ⊢
        · exact rest same.result hu h ok.result μ
        · cases h with | ask h =>
          exact hV.le ⟨o, q⟩ _ _ _ (fun a _ μ => rest (same.next a).result (hu.next a) (h a) (ok.next a).result μ) μ
  obtain ⟨total, f, rel⟩ := Prog.runs_iff.1 h
  intro n soon m hm
  refine run f _ N u m μ total (rel.of_path ?_) (sparing m ((Nat.cast_lt.2 hm).trans_le soon))
  rintro _ l a path - ⟨κ, ⟨fewer, smaller⟩, ends⟩
  obtain ⟨sp, e, he, rest⟩ := ends ((Prog.fp_le_of_path_tree path).2.trans smaller)
  exact ⟨(Nat.cast_le.2 smaller).trans sp, e, by omega, rest⟩

/-- The value of the run as a guest, whose input takes space. -/
theorem forget {ps : List ℕ} {l : List Word} (h : Goes V τ post M w P (.start ps l) μ B) (hV : V.Good ⊤)
    (same : ∀ D μ, post D.forget μ ≤ post D μ := by exact fun _ _ => le_rfl) :
    Goes V τ post (M + l.length) w P (Store.start ps l).forget μ B := fun n soon m hm => by
  have space (c : Control Ω Ξ Unit) (h : c.inputs ≤ l.length) (sp : c.fp ≤ M) : c.forget.fp ≤ M + l.length :=
    (Nat.cast_le.2 (c.fp_forget_le h)).trans ((Nat.cast_add ..).trans_le (add_le_add_left sp _))
  refine ((runValue_le_of_map (I := (·.inputs ≤ l.length)) (x := 0) (f := Control.forget) hV space
    (fun c _ _ => ⟨fun seen j => (List.getD_map c.stores {} Store.forget ▸ seen j :),
      fun ok A le u hu => c.forget_C ▸ ok A le u hu⟩)
    (fun c h hc sp μ => (Upto.final (c.final_forget.2 hc) (space c h sp)).mono le_rfl
        (c.forget_C ▸ le_add_left (same ..)))
    (fun c h hc => ?_) hm (c := .root P 0 id w (.start ps l)) ?_).trans_eq (zero_add _)).trans (h n soon m hm)
  · rw [Control.next_forget]
    exact ⟨mt c.final_forget.1 hc, (c.inputs_next w).mono fun _ _ => (·.trans h), fun _ h => all_map.2 h,
      fun _ => val_map ..⟩
  · simpa using Store.inputs_start ps l

end Goes

end QL.Tape
