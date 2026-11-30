/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Run.Short.Sim.Stacks
public import QL.Text.Alg.Semantics.Transfer

/-! # A program of the tree machine carries out an algorithm, without stacks -/

public section

open scoped ENNReal

namespace QL

open QL.BinaryTree Alg Tape

variable {S : Interface} [InterfaceCode S] {α : Type} [Enc α]

/-- A program that does not use the stacks. -/
abbrev SimY [Space] (ans : AllowedAnswers S) (c x : BinaryTree) (t : Alg S α) (K L Z : ℕ) : Prop :=
  @SimA _ S _ (.none S) α _ ans c x .nil 0 ⊤ (fun _ => .nil) t K L Z

/-- One bound for the steps at the start and for each event. -/
abbrev SimZ [Space] (ans : AllowedAnswers S) (c x : BinaryTree) (t : Alg S α) (K Z : ℕ) : Prop :=
  @SimB _ S _ (.none S) α _ ans c x .nil 0 ⊤ (fun _ => .nil) t K Z

/-- The program `κ` answers the calls, and leaves the stacks as they are. -/
@[expose] def Tape.World.Answers [Space] {ω : Type} (W : Tape.World ω) (κ : BinaryTree) (E : FnT S ω) (ρ : ℕ) : Prop :=
  ∀ q n k σ μ, W.Room (InterfaceCode.q q) (κ ⫶ k) ρ → W.T n (InterfaceCode.q q) (κ ⫶ k) σ μ ≤
    E q (fun a => W.T n (enc a) k σ) μ

theorem Tape.answers_none {space : Space} {ω : Type} {W : Tape.World ω} {κ : BinaryTree} {E : FnT S ω} {ρ : ℕ} :
    @Tape.Answers _ S _ (.none S) ω W κ E ρ ⊤ ↔ W.Answers κ E ρ := by
  simp only [Tape.Answers, World.Answers, SigBig.q, SigBig.a, St.put_nil]
  exact ⟨fun h q n k σ μ r => h q n k σ μ r fun _ => le_top, fun h q n k σ μ r _ => h q n k σ μ r⟩

namespace SimY

variable {space : Space} {S' : Interface} [InterfaceCode S'] {σ : Type} [Enc σ] {ans : AllowedAnswers S}
  {ans' : AllowedAnswers S'} {c c' d x x' : BinaryTree} {t : Alg S α} {K K' L L' Z Z' s z : ℕ}

theorem intro (h : ∀ ω (W : Tape.World ω) κ E ρ, Fn.Good E ans → ⊤ ≤ W.height → W.Answers κ E ρ → ∀ n k μ,
    W.Room (κ ⫶ x) (c ⫶ k) (16 * Z + ρ) → W.T n (κ ⫶ x) (c ⫶ k) .nil μ ≤
      K * W.τ + wp[W] t (E.price (L * W.τ)) (L * W.τ) (fun a => W.T n (enc a) k .nil) μ) : SimY ans c x t K L Z :=
  fun ω W κ E ρ hE _ hH hκ => h ω W κ E ρ hE hH (answers_none.1 hκ)

/-- The program runs over any contents of the stacks. -/
theorem run (h : SimY ans c x t K L Z) {ω} {W : Tape.World ω} {κ E ρ} (hE : Fn.Good E ans) (hH : ⊤ ≤ W.height)
    (hκ : W.Answers κ E ρ) (n k σ μ) (r : W.Room (κ ⫶ x) (c ⫶ k) (16 * Z + ρ)) : W.T n (κ ⫶ x) (c ⫶ k) σ μ ≤
      K * W.τ + wp[W] t (E.price (L * W.τ)) (L * W.τ) (fun a => W.T n (enc a) k σ) μ :=
  h.feas (σ := σ) (w := 0) (fun _ _ => ⟨rfl, fun _ => rfl⟩) (fun _ => le_top) ω W κ E ρ hE zero_le hH
    (answers_none.2 hκ) n k μ r

theorem loop {b : σ → Alg S (σ ⊕ α)} {s : σ} (hs : ∀ s', Reach ans b s s' → New (x ⫶ enc s) (enc s') z)
    (hz : ∀ s', Reach ans b s s' → (b s').Sure ans fun a => New (x ⫶ enc s') (enc a) z)
    (h : ∀ s', Reach ans b s s' → SimY ans c (x ⫶ enc s') (b s') K L Z) (round : K + 34 ≤ L) :
    SimY ans (comp (.loop (comp (pair id c) (pair (comp snd fst) (pair (comp fst fst)
      (pair (comp fst (comp snd fst)) (comp snd snd)))))) (comp snd snd)) (x ⫶ enc s) (.loop b s) 1 L
      (Z + z + 34) :=
  SimA.loop (sa := fun _ => .nil) hs hz (fun s' r => (h s' r).congr (by rintro (_ | _) _ <;> rfl)) round

theorem subst {h : ∀ q : S.Query, Alg S' (S.Answer q)} {D : BinaryTree → BinaryTree} {u : ℕ}
    (ht : SimY ans c x t K L Z) (hc : ∀ κ k, Steps s (κ ⫶ x') (c' ⫶ k) (D κ ⫶ x) (c ⫶ k)) (hK : s + K < K')
    (hL : L ≤ L') (hZ : s + Z + u ≤ Z')
    (sure : ∀ q, t.Asked ans q → (h q).Sure ans' (ans q)) (event : ∀ q, (h q).Event)
    (hD : ∀ ω (W : Tape.World ω) κ E ρ, Fn.Good E ans' → ⊤ ≤ W.height → W.Answers κ E ρ → ∀ q, t.Asked ans q →
      ∀ n k σ μ, W.Room (InterfaceCode.q q) (D κ ⫶ k) (16 * u + ρ) → L * W.τ + W.T n (InterfaceCode.q q) (D κ ⫶ k) σ μ ≤
        wp[W] (h q) (E.price (L' * W.τ)) (L' * W.τ) (fun a => W.T n (enc a) k σ) μ) :
    SimY ans' c' x' (t.subst h) K' L' Z' :=
  SimA.subst ht hc hK hL hZ le_rfl sure event fun ω W κ E ρ hE _ hH hκ q o n k σ μ r _ => by
    simpa only [SigBig.q, SigBig.a, St.put_nil] using hD ω W κ E ρ hE hH (answers_none.1 hκ) q o n k σ μ r

theorem answer {t : Alg (S ⊞ S') α} {h : ∀ q : S'.Query, Alg S (S'.Answer q)} {D : BinaryTree → BinaryTree}
    {y : S'.Query → BinaryTree} (ht : SimY (ans.add ans') c x t K L Z)
    (hc : ∀ κ k, Steps s (κ ⫶ x) (c' ⫶ k) (cond κ (D κ) ⫶ x) (c ⫶ k))
    (hD : ∀ q κ k, Steps s (InterfaceCode.q q) (D κ ⫶ k) (κ ⫶ y q) (d ⫶ k))
    (sure : ∀ q, t.Asked (ans.add ans') (.inr q) → (h q).Sure ans (ans' q))
    (hd : ∀ q, t.Asked (ans.add ans') (.inr q) → SimZ ans d (y q) (h q) K' Z') :
    SimY ans c' x (t.answer h) (K + (s + 1)) (L + (s + 1) + K') (Z + (2 * s + 1) + Z') :=
  SimA.answer (B := .none _) ht hc hD le_rfl sure fun q o τ _ => by
    simp only [SigBig.q, SigBig.a, St.put_nil]
    exact (hd q o).feas (σ := τ) (fun _ _ => ⟨rfl, fun _ => rfl⟩) fun _ => le_top

theorem ask {q : S.Query} (e : Eval c x (InterfaceCode.q q) s) :
    SimY ans (comp (pair fst (comp snd c)) apply) x (.ask q) (s + 8) L (s + 8) := by
  have called : @SimA _ S _ (.none S) _ _ ans _ x (St.nil.put 0 []) 0 ⊤ (fun _ => St.nil.put 0 []) (.ask q) _ L _ :=
    SimA.ask e fun _ => le_top
  simpa only [St.put_nil] using called

end SimY

/-- A valuation of the runs of the machine: `T n v k` for at most `n` steps from `(v, k)`, a step costing `τ`. -/
structure World : Type where
  T : ℕ → BinaryTree → BinaryTree → ℝ≥0∞
  τ : ℝ≥0∞
  zero : ∀ v k, T 0 v k = 0
  mono : ∀ n v k, T n v k ≤ T (n + 1) v k
  step : ∀ n v c k, c.Own → T (n + 1) v (c ⫶ k) ≤ τ + T n (next v c k).1 (next v c k).2

/-- No stacks, no state, no bound on the space; records are not seen. -/
@[expose, reducible] noncomputable def World.lift (W : World) : Tape.World Unit := Quiet.world
  { T n v k _ _ := W.T n v k
    τ := W.τ
    zero v k _ _ := W.zero v k
    mono n v k _ _ := W.mono n v k
    step n v c k _ _ h _ := W.step n v c k h }

theorem World.loose (W : World) {t v k w l} (h : Loose t v k w l) (n) : W.T n v k ≤ t * W.τ + W.T n w l := by
  induction h generalizing n with
  | refl => exact le_add_self
  | step h _ _ ih =>
    cases n with
    | zero => simp [W.zero]
    | succ n =>
      grw [W.step n _ _ _ h, ih n, W.mono n]
      push_cast; rw [add_mul, one_mul, add_comm _ W.τ, add_assoc]

theorem World.steps (W : World) {t v k w l} (h : Steps t v k w l) (n) : W.T n v k ≤ t * W.τ + W.T n w l :=
  W.loose h.loose n

/-- The number of steps to the configuration `(w, l)`, if it is at most `n`. -/
@[expose] noncomputable def World.distance (w l : BinaryTree) : World where
  T n v k := min n (⨅ (m : ℕ) (_ : Loose m v k w l), m)
  τ := 1
  zero := by simp
  mono _ _ _ := min_le_min_right _ (by simp)
  step n v c k hc := by
    rw [add_min, Nat.cast_add_one, add_comm 1]
    simp only [ENNReal.add_iInf]
    exact min_le_min_left _ (le_iInf₂ fun m e => iInf₂_le_of_le (m + 1) (.step hc trivial e) (by simp [add_comm]))

theorem World.distance_self (w l : BinaryTree) (n : ℕ) : (distance w l).T n w l ≤ 0 :=
  (min_le_right ..).trans (iInf₂_le_of_le 0 StepsIf.refl (by simp))

theorem World.steps_of_distance {v k w l : BinaryTree} {s : ℕ} (h : (distance w l).T (s + 1) v k ≤ s) :
    Loose s v k w l := by
  by_contra far
  have := (le_min le_rfl (le_iInf₂ fun m e => Nat.cast_le.2 (not_le.1 fun hm => far (e.mono hm)))).trans h
  norm_cast at this
  omega

/-- The program `κ` answers the calls as the oracles of `E` do. -/
@[expose] def Answers (W : World) (κ : BinaryTree) (E : Fn S) : Prop :=
  ∀ q n k, W.T n (InterfaceCode.q q) (κ ⫶ k) ≤ E q fun a => W.T n (enc a) k

/-- Nothing is claimed of the space, and a record costs at most `K`. -/
@[expose] def Sim (ans : AllowedAnswers S) (c x : BinaryTree) (t : Alg S α) (K : ℕ) : Prop :=
  ∃ Z, 16 * Z ≤ K ∧ @SimZ _ _ _ _ .any ans c x t K Z

variable {ans : AllowedAnswers S} {c x : BinaryTree} {t : Alg S α} {K L Z : ℕ}

theorem SimZ.sim {space : Space} (h : SimZ ans c x t K Z) : Sim ans c x t (K + 16 * Z) :=
  ⟨Z, le_add_self, (SimA.any (space := .any) h fun _ => trivial).mono le_self_add le_self_add le_rfl⟩

theorem Sim.run (h : Sim ans c x t K) {ω} (W : Tape.World ω) {κ E} (hE : Fn.Good E ans) (cap : W.cap = ⊤)
    (high : W.height = ⊤) (most : K ≤ W.most) (hκ : W.Answers κ E 0) (n k σ μ) : W.T n (κ ⫶ x) (c ⫶ k) σ μ ≤
      K * W.τ + wp[W] t (E.price (K * W.τ)) (K * W.τ) (fun a => W.T n (enc a) k σ) μ :=
  have ⟨_, le, h⟩ := h
  SimY.run h hE high.ge (fun q n k σ μ r => hκ q n k σ μ ⟨r.1, r.2.1, nofun⟩) n k σ μ
    ⟨le_top.trans cap.ge, (Nat.cast_le.2 le).trans most, fun _ => cap⟩

/-- For oracles without a state, the records not being seen. -/
theorem Sim.quiet (h : Sim ans c x t K) (W : World) (κ) (E : Fn S) (hE : E.Good ans) (hκ : Answers W κ E) (n k) :
    W.T n (κ ⫶ x) (c ⫶ k) ≤ K * W.τ + t.wp (E.price (K * W.τ)) (K * W.τ) fun a => W.T n (enc a) k :=
  (h.run W.lift hE.toT rfl rfl le_top (fun q n k _ _ _ => hκ q n k) n k .nil ()).trans_eq
    (congrArg _ (wp_toT (E.price (K * W.τ)) _))

theorem Sim.mono (h : Sim ans c x t K) (hL : K ≤ L) : Sim ans c x t L :=
  h.imp fun _ h => ⟨h.1.trans hL, h.2.mono hL le_rfl⟩

variable {κ v k : BinaryTree} {n j : ℕ} {τ : ℝ≥0∞} (h : Sim ans c x t K) (enter : Steps j v k (κ ⫶ x) (c ⫶ nil))
include h enter

/-- A valuation `T n v k` of the first `n` steps from `(v, k)`, a step costing `τ`, is bounded by the cost of the
text. -/
theorem Sim.le_of_steps_apply {ω : Type} (T : ℕ → BinaryTree → BinaryTree → ω → ℝ≥0∞) {E : FnT S ω} (hE : E.Good ans)
    {f : α → ω → ℝ≥0∞} (zero : ∀ v c k μ, T 0 v (c ⫶ k) μ = 0)
    (step : ∀ n v c k μ, c.Own → T (n + 1) v (c ⫶ k) μ ≤ τ + T n (next v c k).1 (next v c k).2 μ)
    (call : ∀ n q k μ, t.Asked ans q → T (n + 1) (InterfaceCode.q q) (κ ⫶ k) μ ≤ E q (fun a => T n (enc a) k) μ)
    (halt : ∀ n a μ, t.Out ans a → T n (enc a) nil μ ≤ f a μ) (μ) :
    T n v k μ ≤ j * τ + (K * τ + t.wp (E.price (K * τ)) (K * τ) f μ) := by
  let W : Tape.World ω := Tape.Quiet.world
    { T n v k _ μ := ⨆ m < n, T m v k μ
      τ := τ
      zero := by simp
      mono n v k _ μ := biSup_mono fun m h => h.trans n.lt_succ_self
      step n v c k _ μ h _ := iSup₂_le fun
        | 0, _ => by simp [zero]
        | m + 1, hm => (step m v c k μ h).trans (by gcongr; exact le_iSup₂_of_le m (by omega) le_rfl) }
  let asked := E.restrict (t.Asked ans)
  have answers : W.Answers κ asked 0 := fun q n k _ μ _ => iSup₂_le fun
    | 0, _ => by simp [zero]
    | m + 1, hm => by
      refine (le_iInf fun o => (call m q k μ o).trans ?_).trans (iInf_apply (f := fun _ : t.Asked ans q => E q _)).ge
      refine (hE.le_apply q _ _ 0 (fun a _ μ => ?_) μ).trans_eq (zero_add _)
      exact le_add_left (le_iSup₂_of_le m (by omega) le_rfl)
  calc T n v k μ ≤ W.T (n + 1) v k .nil μ := le_iSup₂_of_le n n.lt_succ_self le_rfl
    _ ≤ j * τ + W.T (n + 1) (κ ⫶ x) (c ⫶ nil) .nil μ := W.steps_of_le enter le_top ..
    _ ≤ j * τ + (K * τ + t.wp (asked.price (K * τ)) (K * τ) (fun a => W.T (n + 1) (enc a) nil .nil) μ) :=
      add_le_add_right (h.run W (hE.restrict _) rfl rfl le_top answers ..) _
    _ ≤ _ := by
      gcongr
      refine (wp_le_apply (c := 0) (hE.price _) le_rfl (fun q o _ μ => ?_) (fun a o μ => ?_) μ).trans_eq (zero_add _)
      · exact add_le_add_right (iInf_le (fun _ : t.Asked ans q => E q _) o μ) _
      · exact iSup₂_le fun m _ => le_add_left (halt m a μ o)

@[inherit_doc Sim.le_of_steps_apply]
theorem Sim.le_of_steps (T : ℕ → BinaryTree → BinaryTree → ℝ≥0∞) {E : Fn S} (hE : E.Good ans) {f : α → ℝ≥0∞}
    (zero : ∀ v c k, T 0 v (c ⫶ k) = 0)
    (step : ∀ n v c k, c.Own → T (n + 1) v (c ⫶ k) ≤ τ + T n (next v c k).1 (next v c k).2)
    (call : ∀ n q k, t.Asked ans q → T (n + 1) (InterfaceCode.q q) (κ ⫶ k) ≤ E q fun a => T n (enc a) k)
    (halt : ∀ n a, t.Out ans a → T n (enc a) nil ≤ f a) :
    T n v k ≤ j * τ + (K * τ + t.wp (E.price (K * τ)) (K * τ) f) :=
  (h.le_of_steps_apply enter (fun n v k _ => T n v k) hE.toT (f := fun a _ => f a) (fun v c k _ => zero v c k)
    (fun n v c k _ => step n v c k) (fun n q k _ => call n q k) (fun n a _ => halt n a) ()).trans_eq
      (by rw [← wp_toT (E.price _) fun a _ => f a]; rfl)

end QL
